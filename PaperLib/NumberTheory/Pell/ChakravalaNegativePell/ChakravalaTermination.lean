/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.Pell
public import Mathlib.RingTheory.Int.Basic

import PaperLib.NumberTheory.Pell.ChakravalaNegativePell.ChakravalaPeriodParity
import Mathlib.Algebra.Ring.Identities
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brahmagupta–Bhāskara Composition, Bhāskara's Lemma, and Chakravala Termination

This module develops algebraic composition of `PaperLib.NumberTheory.Pell.ChakravalaState` triples
via the Brahmagupta–Bhāskara identity, Bhāskara's reduction lemmas for `|k| ∈ {1, 2, 4}`, norm
descent and small-norm invariance along the Chakravala algorithm, and unconditional termination of
the Chakravala iteration at `|k| = 1` yielding a nontrivial positive solution to Pell's equation.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Pell.ChakravalaState`: primitive positive triples `(a, b, k)` with
  `a ^ 2 - d * b ^ 2 = k ≠ 0` and `IsCoprime a b`.
* `PaperLib.NumberTheory.Pell.ChakravalaState.composeCoprime`,
  `PaperLib.NumberTheory.Pell.ChakravalaState.compose`: coprime and general primitive
  Brahmagupta–Bhāskara composition on `ChakravalaState d`.
* `PaperLib.NumberTheory.Pell.chakravalaMultiplier`: minimal-norm Chakravala multiplier `m > 0`
  satisfying `|k| ∣ a + b * m` and minimizing `|m ^ 2 - d|`.
* `PaperLib.NumberTheory.Pell.chakravalaStep`, `PaperLib.NumberTheory.Pell.chakravalaInit`,
  `PaperLib.NumberTheory.Pell.chakravalaIter`: Chakravala reduction step, nearest-integer
  initialization, and iterated trajectory.

## Main results

* `PaperLib.NumberTheory.Pell.brahmagupta_bhaskara_identity`: integer Brahmagupta–Bhāskara norm
  composition identity (specialized from Mathlib's `sq_add_mul_sq_mul_sq_add_mul_sq`).
* `PaperLib.NumberTheory.Pell.ChakravalaState.compose_eq_composeCoprime`: primitive composition
  agrees with coprime composition when `IsCoprime s₁.k s₂.k`.
* `PaperLib.NumberTheory.Pell.bhaskara_solution_of_norm_one`,
  `PaperLib.NumberTheory.Pell.bhaskara_solution_of_norm_neg_one`,
  `PaperLib.NumberTheory.Pell.bhaskara_solution_of_abs_norm_eq_two`,
  `PaperLib.NumberTheory.Pell.bhaskara_neg_solution_of_norm_neg_four_odd`,
  `PaperLib.NumberTheory.Pell.bhaskara_solution_of_abs_norm_eq_four`: Bhāskara's reduction lemmas
  extracting Pell (or negative Pell) solutions from `|k| ∈ {1, 2, 4}`.
* `PaperLib.NumberTheory.Pell.chakravalaMultiplier_pos_and_dvd`,
  `PaperLib.NumberTheory.Pell.chakravalaMultiplier_minimality`,
  `PaperLib.NumberTheory.Pell.chakravalaMultiplier_dvd_mul_add_and_sq_sub`: congruence,
  divisibility, and minimality properties of `chakravalaMultiplier`.
* `PaperLib.NumberTheory.Pell.chakravalaStep_coords`,
  `PaperLib.NumberTheory.Pell.chakravalaStep_det`,
  `PaperLib.NumberTheory.Pell.chakravalaStep_norm_descent`,
  `PaperLib.NumberTheory.Pell.abs_div_sub_sqrt_lt_of_small_norm`,
  `PaperLib.NumberTheory.Pell.chakravalaStep_small_norm_invariants`: step coordinate equations,
  unimodular determinant, norm descent above `√d`, and small-norm propagation.
* `PaperLib.NumberTheory.Pell.chakravalaInit_invariants`,
  `PaperLib.NumberTheory.Pell.chakravalaIter_invariants`,
  `PaperLib.NumberTheory.Pell.chakravala_hits_abs_k_eq_one`,
  `PaperLib.NumberTheory.Pell.brahmaguptaBhaskara_chakravala_terminates`: trajectory invariants and
  termination of the Chakravala algorithm at `|k| = 1`.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, xiv+389, Ch. 17, Section 17.5,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Ch. 5, doi:10.1007/978-3-662-02945-9.

## Tags

Pell's equation, chakravala algorithm, Bhaskara's lemma, continued fractions
-/

public section

open Pell (Solution₁)

namespace PaperLib.NumberTheory.Pell

/-! ### Private Arithmetic and Continued-Fraction Helpers -/

private lemma coprime_int_of_sq_sub_mul_sq {d a b k : ℤ} (hcop : IsCoprime a b)
    (hnorm : a ^ 2 - d * b ^ 2 = k) : IsCoprime b |k| := by
  refine Int.isCoprime_iff_nat_coprime.mpr
    (Int.natAbs_abs k ▸ Nat.coprime_of_dvd fun q hq hqb hqk ↦ ?_)
  have hm : q ∣ a.natAbs * a.natAbs := by
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp (show (q : ℤ) ∣ a * a by
      rw [show a * a = d * b ^ 2 + k by linarith]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd.mpr hqb) two_ne_zero) d)
        (Int.natCast_dvd.mpr hqk))
  exact hq.ne_one <| Nat.eq_one_of_dvd_one <| (Int.isCoprime_iff_nat_coprime.mp hcop).symm ▸
    Nat.dvd_gcd hqb ((hq.dvd_mul.mp hm).elim id id)

private lemma one_lt_of_sq_sub_mul_sq_eq_one {d x y : ℤ} (hd : 0 < d) (hx : 0 < x)
    (hy : 0 < y) (h : x ^ 2 - d * y ^ 2 = 1) : 1 < x := by
  have hdy : 0 < d * y ^ 2 := mul_pos hd (sq_pos_of_pos hy)
  nlinarith

private lemma pqaGB_eq_conv {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (k : ℕ) :
    pqaG d 0 1 k = PaperLib.Dynamics.convNum (Real.sqrt d) k ∧
      pqaB d 0 1 k = (Dynamics.convDen (Real.sqrt d) k : ℤ) :=
  ⟨by
      simpa using pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hd hns one_ne_zero (one_dvd _) k,
    by
      simpa using pqaB_eq_convDen (P₀ := 0) (Q₀ := 1) hd hns one_ne_zero (one_dvd _) k⟩

private lemma pqaDigit_ge_one_of_zero_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∀ n : ℕ, 1 ≤ pqaDigit d 0 1 n
  | 0 => by
    rw [pqaDigit_def, pqaP_zero, pqaQ_zero, pqaDigitInt_def]
    simp only [zero_lt_one, ↓reduceIte, zero_add, Int.ediv_one]
    exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt d.toNat)
  | n + 1 => by
    have hpos : 0 < d := by omega
    have hp : pqaDigit d 0 1 (n + 1) = (Dynamics.cfPartQuot (Real.sqrt d) (n + 1) : ℤ) := by
      simpa using pqaDigit_eq_cfPartQuot (P₀ := 0) (Q₀ := 1) hpos hns one_ne_zero (one_dvd _)
        (n + 1)
    rw [hp]
    exact Dynamics.one_le_cfPartQuot_succ ((irrational_sqrt_intCast_iff_of_nonneg hpos.le).mpr hns)
      n

private lemma pqa_of_coprime_approx {d a b : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hb : 0 < b) (hcop : IsCoprime a b)
    (happrox : |(a : ℝ) / b - Real.sqrt d| < 1 / (2 * (b : ℝ) ^ 2)) :
    ∃ i : ℕ, pqaG d 0 1 i = a ∧ pqaB d 0 1 i = b := by
  have hd_pos : 0 < d := by omega
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd_pos.le).mpr hns
  have hcopN : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  set q : ℚ := (a : ℚ) / b
  have hq_num : q.num = a := Rat.num_div_eq_of_coprime hb hcopN
  have hq_den : (q.den : ℤ) = b := Rat.den_div_eq_of_coprime hb hcopN
  obtain ⟨i, hi⟩ := Real.exists_convs_eq_rat (q := q) (by
    rwa [abs_sub_comm, show (q : ℝ) = (a : ℝ) / b by push_cast [q]; rfl,
      show (q.den : ℝ) = b by rw [← Int.cast_natCast q.den, hq_den]])
  have hconv : (Real.sqrt d).convergent i = q := by
    exact_mod_cast (Real.convs_eq_convergent (Real.sqrt d) i).symm.trans hi
  exact ⟨i,
    by
      rw [(pqaGB_eq_conv hd_pos hns i).1,
        PaperLib.Dynamics.convNum_eq_num_convergent hirr i, hconv, hq_num],
    by
      rw [(pqaGB_eq_conv hd_pos hns i).2, ← Dynamics.den_convergent_eq_convDen hirr i, hconv,
        hq_den]⟩

/-! ### Section 1: Brahmagupta–Bhāskara Composition, `ChakravalaState`, and Bhāskara's Lemma -/

/-- **Brahmagupta–Bhāskara composition identity**:
`(x₁ ^ 2 - d * y₁ ^ 2) * (x₂ ^ 2 - d * y₂ ^ 2) =
  (x₁ * x₂ + d * y₁ * y₂) ^ 2 - d * (x₁ * y₂ + y₁ * x₂) ^ 2`. -/
theorem brahmagupta_bhaskara_identity (d x₁ y₁ x₂ y₂ : ℤ) :
    (x₁ ^ 2 - d * y₁ ^ 2) * (x₂ ^ 2 - d * y₂ ^ 2) =
      (x₁ * x₂ + d * y₁ * y₂) ^ 2 - d * (x₁ * y₂ + y₁ * x₂) ^ 2 := by
  simpa [sub_eq_add_neg, mul_neg, neg_mul] using
    (sq_add_mul_sq_mul_sq_add_mul_sq (n := -d) (x₁ := x₁) (x₂ := y₁) (y₁ := x₂) (y₂ := y₂))

/-- State triple `(a, b, k)` of the Chakravala algorithm for discriminant `d`:
primitive positive `a, b > 0` with `a ^ 2 - d * b ^ 2 = k ≠ 0`. -/
@[ext]
structure ChakravalaState (d : ℤ) where
  /-- First positive coordinate `a` in `a ^ 2 - d * b ^ 2 = k`. -/
  a : ℤ
  /-- Second positive coordinate `b` in `a ^ 2 - d * b ^ 2 = k`. -/
  b : ℤ
  /-- Nonzero norm value `k = a ^ 2 - d * b ^ 2`. -/
  k : ℤ
  /-- Positivity of `a`. -/
  a_pos : 0 < a
  /-- Positivity of `b`. -/
  b_pos : 0 < b
  /-- Nonvanishing of the norm `k`. -/
  k_ne_zero : k ≠ 0
  /-- Coprimality of `(a, b)`. -/
  coprime : IsCoprime a b
  /-- Pell norm equation `a ^ 2 - d * b ^ 2 = k`. -/
  norm_eq : a ^ 2 - d * b ^ 2 = k
  deriving DecidableEq

namespace ChakravalaState

instance instInhabited (d : ℤ) : Inhabited (ChakravalaState d) :=
  ⟨if h1 : 1 - d ≠ 0 then
    ⟨1, 1, 1 - d, zero_lt_one, zero_lt_one, h1, isCoprime_one_right, by ring⟩
  else
    ⟨2, 1, 4 - d, by decide, zero_lt_one, by omega, isCoprime_one_right, by ring⟩⟩

/-- Extensionality for `ChakravalaState d` by `a`- and `b`-coordinates. -/
theorem ext_coords {d : ℤ} {s₁ s₂ : ChakravalaState d} (ha : s₁.a = s₂.a) (hb : s₁.b = s₂.b) :
    s₁ = s₂ :=
  ChakravalaState.ext ha hb (by rw [← s₁.norm_eq, ← s₂.norm_eq, ha, hb])

@[simp]
theorem a_mk {d a b k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (hc : IsCoprime a b)
    (hn : a ^ 2 - d * b ^ 2 = k) : (ChakravalaState.mk a b k ha hb hk hc hn).a = a := rfl

@[simp]
theorem b_mk {d a b k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (hc : IsCoprime a b)
    (hn : a ^ 2 - d * b ^ 2 = k) : (ChakravalaState.mk a b k ha hb hk hc hn).b = b := rfl

@[simp]
theorem k_mk {d a b k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (hc : IsCoprime a b)
    (hn : a ^ 2 - d * b ^ 2 = k) : (ChakravalaState.mk a b k ha hb hk hc hn).k = k := rfl

/-- Direct Brahmagupta–Bhāskara composition when `s₁.k` and `s₂.k` are coprime (`0 ≤ d`). -/
@[expose] def composeCoprime {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d)
    (hcop : IsCoprime s₁.k s₂.k) : ChakravalaState d where
  a := s₁.a * s₂.a + d * s₁.b * s₂.b
  b := s₁.a * s₂.b + s₁.b * s₂.a
  k := s₁.k * s₂.k
  a_pos := add_pos_of_pos_of_nonneg (mul_pos s₁.a_pos s₂.a_pos)
    (mul_nonneg (mul_nonneg hd s₁.b_pos.le) s₂.b_pos.le)
  b_pos := add_pos (mul_pos s₁.a_pos s₂.b_pos) (mul_pos s₁.b_pos s₂.a_pos)
  k_ne_zero := mul_ne_zero s₁.k_ne_zero s₂.k_ne_zero
  coprime := Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_of_dvd fun q hq hqa hqb ↦ by
    have dk (t₁ t₂ : ChakravalaState d)
        (h1 : t₁.a * t₂.a + d * t₁.b * t₂.b = s₁.a * s₂.a + d * s₁.b * s₂.b)
        (h2 : t₁.a * t₂.b + t₁.b * t₂.a = s₁.a * s₂.b + s₁.b * s₂.a) :
        (q : ℤ) ∣ t₂.k := by
      obtain ⟨u, v, huv⟩ := t₁.coprime
      rw [show t₂.k = (u * t₂.a - v * t₂.b) * (s₁.a * s₂.a + d * s₁.b * s₂.b) +
          (v * t₂.a - u * d * t₂.b) * (s₁.a * s₂.b + s₁.b * s₂.a) by
        linear_combination -t₂.k * huv + (u * t₂.a - v * t₂.b) * h1 +
          (v * t₂.a - u * d * t₂.b) * h2 - (u * t₁.a + v * t₁.b) * t₂.norm_eq]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqa) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqb) _)
    obtain ⟨u, v, huv⟩ := hcop
    exact hq.ne_one <| Nat.eq_one_of_dvd_one <| Int.natCast_dvd.mp <| huv ▸ dvd_add
      (dvd_mul_of_dvd_right (dk s₂ s₁ (by ring) (by ring)) u)
      (dvd_mul_of_dvd_right (dk s₁ s₂ rfl rfl) v))
  norm_eq := by
    rw [← s₁.norm_eq, ← s₂.norm_eq]
    exact (brahmagupta_bhaskara_identity ..).symm

@[simp]
theorem a_composeCoprime {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d)
    (hcop : IsCoprime s₁.k s₂.k) :
    (composeCoprime hd s₁ s₂ hcop).a = s₁.a * s₂.a + d * s₁.b * s₂.b := rfl

@[simp]
theorem b_composeCoprime {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d)
    (hcop : IsCoprime s₁.k s₂.k) :
    (composeCoprime hd s₁ s₂ hcop).b = s₁.a * s₂.b + s₁.b * s₂.a := rfl

@[simp]
theorem k_composeCoprime {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d)
    (hcop : IsCoprime s₁.k s₂.k) : (composeCoprime hd s₁ s₂ hcop).k = s₁.k * s₂.k := rfl

/-- General Brahmagupta–Bhāskara composition (`0 ≤ d`), dividing out `g = gcd(a₀, b₀)`. -/
@[expose] def compose {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d) : ChakravalaState d :=
  -- Step 1: form the raw Brahmagupta–Bhāskara product `(a₀, b₀)` and its gcd `g > 0`.
  let a0 := s₁.a * s₂.a + d * s₁.b * s₂.b
  let b0 := s₁.a * s₂.b + s₁.b * s₂.a
  let g : ℤ := (Int.gcd a0 b0 : ℤ)
  have ha0 : 0 < a0 :=
    add_pos_of_pos_of_nonneg (mul_pos s₁.a_pos s₂.a_pos)
      (mul_nonneg (mul_nonneg hd s₁.b_pos.le) s₂.b_pos.le)
  have hb0 : 0 < b0 := add_pos (mul_pos s₁.a_pos s₂.b_pos) (mul_pos s₁.b_pos s₂.a_pos)
  have hgcd : 0 < Int.gcd a0 b0 := Int.gcd_pos_of_ne_zero_left b0 ha0.ne'
  have hg : 0 < g := Int.natCast_pos.mpr hgcd
  have hga := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := a0) (b := b0))
  have hgb := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := a0) (b := b0))
  -- Step 2: verify `g ^ 2 ∣ s₁.k * s₂.k` and primitive coprimality after dividing by `g`.
  have hsq_id : g ^ 2 * ((a0 / g) ^ 2 - d * (b0 / g) ^ 2) = s₁.k * s₂.k := by
    rw [show g ^ 2 * ((a0 / g) ^ 2 - d * (b0 / g) ^ 2) =
      (g * (a0 / g)) ^ 2 - d * (g * (b0 / g)) ^ 2 by ring, hga, hgb]
    dsimp [a0, b0]
    rw [← s₁.norm_eq, ← s₂.norm_eq]
    exact (brahmagupta_bhaskara_identity ..).symm
  have hgk : g ^ 2 * (s₁.k * s₂.k / g ^ 2) = s₁.k * s₂.k := Int.mul_ediv_cancel' ⟨_, hsq_id.symm⟩
  have hcop : IsCoprime (a0 / g) (b0 / g) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hm := Int.gcd_mul_left g (a0 / g) (b0 / g)
    rw [hga, hgb, Int.natAbs_natCast] at hm
    exact (Nat.mul_left_cancel hgcd ((mul_one (Int.gcd a0 b0)).trans hm)).symm
  -- Step 3: assemble the reduced primitive state `(a0 / g, b0 / g, s₁.k * s₂.k / g ^ 2)`.
  ⟨a0 / g, b0 / g, s₁.k * s₂.k / g ^ 2, by nlinarith, by nlinarith,
    fun h0 ↦ by rw [h0, mul_zero] at hgk; exact mul_ne_zero s₁.k_ne_zero s₂.k_ne_zero hgk.symm,
    hcop, mul_left_cancel₀ (pow_ne_zero 2 hg.ne') (hsq_id.trans hgk.symm)⟩

/-- When `s₁.k` and `s₂.k` are coprime, general composition agrees with `composeCoprime`. -/
theorem compose_eq_composeCoprime {d : ℤ} (hd : 0 ≤ d) (s₁ s₂ : ChakravalaState d)
    (hcop : IsCoprime s₁.k s₂.k) : compose hd s₁ s₂ = composeCoprime hd s₁ s₂ hcop := by
  have hg1 : Int.gcd (s₁.a * s₂.a + d * s₁.b * s₂.b) (s₁.a * s₂.b + s₁.b * s₂.a) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (composeCoprime hd s₁ s₂ hcop).coprime
  apply ext_coords <;> dsimp [compose, composeCoprime] <;> rw [hg1, Nat.cast_one, Int.ediv_one]

end ChakravalaState

/-- **Bhāskara's lemma (`k = 1`)**: extracts a positive nontrivial `Pell.Solution₁ d`. -/
theorem bhaskara_solution_of_norm_one {d : ℤ} (hd : 0 < d) (s : ChakravalaState d)
    (hk : s.k = 1) : ∃ u : Solution₁ d, 1 < u.x ∧ 0 < u.y ∧ u.x = s.a ∧ u.y = s.b :=
  ⟨Solution₁.mk s.a s.b (s.norm_eq.trans hk), by
    rw [Solution₁.x_mk]
    exact one_lt_of_sq_sub_mul_sq_eq_one hd s.a_pos s.b_pos (s.norm_eq.trans hk),
    s.b_pos, rfl, rfl⟩

/-- **Bhāskara's lemma (`k = -1`)**: squares `(a, b)` to `(a ^ 2 + d * b ^ 2, 2 * a * b)`. -/
theorem bhaskara_solution_of_norm_neg_one {d : ℤ} (hd : 0 < d) (s : ChakravalaState d)
    (hk : s.k = -1) : ∃ u : Solution₁ d, 1 < u.x ∧ 0 < u.y ∧
      u.x = s.a ^ 2 + d * s.b ^ 2 ∧ u.y = 2 * s.a * s.b :=
  ⟨Solution₁.mk (s.a ^ 2 + d * s.b ^ 2) (2 * s.a * s.b) (by
      rw [show (s.a ^ 2 + d * s.b ^ 2) ^ 2 - d * (2 * s.a * s.b) ^ 2 =
        (s.a ^ 2 - d * s.b ^ 2) ^ 2 by ring, s.norm_eq.trans hk]
      norm_num),
    by rw [Solution₁.x_mk]; nlinarith [hd, s.a_pos, s.b_pos],
    by rw [Solution₁.y_mk]; nlinarith [s.a_pos, s.b_pos], rfl, rfl⟩

/-- **Bhāskara's lemma (`|k| = 2`)**: yields `u : Pell.Solution₁ d` with
`2 * u.x = a ^ 2 + d * b ^ 2` and `u.y = a * b`. -/
theorem bhaskara_solution_of_abs_norm_eq_two {d : ℤ} (hd : 0 < d) (s : ChakravalaState d)
    (hk : |s.k| = 2) : ∃ u : Solution₁ d, 1 < u.x ∧ 0 < u.y ∧
      2 * u.x = s.a ^ 2 + d * s.b ^ 2 ∧ u.y = s.a * s.b := by
  have h2dvd : (2 : ℤ) ∣ s.a ^ 2 + d * s.b ^ 2 := by
    rw [show s.a ^ 2 + d * s.b ^ 2 = s.k + 2 * (d * s.b ^ 2) by rw [← s.norm_eq]; ring]
    rcases (abs_eq (by norm_num)).mp hk with h | h <;> rw [h]
    exacts [⟨1 + d * s.b ^ 2, by ring⟩, ⟨-1 + d * s.b ^ 2, by ring⟩]
  set x := (s.a ^ 2 + d * s.b ^ 2) / 2
  set y := s.a * s.b
  have hx2 := Int.mul_ediv_cancel' h2dvd
  have hprop4 : 4 * (x ^ 2 - d * y ^ 2) = 4 := by
    rw [show 4 * (x ^ 2 - d * y ^ 2) = (2 * x) ^ 2 - d * (2 * (s.a * s.b)) ^ 2 by dsimp [y]; ring,
      hx2, show (s.a ^ 2 + d * s.b ^ 2) ^ 2 - d * (2 * (s.a * s.b)) ^ 2 =
        (s.a ^ 2 - d * s.b ^ 2) ^ 2 by ring, s.norm_eq, ← sq_abs, hk]
    norm_num
  have hx_pos : 0 < x := by nlinarith [hd, s.a_pos, s.b_pos]
  have hy_pos : 0 < y := mul_pos s.a_pos s.b_pos
  have hprop : x ^ 2 - d * y ^ 2 = 1 := by omega
  exact ⟨Solution₁.mk x y hprop,
    by rw [Solution₁.x_mk]; exact one_lt_of_sq_sub_mul_sq_eq_one hd hx_pos hy_pos hprop,
    by rw [Solution₁.y_mk]; exact hy_pos,
    by rw [Solution₁.x_mk]; exact hx2, rfl⟩

/-- **Bhāskara's lemma (`k = -4`, odd `a`)**: yields a negative Pell solution
`(a * (a ^ 2 + 3) / 2, b * (a ^ 2 + 1) / 2)`. -/
theorem bhaskara_neg_solution_of_norm_neg_four_odd {d : ℤ} (hd : 0 < d) (s : ChakravalaState d)
    (hk : s.k = -4) (ha_odd : Odd s.a) : ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 - d * y ^ 2 = -1 ∧
      2 * x = s.a * (s.a ^ 2 + 3) ∧ 2 * y = s.b * (s.a ^ 2 + 1) := by
  have hdb_pos : 0 < d * s.b ^ 2 := mul_pos hd (sq_pos_of_pos s.b_pos)
  obtain ⟨t, ht⟩ := ha_odd
  set x := s.a * (s.a ^ 2 + 3) / 2
  set y := s.b * (s.a ^ 2 + 1) / 2
  have hx2 := Int.mul_ediv_cancel'
    (⟨(2 * t + 1) * (2 * t ^ 2 + 2 * t + 2), by rw [ht]; ring⟩ : (2 : ℤ) ∣ s.a * (s.a ^ 2 + 3))
  have hy2 := Int.mul_ediv_cancel'
    (⟨s.b * (2 * t ^ 2 + 2 * t + 1), by rw [ht]; ring⟩ : (2 : ℤ) ∣ s.b * (s.a ^ 2 + 1))
  have h4 : 4 * (x ^ 2 - d * y ^ 2) = -4 := by
    have hdb : d * s.b ^ 2 = s.a ^ 2 + 4 := by linarith [s.norm_eq]
    rw [show 4 * (x ^ 2 - d * y ^ 2) = (2 * x) ^ 2 - d * (2 * y) ^ 2 by ring, hx2, hy2,
      show (s.a * (s.a ^ 2 + 3)) ^ 2 - d * (s.b * (s.a ^ 2 + 1)) ^ 2 =
        s.a ^ 2 * (s.a ^ 2 + 3) ^ 2 - d * s.b ^ 2 * (s.a ^ 2 + 1) ^ 2 by ring, hdb]
    ring
  exact ⟨x, y, by nlinarith [s.a_pos, hdb_pos], by nlinarith [s.b_pos], by omega, hx2, hy2⟩

/-- **Bhāskara's lemma (`|k| = 4`)**: every `ChakravalaState d` (`0 < d`) with `|s.k| = 4` yields
a positive nontrivial Pell solution `u : Pell.Solution₁ d` with `1 < u.x ∧ 0 < u.y`. -/
theorem bhaskara_solution_of_abs_norm_eq_four {d : ℤ} (hd : 0 < d) (s : ChakravalaState d)
    (hk : |s.k| = 4) : ∃ u : Solution₁ d, 1 < u.x ∧ 0 < u.y := by
  have ha := s.a_pos
  have hb := s.b_pos
  rcases Int.even_or_odd s.a with ⟨a₁, ha₁⟩ | ha_odd
  · -- Step 1: when `a` is even, divide the Bhāskara square by `(4, 2)` directly.
    have h4a : (4 : ℤ) ∣ s.a ^ 2 + d * s.b ^ 2 := by
      rw [show s.a ^ 2 + d * s.b ^ 2 = 2 * s.a ^ 2 - s.k by linarith [s.norm_eq], ha₁]
      rcases (abs_eq (by norm_num)).mp hk with h | h <;> rw [h]
      exacts [⟨2 * a₁ ^ 2 - 1, by ring⟩, ⟨2 * a₁ ^ 2 + 1, by ring⟩]
    set x := (s.a ^ 2 + d * s.b ^ 2) / 4
    set y := s.a * s.b / 2
    have hx4 := Int.mul_ediv_cancel' h4a
    have hy2 := Int.mul_ediv_cancel' (⟨a₁ * s.b, by rw [ha₁]; ring⟩ : (2 : ℤ) ∣ s.a * s.b)
    have hprop16 : 16 * (x ^ 2 - d * y ^ 2) = 16 := by
      rw [show 16 * (x ^ 2 - d * y ^ 2) = (4 * x) ^ 2 - 4 * d * (2 * y) ^ 2 by ring, hx4, hy2,
        show (s.a ^ 2 + d * s.b ^ 2) ^ 2 - 4 * d * (s.a * s.b) ^ 2 =
          (s.a ^ 2 - d * s.b ^ 2) ^ 2 by ring, s.norm_eq, ← sq_abs, hk]
      norm_num
    have hy_pos : 0 < y := by nlinarith
    have hx_pos : 0 < x := by nlinarith
    have hprop : x ^ 2 - d * y ^ 2 = 1 := by omega
    exact ⟨Solution₁.mk x y hprop,
      by rw [Solution₁.x_mk]; exact one_lt_of_sq_sub_mul_sq_eq_one hd hx_pos hy_pos hprop,
      by rw [Solution₁.y_mk]; exact hy_pos⟩
  · rcases (abs_eq (by norm_num)).mp hk with hk4 | hk4
    · -- Step 2: when `a` is odd and `k = 4`, `(a(a^2 - 3)/2, b(a^2 - 1)/2)` solves Pell.
      obtain ⟨t, ht⟩ := ha_odd
      have ha_ge3 : 3 ≤ s.a := by
        by_contra h
        have h1 : s.a = 1 := by omega
        have hn := s.norm_eq
        rw [h1, hk4] at hn
        nlinarith
      set x := s.a * (s.a ^ 2 - 3) / 2
      set y := s.b * (s.a ^ 2 - 1) / 2
      have hx2 := Int.mul_ediv_cancel'
        (⟨(2 * t + 1) * (2 * t ^ 2 + 2 * t - 1), by rw [ht]; ring⟩ :
          (2 : ℤ) ∣ s.a * (s.a ^ 2 - 3))
      have hy2 := Int.mul_ediv_cancel'
        (⟨s.b * (2 * t ^ 2 + 2 * t), by rw [ht]; ring⟩ : (2 : ℤ) ∣ s.b * (s.a ^ 2 - 1))
      have h4 : 4 * (x ^ 2 - d * y ^ 2) = 4 := by
        have hdb : d * s.b ^ 2 = s.a ^ 2 - 4 := by linarith [s.norm_eq]
        rw [show 4 * (x ^ 2 - d * y ^ 2) = (2 * x) ^ 2 - d * (2 * y) ^ 2 by ring, hx2, hy2,
          show (s.a * (s.a ^ 2 - 3)) ^ 2 - d * (s.b * (s.a ^ 2 - 1)) ^ 2 =
            s.a ^ 2 * (s.a ^ 2 - 3) ^ 2 - d * s.b ^ 2 * (s.a ^ 2 - 1) ^ 2 by ring, hdb]
        ring
      exact ⟨Solution₁.mk x y (by omega),
        by rw [Solution₁.x_mk]; nlinarith [show (1 : ℤ) < s.a ^ 2 by nlinarith],
        by rw [Solution₁.y_mk]; nlinarith [show (1 : ℤ) < s.a ^ 2 by nlinarith]⟩
    · -- Step 3: when `a` is odd and `k = -4`, square the norm-`-1` cubing solution.
      obtain ⟨x₀, y₀, hx₀, hy₀, hneg, -, -⟩ :=
        bhaskara_neg_solution_of_norm_neg_four_odd hd s hk4 ha_odd
      exact ⟨Solution₁.mk (x₀ ^ 2 + d * y₀ ^ 2) (2 * x₀ * y₀) (by
          rw [show (x₀ ^ 2 + d * y₀ ^ 2) ^ 2 - d * (2 * x₀ * y₀) ^ 2 =
            (x₀ ^ 2 - d * y₀ ^ 2) ^ 2 by ring, hneg]
          norm_num),
        by rw [Solution₁.x_mk]; nlinarith, by rw [Solution₁.y_mk]; nlinarith⟩

/-! ### Section 2: Chakravala Multiplier, Step, Initialization, and Termination -/

/-- Minimal-norm Chakravala multiplier `m > 0` satisfying `|k| ∣ a + b * m` and minimizing
`|m ^ 2 - d|` (breaking ties toward smaller `m`). -/
@[expose] def chakravalaMultiplier (d a b k : ℤ) : ℤ :=
  let K := |k|
  if K = 0 then 1 else
  let r₀ := ((-a) * Int.gcdA b K) % K
  let m₀ := if r₀ = 0 then K else r₀
  if d ≤ 0 then m₀ else
  let s : ℤ := (Nat.sqrt d.toNat : ℤ)
  if s < m₀ then m₀ else
  let m₁ := m₀ + ((s - m₀) / K) * K
  let m₂ := m₁ + K
  if |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d| then m₁ else m₂

/-- Definitional unfolding of `chakravalaMultiplier`. -/
theorem chakravalaMultiplier_def (d a b k : ℤ) : chakravalaMultiplier d a b k =
    let K := |k|
    if K = 0 then 1 else
    let r₀ := ((-a) * Int.gcdA b K) % K
    let m₀ := if r₀ = 0 then K else r₀
    if d ≤ 0 then m₀ else
    let s : ℤ := (Nat.sqrt d.toNat : ℤ)
    if s < m₀ then m₀ else
    let m₁ := m₀ + ((s - m₀) / K) * K
    let m₂ := m₁ + K
    if |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d| then m₁ else m₂ := rfl

private lemma chakravalaMultiplier_eq_of_pos {d : ℤ} (hd : 0 < d) (st : ChakravalaState d) :
    let K := |st.k|
    let r₀ := ((-st.a) * Int.gcdA st.b K) % K
    let m₀ := if r₀ = 0 then K else r₀
    let s : ℤ := (Nat.sqrt d.toNat : ℤ)
    let m₁ := m₀ + ((s - m₀) / K) * K
    let m₂ := m₁ + K
    chakravalaMultiplier d st.a st.b st.k =
      if s < m₀ then m₀ else if |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d| then m₁ else m₂ := by
  rw [chakravalaMultiplier_def]
  dsimp only
  rw [ite_eq_right (abs_pos.mpr st.k_ne_zero).ne', ite_eq_right (not_le.mpr hd)]

private lemma chakravalaMultiplier_base_props {d : ℤ} (st : ChakravalaState d) :
    let K := |st.k|
    let r₀ := ((-st.a) * Int.gcdA st.b K) % K
    let m₀ := if r₀ = 0 then K else r₀
    0 < K ∧ 1 ≤ m₀ ∧ m₀ ≤ K ∧ K ∣ st.a + st.b * m₀ ∧
      ∀ m' : ℤ, K ∣ st.a + st.b * m' → ∃ t : ℤ, m' = m₀ + t * K := by
  set K := |st.k|
  have hK : 0 < K := abs_pos.mpr st.k_ne_zero
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  have hr₀_nn := Int.emod_nonneg ((-st.a) * Int.gcdA st.b K) hK.ne'
  have hr₀_lt := Int.emod_lt_of_pos ((-st.a) * Int.gcdA st.b K) hK
  have hcop := coprime_int_of_sq_sub_mul_sq st.coprime st.norm_eq
  have hbez : st.b * Int.gcdA st.b K + K * Int.gcdB st.b K = 1 := by
    rw [← (by exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop : (Int.gcd st.b K : ℤ) = 1)]
    exact (Int.gcd_eq_gcd_ab st.b K).symm
  have hdvd_r₀ : K ∣ st.a + st.b * r₀ := ⟨st.a * Int.gcdB st.b K - st.b * (((-st.a) *
      Int.gcdA st.b K) / K), by linear_combination -st.a * hbez +
    st.b * Int.mul_ediv_add_emod ((-st.a) * Int.gcdA st.b K) K⟩
  have hdvd_m₀ : K ∣ st.a + st.b * m₀ := by
    dsimp [m₀]
    split_ifs with hr0
    · obtain ⟨c, hc⟩ := hdvd_r₀
      rw [hr0, mul_zero, add_zero] at hc
      exact ⟨c + st.b, by linarith⟩
    · exact hdvd_r₀
  refine ⟨hK, (by split_ifs <;> omega), (by split_ifs; exacts [le_rfl, hr₀_lt.le]), hdvd_m₀, ?_⟩
  intro m' hm'
  obtain ⟨t, ht⟩ := hcop.symm.dvd_of_dvd_mul_left (by
    rw [show st.b * (m' - m₀) = (st.a + st.b * m') - (st.a + st.b * m₀) by ring]
    exact dvd_sub hm' hdvd_m₀)
  exact ⟨t, by linarith⟩

private lemma chakravalaMultiplier_bracket {d : ℤ} (hd : 0 < d) (st : ChakravalaState d) :
    let K := |st.k|
    let r₀ := ((-st.a) * Int.gcdA st.b K) % K
    let m₀ := if r₀ = 0 then K else r₀
    let s : ℤ := (Nat.sqrt d.toNat : ℤ)
    let q := (s - m₀) / K
    let m₁ := m₀ + q * K
    let m₂ := m₁ + K
    s ^ 2 ≤ d ∧ d < (s + 1) ^ 2 ∧
      (m₀ ≤ s → 0 ≤ q ∧ 0 ≤ m₁ ∧ m₁ ^ 2 ≤ d ∧ d < m₂ ^ 2) := by
  have hK : 0 < |st.k| := abs_pos.mpr st.k_ne_zero
  set s : ℤ := (Nat.sqrt d.toNat : ℤ)
  have hs_le : s ^ 2 ≤ d := by
    dsimp [s]
    rw [← Int.toNat_of_nonneg hd.le, sq]
    exact_mod_cast Nat.sqrt_le d.toNat
  have hs_lt : d < (s + 1) ^ 2 := by
    dsimp [s]
    rw [← Int.toNat_of_nonneg hd.le, sq]
    exact_mod_cast Nat.lt_succ_sqrt d.toNat
  refine ⟨hs_le, hs_lt, fun hm₀_le ↦ ?_⟩
  set K := |st.k|
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  set q := (s - m₀) / K
  have hq : 0 ≤ q := Int.ediv_nonneg (by omega) hK.le
  have := Int.mul_ediv_add_emod (s - m₀) K
  have := Int.emod_nonneg (s - m₀) hK.ne'
  have := Int.emod_lt_of_pos (s - m₀) hK
  have := Int.emod_nonneg ((-st.a) * Int.gcdA st.b K) hK.ne'
  have hm₀_nn : 0 ≤ m₀ := by dsimp [m₀]; split_ifs <;> omega
  have hm₁_nn : 0 ≤ m₀ + q * K := by nlinarith
  exact ⟨hq, hm₁_nn, le_trans (by nlinarith) hs_le, lt_of_lt_of_le hs_lt (by nlinarith)⟩

/-- For any `ChakravalaState d`, `m = chakravalaMultiplier d st.a st.b st.k` is positive and
satisfies `|st.k| ∣ st.a + st.b * m`. -/
theorem chakravalaMultiplier_pos_and_dvd {d : ℤ} (st : ChakravalaState d) :
    0 < chakravalaMultiplier d st.a st.b st.k ∧
      |st.k| ∣ st.a + st.b * chakravalaMultiplier d st.a st.b st.k := by
  obtain ⟨hK, hm₀_ge1, _, hdvd_m₀, _⟩ := chakravalaMultiplier_base_props st
  set K := |st.k|
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  set q := ((Nat.sqrt d.toNat : ℤ) - m₀) / K
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans_le hm₀_ge1
  rw [chakravalaMultiplier_def]
  dsimp only
  rw [ite_eq_right hK.ne']
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    exact ⟨hm₀_pos, hdvd_m₀⟩
  · rw [ite_eq_right hd]
    by_cases hsm : (Nat.sqrt d.toNat : ℤ) < m₀
    · rw [ite_eq_left hsm]
      exact ⟨hm₀_pos, hdvd_m₀⟩
    · rw [ite_eq_right hsm]
      have hq : 0 ≤ q := Int.ediv_nonneg (by omega) hK.le
      obtain ⟨c, hc⟩ := hdvd_m₀
      by_cases hcmp : |(m₀ + q * K) ^ 2 - d| ≤ |(m₀ + q * K + K) ^ 2 - d|
      · rw [ite_eq_left hcmp]
        exact ⟨by nlinarith, ⟨c + st.b * q, by linear_combination hc⟩⟩
      · rw [ite_eq_right hcmp]
        exact ⟨by nlinarith, ⟨c + st.b * (q + 1), by linear_combination hc⟩⟩

/-- Minimality of `m = chakravalaMultiplier d st.a st.b st.k` among `m' > 0` with
`|st.k| ∣ st.a + st.b * m'`. -/
theorem chakravalaMultiplier_minimality {d : ℤ} (hd : 0 < d) (st : ChakravalaState d)
    {m' : ℤ} (hm' : 0 < m') (hdvd : |st.k| ∣ st.a + st.b * m') :
    |chakravalaMultiplier d st.a st.b st.k ^ 2 - d| ≤ |m' ^ 2 - d| := by
  obtain ⟨hK, _, hm₀_le, _, hrep⟩ := chakravalaMultiplier_base_props st
  obtain ⟨t, rfl⟩ := hrep m' hdvd
  set K := |st.k|
  set s : ℤ := (Nat.sqrt d.toNat : ℤ)
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  have ht_nn : 0 ≤ t := by
    by_contra hlt
    have : t ≤ -1 := by omega
    nlinarith [hm₀_le, hK]
  obtain ⟨-, hs_lt, hbr⟩ := chakravalaMultiplier_bracket hd st
  rw [chakravalaMultiplier_eq_of_pos hd st]
  by_cases hsm : s < m₀
  · rw [ite_eq_left hsm]
    change |m₀ ^ 2 - d| ≤ |(m₀ + t * K) ^ 2 - d|
    have := Int.natCast_nonneg (Nat.sqrt d.toNat)
    have := mul_nonneg ht_nn hK.le
    rw [abs_of_pos (by nlinarith [hs_lt]), abs_of_pos (by nlinarith [hs_lt])]
    nlinarith
  · rw [ite_eq_right hsm]
    set q := (s - m₀) / K
    set m₁ := m₀ + q * K
    set m₂ := m₁ + K
    change |(if |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d| then m₁ else m₂) ^ 2 - d| ≤ |(m₀ + t * K) ^ 2 - d|
    obtain ⟨_, _, hm₁_sq, hm₂_sq⟩ := hbr (not_lt.mp hsm)
    have hmin_bound : min |m₁ ^ 2 - d| |m₂ ^ 2 - d| ≤ |(m₀ + t * K) ^ 2 - d| := by
      rcases le_or_gt t q with htq | hqt
      · have hsq := pow_le_pow_left₀ hm'.le (by nlinarith : m₀ + t * K ≤ m₁) 2
        exact (min_le_left _ _).trans
          (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      · have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ m₂)
          (by nlinarith [show q + 1 ≤ t by omega] : m₂ ≤ m₀ + t * K) 2
        exact (min_le_right _ _).trans
          (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
    split_ifs with hcmp
    · exact hmin_bound.trans' (le_min le_rfl hcmp)
    · exact hmin_bound.trans' (le_min (le_of_not_ge hcmp) le_rfl)

/-- Divisibility along a Chakravala step: `|k| ∣ a * m + d * b` and `k ∣ m ^ 2 - d`. -/
theorem chakravalaMultiplier_dvd_mul_add_and_sq_sub {d : ℤ} (st : ChakravalaState d) :
    let m := chakravalaMultiplier d st.a st.b st.k
    |st.k| ∣ st.a * m + d * st.b ∧ st.k ∣ m ^ 2 - d := by
  set m := chakravalaMultiplier d st.a st.b st.k
  have hm_dvd := (chakravalaMultiplier_pos_and_dvd st).2
  have hdvd_am : |st.k| ∣ st.a * m + d * st.b :=
    (coprime_int_of_sq_sub_mul_sq st.coprime st.norm_eq).symm.dvd_of_dvd_mul_right (by
      rw [show (st.a * m + d * st.b) * st.b = st.a * (st.a + st.b * m) - st.k by
        linear_combination -st.norm_eq]
      exact dvd_sub (dvd_mul_of_dvd_right hm_dvd st.a) (abs_dvd_self st.k))
  obtain ⟨u, v, huv⟩ := st.coprime
  refine ⟨hdvd_am, (self_dvd_abs st.k).trans ?_⟩
  rw [show m ^ 2 - d = u * (st.a * (m ^ 2 - d)) + v * (st.b * (m ^ 2 - d)) by
      linear_combination -(m ^ 2 - d) * huv,
    show st.a * (m ^ 2 - d) = m * (st.a * m + d * st.b) - d * (st.a + st.b * m) by ring,
    show st.b * (m ^ 2 - d) = m * (st.a + st.b * m) - (st.a * m + d * st.b) by ring]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hdvd_am m)
    (dvd_mul_of_dvd_right hm_dvd d)) u)
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hm_dvd m) hdvd_am) v)

/-- Single Chakravala reduction step advancing `(a, b, k)` via `m = chakravalaMultiplier`. -/
@[expose] def chakravalaStep (d : ℤ) (st : ChakravalaState d) : ChakravalaState d :=
  let m := chakravalaMultiplier d st.a st.b st.k
  let K := |st.k|
  let a' := (st.a * m + d * st.b) / K
  let b' := (st.a + st.b * m) / K
  let k' := (m ^ 2 - d) / st.k
  if h : 0 < a' ∧ 0 < b' ∧ k' ≠ 0 ∧ Int.gcd a' b' = 1 ∧ a' ^ 2 - d * b' ^ 2 = k' then
    ⟨a', b', k', h.1, h.2.1, h.2.2.1, Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.1, h.2.2.2.2⟩
  else st

/-- Definitional unfolding of `chakravalaStep`. -/
theorem chakravalaStep_def (d : ℤ) (st : ChakravalaState d) : chakravalaStep d st =
    let m := chakravalaMultiplier d st.a st.b st.k
    let K := |st.k|
    let a' := (st.a * m + d * st.b) / K
    let b' := (st.a + st.b * m) / K
    let k' := (m ^ 2 - d) / st.k
    if h : 0 < a' ∧ 0 < b' ∧ k' ≠ 0 ∧ Int.gcd a' b' = 1 ∧ a' ^ 2 - d * b' ^ 2 = k' then
      ⟨a', b', k', h.1, h.2.1, h.2.2.1, Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.1, h.2.2.2.2⟩
    else st := rfl

private lemma chakravalaStep_valid {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) :
    let m := chakravalaMultiplier d st.a st.b st.k
    let K := |st.k|
    let a' := (st.a * m + d * st.b) / K
    let b' := (st.a + st.b * m) / K
    let k' := (m ^ 2 - d) / st.k
    0 < a' ∧ 0 < b' ∧ k' ≠ 0 ∧ Int.gcd a' b' = 1 ∧ a' ^ 2 - d * b' ^ 2 = k' ∧
      st.a * b' - st.b * a' = if 0 < st.k then 1 else -1 := by
  -- Step 1: clear denominators using exact divisibility along the step.
  set m := chakravalaMultiplier d st.a st.b st.k
  set K := |st.k|
  set a' := (st.a * m + d * st.b) / K
  set b' := (st.a + st.b * m) / K
  set k' := (m ^ 2 - d) / st.k
  have hK : 0 < K := abs_pos.mpr st.k_ne_zero
  obtain ⟨hm_pos, hm_dvd_b⟩ := chakravalaMultiplier_pos_and_dvd st
  obtain ⟨hm_dvd_a, hk_dvd_k'⟩ := chakravalaMultiplier_dvd_mul_add_and_sq_sub st
  have hKa' := Int.mul_ediv_cancel' hm_dvd_a
  have hKb' := Int.mul_ediv_cancel' hm_dvd_b
  have hkk' := Int.mul_ediv_cancel' hk_dvd_k'
  -- Step 2: compute the unimodular determinant `a * b' - b * a' = ±1`.
  have hdet_mul : K * (st.a * b' - st.b * a') = st.k := by
    rw [show K * (st.a * b' - st.b * a') = st.a * (K * b') - st.b * (K * a') by ring,
      hKb', hKa', ← st.norm_eq]
    ring
  have hdet : st.a * b' - st.b * a' = if 0 < st.k then 1 else -1 := by
    dsimp only [K] at hdet_mul
    split_ifs with hkp
    · rw [abs_of_pos hkp] at hdet_mul
      exact mul_left_cancel₀ st.k_ne_zero (hdet_mul.trans (by ring))
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hkp) st.k_ne_zero)] at hdet_mul
      exact mul_left_cancel₀ (neg_ne_zero.mpr st.k_ne_zero) (hdet_mul.trans (by ring))
  -- Step 3: deduce positivity, nonvanishing, coprimality, and the reduced norm equation.
  refine ⟨by nlinarith [hd, st.a_pos, st.b_pos, hm_pos], by nlinarith [st.a_pos, st.b_pos],
    fun h0 ↦ by
      have h0' : (m ^ 2 - d) / st.k = 0 := h0
      rw [h0', mul_zero] at hkk'
      exact hns ⟨m, by linear_combination hkk'⟩,
    Int.isCoprime_iff_gcd_eq_one.mp (if hkp : 0 < st.k then
      ⟨-st.b, st.a, by simp only [hkp, ↓reduceIte] at hdet; linear_combination hdet⟩
    else ⟨st.b, -st.a, by simp only [hkp, ↓reduceIte] at hdet; linear_combination -hdet⟩),
    mul_left_cancel₀ (pow_ne_zero 2 hK.ne') (by
      rw [show K ^ 2 * (a' ^ 2 - d * b' ^ 2) = (K * a') ^ 2 - d * (K * b') ^ 2 by ring,
        hKa', hKb', show K ^ 2 * k' = st.k * (st.k * k') by rw [sq_abs]; ring,
        hkk', ← st.norm_eq]
      ring),
    hdet⟩

/-- Exact coordinate equations for `chakravalaStep d st` when `0 < d` and `¬ IsSquare d`. -/
theorem chakravalaStep_coords {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (st : ChakravalaState d) :
    let m := chakravalaMultiplier d st.a st.b st.k
    (chakravalaStep d st).a = (st.a * m + d * st.b) / |st.k| ∧
      (chakravalaStep d st).b = (st.a + st.b * m) / |st.k| ∧
      (chakravalaStep d st).k = (m ^ 2 - d) / st.k ∧
      st.a * (chakravalaStep d st).b - st.b * (chakravalaStep d st).a =
        if 0 < st.k then 1 else -1 := by
  obtain ⟨h1, h2, h3, h4, h5, hdet⟩ := chakravalaStep_valid hd hns st
  rw [show chakravalaStep d st = ⟨_, _, _, h1, h2, h3, Int.isCoprime_iff_gcd_eq_one.mpr h4, h5⟩
    by rw [chakravalaStep_def, dite_eq_left ⟨h1, h2, h3, h4, h5⟩]]
  exact ⟨rfl, rfl, rfl, hdet⟩

/-- Unimodular determinant across `chakravalaStep d st` (`0 < d`, `¬ IsSquare d`). -/
theorem chakravalaStep_det {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (st : ChakravalaState d) :
    st.a * (chakravalaStep d st).b - st.b * (chakravalaStep d st).a =
      if 0 < st.k then 1 else -1 :=
  (chakravalaStep_coords hd hns st).2.2.2

/-- **Norm descent above `√d`**: if `|st.k| ^ 2 > d`, then `|(chakravalaStep d st).k| < |st.k|`.
-/
theorem chakravalaStep_norm_descent {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) (hbig : d < |st.k| ^ 2) : |(chakravalaStep d st).k| < |st.k| := by
  obtain ⟨hK, _, _, hdvd_m₀, _⟩ := chakravalaMultiplier_base_props st
  set K := |st.k|
  set m := chakravalaMultiplier d st.a st.b st.k
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  have hm₀_sq : |m₀ ^ 2 - d| < K ^ 2 := by
    rcases le_or_gt (m₀ ^ 2) d with hle | hgt
    · rw [abs_of_nonpos (by linarith)]
      nlinarith [show 1 ≤ m₀ ^ 2 by nlinarith]
    · rw [abs_of_pos (by linarith)]
      nlinarith [show m₀ ^ 2 ≤ K ^ 2 by nlinarith]
  have hm_sq := (chakravalaMultiplier_minimality hd st (by omega) hdvd_m₀).trans_lt hm₀_sq
  have hkk' : st.k * (chakravalaStep d st).k = m ^ 2 - d := by
    rw [(chakravalaStep_coords hd hns st).2.2.1]
    exact Int.mul_ediv_cancel' (chakravalaMultiplier_dvd_mul_add_and_sq_sub st).2
  have : K * |(chakravalaStep d st).k| < K * K := by
    rw [← abs_mul, hkk', ← sq]
    exact hm_sq
  nlinarith

/-- Auxiliary Diophantine bound: any positive pair `(a', b')` with `a' ^ 2 - d * b' ^ 2 = k'`
and `0 < |k'| ^ 2 < d` satisfies `|(a' : ℝ) / b' - Real.sqrt d| < 1 / (2 * (b' : ℝ) ^ 2)`. -/
theorem abs_div_sub_sqrt_lt_of_small_norm {d a' b' k' : ℤ} (hd : 0 < d) (ha' : 0 < a')
    (hb' : 0 < b') (hk' : k' ≠ 0) (hk'_sq : |k'| ^ 2 < d) (hnorm : a' ^ 2 - d * b' ^ 2 = k') :
    |(a' : ℝ) / b' - Real.sqrt d| < 1 / (2 * (b' : ℝ) ^ 2) := by
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have ha'R : (0 : ℝ) < a' := Int.cast_pos.mpr ha'
  have hbR : (0 : ℝ) < b' := Int.cast_pos.mpr hb'
  have hsq_d : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hdR.le
  set K' := |k'|
  have hK'R : (0 : ℝ) < K' := by exact_mod_cast Int.one_le_abs hk'
  have hK'R_lt : (K' : ℝ) < Real.sqrt d := by
    rw [Real.lt_sqrt hK'R.le]
    exact_mod_cast hk'_sq
  -- Step 1: establish `2 * b' * |k'| < a' + b' * √d` by sign of `k'`.
  have hsum_gt : 2 * (b' : ℝ) * (K' : ℝ) < (a' : ℝ) + (b' : ℝ) * Real.sqrt d := by
    rcases lt_or_gt_of_ne hk' with hk_neg | hk_pos
    · have hK'_eq : K' = -k' := abs_of_neg hk_neg
      set r : ℤ := d - K' ^ 2
      have h2r_gt : K' + 1 ≤ 2 * r * b' ^ 2 := by
        by_contra hle
        have h2r : 2 * r * b' ^ 2 ≤ K' := by omega
        have ha'_sq : a' ^ 2 = (K' * b') ^ 2 + r * b' ^ 2 - K' := by
          linear_combination hnorm - b' ^ 2 * (by ring : d = K' ^ 2 + r) + hK'_eq
        have ha'_lt : a' < K' * b' :=
          lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith [h2r, ha'_sq])
        nlinarith [ha'_sq,
          show a' ^ 2 ≤ (K' * b' - 1) ^ 2 by nlinarith [show a' ≤ K' * b' - 1 by omega],
          show 1 ≤ r * b' ^ 2 by nlinarith, show 1 ≤ K' * (2 * b' - 1) by nlinarith]
      have h4b_lt : 4 * (b' : ℝ) ^ 2 * (K' : ℝ) + 1 < 4 * (b' : ℝ) ^ 2 * Real.sqrt d := by
        have hltZ : (4 * b' ^ 2 * K' + 1) ^ 2 < (4 * b' ^ 2) ^ 2 * d := by
          have hid : (4 * b' ^ 2) ^ 2 * d - (4 * b' ^ 2 * K' + 1) ^ 2 =
              8 * b' ^ 2 * (2 * r * b' ^ 2 - K') - 1 := by dsimp [r]; ring
          nlinarith [hid, h2r_gt]
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, hsq_d]
        exact_mod_cast hltZ
      rcases le_or_gt (2 * (K' : ℝ)) (Real.sqrt d) with hhalf | hhalf
      · nlinarith [ha'R, hbR, hhalf]
      · have hsq_cmp : ((b' : ℝ) * (2 * (K' : ℝ) - Real.sqrt d)) ^ 2 < (a' : ℝ) ^ 2 := by
          rw [show (a' : ℝ) ^ 2 = (d : ℝ) * (b' : ℝ) ^ 2 - (K' : ℝ) by
            exact_mod_cast (by linarith [hnorm, hK'_eq] : a' ^ 2 = d * b' ^ 2 - K')]
          nlinarith [mul_lt_mul_of_pos_left h4b_lt hK'R, hsq_d, hhalf]
        linarith [lt_of_pow_lt_pow_left₀ 2 ha'R.le hsq_cmp]
    · have hba_sq : ((b' : ℝ) * Real.sqrt d) ^ 2 < (a' : ℝ) ^ 2 := by
        rw [mul_pow, hsq_d]
        exact_mod_cast (show b' ^ 2 * d < a' ^ 2 by nlinarith [hnorm])
      nlinarith [lt_of_pow_lt_pow_left₀ 2 ha'R.le hba_sq, hbR, hK'R_lt]
  -- Step 2: rewrite `a' / b' - √d = k' / (b' * (a' + b' * √d))` and conclude.
  have hsum_pos : 0 < (a' : ℝ) + (b' : ℝ) * Real.sqrt d := by positivity
  rw [show (a' : ℝ) / b' - Real.sqrt d =
        (k' : ℝ) / ((b' : ℝ) * ((a' : ℝ) + (b' : ℝ) * Real.sqrt d)) by
      have hnormR : (a' : ℝ) ^ 2 - (d : ℝ) * (b' : ℝ) ^ 2 = (k' : ℝ) := by exact_mod_cast hnorm
      field_simp [hbR.ne', hsum_pos.ne']
      linear_combination hnormR - (b' : ℝ) ^ 2 * hsq_d,
    abs_div, abs_of_pos (mul_pos hbR hsum_pos),
    show |(k' : ℝ)| = (K' : ℝ) by exact_mod_cast (rfl : |k'| = K'),
    div_lt_div_iff₀ (mul_pos hbR hsum_pos) (by positivity)]
  nlinarith

private lemma chakravalaMultiplier_sq_sub_lt {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) (hsmall : |st.k| ^ 2 < d) :
    |(chakravalaMultiplier d st.a st.b st.k : ℝ) ^ 2 - d| < |st.k| * Real.sqrt d := by
  -- Step 1: set up the bracketing interval `m₁^2 ≤ d < m₂^2` with midpoint `M = m₁ + K/2`.
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd_pos
  have hsq_d : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hdR.le
  obtain ⟨hK, _, hm₀_le, _, _⟩ := chakravalaMultiplier_base_props st
  have hKR : (0 : ℝ) < |st.k| := Int.cast_pos.mpr hK
  set K := |st.k|
  set s : ℤ := (Nat.sqrt d.toNat : ℤ)
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  set q := (s - m₀) / K
  set m₁ := m₀ + q * K
  set m₂ := m₁ + K
  obtain ⟨-, hs_lt, hbr⟩ := chakravalaMultiplier_bracket hd_pos st
  have hK_le_s : K ≤ s := by
    by_contra hlt
    have : d < K ^ 2 :=
      lt_of_lt_of_le hs_lt (by nlinarith [Int.natCast_nonneg (Nat.sqrt d.toNat)])
    omega
  obtain ⟨_, hm₁_nn, hm₁Z_le, hm₂Z_gt⟩ := hbr (hm₀_le.trans hK_le_s)
  have hm₂R : (m₂ : ℝ) = m₁ + K := by exact_mod_cast (rfl : m₂ = m₁ + K)
  set M : ℝ := (m₁ : ℝ) + (K : ℝ) / 2
  have hm₂m₁ : (m₂ : ℝ) ^ 2 - m₁ ^ 2 = 2 * M * K := by rw [hm₂R]; dsimp [M]; ring
  rw [chakravalaMultiplier_eq_of_pos hd_pos st, ite_eq_right (not_lt.mpr (hm₀_le.trans hK_le_s))]
  -- Step 2: analyze both branches `m = m₁` and `m = m₂` via `M` vs `√d`.
  by_cases hcmp : |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d|
  · rw [ite_eq_left hcmp]
    rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)] at hcmp
    rw [abs_of_nonpos (by exact_mod_cast (by linarith : m₁ ^ 2 - d ≤ 0))]
    rcases lt_or_ge M (Real.sqrt d) with hM_lt | hM_ge
    · have : (d : ℝ) - m₁ ^ 2 ≤ m₂ ^ 2 - d := by exact_mod_cast (by linarith [hcmp])
      nlinarith [mul_lt_mul_of_pos_right hM_lt hKR]
    · have hm₁_lt : (m₁ : ℝ) < Real.sqrt d := lt_of_le_of_ne
        ((Real.le_sqrt (by exact_mod_cast hm₁_nn) hdR.le).mpr (by exact_mod_cast hm₁Z_le))
        fun h ↦ hns ⟨m₁, by exact_mod_cast (by rw [← hsq_d, ← h]; ring : (d : ℝ) = m₁ * m₁)⟩
      have h1 : (Real.sqrt d - m₁) * (Real.sqrt d + m₁) ≤ ((K : ℝ) / 2) * (Real.sqrt d + m₁) :=
        mul_le_mul_of_nonneg_right (by dsimp [M] at hM_ge; linarith) (by positivity)
      have h2 : ((K : ℝ) / 2) * (Real.sqrt d + m₁) < ((K : ℝ) / 2) * (2 * Real.sqrt d) :=
        mul_lt_mul_of_pos_left (by linarith) (half_pos hKR)
      nlinarith [hsq_d]
  · rw [ite_eq_right hcmp]
    have hnot := lt_of_not_ge hcmp
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)] at hnot
    have hcmpR : (m₂ : ℝ) ^ 2 - d < d - m₁ ^ 2 := by exact_mod_cast (by linarith [hnot])
    have hM_lt : M < Real.sqrt d := by
      have hid : (m₁ : ℝ) ^ 2 + m₂ ^ 2 = 2 * M ^ 2 + (K : ℝ) ^ 2 / 2 := by
        rw [hm₂R]; dsimp [M]; ring
      nlinarith [hsq_d, Real.sqrt_nonneg (d : ℝ)]
    rw [abs_of_pos (by exact_mod_cast (by linarith : 0 < m₂ ^ 2 - d))]
    exact (show (m₂ : ℝ) ^ 2 - d < M * K by linarith).trans
      ((mul_lt_mul_of_pos_right hM_lt hKR).trans_eq (mul_comm _ _))

private lemma chakravalaStep_k_sq_lt {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) (hsmall : |st.k| ^ 2 < d) : |(chakravalaStep d st).k| ^ 2 < d := by
  have hd_pos : 0 < d := by omega
  set K := |st.k|
  have hK : 0 < K := abs_pos.mpr st.k_ne_zero
  have hm_bound := chakravalaMultiplier_sq_sub_lt hd hns st hsmall
  have hkk' : st.k * (chakravalaStep d st).k = chakravalaMultiplier d st.a st.b st.k ^ 2 - d := by
    rw [(chakravalaStep_coords hd_pos hns st).2.2.1]
    exact Int.mul_ediv_cancel' (chakravalaMultiplier_dvd_mul_add_and_sq_sub st).2
  have hk'_abs_lt : (|(chakravalaStep d st).k| : ℝ) < Real.sqrt d := by
    have hmulR : (K : ℝ) * (|(chakravalaStep d st).k| : ℝ) =
        |(chakravalaMultiplier d st.a st.b st.k : ℝ) ^ 2 - (d : ℝ)| := by
      exact_mod_cast (by rw [← abs_mul, hkk'] : K * |(chakravalaStep d st).k| = _)
    nlinarith [show (0 : ℝ) < K by exact_mod_cast hK]
  have h1 : (|(chakravalaStep d st).k| : ℝ) ^ 2 < Real.sqrt d ^ 2 :=
    pow_lt_pow_left₀ hk'_abs_lt (by exact_mod_cast abs_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (by exact_mod_cast hd_pos.le)] at h1
  exact_mod_cast h1

private lemma chakravalaStep_b_lt {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) (hsmall : |st.k| ^ 2 < d) : st.b < (chakravalaStep d st).b := by
  have hd_pos : 0 < d := by omega
  have hK : 0 < |st.k| := abs_pos.mpr st.k_ne_zero
  have hm_pos := (chakravalaMultiplier_pos_and_dvd st).1
  have hKb' : |st.k| * (chakravalaStep d st).b =
      st.a + st.b * chakravalaMultiplier d st.a st.b st.k := by
    rw [(chakravalaStep_coords hd_pos hns st).2.1]
    exact Int.mul_ediv_cancel' (chakravalaMultiplier_pos_and_dvd st).2
  by_contra! hle
  have hstep1 : st.a + st.b ≤ |st.k| * st.b := by
    have := le_mul_of_one_le_right st.b_pos.le hm_pos
    have := mul_le_mul_of_nonneg_left hle hK.le
    linarith
  have ha_sq_le : st.a ^ 2 ≤ st.b ^ 2 * (|st.k| - 1) ^ 2 := by
    have := mul_nonneg st.b_pos.le (by omega : 0 ≤ |st.k| - 1)
    nlinarith [st.a_pos]
  have ha_sq_ge : (|st.k| ^ 2 + 1) * st.b ^ 2 - |st.k| ≤ st.a ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg st.b)
    linarith [st.norm_eq, neg_abs_le st.k]
  have hquad : 2 * |st.k| * st.b ^ 2 ≤ |st.k| := by linarith [ha_sq_ge.trans ha_sq_le]
  nlinarith [hquad, show 1 ≤ st.b ^ 2 by nlinarith [st.b_pos]]

/-- **Chakravala small-norm invariance & strict `b`-growth**: for nonsquare `d ≥ 2`, if
`|st.k| ^ 2 < d`, then `st' = chakravalaStep d st` preserves `|st'.k| ^ 2 < d`, increases
`st.b < st'.b`, and satisfies `|(st'.a : ℝ) / st'.b - √d| < 1 / (2 * (st'.b : ℝ) ^ 2)`. -/
theorem chakravalaStep_small_norm_invariants {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (st : ChakravalaState d) (hsmall : |st.k| ^ 2 < d) :
    |(chakravalaStep d st).k| ^ 2 < d ∧ st.b < (chakravalaStep d st).b ∧
      |((chakravalaStep d st).a : ℝ) / (chakravalaStep d st).b - Real.sqrt d| <
        1 / (2 * ((chakravalaStep d st).b : ℝ) ^ 2) := by
  have hk_lt := chakravalaStep_k_sq_lt hd hns st hsmall
  set st' := chakravalaStep d st
  exact ⟨hk_lt, chakravalaStep_b_lt hd hns st hsmall, abs_div_sub_sqrt_lt_of_small_norm (by omega)
    st'.a_pos st'.b_pos st'.k_ne_zero hk_lt st'.norm_eq⟩

/-- Initial triple of the Chakravala algorithm: `a₀ = round(√d)`, `b₀ = 1`, `k₀ = a₀ ^ 2 - d`. -/
@[expose] def chakravalaInit (d : ℤ) : ChakravalaState d :=
  let s : ℤ := (Nat.sqrt d.natAbs : ℤ)
  let a₀ := if d - s ^ 2 ≤ s then s else s + 1
  if h : 0 < a₀ ∧ a₀ ^ 2 - d ≠ 0 then
    ⟨a₀, 1, a₀ ^ 2 - d, h.1, zero_lt_one, h.2, isCoprime_one_right, by ring⟩
  else if h1 : 1 - d ≠ 0 then
    ⟨1, 1, 1 - d, zero_lt_one, zero_lt_one, h1, isCoprime_one_right, by ring⟩
  else ⟨2, 1, 4 - d, by decide, zero_lt_one, by omega, isCoprime_one_right, by ring⟩

/-- Definitional unfolding of `chakravalaInit`. -/
theorem chakravalaInit_def (d : ℤ) : chakravalaInit d =
    let s : ℤ := (Nat.sqrt d.natAbs : ℤ)
    let a₀ := if d - s ^ 2 ≤ s then s else s + 1
    if h : 0 < a₀ ∧ a₀ ^ 2 - d ≠ 0 then
      ⟨a₀, 1, a₀ ^ 2 - d, h.1, zero_lt_one, h.2, isCoprime_one_right, by ring⟩
    else if h1 : 1 - d ≠ 0 then
      ⟨1, 1, 1 - d, zero_lt_one, zero_lt_one, h1, isCoprime_one_right, by ring⟩
    else ⟨2, 1, 4 - d, by decide, zero_lt_one, by omega, isCoprime_one_right, by ring⟩ := rfl

/-- Exact coordinates and invariants of `chakravalaInit d` for nonsquare `d ≥ 2`. -/
theorem chakravalaInit_invariants {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let s : ℤ := (Nat.sqrt d.natAbs : ℤ)
    (chakravalaInit d).a = (if d - s ^ 2 ≤ s then s else s + 1) ∧
      (chakravalaInit d).b = 1 ∧ (chakravalaInit d).k = (chakravalaInit d).a ^ 2 - d ∧
      |(chakravalaInit d).k| ^ 2 < d ∧
      |((chakravalaInit d).a : ℝ) / (chakravalaInit d).b - Real.sqrt d| <
        1 / (2 * ((chakravalaInit d).b : ℝ) ^ 2) := by
  have hd_pos : 0 < d := by omega
  have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
  set s : ℤ := (Nat.sqrt d.natAbs : ℤ)
  set a₀ := if d - s ^ 2 ≤ s then s else s + 1
  have hs_ge1 : 1 ≤ s := Int.ofNat_le.mpr (Nat.le_sqrt.mpr (show 1 * 1 ≤ d.natAbs by omega))
  have hs_sq_lt : s ^ 2 < d := lt_of_le_of_ne
    (by dsimp [s]; rw [← hd_abs, sq]; exact_mod_cast Nat.sqrt_le d.natAbs)
    fun h ↦ hns ⟨s, by rw [← h, sq]⟩
  have hs_lt_succ : d < (s + 1) ^ 2 := by
    dsimp [s]; rw [← hd_abs, sq]; exact_mod_cast Nat.lt_succ_sqrt d.natAbs
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; split_ifs <;> omega
  have hk₀_ne : a₀ ^ 2 - d ≠ 0 := fun h0 ↦ hns ⟨a₀, by rw [← sq]; linarith⟩
  have hk_sq : |a₀ ^ 2 - d| ^ 2 < d := by
    rw [sq_abs]
    dsimp [a₀]
    split_ifs with hle
    · have : 0 < d - s ^ 2 := by omega
      exact (show (s ^ 2 - d) ^ 2 ≤ s ^ 2 by nlinarith).trans_lt hs_sq_lt
    · have h1 : 1 ≤ (s + 1) ^ 2 - d := by linarith
      have h2 : (s + 1) ^ 2 - d ≤ s := by linarith
      exact (show ((s + 1) ^ 2 - d) ^ 2 ≤ s ^ 2 by nlinarith [h1, h2]).trans_lt hs_sq_lt
  rw [show chakravalaInit d =
      ⟨a₀, 1, a₀ ^ 2 - d, ha₀_pos, zero_lt_one, hk₀_ne, isCoprime_one_right, by ring⟩ by
    rw [chakravalaInit_def]; exact dite_eq_left ⟨ha₀_pos, hk₀_ne⟩]
  exact ⟨rfl, rfl, rfl, hk_sq,
    abs_div_sub_sqrt_lt_of_small_norm hd_pos ha₀_pos zero_lt_one hk₀_ne hk_sq (by ring)⟩

/-- Iterated Chakravala trajectory starting from `chakravalaInit d`. -/
@[expose] def chakravalaIter (d : ℤ) : ℕ → ChakravalaState d
  | 0 => chakravalaInit d
  | n + 1 => chakravalaStep d (chakravalaIter d n)

/-- Definitional unfolding of `chakravalaIter`. -/
theorem chakravalaIter_def (d : ℤ) (n : ℕ) : chakravalaIter d n = match n with
    | 0 => chakravalaInit d
    | k + 1 => chakravalaStep d (chakravalaIter d k) := by cases n <;> rfl

@[simp]
theorem chakravalaIter_zero (d : ℤ) : chakravalaIter d 0 = chakravalaInit d := rfl

@[simp]
theorem chakravalaIter_succ (d : ℤ) (n : ℕ) :
    chakravalaIter d (n + 1) = chakravalaStep d (chakravalaIter d n) := rfl

/-- Along `chakravalaIter d n` (`2 ≤ d`, `¬ IsSquare d`), `|k| ^ 2 < d`, Legendre's bound holds,
and `b` increases strictly. -/
theorem chakravalaIter_invariants {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∀ n : ℕ, |(chakravalaIter d n).k| ^ 2 < d ∧
      (chakravalaIter d n).b < (chakravalaIter d (n + 1)).b ∧
      |((chakravalaIter d n).a : ℝ) / (chakravalaIter d n).b - Real.sqrt d| <
        1 / (2 * ((chakravalaIter d n).b : ℝ) ^ 2)
  | 0 => let h0 := chakravalaInit_invariants hd hns
    ⟨h0.2.2.2.1, (chakravalaStep_small_norm_invariants hd hns _ h0.2.2.2.1).2.1, h0.2.2.2.2⟩
  | n + 1 => let ih := chakravalaIter_invariants hd hns n
    let hstep := chakravalaStep_small_norm_invariants hd hns (chakravalaIter d n) ih.1
    ⟨hstep.1, (chakravalaStep_small_norm_invariants hd hns _ hstep.1).2.1, hstep.2.2⟩

section ChakravalaTermination
open NumberTheory.ChakravalaErdosKac (sqrtCFMinPeriod sqrtCFMinPeriod_pos
  pqaQ_mul_sqrtCFMinPeriod_eq_one)

private def convCross (d : ℤ) (i t : ℕ) : ℤ :=
  (-1) ^ i * (pqaG d 0 1 t * pqaB d 0 1 i - pqaB d 0 1 t * pqaG d 0 1 i)

private lemma convCross_succ (d : ℤ) (i : ℕ) : convCross d i (i + 1) = 1 := by
  have hdet := pqa_det_invariant d 0 1 (i + 2)
  change pqaG d 0 1 (i + 1) * pqaB d 0 1 i - pqaG d 0 1 i * pqaB d 0 1 (i + 1) =
    (-1) ^ (i + 2) * 1 at hdet
  rw [mul_one, show (-1 : ℤ) ^ (i + 2) = (-1) ^ i by rw [pow_add]; ring] at hdet
  rw [convCross, show pqaG d 0 1 (i + 1) * pqaB d 0 1 i - pqaB d 0 1 (i + 1) * pqaG d 0 1 i =
    (-1) ^ i by linarith [hdet], ← mul_pow]
  norm_num

private lemma convCross_add_two (d : ℤ) (i t : ℕ) :
    convCross d i (t + 2) = pqaDigit d 0 1 (t + 2) * convCross d i (t + 1) + convCross d i t := by
  simp only [convCross, pqaG_add_two, pqaB_add_two]
  ring

private lemma convCross_ge_two_across {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {i j M : ℕ} (hi : i + 2 ≤ M) (hj : M ≤ j) (hQM : pqaQ d 0 1 M = 1) :
    2 ≤ |pqaG d 0 1 i * pqaB d 0 1 j - pqaB d 0 1 i * pqaG d 0 1 j| := by
  -- Step 1: show `convCross d i (i + k)` is nonnegative and monotone, and `≥ 1` at `i + k + 1`.
  have hnonneg (k : ℕ) : 0 ≤ convCross d i (i + k) ∧ 1 ≤ convCross d i (i + k + 1) := by
    induction k with
    | zero => exact ⟨by simp [convCross, mul_comm], by rw [add_zero, convCross_succ]⟩
    | succ k ih =>
      refine ⟨by rw [show i + (k + 1) = i + k + 1 by omega]; linarith [ih.2], by
        rw [show i + (k + 1) + 1 = (i + k) + 2 by omega, convCross_add_two]
        nlinarith [pqaDigit_ge_one_of_zero_one hd hns (i + k + 2), ih.1, ih.2]⟩
  have hmono : Monotone (fun k : ℕ ↦ convCross d i (i + k)) := monotone_nat_of_le_succ fun k ↦ by
    rcases k with _ | k
    · rw [add_zero, convCross_succ]; simp [convCross, mul_comm]
    · rw [show i + (k + 1 + 1) = (i + k) + 2 by omega, show i + (k + 1) = i + k + 1 by omega,
        convCross_add_two]
      nlinarith [pqaDigit_ge_one_of_zero_one hd hns (i + k + 2), (hnonneg k).1, (hnonneg k).2]
  -- Step 2: at period endpoint `M`, partial quotient `a_M ≥ 2` forces `convCross d i M ≥ 2`.
  have hdigM : 2 ≤ pqaDigit d 0 1 M := by
    have h0 := pqaDigit_ge_one_of_zero_one hd hns 0
    have h1 := (pqaQ_eq_one_iff_pqaDigit_eq_two_mul hd hns (M - 1)).mp
      (by rwa [Nat.sub_add_cancel (by omega)])
    rw [Nat.sub_add_cancel (by omega)] at h1
    rw [h1]
    omega
  have hM_eq := convCross_add_two d i (M - 2)
  rw [show M - 2 + 1 = M - 1 by omega, show M - 2 + 2 = M by omega] at hM_eq
  have hM1 := (hnonneg (M - i - 2)).2
  rw [show i + (M - i - 2) + 1 = M - 1 by omega] at hM1
  have hM2 := (hnonneg (M - i - 2)).1
  rw [show i + (M - i - 2) = M - 2 by omega] at hM2
  -- Step 3: propagate `≥ 2` from `M` to `j` via monotonicity and relate to the cross-determinant.
  have hj_ge2 : 2 ≤ convCross d i j := by
    have hle := hmono (by omega : M - i ≤ j - i)
    dsimp only at hle
    rw [show i + (M - i) = M by omega, show i + (j - i) = j by omega] at hle
    nlinarith
  have hid : convCross d i j = -((-1) ^ i * (pqaG d 0 1 i * pqaB d 0 1 j -
      pqaB d 0 1 i * pqaG d 0 1 j)) := by simp [convCross]; ring
  rw [show |pqaG d 0 1 i * pqaB d 0 1 j - pqaB d 0 1 i * pqaG d 0 1 j| = |convCross d i j| by
      rw [hid, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul],
    abs_of_nonneg (by omega)]
  exact hj_ge2

/-- **Chakravala termination at `|k| = 1`**: for nonsquare `d ≥ 2`,
`∃ n, |(chakravalaIter d n).k| = 1`. -/
theorem chakravala_hits_abs_k_eq_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∃ n : ℕ, |(chakravalaIter d n).k| = 1 := by
  classical
  by_contra hnone
  have hne1 : ∀ n : ℕ, |(chakravalaIter d n).k| ≠ 1 := fun n hn ↦ hnone ⟨n, hn⟩
  have hd_pos : 0 < d := by omega
  -- Step 1: realize every iterate `(a_n, b_n)` as a convergent `(p_{idx n}, q_{idx n})` of `√d`.
  have hconv_idx (n : ℕ) : ∃ i : ℕ, pqaG d 0 1 i = (chakravalaIter d n).a ∧
      pqaB d 0 1 i = (chakravalaIter d n).b ∧ pqaQ d 0 1 (i + 1) = |(chakravalaIter d n).k| := by
    set st := chakravalaIter d n
    obtain ⟨i, hGi, hBi⟩ := pqa_of_coprime_approx hd hns st.b_pos st.coprime
      (chakravalaIter_invariants hd hns n).2.2
    have hnorm := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hns one_ne_zero
      (one_dvd _) i).1
    rw [hGi, hBi, st.norm_eq, mul_one] at hnorm
    have habs := congrArg abs hnorm
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pqaQ_pos_of_zero_one hd hns (i + 1))] at habs
    exact ⟨i, hGi, hBi, habs.symm⟩
  let idx : ℕ → ℕ := fun n ↦ Classical.choose (hconv_idx n)
  have hidx_spec (n : ℕ) : pqaG d 0 1 (idx n) = (chakravalaIter d n).a ∧
      pqaB d 0 1 (idx n) = (chakravalaIter d n).b ∧
      pqaQ d 0 1 (idx n + 1) = |(chakravalaIter d n).k| := Classical.choose_spec (hconv_idx n)
  -- Step 2: deduce strict monotonicity of `idx` from strict growth of `b_n`.
  have hmonoB : Monotone (pqaB d 0 1) := monotone_nat_of_le_succ fun n ↦ by
    rw [(pqaGB_eq_conv hd_pos hns n).2, (pqaGB_eq_conv hd_pos hns (n + 1)).2]
    exact_mod_cast PaperLib.Dynamics.convDen_le_succ
      ((irrational_sqrt_intCast_iff_of_nonneg hd_pos.le).mpr hns) n
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ by
    have hb_lt : pqaB d 0 1 (idx n) < pqaB d 0 1 (idx (n + 1)) := by
      rw [(hidx_spec n).2.1, (hidx_spec (n + 1)).2.1]
      exact (chakravalaIter_invariants hd hns n).2.1
    by_contra hge
    exact hb_lt.not_ge (hmonoB (by omega))
  -- Step 3: bracket a period multiple `M = c * L` with `Q_M = 1` between `idx n` and `idx (n + 1)`.
  set L := sqrtCFMinPeriod d
  have hL := sqrtCFMinPeriod_pos hd hns
  set c : ℕ := idx 0 + 2
  set M : ℕ := c * L
  have hM_gt : idx 0 + 1 < M := Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right c hL)
  have hQM : pqaQ d 0 1 M = 1 := pqaQ_mul_sqrtCFMinPeriod_eq_one hd hns c (by omega)
  have hex : ∃ n : ℕ, M ≤ idx n := ⟨M, hidx_strict.id_le M⟩
  have hn₁_ne0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have := Nat.find_spec hex
    rw [h0] at this
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn₁_ne0
  have hn_lt : idx n < M := Nat.lt_of_not_ge fun hge ↦ Nat.find_min hex (by rw [hn]; omega) hge
  have hn1_ge : M ≤ idx (n + 1) := by simpa [hn] using Nat.find_spec hex
  have hn_ne : idx n + 1 ≠ M := fun heq ↦ by
    have h1 := (hidx_spec n).2.2
    rw [heq, hQM] at h1
    exact hne1 n h1.symm
  -- Step 4: cross-determinant across `M` is `≥ 2`, contradicting unimodularity `|det| = 1`.
  have hgap := convCross_ge_two_across hd hns (by omega : idx n + 2 ≤ M) hn1_ge hQM
  rw [(hidx_spec n).1, (hidx_spec n).2.1, (hidx_spec (n + 1)).1, (hidx_spec (n + 1)).2.1] at hgap
  have hdet := chakravalaStep_det hd_pos hns (chakravalaIter d n)
  change (chakravalaIter d n).a * (chakravalaIter d (n + 1)).b -
    (chakravalaIter d n).b * (chakravalaIter d (n + 1)).a = _ at hdet
  rw [hdet] at hgap
  split_ifs at hgap <;> norm_num at hgap

end ChakravalaTermination

/-- **Brahmagupta–Bhāskara–Chakravala theorem**: for nonsquare `d ≥ 2`, `chakravalaIter d` hits
`|k| = 1` at some `n` and directly produces a positive nontrivial `u : Pell.Solution₁ d`. -/
theorem brahmaguptaBhaskara_chakravala_terminates {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∃ n : ℕ, |(chakravalaIter d n).k| = 1 ∧
      ∃ u : Solution₁ d, 1 < u.x ∧ 0 < u.y ∧
        (if (chakravalaIter d n).k = 1 then
          u.x = (chakravalaIter d n).a ∧ u.y = (chakravalaIter d n).b
        else
          u.x = (chakravalaIter d n).a ^ 2 + d * (chakravalaIter d n).b ^ 2 ∧
            u.y = 2 * (chakravalaIter d n).a * (chakravalaIter d n).b) := by
  obtain ⟨n, hn⟩ := chakravala_hits_abs_k_eq_one hd hns
  rcases (abs_eq (by norm_num)).mp hn with hk | hk
  · obtain ⟨u, hux, huy, hxa, hyb⟩ := bhaskara_solution_of_norm_one (by omega) _ hk
    exact ⟨n, hn, u, hux, huy, by simp only [hk, ↓reduceIte]; exact ⟨hxa, hyb⟩⟩
  · obtain ⟨u, hux, huy, hxa, hyb⟩ := bhaskara_solution_of_norm_neg_one (by omega) _ hk
    exact ⟨n, hn, u, hux, huy, by
      simp only [show (chakravalaIter d n).k ≠ 1 by omega, ↓reduceIte]; exact ⟨hxa, hyb⟩⟩

/-! ### Section 3: Concrete Non-Vacuity and Trace Examples -/

section Examples
open NumberTheory.ChakravalaErdosKac (sqrtCFMinPeriod sqrtCFMinPeriod_eq_of_pqaQ
  primeOneModFour_oddPeriodLength not_negativePell_of_mod_four_eq_three
  not_negativePell_of_prime_three_mod_four_dvd even_sqrtCFMinPeriod_of_mod_four_eq_three
  even_sqrtCFMinPeriod_of_prime_three_mod_four_dvd)

private lemma not_isSquare_of_sq_lt {d s : ℤ} (hs : s ^ 2 < d ∧ d < (s + 1) ^ 2) :
    ¬ IsSquare d := by
  rintro ⟨r, hr⟩
  have : |r| ^ 2 = d := by rw [sq_abs, sq, ← hr]
  rcases (by omega : |r| ≤ s ∨ s + 1 ≤ |r|) with h | h <;>
    nlinarith [abs_nonneg r, hs.1, hs.2]

private lemma chakravalaIter_zero_eq (d s a₀ k₀ : ℤ)
    (hchk : 2 ≤ d ∧ s ^ 2 < d ∧ d < (s + 1) ^ 2 ∧
      (if d - s ^ 2 ≤ s then s else s + 1) = a₀ ∧ a₀ ^ 2 - d = k₀) :
    ((chakravalaIter d 0).a, (chakravalaIter d 0).b, (chakravalaIter d 0).k) = (a₀, 1, k₀) := by
  rcases hchk with ⟨hd, hs1, hs2, ha, hk⟩
  have hinv := chakravalaInit_invariants hd (not_isSquare_of_sq_lt ⟨hs1, hs2⟩)
  rw [show (Nat.sqrt d.natAbs : ℤ) = s by
    rw [show d.natAbs = d.toNat by omega]; exact natSqrt_eq_of_sq_lt ⟨hs1, hs2⟩] at hinv
  exact Prod.ext (hinv.1.trans ha)
    (Prod.ext hinv.2.1 (hinv.2.2.1.trans (by rw [hinv.1.trans ha, hk])))

private lemma chakravalaIter_succ_eq (s : ℤ) {d : ℤ} {n : ℕ} {a b k : ℤ}
    (hst : ((chakravalaIter d n).a, (chakravalaIter d n).b, (chakravalaIter d n).k) = (a, b, k))
    (m₁ a' b' k' : ℤ)
    (hchk : 2 ≤ d ∧ s ^ 2 < d ∧ d < (s + 1) ^ 2 ∧ 0 < m₁ ∧ m₁ ≤ s ∧
      s < m₁ + |k| ∧ |k| ∣ a + b * m₁ ∧ let m₂ := m₁ + |k|
      let m := if |m₁ ^ 2 - d| ≤ |m₂ ^ 2 - d| then m₁ else m₂
      |k| * a' = a * m + d * b ∧ |k| * b' = a + b * m ∧ k * k' = m ^ 2 - d) :
    ((chakravalaIter d (n + 1)).a, (chakravalaIter d (n + 1)).b, (chakravalaIter d (n + 1)).k) =
      (a', b', k') := by
  simp only [Prod.mk.injEq] at hst
  rcases hchk with ⟨hd, hs1, hs2, hm₁_pos, hm₁_le, hs_lt, hdvd, hm⟩
  have hns := not_isSquare_of_sq_lt ⟨hs1, hs2⟩
  have hd_pos : 0 < d := by omega
  set st := chakravalaIter d n
  obtain ⟨hK, _, hm₀_le, _, hrep⟩ := chakravalaMultiplier_base_props st
  set K := |st.k|
  set r₀ := ((-st.a) * Int.gcdA st.b K) % K
  set m₀ := if r₀ = 0 then K else r₀
  have hK_eq : K = |k| := by dsimp [K, st]; rw [hst.2.2]
  obtain ⟨t, ht⟩ := hrep m₁ (by rw [hK_eq]; dsimp [st]; rw [hst.1, hst.2.1]; exact hdvd)
  have ht_nn : 0 ≤ t := by
    by_contra! hlt
    have : t ≤ -1 := by omega
    nlinarith
  have hq_eq : (s - m₀) / K = t := by
    rw [show s - m₀ = (s - m₁) + t * K by linarith, Int.add_mul_ediv_right _ _ hK.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by rw [hK_eq]; omega), zero_add]
  have hm_eq : chakravalaMultiplier d st.a st.b st.k =
      if |m₁ ^ 2 - d| ≤ |(m₁ + K) ^ 2 - d| then m₁ else m₁ + K := by
    rw [chakravalaMultiplier_eq_of_pos hd_pos st, natSqrt_eq_of_sq_lt ⟨hs1, hs2⟩,
      ite_eq_right (not_lt.mpr (by have := mul_nonneg ht_nn hK.le; linarith)), hq_eq, ← ht]
  obtain ⟨ha, hb, hk, -⟩ := chakravalaStep_coords hd_pos hns st
  dsimp only at hm
  rw [← hst.1, ← hst.2.1, ← hst.2.2] at hm
  change |st.k| * a' = _ ∧ |st.k| * b' = _ ∧ st.k * k' = _ at hm
  rw [← show K = |st.k| from rfl, ← hm_eq] at hm
  rw [chakravalaIter_succ]
  exact Prod.ext (by rw [ha, ← hm.1, Int.mul_ediv_cancel_left _ hK.ne']) (Prod.ext
    (by rw [hb, ← hm.2.1, Int.mul_ediv_cancel_left _ hK.ne'])
    (by rw [hk, ← hm.2.2, Int.mul_ediv_cancel_left _ st.k_ne_zero]))

private lemma sqrtCFMinPeriod_eq_one_of_sq_sub_eq_one (d s : ℤ) (hd : 2 ≤ d)
    (hs : s ^ 2 < d ∧ d < (s + 1) ^ 2) (hq : d - s ^ 2 = 1) : sqrtCFMinPeriod d = 1 := by
  have hQ1 : pqaQ d 0 1 1 = 1 := by
    rw [pqaQ_succ, pqaP_succ, pqaQ_zero, pqaP_zero, pqaDigit_def, pqaQ_zero, pqaP_zero,
      pqaDigitInt_def]
    simp only [zero_lt_one, ↓reduceIte, zero_add, Int.ediv_one, mul_one, sub_zero,
      natSqrt_eq_of_sq_lt hs]
    linarith
  exact sqrtCFMinPeriod_eq_of_pqaQ hd (not_isSquare_of_sq_lt hs) one_pos hQ1 fun _ _ _ ↦ by omega

-- Positive non-vacuity and negative sharpness witnesses for `ChakravalaState`.
example : ∃ s : ChakravalaState 61, s.a = 39 ∧ s.b = 5 ∧ s.k = -4 :=
  ⟨⟨39, 5, -4, by decide, by decide, by decide, by decide, by decide⟩, rfl, rfl, rfl⟩

example : ∃ d a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ a ^ 2 - d * b ^ 2 ≠ 1 :=
  ⟨61, 39, 5, by decide, by decide, by decide, by decide⟩

-- Negative Pell and Chakravala trace witnesses for `d = 2, 5, 13, 29`.
example :
    ((chakravalaIter 2 0).a = 1 ∧ (chakravalaIter 2 0).b = 1 ∧ (chakravalaIter 2 0).k = -1 ∧
      Odd (sqrtCFMinPeriod 2)) ∧
    ((chakravalaIter 5 0).a = 2 ∧ (chakravalaIter 5 0).b = 1 ∧ (chakravalaIter 5 0).k = -1 ∧
      Odd (sqrtCFMinPeriod 5)) ∧
    ((chakravalaIter 13 2).a = 18 ∧ (chakravalaIter 13 2).b = 5 ∧ (chakravalaIter 13 2).k = -1 ∧
      Odd (sqrtCFMinPeriod 13) ∧ (18 : ℤ) ^ 2 + 13 * 5 ^ 2 = 649 ∧ 2 * (18 : ℤ) * 5 = 180) ∧
    ((chakravalaIter 29 3).a = 70 ∧ (chakravalaIter 29 3).b = 13 ∧ (chakravalaIter 29 3).k = -1 ∧
      Odd (sqrtCFMinPeriod 29) ∧
      (70 : ℤ) ^ 2 + 29 * 13 ^ 2 = 9801 ∧ 2 * (70 : ℤ) * 13 = 1820) := by
  have h2 := chakravalaIter_zero_eq 2 1 1 (-1) (by decide)
  have h5 := chakravalaIter_zero_eq 5 2 2 (-1) (by decide)
  have h13 := chakravalaIter_succ_eq 3
    (chakravalaIter_succ_eq 3 (chakravalaIter_zero_eq 13 3 4 3 (by decide)) 2 7 2 (-3) (by decide))
    1 18 5 (-1) (by decide)
  have h29 := chakravalaIter_succ_eq 5
    (chakravalaIter_succ_eq 5
      (chakravalaIter_succ_eq 5 (chakravalaIter_zero_eq 29 5 5 (-4) (by decide))
        3 11 2 5 (by decide))
      2 27 5 4 (by decide))
    5 70 13 (-1) (by decide)
  simp only [Prod.mk.injEq] at h2 h5 h13 h29
  exact ⟨⟨h2.1, h2.2.1, h2.2.2,
      (sqrtCFMinPeriod_eq_one_of_sq_sub_eq_one 2 1 le_rfl (by decide) (by decide)).symm ▸ odd_one⟩,
    ⟨h5.1, h5.2.1, h5.2.2,
      (sqrtCFMinPeriod_eq_one_of_sq_sub_eq_one 5 2 (by decide) (by decide) (by decide)).symm ▸
        odd_one⟩,
    ⟨h13.1, h13.2.1, h13.2.2,
      primeOneModFour_oddPeriodLength (by norm_num) (by decide), by norm_num, by norm_num⟩,
    ⟨h29.1, h29.2.1, h29.2.2,
      primeOneModFour_oddPeriodLength (by norm_num) (by decide), by norm_num, by norm_num⟩⟩

-- 6-step Chakravala trace for `d = 61` reaching `(29718, 3805, -1)` and squaring to
-- `(1766319049, 226153980) = (fundOneX 61, fundOneY 61)`.
example :
    ((chakravalaIter 61 0).a, (chakravalaIter 61 0).b, (chakravalaIter 61 0).k) = (8, 1, 3) ∧
    ((chakravalaIter 61 1).a, (chakravalaIter 61 1).b, (chakravalaIter 61 1).k) = (39, 5, -4) ∧
    ((chakravalaIter 61 2).a, (chakravalaIter 61 2).b, (chakravalaIter 61 2).k) = (164, 21, -5) ∧
    ((chakravalaIter 61 3).a, (chakravalaIter 61 3).b, (chakravalaIter 61 3).k) = (453, 58, 5) ∧
    ((chakravalaIter 61 4).a, (chakravalaIter 61 4).b, (chakravalaIter 61 4).k) = (1523, 195, 4) ∧
    ((chakravalaIter 61 5).a, (chakravalaIter 61 5).b, (chakravalaIter 61 5).k) =
      (5639, 722, -3) ∧
    ((chakravalaIter 61 6).a, (chakravalaIter 61 6).b, (chakravalaIter 61 6).k) =
      (29718, 3805, -1) ∧ Odd (sqrtCFMinPeriod 61) ∧
    ∃ u : Solution₁ 61, u.x = 1766319049 ∧ u.y = 226153980 ∧ u.x = fundOneX 61 ∧
      u.y = fundOneY 61 := by
  have h0 := chakravalaIter_zero_eq 61 7 8 3 (by decide)
  have h1 := chakravalaIter_succ_eq 7 h0 7 39 5 (-4) (by decide)
  have h2 := chakravalaIter_succ_eq 7 h1 5 164 21 (-5) (by decide)
  have h3 := chakravalaIter_succ_eq 7 h2 6 453 58 5 (by decide)
  have h4 := chakravalaIter_succ_eq 7 h3 4 1523 195 4 (by decide)
  have h5 := chakravalaIter_succ_eq 7 h4 7 5639 722 (-3) (by decide)
  have h6 := chakravalaIter_succ_eq 7 h5 5 29718 3805 (-1) (by decide)
  have ⟨h6a, h6b, h6c⟩ : (chakravalaIter 61 6).a = 29718 ∧ (chakravalaIter 61 6).b = 3805 ∧
      (chakravalaIter 61 6).k = -1 := by simpa only [Prod.mk.injEq] using h6
  obtain ⟨u, -, -, hux, huy⟩ :=
    bhaskara_solution_of_norm_neg_one (by decide : (0 : ℤ) < 61) (chakravalaIter 61 6) h6c
  rw [h6a, h6b] at hux huy
  norm_num at hux huy
  exact ⟨h0, h1, h2, h3, h4, h5, h6, primeOneModFour_oddPeriodLength (by norm_num) (by decide),
    ⟨u, hux, huy, hux.trans fundOne_sixty_one.1.symm, huy.trans fundOne_sixty_one.2.symm⟩⟩

-- Unsolvable negative Pell and Chakravala `k = 1` traces for `d = 3, 7, 21`.
example :
    (¬ ∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = -1) ∧ (¬ ∃ x y : ℤ, x ^ 2 - 7 * y ^ 2 = -1) ∧
    (¬ ∃ x y : ℤ, x ^ 2 - 21 * y ^ 2 = -1) ∧
    (Even (sqrtCFMinPeriod 3) ∧ Even (sqrtCFMinPeriod 7) ∧ Even (sqrtCFMinPeriod 21)) ∧
    ((chakravalaIter 3 0).a, (chakravalaIter 3 0).b, (chakravalaIter 3 0).k) = (2, 1, 1) ∧
    ((chakravalaIter 7 1).a, (chakravalaIter 7 1).b, (chakravalaIter 7 1).k) = (8, 3, 1) ∧
    ((chakravalaIter 21 3).a, (chakravalaIter 21 3).b, (chakravalaIter 21 3).k) =
      (55, 12, 1) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have h7 := chakravalaIter_succ_eq 2 (chakravalaIter_zero_eq 7 2 3 2 (by decide)) 1 8 3 1
    (by decide)
  have h21 := chakravalaIter_succ_eq 4
    (chakravalaIter_succ_eq 4
      (chakravalaIter_succ_eq 4 (chakravalaIter_zero_eq 21 4 5 4 (by decide))
        3 9 2 (-3) (by decide))
      3 23 5 4 (by decide))
    1 55 12 1 (by decide)
  exact ⟨not_negativePell_of_mod_four_eq_three (by decide),
    not_negativePell_of_mod_four_eq_three (by decide),
    not_negativePell_of_prime_three_mod_four_dvd hp3 (by decide) ⟨7, by norm_num⟩,
    ⟨even_sqrtCFMinPeriod_of_mod_four_eq_three (by decide)
        (not_isSquare_of_sq_lt (s := 1) (by decide)) (by decide),
      even_sqrtCFMinPeriod_of_mod_four_eq_three (by decide)
        (not_isSquare_of_sq_lt (s := 2) (by decide)) (by decide),
      even_sqrtCFMinPeriod_of_prime_three_mod_four_dvd (by decide)
        (not_isSquare_of_sq_lt (s := 4) (by decide)) hp3 (by decide) ⟨7, by norm_num⟩⟩,
    chakravalaIter_zero_eq 3 1 2 1 (by decide), h7, h21⟩

end Examples

end PaperLib.NumberTheory.Pell

end
