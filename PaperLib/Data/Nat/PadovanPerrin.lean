/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.Combinatorics.Enumerative.Perrin
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Padovan and Perrin Sequences, the Plastic Constant, and Exponential Growth

This module develops the subtraction recurrences and linear bridge identities for the Padovan
sequence `(Nat.padovan n)_{n ∈ ℕ}` (`PaperLib.Combinatorics.Enumerative.Padovan`) and the
companion Perrin sequence `(Nat.perrin n)_{n ∈ ℕ}` (`PaperLib.Combinatorics.Enumerative.Perrin`),
constructs the plastic constant `Real.plasticNumber` (`ψ ≈ 1.324718...`, the unique real root of
`x ^ 3 = x + 1`) via Cardano's formula, establishes Binet formulas for Fibonacci and Lucas numbers,
and proves two-sided exponential enclosures and `Asymptotics.IsTheta` growth orders on
`Filter.atTop` for all four sequences. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.plasticNumber`: Cardano closed form for the plastic constant `ψ`.

## Main results

* `Nat.padovan_sub_two_add_sub_three`, `Nat.perrin_sub_two_add_sub_three`, `Nat.two_le_perrin`:
  subtraction recurrences for `3 ≤ n` and the lower bound `2 ≤ perrin n` for `2 ≤ n`.
* `Nat.perrin_add_three_mul_padovan_add_four`, `Nat.perrin_add_three_add_padovan_add_four`,
  `Nat.perrin_add_three_eq_three_mul_padovan_sub`, `Nat.perrin_add_four_eq_two_mul_padovan_add`:
  additional linear bridge identities connecting Perrin and Padovan numbers.
* `Real.plasticNumber_def`, `Real.plasticNumber_cube`, `Real.plasticNumber_pow_add_three`,
  `Real.one_lt_plasticNumber`, `Real.plasticNumber_pos`, `Real.plasticNumber_ne_zero`,
  `Real.inv_plasticNumber_pos`, `Real.inv_plasticNumber_lt_one`, `Real.plasticNumber_bounds`,
  `Real.lt_plasticNumber_iff`, `Real.plasticNumber_lt_iff`, `Real.cube_eq_add_one_iff`,
  `Real.existsUnique_cube_eq_add_one`: defining cubic identity, power recurrence, rational enclosure
  `(33 / 25, 4 / 3)`, order characterizations, and global uniqueness on `ℝ`.
* `Nat.cast_fib_eq_goldenRatio`, `Nat.cast_lucas_eq_goldenRatio`: Binet formulas for `Nat.fib`
  and `Nat.lucas`.
* `Nat.cast_fib_le_goldenRatio_pow`, `Nat.cast_fib_le_goldenRatio_pow_self`,
  `Nat.goldenRatio_pow_le_cast_fib`, `Nat.cast_lucas_le_goldenRatio_pow`,
  `Nat.goldenRatio_pow_le_cast_lucas`, `Nat.cast_padovan_add_four_le_plasticNumber_pow`,
  `Nat.cast_padovan_le_plasticNumber_pow`, `Nat.cast_padovan_le_plasticNumber_pow_self`,
  `Nat.plasticNumber_pow_le_cast_padovan_add_four`, `Nat.plasticNumber_pow_le_cast_padovan`,
  `Nat.cast_perrin_le_plasticNumber_pow`, `Nat.plasticNumber_pow_le_cast_perrin`: two-sided
  exponential bounds for Fibonacci, Lucas, Padovan, and Perrin numbers.
* `Nat.isTheta_fib_goldenRatio_pow`, `Nat.isTheta_lucas_goldenRatio_pow`,
  `Nat.isTheta_padovan_plasticNumber_pow`, `Nat.isTheta_padovan_add_four_plasticNumber_pow`,
  `Nat.isTheta_perrin_plasticNumber_pow`: exact asymptotic `Asymptotics.IsTheta` growth orders.

## References

* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* S. Vajda, *Fibonacci and Lucas Numbers, and the Golden Section: Theory and Applications*,
  Ellis Horwood, 1989.
* A. G. Shannon, P. G. Anderson, and A. F. Horadam, *Properties of Cordonnier, Perrin and Van der
  Laan numbers*, Int. J. Math. Educ. Sci. Technol. **37** (2006), no. 7, 825–831,
  `doi:10.1080/00207390600712554`.
* F. Yılmaz and D. Bozkurt, *Hessenberg matrices and the Pell and Perrin numbers*, J. Number
  Theory **131** (2011), 1390–1396, `doi:10.1016/j.jnt.2011.02.002`.
* Y. Halim and J. F. T. Rabago, *On the solutions of a second-order difference equation in terms of
  generalized Padovan sequences*, Math. Slovaca **68** (2018), no. 3, 625–638,
  `doi:10.1515/ms-2017-0130`.

## Tags

Padovan sequence, Perrin sequence, plastic constant, Fibonacci numbers, Lucas numbers, Binet formula
-/

public section

/-! ### 1. Padovan and Perrin sequences -/

namespace Nat

/-- Subtraction form of the Padovan recurrence: `padovan n = padovan (n - 2) + padovan (n - 3)`
for every `3 ≤ n`. -/
theorem padovan_sub_two_add_sub_three {n : ℕ} (hn : 3 ≤ n) :
    padovan n = padovan (n - 2) + padovan (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 3 - 2 = k + 1 from rfl, Nat.add_sub_cancel, padovan_add_three]

/-- Subtraction form of the Perrin recurrence: `perrin n = perrin (n - 2) + perrin (n - 3)`
for every `3 ≤ n`. -/
theorem perrin_sub_two_add_sub_three {n : ℕ} (hn : 3 ≤ n) :
    perrin n = perrin (n - 2) + perrin (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [perrin_add_three]

/-- Every Perrin number with index `2 ≤ n` is at least `2`. -/
theorem two_le_perrin {n : ℕ} (hn : 2 ≤ n) : 2 ≤ perrin n := by
  match n, hn with
  | 2, _ => simp
  | 3, _ => rw [perrin_three]; decide
  | 4, _ => rw [perrin_four]
  | k + 5, _ =>
    rw [show k + 5 = (k + 2) + 3 from rfl, perrin_add_three]
    have h2 : 2 ≤ perrin (k + 2) := two_le_perrin (by omega)
    omega

/-- Linear bridge identity
`perrin n + 3 * padovan (n + 4) = 2 * padovan (n + 6) + padovan (n + 5)` for all `n : ℕ`. -/
theorem perrin_add_three_mul_padovan_add_four (n : ℕ) :
    perrin n + 3 * padovan (n + 4) = 2 * padovan (n + 6) + padovan (n + 5) := by
  have hq := perrin_eq_two_mul_padovan_add_three_add n
  have hp0 : padovan (n + 3) = padovan (n + 1) + padovan n := padovan_add_three n
  have hp1 : padovan (n + 4) = padovan (n + 2) + padovan (n + 1) := padovan_add_three (n + 1)
  have hp2 : padovan (n + 5) = padovan (n + 3) + padovan (n + 2) := padovan_add_three (n + 2)
  have hp3 : padovan (n + 6) = padovan (n + 4) + padovan (n + 3) := padovan_add_three (n + 3)
  omega

/-- Additive bridge identity `perrin (n + 3) + padovan (n + 4) = 3 * padovan (n + 6)`
for all `n : ℕ`. -/
theorem perrin_add_three_add_padovan_add_four (n : ℕ) :
    perrin (n + 3) + padovan (n + 4) = 3 * padovan (n + 6) := by
  have hq := perrin_eq_two_mul_padovan_add_three_add (n + 3)
  have hp : padovan (n + 6) = padovan (n + 4) + padovan (n + 3) := padovan_add_three (n + 3)
  rw [show n + 3 + 3 = n + 6 from rfl] at hq
  omega

/-- Subtraction bridge identity `perrin (n + 3) = 3 * padovan (n + 6) - padovan (n + 4)`
for all `n : ℕ`. -/
theorem perrin_add_three_eq_three_mul_padovan_sub (n : ℕ) :
    perrin (n + 3) = 3 * padovan (n + 6) - padovan (n + 4) := by
  have h := perrin_add_three_add_padovan_add_four n
  omega

/-- Bridge identity `perrin (n + 4) = 2 * padovan (n + 7) + padovan (n + 4)`
for all `n : ℕ`. -/
theorem perrin_add_four_eq_two_mul_padovan_add (n : ℕ) :
    perrin (n + 4) = 2 * padovan (n + 7) + padovan (n + 4) := by
  simpa only [Nat.add_assoc] using perrin_eq_two_mul_padovan_add_three_add (n + 4)

end Nat

/-! ### 2. The plastic constant -/

namespace Real

/-- The **plastic constant** `ψ ≈ 1.324718...`, the unique real root of `x ^ 3 = x + 1`, defined
explicitly by Cardano's formula. -/
@[expose]
noncomputable def plasticNumber : ℝ :=
  ((9 + Real.sqrt 69) / 18) ^ ((1 : ℝ) / 3) + ((9 - Real.sqrt 69) / 18) ^ ((1 : ℝ) / 3)

/-- Definitional Cardano closed form for `Real.plasticNumber`. -/
theorem plasticNumber_def :
    plasticNumber =
      ((9 + Real.sqrt 69) / 18) ^ ((1 : ℝ) / 3) + ((9 - Real.sqrt 69) / 18) ^ ((1 : ℝ) / 3) := by
  rfl

private lemma plastic_radicand_add_pos : 0 < (9 + Real.sqrt 69) / 18 := by
  positivity

private lemma plastic_radicand_sub_pos : 0 < (9 - Real.sqrt 69) / 18 := by
  have hsq : (Real.sqrt 69) ^ 2 < (9 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69)]
    norm_num
  have hlt : Real.sqrt 69 < 9 := by
    nlinarith [Real.sqrt_nonneg 69]
  linarith

/-- Defining cubic equation `plasticNumber ^ 3 = plasticNumber + 1`. -/
@[simp, grind =]
theorem plasticNumber_cube : plasticNumber ^ 3 = plasticNumber + 1 := by
  set A : ℝ := (9 + Real.sqrt 69) / 18
  set B : ℝ := (9 - Real.sqrt 69) / 18
  set u : ℝ := A ^ ((1 : ℝ) / 3)
  set v : ℝ := B ^ ((1 : ℝ) / 3)
  have hA : 0 < A := plastic_radicand_add_pos
  have hB : 0 < B := plastic_radicand_sub_pos
  have hu3 : u ^ 3 = A := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hA.le]
    norm_num
  have hv3 : v ^ 3 = B := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hB.le]
    norm_num
  have hAB : A * B = (1 / 3 : ℝ) ^ 3 := by
    have h69 : (Real.sqrt 69) ^ 2 = 69 := Real.sq_sqrt (by norm_num)
    dsimp only [A, B]
    linear_combination -(1 : ℝ) / 324 * h69
  have huv3 : (u * v) ^ 3 = (1 / 3 : ℝ) ^ 3 := by
    rw [mul_pow, hu3, hv3, hAB]
  have huv : u * v = 1 / 3 := by
    have hmul : (u * v - 1 / 3) * ((u * v) ^ 2 + (1 / 3) * (u * v) + 1 / 9) = 0 := by
      linear_combination huv3
    have hpos : 0 < (u * v) ^ 2 + (1 / 3) * (u * v) + 1 / 9 := by positivity
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · linarith
  have hsum : A + B = 1 := by dsimp only [A, B]; ring
  rw [plasticNumber_def]
  change (u + v) ^ 3 = (u + v) + 1
  linear_combination hu3 + hv3 + hsum + 3 * (u + v) * huv

/-- Power recurrence `plasticNumber ^ (n + 3) = plasticNumber ^ (n + 1) + plasticNumber ^ n`. -/
theorem plasticNumber_pow_add_three (n : ℕ) :
    plasticNumber ^ (n + 3) = plasticNumber ^ (n + 1) + plasticNumber ^ n := by
  calc plasticNumber ^ (n + 3) = plasticNumber ^ n * plasticNumber ^ 3 := by rw [pow_add]
    _ = plasticNumber ^ n * (plasticNumber + 1) := by rw [plasticNumber_cube]
    _ = plasticNumber ^ (n + 1) + plasticNumber ^ n := by rw [pow_succ]; ring

/-- The plastic constant strictly exceeds `1`. -/
theorem one_lt_plasticNumber : 1 < plasticNumber := by
  by_contra hle
  push Not at hle
  have hcube := plasticNumber_cube
  rcases le_or_gt plasticNumber 0 with h0 | h0
  · rcases le_or_gt plasticNumber (-1) with hm1 | hm1
    · have hnonneg : 0 ≤ plasticNumber ^ 2 - 1 := by nlinarith
      have hnonpos : plasticNumber * (plasticNumber ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 hnonneg
      nlinarith
    · have hcubenonpos : plasticNumber ^ 3 ≤ 0 := by nlinarith [sq_nonneg plasticNumber]
      linarith
  · nlinarith [sq_nonneg plasticNumber]

/-- The plastic constant is strictly positive. -/
theorem plasticNumber_pos : 0 < plasticNumber :=
  zero_lt_one.trans one_lt_plasticNumber

/-- The plastic constant is nonzero. -/
theorem plasticNumber_ne_zero : plasticNumber ≠ 0 :=
  plasticNumber_pos.ne'

/-- The reciprocal `plasticNumber⁻¹` is strictly positive. -/
theorem inv_plasticNumber_pos : 0 < plasticNumber⁻¹ :=
  inv_pos.mpr plasticNumber_pos

/-- The reciprocal `plasticNumber⁻¹` is strictly less than `1`. -/
theorem inv_plasticNumber_lt_one : plasticNumber⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ one_lt_plasticNumber

private lemma cubic_sub_self_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - x) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : 1 ≤ x := hx
  have hpos : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by nlinarith
  calc x ^ 3 - x < (x ^ 3 - x) + (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) :=
        lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hxy) hpos)
    _ = y ^ 3 - y := by ring

/-- Sharp rational enclosure `33 / 25 < plasticNumber ∧ plasticNumber < 4 / 3`. -/
theorem plasticNumber_bounds :
    (33 : ℝ) / 25 < plasticNumber ∧ plasticNumber < (4 : ℝ) / 3 := by
  have h1 := one_lt_plasticNumber
  have hcube : plasticNumber ^ 3 - plasticNumber = 1 := by linarith [plasticNumber_cube]
  constructor
  · by_contra hle
    push Not at hle
    have hle' := cubic_sub_self_strictMonoOn.monotoneOn h1.le
      (by norm_num : (1 : ℝ) ≤ 33 / 25) hle
    norm_num [hcube] at hle'
  · by_contra hle
    push Not at hle
    have hle' := cubic_sub_self_strictMonoOn.monotoneOn
      (by norm_num : (1 : ℝ) ≤ 4 / 3) h1.le hle
    norm_num [hcube] at hle'

private lemma plastic_quad_factor_pos (x : ℝ) :
    0 < x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1) := by
  have hlo : (33 : ℝ) / 25 < plasticNumber := plasticNumber_bounds.1
  have hdisc : 4 < 3 * plasticNumber ^ 2 := by nlinarith
  have hident : x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1) =
      (x + plasticNumber / 2) ^ 2 + (3 * plasticNumber ^ 2 - 4) / 4 := by
    ring
  rw [hident]
  linarith [sq_nonneg (x + plasticNumber / 2)]

private lemma plastic_cubic_sub_factor (x : ℝ) :
    x ^ 3 - x - 1 =
      (x - plasticNumber) * (x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1)) := by
  linear_combination plasticNumber_cube

/-- Order characterization below `Real.plasticNumber`: `x < plasticNumber ↔ x ^ 3 < x + 1`. -/
theorem lt_plasticNumber_iff {x : ℝ} : x < plasticNumber ↔ x ^ 3 < x + 1 := by
  have hpos := plastic_quad_factor_pos x
  have hfac := plastic_cubic_sub_factor x
  constructor
  · intro hlt
    have hneg : x ^ 3 - x - 1 < 0 := by
      rw [hfac]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith
  · intro hlt
    have hneg :
        (x - plasticNumber) * (x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1)) < 0 := by
      rw [← hfac]
      linarith
    have hsub : x - plasticNumber < 0 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_nonneg hge hpos.le) hneg
    linarith

/-- Order characterization above `Real.plasticNumber`: `plasticNumber < x ↔ x + 1 < x ^ 3`. -/
theorem plasticNumber_lt_iff {x : ℝ} : plasticNumber < x ↔ x + 1 < x ^ 3 := by
  have hpos := plastic_quad_factor_pos x
  have hfac := plastic_cubic_sub_factor x
  constructor
  · intro hlt
    have hgt : 0 < x ^ 3 - x - 1 := by
      rw [hfac]
      exact mul_pos (sub_pos.mpr hlt) hpos
    linarith
  · intro hlt
    have hgt :
        0 < (x - plasticNumber) * (x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1)) := by
      rw [← hfac]
      linarith
    have hsub : 0 < x - plasticNumber := pos_of_mul_pos_left hgt hpos.le
    linarith

/-- Global uniqueness characterization of `Real.plasticNumber` on `ℝ`:
`x ^ 3 = x + 1 ↔ x = plasticNumber`. -/
theorem cube_eq_add_one_iff {x : ℝ} : x ^ 3 = x + 1 ↔ x = plasticNumber := by
  have hpos := plastic_quad_factor_pos x
  have hfac := plastic_cubic_sub_factor x
  constructor
  · intro h
    have h0 :
        (x - plasticNumber) * (x ^ 2 + plasticNumber * x + (plasticNumber ^ 2 - 1)) = 0 := by
      rw [← hfac]
      linarith
    rcases mul_eq_zero.mp h0 with hsub | hquad
    · linarith
    · linarith
  · rintro rfl
    exact plasticNumber_cube

/-- Existence and uniqueness of a real solution to `x ^ 3 = x + 1`. -/
theorem existsUnique_cube_eq_add_one : ∃! x : ℝ, x ^ 3 = x + 1 :=
  ⟨plasticNumber, plasticNumber_cube, fun _ hx ↦ cube_eq_add_one_iff.mp hx⟩

end Real

/-! ### 3. Binet formulas, two-sided exponential bounds, and asymptotic orders -/

namespace Nat

private lemma goldenRatio_pow_add_two (k : ℕ) :
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
  calc Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by
        rw [pow_add]
    _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by rw [pow_succ]; ring

/-- **Binet's formula** for Fibonacci numbers in terms of `Real.goldenRatio`. -/
theorem cast_fib_eq_goldenRatio (n : ℕ) :
    (fib n : ℝ) = (Real.goldenRatio ^ n - (1 - Real.goldenRatio) ^ n) / Real.sqrt 5 := by
  rw [Real.coe_fib_eq, Real.one_sub_goldenConj]

/-- **Binet's formula** for companion Lucas numbers in terms of `Real.goldenRatio`. -/
theorem cast_lucas_eq_goldenRatio (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + (1 - Real.goldenRatio) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp
  | more n ih0 ih1 =>
    rw [lucas_add_two, Nat.cast_add, ih0, ih1, Real.one_sub_goldenConj]
    have hphi : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hpsi : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    calc Real.goldenRatio ^ n + Real.goldenConj ^ n +
            (Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1))
        = Real.goldenRatio ^ n * (Real.goldenRatio + 1) +
            Real.goldenConj ^ n * (Real.goldenConj + 1) := by
          rw [pow_succ Real.goldenRatio, pow_succ Real.goldenConj]
          ring
      _ = Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2) := by
          rw [← hphi, ← hpsi, ← pow_add, ← pow_add]

private lemma cast_fib_le_goldenRatio_pow_succ (k : ℕ) :
    (fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, fib_add_two, Nat.cast_add]
    have hpow := goldenRatio_pow_add_two k
    linarith

/-- Exponential upper bound `(fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1)` for all `1 ≤ n`. -/
theorem cast_fib_le_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) :
    (fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using cast_fib_le_goldenRatio_pow_succ k

/-- Exponential upper bound `(fib n : ℝ) ≤ Real.goldenRatio ^ n` for all `n : ℕ`. -/
theorem cast_fib_le_goldenRatio_pow_self (n : ℕ) :
    (fib n : ℝ) ≤ Real.goldenRatio ^ n := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (cast_fib_le_goldenRatio_pow hn).trans
      (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.sub_le n 1))

private lemma goldenRatio_pow_le_cast_fib_succ (k : ℕ) :
    Real.goldenRatio ^ (k + 1) * Real.goldenRatio⁻¹ ^ 2 ≤ (fib (k + 1) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have hlt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    calc Real.goldenRatio ^ 1 * Real.goldenRatio⁻¹ ^ 2 = Real.goldenRatio⁻¹ := by
          field_simp [Real.goldenRatio_ne_zero]
      _ ≤ 1 := hlt.le
      _ = (fib 1 : ℝ) := by simp
  | one =>
    have hf2 : fib (1 + 1) = 1 := fib_two
    calc Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ 2 = 1 := by
          field_simp [Real.goldenRatio_ne_zero]
      _ ≤ (fib (1 + 1) : ℝ) := by rw [hf2]; norm_num
  | more k ih0 ih1 =>
    rw [show k + 1 + 1 = k + 2 from rfl] at ih1
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, fib_add_two, Nat.cast_add]
    have hpow : Real.goldenRatio ^ (k + 3) =
        Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ (k + 2) :=
      goldenRatio_pow_add_two (k + 1)
    rw [hpow, add_mul]
    linarith

/-- Exponential lower bound `Real.goldenRatio ^ n * Real.goldenRatio⁻¹ ^ 2 ≤ (fib n : ℝ)` for
all `1 ≤ n`. -/
theorem goldenRatio_pow_le_cast_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ n * Real.goldenRatio⁻¹ ^ 2 ≤ (fib n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact goldenRatio_pow_le_cast_fib_succ k

private lemma cast_lucas_le_goldenRatio_pow_succ (k : ℕ) :
    (lucas (k + 1) : ℝ) ≤ Real.goldenRatio ^ (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have h : (1 : ℝ) ≤ Real.goldenRatio ^ 2 := one_le_pow₀ Real.one_lt_goldenRatio.le
    simpa using h
  | one =>
    have hsq5 : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hphi32 : (3 : ℝ) / 2 < Real.goldenRatio := by
      rw [Real.goldenRatio]
      linarith
    have hpow3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
    have hl2 : (lucas 2 : ℝ) = 3 := by rw [lucas_two]; norm_num
    calc (lucas (1 + 1) : ℝ) = (lucas 2 : ℝ) := rfl
      _ = 3 := hl2
      _ ≤ 2 * Real.goldenRatio + 1 := by linarith
      _ = Real.goldenRatio ^ 3 := hpow3.symm
  | more k ih0 ih1 =>
    rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at ih1
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucas_add_two, Nat.cast_add]
    have hpow : Real.goldenRatio ^ (k + 4) =
        Real.goldenRatio ^ (k + 2) + Real.goldenRatio ^ (k + 3) :=
      goldenRatio_pow_add_two (k + 2)
    linarith

/-- Exponential upper bound `(lucas n : ℝ) ≤ Real.goldenRatio ^ (n + 1)` for all `1 ≤ n`. -/
theorem cast_lucas_le_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) :
    (lucas n : ℝ) ≤ Real.goldenRatio ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cast_lucas_le_goldenRatio_pow_succ k

private lemma goldenRatio_pow_le_cast_lucas_succ (k : ℕ) :
    Real.goldenRatio ^ k ≤ (lucas (k + 1) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hl2 : (lucas 2 : ℝ) = 3 := by rw [lucas_two]; norm_num
    calc Real.goldenRatio ^ 1 = Real.goldenRatio := by ring
      _ ≤ 2 := Real.goldenRatio_lt_two.le
      _ ≤ 3 := by norm_num
      _ = (lucas 2 : ℝ) := hl2.symm
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucas_add_two, Nat.cast_add]
    have hpow := goldenRatio_pow_add_two k
    linarith

/-- Exponential lower bound `Real.goldenRatio ^ (n - 1) ≤ (lucas n : ℝ)` for all `1 ≤ n`. -/
theorem goldenRatio_pow_le_cast_lucas {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ (n - 1) ≤ (lucas n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using goldenRatio_pow_le_cast_lucas_succ k

private lemma cast_padovan_add_five_le_plasticNumber_pow :
    ∀ k : ℕ, (padovan (k + 5) : ℝ) ≤ Real.plasticNumber ^ k
  | 0 => by rw [padovan_five]; norm_num
  | 1 => by
    rw [padovan_six]
    simpa using Real.one_lt_plasticNumber.le
  | 2 => by
    have h : (1 : ℝ) ≤ Real.plasticNumber ^ 2 := one_le_pow₀ Real.one_lt_plasticNumber.le
    rw [padovan_seven]
    simpa using h
  | m + 3 => by
    have h1 := cast_padovan_add_five_le_plasticNumber_pow (m + 1)
    have h0 := cast_padovan_add_five_le_plasticNumber_pow m
    have hpow := Real.plasticNumber_pow_add_three m
    rw [show m + 3 + 5 = (m + 5) + 3 from rfl, padovan_add_three, Nat.cast_add]
    rw [show m + 5 + 1 = (m + 1) + 5 from rfl]
    linarith

/-- Exponential upper bound `(padovan (n + 4) : ℝ) ≤ Real.plasticNumber ^ (n - 1)`
for all `1 ≤ n`. -/
theorem cast_padovan_add_four_le_plasticNumber_pow {n : ℕ} (hn : 1 ≤ n) :
    (padovan (n + 4) : ℝ) ≤ Real.plasticNumber ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_assoc] using cast_padovan_add_five_le_plasticNumber_pow k

/-- Exponential upper bound `(padovan n : ℝ) ≤ Real.plasticNumber ^ (n - 5)`
for all `5 ≤ n`. -/
theorem cast_padovan_le_plasticNumber_pow {n : ℕ} (hn : 5 ≤ n) :
    (padovan n : ℝ) ≤ Real.plasticNumber ^ (n - 5) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using cast_padovan_add_five_le_plasticNumber_pow k

/-- Exponential upper bound `(padovan n : ℝ) ≤ Real.plasticNumber ^ n` for all `n : ℕ`. -/
theorem cast_padovan_le_plasticNumber_pow_self (n : ℕ) :
    (padovan n : ℝ) ≤ Real.plasticNumber ^ n := by
  have hpos := Real.plasticNumber_pos
  rcases lt_or_ge n 5 with hn | hn
  · interval_cases n
    · simp
    · rw [padovan_one, Nat.cast_zero]
      positivity
    · rw [padovan_two, Nat.cast_zero]
      positivity
    · have h : (1 : ℝ) ≤ Real.plasticNumber ^ 3 := one_le_pow₀ Real.one_lt_plasticNumber.le
      rw [padovan_three]
      simpa using h
    · rw [padovan_four, Nat.cast_zero]
      positivity
  · exact (cast_padovan_le_plasticNumber_pow hn).trans
      (pow_le_pow_right₀ Real.one_lt_plasticNumber.le (Nat.sub_le n 5))

private lemma plasticNumber_pow_le_cast_padovan_add_five :
    ∀ k : ℕ, Real.plasticNumber ^ (k + 1) * Real.plasticNumber⁻¹ ^ 4 ≤ (padovan (k + 5) : ℝ)
  | 0 => by
    have hle : Real.plasticNumber⁻¹ ^ 3 ≤ 1 :=
      pow_le_one₀ Real.inv_plasticNumber_pos.le Real.inv_plasticNumber_lt_one.le
    calc Real.plasticNumber ^ 1 * Real.plasticNumber⁻¹ ^ 4 = Real.plasticNumber⁻¹ ^ 3 := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ 1 := hle
      _ = (padovan 5 : ℝ) := by rw [padovan_five]; norm_num
  | 1 => by
    have hle : Real.plasticNumber⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ Real.inv_plasticNumber_pos.le Real.inv_plasticNumber_lt_one.le
    calc Real.plasticNumber ^ 2 * Real.plasticNumber⁻¹ ^ 4 = Real.plasticNumber⁻¹ ^ 2 := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ 1 := hle
      _ = (padovan 6 : ℝ) := by rw [padovan_six]; norm_num
  | 2 => by
    calc Real.plasticNumber ^ 3 * Real.plasticNumber⁻¹ ^ 4 = Real.plasticNumber⁻¹ := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ 1 := Real.inv_plasticNumber_lt_one.le
      _ = (padovan 7 : ℝ) := by rw [padovan_seven]; norm_num
  | m + 3 => by
    have h1 := plasticNumber_pow_le_cast_padovan_add_five (m + 1)
    have h0 := plasticNumber_pow_le_cast_padovan_add_five m
    have hpow := Real.plasticNumber_pow_add_three (m + 1)
    rw [show m + 3 + 5 = (m + 5) + 3 from rfl, padovan_add_three, Nat.cast_add]
    rw [show m + 5 + 1 = (m + 1) + 5 from rfl, show m + 3 + 1 = (m + 1) + 3 from rfl]
    rw [hpow, add_mul]
    linarith

/-- Exponential lower bound
`Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 4 ≤ (padovan (n + 4) : ℝ)` for all `1 ≤ n`. -/
theorem plasticNumber_pow_le_cast_padovan_add_four {n : ℕ} (hn : 1 ≤ n) :
    Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 4 ≤ (padovan (n + 4) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact plasticNumber_pow_le_cast_padovan_add_five k

/-- Exponential lower bound
`Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 8 ≤ (padovan n : ℝ)` for all `5 ≤ n`. -/
theorem plasticNumber_pow_le_cast_padovan {n : ℕ} (hn : 5 ≤ n) :
    Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 8 ≤ (padovan n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlo := plasticNumber_pow_le_cast_padovan_add_five k
  have heq : Real.plasticNumber ^ (k + 5) * Real.plasticNumber⁻¹ ^ 8 =
      Real.plasticNumber ^ (k + 1) * Real.plasticNumber⁻¹ ^ 4 := by
    calc Real.plasticNumber ^ (k + 5) * Real.plasticNumber⁻¹ ^ 8
        = Real.plasticNumber ^ (k + 1) * (Real.plasticNumber * Real.plasticNumber⁻¹) ^ 4 *
            Real.plasticNumber⁻¹ ^ 4 := by ring
      _ = Real.plasticNumber ^ (k + 1) * Real.plasticNumber⁻¹ ^ 4 := by
          rw [mul_inv_cancel₀ Real.plasticNumber_ne_zero, one_pow, mul_one]
  rwa [heq]

private lemma cast_perrin_le_plasticNumber_pow_succ :
    ∀ k : ℕ, (perrin (k + 1) : ℝ) ≤ Real.plasticNumber ^ (k + 2)
  | 0 => by
    simp only [zero_add, perrin_one, Nat.cast_zero]
    positivity
  | 1 => by
    rw [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl, perrin_two, Real.plasticNumber_cube]
    norm_num
    linarith [Real.one_lt_plasticNumber]
  | 2 => by
    have hlo : (33 : ℝ) / 25 < Real.plasticNumber := Real.plasticNumber_bounds.1
    have hpow4 : Real.plasticNumber ^ 4 = Real.plasticNumber ^ 2 + Real.plasticNumber := by
      simpa using Real.plasticNumber_pow_add_three 1
    rw [show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl, perrin_three, hpow4]
    norm_num
    nlinarith
  | m + 3 => by
    have h1 := cast_perrin_le_plasticNumber_pow_succ (m + 1)
    have h0 := cast_perrin_le_plasticNumber_pow_succ m
    have hpow := Real.plasticNumber_pow_add_three (m + 2)
    rw [show m + 3 + 1 = (m + 1) + 3 from rfl, perrin_add_three, Nat.cast_add]
    rw [show m + 3 + 2 = (m + 2) + 3 from rfl, hpow]
    linarith

/-- Exponential upper bound `(perrin n : ℝ) ≤ Real.plasticNumber ^ (n + 1)` for all `1 ≤ n`. -/
theorem cast_perrin_le_plasticNumber_pow {n : ℕ} (hn : 1 ≤ n) :
    (perrin n : ℝ) ≤ Real.plasticNumber ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cast_perrin_le_plasticNumber_pow_succ k

private lemma plasticNumber_pow_le_cast_perrin_add_two :
    ∀ k : ℕ, Real.plasticNumber ^ (k + 2) * Real.plasticNumber⁻¹ ^ 2 ≤ (perrin (k + 2) : ℝ)
  | 0 => by
    calc Real.plasticNumber ^ 2 * Real.plasticNumber⁻¹ ^ 2 = 1 := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ (perrin 2 : ℝ) := by norm_num
  | 1 => by
    have hup := Real.plasticNumber_bounds.2
    calc Real.plasticNumber ^ 3 * Real.plasticNumber⁻¹ ^ 2 = Real.plasticNumber := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ (perrin 3 : ℝ) := by norm_num; linarith
  | 2 => by
    have hpos := Real.plasticNumber_pos
    have hup := Real.plasticNumber_bounds.2
    calc Real.plasticNumber ^ 4 * Real.plasticNumber⁻¹ ^ 2 = Real.plasticNumber ^ 2 := by
          field_simp [Real.plasticNumber_ne_zero]
      _ ≤ (perrin 4 : ℝ) := by norm_num; nlinarith
  | m + 3 => by
    have h1 := plasticNumber_pow_le_cast_perrin_add_two (m + 1)
    have h0 := plasticNumber_pow_le_cast_perrin_add_two m
    have hpow := Real.plasticNumber_pow_add_three (m + 2)
    rw [show m + 3 + 2 = (m + 2) + 3 from rfl, perrin_add_three, Nat.cast_add, hpow, add_mul]
    linarith

/-- Exponential lower bound `Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 2 ≤ (perrin n : ℝ)`
for all `2 ≤ n`. -/
theorem plasticNumber_pow_le_cast_perrin {n : ℕ} (hn : 2 ≤ n) :
    Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 2 ≤ (perrin n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact plasticNumber_pow_le_cast_perrin_add_two k

private lemma isTheta_atTop_of_bounds {f g : ℕ → ℝ} {N : ℕ} {c₁ c₂ : ℝ}
    (hf : ∀ n, N ≤ n → 0 ≤ f n) (hg : ∀ n, N ≤ n → 0 ≤ g n)
    (hup : ∀ n, N ≤ n → f n ≤ c₁ * g n) (hlo : ∀ n, N ≤ n → g n ≤ c₂ * f n) :
    f =Θ[Filter.atTop] g := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₁, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨c₂, ?_⟩⟩
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf n hn), abs_of_nonneg (hg n hn)] using hup n hn
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf n hn), abs_of_nonneg (hg n hn)] using hlo n hn

/-- Asymptotic growth equivalence `(fun n ↦ (fib n : ℝ)) =Θ[Filter.atTop] (fun n ↦ φ ^ n)`. -/
theorem isTheta_fib_goldenRatio_pow :
    (fun n : ℕ ↦ (fib n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.goldenRatio ^ n) := by
  refine isTheta_atTop_of_bounds (N := 1) (c₁ := 1) (c₂ := Real.goldenRatio ^ 2)
    (fun n _ ↦ Nat.cast_nonneg _)
    (fun n _ ↦ pow_nonneg Real.goldenRatio_pos.le n)
    (fun n _ ↦ by simpa using cast_fib_le_goldenRatio_pow_self n)
    (fun n hn ↦ ?_)
  calc Real.goldenRatio ^ n = Real.goldenRatio ^ 2 * (Real.goldenRatio ^ n *
          Real.goldenRatio⁻¹ ^ 2) := by field_simp [Real.goldenRatio_ne_zero]
    _ ≤ Real.goldenRatio ^ 2 * (fib n : ℝ) :=
        mul_le_mul_of_nonneg_left (goldenRatio_pow_le_cast_fib hn) (by positivity)

/-- Asymptotic growth equivalence `(fun n ↦ (lucas n : ℝ)) =Θ[Filter.atTop] (fun n ↦ φ ^ n)`. -/
theorem isTheta_lucas_goldenRatio_pow :
    (fun n : ℕ ↦ (lucas n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.goldenRatio ^ n) := by
  refine isTheta_atTop_of_bounds (N := 1) (c₁ := Real.goldenRatio) (c₂ := Real.goldenRatio)
    (fun n _ ↦ Nat.cast_nonneg _)
    (fun n _ ↦ pow_nonneg Real.goldenRatio_pos.le n)
    (fun n hn ↦ ?_)
    (fun n hn ↦ ?_)
  · calc (lucas n : ℝ) ≤ Real.goldenRatio ^ (n + 1) := cast_lucas_le_goldenRatio_pow hn
      _ = Real.goldenRatio * Real.goldenRatio ^ n := by rw [pow_add, pow_one, mul_comm]
  · calc Real.goldenRatio ^ n = Real.goldenRatio * Real.goldenRatio ^ (n - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rw [show k + 1 - 1 = k by omega, pow_add, pow_one, mul_comm]
      _ ≤ Real.goldenRatio * (lucas n : ℝ) :=
          mul_le_mul_of_nonneg_left (goldenRatio_pow_le_cast_lucas hn) Real.goldenRatio_pos.le

/-- Asymptotic growth equivalence
`(fun n ↦ (padovan n : ℝ)) =Θ[Filter.atTop] (fun n ↦ Real.plasticNumber ^ n)`. -/
theorem isTheta_padovan_plasticNumber_pow :
    (fun n : ℕ ↦ (padovan n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.plasticNumber ^ n) := by
  refine isTheta_atTop_of_bounds (N := 5) (c₁ := 1) (c₂ := Real.plasticNumber ^ 8)
    (fun n _ ↦ Nat.cast_nonneg _)
    (fun n _ ↦ pow_nonneg Real.plasticNumber_pos.le n)
    (fun n _ ↦ by simpa using cast_padovan_le_plasticNumber_pow_self n)
    (fun n hn ↦ ?_)
  calc Real.plasticNumber ^ n = Real.plasticNumber ^ 8 * (Real.plasticNumber ^ n *
          Real.plasticNumber⁻¹ ^ 8) := by field_simp [Real.plasticNumber_ne_zero]
    _ ≤ Real.plasticNumber ^ 8 * (padovan n : ℝ) :=
        mul_le_mul_of_nonneg_left (plasticNumber_pow_le_cast_padovan hn) (by positivity)

/-- Asymptotic growth equivalence
`(fun n ↦ (padovan (n + 4) : ℝ)) =Θ[Filter.atTop] (fun n ↦ Real.plasticNumber ^ n)`. -/
theorem isTheta_padovan_add_four_plasticNumber_pow :
    (fun n : ℕ ↦ (padovan (n + 4) : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.plasticNumber ^ n) := by
  refine isTheta_atTop_of_bounds (N := 1) (c₁ := 1) (c₂ := Real.plasticNumber ^ 4)
    (fun n _ ↦ Nat.cast_nonneg _)
    (fun n _ ↦ pow_nonneg Real.plasticNumber_pos.le n)
    (fun n hn ↦ ?_)
    (fun n hn ↦ ?_)
  · simpa using (cast_padovan_add_four_le_plasticNumber_pow hn).trans
      (pow_le_pow_right₀ Real.one_lt_plasticNumber.le (Nat.sub_le n 1))
  · calc Real.plasticNumber ^ n = Real.plasticNumber ^ 4 * (Real.plasticNumber ^ n *
            Real.plasticNumber⁻¹ ^ 4) := by field_simp [Real.plasticNumber_ne_zero]
      _ ≤ Real.plasticNumber ^ 4 * (padovan (n + 4) : ℝ) :=
          mul_le_mul_of_nonneg_left (plasticNumber_pow_le_cast_padovan_add_four hn) (by positivity)

/-- Asymptotic growth equivalence
`(fun n ↦ (perrin n : ℝ)) =Θ[Filter.atTop] (fun n ↦ Real.plasticNumber ^ n)`. -/
theorem isTheta_perrin_plasticNumber_pow :
    (fun n : ℕ ↦ (perrin n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.plasticNumber ^ n) := by
  refine isTheta_atTop_of_bounds (N := 2)
    (c₁ := Real.plasticNumber) (c₂ := Real.plasticNumber ^ 2)
    (fun n _ ↦ Nat.cast_nonneg _)
    (fun n _ ↦ pow_nonneg Real.plasticNumber_pos.le n)
    (fun n hn ↦ ?_)
    (fun n hn ↦ ?_)
  · calc (perrin n : ℝ) ≤ Real.plasticNumber ^ (n + 1) :=
          cast_perrin_le_plasticNumber_pow (le_trans (by decide) hn)
      _ = Real.plasticNumber * Real.plasticNumber ^ n := by rw [pow_add, pow_one, mul_comm]
  · calc Real.plasticNumber ^ n = Real.plasticNumber ^ 2 * (Real.plasticNumber ^ n *
            Real.plasticNumber⁻¹ ^ 2) := by field_simp [Real.plasticNumber_ne_zero]
      _ ≤ Real.plasticNumber ^ 2 * (perrin n : ℝ) :=
          mul_le_mul_of_nonneg_left (plasticNumber_pow_le_cast_perrin hn) (by positivity)

end Nat
