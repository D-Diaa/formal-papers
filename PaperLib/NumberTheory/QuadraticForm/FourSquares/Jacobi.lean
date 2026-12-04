/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs

import PaperLib.NumberTheory.QuadraticForm.FourSquares.HurwitzShell

/-!
# Jacobi's Four-Square Theorem and Two-Square Cauchy Convolution

This module proves **Jacobi's Four-Square Theorem** and its Cauchy convolution with two-square
representation numbers under standard Lean axioms, building on the Hurwitz maximal-order norm-shell
counts in `PaperLib.NumberTheory.QuadraticForm.FourSquares.HurwitzShell`:

1. **Finite four-square shells and Lipschitz–Hurwitz comparison**: defines
   `PaperLib.Nat.fourSquareShell n` and `PaperLib.Nat.fourSquareCount n`, identifies
   `fourSquareCount n` with the `Even x.d` subshell of `HurwitzQuaternion.normShell n`, proves
   full equality for even `n`, and establishes the `3`-to-`1` orbit partition under
   `ω = ⟨0, 0, 0, -1⟩` (`ω ^ 3 = 1`) for odd `n`.
2. **Jacobi's Four-Square Theorem**: proves `PaperLib.Nat.fourSquareCount_of_odd`,
   `PaperLib.Nat.fourSquareCount_two_pow_mul_of_odd`,
   `PaperLib.Nat.fourSquareCount_eq_eight_mul_sum_divisors_not_four_dvd`,
   `PaperLib.Nat.fourSquareCount_eq_eight_mul_sigma_sub`, and
   `PaperLib.Nat.fourSquareCount_cast_int_eq`, together with concrete evaluations at `n = 2, 3, 4`.
3. **Two-square Cauchy convolution**: proves
   `PaperLib.Nat.fourSquareCount_eq_sum_reprCount_mk_one_zero_one`, expressing `r₄(n)` as
   `∑ k ∈ range (n + 1), r₂(k) * r₂(n - k)` on `(TauCeti.BinaryQuadraticForm.mk 1 0 1).reprCount`.

## Main definitions

* `PaperLib.Nat.fourSquareShell`: finite shell of integer four-square representations of `n`.
* `PaperLib.Nat.fourSquareCount`: the four-square representation count
  `r₄(n) = (fourSquareShell n).card`.

## Main results

* `PaperLib.Nat.fourSquareShell_def`, `PaperLib.Nat.mem_fourSquareShell_iff`,
  `PaperLib.Nat.fourSquareCount_def`, `PaperLib.Nat.fourSquareCount_zero`,
  `PaperLib.Nat.fourSquareCount_one`: defining formulas, membership, and base evaluations.
* `PaperLib.Nat.fourSquareCount_of_odd`, `PaperLib.Nat.fourSquareCount_two_pow_mul_of_odd`,
  `PaperLib.Nat.fourSquareCount_eq_eight_mul_sum_divisors_not_four_dvd`,
  `PaperLib.Nat.fourSquareCount_eq_eight_mul_sigma_sub`, `PaperLib.Nat.fourSquareCount_cast_int_eq`:
  Jacobi's four-square theorem in parity, divisor-sum, `σ₁`-difference, and `ℤ` forms.
* `PaperLib.Nat.fourSquareCount_eq_sum_reprCount_mk_one_zero_one`: Cauchy convolution of
  `fourSquareCount` with two-square representation counts `r_{[1, 0, 1]}`.
* `PaperLib.Nat.fourSquareCount_two`, `PaperLib.Nat.fourSquareCount_three`,
  `PaperLib.Nat.fourSquareCount_four`: concrete evaluations and `4 ∣ n`-exclusion sharpness
  witnesses.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, doi:10.1093/oso/9780199219858.001.0001.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer,
  1990, doi:10.1007/978-1-4757-2103-4.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics **288**, Springer, 2021,
  doi:10.1007/978-3-030-56694-4.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999,
  doi:10.1007/978-1-4757-6568-7.

## Tags

Jacobi four-square theorem, Hurwitz quaternions, Lipschitz quaternions, representation number,
divisor sum, Cauchy convolution
-/

public section

namespace PaperLib.Nat

/-! ### Four-square shells and Jacobi's four-square theorem -/

/-- The finite shell `{x : Fin 4 → ℤ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = n}` of integer
four-square representations of `n`. -/
@[expose] def fourSquareShell (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(n : ℤ)) n).filter
    fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (n : ℤ)

/-- Defining formula for `PaperLib.Nat.fourSquareShell`. -/
theorem fourSquareShell_def (n : ℕ) :
    fourSquareShell n =
      (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(n : ℤ)) n).filter
        fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (n : ℤ) := rfl

/-- Membership in `PaperLib.Nat.fourSquareShell n` is equivalent to
`x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = n`. -/
@[simp, grind =] theorem mem_fourSquareShell_iff {n : ℕ} {x : Fin 4 → ℤ} :
    x ∈ fourSquareShell n ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (n : ℤ) := by
  simp only [fourSquareShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hn ↦ ⟨fun i ↦ ?_, hn⟩⟩
  have hle : x i ^ 2 ≤ (n : ℤ) := by
    fin_cases i <;> dsimp <;>
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hsq : x i ^ 2 ≤ (n : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (x i)]
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  exact abs_le.mp (by simpa [abs_of_nonneg hnn] using sq_le_sq.mp hsq)

/-- The four-square representation count `r₄(n) = (fourSquareShell n).card`. -/
@[expose] def fourSquareCount (n : ℕ) : ℕ := (fourSquareShell n).card

/-- Defining formula for `PaperLib.Nat.fourSquareCount`. -/
theorem fourSquareCount_def (n : ℕ) : fourSquareCount n = (fourSquareShell n).card := rfl

/-- `fourSquareCount 0 = 1`. -/
@[simp, grind =] theorem fourSquareCount_zero : fourSquareCount 0 = 1 := by
  have heq : fourSquareShell 0 = {fun _ ↦ 0} := by
    ext x; simp only [mem_fourSquareShell_iff, Finset.mem_singleton, Nat.cast_zero]
    constructor
    · intro h
      have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have h3 : x 3 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      ext i; fin_cases i <;> assumption
    · rintro rfl; simp
  rw [fourSquareCount_def, heq, Finset.card_singleton]

/-- `fourSquareCount 1 = 8`. -/
@[simp, grind =] theorem fourSquareCount_one : fourSquareCount 1 = 8 := by
  rw [fourSquareCount_def, fourSquareShell_def]; decide

private lemma card_fourSquareShell_eq_card_normShell_even_d (n : ℕ) :
    fourSquareCount n = ((HurwitzQuaternion.normShell n).filter fun x ↦ Even x.d).card := by
  rw [fourSquareCount_def]
  refine Finset.card_nbij' (fun x ↦ ⟨x 0 - x 3, x 1 - x 3, x 2 - x 3, 2 * x 3⟩)
    (fun h i ↦ match i.val with
      | 0 => h.a + h.d / 2
      | 1 => h.b + h.d / 2
      | 2 => h.c + h.d / 2
      | _ => h.d / 2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_fourSquareShell_iff] at hx
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨HurwitzQuaternion.mem_normShell_iff.mpr ?_,
      ⟨x 3, by ring⟩⟩)
    have h4 := HurwitzQuaternion.four_mul_normSq ⟨x 0 - x 3, x 1 - x 3, x 2 - x 3, 2 * x 3⟩
    have h4' : 4 * (⟨x 0 - x 3, x 1 - x 3, x 2 - x 3, 2 * x 3⟩ : HurwitzQuaternion).normSq =
        4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      rw [h4]; dsimp; ring
    linarith [h4']
  · intro h hh
    obtain ⟨hmem, k, hk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hh)
    have hdk : h.d = 2 * k := by omega
    rw [Finset.mem_coe, mem_fourSquareShell_iff]
    have h4 := HurwitzQuaternion.four_mul_normSq h
    rw [HurwitzQuaternion.mem_normShell_iff.mp hmem, hdk] at h4
    change (h.a + h.d / 2) ^ 2 + (h.b + h.d / 2) ^ 2 + (h.c + h.d / 2) ^ 2 + (h.d / 2) ^ 2 = (n : ℤ)
    have hdiv : h.d / 2 = k := by omega
    rw [hdiv]; linarith
  · intro x _
    ext i; fin_cases i
    · change (x 0 - x 3) + (2 * x 3) / 2 = x 0; omega
    · change (x 1 - x 3) + (2 * x 3) / 2 = x 1; omega
    · change (x 2 - x 3) + (2 * x 3) / 2 = x 2; omega
    · change (2 * x 3) / 2 = x 3; omega
  · intro h hh
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hh)
    ext
    · change (h.a + h.d / 2) - h.d / 2 = h.a; omega
    · change (h.b + h.d / 2) - h.d / 2 = h.b; omega
    · change (h.c + h.d / 2) - h.d / 2 = h.c; omega
    · change 2 * (h.d / 2) = h.d; omega

private lemma even_d_of_mem_normShell_of_even {n : ℕ} (heven : Even n)
    {x : HurwitzQuaternion} (hx : x ∈ HurwitzQuaternion.normShell n) : Even x.d := by
  have h4 := HurwitzQuaternion.four_mul_normSq x
  rw [HurwitzQuaternion.mem_normShell_iff.mp hx] at h4
  obtain ⟨m, hm⟩ := heven
  have hsum : (2 * x.a + x.d) ^ 2 + (2 * x.b + x.d) ^ 2 + (2 * x.c + x.d) ^ 2 + x.d ^ 2 =
      8 * m := by linarith
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨qd, hqd⟩ := Int.eight_dvd_sq_sub_one_of_odd (⟨k, hk⟩ : Odd x.d)
  obtain ⟨qa, hqa⟩ := Int.eight_dvd_sq_sub_one_of_odd (⟨x.a + k, by omega⟩ : Odd (2 * x.a + x.d))
  obtain ⟨qb, hqb⟩ := Int.eight_dvd_sq_sub_one_of_odd (⟨x.b + k, by omega⟩ : Odd (2 * x.b + x.d))
  obtain ⟨qc, hqc⟩ := Int.eight_dvd_sq_sub_one_of_odd (⟨x.c + k, by omega⟩ : Odd (2 * x.c + x.d))
  have hdiv : (8 : ℤ) ∣ 4 := ⟨m - qa - qb - qc - qd, by linarith [hsum, hqd, hqa, hqb, hqc]⟩
  exact absurd hdiv (by decide)

private lemma card_fourSquareShell_of_even {n : ℕ} (heven : Even n) :
    fourSquareCount n = (HurwitzQuaternion.normShell n).card := by
  rw [card_fourSquareShell_eq_card_normShell_even_d,
    Finset.filter_eq_self.mpr fun x hx ↦ even_d_of_mem_normShell_of_even heven hx]

private def hurwitzOmega : HurwitzQuaternion := ⟨0, 0, 0, -1⟩

private lemma hurwitzOmega_normSq : hurwitzOmega.normSq = 1 := by
  simp [HurwitzQuaternion.normSq_def, hurwitzOmega]

private lemma hurwitzOmega_cube : hurwitzOmega ^ 3 = 1 := by
  ext <;> decide

private lemma d_mul_hurwitzOmega (x : HurwitzQuaternion) :
    (x * hurwitzOmega).d = -x.a - x.b + x.c - x.d := by
  rw [HurwitzQuaternion.d_mul]; dsimp [hurwitzOmega]; ring

private lemma d_mul_hurwitzOmega_sq (x : HurwitzQuaternion) :
    (x * hurwitzOmega ^ 2).d = x.a + x.b - x.c := by
  have h2 : hurwitzOmega ^ 2 = ⟨-1, 0, 0, 1⟩ := by ext <;> decide
  rw [h2, HurwitzQuaternion.d_mul]; dsimp; ring

private lemma even_d_modEq_of_mem_normShell_of_odd {n : ℕ} (hodd : Odd n)
    {x : HurwitzQuaternion} (hx : x ∈ HurwitzQuaternion.normShell n) :
    ((Even x.d ∧ ¬ Even (x * hurwitzOmega).d ∧ ¬ Even (x * hurwitzOmega ^ 2).d) ∨
      (¬ Even x.d ∧ Even (x * hurwitzOmega).d ∧ ¬ Even (x * hurwitzOmega ^ 2).d) ∨
      (¬ Even x.d ∧ ¬ Even (x * hurwitzOmega).d ∧ Even (x * hurwitzOmega ^ 2).d)) := by
  have hnorm : x.normSq = n := HurwitzQuaternion.mem_normShell_iff.mp hx
  have hodd_n : (n : ℤ) % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hmod : x.normSq % 2 = 1 := by omega
  rw [HurwitzQuaternion.normSq_def] at hmod
  rw [d_mul_hurwitzOmega, d_mul_hurwitzOmega_sq]
  simp only [Int.even_iff]
  have ha := Int.sq_emod_two x.a; have hb := Int.sq_emod_two x.b
  have hc := Int.sq_emod_two x.c; have hd := Int.sq_emod_two x.d
  have h1 : (x.a * x.d) % 2 = ((x.a % 2) * (x.d % 2)) % 2 := Int.mul_emod _ _ _
  have h2 : (x.b * x.d) % 2 = ((x.b % 2) * (x.d % 2)) % 2 := Int.mul_emod _ _ _
  have h3 : (x.c * x.d) % 2 = ((x.c % 2) * (x.d % 2)) % 2 := Int.mul_emod _ _ _
  have ha0 : x.a % 2 = 0 ∨ x.a % 2 = 1 := Int.emod_two_eq_zero_or_one x.a
  have hb0 : x.b % 2 = 0 ∨ x.b % 2 = 1 := Int.emod_two_eq_zero_or_one x.b
  have hc0 : x.c % 2 = 0 ∨ x.c % 2 = 1 := Int.emod_two_eq_zero_or_one x.c
  have hd0 : x.d % 2 = 0 ∨ x.d % 2 = 1 := Int.emod_two_eq_zero_or_one x.d
  rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;>
    rcases hc0 with hc0 | hc0 <;> rcases hd0 with hd0 | hd0 <;>
    simp only [ha0, hb0, hc0, hd0] at h1 h2 h3 <;> omega

private lemma hurwitzOmega_mul_star : hurwitzOmega * star hurwitzOmega = 1 := by
  rw [HurwitzQuaternion.mul_star_self, hurwitzOmega_normSq, Int.cast_one]

private lemma hurwitzOmega_pow_cancel {k : ℕ} {y₁ y₂ : HurwitzQuaternion}
    (h : y₁ * hurwitzOmega ^ k = y₂ * hurwitzOmega ^ k) : y₁ = y₂ := by
  induction k with
  | zero => simpa using h
  | succ k ihk =>
    apply ihk
    have h' := congrArg (· * star hurwitzOmega) h
    simp only [pow_succ, ← mul_assoc] at h'
    rwa [mul_assoc _ hurwitzOmega (star hurwitzOmega), hurwitzOmega_mul_star, mul_one,
      mul_assoc _ hurwitzOmega (star hurwitzOmega), hurwitzOmega_mul_star, mul_one] at h'

private lemma hurwitzOmega_pow_mod_three (m : ℕ) :
    hurwitzOmega ^ m = hurwitzOmega ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hurwitzOmega_cube, one_pow, one_mul]

private lemma eq_index_of_mul_hurwitzOmega_pow_eq {n : ℕ} (hodd : Odd n)
    {x₁ x₂ : HurwitzQuaternion} (hx₂_mem : x₂ ∈ HurwitzQuaternion.normShell n)
    (hx₁_even : Even x₁.d) (hx₂_even : Even x₂.d) {j₁ j₂ : ℕ}
    (hj₁ : j₁ ∈ ({0, 1, 2} : Finset ℕ)) (hj₂ : j₂ ∈ ({0, 1, 2} : Finset ℕ))
    (heq : x₁ * hurwitzOmega ^ j₁ = x₂ * hurwitzOmega ^ j₂) : j₁ = j₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
  by_contra hne
  have hmul : x₁ = x₂ * hurwitzOmega ^ ((j₂ + (3 - j₁)) % 3) := by
    have h' := congrArg (· * hurwitzOmega ^ (3 - j₁)) heq
    rw [mul_assoc, ← pow_add, show j₁ + (3 - j₁) = 3 by omega, hurwitzOmega_cube, mul_one,
      mul_assoc, ← pow_add, hurwitzOmega_pow_mod_three] at h'
    exact h'
  have htri := even_d_modEq_of_mem_normShell_of_odd hodd hx₂_mem
  have hmod : (j₂ + (3 - j₁)) % 3 = 1 ∨ (j₂ + (3 - j₁)) % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · rw [h1, pow_one] at hmul
    have hev : Even (x₂ * hurwitzOmega).d := by rw [← hmul]; exact hx₁_even
    rcases htri with ⟨_, hbad, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ <;> contradiction
  · rw [h2] at hmul
    have hev : Even (x₂ * hurwitzOmega ^ 2).d := by rw [← hmul]; exact hx₁_even
    rcases htri with ⟨_, _, hbad⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ <;> contradiction

private lemma three_mul_fourSquareCount_of_odd {n : ℕ} (hodd : Odd n) :
    3 * fourSquareCount n = (HurwitzQuaternion.normShell n).card := by
  rw [card_fourSquareShell_eq_card_normShell_even_d,
    show (3 : ℕ) = ({0, 1, 2} : Finset ℕ).card by decide, mul_comm, ← Finset.card_product]
  refine Finset.card_bij (fun xj _ ↦ xj.1 * hurwitzOmega ^ xj.2) ?_ ?_ ?_
  · rintro ⟨x, j⟩ hxj
    obtain ⟨hx, hj⟩ := Finset.mem_product.mp hxj
    have hx_mem := (Finset.mem_filter.mp hx).1
    rw [HurwitzQuaternion.mem_normShell_iff] at hx_mem ⊢
    rw [HurwitzQuaternion.normSq_mul, hx_mem]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · simp
    · simp [hurwitzOmega_normSq]
    · simp [sq, HurwitzQuaternion.normSq_mul, hurwitzOmega_normSq]
  · rintro ⟨x₁, j₁⟩ hx₁ ⟨x₂, j₂⟩ hx₂ heq
    obtain ⟨hx₁', hj₁⟩ := Finset.mem_product.mp hx₁
    obtain ⟨hx₂', hj₂⟩ := Finset.mem_product.mp hx₂
    obtain ⟨_, hx₁_even⟩ := Finset.mem_filter.mp hx₁'
    obtain ⟨hx₂_mem, hx₂_even⟩ := Finset.mem_filter.mp hx₂'
    have hj_eq : j₁ = j₂ :=
      eq_index_of_mul_hurwitzOmega_pow_eq hodd hx₂_mem hx₁_even hx₂_even hj₁ hj₂ heq
    subst hj_eq
    exact Prod.ext (hurwitzOmega_pow_cancel heq) rfl
  · intro y hy
    have htri := even_d_modEq_of_mem_normShell_of_odd hodd hy
    have hy_norm : y.normSq = n := HurwitzQuaternion.mem_normShell_iff.mp hy
    rcases htri with ⟨he, _, _⟩ | ⟨_, he, _⟩ | ⟨_, _, he⟩
    · exact ⟨(y, 0), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hy, he⟩,
        by simp⟩, by simp⟩
    · refine ⟨(y * hurwitzOmega, 2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨HurwitzQuaternion.mem_normShell_iff.mpr (by
          rw [HurwitzQuaternion.normSq_mul, hy_norm, hurwitzOmega_normSq, mul_one]), he⟩,
        by simp⟩, ?_⟩
      dsimp only
      rw [mul_assoc, show hurwitzOmega * hurwitzOmega ^ 2 = hurwitzOmega ^ 3 by ext <;> decide,
        hurwitzOmega_cube, mul_one]
    · refine ⟨(y * hurwitzOmega ^ 2, 1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨HurwitzQuaternion.mem_normShell_iff.mpr (by
          rw [HurwitzQuaternion.normSq_mul, hy_norm, sq, HurwitzQuaternion.normSq_mul,
            hurwitzOmega_normSq, mul_one, mul_one]), he⟩,
        by simp⟩, ?_⟩
      dsimp only
      rw [pow_one, mul_assoc,
        show hurwitzOmega ^ 2 * hurwitzOmega = hurwitzOmega ^ 3 by ext <;> decide,
        hurwitzOmega_cube, mul_one]

/-- **Jacobi's Four-Square Theorem (odd case)**: for every odd natural number `n`,
`fourSquareCount n = 8 * ArithmeticFunction.sigma 1 n`. -/
theorem fourSquareCount_of_odd {n : ℕ} (hn : Odd n) :
    fourSquareCount n = 8 * ArithmeticFunction.sigma 1 n := by
  have h3 := three_mul_fourSquareCount_of_odd hn
  rw [HurwitzQuaternion.card_normShell_of_odd hn] at h3
  omega

/-- **Jacobi's Four-Square Theorem (`2^t * m` case)**: for `0 < t` and odd `m`,
`fourSquareCount (2 ^ t * m) = 24 * ArithmeticFunction.sigma 1 m`. -/
theorem fourSquareCount_two_pow_mul_of_odd {t m : ℕ} (ht : 0 < t) (hm : Odd m) :
    fourSquareCount (2 ^ t * m) = 24 * ArithmeticFunction.sigma 1 m := by
  have heven : Even (2 ^ t * m) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt ht)
    rw [pow_succ', mul_assoc]
    exact even_two_mul _
  rw [card_fourSquareShell_of_even heven,
    HurwitzQuaternion.card_normShell_eq_twenty_four_mul_sum_odd_divisors
      (mul_pos (pow_pos (by decide) t) hm.pos),
    HurwitzQuaternion.sum_odd_divisors_two_pow_mul hm]

private lemma sum_divisors_not_four_dvd {t m : ℕ} (ht : 0 < t) (hm : Odd m) :
    ∑ d ∈ (2 ^ t * m).divisors with ¬ 4 ∣ d, d = 3 * ArithmeticFunction.sigma 1 m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hpart : ((2 ^ t * m).divisors.filter fun d ↦ ¬ 4 ∣ d) =
      (((2 ^ t).divisors.filter fun a ↦ ¬ 4 ∣ a) ×ˢ m.divisors).image
        fun p ↦ p.1 * p.2 := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, hnz⟩, hn4⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hnz (zero_dvd_iff.mp hd)
      set a := 2 ^ d.factorization 2
      set b := ordCompl[2] d
      have hab : a * b = d := Nat.ordProj_mul_ordCompl_eq_self d 2
      have ha_dvd : a ∣ 2 ^ t := by
        have hcop_am : a.Coprime m :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
            intro h2; exact absurd (Nat.odd_iff.mp hm) (by omega))).pow_left _
        exact hcop_am.dvd_of_dvd_mul_right (dvd_trans ⟨b, hab.symm⟩ hd)
      have hb_dvd : b ∣ m := by
        have hnd : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two hd0
        have hcop_b : b.Coprime (2 ^ t) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm.pow_right t
        exact hcop_b.dvd_of_dvd_mul_left (dvd_trans ⟨a, by rw [mul_comm]; exact hab.symm⟩ hd)
      refine ⟨(a, b), ⟨⟨⟨ha_dvd, pow_ne_zero t (by decide)⟩,
        fun h4a ↦ hn4 (hab ▸ dvd_mul_of_dvd_left h4a b)⟩, ⟨hb_dvd, hm0⟩⟩, hab⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hn4a⟩, hb⟩, rfl⟩
      refine ⟨⟨mul_dvd_mul ha.1 hb.1, mul_ne_zero (pow_ne_zero t (by decide)) hm0⟩, ?_⟩
      intro h4
      have hcop_4b : Nat.Coprime 4 b := by
        have hodd_b : Odd b := hm.of_dvd_nat hb.1
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          intro h2; exact absurd (Nat.odd_iff.mp hodd_b) (by omega))).pow_left 2
      exact hn4a (hcop_4b.dvd_of_dvd_mul_right h4)
  have hpow2 : ((2 ^ t).divisors.filter fun a ↦ ¬ 4 ∣ a) = {1, 2} := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow Nat.prime_two,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hn4⟩
      have hk2 : k < 2 := by
        by_contra hge
        exact hn4 (pow_dvd_pow 2 (by omega : 2 ≤ k))
      interval_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨0, Nat.zero_le t, by simp⟩, by decide⟩
      · exact ⟨⟨1, ht, by simp⟩, by decide⟩
  rw [hpart, hpow2, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [one_mul]
    rw [← Finset.mul_sum, ← ArithmeticFunction.sigma_one_apply]
    ring
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at h₁ h₂
    have ho1 : Odd b₁ := hm.of_dvd_nat (Nat.dvd_of_mem_divisors h₁.2)
    have ho2 : Odd b₂ := hm.of_dvd_nat (Nat.dvd_of_mem_divisors h₂.2)
    rcases h₁.1 with rfl | rfl <;> rcases h₂.1 with rfl | rfl
    · exact Prod.ext rfl (by omega)
    · exfalso; have : Odd (1 * b₁) := by simpa using ho1
      rw [heq] at this; exact absurd (Nat.even_iff.mpr (by omega : (2 * b₂) % 2 = 0))
        (Nat.not_even_iff_odd.mpr this)
    · exfalso; have : Odd (1 * b₂) := by simpa using ho2
      rw [← heq] at this; exact absurd (Nat.even_iff.mpr (by omega : (2 * b₁) % 2 = 0))
        (Nat.not_even_iff_odd.mpr this)
    · exact Prod.ext rfl (by omega)

/-- **Jacobi's Four-Square Theorem** (divisor-sum form): for every `0 < n`,
`fourSquareCount n = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d`. -/
theorem fourSquareCount_eq_eight_mul_sum_divisors_not_four_dvd {n : ℕ} (hn : 0 < n) :
    fourSquareCount n = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d := by
  set t := n.factorization 2
  set m := ordCompl[2] n
  have hdecomp : n = 2 ^ t * m := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hodd_m : Odd m := by
    rw [Nat.odd_iff]
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [hdecomp, ht0, pow_zero, one_mul, fourSquareCount_of_odd hodd_m,
      ArithmeticFunction.sigma_one_apply]
    congr 1; symm
    rw [Finset.filter_eq_self.mpr]
    intro d hd h4
    have h2m : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) (dvd_trans h4 (Nat.dvd_of_mem_divisors hd))
    exact absurd (Nat.odd_iff.mp hodd_m) (by omega)
  · rw [hdecomp, fourSquareCount_two_pow_mul_of_odd ht_pos hodd_m,
      sum_divisors_not_four_dvd ht_pos hodd_m]
    ring

private lemma sum_divisors_four_dvd {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors with 4 ∣ d, d =
      if 4 ∣ n then 4 * ArithmeticFunction.sigma 1 (n / 4) else 0 := by
  split_ifs with h4n
  · rw [ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ ↦ d / 4) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_mem, hd4⟩ := Finset.mem_filter.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, ?_⟩
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hd_mem
        refine ⟨c, ?_⟩
        have hmul : 4 * (n / 4) = 4 * (d / 4 * c) := by
          rw [Nat.mul_div_cancel' h4n, ← mul_assoc, Nat.mul_div_cancel' hd4, hc]
        omega
      · obtain ⟨k, hk⟩ := h4n
        intro hk0
        have : n = 0 := by rw [hk]; omega
        exact hn.ne' this
    · intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨_, hd4₁⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, hd4₂⟩ := Finset.mem_filter.mp hd₂
      rw [← Nat.mul_div_cancel' hd4₁, ← Nat.mul_div_cancel' hd4₂, heq]
    · intro q hq
      obtain ⟨hq_dvd, _⟩ := Nat.mem_divisors.mp hq
      refine ⟨4 * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, dvd_mul_right 4 q⟩,
        Nat.mul_div_right q (by decide)⟩
      calc 4 * q ∣ 4 * (n / 4) := Nat.mul_dvd_mul_left 4 hq_dvd
        _ = n := Nat.mul_div_cancel' h4n
    · intro d hd
      obtain ⟨_, hd4⟩ := Finset.mem_filter.mp hd
      exact (Nat.mul_div_cancel' hd4).symm
  · rw [Finset.sum_eq_zero]; intro d hd
    obtain ⟨hd_mem, hd4⟩ := Finset.mem_filter.mp hd
    exact absurd (dvd_trans hd4 (Nat.dvd_of_mem_divisors hd_mem)) h4n

/-- **Jacobi's Four-Square Theorem** (`σ₁` difference form over `ℕ`): for every `0 < n`,
`fourSquareCount n` equals
`8 * (ArithmeticFunction.sigma 1 n - if 4 ∣ n then 4 * ArithmeticFunction.sigma 1 (n / 4) else 0)`.
-/
theorem fourSquareCount_eq_eight_mul_sigma_sub {n : ℕ} (hn : 0 < n) :
    fourSquareCount n =
      8 * (ArithmeticFunction.sigma 1 n -
        if 4 ∣ n then 4 * ArithmeticFunction.sigma 1 (n / 4) else 0) := by
  rw [fourSquareCount_eq_eight_mul_sum_divisors_not_four_dvd hn]
  congr 1
  have hpart := (Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ 4 ∣ d) (fun d ↦ d)).symm
  rw [← ArithmeticFunction.sigma_one_apply, sum_divisors_four_dvd hn] at hpart
  omega

/-- **Jacobi's Four-Square Theorem** (signed integer form): for every `0 < n`,
`(fourSquareCount n : ℤ)` equals `8 * (σ₁(n) - [4 ∣ n] · 4 σ₁(n / 4))`. -/
theorem fourSquareCount_cast_int_eq {n : ℕ} (hn : 0 < n) :
    (fourSquareCount n : ℤ) =
      8 * ((ArithmeticFunction.sigma 1 n : ℤ) -
        if 4 ∣ n then 4 * (ArithmeticFunction.sigma 1 (n / 4) : ℤ) else 0) := by
  have h := fourSquareCount_eq_eight_mul_sigma_sub hn
  have hpart := (Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ 4 ∣ d) (fun d ↦ d)).symm
  rw [← ArithmeticFunction.sigma_one_apply, sum_divisors_four_dvd hn] at hpart
  by_cases h4 : 4 ∣ n <;> simp only [h4, ↓reduceIte] at h hpart ⊢ <;> omega

/-! ### Cauchy convolution with two-square representation numbers -/

/-- **Four-square / two-square Cauchy convolution**: for every `n : ℕ`, `fourSquareCount n` equals
the Cauchy convolution of `(TauCeti.BinaryQuadraticForm.mk 1 0 1).reprCount` with itself. -/
theorem fourSquareCount_eq_sum_reprCount_mk_one_zero_one (n : ℕ) :
    fourSquareCount n =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.BinaryQuadraticForm.mk 1 0 1).reprCount k *
          (TauCeti.BinaryQuadraticForm.mk 1 0 1).reprCount (n - k) := by
  set f : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩
  have ha : 0 < f.a := by simp [f]
  have hD : f.discrim < 0 := by
    simp [f, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  have hev (u v : ℤ) : f.eval u v = u ^ 2 + v ^ 2 := by
    simp [f, TauCeti.BinaryQuadraticForm.eval_def]
  rw [fourSquareCount_def]
  have hsum : ∑ k ∈ Finset.range (n + 1), f.reprCount k * f.reprCount (n - k) =
      (Finset.biUnion (Finset.range (n + 1)) fun k ↦
        (f.reprShell k ×ˢ f.reprShell (n - k))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_product, TauCeti.BinaryQuadraticForm.reprCount_def,
        TauCeti.BinaryQuadraticForm.reprCount_def]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro uv h₁ h₂
      obtain ⟨hu₁, _⟩ := Finset.mem_product.mp h₁
      obtain ⟨hu₂, _⟩ := Finset.mem_product.mp h₂
      have h1 := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD).mp hu₁
      have h2 := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD).mp hu₂
      have hk : (k₁ : ℤ) = (k₂ : ℤ) := h1.symm.trans h2
      exact hne (Int.ofNat.inj hk)
  rw [hsum]
  refine Finset.card_nbij'
    (fun x ↦ ((x 0, x 1), (x 2, x 3)))
    (fun uv i ↦ match i.val with
      | 0 => uv.1.1
      | 1 => uv.1.2
      | 2 => uv.2.1
      | _ => uv.2.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_fourSquareShell_iff] at hx
    have hnn01 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    set k := (x 0 ^ 2 + x 1 ^ 2).toNat
    have hk_eq : (k : ℤ) = x 0 ^ 2 + x 1 ^ 2 := Int.toNat_of_nonneg hnn01
    have hkn : k ≤ n := by
      have hnn23 : 0 ≤ x 2 ^ 2 + x 3 ^ 2 := by positivity
      omega
    have hnk_eq : ((n - k : ℕ) : ℤ) = x 2 ^ 2 + x 3 ^ 2 := by omega
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
    · rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD, hev, hk_eq]
    · rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD, hev, hnk_eq]
  · intro uv huv
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp huv)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    have h1' := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD).mp h1
    have h2' := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD).mp h2
    rw [hev] at h1' h2'
    rw [Finset.mem_coe, mem_fourSquareShell_iff]
    change uv.1.1 ^ 2 + uv.1.2 ^ 2 + uv.2.1 ^ 2 + uv.2.2 ^ 2 = (n : ℤ)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    zify [hkn] at h2'
    linarith
  · intro x _; ext i; fin_cases i <;> rfl
  · intro uv _; rfl

/-! ### Small concrete evaluations -/

/-- Concrete evaluation: `2` has `24` four-square representations (`4 ∤ 2`). -/
theorem fourSquareCount_two : fourSquareCount 2 = 24 := by
  rw [fourSquareCount_eq_eight_mul_sigma_sub (by decide)]
  norm_num [ArithmeticFunction.sigma_one_apply]
  decide

/-- Concrete evaluation: `3` has `32` four-square representations (`Odd 3`). -/
theorem fourSquareCount_three : fourSquareCount 3 = 32 := by
  rw [fourSquareCount_of_odd (by decide)]
  norm_num [ArithmeticFunction.sigma_one_apply]
  decide

/-- Concrete evaluation: `4` has `24` four-square representations (illustrating the `4 ∣ n`
exclusion, since `8 * σ₁(4) = 56`). -/
theorem fourSquareCount_four : fourSquareCount 4 = 24 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by decide,
    fourSquareCount_two_pow_mul_of_odd (t := 2) (m := 1) (by decide) (by decide)]
  simp

end PaperLib.Nat
