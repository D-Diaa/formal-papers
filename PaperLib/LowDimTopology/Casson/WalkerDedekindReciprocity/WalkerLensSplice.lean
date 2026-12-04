/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Plumbing.HirzebruchJungDuality
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway
public import PaperLib.Algebra.ContinuedFractions.Continuant
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import PaperLib.NumberTheory.GaussSum.RademacherCocycle
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Casson–Walker Invariants, Dedekind Reciprocity, Continued Fractions, and Splice Additivity

This module develops the arithmetic and surgery-theoretic foundations of the normalized
Casson–Walker invariant for lens spaces, rational Dehn surgeries on knots, and splices along
unimodular boundary tori, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Dedekind and Rademacher reciprocity**:
   `dedekindSum_twelveReciprocity`, `dedekindSum_rademacherThreeTerm`,
   `dedekindSum_twelveReciprocity_rademacherThree`, and the Cauchy–Schwarz extremal bound
   `abs_dedekindSum_le_one_left`.
2. **Lens-space Casson–Walker invariant**:
   `cassonWalkerLens p q = -GaussSum.dedekindSum q p / 2`, together with its full `@[simp, grind =]`
   and `_def` API (boundary vanishing, orientation reversal `cassonWalkerLens_neg`, periodicity
   `cassonWalkerLens_add_mul`, congruence, modular-inverse invariance, unit evaluation, quadratic
   `-1` vanishing, monotonicity `cassonWalkerLens_antitone_one`, and extremal bound).
3. **Continued-fraction formulas for `cassonWalkerLens`**:
   `cassonWalkerLens_eq_hjExpand` (Hirzebruch–Jung minus continued fraction),
   `cassonWalkerLens_eq_simpleContFract` (Barden–Boyer–Lines simple continued-fraction alternating
   sum via `GenContFract.continuant`), and the combined `cassonWalkerLens_continuedFraction_sum`.
4. **Conway quadratic coefficient, rational Dehn surgery, splices, and connected sums**:
   `conwayQuadraticCoeff` (S-equivalence invariance, block-diagonal additivity, and the Alexander
   second-derivative identity `eval₂_one_second_derivative_alexander`),
   `cassonWalkerRationalSurgery`, `cassonWalker_orientationReversal`, the periodicity and
   distance-1 Dehn-surgery Alexander jumps, the Walker–Lescop splice formula `cassonWalkerSplice`
   and homological splice additivity, `cassonWalker_connectedSum_additivity` (both Seifert
   block-diagonal and `Sum.elim` finite surgery families), and concrete evaluations on the trefoil,
   figure-eight, `L(3, 1)`, `L(5, 2)`, and `L(7, 3)`.
-/

public section

namespace PaperLib.LowDimTopology.Casson

open Matrix

/-! ### 1. Dedekind Reciprocity, Rademacher Three-Term Law, and Extremal Bound -/

/-- Twelve-fold Dedekind reciprocity law for positive coprime natural numbers `p, q`:
`12 * p * q * (s(q, p) + s(p, q)) = p^2 + q^2 + 1 - 3 * p * q`. -/
theorem dedekindSum_twelveReciprocity {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    12 * (p : ℚ) * (q : ℚ) *
        (GaussSum.dedekindSum (q : ℤ) (p : ℤ) + GaussSum.dedekindSum (p : ℤ) (q : ℤ)) =
      (p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1 - 3 * (p : ℚ) * (q : ℚ) := by
  have hrec := GaussSum.dedekindSum_reciprocity_nat q p hq hp hcop.symm
  linear_combination hrec

/-- Quotient form of Dedekind's reciprocity law for positive coprime `p, q`. -/
theorem dedekindSum_reciprocity_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    GaussSum.dedekindSum (q : ℤ) (p : ℤ) + GaussSum.dedekindSum (p : ℤ) (q : ℤ) =
      ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1) / (12 * (p : ℚ) * (q : ℚ)) - 1 / 4 := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrec := dedekindSum_twelveReciprocity hp hq hcop
  field_simp
  linear_combination 4 * hrec

private lemma isCoprime_of_nat_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    IsCoprime (m : ℤ) (n : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr h

/-- **Rademacher's three-term reciprocity law**: for pairwise coprime positive integers
`a, b, c` and integers `a', b', c'` satisfying `a' * b ≡ c [ZMOD a]`, `b' * c ≡ a [ZMOD b]`,
and `c' * a ≡ b [ZMOD c]`, one has
`12 * (s(a', a) + s(b', b) + s(c', c)) = (a^2 + b^2 + c^2) / (a * b * c) - 3`. -/
theorem dedekindSum_rademacherThreeTerm {a b c : ℕ} {a' b' c' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hca : Nat.Coprime c a)
    (ha' : a' * (b : ℤ) ≡ (c : ℤ) [ZMOD (a : ℤ)])
    (hb' : b' * (c : ℤ) ≡ (a : ℤ) [ZMOD (b : ℤ)])
    (hc' : c' * (a : ℤ) ≡ (b : ℤ) [ZMOD (c : ℤ)]) :
    12 * (GaussSum.dedekindSum a' (a : ℤ) + GaussSum.dedekindSum b' (b : ℤ) +
        GaussSum.dedekindSum c' (c : ℤ)) =
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) / ((a : ℚ) * (b : ℚ) * (c : ℚ)) - 3 := by
  obtain ⟨u, v, huv⟩ := isCoprime_of_nat_coprime hab.symm
  set A : ℤ := u * (c : ℤ)
  set C : ℤ := -v * (c : ℤ)
  have hQeq : A * (b : ℤ) - (a : ℤ) * C = (c : ℤ) := by
    dsimp [A, C]; linear_combination (c : ℤ) * huv
  have hQ : 0 < A * (b : ℤ) - (a : ℤ) * C := by rw [hQeq]; exact Int.natCast_pos.mpr hc
  have hAB : IsCoprime A (a : ℤ) := by
    obtain ⟨x, y, hxy⟩ := isCoprime_of_nat_coprime hca
    exact ⟨x * (b : ℤ), y - x * C, by linear_combination hxy + x * hQeq⟩
  have hCb : IsCoprime C (b : ℤ) := by
    obtain ⟨s, t, hst⟩ := isCoprime_of_nat_coprime hbc.symm
    exact ⟨-s * (a : ℤ), t + s * A, by linear_combination hst + s * hQeq⟩
  obtain ⟨j', k', hjk'⟩ := hCb
  set j : ℤ := -j'
  have hjk : -C * j + (b : ℤ) * k' = 1 := by dsimp [j]; linear_combination hjk'
  have h3 := GaussSum.twelve_mul_dedekindSum_three_term ha hb hAB hjk hQ
  rw [hQeq] at h3
  have hAa' : A ≡ a' [ZMOD (a : ℤ)] := by
    have hAbc : A * (b : ℤ) ≡ (c : ℤ) [ZMOD (a : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-C, by linear_combination -hQeq⟩
    obtain ⟨m, hm⟩ := (ha'.trans hAbc.symm).dvd
    have hdvd : (a : ℤ) ∣ (A - a') * (b : ℤ) := ⟨m, by linear_combination hm⟩
    obtain ⟨w, hw⟩ := (isCoprime_of_nat_coprime hab).dvd_of_dvd_mul_right hdvd
    exact Int.modEq_iff_dvd.mpr ⟨-w, by linear_combination -hw⟩
  have hjb' : j ≡ b' [ZMOD (b : ℤ)] := by
    have hCac : -C * (a : ℤ) ≡ (c : ℤ) [ZMOD (b : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨A, by linear_combination -hQeq⟩
    have hinv_b : -C * j ≡ 1 [ZMOD (b : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨k', by linear_combination -hjk⟩
    have hjca : (a : ℤ) ≡ j * (c : ℤ) [ZMOD (b : ℤ)] := by
      have h1 := Int.ModEq.mul_right (a : ℤ) hinv_b
      rw [one_mul, show (-C * j) * (a : ℤ) = j * (-C * (a : ℤ)) by ring] at h1
      exact h1.symm.trans (Int.ModEq.mul_left j hCac)
    obtain ⟨m, hm⟩ := (hb'.trans hjca).dvd
    have hdvd : (b : ℤ) ∣ (j - b') * (c : ℤ) := ⟨m, by linear_combination hm⟩
    obtain ⟨w, hw⟩ := (isCoprime_of_nat_coprime hbc).dvd_of_dvd_mul_right hdvd
    exact Int.modEq_iff_dvd.mpr ⟨-w, by linear_combination -hw⟩
  have hCb_sum : GaussSum.dedekindSum C (b : ℤ) = -GaussSum.dedekindSum b' (b : ℤ) := by
    have hinv : (-C) * j ≡ 1 [ZMOD (b : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨k', by linear_combination -hjk⟩
    have h1 := GaussSum.dedekindSum_eq_of_mul_modEq_one hinv
    rw [GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_congr hjb'] at h1
    linarith
  set R : ℤ := A * j - (a : ℤ) * k'
  have hRc_sum : GaussSum.dedekindSum R (c : ℤ) = -GaussSum.dedekindSum c' (c : ℤ) := by
    have hbR : (b : ℤ) * R = (c : ℤ) * j - (a : ℤ) := by
      dsimp [R]; linear_combination j * hQeq - (a : ℤ) * hjk
    have hnegR_b : (-R) * (b : ℤ) ≡ (a : ℤ) [ZMOD (c : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨j, by linear_combination hbR⟩
    have hmul : (-R) * c' * (b : ℤ) ≡ 1 * (b : ℤ) [ZMOD (c : ℤ)] := by
      rw [show (-R) * c' * (b : ℤ) = c' * ((-R) * (b : ℤ)) by ring, one_mul]
      exact (Int.ModEq.mul_left c' hnegR_b).trans hc'
    obtain ⟨m, hm⟩ := hmul.dvd
    have hdvd : (c : ℤ) ∣ (1 - (-R) * c') * (b : ℤ) := ⟨m, by linear_combination hm⟩
    obtain ⟨w, hw⟩ := (isCoprime_of_nat_coprime hbc.symm).dvd_of_dvd_mul_right hdvd
    have hinv : (-R) * c' ≡ 1 [ZMOD (c : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨w, by linear_combination hw⟩
    have h1 := GaussSum.dedekindSum_eq_of_mul_modEq_one hinv
    rw [GaussSum.dedekindSum_neg_left] at h1
    linarith
  rw [GaussSum.dedekindSum_congr hAa', hCb_sum, hRc_sum] at h3
  push_cast at h3 ⊢
  linarith

/-- Combined 12-fold Dedekind reciprocity law and Rademacher three-term reciprocity law. -/
theorem dedekindSum_twelveReciprocity_rademacherThree :
    (∀ {p q : ℕ}, 0 < p → 0 < q → Nat.Coprime p q →
      12 * (p : ℚ) * (q : ℚ) *
          (GaussSum.dedekindSum (q : ℤ) (p : ℤ) + GaussSum.dedekindSum (p : ℤ) (q : ℤ)) =
        (p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1 - 3 * (p : ℚ) * (q : ℚ)) ∧
    (∀ {a b c : ℕ} {a' b' c' : ℤ}, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime c a →
      a' * (b : ℤ) ≡ (c : ℤ) [ZMOD (a : ℤ)] → b' * (c : ℤ) ≡ (a : ℤ) [ZMOD (b : ℤ)] →
      c' * (a : ℤ) ≡ (b : ℤ) [ZMOD (c : ℤ)] →
      12 * (GaussSum.dedekindSum a' (a : ℤ) + GaussSum.dedekindSum b' (b : ℤ) +
          GaussSum.dedekindSum c' (c : ℤ)) =
        ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) / ((a : ℚ) * (b : ℚ) * (c : ℚ)) - 3) :=
  ⟨fun hp hq hcop ↦ dedekindSum_twelveReciprocity hp hq hcop,
    fun ha hb hc hab hbc hca ha' hb' hc' ↦
      dedekindSum_rademacherThreeTerm ha hb hc hab hbc hca ha' hb' hc'⟩

private lemma sum_periodicBernoulli_sq_mul {c : ℕ} (hc : 0 < c) {a : ℤ}
    (hcop : IsCoprime a (c : ℤ)) :
    ∑ k ∈ Finset.range c,
        Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)) ^ 2 =
      GaussSum.dedekindSum 1 (c : ℤ) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hunit : IsUnit (a : ZMod c) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod c), ZMod.isUnit_iff_coprime]
    have hz : ((a : ZMod c).val : ℤ) ≡ a [ZMOD (c : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨m, hm⟩ := hz.symm.dvd
    obtain ⟨u, v, huv⟩ := hcop
    have hcop_val : IsCoprime (((a : ZMod c).val : ℤ)) (c : ℤ) :=
      ⟨u, v - u * m, by linear_combination huv + u * hm⟩
    have hnat := Int.isCoprime_iff_nat_coprime.mp hcop_val
    rwa [Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  let e : ZMod c ≃ ZMod c := hunit.unit.mulLeft
  have hsum_zmod (f : ℕ → ℚ) : ∑ k ∈ Finset.range c, f k = ∑ x : ZMod c, f x.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Finset.sum_bij (fun x _ ↦ (⟨x.val, ZMod.val_lt x⟩ : Fin c))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ ZMod.val_injective c (congrArg Fin.val h))
      (fun ⟨k, hk⟩ _ ↦ ⟨(k : ZMod c), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt hk)⟩)
      (fun _ _ ↦ rfl)
  have h1 :
      ∑ k ∈ Finset.range c, Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)) ^ 2 =
        ∑ k ∈ Finset.range c, Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) ^ 2 := by
    rw [hsum_zmod (fun k ↦ Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)) ^ 2),
      hsum_zmod (fun k ↦ Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) ^ 2),
      ← Equiv.sum_comp e
        (fun x : ZMod c ↦ Rat.periodicBernoulli 1 ((x.val : ℚ) / (c : ℚ)) ^ 2)]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have he_val : ((e x).val : ℤ) ≡ a * (x.val : ℤ) [ZMOD (c : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    obtain ⟨q, hq⟩ := he_val.symm.dvd
    have hQ : ((e x).val : ℚ) = (a : ℚ) * (x.val : ℚ) + (c : ℚ) * (q : ℚ) := by
      exact_mod_cast (by linarith : ((e x).val : ℤ) = a * (x.val : ℤ) + (c : ℤ) * q)
    rw [show ((e x).val : ℚ) / (c : ℚ) = (a : ℚ) * (x.val : ℚ) / (c : ℚ) + (q : ℚ) by
      rw [hQ]; field_simp]
    rw [Rat.periodicBernoulli_add_intCast]
  rw [h1, GaussSum.dedekindSum_def, Int.natAbs_natCast, Int.cast_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_mul, sq]

/-- **Cauchy–Schwarz extremal bound for Dedekind sums**: for every `0 < c` and `a` coprime
to `c`, `|s(a, c)| ≤ s(1, c)`. -/
theorem abs_dedekindSum_le_one_left {c : ℕ} (hc : 0 < c) {a : ℤ}
    (hcop : IsCoprime a (c : ℤ)) :
    |GaussSum.dedekindSum a (c : ℤ)| ≤ GaussSum.dedekindSum 1 (c : ℤ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range c)
    (fun k ↦ Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)))
    (fun k ↦ Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)))
  have hsum1 : ∑ k ∈ Finset.range c, Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) ^ 2 =
      GaussSum.dedekindSum 1 (c : ℤ) := by
    rw [GaussSum.dedekindSum_def, Int.natAbs_natCast, Int.cast_one]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_mul, sq]
  have hded_eq :
      ∑ k ∈ Finset.range c, Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) *
          Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)) =
        GaussSum.dedekindSum a (c : ℤ) := by
    rw [GaussSum.dedekindSum_def, Int.natAbs_natCast]
  rw [hded_eq, hsum1, sum_periodicBernoulli_sq_mul hc hcop, ← sq] at hcs
  have hnonneg : 0 ≤ GaussSum.dedekindSum 1 (c : ℤ) := by
    rw [GaussSum.dedekindSum_one_left hc]
    rcases Nat.eq_or_lt_of_le hc with rfl | hc2
    · norm_num
    · have hc1 : (0 : ℚ) ≤ (c : ℚ) - 1 := by exact_mod_cast (by omega : 0 ≤ (c : ℤ) - 1)
      have hc2' : (0 : ℚ) ≤ (c : ℚ) - 2 := by exact_mod_cast (by omega : 0 ≤ (c : ℤ) - 2)
      positivity
  exact abs_le_of_sq_le_sq hcs hnonneg

/-! ### 2. The Lens-Space Casson–Walker Invariant and Complete API -/

/-- The normalized **Casson–Walker invariant** of the lens space `L(p, q)` (`p > 0`, `q ∈ ℤ`
coprime to `p`), defined by `cassonWalkerLens p q = -s(q, p) / 2`. -/
noncomputable def cassonWalkerLens (p : ℕ) (q : ℤ) : ℚ :=
  -GaussSum.dedekindSum q (p : ℤ) / 2

/-- Definitional unfolding of `cassonWalkerLens`. -/
theorem cassonWalkerLens_def (p : ℕ) (q : ℤ) :
    cassonWalkerLens p q = -GaussSum.dedekindSum q (p : ℤ) / 2 := by rfl

/-- At `p = 0`, `cassonWalkerLens 0 q = 0`. -/
@[simp, grind =]
theorem cassonWalkerLens_zero_left (q : ℤ) : cassonWalkerLens 0 q = 0 := by
  simp [cassonWalkerLens_def]

/-- For `S³ = L(1, q)`, `cassonWalkerLens 1 q = 0`. -/
@[simp, grind =]
theorem cassonWalkerLens_one_left (q : ℤ) : cassonWalkerLens 1 q = 0 := by
  simp [cassonWalkerLens_def]

/-- For `ℝP³ = L(2, q)`, `cassonWalkerLens 2 q = 0`. -/
@[simp, grind =]
theorem cassonWalkerLens_two_left (q : ℤ) : cassonWalkerLens 2 q = 0 := by
  rw [cassonWalkerLens_def]; push_cast
  rw [GaussSum.dedekindSum_congr (Int.mod_modEq q 2).symm]
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
  · simp [h0]
  · simp [h1, GaussSum.dedekindSum_one_two]

/-- At `q = 0`, `cassonWalkerLens p 0 = 0`. -/
@[simp, grind =]
theorem cassonWalkerLens_zero_right (p : ℕ) : cassonWalkerLens p 0 = 0 := by
  simp [cassonWalkerLens_def]

/-- At `q = p`, `cassonWalkerLens p p = 0`. -/
@[simp, grind =]
theorem cassonWalkerLens_self (p : ℕ) : cassonWalkerLens p (p : ℤ) = 0 := by
  simp [cassonWalkerLens_def]

/-- **Orientation reversal for lens spaces**: reversing orientation `L(p, -q) = -L(p, q)` negates
`cassonWalkerLens`. -/
@[simp, grind =]
theorem cassonWalkerLens_neg (p : ℕ) (q : ℤ) :
    cassonWalkerLens p (-q) = -cassonWalkerLens p q := by simp [cassonWalkerLens_def]; ring

/-- Periodicity of `cassonWalkerLens` in `q` modulo `p`. -/
@[simp, grind =]
theorem cassonWalkerLens_add_mul (p : ℕ) (q k : ℤ) :
    cassonWalkerLens p (q + k * (p : ℤ)) = cassonWalkerLens p q := by simp [cassonWalkerLens_def]

/-- Periodicity shift by `+p`. -/
@[simp, grind =]
theorem cassonWalkerLens_add_self (p : ℕ) (q : ℤ) :
    cassonWalkerLens p (q + (p : ℤ)) = cassonWalkerLens p q := by
  simpa using cassonWalkerLens_add_mul p q 1

/-- Periodicity shift by `-p`. -/
@[simp, grind =]
theorem cassonWalkerLens_sub_self (p : ℕ) (q : ℤ) :
    cassonWalkerLens p (q - (p : ℤ)) = cassonWalkerLens p q := by
  simpa [sub_eq_add_neg] using cassonWalkerLens_add_mul p q (-1)

/-- Congruence invariance of `cassonWalkerLens` modulo `p`. -/
theorem cassonWalkerLens_congr {p : ℕ} {q₁ q₂ : ℤ} (h : q₁ ≡ q₂ [ZMOD (p : ℤ)]) :
    cassonWalkerLens p q₁ = cassonWalkerLens p q₂ := by
  simp [cassonWalkerLens_def, GaussSum.dedekindSum_congr h]

/-- **Modular-inverse invariance**: `L(p, q) ≅ L(p, q')` preserves `cassonWalkerLens` whenever
`q * q' ≡ 1 [ZMOD p]`. -/
theorem cassonWalkerLens_eq_of_mul_modEq_one {p : ℕ} {q q' : ℤ}
    (h : q * q' ≡ 1 [ZMOD (p : ℤ)]) :
    cassonWalkerLens p q = cassonWalkerLens p q' := by
  simp [cassonWalkerLens_def, GaussSum.dedekindSum_eq_of_mul_modEq_one h]

/-- Closed form for `L(p, 1)` (`0 < p`): `λ(L(p, 1)) = -(p - 1)(p - 2) / (24 p)`. -/
theorem cassonWalkerLens_one_right {p : ℕ} (hp : 0 < p) :
    cassonWalkerLens p 1 = -((p : ℚ) - 1) * ((p : ℚ) - 2) / (24 * (p : ℚ)) := by
  rw [cassonWalkerLens_def, GaussSum.dedekindSum_one_left hp]; ring

/-- **Amphicheiral vanishing criterion**: if `q^2 ≡ -1 [ZMOD p]`, then
`cassonWalkerLens p q = 0`. -/
theorem cassonWalkerLens_eq_zero_of_sq_modEq_neg_one {p : ℕ} {q : ℤ}
    (h : q ^ 2 ≡ -1 [ZMOD (p : ℤ)]) : cassonWalkerLens p q = 0 := by
  rw [cassonWalkerLens_def, GaussSum.dedekindSum_eq_zero_of_sq_modEq_neg_one h]; norm_num

/-- Dedekind reciprocity expressed in terms of `cassonWalkerLens`. -/
theorem cassonWalkerLens_reciprocity {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    cassonWalkerLens p (q : ℤ) + cassonWalkerLens q (p : ℤ) =
      1 / 8 - ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + 1) / (24 * (p : ℚ) * (q : ℚ)) := by
  have hrec := dedekindSum_reciprocity_div hp hq hcop
  rw [cassonWalkerLens_def, cassonWalkerLens_def]; linear_combination -hrec / 2

private lemma cassonWalkerLens_one_right_sub {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    cassonWalkerLens p₁ 1 - cassonWalkerLens p₂ 1 =
      ((p₂ : ℚ) - (p₁ : ℚ)) * ((p₁ : ℚ) * (p₂ : ℚ) - 2) / (24 * (p₁ : ℚ) * (p₂ : ℚ)) := by
  have hp₁Q : (p₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne'
  have hp₂Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  rw [cassonWalkerLens_one_right hp₁, cassonWalkerLens_one_right hp₂]; field_simp; ring

/-- Monotonicity of `p ↦ cassonWalkerLens p 1` for `1 ≤ p₁ ≤ p₂`: `λ(L(p₂, 1)) ≤ λ(L(p₁, 1))`. -/
theorem cassonWalkerLens_antitone_one {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ p₂) :
    cassonWalkerLens p₂ 1 ≤ cassonWalkerLens p₁ 1 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hle
    rw [← sub_nonneg, cassonWalkerLens_one_right_sub hp₁ hp₂]
    have hdiff : (0 : ℚ) ≤ (p₂ : ℚ) - (p₁ : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    have hprod : (0 : ℚ) ≤ (p₁ : ℚ) * (p₂ : ℚ) - 2 := by
      have h1 : (1 : ℚ) ≤ (p₁ : ℚ) := Nat.one_le_cast.mpr hp₁
      have h2 : (2 : ℚ) ≤ (p₂ : ℚ) := Nat.cast_le.mpr (by omega : 2 ≤ p₂)
      nlinarith
    positivity

/-- Strict monotonicity of `p ↦ cassonWalkerLens p 1` for `2 ≤ p₁ < p₂`. -/
theorem cassonWalkerLens_strictAnti_one {p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁) (hlt : p₁ < p₂) :
    cassonWalkerLens p₂ 1 < cassonWalkerLens p₁ 1 := by
  have hp1_pos : 0 < p₁ := by omega
  have hp2_pos : 0 < p₂ := by omega
  rw [← sub_pos, cassonWalkerLens_one_right_sub hp1_pos hp2_pos]
  have hdiff : (0 : ℚ) < (p₂ : ℚ) - (p₁ : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hprod : (0 : ℚ) < (p₁ : ℚ) * (p₂ : ℚ) - 2 := by
    have h12 : (2 : ℚ) ≤ (p₁ : ℚ) := Nat.cast_le.mpr hp₁
    nlinarith
  positivity

/-- Extremal bound on lens spaces: `|cassonWalkerLens p q| ≤ -cassonWalkerLens p 1` for `0 < p`
and `IsCoprime q p`. -/
theorem abs_cassonWalkerLens_le {p : ℕ} (hp : 0 < p) {q : ℤ} (hcop : IsCoprime q (p : ℤ)) :
    |cassonWalkerLens p q| ≤ -cassonWalkerLens p 1 := by
  have hbound := abs_dedekindSum_le_one_left hp hcop
  rw [cassonWalkerLens_def, cassonWalkerLens_def, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  linarith

/-- Concrete lens-space witness: `cassonWalkerLens 3 1 = -1 / 36`. -/
theorem cassonWalkerLens_three_one : cassonWalkerLens 3 1 = -1 / 36 := by
  rw [cassonWalkerLens_one_right (by decide)]; norm_num

/-- Concrete lens-space witness: `cassonWalkerLens 5 2 = 0` (since `2^2 ≡ -1 [ZMOD 5]`). -/
theorem cassonWalkerLens_five_two : cassonWalkerLens 5 2 = 0 :=
  cassonWalkerLens_eq_zero_of_sq_modEq_neg_one (by decide)

/-- Concrete lens-space witness: `cassonWalkerLens 7 3 = 1 / 28`. -/
theorem cassonWalkerLens_seven_three : cassonWalkerLens 7 3 = 1 / 28 := by
  have hrec := cassonWalkerLens_reciprocity (p := 7) (q := 3) (by decide) (by decide) (by decide)
  push_cast at hrec
  rw [show cassonWalkerLens 3 7 =
    cassonWalkerLens 3 1 by simpa using cassonWalkerLens_add_mul 3 1 2,
    cassonWalkerLens_three_one] at hrec
  norm_num at hrec; linarith

/-! ### 3. Continued-Fraction Formulas (Hirzebruch–Jung & Barden–Boyer–Lines) -/

/-- **Hirzebruch–Jung continued-fraction formula** for `cassonWalkerLens`: for `0 < q < p`
coprime, `cassonWalkerLens p q = (3 * len - sum - (hjInvRep p q + q) / p) / 24`, proved from
`TauCeti.four_mul_dedekindSum_eq_hjExpand`. -/
theorem cassonWalkerLens_eq_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    cassonWalkerLens p (q : ℤ) =
      (3 * ((TauCeti.hjExpand p q).length : ℚ) - ((TauCeti.hjExpand p q).sum : ℚ) -
        ((TauCeti.hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) / 24 := by
  have hhj := TauCeti.four_mul_dedekindSum_eq_hjExpand hq hqp hcop
  rw [cassonWalkerLens_def]; linarith

private lemma continuant_dropLast_cassini (a : ℕ) (t : List ℕ) (ht : t ≠ []) :
    ((GenContFract.continuant (a :: t) : ℕ) : ℤ) *
          ((GenContFract.continuant t.dropLast : ℕ) : ℤ) -
        ((GenContFract.continuant (a :: t).dropLast : ℕ) : ℤ) *
          ((GenContFract.continuant t : ℕ) : ℤ) =
      (-1 : ℤ) ^ (t.length - 1) := by
  set u := t.dropLast
  set z := t.getLast ht
  have hut : u ++ [z] = t := List.dropLast_append_getLast ht
  have hdrop : (a :: t).dropLast = a :: u := by
    rw [← hut, show a :: (u ++ [z]) = (a :: u) ++ [z] by rfl, List.dropLast_concat]
  have hmul := GenContFract.continuant_mul_sub_mul ((Nat.castRingHom ℤ) a)
    (u.map (Nat.castRingHom ℤ)) ((Nat.castRingHom ℤ) z)
  have hmap_t : GenContFract.continuant (u.map (Nat.castRingHom ℤ) ++ [(Nat.castRingHom ℤ) z]) =
      ((GenContFract.continuant t : ℕ) : ℤ) := by
    rw [show [(Nat.castRingHom ℤ) z] = [z].map (Nat.castRingHom ℤ) from rfl,
      ← List.map_append, hut]
    exact (GenContFract.map_continuant (Nat.castRingHom ℤ) t).symm
  have hmap_at : GenContFract.continuant ((Nat.castRingHom ℤ) a :: u.map (Nat.castRingHom ℤ) ++
        [(Nat.castRingHom ℤ) z]) = ((GenContFract.continuant (a :: t) : ℕ) : ℤ) := by
    rw [show (Nat.castRingHom ℤ) a :: u.map (Nat.castRingHom ℤ) ++ [(Nat.castRingHom ℤ) z] =
        (a :: t).map (Nat.castRingHom ℤ) by rw [← hut]; simp]
    exact (GenContFract.map_continuant (Nat.castRingHom ℤ) (a :: t)).symm
  rw [hmap_at, ← GenContFract.map_continuant (Nat.castRingHom ℤ) u,
    show ((Nat.castRingHom ℤ) a :: u.map (Nat.castRingHom ℤ)) =
      (a :: u).map (Nat.castRingHom ℤ) by simp,
    ← GenContFract.map_continuant (Nat.castRingHom ℤ) (a :: u), hmap_t, List.length_map,
    show u.length = t.length - 1 by simp [u]] at hmul
  rwa [hdrop]

private lemma twelve_mul_dedekindSum_simpleContFract_aux :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → l ≠ [] → (∀ a ∈ l, 0 < a) →
      12 * GaussSum.dedekindSum ((GenContFract.continuant l.tail : ℕ) : ℤ)
          ((GenContFract.continuant l : ℕ) : ℤ) =
        (((GenContFract.continuant l.tail : ℕ) : ℚ) +
            (-1 : ℚ) ^ (l.length - 1) * ((GenContFract.continuant l.dropLast : ℕ) : ℚ)) /
            ((GenContFract.continuant l : ℕ) : ℚ) +
          ∑ i : Fin l.length, (-1 : ℚ) ^ (i : ℕ) * ((l[i] : ℚ) - 3)
  | 0, [], _, hne, _ => absurd rfl hne
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | 1, [a], _, _, hpos => by
    have ha : 0 < a := hpos a List.mem_cons_self
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    rw [show (GenContFract.continuant ([a].tail : List ℕ) : ℕ) = 1 by
        rw [List.tail_cons, GenContFract.continuant_nil],
      GenContFract.continuant_singleton a,
      show (GenContFract.continuant ([a].dropLast : List ℕ) : ℕ) = 1 by
        rw [List.dropLast_singleton, GenContFract.continuant_nil]]
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, Nat.cast_one,
      Fin.sum_univ_one, Fin.val_zero]
    rw [GaussSum.dedekindSum_one_left ha]; dsimp; field_simp; ring
  | n + 2, a :: b :: rest, hlen, _, hpos => by
    set t := b :: rest
    have ht_len : t.length = n + 1 := by simp only [List.length_cons] at hlen; omega
    have ht_ne : t ≠ [] := List.cons_ne_nil b rest
    have ht_pos : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    have ih := twelve_mul_dedekindSum_simpleContFract_aux (n + 1) t ht_len ht_ne ht_pos
    have hKp_pos : 0 < (GenContFract.continuant (a :: t) : ℕ) :=
      GenContFract.continuant_pos fun x hx ↦ hpos x hx
    have hKt_pos : 0 < (GenContFract.continuant t : ℕ) :=
      GenContFract.continuant_pos fun x hx ↦ ht_pos x hx
    have hKpQ : ((GenContFract.continuant (a :: t) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hKp_pos.ne'
    have hKtQ : ((GenContFract.continuant t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hKt_pos.ne'
    have hcop_Z : IsCoprime ((GenContFract.continuant (a :: t) : ℕ) : ℤ)
        ((GenContFract.continuant t : ℕ) : ℤ) := by
      have hc := GenContFract.isCoprime_continuant_cons ((Nat.castRingHom ℤ) a)
        (t.map (Nat.castRingHom ℤ))
      rwa [← List.map_cons, ← GenContFract.map_continuant (Nat.castRingHom ℤ),
        ← GenContFract.map_continuant (Nat.castRingHom ℤ)] at hc
    have hcop_N : Nat.Coprime (GenContFract.continuant (a :: t)) (GenContFract.continuant t) := by
      have h := Int.isCoprime_iff_nat_coprime.mp hcop_Z
      rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h
    have hrec := dedekindSum_twelveReciprocity hKp_pos hKt_pos hcop_N
    have hKt_split : (GenContFract.continuant (a :: t) : ℕ) =
        a * GenContFract.continuant t + GenContFract.continuant t.tail := by
      simp [t, GenContFract.continuant_cons_cons]
    have hmod : ((GenContFract.continuant (a :: t) : ℕ) : ℤ) ≡
        ((GenContFract.continuant t.tail : ℕ) : ℤ) [ZMOD ((GenContFract.continuant t : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(a : ℤ), by push_cast [hKt_split]; ring⟩
    rw [GaussSum.dedekindSum_congr hmod] at hrec
    set sgn : ℚ := (-1 : ℚ) ^ (t.length - 1)
    have hcassini : ((GenContFract.continuant (a :: t) : ℕ) : ℚ) *
          ((GenContFract.continuant t.dropLast : ℕ) : ℚ) -
        ((GenContFract.continuant (a :: t).dropLast : ℕ) : ℚ) *
          ((GenContFract.continuant t : ℕ) : ℚ) = sgn := by
      have hc := congrArg (Int.cast : ℤ → ℚ) (continuant_dropLast_cassini a t ht_ne)
      push_cast at hc; exact hc
    have hsum_split :
        ∑ i : Fin (a :: t).length, (-1 : ℚ) ^ (i : ℕ) * (((a :: t)[i] : ℚ) - 3) =
          ((a : ℚ) - 3) - ∑ j : Fin t.length, (-1 : ℚ) ^ (j : ℕ) * ((t[j] : ℚ) - 3) := by
      have h0 : ((a :: t)[0] : ℕ) = a := rfl
      have hs (j : Fin t.length) : ((a :: t)[j.1 + 1] : ℕ) = t[j.1] := rfl
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp [Fin.val_succ, h0, hs, pow_succ', sub_eq_add_neg]
    have hrec_div : 12 * GaussSum.dedekindSum ((GenContFract.continuant t : ℕ) : ℤ)
            ((GenContFract.continuant (a :: t) : ℕ) : ℤ) +
          12 * GaussSum.dedekindSum ((GenContFract.continuant t.tail : ℕ) : ℤ)
            ((GenContFract.continuant t : ℕ) : ℤ) =
          (((GenContFract.continuant (a :: t) : ℕ) : ℚ) ^ 2 +
            ((GenContFract.continuant t : ℕ) : ℚ) ^ 2 + 1) /
            (((GenContFract.continuant (a :: t) : ℕ) : ℚ) *
              ((GenContFract.continuant t : ℕ) : ℚ)) - 3 := by field_simp; linear_combination hrec
    have hKp_Q : ((GenContFract.continuant (a :: t) : ℕ) : ℚ) =
        (a : ℚ) * ((GenContFract.continuant t : ℕ) : ℚ) +
          ((GenContFract.continuant t.tail : ℕ) : ℚ) := by exact_mod_cast hKt_split
    have hsign_sq : sgn * sgn = 1 := by
      dsimp [sgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [List.tail_cons, hsum_split, show (a :: t).length - 1 = (t.length - 1) + 1 by simp [t],
      pow_succ]
    change 12 * GaussSum.dedekindSum ((GenContFract.continuant t : ℕ) : ℤ)
        ((GenContFract.continuant (a :: t) : ℕ) : ℤ) =
      (((GenContFract.continuant t : ℕ) : ℚ) +
          sgn * (-1 : ℚ) * ((GenContFract.continuant (a :: t).dropLast : ℕ) : ℚ)) /
          ((GenContFract.continuant (a :: t) : ℕ) : ℚ) +
        ((a : ℚ) - 3 - ∑ j : Fin t.length, (-1 : ℚ) ^ (j : ℕ) * ((t[j] : ℚ) - 3))
    have hcomb :
        (((GenContFract.continuant (a :: t) : ℕ) : ℚ) ^ 2 +
          ((GenContFract.continuant t : ℕ) : ℚ) ^ 2 + 1) /
          (((GenContFract.continuant (a :: t) : ℕ) : ℚ) *
            ((GenContFract.continuant t : ℕ) : ℚ)) - 3 -
        ((((GenContFract.continuant t.tail : ℕ) : ℚ) +
            sgn * ((GenContFract.continuant t.dropLast : ℕ) : ℚ)) /
            ((GenContFract.continuant t : ℕ) : ℚ)) -
        (((GenContFract.continuant t : ℕ) : ℚ) +
            sgn * (-1 : ℚ) * ((GenContFract.continuant (a :: t).dropLast : ℕ) : ℚ)) /
            ((GenContFract.continuant (a :: t) : ℕ) : ℚ) - ((a : ℚ) - 3) = 0 := by
      field_simp
      linear_combination
        ((GenContFract.continuant (a :: t) : ℕ) : ℚ) * hKp_Q - sgn * hcassini - hsign_sq
    linarith [hrec_div, ih, hcomb]

/-- **Barden–Boyer–Lines continued-fraction formula**: for any nonempty list `l : List ℕ` of
positive partial quotients, writing `p = GenContFract.continuant l` and
`q = GenContFract.continuant l.tail`,
`cassonWalkerLens p q =
  -((q + (-1)^(l.length - 1) * continuant l.dropLast) / p + ∑ i, (-1)^i * (l[i] - 3)) / 24`. -/
theorem cassonWalkerLens_eq_simpleContFract (l : List ℕ) (hne : l ≠ [])
    (hpos : ∀ a ∈ l, 0 < a) :
    cassonWalkerLens (GenContFract.continuant l) ((GenContFract.continuant l.tail : ℕ) : ℤ) =
      -((((GenContFract.continuant l.tail : ℕ) : ℚ) +
            (-1 : ℚ) ^ (l.length - 1) * ((GenContFract.continuant l.dropLast : ℕ) : ℚ)) /
            ((GenContFract.continuant l : ℕ) : ℚ) +
          ∑ i : Fin l.length, (-1 : ℚ) ^ (i : ℕ) * ((l[i] : ℚ) - 3)) / 24 := by
  have h12 := twelve_mul_dedekindSum_simpleContFract_aux l.length l rfl hne hpos
  rw [cassonWalkerLens_def]; linarith

/-- Combined Hirzebruch–Jung and Barden–Boyer–Lines continued-fraction formulas for
`cassonWalkerLens`. -/
theorem cassonWalkerLens_continuedFraction_sum :
    (∀ {p q : ℕ}, 0 < q → q < p → Nat.Coprime p q →
      cassonWalkerLens p (q : ℤ) =
        (3 * ((TauCeti.hjExpand p q).length : ℚ) - ((TauCeti.hjExpand p q).sum : ℚ) -
          ((TauCeti.hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) / 24) ∧
    (∀ (l : List ℕ), l ≠ [] → (∀ a ∈ l, 0 < a) →
      cassonWalkerLens (GenContFract.continuant l) ((GenContFract.continuant l.tail : ℕ) : ℤ) =
        -((((GenContFract.continuant l.tail : ℕ) : ℚ) +
              (-1 : ℚ) ^ (l.length - 1) * ((GenContFract.continuant l.dropLast : ℕ) : ℚ)) /
              ((GenContFract.continuant l : ℕ) : ℚ) +
            ∑ i : Fin l.length, (-1 : ℚ) ^ (i : ℕ) * ((l[i] : ℚ) - 3)) / 24) :=
  ⟨fun hq hqp hcop ↦ cassonWalkerLens_eq_hjExpand hq hqp hcop,
    fun l hne hpos ↦ cassonWalkerLens_eq_simpleContFract l hne hpos⟩

/-! ### 4. Conway Quadratic Coefficient and Alexander Second Derivative -/

section ConwayQuadratic

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Conway quadratic coefficient** `c₂(V) = coeff 2 (V.conwayPolynomial)` of a Seifert
matrix `V`. -/
noncomputable def conwayQuadraticCoeff (V : Matrix ι ι R) : R :=
  V.conwayPolynomial.coeff 2

/-- Definitional unfolding of `conwayQuadraticCoeff`. -/
theorem conwayQuadraticCoeff_def (V : Matrix ι ι R) :
    conwayQuadraticCoeff V = V.conwayPolynomial.coeff 2 := by rfl

/-- The empty Seifert matrix has vanishing Conway quadratic coefficient. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    conwayQuadraticCoeff V = 0 := by
  rw [conwayQuadraticCoeff_def, Matrix.conwayPolynomial_of_isEmpty, Polynomial.coeff_one]; norm_num

/-- Simultaneous bijective reindexing preserves `conwayQuadraticCoeff`. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_submatrix_equiv_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (e : κ ≃ ι) :
    conwayQuadraticCoeff (V.submatrix e e) = conwayQuadraticCoeff V := by
      simp [conwayQuadraticCoeff_def]

/-- Transposing a Seifert matrix preserves `conwayQuadraticCoeff`. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_transpose (V : Matrix ι ι R) :
    conwayQuadraticCoeff Vᵀ = conwayQuadraticCoeff V := by simp [conwayQuadraticCoeff_def]

/-- Congruence by a matrix with `P.det ^ 2 = 1` preserves `conwayQuadraticCoeff`. -/
theorem conwayQuadraticCoeff_congruence_of_det_sq_eq_one {P : Matrix ι ι R}
    (V : Matrix ι ι R) (hP : P.det ^ 2 = 1) :
    conwayQuadraticCoeff (P * V * Pᵀ) = conwayQuadraticCoeff V := by
  simp [conwayQuadraticCoeff_def, Matrix.conwayPolynomial_congruence_of_det_sq_eq_one V hP]

/-- Negating an even-size Seifert matrix preserves its Conway polynomial. -/
theorem conwayPolynomial_neg_of_even (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-V).conwayPolynomial = V.conwayPolynomial := by
  obtain ⟨g, hg⟩ := h
  exact Matrix.conwayPolynomial_eq_of_alexander_eq (-V) V rfl
    (TauCeti.KnotTheory.alexander_neg V (by omega : Fintype.card ι = 2 * g))

/-- Negating an even-size Seifert matrix preserves `conwayQuadraticCoeff`. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_neg_of_even (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    conwayQuadraticCoeff (-V) = conwayQuadraticCoeff V := by
  simp [conwayQuadraticCoeff_def, conwayPolynomial_neg_of_even V h]

/-- S-equivalence invariance of `conwayQuadraticCoeff` for integral square matrices. -/
theorem conwayQuadraticCoeff_eq_of_sEquivalent {V W : TauCeti.KnotTheory.IntegralSquareMatrix}
    (h : V.SEquivalent W) : conwayQuadraticCoeff V.2 = conwayQuadraticCoeff W.2 := by
  simp [conwayQuadraticCoeff_def, h.conwayPolynomial_eq]

/-- Constant coefficient of `V.conwayPolynomial` equals `det (V - Vᵀ)`. -/
theorem conwayPolynomial_coeff_zero (V : Matrix ι ι R) :
    V.conwayPolynomial.coeff 0 = (V - Vᵀ).det := by
  have hev := V.eval₂_conwayPolynomial (RingHom.id R) (1 : Rˣ)
  simp only [inv_one, Units.val_one, sub_self, one_smul] at hev
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.eval₂_id]; simpa using hev

private lemma exists_fixedPoint_of_sq_eq_one_of_odd {α : Type*} [Fintype α]
    (hodd : Odd (Fintype.card α)) (σ : Equiv.Perm α) (hsq : σ * σ = 1) :
    ∃ x : α, σ x = x := by
  classical
  by_contra hno
  push Not at hno
  have hzero : ∑ _x : α, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ σ x) (fun _ _ ↦ by decide)
      (fun x _ _ ↦ hno x) (fun x _ ↦ Finset.mem_univ _) (fun x _ ↦ ?_)
    have hmul : (σ * σ) x = x := by rw [hsq]; rfl
    exact hmul
  have hone : ∑ _x : α, (1 : ZMod 2) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hodd
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
  exact zero_ne_one (hzero.symm.trans hone)

/-- For any commutative ring `R`, `det (V - Vᵀ) = 0` whenever the dimension `Fintype.card ι` is
odd (including characteristic `2`). -/
theorem det_sub_transpose_eq_zero_of_odd (V : Matrix ι ι R) (hodd : Odd (Fintype.card ι)) :
    (V - Vᵀ).det = 0 := by
  set A : Matrix ι ι R := V - Vᵀ
  have hAdiag : ∀ i : ι, A i i = 0 := fun i ↦ by simp [A]
  have hAskew : ∀ i j : ι, A j i = -A i j := fun i j ↦ by simp [A]
  rw [Matrix.det_apply]
  refine Finset.sum_involution (fun σ _ ↦ σ⁻¹) (fun σ _ ↦ ?_) (fun σ _ hne ↦ ?_)
    (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ inv_inv σ)
  · have hprod : ∏ i : ι, A (σ⁻¹ i) i = -(∏ i : ι, A (σ i) i) := by
      rw [Fintype.prod_equiv σ⁻¹ _ (fun j ↦ A j (σ j)) (fun j ↦ by simp),
        Fintype.prod_congr _ _ (fun j ↦ hAskew (σ j) j)]
      simp [Finset.prod_neg, hodd.neg_one_pow]
    simp only [Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_inv, hprod]; ring
  · intro heq
    have hsq : σ * σ = 1 := by
      ext x
      have h1 : σ⁻¹ x = σ x := congrArg (fun τ : Equiv.Perm ι ↦ τ x) heq
      calc (σ * σ) x = σ (σ x) := rfl
        _ = σ (σ⁻¹ x) := by rw [← h1]
        _ = x := σ.apply_symm_apply x
    obtain ⟨i, hi⟩ := exists_fixedPoint_of_sq_eq_one_of_odd hodd σ hsq
    have hpi : ∏ j : ι, A (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hAdiag i])
    apply hne; simp [hpi]

/-- Multiplicativity of `conwayPolynomial` on block-diagonal matrices `fromBlocks V₁ 0 0 V₂`. -/
theorem conwayPolynomial_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V₁ : Matrix ι ι R) (V₂ : Matrix κ κ R) :
    (Matrix.fromBlocks V₁ 0 0 V₂).conwayPolynomial =
      V₁.conwayPolynomial * V₂.conwayPolynomial := by
  apply Eq.symm
  rw [Matrix.conwayPolynomial_eq_iff, Polynomial.eval₂_mul, Matrix.eval₂_C_conwayPolynomial,
    Matrix.eval₂_C_conwayPolynomial, Matrix.seifertConwayDeterminant_def,
    Matrix.seifertConwayDeterminant_def, Matrix.seifertConwayDeterminant_def]
  have hmat : (Matrix.fromBlocks V₁ 0 0 V₂).seifertConwayMatrix =
      Matrix.fromBlocks V₁.seifertConwayMatrix 0 0 V₂.seifertConwayMatrix := by
    ext (i | i) (j | j) <;> simp [Matrix.seifertConwayMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]

/-- **Connected-sum additivity of `conwayQuadraticCoeff`**: when `(V₁ - V₁ᵀ).det = 1` and
`(V₂ - V₂ᵀ).det = 1`, `conwayQuadraticCoeff (fromBlocks V₁ 0 0 V₂) =
conwayQuadraticCoeff V₁ + conwayQuadraticCoeff V₂`. -/
theorem conwayQuadraticCoeff_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V₁ : Matrix ι ι R} {V₂ : Matrix κ κ R}
    (h₁ : (V₁ - V₁ᵀ).det = 1) (h₂ : (V₂ - V₂ᵀ).det = 1) :
    conwayQuadraticCoeff (Matrix.fromBlocks V₁ 0 0 V₂) =
      conwayQuadraticCoeff V₁ + conwayQuadraticCoeff V₂ := by
  by_cases heven1 : Even (Fintype.card ι)
  · by_cases heven2 : Even (Fintype.card κ)
    · have hc0₁ : V₁.conwayPolynomial.coeff 0 = 1 := by rw [conwayPolynomial_coeff_zero, h₁]
      have hc0₂ : V₂.conwayPolynomial.coeff 0 = 1 := by rw [conwayPolynomial_coeff_zero, h₂]
      have hc1₁ : V₁.conwayPolynomial.coeff 1 = 0 :=
        Matrix.coeff_conwayPolynomial_eq_zero_of_odd V₁ heven1 1 odd_one
      have hc1₂ : V₂.conwayPolynomial.coeff 1 = 0 :=
        Matrix.coeff_conwayPolynomial_eq_zero_of_odd V₂ heven2 1 odd_one
      rw [conwayQuadraticCoeff_def, conwayPolynomial_fromBlocks_zero, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hc0₁, hc0₂, hc1₁, hc1₂]
      simp only [one_mul, mul_one, mul_zero, zero_add]
      rw [add_comm, conwayQuadraticCoeff_def, conwayQuadraticCoeff_def]
    · have h01 : (0 : R) = 1 :=
        (det_sub_transpose_eq_zero_of_odd V₂ (Nat.not_even_iff_odd.mp heven2)).symm.trans h₂
      have := subsingleton_of_zero_eq_one h01; exact Subsingleton.elim _ _
  · have h01 : (0 : R) = 1 :=
      (det_sub_transpose_eq_zero_of_odd V₁ (Nat.not_even_iff_odd.mp heven1)).symm.trans h₁
    have := subsingleton_of_zero_eq_one h01; exact Subsingleton.elim _ _

private lemma derivative_pow_laurent (u : LaurentPolynomial R) :
    ∀ n : ℕ, LaurentPolynomial.derivative (u ^ n) =
      (n : LaurentPolynomial R) * u ^ (n - 1) * LaurentPolynomial.derivative u
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, LaurentPolynomial.derivative_mul, derivative_pow_laurent u n]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring

private lemma derivative_eval₂_C_laurent (u : LaurentPolynomial R) (q : Polynomial R) :
    LaurentPolynomial.derivative (Polynomial.eval₂ LaurentPolynomial.C u q) =
      Polynomial.eval₂ LaurentPolynomial.C u (Polynomial.derivative q) *
        LaurentPolynomial.derivative u := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval₂_add, map_add, h₁, h₂]; ring
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    rw [LaurentPolynomial.derivative_mul, LaurentPolynomial.derivative_C, zero_mul, zero_add,
      derivative_pow_laurent]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_natCast,
        map_one]; ring

/-- **Alexander second-derivative formula**: for every even-size Seifert matrix `V`,
`(d²/dt²) Δ_V(t) |_{t=1} = 2 * conwayQuadraticCoeff V`. -/
theorem eval₂_one_second_derivative_alexander (V : Matrix ι ι R)
    (h : Even (Fintype.card ι)) :
    LaurentPolynomial.eval₂ (RingHom.id R) 1
        (LaurentPolynomial.derivative
          (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V))) =
      2 * conwayQuadraticCoeff V := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨q, hq⟩ := V.exists_polynomial_eval₂_eq_alexander (by omega : Fintype.card ι = 2 * g)
  let s : (LaurentPolynomial R)ˣ := (LaurentPolynomial.isUnit_T (R := R) 1).unit
  have hs_val : (s : LaurentPolynomial R) = LaurentPolynomial.T 1 := rfl
  have hs_inv : (s⁻¹ : (LaurentPolynomial R)ˣ).val = LaurentPolynomial.T (-1) := by
    apply Units.inv_eq_of_mul_eq_one_left
    change LaurentPolynomial.T (-1) * LaurentPolynomial.T (1 : ℤ) = 1
    rw [← LaurentPolynomial.T_add]; norm_num
  have hconway_eq : V.conwayPolynomial = q.comp (Polynomial.X ^ 2) := by
    apply Eq.symm
    apply LaurentPolynomial.eval₂_C_T_neg_sub_T_injective (R := R)
    have hcomp := Polynomial.eval₂_comp_X_sq_eq_laurent_eval₂ q LaurentPolynomial.C s
    rw [hs_inv, hs_val, hq] at hcomp
    have hev := V.eval₂_conwayPolynomial_eq_alexander ⟨g, hg⟩ LaurentPolynomial.C s
    rw [hs_inv, hs_val] at hev; exact hcomp.trans hev.symm
  have hc2 : conwayQuadraticCoeff V = q.coeff 1 := by
    rw [conwayQuadraticCoeff_def, hconway_eq, ← Polynomial.expand_eq_comp_X_pow,
      Polynomial.coeff_expand (by norm_num : 0 < 2)]; simp
  set u : LaurentPolynomial R := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2
  have hu_eq : u = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - LaurentPolynomial.C 2 := by
    dsimp [u]; rw [map_ofNat]
  have hu_ev : LaurentPolynomial.eval₂ (RingHom.id R) 1 u = 0 := by
    rw [hu_eq]; simp [map_ofNat]; ring
  have hdu : LaurentPolynomial.derivative u = 1 - LaurentPolynomial.T (-2) := by
    rw [hu_eq, map_sub, map_add, LaurentPolynomial.derivative_T, LaurentPolynomial.derivative_T,
      LaurentPolynomial.derivative_C, sub_zero]; norm_num; ring
  have hdu_ev : LaurentPolynomial.eval₂ (RingHom.id R) 1 (LaurentPolynomial.derivative u) = 0 := by
    rw [hdu]; simp
  have hddu_ev : LaurentPolynomial.eval₂ (RingHom.id R) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative u)) = 2 := by
    rw [hdu, map_sub, LaurentPolynomial.derivative_one, LaurentPolynomial.derivative_T, zero_sub]
    simp [map_ofNat]
  have hder1 : LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V) =
      Polynomial.eval₂ LaurentPolynomial.C u (Polynomial.derivative q) *
        LaurentPolynomial.derivative u := by rw [← hq]; exact derivative_eval₂_C_laurent u q
  have hder2 : LaurentPolynomial.derivative
      (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V)) =
        (Polynomial.eval₂ LaurentPolynomial.C u
            (Polynomial.derivative (Polynomial.derivative q)) *
          LaurentPolynomial.derivative u) * LaurentPolynomial.derivative u +
        Polynomial.eval₂ LaurentPolynomial.C u (Polynomial.derivative q) *
          LaurentPolynomial.derivative (LaurentPolynomial.derivative u) := by
    rw [hder1, LaurentPolynomial.derivative_mul, derivative_eval₂_C_laurent]
  rw [hder2, map_add, map_mul, map_mul, map_mul, hdu_ev, hddu_ev, mul_zero, zero_add]
  have hev_dq : LaurentPolynomial.eval₂ (RingHom.id R) 1
      (Polynomial.eval₂ LaurentPolynomial.C u (Polynomial.derivative q)) = q.coeff 1 := by
    have hcomp : (LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)).comp LaurentPolynomial.C =
        RingHom.id R := by ext r; simp
    rw [Polynomial.hom_eval₂, hcomp, hu_ev]
    change Polynomial.eval 0 (Polynomial.derivative q) = q.coeff 1
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [hev_dq, hc2]; ring

end ConwayQuadratic

/-! ### 5. Rational Dehn Surgery, Jumps, Walker–Lescop Splice, Connected Sums, and Witnesses -/

section CassonWalkerSurgery

/-- Normalized **Casson–Walker invariant of rational Dehn surgery** `S³_{p/q}(K)` for a knot
with Seifert matrix `V`: `λ(S³_{p/q}(K)) = λ(L(p, q)) + (q / p) * c₂(V)`. -/
noncomputable def cassonWalkerRationalSurgery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (p : ℕ) (q : ℤ) : ℚ :=
  cassonWalkerLens p q + ((q : ℚ) / (p : ℚ)) * ((conwayQuadraticCoeff V : ℤ) : ℚ)

/-- Definitional unfolding of `cassonWalkerRationalSurgery`. -/
theorem cassonWalkerRationalSurgery_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery V p q =
      cassonWalkerLens p q + ((q : ℚ) / (p : ℚ)) * ((conwayQuadraticCoeff V : ℤ) : ℚ) := by rfl

/-- At `p = 0`, `cassonWalkerRationalSurgery V 0 q = 0`. -/
@[simp, grind =]
theorem cassonWalkerRationalSurgery_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (q : ℤ) : cassonWalkerRationalSurgery V 0 q = 0 := by
  simp [cassonWalkerRationalSurgery_def]

/-- At `q = 0` (`0`-surgery / meridional trivialization convention),
`cassonWalkerRationalSurgery V p 0 = 0`. -/
@[simp, grind =]
theorem cassonWalkerRationalSurgery_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (p : ℕ) : cassonWalkerRationalSurgery V p 0 = 0 := by
  simp [cassonWalkerRationalSurgery_def]

/-- For integral homology spheres `S³_{1/q}(K)` (`p = 1`),
`cassonWalkerRationalSurgery V 1 q = q * c₂(V)`. -/
@[simp, grind =]
theorem cassonWalkerRationalSurgery_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (q : ℤ) :
    cassonWalkerRationalSurgery V 1 q = (q : ℚ) * ((conwayQuadraticCoeff V : ℤ) : ℚ) := by
  simp [cassonWalkerRationalSurgery_def]

/-- For the unknot (empty Seifert matrix), rational surgery reduces to `cassonWalkerLens`. -/
@[simp, grind =]
theorem cassonWalkerRationalSurgery_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (V : Matrix ι ι ℤ) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery V p q = cassonWalkerLens p q := by
  simp [cassonWalkerRationalSurgery_def]

/-- S-equivalence invariance of `cassonWalkerRationalSurgery`. -/
theorem cassonWalkerRationalSurgery_eq_of_sEquivalent
    {V W : TauCeti.KnotTheory.IntegralSquareMatrix} (h : V.SEquivalent W) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery V.2 p q = cassonWalkerRationalSurgery W.2 p q := by
  simp [cassonWalkerRationalSurgery_def, conwayQuadraticCoeff_eq_of_sEquivalent h]

/-- Negating the surgery slope negates `cassonWalkerRationalSurgery`. -/
@[simp, grind =]
theorem cassonWalkerRationalSurgery_neg_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery V p (-q) = -cassonWalkerRationalSurgery V p q := by
  simp [cassonWalkerRationalSurgery_def]; ring

/-- **Orientation reversal for rational Dehn surgery** on a mirror knot (`-Vᵀ`, slope `-q / p`):
`cassonWalkerRationalSurgery (-Vᵀ) p (-q) = -cassonWalkerRationalSurgery V p q`. -/
theorem cassonWalkerRationalSurgery_mirror {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (h : Even (Fintype.card ι)) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery (-Vᵀ) p (-q) = -cassonWalkerRationalSurgery V p q := by
  rw [cassonWalkerRationalSurgery_neg_slope, cassonWalkerRationalSurgery_def,
    cassonWalkerRationalSurgery_def, conwayQuadraticCoeff_neg_of_even Vᵀ h,
    conwayQuadraticCoeff_transpose]

/-- **Periodicity Alexander jump (`q ↦ q + k * p`)**: shifting `q` by `k * p` (`0 < p`)
changes `cassonWalkerRationalSurgery V p q` by `k * conwayQuadraticCoeff V`. -/
theorem cassonWalkerRationalSurgery_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) {p : ℕ} (hp : 0 < p) (q k : ℤ) :
    cassonWalkerRationalSurgery V p (q + k * (p : ℤ)) - cassonWalkerRationalSurgery V p q =
      (k : ℚ) * ((conwayQuadraticCoeff V : ℤ) : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [cassonWalkerRationalSurgery_def, cassonWalkerRationalSurgery_def, cassonWalkerLens_add_mul]
  push_cast; field_simp; ring

/-- **Periodicity Alexander second-derivative jump**: for even-size `V` and `0 < p`,
`2 * (λ(S³_{p/(q + k p)}(K)) - λ(S³_{p/q}(K))) = k * Δ_V''(1)`. -/
theorem cassonWalkerRationalSurgery_add_mul_alexander {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (h : Even (Fintype.card ι)) {p : ℕ} (hp : 0 < p) (q k : ℤ) :
    2 * (cassonWalkerRationalSurgery V p (q + k * (p : ℤ)) -
        cassonWalkerRationalSurgery V p q) =
      (k : ℚ) * (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative
          (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V))) : ℚ) := by
  rw [cassonWalkerRationalSurgery_add_mul V hp q k, eval₂_one_second_derivative_alexander V h]
  push_cast; ring

/-- Monotonicity of surgery jumps along `k ↦ q + k * p` when `0 ≤ conwayQuadraticCoeff V`. -/
theorem cassonWalkerRationalSurgery_add_mul_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hc : 0 ≤ conwayQuadraticCoeff V) {p : ℕ} (hp : 0 < p) (q : ℤ)
    {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    cassonWalkerRationalSurgery V p (q + k₁ * (p : ℤ)) ≤
      cassonWalkerRationalSurgery V p (q + k₂ * (p : ℤ)) := by
  rw [show q + k₂ * (p : ℤ) = (q + k₁ * (p : ℤ)) + (k₂ - k₁) * (p : ℤ) by ring, ← sub_nonneg,
    cassonWalkerRationalSurgery_add_mul V hp]
  exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr hle) (by exact_mod_cast hc)

/-- **Distance-1 Dehn-surgery jump** (`p₁ * q₂ - p₂ * q₁ = 1`): for `0 < p₁`, `0 < p₂`,
`λ(S³_{p₂/q₂}(K)) - λ(S³_{p₁/q₁}(K)) = c₂(V) / (p₁ p₂) - (p₁² + p₂² + 1) / (24 p₁ p₂) + 1/8`. -/
theorem cassonWalkerRationalSurgery_distance_one_jump {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {q₁ q₂ : ℤ}
    (hdist : (p₁ : ℤ) * q₂ - (p₂ : ℤ) * q₁ = 1) :
    cassonWalkerRationalSurgery V p₂ q₂ - cassonWalkerRationalSurgery V p₁ q₁ =
      ((conwayQuadraticCoeff V : ℤ) : ℚ) / ((p₁ : ℚ) * (p₂ : ℚ)) -
        ((p₁ : ℚ) ^ 2 + (p₂ : ℚ) ^ 2 + 1) / (24 * (p₁ : ℚ) * (p₂ : ℚ)) + 1 / 8 := by
  have hcop2 : IsCoprime q₂ (p₂ : ℤ) := ⟨(p₁ : ℤ), -q₁, by linear_combination hdist⟩
  have hjk : -q₁ * (p₂ : ℤ) + (p₁ : ℤ) * q₂ = 1 := by linear_combination hdist
  have hQ1 : q₂ * (p₁ : ℤ) - (p₂ : ℤ) * q₁ = 1 := by linear_combination hdist
  have hQ : 0 < q₂ * (p₁ : ℤ) - (p₂ : ℤ) * q₁ := by omega
  have h3 := GaussSum.twelve_mul_dedekindSum_three_term hp₂ hp₁ hcop2 hjk hQ
  rw [hQ1, GaussSum.dedekindSum_one_right, mul_zero, add_zero] at h3
  have hp1Q : (p₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne'
  have hp2Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hdistQ : (p₁ : ℚ) * (q₂ : ℚ) - (p₂ : ℚ) * (q₁ : ℚ) = 1 := by exact_mod_cast hdist
  have hded_diff : cassonWalkerLens p₂ q₂ - cassonWalkerLens p₁ q₁ =
      -((p₁ : ℚ) ^ 2 + (p₂ : ℚ) ^ 2 + 1) / (24 * (p₁ : ℚ) * (p₂ : ℚ)) + 1 / 8 := by
    have h3m : 12 * GaussSum.dedekindSum q₂ (p₂ : ℤ) * (p₁ : ℚ) * (p₂ : ℚ) =
        12 * GaussSum.dedekindSum q₁ (p₁ : ℤ) * (p₁ : ℚ) * (p₂ : ℚ) +
          ((p₁ : ℚ) ^ 2 + (p₂ : ℚ) ^ 2 + 1) - 3 * (p₁ : ℚ) * (p₂ : ℚ) := by
      push_cast at h3; field_simp at h3; linear_combination h3
    rw [cassonWalkerLens_def, cassonWalkerLens_def]; field_simp; linear_combination -16 * h3m
  have hslope_diff :
      ((q₂ : ℚ) / (p₂ : ℚ) - (q₁ : ℚ) / (p₁ : ℚ)) * ((conwayQuadraticCoeff V : ℤ) : ℚ) =
        ((conwayQuadraticCoeff V : ℤ) : ℚ) / ((p₁ : ℚ) * (p₂ : ℚ)) := by
    field_simp; linear_combination ((conwayQuadraticCoeff V : ℤ) : ℚ) * hdistQ
  rw [cassonWalkerRationalSurgery_def, cassonWalkerRationalSurgery_def]
  linear_combination hded_diff + hslope_diff

/-- **Distance-1 Dehn-surgery Alexander second-derivative jump**: for even-size `V` and
`p₁ * q₂ - p₂ * q₁ = 1`, expresses the distance-1 jump via `(d²/dt²) Δ_V(t) |_{t=1}`. -/
theorem cassonWalkerRationalSurgery_distance_one_alexander_jump {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι ℤ) (h : Even (Fintype.card ι))
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {q₁ q₂ : ℤ}
    (hdist : (p₁ : ℤ) * q₂ - (p₂ : ℤ) * q₁ = 1) :
    cassonWalkerRationalSurgery V p₂ q₂ - cassonWalkerRationalSurgery V p₁ q₁ =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
          (LaurentPolynomial.derivative
            (LaurentPolynomial.derivative (TauCeti.KnotTheory.alexander V))) : ℚ) /
          (2 * (p₁ : ℚ) * (p₂ : ℚ)) -
        ((p₁ : ℚ) ^ 2 + (p₂ : ℚ) ^ 2 + 1) / (24 * (p₁ : ℚ) * (p₂ : ℚ)) + 1 / 8 := by
  have hp1Q : (p₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne'
  have hp2Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  rw [cassonWalkerRationalSurgery_distance_one_jump V hp₁ hp₂ hdist,
    eval₂_one_second_derivative_alexander V h]
  push_cast; field_simp

/-- **Walker–Lescop splice invariant** of `X(K₁) ∪_A X(K₂)` along a gluing matrix
`A : Matrix (Fin 2) (Fin 2) ℤ` with `det A = -1` (where `A *ᵥ ![1, 0]` is the image of `μ₁` and
`A *ᵥ ![0, 1]` is the image of `λ₁`, so `|H₁(M)| = |A 0 1|`):
`λ(X(K₁) ∪_A X(K₂)) =
  λ(L(|A 0 1|, sign(A 0 1) * A 1 1)) - (A 0 0 / A 0 1) c₂(V₁) + (A 1 1 / A 0 1) c₂(V₂)`. -/
noncomputable def cassonWalkerSplice {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  cassonWalkerLens (A 0 1).natAbs ((A 0 1).sign * A 1 1) -
    ((A 0 0 : ℚ) / (A 0 1 : ℚ)) * ((conwayQuadraticCoeff V₁ : ℤ) : ℚ) +
    ((A 1 1 : ℚ) / (A 0 1 : ℚ)) * ((conwayQuadraticCoeff V₂ : ℤ) : ℚ)

/-- Definitional unfolding of `cassonWalkerSplice`. -/
theorem cassonWalkerSplice_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) :
    cassonWalkerSplice V₁ V₂ A =
      cassonWalkerLens (A 0 1).natAbs ((A 0 1).sign * A 1 1) -
        ((A 0 0 : ℚ) / (A 0 1 : ℚ)) * ((conwayQuadraticCoeff V₁ : ℤ) : ℚ) +
        ((A 1 1 : ℚ) / (A 0 1 : ℚ)) * ((conwayQuadraticCoeff V₂ : ℤ) : ℚ) := by rfl

/-- Sign reversal `A ↦ -A` of the boundary gluing matrix preserves `cassonWalkerSplice`. -/
@[simp, grind =]
theorem cassonWalkerSplice_neg_matrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) :
    cassonWalkerSplice V₁ V₂ (-A) = cassonWalkerSplice V₁ V₂ A := by
  rw [cassonWalkerSplice_def, cassonWalkerSplice_def]
  simp only [Matrix.neg_apply, Int.natAbs_neg, Int.sign_neg, neg_mul, mul_neg, neg_neg,
    Int.cast_neg, neg_div_neg_eq]

private lemma sign_mul_sign_of_ne_zero {x : ℤ} (hx : x ≠ 0) : x.sign * x.sign = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [Int.sign_eq_neg_one_of_neg hneg]
  · simp [Int.sign_eq_one_of_pos hpos]

private lemma splice_mul_modEq_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = -1)
    (hb : A 0 1 ≠ 0) :
    (-(A 0 1).sign * A 0 0) * ((A 0 1).sign * A 1 1) ≡ 1 [ZMOD (A 0 1).natAbs] := by
  rw [Matrix.det_fin_two] at hdet
  have hs_sq := sign_mul_sign_of_ne_zero hb
  have hp_eq : (A 0 1).sign * ((A 0 1).natAbs : ℤ) = A 0 1 := Int.sign_mul_natAbs (A 0 1)
  have h1 : ((A 0 1).sign * (A 0 1).sign) * (A 0 0 * A 1 1) = A 0 0 * A 1 1 := by
    rw [hs_sq, one_mul]
  have hmul : 1 - (-(A 0 1).sign * A 0 0) * ((A 0 1).sign * A 1 1) =
      ((A 0 1).natAbs : ℤ) * ((A 0 1).sign * A 1 0) := by
    linear_combination hdet + h1 - A 1 0 * hp_eq
  exact Int.modEq_iff_dvd.mpr ⟨(A 0 1).sign * A 1 0, hmul⟩

/-- When `K₁` is the unknot (`IsEmpty ι₁`) and `0 < A 0 1`, `cassonWalkerSplice` specializes to
rational Dehn surgery on `K₂` of slope `(A 0 1) / (A 1 1)`. -/
theorem cassonWalkerSplice_unknot_left {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [IsEmpty ι₁] [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hpos : 0 < A 0 1) :
    cassonWalkerSplice V₁ V₂ A = cassonWalkerRationalSurgery V₂ (A 0 1).natAbs (A 1 1) := by
  have hnat : ((A 0 1).natAbs : ℚ) = (A 0 1 : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
  rw [cassonWalkerSplice_def, cassonWalkerRationalSurgery_def, conwayQuadraticCoeff_of_isEmpty V₁,
    Int.sign_eq_one_of_pos hpos, one_mul, hnat]
  simp

/-- When `K₂` is the unknot (`IsEmpty ι₂`), `A.det = -1`, and `0 < A 0 1`, `cassonWalkerSplice`
specializes to rational Dehn surgery on `K₁` of slope `(A 0 1) / (-A 0 0)`. -/
theorem cassonWalkerSplice_unknot_right {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [IsEmpty ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = -1) (hpos : 0 < A 0 1) :
    cassonWalkerSplice V₁ V₂ A = cassonWalkerRationalSurgery V₁ (A 0 1).natAbs (-A 0 0) := by
  have hsign := Int.sign_eq_one_of_pos hpos
  have hnat : ((A 0 1).natAbs : ℚ) = (A 0 1 : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
  have hinv := splice_mul_modEq_one hdet hpos.ne'
  rw [hsign, one_mul, neg_one_mul] at hinv
  rw [cassonWalkerSplice_def, cassonWalkerRationalSurgery_def, conwayQuadraticCoeff_of_isEmpty V₂,
    hsign, one_mul, ← cassonWalkerLens_eq_of_mul_modEq_one hinv, hnat]
  push_cast; ring

/-- **Walker–Lescop splice surgery decomposition**: for any `det A = -1` gluing matrix with
`A 0 1 ≠ 0`, writing `p = (A 0 1).natAbs`, `q₁ = -(A 0 1).sign * A 0 0`, and
`q₂ = (A 0 1).sign * A 1 1`,
`cassonWalkerSplice V₁ V₂ A = λ(S³_{p/q₁}(K₁)) + λ(S³_{p/q₂}(K₂)) - λ(L(p, q₂))`. -/
theorem cassonWalkerSplice_eq_surgery_decomp {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = -1) (hb : A 0 1 ≠ 0) :
    let p := (A 0 1).natAbs
    let q₁ := -(A 0 1).sign * A 0 0
    let q₂ := (A 0 1).sign * A 1 1
    cassonWalkerSplice V₁ V₂ A =
      cassonWalkerRationalSurgery V₁ p q₁ + cassonWalkerRationalSurgery V₂ p q₂ -
        cassonWalkerLens p q₂ := by
  dsimp only
  set p := (A 0 1).natAbs
  set s := (A 0 1).sign
  have hs_sq : s * s = 1 := sign_mul_sign_of_ne_zero hb
  have hp_eq : (p : ℤ) * s = A 0 1 := by have := Int.sign_mul_natAbs (A 0 1); linarith
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  have hbQ : (A 0 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hpsQ : (p : ℚ) * (s : ℚ) = (A 0 1 : ℚ) := by exact_mod_cast hp_eq
  have hssQ : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast hs_sq
  have hq1_div : ((-s * A 0 0 : ℤ) : ℚ) / (p : ℚ) = -(A 0 0 : ℚ) / (A 0 1 : ℚ) := by
    push_cast; field_simp
    linear_combination (s : ℚ) * (A 0 0 : ℚ) * hpsQ - (p : ℚ) * (A 0 0 : ℚ) * hssQ
  have hq2_div : ((s * A 1 1 : ℤ) : ℚ) / (p : ℚ) = (A 1 1 : ℚ) / (A 0 1 : ℚ) := by
    push_cast; field_simp
    linear_combination -(s : ℚ) * (A 1 1 : ℚ) * hpsQ + (p : ℚ) * (A 1 1 : ℚ) * hssQ
  rw [cassonWalkerSplice_def, cassonWalkerRationalSurgery_def, cassonWalkerRationalSurgery_def,
    cassonWalkerLens_eq_of_mul_modEq_one (splice_mul_modEq_one hdet hb), hq1_div, hq2_div]
  ring

/-- **Homological splice additivity**: when `det A = -1` and `A 0 1 = 1` (an integral homology
sphere splice), `cassonWalkerSplice V₁ V₂ A = λ(S³_{1/(-A 0 0)}(K₁)) + λ(S³_{1/(A 1 1)}(K₂))`. -/
theorem cassonWalkerSplice_homological_additivity {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = -1) (hb : A 0 1 = 1) :
    cassonWalkerSplice V₁ V₂ A =
      cassonWalkerRationalSurgery V₁ 1 (-A 0 0) +
        cassonWalkerRationalSurgery V₂ 1 (A 1 1) := by
  have hdec := cassonWalkerSplice_eq_surgery_decomp V₁ V₂ hdet (by rw [hb]; exact one_ne_zero)
  simpa [hb] using hdec

/-- Symmetry of `cassonWalkerSplice` under swapping the two knot exteriors and inverting `A`
(`A⁻¹ = -A.adjugate` when `det A = -1`). -/
theorem cassonWalkerSplice_swap_adjugate {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = -1) (hb : A 0 1 ≠ 0) :
    cassonWalkerSplice V₂ V₁ (-A.adjugate) = cassonWalkerSplice V₁ V₂ A := by
  have hadj_00 : (-A.adjugate) 0 0 = -A 1 1 := by simp [Matrix.adjugate_fin_two]
  have hadj_01 : (-A.adjugate) 0 1 = A 0 1 := by simp [Matrix.adjugate_fin_two]
  have hadj_11 : (-A.adjugate) 1 1 = -A 0 0 := by simp [Matrix.adjugate_fin_two]
  have hlen : cassonWalkerLens (A 0 1).natAbs ((A 0 1).sign * (-A 0 0)) =
      cassonWalkerLens (A 0 1).natAbs ((A 0 1).sign * A 1 1) := by
    rw [show (A 0 1).sign * (-A 0 0) = -(A 0 1).sign * A 0 0 by ring]
    exact cassonWalkerLens_eq_of_mul_modEq_one (splice_mul_modEq_one hdet hb)
  rw [cassonWalkerSplice_def, cassonWalkerSplice_def, hadj_00, hadj_01, hadj_11, hlen]
  push_cast; ring

/-- **Orientation reversal for `cassonWalkerSplice`**, `cassonWalkerLens`, and
`cassonWalkerRationalSurgery`: mirroring both Seifert matrices `Vᵢ ↦ -Vᵢᵀ` and conjugating `A` by
`diag(1, -1)` negates `cassonWalkerSplice`, negating slope negates `cassonWalkerLens`, and mirroring
plus slope negation negates `cassonWalkerRationalSurgery`. -/
theorem cassonWalker_orientationReversal :
    (∀ (p : ℕ) (q : ℤ), cassonWalkerLens p (-q) = -cassonWalkerLens p q) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ),
      Even (Fintype.card ι) → ∀ (p : ℕ) (q : ℤ),
        cassonWalkerRationalSurgery (-Vᵀ) p (-q) = -cassonWalkerRationalSurgery V p q) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (V₁ : Matrix ι₁ ι₁ ℤ) (V₂ : Matrix ι₂ ι₂ ℤ),
      Even (Fintype.card ι₁) → Even (Fintype.card ι₂) →
      ∀ (A : Matrix (Fin 2) (Fin 2) ℤ),
        let J : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
        cassonWalkerSplice (-V₁ᵀ) (-V₂ᵀ) (J * A * J) = -cassonWalkerSplice V₁ V₂ A) := by
  refine ⟨cassonWalkerLens_neg, fun V h p q ↦ cassonWalkerRationalSurgery_mirror V h p q,
    fun V₁ V₂ h₁ h₂ A ↦ ?_⟩
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
  have hJ00 : J 0 0 = 1 := rfl; have hJ01 : J 0 1 = 0 := rfl
  have hJ10 : J 1 0 = 0 := rfl; have hJ11 : J 1 1 = -1 := rfl
  have h00 : (J * A * J) 0 0 = A 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ00, hJ01, hJ10]; ring
  have h01 : (J * A * J) 0 1 = -A 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ00, hJ01, hJ11]; ring
  have h11 : (J * A * J) 1 1 = A 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ01, hJ10, hJ11]; ring
  rw [cassonWalkerSplice_def, cassonWalkerSplice_def, h00, h01, h11,
    conwayQuadraticCoeff_neg_of_even V₁ᵀ h₁, conwayQuadraticCoeff_neg_of_even V₂ᵀ h₂,
    conwayQuadraticCoeff_transpose, conwayQuadraticCoeff_transpose]
  simp only [Int.natAbs_neg, Int.sign_neg, neg_mul, cassonWalkerLens_neg, Int.cast_neg, div_neg]
  ring

/-- Casson–Walker invariant of a disjoint finite family of rational Dehn surgeries
`#_{i : ι} S³_{p i / q i}(K_i)`. -/
noncomputable def cassonWalkerSurgeryFamily {ι : Type*} [Fintype ι]
    (F : ι → TauCeti.KnotTheory.IntegralSquareMatrix) (p : ι → ℕ) (q : ι → ℤ) : ℚ :=
  ∑ i : ι, cassonWalkerRationalSurgery (F i).2 (p i) (q i)

/-- Definitional unfolding of `cassonWalkerSurgeryFamily`. -/
theorem cassonWalkerSurgeryFamily_def {ι : Type*} [Fintype ι]
    (F : ι → TauCeti.KnotTheory.IntegralSquareMatrix) (p : ι → ℕ) (q : ι → ℤ) :
    cassonWalkerSurgeryFamily F p q =
      ∑ i : ι, cassonWalkerRationalSurgery (F i).2 (p i) (q i) := by rfl

/-- The empty surgery family (corresponding to `S³`) has Casson–Walker invariant `0`. -/
@[simp, grind =]
theorem cassonWalkerSurgeryFamily_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (F : ι → TauCeti.KnotTheory.IntegralSquareMatrix) (p : ι → ℕ) (q : ι → ℤ) :
    cassonWalkerSurgeryFamily F p q = 0 := by simp [cassonWalkerSurgeryFamily_def]

/-- **Disjoint surgery-family additivity** under `Sum.elim`: the Casson–Walker invariant is
additive over connected sums of finite Dehn-surgery families. -/
theorem cassonWalkerSurgeryFamily_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F₁ : ι → TauCeti.KnotTheory.IntegralSquareMatrix) (p₁ : ι → ℕ) (q₁ : ι → ℤ)
    (F₂ : κ → TauCeti.KnotTheory.IntegralSquareMatrix) (p₂ : κ → ℕ) (q₂ : κ → ℤ) :
    cassonWalkerSurgeryFamily (Sum.elim F₁ F₂) (Sum.elim p₁ p₂) (Sum.elim q₁ q₂) =
      cassonWalkerSurgeryFamily F₁ p₁ q₁ + cassonWalkerSurgeryFamily F₂ p₂ q₂ := by
  rw [cassonWalkerSurgeryFamily_def, cassonWalkerSurgeryFamily_def,
    cassonWalkerSurgeryFamily_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]; rfl

/-- **Connected-sum additivity on Seifert matrices** (`1/q`-surgery, i.e., integral homology
spheres): `λ(S³_{1/q}(K₁ # K₂)) = λ(S³_{1/q}(K₁)) + λ(S³_{1/q}(K₂))`. -/
theorem cassonWalkerRationalSurgery_fromBlocks_one {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {V₁ : Matrix ι₁ ι₁ ℤ} {V₂ : Matrix ι₂ ι₂ ℤ}
    (h₁ : (V₁ - V₁ᵀ).det = 1) (h₂ : (V₂ - V₂ᵀ).det = 1) (q : ℤ) :
    cassonWalkerRationalSurgery (Matrix.fromBlocks V₁ 0 0 V₂) 1 q =
      cassonWalkerRationalSurgery V₁ 1 q + cassonWalkerRationalSurgery V₂ 1 q := by
  simp only [cassonWalkerRationalSurgery_one_left, conwayQuadraticCoeff_fromBlocks_zero h₁ h₂,
    Int.cast_add]; ring

/-- **Connected-sum additivity on Seifert matrices** (general rational `p/q`-surgery):
`λ(S³_{p/q}(K₁ # K₂)) + λ(L(p, q)) = λ(S³_{p/q}(K₁)) + λ(S³_{p/q}(K₂))`. -/
theorem cassonWalkerRationalSurgery_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {V₁ : Matrix ι₁ ι₁ ℤ} {V₂ : Matrix ι₂ ι₂ ℤ}
    (h₁ : (V₁ - V₁ᵀ).det = 1) (h₂ : (V₂ - V₂ᵀ).det = 1) (p : ℕ) (q : ℤ) :
    cassonWalkerRationalSurgery (Matrix.fromBlocks V₁ 0 0 V₂) p q + cassonWalkerLens p q =
      cassonWalkerRationalSurgery V₁ p q + cassonWalkerRationalSurgery V₂ p q := by
  simp only [cassonWalkerRationalSurgery_def, conwayQuadraticCoeff_fromBlocks_zero h₁ h₂,
    Int.cast_add]; ring

/-- **Casson–Walker connected-sum additivity**: combines Seifert block-diagonal `fromBlocks`
additivity (both general `p/q`-surgery and `1/q`-surgery) with disjoint finite surgery-family
additivity via `Sum.elim`. -/
theorem cassonWalker_connectedSum_additivity :
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      {V₁ : Matrix ι₁ ι₁ ℤ} {V₂ : Matrix ι₂ ι₂ ℤ},
      (V₁ - V₁ᵀ).det = 1 → (V₂ - V₂ᵀ).det = 1 → ∀ (p : ℕ) (q : ℤ),
        cassonWalkerRationalSurgery (Matrix.fromBlocks V₁ 0 0 V₂) p q + cassonWalkerLens p q =
          cassonWalkerRationalSurgery V₁ p q + cassonWalkerRationalSurgery V₂ p q) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      {V₁ : Matrix ι₁ ι₁ ℤ} {V₂ : Matrix ι₂ ι₂ ℤ},
      (V₁ - V₁ᵀ).det = 1 → (V₂ - V₂ᵀ).det = 1 → ∀ (q : ℤ),
        cassonWalkerRationalSurgery (Matrix.fromBlocks V₁ 0 0 V₂) 1 q =
          cassonWalkerRationalSurgery V₁ 1 q + cassonWalkerRationalSurgery V₂ 1 q) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (F₁ : ι → TauCeti.KnotTheory.IntegralSquareMatrix) (p₁ : ι → ℕ) (q₁ : ι → ℤ)
      (F₂ : κ → TauCeti.KnotTheory.IntegralSquareMatrix) (p₂ : κ → ℕ) (q₂ : κ → ℤ),
      cassonWalkerSurgeryFamily (Sum.elim F₁ F₂) (Sum.elim p₁ p₂) (Sum.elim q₁ q₂) =
        cassonWalkerSurgeryFamily F₁ p₁ q₁ + cassonWalkerSurgeryFamily F₂ p₂ q₂) :=
  ⟨fun h₁ h₂ p q ↦ cassonWalkerRationalSurgery_fromBlocks_zero h₁ h₂ p q,
    fun h₁ h₂ q ↦ cassonWalkerRationalSurgery_fromBlocks_one h₁ h₂ q,
    fun F₁ p₁ q₁ F₂ p₂ q₂ ↦ cassonWalkerSurgeryFamily_sumElim F₁ p₁ q₁ F₂ p₂ q₂⟩

/-! ### Concrete Knot and Surgery Witnesses -/

/-- Conway quadratic coefficient of the right-handed trefoil equals `1`. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_trefoilSeifertMatrix :
    conwayQuadraticCoeff TauCeti.KnotTheory.trefoilSeifertMatrix = 1 := by
  simp [conwayQuadraticCoeff_def, TauCeti.KnotTheory.conwayPolynomial_trefoilSeifertMatrix,
    Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- Conway quadratic coefficient of the figure-eight knot equals `-1`. -/
@[simp, grind =]
theorem conwayQuadraticCoeff_figureEightSeifertMatrix :
    conwayQuadraticCoeff TauCeti.KnotTheory.figureEightSeifertMatrix = -1 := by
  simp [conwayQuadraticCoeff_def, TauCeti.KnotTheory.conwayPolynomial_figureEightSeifertMatrix,
    Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- Concrete trefoil, figure-eight, `+6`-surgery lens splitting, Alexander second-derivative,
and connected-sum witness. -/
theorem cassonWalker_trefoil_figureEight_surgery :
    cassonWalkerRationalSurgery TauCeti.KnotTheory.trefoilSeifertMatrix 1 1 = 1 ∧
    cassonWalkerRationalSurgery TauCeti.KnotTheory.figureEightSeifertMatrix 1 1 = -1 ∧
    cassonWalkerRationalSurgery TauCeti.KnotTheory.trefoilSeifertMatrix 6 1 =
      -(cassonWalkerLens 2 1 + cassonWalkerLens 3 1) ∧
    cassonWalkerRationalSurgery
      (Matrix.fromBlocks TauCeti.KnotTheory.trefoilSeifertMatrix 0 0
        TauCeti.KnotTheory.figureEightSeifertMatrix) 1 5 = 0 ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix))) = 2 ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix))) = -2 := by
  have htref_det : (TauCeti.KnotTheory.trefoilSeifertMatrix -
      TauCeti.KnotTheory.trefoilSeifertMatrixᵀ).det = 1 := by simp [Matrix.det_fin_two]
  have hfig_det : (TauCeti.KnotTheory.figureEightSeifertMatrix -
      TauCeti.KnotTheory.figureEightSeifertMatrixᵀ).det = 1 := by simp [Matrix.det_fin_two]
  have hc6 : cassonWalkerLens 6 1 = -5 / 36 := by
    rw [cassonWalkerLens_one_right (by decide)]; norm_num
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [cassonWalkerRationalSurgery_def, hc6, conwayQuadraticCoeff_trefoilSeifertMatrix,
      cassonWalkerLens_two_left, cassonWalkerLens_three_one]; norm_num
  · rw [cassonWalkerRationalSurgery_fromBlocks_one htref_det hfig_det 5]; simp
  · rw [eval₂_one_second_derivative_alexander _ (by decide),
      conwayQuadraticCoeff_trefoilSeifertMatrix]; norm_num
  · rw [eval₂_one_second_derivative_alexander _ (by decide),
      conwayQuadraticCoeff_figureEightSeifertMatrix]; norm_num

end CassonWalkerSurgery

end PaperLib.LowDimTopology.Casson
