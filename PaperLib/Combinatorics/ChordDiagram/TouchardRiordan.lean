/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.MatchingCrossings

import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Touchard–Riordan Formula

This module proves the classical Touchard–Riordan formula for the crossing generating polynomial
`TauCeti.touchardRiordanPoly` of perfect matchings on `Fin (2 * m)`:
$$(1 - X)^m T_{2m}(X) = \sum_{i = 0}^m (-1)^i
  \left(\binom{2m}{m - i} - \binom{2m}{m - i - 1}\right) X^{\binom{i + 1}{2}}$$
in `ℤ[X]` and over every commutative ring `R`, via the Rogers continuous $q$-Hermite basis and
Cauchy's $q$-binomial identity. It also records concrete evaluations and sharpness witnesses.

## Main declarations

- `TauCeti.one_sub_X_pow_mul_touchardRiordanPoly`: universal Touchard–Riordan identity in `ℤ[X]`.
- `TauCeti.one_sub_pow_mul_eval_touchardRiordanPoly`: evaluated Touchard–Riordan identity over any
  commutative ring `R`.
- `TauCeti.touchardRiordanPoly_two`, `TauCeti.touchardRiordanPoly_eval_zero_ne_motzkin_two`,
  `TauCeti.motzkinTriangle_four_row`: concrete evaluations and sharpness witnesses.
-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

section TouchardRiordanProof

/-- Auxiliary crossing-weight polynomial `W(k, h)` for lattice paths of length `k` from height `0`
to height `h` with up-step weight `1` and down-step weight `(1 - X^h)`:
`W(0, 0) = 1`, `W(k + 1, h) = W(k, h - 1) + (1 - X^(h + 1)) W(k, h + 1)`. -/
private noncomputable def scaledDyckWeight : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => (1 - X) * scaledDyckWeight k 1
  | k + 1, h + 1 => scaledDyckWeight k h + (1 - X ^ (h + 2)) * scaledDyckWeight k (h + 2)

private lemma one_sub_X_mul_qInt (h : ℕ) :
    (1 - (X : ℤ[X])) * QAnalogue.qInt (X : ℤ[X]) h = 1 - X ^ h := by
  induction h with
  | zero => simp [QAnalogue.qInt_zero]
  | succ h ih => rw [QAnalogue.qInt_succ, mul_add, ih]; ring

private lemma scaledDyckWeight_eq_zero_of_lt {a b : ℕ} (h : a < b) : scaledDyckWeight a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b => simp [scaledDyckWeight]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => simp only [scaledDyckWeight]; rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma scaledDyckWeight_eq_pow_mul_dyckQWeight (k h : ℕ) (heven : (k + h) % 2 = 0) :
    (1 - (X : ℤ[X])) ^ ((k - h) / 2) * dyckQWeight k h = scaledDyckWeight k h := by
  induction k generalizing h with
  | zero =>
    cases h with
    | zero => simp [scaledDyckWeight, dyckQWeight_zero_zero]
    | succ h => simp [scaledDyckWeight]
  | succ k ih =>
    cases h with
    | zero =>
      simp only [scaledDyckWeight, dyckQWeight_succ_zero]
      have hexp : (k + 1 - 0) / 2 = (k - 1) / 2 + 1 := by omega
      rw [hexp, pow_succ', mul_assoc, ih 1 (by omega)]
    | succ h =>
      simp only [scaledDyckWeight, dyckQWeight_succ_succ]
      by_cases hkh : k < h
      · rw [dyckQWeight_eq_zero_of_lt hkh, dyckQWeight_eq_zero_of_lt (by omega),
          scaledDyckWeight_eq_zero_of_lt hkh, scaledDyckWeight_eq_zero_of_lt (by omega)]
        ring
      · push Not at hkh
        have he1 : (k + 1 - (h + 1)) / 2 = (k - h) / 2 := by omega
        by_cases hkh2 : k < h + 2
        · rw [dyckQWeight_eq_zero_of_lt hkh2, scaledDyckWeight_eq_zero_of_lt hkh2, mul_zero,
            add_zero, mul_zero, add_zero, he1, ih h (by omega)]
        · push Not at hkh2
          have he2 : (k + 1 - (h + 1)) / 2 = (k - (h + 2)) / 2 + 1 := by omega
          rw [mul_add, he1, ih h (by omega)]
          congr 1
          have hstep : (1 - (X : ℤ[X])) ^ ((k - h) / 2) *
              (QAnalogue.qInt (X : ℤ[X]) (h + 2) * dyckQWeight k (h + 2)) =
              ((1 - X) * QAnalogue.qInt (X : ℤ[X]) (h + 2)) *
                ((1 - X) ^ ((k - (h + 2)) / 2) * dyckQWeight k (h + 2)) := by
            rw [← he1, he2, pow_succ']; ring
          rw [hstep, one_sub_X_mul_qInt, ih (h + 2) (by omega)]

/-- The triangular exponent `k * (k + 1) / 2` for an integer `k : ℤ`. -/
private def triNat (k : ℤ) : ℕ :=
  (k * (k + 1) / 2).toNat

private lemma triNat_natCast (i : ℕ) : triNat (i : ℤ) = i * (i + 1) / 2 := by
  unfold triNat
  have h : (i : ℤ) * ((i : ℤ) + 1) = (((i * (i + 1) : ℕ)) : ℤ) := by push_cast; ring
  rw [h]; omega

private lemma triNat_zero : triNat (0 : ℤ) = 0 := by
  simpa using triNat_natCast 0

private lemma triNat_neg_natCast (i : ℕ) : triNat (-(i : ℤ)) = i * (i - 1) / 2 := by
  unfold triNat
  cases i with
  | zero => simp
  | succ i =>
    have h : (-(↑(i + 1) : ℤ)) * (-(↑(i + 1) : ℤ) + 1) = (((i + 1) * i : ℕ) : ℤ) := by
      push_cast; ring
    rw [h]; simp only [Nat.add_sub_cancel]; omega

/-- The linear functional `L(z^m)` on Laurent exponents `m : ℤ`, sending `2k` to
`(-1)^k X^{triNat k}` and odd integers to `0`. -/
private noncomputable def trMoment (m : ℤ) : ℤ[X] :=
  if m % 2 = 0 then (-1 : ℤ[X]) ^ (m / 2).natAbs * X ^ triNat (m / 2) else 0

private lemma trMoment_two_mul (k : ℤ) :
    trMoment (2 * k) = (-1 : ℤ[X]) ^ k.natAbs * X ^ triNat k := by
  unfold trMoment
  rw [ite_eq_left (Int.mul_emod_right 2 k), Int.mul_ediv_cancel_left k (by decide)]

private lemma trMoment_odd (m : ℤ) (h : m % 2 ≠ 0) : trMoment m = 0 := by
  unfold trMoment; rw [ite_eq_right h]

private lemma neg_one_pow_eq_of_modEq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ[X]) ^ a = (-1 : ℤ[X]) ^ b := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [Even.neg_one_pow (Nat.even_iff.mpr ha), Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr ha), Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

/-- Homogeneous Cauchy $q$-binomial identity in `ℤ[X]`:
$$\prod_{j = 0}^{N - 1} (u - X^j v) = \sum_{r = 0}^N (-1)^r X^{\binom{r}{2}} \binom{N}{r}_X
  u^{N - r} v^r.$$ -/
private lemma prod_sub_X_pow_eq_sum_qBinom (N : ℕ) (u v : ℤ[X]) :
    ∏ j ∈ Finset.range N, (u - (X : ℤ[X]) ^ j * v) =
      ∑ r ∈ Finset.range (N + 1),
        (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom (X : ℤ[X]) N r *
          u ^ (N - r) * v ^ r := by
  induction N with
  | zero => simp [QAnalogue.qBinom_self]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, mul_sub]
    have h1 :
        (∑ r ∈ Finset.range (N + 1),
          (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom (X : ℤ[X]) N r *
            u ^ (N - r) * v ^ r) * u =
        ∑ r ∈ Finset.range (N + 2),
          (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom (X : ℤ[X]) N r *
            u ^ (N + 1 - r) * v ^ r := by
      symm
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self N)]
      simp only [mul_zero, zero_mul, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show N + 1 - r = (N - r) + 1 by omega, pow_succ]; ring
    have h2 :
        (∑ r ∈ Finset.range (N + 1),
          (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom (X : ℤ[X]) N r *
            u ^ (N - r) * v ^ r) * ((X : ℤ[X]) ^ N * v) =
        -(∑ r ∈ Finset.range (N + 2),
          (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) *
            (if r = 0 then 0 else X ^ (N + 1 - r) * QAnalogue.qBinom (X : ℤ[X]) N (r - 1)) *
            u ^ (N + 1 - r) * v ^ r) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : r * (r - 1) / 2 + N = (r + 1) * r / 2 + (N - r) := by
        have htri : (r + 1) * r = r * (r - 1) + 2 * r := by
          cases r with
          | zero => simp
          | succ r => simp only [Nat.add_sub_cancel]; ring
        have hdvd : 2 ∣ r * (r - 1) := by
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (t + t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by simp; ring⟩
        omega
      have hpow : (X : ℤ[X]) ^ (r * (r - 1) / 2) * X ^ N =
          X ^ ((r + 1) * r / 2) * X ^ (N - r) := by rw [← pow_add, ← pow_add, hexp]
      rw [show N + 1 - (r + 1) = N - r by omega, pow_succ (-1 : ℤ[X]) r, pow_succ v r]
      calc
        -((-1 : ℤ[X]) ^ r * (-1) * X ^ ((r + 1) * r / 2) *
              (X ^ (N - r) * QAnalogue.qBinom X N r) * u ^ (N - r) * (v ^ r * v))
          = (-1 : ℤ[X]) ^ r * (X ^ ((r + 1) * r / 2) * X ^ (N - r)) * QAnalogue.qBinom X N r *
              u ^ (N - r) * (v ^ r * v) := by ring
        _ = (-1 : ℤ[X]) ^ r * (X ^ (r * (r - 1) / 2) * X ^ N) * QAnalogue.qBinom X N r *
              u ^ (N - r) * (v ^ r * v) := by rw [← hpow]
        _ = (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom X N r * u ^ (N - r) *
              v ^ r * (X ^ N * v) := by ring
    rw [h1, h2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases r with
    | zero => simp [QAnalogue.qBinom_zero_right]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show N + 1 - (r + 1) = N - r by omega, QAnalogue.qBinom_succ_succ']
      ring

/-- Orthogonality of the Rogers $q$-Hermite basis under `trMoment`: for `n ≥ 1`,
$$\sum_{r = 0}^n \binom{n}{r}_X L(n - 2r) = 0.$$ -/
private lemma sum_qBinom_mul_trMoment_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.range (n + 1),
      QAnalogue.qBinom (X : ℤ[X]) n r * trMoment ((n : ℤ) - 2 * r) = 0 := by
  rcases Nat.even_or_odd n with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · have hd : 1 ≤ d := by omega
    have hprod : ∏ j ∈ Finset.range (d + d), ((X : ℤ[X]) ^ d - X ^ j * 1) = 0 :=
      Finset.prod_eq_zero (i := d) (Finset.mem_range.mpr (by omega)) (by simp)
    rw [prod_sub_X_pow_eq_sum_qBinom] at hprod
    have hfactor :
        (X : ℤ[X]) ^ (d * (3 * d - 1) / 2) *
          ((-1 : ℤ[X]) ^ d *
            ∑ r ∈ Finset.range (d + d + 1),
              QAnalogue.qBinom (X : ℤ[X]) (d + d) r *
                trMoment (((d + d : ℕ) : ℤ) - 2 * r)) = 0 := by
      rw [← hprod, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr2d : r ≤ d + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hm : ((d + d : ℕ) : ℤ) - 2 * (r : ℤ) = 2 * ((d : ℤ) - r) := by push_cast; ring
      rw [hm, trMoment_two_mul]
      have hsgn : (-1 : ℤ[X]) ^ d * (-1 : ℤ[X]) ^ ((d : ℤ) - r).natAbs = (-1 : ℤ[X]) ^ r := by
        rw [← pow_add]
        exact neg_one_pow_eq_of_modEq (by omega)
      have hexp : d * (3 * d - 1) / 2 + triNat ((d : ℤ) - r) =
          r * (r - 1) / 2 + d * (d + d - r) := by
        have h2d : 2 ∣ d * (3 * d - 1) := by
          rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (3 * (t + t) - 1), by ring⟩
          · exact ⟨(2 * t + 1) * (3 * t + 1), by
              rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring⟩
        have h2r : 2 ∣ r * (r - 1) := by
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (t + t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by simp; ring⟩
        by_cases hrd : r ≤ d
        · rw [show (d : ℤ) - r = ((d - r : ℕ) : ℤ) by omega, triNat_natCast]
          have h2dr : 2 ∣ (d - r) * (d - r + 1) := by
            rcases Nat.even_or_odd (d - r) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (d - r + 1), by rw [ht]; ring⟩
            · exact ⟨(d - r) * (t + 1), by rw [ht]; ring⟩
          have hmul :
              d * (3 * d - 1) + (d - r) * (d - r + 1) = r * (r - 1) + 2 * (d * (d + d - r)) := by
            cases r with
            | zero =>
              simp only [Nat.sub_zero, zero_mul, zero_add]
              zify [show 1 ≤ 3 * d by omega]; ring
            | succ r =>
              simp only [Nat.add_sub_cancel]
              zify [show 1 ≤ 3 * d by omega, hrd, show r + 1 ≤ d + d by omega]; ring
          omega
        · push Not at hrd
          rw [show (d : ℤ) - r = -((r - d : ℕ) : ℤ) by omega, triNat_neg_natCast]
          have h2rd : 2 ∣ (r - d) * (r - d - 1) := by
            rcases Nat.even_or_odd (r - d) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (r - d - 1), by rw [ht]; ring⟩
            · exact ⟨(r - d) * t, by rw [ht, Nat.add_sub_cancel]; ring⟩
          have hmul :
              d * (3 * d - 1) + (r - d) * (r - d - 1) = r * (r - 1) + 2 * (d * (d + d - r)) := by
            zify [show 1 ≤ 3 * d by omega, show 1 ≤ r - d by omega, show 1 ≤ r by omega,
              show d ≤ r by omega, show r ≤ d + d by omega]
            ring
          omega
      calc
        (X : ℤ[X]) ^ (d * (3 * d - 1) / 2) *
            ((-1 : ℤ[X]) ^ d * (QAnalogue.qBinom X (d + d) r *
              ((-1 : ℤ[X]) ^ ((d : ℤ) - r).natAbs * X ^ triNat ((d : ℤ) - r))))
          = ((-1 : ℤ[X]) ^ d * (-1 : ℤ[X]) ^ ((d : ℤ) - r).natAbs) *
              (X ^ (d * (3 * d - 1) / 2) * X ^ triNat ((d : ℤ) - r)) *
              QAnalogue.qBinom X (d + d) r := by ring
        _ = (-1 : ℤ[X]) ^ r * (X ^ (r * (r - 1) / 2) * (X ^ d) ^ (d + d - r)) *
              QAnalogue.qBinom X (d + d) r := by
            rw [hsgn, ← pow_add, hexp, pow_add, ← pow_mul]
        _ = (-1 : ℤ[X]) ^ r * X ^ (r * (r - 1) / 2) * QAnalogue.qBinom X (d + d) r *
              (X ^ d) ^ (d + d - r) * 1 ^ r := by simp; ring
    have hXne : (X : ℤ[X]) ^ (d * (3 * d - 1) / 2) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hsne : (-1 : ℤ[X]) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hXne)).resolve_left hsne
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [trMoment_odd _ (by omega), mul_zero]

/-- Rogers $q$-Hermite linear evaluation functional on `f : ℤ → ℤ[X]`. -/
private noncomputable def rogersEval (h : ℕ) (f : ℤ → ℤ[X]) : ℤ[X] :=
  ∑ r ∈ Finset.range (h + 1), QAnalogue.qBinom (X : ℤ[X]) h r * f ((h : ℤ) - 2 * r)

private lemma rogersEval_zero_shift (f : ℤ → ℤ[X]) :
    rogersEval 0 (fun m ↦ f (m + 1) + f (m - 1)) = rogersEval 1 f := by
  simp only [rogersEval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
  push_cast; ring

private lemma rogersEval_succ_shift (h : ℕ) (f : ℤ → ℤ[X]) :
    rogersEval (h + 1) (fun m ↦ f (m + 1) + f (m - 1)) =
      rogersEval (h + 2) f + (1 - (X : ℤ[X]) ^ (h + 1)) * rogersEval h f := by
  have hsplit :
      rogersEval (h + 1) (fun m ↦ f (m + 1) + f (m - 1)) =
        (∑ r ∈ Finset.range (h + 2),
          QAnalogue.qBinom (X : ℤ[X]) (h + 1) r * f (((h + 2 : ℕ) : ℤ) - 2 * r)) +
        (∑ r ∈ Finset.range (h + 2),
          QAnalogue.qBinom (X : ℤ[X]) (h + 1) r * f (((h + 2 : ℕ) : ℤ) - 2 * (r + 1))) := by
    simp only [rogersEval, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by congr 2; push_cast; ring
  rw [hsplit]
  have ha :
      ∑ r ∈ Finset.range (h + 2),
          QAnalogue.qBinom (X : ℤ[X]) (h + 1) r * f (((h + 2 : ℕ) : ℤ) - 2 * r) =
        ∑ r ∈ Finset.range (h + 3),
          QAnalogue.qBinom (X : ℤ[X]) (h + 1) r * f (((h + 2 : ℕ) : ℤ) - 2 * r) := by
    symm
    rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self (h + 1))]
    simp
  have hb :
      ∑ r ∈ Finset.range (h + 2),
          QAnalogue.qBinom (X : ℤ[X]) (h + 1) r * f (((h + 2 : ℕ) : ℤ) - 2 * (r + 1)) =
        ∑ r ∈ Finset.range (h + 3),
          (if r = 0 then (0 : ℤ[X]) else QAnalogue.qBinom (X : ℤ[X]) (h + 1) (r - 1)) *
            f (((h + 2 : ℕ) : ℤ) - 2 * r) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_succ r]
  have hc :
      (1 - (X : ℤ[X]) ^ (h + 1)) * rogersEval h f =
        ∑ r ∈ Finset.range (h + 3),
          (if r = 0 then (0 : ℤ[X])
           else (1 - X ^ (h + 1)) * QAnalogue.qBinom (X : ℤ[X]) h (r - 1)) *
            f (((h + 2 : ℕ) : ℤ) - 2 * r) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self h),
      mul_zero, zero_mul, add_zero, rogersEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [mul_assoc]
      congr 2
      have heq : ((h + 2 : ℕ) : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) = (h : ℤ) - 2 * r := by push_cast; ring
      rw [heq]
  rw [ha, hb, hc, rogersEval, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases r with
  | zero => simp [QAnalogue.qBinom_zero_right]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have habs :
        (1 - (X : ℤ[X]) ^ (r + 1)) * QAnalogue.qBinom (X : ℤ[X]) (h + 1) (r + 1) =
          (1 - (X : ℤ[X]) ^ (h + 1)) * QAnalogue.qBinom (X : ℤ[X]) h r := by
      rw [← one_sub_X_mul_qInt (r + 1), ← one_sub_X_mul_qInt (h + 1)]
      have hq := QAnalogue.qBinom_succ_mul_qInt (X : ℤ[X]) h r
      calc
        ((1 : ℤ[X]) - X) * QAnalogue.qInt X (r + 1) * QAnalogue.qBinom X (h + 1) (r + 1)
          = ((1 : ℤ[X]) - X) * (QAnalogue.qBinom X (h + 1) (r + 1) * QAnalogue.qInt X (r + 1)) := by
            ring
        _ = ((1 : ℤ[X]) - X) * (QAnalogue.qInt X (h + 1) * QAnalogue.qBinom X h r) := by rw [hq]
        _ = ((1 : ℤ[X]) - X) * QAnalogue.qInt X (h + 1) * QAnalogue.qBinom X h r := by ring
    have hstep :
        QAnalogue.qBinom (X : ℤ[X]) (h + 1) (r + 1) + QAnalogue.qBinom X (h + 1) r =
          QAnalogue.qBinom X (h + 2) (r + 1) + (1 - X ^ (h + 1)) * QAnalogue.qBinom X h r := by
      rw [QAnalogue.qBinom_succ_succ (X : ℤ[X]) (h + 1) r, ← habs]; ring
    rw [← add_mul, ← add_mul, hstep]

/-- Expansion of `L((z + z⁻¹)^k)` as the weighted sum of `L(H_h)` with coefficients
`scaledDyckWeight k h`, proved for every linear functional `f : ℤ → ℤ[X]`. -/
private lemma sum_choose_mul_eq_sum_scaledDyckWeight (k : ℕ) (f : ℤ → ℤ[X]) :
    ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ[X]) * f ((k : ℤ) - 2 * r) =
      ∑ h ∈ Finset.range (k + 1), scaledDyckWeight k h * rogersEval h f := by
  induction k generalizing f with
  | zero => simp [scaledDyckWeight, rogersEval, QAnalogue.qBinom_self]
  | succ k ih =>
    let g : ℤ → ℤ[X] := fun m ↦ f (m + 1) + f (m - 1)
    have hlhs :
        ∑ r ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * r) =
          ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ[X]) * g ((k : ℤ) - 2 * r) := by
      have hsplit :
          ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ[X]) * g ((k : ℤ) - 2 * r) =
            (∑ r ∈ Finset.range (k + 1),
              (Nat.choose k r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * r)) +
            (∑ r ∈ Finset.range (k + 1),
              (Nat.choose k r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * (r + 1))) := by
        simp only [g, mul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by congr 2; push_cast; ring
      rw [hsplit]
      have h1 :
          ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * r) =
            ∑ r ∈ Finset.range (k + 2),
              (Nat.choose k r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * r) := by
        symm; rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
      have h2 :
          ∑ r ∈ Finset.range (k + 1),
              (Nat.choose k r : ℤ[X]) * f (((k + 1 : ℕ) : ℤ) - 2 * (r + 1)) =
            ∑ r ∈ Finset.range (k + 2),
              (if r = 0 then (0 : ℤ[X]) else (Nat.choose k (r - 1) : ℤ[X])) *
                f (((k + 1 : ℕ) : ℤ) - 2 * r) := by
        symm; rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_succ r]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ',
          Nat.cast_add, add_mul]
        ring
    rw [hlhs, ih g, Finset.sum_range_succ', rogersEval_zero_shift]
    have htail :
        ∑ h ∈ Finset.range k, scaledDyckWeight k (h + 1) * rogersEval (h + 1) g =
          (∑ h ∈ Finset.range k, scaledDyckWeight k (h + 1) * rogersEval (h + 2) f) +
          (∑ h ∈ Finset.range k,
            scaledDyckWeight k (h + 1) * (1 - X ^ (h + 1)) * rogersEval h f) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ by rw [rogersEval_succ_shift h f]; ring
    rw [htail, Finset.sum_range_succ']
    simp only [scaledDyckWeight]
    have hrhs_split :
        ∑ h ∈ Finset.range (k + 1),
            (scaledDyckWeight k h + (1 - X ^ (h + 2)) * scaledDyckWeight k (h + 2)) *
              rogersEval (h + 1) f =
          (∑ h ∈ Finset.range (k + 1), scaledDyckWeight k h * rogersEval (h + 1) f) +
          (∑ h ∈ Finset.range (k + 1),
            (1 - X ^ (h + 2)) * scaledDyckWeight k (h + 2) * rogersEval (h + 1) f) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ add_mul _ _ _
    rw [hrhs_split]
    have hup :
        ∑ h ∈ Finset.range (k + 1), scaledDyckWeight k h * rogersEval (h + 1) f =
          (∑ h ∈ Finset.range k, scaledDyckWeight k (h + 1) * rogersEval (h + 2) f) +
            scaledDyckWeight k 0 * rogersEval 1 f := Finset.sum_range_succ' _ k
    have hdown :
        (∑ h ∈ Finset.range k, scaledDyckWeight k (h + 1) * (1 - X ^ (h + 1)) * rogersEval h f) =
          (1 - X) * scaledDyckWeight k 1 * rogersEval 0 f +
            ∑ h ∈ Finset.range (k + 1),
              (1 - X ^ (h + 2)) * scaledDyckWeight k (h + 2) * rogersEval (h + 1) f := by
      cases k with
      | zero => simp [scaledDyckWeight]
      | succ k =>
        rw [Finset.sum_range_succ']
        have hpad :
            ∑ h ∈ Finset.range (k + 2),
                (1 - X ^ (h + 2)) * scaledDyckWeight (k + 1) (h + 2) * rogersEval (h + 1) f =
              ∑ h ∈ Finset.range k,
                (1 - X ^ (h + 2)) * scaledDyckWeight (k + 1) (h + 2) * rogersEval (h + 1) f := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            scaledDyckWeight_eq_zero_of_lt (by omega),
            scaledDyckWeight_eq_zero_of_lt (by omega)]
          ring
        rw [hpad, add_comm]
        congr 1
        · rw [pow_one]; ring
        · refine Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hup, hdown]; ring

/-- The scaled Dyck weight `scaledDyckWeight (2 * m) 0` equals the Touchard–Riordan alternating
binomial sum. -/
private lemma scaledDyckWeight_two_mul_zero (m : ℕ) :
    scaledDyckWeight (2 * m) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ[X]) ^ i *
          (((Nat.choose (2 * m) (m - i) : ℤ) -
            (if i = m then 0 else (Nat.choose (2 * m) (m - i - 1) : ℤ))) : ℤ[X]) *
          X ^ (i * (i + 1) / 2) := by
  have h1 := sum_choose_mul_eq_sum_scaledDyckWeight (2 * m) trMoment
  have hcollapse :
      ∑ h ∈ Finset.range (2 * m + 1), scaledDyckWeight (2 * m) h * rogersEval h trMoment =
        scaledDyckWeight (2 * m) 0 := by
    rw [Finset.sum_range_succ']
    have hrest :
        ∑ h ∈ Finset.range (2 * m),
            scaledDyckWeight (2 * m) (h + 1) * rogersEval (h + 1) trMoment = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by
        rw [rogersEval, sum_qBinom_mul_trMoment_eq_zero (Nat.succ_pos h), mul_zero]
    rw [hrest, zero_add]
    have htr0 : trMoment (0 : ℤ) = 1 := by
      have := trMoment_two_mul 0
      simpa [triNat_zero] using this
    simp [rogersEval, QAnalogue.qBinom_self, htr0]
  rw [hcollapse] at h1
  rw [← h1]
  have hlhs :
      ∑ r ∈ Finset.range (2 * m + 1),
          (Nat.choose (2 * m) r : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * r) =
        (Nat.choose (2 * m) m : ℤ[X]) +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose (2 * m) (m - i) : ℤ[X]) * (-1 : ℤ[X]) ^ i *
              (X ^ (i * (i + 1) / 2) + X ^ (i * (i - 1) / 2)) := by
    have hsplit :
        ∑ r ∈ Finset.range (2 * m + 1),
            (Nat.choose (2 * m) r : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * r) =
          (∑ r ∈ Finset.range m,
              (Nat.choose (2 * m) r : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * r)) +
          (Nat.choose (2 * m) m : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * m) +
          (∑ j ∈ Finset.range m,
              (Nat.choose (2 * m) (m + 1 + j) : ℤ[X]) *
                trMoment (((2 * m : ℕ) : ℤ) - 2 * (m + 1 + j))) := by
      have h1' := Finset.sum_range_add
        (fun r ↦ (Nat.choose (2 * m) r : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * r))
        (m + 1) m
      rw [show m + 1 + m = 2 * m + 1 by omega] at h1'
      rw [h1', Finset.sum_range_succ]
      congr 1
    rw [hsplit]
    have hmid : trMoment (((2 * m : ℕ) : ℤ) - 2 * m) = 1 := by
      have : ((2 * m : ℕ) : ℤ) - 2 * (m : ℤ) = 2 * (0 : ℤ) := by push_cast; ring
      rw [this, trMoment_two_mul, triNat_zero]; simp
    rw [hmid, mul_one]
    have hleft :
        ∑ r ∈ Finset.range m,
            (Nat.choose (2 * m) r : ℤ[X]) * trMoment (((2 * m : ℕ) : ℤ) - 2 * r) =
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose (2 * m) (m - i) : ℤ[X]) * (-1 : ℤ[X]) ^ i * X ^ (i * (i + 1) / 2) := by
      refine Finset.sum_bij (fun r _ ↦ m - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        have hmr : m - (m - r) = r := by omega
        have heq : ((2 * m : ℕ) : ℤ) - 2 * (r : ℤ) = 2 * ((m - r : ℕ) : ℤ) := by omega
        rw [hmr, heq, trMoment_two_mul, Int.natAbs_natCast, triNat_natCast, mul_assoc]
    have hright :
        ∑ j ∈ Finset.range m,
            (Nat.choose (2 * m) (m + 1 + j) : ℤ[X]) *
              trMoment (((2 * m : ℕ) : ℤ) - 2 * (m + 1 + j)) =
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose (2 * m) (m - i) : ℤ[X]) * (-1 : ℤ[X]) ^ i * X ^ (i * (i - 1) / 2) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hch : Nat.choose (2 * m) (m + 1 + j) = Nat.choose (2 * m) (m - (j + 1)) := by
          rw [← Nat.choose_symm (by omega : m - (j + 1) ≤ 2 * m)]; congr 1; omega
        have h2 : ((2 * m : ℕ) : ℤ) - 2 * ((m : ℤ) + 1 + j) = 2 * (-((j + 1 : ℕ) : ℤ)) := by
          push_cast; ring
        rw [hch, h2, trMoment_two_mul, Int.natAbs_neg, Int.natAbs_natCast, triNat_neg_natCast,
          mul_assoc]
    rw [hleft, hright, add_right_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs]
  have hrhs :
      ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ[X]) ^ i *
            (((Nat.choose (2 * m) (m - i) : ℤ) -
              (if i = m then 0 else (Nat.choose (2 * m) (m - i - 1) : ℤ))) : ℤ[X]) *
            X ^ (i * (i + 1) / 2) =
        (∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ[X]) ^ i * (Nat.choose (2 * m) (m - i) : ℤ[X]) * X ^ (i * (i + 1) / 2)) -
        (∑ i ∈ Finset.range m,
            (-1 : ℤ[X]) ^ i * (Nat.choose (2 * m) (m - i - 1) : ℤ[X]) *
              X ^ (i * (i + 1) / 2)) := by
    have hdiff :
        ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ[X]) ^ i *
              (((Nat.choose (2 * m) (m - i) : ℤ) -
                (if i = m then 0 else (Nat.choose (2 * m) (m - i - 1) : ℤ))) : ℤ[X]) *
              X ^ (i * (i + 1) / 2) =
          (∑ i ∈ Finset.range (m + 1),
              (-1 : ℤ[X]) ^ i * (Nat.choose (2 * m) (m - i) : ℤ[X]) * X ^ (i * (i + 1) / 2)) -
          (∑ i ∈ Finset.range (m + 1),
              (-1 : ℤ[X]) ^ i *
                ((if i = m then (0 : ℤ) else (Nat.choose (2 * m) (m - i - 1) : ℤ)) : ℤ[X]) *
                X ^ (i * (i + 1) / 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [hdiff]; congr 1
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ne_of_lt (Finset.mem_range.mp hi)]
  rw [hrhs]
  have hr1 :
      ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ[X]) ^ i * (Nat.choose (2 * m) (m - i) : ℤ[X]) * X ^ (i * (i + 1) / 2) =
        (Nat.choose (2 * m) m : ℤ[X]) +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose (2 * m) (m - i) : ℤ[X]) * (-1 : ℤ[X]) ^ i * X ^ (i * (i + 1) / 2) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, zero_mul, Nat.zero_div, mul_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rw [mul_comm ((-1 : ℤ[X]) ^ _) _, Nat.add_comm 1 (i + 1)]
  have hr2 :
      -(∑ i ∈ Finset.range m,
          (-1 : ℤ[X]) ^ i * (Nat.choose (2 * m) (m - i - 1) : ℤ[X]) * X ^ (i * (i + 1) / 2)) =
        ∑ i ∈ Finset.Icc 1 m,
          (Nat.choose (2 * m) (m - i) : ℤ[X]) * (-1 : ℤ[X]) ^ i * X ^ (i * (i - 1) / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hsub : m - i - 1 = m - (i + 1) := by omega
      have htri : i * (i + 1) / 2 = (i + 1) * (i + 1 - 1) / 2 := by
        simp only [Nat.add_sub_cancel]; rw [mul_comm]
      rw [hsub, htri, pow_succ]; ring
  rw [sub_eq_add_neg, hr1, hr2, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end TouchardRiordanProof

/-- **Touchard–Riordan formula** in `ℤ[X]`: for every `m : ℕ`,
$$(1 - X)^m T_{2m}(X) = \sum_{i = 0}^m (-1)^i
  \left(\binom{2m}{m - i} - \binom{2m}{m - i - 1}\right) X^{\binom{i + 1}{2}},$$
with the standard convention $\binom{2m}{-1} = 0$ at $i = m$. -/
theorem one_sub_X_pow_mul_touchardRiordanPoly (m : ℕ) :
    (1 - (X : ℤ[X])) ^ m * touchardRiordanPoly m =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ[X]) ^ i *
          (((Nat.choose (2 * m) (m - i) : ℤ) -
            (if i = m then 0 else (Nat.choose (2 * m) (m - i - 1) : ℤ))) : ℤ[X]) *
          X ^ (i * (i + 1) / 2) := by
  rw [touchardRiordanPoly_eq_dyckQWeight, ← scaledDyckWeight_two_mul_zero]
  have h := scaledDyckWeight_eq_pow_mul_dyckQWeight (2 * m) 0 (by omega)
  simpa [Nat.sub_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h

/-- Evaluated **Touchard–Riordan formula** over any commutative ring `R` at any element `q : R`:
$$(1 - q)^m T_{2m}(q) = \sum_{i = 0}^m (-1)^i
  \left(\binom{2m}{m - i} - \binom{2m}{m - i - 1}\right) q^{\binom{i + 1}{2}}.$$ -/
theorem one_sub_pow_mul_eval_touchardRiordanPoly {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (1 - q) ^ m * (touchardRiordanPoly m).eval₂ (Int.castRingHom R) q =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : R) ^ i *
          ((Nat.choose (2 * m) (m - i) : R) -
            if i = m then 0 else (Nat.choose (2 * m) (m - i - 1) : R)) *
          q ^ (i * (i + 1) / 2) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (one_sub_X_pow_mul_touchardRiordanPoly m)
  simp only [map_mul, map_pow, map_sub, map_one, map_sum, map_neg, map_intCast,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs <;> simp

/-! ### Concrete witnesses and sharpness checks -/

section Witnesses

/-- Concrete evaluation $T_4(X) = 2 + X$ on the three perfect matchings of `Fin 4`
(two non-crossing matchings and one crossing matching). -/
theorem touchardRiordanPoly_two : touchardRiordanPoly 2 = 2 + X := by
  have h := one_sub_X_pow_mul_touchardRiordanPoly 2
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h41 : Nat.choose 4 1 = 4 := by decide
  have h40 : Nat.choose 4 0 = 1 := by decide
  have hrhs :
      (1 - (X : ℤ[X])) ^ 2 * touchardRiordanPoly 2 = (1 - X) ^ 2 * (2 + X) := by
    rw [h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show 2 * 2 = 4 from rfl, show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl,
      show 2 - 2 = 0 from rfl,
      show 0 * (0 + 1) / 2 = 0 from rfl, show 1 * (1 + 1) / 2 = 1 from rfl,
      show 2 * (2 + 1) / 2 = 3 from rfl, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
      ↓reduceIte, h42, h41, h40]
    push_cast
    ring
  have hne : (1 - (X : ℤ[X])) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun h0 ↦ ?_
    have hc := congrArg (Polynomial.eval 0) h0
    simp at hc
  exact mul_left_cancel₀ hne hrhs

/-- Sharpness witness distinguishing $T_{2m}(0) = C_m$ from $M_{2m}$: at $m = 2$,
$T_4(0) = 2 \ne 9 = M_4$. -/
theorem touchardRiordanPoly_eval_zero_ne_motzkin_two :
    (touchardRiordanPoly 2).eval 0 = 2 ∧ Nat.motzkin 4 = 9 ∧
      (touchardRiordanPoly 2).eval 0 ≠ (Nat.motzkin 4 : ℤ) := by
  have hc2 : catalan 2 = 2 := by simp [catalan_succ, Fin.sum_univ_two]
  refine ⟨by rw [touchardRiordanPoly_eval_zero, hc2]; rfl, Nat.motzkin_four, ?_⟩
  rw [touchardRiordanPoly_eval_zero, hc2, Nat.motzkin_four]
  decide

/-- Concrete Motzkin triangle row for $n = 4$: $M_{4, 0} = 1$, $M_{4, 1} = 6$, $M_{4, 2} = 2$,
summing to $M_4 = 9$. -/
theorem motzkinTriangle_four_row :
    Nat.motzkinTriangle 4 0 = 1 ∧ Nat.motzkinTriangle 4 1 = 6 ∧
      Nat.motzkinTriangle 4 2 = 2 ∧
      Nat.motzkinTriangle 4 0 + Nat.motzkinTriangle 4 1 + Nat.motzkinTriangle 4 2 =
        Nat.motzkin 4 := by
  have hc2 : catalan 2 = 2 := by simp [catalan_succ, Fin.sum_univ_two]
  have h42 : Nat.choose 4 2 = 6 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Nat.motzkinTriangle_def]
  · simp [Nat.motzkinTriangle_def, h42]
  · simp [Nat.motzkinTriangle_def, hc2]
  · rw [Nat.motzkin_four]; simp [Nat.motzkinTriangle_def, h42, hc2]

end Witnesses

end TauCeti
