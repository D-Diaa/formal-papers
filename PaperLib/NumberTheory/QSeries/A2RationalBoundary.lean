module

public import PaperLib.NumberTheory.QSeries.A2Determinant

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic $q$-Binomial Seed Identities for Warnaar's Rational $\mathrm{A}_2^{(1)}$ Tree

This module establishes the integer-indexed Gaussian $q$-binomial calculus, $q$-Pascal defect
expansions, reversal symmetry, adjacent-transposition cancellations, and closed-form $k = 0$ seed
identities (`d ∈ {-1, 0, 1}`, `ρ = ![2, 1, 0]`) for `QSeries.A2Rational.sDetSum` and
`QSeries.A2Rational.p1Sum`.

## Main declarations

* `QSeries.A2Rational.p2Term_two_eq_zpow_mul_p1Term`,
  `QSeries.A2Rational.p2Sum_two_eq_zpow_mul_p1Sum`,
  `QSeries.A2Rational.qPochhammer_mul_sDetSum_two_eq_p1Sum`: algebraic cofactor specialization at
  `r₁ = 2` (`c₁ = c₂ = 0`), expressing `p2Sum` and `(q)_{M+N} * sDetSum` directly via `p1Sum`.
* `QSeries.A2Rational.sDetSum_seed_zero`, `QSeries.A2Rational.p1Sum_seed_zero`,
  `QSeries.A2Rational.sDetSum_seed_one`, `QSeries.A2Rational.p1Sum_seed_one`,
  `QSeries.A2Rational.sDetSum_seed_neg_one`, `QSeries.A2Rational.p1Sum_seed_neg_one`: closed-form
  $k = 0$ seed evaluations for `d = 0, 1, -1` and all `M, N : ℕ`.
-/

@[expose] public section

namespace QSeries.A2Rational

open QSeries.A2Bailey

section CornerCofactor

variable {K : Type*} [Field K]

/-- Termwise identity `p2Term q 2 M N (lVec l₀ l₁) = q ^ N * p1Term q 2 M N (lVec l₀ l₁)`. -/
theorem p2Term_two_eq_zpow_mul_p1Term {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) (l₀ l₁ : ℤ) :
    p2Term q 2 M N (lVec l₀ l₁) = q ^ (N : ℤ) * p1Term q 2 M N (lVec l₀ l₁) := by
  set l := lVec l₀ l₁
  rw [p2Term_def, p1Term_def, ← mul_assoc, mul_comm (q ^ (N : ℤ)), mul_assoc]; congr 1
  set E : K :=
    ∏ k : Fin 3, invQPoch q ((M : ℤ) + xVec l k + 3) * invQPoch q ((N : ℤ) - xVec l k - 1)
  have hpDen : ∀ i : Fin 3, pDen q M N l i = (1 - q ^ ((M : ℤ) + xVec l i + 3)) *
      (1 - q ^ ((N : ℤ) - xVec l (otherPair i).1 - 1)) *
      (1 - q ^ ((N : ℤ) - xVec l (otherPair i).2 - 1)) * E := fun i ↦ by
    have hm : invQPoch q ((M : ℤ) + xVec l i + 2) =
        (1 - q ^ ((M : ℤ) + xVec l i + 3)) * invQPoch q ((M : ℤ) + xVec l i + 3) := by
      rw [show (M : ℤ) + xVec l i + 2 = ((M : ℤ) + xVec l i + 3) - 1 by ring, invQPoch_sub_one hq]
    have hn1 : invQPoch q ((N : ℤ) - xVec l (otherPair i).1 - 2) =
        (1 - q ^ ((N : ℤ) - xVec l (otherPair i).1 - 1)) *
          invQPoch q ((N : ℤ) - xVec l (otherPair i).1 - 1) := by
      rw [show (N : ℤ) - xVec l (otherPair i).1 - 2 = ((N : ℤ) - xVec l (otherPair i).1 - 1) - 1
            by ring, invQPoch_sub_one hq]
    have hn2 : invQPoch q ((N : ℤ) - xVec l (otherPair i).2 - 2) =
        (1 - q ^ ((N : ℤ) - xVec l (otherPair i).2 - 1)) *
          invQPoch q ((N : ℤ) - xVec l (otherPair i).2 - 1) := by
      rw [show (N : ℤ) - xVec l (otherPair i).2 - 2 = ((N : ℤ) - xVec l (otherPair i).2 - 1) - 1
            by ring, invQPoch_sub_one hq]
    rw [pDen_def, hm, hn1, hn2]; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> [
      rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]; rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl];
      rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]; omega] <;>
      (simp only [E, Fin.prod_univ_three, otherPair_zero, otherPair_one, otherPair_two]; ring)
  let A : K := q ^ ((M : ℤ) + 3); let B : K := q ^ ((N : ℤ) - 1)
  have hM_term : ∀ k : Fin 3, q ^ (-(2 * xVec l k)) * (1 - q ^ ((M : ℤ) + xVec l k + 3)) =
      (q ^ (-xVec l k)) ^ 2 - A * q ^ (-xVec l k) := fun k ↦ by
    have hp : q ^ (-(2 * xVec l k)) * q ^ ((M : ℤ) + xVec l k + 3) = A * q ^ (-xVec l k) := by
      simp only [A]; rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have hsq : q ^ (-(2 * xVec l k)) = (q ^ (-xVec l k)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, show (-xVec l k) * (2 : ℕ) = -(2 * xVec l k) by ring]
    rw [mul_sub, mul_one, hp, hsq]
  have hM_term2 : ∀ k : Fin 3, q ^ (-(2 * xVec l k)) * q ^ (xVec l k + 1) *
      (1 - q ^ ((M : ℤ) + xVec l k + 3)) = q * (q ^ (-xVec l k) - A) := fun k ↦ by
    have hp1 : q ^ (-(2 * xVec l k)) * q ^ (xVec l k + 1) = q ^ (1 : ℤ) * q ^ (-xVec l k) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have hp2 : q ^ (-xVec l k) * q ^ ((M : ℤ) + xVec l k + 3) = A := by
      simp only [A]; rw [← zpow_add₀ hq0]; congr 1; ring
    rw [zpow_one] at hp1
    rw [show q ^ (-(2 * xVec l k)) * q ^ (xVec l k + 1) * (1 - q ^ ((M : ℤ) + xVec l k + 3)) =
      q * (q ^ (-xVec l k) - q ^ (-xVec l k) * q ^ ((M : ℤ) + xVec l k + 3)) by rw [hp1]; ring, hp2]
  have hN_term : ∀ k : Fin 3, 1 - q ^ ((N : ℤ) - xVec l k - 1) = 1 - B * q ^ (-xVec l k) :=
    fun k ↦ by simp only [B]; rw [← zpow_add₀ hq0]; congr 2; ring
  have hqN : q ^ (N : ℤ) = q * B := by
    have hp : q ^ (1 : ℤ) * q ^ ((N : ℤ) - 1) = q ^ (N : ℤ) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [zpow_one] at hp; exact hp.symm
  rw [Finset.mul_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hpDen, pCoeff_def, otherPair_zero, otherPair_one, otherPair_two,
    cofSign_zero, cofSign_one, cofSign_two, hN_term, hqN]
  have h10 := hM_term 0; have h11 := hM_term 1; have h12 := hM_term 2
  have h20 := hM_term2 0; have h21 := hM_term2 1; have h22 := hM_term2 2
  set u₀ : K := q ^ (-xVec l 0); set u₁ : K := q ^ (-xVec l 1); set u₂ : K := q ^ (-xVec l 2)
  linear_combination
    (q ^ (2 * xVec l 0 + xVec l 1) * E * (u₁ - u₂) * (1 - B * u₁) * (1 - B * u₂)) * h20 -
    (q ^ (2 * xVec l 0 + xVec l 1) * E * (u₀ - u₂) * (1 - B * u₀) * (1 - B * u₂)) * h21 +
    (q ^ (2 * xVec l 0 + xVec l 1) * E * (u₀ - u₁) * (1 - B * u₀) * (1 - B * u₁)) * h22 -
    (q * B * q ^ (2 * xVec l 0 + xVec l 1) * E * (u₁ - u₂) * (1 - B * u₁) * (1 - B * u₂)) * h10 +
    (q * B * q ^ (2 * xVec l 0 + xVec l 1) * E * (u₀ - u₂) * (1 - B * u₀) * (1 - B * u₂)) * h11 -
    (q * B * q ^ (2 * xVec l 0 + xVec l 1) * E * (u₀ - u₁) * (1 - B * u₀) * (1 - B * u₁)) * h12

/-- Summed cofactor identity `p2Sum q d 2 M N = q ^ N * p1Sum q d 2 M N` at `r₁ = 2` (`c₁ = 0`). -/
theorem p2Sum_two_eq_zpow_mul_p1Sum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d : ℤ) (M N : ℕ) : p2Sum q d 2 M N = q ^ (N : ℤ) * p1Sum q d 2 M N := by
  rw [p2Sum_def, p1Sum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [p2Term_two_eq_zpow_mul_p1Term hq0 hq M N l₀ l₁]; ring

/-- At `r₁ = 2` (`c₁ = c₂ = 0`), `(q)_{M+N} * sDetSum q d ![2, 1, 0] M N =
(1 - q ^ (M + N + 1)) * p1Sum q d 2 M N`. -/
theorem qPochhammer_mul_sDetSum_two_eq_p1Sum {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (d : ℤ) (M N : ℕ) :
    TauCeti.qPochhammer q q (M + N) * sDetSum q d ![2, 1, 0] M N =
      (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) * p1Sum q d 2 M N := by
  rw [← p1Sum_sub_p2Sum_eq_sDetSum hq0 hq d 2 M N, p2Sum_two_eq_zpow_mul_p1Sum hq0 hq d M N]
  have hpow : q ^ ((M + 1 : ℕ) : ℤ) * q ^ (N : ℤ) = q ^ ((M + N + 1 : ℕ) : ℤ) := by
    rw [← zpow_add₀ hq0]; congr 1; omega
  linear_combination -p1Sum q d 2 M N * hpow

end CornerCofactor

section SeedIdentities

variable {K : Type*} [Field K]

private def zQBinom (q : K) (L : ℕ) (k : ℤ) : K :=
  if 0 ≤ k then QAnalogue.qBinom q L k.toNat else 0

private lemma zQBinom_of_neg (q : K) (L : ℕ) {k : ℤ} (hk : k < 0) : zQBinom q L k = 0 := by
  rw [zQBinom, ite_eq_right (not_le.mpr hk)]

private lemma zQBinom_of_gt (q : K) (L : ℕ) {k : ℤ} (hk : (L : ℤ) < k) : zQBinom q L k = 0 := by
  by_cases h0 : 0 ≤ k
  · rw [zQBinom, ite_eq_left h0]; exact QAnalogue.qBinom_eq_zero_of_lt q (by omega)
  · exact zQBinom_of_neg q L (not_le.mp h0)

@[simp]
private lemma zQBinom_natCast (q : K) (L k : ℕ) : zQBinom q L (k : ℤ) = QAnalogue.qBinom q L k := by
  simp [zQBinom]

@[simp]
private lemma zQBinom_zero_left (q : K) (k : ℤ) : zQBinom q 0 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zQBinom_of_neg q 0 hk, ite_eq_right (by omega)]
  · simp [zQBinom]
  · rw [zQBinom_of_gt q 0 (by omega), ite_eq_right (by omega)]

private lemma zQBinom_succ (q : K) (L : ℕ) (k : ℤ) :
    zQBinom q (L + 1) k = q ^ k * zQBinom q L k + zQBinom q L (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zQBinom_of_neg q (L + 1) hk, zQBinom_of_neg q L hk, zQBinom_of_neg q L (by omega),
      mul_zero, add_zero]
  · simp [zQBinom]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [zQBinom_natCast, zQBinom_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      zQBinom_natCast, zpow_natCast, QAnalogue.qBinom_succ_succ]

private lemma zQBinom_succ' (q : K) (L : ℕ) (k : ℤ) :
    zQBinom q (L + 1) k = zQBinom q L k + q ^ ((L : ℤ) + 1 - k) * zQBinom q L (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zQBinom_of_neg q (L + 1) hk, zQBinom_of_neg q L hk, zQBinom_of_neg q L (by omega),
      mul_zero, add_zero]
  · simp [zQBinom]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [zQBinom_natCast, zQBinom_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      zQBinom_natCast]
    rcases le_or_gt n L with hn | hn
    · rw [QAnalogue.qBinom_succ_succ',
        show (L : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = ((L - n : ℕ) : ℤ) by omega, zpow_natCast]
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), QAnalogue.qBinom_eq_zero_of_lt q (by omega),
        QAnalogue.qBinom_eq_zero_of_lt q hn, mul_zero, add_zero]

private lemma zQBinom_sub_self (q : K) (L : ℕ) (k : ℤ) :
    zQBinom q L ((L : ℤ) - k) = zQBinom q L k := by
  by_cases hk0 : k < 0; · rw [zQBinom_of_gt q L (by omega), zQBinom_of_neg q L hk0]
  by_cases hkL : (L : ℤ) < k; · rw [zQBinom_of_neg q L (by omega), zQBinom_of_gt q L hkL]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
  rw [show (L : ℤ) - (n : ℤ) = ((L - n : ℕ) : ℤ) by omega, zQBinom_natCast, zQBinom_natCast,
    QAnalogue.qBinom_sub_self q (by omega)]

private lemma zQBinom_inv {q : K} (hq0 : q ≠ 0) (L : ℕ) (k : ℤ) :
    zQBinom q⁻¹ L k = q ^ (-k * ((L : ℤ) - k)) * zQBinom q L k := by
  induction L generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [hk]
  | succ L ih =>
    rw [zQBinom_succ' q⁻¹ L k, ih k, ih (k - 1), inv_zpow, ← zpow_neg, zQBinom_succ q L k]
    have hp1 : q ^ (-k * ((L : ℤ) - k)) = q ^ (-k * (((L + 1 : ℕ) : ℤ) - k)) * q ^ k := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hp2 : q ^ (-((L : ℤ) + 1 - k)) * q ^ (-(k - 1) * ((L : ℤ) - (k - 1))) =
        q ^ (-k * (((L + 1 : ℕ) : ℤ) - k)) := by rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [hp1]; linear_combination zQBinom q L (k - 1) * hp2

private lemma zQBinom_eq_qPochhammer_mul_invQPoch {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (L : ℕ) (k : ℤ) :
    zQBinom q L k = TauCeti.qPochhammer q q L * invQPoch q k * invQPoch q ((L : ℤ) - k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    rw [zQBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq L n]
  · push Not at hk; rw [zQBinom_of_neg q L hk, invQPoch_of_neg q hk, mul_zero, zero_mul]

private def aEntry (l₀ l₁ : ℤ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : ℤ :=
  3 * lVec l₀ l₁ k + ((σ k).val : ℤ) - (k.val : ℤ)

private lemma aEntry_sum (l₀ l₁ : ℤ) (σ : Equiv.Perm (Fin 3)) :
    aEntry l₀ l₁ σ 0 + aEntry l₀ l₁ σ 1 + aEntry l₀ l₁ σ 2 = 0 := by
  have hσ := Fintype.sum_equiv σ (fun k : Fin 3 ↦ ((σ k).val : ℤ))
    (fun k : Fin 3 ↦ (k.val : ℤ)) (fun _ ↦ rfl)
  simp only [Fin.sum_univ_three] at hσ
  simp only [aEntry, lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hσ ⊢; linarith

private def cubExp (d l₀ l₁ : ℤ) (σ : Equiv.Perm (Fin 3)) : ℤ :=
  prefExp d ![2, 1, 0] (lVec l₀ l₁) +
    ∑ k : Fin 3, ((![2, 1, 0] : Fin 3 → ℤ) k - (![2, 1, 0] : Fin 3 → ℤ) (σ k)) *
      xVec (lVec l₀ l₁) k

private lemma two_mul_ediv_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

private lemma six_mul_cubExp (d l₀ l₁ : ℤ) (σ : Equiv.Perm (Fin 3)) :
    6 * cubExp d l₀ l₁ σ =
      (3 + d) * (aEntry l₀ l₁ σ 0 ^ 2 + aEntry l₀ l₁ σ 1 ^ 2 + aEntry l₀ l₁ σ 2 ^ 2) -
        2 * d * (((σ 0).val : ℤ) * aEntry l₀ l₁ σ 0 + ((σ 1).val : ℤ) * aEntry l₀ l₁ σ 1 +
          ((σ 2).val : ℤ) * aEntry l₀ l₁ σ 2) := by
  have ht₀ := two_mul_ediv_two l₀; have ht₁ := two_mul_ediv_two l₁
  have ht₂ := two_mul_ediv_two (-(l₀ + l₁))
  have hσ1 := Fintype.sum_equiv σ (fun k : Fin 3 ↦ ((σ k).val : ℤ))
    (fun k : Fin 3 ↦ (k.val : ℤ)) (fun _ ↦ rfl)
  have hσ2 := Fintype.sum_equiv σ (fun k : Fin 3 ↦ ((σ k).val : ℤ) ^ 2)
    (fun k : Fin 3 ↦ (k.val : ℤ) ^ 2) (fun _ ↦ rfl)
  simp only [Fin.sum_univ_three] at hσ1 hσ2
  have hw : ∀ k : Fin 3, (![2, 1, 0] : Fin 3 → ℤ) k = 2 - (k.val : ℤ) := fun k ↦ by
    fin_cases k <;> rfl
  simp only [cubExp, prefExp_def, Fin.sum_univ_three, hw, xVec_def, aEntry, lVec_zero, lVec_one,
    lVec_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hσ1 hσ2 ⊢
  linear_combination
    9 * (d + 3) * ht₀ + 9 * (d + 3) * ht₁ + 9 * (d + 3) * ht₂ - 6 * hσ1 - (3 - d) * hσ2

private lemma sum_fin3_two_ite {R : Type*} [AddCommGroup R] {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂)
    (A B : R) : (∑ k : Fin 3, if k = j₁ then A else if k = j₂ then B else 0) = A + B := by
  rw [Fin.sum_univ_three]
  rcases j₁ with ⟨_ | _ | _ | _, h1⟩ <;> rcases j₂ with ⟨_ | _ | _ | _, h2⟩
  · exact (hne rfl).elim
  · rw [show (⟨0, h1⟩ : Fin 3) = 0 from rfl, show (⟨1, h2⟩ : Fin 3) = 1 from rfl]; simp
  · rw [show (⟨0, h1⟩ : Fin 3) = 0 from rfl, show (⟨2, h2⟩ : Fin 3) = 2 from rfl]; simp
  · omega
  · rw [show (⟨1, h1⟩ : Fin 3) = 1 from rfl, show (⟨0, h2⟩ : Fin 3) = 0 from rfl]; simp [add_comm]
  · exact (hne rfl).elim
  · rw [show (⟨1, h1⟩ : Fin 3) = 1 from rfl, show (⟨2, h2⟩ : Fin 3) = 2 from rfl]; simp
  · omega
  · rw [show (⟨2, h1⟩ : Fin 3) = 2 from rfl, show (⟨0, h2⟩ : Fin 3) = 0 from rfl]; simp [add_comm]
  · rw [show (⟨2, h1⟩ : Fin 3) = 2 from rfl, show (⟨1, h2⟩ : Fin 3) = 1 from rfl]; simp [add_comm]
  · exact (hne rfl).elim
  all_goals omega

private def cubSum (q : K) (d : ℤ) (L : ℕ) (M : ℤ) : K :=
  ∑ l₀ ∈ Finset.Icc (-(L : ℤ) - 4) ((L : ℤ) + 4),
    ∑ l₁ ∈ Finset.Icc (-(L : ℤ) - 4) ((L : ℤ) + 4), ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : K) * q ^ cubExp d l₀ l₁ σ *
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k)

private lemma prod_zQBinom_eq_zero_of_outside (q : K) (L : ℕ) {M : ℤ} (hML : M ≤ (L : ℤ) + 2)
    {l₀ l₁ : ℤ} (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℤ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1)
    (hout : ¬ ((-((L : ℤ) + 4) ≤ l₀ ∧ l₀ ≤ (L : ℤ) + 4) ∧
               (-((L : ℤ) + 4) ≤ l₁ ∧ l₁ ≤ (L : ℤ) + 4))) :
    (∏ k : Fin 3, zQBinom q L (M - b k + aEntry l₀ l₁ σ k)) = 0 := by
  by_contra hne; rw [Fin.prod_univ_three] at hne
  have hbnd : ∀ k : Fin 3, zQBinom q L (M - b k + aEntry l₀ l₁ σ k) ≠ 0 →
      0 ≤ M - b k + aEntry l₀ l₁ σ k ∧ M - b k + aEntry l₀ l₁ σ k ≤ (L : ℤ) := fun k hk ↦
    ⟨by by_contra hlt; push Not at hlt; exact hk (zQBinom_of_neg q L hlt),
     by by_contra hgt; push Not at hgt; exact hk (zQBinom_of_gt q L hgt)⟩
  have hc0 := hbnd 0 fun h ↦ hne (by rw [h]; ring)
  have hc1 := hbnd 1 fun h ↦ hne (by rw [h]; ring)
  have hc2 := hbnd 2 fun h ↦ hne (by rw [h]; ring)
  have := hb 0; have := hb 1; have := hb 2
  have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
  simp only [aEntry, lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hc0 hc1 hc2
  exact hout ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma cubSum_eq_sum_Icc (q : K) (d : ℤ) (L : ℕ) {M B : ℤ}
    (hML : M ≤ (L : ℤ) + 2) (hB : (L : ℤ) + 4 ≤ B) :
    cubSum q d L M = ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : K) * q ^ cubExp d l₀ l₁ σ *
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k) := by
  rw [cubSum, show -(L : ℤ) - 4 = -((L : ℤ) + 4) by ring]
  refine sum_Icc_sq_eq_of_support hB fun l₀ l₁ hout ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  have hz := prod_zQBinom_eq_zero_of_outside q L hML σ
    (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hout
  simp only [sub_zero] at hz; rw [hz, mul_zero]

private lemma cubSum_eq_zero_of_outside (q : K) (d : ℤ) (L : ℕ) {M : ℤ}
    (hM : M < 0 ∨ (L : ℤ) < M) : cubSum q d L M = 0 := by
  rw [cubSum]; refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun l₁ _ ↦
    Finset.sum_eq_zero fun σ _ ↦ ?_
  have hs := aEntry_sum l₀ l₁ σ
  rcases hM with hM0 | hML
  · have ⟨k, hk⟩ : ∃ k : Fin 3, M + aEntry l₀ l₁ σ k < 0 := by
      by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (zQBinom_of_neg q L hk), mul_zero]
  · have ⟨k, hk⟩ : ∃ k : Fin 3, (L : ℤ) < M + aEntry l₀ l₁ σ k := by
      by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (zQBinom_of_gt q L hk), mul_zero]

private lemma qPochhammer_pow_three_mul_sDetSum {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (d : ℤ) (M N : ℕ) :
    TauCeti.qPochhammer q q (M + N) ^ 3 * sDetSum q d ![2, 1, 0] M N =
      cubSum q d (M + N) (M : ℤ) := by
  let B : ℤ := ((M + N : ℕ) : ℤ) + 4
  rw [sDetSum_eq_sum_Icc q d ![2, 1, 0] M N (B := B) (by omega), cubSum,
    show -((M + N : ℕ) : ℤ) - 4 = -B by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [show detTerm q ![2, 1, 0] M N (lVec l₀ l₁) =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ k : Fin 3, detMat q ![2, 1, 0] M N (lVec l₀ l₁) k (σ k) by
      rw [detTerm_def, ← Matrix.det_transpose, Matrix.det_apply']; rfl,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfactor : ∀ k : Fin 3, zQBinom q (M + N) ((M : ℤ) + aEntry l₀ l₁ σ k) =
      TauCeti.qPochhammer q q (M + N) *
        (invQPoch q ((M : ℤ) + aEntry l₀ l₁ σ k) * invQPoch q ((N : ℤ) - aEntry l₀ l₁ σ k)) :=
    fun k ↦ by rw [zQBinom_eq_qPochhammer_mul_invQPoch hq,
      show ((M + N : ℕ) : ℤ) - ((M : ℤ) + aEntry l₀ l₁ σ k) = (N : ℤ) - aEntry l₀ l₁ σ k by omega,
      mul_assoc]
  rw [show (∏ k : Fin 3, zQBinom q (M + N) ((M : ℤ) + aEntry l₀ l₁ σ k)) =
      TauCeti.qPochhammer q q (M + N) ^ 3 * ∏ k : Fin 3,
        invQPoch q ((M : ℤ) + aEntry l₀ l₁ σ k) * invQPoch q ((N : ℤ) - aEntry l₀ l₁ σ k) by
      simp only [Fin.prod_univ_three, hfactor]; ring]
  simp only [detMat_apply, Finset.prod_mul_distrib]
  have hpow : q ^ prefExp d ![2, 1, 0] (lVec l₀ l₁) *
      (∏ k : Fin 3, q ^ (((![2, 1, 0] : Fin 3 → ℤ) k - (![2, 1, 0] : Fin 3 → ℤ) (σ k)) *
        (3 * lVec l₀ l₁ k - ((k.val : ℤ) + 1)))) = q ^ cubExp d l₀ l₁ σ := by
    simp only [Fin.prod_univ_three, ← zpow_add₀ hq0, cubExp, Fin.sum_univ_three, xVec_def]
  rw [show (∏ k : Fin 3, invQPoch q ((M : ℤ) + 3 * lVec l₀ l₁ k + ((σ k).val : ℤ) - (k.val : ℤ))) =
      ∏ k : Fin 3, invQPoch q ((M : ℤ) + aEntry l₀ l₁ σ k) from
      Finset.prod_congr rfl fun k _ ↦ by simp only [aEntry]; congr 1; ring,
    show (∏ k : Fin 3, invQPoch q ((N : ℤ) - 3 * lVec l₀ l₁ k + (k.val : ℤ) - ((σ k).val : ℤ))) =
      ∏ k : Fin 3, invQPoch q ((N : ℤ) - aEntry l₀ l₁ σ k) from
      Finset.prod_congr rfl fun k _ ↦ by simp only [aEntry]; congr 1; ring]
  linear_combination (TauCeti.qPochhammer q q (M + N) ^ 3 * ((Equiv.Perm.sign σ : ℤ) : K) *
    (∏ k : Fin 3, invQPoch q ((M : ℤ) + aEntry l₀ l₁ σ k)) *
    (∏ k : Fin 3, invQPoch q ((N : ℤ) - aEntry l₀ l₁ σ k))) * hpow

private lemma cubSum_zero (q : K) (d M : ℤ) : cubSum q d 0 M = zQBinom q 0 M := by
  by_cases hM : M = 0
  · subst hM; simp only [zQBinom_zero_left, ↓reduceIte]; rw [cubSum]
    have hsingle : ∀ l₀ ∈ Finset.Icc (-(0 : ℕ) - (4 : ℤ)) ((0 : ℕ) + 4),
        ∑ l₁ ∈ Finset.Icc (-(0 : ℕ) - (4 : ℤ)) ((0 : ℕ) + 4), ∑ σ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : K) * q ^ cubExp d l₀ l₁ σ *
            ∏ k : Fin 3, zQBinom q 0 (0 + aEntry l₀ l₁ σ k) = if l₀ = 0 then 1 else 0 :=
      fun l₀ _ ↦ by
      by_cases hl₀ : l₀ = 0
      · subst hl₀; simp only [↓reduceIte]; rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · have h := six_mul_cubExp d 0 0 1
            rw [show aEntry 0 0 1 0 = 0 from rfl, show aEntry 0 0 1 1 = 0 from rfl,
              show aEntry 0 0 1 2 = 0 from rfl] at h; ring_nf at h
            rw [show cubExp d 0 0 1 = 0 by omega, Equiv.Perm.sign_one, Fin.prod_univ_three]
            simp [aEntry]
          · intro σ _ hσ1
            have ⟨k, hk⟩ : ∃ k : Fin 3, aEntry 0 0 σ k ≠ 0 := by
              by_contra hall; push Not at hall; apply hσ1; ext k
              have hk0 := hall 0; have hk1 := hall 1; have hk2 := hall 2
              simp only [aEntry, lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one,
                Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hk0 hk1 hk2
              fin_cases k <;> [change (σ 0).val = 0; change (σ 1).val = 1;
                change (σ 2).val = 2] <;> omega
            rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
          · simp
        · intro l₁ _ hl₁0; refine Finset.sum_eq_zero fun σ _ ↦ ?_
          have hk : aEntry 0 l₁ σ 1 ≠ 0 := by
            have := (σ 1).isLt; simp only [aEntry, lVec_one, Fin.val_one, Nat.cast_one]; omega
          rw [Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [hk]), mul_zero]
        · intro h0mem; exfalso; rw [Finset.mem_Icc] at h0mem; omega
      · rw [ite_eq_right hl₀]
        refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
        have hk : aEntry l₀ l₁ σ 0 ≠ 0 := by
          have := (σ 0).isLt; simp only [aEntry, lVec_zero, Fin.val_zero, Nat.cast_zero]; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hk]), mul_zero]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
      ite_eq_left (by rw [Finset.mem_Icc]; omega)]
  · rw [zQBinom_zero_left, ite_eq_right hM]; exact cubSum_eq_zero_of_outside q d 0 (by omega)

private def uDefect (b : Bool) (q : K) (d : ℤ) (L : ℕ) (M : ℤ) : K :=
  ∑ l₀ ∈ Finset.Icc (-(L : ℤ) - 4) ((L : ℤ) + 4),
    ∑ l₁ ∈ Finset.Icc (-(L : ℤ) - 4) ((L : ℤ) + 4), ∑ σ : Equiv.Perm (Fin 3), ∑ j : Fin 3,
      ((Equiv.Perm.sign σ : ℤ) : K) *
        q ^ (cubExp d l₀ l₁ σ + (if b then 1 else -1) * aEntry l₀ l₁ σ j) *
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k -
          if k = j then (if b then 0 else 1) else (if b then 1 else 0))

private lemma uDefect_eq_sum_Icc (b : Bool) (q : K) (d : ℤ) (L : ℕ) {M B : ℤ}
    (hML : M ≤ (L : ℤ) + 2) (hB : (L : ℤ) + 4 ≤ B) :
    uDefect b q d L M = ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B,
      ∑ σ : Equiv.Perm (Fin 3), ∑ j : Fin 3,
        ((Equiv.Perm.sign σ : ℤ) : K) *
          q ^ (cubExp d l₀ l₁ σ + (if b then 1 else -1) * aEntry l₀ l₁ σ j) *
          ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k -
            if k = j then (if b then 0 else 1) else (if b then 1 else 0)) := by
  rw [uDefect, show -(L : ℤ) - 4 = -((L : ℤ) + 4) by ring]
  refine sum_Icc_sq_eq_of_support hB fun l₀ l₁ hout ↦ Finset.sum_eq_zero fun σ _ ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  have hz := prod_zQBinom_eq_zero_of_outside q L hML σ
    (fun k ↦ if k = j then (if b then 0 else 1) else (if b then 1 else 0))
    (fun k ↦ by cases b <;> split_ifs <;> omega) hout
  rw [show (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k -
        if k = j then (if b then 0 else 1) else (if b then 1 else 0))) =
      ∏ k : Fin 3, zQBinom q L (M - (if k = j then (if b then 0 else 1) else (if b then 1 else 0)) +
        aEntry l₀ l₁ σ k) from Finset.prod_congr rfl fun k _ ↦ by congr 1; ring, hz, mul_zero]

private lemma cubSum_succ {q : K} (hq0 : q ≠ 0) (d : ℤ) (L : ℕ) {M : ℤ} (hML : M ≤ (L : ℤ) + 1) :
    cubSum q d (L + 1) M = q ^ (3 * M) * cubSum q d L M + q ^ (2 * M) * uDefect false q d L M +
      q ^ M * uDefect true q d L M + cubSum q d L (M - 1) := by
  let B : ℤ := ((L + 1 : ℕ) : ℤ) + 4
  rw [cubSum_eq_sum_Icc q d (L + 1) (B := B) (by omega) le_rfl,
    cubSum_eq_sum_Icc q d L (M := M) (B := B) (by omega) (by omega),
    uDefect_eq_sum_Icc false q d L (M := M) (B := B) (by omega) (by omega),
    uDefect_eq_sum_Icc true q d L (M := M) (B := B) (by omega) (by omega),
    cubSum_eq_sum_Icc q d L (M := M - 1) (B := B) (by omega) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_one_mul, ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
    Finset.sum_congr rfl fun σ _ ↦ ?_
  have hp1 : ∀ j : Fin 3, q ^ (2 * M) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) =
      q ^ cubExp d l₀ l₁ σ * q ^ (2 * M - aEntry l₀ l₁ σ j) := fun j ↦ by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have hp2 : ∀ j : Fin 3, q ^ M * q ^ (cubExp d l₀ l₁ σ + aEntry l₀ l₁ σ j) =
      q ^ cubExp d l₀ l₁ σ * q ^ (M + aEntry l₀ l₁ σ j) := fun j ↦ by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have h10 := hp1 0; have h11 := hp1 1; have h12 := hp1 2
  have h20 := hp2 0; have h21 := hp2 1; have h22 := hp2 2
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, zQBinom_succ q L]
  set a0 := aEntry l₀ l₁ σ 0; set a1 := aEntry l₀ l₁ σ 1; set a2 := aEntry l₀ l₁ σ 2
  have hasum : a0 + a1 + a2 = 0 := aEntry_sum l₀ l₁ σ
  have hp0 : q ^ (3 * M) * q ^ cubExp d l₀ l₁ σ =
      q ^ cubExp d l₀ l₁ σ * (q ^ (M + a0) * q ^ (M + a1) * q ^ (M + a2)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; linarith
  rw [show q ^ (2 * M - a0) = q ^ (M + a1) * q ^ (M + a2) by
      rw [← zpow_add₀ hq0]; congr 1; linarith] at h10
  rw [show q ^ (2 * M - a1) = q ^ (M + a0) * q ^ (M + a2) by
      rw [← zpow_add₀ hq0]; congr 1; linarith] at h11
  rw [show q ^ (2 * M - a2) = q ^ (M + a0) * q ^ (M + a1) by
      rw [← zpow_add₀ hq0]; congr 1; linarith] at h12
  simp only [↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (0 : Fin 3) = 1 ↔ False by decide,
    show (2 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (1 : Fin 3) = 2 ↔ False by decide, sub_zero, show M - 1 + a0 = M + a0 - 1 by ring,
    show M - 1 + a1 = M + a1 - 1 by ring, show M - 1 + a2 = M + a2 - 1 by ring]
  set X0 := zQBinom q L (M + a0); set Y0 := zQBinom q L (M + a0 - 1)
  set X1 := zQBinom q L (M + a1); set Y1 := zQBinom q L (M + a1 - 1)
  set X2 := zQBinom q L (M + a2); set Y2 := zQBinom q L (M + a2 - 1)
  linear_combination
    -((Equiv.Perm.sign σ : ℤ) : K) * X0 * X1 * X2 * hp0 -
    ((Equiv.Perm.sign σ : ℤ) : K) * Y0 * X1 * X2 * h10 -
    ((Equiv.Perm.sign σ : ℤ) : K) * X0 * Y1 * X2 * h11 -
    ((Equiv.Perm.sign σ : ℤ) : K) * X0 * X1 * Y2 * h12 -
    ((Equiv.Perm.sign σ : ℤ) : K) * X0 * Y1 * Y2 * h20 -
    ((Equiv.Perm.sign σ : ℤ) : K) * Y0 * X1 * Y2 * h21 -
    ((Equiv.Perm.sign σ : ℤ) : K) * Y0 * Y1 * X2 * h22

private lemma uDefect_true_sub_eq_false (q : K) (d : ℤ) (L : ℕ) {M : ℤ}
    (hM0 : 0 ≤ M) (hML : M ≤ (L : ℤ) + 1) :
    uDefect true q d L ((L : ℤ) + 1 - M) = uDefect false q d L M := by
  let B0 : ℤ := (L : ℤ) + 4; let B1 : ℤ := 2 * B0; let B2 : ℤ := 4 * B0
  rw [uDefect_eq_sum_Icc false q d L (M := M) (B := B1) (by omega) (by dsimp [B1, B0]; omega),
    uDefect_eq_sum_Icc true q d L (M := (L : ℤ) + 1 - M) (B := B2)
      (by omega) (by dsimp [B2, B0]; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg]
  symm; refine sum_Icc_sq_reindex (B₀ := B0) (B₁ := B1) (B₂ := B2)
    (fun p ↦ (p.1 + p.2, -p.2)) (fun p ↦ (p.1 + p.2, -p.2))
    (fun p ↦ by ext <;> dsimp <;> ring) (fun p ↦ by ext <;> dsimp <;> ring)
    (fun p hp ↦ by dsimp [B0, B1] at hp ⊢; omega)
    (fun q0 hq0 ↦ by dsimp [B1, B2, B0] at hq0 ⊢; omega)
    (fun l₀ l₁ hout ↦ Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hz := prod_zQBinom_eq_zero_of_outside q L (M := (L : ℤ) + 1 - M) (by omega) σ
        (fun k ↦ if k = j then 0 else 1) (fun k ↦ by split_ifs <;> omega) hout
      rw [show (∏ k : Fin 3, zQBinom q L ((L : ℤ) + 1 - M + aEntry l₀ l₁ σ k -
            if k = j then 0 else 1)) =
          ∏ k : Fin 3, zQBinom q L (((L : ℤ) + 1 - M) - (if k = j then 0 else 1) +
            aEntry l₀ l₁ σ k) from Finset.prod_congr rfl fun k _ ↦ by congr 1; ring, hz, mul_zero])
    fun l₀ l₁ ↦ ?_
  dsimp only; let rev : Equiv.Perm (Fin 3) := Fin.revPerm
  have hrev_inv : rev * rev = 1 := by ext k; fin_cases k <;> rfl
  have hrev_app : ∀ k : Fin 3, rev (rev k) = k := fun k ↦ by fin_cases k <;> rfl
  have hrev_val : ∀ k : Fin 3, ((rev k).val : ℤ) = 2 - (k.val : ℤ) := fun k ↦ by fin_cases k <;> rfl
  refine Finset.sum_nbij' (fun σ ↦ rev * σ * rev) (fun τ ↦ rev * τ * rev)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ by ext k; simp [Equiv.Perm.mul_apply, hrev_app])
    (fun τ _ ↦ by ext k; simp [Equiv.Perm.mul_apply, hrev_app]) fun σ _ ↦ ?_
  refine Finset.sum_nbij' rev rev (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ hrev_app j) (fun j _ ↦ hrev_app j) fun j _ ↦ ?_
  have hsign : Equiv.Perm.sign (rev * σ * rev) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, mul_comm (Equiv.Perm.sign rev), mul_assoc, ← map_mul,
      hrev_inv, map_one, mul_one]
  have ha_rev : ∀ k : Fin 3,
      aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev k) = -aEntry l₀ l₁ σ k := fun k ↦ by
    have hl : lVec (l₀ + l₁) (-l₁) (rev k) = -lVec l₀ l₁ k := by
      fin_cases k <;> simp [rev, lVec_zero, lVec_one, lVec_two]
    simp only [aEntry, Equiv.Perm.mul_apply, hrev_app, hl, hrev_val]; ring
  have hcub_eq : cubExp d (l₀ + l₁) (-l₁) (rev * σ * rev) = cubExp d l₀ l₁ σ := by
    have h1 := six_mul_cubExp d (l₀ + l₁) (-l₁) (rev * σ * rev)
    have h2 := six_mul_cubExp d l₀ l₁ σ
    have ha0 := ha_rev 0; have ha1 := ha_rev 1; have ha2 := ha_rev 2
    have hsq : aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 0 ^ 2 +
        aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 1 ^ 2 +
        aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 2 ^ 2 =
        aEntry l₀ l₁ σ 0 ^ 2 + aEntry l₀ l₁ σ 1 ^ 2 + aEntry l₀ l₁ σ 2 ^ 2 := by
      change aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 2) ^ 2 +
        aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 1) ^ 2 +
        aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 0) ^ 2 = _
      rw [ha2, ha1, ha0]; ring
    have hlin : (((rev * σ * rev) 0).val : ℤ) * aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 0 +
        (((rev * σ * rev) 1).val : ℤ) * aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 1 +
        (((rev * σ * rev) 2).val : ℤ) * aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) 2 =
        ((σ 0).val : ℤ) * aEntry l₀ l₁ σ 0 + ((σ 1).val : ℤ) * aEntry l₀ l₁ σ 1 +
          ((σ 2).val : ℤ) * aEntry l₀ l₁ σ 2 := by
      have hv : ∀ k : Fin 3, (((rev * σ * rev) (rev k)).val : ℤ) = 2 - ((σ k).val : ℤ) :=
        fun k ↦ by simp [Equiv.Perm.mul_apply, hrev_app, hrev_val]
      have hsum := aEntry_sum l₀ l₁ σ
      change (((rev * σ * rev) (rev 2)).val : ℤ) *
            aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 2) +
          (((rev * σ * rev) (rev 1)).val : ℤ) *
            aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 1) +
          (((rev * σ * rev) (rev 0)).val : ℤ) *
            aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev 0) = _
      rw [hv 2, hv 1, hv 0, ha2, ha1, ha0]; linarith
    rw [hsq, hlin] at h1; have h6 := h1.trans h2.symm; omega
  rw [hsign, hcub_eq, ha_rev j, sub_eq_add_neg]; congr 1
  have hprod_rev :
      (∏ k : Fin 3, zQBinom q L ((L : ℤ) + 1 - M + aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) k -
        if k = rev j then 0 else 1)) =
      ∏ k : Fin 3, zQBinom q L ((L : ℤ) + 1 - M +
        aEntry (l₀ + l₁) (-l₁) (rev * σ * rev) (rev k) - if rev k = rev j then 0 else 1) :=
    (Fintype.prod_equiv rev _ _ fun _ ↦ rfl).symm
  rw [hprod_rev]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ha_rev k, ← zQBinom_sub_self q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0)]
  congr 1; by_cases hkj : k = j
  · subst hkj; simp; ring
  · simp [hkj, show rev k ≠ rev j from fun h ↦ hkj (rev.injective h)]; ring

private lemma u1Defect_adj_swap_neg (q : K) (d : ℤ) (L : ℕ) (M l₀ l₁ : ℤ)
    (c c1 : Fin 3) (hc1 : (c1.val : ℤ) = (c.val : ℤ) + 1)
    (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (hj : σ j = c1) :
    let τ := Equiv.swap c c1 * σ; let j' := σ.symm c
    ((Equiv.Perm.sign τ : ℤ) : K) * q ^ (cubExp d l₀ l₁ τ - aEntry l₀ l₁ τ j') *
      (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ τ k - if k = j' then 1 else 0)) =
    -(((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) *
      (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0))) := by
  intro τ j'
  have hcc1 : c ≠ c1 := fun heq ↦ by rw [heq] at hc1; omega
  have hsgn : Equiv.Perm.sign τ = -Equiv.Perm.sign σ := by simp [τ, Equiv.Perm.sign_swap hcc1]
  have hjj' : j ≠ j' := fun heq ↦ by have := congrArg σ heq; simp [j', hj, hcc1.symm] at this
  have h_ind : ∀ k : Fin 3, aEntry l₀ l₁ τ k - (if k = j' then 1 else 0) =
      aEntry l₀ l₁ σ k - (if k = j then 1 else 0) := fun k ↦ by
    simp only [aEntry, τ, j', Equiv.Perm.mul_apply]
    by_cases hkj : k = j
    · subst hkj; simp [hj, hc1]; omega
    · by_cases hkj' : k = σ.symm c
      · subst hkj'; simp [hkj, hc1]; omega
      · have hσkc : σ k ≠ c := fun h0 ↦ hkj' (by rw [← h0]; simp)
        have hσkc1 : σ k ≠ c1 := fun h1' ↦ hkj (σ.injective (h1'.trans hj.symm))
        simp [hkj, hkj', Equiv.swap_apply_of_ne_of_ne hσkc hσkc1]
  have hτj : aEntry l₀ l₁ τ j = aEntry l₀ l₁ σ j - 1 := by
    have h := h_ind j; simp [hjj'] at h; omega
  have hσj' : aEntry l₀ l₁ σ j' = aEntry l₀ l₁ τ j' - 1 := by
    have h := h_ind j'; simp [hjj'.symm] at h; omega
  have hexp : cubExp d l₀ l₁ τ - aEntry l₀ l₁ τ j' = cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j := by
    have hc_τ := six_mul_cubExp d l₀ l₁ τ; have hc_σ := six_mul_cubExp d l₀ l₁ σ
    have hsq_diff : (∑ k : Fin 3, aEntry l₀ l₁ τ k ^ 2) - (∑ k : Fin 3, aEntry l₀ l₁ σ k ^ 2) =
        2 * (aEntry l₀ l₁ τ j' - aEntry l₀ l₁ σ j) := by
      have hterm : ∀ k : Fin 3, aEntry l₀ l₁ τ k ^ 2 - aEntry l₀ l₁ σ k ^ 2 =
          if k = j' then 2 * aEntry l₀ l₁ τ j' - 1
          else if k = j then -(2 * aEntry l₀ l₁ σ j - 1) else 0 := fun k ↦ by
        by_cases hkj' : k = j'
        · subst hkj'; rw [ite_eq_left rfl, hσj']; ring
        · rw [ite_eq_right hkj']; by_cases hkj : k = j
          · subst hkj; rw [ite_eq_left rfl, hτj]; ring
          · rw [ite_eq_right hkj]; have hk := h_ind k
            simp only [hkj, hkj', ↓reduceIte, sub_zero] at hk; rw [hk, sub_self]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k,
        sum_fin3_two_ite hjj'.symm]; ring
    have hlin_diff : (∑ k : Fin 3, ((τ k).val : ℤ) * aEntry l₀ l₁ τ k) -
        (∑ k : Fin 3, ((σ k).val : ℤ) * aEntry l₀ l₁ σ k) =
        aEntry l₀ l₁ τ j' - aEntry l₀ l₁ σ j := by
      have hterm : ∀ k : Fin 3,
          ((τ k).val : ℤ) * aEntry l₀ l₁ τ k - ((σ k).val : ℤ) * aEntry l₀ l₁ σ k =
            if k = j' then aEntry l₀ l₁ τ j' + (c.val : ℤ)
            else if k = j then -(aEntry l₀ l₁ σ j + (c.val : ℤ)) else 0 := fun k ↦ by
        by_cases hkj' : k = j'
        · rw [ite_eq_left hkj', hkj', show τ j' = c1 by simp [τ, j'], show σ j' = c by simp [j'],
            hc1, hσj']; ring
        · rw [ite_eq_right hkj']; by_cases hkj : k = j
          · rw [ite_eq_left hkj, hkj, show τ j = c by simp [τ, hj], hj, hc1, hτj]; ring
          · rw [ite_eq_right hkj]
            have hσkc : σ k ≠ c := fun h0 ↦ hkj' (by simp [j', ← h0])
            have hσkc1 : σ k ≠ c1 := fun h1' ↦ hkj (σ.injective (h1'.trans hj.symm))
            have hk := h_ind k; simp only [hkj, hkj', ↓reduceIte, sub_zero] at hk
            rw [show τ k = σ k by
              simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσkc hσkc1], hk, sub_self]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k,
        sum_fin3_two_ite hjj'.symm]; ring
    simp only [Fin.sum_univ_three] at hsq_diff hlin_diff
    have h6 : 6 * (cubExp d l₀ l₁ τ - cubExp d l₀ l₁ σ) =
        6 * (aEntry l₀ l₁ τ j' - aEntry l₀ l₁ σ j) := by
      linear_combination hc_τ - hc_σ + (3 + d) * hsq_diff - 2 * d * hlin_diff
    omega
  rw [hsgn, hexp, show (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ τ k - if k = j' then 1 else 0)) =
      ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0) from
      Finset.prod_congr rfl fun k _ ↦ by have hk := h_ind k; congr 1; linarith]
  push_cast; ring

private lemma u1Defect_sig_one_two_eq_zero (q : K) (d : ℤ) (L : ℕ) (M l₀ l₁ : ℤ) :
    (∑ σ : Equiv.Perm (Fin 3), ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ σ j = 1 ∨ σ j = 2),
      ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) *
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0)) = 0 := by
  let S := Finset.univ.sigma fun σ : Equiv.Perm (Fin 3) ↦
    Finset.univ.filter (fun j : Fin 3 ↦ σ j = 1 ∨ σ j = 2)
  let f : (σ : Equiv.Perm (Fin 3)) × Fin 3 → K := fun p ↦
    ((Equiv.Perm.sign p.1 : ℤ) : K) * q ^ (cubExp d l₀ l₁ p.1 - aEntry l₀ l₁ p.1 p.2) *
      ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ p.1 k - if k = p.2 then 1 else 0)
  change (∑ σ : Equiv.Perm (Fin 3),
    ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ σ j = 1 ∨ σ j = 2), f ⟨σ, j⟩) = 0
  rw [← Finset.sum_sigma Finset.univ _ f]
  let Φ : (σ : Equiv.Perm (Fin 3)) × Fin 3 → (σ : Equiv.Perm (Fin 3)) × Fin 3 := fun p ↦
    if p.1 p.2 = 1 then ⟨Equiv.swap 0 1 * p.1, p.1.symm 0⟩
    else ⟨Equiv.swap 1 2 * p.1, p.1.symm 1⟩
  have hΦ_mem : ∀ p ∈ S, Φ p ∈ S := fun ⟨σ, j⟩ hp ↦ by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    rcases hp with h1 | h2 <;> [simp [Φ, h1]; simp [Φ, h2, show (2 : Fin 3) ≠ 1 by decide]]
  have hΦ_inv : ∀ p ∈ S, Φ (Φ p) = p := fun ⟨σ, j⟩ hp ↦ by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    rcases hp with h1 | h2
    · simp only [Φ, h1, ↓reduceIte, show (Equiv.swap (0 : Fin 3) 1 * σ) (σ.symm 0) = 1 by simp]
      ext k; · simp
      · rw [show (Equiv.swap (0 : Fin 3) 1 * σ).symm 0 = j by rw [Equiv.symm_apply_eq]; simp [h1]]
    · simp only [Φ, show σ j ≠ 1 by rw [h2]; decide, ↓reduceIte,
        show (Equiv.swap (1 : Fin 3) 2 * σ) (σ.symm 1) ≠ 1 by simp]
      ext k; · simp
      · rw [show (Equiv.swap (1 : Fin 3) 2 * σ).symm 1 = j by rw [Equiv.symm_apply_eq]; simp [h2]]
  have hΦ_neg : ∀ p ∈ S, f (Φ p) = -f p := fun ⟨σ, j⟩ hp ↦ by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    rcases hp with h1 | h2
    · simp only [f, Φ, h1, ↓reduceIte]; exact u1Defect_adj_swap_neg q d L M l₀ l₁ 0 1 rfl σ j h1
    · simp only [f, Φ, show σ j ≠ 1 by rw [h2]; decide, ↓reduceIte]
      exact u1Defect_adj_swap_neg q d L M l₀ l₁ 1 2 rfl σ j h2
  rw [(Finset.sum_filter_add_sum_filter_not S (fun p ↦ Equiv.Perm.sign p.1 = 1) f).symm]
  have hbij : ∑ p ∈ S.filter (fun p ↦ Equiv.Perm.sign p.1 = 1), f p =
      ∑ q0 ∈ S.filter (fun p ↦ ¬ Equiv.Perm.sign p.1 = 1), -f q0 := by
    refine Finset.sum_nbij' Φ Φ ?_ ?_ (fun p hp ↦ hΦ_inv p (Finset.mem_of_mem_filter p hp))
      (fun q0 hq0 ↦ hΦ_inv q0 (Finset.mem_of_mem_filter q0 hq0)) fun p hp ↦ ?_
    · intro ⟨σ, j⟩ hp; rw [Finset.mem_filter] at hp ⊢; refine ⟨hΦ_mem _ hp.1, ?_⟩
      rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hp.1).2).2 with h1 | h2
      · simp [Φ, h1, hp.2, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]
      · simp [Φ, show σ j ≠ 1 by rw [h2]; decide, hp.2,
          Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide)]
    · intro ⟨σ, j⟩ hq0; rw [Finset.mem_filter] at hq0 ⊢; refine ⟨hΦ_mem _ hq0.1, ?_⟩
      have hsgn_neg := (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hq0.2
      rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hq0.1).2).2 with h1 | h2
      · simp [Φ, h1, hsgn_neg, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]
      · simp [Φ, show σ j ≠ 1 by rw [h2]; decide, hsgn_neg,
          Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide)]
    · rw [hΦ_neg p (Finset.mem_of_mem_filter p hp), neg_neg]
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private lemma u1Defect_eq_sig_zero (q : K) (d : ℤ) (L : ℕ) {M B : ℤ}
    (hML : M ≤ (L : ℤ) + 2) (hB : (L : ℤ) + 4 ≤ B) :
    uDefect false q d L M =
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ (σ.symm 0)) *
          ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0) := by
  rw [uDefect_eq_sum_Icc false q d L hML hB]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  have hpart : ∀ σ : Equiv.Perm (Fin 3),
      (∑ j : Fin 3, ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) *
          ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0)) =
        (((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ (σ.symm 0)) *
            ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ σ j = 1 ∨ σ j = 2),
          ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) *
            ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0) := fun σ ↦ by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 3 ↦ σ j = 0)
      (fun j ↦ ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp d l₀ l₁ σ - aEntry l₀ l₁ σ j) *
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = j then 1 else 0))).symm
    have hf0 : Finset.univ.filter (fun j : Fin 3 ↦ σ j = 0) = {σ.symm 0} := by
      ext j; simp [Equiv.eq_symm_apply]
    have hf12 : Finset.univ.filter (fun j : Fin 3 ↦ ¬ σ j = 0) =
        Finset.univ.filter (fun j : Fin 3 ↦ σ j = 1 ∨ σ j = 2) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h : σ j with ⟨_ | _ | _ | _, hj⟩ <;> [simp; simp; simp; omega]
    rw [hsplit, hf0, Finset.sum_singleton, hf12]
  simp_rw [hpart, Finset.sum_add_distrib, u1Defect_sig_one_two_eq_zero, add_zero]

private lemma u1Defect_zero_eq_zero (q : K) (L : ℕ) {M : ℤ} (hML : M ≤ (L : ℤ) + 2) :
    uDefect false q 0 L M = 0 := by
  let B0 : ℤ := (L : ℤ) + 4; let B1 : ℤ := B0 + 2
  have hsupp : ∀ l₀ l₁ : ℤ, ¬ ((-B0 ≤ l₀ ∧ l₀ ≤ B0) ∧ (-B0 ≤ l₁ ∧ l₁ ≤ B0)) →
      ∀ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp 0 l₀ l₁ σ - aEntry l₀ l₁ σ (σ.symm 0)) *
          (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0)) = 0 :=
    fun l₀ l₁ hout σ ↦ by
      have hz := prod_zQBinom_eq_zero_of_outside q L hML σ
        (fun k ↦ if k = σ.symm 0 then 1 else 0) (fun k ↦ by split_ifs <;> omega) hout
      rw [show (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0)) =
          ∏ k : Fin 3, zQBinom q L (M - (if k = σ.symm 0 then 1 else 0) + aEntry l₀ l₁ σ k) from
          Finset.prod_congr rfl fun k _ ↦ by congr 1; ring, hz, mul_zero]
  rw [u1Defect_eq_sig_zero q 0 L hML (B := B1) (by dsimp [B1, B0]; omega)]
  let T : Equiv.Perm (Fin 3) → ℤ × ℤ → ℤ × ℤ := fun σ p ↦
    (p.1 - (if σ 0 = 0 then 1 else 0) + (if σ 0 = 2 then 1 else 0),
     p.2 - (if σ 1 = 0 then 1 else 0) + (if σ 1 = 2 then 1 else 0))
  let Box := (Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin 3)))
  let g : (ℤ × ℤ) × Equiv.Perm (Fin 3) → K := fun ⟨⟨l₀, l₁⟩, σ⟩ ↦
    ((Equiv.Perm.sign σ : ℤ) : K) * q ^ (cubExp 0 l₀ l₁ σ - aEntry l₀ l₁ σ (σ.symm 0)) *
      ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0)
  change (∑ l₀ ∈ Finset.Icc (-B1) B1, ∑ l₁ ∈ Finset.Icc (-B1) B1, ∑ σ : Equiv.Perm (Fin 3),
    g ((l₀, l₁), σ)) = 0
  rw [show (∑ l₀ ∈ Finset.Icc (-B1) B1, ∑ l₁ ∈ Finset.Icc (-B1) B1, ∑ σ : Equiv.Perm (Fin 3),
    g ((l₀, l₁), σ)) = ∑ x ∈ Box, g x by simp only [Box, Finset.sum_product]]
  let Box0 := (Finset.Icc (-B0) B0 ×ˢ Finset.Icc (-B0) B0) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin 3)))
  let Ψ : (ℤ × ℤ) × Equiv.Perm (Fin 3) → (ℤ × ℤ) × Equiv.Perm (Fin 3) := fun ⟨p, σ⟩ ↦
    (T σ p, Equiv.swap 0 2 * σ)
  have hΨ_inv : ∀ x, Ψ (Ψ x) = x := fun ⟨⟨l₀, l₁⟩, σ⟩ ↦ by
    have h0 : ∀ v : Fin 3, - (if v = 0 then (1 : ℤ) else 0) + (if v = 2 then 1 else 0) -
        (if Equiv.swap 0 2 v = 0 then 1 else 0) + (if Equiv.swap 0 2 v = 2 then 1 else 0) = 0 :=
      fun v ↦ by fin_cases v <;> decide
    ext; · dsimp [Ψ, T]; have := h0 (σ 0); omega
    · dsimp [Ψ, T]; have := h0 (σ 1); omega
    · dsimp [Ψ]; simp
  have hΨ_neg : ∀ x, g (Ψ x) = -g x := fun ⟨⟨l₀, l₁⟩, σ⟩ ↦ by
    dsimp only [g, Ψ, T]; set τ := Equiv.swap (0 : Fin 3) 2 * σ
    set l₀' := l₀ - (if σ 0 = 0 then 1 else 0) + (if σ 0 = 2 then 1 else 0)
    set l₁' := l₁ - (if σ 1 = 0 then 1 else 0) + (if σ 1 = 2 then 1 else 0)
    have hsgn : Equiv.Perm.sign τ = -Equiv.Perm.sign σ := by
      simp [τ, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide)]
    have hl_shift : ∀ k : Fin 3, lVec l₀' l₁' k = lVec l₀ l₁ k - (if σ k = 0 then 1 else 0) +
        (if σ k = 2 then 1 else 0) := fun k ↦ by
      have h02 : (if σ 0 = 0 then (1 : ℤ) else 0) + (if σ 1 = 0 then 1 else 0) +
          (if σ 2 = 0 then 1 else 0) = 1 := by
        have h := Fintype.sum_equiv σ (fun i : Fin 3 ↦ if σ i = 0 then (1 : ℤ) else 0)
          (fun i : Fin 3 ↦ if i = 0 then (1 : ℤ) else 0) (fun _ ↦ rfl)
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
        simpa [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide] using h
      have h22 : (if σ 0 = 2 then (1 : ℤ) else 0) + (if σ 1 = 2 then 1 else 0) +
          (if σ 2 = 2 then 1 else 0) = 1 := by
        have h := Fintype.sum_equiv σ (fun i : Fin 3 ↦ if σ i = 2 then (1 : ℤ) else 0)
          (fun i : Fin 3 ↦ if i = 2 then (1 : ℤ) else 0) (fun _ ↦ rfl)
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
        simpa [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] using h
      rcases k with ⟨_ | _ | _ | _, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl]; simp only [lVec_zero, l₀']
      · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl]; simp only [lVec_one, l₁']
      · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl]; simp only [lVec_two, l₀', l₁']; omega
      · omega
    have hτ_symm0 : τ.symm 0 = σ.symm 2 := by rw [Equiv.symm_apply_eq]; simp [τ]
    have h_ind : ∀ k : Fin 3, aEntry l₀' l₁' τ k - (if k = τ.symm 0 then 1 else 0) =
        aEntry l₀ l₁ σ k - (if k = σ.symm 0 then 1 else 0) := fun k ↦ by
      rw [hτ_symm0]; simp only [aEntry, hl_shift k, τ, Equiv.Perm.mul_apply, Equiv.eq_symm_apply]
      rcases hσk : σ k with ⟨_ | _ | _ | _, hk⟩
      · have : (⟨0, hk⟩ : Fin 3) = 0 := rfl; rw [this] at hσk ⊢; simp; omega
      · have : (⟨1, hk⟩ : Fin 3) = 1 := rfl; rw [this] at hσk ⊢
        simp [Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide)
          (show (1 : Fin 3) ≠ 2 by decide)]
      · have : (⟨2, hk⟩ : Fin 3) = 2 := rfl; rw [this] at hσk ⊢; simp; omega
      · omega
    have hexp : cubExp 0 l₀' l₁' τ - aEntry l₀' l₁' τ (τ.symm 0) =
        cubExp 0 l₀ l₁ σ - aEntry l₀ l₁ σ (σ.symm 0) := by
      have hc1 := six_mul_cubExp 0 l₀' l₁' τ; have hc2 := six_mul_cubExp 0 l₀ l₁ σ
      set j0 := σ.symm 0; set j2 := σ.symm 2
      have hj02 : j0 ≠ j2 := fun heq ↦ by have := congrArg σ heq; simp [j0, j2] at this
      rw [hτ_symm0]
      have hτj0 : aEntry l₀' l₁' τ j0 = aEntry l₀ l₁ σ j0 - 1 := by
        have h := h_ind j0; rw [hτ_symm0] at h; simp [hj02] at h; omega
      have hσj2 : aEntry l₀ l₁ σ j2 = aEntry l₀' l₁' τ j2 - 1 := by
        have h := h_ind j2; rw [hτ_symm0] at h; simp [hj02.symm] at h; omega
      have hsq_diff : (∑ k : Fin 3, aEntry l₀' l₁' τ k ^ 2) - (∑ k : Fin 3, aEntry l₀ l₁ σ k ^ 2) =
          2 * (aEntry l₀' l₁' τ j2 - aEntry l₀ l₁ σ j0) := by
        have hterm : ∀ k : Fin 3, aEntry l₀' l₁' τ k ^ 2 - aEntry l₀ l₁ σ k ^ 2 =
            if k = j2 then 2 * aEntry l₀' l₁' τ j2 - 1
            else if k = j0 then -(2 * aEntry l₀ l₁ σ j0 - 1) else 0 := fun k ↦ by
          by_cases hkj2 : k = j2
          · rw [ite_eq_left hkj2, hkj2, hσj2]; ring
          · rw [ite_eq_right hkj2]; by_cases hkj0 : k = j0
            · rw [ite_eq_left hkj0, hkj0, hτj0]; ring
            · rw [ite_eq_right hkj0]; have hk := h_ind k; rw [hτ_symm0] at hk
              simp only [hkj2, hkj0, ↓reduceIte, sub_zero] at hk; rw [hk, sub_self]
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k,
          sum_fin3_two_ite hj02.symm]; ring
      simp only [Fin.sum_univ_three] at hsq_diff; omega
    rw [hsgn, hexp, show (∏ k : Fin 3, zQBinom q L (M + aEntry l₀' l₁' τ k -
          if k = τ.symm 0 then 1 else 0)) =
        ∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ σ k - if k = σ.symm 0 then 1 else 0) from
        Finset.prod_congr rfl fun k _ ↦ by have hk := h_ind k; congr 1; linarith]
    push_cast; ring
  let U := Box0 ∪ Box0.image Ψ
  have hU_sub : U ⊆ Box := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx0 | hxim
    · simp only [Box0, Box, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true] at hx0 ⊢
      dsimp [B1] at *; omega
    · obtain ⟨⟨⟨l₀, l₁⟩, σ⟩, hy0, rfl⟩ := Finset.mem_image.mp hxim
      simp only [Box0, Box, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true,
        Ψ, T] at hy0 ⊢
      dsimp [B1] at *; split_ifs <;> omega
  rw [← Finset.sum_subset hU_sub (fun ⟨⟨l₀, l₁⟩, σ⟩ _ hxU ↦ hsupp l₀ l₁
    (by intro h0; exact hxU (Finset.mem_union_left _
      (by simpa [Box0, Finset.mem_product, Finset.mem_Icc] using h0))) σ)]
  have hΨ_U : ∀ x ∈ U, Ψ x ∈ U := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx0 | hxim
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Ψ hx0)
    · obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp hxim
      rw [hΨ_inv]; exact Finset.mem_union_left _ hy0
  rw [(Finset.sum_filter_add_sum_filter_not U (fun x ↦ Equiv.Perm.sign x.2 = 1) g).symm]
  have hbij : ∑ x ∈ U.filter (fun x ↦ Equiv.Perm.sign x.2 = 1), g x =
      ∑ y ∈ U.filter (fun x ↦ ¬ Equiv.Perm.sign x.2 = 1), -g y := by
    refine Finset.sum_nbij' Ψ Ψ ?_ ?_ (fun x _ ↦ hΨ_inv x) (fun y _ ↦ hΨ_inv y) fun x _ ↦ ?_
    · intro ⟨p, σ⟩ hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨hΨ_U _ hx.1, by simp [Ψ, hx.2, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide)]⟩
    · intro ⟨p, σ⟩ hy; rw [Finset.mem_filter] at hy ⊢
      have hsgn_neg := (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hy.2
      exact ⟨hΨ_U _ hy.1, by simp [Ψ, hsgn_neg,
        Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide)]⟩
    · rw [hΨ_neg x, neg_neg]
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private lemma cubSum_zero_d_eq_zQBinom {q : K} (hq0 : q ≠ 0) (L : ℕ) (M : ℤ) :
    cubSum q 0 L M = zQBinom (q ^ 3) L M := by
  induction L generalizing M with
  | zero => rw [cubSum_zero, zQBinom_zero_left, zQBinom_zero_left]
  | succ L ih =>
    by_cases hM0 : M < 0
    · rw [zQBinom_of_neg _ _ hM0, cubSum_eq_zero_of_outside q 0 (L + 1) (Or.inl hM0)]
    by_cases hML : ((L + 1 : ℕ) : ℤ) < M
    · rw [zQBinom_of_gt _ _ hML, cubSum_eq_zero_of_outside q 0 (L + 1) (Or.inr hML)]
    have hu2_zero : uDefect true q 0 L M = 0 := by
      have h := uDefect_true_sub_eq_false q 0 L (M := (L : ℤ) + 1 - M) (by omega) (by omega)
      rw [show (L : ℤ) + 1 - ((L : ℤ) + 1 - M) = M by ring] at h
      rw [h, u1Defect_zero_eq_zero q L (by omega)]
    rw [cubSum_succ hq0 0 L (by omega), u1Defect_zero_eq_zero q L (by omega), hu2_zero,
      ih M, ih (M - 1), zQBinom_succ (q ^ 3) L M, ← zpow_natCast q 3, ← zpow_mul,
      show (3 : ℕ) * M = 3 * M by simp]; ring

private lemma seed_from_cubSum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d : ℤ) (M N : ℕ) {C : K}
    (hcub : cubSum q d (M + N) (M : ℤ) = TauCeti.qPochhammer q q (M + N) * C) :
    TauCeti.qPochhammer q q (M + N) * sDetSum q d ![2, 1, 0] M N =
        C * invQPoch q ((M + N : ℕ) : ℤ) ∧
      p1Sum q d 2 M N = C * invQPoch q ((M + N + 1 : ℕ) : ℤ) := by
  have hp_ne := qPochhammer_self_ne_zero hq (M + N)
  have h1 := (qPochhammer_pow_three_mul_sDetSum hq0 hq d M N).trans hcub
  have hsdet : TauCeti.qPochhammer q q (M + N) * sDetSum q d ![2, 1, 0] M N =
      C * invQPoch q ((M + N : ℕ) : ℤ) := by
    rw [invQPoch_natCast]; apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
    calc TauCeti.qPochhammer q q (M + N) ^ 2 *
          (TauCeti.qPochhammer q q (M + N) * sDetSum q d ![2, 1, 0] M N)
        = TauCeti.qPochhammer q q (M + N) ^ 3 * sDetSum q d ![2, 1, 0] M N := by ring
      _ = TauCeti.qPochhammer q q (M + N) * C := h1
      _ = TauCeti.qPochhammer q q (M + N) ^ 2 * (C * (TauCeti.qPochhammer q q (M + N))⁻¹) := by
          field_simp [hp_ne]
  refine ⟨hsdet, ?_⟩
  apply mul_left_cancel₀ (show 1 - q ^ ((M + N + 1 : ℕ) : ℤ) ≠ 0 by rw [zpow_natCast]; exact hq _)
  rw [← qPochhammer_mul_sDetSum_two_eq_p1Sum hq0 hq d M N, hsdet,
    show ((M + N : ℕ) : ℤ) = ((M + N + 1 : ℕ) : ℤ) - 1 by omega, invQPoch_sub_one hq]; ring

/-- Closed-form `k = 0, ε = 0` (`d = 0, ρ = ![2, 1, 0]`) seed identity for `sDetSum`. -/
theorem sDetSum_seed_zero {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M N : ℕ) :
    TauCeti.qPochhammer q q (M + N) * sDetSum q 0 ![2, 1, 0] M N =
      QAnalogue.qBinom (q ^ 3) (M + N) M * (invQPoch q ((M + N : ℕ) : ℤ)) ^ 2 := by
  have hp_ne := qPochhammer_self_ne_zero hq (M + N)
  have hcub : cubSum q 0 (M + N) (M : ℤ) = TauCeti.qPochhammer q q (M + N) *
      (QAnalogue.qBinom (q ^ 3) (M + N) M * invQPoch q ((M + N : ℕ) : ℤ)) := by
    rw [cubSum_zero_d_eq_zQBinom hq0 (M + N) (M : ℤ), zQBinom_natCast, invQPoch_natCast]
    field_simp [hp_ne]
  simpa only [sq, mul_assoc] using (seed_from_cubSum hq0 hq 0 M N hcub).1

/-- Closed-form `k = 0, ε = 0` (`d = 0, r₁ = 2`) seed identity for `p1Sum`. -/
theorem p1Sum_seed_zero {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M N : ℕ) :
    p1Sum q 0 2 M N =
      QAnalogue.qBinom (q ^ 3) (M + N) M * invQPoch q ((M + N : ℕ) : ℤ) *
        invQPoch q ((M + N + 1 : ℕ) : ℤ) := by
  have hp_ne := qPochhammer_self_ne_zero hq (M + N)
  have hcub : cubSum q 0 (M + N) (M : ℤ) = TauCeti.qPochhammer q q (M + N) *
      (QAnalogue.qBinom (q ^ 3) (M + N) M * invQPoch q ((M + N : ℕ) : ℤ)) := by
    rw [cubSum_zero_d_eq_zQBinom hq0 (M + N) (M : ℤ), zQBinom_natCast, invQPoch_natCast]
    field_simp [hp_ne]
  exact (seed_from_cubSum hq0 hq 0 M N hcub).2

private def d1Perm : Fin 3 × Bool → Equiv.Perm (Fin 3)
  | (0, false) => 1 | (0, true) => Equiv.swap 0 2 | (1, false) => Equiv.swap 1 2
  | (1, true) => Equiv.swap 0 2 * Equiv.swap 1 2
  | (2, false) => Equiv.swap 0 1 * Equiv.swap 1 2 | (2, true) => Equiv.swap 0 1

private lemma d1Perm_bijective : Function.Bijective d1Perm := by
  refine (Fintype.bijective_iff_injective_and_card d1Perm).mpr ⟨?_, by decide⟩
  intro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  fin_cases i₁ <;> cases t₁ <;> fin_cases i₂ <;> cases t₂ <;> revert h <;> decide

private def d1Shift : Fin 3 × Bool → ℤ × ℤ → ℤ × ℤ
  | (0, false), (l₀, l₁) => (-(l₀ + l₁), l₀) | (0, true), (l₀, l₁) => (-(l₀ + l₁) - 1, l₀)
  | (1, false), (l₀, l₁) => (-(l₀ + l₁), l₀) | (1, true), (l₀, l₁) => (-(l₀ + l₁) - 1, l₀ + 1)
  | (2, false), (l₀, l₁) => (-(l₀ + l₁) - 1, l₀) | (2, true), (l₀, l₁) => (-(l₀ + l₁) - 1, l₀ + 1)

private def d1ShiftInv : Fin 3 × Bool → ℤ × ℤ → ℤ × ℤ
  | (0, false), (a, b) => (b, -(a + b)) | (0, true), (a, b) => (b, -(a + b) - 1)
  | (1, false), (a, b) => (b, -(a + b)) | (1, true), (a, b) => (b - 1, -(a + b))
  | (2, false), (a, b) => (b, -(a + b) - 1) | (2, true), (a, b) => (b - 1, -(a + b))

private lemma d1Perm_symm_zero : ∀ it : Fin 3 × Bool,
    (d1Perm it).symm 0 = match it with
      | (0, false) => 0 | (0, true) => 2 | (1, false) => 0
      | (1, true) => 1 | (2, false) => 2 | (2, true) => 1 := fun ⟨i, t⟩ ↦ by
  fin_cases i <;> cases t <;> decide

private lemma d1_summand_eq (q : K) (L : ℕ) (M : ℤ) (it : Fin 3 × Bool) (l₀ l₁ : ℤ) :
    (if it.2 then -cofSign (K := K) it.1 else cofSign it.1) *
        q ^ (prefExp 1 ![2, 1, 0] (lVec l₀ l₁) + 2 * xVec (lVec l₀ l₁) 0 +
          xVec (lVec l₀ l₁) 1 - 2 * xVec (lVec l₀ l₁) it.1 -
          xVec (lVec l₀ l₁) (if it.2 then (otherPair it.1).2 else (otherPair it.1).1)) *
        (∏ k : Fin 3, zQBinom q L (M + 3 * lVec l₀ l₁ k +
          (if k = it.1 then 0 else 1) - (k.val : ℤ))) =
      ((Equiv.Perm.sign (d1Perm it) : ℤ) : K) *
        q ^ (cubExp 1 (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2 (d1Perm it) -
          aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2 (d1Perm it)
            ((d1Perm it).symm 0)) *
        ∏ k : Fin 3, zQBinom q L (M + aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2
          (d1Perm it) k - if k = (d1Perm it).symm 0 then 1 else 0) := by
  have hs102 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs012 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs201 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h_sgn_it : ∀ p : Fin 3 × Bool,
      ((Equiv.Perm.sign (d1Perm p) : ℤ) : K) = if p.2 then -cofSign p.1 else cofSign p.1 :=
    fun ⟨i, t⟩ ↦ by
      rcases i with ⟨_ | _ | _ | _, hi⟩ <;> [
        rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]; rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl];
        rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]; omega] <;>
        cases t <;> simp only [d1Perm, cofSign_zero, cofSign_one, cofSign_two,
          ↓reduceIte, Bool.false_eq_true] <;>
        (try rw [show (Equiv.Perm.sign _ : ℤ) = 1 by decide]) <;>
        (try rw [show (Equiv.Perm.sign _ : ℤ) = -1 by decide]) <;> push_cast <;> ring
  rw [h_sgn_it it]
  have hc := six_mul_cubExp 1 (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2 (d1Perm it)
  have hprod :
      (∏ k : Fin 3, zQBinom q L (M + 3 * lVec l₀ l₁ k + (if k = it.1 then 0 else 1) -
          (k.val : ℤ))) =
      ∏ k : Fin 3, zQBinom q L (M + aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2
          (d1Perm it) k - if k = (d1Perm it).symm 0 then 1 else 0) := by
    have h0 : zQBinom q L (M + aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2
        (d1Perm it) 0 - if 0 = (d1Perm it).symm 0 then 1 else 0) =
        zQBinom q L (M + 3 * lVec l₀ l₁ 2 + (if (2 : Fin 3) = it.1 then 0 else 1) - 2) := by
      congr 1; rw [d1Perm_symm_zero it]; rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;>
        (simp [d1Perm, d1Shift, aEntry, hs012]; omega)
    have h1 : zQBinom q L (M + aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2
        (d1Perm it) 1 - if 1 = (d1Perm it).symm 0 then 1 else 0) =
        zQBinom q L (M + 3 * lVec l₀ l₁ 0 + (if (0 : Fin 3) = it.1 then 0 else 1) - 0) := by
      congr 1; rw [d1Perm_symm_zero it, lVec_zero]; rcases it with ⟨i, t⟩
      fin_cases i <;> cases t <;> [simp [d1Perm, d1Shift, aEntry];
        simp [d1Perm, d1Shift, aEntry, hs102]; (simp [d1Perm, d1Shift, aEntry]; omega);
        (simp [d1Perm, d1Shift, aEntry]; omega); (simp [d1Perm, d1Shift, aEntry, hs201]; omega);
        (simp [d1Perm, d1Shift, aEntry]; omega)]
    have h2 : zQBinom q L (M + aEntry (d1Shift it (l₀, l₁)).1 (d1Shift it (l₀, l₁)).2
        (d1Perm it) 2 - if 2 = (d1Perm it).symm 0 then 1 else 0) =
        zQBinom q L (M + 3 * lVec l₀ l₁ 1 + (if (1 : Fin 3) = it.1 then 0 else 1) - 1) := by
      congr 1; rw [d1Perm_symm_zero it, lVec_one]; rcases it with ⟨i, t⟩
      fin_cases i <;> cases t <;> [(simp only [d1Perm, d1Shift, aEntry]; simp);
        (simp only [d1Perm, d1Shift, aEntry]; simp; omega);
        (simp only [d1Perm, d1Shift, aEntry]; simp; omega);
        (simp only [d1Perm, d1Shift, aEntry]; simp [hs102]; omega);
        (simp only [d1Perm, d1Shift, aEntry]; simp; omega);
        (simp only [d1Perm, d1Shift, aEntry]; simp [hs201])]
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2]; ring
  rw [hprod]; congr 1; congr 1; congr 1; rw [d1Perm_symm_zero it]
  rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;> (
    have ht₀ := two_mul_ediv_two l₀; have ht₁ := two_mul_ediv_two l₁
    have ht₂ := two_mul_ediv_two (-l₁ + -l₀)
    simp [d1Perm, d1Shift, otherPair_zero, otherPair_one, otherPair_two, prefExp_def,
      Fin.sum_univ_three, xVec_def, aEntry, hs102, hs012, hs201] at hc ⊢
    nlinarith)

private lemma pDen_eq_prod_zQBinom {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M' N' : ℕ) (l₀ l₁ : ℤ) (i : Fin 3) :
    TauCeti.qPochhammer q q (M' + N' + 1) ^ 3 * pDen q M' N' (lVec l₀ l₁) i =
      ∏ k : Fin 3, zQBinom q (M' + N' + 1) (((M' + 1 : ℕ) : ℤ) + 3 * lVec l₀ l₁ k +
        (if k = i then 0 else 1) - (k.val : ℤ)) := by
  set L := M' + N' + 1; set M : ℤ := ((M' + 1 : ℕ) : ℤ)
  have hfac : ∀ k : Fin 3,
      zQBinom q L (M + 3 * lVec l₀ l₁ k + (if k = i then 0 else 1) - (k.val : ℤ)) =
        TauCeti.qPochhammer q q L *
          (invQPoch q ((M' : ℤ) + xVec (lVec l₀ l₁) k + (if k = i then 2 else 3)) *
            invQPoch q ((N' : ℤ) - xVec (lVec l₀ l₁) k - (if k = i then 1 else 2))) := fun k ↦ by
    rw [zQBinom_eq_qPochhammer_mul_invQPoch hq, mul_assoc]; congr 1; congr 1
    · congr 1; simp only [M, xVec_def]; split_ifs <;> omega
    · congr 1; simp only [M, L, xVec_def]; split_ifs <;> omega
  simp only [Fin.prod_univ_three, hfac]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
    simp only [pDen_def, otherPair_zero, ↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
      show (2 : Fin 3) = 0 ↔ False by decide]; ring
  · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl]
    simp only [pDen_def, otherPair_one, ↓reduceIte, show (0 : Fin 3) = 1 ↔ False by decide,
      show (2 : Fin 3) = 1 ↔ False by decide]; ring
  · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]
    simp only [pDen_def, otherPair_two, ↓reduceIte, show (0 : Fin 3) = 2 ↔ False by decide,
      show (1 : Fin 3) = 2 ↔ False by decide]; ring
  · omega

private lemma u1Defect_one_eq_p1Sum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M' N' : ℕ) : uDefect false q 1 (M' + N' + 1) ((M' + 1 : ℕ) : ℤ) =
      TauCeti.qPochhammer q q (M' + N' + 1) ^ 2 * p1Sum q 1 2 M' N' := by
  set L := M' + N' + 1; set M : ℤ := ((M' + 1 : ℕ) : ℤ)
  let B0 : ℤ := (L : ℤ) + 4; let B1 : ℤ := 2 * B0 + 2; let B2 : ℤ := 4 * B0 + 6
  rw [p1Sum_eq_sum_Icc q 1 2 M' N' (B := B1) (by dsimp [B1, B0, L]; omega),
    u1Defect_eq_sig_zero q 1 L (M := M) (B := B2) (by dsimp [M, L]; omega)
      (by dsimp [B2, B0]; omega)]
  have hp1_split : ∀ l₀ l₁ : ℤ,
      TauCeti.qPochhammer q q L ^ 2 *
        (q ^ prefExp 1 ![2, 1, 0] (lVec l₀ l₁) * p1Term q 2 M' N' (lVec l₀ l₁)) =
      ∑ it : Fin 3 × Bool, (if it.2 then -cofSign it.1 else cofSign it.1) *
        q ^ (prefExp 1 ![2, 1, 0] (lVec l₀ l₁) + 2 * xVec (lVec l₀ l₁) 0 + xVec (lVec l₀ l₁) 1 -
          2 * xVec (lVec l₀ l₁) it.1 -
          xVec (lVec l₀ l₁) (if it.2 then (otherPair it.1).2 else (otherPair it.1).1)) *
        ∏ k : Fin 3, zQBinom q L (M + 3 * lVec l₀ l₁ k +
          (if k = it.1 then 0 else 1) - (k.val : ℤ)) := fun l₀ l₁ ↦ by
    rw [p1Term_def, show TauCeti.qPochhammer q q L ^ 2 *
        (q ^ prefExp 1 ![2, 1, 0] (lVec l₀ l₁) * (TauCeti.qPochhammer q q (M' + N' + 1) * _)) =
      q ^ prefExp 1 ![2, 1, 0] (lVec l₀ l₁) *
        (TauCeti.qPochhammer q q L ^ 3 * ∑ i : Fin 3, pCoeff q 2 (lVec l₀ l₁) i *
          pDen q M' N' (lVec l₀ l₁) i) by ring]
    rw [Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc (TauCeti.qPochhammer q q L ^ 3), mul_comm (TauCeti.qPochhammer q q L ^ 3),
      mul_assoc, pDen_eq_prod_zQBinom hq M' N' l₀ l₁ i]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, pCoeff_def]
    set P := ∏ k : Fin 3,
      zQBinom q L (M + 3 * lVec l₀ l₁ k + (if k = i then 0 else 1) - (k.val : ℤ))
    have he1 : q ^ prefExp 1 ![2, 1, 0] (lVec l₀ l₁) *
        q ^ (2 * xVec (lVec l₀ l₁) 0 + xVec (lVec l₀ l₁) 1) *
        q ^ (-(2 * xVec (lVec l₀ l₁) i)) * q ^ (-xVec (lVec l₀ l₁) (otherPair i).1) =
        q ^ (prefExp 1 ![2, 1, 0] (lVec l₀ l₁) + 2 * xVec (lVec l₀ l₁) 0 +
          xVec (lVec l₀ l₁) 1 - 2 * xVec (lVec l₀ l₁) i -
          xVec (lVec l₀ l₁) (otherPair i).1) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have he2 : q ^ prefExp 1 ![2, 1, 0] (lVec l₀ l₁) *
        q ^ (2 * xVec (lVec l₀ l₁) 0 + xVec (lVec l₀ l₁) 1) *
        q ^ (-(2 * xVec (lVec l₀ l₁) i)) * q ^ (-xVec (lVec l₀ l₁) (otherPair i).2) =
        q ^ (prefExp 1 ![2, 1, 0] (lVec l₀ l₁) + 2 * xVec (lVec l₀ l₁) 0 +
          xVec (lVec l₀ l₁) 1 - 2 * xVec (lVec l₀ l₁) i -
          xVec (lVec l₀ l₁) (otherPair i).2) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    linear_combination cofSign i * P * he1 - cofSign i * P * he2
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum (a := TauCeti.qPochhammer q q L ^ 2), hp1_split]
  have hswap3 : ∀ {γ : Type} (t : Finset γ) (B : ℤ) (F : ℤ → ℤ → γ → K),
      (∑ a ∈ Finset.Icc (-B) B, ∑ b ∈ Finset.Icc (-B) B, ∑ c ∈ t, F a b c) =
        ∑ c ∈ t, ∑ a ∈ Finset.Icc (-B) B, ∑ b ∈ Finset.Icc (-B) B, F a b c := fun _ _ _ ↦ by
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hswap3 Finset.univ B2, hswap3 Finset.univ B1]; symm
  refine Finset.sum_bijective d1Perm d1Perm_bijective (fun _ ↦ by simp) fun it _ ↦ ?_
  refine sum_Icc_sq_reindex (B₀ := B0) (B₁ := B1) (B₂ := B2) (d1Shift it) (d1ShiftInv it)
    (fun p ↦ by rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;> ext <;>
      dsimp [d1Shift, d1ShiftInv] <;> ring)
    (fun p ↦ by rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;> ext <;>
      dsimp [d1Shift, d1ShiftInv] <;> ring)
    (fun p hp ↦ by rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;>
      dsimp [d1Shift, B0, B1, B2] at hp ⊢ <;> omega)
    (fun q0 hq0 ↦ by rcases it with ⟨i, t⟩; fin_cases i <;> cases t <;>
      dsimp [d1ShiftInv, B0, B1] at hq0 ⊢ <;> omega)
    (fun l₀ l₁ hout ↦ by
      have hz := prod_zQBinom_eq_zero_of_outside q L (M := M) (by dsimp [M, L]; omega) (d1Perm it)
        (fun k ↦ if k = (d1Perm it).symm 0 then 1 else 0) (fun k ↦ by split_ifs <;> omega) hout
      rw [show (∏ k : Fin 3, zQBinom q L (M + aEntry l₀ l₁ (d1Perm it) k -
            if k = (d1Perm it).symm 0 then 1 else 0)) =
          ∏ k : Fin 3, zQBinom q L (M - (if k = (d1Perm it).symm 0 then 1 else 0) +
            aEntry l₀ l₁ (d1Perm it) k) from Finset.prod_congr rfl fun k _ ↦ by congr 1; ring,
        hz, mul_zero]) (d1_summand_eq q L M it)

private lemma u1Defect_boundary_eq_zero (q : K) (d : ℤ) (L : ℕ) {M : ℤ}
    (hM : M = 0 ∨ M = (L : ℤ) + 1) : uDefect false q d L M = 0 := by
  rw [uDefect]; refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun l₁ _ ↦
    Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hs := aEntry_sum l₀ l₁ σ
  rcases hM with rfl | rfl
  · have ⟨k, hk⟩ : ∃ k : Fin 3, 0 + aEntry l₀ l₁ σ k -
        (if k = j then (if false then 0 else 1) else (if false then 1 else 0)) < 0 := by
      by_contra hall; push Not at hall
      have := hall 0; have := hall 1; have := hall 2; fin_cases j <;> simp at * <;> omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (zQBinom_of_neg q L hk), mul_zero]
  · have ⟨k, hk⟩ : ∃ k : Fin 3, (L : ℤ) < (L : ℤ) + 1 + aEntry l₀ l₁ σ k -
        (if k = j then (if false then 0 else 1) else (if false then 1 else 0)) := by
      by_contra hall; push Not at hall
      have := hall 0; have := hall 1; have := hall 2; fin_cases j <;> simp at * <;> omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (zQBinom_of_gt q L hk), mul_zero]

private lemma one_sub_pow_mul_qBinom {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (L M' : ℕ) :
    (1 - q ^ ((L + 1 : ℕ) : ℤ)) * QAnalogue.qBinom q L M' =
      (1 - q ^ ((M' + 1 : ℕ) : ℤ)) * QAnalogue.qBinom q (L + 1) (M' + 1) := by
  rw [qBinom_eq_qPochhammer_mul_invQPoch hq L M',
    qBinom_eq_qPochhammer_mul_invQPoch hq (L + 1) (M' + 1),
    show ((L + 1 : ℕ) : ℤ) - ((M' + 1 : ℕ) : ℤ) = (L : ℤ) - (M' : ℤ) by omega,
    TauCeti.qPochhammer_succ, zpow_natCast, zpow_natCast, pow_succ',
    show (M' : ℤ) = ((M' + 1 : ℕ) : ℤ) - 1 by omega, invQPoch_sub_one hq, zpow_natCast]; ring

private lemma cubSum_one_eq_zQBinom {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (L : ℕ) (M : ℤ) : cubSum q 1 L M = zQBinom q L M := by
  induction L using Nat.strong_induction_on generalizing M with
  | ind L ih =>
    rcases L with _ | L
    · exact cubSum_zero q 1 M
    · by_cases hM0 : M < 0
      · rw [zQBinom_of_neg _ _ hM0, cubSum_eq_zero_of_outside q 1 (L + 1) (Or.inl hM0)]
      by_cases hML : ((L + 1 : ℕ) : ℤ) < M
      · rw [zQBinom_of_gt _ _ hML, cubSum_eq_zero_of_outside q 1 (L + 1) (Or.inr hML)]
      have hu1 : ∀ K0 : ℤ, 0 ≤ K0 → K0 ≤ (L : ℤ) + 1 →
          uDefect false q 1 L K0 = (1 - q ^ K0) * zQBinom q L K0 := fun K0 hK0 hKL ↦ by
        by_cases hK0_eq : K0 = 0
        · subst hK0_eq; rw [u1Defect_boundary_eq_zero q 1 L (Or.inl rfl)]; simp
        by_cases hKL_eq : K0 = (L : ℤ) + 1
        · subst hKL_eq; rw [u1Defect_boundary_eq_zero q 1 L (Or.inr rfl),
            zQBinom_of_gt q L (by omega), mul_zero]
        set M' : ℕ := (K0 - 1).toNat; set N' : ℕ := (L - K0).toNat
        rw [show K0 = ((M' + 1 : ℕ) : ℤ) by omega, show L = M' + N' + 1 by omega,
          u1Defect_one_eq_p1Sum hq0 hq M' N', zQBinom_natCast]
        have hdet := qPochhammer_pow_three_mul_sDetSum hq0 hq 1 M' N'
        rw [ih (M' + N') (by omega) (M' : ℤ), zQBinom_natCast] at hdet
        have hp1_eval : TauCeti.qPochhammer q q (M' + N') ^ 2 *
            ((1 - q ^ ((M' + N' + 1 : ℕ) : ℤ)) * p1Sum q 1 2 M' N') =
            QAnalogue.qBinom q (M' + N') M' := by
          rw [← qPochhammer_mul_sDetSum_two_eq_p1Sum hq0 hq 1 M' N', ← mul_assoc, ← pow_succ, hdet]
        rw [TauCeti.qPochhammer_succ, ← pow_succ', ← zpow_natCast q (M' + N' + 1),
          ← one_sub_pow_mul_qBinom hq (M' + N') M']
        linear_combination (1 - q ^ ((M' + N' + 1 : ℕ) : ℤ)) * hp1_eval
      have hu2 : uDefect true q 1 L M = (1 - q ^ ((L : ℤ) + 1 - M)) * zQBinom q L (M - 1) := by
        have h := uDefect_true_sub_eq_false q 1 L (M := (L : ℤ) + 1 - M) (by omega) (by omega)
        rw [show (L : ℤ) + 1 - ((L : ℤ) + 1 - M) = M by ring] at h
        rw [h, hu1 ((L : ℤ) + 1 - M) (by omega) (by omega),
          show (L : ℤ) + 1 - M = (L : ℤ) - (M - 1) by ring, zQBinom_sub_self]
      rw [cubSum_succ hq0 1 L (by omega), ih L (by omega) M, ih L (by omega) (M - 1),
        hu1 M (by omega) (by omega), hu2, zQBinom_succ q L M]
      have hpas : q ^ M * zQBinom q L M + zQBinom q L (M - 1) =
          zQBinom q L M + q ^ ((L : ℤ) + 1 - M) * zQBinom q L (M - 1) := by
        rw [← zQBinom_succ q L M, ← zQBinom_succ' q L M]
      have hmul : q ^ M * (q ^ ((L : ℤ) + 1 - M) * zQBinom q L (M - 1)) =
          q ^ M * ((q ^ M - 1) * zQBinom q L M + zQBinom q L (M - 1)) := by
        linear_combination -q ^ M * hpas
      have hpM2 : q ^ (2 * M) = q ^ M * q ^ M := by rw [← zpow_add₀ hq0]; congr 1; ring
      have hpM3 : q ^ (3 * M) = q ^ M * q ^ M * q ^ M := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      linear_combination zQBinom q L M * hpM3 + (1 - q ^ M) * zQBinom q L M * hpM2 - hmul

/-- Closed-form `k = 0, ε = 1` (`d = 1, ρ = ![2, 1, 0]`) seed identity for `sDetSum`. -/
theorem sDetSum_seed_one {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M N : ℕ) :
    TauCeti.qPochhammer q q (M + N) * sDetSum q 1 ![2, 1, 0] M N =
      invQPoch q (M : ℤ) * invQPoch q (N : ℤ) * invQPoch q ((M + N : ℕ) : ℤ) := by
  have hcub : cubSum q 1 (M + N) (M : ℤ) =
      TauCeti.qPochhammer q q (M + N) * (invQPoch q (M : ℤ) * invQPoch q (N : ℤ)) := by
    rw [cubSum_one_eq_zQBinom hq0 hq, zQBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq,
      show ((M + N : ℕ) : ℤ) - (M : ℤ) = (N : ℤ) by omega, mul_assoc]
  exact (seed_from_cubSum hq0 hq 1 M N hcub).1

/-- Closed-form `k = 0, ε = 1` (`d = 1, r₁ = 2`) seed identity for `p1Sum`. -/
theorem p1Sum_seed_one {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M N : ℕ) :
    p1Sum q 1 2 M N =
      invQPoch q (M : ℤ) * invQPoch q (N : ℤ) * invQPoch q ((M + N + 1 : ℕ) : ℤ) := by
  have hcub : cubSum q 1 (M + N) (M : ℤ) =
      TauCeti.qPochhammer q q (M + N) * (invQPoch q (M : ℤ) * invQPoch q (N : ℤ)) := by
    rw [cubSum_one_eq_zQBinom hq0 hq, zQBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq,
      show ((M + N : ℕ) : ℤ) - (M : ℤ) = (N : ℤ) by omega, mul_assoc]
  exact (seed_from_cubSum hq0 hq 1 M N hcub).2

private lemma cubSum_neg_one_eq {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (L : ℕ) (M : ℤ) : cubSum q (-1) L M = q ^ (2 * M * ((L : ℤ) - M)) * zQBinom q L M := by
  have hq_inv : ∀ n : ℕ, 1 - (q⁻¹) ^ (n + 1) ≠ 0 := fun n h0 ↦ hq n <| by
    have : q ^ (n + 1) * (1 - (q⁻¹) ^ (n + 1)) = q ^ (n + 1) - 1 := by
      rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero (n + 1) hq0)]
    rw [h0, mul_zero] at this; linear_combination this
  have hdual : cubSum q⁻¹ 1 L M = q ^ (-3 * M * ((L : ℤ) - M)) * cubSum q (-1) L M := by
    simp only [cubSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
      Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Fin.prod_univ_three, zQBinom_inv hq0, inv_zpow, ← zpow_neg]
    set a0 := aEntry l₀ l₁ σ 0; set a1 := aEntry l₀ l₁ σ 1; set a2 := aEntry l₀ l₁ σ 2
    have hasum : a0 + a1 + a2 = 0 := aEntry_sum l₀ l₁ σ
    have hc1 := six_mul_cubExp 1 l₀ l₁ σ; have hc_1 := six_mul_cubExp (-1) l₀ l₁ σ
    have hsum_ce : cubExp (-1) l₀ l₁ σ + cubExp 1 l₀ l₁ σ = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := by
      simp only [a0, a1, a2] at hc1 hc_1 ⊢; omega
    have hexp_rel : -cubExp 1 l₀ l₁ σ + (-(M + a0) * ((L : ℤ) - (M + a0))) +
        (-(M + a1) * ((L : ℤ) - (M + a1))) + (-(M + a2) * ((L : ℤ) - (M + a2))) =
        -3 * M * ((L : ℤ) - M) + cubExp (-1) l₀ l₁ σ := by
      linear_combination -hsum_ce + (2 * M - (L : ℤ)) * hasum
    have hpow : q ^ (-cubExp 1 l₀ l₁ σ) * q ^ (-(M + a0) * ((L : ℤ) - (M + a0))) *
        q ^ (-(M + a1) * ((L : ℤ) - (M + a1))) * q ^ (-(M + a2) * ((L : ℤ) - (M + a2))) =
        q ^ (-3 * M * ((L : ℤ) - M)) * q ^ cubExp (-1) l₀ l₁ σ := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, hexp_rel]
    linear_combination (((Equiv.Perm.sign σ : ℤ) : K) * zQBinom q L (M + a0) *
      zQBinom q L (M + a1) * zQBinom q L (M + a2)) * hpow
  rw [cubSum_one_eq_zQBinom (inv_ne_zero hq0) hq_inv L M, zQBinom_inv hq0 L M] at hdual
  apply mul_left_cancel₀ (zpow_ne_zero (-3 * M * ((L : ℤ) - M)) hq0)
  rw [← hdual, ← mul_assoc, ← zpow_add₀ hq0]; congr 2; ring

/-- Closed-form `k = 0, ε = -1` (`d = -1, ρ = ![2, 1, 0]`) seed identity for `sDetSum`. -/
theorem sDetSum_seed_neg_one {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) : TauCeti.qPochhammer q q (M + N) * sDetSum q (-1) ![2, 1, 0] M N =
      q ^ (2 * (M : ℤ) * (N : ℤ)) * invQPoch q (M : ℤ) * invQPoch q (N : ℤ) *
        invQPoch q ((M + N : ℕ) : ℤ) := by
  have hcub : cubSum q (-1) (M + N) (M : ℤ) = TauCeti.qPochhammer q q (M + N) *
      (q ^ (2 * (M : ℤ) * (N : ℤ)) * invQPoch q (M : ℤ) * invQPoch q (N : ℤ)) := by
    rw [cubSum_neg_one_eq hq0 hq, zQBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq,
      show ((M + N : ℕ) : ℤ) - (M : ℤ) = (N : ℤ) by omega]; ring
  exact (seed_from_cubSum hq0 hq (-1) M N hcub).1

/-- Closed-form `k = 0, ε = -1` (`d = -1, r₁ = 2`) seed identity for `p1Sum`. -/
theorem p1Sum_seed_neg_one {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (M N : ℕ) :
    p1Sum q (-1) 2 M N =
      q ^ (2 * (M : ℤ) * (N : ℤ)) * invQPoch q (M : ℤ) * invQPoch q (N : ℤ) *
        invQPoch q ((M + N + 1 : ℕ) : ℤ) := by
  have hcub : cubSum q (-1) (M + N) (M : ℤ) = TauCeti.qPochhammer q q (M + N) *
      (q ^ (2 * (M : ℤ) * (N : ℤ)) * invQPoch q (M : ℤ) * invQPoch q (N : ℤ)) := by
    rw [cubSum_neg_one_eq hq0 hq, zQBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq,
      show ((M + N : ℕ) : ℤ) - (M : ℤ) = (N : ℤ) by omega]; ring
  exact (seed_from_cubSum hq0 hq (-1) M N hcub).2

end SeedIdentities

end QSeries.A2Rational
