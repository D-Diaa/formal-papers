/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

import Mathlib.FieldTheory.Finite.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.MinimalIndexBounds
import PaperLib.GroupTheory.FiniteSimpleGroup.LowDimLinearMaximal.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.LowDimLinearMaximal.Defs
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndexTools
import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure
import PaperLib.Meta.Megatheorem

/-!
# Small-Case Minimal Proper Subgroup Index Bound for $\mathrm{PSL}_3(4)$

This module establishes $18 \le m(\mathrm{PSL}_3(4))$ by combining the Burness–Guralnick residue
bound (eliminating all indices $m \le 17$ except $m \in \{15, 16\}$) with the Kleidman–Liebeck /
Bray–Holt–Roney-Dougal Aschbacher maximal-subgroup classification for $\mathrm{SL}_3(\mathbb{F}_4)$
and Fawcett's cubic outer-automorphism bound $|\mathrm{Out}(T)|^3 < |T|$ for the almost-simple
$\mathcal{S}$-class case.

## Main results

- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_psl3_4_ge`

## References

- J. N. Bray, D. F. Holt, and C. M. Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional
  Finite Classical Groups*, London Math. Soc. Lecture Note Ser. **407**, Cambridge University
  Press, Cambridge, 2013, `doi:10.1017/CBO9781139192576`.
- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Adv. Math. **411** (2022), 108778, `doi:10.1016/j.aim.2022.108778`.
- D. F. Holt and G. Tracey, *Minimal sized generating sets of permutation groups*, J. Algebra
  **703** (2026), 128–139, `doi:10.1016/j.jalgebra.2026.01.003`.
- P. Kleidman and M. Liebeck, *The Subgroup Structure of the Finite Classical Groups*, London
  Math. Soc. Lecture Note Ser. **129**, Cambridge University Press, Cambridge, 1990,
  `doi:10.1017/CBO9780511629235`.

## Tags

finite simple groups, PSL(3, 4), minimal proper index, maximal subgroups
-/

public section

namespace PaperLib.GroupTheory.FiniteSimpleGroup

section SmallCasePSL34

private lemma not_primePow_of_dvd_two_primes (q : TauCeti.PrimePower) {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (h1 : p₁ ∣ q.card) (h2 : p₂ ∣ q.card) : False := by
  rw [TauCeti.PrimePower.card_def] at h1 h2
  have e1 : p₁ = q.p := (Nat.prime_dvd_prime_iff_eq hp₁ q.prime_p).mp (hp₁.dvd_of_dvd_pow h1)
  have e2 : p₂ = q.p := (Nat.prime_dvd_prime_iff_eq hp₂ q.prime_p).mp (hp₂.dvd_of_dvd_pow h2)
  exact hne (e1.trans e2.symm)

private lemma sixteen_mul_succ_le_two_pow_tri {r : ℕ} (hr : 3 ≤ r) :
    16 * (r + 1) ≤ 2 ^ (r * (r + 1) / 2) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
    rw [htri, pow_add]
    have h16 : 16 ≤ 2 ^ (k + 1) :=
      le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 16 * (k + 1) * 16 ≤ 2 ^ (k * (k + 1) / 2) * 2 ^ (k + 1) :=
      Nat.mul_le_mul ih h16
    omega

private lemma one_le_pow_sub_one_of_two_le {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    1 ≤ q ^ i - 1 := by
  have : 2 ≤ q ^ i := le_trans hq (Nat.le_self_pow (by omega) q)
  omega

private lemma div_gt_of_le_mul {a b c : ℕ} (hb : 0 < b) (h : (c + 1) * b ≤ a) : c < a / b :=
  (Nat.le_div_iff_mul_le hb).mpr h

private lemma expectedOrder_mem_of_le_1344 (i : TauCeti.CFSGIndex) (hi : ¬ i.IsCyclicFamily)
    (hle : i.expectedOrder ≤ 1344) :
    i.expectedOrder ∈ ({60, 168, 360, 504, 660, 1092} : Finset ℕ) := by
  cases i with
  | cyclic p hp => exact (hi (by simp)).elim
  | alternating n hn =>
    rw [TauCeti.CFSGIndex.expectedOrder_alternating] at hle ⊢
    have hlt7 : n < 7 := by
      by_contra hge7
      have := Nat.factorial_le (show 7 ≤ n by omega)
      have h7 : Nat.factorial 7 = 5040 := by decide
      omega
    interval_cases n <;> decide
  | sporadic s =>
    exfalso
    have h7920 := TauCeti.SporadicName.seven_thousand_nine_hundred_twenty_le_expectedOrder s
    rw [TauCeti.CFSGIndex.expectedOrder_sporadic] at hle
    omega
  | lie d =>
    obtain ⟨t, ht⟩ := d
    have hstd : t.InStandardRange := ((TauCeti.LieTypeIndex.valid_iff _).mp ht).1
    rw [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk] at hle ⊢
    cases t with
    | A r q =>
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_A, TauCeti.LieTypeIndex.centerOrder_A] at hle ⊢
      obtain ⟨hr1, hq1⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      rcases eq_or_lt_of_le hr1 with rfl | hr2_lt
      · have hq4 : 4 ≤ q.card := hq1 rfl
        have hIcc : ∏ j ∈ Finset.Icc 2 2, (q.card ^ j - 1) = q.card ^ 2 - 1 := by simp
        rw [hIcc] at hle ⊢
        have hgcd : (1 + 1).gcd (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
        have hgpos : 0 < (1 + 1).gcd (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
        have hqlt : q.card < 14 := by
          by_contra hge
          have h14 : 14 ≤ q.card := by omega
          have hsq : 14 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left h14 2
          have h1 : 14 * (14 ^ 2 - 1) ≤ q.card * (q.card ^ 2 - 1) :=
            Nat.mul_le_mul h14 (Nat.sub_le_sub_right hsq 1)
          have hpow1 : q.card ^ (1 * (1 + 1) / 2) = q.card := by simp
          exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by rw [hpow1]; omega)))
        have hq_mem : q.card ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ) := by
          set c := q.card with hc
          interval_cases c
          · exact (by decide : 4 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exact (by decide : 5 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exfalso
            exact not_primePow_of_dvd_two_primes q Nat.prime_two Nat.prime_three (by decide)
              (by omega) (by omega)
          · exact (by decide : 7 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exact (by decide : 8 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exact (by decide : 9 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exfalso
            exact not_primePow_of_dvd_two_primes q Nat.prime_two Nat.prime_five (by decide)
              (by omega) (by omega)
          · exact (by decide : 11 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
          · exfalso
            exact not_primePow_of_dvd_two_primes q Nat.prime_two Nat.prime_three (by decide)
              (by omega) (by omega)
          · exact (by decide : 13 ∈ ({4, 5, 7, 8, 9, 11, 13} : Finset ℕ))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with h | h | h | h | h | h | h <;> rw [h] <;> decide
      · have hr2 : 2 ≤ r := hr2_lt
        rcases eq_or_lt_of_le hr2 with rfl | hr3_lt
        · have hIcc : ∏ j ∈ Finset.Icc 2 3, (q.card ^ j - 1) =
              (q.card ^ 2 - 1) * (q.card ^ 3 - 1) := by
            rw [Finset.prod_Icc_succ_top (by decide : 2 ≤ 3)]; simp
          rw [hIcc] at hle ⊢
          have hgcd : (2 + 1).gcd (q.card - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
          have hgpos : 0 < (2 + 1).gcd (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
          have hq2eq : q.card = 2 := by
            by_contra hne
            have h3 : 3 ≤ q.card := by omega
            have ha : 3 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left h3 3
            have hb : 3 ^ 2 - 1 ≤ q.card ^ 2 - 1 :=
              Nat.sub_le_sub_right (Nat.pow_le_pow_left h3 2) 1
            have hc : 3 ^ 3 - 1 ≤ q.card ^ 3 - 1 := Nat.sub_le_sub_right ha 1
            have hprod : 3 ^ 3 * ((3 ^ 2 - 1) * (3 ^ 3 - 1)) ≤
                q.card ^ (2 * (2 + 1) / 2) * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) :=
              Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
            exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
          rw [hq2eq]; decide
        · exfalso
          have hr3 : 3 ≤ r := hr3_lt
          have hgcd : Nat.gcd (r + 1) (q.card - 1) ≤ r + 1 := Nat.gcd_le_left _ (Nat.succ_pos r)
          have hgpos : 0 < Nat.gcd (r + 1) (q.card - 1) :=
            Nat.gcd_pos_of_pos_left _ (Nat.succ_pos r)
          have hsub : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 2 (r + 1) := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_Icc]; omega
          have hprod_ge : 315 ≤ ∏ j ∈ Finset.Icc 2 (r + 1), (q.card ^ j - 1) := by
            have h1 := Finset.prod_le_prod_of_subset_of_one_le (f := fun j ↦ q.card ^ j - 1) hsub
              (fun j hj _ ↦ one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega))
            have h2 : ∏ j ∈ ({2, 3, 4} : Finset ℕ), (q.card ^ j - 1) =
                (q.card ^ 2 - 1) * ((q.card ^ 3 - 1) * (q.card ^ 4 - 1)) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_singleton]
            rw [h2] at h1
            have ha : 3 ≤ q.card ^ 2 - 1 := by
              have : 2 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq2 2; omega
            have hb : 7 ≤ q.card ^ 3 - 1 := by
              have : 2 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq2 3; omega
            have hc : 15 ≤ q.card ^ 4 - 1 := by
              have : 2 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left hq2 4; omega
            have hbc : 105 ≤ (q.card ^ 3 - 1) * (q.card ^ 4 - 1) := Nat.mul_le_mul hb hc
            have habc : 315 ≤ (q.card ^ 2 - 1) * ((q.card ^ 3 - 1) * (q.card ^ 4 - 1)) :=
              Nat.mul_le_mul ha hbc
            omega
          have hpow : 16 * (r + 1) ≤ q.card ^ (r * (r + 1) / 2) :=
            (sixteen_mul_succ_le_two_pow_tri hr3).trans (Nat.pow_le_pow_left hq2 _)
          have hmul : 16 * (r + 1) * 315 ≤
              q.card ^ (r * (r + 1) / 2) * ∏ j ∈ Finset.Icc 2 (r + 1), (q.card ^ j - 1) :=
            Nat.mul_le_mul hpow hprod_ge
          exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | twistedA r q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_twistedA,
        TauCeti.LieTypeIndex.centerOrder_twistedA] at hle
      obtain ⟨hr2, hq2r⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd (r + 1) (q.card + 1) ≤ r + 1 := Nat.gcd_le_left _ (Nat.succ_pos r)
      have hgpos : 0 < Nat.gcd (r + 1) (q.card + 1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos r)
      rcases eq_or_lt_of_le hr2 with rfl | hr3_lt
      · have hq3 : 3 ≤ q.card := hq2r rfl
        have hIcc : ∏ j ∈ Finset.Icc 2 3, (if Even j then q.card ^ j - 1 else q.card ^ j + 1) =
            (q.card ^ 2 - 1) * (q.card ^ 3 + 1) := by
          rw [Finset.prod_Icc_succ_top (by decide : 2 ≤ 3)]
          simp [show Even 2 by decide, show ¬ Even 3 by decide]
        rw [hIcc] at hle
        have ha : 3 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq3 3
        have hb : 3 ^ 2 - 1 ≤ q.card ^ 2 - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_left hq3 2) 1
        have hprod : 3 ^ 3 * ((3 ^ 2 - 1) * (3 ^ 3 + 1)) ≤
            q.card ^ (2 * (2 + 1) / 2) * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) :=
          Nat.mul_le_mul ha (Nat.mul_le_mul hb (by omega))
        exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
      · have hr3 : 3 ≤ r := hr3_lt
        have hsub : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 2 (r + 1) := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_Icc]; omega
        have hprod_ge : 405 ≤
            ∏ j ∈ Finset.Icc 2 (r + 1), (if Even j then q.card ^ j - 1 else q.card ^ j + 1) := by
          have h1 := Finset.prod_le_prod_of_subset_of_one_le
            (f := fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1) hsub
            (fun j hj _ ↦ by
              by_cases he : Even j
              · simp only [he, ↓reduceIte]
                exact one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega)
              · simp only [he, ↓reduceIte]; omega)
          have h2 : ∏ j ∈ ({2, 3, 4} : Finset ℕ),
              (if Even j then q.card ^ j - 1 else q.card ^ j + 1) =
              (q.card ^ 2 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 4 - 1)) := by
            rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
              Finset.prod_singleton]
            simp [show Even 2 by decide, show ¬ Even 3 by decide, show Even 4 by decide]
          rw [h2] at h1
          have ha : 3 ≤ q.card ^ 2 - 1 := by
            have : 2 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq2 2; omega
          have hb : 9 ≤ q.card ^ 3 + 1 := by
            have : 2 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq2 3; omega
          have hc : 15 ≤ q.card ^ 4 - 1 := by
            have : 2 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left hq2 4; omega
          have hbc : 135 ≤ (q.card ^ 3 + 1) * (q.card ^ 4 - 1) := Nat.mul_le_mul hb hc
          have habc : 405 ≤ (q.card ^ 2 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 4 - 1)) :=
            Nat.mul_le_mul ha hbc
          omega
        have hpow : 16 * (r + 1) ≤ q.card ^ (r * (r + 1) / 2) :=
          (sixteen_mul_succ_le_two_pow_tri hr3).trans (Nat.pow_le_pow_left hq2 _)
        have hmul := Nat.mul_le_mul hpow hprod_ge
        exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | B r q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_B, TauCeti.LieTypeIndex.centerOrder_B] at hle
      obtain ⟨hr2, hq2r⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 2 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have hbig : (1344 + 1) * Nat.gcd 2 (q.card - 1) ≤
          q.card ^ r ^ 2 * ∏ j ∈ Finset.Icc 1 r, (q.card ^ (2 * j) - 1) := by
        rcases eq_or_lt_of_le hr2 with rfl | hr3_lt
        · have hq3 : 3 ≤ q.card := by
            have hne : q.card ≠ 2 := fun h ↦ hq2r ⟨rfl, h⟩
            omega
          have ha : 81 ≤ q.card ^ (2 ^ 2) := by simpa using Nat.pow_le_pow_left hq3 4
          have hprod : 640 ≤ ∏ j ∈ Finset.Icc 1 2, (q.card ^ (2 * j) - 1) := by
            rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
              Finset.prod_singleton]
            have h1 : 8 ≤ q.card ^ 2 - 1 := by
              have : 3 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq3 2; omega
            have h2 : 80 ≤ q.card ^ 4 - 1 := by
              have : 3 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left hq3 4; omega
            exact Nat.mul_le_mul h1 h2
          have := Nat.mul_le_mul ha hprod
          omega
        · have hr3 : 3 ≤ r := hr3_lt
          have ha : 512 ≤ q.card ^ r ^ 2 := by
            have hr9 : 9 ≤ r ^ 2 := by nlinarith
            exact le_trans (by decide : 512 ≤ 2 ^ 9)
              ((Nat.pow_le_pow_right (by decide) hr9).trans (Nat.pow_le_pow_left hq2 _))
          have hprod : 45 ≤ ∏ j ∈ Finset.Icc 1 r, (q.card ^ (2 * j) - 1) := by
            have h1 := Finset.prod_le_prod_of_subset_of_one_le
              (f := fun j ↦ q.card ^ (2 * j) - 1)
              (show ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 r from fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [Finset.mem_Icc]; omega)
              (fun j hj _ ↦ one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega))
            rw [Finset.prod_pair (by decide)] at h1
            have h2a : 3 ≤ q.card ^ 2 - 1 := by
              have : 2 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq2 2; omega
            have h2b : 15 ≤ q.card ^ 4 - 1 := by
              have : 2 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left hq2 4; omega
            exact (Nat.mul_le_mul h2a h2b).trans h1
          have := Nat.mul_le_mul ha hprod
          omega
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos hbig))
    | C r q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_C, TauCeti.LieTypeIndex.centerOrder_C] at hle
      obtain ⟨hr3, _⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 2 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have ha : 512 ≤ q.card ^ r ^ 2 := by
        have hr9 : 9 ≤ r ^ 2 := by nlinarith
        exact le_trans (by decide : 512 ≤ 2 ^ 9)
          ((Nat.pow_le_pow_right (by decide) hr9).trans (Nat.pow_le_pow_left hq2 _))
      have hprod : 45 ≤ ∏ j ∈ Finset.Icc 1 r, (q.card ^ (2 * j) - 1) := by
        have h1 := Finset.prod_le_prod_of_subset_of_one_le
          (f := fun j ↦ q.card ^ (2 * j) - 1)
          (show ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 r from fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_Icc]; omega)
          (fun j hj _ ↦ one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega))
        rw [Finset.prod_pair (by decide)] at h1
        have h2a : 3 ≤ q.card ^ 2 - 1 := by
          have : 2 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq2 2; omega
        have h2b : 15 ≤ q.card ^ 4 - 1 := by
          have : 2 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left hq2 4; omega
        exact (Nat.mul_le_mul h2a h2b).trans h1
      have hmul := Nat.mul_le_mul ha hprod
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | D r q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_D, TauCeti.LieTypeIndex.centerOrder_D] at hle
      have hr4 : 4 ≤ r := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 4 (q.card ^ r - 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 4 (q.card ^ r - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have h12 : 12 ≤ r * (r - 1) := by
        have : 3 ≤ r - 1 := by omega
        nlinarith
      have ha : 4096 ≤ q.card ^ (r * (r - 1)) :=
        le_trans (by decide : 4096 ≤ 2 ^ 12)
          ((Nat.pow_le_pow_right (by decide) h12).trans (Nat.pow_le_pow_left hq2 _))
      have hb : 15 ≤ q.card ^ r - 1 := by
        have : 16 ≤ q.card ^ r :=
          le_trans (by decide : 16 ≤ 2 ^ 4)
            ((Nat.pow_le_pow_right (by decide) hr4).trans (Nat.pow_le_pow_left hq2 _))
        omega
      have hc : 1 ≤ ∏ j ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * j) - 1) :=
        Finset.one_le_prod fun j hj ↦
          one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | twistedD r q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_twistedD,
        TauCeti.LieTypeIndex.centerOrder_twistedD] at hle
      have hr4 : 4 ≤ r := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 4 (q.card ^ r + 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 4 (q.card ^ r + 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have h12 : 12 ≤ r * (r - 1) := by
        have : 3 ≤ r - 1 := by omega
        nlinarith
      have ha : 4096 ≤ q.card ^ (r * (r - 1)) :=
        le_trans (by decide : 4096 ≤ 2 ^ 12)
          ((Nat.pow_le_pow_right (by decide) h12).trans (Nat.pow_le_pow_left hq2 _))
      have hb : 17 ≤ q.card ^ r + 1 := by
        have : 16 ≤ q.card ^ r :=
          le_trans (by decide : 16 ≤ 2 ^ 4)
            ((Nat.pow_le_pow_right (by decide) hr4).trans (Nat.pow_le_pow_left hq2 _))
        omega
      have hc : 1 ≤ ∏ j ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * j) - 1) :=
        Finset.one_le_prod fun j hj ↦
          one_le_pow_sub_one_of_two_le hq2 (by rw [Finset.mem_Icc] at hj; omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | E6 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_E6, TauCeti.LieTypeIndex.centerOrder_E6] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 3 (q.card - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 3 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have ha : 2 ^ 36 ≤ q.card ^ 36 := Nat.pow_le_pow_left hq2 36
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
          (q.card ^ 9 - 1) * (q.card ^ 12 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals exact one_le_pow_sub_one_of_two_le hq2 (by decide)
      have hmul := Nat.mul_le_mul ha hb
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | twistedE6 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_twistedE6,
        TauCeti.LieTypeIndex.centerOrder_twistedE6] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 3 (q.card + 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 3 (q.card + 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have ha : 2 ^ 36 ≤ q.card ^ 36 := Nat.pow_le_pow_left hq2 36
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
          (q.card ^ 9 + 1) * (q.card ^ 12 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals first | exact one_le_pow_sub_one_of_two_le hq2 (by decide) | exact Nat.succ_pos _
      have hmul := Nat.mul_le_mul ha hb
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | E7 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_E7, TauCeti.LieTypeIndex.centerOrder_E7] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have hgpos : 0 < Nat.gcd 2 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have ha : 2 ^ 63 ≤ q.card ^ 63 := Nat.pow_le_pow_left hq2 63
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 10 - 1) *
          (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals exact one_le_pow_sub_one_of_two_le hq2 (by decide)
      have hmul := Nat.mul_le_mul ha hb
      exact absurd hle (not_le_of_gt (div_gt_of_le_mul hgpos (by omega)))
    | E8 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_E8, TauCeti.LieTypeIndex.centerOrder_E8,
        Nat.div_one] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have ha : 2 ^ 120 ≤ q.card ^ 120 := Nat.pow_le_pow_left hq2 120
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) *
          (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) * (q.card ^ 30 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals exact one_le_pow_sub_one_of_two_le hq2 (by decide)
      have hmul := Nat.mul_le_mul ha hb
      omega
    | F4 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_F4, TauCeti.LieTypeIndex.centerOrder_F4,
        Nat.div_one] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have ha : 2 ^ 24 ≤ q.card ^ 24 := Nat.pow_le_pow_left hq2 24
      have h1 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 2 by decide)
      have h2 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 6 by decide)
      have h3 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 8 by decide)
      have h4 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 12 by decide)
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals omega
      have hmul := Nat.mul_le_mul ha hb
      have heq : q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
          (q.card ^ 12 - 1) =
          q.card ^ 24 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
            (q.card ^ 12 - 1)) := by ring
      rw [heq] at hle; omega
    | G2 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_G2, TauCeti.LieTypeIndex.centerOrder_G2,
        Nat.div_one] at hle
      have hq3 : 3 ≤ q.card := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have ha : 3 ^ 6 ≤ q.card ^ 6 := Nat.pow_le_pow_left hq3 6
      have hb : 8 ≤ q.card ^ 2 - 1 := by
        have : 3 ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left hq3 2; omega
      have hc : 1 ≤ q.card ^ 6 - 1 := by omega
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      omega
    | trialityD4 q =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_trialityD4,
        TauCeti.LieTypeIndex.centerOrder_trialityD4, Nat.div_one] at hle
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have ha : 2 ^ 12 ≤ q.card ^ 12 := Nat.pow_le_pow_left hq2 12
      have h1 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 2 by decide)
      have h2 := one_le_pow_sub_one_of_two_le hq2 (show 1 ≤ 6 by decide)
      have h3 : 1 ≤ q.card ^ 8 + q.card ^ 4 + 1 := Nat.succ_pos _
      have hb : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 + q.card ^ 4 + 1) := by
        repeat' apply Nat.mul_pos
        all_goals omega
      have hmul := Nat.mul_le_mul ha hb
      have heq : q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
          (q.card ^ 8 + q.card ^ 4 + 1) =
          q.card ^ 12 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 + q.card ^ 4 + 1)) := by ring
      rw [heq] at hle; omega
    | suzuki m =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_suzuki,
        TauCeti.LieTypeIndex.centerOrder_suzuki, Nat.div_one] at hle
      have hm1 : 1 ≤ m := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq8 : 8 ≤ 2 ^ (2 * m + 1) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      set q2 := 2 ^ (2 * m + 1)
      have h1 : 64 ≤ q2 ^ 2 := by nlinarith
      have h2 : 65 ≤ q2 ^ 2 + 1 := by omega
      have h3 : 7 ≤ q2 - 1 := by omega
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      omega
    | reeG2 m =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_reeG2,
        TauCeti.LieTypeIndex.centerOrder_reeG2, Nat.div_one] at hle
      have hm1 : 1 ≤ m := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq27 : 27 ≤ 3 ^ (2 * m + 1) :=
        le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      set q3 := 3 ^ (2 * m + 1)
      have h1 : 27 ^ 3 ≤ q3 ^ 3 := Nat.pow_le_pow_left hq27 3
      have h2 : 1 ≤ q3 ^ 3 + 1 := Nat.succ_pos _
      have h3 : 1 ≤ q3 - 1 := by omega
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      omega
    | reeF4 m =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_reeF4,
        TauCeti.LieTypeIndex.centerOrder_reeF4, Nat.div_one] at hle
      have hm1 : 1 ≤ m := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hq8 : 8 ≤ 2 ^ (2 * m + 1) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      set q2 := 2 ^ (2 * m + 1)
      have h1 : 8 ^ 12 ≤ q2 ^ 12 := Nat.pow_le_pow_left hq8 12
      have h2 : 1 ≤ q2 ^ 6 + 1 := Nat.succ_pos _
      have h3 : 1 ≤ q2 ^ 4 - 1 := one_le_pow_sub_one_of_two_le (by omega) (by decide)
      have h4 : 1 ≤ q2 ^ 3 + 1 := Nat.succ_pos _
      have h5 : 1 ≤ q2 - 1 := by omega
      have hb : 1 ≤ (q2 ^ 6 + 1) * (q2 ^ 4 - 1) * (q2 ^ 3 + 1) * (q2 - 1) := by
        repeat' apply Nat.mul_pos
        all_goals omega
      have hmul := Nat.mul_le_mul h1 hb
      have heq : q2 ^ 12 * (q2 ^ 6 + 1) * (q2 ^ 4 - 1) * (q2 ^ 3 + 1) * (q2 - 1) =
          q2 ^ 12 * ((q2 ^ 6 + 1) * (q2 ^ 4 - 1) * (q2 ^ 3 + 1) * (q2 - 1)) := by ring
      rw [heq] at hle; omega
    | tits =>
      exfalso
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_tits, TauCeti.LieTypeIndex.centerOrder_tits,
        Nat.div_one] at hle
      omega

private lemma natCard_center_sl3_F4 {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 4) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F)) = 3 := by
  classical
  have hcardU : Fintype.card Fˣ = 3 := by rw [Fintype.card_units, hF]
  have hpow3 : ∀ u : Fˣ, (u : F) ^ 3 = 1 := fun u ↦ by
    have h1 : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    rw [hcardU] at h1
    simpa using congrArg Units.val h1
  let f : Fˣ → Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F) := fun u ↦
    ⟨⟨Matrix.scalar (Fin 3) (u : F), by
        change (Matrix.diagonal (fun _ : Fin 3 ↦ (u : F))).det = 1
        rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow3 u]⟩,
      Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨(u : F), hpow3 u, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have h00 := congrFun (congrFun (congrArg (fun x ↦ x.1.1) h) 0) 0
      simp only [f, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
      exact Units.ext h00
    · obtain ⟨z, hz3, hgz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hz3; exact zero_ne_one hz3
      refine ⟨Units.mk0 z hz0, ?_⟩
      ext i j
      change (Matrix.scalar (Fin 3) z) i j = g.1 i j
      rw [hgz]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, hcardU]

private lemma sl3_F4_not_isSLGeometricMaximal {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 4) (M : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F))
    (hcardM : Nat.card M = 4032 ∨ Nat.card M = 3780) :
    ¬ PaperLib.LowDimLinearMaximal.IsSLGeometricMaximal M := by
  rintro (⟨k, hk1, hk3, _, hM⟩ | ⟨m, t, hm1, ht2, hmt, hm1q, _⟩ |
    ⟨r, m, hrp, hm1, hrm, hM⟩ | ⟨n₁, n₂, hn₁, hn₁₂, hn12, _⟩ |
    ⟨q₀, r, hrp, h4, hM⟩ | ⟨r, m, p, e, hrp, hm1, h3, hpp, hrne, he1, h4, hcase⟩ |
    ⟨d, t, hd3, ht2, hdt, _⟩ |
    (⟨m, hm2, h3, _⟩ | ⟨hodd, _⟩ | ⟨q₀, h4, _, hM⟩))
  · rw [hF] at hM; interval_cases k <;> simp at hM <;> omega
  · rw [hF] at hm1q
    have hm_eq : m = 1 := by nlinarith
    have := hm1q hm_eq
    omega
  · rw [hF] at hM
    have hr2 : 2 ≤ r := hrp.two_le
    have : r = 3 ∧ m = 1 := by
      have hrle : r ≤ 3 := by nlinarith
      interval_cases r <;> omega
    rcases this with ⟨rfl, rfl⟩
    simp at hM; omega
  · nlinarith
  · rw [hF] at h4 hM
    have hr2 : 2 ≤ r := hrp.two_le
    have hq₀2 : 2 ≤ q₀ := by
      by_contra hlt
      interval_cases q₀ <;> simp [zero_pow hrp.ne_zero] at h4
    have hq₀_eq : q₀ = 2 ∧ r = 2 := by
      by_cases hq3 : 3 ≤ q₀
      · have : 3 ^ 2 ≤ q₀ ^ r :=
          le_trans (Nat.pow_le_pow_right (by decide) hr2) (Nat.pow_le_pow_left hq3 _)
        omega
      · have hq2 : q₀ = 2 := by omega
        subst hq2
        have hrle : r ≤ 2 := by
          by_contra hgt
          have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact ⟨rfl, by omega⟩
    rcases hq₀_eq with ⟨rfl, rfl⟩
    rw [PaperLib.LowDimLinearMaximal.slOrder_def] at hM
    rcases hcardM with h | h <;> rw [h] at hM <;> exact absurd hM (by decide)
  · rw [hF] at h4
    have hr2 : 2 ≤ r := hrp.two_le
    have hr_eq : r = 3 := by
      by_cases hr3 : r = 3
      · exact hr3
      · have : r = 2 ∨ 4 ≤ r := by omega
        rcases this with rfl | hr4
        · have : 2 ^ m ≠ 3 := by
            cases m with
            | zero => omega
            | succ k =>
              cases k with
              | zero => decide
              | succ j =>
                have : 4 ≤ 2 ^ (j + 2) :=
                  le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
                omega
          omega
        · have : 4 ≤ r ^ m := le_trans hr4 (Nat.le_self_pow (by omega) r)
          omega
    have hp_eq : p = 2 ∧ e = 2 := by
      have hp2 : 2 ≤ p := hpp.two_le
      by_cases hp3 : 3 ≤ p
      · have he2 : 2 ≤ e := by
          by_contra hlt
          have he1' : e = 1 := by omega
          subst he1'
          simp only [pow_one] at h4
          exact absurd (h4 ▸ hpp) (by decide)
        have : 3 ^ 2 ≤ p ^ e :=
          le_trans (Nat.pow_le_pow_right (by decide) he2) (Nat.pow_le_pow_left hp3 _)
        omega
      · have hp2' : p = 2 := by omega
        subst hp2'
        have he_eq : e = 2 := by
          by_contra hne
          rcases (by omega : e = 1 ∨ 3 ≤ e) with rfl | he3
          · simp at h4
          · have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he3
            omega
        exact ⟨rfl, he_eq⟩
    rcases hp_eq with ⟨rfl, rfl⟩
    rcases hcase with ⟨_, hodd_e, _⟩ | ⟨hr2', _⟩
    · exact absurd hodd_e (by decide)
    · omega
  · have : 3 ^ 2 ≤ d ^ t :=
      le_trans (Nat.pow_le_pow_right (by decide) ht2) (Nat.pow_le_pow_left hd3 _)
    omega
  · omega
  · rw [hF] at hodd; exact absurd hodd (by decide)
  · rw [hF] at h4
    have hq₀ : q₀ = 2 := by nlinarith
    subst hq₀
    rw [PaperLib.LowDimLinearMaximal.suOrder_def] at hM
    rcases hcardM with h | h <;> rw [h] at hM <;> exact absurd hM (by decide)

/-- $\mathrm{PSL}_3(4) = A_2(2^2)$ satisfies $18 \le m(\mathrm{PSL}_3(4))$. -/
@[megatheorem_corollary]
theorem minimalProperIndex_psl3_4_ge
    (q : TauCeti.PrimePower) (hp : q.p = 2) (hf : q.exponent = 2)
    (hv : (TauCeti.LieTypeIndex.A 2 q).Valid) :
    18 ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A 2 q, hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.A 2 q, hv⟩
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite i.Group := i.finite_group
  have : IsSimpleGroup i.Group := i.isSimpleGroup_group
  have : Group.IsNonabelianSimple i.Group :=
    i.isNonabelianSimple_iff_not_isCyclicFamily.mpr (by simp [i])
  have hq : q.card = 4 := by rw [TauCeti.PrimePower.card_def, hp, hf]; decide
  have hcard : Nat.card i.Group = 20160 := by
    rw [i.natCard_group_eq_expectedOrder]
    simp only [i, d, TauCeti.CFSGIndex.expectedOrder_lie,
      TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_A,
      TauCeti.LieTypeIndex.centerOrder_A, hq, Finset.prod_Icc_succ_top (by decide : 2 ≤ 3)]
    norm_num
  have hout : 4 < Nat.card (MulAut.OutAut i.Group) := by
    rw [natCard_outAut_eq_expectedOutAutOrder i]
    simp only [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
      expectedLieFieldGraphOrder_def, TauCeti.LieTypeIndex.centerOrder_A, hq, hf]
    decide
  obtain ⟨H, hHlt, hHidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex i.Group
  set m := Group.minimalProperIndex i.Group
  have hfac : 20160 ≤ m.factorial := by
    rw [← hcard]; exact card_le_minimalProperIndex_factorial _
  have hm8 : 8 ≤ m := by
    by_contra hlt
    have hle7 : m ≤ 7 := by omega
    have := Nat.factorial_le hle7
    have h7 : Nat.factorial 7 = 5040 := by decide
    omega
  by_contra hlt18
  have hle17 : m ≤ 17 := by omega
  have h5 : 5 * (m % 5) ≤ m :=
    burnessGuralnick_mod_le_of_minimalProperIndex_of_four_lt_outAut hout (by decide) (by decide)
      (by rw [hcard]; decide) (Or.inl (by omega))
  have h7 : 7 * (m % 7) ≤ m :=
    burnessGuralnick_mod_le_of_minimalProperIndex_of_four_lt_outAut hout (by decide) (by decide)
      (by rw [hcard]; decide) (Or.inl (by omega))
  have hm1516 : m = 15 ∨ m = 16 := by omega
  let dA := TauCeti.TypeALieIndex.ofA 2 q hv
  have hchar : dA.1.characteristic = 2 :=
    (TauCeti.LieTypeIndex.characteristic_A 2 q).trans hp
  have hexp : dA.1.fieldExponent = 2 :=
    (TauCeti.LieTypeIndex.fieldExponent_A 2 q).trans hf
  have : Fact dA.1.characteristic.Prime := ⟨by rw [hchar]; exact Nat.prime_two⟩
  let F := GaloisField dA.1.characteristic dA.1.fieldExponent
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ dA.1.fieldExponent_pos.ne', hchar, hexp]
    decide
  let ePSL : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F ≃* i.Group :=
    TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 2 q hv
  let H' : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) :=
    H.comap ePSL.toMonoidHom
  have hH'lt : H' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hHlt.ne
    rw [eq_top_iff]
    intro g _
    have : ePSL.symm g ∈ H' := htop ▸ Subgroup.mem_top _
    simpa [H'] using this
  have hH'idx : H'.index = m :=
    (Subgroup.index_comap_of_surjective H ePSL.surjective).trans hHidx
  have hH'coat : IsCoatom H' := by
    have hcoatH : IsCoatom H := isCoatom_of_index_eq_minimalProperIndex hHlt hHidx
    refine ⟨hH'lt.ne, fun K hH'K ↦ ?_⟩
    have hHltK : H < K.map ePSL.toMonoidHom := by
      refine lt_of_le_of_ne ?_ ?_
      · intro g hg
        exact ⟨ePSL.symm g, hH'K.le (by simpa [H'] using hg), ePSL.apply_symm_apply g⟩
      · intro heq
        apply hH'K.ne
        ext x
        constructor
        · exact fun hx ↦ hH'K.le hx
        · intro hx
          have : ePSL x ∈ K.map ePSL.toMonoidHom := ⟨x, hx, rfl⟩
          rw [← heq] at this
          exact this
    have hKtop := hcoatH.2 _ hHltK
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp (hKtop ▸ Subgroup.mem_top (ePSL x))
    exact ePSL.injective hyx ▸ hyK
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F)
  let π := QuotientGroup.mk' Z
  let M : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F) := H'.comap π
  have hMcoat : IsCoatom M := by
    refine ⟨fun htop ↦ hH'coat.1 (by
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
      have hxM : x ∈ M := htop ▸ Subgroup.mem_top x
      exact hxM), fun K hMK ↦ ?_⟩
    have hZleK : Z ≤ K := le_trans (fun z hz ↦ by
      change π z ∈ H'
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz]
      exact H'.one_mem) hMK.le
    have hH'ltK : H' < K.map π := by
      refine lt_of_le_of_ne ?_ ?_
      · intro y hy
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
        exact ⟨x, hMK.le hy, rfl⟩
      · intro heq
        apply hMK.ne
        ext x
        constructor
        · exact fun hx ↦ hMK.le hx
        · intro hx
          have : π x ∈ H' := heq ▸ ⟨x, hx, rfl⟩
          exact this
    have htop := hH'coat.2 _ hH'ltK
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (π x))
    have hinv : y⁻¹ * x ∈ Z := by
      have : π (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, hyx, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp this
    have := K.mul_mem hyK (hZleK hinv)
    simpa using this
  have hMidx : M.index = m :=
    (Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective Z)).trans hH'idx
  have hcardPSL : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) = 20160 := by
    rw [Nat.card_congr ePSL.toEquiv, hcard]
  have hcardZ : Nat.card Z = 3 := natCard_center_sl3_F4 hcardF
  have hcardSL : Nat.card (Matrix.SpecialLinearGroup (Fin 3) F) = 60480 := by
    have hlag := Subgroup.card_mul_index Z
    rw [Subgroup.index_eq_card, hcardZ, hcardPSL] at hlag
    omega
  have hcardM : Nat.card M = 4032 ∨ Nat.card M = 3780 := by
    have hlag := Subgroup.card_mul_index M
    rw [hMidx, hcardSL] at hlag
    rcases hm1516 with hm15 | hm16
    · left; rw [hm15] at hlag; omega
    · right; rw [hm16] at hlag; omega
  rcases PaperLib.LowDimLinearMaximal.kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL 3 le_rfl F
      M hMcoat with hgeom | hclassS
  · exact sl3_F4_not_isSLGeometricMaximal hcardF M hcardM hgeom
  · obtain ⟨_, ⟨T, hTnorm, hTsimp, hTnc, hTcent⟩, _, _, _⟩ := hclassS
    let Q := M.map π
    have hQeqH' : Q = H' := Subgroup.map_comap_eq_self (by
      rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z)]; exact le_top)
    have hcardH' : Nat.card H' = 1344 ∨ Nat.card H' = 1260 := by
      have hlag := Subgroup.card_mul_index H'
      rw [hH'idx, hcardPSL] at hlag
      rcases hm1516 with hm15 | hm16
      · left; rw [hm15] at hlag; omega
      · right; rw [hm16] at hlag; omega
    have hcardQ : Nat.card Q = 1344 ∨ Nat.card Q = 1260 := by
      rw [hQeqH']; exact hcardH'
    have : IsSimpleGroup T := hTsimp
    have : Group.IsNonabelianSimple T := @Group.IsNonabelianSimple.mk _ _ hTsimp hTnc
    have : T.Normal := hTnorm
    let conjHom : Q →* MulAut T := MulAut.conjNormal
    have hker : conjHom.ker = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      have hqcent : q ∈ Subgroup.centralizer (T : Set Q) := by
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        have h1 := congrArg Subtype.val (DFunLike.congr_fun hq ⟨t, ht⟩)
        change q * t * q⁻¹ = t at h1
        exact (mul_inv_eq_iff_eq_mul.mp h1).symm
      exact hTcent ▸ hqcent
    have hconj_inj : Function.Injective conjHom := (MonoidHom.ker_eq_bot_iff _).mp hker
    have hQ_dvd_aut : Nat.card Q ∣ Nat.card (MulAut T) := by
      have hrange := Nat.card_congr (MulEquiv.ofBijective conjHom.rangeRestrict
        ⟨fun a b h ↦ hconj_inj (congrArg Subtype.val h), conjHom.rangeRestrict_surjective⟩).toEquiv
      rw [hrange]
      exact Subgroup.card_subgroup_dvd_card conjHom.range
    have hT_dvd_Q : Nat.card T ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card T
    obtain ⟨j, hj, ⟨eT⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple T
    have hTcard : Nat.card T = j.expectedOrder := by
      rw [Nat.card_congr eT.toEquiv, j.natCard_group_eq_expectedOrder]
    have hOutCard : Nat.card (MulAut.OutAut T) = expectedOutAutOrder j := by
      rw [Nat.card_congr (MulAut.OutAut.congr eT).toEquiv,
        natCard_outAut_eq_expectedOutAutOrder j]
    have hfawcett : Nat.card (MulAut.OutAut T) ^ 3 < Nat.card T := by
      rw [hOutCard, hTcard]
      exact expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily j hj
    have hAutEq : Nat.card (MulAut T) = Nat.card T * Nat.card (MulAut.OutAut T) := by
      have hlag := Subgroup.card_mul_index (MulAut.innerAut T)
      rw [Subgroup.index_eq_card] at hlag
      have hinn : Nat.card (MulAut.innerAut T) = Nat.card T := by
        have hker_inn : (MulAut.conj (G := T)).ker = ⊥ := by
          rw [eq_bot_iff]; intro t ht
          have htZ : t ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun s ↦ by
            have h1 := DFunLike.congr_fun ht s
            change t * s * t⁻¹ = s at h1
            exact (mul_inv_eq_iff_eq_mul.mp h1).symm
          exact (Group.IsNonabelianSimple.center_eq_bot (T := T)) ▸ htZ
        have hinj := (MonoidHom.ker_eq_bot_iff _).mp hker_inn
        exact (Nat.card_congr (MulEquiv.ofBijective (MulAut.conj (G := T)).rangeRestrict
          ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
            (MulAut.conj (G := T)).rangeRestrict_surjective⟩).toEquiv).symm
      rw [hinn] at hlag
      exact hlag.symm
    have hQ_le_aut : Nat.card Q ≤ Nat.card T * Nat.card (MulAut.OutAut T) := by
      rw [← hAutEq]
      exact Nat.le_of_dvd Nat.card_pos hQ_dvd_aut
    have hQ3_lt_T4 : Nat.card Q ^ 3 < Nat.card T ^ 4 := by
      have h1 : Nat.card Q ^ 3 ≤ Nat.card T ^ 3 * Nat.card (MulAut.OutAut T) ^ 3 := by
        calc Nat.card Q ^ 3 ≤ (Nat.card T * Nat.card (MulAut.OutAut T)) ^ 3 :=
              Nat.pow_le_pow_left hQ_le_aut 3
          _ = Nat.card T ^ 3 * Nat.card (MulAut.OutAut T) ^ 3 := mul_pow _ _ 3
      have h2 : Nat.card T ^ 3 * Nat.card (MulAut.OutAut T) ^ 3 < Nat.card T ^ 3 * Nat.card T :=
        Nat.mul_lt_mul_of_pos_left hfawcett (pow_pos Nat.card_pos 3)
      have h3 : Nat.card T ^ 3 * Nat.card T = Nat.card T ^ 4 := by ring
      omega
    have hT_le : j.expectedOrder ≤ 1344 := by
      rw [← hTcard]
      have hleQ : Nat.card T ≤ Nat.card Q := Nat.le_of_dvd Nat.card_pos hT_dvd_Q
      omega
    have hT_mem := expectedOrder_mem_of_le_1344 j hj hT_le
    rw [hTcard] at hT_dvd_Q hQ3_lt_T4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT_mem
    rcases hT_mem with h | h | h | h | h | h <;> rw [h] at hT_dvd_Q hQ3_lt_T4 <;>
      rcases hcardQ with hQ | hQ <;> rw [hQ] at hT_dvd_Q hQ3_lt_T4 <;>
      omega

end SmallCasePSL34

end PaperLib.GroupTheory.FiniteSimpleGroup
