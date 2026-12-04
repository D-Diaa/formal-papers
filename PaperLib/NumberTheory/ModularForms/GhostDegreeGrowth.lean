/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Ghost Coefficient Polynomial Degree Growth and Degree-Zero Characterization

This module proves unconditionally under standard Lean axioms the strict monotonicity of the degree
increments `deg g_{n+1} - deg g_n` and the characterization `deg g_n = 0 ↔ s = 0 ∧ n = 1` for
Bergdall–Pollack ghost coefficient polynomials (Liu–Truong–Xiao–Zhao, Proposition 4.11).

## Main definitions

None.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_increment_strictMono`: for `7 ≤ p`,
  `1 ≤ a ≤ p - 4`, and `s < p - 1`, the degree increment sequence
  `n ↦ ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) - (ghostCoeffPoly p a s n).natDegree`
  is strictly increasing on `ℕ`.
* `PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_eq_zero_iff`: under the same
  hypotheses and `1 ≤ n`, `(ghostCoeffPoly p a s n).natDegree = 0 ↔ s = 0 ∧ n = 1`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 4.11.
-/

public section

open ModularForm.GhostSeries
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Arithmetic bounds, `ghostExp` increments, and `kmaxInt` thresholds -/

private lemma ghostBaseWeight_int_eq {p a s : ℕ} (hp : 2 < p) :
    (ghostBaseWeight p a s : ℤ) =
      2 + (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) -
        ((p : ℤ) - 1) * deltaShift p a s := by
  rw [ghostBaseWeight_eq, deltaShift_eq]
  have hmod : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) % ((p : ℤ) - 1) =
      (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) := by
    rw [coe_modSubOne_eq_emod hp, coe_modSubOne_eq_emod hp,
      show (a : ℤ) + 2 * (s : ℤ) = (s : ℤ) + ((a : ℤ) + (s : ℤ)) by ring,
      Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have := Int.emod_def ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) ((p : ℤ) - 1)
  push_cast; linarith

private lemma deltaShift_bounds {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hu := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  rw [deltaShift_eq]
  have : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  exact ⟨Int.ediv_nonneg (by positivity) (by omega), by omega⟩

private lemma modSubOne_add_cases {p a s : ℕ} (hp : 7 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) else (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
  rw [coe_modSubOne_eq_emod (by omega)]
  split_ifs with hlt
  · exact Int.emod_eq_of_lt (by positivity) (by omega)
  · conv_lhs =>
      rw [show (a : ℤ) + (s : ℤ) = ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + ((p : ℤ) - 1) by ring]
    rw [Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma urShift_bounds {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    0 ≤ urShift1 p a s ∧ urShift1 p a s + 3 ≤ urShift2 p a s ∧
      urShift2 p a s ≤ urShift1 p a s + (p : ℤ) - 2 ∧ urShift2 p a s ≤ (p : ℤ) + 1 ∧
      urShift1 p a s + urShift2 p a s =
        (ghostBaseWeight p a s : ℤ) - 2 + ((p : ℤ) + 1) * deltaShift p a s + 2 := by
  have hdb := deltaShift_bounds (a := a) (by omega) hs
  have hu := modSubOne_add_cases hp ha2 hs
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)
  have : ((p : ℤ) + 1) * deltaShift p a s =
      ((p : ℤ) - 1) * deltaShift p a s + 2 * deltaShift p a s := by ring
  rw [urShift1_eq, urShift2_eq]
  split_ifs with h <;> simp only [h, ↓reduceIte] at hu <;> omega

private lemma unramifiedClassicalRank_nonneg {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb : ℕ) : 0 ≤ unramifiedClassicalRank p a s kb := by
  obtain ⟨_, ht12, _, ht2_le, _⟩ := urShift_bounds hp ha1 ha2 hs
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((kb : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((kb : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

private lemma ghostExp_succ_sub {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n kb : ℕ) :
    ((ghostExp p a s (n + 1) kb : ℤ) - (ghostExp p a s n kb : ℤ)) =
      (if unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (kb : ℤ)
        then (1 : ℤ) else 0) -
      (if (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
          (n : ℤ) < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb
        then (1 : ℤ) else 0) := by
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs kb
  rw [ghostExp_eq, ghostExp_eq]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_one]
    split_ifs <;> omega
  · simp only [Nat.succ_ne_zero, ↓reduceIte, hn0, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega

private def kmaxInt (p a s : ℕ) (m : ℤ) : ℤ :=
  if m % 2 = 0 then (((p + 1) / 2 : ℕ) : ℤ) * m + urShift1 p a s - 1
  else (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) + urShift2 p a s - 1

private lemma kmaxInt_even {p a s : ℕ} {m : ℤ} (h : m % 2 = 0) :
    kmaxInt p a s m = (((p + 1) / 2 : ℕ) : ℤ) * m + urShift1 p a s - 1 := by
  simp [kmaxInt, h]

private lemma kmaxInt_odd {p a s : ℕ} {m : ℤ} (h : m % 2 ≠ 0) :
    kmaxInt p a s m = (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) + urShift2 p a s - 1 := by
  simp [kmaxInt, h]

private lemma ur_sum_le_iff_kmaxInt {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb m : ℤ) :
    ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ m) ↔
      kb ≤ kmaxInt p a s m := by
  obtain ⟨_, ht12, ht21, _, _⟩ := urShift_bounds hp7 ha1 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set h : ℤ := (((p + 1) / 2 : ℕ) : ℤ)
  set Q : ℤ := (p : ℤ) + 1
  have h2h : 2 * h = Q := by dsimp [h, Q]; omega
  have hQ : 0 < Q := by omega
  set a1 : ℤ := (kb - urShift1 p a s) / Q
  set a2 : ℤ := (kb - urShift2 p a s) / Q
  have ha2_le_a1 : a2 ≤ a1 := Int.ediv_le_ediv hQ (by omega)
  have ha1_sub : a1 - 1 ≤ a2 := by
    rw [show a1 - 1 = (kb - urShift1 p a s - Q) / Q by
      rw [show kb - urShift1 p a s - Q = kb - urShift1 p a s + (-1) * Q by ring,
        Int.add_mul_ediv_right _ _ hQ.ne']
      ring]
    exact Int.ediv_le_ediv hQ (by omega)
  have hed_lt : ∀ t q : ℤ, (kb - t) / Q < q ↔ kb ≤ q * Q + t - 1 := fun t q ↦
    ⟨fun hlt ↦ by
        have := Int.emod_def (kb - t) Q
        have := Int.emod_lt_of_pos (kb - t) hQ
        nlinarith,
     fun hle ↦ Int.ediv_lt_of_lt_mul hQ (by linarith)⟩
  set q : ℤ := m / 2
  by_cases hev : m % 2 = 0
  · rw [kmaxInt_even hev, show (((p + 1) / 2 : ℕ) : ℤ) * m = q * Q by
        calc
          h * m = q * (2 * h) := by rw [show m = 2 * q by omega]; ring
          _ = q * Q := by rw [h2h],
      show a1 + a2 + 2 ≤ m ↔ a1 < q by omega]
    exact hed_lt (urShift1 p a s) q
  · rw [kmaxInt_odd hev, show (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) = q * Q by
        calc
          h * (m - 1) = q * (2 * h) := by rw [show m = 2 * q + 1 by omega]; ring
          _ = q * Q := by rw [h2h],
      show a1 + a2 + 2 ≤ m ↔ a2 < q by omega]
    exact hed_lt (urShift2 p a s) q

private lemma im_cond_iff_mul_p {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (kb : ℤ) :
    ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s -
        ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔
      kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * kb := by
  obtain ⟨_, _, _, _, htsum⟩ := urShift_bounds hp7 ha1 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set h : ℤ := (((p + 1) / 2 : ℕ) : ℤ)
  have hp_eq : (p : ℤ) = 2 * h - 1 := by dsimp [h]; omega
  rw [show ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s - ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔ ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ 2 * kb - 2 * deltaShift p a s - (n : ℤ) + 1) by
      omega, ur_sum_le_iff_kmaxInt hp7 ha1 ha2 hs]
  by_cases hn_ev : (n : ℤ) % 2 = 0
  · rw [kmaxInt_even hn_ev, kmaxInt_odd (by omega)]
    change kb ≤ h * _ + urShift2 p a s - 1 ↔ h * (n : ℤ) + urShift1 p a s - 1 - _ ≤ _
    rw [hp_eq] at htsum ⊢
    constructor <;> intro H <;> linarith
  · rw [kmaxInt_odd hn_ev, kmaxInt_even (by omega)]
    change kb ≤ h * _ + urShift1 p a s - 1 ↔ h * ((n : ℤ) - 1) + urShift2 p a s - 1 - _ ≤ _
    rw [hp_eq] at htsum ⊢
    constructor <;> intro H <;> linarith

private lemma kmaxInt_bounds {p a s : ℕ} (hp7 : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n : ℕ) :
    -((p : ℤ) - 1) ≤ kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ∧
      kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤
        (p : ℤ) * ((n : ℤ) + deltaShift p a s) ∧
      kmaxInt p a s (n : ℤ) < (ghostSupportBound p n : ℤ) ∧
      (n : ℤ) + deltaShift p a s - 1 ≤ kmaxInt p a s (n : ℤ) := by
  have hdb := deltaShift_bounds (a := a) (by omega) hs
  obtain ⟨_, ht12, _, ht2_le, htsum⟩ := urShift_bounds hp7 ha1 ha2 hs
  have hu := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + (s : ℤ))
  have ht1 : deltaShift p a s ≤ urShift1 p a s ∧ urShift1 p a s ≤ (p : ℤ) - 1 + deltaShift p a s :=
    by rw [urShift1_eq]; split_ifs <;> omega
  have ht2 : deltaShift p a s + 1 ≤ urShift2 p a s ∧ urShift2 p a s ≤ (p : ℤ) + deltaShift p a s :=
    by rw [urShift2_eq]; split_ifs <;> omega
  have hh : 4 ≤ (((p + 1) / 2 : ℕ) : ℤ) ∧ (((p + 1) / 2 : ℕ) : ℤ) ≤ (p : ℤ) := by omega
  rw [show (ghostSupportBound p n : ℤ) = ((p : ℤ) + 1) * ((n : ℤ) + 2) by
    rw [ghostSupportBound_eq]; push_cast; ring]
  by_cases hn_ev : (n : ℤ) % 2 = 0
  · rw [kmaxInt_even hn_ev]; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [kmaxInt_odd hn_ev]
    have : 1 ≤ (n : ℤ) := by omega
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 2. `ipSet` and `imSet` interval identities and degree increment formula -/

private def ipSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ kb)

private def imSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
      (n : ℤ) < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb)

private lemma natDegree_succ_sub_eq_card_sub {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) :
    ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) - (ghostCoeffPoly p a s n).natDegree =
      ((ipSet p a s n).card : ℤ) - ((imSet p a s n).card : ℤ) := by
  have hsub_rng : Finset.range (ghostSupportBound p n) ⊆
      Finset.range (ghostSupportBound p (n + 1)) := fun kb hkb ↦ by
    rw [Finset.mem_range, ghostSupportBound_eq] at hkb ⊢; nlinarith
  rw [natDegree_ghostCoeffPoly, natDegree_ghostCoeffPoly, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_subset hsub_rng fun kb _ hnot ↦ by
      have hge : ghostSupportBound p n ≤ kb := by
        by_contra hlt
        exact hnot (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
      rw [ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs hge, Nat.cast_zero],
    ← Finset.sum_sub_distrib]
  set R := Finset.range (ghostSupportBound p (n + 1))
  have hrw :
      ∑ kb ∈ R, ((ghostExp p a s (n + 1) kb : ℤ) - (ghostExp p a s n kb : ℤ)) =
        ∑ kb ∈ R,
          ((if unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (kb : ℤ)
              then (1 : ℤ) else 0) -
           (if (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
                (n : ℤ) <
                  2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb
              then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl fun kb _ ↦ ghostExp_succ_sub hp ha1 ha2 hs n kb
  rw [hrw, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

private lemma int_le_mul_iff_ediv_le {p : ℕ} (hp : 0 < p) (L kb : ℤ) :
    L ≤ (p : ℤ) * kb ↔ (L + (p : ℤ) - 1) / (p : ℤ) ≤ kb := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hdef := Int.emod_def (L + (p : ℤ) - 1) (p : ℤ)
  have hr0 : 0 ≤ (L + (p : ℤ) - 1) % (p : ℤ) := Int.emod_nonneg _ hp_pos.ne'
  have hr1 : (L + (p : ℤ) - 1) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos
  constructor <;> intro H <;> nlinarith

private lemma ipSet_eq_Ico {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n : ℕ) :
    ipSet p a s n =
      Finset.Ico ((n : ℤ) + deltaShift p a s).toNat (kmaxInt p a s (n : ℤ) + 1).toNat ∧
      ((ipSet p a s n).card : ℤ) = kmaxInt p a s (n : ℤ) + 1 - ((n : ℤ) + deltaShift p a s) := by
  have hdb := deltaShift_bounds (a := a) (by omega) hs
  have hkb := kmaxInt_bounds hp ha1 ha2 hs n
  have hbound_le : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
    rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
  have heq : ipSet p a s n =
      Finset.Ico ((n : ℤ) + deltaShift p a s).toNat (kmaxInt p a s (n : ℤ) + 1).toNat := by
    ext kb
    simp only [ipSet, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      unramifiedClassicalRank_eq, ur_sum_le_iff_kmaxInt hp ha1 ha2 hs]
    constructor
    · rintro ⟨_, hle, hge⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega, by omega⟩
  refine ⟨heq, ?_⟩
  rw [heq, Nat.card_Ico]
  omega

private lemma imSet_eq_Ico {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n : ℕ) :
    let L : ℤ := kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2)
    imSet p a s n =
      Finset.Ico ((L + (p : ℤ) - 1) / (p : ℤ)).toNat ((n : ℤ) + deltaShift p a s).toNat ∧
      ((imSet p a s n).card : ℤ) =
        ((n : ℤ) + deltaShift p a s) - (L + (p : ℤ) - 1) / (p : ℤ) := by
  intro L
  have hdb := deltaShift_bounds (a := a) (by omega) hs
  have hkb := kmaxInt_bounds hp ha1 ha2 hs n
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  set q : ℤ := (L + (p : ℤ) - 1) / (p : ℤ)
  have hq_nn : 0 ≤ q := Int.ediv_nonneg (by dsimp [L]; omega) hp_pos.le
  have hq_le : q ≤ (n : ℤ) + deltaShift p a s := by
    dsimp [q]
    have hdef := Int.emod_def (L + (p : ℤ) - 1) (p : ℤ)
    have hr0 : 0 ≤ (L + (p : ℤ) - 1) % (p : ℤ) := Int.emod_nonneg _ hp_pos.ne'
    have _hL_le : L ≤ (p : ℤ) * ((n : ℤ) + deltaShift p a s) := hkb.2.1
    nlinarith
  have heq : imSet p a s n = Finset.Ico q.toNat ((n : ℤ) + deltaShift p a s).toNat := by
    ext kb
    simp only [imSet, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      unramifiedClassicalRank_eq, im_cond_iff_mul_p hp ha1 ha2 hs,
      int_le_mul_iff_ediv_le (by omega : 0 < p)]
    change (_ ∧ (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧ q ≤ (kb : ℤ)) ↔ _
    constructor
    · rintro ⟨_, hlt, hge⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      have hsb : (n : ℤ) + deltaShift p a s ≤ (ghostSupportBound p (n + 1) : ℤ) := by
        rw [ghostSupportBound_eq]; push_cast; nlinarith
      exact ⟨by omega, by omega, by omega⟩
  refine ⟨heq, ?_⟩
  rw [heq, Nat.card_Ico]
  omega

/-! ### 3. Degree increment monotonicity and degree-zero characterization -/

/-- **Degree increment monotonicity** (Liu–Truong–Xiao–Zhao, Proposition 4.11(1), proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, and `s < p - 1`,
`n ↦ (ghostCoeffPoly p a s (n + 1)).natDegree - (ghostCoeffPoly p a s n).natDegree` is strictly
increasing on `ℕ`. -/
theorem ghostCoeffPoly_natDegree_increment_strictMono
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    StrictMono fun n : ℕ ↦
      ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) - (ghostCoeffPoly p a s n).natDegree := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2 : 2 * (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
  obtain ⟨_, ht12, _, _, _⟩ := urShift_bounds hp ha1 ha2 hs
  have hk_step : 3 ≤ kmaxInt p a s ((n : ℤ) + 1) - kmaxInt p a s (n : ℤ) := by
    by_cases hn : (n : ℤ) % 2 = 0
    · rw [kmaxInt_even hn, kmaxInt_odd (by omega)]
      linarith
    · rw [kmaxInt_odd hn, kmaxInt_even (by omega)]
      have _hmul : (((p + 1) / 2 : ℕ) : ℤ) * ((n : ℤ) + 1) -
          (((p + 1) / 2 : ℕ) : ℤ) * ((n : ℤ) - 1) = (p : ℤ) + 1 := by
        linear_combination h2
      linarith
  have hQ_mono :
      (kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) + (p : ℤ) - 1) / (p : ℤ) ≤
        (kmaxInt p a s ((n : ℤ) + 1) - ((ghostBaseWeight p a s : ℤ) - 2) + (p : ℤ) - 1) /
          (p : ℤ) :=
    Int.ediv_le_ediv (by omega) (by linarith)
  have hn := natDegree_succ_sub_eq_card_sub hp ha1 ha2 hs n
  have hn1 := natDegree_succ_sub_eq_card_sub hp ha1 ha2 hs (n + 1)
  have hip_n := (ipSet_eq_Ico hp ha1 ha2 hs n).2
  have him_n := (imSet_eq_Ico hp ha1 ha2 hs n).2
  have hip_n1 := (ipSet_eq_Ico hp ha1 ha2 hs (n + 1)).2
  have him_n1 := (imSet_eq_Ico hp ha1 ha2 hs (n + 1)).2
  rw [Nat.cast_add, Nat.cast_one] at hip_n1 him_n1
  have hgoal :
      ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) - (ghostCoeffPoly p a s n).natDegree <
        ((ghostCoeffPoly p a s (n + 1 + 1)).natDegree : ℤ) -
          (ghostCoeffPoly p a s (n + 1)).natDegree := by
    linarith
  exact hgoal

/-- **Degree-zero characterization** (Liu–Truong–Xiao–Zhao, Proposition 4.11(2), proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and
`1 ≤ n`, `(ghostCoeffPoly p a s n).natDegree = 0 ↔ s = 0 ∧ n = 1`. -/
theorem ghostCoeffPoly_natDegree_eq_zero_iff
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n : ℕ) (hn : 1 ≤ n) :
    (ghostCoeffPoly p a s n).natDegree = 0 ↔ s = 0 ∧ n = 1 := by
  have hdb := deltaShift_bounds (a := a) (by omega) hs
  have hu := modSubOne_add_cases hp ha2 hs
  have hd0 := natDegree_succ_sub_eq_card_sub hp ha1 ha2 hs 0
  rw [ghostCoeffPoly_zero, Polynomial.natDegree_one, Nat.cast_zero, sub_zero, zero_add] at hd0
  have hip0 := (ipSet_eq_Ico hp ha1 ha2 hs 0).2
  have him0 := (imSet_eq_Ico hp ha1 ha2 hs 0).2
  rw [Nat.cast_zero, zero_add] at hip0 him0
  have him0_le : ((imSet p a s 0).card : ℤ) ≤ deltaShift p a s := by
    have hq_nn :
        0 ≤ (kmaxInt p a s 0 - ((ghostBaseWeight p a s : ℤ) - 2) + (p : ℤ) - 1) / (p : ℤ) :=
      Int.ediv_nonneg (by have := (kmaxInt_bounds hp ha1 ha2 hs 0).1; simpa using this) (by omega)
    linarith [him0, hq_nn]
  have hk0 : kmaxInt p a s 0 = urShift1 p a s - 1 := by
    rw [kmaxInt_even (by simp)]; simp
  have hdeg1_eq0 : s = 0 → (ghostCoeffPoly p a s 1).natDegree = 0 := by
    rintro rfl
    have has : a + 0 < p - 1 := by omega
    have hu0 : (modSubOne p ((a : ℤ) + (0 : ℕ)) : ℤ) = (a : ℤ) := by
      rw [hu, ite_eq_left_iff.mpr (fun h ↦ absurd has h)]; simp
    have hd_zero : deltaShift p a 0 = 0 := by
      rw [deltaShift_eq, hu0, Nat.cast_zero, zero_add]
      exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)
    have ht1_zero : urShift1 p a 0 = 0 := by
      rw [urShift1_eq, ite_eq_left_iff.mpr (fun h ↦ absurd has h), hd_zero]; simp
    have him0_zero : ((imSet p a 0 0).card : ℤ) = 0 := by
      have _hcard_nn : (0 : ℤ) ≤ ((imSet p a 0 0).card : ℤ) := Nat.cast_nonneg _
      omega
    have hip0_zero : ((ipSet p a 0 0).card : ℤ) = 0 := by
      rw [hip0, hk0, ht1_zero, hd_zero]; ring
    have hd_val : ((ghostCoeffPoly p a 0 1).natDegree : ℤ) = 0 := by
      rw [hd0, hip0_zero, him0_zero, sub_self]
    exact Int.ofNat.inj hd_val
  have hdeg1_pos : 1 ≤ s → 1 ≤ ((ghostCoeffPoly p a s 1).natDegree : ℤ) := by
    intro hs1
    by_cases has : a + s < p - 1
    · have hu_lt : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) := by
        rw [hu, ite_eq_left_iff.mpr (fun h ↦ absurd has h)]
      have ht1_lt : urShift1 p a s = (s : ℤ) + deltaShift p a s := by
        rw [urShift1_eq, ite_eq_left_iff.mpr (fun h ↦ absurd has h)]
      have _hip_eq : ((ipSet p a s 0).card : ℤ) = (s : ℤ) := by
        rw [hip0, hk0, ht1_lt]; ring
      rcases (by omega : deltaShift p a s = 0 ∨ deltaShift p a s = 1) with hd_z | hd_o
      · linarith
      · have hs2 : 2 ≤ s := by
          by_contra hlt
          have hs_eq : s = 1 := by omega
          have h0 : deltaShift p a s = 0 := by
            rw [deltaShift_eq, hu_lt, hs_eq]
            exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)
          omega
        linarith
    · have hu_ge : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
        rw [hu, ite_eq_right_iff.mpr (fun h ↦ absurd h has)]
      have ht1_ge : urShift1 p a s =
          (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) + deltaShift p a s + 1 := by
        rw [urShift1_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h has), hu_ge]
      have _hip_eq : ((ipSet p a s 0).card : ℤ) = (a : ℤ) + (s : ℤ) + 2 - (p : ℤ) := by
        rw [hip0, hk0, ht1_ge]; ring
      by_cases has_eq : a + s = p - 1
      · have hd_z : deltaShift p a s = 0 := by
          rw [deltaShift_eq, hu_ge, show (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) = 0 by omega, add_zero]
          exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)
        linarith
      · have hge_p : p ≤ a + s := by omega
        linarith
  have hstrict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hinc_ge : ∀ m : ℕ,
      (m : ℤ) ≤ ((ghostCoeffPoly p a s (m + 1)).natDegree : ℤ) -
        (ghostCoeffPoly p a s m).natDegree := by
    intro m
    induction m with
    | zero =>
      rw [ghostCoeffPoly_zero, Polynomial.natDegree_one, Nat.cast_zero, sub_zero, zero_add]
      exact Nat.cast_nonneg _
    | succ k ih =>
      have hlt := hstrict (Nat.lt_succ_self k)
      dsimp only at hlt ih ⊢
      push_cast at ih ⊢
      linarith
  have hdeg_pos_of_two_le : ∀ m : ℕ, 2 ≤ m → 1 ≤ ((ghostCoeffPoly p a s m).natDegree : ℤ) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
    have hstep := hinc_ge (k + 1)
    have _hnn : (0 : ℤ) ≤ ((ghostCoeffPoly p a s (k + 1)).natDegree : ℤ) := Nat.cast_nonneg _
    push_cast at hstep
    linarith
  constructor
  · intro hdeg0
    have hn1 : n = 1 := by
      by_contra hne
      have h2 : 2 ≤ n := by omega
      have hpos := hdeg_pos_of_two_le n h2
      omega
    subst hn1
    refine ⟨?_, rfl⟩
    by_contra hs0
    have hpos := hdeg1_pos (Nat.pos_of_ne_zero hs0)
    omega
  · rintro ⟨rfl, rfl⟩
    exact hdeg1_eq0 rfl

/-! ### 4. Non-degeneracy witnesses -/

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    StrictMono fun n : ℕ ↦
      ((ghostCoeffPoly 7 2 0 (n + 1)).natDegree : ℤ) - (ghostCoeffPoly 7 2 0 n).natDegree := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostCoeffPoly_natDegree_increment_strictMono 7 (by decide) (by decide) (by decide)
    (by decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (ghostCoeffPoly 7 2 0 1).natDegree = 0 ∧ (ghostCoeffPoly 7 2 0 2).natDegree ≠ 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · exact (ghostCoeffPoly_natDegree_eq_zero_iff 7 (a := 2) (s := 0) (by decide) (by decide)
      (by decide) (by decide) 1 le_rfl).mpr ⟨rfl, rfl⟩
  · intro h0
    have h := (ghostCoeffPoly_natDegree_eq_zero_iff 7 (a := 2) (s := 0) (by decide) (by decide)
      (by decide) (by decide) 2 (by decide)).mp h0
    omega

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    StrictMono fun n : ℕ ↦
      ((ghostCoeffPoly 7 2 4 (n + 1)).natDegree : ℤ) - (ghostCoeffPoly 7 2 4 n).natDegree := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostCoeffPoly_natDegree_increment_strictMono 7 (by decide) (by decide) (by decide)
    (by decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (ghostCoeffPoly 7 2 4 1).natDegree ≠ 0 := by
  intro h7 h0
  exact absurd ((@ghostCoeffPoly_natDegree_eq_zero_iff 7 h7 2 4 (by decide) (by decide) (by decide)
    (by decide) 1 le_rfl).mp h0) (by decide)

end PaperLib.ModularForm.GhostSeries
