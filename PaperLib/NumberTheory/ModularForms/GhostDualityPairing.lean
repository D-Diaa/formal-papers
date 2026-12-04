/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Ghost Series Atkin–Lehner Slope Pairing and Punctured Valuation Duality

This module proves unconditionally under standard Lean axioms the Atkin–Lehner slope pairing for
non-congruent classical weights and the punctured ghost valuation duality at classical weights
`k_0 = k_ε + (p - 1) k_•` (Propositions 4.18 and 5.14 of Liu–Truong–Xiao–Zhao).

## Main definitions

This module introduces no new public definitions; it proves theorems on the canonical carriers
`ModularForm.GhostSeries.ghostClassicalSlope`, `ModularForm.GhostSeries.iwahoriClassicalRank`,
`ModularForm.GhostSeries.ghostHatFactor`, `ModularForm.GhostSeries.unramifiedClassicalRank`,
`ModularForm.GhostSeries.newClassicalRank`, and `ModularForm.GhostSeries.padicNormAddVal`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostAtkinLehnerPairing`: for `7 ≤ p`, `1 ≤ a ≤ p - 4`,
  `s < p - 1`, `2 ≤ k_0` not congruent to `ghostBaseWeight p a s` modulo `p - 1`, and
  `i < (iwahoriClassicalRank p a s k_0).toNat`, the `i`-th classical ghost slope for `s` and the
  `(d - 1 - i)`-th classical ghost slope for `s_2 = {k_0 - 2 - a - s}` sum to `k_0 - 1`.
* `PaperLib.ModularForm.GhostSeries.ghostPuncturedDuality`: for `7 ≤ p`, `1 ≤ a ≤ p - 4`,
  `s < p - 1`, and `2 ℓ ≤ newClassicalRank p a s k_bullet`, the difference of `p`-adic valuations
  of the punctured ghost polynomials `g_{d^Iw - d^ur - ℓ, \hat k_•}(w_{k_0})` and
  `g_{d^ur + ℓ, \hat k_•}(w_{k_0})` equals `(k_0 - 2) * (d^new / 2 - ℓ)`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Propositions 4.18 and 5.14.
-/

public section

open ModularForm.GhostSeries Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. `p`-adic weight-difference valuations and `p`-scaling cancellation -/

private noncomputable def intVal (p : ℕ) [Fact p.Prime] (x : ℤ) : ℝ :=
  1 + (padicNormAddVal p ℚ_[p] (x : ℚ_[p])).untop₀

private lemma intVal_neg {p : ℕ} [Fact p.Prime] (x : ℤ) : intVal p (-x) = intVal p x := by
  unfold intVal; congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : (x : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hx',
      padicNormAddVal_apply_of_ne_zero (show ((-x : ℤ) : ℚ_[p]) ≠
        0 by simpa using neg_ne_zero.mpr hx')]
    simp

private lemma intVal_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {x : ℤ}
    (hx : x ≠ 0) (hndvd : ¬ (p : ℤ) ∣ x) : intVal p x = 1 := by
  unfold intVal; have hx' : (x : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hx
  rw [padicNormAddVal_apply_of_ne_zero hx', show ‖(x : ℚ_[p])‖ = 1 by
    rw [Padic.norm_eq_zpow_neg_valuation hx', Padic.valuation_intCast,
      padicValInt.eq_zero_of_not_dvd hndvd]; simp, Real.log_one]; simp

private lemma intVal_mul_p {p : ℕ} [hp : Fact p.Prime] {y : ℤ} (hy : y ≠ 0) :
    intVal p ((p : ℤ) * y) = 1 + intVal p y := by
  unfold intVal
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.out.one_lt)).ne'
  have hy' : (y : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hpy' : (((p : ℤ) * y : ℤ) : ℚ_[p]) ≠ 0 := by
    push_cast; exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero) hy'
  rw [padicNormAddVal_apply_of_ne_zero hpy', padicNormAddVal_apply_of_ne_zero hy',
    WithTop.untop₀_coe, WithTop.untop₀_coe,
    show ‖(((p : ℤ) * y : ℤ) : ℚ_[p])‖ = (p : ℝ)⁻¹ * ‖(y : ℚ_[p])‖ by
      push_cast; rw [norm_mul, Padic.norm_p],
    Real.log_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (norm_pos_iff.mpr hy').ne', Real.log_inv]
  field_simp [hlogp]; ring

private lemma padicNormAddVal_weightPoint_sub {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k₂ : ℤ_[p]) : ℚ_[p]))).untop₀ =
      intVal p (k₂ - k₁) := by
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.out.one_lt)).ne'
  have hsub_ne : ((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k₂ : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (weightPoint_injective hp2 (PadicInt.coe_inj.mp h))
  have hk_ne : ((k₁ - k₂ : ℤ) : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [← intVal_neg, neg_sub]; unfold intVal
  rw [padicNormAddVal_apply_of_ne_zero hsub_ne, padicNormAddVal_apply_of_ne_zero hk_ne,
    WithTop.untop₀_coe, WithTop.untop₀_coe, norm_weightPoint_sub_eq hp2 k₁ k₂,
    Real.log_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (norm_pos_iff.mpr hk_ne).ne', Real.log_inv]
  field_simp [hlogp]; ring

private lemma sum_intVal_sub_p_scaling {p : ℕ} [hp : Fact p.Prime]
    {U_big U_small : Finset ℤ} (h0_big : (0 : ℤ) ∉ U_big) (h0_small : (0 : ℤ) ∉ U_small)
    (himg : U_small.image ((p : ℤ) * ·) = U_big.filter (fun x ↦ (p : ℤ) ∣ x)) :
    (∑ x ∈ U_big, intVal p x) - (∑ y ∈ U_small, intVal p y) = (U_big.card : ℝ) := by
  have hinj : Function.Injective (fun y : ℤ ↦ (p : ℤ) * y) :=
    mul_right_injective₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  rw [← Finset.sum_filter_add_sum_filter_not U_big (fun x ↦ (p : ℤ) ∣ x), ← himg,
    Finset.sum_image (fun a _ b _ h ↦ hinj h),
    Finset.sum_congr rfl fun y hy ↦ intVal_mul_p (fun h ↦ h0_small (h ▸ hy)),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_congr rfl fun x hx ↦ intVal_eq_one_of_not_dvd
      (fun h ↦ h0_big (h ▸ (Finset.mem_filter.mp hx).1)) (Finset.mem_filter.mp hx).2,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcr : (U_small.card : ℝ) + ((U_big.filter (fun x ↦ ¬ (p : ℤ) ∣ x)).card : ℝ) =
      (U_big.card : ℝ) := by
    exact_mod_cast (show U_small.card + (U_big.filter (fun x ↦ ¬ (p : ℤ) ∣ x)).card = U_big.card by
      rw [← Finset.card_image_of_injective U_small hinj, himg]
      simpa using Finset.sum_filter_add_sum_filter_not U_big (fun x ↦ (p : ℤ) ∣ x)
        (fun _ ↦ (1 : ℕ)))
  linarith

/-! ### 2. `ghostExp` increments, `kmaxInt`, and weight/rank arithmetic -/

private lemma ghostBaseWeight_int_eq {p a s : ℕ} (hp : 2 < p) :
    (ghostBaseWeight p a s : ℤ) =
      2 + (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) - ((p : ℤ) - 1) * deltaShift p a s := by
  rw [ghostBaseWeight_eq, deltaShift_eq]
  have hmod : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) % ((p : ℤ) - 1) =
      (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) := by
    rw [coe_modSubOne_eq_emod hp, coe_modSubOne_eq_emod hp,
      show (a : ℤ) + 2 * (s : ℤ) = (s : ℤ) + ((a : ℤ) + (s : ℤ)) by ring,
      Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have := Int.emod_def ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) ((p : ℤ) - 1)
  push_cast; linarith

private lemma ghostWeight_int_eq {p a s kb : ℕ} (hp : 2 < p) :
    (ghostWeight p a s kb : ℤ) = 2 + (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) +
      ((p : ℤ) - 1) * ((kb : ℤ) - deltaShift p a s) := by
  rw [ghostWeight_eq]; push_cast
  rw [show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega, ghostBaseWeight_int_eq hp]; ring

private lemma deltaShift_bounds {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hu := modSubOne_lt hp ((a : ℤ) + (s : ℤ)); rw [deltaShift_eq]
  have : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  exact ⟨Int.ediv_nonneg (by positivity) (by omega), by omega⟩

private lemma modSubOne_add_cases {p a s : ℕ} (hp : 7 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) else (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
  rw [coe_modSubOne_eq_emod (by omega)]; split_ifs with hlt
  · exact Int.emod_eq_of_lt (by positivity) (by omega)
  · conv_lhs => rw [show (a : ℤ) + (s : ℤ) =
      ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + ((p : ℤ) - 1) by ring]
    rw [Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma urShift_bounds {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    0 ≤ urShift1 p a s ∧ urShift1 p a s < urShift2 p a s ∧
      urShift2 p a s < urShift1 p a s + ((p : ℤ) + 1) ∧ urShift2 p a s ≤ (p : ℤ) + 1 ∧
      urShift1 p a s + urShift2 p a s =
        (ghostBaseWeight p a s : ℤ) - 2 + ((p : ℤ) + 1) * deltaShift p a s + 2 := by
  have hdb := deltaShift_bounds (a := a) (by omega) hs; have hu := modSubOne_add_cases hp ha2 hs
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)
  have : ((p : ℤ) + 1) * deltaShift p a s =
      ((p : ℤ) - 1) * deltaShift p a s + 2 * deltaShift p a s := by ring
  rw [urShift1_eq, urShift2_eq]; split_ifs with h <;> simp only [h, ↓reduceIte] at hu <;> omega

private lemma unramifiedClassicalRank_nonneg {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb : ℕ) : 0 ≤ unramifiedClassicalRank p a s kb := by
  obtain ⟨_, ht12, _, ht2_le, _⟩ := urShift_bounds hp ha1 ha2 hs; rw [unramifiedClassicalRank_eq]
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
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs kb; rw [ghostExp_eq, ghostExp_eq]
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_one]
    split_ifs <;> omega
  · simp only [Nat.succ_ne_zero, ↓reduceIte, hn0, Nat.cast_add, Nat.cast_one]; split_ifs <;> omega

private def kmaxInt (p a s : ℕ) (m : ℤ) : ℤ :=
  if m % 2 = 0 then (((p + 1) / 2 : ℕ) : ℤ) * m + urShift1 p a s - 1
  else (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) + urShift2 p a s - 1

private lemma kmaxInt_even {p a s : ℕ} {m : ℤ} (h : m % 2 = 0) :
    kmaxInt p a s m = (((p + 1) / 2 : ℕ) : ℤ) * m + urShift1 p a s - 1 := by simp [kmaxInt, h]

private lemma kmaxInt_odd {p a s : ℕ} {m : ℤ} (h : m % 2 ≠ 0) :
    kmaxInt p a s m = (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) + urShift2 p a s - 1 := by simp [kmaxInt, h]

private lemma ur_sum_le_iff_kmaxInt {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb m : ℤ) :
    ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ m) ↔
      kb ≤ kmaxInt p a s m := by
  obtain ⟨_, ht12, ht21, _, _⟩ := urShift_bounds hp7 ha1 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set h : ℤ := (((p + 1) / 2 : ℕ) : ℤ); set Q : ℤ := (p : ℤ) + 1
  have h2h : 2 * h = Q := by dsimp [h, Q]; omega
  have hQ : 0 < Q := by omega
  set a1 : ℤ := (kb - urShift1 p a s) / Q; set a2 : ℤ := (kb - urShift2 p a s) / Q
  have ha2_le_a1 : a2 ≤ a1 := Int.ediv_le_ediv hQ (by omega)
  have ha1_sub : a1 - 1 ≤ a2 := by
    rw [show a1 - 1 = (kb - urShift1 p a s - Q) / Q by
      rw [show kb - urShift1 p a s - Q = kb - urShift1 p a s + (-1) * Q by ring,
        Int.add_mul_ediv_right _ _ hQ.ne']; ring]
    exact Int.ediv_le_ediv hQ (by omega)
  have hed_lt : ∀ t q : ℤ, (kb - t) / Q < q ↔ kb ≤ q * Q + t - 1 := fun t q ↦
    ⟨fun hlt ↦ by have := Int.emod_def (kb - t) Q; have :=
      Int.emod_lt_of_pos (kb - t) hQ; nlinarith,
     fun hle ↦ Int.ediv_lt_of_lt_mul hQ (by linarith)⟩
  set q : ℤ := m / 2
  by_cases hev : m % 2 = 0
  · rw [kmaxInt_even hev, show (((p + 1) / 2 : ℕ) : ℤ) * m = q * Q by
        calc h * m = q * (2 * h) := by rw [show m = 2 * q by omega]; ring
          _ = q * Q := by rw [h2h], show a1 + a2 + 2 ≤ m ↔ a1 < q by omega]
    exact hed_lt (urShift1 p a s) q
  · rw [kmaxInt_odd hev, show (((p + 1) / 2 : ℕ) : ℤ) * (m - 1) = q * Q by
        calc h * (m - 1) = q * (2 * h) := by rw [show m = 2 * q + 1 by omega]; ring
          _ = q * Q := by rw [h2h], show a1 + a2 + 2 ≤ m ↔ a2 < q by omega]
    exact hed_lt (urShift2 p a s) q

private lemma im_cond_iff_mul_p {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (kb : ℤ) :
    ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s -
        ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔
      kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * kb := by
  obtain ⟨_, _, _, _, htsum⟩ := urShift_bounds hp7 ha1 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set h : ℤ := (((p + 1) / 2 : ℕ) : ℤ); have hp_eq : (p : ℤ) = 2 * h - 1 := by dsimp [h]; omega
  rw [show ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s - ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔ ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ 2 * kb - 2 * deltaShift p a s - (n : ℤ) + 1) by
      omega, ur_sum_le_iff_kmaxInt hp7 ha1 ha2 hs]
  by_cases hn_ev : (n : ℤ) % 2 = 0
  · rw [kmaxInt_even hn_ev, kmaxInt_odd (by omega)]
    change kb ≤ h * _ + urShift2 p a s - 1 ↔ h * (n : ℤ) + urShift1 p a s - 1 - _ ≤ _
    rw [hp_eq] at htsum ⊢; constructor <;> intro H <;> linarith
  · rw [kmaxInt_odd hn_ev, kmaxInt_even (by omega)]
    change kb ≤ h * _ + urShift1 p a s - 1 ↔ h * ((n : ℤ) - 1) + urShift2 p a s - 1 - _ ≤ _
    rw [hp_eq] at htsum ⊢; constructor <;> intro H <;> linarith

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
  · rw [kmaxInt_odd hn_ev]; have : 1 ≤ (n : ℤ) := by omega
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. Atkin–Lehner involution, exact set identities, and punctured duality -/

private def alChar (p a s : ℕ) (k₀ : ℤ) : ℕ := modSubOne p (k₀ - 2 - (a : ℤ) - (s : ℤ))

private lemma alChar_lt {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) : alChar p a s k₀ < p - 1 :=
  modSubOne_lt hp _

private lemma alChar_div_identities {p a s : ℕ} (hp : 7 ≤ p) (hs : s < p - 1) {k₀ : ℤ}
    (hk : 2 ≤ k₀) :
    let s₂ := alChar p a s k₀; let u := modSubOne p ((a : ℤ) + (s : ℤ))
    let u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ)); let q : ℤ := (p : ℤ) - 1
    k₀ - 2 - (s : ℤ) = (u₂ : ℤ) + q * ((k₀ - 2 - (s : ℤ)) / q) ∧
      k₀ - 2 - (u : ℤ) = (s₂ : ℤ) + q * ((k₀ - 2 - (u : ℤ)) / q) ∧
      iwahoriClassicalRank p a s₂ k₀ = iwahoriClassicalRank p a s k₀ ∧
      0 ≤ iwahoriClassicalRank p a s k₀ ∧
      2 * k₀ - (ghostBaseWeight p a s : ℤ) - (ghostBaseWeight p a s₂ : ℤ) =
        q * (iwahoriClassicalRank p a s k₀ - 2 + deltaShift p a s + deltaShift p a s₂) := by
  have hp2 : 2 < p := by omega
  set s₂ := alChar p a s k₀; set u := modSubOne p ((a : ℤ) + (s : ℤ))
  set u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ)); set q : ℤ := (p : ℤ) - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hu_lt : u < p - 1 := modSubOne_lt hp2 _
  have hs₂_mod : (s₂ : ℤ) = (k₀ - 2 - (u : ℤ)) % q := by
    dsimp [s₂, alChar, u, q]; rw [coe_modSubOne_eq_emod hp2, coe_modSubOne_eq_emod hp2,
      show k₀ - 2 - (a : ℤ) - (s : ℤ) = (k₀ - 2) - ((a : ℤ) + (s : ℤ)) by ring,
      Int.sub_emod, Int.sub_emod (k₀ - 2), Int.emod_emod]
  have hu₂_mod : (u₂ : ℤ) = (k₀ - 2 - (s : ℤ)) % q := by
    dsimp [u₂, s₂, alChar, q]; rw [coe_modSubOne_eq_emod hp2, coe_modSubOne_eq_emod hp2,
      Int.add_emod, Int.emod_emod, ← Int.add_emod,
      show (a : ℤ) + (k₀ - 2 - (a : ℤ) - (s : ℤ)) = k₀ - 2 - (s : ℤ) by ring]
  have h1 : k₀ - 2 - (s : ℤ) = (u₂ : ℤ) + q * ((k₀ - 2 - (s : ℤ)) / q) := by
    linarith [Int.emod_def (k₀ - 2 - (s : ℤ)) q]
  have h2 : k₀ - 2 - (u : ℤ) = (s₂ : ℤ) + q * ((k₀ - 2 - (u : ℤ)) / q) := by
    linarith [Int.emod_def (k₀ - 2 - (u : ℤ)) q]
  have hdiv : ∀ (r : ℕ) (m : ℤ), r < p - 1 → ((r : ℤ) + m * q) / q = m := fun r m hr ↦ by
    rw [Int.add_mul_ediv_right _ _ hq.ne', Int.ediv_eq_zero_of_lt (by positivity) (by omega),
      zero_add]
  have hQ1 : -1 ≤ (k₀ - 2 - (s : ℤ)) / q := Int.le_ediv_of_mul_le hq (by omega)
  have hQ2 : -1 ≤ (k₀ - 2 - (u : ℤ)) / q := Int.le_ediv_of_mul_le hq (by omega)
  have hbw1 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) hp2
  have hbw2 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s₂) hp2
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [iwahoriClassicalRank_eq, iwahoriClassicalRank_eq]
    change (k₀ - 2 - (s₂ : ℤ)) / q + (k₀ - 2 - (u₂ : ℤ)) / q + 2 = _
    rw [show k₀ - 2 - (s₂ : ℤ) = (u : ℤ) + ((k₀ - 2 - (u : ℤ)) / q) * q by linarith,
      show k₀ - 2 - (u₂ : ℤ) = (s : ℤ) + ((k₀ - 2 - (s : ℤ)) / q) * q by linarith,
      hdiv u _ hu_lt, hdiv s _ hs]; ring
  · rw [iwahoriClassicalRank_eq]
    change 0 ≤ (k₀ - 2 - (s : ℤ)) / q + (k₀ - 2 - (u : ℤ)) / q + 2; omega
  · rw [iwahoriClassicalRank_eq]
    change 2 * k₀ - (ghostBaseWeight p a s : ℤ) - (ghostBaseWeight p a s₂ : ℤ) =
      q * ((k₀ - 2 - (s : ℤ)) / q + (k₀ - 2 - (u : ℤ)) / q + 2 - 2 +
        deltaShift p a s + deltaShift p a s₂)
    change (ghostBaseWeight p a s : ℤ) = 2 + (s : ℤ) + (u : ℤ) - q * deltaShift p a s at hbw1
    change (ghostBaseWeight p a s₂ : ℤ) = 2 + (s₂ : ℤ) + (u₂ : ℤ) - q * deltaShift p a s₂ at hbw2
    linarith

private lemma kmaxInt_alChar_sum {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {s₂ : ℕ}
    (hs₂ : s₂ = alChar p a s k₀) (m₁ m₂ : ℤ) (hm : m₂ = iwahoriClassicalRank p a s k₀ - 1 - m₁) :
    kmaxInt p a s m₁ + kmaxInt p a s₂ m₂ =
      k₀ + iwahoriClassicalRank p a s k₀ - 4 + deltaShift p a s + deltaShift p a s₂ := by
  have hp2 : 2 < p := by omega
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ alChar_lt hp2 k₀
  obtain ⟨h1, h2, _, _, _⟩ := alChar_div_identities (a := a) hp7 hs hk; rw [← hs₂] at h1 h2
  generalize hu : modSubOne p ((a : ℤ) + (s : ℤ)) = u at h1 h2 ⊢
  generalize hu₂ : modSubOne p ((a : ℤ) + (s₂ : ℤ)) = u₂ at h1 h2 ⊢
  generalize hd : iwahoriClassicalRank p a s k₀ = d at hm ⊢
  generalize hh : (((p + 1) / 2 : ℕ) : ℤ) = h; have hp_eq : (p : ℤ) = 2 * h - 1 := by omega
  generalize hQ₁ : (k₀ - 2 - (s : ℤ)) / ((p : ℤ) - 1) = Q₁ at h1
  generalize hQ₂ : (k₀ - 2 - (u : ℤ)) / ((p : ℤ) - 1) = Q₂ at h2
  have hd_eq : d = Q₁ + Q₂ + 2 := by rw [← hd, iwahoriClassicalRank_eq, hu, hQ₁, hQ₂]
  have hu_c := hu ▸ modSubOne_add_cases hp7 ha2 hs
  have hu₂_c := hu₂ ▸ modSubOne_add_cases hp7 ha2 hs₂_lt
  have hQdiff : (u : ℤ) - (s : ℤ) = ((u₂ : ℤ) - (s₂ : ℤ)) + ((p : ℤ) - 1) * (Q₁ - Q₂) := by linarith
  have hts1 : urShift1 p a s = if a + s < p - 1 then (s : ℤ) + deltaShift p a s
      else (u : ℤ) + deltaShift p a s + 1 := by rw [urShift1_eq, hu]
  have hts2 := urShift2_eq p a s; have hts2' := urShift2_eq p a s₂
  have hts1' : urShift1 p a s₂ = if a + s₂ < p - 1 then (s₂ : ℤ) + deltaShift p a s₂
      else (u₂ : ℤ) + deltaShift p a s₂ + 1 := by rw [urShift1_eq, hu₂]
  have hc : ∀ x : ℤ, ((p : ℤ) - 1) * x = 0 → x = 0 := fun x hx ↦
    (mul_eq_zero.mp hx).resolve_left (by omega)
  by_cases has1 : a + s < p - 1 <;> by_cases has2 : a + s₂ < p - 1 <;>
    simp only [has1, has2, ↓reduceIte] at hu_c hu₂_c hts1 hts2 hts1' hts2'
  · have hQ : Q₁ = Q₂ := sub_eq_zero.mp (hc _ (by linarith))
    by_cases hmev : m₁ % 2 = 0
    · rw [kmaxInt_even hmev, kmaxInt_odd (by omega), hh, hts1, hts2', hm, hd_eq, hQ]
      rw [hp_eq, hQ] at h1; linarith
    · rw [kmaxInt_odd hmev, kmaxInt_even (by omega), hh, hts2, hts1', hm, hd_eq, hQ]
      rw [hp_eq] at h2; linarith
  · have hQ : Q₁ = Q₂ + 1 := by linarith [hc (Q₁ - Q₂ - 1) (by linarith)]
    by_cases hmev : m₁ % 2 = 0
    · rw [kmaxInt_even hmev, kmaxInt_even (by omega), hh, hts1, hts1', hm, hd_eq, hQ]
      rw [hp_eq, hQ] at h1; linarith
    · rw [kmaxInt_odd hmev, kmaxInt_odd (by omega), hh, hts2, hts2', hm, hd_eq, hQ]
      rw [hp_eq] at h2; linarith
  · have hQ : Q₂ = Q₁ + 1 := by linarith [hc (Q₂ - Q₁ - 1) (by linarith)]
    by_cases hmev : m₁ % 2 = 0
    · rw [kmaxInt_even hmev, kmaxInt_even (by omega), hh, hts1, hts1', hm, hd_eq, hQ]
      rw [hp_eq, hQ] at h2; linarith
    · rw [kmaxInt_odd hmev, kmaxInt_odd (by omega), hh, hts2, hts2', hm, hd_eq, hQ]
      rw [hp_eq] at h1; linarith
  · have hQ : Q₁ = Q₂ := sub_eq_zero.mp (hc _ (by linarith))
    by_cases hmev : m₁ % 2 = 0
    · rw [kmaxInt_even hmev, kmaxInt_odd (by omega), hh, hts1, hts2', hm, hd_eq, hQ]
      rw [hp_eq] at h2; linarith
    · rw [kmaxInt_odd hmev, kmaxInt_even (by omega), hh, hts2, hts1', hm, hd_eq, hQ]
      rw [hp_eq, hQ] at h1; linarith

private lemma padicNormAddVal_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) :
    padicNormAddVal p ℚ_[p] (∏ i ∈ s, f i) = ∑ i ∈ s, padicNormAddVal p ℚ_[p] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (padicNormAddVal p ℚ_[p]).map_mul, ih]

private lemma padicNormAddVal_pow_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (m : ℕ) :
    padicNormAddVal p ℚ_[p] (x ^ m) =
      (((m : ℝ) * (padicNormAddVal p ℚ_[p] x).untop₀ : ℝ) : WithTop ℝ) := by
  have hr : padicNormAddVal p ℚ_[p] x = ((padicNormAddVal p ℚ_[p] x).untop₀ : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top (by
      rw [padicNormAddVal_apply_of_ne_zero hx]; exact WithTop.coe_ne_top)).symm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, (padicNormAddVal p ℚ_[p]).map_mul, ih, hr, ← WithTop.coe_add, WithTop.coe_eq_coe]
    simp only [WithTop.untop₀_coe]; push_cast; ring

private lemma padicNormAddVal_eval_ghostHatFactor {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp2 : p ≠ 2)
    (n : ℕ) (S : Finset ℕ) (k₀ : ℤ)
    (hne : ∀ kb ∈ (Finset.range (ghostSupportBound p n)) \ S, (ghostWeight p a s kb : ℤ) ≠ k₀) :
    (((ghostHatFactor p a s n S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀ =
        ∑ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
          (ghostExp p a s n kb : ℝ) * intVal p ((ghostWeight p a s kb : ℤ) - k₀) := by
  have heval : (((ghostHatFactor p a s n S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) =
      ∏ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
        (((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n kb := by
    rw [ghostHatFactor_eq, Polynomial.eval_prod]
    change PadicInt.Coe.ringHom (∏ kb ∈ _, _) = _; rw [map_prod]
    exact Finset.prod_congr rfl fun kb _ ↦ by
      simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub_ne : ∀ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
      ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun kb hkb ↦
    sub_ne_zero.mpr fun h ↦ (hne kb hkb).symm (weightPoint_injective hp2 (PadicInt.coe_inj.mp h))
  refine ⟨by rw [heval]; exact Finset.prod_ne_zero_iff.mpr fun kb hkb ↦
    pow_ne_zero _ (hsub_ne kb hkb), ?_⟩
  rw [heval, padicNormAddVal_prod,
    show (∑ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
        padicNormAddVal p ℚ_[p] ((((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^ ghostExp p a s n kb)) =
      (((∑ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
          (ghostExp p a s n kb : ℝ) * intVal p ((ghostWeight p a s kb : ℤ) - k₀)) : ℝ) :
        WithTop ℝ) by
      rw [WithTop.coe_sum]; refine Finset.sum_congr rfl fun kb hkb ↦ ?_
      rw [padicNormAddVal_pow_of_ne_zero (hsub_ne kb hkb),
        padicNormAddVal_weightPoint_sub hp2 (hne kb hkb).symm],
    WithTop.untop₀_coe]

private def ipIndexSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ kb)

private def imIndexSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
      (n : ℤ) < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb)

private lemma ghostHatFactor_val_succ_sub {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (S : Finset ℕ) (k₀ : ℤ)
    (hne : ∀ kb ∈ (Finset.range (ghostSupportBound p (n + 1))) \ S,
      (ghostWeight p a s kb : ℤ) ≠ k₀) :
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s (n + 1) S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀ -
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s n S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀ =
      (∑ kb ∈ ipIndexSet p a s n \ S, intVal p ((ghostWeight p a s kb : ℤ) - k₀)) -
      (∑ kb ∈ imIndexSet p a s n \ S, intVal p ((ghostWeight p a s kb : ℤ) - k₀)) := by
  have hp2 : p ≠ 2 := by omega
  have hsub_rng : Finset.range (ghostSupportBound p n) ⊆
      Finset.range (ghostSupportBound p (n + 1)) := fun kb hkb ↦ by
    rw [Finset.mem_range, ghostSupportBound_eq] at hkb ⊢; nlinarith
  have hne_n : ∀ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
      (ghostWeight p a s kb : ℤ) ≠ k₀ := fun kb hkb ↦
    hne kb (Finset.mem_sdiff.mpr ⟨hsub_rng (Finset.mem_sdiff.mp hkb).1,
      (Finset.mem_sdiff.mp hkb).2⟩)
  rw [(padicNormAddVal_eval_ghostHatFactor hp2 (n + 1) S k₀ hne).2,
    (padicNormAddVal_eval_ghostHatFactor hp2 n S k₀ hne_n).2,
    Finset.sum_subset (Finset.sdiff_subset_sdiff hsub_rng subset_rfl) fun kb hkb hnot ↦ by
      have hge : ghostSupportBound p n ≤ kb := by
        by_contra hlt; exact hnot (Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), (Finset.mem_sdiff.mp hkb).2⟩)
      rw [ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs hge, Nat.cast_zero, zero_mul],
    ← Finset.sum_sub_distrib]
  set T := (Finset.range (ghostSupportBound p (n + 1))) \ S
  rw [show ∑ kb ∈ T, ((ghostExp p a s (n + 1) kb : ℝ) * intVal p ((ghostWeight p a s kb : ℤ) - k₀) -
      (ghostExp p a s n kb : ℝ) * intVal p ((ghostWeight p a s kb : ℤ) - k₀)) =
      ∑ kb ∈ T, ((if unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ kb
          then intVal p ((ghostWeight p a s kb : ℤ) - k₀) else 0) -
        (if (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧ (n : ℤ) <
          2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb
          then intVal p ((ghostWeight p a s kb : ℤ) - k₀) else 0)) from
    Finset.sum_congr rfl fun kb _ ↦ by
      have hc := congrArg (Int.cast (R := ℝ)) (ghostExp_succ_sub hp ha1 ha2 hs n kb)
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero] at hc
      calc _ = ((ghostExp p a s (n + 1) kb : ℝ) - (ghostExp p a s n kb : ℝ)) *
              intVal p ((ghostWeight p a s kb : ℤ) - k₀) := by ring
        _ = _ := by rw [hc]; split_ifs <;> ring,
    Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hfs : ∀ (P : ℕ → Prop) [DecidablePred P],
      T.filter P = ((Finset.range (ghostSupportBound p (n + 1))).filter P) \ S := fun P _ ↦ by
    ext x; simp only [T, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hfs, hfs]; rfl

private lemma ghostWeight_sub_injective {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) :
    Function.Injective (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := fun x y h ↦ by
  dsimp only at h; rw [ghostWeight_eq, ghostWeight_eq] at h
  exact (Nat.cast_inj (R := ℤ)).mp (mul_left_cancel₀ (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)
    (by push_cast at h ⊢; linarith))

private lemma sub_ghostWeight_injective {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) :
    Function.Injective (fun kb : ℕ ↦ k₀ - (ghostWeight p a s kb : ℤ)) := fun x y h ↦
  ghostWeight_sub_injective hp k₀ (by linarith)

private def alSp (p a s : ℕ) (k₀ : ℤ) (n : ℕ) : ℤ :=
  2 + (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + ((p : ℤ) - 1) * (n : ℤ) - k₀

private def alR (p a s : ℕ) (k₀ : ℤ) (n : ℕ) : ℤ :=
  (ghostBaseWeight p a s : ℤ) + ((p : ℤ) - 1) * kmaxInt p a s (n : ℤ) - k₀

private lemma mem_ipImage_iff {p a s : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (k₀ x : ℤ) :
    x ∈ (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) ↔
      alSp p a s k₀ n ≤ x ∧ x ≤ alR p a s k₀ n ∧
        ∃ t : ℤ, x = alSp p a s k₀ n + ((p : ℤ) - 1) * t := by
  have hp2 : 2 < p := by omega
  have _hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hR : alR p a s k₀ n = alSp p a s k₀ n +
      ((p : ℤ) - 1) * (kmaxInt p a s (n : ℤ) - deltaShift p a s - (n : ℤ)) := by
    unfold alR alSp; rw [ghostBaseWeight_int_eq hp2]; ring
  have hgw : ∀ kb : ℕ, (ghostWeight p a s kb : ℤ) - k₀ = alSp p a s k₀ n +
      ((p : ℤ) - 1) * ((kb : ℤ) - deltaShift p a s - (n : ℤ)) := fun kb ↦ by
    unfold alSp; rw [ghostWeight_int_eq hp2]; ring
  simp only [ipIndexSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨kb, ⟨_, hdur, hge⟩, rfl⟩
    rw [unramifiedClassicalRank_eq, ur_sum_le_iff_kmaxInt hp7 ha1 ha2 hs] at hdur; rw [hgw]
    exact ⟨by nlinarith, by rw [hR]; nlinarith, _, rfl⟩
  · rintro ⟨hsp, hxR, t, rfl⟩
    have ht0 : 0 ≤ t := by nlinarith
    have hdb := deltaShift_bounds (a := a) hp2 hs
    set kb : ℕ := (t + deltaShift p a s + (n : ℤ)).toNat
    have hkb_eq : (kb : ℤ) = t + deltaShift p a s + (n : ℤ) := by dsimp [kb]; omega
    have hkb_le : (kb : ℤ) ≤ kmaxInt p a s (n : ℤ) := by rw [hR] at hxR; nlinarith
    have h1 := (kmaxInt_bounds hp7 ha1 ha2 hs n).2.2.1
    have h2 : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
      rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
    refine ⟨kb, ⟨by omega, ?_, by omega⟩, by rw [hgw, hkb_eq]; ring⟩
    rw [unramifiedClassicalRank_eq]; exact (ur_sum_le_iff_kmaxInt hp7 ha1 ha2 hs _ _).mpr hkb_le

private lemma mem_imImage_iff {p a s : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (k₀ y : ℤ) :
    y ∈ (imIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) ↔
      y < alSp p a s k₀ n ∧ alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2) ≤ (p : ℤ) * y ∧
        ∃ t : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t := by
  have hp2 : 2 < p := by omega
  have _hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) hp2
  have hgw : ∀ kb : ℕ, (ghostWeight p a s kb : ℤ) - k₀ = alSp p a s k₀ n +
      ((p : ℤ) - 1) * ((kb : ℤ) - deltaShift p a s - (n : ℤ)) := fun kb ↦ by
    unfold alSp; rw [ghostWeight_int_eq hp2]; ring
  have hpy_iff : ∀ kb : ℤ, alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2) ≤
      (p : ℤ) * (alSp p a s k₀ n + ((p : ℤ) - 1) * (kb - deltaShift p a s - (n : ℤ))) ↔
      kmaxInt p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * kb := fun kb ↦ by
    have halg : (p : ℤ) * (alSp p a s k₀ n + ((p : ℤ) - 1) * (kb - deltaShift p a s - (n : ℤ))) -
        (alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2)) =
        ((p : ℤ) - 1) * ((p : ℤ) * kb + ((ghostBaseWeight p a s : ℤ) - 2) -
          kmaxInt p a s (n : ℤ)) := by unfold alR alSp; rw [hbw]; ring
    constructor <;> intro H <;> nlinarith
  simp only [imIndexSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨kb, ⟨_, hlt, hdur⟩, rfl⟩
    rw [unramifiedClassicalRank_eq, im_cond_iff_mul_p hp7 ha1 ha2 hs n (kb : ℤ)] at hdur
    rw [hgw]; exact ⟨by nlinarith, (hpy_iff (kb : ℤ)).mpr hdur, _, rfl⟩
  · rintro ⟨hlt, hlow, t, rfl⟩
    have ht_neg : t ≤ -1 := by nlinarith
    set kb_z : ℤ := t + deltaShift p a s + (n : ℤ)
    have hmul_p := (hpy_iff kb_z).mp (by
      rwa [show alSp p a s k₀ n + ((p : ℤ) - 1) * (kb_z - deltaShift p a s - (n : ℤ)) =
        alSp p a s k₀ n + ((p : ℤ) - 1) * t by dsimp [kb_z]; ring])
    have hkb_nn : 0 ≤ kb_z := by have := (kmaxInt_bounds hp7 ha1 ha2 hs n).1; nlinarith
    set kb : ℕ := kb_z.toNat; have hkb_eq : (kb : ℤ) = kb_z := by dsimp [kb]; omega
    have hdb := deltaShift_bounds (a := a) hp2 hs
    refine ⟨kb, ⟨by rw [ghostSupportBound_eq]; nlinarith, by omega, ?_⟩,
      by rw [hgw, hkb_eq]; dsimp [kb_z]; ring⟩
    rwa [unramifiedClassicalRank_eq, im_cond_iff_mul_p hp7 ha1 ha2 hs n (kb : ℤ), hkb_eq]

private def apBig (p : ℕ) (L : ℤ) (m : ℕ) : Finset ℤ :=
  (Finset.range m).image (fun j : ℕ ↦ L + ((p : ℤ) - 1) * (j : ℤ))

private def apSmall (p : ℕ) (L : ℤ) (m : ℕ) : Finset ℤ :=
  ((apBig p L m).filter (fun x ↦ (p : ℤ) ∣ x)).image (fun x ↦ x / (p : ℤ))

private lemma arithProg_sets {p : ℕ} (hp : 2 < p) {L R split1 : ℤ} {m : ℕ}
    (hRL : R - L = ((p : ℤ) - 1) * ((m : ℤ) - 1))
    (hsplit : ∃ t₀ : ℤ, L = split1 + ((p : ℤ) - 1) * t₀) :
    (apBig p L m).card = m ∧
      (apSmall p L m).image ((p : ℤ) * ·) = (apBig p L m).filter (fun x ↦ (p : ℤ) ∣ x) ∧
      (∀ x : ℤ, x ∈ apBig p L m ↔ L ≤ x ∧ x ≤ R ∧ ∃ t : ℤ, x = split1 + ((p : ℤ) - 1) * t) ∧
      (∀ y : ℤ, y ∈ apSmall p L m ↔
        L ≤ (p : ℤ) * y ∧ (p : ℤ) * y ≤ R ∧ ∃ t : ℤ, y = split1 + ((p : ℤ) - 1) * t) := by
  set q : ℤ := (p : ℤ) - 1; have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨t₀, ht₀⟩ := hsplit
  have hmem_big : ∀ x : ℤ, x ∈ apBig p L m ↔ L ≤ x ∧ x ≤ R ∧ ∃ t : ℤ, x = split1 + q * t := by
    intro x; unfold apBig; simp only [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by nlinarith, by nlinarith, t₀ + (j : ℤ), by rw [ht₀]; dsimp [q]; ring⟩
    · rintro ⟨hLx, hxR, t, rfl⟩
      have _hdiff : split1 + q * t - L = q * (t - t₀) := by rw [ht₀]; dsimp [q]; ring
      have ht_lo : 0 ≤ t - t₀ := by nlinarith
      have ht_hi : t - t₀ ≤ (m : ℤ) - 1 := by nlinarith
      exact ⟨(t - t₀).toNat, by omega, by
        rw [show (((t - t₀).toNat : ℕ) : ℤ) = t - t₀ by omega, ht₀]; dsimp [q]; ring⟩
  refine ⟨by unfold apBig; rw [Finset.card_image_of_injective, Finset.card_range]
             exact fun a b h ↦ (Nat.cast_inj (R := ℤ)).mp (mul_left_cancel₀ hq.ne'
               (show q * (a : ℤ) = q * (b : ℤ) by dsimp [q] at h ⊢; linarith)),
    by unfold apSmall; ext x; simp only [Finset.mem_image, Finset.mem_filter]
       exact ⟨fun ⟨_, ⟨z, ⟨hzU, hzd⟩, rfl⟩, h⟩ ↦ by
           rw [← h, Int.mul_ediv_cancel' hzd]; exact ⟨hzU, hzd⟩,
         fun ⟨hxU, hxd⟩ ↦ ⟨x / (p : ℤ), ⟨x, ⟨hxU, hxd⟩, rfl⟩, Int.mul_ediv_cancel' hxd⟩⟩,
    hmem_big, fun y ↦ ?_⟩
  unfold apSmall; simp only [Finset.mem_image, Finset.mem_filter]; constructor
  · rintro ⟨x, ⟨hxU, hxd⟩, rfl⟩; rw [Int.mul_ediv_cancel' hxd]
    obtain ⟨hLx, hxR, t, ht⟩ := (hmem_big x).mp hxU
    have hpx : (q + 1) * (x / (p : ℤ)) = x := by
      rw [show q + 1 = (p : ℤ) by dsimp [q]; ring]; exact Int.mul_ediv_cancel' hxd
    exact ⟨hLx, hxR, t - x / (p : ℤ), by linarith⟩
  · rintro ⟨hLy, hyR, t, rfl⟩
    refine ⟨(p : ℤ) * (split1 + q * t), ⟨?_, dvd_mul_right _ _⟩,
      Int.mul_ediv_cancel_left _ (by omega)⟩
    rw [hmem_big]; exact ⟨hLy, hyR, t + (split1 + q * t), by
      rw [show (p : ℤ) = q + 1 by dsimp [q]; ring]; ring⟩

private lemma al_py_lower_of_split {p a s : ℕ} (hp7 : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n : ℕ) (k₀ y : ℤ) (hge : alSp p a s k₀ n ≤ y)
    (ht : ∃ t : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t) :
    alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2) ≤ (p : ℤ) * y := by
  obtain ⟨t, rfl⟩ := ht
  have _hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have _ht0 : 0 ≤ t := by nlinarith
  have hle := (kmaxInt_bounds hp7 ha1 ha2 hs n).2.1
  have halg : (p : ℤ) * (alSp p a s k₀ n + ((p : ℤ) - 1) * t) -
      (alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2)) =
      ((p : ℤ) - 1) * ((p : ℤ) * ((n : ℤ) + deltaShift p a s + t) +
        ((ghostBaseWeight p a s : ℤ) - 2) - kmaxInt p a s (n : ℤ)) := by
    unfold alR alSp; rw [ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)]; ring
  nlinarith

private lemma al_ap_setup {p a s : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = alChar p a s k₀) (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).card = (k₀ - 1).toNat ∧
      (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).image ((p : ℤ) * ·) =
        (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (fun x ↦ (p : ℤ) ∣ x) ∧
      (∀ x : ℤ, x ∈ apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat ↔ -alR p a s₂ k₀ n₂ ≤ x ∧
        x ≤ alR p a s k₀ n ∧ ∃ t : ℤ, x = alSp p a s k₀ n + ((p : ℤ) - 1) * t) ∧
      (∀ y : ℤ, y ∈ apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat ↔ -alR p a s₂ k₀ n₂ ≤ (p : ℤ) * y ∧
        (p : ℤ) * y ≤ alR p a s k₀ n ∧ ∃ t : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t) ∧
      alR p a s k₀ n - (-alR p a s₂ k₀ n₂) = ((p : ℤ) - 1) * (k₀ - 2) ∧
      alSp p a s k₀ n + alSp p a s₂ k₀ n₂ = (p : ℤ) - 1 ∧
      -alR p a s₂ k₀ n₂ ≤ alSp p a s k₀ n ∧ alSp p a s k₀ n - ((p : ℤ) - 1) ≤ alR p a s k₀ n := by
  have hp2 : 2 < p := by omega
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ alChar_lt hp2 k₀
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  obtain ⟨_, _, _, _, hbw_sum⟩ := alChar_div_identities (a := a) hp7 hs hk; rw [← hs₂] at hbw_sum
  have hkmax_sum := kmaxInt_alChar_sum hp7 ha2 hs hk hs₂ (n : ℤ) (n₂ : ℤ) hn₂
  have hRL_k : alR p a s k₀ n - (-alR p a s₂ k₀ n₂) = ((p : ℤ) - 1) * (k₀ - 2) := by
    unfold alR; linear_combination ((p : ℤ) - 1) * hkmax_sum - hbw_sum
  have hbw1 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) hp2
  have hbw2 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s₂) hp2
  have hn_sum : (n : ℤ) + (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 := by omega
  have hsp12 : alSp p a s k₀ n + alSp p a s₂ k₀ n₂ = (p : ℤ) - 1 := by
    unfold alSp; linear_combination -hbw1 - hbw2 - hbw_sum + ((p : ℤ) - 1) * hn_sum
  have hR_sp : alR p a s k₀ n = alSp p a s k₀ n +
      ((p : ℤ) - 1) * (kmaxInt p a s (n : ℤ) - deltaShift p a s - (n : ℤ)) := by
    unfold alR alSp; rw [hbw1]; ring
  have hL_sp : -alR p a s₂ k₀ n₂ = alSp p a s k₀ n +
      ((p : ℤ) - 1) * ((n₂ : ℤ) + deltaShift p a s₂ - 1 - kmaxInt p a s₂ (n₂ : ℤ)) := by
    have hkd : kmaxInt p a s (n : ℤ) - deltaShift p a s - (n : ℤ) - (k₀ - 2) =
        (n₂ : ℤ) + deltaShift p a s₂ - 1 - kmaxInt p a s₂ (n₂ : ℤ) := by omega
    linear_combination -hRL_k + hR_sp + ((p : ℤ) - 1) * hkd
  obtain ⟨hcard, himg, hmb, hms⟩ := arithProg_sets hp2 (m := (k₀ - 1).toNat)
    (by rw [show (((k₀ - 1).toNat : ℕ) : ℤ) - 1 = k₀ - 2 by omega]; exact hRL_k) ⟨_, hL_sp⟩
  have h1 := (kmaxInt_bounds hp7 ha1 ha2 hs₂_lt n₂).2.2.2
  have h2 := (kmaxInt_bounds hp7 ha1 ha2 hs n).2.2.2
  have hnp : ((p : ℤ) - 1) * ((n₂ : ℤ) + deltaShift p a s₂ - 1 - kmaxInt p a s₂ (n₂ : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq.le (by omega)
  refine ⟨hcard, himg, hmb, hms, hRL_k, hsp12, by linarith only [hL_sp, hnp],
    by have h3 : (-1 : ℤ) ≤ kmaxInt p a s (n : ℤ) - deltaShift p a s - (n : ℤ) := by omega
       nlinarith only [hR_sp, hq, h3]⟩

private lemma neg_mem_image_sub {p a s : ℕ} (k₀ : ℤ) (A : Finset ℕ) (x : ℤ) :
    x ∈ A.image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s kb : ℤ)) ↔
      -x ∈ A.image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  simp only [Finset.mem_image]; constructor <;> (rintro ⟨kb, hkb, h⟩; exact ⟨kb, hkb, by linarith⟩)

private lemma al_ip_identities {p a s : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = alChar p a s k₀) (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) =
        (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (alSp p a s k₀ n ≤ ·) ∧
      (ipIndexSet p a s₂ n₂).image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s₂ kb : ℤ)) =
        (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (· < alSp p a s k₀ n) := by
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ alChar_lt (by omega) k₀
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  obtain ⟨_, _, hmb, _, _, hsp12, hL_le_sp, hsp_sub_le_R⟩ := al_ap_setup hp7 ha1 ha2 hs hk hs₂ hn₂
  refine ⟨?_, ?_⟩
  · ext x; rw [Finset.mem_filter, hmb, mem_ipImage_iff hp7 ha1 ha2 hs]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hL_le_sp.trans h1, h2, h3⟩, h1⟩,
      fun ⟨⟨_, h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  · ext x; rw [Finset.mem_filter, hmb, neg_mem_image_sub, mem_ipImage_iff hp7 ha1 ha2 hs₂_lt]
    constructor
    · rintro ⟨h1, h2, t, ht⟩
      exact ⟨⟨by linarith only [h2], by linarith only [h1, hsp12, hsp_sub_le_R],
        -(t + 1), by linear_combination -ht - hsp12⟩, by linarith only [h1, hsp12, hq]⟩
    · rintro ⟨⟨hLx, _, t, rfl⟩, hlt⟩
      have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt]
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by nlinarith only [hq, ht_neg]
      exact ⟨by linarith only [hsp12, hqt], by linarith only [hLx],
        -(t + 1), by linear_combination -hsp12⟩

private lemma al_im_identities {p a s : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = alChar p a s k₀) (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (imIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) =
        (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (· < alSp p a s k₀ n) ∧
      (imIndexSet p a s₂ n₂).image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s₂ kb : ℤ)) =
        (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (alSp p a s k₀ n ≤ ·) := by
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ alChar_lt (by omega) k₀
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  obtain ⟨_, _, _, hms, hRL_k, hsp12, _, _⟩ := al_ap_setup hp7 ha1 ha2 hs hk hs₂ hn₂
  refine ⟨?_, ?_⟩
  · ext y; rw [Finset.mem_filter, hms, mem_imImage_iff hp7 ha1 ha2 hs]; constructor
    · rintro ⟨hlt, hlow, t, ht⟩
      have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt, ht]
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by nlinarith only [hq, ht_neg]
      have h := al_py_lower_of_split hp7 ha1 ha2 hs₂_lt n₂ k₀ (-y)
        (by linarith only [ht, hsp12, hqt]) ⟨-(t + 1), by linear_combination -ht - hsp12⟩
      exact ⟨⟨by linarith only [hlow, hRL_k], by linarith only [h, hRL_k], t, ht⟩, hlt⟩
    · rintro ⟨⟨hLy, _, ht⟩, hlt⟩; exact ⟨hlt, by linarith only [hLy, hRL_k], ht⟩
  · ext y; rw [Finset.mem_filter, hms, neg_mem_image_sub, mem_imImage_iff hp7 ha1 ha2 hs₂_lt]
    constructor
    · rintro ⟨hlt, hlow, t, ht⟩
      have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt, ht]
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by nlinarith only [hq, ht_neg]
      have hsp_le : alSp p a s k₀ n ≤ y := by linarith only [ht, hsp12, hqt]
      have ht' : ∃ t' : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t' :=
        ⟨-(t + 1), by linear_combination -ht - hsp12⟩
      have h := al_py_lower_of_split hp7 ha1 ha2 hs n k₀ y hsp_le ht'
      exact ⟨⟨by linarith only [h, hRL_k], by linarith only [hlow, hRL_k], ht'⟩, hsp_le⟩
    · rintro ⟨⟨_, hyR, t, rfl⟩, hge⟩
      have ht0 : 0 ≤ t := by nlinarith only [hq, hge]
      have hqt : 0 ≤ ((p : ℤ) - 1) * t := mul_nonneg hq.le ht0
      exact ⟨by linarith only [hsp12, hqt, hq], by linarith only [hyR, hRL_k],
        -(t + 1), by linear_combination -hsp12⟩

private lemma alChar_at_ghostWeight {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1) (k_bullet : ℕ) :
    alChar p a s (ghostWeight p a s k_bullet : ℤ) = s := by
  unfold alChar; rw [ghostWeight_eq, ghostBaseWeight_eq]
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have h1 := coe_modSubOne_eq_emod hp ((a : ℤ) + 2 * (s : ℤ))
  have h2 := coe_modSubOne_eq_emod hp
    (((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - (a : ℤ) - (s : ℤ))
  have hmod : (((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - (a : ℤ) - (s : ℤ)) % ((p : ℤ) - 1) = (s : ℤ) := by
    push_cast; rw [hp1,
      show 2 + (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) + ((p : ℤ) - 1) * (k_bullet : ℤ) -
        2 - (a : ℤ) - (s : ℤ) = ((modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) - ((a : ℤ) + (s : ℤ))) +
        ((p : ℤ) - 1) * (k_bullet : ℤ) by ring,
      Int.add_mul_emod_self_left, h1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
      show (a : ℤ) + 2 * (s : ℤ) - ((a : ℤ) + (s : ℤ)) = (s : ℤ) by ring]
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  exact (Nat.cast_inj (R := ℤ)).mp (by rw [h2, hmod])

private lemma sum_sdiff_singleton_image_erase {p : ℕ} [Fact p.Prime] (A : Finset ℕ) (f : ℕ → ℤ)
    (hf : Function.Injective f) (k₀ : ℕ) (hzero : ∀ kb, f kb = 0 ↔ kb = k₀) :
    ∑ kb ∈ A \ {k₀}, intVal p (f kb) = ∑ x ∈ (A.image f).erase 0, intVal p x := by
  have himg : (A \ {k₀}).image f = (A.image f).erase 0 := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    exact ⟨fun ⟨kb, ⟨hA, hne⟩, h⟩ ↦ ⟨fun h0 ↦ hne ((hzero kb).mp (h.trans h0)), kb, hA, h⟩,
      fun ⟨hx0, kb, hA, h⟩ ↦ ⟨kb, ⟨hA, fun hk ↦ hx0 (h.symm.trans ((hzero kb).mpr hk))⟩, h⟩⟩
  rw [← himg, Finset.sum_image (fun x _ y _ h ↦ hf h)]

/-- **Punctured ghost valuation duality** (Liu–Truong–Xiao–Zhao, Proposition 5.14, proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and
`2 ℓ ≤ d_{k_•}^{new}`,
`v_p(g_{d^{Iw} - d^{ur} - ℓ, \hat k_•}(w_{k_0})) - v_p(g_{d^{ur} + ℓ, \hat k_•}(w_{k_0})) =
  (k_0 - 2) * (d^{new} / 2 - ℓ)`. -/
theorem ghostPuncturedDuality
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet ℓ : ℕ) (hℓ : 2 * (ℓ : ℤ) ≤ newClassicalRank p a s k_bullet) :
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s
          ((2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet - (ℓ : ℤ)).toNat) {k_bullet}).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s
          ((unramifiedClassicalRank p a s k_bullet + (ℓ : ℤ)).toNat) {k_bullet}).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
      ((ghostWeight p a s k_bullet : ℝ) - 2) *
        ((newClassicalRank p a s k_bullet : ℝ) / 2 - (ℓ : ℝ)) := by
  have hp2 : 2 < p := by omega
  set k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  have hs₂ : s = alChar p a s k₀ := (alChar_at_ghostWeight hp2 hs k_bullet).symm
  have hd := iwahoriClassicalRank_at_ghostWeight (a := a) hp2 hs k_bullet
  set d_ur := unramifiedClassicalRank p a s k_bullet
  have hdur_nn := unramifiedClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hnew_eq := newClassicalRank_eq p a s k_bullet
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hL_eq : 2 * (L_max : ℤ) = newClassicalRank p a s k_bullet := by dsimp [L_max]; omega
  let H : ℕ → ℝ := fun r ↦ (padicNormAddVal p ℚ_[p]
    (((ghostHatFactor p a s r {k_bullet}).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀
  have hstep : ∀ m < L_max,
      (H (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur - (m : ℤ)).toNat -
        H (d_ur + (m : ℤ)).toNat) -
      (H (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur - ((m + 1 : ℕ) : ℤ)).toNat -
        H (d_ur + ((m + 1 : ℕ) : ℤ)).toNat) = (k₀ : ℝ) - 2 := by
    intro m hm; set n : ℕ := (d_ur + (m : ℤ)).toNat
    have hn_eq : (n : ℤ) = d_ur + (m : ℤ) := by dsimp [n]; omega
    set n₂ : ℕ := (iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)).toNat
    have hn₂_eq : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ) := by
      dsimp [n₂]; rw [hd]; omega
    rw [show (d_ur + ((m + 1 : ℕ) : ℤ)).toNat = n + 1 by omega,
      show (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur - (m : ℤ)).toNat = n₂ + 1 by
        rw [hd] at hn₂_eq; omega,
      show (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur - ((m + 1 : ℕ) : ℤ)).toNat = n₂ by
        rw [hd] at hn₂_eq; omega]
    have hne : ∀ r kb, kb ∈ (Finset.range (ghostSupportBound p (r + 1))) \ ({k_bullet} : Finset ℕ) →
        (ghostWeight p a s kb : ℤ) ≠ k₀ := fun _ kb hkb h ↦ (Finset.mem_sdiff.mp hkb).2
      (Finset.mem_singleton.mpr (ghostWeight_sub_injective (a := a) (s := s) hp2 k₀
        (by dsimp [k₀]; linarith)))
    obtain ⟨hcard, himg, _, _, _, _, _, _⟩ := al_ap_setup hp ha1 ha2 hs hk₀_ge hs₂ hn₂_eq
    obtain ⟨hIp1, hIp2⟩ := al_ip_identities hp ha1 ha2 hs hk₀_ge hs₂ hn₂_eq
    obtain ⟨hIm1, hIm2⟩ := al_im_identities hp ha1 ha2 hs hk₀_ge hs₂ hn₂_eq
    set B := apBig p (-alR p a s k₀ n₂) (k₀ - 1).toNat
    set Sm := apSmall p (-alR p a s k₀ n₂) (k₀ - 1).toNat; set sp := alSp p a s k₀ n
    have hH1' : H (n + 1) - H n = (∑ x ∈ (B.filter (sp ≤ ·)).erase 0, intVal p x) -
        (∑ y ∈ (Sm.filter (· < sp)).erase 0, intVal p y) := by
      have hz : ∀ kb : ℕ, (ghostWeight p a s kb : ℤ) - k₀ = 0 ↔ kb = k_bullet := fun kb ↦
        ⟨fun h ↦ ghostWeight_sub_injective (a := a) (s := s) hp2 k₀ (by dsimp [k₀]; linarith),
         fun h ↦ by subst h; dsimp [k₀]; ring⟩
      dsimp [H]; rw [ghostHatFactor_val_succ_sub hp ha1 ha2 hs n {k_bullet} k₀ (hne n),
        sum_sdiff_singleton_image_erase _ _ (ghostWeight_sub_injective hp2 k₀) k_bullet hz,
        sum_sdiff_singleton_image_erase _ _ (ghostWeight_sub_injective hp2 k₀) k_bullet hz,
        hIp1, hIm1]
    have hH2' : H (n₂ + 1) - H n₂ = (∑ x ∈ (B.filter (· < sp)).erase 0, intVal p x) -
        (∑ y ∈ (Sm.filter (sp ≤ ·)).erase 0, intVal p y) := by
      have hz : ∀ kb : ℕ, k₀ - (ghostWeight p a s kb : ℤ) = 0 ↔ kb = k_bullet := fun kb ↦
        ⟨fun h ↦ sub_ghostWeight_injective (a := a) (s := s) hp2 k₀ (by dsimp [k₀]; linarith),
         fun h ↦ by subst h; dsimp [k₀]; ring⟩
      have hneg : ∀ A : Finset ℕ, ∑ kb ∈ A, intVal p ((ghostWeight p a s kb : ℤ) - k₀) =
          ∑ kb ∈ A, intVal p (k₀ - (ghostWeight p a s kb : ℤ)) := fun A ↦
        Finset.sum_congr rfl fun kb _ ↦ by rw [← intVal_neg, neg_sub]
      dsimp [H]; rw [ghostHatFactor_val_succ_sub hp ha1 ha2 hs n₂ {k_bullet} k₀ (hne n₂),
        hneg, hneg, sum_sdiff_singleton_image_erase _ _ (sub_ghostWeight_injective hp2 k₀)
          k_bullet hz, sum_sdiff_singleton_image_erase _ _ (sub_ghostWeight_injective hp2 k₀)
          k_bullet hz, hIp2, hIm2]
    have hsplit_er : ∀ U : Finset ℤ, (∑ x ∈ (U.filter (sp ≤ ·)).erase 0, intVal p x) +
        (∑ x ∈ (U.filter (· < sp)).erase 0, intVal p x) = ∑ x ∈ U.erase 0, intVal p x := fun U ↦ by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter] at h1 h2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩) (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩),
        fun ⟨a, b⟩ ↦ (le_or_gt sp x).elim (fun h ↦ Or.inl ⟨a, b, h⟩) (fun h ↦ Or.inr ⟨a, b, h⟩)⟩
    have h0_big : (0 : ℤ) ∈ B := by
      have hk_in : k_bullet ∈ ipIndexSet p a s n := by
        simp only [ipIndexSet, Finset.mem_filter, Finset.mem_range]
        have h1 : (k_bullet : ℤ) ≤ kmaxInt p a s (n : ℤ) := by
          rw [← ur_sum_le_iff_kmaxInt hp ha1 ha2 hs, ← unramifiedClassicalRank_eq]; omega
        have h2 := (kmaxInt_bounds hp ha1 ha2 hs n).2.2.1
        have h3 : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
          rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
        exact ⟨by omega, by omega, by omega⟩
      have h0 : (0 : ℤ) ∈ (ipIndexSet p a s n).image
          (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) :=
        Finset.mem_image.mpr ⟨k_bullet, hk_in, by dsimp [k₀]; ring⟩
      rw [hIp1] at h0; exact (Finset.mem_filter.mp h0).1
    have hps := sum_intVal_sub_p_scaling (p := p) (Finset.notMem_erase 0 B)
      (Finset.notMem_erase 0 Sm) (by
        ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter]; constructor
        · rintro ⟨y, ⟨hy0, hyS⟩, rfl⟩
          have hpx : (p : ℤ) * y ∈ Sm.image ((p : ℤ) * ·) := Finset.mem_image.mpr ⟨y, hyS, rfl⟩
          rw [himg, Finset.mem_filter] at hpx; exact ⟨⟨mul_ne_zero (by omega) hy0, hpx.1⟩, hpx.2⟩
        · rintro ⟨⟨hx0, hxB⟩, hxd⟩
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_filter.mpr ⟨hxB, hxd⟩)
          exact ⟨y, ⟨fun hy0 ↦ hx0 (by simp [hy0]), hyS⟩, rfl⟩)
    have hcard_er : ((B.erase 0).card : ℝ) = (k₀ : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem h0_big, hcard, show (k₀ - 1).toNat - 1 = (k₀ - 2).toNat by omega]
      exact_mod_cast (show (((k₀ - 2).toNat : ℕ) : ℤ) = k₀ - 2 by omega)
    linarith only [hH1', hH2', hsplit_er B, hsplit_er Sm, hps, hcard_er]
  have hind : ∀ t ≤ L_max,
      H (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur - ((L_max - t : ℕ) : ℤ)).toNat -
        H (d_ur + ((L_max - t : ℕ) : ℤ)).toNat = ((k₀ : ℝ) - 2) * (t : ℝ) := by
    intro t; induction t with
    | zero =>
      intro _; rw [show (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur -
        ((L_max - 0 : ℕ) : ℤ)).toNat = (d_ur + ((L_max - 0 : ℕ) : ℤ)).toNat by omega]; simp
    | succ t ih =>
      intro ht; have hs' := hstep (L_max - (t + 1)) (by omega)
      rw [show L_max - (t + 1) + 1 = L_max - t by omega] at hs'; have := ih (by omega)
      push_cast; linarith
  have hres := hind (L_max - ℓ) (by omega); rw [show L_max - (L_max - ℓ) = ℓ by omega] at hres
  have hL_r : (L_max : ℝ) = (newClassicalRank p a s k_bullet : ℝ) / 2 := by
    have hc : (2 * (L_max : ℤ) : ℝ) = (newClassicalRank p a s k_bullet : ℝ) := by
      exact_mod_cast hL_eq
    push_cast at hc; linarith
  rw [hres, Nat.cast_sub (by omega : ℓ ≤ L_max), hL_r]; dsimp [k₀]; push_cast; ring

/-! ### 4. Theta-shift raw identity, Newton polygon truncation, and Atkin–Lehner pairing -/

private def thetaS (p s : ℕ) (k₀ : ℤ) : ℕ := modSubOne p ((s : ℤ) + 1 - k₀)

private noncomputable def ghostVal (p a s : ℕ) [Fact p.Prime] (k₀ : ℤ) (r : ℕ) : ℝ :=
  (padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s r).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀

private lemma padicNormAddVal_zp_nonneg {p : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}
    (hx : (x : ℚ_[p]) ≠ 0) : 0 ≤ (padicNormAddVal p ℚ_[p] (x : ℚ_[p])).untop₀ := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  rw [padicNormAddVal_apply_of_ne_zero hx, WithTop.untop₀_coe]
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
    (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one x))) hlogp.le

private lemma ghostWeight_ne_of_noncong {p a s : ℕ} [hp : Fact p.Prime] {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) (kb : ℕ) :
    (ghostWeight p a s kb : ℤ) ≠ k₀ := fun h ↦ by
  have hp1 : 1 ≤ p := hp.out.one_lt.le; rw [ghostWeight_eq] at h; push_cast at h
  exact hcong (by rw [show k₀ - (ghostBaseWeight p a s : ℤ) = ((p : ℤ) - 1) * (kb : ℤ) by
    rw [show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega] at h; linarith, Int.mul_emod_right])

private lemma ghostCoeffPoly_eval_val_ne_zero {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp2 : p ≠ 2)
    {k₀ : ℤ} (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) (n : ℕ) :
    (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  rw [show ghostCoeffPoly p a s n = ghostHatFactor p a s n ∅ by
    rw [ghostHatFactor_eq, ghostCoeffPoly_eq, Finset.sdiff_empty]]
  exact (padicNormAddVal_eval_ghostHatFactor hp2 n ∅ k₀ fun kb _ ↦
    ghostWeight_ne_of_noncong hcong kb).1

private lemma ghostVal_succ_sub {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    ghostVal p a s k₀ (n + 1) - ghostVal p a s k₀ n =
      (∑ x ∈ (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) -
        k₀), intVal p x) -
      (∑ y ∈ (imIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) -
        k₀), intVal p y) := by
  have hp2 : 2 < p := by omega
  have hhat : ∀ r, ghostHatFactor p a s r ∅ = ghostCoeffPoly p a s r := fun r ↦ by
    rw [ghostHatFactor_eq, ghostCoeffPoly_eq, Finset.sdiff_empty]
  unfold ghostVal
  rw [← hhat (n + 1), ← hhat n, ghostHatFactor_val_succ_sub hp ha1 ha2 hs n ∅ k₀
      (fun kb _ ↦ ghostWeight_ne_of_noncong hcong kb), Finset.sdiff_empty, Finset.sdiff_empty,
    Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s) hp2 k₀ h),
    Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s) hp2 k₀ h)]

private lemma noncong_al_and_theta {p a s : ℕ} (hp : 2 < p) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    (k₀ - (ghostBaseWeight p a (alChar p a s k₀) : ℤ)) % ((p : ℤ) - 1) ≠ 0 ∧
      ((2 - k₀) - (ghostBaseWeight p a (thetaS p s k₀) : ℤ)) % ((p : ℤ) - 1) ≠ 0 := by
  set q : ℤ := (p : ℤ) - 1
  have hbw_mod : ∀ r : ℕ, (ghostBaseWeight p a r : ℤ) ≡ 2 + ((a : ℤ) + 2 * (r : ℤ)) [ZMOD q] :=
    fun r ↦ by rw [ghostBaseWeight_eq]; push_cast; rw [coe_modSubOne_eq_emod hp]
               exact (Int.mod_modEq ((a : ℤ) + 2 * (r : ℤ)) q).add_left 2
  have hne : ∀ x y : ℤ, x % q ≠ 0 → x ≡ y [ZMOD q] → y % q ≠ 0 := fun _ _ hx hxy hy ↦
    hx (hxy.eq.trans hy)
  refine ⟨hne _ _ (fun h0 ↦ hcong (Int.emod_eq_zero_of_dvd (dvd_neg.mp
      (Int.dvd_of_emod_eq_zero h0)))) ?_, hne _ _ hcong ?_⟩
  · have hs₂ : (alChar p a s k₀ : ℤ) ≡ k₀ - 2 - (a : ℤ) - (s : ℤ) [ZMOD q] := by
      unfold alChar; rw [coe_modSubOne_eq_emod hp]; exact Int.mod_modEq _ q
    have h2 := ((hbw_mod (alChar p a s k₀)).trans
      (((hs₂.mul_left 2).add_left (a : ℤ)).add_left 2)).sub_left k₀
    exact ((hbw_mod s).sub_left k₀).neg.trans ((show -(k₀ - (2 + ((a : ℤ) + 2 * (s : ℤ)))) =
      k₀ - (2 + ((a : ℤ) + 2 * (k₀ - 2 - (a : ℤ) - (s : ℤ)))) by ring) ▸ h2.symm)
  · have hs' : (thetaS p s k₀ : ℤ) ≡ (s : ℤ) + 1 - k₀ [ZMOD q] := by
      unfold thetaS; rw [coe_modSubOne_eq_emod hp]; exact Int.mod_modEq _ q
    have h2 := ((hbw_mod (thetaS p s k₀)).trans
      (((hs'.mul_left 2).add_left (a : ℤ)).add_left 2)).sub_left (2 - k₀)
    exact ((hbw_mod s).sub_left k₀).trans ((show k₀ - (2 + ((a : ℤ) + 2 * (s : ℤ))) =
      2 - k₀ - (2 + ((a : ℤ) + 2 * ((s : ℤ) + 1 - k₀))) by ring) ▸ h2.symm)

private lemma notMem_zero_of_alSp_noncong {p a s : ℕ} (hp : 2 < p) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) (n : ℕ) {z : ℤ}
    (hz : ∃ t : ℤ, z = alSp p a s k₀ n + ((p : ℤ) - 1) * t) : z ≠ 0 := by
  rintro rfl; obtain ⟨t, ht⟩ := hz; unfold alSp at ht
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) hp
  exact hcong (by rw [show k₀ - (ghostBaseWeight p a s : ℤ) =
    ((p : ℤ) - 1) * ((n : ℤ) + deltaShift p a s + t) by linarith, Int.mul_emod_right])

private lemma al_raw_noncong {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀)
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    ∀ n ≤ (iwahoriClassicalRank p a s k₀).toNat,
      ghostVal p a s k₀ n = ghostVal p a (alChar p a s k₀) k₀
          ((iwahoriClassicalRank p a s k₀).toNat - n) + (n : ℝ) * ((k₀ : ℝ) - 1) -
        ghostVal p a (alChar p a s k₀) k₀ (iwahoriClassicalRank p a s k₀).toNat := by
  have hp2 : 2 < p := by omega
  set s₂ := alChar p a s k₀; have hs₂_lt : s₂ < p - 1 := alChar_lt hp2 k₀
  have hcong₂ := (noncong_al_and_theta hp2 hcong).1
  obtain ⟨_, _, _, hd_nn, _⟩ := alChar_div_identities (a := a) hp hs hk
  set d : ℕ := (iwahoriClassicalRank p a s k₀).toNat
  have hd_eq : (d : ℤ) = iwahoriClassicalRank p a s k₀ := by dsimp [d]; omega
  have hstep : ∀ n < d, (ghostVal p a s k₀ (n + 1) - ghostVal p a s k₀ n) +
      (ghostVal p a s₂ k₀ (d - n) - ghostVal p a s₂ k₀ (d - 1 - n)) = (k₀ : ℝ) - 1 := by
    intro n hn; set n₂ : ℕ := d - 1 - n
    have hn₂_eq : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ) := by dsimp [n₂]; omega
    rw [show d - n = n₂ + 1 by dsimp [n₂]; omega]
    obtain ⟨hcard, himg, hmb, hms, _, _, _, _⟩ := al_ap_setup hp ha1 ha2 hs hk rfl hn₂_eq
    obtain ⟨hIp1, hIp2⟩ := al_ip_identities hp ha1 ha2 hs hk rfl hn₂_eq
    obtain ⟨hIm1, hIm2⟩ := al_im_identities hp ha1 ha2 hs hk rfl hn₂_eq
    have hV1 := ghostVal_succ_sub hp ha1 ha2 hs n hcong
    have hV2 := ghostVal_succ_sub hp ha1 ha2 hs₂_lt n₂ hcong₂
    have hneg_sum : ∀ A : Finset ℕ,
        ∑ x ∈ A.image (fun kb : ℕ ↦ (ghostWeight p a s₂ kb : ℤ) - k₀), intVal p x =
          ∑ x ∈ A.image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s₂ kb : ℤ)), intVal p x := fun A ↦ by
      rw [Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s₂) hp2 k₀ h),
        Finset.sum_image (fun x _ y _ h ↦ sub_ghostWeight_injective (a := a) (s := s₂) hp2 k₀ h)]
      exact Finset.sum_congr rfl fun kb _ ↦ by rw [← intVal_neg, neg_sub]
    rw [hneg_sum, hneg_sum, hIp2, hIm2] at hV2; rw [hIp1, hIm1] at hV1
    have hsplit : ∀ U : Finset ℤ, (∑ x ∈ U.filter (alSp p a s k₀ n ≤ ·), intVal p x) +
        (∑ x ∈ U.filter (· < alSp p a s k₀ n), intVal p x) = ∑ x ∈ U, intVal p x := fun U ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not U (alSp p a s k₀ n ≤ ·)]
      congr 1; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hps := sum_intVal_sub_p_scaling (p := p)
      (fun h0 ↦ notMem_zero_of_alSp_noncong hp2 hcong n ((hmb 0).mp h0).2.2 rfl)
      (fun h0 ↦ notMem_zero_of_alSp_noncong hp2 hcong n ((hms 0).mp h0).2.2 rfl) himg
    rw [hcard] at hps
    have hk_r : (((k₀ - 1).toNat : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
      exact_mod_cast (show (((k₀ - 1).toNat : ℕ) : ℤ) = k₀ - 1 by omega)
    linarith only [hV1, hV2, hsplit (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat),
      hsplit (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat), hps, hk_r]
  intro n; induction n with
  | zero =>
    intro _; have h0 : ghostVal p a s k₀ 0 = 0 := by unfold ghostVal; rw [ghostCoeffPoly_zero]; simp
    rw [h0]; simp
  | succ n ih =>
    intro hn; have ih' := ih (by omega); have hs' := hstep n (by omega)
    rw [show d - 1 - n = d - (n + 1) by omega] at hs'; push_cast; linarith only [ih', hs']

private lemma kmaxInt_sub_delta_lt {p a s : ℕ} (hp7 : 7 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (m : ℕ) :
    kmaxInt p a s (m : ℤ) - deltaShift p a s <
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 1 + (p : ℤ) * (m : ℤ) := by
  have hh_lt : (((p + 1) / 2 : ℕ) : ℤ) < (p : ℤ) := by omega
  have ht1 : urShift1 p a s - deltaShift p a s ≤
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 1 := by
        rw [urShift1_eq]; split_ifs <;> omega
  have ht2 : urShift2 p a s - deltaShift p a s ≤
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 2 := by
    have huc := modSubOne_add_cases hp7 ha2 hs; rw [urShift2_eq]; split_ifs at huc ⊢ <;> omega
  by_cases hmev : (m : ℤ) % 2 = 0
  · rw [kmaxInt_even hmev]; nlinarith
  · rw [kmaxInt_odd hmev]
    linarith [mul_le_mul_of_nonneg_right hh_lt.le (show 0 ≤ (m : ℤ) - 1 by omega)]

private lemma theta_ap_setup {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let d := (iwahoriClassicalRank p a s k₀).toNat
    let s' := thetaS p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
    alSp p a s' (2 - k₀) m = alSp p a s k₀ (d + m) ∧
      alR p a s k₀ (d + m) - alR p a s' (2 - k₀) m = ((p : ℤ) - 1) * (k₀ - 1) ∧
      alR p a s k₀ (d + m) < (p : ℤ) * alSp p a s k₀ (d + m) ∧
      alSp p a s k₀ (d + m) - ((p : ℤ) - 1) ≤ alR p a s' (2 - k₀) m ∧
      (∃ t₀ : ℤ, L = alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t₀) ∧
      (apBig p L (k₀ - 1).toNat).card = (k₀ - 1).toNat ∧
      (apSmall p L (k₀ - 1).toNat).image ((p : ℤ) * ·) =
        (apBig p L (k₀ - 1).toNat).filter (fun x ↦ (p : ℤ) ∣ x) ∧
      (∀ x : ℤ, x ∈ apBig p L (k₀ - 1).toNat ↔ L ≤ x ∧ x ≤ alR p a s k₀ (d + m) ∧
        ∃ t : ℤ, x = alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t) ∧
      (∀ y : ℤ, y ∈ apSmall p L (k₀ - 1).toNat ↔ L ≤ (p : ℤ) * y ∧
        (p : ℤ) * y ≤ alR p a s k₀ (d + m) ∧
        ∃ t : ℤ, y = alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t) := by
  have hp2 : 2 < p := by omega
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  obtain ⟨h1, h2, _, hd_nn, _⟩ := alChar_div_identities (a := a) hp7 hs hk
  set s₂ := alChar p a s k₀; have hs₂_lt : s₂ < p - 1 := alChar_lt hp2 k₀
  set u := modSubOne p ((a : ℤ) + (s : ℤ)); set u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ))
  have hu₂_lt : u₂ < p - 1 := modSubOne_lt hp2 _
  set s' := thetaS p s k₀; have hs'_lt : s' < p - 1 := modSubOne_lt hp2 _
  set u' := modSubOne p ((a : ℤ) + (s' : ℤ)); set q : ℤ := (p : ℤ) - 1
  have hq : 0 < q := by dsimp [q]; omega
  set d : ℕ := (iwahoriClassicalRank p a s k₀).toNat
  have hd_eq : (d : ℤ) = iwahoriClassicalRank p a s k₀ := by dsimp [d]; omega
  have hs'_eq : (s' : ℤ) = q - 1 - (u₂ : ℤ) := by
    change (modSubOne p ((s : ℤ) + 1 - k₀) : ℤ) = _
    rw [coe_modSubOne_eq_emod hp2, show (s : ℤ) + 1 - k₀ = (q - 1 - (u₂ : ℤ)) +
      q * (-((k₀ - 2 - (s : ℤ)) / q) - 1) by dsimp only [q] at h1 ⊢; linarith only [h1],
      Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hu₂c := modSubOne_add_cases hp7 ha2 hs₂_lt; change (u₂ : ℤ) = _ at hu₂c
  have hu'_eq : (u' : ℤ) = q - 1 - (s₂ : ℤ) := by
    change (modSubOne p ((a : ℤ) + (s' : ℤ)) : ℤ) = _
    rw [coe_modSubOne_eq_emod hp2, show (a : ℤ) + (s' : ℤ) = (q - 1 - (s₂ : ℤ)) +
      q * (if a + s₂ < p - 1 then 0 else 1) by
        split_ifs at hu₂c ⊢ <;> dsimp [q] at hs'_eq ⊢ <;> omega,
      Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hsp_eq : alSp p a s' (2 - k₀) m = alSp p a s k₀ (d + m) := by
    have hdQ : (d : ℤ) = (k₀ - 2 - (s : ℤ)) / q + (k₀ - 2 - (u : ℤ)) / q + 2 := by
      rw [hd_eq, iwahoriClassicalRank_eq]
    unfold alSp; push_cast; rw [hdQ]; linear_combination h1 + h2 + hs'_eq + hu'_eq
  have hiff_s' : a + s' < p - 1 ↔ a + s₂ < p - 1 := by
    split_ifs at hu₂c <;> dsimp [q] at hs'_eq <;> omega
  have hts_sum : (urShift1 p a s' - deltaShift p a s') + (urShift2 p a s₂ - deltaShift p a s₂) =
      (p : ℤ) ∧ (urShift2 p a s' - deltaShift p a s') + (urShift1 p a s₂ - deltaShift p a s₂) =
      (p : ℤ) := by
    have hu'c := modSubOne_add_cases hp7 ha2 hs'_lt; change (u' : ℤ) = _ at hu'c
    rw [urShift1_eq, urShift2_eq, urShift1_eq, urShift2_eq]
    by_cases hlt : a + s₂ < p - 1
    · simp only [hlt, hiff_s'.mpr hlt, ↓reduceIte] at hu₂c hu'c ⊢
      constructor <;> dsimp [q] at hs'_eq hu'_eq <;> omega
    · have hnot : ¬ a + s' < p - 1 := fun h ↦ hlt (hiff_s'.mp h)
      simp only [hlt, hnot, ↓reduceIte] at hu₂c hu'c ⊢
      change (u' : ℤ) + deltaShift p a s' + 1 - deltaShift p a s' + _ = _ ∧
        _ + ((u₂ : ℤ) + deltaShift p a s₂ + 1 - deltaShift p a s₂) = _
      constructor <;> dsimp [q] at hs'_eq hu'_eq <;> omega
  have hkmax_pair : (kmaxInt p a s' (m : ℤ) - deltaShift p a s') +
      (kmaxInt p a s₂ (-(m : ℤ) - 1) - deltaShift p a s₂) = -3 := by
    have h2h : 2 * (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
    by_cases hmev : (m : ℤ) % 2 = 0
    · rw [kmaxInt_even hmev, kmaxInt_odd (by omega)]; linarith only [hts_sum.1, h2h]
    · rw [kmaxInt_odd hmev, kmaxInt_even (by omega)]; linarith only [hts_sum.2, h2h]
  have hkmax_diff : (kmaxInt p a s ((d + m : ℕ) : ℤ) - deltaShift p a s) -
      (kmaxInt p a s' (m : ℤ) - deltaShift p a s') = k₀ + (d : ℤ) - 1 := by
    linarith only [kmaxInt_alChar_sum hp7 ha2 hs hk rfl ((d + m : ℕ) : ℤ) (-(m : ℤ) - 1)
      (by push_cast; omega), hkmax_pair, hd_eq]
  have hR_eq : ∀ s'' k' r, alR p a s'' k' r = alSp p a s'' k' r +
      q * (kmaxInt p a s'' (r : ℤ) - deltaShift p a s'' - (r : ℤ)) := fun s'' k' r ↦ by
    unfold alR alSp; rw [ghostBaseWeight_int_eq hp2]; dsimp [q]; ring
  have hdm : ((d + m : ℕ) : ℤ) = (d : ℤ) + (m : ℤ) := Nat.cast_add d m
  have hRdiff : alR p a s k₀ (d + m) - alR p a s' (2 - k₀) m = q * (k₀ - 1) := by
    rw [hR_eq, hR_eq, hsp_eq]; linear_combination q * hkmax_diff - q * hdm
  have hsp_le_R' : alSp p a s k₀ (d + m) - q ≤ alR p a s' (2 - k₀) m := by
    rw [hR_eq, hsp_eq]; nlinarith only [hq, (kmaxInt_bounds hp7 ha1 ha2 hs'_lt m).2.2.2]
  have hR_lt_psp : alR p a s k₀ (d + m) < (p : ℤ) * alSp p a s k₀ (d + m) := by
    rw [hR_eq, ← hsp_eq]; have hpq : (p : ℤ) = q + 1 := by dsimp [q]; ring
    have hsp' : alSp p a s' (2 - k₀) m = 2 + (s' : ℤ) + (u' : ℤ) + q * (m : ℤ) - (2 - k₀) := rfl
    have hdiff_lt : kmaxInt p a s ((d + m : ℕ) : ℤ) - deltaShift p a s - ((d + m : ℕ) : ℤ) <
        alSp p a s' (2 - k₀) m := by
      rw [hsp']; linarith only [hkmax_diff, kmaxInt_sub_delta_lt hp7 ha2 hs'_lt m, hpq, hdm]
    nlinarith only [hq, hdiff_lt, hpq]
  have hL_sp : ∃ t₀ : ℤ, alR p a s' (2 - k₀) m + q = alSp p a s k₀ (d + m) + q * t₀ :=
    ⟨kmaxInt p a s' (m : ℤ) - deltaShift p a s' - (m : ℤ) + 1, by rw [hR_eq, hsp_eq]; ring⟩
  obtain ⟨hcard, himg, hmb, hms⟩ := arithProg_sets hp2 (R := alR p a s k₀ (d + m))
    (m := (k₀ - 1).toNat)
    (by have hk2 : (((k₀ - 1).toNat : ℕ) : ℤ) - 1 = k₀ - 2 := by omega
        rw [hk2]; dsimp [q] at hRdiff ⊢; linarith only [hRdiff]) hL_sp
  exact ⟨hsp_eq, hRdiff, hR_lt_psp, hsp_le_R', hL_sp, hcard, himg, hmb, hms⟩

private lemma theta_ip_decomp {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let s' := thetaS p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
    Disjoint ((ipIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀)))
      (apBig p L (k₀ - 1).toNat) ∧
    ((ipIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀))) ∪
      apBig p L (k₀ - 1).toNat =
        (ipIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)).image
        (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hs'_lt : thetaS p s k₀ < p - 1 := modSubOne_lt (by omega) _
  obtain ⟨hsp_eq, hRdiff, _, hsp_le_R', hL_sp, _, _, hmb, _⟩ := theta_ap_setup hp ha1 ha2 hs hk m
  refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_ipImage_iff hp ha1 ha2 hs'_lt] at hx1; rw [hmb] at hx2; linarith only [hx1.2.1, hx2.1,
        hq],
    ?_⟩
  ext x; rw [Finset.mem_union, mem_ipImage_iff hp ha1 ha2 hs'_lt, hmb,
    mem_ipImage_iff hp ha1 ha2 hs, hsp_eq]; constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, by nlinarith only [h2, hRdiff, hq, hk], h3⟩
    · exact ⟨by linarith only [h1, hsp_le_R'], h2, h3⟩
  · rintro ⟨h1, h2, t, rfl⟩
    by_cases hle : alSp p a s k₀ ((iwahoriClassicalRank p a s k₀).toNat + m) +
        ((p : ℤ) - 1) * t ≤ alR p a (thetaS p s k₀) (2 - k₀) m
    · exact Or.inl ⟨h1, hle, t, rfl⟩
    · obtain ⟨tR, htR⟩ := hL_sp; have hgt : tR - 1 < t := by nlinarith only [hq, hle, htR]
      exact Or.inr ⟨by nlinarith only [hq, htR, hgt], h2, t, rfl⟩

private lemma theta_im_decomp {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let s' := thetaS p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
    Disjoint ((imIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀)))
      (apSmall p L (k₀ - 1).toNat) ∧
    ((imIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀))) ∪
      apSmall p L (k₀ - 1).toNat =
        (imIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)).image
        (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hs'_lt : thetaS p s k₀ < p - 1 := modSubOne_lt (by omega) _
  obtain ⟨hsp_eq, hRdiff, hR_lt_psp, _, hL_sp, _, _, _, hms⟩ := theta_ap_setup hp ha1 ha2 hs hk m
  set d := (iwahoriClassicalRank p a s k₀).toNat; set s' := thetaS p s k₀
  have hB_th : alR p a s k₀ (d + m) - ((p : ℤ) - 1) * (k₀ - 2) =
      alR p a s' (2 - k₀) m + ((p : ℤ) - 1) := by linarith only [hRdiff]
  have hB' : alR p a s' (2 - k₀) m - ((p : ℤ) - 1) * (2 - k₀ - 2) =
      alR p a s k₀ (d + m) + ((p : ℤ) - 1) := by linarith only [hRdiff]
  refine ⟨Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rw [mem_imImage_iff hp ha1 ha2 hs'_lt] at hy1; rw [hms] at hy2
      linarith only [hy1.2.1, hy2.2.1, hB', hq], ?_⟩
  ext y; rw [Finset.mem_union, mem_imImage_iff hp ha1 ha2 hs'_lt, hms,
    mem_imImage_iff hp ha1 ha2 hs, hsp_eq]; constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, t, rfl⟩)
    · exact ⟨h1, by nlinarith only [h2, hB', hB_th, hRdiff, hq, hk], h3⟩
    · have hlt : alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t < alSp p a s k₀ (d + m) := by
        by_contra hge; push Not at hge
        linarith only [hR_lt_psp, h2, mul_le_mul_of_nonneg_left hge (show (0 : ℤ) ≤ p by omega)]
      exact ⟨hlt, by linarith only [h1, hB_th], t, rfl⟩
  · rintro ⟨h1, h2, t, rfl⟩
    by_cases hle : (p : ℤ) * (alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t) ≤ alR p a s k₀ (d + m)
    · exact Or.inr ⟨by linarith only [h2, hB_th], hle, t, rfl⟩
    · obtain ⟨tR, htR⟩ := hL_sp
      have hRth_sp : alR p a s k₀ (d + m) = alSp p a s k₀ (d + m) +
          ((p : ℤ) - 1) * (tR + (k₀ - 2)) := by linarith only [hRdiff, htR]
      have hpy_sp : (p : ℤ) * (alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t) =
          alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * (t + (alSp p a s k₀ (d + m) +
            ((p : ℤ) - 1) * t)) := by ring
      have hgt : tR + (k₀ - 2) < t + (alSp p a s k₀ (d + m) + ((p : ℤ) - 1) * t) := by
        nlinarith only [hq, hle, hRth_sp, hpy_sp]
      exact Or.inl ⟨h1, by nlinarith only [hq, hB', hRth_sp, hpy_sp, hgt], t, rfl⟩

private lemma theta_raw_noncong {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀)
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    ∀ m : ℕ, ghostVal p a s k₀ (iwahoriClassicalRank p a s k₀).toNat + (m : ℝ) * ((k₀ : ℝ) - 1) ≤
      ghostVal p a s k₀ ((iwahoriClassicalRank p a s k₀).toNat + m) := by
  have hp2 : 2 < p := by omega
  set d : ℕ := (iwahoriClassicalRank p a s k₀).toNat; set s' : ℕ := thetaS p s k₀
  have hs'_lt : s' < p - 1 := modSubOne_lt hp2 _
  have hcong' := (noncong_al_and_theta hp2 hcong).2
  have hstep : ∀ m : ℕ, (ghostVal p a s k₀ (d + m + 1) - ghostVal p a s k₀ (d + m)) -
      (ghostVal p a s' (2 - k₀) (m + 1) - ghostVal p a s' (2 - k₀) m) = (k₀ : ℝ) - 1 := by
    intro m
    obtain ⟨_, _, _, _, _, hcard, himg, hmb, hms⟩ := theta_ap_setup hp ha1 ha2 hs hk m
    obtain ⟨hdisj_p, hunion_p⟩ := theta_ip_decomp hp ha1 ha2 hs hk m
    obtain ⟨hdisj_m, hunion_m⟩ := theta_im_decomp hp ha1 ha2 hs hk m
    have hV1 := ghostVal_succ_sub hp ha1 ha2 hs (d + m) hcong
    have hV2 := ghostVal_succ_sub hp ha1 ha2 hs'_lt m hcong'
    rw [← hunion_p, ← hunion_m, Finset.sum_union hdisj_p, Finset.sum_union hdisj_m] at hV1
    have hps := sum_intVal_sub_p_scaling (p := p)
      (fun h0 ↦ notMem_zero_of_alSp_noncong hp2 hcong (d + m) ((hmb 0).mp h0).2.2 rfl)
      (fun h0 ↦ notMem_zero_of_alSp_noncong hp2 hcong (d + m) ((hms 0).mp h0).2.2 rfl) himg
    rw [hcard] at hps
    have hk_r : (((k₀ - 1).toNat : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
      exact_mod_cast (show (((k₀ - 1).toNat : ℕ) : ℤ) = k₀ - 1 by omega)
    linarith only [hV1, hV2, hps, hk_r]
  have heq : ∀ m : ℕ, ghostVal p a s k₀ (d + m) =
      ghostVal p a s k₀ d + (m : ℝ) * ((k₀ : ℝ) - 1) + ghostVal p a s' (2 - k₀) m := by
    intro m; induction m with
    | zero =>
      have h0 : ghostVal p a s' (2 - k₀) 0 = 0 := by unfold ghostVal; rw [ghostCoeffPoly_zero]; simp
      simp [h0]
    | succ m ih =>
      have hs' := hstep m; rw [show d + (m + 1) = d + m + 1 by omega]; push_cast; linarith
  intro m
  have hnn : 0 ≤ ghostVal p a s' (2 - k₀) m :=
    padicNormAddVal_zp_nonneg (ghostCoeffPoly_eval_val_ne_zero (by omega) hcong' m)
  linarith only [heq m, hnn]

private lemma isConvexSeq_affine (a b : ℝ) :
    TauCeti.IsConvexSeq (fun n : ℕ ↦ WithTop.some (a + b * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le]
  refine ⟨by rw [show {n : ℕ | WithTop.some (a + b * (n : ℝ)) ≠ ⊤} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]; exact Set.ordConnected_univ,
    fun n _ _ ↦ by
      change 2 * (a + b * ((n + 1 : ℕ) : ℝ)) ≤ (a + b * (n : ℝ)) + (a + b * ((n + 2 : ℕ) : ℝ))
      push_cast; linarith⟩

private lemma lce_truncate_of_supporting_line {v : ℕ → WithTop ℝ} {d : ℕ} {vd c : ℝ}
    (hfin : ∀ n, v n ≠ ⊤) (hvd : v d = WithTop.some vd)
    (hsupp : ∀ n : ℕ, WithTop.some (vd + ((n : ℝ) - (d : ℝ)) * c) ≤ v n) :
    ∀ n ≤ d, TauCeti.lowerConvexEnvelope v n =
      TauCeti.lowerConvexEnvelope (fun m ↦ if m ≤ d then v m else ⊤) n := by
  let trunc : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then v m else ⊤
  let L : ℕ → WithTop ℝ := fun m ↦ WithTop.some (vd - (d : ℝ) * c + c * (m : ℝ))
  have hL_eq : ∀ m : ℕ, L m = WithTop.some (vd + ((m : ℝ) - (d : ℝ)) * c) := fun m ↦
    congrArg WithTop.some (by ring)
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_iff.mpr ⟨vd - (d : ℝ) * c, c, fun n ↦ (hL_eq n).trans_le (hsupp n)⟩
  have htr_adm : TauCeti.IsAdmissible trunc :=
    TauCeti.isAdmissible_of_forall_gt (p := d) fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]
  have hle1 : TauCeti.lowerConvexEnvelope v ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.lowerConvexEnvelope_mono hv_adm fun m ↦ by dsimp [trunc]; split_ifs <;> simp
  have hL_le_lce : L ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.le_lowerConvexEnvelope (isConvexSeq_affine (vd - (d : ℝ) * c) c) fun m ↦ by
      change L m ≤ if m ≤ d then v m else ⊤
      split_ifs <;> [exact (hL_eq m).trans_le (hsupp m); exact le_top]
  have hlce_d : TauCeti.lowerConvexEnvelope trunc d = WithTop.some vd := by
    rw [TauCeti.lowerConvexEnvelope_eq_of_forall_gt (a := trunc) (p := d)
      fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]]; dsimp [trunc]; simp [hvd]
  have hlce_ne : ∀ m ≤ d, TauCeti.lowerConvexEnvelope trunc m ≠ ⊤ := fun m hm ↦
    (TauCeti.lowerConvexEnvelope_ne_top_iff htr_adm).mpr
      ⟨0, Nat.zero_le m, d, hm, by dsimp [trunc]; simp [hfin 0], by dsimp [trunc]; simp [hfin d]⟩
  let g : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m
  have hg_ne : ∀ m, g m ≠ ⊤ := fun m ↦ by
    dsimp [g]; split_ifs with hm <;> [exact hlce_ne m hm; exact WithTop.coe_ne_top]
  have hg_conv : TauCeti.IsConvexSeq g := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    have hg_dom : {n : ℕ | g n ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hg_ne
    refine ⟨by rw [hg_dom]; exact Set.ordConnected_univ, fun n _ _ ↦ ?_⟩
    by_cases h1 : n + 2 ≤ d
    · dsimp [g]; simp only [show n ≤ d by omega, show n + 1 ≤ d by omega, h1, ↓reduceIte]
      exact (TauCeti.isConvexSeq_iff_two_mul_le.mp
        (TauCeti.isConvexSeq_lowerConvexEnvelope trunc)).2 n (hlce_ne n (by omega))
        (hlce_ne (n + 2) h1)
    · by_cases h2 : d ≤ n
      · dsimp [g]; simp only [show ¬ n + 1 ≤ d by omega, show ¬ n + 2 ≤ d by omega, ↓reduceIte]
        by_cases hdn : n = d
        · rw [hdn, ite_eq_left le_rfl, hlce_d]
          change 2 * (vd - (d : ℝ) * c + c * ((d + 1 : ℕ) : ℝ)) ≤
            vd + (vd - (d : ℝ) * c + c * ((d + 2 : ℕ) : ℝ)); push_cast; linarith
        · rw [ite_eq_right (by omega)]
          change 2 * (vd - (d : ℝ) * c + c * ((n + 1 : ℕ) : ℝ)) ≤
            (vd - (d : ℝ) * c + c * (n : ℝ)) + (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
          push_cast; linarith
      · have hnd : n + 1 = d := by omega
        dsimp [g]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), hnd, hlce_d]
        have hprev := hL_le_lce n
        rw [← WithTop.coe_untop₀_of_ne_top (hlce_ne n (by omega))] at hprev
        have hprev' := WithTop.coe_le_coe.mp hprev
        change 2 * vd ≤ (TauCeti.lowerConvexEnvelope trunc n).untop₀ +
          (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
        have hcd : c * ((n : ℝ) + 1) = c * (d : ℝ) := congrArg (c * ·) (by exact_mod_cast hnd)
        push_cast; linarith
  have hle2 := TauCeti.le_lowerConvexEnvelope hg_conv fun m ↦ by
    change (if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m) ≤ v m
    split_ifs with hm
    · exact (TauCeti.lowerConvexEnvelope_le htr_adm m).trans (by dsimp [trunc]; simp [hm])
    · exact hL_eq m ▸ hsupp m
  intro n hn; exact le_antisymm (hle1 n) (by simpa [g, hn] using hle2 n)

private lemma isConvexSeq_add_affine {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h) (α β : ℝ) :
    TauCeti.IsConvexSeq (fun n ↦ h n + WithTop.some (α + β * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le] at hh ⊢
  have hne : ∀ n, h n + WithTop.some (α + β * (n : ℝ)) ≠ ⊤ ↔ h n ≠ ⊤ := fun n ↦ by
    cases h n with
    | top => simp
    | coe r => exact ⟨fun _ ↦ WithTop.coe_ne_top, fun _ ↦ WithTop.coe_ne_top⟩
  refine ⟨by convert hh.1 using 1; ext n; exact hne n, fun n hn0 hn2 ↦ ?_⟩
  rw [hne] at hn0 hn2; have hn1 : h (n + 1) ≠ ⊤ := hh.1.out hn0 hn2 ⟨by omega, by omega⟩
  have hun : ∀ m, h m ≠ ⊤ → (h m + WithTop.some (α + β * (m : ℝ))).untop₀ =
      (h m).untop₀ + (α + β * (m : ℝ)) := fun m hm ↦ by
    cases hm_eq : h m with
    | top => exact (hm hm_eq).elim
    | coe r => rfl
  rw [hun n hn0, hun (n + 1) hn1, hun (n + 2) hn2]; have := hh.2 n hn0 hn2; push_cast; linarith

private lemma lce_add_affine {A : ℕ → WithTop ℝ} (hA : TauCeti.IsAdmissible A) (α β : ℝ) :
    TauCeti.lowerConvexEnvelope (fun n ↦ A n + WithTop.some (α + β * (n : ℝ))) =
      fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ)) := by
  let B : ℕ → WithTop ℝ := fun n ↦ A n + WithTop.some (α + β * (n : ℝ))
  have hadd : ∀ x y : ℝ, WithTop.some x + WithTop.some y = WithTop.some (x + y) := fun _ _ ↦ rfl
  have hB : TauCeti.IsAdmissible B := by
    rw [TauCeti.isAdmissible_iff] at hA ⊢; obtain ⟨c, m, hcm⟩ := hA
    refine ⟨c + α, m + β, fun n ↦ ?_⟩
    change WithTop.some (c + α + (m + β) * (n : ℝ)) ≤ A n + WithTop.some (α + β * (n : ℝ))
    rw [show c + α + (m + β) * (n : ℝ) = c + m * (n : ℝ) + (α + β * (n : ℝ)) by ring, ← hadd]
    exact add_le_add (hcm n) le_rfl
  have hle1 : (fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope B := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope A) α β)
    fun n ↦ add_le_add (TauCeti.lowerConvexEnvelope_le hA n) le_rfl
  have hle2' : (fun n ↦ TauCeti.lowerConvexEnvelope B n + WithTop.some (-α + (-β) * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope A := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope B) (-α) (-β)) fun n ↦ by
      have h1 := add_le_add (TauCeti.lowerConvexEnvelope_le hB n)
        (le_rfl : WithTop.some (-α + (-β) * (n : ℝ)) ≤ _)
      change _ ≤ A n + WithTop.some (α + β * (n : ℝ)) + WithTop.some (-α + (-β) * (n : ℝ)) at h1
      rw [add_assoc, hadd, show α + β * (n : ℝ) + (-α + (-β) * (n : ℝ)) = 0 by ring] at h1
      exact h1.trans_eq (add_zero _)
  ext n; refine le_antisymm ?_ (hle1 n)
  have h2 := add_le_add (hle2' n) (le_rfl : WithTop.some (α + β * (n : ℝ)) ≤ _)
  rw [add_assoc, hadd, show -α + (-β) * (n : ℝ) + (α + β * (n : ℝ)) = 0 by ring] at h2
  exact (add_zero _).symm.trans_le h2

private lemma ghostNewtonPolygon_at_weightPoint {p : ℕ} [Fact p.Prime] (a s : ℕ) (k₀ : ℤ) :
    ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) =
      TauCeti.lowerConvexEnvelope fun n ↦ padicNormAddVal p ℚ_[p]
        (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) := by
  rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]; congr 1; ext n
  rw [coeff_evalGhostSeries]; congr 1
  exact (Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
    PadicInt.Coe.ringHom (weightPoint p k₀)).symm

/-- **Atkin–Lehner slope pairing** (Liu–Truong–Xiao–Zhao, Proposition 4.18(2), proved
unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, `2 ≤ k_0`
not congruent to `ghostBaseWeight p a s` modulo `p - 1`, and `i < (d_{k_0}^{Iw}).toNat`, the
`i`-th ghost slope for `s` and the `(d_{k_0}^{Iw} - 1 - i)`-th ghost slope for
`s_2 = {k_0 - 2 - a - s}` sum to `k_0 - 1`. -/
theorem ghostAtkinLehnerPairing
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k₀ : ℤ) (i : ℕ) (hk : 2 ≤ k₀)
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0)
    (hi : i < (iwahoriClassicalRank p a s k₀).toNat) :
    ghostClassicalSlope p a s k₀ i +
      ghostClassicalSlope p a (modSubOne p (k₀ - 2 - (a : ℤ) - (s : ℤ))) k₀
        ((iwahoriClassicalRank p a s k₀).toNat - 1 - i) = (k₀ : ℝ) - 1 := by
  have hp2 : 2 < p := by omega
  set s₂ := alChar p a s k₀; have hs₂_lt : s₂ < p - 1 := alChar_lt hp2 k₀
  have hcong₂ := (noncong_al_and_theta hp2 hcong).1
  obtain ⟨_, _, hrank₂, _, _⟩ := alChar_div_identities (a := a) hp hs hk
  set d : ℕ := (iwahoriClassicalRank p a s k₀).toNat
  have hd₂ : (iwahoriClassicalRank p a s₂ k₀).toNat = d := by dsimp [d]; rw [hrank₂]
  let seq : ℕ → ℕ → WithTop ℝ := fun s' r ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s' r).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
  have hseq_eq : ∀ s', (k₀ - (ghostBaseWeight p a s' : ℤ)) % ((p : ℤ) - 1) ≠ 0 →
      ∀ r, seq s' r = WithTop.some (ghostVal p a s' k₀ r) := fun s' hc r ↦ by
    dsimp [seq]; unfold ghostVal; exact (WithTop.coe_untop₀_of_ne_top (by
      rw [padicNormAddVal_apply_of_ne_zero (ghostCoeffPoly_eval_val_ne_zero (by omega) hc r)]
      exact WithTop.coe_ne_top)).symm
  have hraw1 := al_raw_noncong hp ha1 ha2 hs hk hcong
  have htrunc : ∀ s' : ℕ, s' < p - 1 → (k₀ - (ghostBaseWeight p a s' : ℤ)) % ((p : ℤ) - 1) ≠ 0 →
      (iwahoriClassicalRank p a s' k₀).toNat = d →
      ∀ n ≤ d, TauCeti.lowerConvexEnvelope (seq s') n =
        TauCeti.lowerConvexEnvelope (fun m ↦ if m ≤ d then seq s' m else ⊤) n := by
    intro s' hs' hc' hd'
    have hraw := al_raw_noncong hp ha1 ha2 hs' hk hc'; rw [hd'] at hraw
    have hth := theta_raw_noncong hp ha1 ha2 hs' hk hc'; rw [hd'] at hth
    have hsd : ghostVal p a s' k₀ d + ghostVal p a (alChar p a s' k₀) k₀ d =
        (d : ℝ) * ((k₀ : ℝ) - 1) := by
      have h0 : ghostVal p a (alChar p a s' k₀) k₀ 0 = 0 := by
        unfold ghostVal; rw [ghostCoeffPoly_zero]; simp
      have hd1 := hraw d le_rfl; rw [Nat.sub_self, h0] at hd1; linarith
    refine lce_truncate_of_supporting_line (c := (k₀ : ℝ) - 1)
      (fun r ↦ by rw [hseq_eq s' hc' r]; exact WithTop.coe_ne_top) (hseq_eq s' hc' d) fun n ↦ ?_
    rw [hseq_eq s' hc' n]; refine WithTop.coe_le_coe.mpr ?_
    by_cases hnd : n ≤ d
    · have hnn := padicNormAddVal_zp_nonneg (ghostCoeffPoly_eval_val_ne_zero (by omega)
        (noncong_al_and_theta hp2 hc').1 (d - n))
      change 0 ≤ ghostVal p a (alChar p a s' k₀) k₀ (d - n) at hnn; linarith [hraw n hnd, hsd]
    · have hge := hth (n - d); rwa [show d + (n - d) = n by omega, Nat.cast_sub (by omega)] at hge
  have htrunc1 := htrunc s hs hcong rfl; have htrunc2 := htrunc s₂ hs₂_lt hcong₂ hd₂
  let tr₂ : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then seq s₂ m else ⊤
  let tr₂_ref : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then tr₂ (d - m) else ⊤
  have htr1_eq : (fun m ↦ if m ≤ d then seq s m else ⊤) =
      fun m ↦ tr₂_ref m + WithTop.some (-ghostVal p a s₂ k₀ d + ((k₀ : ℝ) - 1) * (m : ℝ)) := by
    ext m; dsimp [tr₂_ref, tr₂]
    by_cases hmd : m ≤ d
    · simp only [hmd, Nat.sub_le, ↓reduceIte, hseq_eq s hcong m, hseq_eq s₂ hcong₂ (d - m)]
      exact congrArg WithTop.some (by linarith [hraw1 m hmd])
    · simp [hmd]
  have htr₂_gt : ∀ m, d < m → tr₂ m = ⊤ := fun m hm ↦ by dsimp [tr₂]; simp [not_le.mpr hm]
  have href_adm : TauCeti.IsAdmissible tr₂_ref :=
    TauCeti.isAdmissible_of_forall_gt (p := d) fun m hm ↦ by dsimp [tr₂_ref]; simp [not_le.mpr hm]
  have hNP_eq : ∀ n ≤ d, (ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) n).untop₀ =
      (ghostNewtonPolygon p a s₂ ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (d - n)).untop₀ +
        ((k₀ : ℝ) - 1) * (n : ℝ) - ghostVal p a s₂ k₀ d := fun n hn ↦ by
    rw [ghostNewtonPolygon_at_weightPoint, ghostNewtonPolygon_at_weightPoint]
    have hl1 : TauCeti.lowerConvexEnvelope (seq s) n = TauCeti.lowerConvexEnvelope (seq s₂) (d - n)
        + WithTop.some (-ghostVal p a s₂ k₀ d + ((k₀ : ℝ) - 1) * (n : ℝ)) := by
      rw [htrunc1 n hn, htr1_eq, lce_add_affine href_adm (-ghostVal p a s₂ k₀ d) ((k₀ : ℝ) - 1)]
      dsimp only
      rw [htrunc2 (d - n) (Nat.sub_le d n), show TauCeti.lowerConvexEnvelope tr₂_ref n =
        if n ≤ d then TauCeti.lowerConvexEnvelope tr₂ (d - n) else ⊤ from
        congrFun (TauCeti.lowerConvexEnvelope_reflect htr₂_gt) n, ite_eq_left hn]
    have htr2_ne : TauCeti.lowerConvexEnvelope tr₂ (d - n) ≠ ⊤ :=
      (TauCeti.lowerConvexEnvelope_ne_top_iff (TauCeti.isAdmissible_of_forall_gt htr₂_gt)).mpr
        ⟨0, Nat.zero_le _, d, Nat.sub_le d n,
          by dsimp [tr₂]; simp [hseq_eq s₂ hcong₂ 0], by dsimp [tr₂]; simp [hseq_eq s₂ hcong₂ d]⟩
    change (TauCeti.lowerConvexEnvelope (seq s) n).untop₀ = _; rw [hl1]
    cases hEq : TauCeti.lowerConvexEnvelope (seq s₂) (d - n) with
    | top => rw [htrunc2 (d - n) (Nat.sub_le d n)] at hEq; exact (htr2_ne hEq).elim
    | coe r =>
      change r + (-ghostVal p a s₂ k₀ d + ((k₀ : ℝ) - 1) * (n : ℝ)) =
        r + ((k₀ : ℝ) - 1) * (n : ℝ) - ghostVal p a s₂ k₀ d; ring
  rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, TauCeti.unitSlope_def, TauCeti.unitSlope_def]
  change (ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (i + 1)).untop₀ -
      (ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) i).untop₀ +
      ((ghostNewtonPolygon p a s₂ ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (d - 1 - i + 1)).untop₀ -
        (ghostNewtonPolygon p a s₂ ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) (d - 1 - i)).untop₀) = _
  rw [hNP_eq (i + 1) (by omega), hNP_eq i (by omega),
    show d - 1 - i + 1 = d - i by omega, show d - (i + 1) = d - 1 - i by omega]
  push_cast; ring

/-! ### 5. Non-degeneracy witnesses -/

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 11 0 + ghostClassicalSlope 7 2 (modSubOne 7 (11 - 2 - 2 - 0)) 11
      ((iwahoriClassicalRank 7 2 0 11).toNat - 1 - 0) = (11 : ℝ) - 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostAtkinLehnerPairing 7 (a := 2) (s := 0) (by decide) (by decide) (by decide)
    (by decide) 11 0 (by decide) (by simp only [ghostBaseWeight_eq, modSubOne_eq]; decide)
    (by simp only [iwahoriClassicalRank_eq, modSubOne_eq]; decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (padicNormAddVal 7 ℚ_[7] (((ghostHatFactor 7 2 0 ((2 * ((1 : ℕ) : ℤ) + 2 -
      2 * deltaShift 7 2 0 - unramifiedClassicalRank 7 2 0 1 - ((0 : ℕ) : ℤ)).toNat) {1}).eval
      (weightPoint 7 (ghostWeight 7 2 0 1 : ℤ)) : ℤ_[7]) : ℚ_[7])).untop₀ -
    (padicNormAddVal 7 ℚ_[7] (((ghostHatFactor 7 2 0 ((unramifiedClassicalRank 7 2 0 1 +
      ((0 : ℕ) : ℤ)).toNat) {1}).eval (weightPoint 7 (ghostWeight 7 2 0 1 : ℤ)) : ℤ_[7]) :
      ℚ_[7])).untop₀ =
      ((ghostWeight 7 2 0 1 : ℝ) - 2) * ((newClassicalRank 7 2 0 1 : ℝ) / 2 - ((0 : ℕ) : ℝ)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostPuncturedDuality 7 (a := 2) (s := 0) (by decide) (by decide) (by decide) (by decide)
    1 0 (by simp only [newClassicalRank_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq,
      deltaShift_eq, modSubOne_eq]; decide)

end PaperLib.ModularForm.GhostSeries
