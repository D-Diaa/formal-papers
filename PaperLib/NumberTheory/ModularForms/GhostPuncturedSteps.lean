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
import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg

/-!
# Punctured Ghost Polynomial Valuation Steps under Atkin–Lehner and Theta Shifts

This module establishes the `p`-adic valuation step identities for punctured Bergdall–Pollack
ghost polynomials `g_{n, \hat S}(w_{k₀})` under the Atkin–Lehner involution `s ↦ {k₀ - 2 - a - s}`
and the `θ`-shift `(s, k₀) ↦ ({s + 1 - k₀}, 2 - k₀)` at both congruent and non-congruent
classical weights `k₀ ≥ 2`.

## Main definitions

* `PaperLib.ModularForm.GhostSeries.ghostAlChar`: Atkin–Lehner dual character shift
  `{k₀ - 2 - a - s}`.
* `PaperLib.ModularForm.GhostSeries.ghostThetaShiftChar`: `θ`-shifted character `{s + 1 - k₀}`.
* `PaperLib.ModularForm.GhostSeries.ghostHatVal`: real `p`-adic valuation
  `v_p(g_{r, \hat S}(w_{k₀}))`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostHatVal_noncong_al_step`: Atkin–Lehner increment pairing at
  non-congruent weights `k₀ ≥ 2`.
* `PaperLib.ModularForm.GhostSeries.ghostHatVal_congruent_al_step`: Atkin–Lehner increment pairing
  at congruent weights `k₀ = ghostWeight p a s k_bullet` for `n < d_ur`.
* `PaperLib.ModularForm.GhostSeries.ghostHatVal_noncong_theta_eq`: `θ`-shift valuation identity at
  non-congruent weights `k₀ ≥ 2`.
* `PaperLib.ModularForm.GhostSeries.ghostHatVal_congruent_theta_eq`: `θ`-shift valuation identity at
  congruent weights `k₀ = ghostWeight p a s k_bullet`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 4.18.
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
      padicNormAddVal_apply_of_ne_zero (show ((-x : ℤ) : ℚ_[p]) ≠ 0 by
        simpa using neg_ne_zero.mpr hx')]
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
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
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

/-! ### 2. Rank nonnegativity, `ghostExp` increments, and `ghostUnramifiedKmax` arithmetic -/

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

private lemma deltaShift_bounds_five {p a s : ℕ} (hp : 5 ≤ p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hu_lt := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + (s : ℤ))
  rw [deltaShift_eq]
  have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  exact ⟨Int.ediv_nonneg (by positivity) (by omega), by omega⟩

private lemma modSubOne_add_cases {p a s : ℕ} (hp : 5 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) else (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
  rw [coe_modSubOne_eq_emod (by omega)]; split_ifs with hlt
  · exact Int.emod_eq_of_lt (by positivity) (by omega)
  · conv_lhs => rw [show (a : ℤ) + (s : ℤ) =
      ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + ((p : ℤ) - 1) by ring]
    rw [Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma urShift_relations_five {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    deltaShift p a s ≤ urShift1 p a s ∧ urShift1 p a s ≤ (p : ℤ) - 2 ∧
    urShift1 p a s + 3 ≤ urShift2 p a s ∧ urShift2 p a s ≤ urShift1 p a s + (p : ℤ) - 2 ∧
    urShift2 p a s ≤ (p : ℤ) + deltaShift p a s := by
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have hu := modSubOne_add_cases hp ha2 hs
  by_cases has : a + s < p - 1
  · simp only [has, ↓reduceIte] at hu
    have hd_iff : deltaShift p a s = 1 → p - 1 ≤ a + 2 * s := fun h1 ↦ by
      by_contra hlt; rw [deltaShift_eq, hu] at h1
      have := Int.ediv_eq_zero_of_lt (a := (s : ℤ) + ((a : ℤ) + (s : ℤ))) (b := (p : ℤ) - 1)
        (by omega) (by omega); omega
    rw [urShift1_eq, urShift2_eq, ite_eq_left has, ite_eq_left has]
    by_cases h1 : deltaShift p a s = 1 <;> [have := hd_iff h1; skip] <;> omega
  · simp only [has, ↓reduceIte] at hu
    rw [urShift1_eq, urShift2_eq, ite_eq_right has, ite_eq_right has, hu]; omega

private lemma urShift_sum_eq {p a s : ℕ} (hp : 5 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    urShift1 p a s + urShift2 p a s =
      (ghostBaseWeight p a s : ℤ) - 2 + ((p : ℤ) + 1) * deltaShift p a s + 2 := by
  have hu := modSubOne_add_cases hp ha2 hs
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)
  have : ((p : ℤ) + 1) * deltaShift p a s =
      ((p : ℤ) - 1) * deltaShift p a s + 2 * deltaShift p a s := by ring
  rw [urShift1_eq, urShift2_eq]; split_ifs with h <;> simp only [h, ↓reduceIte] at hu <;> omega

/-- Nonnegativity of `unramifiedClassicalRank` for `5 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`. -/
theorem unramifiedClassicalRank_nonneg_of_five_le {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb : ℕ) : 0 ≤ unramifiedClassicalRank p a s kb := by
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have ⟨_, _, _, _, ht2⟩ := urShift_relations_five hp ha1 ha2 hs
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((kb : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((kb : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

/-- Nonnegativity of `unramifiedClassicalRank` for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`. -/
theorem unramifiedClassicalRank_nonneg {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb : ℕ) : 0 ≤ unramifiedClassicalRank p a s kb :=
  unramifiedClassicalRank_nonneg_of_five_le (by omega) ha1 ha2 hs kb

/-- Every congruent ghost weight with positive Iwahori rank satisfies `3 ≤ ghostWeight p a s kb`. -/
theorem three_le_ghostWeight_of_pos_iwahori {p a s kb : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (hpos : 0 < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s) :
    3 ≤ (ghostWeight p a s kb : ℤ) := by
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)
  have hu := modSubOne_add_cases (by omega) ha2 hs
  have hge2 : 2 ≤ (ghostWeight p a s kb : ℤ) := by rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  by_contra hlt
  have hle2 : (ghostWeight p a s kb : ℤ) = 2 := by omega
  have hkb0 : kb = 0 := by
    rw [ghostWeight_eq, ghostBaseWeight_eq] at hle2
    have : 4 * kb ≤ (p - 1) * kb := Nat.mul_le_mul_right kb (by omega)
    omega
  subst hkb0
  have hbw2 : (ghostBaseWeight p a s : ℤ) = 2 := by simpa [ghostWeight_zero] using hle2
  have ⟨hd0', hd1'⟩ := deltaShift_bounds_five (a := a) (by omega) hs
  have hd0 : deltaShift p a s = 0 := by push_cast at hpos; omega
  rw [hd0, hbw2] at hbw; split_ifs at hu <;> omega

private lemma ghostExp_succ_sub {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (n kb : ℕ) :
    ((ghostExp p a s (n + 1) kb : ℤ) - (ghostExp p a s n kb : ℤ)) =
      (if unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (kb : ℤ)
        then (1 : ℤ) else 0) -
      (if (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
          (n : ℤ) < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb
        then (1 : ℤ) else 0) := by
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
  rw [ghostExp_eq, ghostExp_eq]
  rcases n with _ | n
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_one]
    split_ifs <;> omega
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; split_ifs <;> omega

private lemma ur_sum_le_iff_kmax {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (kb m : ℤ) :
    ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ m) ↔
      kb ≤ ghostUnramifiedKmax p a s m := by
  have ⟨_, _, ht12, ht12u, _⟩ := urShift_relations_five hp7 ha1 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set Q : ℤ := (p : ℤ) + 1; have hQ : 0 < Q := by dsimp [Q]; omega
  have h2h : 2 * (Q / 2) = Q := by dsimp [Q]; omega
  set a1 : ℤ := (kb - urShift1 p a s) / Q; set a2 : ℤ := (kb - urShift2 p a s) / Q
  have ha2_le_a1 : a2 ≤ a1 := Int.ediv_le_ediv hQ (by omega)
  have ha1_sub : a1 - 1 ≤ a2 := by
    rw [show a1 - 1 = (kb - urShift1 p a s - Q) / Q by
      rw [show kb - urShift1 p a s - Q = kb - urShift1 p a s + (-1) * Q by ring,
        Int.add_mul_ediv_right _ _ hQ.ne']; ring]
    exact Int.ediv_le_ediv hQ (by omega)
  have hed_lt : ∀ t q : ℤ, (kb - t) / Q < q ↔ kb ≤ q * Q + t - 1 := fun t q ↦
    ⟨fun hlt ↦ by
      have hm := Int.emod_def (kb - t) Q; have hmlt := Int.emod_lt_of_pos (kb - t) hQ
      dsimp only [Q] at hm hmlt hlt ⊢; nlinarith,
     fun hle ↦ Int.ediv_lt_of_lt_mul hQ (by linarith)⟩
  set q : ℤ := m / 2
  by_cases hev : m % 2 = 0
  · rw [ghostUnramifiedKmax_even hev, show ((p : ℤ) + 1) / 2 * m = q * Q by
        calc (Q / 2) * m = q * (2 * (Q / 2)) := by rw [show m = 2 * q by omega]; ring
          _ = q * Q := by rw [h2h], show a1 + a2 + 2 ≤ m ↔ a1 < q by omega]
    exact hed_lt (urShift1 p a s) q
  · rw [ghostUnramifiedKmax_odd hev, show ((p : ℤ) + 1) / 2 * (m - 1) = q * Q by
        calc (Q / 2) * (m - 1) = q * (2 * (Q / 2)) := by rw [show m = 2 * q + 1 by omega]; ring
          _ = q * Q := by rw [h2h], show a1 + a2 + 2 ≤ m ↔ a2 < q by omega]
    exact hed_lt (urShift2 p a s) q

private lemma im_cond_iff_mul_p {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (kb : ℤ) :
    ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s -
        ((kb - urShift1 p a s) / ((p : ℤ) + 1) + (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔
      ghostUnramifiedKmax p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * kb := by
  have htsum := urShift_sum_eq hp7 ha2 hs
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  set q : ℤ := ((p : ℤ) + 1) / 2
  have h2q : 2 * q = (p : ℤ) + 1 := by dsimp [q]; omega
  have hpq : (p : ℤ) = 2 * q - 1 := by omega
  rw [show ((n : ℤ) < 2 * kb + 2 - 2 * deltaShift p a s - ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2)) ↔ ((kb - urShift1 p a s) / ((p : ℤ) + 1) +
        (kb - urShift2 p a s) / ((p : ℤ) + 1) + 2 ≤ 2 * kb - 2 * deltaShift p a s - (n : ℤ) + 1) by
      omega, ur_sum_le_iff_kmax hp7 ha1 ha2 hs]
  have htsum' : urShift1 p a s + urShift2 p a s =
      (ghostBaseWeight p a s : ℤ) - 2 + 2 * q * deltaShift p a s + 2 := by
    rw [← h2q] at htsum; exact htsum
  by_cases hn_ev : (n : ℤ) % 2 = 0
  · rw [ghostUnramifiedKmax_even hn_ev, ghostUnramifiedKmax_odd (by omega),
      show ((p : ℤ) + 1) / 2 = q from rfl, hpq]
    constructor <;> intro H <;> linarith
  · rw [ghostUnramifiedKmax_odd hn_ev, ghostUnramifiedKmax_even (by omega),
      show ((p : ℤ) + 1) / 2 = q from rfl, hpq]
    constructor <;> intro H <;> linarith

private lemma kmax_bounds {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) :
    -((p : ℤ) - 1) ≤ ghostUnramifiedKmax p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ∧
      ghostUnramifiedKmax p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤
        (p : ℤ) * ((n : ℤ) + deltaShift p a s) ∧
      ghostUnramifiedKmax p a s (n : ℤ) < (ghostSupportBound p n : ℤ) ∧
      (n : ℤ) + deltaShift p a s - 1 ≤ ghostUnramifiedKmax p a s (n : ℤ) := by
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  have hdb := deltaShift_bounds_five (a := a) hp7 hs
  have ⟨_, _, _, _, _ht2_le⟩ := urShift_relations_five hp7 ha1 ha2 hs
  have hu := modSubOne_add_cases hp7 ha2 hs
  have hbw := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)
  have _hdiff1 : urShift1 p a s - 1 - ((ghostBaseWeight p a s : ℤ) - 2) ≤
      (p : ℤ) * deltaShift p a s := by
    have hle : urShift1 p a s ≤ (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1 := by
      rw [urShift1_eq]; split_ifs <;> omega
    linarith
  have hdiff2 : urShift2 p a s - 1 - ((ghostBaseWeight p a s : ℤ) - 2) ≤
      (p : ℤ) * deltaShift p a s + 1 := by
    have _hpd : (p : ℤ) * deltaShift p a s =
        ((p : ℤ) - 1) * deltaShift p a s + deltaShift p a s := by ring
    rw [urShift2_eq]; split_ifs with h <;> simp only [h, ↓reduceIte] at hu <;> linarith
  have _ht1 : deltaShift p a s ≤ urShift1 p a s ∧ urShift1 p a s ≤ (p : ℤ) - 1 + deltaShift p a s :=
    by rw [urShift1_eq]; have :=
      modSubOne_lt (by omega : 2 < p) ((a : ℤ) + (s : ℤ)); split_ifs <;> omega
  have _ht2 : deltaShift p a s + 1 ≤ urShift2 p a s ∧ urShift2 p a s ≤ (p : ℤ) + deltaShift p a s :=
    by rw [urShift2_eq]; split_ifs <;> omega
  set q : ℤ := ((p : ℤ) + 1) / 2
  have hh : 2 * q = (p : ℤ) + 1 := by dsimp [q]; omega
  have _hbw_ge : 2 ≤ (ghostBaseWeight p a s : ℤ) := by rw [ghostBaseWeight_eq]; omega
  have hbw_lt : (ghostBaseWeight p a s : ℤ) ≤ (p : ℤ) := by
    rw [ghostBaseWeight_eq]; have := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + 2 * (s : ℤ)); omega
  rw [show (ghostSupportBound p n : ℤ) = ((p : ℤ) + 1) * ((n : ℤ) + 2) by
    rw [ghostSupportBound_eq]; push_cast; ring]
  by_cases hn_ev : (n : ℤ) % 2 = 0
  · rw [ghostUnramifiedKmax_even hn_ev, show ((p : ℤ) + 1) / 2 = q from rfl]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [ghostUnramifiedKmax_odd hn_ev, show ((p : ℤ) + 1) / 2 = q from rfl]
    have : 1 ≤ (n : ℤ) := by omega
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. Atkin–Lehner and theta-shift arithmetic progressions -/

/-- Atkin–Lehner dual character shift `{k₀ - 2 - a - s}` modulo `p - 1`. -/
def ghostAlChar (p a s : ℕ) (k₀ : ℤ) : ℕ := modSubOne p (k₀ - 2 - (a : ℤ) - (s : ℤ))

/-- Upper bound `ghostAlChar p a s k₀ < p - 1` for `2 < p`. -/
theorem ghostAlChar_lt {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) : ghostAlChar p a s k₀ < p - 1 :=
  modSubOne_lt hp _

private lemma ghostAlChar_div_identities {p a s : ℕ} (hp : 5 ≤ p) (hs : s < p - 1) {k₀ : ℤ}
    (hk : 2 ≤ k₀) :
    let s₂ := ghostAlChar p a s k₀; let u := modSubOne p ((a : ℤ) + (s : ℤ))
    let u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ)); let q : ℤ := (p : ℤ) - 1
    k₀ - 2 - (s : ℤ) = (u₂ : ℤ) + q * ((k₀ - 2 - (s : ℤ)) / q) ∧
      k₀ - 2 - (u : ℤ) = (s₂ : ℤ) + q * ((k₀ - 2 - (u : ℤ)) / q) ∧
      iwahoriClassicalRank p a s₂ k₀ = iwahoriClassicalRank p a s k₀ ∧
      0 ≤ iwahoriClassicalRank p a s k₀ ∧
      2 * k₀ - (ghostBaseWeight p a s : ℤ) - (ghostBaseWeight p a s₂ : ℤ) =
        q * (iwahoriClassicalRank p a s k₀ - 2 + deltaShift p a s + deltaShift p a s₂) := by
  have hp2 : 2 < p := by omega
  set s₂ := ghostAlChar p a s k₀; set u := modSubOne p ((a : ℤ) + (s : ℤ))
  set u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ)); set q : ℤ := (p : ℤ) - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hu_lt : u < p - 1 := modSubOne_lt hp2 _
  have hs₂_mod : (s₂ : ℤ) = (k₀ - 2 - (u : ℤ)) % q := by
    dsimp [s₂, ghostAlChar, u, q]; rw [coe_modSubOne_eq_emod hp2, coe_modSubOne_eq_emod hp2,
      show k₀ - 2 - (a : ℤ) - (s : ℤ) = (k₀ - 2) - ((a : ℤ) + (s : ℤ)) by ring,
      Int.sub_emod, Int.sub_emod (k₀ - 2), Int.emod_emod]
  have hu₂_mod : (u₂ : ℤ) = (k₀ - 2 - (s : ℤ)) % q := by
    dsimp [u₂, s₂, ghostAlChar, q]; rw [coe_modSubOne_eq_emod hp2, coe_modSubOne_eq_emod hp2,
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

/-- Nonnegativity and Atkin–Lehner invariance of `iwahoriClassicalRank` for `k₀ ≥ 2`. -/
theorem ghostAlChar_iwahoriClassicalRank_eq {p a s : ℕ} (hp : 7 ≤ p) (hs : s < p - 1)
    {k₀ : ℤ} (hk : 2 ≤ k₀) :
    iwahoriClassicalRank p a (ghostAlChar p a s k₀) k₀ = iwahoriClassicalRank p a s k₀ ∧
      0 ≤ iwahoriClassicalRank p a s k₀ :=
  let ⟨_, _, h3, h4, _⟩ := ghostAlChar_div_identities (a := a) (by omega) hs hk; ⟨h3, h4⟩

private lemma kmax_ghostAlChar_sum {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {s₂ : ℕ}
    (hs₂ : s₂ = ghostAlChar p a s k₀) (m₁ m₂ : ℤ) (hm : m₂ =
      iwahoriClassicalRank p a s k₀ - 1 - m₁) :
    ghostUnramifiedKmax p a s m₁ + ghostUnramifiedKmax p a s₂ m₂ =
      k₀ + iwahoriClassicalRank p a s k₀ - 4 + deltaShift p a s + deltaShift p a s₂ := by
  have hp2 : 2 < p := by omega
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ ghostAlChar_lt hp2 k₀
  obtain ⟨h1, h2, _, _, _⟩ := ghostAlChar_div_identities (a := a) hp7 hs hk; rw [← hs₂] at h1 h2
  generalize hu : modSubOne p ((a : ℤ) + (s : ℤ)) = u at h1 h2 ⊢
  generalize hu₂ : modSubOne p ((a : ℤ) + (s₂ : ℤ)) = u₂ at h1 h2 ⊢
  generalize hd : iwahoriClassicalRank p a s k₀ = d at hm ⊢
  set h : ℤ := ((p : ℤ) + 1) / 2; have hp_eq : (p : ℤ) = 2 * h - 1 := by dsimp [h]; omega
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
    · rw [ghostUnramifiedKmax_even hmev, ghostUnramifiedKmax_odd (by omega), hts1, hts2', hm,
        hd_eq, hQ]; rw [hp_eq, hQ] at h1; linarith
    · rw [ghostUnramifiedKmax_odd hmev, ghostUnramifiedKmax_even (by omega), hts2, hts1', hm,
        hd_eq, hQ]; rw [hp_eq] at h2; linarith
  · have hQ : Q₁ = Q₂ + 1 := by linarith [hc (Q₁ - Q₂ - 1) (by linarith)]
    by_cases hmev : m₁ % 2 = 0
    · rw [ghostUnramifiedKmax_even hmev, ghostUnramifiedKmax_even (by omega), hts1, hts1', hm,
        hd_eq, hQ]; rw [hp_eq, hQ] at h1; linarith
    · rw [ghostUnramifiedKmax_odd hmev, ghostUnramifiedKmax_odd (by omega), hts2, hts2', hm,
        hd_eq, hQ]; rw [hp_eq] at h2; linarith
  · have hQ : Q₂ = Q₁ + 1 := by linarith [hc (Q₂ - Q₁ - 1) (by linarith)]
    by_cases hmev : m₁ % 2 = 0
    · rw [ghostUnramifiedKmax_even hmev, ghostUnramifiedKmax_even (by omega), hts1, hts1', hm,
        hd_eq, hQ]; rw [hp_eq, hQ] at h2; linarith
    · rw [ghostUnramifiedKmax_odd hmev, ghostUnramifiedKmax_odd (by omega), hts2, hts2', hm,
        hd_eq, hQ]; rw [hp_eq] at h1; linarith
  · have hQ : Q₁ = Q₂ := sub_eq_zero.mp (hc _ (by linarith))
    by_cases hmev : m₁ % 2 = 0
    · rw [ghostUnramifiedKmax_even hmev, ghostUnramifiedKmax_odd (by omega), hts1, hts2', hm,
        hd_eq, hQ]; rw [hp_eq] at h2; linarith
    · rw [ghostUnramifiedKmax_odd hmev, ghostUnramifiedKmax_even (by omega), hts2, hts1', hm,
        hd_eq, hQ]; rw [hp_eq, hQ] at h1; linarith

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
  rw [heval, AddValuation.map_prod,
    show (∑ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
        padicNormAddVal p ℚ_[p] ((((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])) ^ ghostExp p a s n kb)) =
      (((∑ kb ∈ (Finset.range (ghostSupportBound p n)) \ S,
          (ghostExp p a s n kb : ℝ) * intVal p ((ghostWeight p a s kb : ℤ) - k₀)) : ℝ) :
        WithTop ℝ) by
      rw [WithTop.coe_sum]; refine Finset.sum_congr rfl fun kb hkb ↦ ?_
      rw [AddValuation.map_pow, padicNormAddVal_apply_of_ne_zero (hsub_ne kb hkb),
        show ghostExp p a s n kb • ((-Real.log _ / Real.log (p : ℝ) : ℝ) : WithTop ℝ) =
          (((ghostExp p a s n kb : ℝ) * (padicNormAddVal p ℚ_[p] _).untop₀ : ℝ) : WithTop ℝ) by
          rw [padicNormAddVal_apply_of_ne_zero (hsub_ne kb hkb), ← WithTop.coe_nsmul,
            nsmul_eq_mul, WithTop.untop₀_coe],
        padicNormAddVal_weightPoint_sub hp2 (hne kb hkb).symm],
    WithTop.untop₀_coe]

private def ipIndexSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ unramifiedClassicalRank p a s kb ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ kb)

private def imIndexSet (p a s n : ℕ) : Finset ℕ :=
  (Finset.range (ghostSupportBound p (n + 1))).filter
    (fun kb : ℕ ↦ (kb : ℤ) < (n : ℤ) + deltaShift p a s ∧
      (n : ℤ) < 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s kb)

private lemma ghostHatFactor_val_succ_sub {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p)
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

/-- Injectivity of `kb ↦ (ghostWeight p a s kb : ℤ) - k₀` for `2 < p`. -/
theorem ghostWeight_sub_injective {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) :
    Function.Injective (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := fun _ _ h ↦ by
  dsimp only at h; rw [ghostWeight_eq, ghostWeight_eq] at h
  exact (Nat.cast_inj (R := ℤ)).mp (mul_left_cancel₀ (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)
    (by push_cast at h ⊢; linarith))

private lemma sub_ghostWeight_injective {p a s : ℕ} (hp : 2 < p) (k₀ : ℤ) :
    Function.Injective (fun kb : ℕ ↦ k₀ - (ghostWeight p a s kb : ℤ)) := fun _ _ h ↦
  ghostWeight_sub_injective hp k₀ (by linarith)

private def alSp (p a s : ℕ) (k₀ : ℤ) (n : ℕ) : ℤ :=
  2 + (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + ((p : ℤ) - 1) * (n : ℤ) - k₀

private def alR (p a s : ℕ) (k₀ : ℤ) (n : ℕ) : ℤ :=
  (ghostBaseWeight p a s : ℤ) + ((p : ℤ) - 1) * ghostUnramifiedKmax p a s (n : ℤ) - k₀

private lemma mem_ipImage_iff {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (k₀ x : ℤ) :
    x ∈ (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) ↔
      alSp p a s k₀ n ≤ x ∧ x ≤ alR p a s k₀ n ∧
        ∃ t : ℤ, x = alSp p a s k₀ n + ((p : ℤ) - 1) * t := by
  have hp2 : 2 < p := by omega
  have _hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hR : alR p a s k₀ n = alSp p a s k₀ n +
      ((p : ℤ) - 1) * (ghostUnramifiedKmax p a s (n : ℤ) - deltaShift p a s - (n : ℤ)) := by
    unfold alR alSp; rw [ghostBaseWeight_int_eq hp2]; ring
  have hgw : ∀ kb : ℕ, (ghostWeight p a s kb : ℤ) - k₀ = alSp p a s k₀ n +
      ((p : ℤ) - 1) * ((kb : ℤ) - deltaShift p a s - (n : ℤ)) := fun kb ↦ by
    unfold alSp; rw [ghostWeight_int_eq hp2]; ring
  simp only [ipIndexSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨kb, ⟨_, hdur, hge⟩, rfl⟩
    rw [unramifiedClassicalRank_eq, ur_sum_le_iff_kmax hp7 ha1 ha2 hs] at hdur; rw [hgw]
    exact ⟨by nlinarith, by rw [hR]; nlinarith, _, rfl⟩
  · rintro ⟨hsp, hxR, t, rfl⟩
    have ht0 : 0 ≤ t := by nlinarith
    have hdb := deltaShift_bounds_five (a := a) hp7 hs
    set kb : ℕ := (t + deltaShift p a s + (n : ℤ)).toNat
    have hkb_eq : (kb : ℤ) = t + deltaShift p a s + (n : ℤ) := by dsimp [kb]; omega
    have hkb_le : (kb : ℤ) ≤ ghostUnramifiedKmax p a s (n : ℤ) := by rw [hR] at hxR; nlinarith
    have h1 := (kmax_bounds hp7 ha1 ha2 hs n).2.2.1
    have h2 : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
      rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
    refine ⟨kb, ⟨by omega, ?_, by omega⟩, by rw [hgw, hkb_eq]; ring⟩
    rw [unramifiedClassicalRank_eq]; exact (ur_sum_le_iff_kmax hp7 ha1 ha2 hs _ _).mpr hkb_le

private lemma mem_imImage_iff {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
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
      ghostUnramifiedKmax p a s (n : ℤ) - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * kb :=
    fun kb ↦ by
      have halg : (p : ℤ) * (alSp p a s k₀ n + ((p : ℤ) - 1) * (kb - deltaShift p a s - (n : ℤ))) -
          (alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2)) =
          ((p : ℤ) - 1) * ((p : ℤ) * kb + ((ghostBaseWeight p a s : ℤ) - 2) -
            ghostUnramifiedKmax p a s (n : ℤ)) := by unfold alR alSp; rw [hbw]; ring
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
    have hkb_nn : 0 ≤ kb_z := by have := (kmax_bounds hp7 ha1 ha2 hs n).1; nlinarith
    set kb : ℕ := kb_z.toNat; have hkb_eq : (kb : ℤ) = kb_z := by dsimp [kb]; omega
    have hdb := deltaShift_bounds_five (a := a) hp7 hs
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

private lemma al_py_lower_of_split {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℕ) (k₀ y : ℤ) (hge : alSp p a s k₀ n ≤ y)
    (ht : ∃ t : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t) :
    alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2) ≤ (p : ℤ) * y := by
  obtain ⟨t, rfl⟩ := ht
  have _hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have _ht0 : 0 ≤ t := by nlinarith
  have hle := (kmax_bounds hp7 ha1 ha2 hs n).2.1
  have halg : (p : ℤ) * (alSp p a s k₀ n + ((p : ℤ) - 1) * t) -
      (alR p a s k₀ n - ((p : ℤ) - 1) * (k₀ - 2)) =
      ((p : ℤ) - 1) * ((p : ℤ) * ((n : ℤ) + deltaShift p a s + t) +
        ((ghostBaseWeight p a s : ℤ) - 2) - ghostUnramifiedKmax p a s (n : ℤ)) := by
    unfold alR alSp; rw [ghostBaseWeight_int_eq (p := p) (a := a) (s := s) (by omega)]; ring
  nlinarith

private lemma al_ap_setup {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = ghostAlChar p a s k₀)
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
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
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ ghostAlChar_lt hp2 k₀
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  obtain ⟨_, _, _, _, hbw_sum⟩ := ghostAlChar_div_identities (a := a) hp7 hs hk
  rw [← hs₂] at hbw_sum
  have hkmax_sum := kmax_ghostAlChar_sum hp7 ha2 hs hk hs₂ (n : ℤ) (n₂ : ℤ) hn₂
  have hRL_k : alR p a s k₀ n - (-alR p a s₂ k₀ n₂) = ((p : ℤ) - 1) * (k₀ - 2) := by
    unfold alR; linear_combination ((p : ℤ) - 1) * hkmax_sum - hbw_sum
  have hbw1 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s) hp2
  have hbw2 := ghostBaseWeight_int_eq (p := p) (a := a) (s := s₂) hp2
  have hn_sum : (n : ℤ) + (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 := by omega
  have hsp12 : alSp p a s k₀ n + alSp p a s₂ k₀ n₂ = (p : ℤ) - 1 := by
    unfold alSp; linear_combination -hbw1 - hbw2 - hbw_sum + ((p : ℤ) - 1) * hn_sum
  have hR_sp : alR p a s k₀ n = alSp p a s k₀ n +
      ((p : ℤ) - 1) * (ghostUnramifiedKmax p a s (n : ℤ) - deltaShift p a s - (n : ℤ)) := by
    unfold alR alSp; rw [hbw1]; ring
  have hL_sp : -alR p a s₂ k₀ n₂ = alSp p a s k₀ n + ((p : ℤ) - 1) *
      ((n₂ : ℤ) + deltaShift p a s₂ - 1 - ghostUnramifiedKmax p a s₂ (n₂ : ℤ)) := by
    have hkd : ghostUnramifiedKmax p a s (n : ℤ) - deltaShift p a s - (n : ℤ) - (k₀ - 2) =
        (n₂ : ℤ) + deltaShift p a s₂ - 1 - ghostUnramifiedKmax p a s₂ (n₂ : ℤ) := by omega
    linear_combination -hRL_k + hR_sp + ((p : ℤ) - 1) * hkd
  obtain ⟨hcard, himg, hmb, hms⟩ := arithProg_sets hp2 (m := (k₀ - 1).toNat)
    (by rw [show (((k₀ - 1).toNat : ℕ) : ℤ) - 1 = k₀ - 2 by omega]; exact hRL_k) ⟨_, hL_sp⟩
  have h1 := (kmax_bounds hp7 ha1 ha2 hs₂_lt n₂).2.2.2
  have h2 := (kmax_bounds hp7 ha1 ha2 hs n).2.2.2
  have hnp : ((p : ℤ) - 1) *
      ((n₂ : ℤ) + deltaShift p a s₂ - 1 - ghostUnramifiedKmax p a s₂ (n₂ : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq.le (by omega)
  refine ⟨hcard, himg, hmb, hms, hRL_k, hsp12, by linarith only [hL_sp, hnp],
    by have h3 : (-1 : ℤ) ≤ ghostUnramifiedKmax p a s (n : ℤ) - deltaShift p a s - (n : ℤ) := by
         omega
       nlinarith only [hR_sp, hq, h3]⟩

private lemma neg_mem_image_sub {p a s : ℕ} (k₀ : ℤ) (A : Finset ℕ) (x : ℤ) :
    x ∈ A.image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s kb : ℤ)) ↔
      -x ∈ A.image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  simp only [Finset.mem_image]; constructor <;> (rintro ⟨kb, hkb, h⟩; exact ⟨kb, hkb, by linarith⟩)

private lemma al_ip_identities {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = ghostAlChar p a s k₀)
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) =
        (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (alSp p a s k₀ n ≤ ·) ∧
      (ipIndexSet p a s₂ n₂).image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s₂ kb : ℤ)) =
        (apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (· < alSp p a s k₀ n) := by
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ ghostAlChar_lt (by omega) k₀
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
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by
        have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt]
        nlinarith only [hq, ht_neg]
      exact ⟨by linarith only [hsp12, hqt], by linarith only [hLx],
        -(t + 1), by linear_combination -hsp12⟩

private lemma al_im_identities {p a s : ℕ} [Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) {n s₂ n₂ : ℕ}
    (hs₂ : s₂ = ghostAlChar p a s k₀)
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (imIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) =
        (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (· < alSp p a s k₀ n) ∧
      (imIndexSet p a s₂ n₂).image (fun kb : ℕ ↦ k₀ - (ghostWeight p a s₂ kb : ℤ)) =
        (apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).filter (alSp p a s k₀ n ≤ ·) := by
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ ghostAlChar_lt (by omega) k₀
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  obtain ⟨_, _, _, hms, hRL_k, hsp12, _, _⟩ := al_ap_setup hp7 ha1 ha2 hs hk hs₂ hn₂
  refine ⟨?_, ?_⟩
  · ext y; rw [Finset.mem_filter, hms, mem_imImage_iff hp7 ha1 ha2 hs]; constructor
    · rintro ⟨hlt, hlow, t, ht⟩
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by
        have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt, ht]
        nlinarith only [hq, ht_neg]
      have h := al_py_lower_of_split hp7 ha1 ha2 hs₂_lt n₂ k₀ (-y)
        (by linarith only [ht, hsp12, hqt]) ⟨-(t + 1), by linear_combination -ht - hsp12⟩
      exact ⟨⟨by linarith only [hlow, hRL_k], by linarith only [h, hRL_k], t, ht⟩, hlt⟩
    · rintro ⟨⟨hLy, _, ht⟩, hlt⟩; exact ⟨hlt, by linarith only [hLy, hRL_k], ht⟩
  · ext y; rw [Finset.mem_filter, hms, neg_mem_image_sub, mem_imImage_iff hp7 ha1 ha2 hs₂_lt]
    constructor
    · rintro ⟨hlt, hlow, t, ht⟩
      have hqt : ((p : ℤ) - 1) * t ≤ -((p : ℤ) - 1) := by
        have ht_neg : t ≤ -1 := by nlinarith only [hq, hlt, ht]
        nlinarith only [hq, ht_neg]
      have hsp_le : alSp p a s k₀ n ≤ y := by linarith only [ht, hsp12, hqt]
      have ht' : ∃ t' : ℤ, y = alSp p a s k₀ n + ((p : ℤ) - 1) * t' :=
        ⟨-(t + 1), by linear_combination -ht - hsp12⟩
      have h := al_py_lower_of_split hp7 ha1 ha2 hs n k₀ y hsp_le ht'
      exact ⟨⟨by linarith only [h, hRL_k], by linarith only [hlow, hRL_k], ht'⟩, hsp_le⟩
    · rintro ⟨⟨_, hyR, t, rfl⟩, hge⟩
      have hqt : 0 ≤ ((p : ℤ) - 1) * t := mul_nonneg hq.le (by nlinarith only [hq, hge])
      exact ⟨by linarith only [hsp12, hqt, hq], by linarith only [hyR, hRL_k],
        -(t + 1), by linear_combination -hsp12⟩

/-- Self-duality `ghostAlChar p a s (ghostWeight p a s k_bullet) = s` at congruent weights. -/
theorem ghostAlChar_at_ghostWeight {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1) (k_bullet : ℕ) :
    ghostAlChar p a s (ghostWeight p a s k_bullet : ℤ) = s := by
  unfold ghostAlChar; rw [ghostWeight_eq, ghostBaseWeight_eq]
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

/-- `θ`-shifted character `{s + 1 - k₀}` modulo `p - 1`. -/
def ghostThetaShiftChar (p s : ℕ) (k₀ : ℤ) : ℕ := modSubOne p ((s : ℤ) + 1 - k₀)

/-- Definitional equation for `ghostThetaShiftChar`. -/
theorem ghostThetaShiftChar_eq (p s : ℕ) (k₀ : ℤ) :
    ghostThetaShiftChar p s k₀ = modSubOne p ((s : ℤ) + 1 - k₀) := by rfl

/-- Upper bound `ghostThetaShiftChar p s k₀ < p - 1` for `2 < p`. -/
theorem ghostThetaShiftChar_lt {p s : ℕ} (hp : 2 < p) (k₀ : ℤ) :
    ghostThetaShiftChar p s k₀ < p - 1 :=
  modSubOne_lt hp _

/-- Real `p`-adic valuation `v_p(g_{r, \hat S}(w_{k₀}))` of the punctured ghost polynomial. -/
noncomputable def ghostHatVal (p a s : ℕ) [Fact p.Prime] (S : Finset ℕ) (k₀ : ℤ)
    (r : ℕ) : ℝ :=
  (padicNormAddVal p ℚ_[p]
    (((ghostHatFactor p a s r S).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])).untop₀

/-- At degree `0`, `ghostHatVal p a s S k₀ 0 = 0`. -/
@[simp]
theorem ghostHatVal_zero (p a s : ℕ) [Fact p.Prime] (S : Finset ℕ) (k₀ : ℤ) :
    ghostHatVal p a s S k₀ 0 = 0 := by
  unfold ghostHatVal; rw [ghostHatFactor_eq, ghostSupportBound_eq]; simp

private lemma ghostWeight_ne_of_noncong {p a s : ℕ} [hp : Fact p.Prime] {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) (kb : ℕ) :
    (ghostWeight p a s kb : ℤ) ≠ k₀ := fun h ↦ by
  have hp1 : 1 ≤ p := hp.out.one_lt.le; rw [ghostWeight_eq] at h; push_cast at h
  exact hcong (by rw [show k₀ - (ghostBaseWeight p a s : ℤ) = ((p : ℤ) - 1) * (kb : ℤ) by
    rw [show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega] at h; linarith, Int.mul_emod_right])

/-- Non-congruence is preserved by `ghostAlChar`. -/
theorem noncong_ghostAlChar {p a s : ℕ} (hp : 2 < p) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    (k₀ - (ghostBaseWeight p a (ghostAlChar p a s k₀) : ℤ)) % ((p : ℤ) - 1) ≠ 0 := by
  set q : ℤ := (p : ℤ) - 1
  have hbw_mod : ∀ r : ℕ, (ghostBaseWeight p a r : ℤ) ≡ 2 + ((a : ℤ) + 2 * (r : ℤ)) [ZMOD q] :=
    fun r ↦ by rw [ghostBaseWeight_eq]; push_cast; rw [coe_modSubOne_eq_emod hp]
               exact (Int.mod_modEq ((a : ℤ) + 2 * (r : ℤ)) q).add_left 2
  have hs₂ : (ghostAlChar p a s k₀ : ℤ) ≡ k₀ - 2 - (a : ℤ) - (s : ℤ) [ZMOD q] := by
    unfold ghostAlChar; rw [coe_modSubOne_eq_emod hp]; exact Int.mod_modEq _ q
  have h2 := ((hbw_mod (ghostAlChar p a s k₀)).trans
    (((hs₂.mul_left 2).add_left (a : ℤ)).add_left 2)).sub_left k₀
  have hcong' : (-(k₀ - (ghostBaseWeight p a s : ℤ))) % q ≠ 0 := fun h0 ↦
    hcong (Int.emod_eq_zero_of_dvd (dvd_neg.mp (Int.dvd_of_emod_eq_zero h0)))
  have heq := ((hbw_mod s).sub_left k₀).neg.trans ((show -(k₀ - (2 + ((a : ℤ) + 2 * (s : ℤ)))) =
    k₀ - (2 + ((a : ℤ) + 2 * (k₀ - 2 - (a : ℤ) - (s : ℤ)))) by ring) ▸ h2.symm)
  intro hy; exact hcong' (heq.eq.trans hy)

private lemma ghostWeight_ne_two_sub {p a s : ℕ} {k₀ : ℤ} (hk : 2 ≤ k₀) (kb : ℕ) :
    (ghostWeight p a s kb : ℤ) ≠ 2 - k₀ := by rw [ghostWeight_eq, ghostBaseWeight_eq]; omega

/-- Nonnegativity of `ghostHatVal` whenever all unpunctured weights avoid `k₀`. -/
theorem ghostHatVal_nonneg {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : Finset ℕ) (k₀ : ℤ)
    (r : ℕ) (hne : ∀ kb ∉ S, (ghostWeight p a s kb : ℤ) ≠ k₀) :
    0 ≤ ghostHatVal p a s S k₀ r := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  set z : ℤ_[p] := (ghostHatFactor p a s r S).eval (weightPoint p k₀)
  have hnz := (padicNormAddVal_eval_ghostHatFactor (a := a) (s := s) hp2 r S k₀
    fun kb hkb ↦ hne kb (Finset.mem_sdiff.mp hkb).2).1
  change 0 ≤ (padicNormAddVal p ℚ_[p] (z : ℚ_[p])).untop₀
  rw [padicNormAddVal_apply_of_ne_zero hnz, WithTop.untop₀_coe]
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
    (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one z))) hlogp.le

/-- Nonvanishing and exact valuation `v_p(g_{r, ∅}(w_{k₀}))` at non-congruent weights. -/
theorem ghostHatVal_eval_noncong {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s r ∅).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) =
      WithTop.some (ghostHatVal p a s ∅ k₀ r) := by
  have hnz := (padicNormAddVal_eval_ghostHatFactor (a := a) (s := s) hp2 r ∅ k₀
    fun kb _ ↦ ghostWeight_ne_of_noncong hcong kb).1
  unfold ghostHatVal; rw [padicNormAddVal_apply_of_ne_zero hnz, WithTop.untop₀_coe]

/-- Nonvanishing and exact valuation `v_p(g_{r, ∅}(w_{2 - k₀}))` for `k₀ ≥ 2`. -/
theorem ghostHatVal_eval_two_sub {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) {k₀ : ℤ}
    (hk : 2 ≤ k₀) :
    padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s r ∅).eval (weightPoint p (2 - k₀)) : ℤ_[p]) : ℚ_[p]) =
      WithTop.some (ghostHatVal p a s ∅ (2 - k₀) r) := by
  have hnz := (padicNormAddVal_eval_ghostHatFactor (a := a) (s := s) hp2 r ∅ (2 - k₀)
    fun kb _ ↦ ghostWeight_ne_two_sub hk kb).1
  unfold ghostHatVal; rw [padicNormAddVal_apply_of_ne_zero hnz, WithTop.untop₀_coe]

/-- Nonvanishing and exact valuation `v_p(g_{r, \hat k_•}(w_{k₀}))` at congruent weights. -/
theorem ghostHatVal_eval_congruent {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r k_bullet : ℕ) :
    padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s r {k_bullet}).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) =
      WithTop.some (ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ) r) := by
  have hne : ∀ kb ∉ ({k_bullet} : Finset ℕ),
      (ghostWeight p a s kb : ℤ) ≠ (ghostWeight p a s k_bullet : ℤ) := fun kb hkb h ↦
    hkb (Finset.mem_singleton.mpr (ghostWeight_sub_injective (p := p) (a := a) (s := s)
      (by have := (Fact.out : p.Prime).two_le; omega) (ghostWeight p a s k_bullet : ℤ)
      (by simp only [h])))
  have hnz := (padicNormAddVal_eval_ghostHatFactor (a := a) (s := s) hp2 r {k_bullet}
    (ghostWeight p a s k_bullet : ℤ) fun kb hkb ↦ hne kb (Finset.mem_sdiff.mp hkb).2).1
  unfold ghostHatVal; rw [padicNormAddVal_apply_of_ne_zero hnz, WithTop.untop₀_coe]

/-- Nonnegativity of `ghostHatVal` at non-congruent weights. -/
theorem ghostHatVal_nonneg_of_noncong {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) {k₀ : ℤ}
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) :
    0 ≤ ghostHatVal p a s ∅ k₀ r :=
  ghostHatVal_nonneg hp2 ∅ k₀ r fun kb _ ↦ ghostWeight_ne_of_noncong hcong kb

/-- Nonnegativity of `ghostHatVal` at weights `2 - k₀` (`k₀ ≥ 2`). -/
theorem ghostHatVal_nonneg_of_two_sub {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) {k₀ : ℤ}
    (hk : 2 ≤ k₀) : 0 ≤ ghostHatVal p a s ∅ (2 - k₀) r :=
  ghostHatVal_nonneg hp2 ∅ (2 - k₀) r fun kb _ ↦ ghostWeight_ne_two_sub hk kb

/-- Nonnegativity of `ghostHatVal` at congruent weights punctured at `{k_bullet}`. -/
theorem ghostHatVal_nonneg_of_congruent {p a s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r k_bullet : ℕ) :
    0 ≤ ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ) r :=
  ghostHatVal_nonneg hp2 {k_bullet} (ghostWeight p a s k_bullet : ℤ) r fun kb hkb h ↦
    hkb (Finset.mem_singleton.mpr (ghostWeight_sub_injective (p := p) (a := a) (s := s)
      (by have := (Fact.out : p.Prime).two_le; omega) (ghostWeight p a s k_bullet : ℤ)
      (by simp only [h])))

private lemma kmax_sub_delta_lt {p a s : ℕ} (hp7 : 5 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (m : ℕ) :
    ghostUnramifiedKmax p a s (m : ℤ) - deltaShift p a s <
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 1 + (p : ℤ) * (m : ℤ) := by
  have hh_lt : ((p : ℤ) + 1) / 2 < (p : ℤ) := by omega
  have ht1 : urShift1 p a s - deltaShift p a s ≤
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 1 := by
    rw [urShift1_eq]; split_ifs <;> omega
  have ht2 : urShift2 p a s - deltaShift p a s ≤
      (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + 2 := by
    have huc := modSubOne_add_cases hp7 ha2 hs; rw [urShift2_eq]; split_ifs at huc ⊢ <;> omega
  by_cases hmev : (m : ℤ) % 2 = 0
  · rw [ghostUnramifiedKmax_even hmev]; nlinarith
  · rw [ghostUnramifiedKmax_odd hmev]
    linarith [mul_le_mul_of_nonneg_right hh_lt.le (show 0 ≤ (m : ℤ) - 1 by omega)]

private lemma theta_ap_setup {p a s : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let d := (iwahoriClassicalRank p a s k₀).toNat
    let s' := ghostThetaShiftChar p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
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
  obtain ⟨h1, h2, _, hd_nn, _⟩ := ghostAlChar_div_identities (a := a) hp7 hs hk
  set s₂ := ghostAlChar p a s k₀; have hs₂_lt : s₂ < p - 1 := ghostAlChar_lt hp2 k₀
  set u := modSubOne p ((a : ℤ) + (s : ℤ)); set u₂ := modSubOne p ((a : ℤ) + (s₂ : ℤ))
  have hu₂_lt : u₂ < p - 1 := modSubOne_lt hp2 _
  set s' := ghostThetaShiftChar p s k₀; have hs'_lt : s' < p - 1 := modSubOne_lt hp2 _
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
  have hkmax_pair : (ghostUnramifiedKmax p a s' (m : ℤ) - deltaShift p a s') +
      (ghostUnramifiedKmax p a s₂ (-(m : ℤ) - 1) - deltaShift p a s₂) = -3 := by
    have h2h : 2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by omega
    by_cases hmev : (m : ℤ) % 2 = 0
    · rw [ghostUnramifiedKmax_even hmev, ghostUnramifiedKmax_odd (by omega)]
      linarith only [hts_sum.1, h2h]
    · rw [ghostUnramifiedKmax_odd hmev, ghostUnramifiedKmax_even (by omega)]
      linarith only [hts_sum.2, h2h]
  have hkmax_diff : (ghostUnramifiedKmax p a s ((d + m : ℕ) : ℤ) - deltaShift p a s) -
      (ghostUnramifiedKmax p a s' (m : ℤ) - deltaShift p a s') = k₀ + (d : ℤ) - 1 := by
    linarith only [kmax_ghostAlChar_sum hp7 ha2 hs hk rfl ((d + m : ℕ) : ℤ) (-(m : ℤ) - 1)
      (by push_cast; omega), hkmax_pair, hd_eq]
  have hR_eq : ∀ s'' k' r, alR p a s'' k' r = alSp p a s'' k' r +
      q * (ghostUnramifiedKmax p a s'' (r : ℤ) - deltaShift p a s'' - (r : ℤ)) := fun s'' k' r ↦ by
    unfold alR alSp; rw [ghostBaseWeight_int_eq hp2]; dsimp [q]; ring
  have hdm : ((d + m : ℕ) : ℤ) = (d : ℤ) + (m : ℤ) := Nat.cast_add d m
  have hRdiff : alR p a s k₀ (d + m) - alR p a s' (2 - k₀) m = q * (k₀ - 1) := by
    rw [hR_eq, hR_eq, hsp_eq]; linear_combination q * hkmax_diff - q * hdm
  have hsp_le_R' : alSp p a s k₀ (d + m) - q ≤ alR p a s' (2 - k₀) m := by
    rw [hR_eq, hsp_eq]; nlinarith only [hq, (kmax_bounds hp7 ha1 ha2 hs'_lt m).2.2.2]
  have hR_lt_psp : alR p a s k₀ (d + m) < (p : ℤ) * alSp p a s k₀ (d + m) := by
    rw [hR_eq, ← hsp_eq]; have hpq : (p : ℤ) = q + 1 := by dsimp [q]; ring
    have hsp' : alSp p a s' (2 - k₀) m = 2 + (s' : ℤ) + (u' : ℤ) + q * (m : ℤ) - (2 - k₀) := rfl
    have hdiff_lt : ghostUnramifiedKmax p a s ((d + m : ℕ) : ℤ) - deltaShift p a s -
        ((d + m : ℕ) : ℤ) < alSp p a s' (2 - k₀) m := by
      rw [hsp']; linarith only [hkmax_diff, kmax_sub_delta_lt hp7 ha2 hs'_lt m, hpq, hdm]
    nlinarith only [hq, hdiff_lt, hpq]
  have hL_sp : ∃ t₀ : ℤ, alR p a s' (2 - k₀) m + q = alSp p a s k₀ (d + m) + q * t₀ :=
    ⟨ghostUnramifiedKmax p a s' (m : ℤ) - deltaShift p a s' - (m : ℤ) + 1, by
      rw [hR_eq, hsp_eq]; ring⟩
  obtain ⟨hcard, himg, hmb, hms⟩ := arithProg_sets hp2 (R := alR p a s k₀ (d + m))
    (m := (k₀ - 1).toNat)
    (by have hk2 : (((k₀ - 1).toNat : ℕ) : ℤ) - 1 = k₀ - 2 := by omega
        rw [hk2]; dsimp [q] at hRdiff ⊢; linarith only [hRdiff]) hL_sp
  exact ⟨hsp_eq, hRdiff, hR_lt_psp, hsp_le_R', hL_sp, hcard, himg, hmb, hms⟩

private lemma theta_ip_decomp {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let s' := ghostThetaShiftChar p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
    Disjoint ((ipIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀)))
      (apBig p L (k₀ - 1).toNat) ∧
    ((ipIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀))) ∪
      apBig p L (k₀ - 1).toNat =
        (ipIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)).image
        (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hs'_lt : ghostThetaShiftChar p s k₀ < p - 1 := modSubOne_lt (by omega) _
  obtain ⟨hsp_eq, hRdiff, _, hsp_le_R', hL_sp, _, _, hmb, _⟩ := theta_ap_setup hp ha1 ha2 hs hk m
  refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_ipImage_iff hp ha1 ha2 hs'_lt] at hx1; rw [hmb] at hx2
      linarith only [hx1.2.1, hx2.1, hq], ?_⟩
  ext x; rw [Finset.mem_union, mem_ipImage_iff hp ha1 ha2 hs'_lt, hmb,
    mem_ipImage_iff hp ha1 ha2 hs, hsp_eq]; constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, by nlinarith only [h2, hRdiff, hq, hk], h3⟩
    · exact ⟨by linarith only [h1, hsp_le_R'], h2, h3⟩
  · rintro ⟨h1, h2, t, rfl⟩
    by_cases hle : alSp p a s k₀ ((iwahoriClassicalRank p a s k₀).toNat + m) +
        ((p : ℤ) - 1) * t ≤ alR p a (ghostThetaShiftChar p s k₀) (2 - k₀) m
    · exact Or.inl ⟨h1, hle, t, rfl⟩
    · obtain ⟨tR, htR⟩ := hL_sp; have hgt : tR - 1 < t := by nlinarith only [hq, hle, htR]
      exact Or.inr ⟨by nlinarith only [hq, htR, hgt], h2, t, rfl⟩

private lemma theta_im_decomp {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (m : ℕ) :
    let s' := ghostThetaShiftChar p s k₀; let L := alR p a s' (2 - k₀) m + ((p : ℤ) - 1)
    Disjoint ((imIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀)))
      (apSmall p L (k₀ - 1).toNat) ∧
    ((imIndexSet p a s' m).image (fun kb : ℕ ↦ (ghostWeight p a s' kb : ℤ) - (2 - k₀))) ∪
      apSmall p L (k₀ - 1).toNat =
        (imIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)).image
        (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) := by
  have hq : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hs'_lt : ghostThetaShiftChar p s k₀ < p - 1 := modSubOne_lt (by omega) _
  obtain ⟨hsp_eq, hRdiff, hR_lt_psp, _, hL_sp, _, _, _, hms⟩ := theta_ap_setup hp ha1 ha2 hs hk m
  set d := (iwahoriClassicalRank p a s k₀).toNat; set s' := ghostThetaShiftChar p s k₀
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

/-! ### 4. Unified Atkin–Lehner and theta-shift step identities on `ghostHatVal` -/

private lemma ghostHatVal_al_step_erased {p a s s₂ : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (hs₂ : s₂ = ghostAlChar p a s k₀)
    {S S₂ : Finset ℕ} {n n₂ : ℕ}
    (hS : ∀ kb ∈ ipIndexSet p a s n ∪ imIndexSet p a s n,
      kb ∈ S ↔ (ghostWeight p a s kb : ℤ) = k₀)
    (hS₂ : ∀ kb ∈ ipIndexSet p a s₂ n₂ ∪ imIndexSet p a s₂ n₂,
      kb ∈ S₂ ↔ (ghostWeight p a s₂ kb : ℤ) = k₀)
    (hne : ∀ kb ∉ S, (ghostWeight p a s kb : ℤ) ≠ k₀)
    (hne₂ : ∀ kb ∉ S₂, (ghostWeight p a s₂ kb : ℤ) ≠ k₀)
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (ghostHatVal p a s S k₀ (n + 1) - ghostHatVal p a s S k₀ n) +
      (ghostHatVal p a s₂ S₂ k₀ (n₂ + 1) - ghostHatVal p a s₂ S₂ k₀ n₂) =
      (((apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat).erase 0).card : ℝ) := by
  have hp2 : 2 < p := by omega
  have hs₂_lt : s₂ < p - 1 := hs₂ ▸ ghostAlChar_lt hp2 k₀
  obtain ⟨_, himg, _, _, _, _, _, _⟩ := al_ap_setup hp ha1 ha2 hs hk hs₂ hn₂
  obtain ⟨hIp1, hIp2⟩ := al_ip_identities hp ha1 ha2 hs hk hs₂ hn₂
  obtain ⟨hIm1, hIm2⟩ := al_im_identities hp ha1 ha2 hs hk hs₂ hn₂
  have hser : ∀ (A T : Finset ℕ) (f : ℕ → ℤ), Function.Injective f →
      (∀ kb ∈ A, kb ∈ T ↔ f kb = 0) →
      ∑ kb ∈ A \ T, intVal p (f kb) = ∑ x ∈ (A.image f).erase 0, intVal p x := by
    intro A T f hf hz
    have himg' : (A \ T).image f = (A.image f).erase 0 := by
      ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨kb, ⟨hA, hT⟩, h⟩ ↦ ⟨fun h0 ↦ hT ((hz kb hA).mpr (h.trans h0)), kb, hA, h⟩,
        fun ⟨hx0, kb, hA, h⟩ ↦ ⟨kb, ⟨hA, fun hT ↦ hx0 (h.symm.trans ((hz kb hA).mp hT))⟩, h⟩⟩
    rw [← himg', Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
  have hV1 := ghostHatFactor_val_succ_sub hp ha1 ha2 hs n S k₀ fun kb hkb ↦
    hne kb (Finset.mem_sdiff.mp hkb).2
  have hV2 := ghostHatFactor_val_succ_sub hp ha1 ha2 hs₂_lt n₂ S₂ k₀ fun kb hkb ↦
    hne₂ kb (Finset.mem_sdiff.mp hkb).2
  have hneg : ∀ (A : Finset ℕ), ∑ kb ∈ A, intVal p ((ghostWeight p a s₂ kb : ℤ) - k₀) =
      ∑ kb ∈ A, intVal p (k₀ - (ghostWeight p a s₂ kb : ℤ)) := fun A ↦
    Finset.sum_congr rfl fun kb _ ↦ by rw [← intVal_neg, neg_sub]
  change ghostHatVal p a s S k₀ (n + 1) - ghostHatVal p a s S k₀ n = _ at hV1
  change ghostHatVal p a s₂ S₂ k₀ (n₂ + 1) - ghostHatVal p a s₂ S₂ k₀ n₂ = _ at hV2
  rw [hser _ S _ (ghostWeight_sub_injective hp2 k₀) (fun kb h ↦ by
      rw [hS kb (Finset.mem_union_left _ h), sub_eq_zero]),
    hser _ S _ (ghostWeight_sub_injective hp2 k₀) (fun kb h ↦ by
      rw [hS kb (Finset.mem_union_right _ h), sub_eq_zero]), hIp1, hIm1] at hV1
  rw [hneg, hneg,
    hser _ S₂ _ (sub_ghostWeight_injective hp2 k₀) (fun kb h ↦ by
      rw [hS₂ kb (Finset.mem_union_left _ h), sub_eq_zero, eq_comm]),
    hser _ S₂ _ (sub_ghostWeight_injective hp2 k₀) (fun kb h ↦ by
      rw [hS₂ kb (Finset.mem_union_right _ h), sub_eq_zero, eq_comm]), hIp2, hIm2] at hV2
  set B := apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat
  set Sm := apSmall p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat; set sp := alSp p a s k₀ n
  have hsplit : ∀ U : Finset ℤ, (∑ x ∈ (U.filter (sp ≤ ·)).erase 0, intVal p x) +
      (∑ x ∈ (U.filter (· < sp)).erase 0, intVal p x) = ∑ x ∈ U.erase 0, intVal p x := fun U ↦ by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter] at h1 h2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩) (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩),
      fun ⟨a, b⟩ ↦ (le_or_gt sp x).elim (fun h ↦ Or.inl ⟨a, b, h⟩) (fun h ↦ Or.inr ⟨a, b, h⟩)⟩
  have hps := sum_intVal_sub_p_scaling (p := p) (Finset.notMem_erase 0 B)
    (Finset.notMem_erase 0 Sm) (by
      ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter]; constructor
      · rintro ⟨y, ⟨hy0, hyS⟩, rfl⟩
        have hpx : (p : ℤ) * y ∈ Sm.image ((p : ℤ) * ·) := Finset.mem_image.mpr ⟨y, hyS, rfl⟩
        rw [himg, Finset.mem_filter] at hpx; exact ⟨⟨mul_ne_zero (by omega) hy0, hpx.1⟩, hpx.2⟩
      · rintro ⟨⟨hx0, hxB⟩, hxd⟩
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_filter.mpr ⟨hxB, hxd⟩)
        exact ⟨y, ⟨fun hy0 ↦ hx0 (by simp [hy0]), hyS⟩, rfl⟩)
  linarith only [hV1, hV2, hsplit B, hsplit Sm, hps]

private lemma ghostHatVal_al_step {p a s s₂ : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (hs₂ : s₂ = ghostAlChar p a s k₀)
    {S S₂ : Finset ℕ} (hne : ∀ kb ∉ S, (ghostWeight p a s kb : ℤ) ≠ k₀)
    (hne₂ : ∀ kb ∉ S₂, (ghostWeight p a s₂ kb : ℤ) ≠ k₀) {n n₂ : ℕ}
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ))
    (hIp1_disj : Disjoint (ipIndexSet p a s n) S) (hIm1_disj : Disjoint (imIndexSet p a s n) S)
    (hIp2_disj : Disjoint (ipIndexSet p a s₂ n₂) S₂)
    (hIm2_disj : Disjoint (imIndexSet p a s₂ n₂) S₂) :
    (ghostHatVal p a s S k₀ (n + 1) - ghostHatVal p a s S k₀ n) +
      (ghostHatVal p a s₂ S₂ k₀ (n₂ + 1) - ghostHatVal p a s₂ S₂ k₀ n₂) = (k₀ : ℝ) - 1 := by
  have hmk : ∀ {ss : ℕ} (T A B : Finset ℕ), Disjoint A T → Disjoint B T →
      (∀ kb ∉ T, (ghostWeight p a ss kb : ℤ) ≠ k₀) →
      ∀ kb ∈ A ∪ B, kb ∈ T ↔ (ghostWeight p a ss kb : ℤ) = k₀ := fun T _ _ hA hB hn kb hk ↦ by
    have hns : kb ∉ T := (Finset.mem_union.mp hk).elim
      (fun h ↦ Finset.disjoint_left.mp hA h) (fun h ↦ Finset.disjoint_left.mp hB h)
    exact ⟨fun h ↦ absurd h hns, fun h ↦ absurd h (hn kb hns)⟩
  rw [ghostHatVal_al_step_erased hp ha1 ha2 hs hk hs₂ (hmk S _ _ hIp1_disj hIm1_disj hne)
    (hmk S₂ _ _ hIp2_disj hIm2_disj hne₂) hne hne₂ hn₂]
  obtain ⟨hcard, _, _, _, _, _, _, _⟩ := al_ap_setup hp ha1 ha2 hs hk hs₂ hn₂
  obtain ⟨hIp1, hIp2⟩ := al_ip_identities hp ha1 ha2 hs hk hs₂ hn₂
  have h0B : (0 : ℤ) ∉ apBig p (-alR p a s₂ k₀ n₂) (k₀ - 1).toNat := by
    intro h0; rcases le_or_gt (alSp p a s k₀ n) 0 with hsp | hsp
    · obtain ⟨kb, hkb, hkb0⟩ := Finset.mem_image.mp (hIp1 ▸ Finset.mem_filter.mpr ⟨h0, hsp⟩)
      exact Finset.disjoint_left.mp hIp1_disj hkb (by by_contra hn; exact hne kb hn (by linarith))
    · obtain ⟨kb, hkb, hkb0⟩ := Finset.mem_image.mp (hIp2 ▸ Finset.mem_filter.mpr ⟨h0, hsp⟩)
      exact Finset.disjoint_left.mp hIp2_disj hkb (by by_contra hn; exact hne₂ kb hn (by linarith))
  rw [Finset.erase_eq_of_notMem h0B, hcard]
  exact_mod_cast (show (((k₀ - 1).toNat : ℕ) : ℤ) = k₀ - 1 by omega)

private lemma ghostHatVal_theta_eq {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀) (S : Finset ℕ)
    (hne : ∀ kb ∉ S, (ghostWeight p a s kb : ℤ) ≠ k₀)
    (hdisj : ∀ m : ℕ,
      Disjoint (ipIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)) S ∧
      Disjoint (imIndexSet p a s ((iwahoriClassicalRank p a s k₀).toNat + m)) S) (m : ℕ) :
    ghostHatVal p a s S k₀ ((iwahoriClassicalRank p a s k₀).toNat + m) =
      ghostHatVal p a s S k₀ (iwahoriClassicalRank p a s k₀).toNat + (m : ℝ) * ((k₀ : ℝ) - 1) +
        ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m := by
  have hp2 : 2 < p := by omega
  set d := (iwahoriClassicalRank p a s k₀).toNat; set s' := ghostThetaShiftChar p s k₀
  have hs'_lt : s' < p - 1 := modSubOne_lt hp2 _
  have hstep : ∀ r : ℕ,
      (ghostHatVal p a s S k₀ (d + r + 1) - ghostHatVal p a s S k₀ (d + r)) -
        (ghostHatVal p a s' ∅ (2 - k₀) (r + 1) - ghostHatVal p a s' ∅ (2 - k₀) r) =
          (k₀ : ℝ) - 1 := by
    intro r
    obtain ⟨_, _, _, _, _, hcard, himg, _, _⟩ := theta_ap_setup hp ha1 ha2 hs hk r
    obtain ⟨hdisj_p, hunion_p⟩ := theta_ip_decomp hp ha1 ha2 hs hk r
    obtain ⟨hdisj_m, hunion_m⟩ := theta_im_decomp hp ha1 ha2 hs hk r
    have hV1 := ghostHatFactor_val_succ_sub hp ha1 ha2 hs (d + r) S k₀ fun kb hkb ↦
      hne kb (Finset.mem_sdiff.mp hkb).2
    have hV2 := ghostHatFactor_val_succ_sub hp ha1 ha2 hs'_lt r ∅ (2 - k₀) fun kb _ ↦
      ghostWeight_ne_two_sub hk kb
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj r).1,
      Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj r).2] at hV1
    rw [Finset.sdiff_empty, Finset.sdiff_empty] at hV2
    change ghostHatVal p a s S k₀ (d + r + 1) - ghostHatVal p a s S k₀ (d + r) = _ at hV1
    change ghostHatVal p a s' ∅ (2 - k₀) (r + 1) - ghostHatVal p a s' ∅ (2 - k₀) r = _ at hV2
    rw [← Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s) hp2 k₀ h),
      ← Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s) hp2 k₀ h),
      ← hunion_p, ← hunion_m, Finset.sum_union hdisj_p, Finset.sum_union hdisj_m] at hV1
    rw [← Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s') hp2 _ h),
      ← Finset.sum_image (fun x _ y _ h ↦ ghostWeight_sub_injective (a := a) (s := s') hp2 _ h)]
      at hV2
    have h0B : (0 : ℤ) ∉ apBig p (alR p a s' (2 - k₀) r + ((p : ℤ) - 1)) (k₀ - 1).toNat :=
      fun h0 ↦ by
        obtain ⟨kb, hkb, hkb0⟩ := Finset.mem_image.mp (hunion_p ▸ Finset.mem_union_right _ h0)
        exact Finset.disjoint_left.mp (hdisj r).1 hkb
          (by by_contra hn; exact hne kb hn (by linarith))
    have h0Sm : (0 : ℤ) ∉ apSmall p (alR p a s' (2 - k₀) r + ((p : ℤ) - 1)) (k₀ - 1).toNat :=
      fun h0 ↦ by
        obtain ⟨kb, hkb, hkb0⟩ := Finset.mem_image.mp (hunion_m ▸ Finset.mem_union_right _ h0)
        exact Finset.disjoint_left.mp (hdisj r).2 hkb
          (by by_contra hn; exact hne kb hn (by linarith))
    have hps := sum_intVal_sub_p_scaling (p := p) h0B h0Sm himg
    rw [hcard] at hps
    have hk_r : (((k₀ - 1).toNat : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
      exact_mod_cast (show (((k₀ - 1).toNat : ℕ) : ℤ) = k₀ - 1 by omega)
    linarith only [hV1, hV2, hps, hk_r]
  induction m with
  | zero => simp [ghostHatVal_zero]
  | succ m ih =>
    have hs' := hstep m
    rw [show d + (m + 1) = d + m + 1 by omega]; push_cast; linarith

private lemma unramifiedClassicalRank_le_sub_deltaShift {p a s k_bullet : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hpos : 0 < unramifiedClassicalRank p a s k_bullet) :
    unramifiedClassicalRank p a s k_bullet ≤ (k_bullet : ℤ) + 1 - deltaShift p a s := by
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have ⟨hdt1, _, ht13, _, _⟩ := urShift_relations_five hp ha1 ha2 hs
  rw [unramifiedClassicalRank_eq] at hpos ⊢
  set Q : ℤ := (p : ℤ) + 1; set t1 := urShift1 p a s; set t2 := urShift2 p a s
  have hQ : (0 : ℤ) < Q := by dsimp [Q]; omega
  have h1 := Int.ediv_mul_le ((k_bullet : ℤ) - t1) hQ.ne'
  have h2 := Int.ediv_mul_le ((k_bullet : ℤ) - t2) hQ.ne'
  have hq1_le : 6 * (((k_bullet : ℤ) - t1) / Q) ≤ (k_bullet : ℤ) - deltaShift p a s := by
    rcases le_or_gt 0 (((k_bullet : ℤ) - t1) / Q) with _ | _ <;> nlinarith
  have hq2_le : 6 * (((k_bullet : ℤ) - t2) / Q) ≤ (k_bullet : ℤ) - deltaShift p a s - 3 := by
    rcases le_or_gt 0 (((k_bullet : ℤ) - t2) / Q) with _ | _ <;> nlinarith
  omega

/-- **Non-congruent Atkin–Lehner valuation step**: for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`,
`k₀ ≥ 2` non-congruent, and `n + n₂ = d_{k₀}^Iw - 1`, the `(n + 1)`-th valuation increment for `s`
and `(n₂ + 1)`-th increment for `ghostAlChar p a s k₀` sum to `k₀ - 1`. -/
theorem ghostHatVal_noncong_al_step {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀)
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) {n n₂ : ℕ}
    (hn₂ : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ)) :
    (ghostHatVal p a s ∅ k₀ (n + 1) - ghostHatVal p a s ∅ k₀ n) +
      (ghostHatVal p a (ghostAlChar p a s k₀) ∅ k₀ (n₂ + 1) -
        ghostHatVal p a (ghostAlChar p a s k₀) ∅ k₀ n₂) = (k₀ : ℝ) - 1 :=
  ghostHatVal_al_step (by omega) ha1 ha2 hs hk rfl
    (fun kb _ ↦ ghostWeight_ne_of_noncong hcong kb)
    (fun kb _ ↦ ghostWeight_ne_of_noncong (noncong_ghostAlChar (by omega) hcong) kb) hn₂
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)

/-- **Congruent Atkin–Lehner valuation step for `5 ≤ p`**: at `k₀ = ghostWeight p a s k_bullet`,
for `n < unramifiedClassicalRank p a s k_bullet`, the increments at `n` and `d - 1 - n` sum to
`k₀ - 1`. -/
theorem ghostHatVal_congruent_al_step_of_five_le {p a s k_bullet n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hn : (n : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    (ghostHatVal p a s {k_bullet} k₀ (n + 1) - ghostHatVal p a s {k_bullet} k₀ n) +
      (ghostHatVal p a s {k_bullet} k₀ (d - n) - ghostHatVal p a s {k_bullet} k₀ (d - 1 - n)) =
      (k₀ : ℝ) - 1 := by
  intro k₀ d; have hp2 : 2 < p := by omega
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
  have hdur_ub := @unramifiedClassicalRank_le_sub_deltaShift p a s k_bullet hp ha1 ha2 hs (by omega)
  have hd_b := deltaShift_bounds_five (a := a) hp hs
  have hd_iw : iwahoriClassicalRank p a s k₀ = (d : ℤ) := by
    dsimp [k₀, d]; rw [iwahoriClassicalRank_at_ghostWeight hp2 hs k_bullet]; omega
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  have hne : ∀ kb ∉ ({k_bullet} : Finset ℕ), (ghostWeight p a s kb : ℤ) ≠ k₀ := fun kb hkb h ↦
    hkb (Finset.mem_singleton.mpr (ghostWeight_sub_injective hp2 k₀ (by dsimp [k₀]; linarith)))
  set n₂ : ℕ := d - 1 - n
  have hn₂_eq : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ) := by
    rw [hd_iw]; dsimp [n₂, d]; omega
  rw [show d - n = n₂ + 1 by dsimp [n₂, d]; omega]
  exact ghostHatVal_al_step (s₂ := s) hp ha1 ha2 hs hk₀_ge
    (ghostAlChar_at_ghostWeight hp2 hs k_bullet).symm hne hne hn₂_eq
    (by rw [Finset.disjoint_singleton_right]; simp only [ipIndexSet, Finset.mem_filter]; omega)
    (by rw [Finset.disjoint_singleton_right]; simp only [imIndexSet, Finset.mem_filter]; omega)
    (by rw [Finset.disjoint_singleton_right]; simp only [ipIndexSet, Finset.mem_filter]; omega)
    (by rw [Finset.disjoint_singleton_right]; simp only [imIndexSet, Finset.mem_filter]; omega)

/-- **Congruent Atkin–Lehner valuation step**: at `k₀ = ghostWeight p a s k_bullet`, for
`n < unramifiedClassicalRank p a s k_bullet` and `n₂ = d_k^Iw - 1 - n`, the punctured
valuation increments at `n` and `n₂` sum to `k₀ - 1`. -/
theorem ghostHatVal_congruent_al_step {p a s k_bullet n : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hn : (n : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    (ghostHatVal p a s {k_bullet} k₀ (n + 1) - ghostHatVal p a s {k_bullet} k₀ n) +
      (ghostHatVal p a s {k_bullet} k₀ (d - n) - ghostHatVal p a s {k_bullet} k₀ (d - 1 - n)) =
      (k₀ : ℝ) - 1 :=
  ghostHatVal_congruent_al_step_of_five_le (by omega) ha1 ha2 hs hn

/-- **Non-congruent `θ`-shift valuation identity** for `k₀ ≥ 2`. -/
theorem ghostHatVal_noncong_theta_eq {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ : ℤ} (hk : 2 ≤ k₀)
    (hcong : (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0) (m : ℕ) :
    ghostHatVal p a s ∅ k₀ ((iwahoriClassicalRank p a s k₀).toNat + m) =
      ghostHatVal p a s ∅ k₀ (iwahoriClassicalRank p a s k₀).toNat + (m : ℝ) * ((k₀ : ℝ) - 1) +
        ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m :=
  ghostHatVal_theta_eq (by omega) ha1 ha2 hs hk ∅ (fun kb _ ↦ ghostWeight_ne_of_noncong hcong kb)
    (fun _ ↦ ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩) m

/-- **Congruent `θ`-shift valuation identity for `5 ≤ p`** at `k₀ = ghostWeight p a s k_bullet`. -/
theorem ghostHatVal_congruent_theta_eq_of_five_le {p a s k_bullet : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (m : ℕ) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    ghostHatVal p a s {k_bullet} k₀ (d + m) =
      ghostHatVal p a s {k_bullet} k₀ d + (m : ℝ) * ((k₀ : ℝ) - 1) +
        ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m := by
  intro k₀ d
  have hp2 : 2 < p := by omega
  have hd_b := deltaShift_bounds_five (a := a) hp hs
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
  have hd_c : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by dsimp [d]; omega
  have hd_iw : (iwahoriClassicalRank p a s k₀).toNat = d := by
    dsimp [k₀, d]; rw [iwahoriClassicalRank_at_ghostWeight hp2 hs k_bullet]
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  have hne : ∀ kb ∉ ({k_bullet} : Finset ℕ), (ghostWeight p a s kb : ℤ) ≠ k₀ := fun kb hkb h ↦
    hkb (Finset.mem_singleton.mpr (ghostWeight_sub_injective hp2 k₀ (by dsimp [k₀]; linarith)))
  have hth := ghostHatVal_theta_eq hp ha1 ha2 hs hk₀_ge {k_bullet} hne (fun r ↦ by
    rw [hd_iw]; constructor <;> [rw [Finset.disjoint_singleton_right];
      rw [Finset.disjoint_singleton_right]] <;> [simp only [ipIndexSet, Finset.mem_filter];
      simp only [imIndexSet, Finset.mem_filter]] <;> omega) m
  rwa [hd_iw] at hth

/-- **Congruent `θ`-shift valuation identity** at `k₀ = ghostWeight p a s k_bullet`. -/
theorem ghostHatVal_congruent_theta_eq {p a s k_bullet : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (m : ℕ) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    ghostHatVal p a s {k_bullet} k₀ (d + m) =
      ghostHatVal p a s {k_bullet} k₀ d + (m : ℝ) * ((k₀ : ℝ) - 1) +
        ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m :=
  ghostHatVal_congruent_theta_eq_of_five_le (by omega) ha1 ha2 hs m

/-- **Punctured Atkin–Lehner valuation step for `5 ≤ p`**: at `k₀ = ghostWeight p a s k_bullet`,
for `d_ur ≤ n` and `n + δ ≤ k_bullet`, the increments at `n` and `d - 1 - n` sum to `k₀ - 2`. -/
theorem ghostHatVal_punctured_al_step_of_five_le {p a s k_bullet n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hn1 : unramifiedClassicalRank p a s k_bullet ≤ (n : ℤ))
    (hn2 : (n : ℤ) + deltaShift p a s ≤ (k_bullet : ℤ)) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    (ghostHatVal p a s {k_bullet} k₀ (n + 1) - ghostHatVal p a s {k_bullet} k₀ n) +
      (ghostHatVal p a s {k_bullet} k₀ (d - n) - ghostHatVal p a s {k_bullet} k₀ (d - 1 - n)) =
      (k₀ : ℝ) - 2 := by
  intro k₀ d; have hp2 : 2 < p := by omega
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  have hs₂ : s = ghostAlChar p a s k₀ := (ghostAlChar_at_ghostWeight hp2 hs k_bullet).symm
  have hd_c := deltaShift_bounds_five (a := a) hp hs
  have hd_iw : iwahoriClassicalRank p a s k₀ = (d : ℤ) := by
    dsimp [k₀, d]; rw [iwahoriClassicalRank_at_ghostWeight hp2 hs k_bullet]; omega
  set n₂ : ℕ := d - 1 - n
  have hn₂_eq : (n₂ : ℤ) = iwahoriClassicalRank p a s k₀ - 1 - (n : ℤ) := by
    rw [hd_iw]; dsimp [n₂, d]; omega
  rw [show d - n = n₂ + 1 by dsimp [n₂, d]; omega]
  have hS : ∀ (r kb : ℕ), kb ∈ ipIndexSet p a s r ∪ imIndexSet p a s r →
      (kb ∈ ({k_bullet} : Finset ℕ) ↔ (ghostWeight p a s kb : ℤ) = k₀) := fun _ kb _ ↦ by
    rw [Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; rfl,
      fun h ↦ ghostWeight_sub_injective hp2 k₀ (by dsimp [k₀]; linarith)⟩
  have hne : ∀ kb ∉ ({k_bullet} : Finset ℕ), (ghostWeight p a s kb : ℤ) ≠ k₀ := fun kb hkb h ↦
    hkb (Finset.mem_singleton.mpr (ghostWeight_sub_injective hp2 k₀ (by dsimp [k₀]; linarith)))
  have hal := ghostHatVal_al_step_erased hp ha1 ha2 hs hk₀_ge hs₂ (hS n) (hS n₂) hne hne hn₂_eq
  obtain ⟨hcard, _, _, _, _, _, _, _⟩ := al_ap_setup hp ha1 ha2 hs hk₀_ge hs₂ hn₂_eq
  obtain ⟨hIp1, _⟩ := al_ip_identities hp ha1 ha2 hs hk₀_ge hs₂ hn₂_eq
  have h0_big : (0 : ℤ) ∈ apBig p (-alR p a s k₀ n₂) (k₀ - 1).toNat := by
    have h1 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s (n : ℤ) := by
      rw [← ur_sum_le_iff_kmax hp ha1 ha2 hs, ← unramifiedClassicalRank_eq]; exact hn1
    have h2 := (kmax_bounds hp ha1 ha2 hs n).2.2.1
    have h3 : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
      rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
    have hk_in : k_bullet ∈ ipIndexSet p a s n := by
      simp only [ipIndexSet, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hn1, hn2⟩
    have h0 : (0 : ℤ) ∈ (ipIndexSet p a s n).image (fun kb : ℕ ↦ (ghostWeight p a s kb : ℤ) - k₀) :=
      Finset.mem_image.mpr ⟨k_bullet, hk_in, by dsimp [k₀]; ring⟩
    rw [hIp1] at h0; exact (Finset.mem_filter.mp h0).1
  rw [Finset.card_erase_of_mem h0_big, hcard,
    show (k₀ - 1).toNat - 1 = (k₀ - 2).toNat by omega] at hal
  rw [hal]; exact_mod_cast (show (((k₀ - 2).toNat : ℕ) : ℤ) = k₀ - 2 by omega)

/-! ### 5. Non-degeneracy witnesses -/

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let k₀ : ℤ := (ghostWeight 7 2 0 1 : ℤ)
    let d : ℕ := (2 * (1 : ℤ) + 2 - 2 * deltaShift 7 2 0).toNat
    ghostHatVal 7 2 0 {1} k₀ (d + 1) =
      ghostHatVal 7 2 0 {1} k₀ d + ((1 : ℕ) : ℝ) * ((k₀ : ℝ) - 1) +
        ghostHatVal 7 2 (ghostThetaShiftChar 7 0 k₀) ∅ (2 - k₀) 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostHatVal_congruent_theta_eq (p := 7) (a := 2) (s := 0) (k_bullet := 1)
    (by decide) (by decide) (by decide) (by decide) 1

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let k₀ : ℤ := (ghostWeight 7 2 0 5 : ℤ)
    let d : ℕ := (2 * (5 : ℤ) + 2 - 2 * deltaShift 7 2 0).toNat
    (ghostHatVal 7 2 0 {5} k₀ (1 + 1) - ghostHatVal 7 2 0 {5} k₀ 1) +
      (ghostHatVal 7 2 0 {5} k₀ (d - 1) - ghostHatVal 7 2 0 {5} k₀ (d - 1 - 1)) =
      (k₀ : ℝ) - 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostHatVal_congruent_al_step (p := 7) (a := 2) (s := 0) (k_bullet := 5) (n := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]; decide)

end PaperLib.ModularForm.GhostSeries
