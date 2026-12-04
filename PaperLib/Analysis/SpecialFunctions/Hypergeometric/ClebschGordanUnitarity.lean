/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SU2ClebschGordan

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthonormality and Coupled-Spin Unitarity of Doubled-Spin `SU(2)` Clebsch–Gordan Coefficients

This module proves the row and column orthonormality relations (unitarity of the finite
angular-momentum coupling matrix) for the doubled-spin `SU(2)` Clebsch–Gordan coefficients
`Hypergeometric.su2ClebschGordan`:

1. **Off-diagonal coupled orthogonality** (`sum_su2ClebschGordan_mul_eq_zero_of_ne`): for
   `tc ≠ tc'`, summing `C(tc, tal) * C(tc', tal)` over `tal ∈ [-ta, ta]` at `tbe = tga - tal`
   vanishes via telescoping symmetry of Kibler's Casimir three-term recurrence.
2. **Diagonal magnetic normalization** (`sum_su2ClebschGordan_sq`): under the doubled-spin
   triangle and parity selection rules, summing `C(tc, tal) ^ 2` over `tal ∈ [-ta, ta]` equals `1`,
   proved at `tga = tc` by single-term Racah collapse plus Chu–Vandermonde summation and propagated
   downward by `tga ↦ tga - 2` via the lowering ladder and Kibler recurrences.
3. **Dual coupled-spin unitarity** (`sum_su2ClebschGordan_mul_coupled`) and **concrete
   singlet-triplet unitarity witness** (`sum_su2ClebschGordan_unitarity_witness`), deduced from
   `M * Mᵀ = 1 ⟹ Mᵀ * M = 1` on the equal-cardinality `Fin N × Fin N` block of valid `tc` and
   `tal` indices.

## Main declarations

* `Hypergeometric.sum_su2ClebschGordan_mul_eq_zero_of_ne`
* `Hypergeometric.sum_su2ClebschGordan_sq`
* `Hypergeometric.sum_su2ClebschGordan_mul_coupled`
* `Hypergeometric.sum_su2ClebschGordan_unitarity_witness`
-/

@[expose] public section
noncomputable section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

private lemma ite_pos_u {α : Type*} {c : Prop} [Decidable c] (hc : c) {t e : α} :
    (if c then t else e) = t := by
  simp [hc]

private lemma ite_neg_u {α : Type*} {c : Prop} [Decidable c] (hc : ¬ c) {t e : α} :
    (if c then t else e) = e := by
  simp [hc]

private lemma factorial_mul_ascPochhammer_succ_u (m k : ℕ) :
    (m ! : ℝ) * (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) = ((m + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
      show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    push_cast; ring

private lemma sum_Icc_eq_sum_range_int {α : Type*} [AddCommMonoid α] {a b : ℤ} (h : a ≤ b)
    (f : ℤ → α) :
    ∑ m ∈ Icc a b, f m = ∑ k ∈ range ((b - a).toNat + 1), f (a + k) := by
  symm
  refine sum_bij (fun k _ ↦ a + (k : ℤ)) (fun k hk ↦ ?_) (fun _ _ _ _ h1 ↦ by omega)
    (fun m hm ↦ ⟨(m - a).toNat, ?_, by rw [mem_Icc] at hm; omega⟩) (fun _ _ ↦ rfl)
  · rw [mem_range] at hk; rw [mem_Icc]; omega
  · rw [mem_Icc] at hm; rw [mem_range]; omega

private lemma sum_Icc_kibler_bilin (ta tb tc tc' tga : ℤ) :
    ((tc * (tc + 2) - tc' * (tc' + 2) : ℤ) : ℝ) *
        ∑ tal ∈ Icc (-ta) ta,
          su2ClebschGordan ta tb tc tal (tga - tal) tga *
            su2ClebschGordan ta tb tc' tal (tga - tal) tga = 0 := by
  by_cases hta : 0 ≤ ta
  · let u : ℤ → ℝ := fun m ↦ su2ClebschGordan ta tb tc m (tga - m) tga
    let v : ℤ → ℝ := fun m ↦ su2ClebschGordan ta tb tc' m (tga - m) tga
    let w : ℤ → ℝ := fun m ↦
      Real.sqrt (((ta - m) * (ta + m + 2) * (tb + (tga - m)) * (tb - (tga - m) + 2) : ℤ) : ℝ)
    let J : ℤ → ℝ := fun m ↦ w m * (u (m + 2) * v m - u m * v (m + 2))
    let G : ℤ → ℝ := fun m ↦ J (m - 1) + J (m - 2)
    have hu_out : ∀ m : ℤ, ¬ (m ∈ Icc (-ta) ta) → u m = 0 := fun m hm ↦
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦
        hm (mem_Icc.mpr (abs_le.mp hv.2.2.2.2.2.2.2.1))
    have hv_out : ∀ m : ℤ, ¬ (m ∈ Icc (-ta) ta) → v m = 0 := fun m hm ↦
      su2ClebschGordan_eq_zero_of_not_valid fun hv ↦
        hm (mem_Icc.mpr (abs_le.mp hv.2.2.2.2.2.2.2.1))
    have hstep : ∀ m : ℤ,
        ((tc * (tc + 2) - tc' * (tc' + 2) : ℤ) : ℝ) * (u m * v m) = G (m + 1) - G m := by
      intro m
      have hk1 := su2ClebschGordan_kibler_threeTerm ta tb tc m (tga - m) tga
      have hk2 := su2ClebschGordan_kibler_threeTerm ta tb tc' m (tga - m) tga
      have hw_shift : Real.sqrt (((ta + m) * (ta - m + 2) * (tb - (tga - m)) *
          (tb + (tga - m) + 2) : ℤ) : ℝ) = w (m - 2) := by
        dsimp only [w]
        congr 2; ring
      have hs1 : tga - m - 2 = tga - (m + 2) := by ring
      have hs2 : tga - m + 2 = tga - (m - 2) := by ring
      rw [hw_shift, hs1, hs2] at hk1 hk2
      change _ * u m = w m * u (m + 2) + w (m - 2) * u (m - 2) at hk1
      change _ * v m = w m * v (m + 2) + w (m - 2) * v (m - 2) at hk2
      have hG : G (m + 1) - G m = J m - J (m - 2) := by
        dsimp only [G]
        have e1 : m + 1 - 1 = m := by ring
        have e2 : m + 1 - 2 = m - 1 := by ring
        rw [e1, e2]; ring
      have hJ : J m - J (m - 2) =
          (w m * u (m + 2) + w (m - 2) * u (m - 2)) * v m -
            u m * (w m * v (m + 2) + w (m - 2) * v (m - 2)) := by
        dsimp only [J]
        have em : m - 2 + 2 = m := by ring
        rw [em]; ring
      rw [hG, hJ, ← hk1, ← hk2]
      push_cast; ring
    rw [mul_sum, sum_congr rfl fun m _ ↦ hstep m, sum_Icc_eq_sum_range_int (by omega)]
    have htel : ∑ k ∈ range ((ta - -ta).toNat + 1), (G (-ta + (k : ℤ) + 1) - G (-ta + k)) =
        G (-ta + (((ta - -ta).toNat + 1 : ℕ) : ℤ)) - G (-ta + ((0 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        sum_range_sub (fun k : ℕ ↦ G (-ta + (k : ℤ))) ((ta - -ta).toNat + 1)
    rw [htel, show -ta + (((ta - -ta).toNat + 1 : ℕ) : ℤ) = ta + 1 by omega,
      show -ta + ((0 : ℕ) : ℤ) = -ta by omega]
    have hJ_hi1 : J ta = 0 := by
      dsimp only [J]
      rw [hu_out (ta + 2) (by rw [mem_Icc]; omega), hv_out (ta + 2) (by rw [mem_Icc]; omega)]
      ring
    have hJ_hi2 : J (ta - 1) = 0 := by
      dsimp only [J]
      have : ta - 1 + 2 = ta + 1 := by ring
      rw [this, hu_out (ta + 1) (by rw [mem_Icc]; omega),
        hv_out (ta + 1) (by rw [mem_Icc]; omega)]
      ring
    have hJ_lo1 : J (-ta - 1) = 0 := by
      dsimp only [J]
      rw [hu_out (-ta - 1) (by rw [mem_Icc]; omega), hv_out (-ta - 1) (by rw [mem_Icc]; omega)]
      ring
    have hJ_lo2 : J (-ta - 2) = 0 := by
      dsimp only [J]
      rw [hu_out (-ta - 2) (by rw [mem_Icc]; omega), hv_out (-ta - 2) (by rw [mem_Icc]; omega)]
      ring
    dsimp only [G]
    rw [show ta + 1 - 1 = ta by ring, show ta + 1 - 2 = ta - 1 by ring,
      hJ_hi1, hJ_hi2, hJ_lo1, hJ_lo2]
    ring
  · rw [Icc_eq_empty (by omega)]; simp

/-- **Off-diagonal coupled orthogonality** of `Hypergeometric.su2ClebschGordan` for `tc ≠ tc'`. -/
theorem sum_su2ClebschGordan_mul_eq_zero_of_ne (ta tb : ℤ) {tc tc' : ℤ} (hne : tc ≠ tc')
    (tga : ℤ) :
    ∑ tal ∈ Icc (-ta) ta,
      su2ClebschGordan ta tb tc tal (tga - tal) tga *
        su2ClebschGordan ta tb tc' tal (tga - tal) tga = 0 := by
  by_cases htc : 0 ≤ tc ∧ 0 ≤ tc'
  · have hbilin := sum_Icc_kibler_bilin ta tb tc tc' tga
    have hcoef_ne : ((tc * (tc + 2) - tc' * (tc' + 2) : ℤ) : ℝ) ≠ 0 := by
      have : tc * (tc + 2) - tc' * (tc' + 2) ≠ 0 := by
        intro h0
        have hfac : (tc - tc') * (tc + tc' + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
      exact_mod_cast this
    exact (mul_eq_zero.mp hbilin).resolve_left hcoef_ne
  · refine sum_eq_zero fun tal _ ↦ ?_
    by_cases h0 : 0 ≤ tc
    · have h1 : ¬ (0 ≤ tc') := fun hc' ↦ htc ⟨h0, hc'⟩
      rw [su2ClebschGordan_eq_zero_of_not_valid (tc := tc') fun hv ↦ h1 hv.2.2.1, mul_zero]
    · rw [su2ClebschGordan_eq_zero_of_not_valid fun hv ↦ h0 hv.2.2.1, zero_mul]

private lemma sum_su2ClebschGordan_sq_top {ta tb tc : ℤ}
    (hta : 0 ≤ ta) (htb : 0 ≤ tb) (htc : 0 ≤ tc)
    (heab : Even (ta + tb + tc))
    (htri1 : tc ≤ ta + tb) (htri2 : tb ≤ ta + tc) (htri3 : ta ≤ tb + tc) :
    ∑ tal ∈ Icc (-ta) ta, (su2ClebschGordan ta tb tc tal (tc - tal) tc) ^ 2 = 1 := by
  obtain ⟨kab, hkab⟩ := heab
  obtain ⟨aN, haN⟩ : ∃ n : ℕ, ta + tb - tc = 2 * (n : ℤ) :=
    ⟨((ta + tb - tc) / 2).toNat, by omega⟩
  obtain ⟨bdN, hbdN⟩ : ∃ n : ℕ, ta - tb + tc = 2 * (n : ℤ) :=
    ⟨((ta - tb + tc) / 2).toNat, by omega⟩
  obtain ⟨ceN, hceN⟩ : ∃ n : ℕ, -ta + tb + tc = 2 * (n : ℤ) :=
    ⟨((-ta + tb + tc) / 2).toNat, by omega⟩
  let g : ℕ → ℤ := fun b ↦ ta - 2 * (b : ℤ)
  have hg_mem : ∀ b ∈ range (aN + 1), g b ∈ Icc (-ta) ta := by
    intro b hb
    rw [mem_range] at hb; rw [mem_Icc]; dsimp only [g]; omega
  have hsum_red : ∑ tal ∈ Icc (-ta) ta, (su2ClebschGordan ta tb tc tal (tc - tal) tc) ^ 2 =
      ∑ b ∈ range (aN + 1), (su2ClebschGordan ta tb tc (g b) (tc - g b) tc) ^ 2 := by
    rw [← sum_image (f := fun m ↦ (su2ClebschGordan ta tb tc m (tc - m) tc) ^ 2)
      (s := range (aN + 1)) (g := g) (fun b1 _ b2 _ h ↦ by dsimp only [g] at h; omega)]
    symm
    refine sum_subset (image_subset_iff.mpr hg_mem) fun m _ hnot ↦ ?_
    have hz : su2ClebschGordan ta tb tc m (tc - m) tc = 0 := by
      apply su2ClebschGordan_eq_zero_of_not_valid
      intro hv
      rcases hv with ⟨_, _, _, hea, _, _, _, hm_a, hm_b, _⟩
      rw [abs_le] at hm_a hm_b
      obtain ⟨b0, hb0⟩ := hea
      let b : ℕ := ((ta - m) / 2).toNat
      have hb_le : b ≤ aN := by omega
      have hgm : g b = m := by dsimp only [g]; omega
      exact hnot (mem_image.mpr ⟨b, mem_range.mpr (Nat.lt_succ_of_le hb_le), hgm⟩)
    simp [hz]
  rw [hsum_red]
  have hterm : ∀ b ∈ range (aN + 1),
      (su2ClebschGordan ta tb tc (g b) (tc - g b) tc) ^ 2 =
        (((tc.toNat + 1)! : ℝ) / (((aN + tc.toNat + 1)! : ℝ))) *
          ((aN.choose b : ℝ) * (ascPochhammer ℝ b).eval ((ceN + 1 : ℕ) : ℝ) *
            (ascPochhammer ℝ (aN - b)).eval ((bdN + 1 : ℕ) : ℝ)) := by
    intro b hb
    have hba : b ≤ aN := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hp : 0 ≤ ta ∧ 0 ≤ tb ∧ 0 ≤ tc ∧
        Even (ta + g b) ∧ Even (tb + (tc - g b)) ∧ Even (tc + tc) ∧ g b + (tc - g b) = tc := by
      refine ⟨hta, htb, htc, ⟨aN + bdN - b, by dsimp only [g]; omega⟩,
        ⟨ceN + b, by dsimp only [g]; omega⟩, ⟨tc, by ring⟩, by ring⟩
    rw [su2ClebschGordan_def, ite_pos_u hp]
    dsimp only
    have eA : (ta + tb - tc) / 2 = aN := by omega
    have eB : (ta - g b) / 2 = b := by dsimp only [g]; omega
    have eC : (tb + (tc - g b)) / 2 = (ceN + b : ℕ) := by dsimp only [g]; omega
    have eD : (tc - tb + g b) / 2 = (bdN : ℤ) - b := by dsimp only [g]; omega
    have eE : (tc - ta - (tc - g b)) / 2 = -(b : ℤ) := by dsimp only [g]; omega
    rw [eA, eB, eC, eD, eE]
    have hracah : racahSum aN b (ceN + b : ℕ) ((bdN : ℤ) - b) (-(b : ℤ)) =
        (-1 : ℝ) ^ b / ((b ! : ℝ) * ((aN - b)! : ℝ) * (ceN ! : ℝ) * (bdN ! : ℝ)) := by
      rw [racahSum_def, show (max 0 (aN : ℤ)).toNat = aN by omega]
      rw [sum_eq_single b]
      · have s1 : (aN : ℤ) - b = ((aN - b : ℕ) : ℤ) := by omega
        have s2 : ((ceN + b : ℕ) : ℤ) - b = ceN := by omega
        have s3 : (bdN : ℤ) - b + b = bdN := by ring
        have s4 : -(b : ℤ) + b = ((0 : ℕ) : ℤ) := by ring
        have s0 : (b : ℤ) - b = ((0 : ℕ) : ℤ) := by ring
        rw [s1, s2, s3, s4, s0]
        simp only [invFactInt_def, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
          Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
        ring
      · intro z _ hzb
        rcases lt_or_gt_of_ne hzb with hlt | hgt
        · have hz0 : invFactInt (-(b : ℤ) + z) = 0 := by
            rw [invFactInt_def, ite_neg_u (by omega)]
          simp [hz0]
        · have hz0 : invFactInt ((b : ℤ) - z) = 0 := by
            rw [invFactInt_def, ite_neg_u (by omega)]
          simp [hz0]
      · intro hnot
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    have htc1 : 0 ≤ (tc + 1 : ℝ) := by exact_mod_cast (show 0 ≤ tc + 1 by omega)
    rw [hracah, mul_pow, Real.sq_sqrt (by positivity)]
    have t1 : (aN : ℤ).toNat = aN := Int.toNat_natCast aN
    have t2 : ((b : ℤ) + ((bdN : ℤ) - b)).toNat = bdN := by omega
    have t3 : (((ceN + b : ℕ) : ℤ) + -(b : ℤ)).toNat = ceN := by omega
    have t4 : ((aN : ℤ) + b + (ceN + b : ℕ) + ((bdN : ℤ) - b) + -(b : ℤ) + 1).toNat =
        aN + tc.toNat + 1 := by omega
    have t5 : ((aN : ℤ) + ((bdN : ℤ) - b)).toNat = aN - b + bdN := by omega
    have t6 : (b : ℤ).toNat = b := Int.toNat_natCast b
    have t7 : ((ceN + b : ℕ) : ℤ).toNat = ceN + b := Int.toNat_natCast _
    have t8 : ((aN : ℤ) + -(b : ℤ)).toNat = aN - b := by omega
    have t9 : (((ceN + b : ℕ) : ℤ) + ((bdN : ℤ) - b)).toNat = tc.toNat := by omega
    have t10 : ((b : ℤ) + -(b : ℤ)).toNat = 0 := by omega
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
    have htc_succ : (tc + 1 : ℝ) * (tc.toNat ! : ℝ) = ((tc.toNat + 1)! : ℝ) := by
      have hcast : (tc + 1 : ℝ) = ((tc.toNat + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show tc + 1 = (tc.toNat + 1 : ℕ) by omega)
      rw [hcast, Nat.factorial_succ]; push_cast; ring
    have hp_ce := factorial_mul_ascPochhammer_succ_u ceN b
    have hp_bd := factorial_mul_ascPochhammer_succ_u bdN (aN - b)
    rw [Nat.add_comm bdN (aN - b)] at hp_bd
    have hchoose : (aN.choose b : ℝ) * (b ! : ℝ) * ((aN - b)! : ℝ) = (aN ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba
    have hsign : ((-1 : ℝ) ^ b) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hfb : (b ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
    have hfab : ((aN - b)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (aN - b).factorial_ne_zero
    have hfce : (ceN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ceN.factorial_ne_zero
    have hfbd : (bdN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bdN.factorial_ne_zero
    have hftot : (((aN + tc.toNat + 1)! : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (aN + tc.toNat + 1).factorial_ne_zero
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, div_pow, hsign, one_div]
    rw [← hp_ce, ← hp_bd]
    have htc_mul : (tc + 1 : ℝ) * (aN ! : ℝ) * (bdN ! : ℝ) * (ceN ! : ℝ) /
        (((aN + tc.toNat + 1)! : ℝ)) *
        ((bdN ! : ℝ) * (ascPochhammer ℝ (aN - b)).eval ((bdN + 1 : ℕ) : ℝ)) *
        (b ! : ℝ) * ((ceN ! : ℝ) * (ascPochhammer ℝ b).eval ((ceN + 1 : ℕ) : ℝ)) *
        ((aN - b)! : ℝ) * (tc.toNat ! : ℝ) =
        (((tc + 1 : ℝ) * (tc.toNat ! : ℝ)) / (((aN + tc.toNat + 1)! : ℝ))) *
          (aN ! : ℝ) * (bdN ! : ℝ) ^ 2 * (ceN ! : ℝ) ^ 2 * (b ! : ℝ) * ((aN - b)! : ℝ) *
          (ascPochhammer ℝ b).eval ((ceN + 1 : ℕ) : ℝ) *
          (ascPochhammer ℝ (aN - b)).eval ((bdN + 1 : ℕ) : ℝ) := by ring
    rw [htc_mul, htc_succ, ← hchoose]
    field_simp [hfb, hfab, hfce, hfbd, hftot]
  rw [sum_congr rfl hterm, ← mul_sum,
    ← ascPochhammer_eval_add_eq_sum (((ceN + 1 : ℕ) : ℝ)) (((bdN + 1 : ℕ) : ℝ)) aN]
  have harg : (((ceN + 1 : ℕ) : ℝ) + ((bdN + 1 : ℕ) : ℝ)) = (((tc.toNat + 1) + 1 : ℕ) : ℝ) := by
    have : (ceN + 1 : ℤ) + (bdN + 1) = (tc.toNat + 1) + 1 := by omega
    exact_mod_cast this
  rw [harg]
  have hfin := factorial_mul_ascPochhammer_succ_u (tc.toNat + 1) aN
  rw [show tc.toNat + 1 + aN = aN + tc.toNat + 1 by omega] at hfin
  have hftot : (((aN + tc.toNat + 1)! : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (aN + tc.toNat + 1).factorial_ne_zero
  rw [div_mul_eq_mul_div, hfin, div_self hftot]

private lemma sum_su2ClebschGordan_sq_step {ta tb tc tga : ℤ}
    (_hta : 0 ≤ ta) (htc_lo : -tc + 2 ≤ tga) (htc_hi : tga ≤ tc)
    (ih : ∑ m ∈ Icc (-ta) ta, (su2ClebschGordan ta tb tc m (tga - m) tga) ^ 2 = 1) :
    ∑ tal ∈ Icc (-ta) ta, (su2ClebschGordan ta tb tc tal (tga - 2 - tal) (tga - 2)) ^ 2 = 1 := by
  let u_low : ℤ → ℝ := fun tal ↦ su2ClebschGordan ta tb tc tal (tga - 2 - tal) (tga - 2)
  let u_hi : ℤ → ℝ := fun m ↦ su2ClebschGordan ta tb tc m (tga - m) tga
  let c_step : ℝ := (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ)
  have hc_pos : 0 < c_step := by
    dsimp only [c_step]
    exact_mod_cast (show 0 < (tc + tga) * (tc - tga + 2) by nlinarith)
  have hlow_out : ∀ m : ℤ, ¬ (m ∈ Icc (-ta) ta) → u_low m = 0 := fun m hm ↦
    su2ClebschGordan_eq_zero_of_not_valid fun hv ↦
      hm (mem_Icc.mpr (abs_le.mp hv.2.2.2.2.2.2.2.1))
  have hhi_out : ∀ m : ℤ, ¬ (m ∈ Icc (-ta) ta) → u_hi m = 0 := fun m hm ↦
    su2ClebschGordan_eq_zero_of_not_valid fun hv ↦
      hm (mem_Icc.mpr (abs_le.mp hv.2.2.2.2.2.2.2.1))
  have hext_low : ∑ tal ∈ Icc (-ta) ta, (u_low tal) ^ 2 =
      ∑ tal ∈ Icc (-ta - 2) ta, (u_low tal) ^ 2 := by
    refine sum_subset (Icc_subset_Icc (by omega) le_rfl) fun tal _ hnot ↦ ?_
    simp [hlow_out tal hnot]
  let a_c : ℤ → ℝ := fun tal ↦ Real.sqrt (((ta - tal) * (ta + tal + 2) : ℤ) : ℝ)
  let b_c : ℤ → ℝ := fun tal ↦
    Real.sqrt (((tb - (tga - 2 - tal)) * (tb + (tga - 2 - tal) + 2) : ℤ) : ℝ)
  have hsq_term : ∀ tal : ℤ,
      c_step * (u_low tal) ^ 2 =
        (a_c tal * u_hi (tal + 2)) ^ 2 + (b_c tal * u_hi tal) ^ 2 +
          2 * (a_c tal * b_c tal * u_hi (tal + 2) * u_hi tal) := by
    intro tal
    have hlad := congrArg (fun x : ℝ ↦ x ^ 2)
      (su2ClebschGordan_ladder_minus ta tb tc tal (tga - 2 - tal) tga)
    have hnn : 0 ≤ (((tc + tga) * (tc - tga + 2) : ℤ) : ℝ) := hc_pos.le
    rw [mul_pow, Real.sq_sqrt hnn, show tga - 2 - tal + 2 = tga - tal by ring,
      show su2ClebschGordan ta tb tc (tal + 2) (tga - 2 - tal) tga = u_hi (tal + 2) by
        dsimp only [u_hi]; congr 1; ring] at hlad
    dsimp only [c_step, u_low, u_hi, a_c, b_c] at hlad ⊢
    linear_combination hlad
  have hsum1 : ∑ tal ∈ Icc (-ta - 2) ta, (a_c tal * u_hi (tal + 2)) ^ 2 =
      ∑ m ∈ Icc (-ta) ta, (((ta + m) * (ta - m + 2) : ℤ) : ℝ) * (u_hi m) ^ 2 := by
    have hbij : ∑ tal ∈ Icc (-ta - 2) ta, (a_c tal * u_hi (tal + 2)) ^ 2 =
        ∑ m ∈ Icc (-ta) (ta + 2), (a_c (m - 2) * u_hi m) ^ 2 := by
      refine sum_bij (fun tal _ ↦ tal + 2) (fun tal ht ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 2, ?_, by ring⟩) (fun tal _ ↦ ?_)
      · rw [mem_Icc] at ht ⊢; omega
      · rw [mem_Icc] at hm ⊢; omega
      · rw [show tal + 2 - 2 = tal by ring]
    rw [hbij, ← sum_subset (Icc_subset_Icc le_rfl (by omega : ta ≤ ta + 2))
      (fun m _ hnot ↦ by simp [hhi_out m hnot])]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_Icc] at hm
    have hnn : 0 ≤ (((ta - (m - 2)) * (ta + (m - 2) + 2) : ℤ) : ℝ) := by
      exact_mod_cast (show 0 ≤ (ta - (m - 2)) * (ta + (m - 2) + 2) by nlinarith)
    dsimp only [a_c]
    rw [mul_pow, Real.sq_sqrt hnn]
    congr 1; push_cast; ring
  have hsum2 : ∑ tal ∈ Icc (-ta - 2) ta, (b_c tal * u_hi tal) ^ 2 =
      ∑ m ∈ Icc (-ta) ta,
        (((tb + (tga - m)) * (tb - (tga - m) + 2) : ℤ) : ℝ) * (u_hi m) ^ 2 := by
    have hsub : ∑ tal ∈ Icc (-ta - 2) ta, (b_c tal * u_hi tal) ^ 2 =
        ∑ m ∈ Icc (-ta) ta, (b_c m * u_hi m) ^ 2 :=
      (sum_subset (Icc_subset_Icc (by omega) le_rfl) fun m _ hnot ↦ by
        simp [hhi_out m hnot]).symm
    rw [hsub]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hv : ValidSU2ClebschGordan ta tb tc m (tga - m) tga
    · have htbe := abs_le.mp hv.2.2.2.2.2.2.2.2.1
      have hnn : 0 ≤ (((tb - (tga - 2 - m)) * (tb + (tga - 2 - m) + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (tb - (tga - 2 - m)) * (tb + (tga - 2 - m) + 2) by nlinarith)
      dsimp only [b_c]
      rw [mul_pow, Real.sq_sqrt hnn]
      congr 1; push_cast; ring
    · simp [u_hi, su2ClebschGordan_eq_zero_of_not_valid hv]
  let w : ℤ → ℝ := fun m ↦
    Real.sqrt (((ta - m) * (ta + m + 2) * (tb + (tga - m)) * (tb - (tga - m) + 2) : ℤ) : ℝ)
  have hcross_eq_w : ∀ m : ℤ,
      a_c m * b_c m * u_hi (m + 2) * u_hi m = w m * u_hi (m + 2) * u_hi m := by
    intro m
    by_cases hv : ValidSU2ClebschGordan ta tb tc m (tga - m) tga
    · have hma := abs_le.mp hv.2.2.2.2.2.2.2.1
      have hnn : 0 ≤ (((ta - m) * (ta + m + 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ (ta - m) * (ta + m + 2) by nlinarith)
      dsimp only [a_c, b_c, w]
      rw [← Real.sqrt_mul hnn]
      congr 3; push_cast; ring
    · simp [u_hi, su2ClebschGordan_eq_zero_of_not_valid hv]
  have hsum3 : 2 * ∑ tal ∈ Icc (-ta - 2) ta, (a_c tal * b_c tal * u_hi (tal + 2) * u_hi tal) =
      ∑ m ∈ Icc (-ta) ta,
        ((tc * (tc + 2) - ta * (ta + 2) - tb * (tb + 2) - 2 * m * (tga - m) : ℤ) : ℝ) *
          (u_hi m) ^ 2 := by
    rw [sum_congr rfl fun m _ ↦ hcross_eq_w m]
    have hs_right : ∑ tal ∈ Icc (-ta - 2) ta, w tal * u_hi (tal + 2) * u_hi tal =
        ∑ m ∈ Icc (-ta) ta, w m * u_hi (m + 2) * u_hi m := by
      symm
      exact sum_subset (Icc_subset_Icc (by omega) le_rfl) fun m _ hnot ↦ by
        simp [hhi_out m hnot]
    have hs_left : ∑ tal ∈ Icc (-ta - 2) ta, w tal * u_hi (tal + 2) * u_hi tal =
        ∑ m ∈ Icc (-ta) ta, w (m - 2) * u_hi (m - 2) * u_hi m := by
      have hbij : ∑ m ∈ Icc (-ta) ta, w (m - 2) * u_hi (m - 2) * u_hi m =
          ∑ tal ∈ Icc (-ta - 2) (ta - 2), w tal * u_hi (tal + 2) * u_hi tal := by
        refine sum_bij (fun m _ ↦ m - 2) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun tal ht ↦ ⟨tal + 2, ?_, by ring⟩) (fun m _ ↦ ?_)
        · rw [mem_Icc] at hm ⊢; omega
        · rw [mem_Icc] at ht ⊢; omega
        · rw [show m - 2 + 2 = m by ring]; ring
      rw [hbij]
      exact (sum_subset (Icc_subset_Icc le_rfl (by omega)) fun tal _ hnot ↦ by
        have hnot2 : ¬ (tal + 2 ∈ Icc (-ta) ta) := by
          rw [mem_Icc] at hnot ⊢; omega
        simp [hhi_out (tal + 2) hnot2]).symm
    have htwo : 2 * ∑ tal ∈ Icc (-ta - 2) ta, w tal * u_hi (tal + 2) * u_hi tal =
        (∑ m ∈ Icc (-ta) ta, w m * u_hi (m + 2) * u_hi m) +
          ∑ m ∈ Icc (-ta) ta, w (m - 2) * u_hi (m - 2) * u_hi m := by
      rw [← hs_right, ← hs_left]; ring
    rw [htwo, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    have hkib := su2ClebschGordan_kibler_threeTerm ta tb tc m (tga - m) tga
    have hw_sh : Real.sqrt (((ta + m) * (ta - m + 2) * (tb - (tga - m)) *
        (tb + (tga - m) + 2) : ℤ) : ℝ) = w (m - 2) := by
      dsimp only [w]; congr 2; ring
    rw [hw_sh, show tga - m - 2 = tga - (m + 2) by ring,
      show tga - m + 2 = tga - (m - 2) by ring] at hkib
    change _ * u_hi m = w m * u_hi (m + 2) + w (m - 2) * u_hi (m - 2) at hkib
    linear_combination -u_hi m * hkib
  have htot : c_step * ∑ tal ∈ Icc (-ta) ta, (u_low tal) ^ 2 = c_step := by
    rw [hext_low, mul_sum, sum_congr rfl fun tal _ ↦ hsq_term tal,
      sum_add_distrib, sum_add_distrib, ← mul_sum, hsum1, hsum2, hsum3,
      ← sum_add_distrib, ← sum_add_distrib]
    have hcomb : ∀ m ∈ Icc (-ta) ta,
        (((ta + m) * (ta - m + 2) : ℤ) : ℝ) * (u_hi m) ^ 2 +
          (((tb + (tga - m)) * (tb - (tga - m) + 2) : ℤ) : ℝ) * (u_hi m) ^ 2 +
          ((tc * (tc + 2) - ta * (ta + 2) - tb * (tb + 2) - 2 * m * (tga - m) : ℤ) : ℝ) *
            (u_hi m) ^ 2 = c_step * (u_hi m) ^ 2 := by
      intro m _
      dsimp only [c_step]
      push_cast; ring
    rw [sum_congr rfl hcomb, ← mul_sum, ih, mul_one]
  exact mul_left_cancel₀ hc_pos.ne' (htot.trans (mul_one c_step).symm)

/-- **Diagonal magnetic normalization** of `Hypergeometric.su2ClebschGordan` under the doubled-spin
triangle and parity selection rules. -/
theorem sum_su2ClebschGordan_sq {ta tb tc tga : ℤ}
    (hta : 0 ≤ ta) (htb : 0 ≤ tb) (htc : 0 ≤ tc)
    (heab : Even (ta + tb + tc)) (hec : Even (tc + tga))
    (htga : |tga| ≤ tc)
    (htri1 : tc ≤ ta + tb) (htri2 : tb ≤ ta + tc) (htri3 : ta ≤ tb + tc) :
    ∑ tal ∈ Icc (-ta) ta, (su2ClebschGordan ta tb tc tal (tga - tal) tga) ^ 2 = 1 := by
  rw [abs_le] at htga
  obtain ⟨kc, hkc⟩ := hec
  obtain ⟨k, hk⟩ : ∃ n : ℕ, tc - tga = 2 * (n : ℤ) := ⟨((tc - tga) / 2).toNat, by omega⟩
  have hk_le : (k : ℤ) ≤ tc := by omega
  have htga_eq : tga = tc - 2 * (k : ℤ) := by omega
  rw [htga_eq]
  clear htga_eq hk hkc kc htga tga
  induction k with
  | zero =>
    simpa using sum_su2ClebschGordan_sq_top hta htb htc heab htri1 htri2 htri3
  | succ k ih =>
    have hk_le' : (k : ℤ) ≤ tc := by omega
    have hstep := sum_su2ClebschGordan_sq_step (tga := tc - 2 * (k : ℤ))
      hta (by omega) (by omega) (ih hk_le')
    simpa [show tc - 2 * (k : ℤ) - 2 = tc - 2 * (((k + 1 : ℕ) : ℤ)) by push_cast; ring] using hstep

/-- **Dual coupled-spin unitarity** of `Hypergeometric.su2ClebschGordan` when `(tal, tga - tal)` and
`(tal', tga - tal')` satisfy the single-spin bounds and parity selection rules. -/
theorem sum_su2ClebschGordan_mul_coupled {ta tb tal tal' tga : ℤ}
    (hta : 0 ≤ ta) (htb : 0 ≤ tb)
    (hea : Even (ta + tal)) (heb : Even (tb + (tga - tal)))
    (hea' : Even (ta + tal'))
    (htal : |tal| ≤ ta) (htbe : |tga - tal| ≤ tb)
    (htal' : |tal'| ≤ ta) (htbe' : |tga - tal'| ≤ tb) :
    ∑ tc ∈ Icc 0 (ta + tb),
      su2ClebschGordan ta tb tc tal (tga - tal) tga *
        su2ClebschGordan ta tb tc tal' (tga - tal') tga =
      if tal = tal' then 1 else 0 := by
  rw [abs_le] at htal htbe htal' htbe'
  obtain ⟨ka, hka⟩ := hea
  obtain ⟨kb, hkb⟩ := heb
  obtain ⟨ka', hka'⟩ := hea'
  let Lal : ℤ := max (-ta) (tga - tb)
  let Ual : ℤ := min ta (tga + tb)
  let Lc : ℤ := max |ta - tb| |tga|
  let Uc : ℤ := ta + tb
  have hcard_eq : (Uc - Lc) / 2 = (Ual - Lal) / 2 := by
    dsimp only [Lal, Ual, Lc, Uc]
    rcases le_total ta tb with hab | hab <;> rcases le_total 0 tga with hg | hg
    · rw [abs_of_nonpos (by omega), abs_of_nonneg hg]; omega
    · rw [abs_of_nonpos (by omega), abs_of_nonpos hg]; omega
    · rw [abs_of_nonneg (by omega), abs_of_nonneg hg]; omega
    · rw [abs_of_nonneg (by omega), abs_of_nonpos hg]; omega
  let N : ℕ := ((Uc - Lc) / 2).toNat + 1
  have hN_al : ((Ual - Lal) / 2).toNat + 1 = N := by dsimp only [N]; rw [hcard_eq]
  have hpar_Lc : Even (Lc + tga) := by
    dsimp only [Lc]
    rcases le_total |ta - tb| |tga| with hle | hle
    · rw [max_eq_right hle]
      rcases le_total 0 tga with hg | hg
      · rw [abs_of_nonneg hg]; exact ⟨tga, by ring⟩
      · rw [abs_of_nonpos hg]; exact ⟨0, by ring⟩
    · rw [max_eq_left hle]
      rcases le_total ta tb with hab | hab
      · rw [abs_of_nonpos (by omega)]; exact ⟨ka + kb - ta, by omega⟩
      · rw [abs_of_nonneg (by omega)]; exact ⟨ka + kb - tb, by omega⟩
  have hpar_Lal : Even (ta + Lal) := by
    dsimp only [Lal]
    rcases le_total (-ta) (tga - tb) with hle | hle
    · rw [max_eq_right hle]; exact ⟨ka + kb - tb, by omega⟩
    · rw [max_eq_left hle]; exact ⟨0, by ring⟩
  obtain ⟨kc0, hkc0⟩ := hpar_Lc
  obtain ⟨kal0, hkal0⟩ := hpar_Lal
  let cIdx : Fin N → ℤ := fun p ↦ Lc + 2 * (p : ℤ)
  let alIdx : Fin N → ℤ := fun q ↦ Lal + 2 * (q : ℤ)
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p q ↦
    su2ClebschGordan ta tb (cIdx p) (alIdx q) (tga - alIdx q) tga
  have hrow_red : ∀ f : ℤ → ℝ,
      (∀ m : ℤ, ¬ (Lal ≤ m ∧ m ≤ Ual ∧ Even (ta + m)) → f m = 0) →
      ∑ m ∈ Icc (-ta) ta, f m = ∑ q : Fin N, f (alIdx q) := by
    intro f hf0
    dsimp only [alIdx]
    rw [Fin.sum_univ_eq_sum_range (fun q ↦ f (Lal + 2 * (q : ℤ))) N,
      ← sum_image (f := f) (s := range N) (g := fun q : ℕ ↦ Lal + 2 * (q : ℤ))
        (fun q1 _ q2 _ h ↦ by dsimp only at h; omega)]
    symm
    refine sum_subset ?_ fun m _ hnot ↦ ?_
    · intro m hm
      rcases mem_image.mp hm with ⟨q, hq, rfl⟩
      rw [mem_range, ← hN_al] at hq
      rw [mem_Icc]
      have h2U : 2 * ((Ual - Lal) / 2) = Ual - Lal := by
        dsimp only [Ual]
        rcases le_total ta (tga + tb) with hu | hu
        · rw [min_eq_left hu]; omega
        · rw [min_eq_right hu]; omega
      have hLal_ge : -ta ≤ Lal := le_max_left _ _
      have hUal_le : Ual ≤ ta := min_le_left _ _
      omega
    · refine hf0 m fun ⟨hlo, hhi, hem⟩ ↦ hnot ?_
      obtain ⟨km, hkm⟩ := hem
      let q : ℕ := ((m - Lal) / 2).toNat
      have h2U : 2 * ((Ual - Lal) / 2) = Ual - Lal := by
        dsimp only [Ual]
        rcases le_total ta (tga + tb) with hu | hu
        · rw [min_eq_left hu]; omega
        · rw [min_eq_right hu]; omega
      have hq_lt : q < N := by rw [← hN_al]; omega
      exact mem_image.mpr ⟨q, mem_range.mpr hq_lt, by omega⟩
  have hMMt : M * M.transpose = 1 := by
    ext p p'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, M]
    have hvan : ∀ m : ℤ, ¬ (Lal ≤ m ∧ m ≤ Ual ∧ Even (ta + m)) →
        su2ClebschGordan ta tb (cIdx p) m (tga - m) tga *
          su2ClebschGordan ta tb (cIdx p') m (tga - m) tga = 0 := by
      intro m hbad
      have hz : su2ClebschGordan ta tb (cIdx p) m (tga - m) tga = 0 := by
        apply su2ClebschGordan_eq_zero_of_not_valid
        intro hv
        have hm1 := abs_le.mp hv.2.2.2.2.2.2.2.1
        have hm2 := abs_le.mp hv.2.2.2.2.2.2.2.2.1
        exact hbad ⟨by dsimp only [Lal]; omega, by dsimp only [Ual]; omega, hv.2.2.2.1⟩
      rw [hz, zero_mul]
    rw [← hrow_red _ hvan]
    by_cases hpp : p = p'
    · subst p'
      rw [ite_pos_u rfl]
      simp_rw [← sq]
      have hp_lt : (p : ℕ) < ((Uc - Lc) / 2).toNat + 1 := p.isLt
      have h2Uc : 2 * ((Uc - Lc) / 2) = Uc - Lc := by dsimp only [Uc]; omega
      have hc_le : cIdx p ≤ ta + tb := by dsimp only [cIdx, Uc] at hp_lt h2Uc ⊢; omega
      have hc_ge_diff : |ta - tb| ≤ cIdx p :=
        le_trans (le_max_left |ta - tb| |tga|) (by dsimp only [cIdx, Lc]; omega)
      have hc_ge_tga : |tga| ≤ cIdx p :=
        le_trans (le_max_right |ta - tb| |tga|) (by dsimp only [cIdx, Lc]; omega)
      rw [abs_le] at hc_ge_diff
      exact sum_su2ClebschGordan_sq hta htb (le_trans (abs_nonneg _) hc_ge_tga)
        ⟨ka + kb + kc0 + (p : ℤ) - tga, by dsimp only [cIdx]; omega⟩
        ⟨kc0 + (p : ℤ), by dsimp only [cIdx]; omega⟩
        hc_ge_tga hc_le (by omega) (by omega)
    · rw [ite_neg_u hpp]
      exact sum_su2ClebschGordan_mul_eq_zero_of_ne ta tb
        (fun hc ↦ hpp (Fin.ext (by dsimp only [cIdx] at hc; omega))) tga
  have hMtM : M.transpose * M = 1 := mul_eq_one_comm.mp hMMt
  have h2Ual : 2 * ((Ual - Lal) / 2) = Ual - Lal := by
    dsimp only [Ual]
    rcases le_total ta (tga + tb) with hu | hu
    · rw [min_eq_left hu]; omega
    · rw [min_eq_right hu]; omega
  let q : Fin N := ⟨((tal - Lal) / 2).toNat, by
    rw [← hN_al]
    have hlo : Lal ≤ tal := by dsimp only [Lal]; omega
    have hhi : tal ≤ Ual := by dsimp only [Ual]; omega
    omega⟩
  let q' : Fin N := ⟨((tal' - Lal) / 2).toNat, by
    rw [← hN_al]
    have hlo : Lal ≤ tal' := by dsimp only [Lal]; omega
    have hhi : tal' ≤ Ual := by dsimp only [Ual]; omega
    omega⟩
  have hq_eq : alIdx q = tal := by
    have hlo : Lal ≤ tal := by dsimp only [Lal]; omega
    dsimp only [alIdx, q]; omega
  have hq'_eq : alIdx q' = tal' := by
    have hlo : Lal ≤ tal' := by dsimp only [Lal]; omega
    dsimp only [alIdx, q']; omega
  have hentry := congrFun (congrFun hMtM q) q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
    M, hq_eq, hq'_eq] at hentry
  have hqq_iff : (q = q') ↔ (tal = tal') := by
    constructor
    · intro h; rw [← hq_eq, ← hq'_eq, h]
    · intro h; exact Fin.ext (by
        have := hq_eq; have := hq'_eq
        dsimp only [alIdx] at *; omega)
  simp only [hqq_iff] at hentry
  have hcol_red : ∑ tc ∈ Icc 0 (ta + tb),
      su2ClebschGordan ta tb tc tal (tga - tal) tga *
        su2ClebschGordan ta tb tc tal' (tga - tal') tga =
      ∑ p : Fin N,
        su2ClebschGordan ta tb (cIdx p) tal (tga - tal) tga *
          su2ClebschGordan ta tb (cIdx p) tal' (tga - tal') tga := by
    dsimp only [cIdx]
    rw [Fin.sum_univ_eq_sum_range
      (fun p ↦ su2ClebschGordan ta tb (Lc + 2 * (p : ℤ)) tal (tga - tal) tga *
        su2ClebschGordan ta tb (Lc + 2 * (p : ℤ)) tal' (tga - tal') tga) N,
      ← sum_image
        (f := fun tc ↦ su2ClebschGordan ta tb tc tal (tga - tal) tga *
          su2ClebschGordan ta tb tc tal' (tga - tal') tga)
        (s := range N) (g := fun p : ℕ ↦ Lc + 2 * (p : ℤ))
        (fun p1 _ p2 _ h ↦ by dsimp only at h; omega)]
    have h2Uc : 2 * ((Uc - Lc) / 2) = Uc - Lc := by dsimp only [Uc]; omega
    symm
    refine sum_subset ?_ fun tc _ hnot ↦ ?_
    · intro tc htc_im
      rcases mem_image.mp htc_im with ⟨p, hp, rfl⟩
      rw [mem_range] at hp; rw [mem_Icc]
      have hLc0 : 0 ≤ Lc := le_trans (abs_nonneg _) (le_max_left _ _)
      dsimp only [N, Uc] at hp h2Uc ⊢; omega
    · have hz : su2ClebschGordan ta tb tc tal (tga - tal) tga = 0 := by
        apply su2ClebschGordan_eq_zero_of_not_valid
        intro hv
        rcases hv with ⟨_, _, _, _, _, hec, _, _, _, htga_c, htri1, htri2, htri3⟩
        obtain ⟨kc, hkc⟩ := hec
        have hLc_le : Lc ≤ tc := by
          dsimp only [Lc]
          exact max_le (abs_le.mpr ⟨by omega, by omega⟩) htga_c
        let p : ℕ := ((tc - Lc) / 2).toNat
        have hp_lt : p < N := by dsimp only [p, N, Uc] at h2Uc ⊢; omega
        exact hnot (mem_image.mpr ⟨p, mem_range.mpr hp_lt, by dsimp only [p]; omega⟩)
      rw [hz, zero_mul]
  exact hcol_red.trans hentry

/-- **Singlet-triplet unitarity witness** at `ta = tb = 1`, `tga = 0` (`1/2 ⊗ 1/2 = 0 ⊕ 1`). -/
theorem sum_su2ClebschGordan_unitarity_witness :
    ∑ tal ∈ Icc (-1) 1, (su2ClebschGordan 1 1 0 tal (-tal) 0) ^ 2 = 1 ∧
      ∑ tal ∈ Icc (-1) 1,
        su2ClebschGordan 1 1 0 tal (-tal) 0 * su2ClebschGordan 1 1 2 tal (-tal) 0 = 0 ∧
      ∑ tc ∈ Icc 0 2, (su2ClebschGordan 1 1 tc 1 (-1) 0) ^ 2 = 1 := by
  have h1 : ∑ tal ∈ Icc (-1) 1, (su2ClebschGordan 1 1 0 tal (-tal) 0) ^ 2 = 1 := by
    simpa only [zero_sub] using
      sum_su2ClebschGordan_sq (ta := 1) (tb := 1) (tc := 0) (tga := 0)
        (by omega) (by omega) (by omega) ⟨1, rfl⟩ ⟨0, rfl⟩ (by simp)
        (by omega) (by omega) (by omega)
  have h2 : ∑ tal ∈ Icc (-1) 1,
      su2ClebschGordan 1 1 0 tal (-tal) 0 * su2ClebschGordan 1 1 2 tal (-tal) 0 = 0 := by
    simpa only [zero_sub] using
      sum_su2ClebschGordan_mul_eq_zero_of_ne 1 1 (tc := 0) (tc' := 2) (by omega) 0
  have h3 : ∑ tc ∈ Icc 0 2, (su2ClebschGordan 1 1 tc 1 (-1) 0) ^ 2 = 1 := by
    have hc := sum_su2ClebschGordan_mul_coupled (ta := 1) (tb := 1) (tal := 1) (tal' := 1)
      (tga := 0) (by omega) (by omega) ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩
      (by simp) (by simp) (by simp) (by simp)
    rw [show (1 : ℤ) + 1 = 2 by rfl] at hc
    simpa only [zero_sub, ↓reduceIte, sq] using hc
  exact ⟨h1, h2, h3⟩

end Hypergeometric
