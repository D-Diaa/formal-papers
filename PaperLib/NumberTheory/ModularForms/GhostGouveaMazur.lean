/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostSeries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ModularForms.GhostCongruentDuality
import PaperLib.NumberTheory.ModularForms.GhostDegreeGrowth
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg
import PaperLib.NumberTheory.ModularForms.GhostPuncturedSteps
import PaperLib.NumberTheory.ModularForms.GhostSlopeValuation
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Ren's Localized Gouvêa–Mazur Theorem for Ghost Series

This module proves unconditionally under standard Lean axioms Ren's localized Gouvêa–Mazur
theorem for ghost series (*Math. Ann.* **390**, 2024, Theorem 1.4): for every prime `p ≥ 11`,
`2 ≤ a ≤ p - 5`, `s < p - 1`, `m ≥ 4`, and classical weights `k₁, k₂ ≥ m - 2` with
`p^m ∣ |k₁ - k₂|`, the ghost slopes at `w_{k₁}` and `w_{k₂}` coincide at every index `i` where
either slope is at most `m - 4`.

## Proof overview

1. **Quadratic lower bound and strict bend**: using the strictly increasing degree increments of
   `ghostCoeffPoly` (`GhostDegreeGrowth`), the first strict bend `B > i` of the Newton polygon
   `NP(w₁)` satisfies `B ≤ 2 * m - 7`, touches `v(w₁, B)`, and admits a supporting line `L_c` of
   slope `c := s_i(w₁) ≤ m - 4` that automatically lies below `v(w₂, n)` for all `n ≥ 2 * m - 7`.
2. **At most one nearby congruent weight**: for `n ≤ M_bound := 2 * (p + 1) * m + 4 * p`, every
   active root `k'` of `ghostCoeffPoly p a s n` satisfies `k' < p^m`. By coprimality of `p - 1`
   and `p^m`, at most one `k₀ < p^m` satisfies `p^m ∣ (k₁ - ghostWeight p a s k₀)`. All other
   factors have identical `p`-adic valuations at `w₁`, `w₂`, and `w_{k₀}`.
3. **Newform-range dichotomy**: if no such `k₀` has `d_{k₀}^ur < 2 * m - 7`, then `v(w₁) = v(w₂)`
   on `[0, 2 * m - 7]` and truncation at `B` yields `s_i(w₁) = s_i(w₂)`. Otherwise, either:
   - the `k₀`-contribution keeps `v(w₁)` and `v(w₂)` on or above the newform chord across
     `(d_ur, d - d_ur)`, in which case excising `(d_ur, d - d_ur)` leaves both Newton polygons
     unchanged and equal up to `B`; or
   - some `n₀ ∈ (d_ur, d - d_ur)` dips below the newform chord, whence our punctured step lower
     bound `H(r + 1) - H(r) ≥ -2` (`ghostHatVal_newform_step_ge_neg_two`) forces
     `(k - 2) / 2 > m - 1 > m - 4`, forcing `B ≤ d_ur` and again `s_i(w₁) = s_i(w₂)`.

## References

* R. Ren, "The localized Gouvêa–Mazur conjecture", *Math. Ann.* **390** (2024), 3969–3993,
  Theorem 1.4.

## Companion LaTeX labels

* `\label{thm:mf-ghgm-main}`: `ren_ghost_gouvea_mazur_proved`.
-/

public section

open ModularForm.GhostSeries
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Elementary factorial, power, and ultrametric weight-point bounds -/

private lemma mul_sum_Icc_factorization_le {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p - 1) * (∑ x ∈ Finset.Icc 1 n, x.factorization p) ≤ n := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · have hrec : ∑ x ∈ Finset.Icc 1 n, x.factorization p =
          n / p + ∑ y ∈ Finset.Icc 1 (n / p), y.factorization p := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun x ↦ p ∣ x)]
        have hndvd : ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ ¬ p ∣ x), x.factorization p = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          exact Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hx).2
        rw [hndvd, add_zero]
        have hbij : ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ p ∣ x), x.factorization p =
            ∑ y ∈ Finset.Icc 1 (n / p), (1 + y.factorization p) := by
          refine Finset.sum_bij (fun x _ ↦ x / p) ?_ ?_ ?_ ?_
          · intro x hx
            obtain ⟨hxI, hpx⟩ := Finset.mem_filter.mp hx
            obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hxI
            refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hxn⟩
            obtain ⟨q, rfl⟩ := hpx
            have hq : 1 ≤ q := by nlinarith
            simpa [Nat.mul_div_cancel_left _ hp_pos] using hq
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hx₁).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2
            rw [← h1, ← h2, heq]
          · intro y hy
            obtain ⟨hy1, hyn⟩ := Finset.mem_Icc.mp hy
            refine ⟨p * y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p y⟩,
              Nat.mul_div_cancel_left y hp_pos⟩
            · nlinarith
            · exact (Nat.le_div_iff_mul_le hp_pos).mp hyn |> fun h ↦ by linarith
          · intro x hx
            obtain ⟨hxI, hpx⟩ := Finset.mem_filter.mp hx
            obtain ⟨hx1, _⟩ := Finset.mem_Icc.mp hxI
            obtain ⟨q, rfl⟩ := hpx
            have hq0 : q ≠ 0 := by intro hq; subst hq; simp at hx1
            rw [Nat.mul_div_cancel_left q hp_pos, Nat.factorization_mul hp.ne_zero hq0,
              Finsupp.add_apply, hp.factorization_self]
        rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
          Nat.add_sub_cancel]
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp.one_lt
      have hih := ih (n / p) hlt
      rw [hrec, mul_add]
      have hmul : p * (n / p) ≤ n := Nat.mul_div_le n p
      have hsplit : (p - 1) * (n / p) + n / p = p * (n / p) := by
        rw [← add_one_mul]; congr 1; exact Nat.sub_add_cancel hp.one_le
      omega

private lemma three_mul_sq_mul_lt_pow {p m : ℕ} (hp : 11 ≤ p) (hm : 4 ≤ m) :
    3 * p * p * m < p ^ m := by
  have hind : ∀ t : ℕ, 4 ≤ t → 3 * p * p * t < p ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hpp : 12 < p * p := by nlinarith
      have h4 : p ^ 4 = (p * p) * (p * p) := by ring
      have hmul : 12 * (p * p) < (p * p) * (p * p) := Nat.mul_lt_mul_of_pos_right hpp (by nlinarith)
      linarith
    | succ t ht ih =>
      rw [pow_succ]
      have h1 : 3 * p * p * (t + 1) ≤ 2 * (3 * p * p * t) := by
        calc 3 * p * p * (t + 1) = 3 * p * p * t + 3 * p * p := by ring
          _ ≤ 3 * p * p * t + 3 * p * p * t :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
          _ = 2 * (3 * p * p * t) := by ring
      have h2 : 2 * p ^ t ≤ p ^ t * p := by
        calc 2 * p ^ t = p ^ t * 2 := mul_comm _ _
          _ ≤ p ^ t * p := Nat.mul_le_mul_left _ (by omega)
      linarith
  exact hind m hm

private lemma norm_intCast_eq_zpow_factorization {p : ℕ} [hp : Fact p.Prime] {z : ℤ}
    (hz : z ≠ 0) :
    ‖(z : ℚ_[p])‖ = (p : ℝ) ^ (-((Int.natAbs z).factorization p : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hz), Padic.valuation_intCast]
  congr 1; unfold padicValInt
  simp only [Nat.factorization_def _ hp.out]

private lemma norm_sub_eq_of_dvd_not_dvd {p m : ℕ} [hp : Fact p.Prime] {k₁ k₂ k' : ℤ}
    (h12 : p ^ m ∣ Int.natAbs (k₁ - k₂)) (h1' : ¬ p ^ m ∣ Int.natAbs (k₁ - k')) :
    ‖((k₂ - k' : ℤ) : ℚ_[p])‖ = ‖((k₁ - k' : ℤ) : ℚ_[p])‖ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h1'_ne : k₁ - k' ≠ 0 := by intro h; apply h1'; rw [h]; simp
  have hdiff_le : ‖((k₁ - k₂ : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    by_cases h0 : k₁ - k₂ = 0
    · rw [h0]; simp only [Int.cast_zero, norm_zero]; positivity
    · have hne_nat : Int.natAbs (k₁ - k₂) ≠ 0 := Int.natAbs_ne_zero.mpr h0
      have hfac : m ≤ (Int.natAbs (k₁ - k₂)).factorization p :=
        (hp.out.pow_dvd_iff_le_factorization hne_nat).mp h12
      rw [norm_intCast_eq_zpow_factorization h0]
      exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
  have h1'_gt : (p : ℝ) ^ (-(m : ℤ)) < ‖((k₁ - k' : ℤ) : ℚ_[p])‖ := by
    have hne_nat : Int.natAbs (k₁ - k') ≠ 0 := Int.natAbs_ne_zero.mpr h1'_ne
    have hfac : (Int.natAbs (k₁ - k')).factorization p < m := by
      by_contra hge; push Not at hge
      exact h1' ((hp.out.pow_dvd_iff_le_factorization hne_nat).mpr hge)
    rw [norm_intCast_eq_zpow_factorization h1'_ne]
    exact zpow_lt_zpow_right₀ hp_gt1 (by omega)
  have hlt : ‖(-((k₁ - k₂ : ℤ) : ℚ_[p]))‖ < ‖((k₁ - k' : ℤ) : ℚ_[p])‖ := by
    rw [norm_neg]; exact lt_of_le_of_lt hdiff_le h1'_gt
  have hsum : ((k₂ - k' : ℤ) : ℚ_[p]) = ((k₁ - k' : ℤ) : ℚ_[p]) + (-((k₁ - k₂ : ℤ) : ℚ_[p])) := by
    push_cast; ring
  rw [hsum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

private lemma padicNormAddVal_weightPoint_sub_congr {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k₁ k₂ k' : ℤ} (h12 : p ^ m ∣ Int.natAbs (k₁ - k₂))
    (h1' : ¬ p ^ m ∣ Int.natAbs (k₁ - k')) :
    padicNormAddVal p ℚ_[p]
        (((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p])) =
      padicNormAddVal p ℚ_[p]
        (((weightPoint p k₂ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p])) := by
  have h1'_ne : k₁ ≠ k' := by
    intro h; apply h1'; rw [h, sub_self]; simp
  have h2'_ne : k₂ ≠ k' := by
    intro h; apply h1'; rw [h] at h12; exact h12
  have hne1 : ((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ h1'_ne (weightPoint_injective hp2 (PadicInt.coe_inj.mp h))
  have hne2 : ((weightPoint p k₂ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ h2'_ne (weightPoint_injective hp2 (PadicInt.coe_inj.mp h))
  rw [padicNormAddVal_apply_of_ne_zero hne1, padicNormAddVal_apply_of_ne_zero hne2,
    norm_weightPoint_sub_eq hp2, norm_weightPoint_sub_eq hp2,
    norm_sub_eq_of_dvd_not_dvd h12 h1']

private lemma padicNormAddVal_weightPoint_sub_ge_of_dvd {p m : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {k₁ k' : ℤ} (h1' : p ^ m ∣ Int.natAbs (k₁ - k')) :
    WithTop.some ((m : ℝ) + 1) ≤
      padicNormAddVal p ℚ_[p]
        (((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p])) := by
  by_cases h0 : ((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p]) = 0
  · rw [h0, AddValuation.map_zero]; exact le_top
  · have hne : k₁ - k' ≠ 0 := fun h ↦ h0 (by rw [sub_eq_zero.mp h, sub_self])
    have hne_nat : Int.natAbs (k₁ - k') ≠ 0 := Int.natAbs_ne_zero.mpr hne
    have hfac : m ≤ (Int.natAbs (k₁ - k')).factorization p :=
      (hp.out.pow_dvd_iff_le_factorization hne_nat).mp h1'
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
    have hnorm : ‖((weightPoint p k₁ : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p k' : ℤ_[p]) : ℚ_[p])‖ =
        (p : ℝ) ^ (-(1 + ((Int.natAbs (k₁ - k')).factorization p : ℤ))) := by
      rw [norm_weightPoint_sub_eq hp2, norm_intCast_eq_zpow_factorization hne,
        show (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℤ) from (zpow_neg_one _).symm,
        ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
      congr 1; ring
    rw [padicNormAddVal_apply_of_ne_zero h0, WithTop.coe_le_coe, hnorm, Real.log_zpow]
    push_cast
    have hmul : -(-(1 + ((Int.natAbs (k₁ - k')).factorization p : ℝ)) * Real.log (p : ℝ)) /
        Real.log (p : ℝ) = 1 + ((Int.natAbs (k₁ - k')).factorization p : ℝ) := by
      field_simp [hlogp.ne']
    rw [hmul]
    have : (m : ℝ) ≤ ((Int.natAbs (k₁ - k')).factorization p : ℝ) := by exact_mod_cast hfac
    linarith

/-! ### 2. Punctured symmetry and newform step lower bound `H(r + 1) - H(r) ≥ -2` -/

private lemma ghostHatVal_punctured_symmetry {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet n : ℕ)
    (hn1 : (unramifiedClassicalRank p a s k_bullet).toNat ≤ n)
    (hn2 : 2 * n ≤ (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    ghostHatVal p a s {k_bullet} k₀ (d - n) - ghostHatVal p a s {k_bullet} k₀ n =
      (((d - n : ℕ) : ℝ) - (n : ℝ)) * (((k₀ : ℝ) - 2) / 2) := by
  intro k₀ d
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
  have hnew_nn := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hnew_eq := newClassicalRank_eq p a s k_bullet
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have hdur_c : ((unramifiedClassicalRank p a s k_bullet).toNat : ℤ) =
      unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg hdur_nn
  have hd_c : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by dsimp [d]; omega
  set half : ℕ := d / 2
  have h2half : 2 * half = d := by dsimp [half]; omega
  let H := ghostHatVal p a s {k_bullet} k₀
  have hind : ∀ t ≤ half - n, H (half + t) - H (half - t) = ((k₀ : ℝ) - 2) * (t : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      set r := half - (t + 1)
      have hst := ghostHatVal_punctured_al_step_of_five_le hp ha1 ha2 hs (k_bullet := k_bullet)
        (n := r) (by dsimp [r]; omega) (by dsimp [r]; omega)
      change (H (r + 1) - H r) + (H (d - r) - H (d - 1 - r)) = (k₀ : ℝ) - 2 at hst
      have h1 : r + 1 = half - t := by dsimp [r]; omega
      have h2 : d - r = half + (t + 1) := by dsimp [r]; omega
      have h3 : d - 1 - r = half + t := by dsimp [r]; omega
      rw [h1, h2, h3] at hst
      have := ih (by omega); push_cast; linarith
  have hres := hind (half - n) le_rfl
  rw [show half + (half - n) = d - n by omega, show half - (half - n) = n by omega] at hres
  have hdiff : ((d - n : ℕ) : ℝ) - (n : ℝ) = 2 * ((half - n : ℕ) : ℝ) := by
    have hz : ((d - n : ℕ) : ℤ) - (n : ℤ) = 2 * ((half - n : ℕ) : ℤ) := by omega
    exact_mod_cast hz
  rw [hres, hdiff]; ring

private lemma ghostHatVal_newform_step_ge_neg_two {p a s : ℕ} [hp_pr : Fact p.Prime]
    (hp : 11 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet r : ℕ)
    (hr1 : unramifiedClassicalRank p a s k_bullet ≤ (r : ℤ))
    (hr2 : (r : ℤ) + deltaShift p a s ≤ (k_bullet : ℤ)) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    (-2 : ℝ) ≤ ghostHatVal p a s {k_bullet} k₀ (r + 1) -
      ghostHatVal p a s {k_bullet} k₀ r := by
  intro k₀
  have hp5 : 5 ≤ p := by omega
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp5 hs
  have ⟨hdt1, ht1_u, ht13, _, ht2_u⟩ := urShift_bounds_five hp5 ha1 ha2 hs
  have hstep := ghostHatVal_congruent_succ_sub_eq hp5 ha1 ha2 hs k_bullet r
  dsimp only at hstep
  set f : ℕ → ℝ := fun k' ↦ 1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ)
  set Ip : Finset ℕ := (Finset.range (ghostSupportBound p (r + 1))).filter fun k' ↦
    k' ≠ k_bullet ∧ unramifiedClassicalRank p a s k' ≤ (r : ℤ) ∧
      (r : ℤ) + deltaShift p a s ≤ (k' : ℤ)
  set Im : Finset ℕ := (Finset.range (ghostSupportBound p (r + 1))).filter fun k' ↦
    k' ≠ k_bullet ∧ (k' : ℤ) < (r : ℤ) + deltaShift p a s ∧
      (r : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
  change (-2 : ℝ) ≤ _
  rw [hstep]
  have hf_nn : ∀ k' : ℕ, (0 : ℝ) ≤ f k' := fun k' ↦ by dsimp [f]; positivity
  have hW1_nn : 0 ≤ ∑ k' ∈ Ip, f k' := Finset.sum_nonneg fun k' _ ↦ hf_nn k'
  -- Handle small cases r ≤ 1 directly (Im ⊆ {δ.toNat} and k_bullet < p^2).
  by_cases hsmall : r ≤ 1
  · set c₀ : ℕ := (deltaShift p a s).toNat
    have hc₀_eq : (c₀ : ℤ) = deltaShift p a s := Int.toNat_of_nonneg hd0
    have hIm_sub : Im ⊆ {c₀} := by
      intro k' hk'
      simp only [Im, Finset.mem_filter] at hk'
      simp only [Finset.mem_singleton]
      have hd0_nn := unramifiedClassicalRank_nonneg_of_five_le hp5 ha1 ha2 hs k'
      omega
    have hW2_le : ∑ k' ∈ Im, f k' ≤ 2 := by
      by_cases hc : c₀ ∈ Im
      · have hIm_eq : Im = {c₀} :=
          Finset.Subset.antisymm hIm_sub (Finset.singleton_subset_iff.mpr hc)
        rw [hIm_eq, Finset.sum_singleton]
        have hkc_ne : k_bullet ≠ c₀ := (Finset.mem_filter.mp hc).2.1.symm
        have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1 ha2 hs k_bullet
        have hdiff_pos : 0 < Int.natAbs ((k_bullet : ℤ) - (c₀ : ℤ)) := by omega
        have hdiff_lt_sq : Int.natAbs ((k_bullet : ℤ) - (c₀ : ℤ)) < p * p := by
          have h2k : 2 * (k_bullet : ℤ) < ((p : ℤ) + 1) * 1 +
              (urShift1 p a s + urShift2 p a s) := by
            have := mul_le_mul_of_nonneg_left
              (show unramifiedClassicalRank p a s k_bullet ≤ 1 by omega)
              (by omega : (0 : ℤ) ≤ (p : ℤ) + 1)
            linarith
          have hk_lt : k_bullet < p * p := by nlinarith
          omega
        have hfac_le : (Int.natAbs ((k_bullet : ℤ) - (c₀ : ℤ))).factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hdvd : p ^ 2 ∣ Int.natAbs ((k_bullet : ℤ) - (c₀ : ℤ)) :=
            (hp_pr.out.pow_dvd_iff_le_factorization hdiff_pos.ne').mpr hgt
          have hle := Nat.le_of_dvd hdiff_pos hdvd
          nlinarith
        dsimp [f]
        have : ((Int.natAbs ((k_bullet : ℤ) - (c₀ : ℤ))).factorization p : ℝ) ≤ 1 := by
          exact_mod_cast hfac_le
        linarith
      · have hIm_e : Im = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := Finset.mem_singleton.mp (hIm_sub hx); subst this; exact hc hx
        rw [hIm_e, Finset.sum_empty]; norm_num
    linarith
  -- General case: 2 ≤ r. Here W₁ - W₂ ≥ 0.
  have hr2 : 2 ≤ r := by omega
  set L₁ : ℕ := ((r : ℤ) + deltaShift p a s).toNat
  have hL₁_eq : (L₁ : ℤ) = (r : ℤ) + deltaShift p a s := Int.toNat_of_nonneg (by omega)
  have hL₁_pos : 1 ≤ L₁ := by omega
  have hL₁_le_kb : L₁ ≤ k_bullet := by omega
  -- Upper end U₁ of Ip: largest k' with d_ur(k') ≤ r.
  have hk_ex : ∃ k : ℕ, (r : ℤ) < unramifiedClassicalRank p a s k := by
    refine ⟨(p + 1) * (r + 3), ?_⟩
    have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1 ha2 hs ((p + 1) * (r + 3))
    push_cast at hhi
    by_contra hle; push Not at hle
    have hm := mul_le_mul_of_nonneg_left hle (by omega : (0 : ℤ) ≤ (p : ℤ) + 1)
    nlinarith
  set K_hi : ℕ := Nat.find hk_ex
  have hKhi_gt : (r : ℤ) < unramifiedClassicalRank p a s K_hi := Nat.find_spec hk_ex
  have hkb_lt_Khi : k_bullet < K_hi := by
    by_contra hge; push Not at hge
    have := unramifiedClassicalRank_mono_five (p := p) (a := a) (s := s) K_hi k_bullet hge
    omega
  set U₁ : ℕ := K_hi - 1
  have hkb_le_U₁ : k_bullet ≤ U₁ := by omega
  have hU₁_ur : unramifiedClassicalRank p a s U₁ ≤ (r : ℤ) := by
    by_contra hgt; push Not at hgt
    exact Nat.find_min hk_ex (show U₁ < K_hi by omega) hgt
  have hIp_sub : (Finset.Icc L₁ U₁).erase k_bullet ⊆ Ip := by
    intro k' hk'
    obtain ⟨hne, hkI⟩ := Finset.mem_erase.mp hk'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hkI
    have hur : unramifiedClassicalRank p a s k' ≤ (r : ℤ) :=
      (unramifiedClassicalRank_mono_five k' U₁ h2).trans hU₁_ur
    have hk'_B : k' < ghostSupportBound p (r + 1) := by
      have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1 ha2 hs k'
      rw [ghostSupportBound_eq]; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'_B, hne, hur, by omega⟩
  have hW1_ge : ((U₁ - L₁ : ℕ) : ℝ) ≤ ∑ k' ∈ Ip, f k' := by
    have h1 : ∑ k' ∈ (Finset.Icc L₁ U₁).erase k_bullet, (1 : ℝ) ≤
        ∑ k' ∈ (Finset.Icc L₁ U₁).erase k_bullet, f k' :=
      Finset.sum_le_sum fun k' _ ↦ by
        dsimp [f]
        have hnn : (0 : ℝ) ≤ ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ) :=
          Nat.cast_nonneg _
        linarith
    have h2 : ∑ k' ∈ (Finset.Icc L₁ U₁).erase k_bullet, f k' ≤ ∑ k' ∈ Ip, f k' :=
      Finset.sum_le_sum_of_subset_of_nonneg hIp_sub fun k' _ _ ↦ hf_nn k'
    have hcard : ((Finset.Icc L₁ U₁).erase k_bullet).card = U₁ - L₁ := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hL₁_le_kb, hkb_le_U₁⟩), Nat.card_Icc]
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
    exact h1.trans h2
  -- Lower end L₂ of Im.
  have him_ex : ∃ k : ℕ, (r : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k := by
    refine ⟨k_bullet, ?_⟩
    have hnew := newClassicalRank_nonneg hp5 ha1 ha2 hs k_bullet
    rw [newClassicalRank_eq] at hnew; omega
  set L₂ : ℕ := Nat.find him_ex
  have hL₂_gt : (r : ℤ) < 2 * (L₂ : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s L₂ := Nat.find_spec him_ex
  by_cases hL₂_ge : L₁ ≤ L₂
  · have hIm_e : Im = ∅ := by
      ext k'; simp only [Im, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hlt, hgt⟩
      have := Nat.find_min' him_ex hgt; omega
    rw [hIm_e, Finset.sum_empty]; linarith
  · push Not at hL₂_ge
    have hIm_sub : Im ⊆ Finset.Icc L₂ (L₁ - 1) := by
      intro k' hk'
      obtain ⟨_, _, hlt, hgt⟩ := Finset.mem_filter.mp hk'
      exact Finset.mem_Icc.mpr ⟨Nat.find_min' him_ex hgt, by omega⟩
    have hW2_le : ∑ k' ∈ Im, f k' ≤
        ((L₁ - L₂ : ℕ) : ℝ) +
          ((∑ x ∈ Finset.Icc 1 (k_bullet - L₂), x.factorization p : ℕ) : ℝ) := by
      have h1 : ∑ k' ∈ Im, f k' ≤ ∑ k' ∈ Finset.Icc L₂ (L₁ - 1), f k' :=
        Finset.sum_le_sum_of_subset_of_nonneg hIm_sub fun k' _ _ ↦ hf_nn k'
      have h2 : ∑ k' ∈ Finset.Icc L₂ (L₁ - 1), f k' =
          ((L₁ - L₂ : ℕ) : ℝ) +
            ((∑ k' ∈ Finset.Icc L₂ (L₁ - 1), (k_bullet - k').factorization p : ℕ) : ℝ) := by
        dsimp [f]
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
          Nat.cast_sum]
        congr 1
        · congr 1; omega
        · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
          have hk'_le : k' ≤ k_bullet := by have := (Finset.mem_Icc.mp hk').2; omega
          have habs : Int.natAbs ((k_bullet : ℤ) - (k' : ℤ)) = k_bullet - k' := by omega
          rw [habs]
      have h3 : ∑ k' ∈ Finset.Icc L₂ (L₁ - 1), (k_bullet - k').factorization p ≤
          ∑ x ∈ Finset.Icc 1 (k_bullet - L₂), x.factorization p := by
        have hinj : ∑ k' ∈ Finset.Icc L₂ (L₁ - 1), (k_bullet - k').factorization p =
            ∑ x ∈ (Finset.Icc L₂ (L₁ - 1)).image (fun k' ↦ k_bullet - k'), x.factorization p := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2
          dsimp only at hab; omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk'
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3r : ((∑ k' ∈ Finset.Icc L₂ (L₁ - 1), (k_bullet - k').factorization p : ℕ) : ℝ) ≤
          ((∑ x ∈ Finset.Icc 1 (k_bullet - L₂), x.factorization p : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    -- Now prove (p - 1) * (U₁ - L₁ - (L₁ - L₂) - F(k_bullet - L₂)) ≥ 0 in ℤ!
    have hfac_nat := mul_sum_Icc_factorization_le (p := p) (k_bullet - L₂)
    set F : ℕ := ∑ x ∈ Finset.Icc 1 (k_bullet - L₂), x.factorization p
    have hfac_z : ((p : ℤ) - 1) * (F : ℤ) ≤ (U₁ : ℤ) - (L₂ : ℤ) := by
      have h1 : ((p : ℤ) - 1) * (F : ℤ) ≤ (k_bullet : ℤ) - (L₂ : ℤ) := by
        have hcast : ((p - 1 : ℕ) : ℤ) * (F : ℤ) ≤ ((k_bullet - L₂ : ℕ) : ℤ) := by
          exact_mod_cast hfac_nat
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hkl : ((k_bullet - L₂ : ℕ) : ℤ) = (k_bullet : ℤ) - (L₂ : ℤ) := by omega
        rwa [hp1, hkl] at hcast
      omega
    have hp1_nn : (0 : ℤ) ≤ (p : ℤ) + 1 := by omega
    have hU1_lo : ((p : ℤ) + 1) * ((r : ℤ) - 1) + (2 * deltaShift p a s + 1) ≤ 2 * (U₁ : ℤ) := by
      have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1 ha2 hs K_hi
      have hK_eq : (K_hi : ℤ) = (U₁ : ℤ) + 1 := by omega
      have hmul := mul_le_mul_of_nonneg_left
        (show (r : ℤ) - 1 ≤ unramifiedClassicalRank p a s K_hi - 2 by omega) hp1_nn
      linarith
    have hL2_lo : ((p : ℤ) + 1) * (r : ℤ) - ((p : ℤ) + 1) * (1 - 2 * deltaShift p a s) -
        (2 * (p : ℤ) - 2 + deltaShift p a s) ≤ 2 * (p : ℤ) * (L₂ : ℤ) := by
      have ⟨_, hhi2⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1 ha2 hs L₂
      have hmul := mul_le_mul_of_nonneg_left
        (show unramifiedClassicalRank p a s L₂ ≤
          2 * (L₂ : ℤ) + 1 - 2 * deltaShift p a s - (r : ℤ) by omega) hp1_nn
      linarith
    have hcomb : (0 : ℤ) ≤ ((p : ℤ) - 2) * (2 * (U₁ : ℤ)) + 2 * (p : ℤ) * (L₂ : ℤ) -
        4 * ((p : ℤ) - 1) * (L₁ : ℤ) := by
      have hm1 := mul_le_mul_of_nonneg_left hU1_lo (by omega : (0 : ℤ) ≤ (p : ℤ) - 2)
      have hquad : (p : ℤ) * (p : ℤ) + (p : ℤ) ≤ ((p : ℤ) - 1) * ((p : ℤ) - 3) * (r : ℤ) := by
        have h1 : (p : ℤ) * (p : ℤ) + (p : ℤ) ≤ 2 * (((p : ℤ) - 1) * ((p : ℤ) - 3)) := by
          have : 0 ≤ ((p : ℤ) - 9) * (p : ℤ) := mul_nonneg (by omega) (by omega)
          linarith
        have h2 : 2 * (((p : ℤ) - 1) * ((p : ℤ) - 3)) ≤
            (r : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) - 3)) :=
          mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ (r : ℤ))
            (mul_nonneg (by omega) (by omega))
        linarith
      rcases le_or_gt (deltaShift p a s) 0 with hδ0 | hδ1
      · have hδ : deltaShift p a s = 0 := by omega
        rw [hδ] at hm1 hL2_lo hL₁_eq
        have halg : ((p : ℤ) - 2) * (((p : ℤ) + 1) * ((r : ℤ) - 1) + (2 * 0 + 1)) +
            (((p : ℤ) + 1) * (r : ℤ) - ((p : ℤ) + 1) * (1 - 2 * 0) - (2 * (p : ℤ) - 2 + 0)) -
            4 * ((p : ℤ) - 1) * ((r : ℤ) + 0) =
            ((p : ℤ) - 1) * ((p : ℤ) - 3) * (r : ℤ) - ((p : ℤ) * (p : ℤ) + (p : ℤ)) + 1 := by ring
        rw [hL₁_eq]; linarith
      · have hδ : deltaShift p a s = 1 := by omega
        rw [hδ] at hm1 hL2_lo hL₁_eq
        have halg : ((p : ℤ) - 2) * (((p : ℤ) + 1) * ((r : ℤ) - 1) + (2 * 1 + 1)) +
            (((p : ℤ) + 1) * (r : ℤ) - ((p : ℤ) + 1) * (1 - 2 * 1) - (2 * (p : ℤ) - 2 + 1)) -
            4 * ((p : ℤ) - 1) * ((r : ℤ) + 1) =
            ((p : ℤ) - 1) * ((p : ℤ) - 3) * (r : ℤ) - ((p : ℤ) * (p : ℤ) + (p : ℤ)) + 2 := by ring
        rw [hL₁_eq]; linarith
    have hdiff_nn : (0 : ℤ) ≤ ((U₁ : ℤ) - (L₁ : ℤ)) - ((L₁ : ℤ) - (L₂ : ℤ)) - (F : ℤ) := by
      have hmul : (0 : ℤ) ≤ 2 * ((p : ℤ) - 1) *
          (((U₁ : ℤ) - (L₁ : ℤ)) - ((L₁ : ℤ) - (L₂ : ℤ)) - (F : ℤ)) := by
        have hring : 2 * ((p : ℤ) - 1) *
            (((U₁ : ℤ) - (L₁ : ℤ)) - ((L₁ : ℤ) - (L₂ : ℤ)) - (F : ℤ)) =
            (((p : ℤ) - 2) * (2 * (U₁ : ℤ)) + 2 * (p : ℤ) * (L₂ : ℤ) -
              4 * ((p : ℤ) - 1) * (L₁ : ℤ)) +
            2 * (((U₁ : ℤ) - (L₂ : ℤ)) - ((p : ℤ) - 1) * (F : ℤ)) := by ring
        linarith
      exact nonneg_of_mul_nonneg_right hmul (by omega : (0 : ℤ) < 2 * ((p : ℤ) - 1))
    have hdiff_r : (0 : ℝ) ≤ ((U₁ - L₁ : ℕ) : ℝ) - ((L₁ - L₂ : ℕ) : ℝ) - (F : ℝ) := by
      have h1 : ((U₁ - L₁ : ℕ) : ℤ) = (U₁ : ℤ) - (L₁ : ℤ) := by omega
      have h2 : ((L₁ - L₂ : ℕ) : ℤ) = (L₁ : ℤ) - (L₂ : ℤ) := by omega
      exact_mod_cast (by omega : (0 : ℤ) ≤ ((U₁ - L₁ : ℕ) : ℤ) - ((L₁ - L₂ : ℕ) : ℤ) - (F : ℤ))
    linarith

/-! ### 3. Convex-hull strict-bend, chord-excision, and quadratic lower bound lemmas -/

private lemma lce_eq_at_strict_bend {v : ℕ → WithTop ℝ} (hv_adm : TauCeti.IsAdmissible v)
    (hfin : ∀ j : ℕ, TauCeti.lowerConvexEnvelope v j ≠ ⊤) {B : ℕ} (hB : 1 ≤ B)
    (hbend : TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v) (B - 1) <
      TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v) B) :
    TauCeti.lowerConvexEnvelope v B = v B := by
  set L := TauCeti.lowerConvexEnvelope v
  have hle_v : L B ≤ v B := TauCeti.lowerConvexEnvelope_le hv_adm B
  refine le_antisymm hle_v ?_
  by_contra hlt
  push Not at hlt
  have hL_conv := TauCeti.isConvexSeq_iff_two_mul_le.mp (TauCeti.isConvexSeq_lowerConvexEnvelope v)
  have hgap_pos : 0 < TauCeti.unitSlope L B - TauCeti.unitSlope L (B - 1) := sub_pos.mpr hbend
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ TauCeti.unitSlope L B - TauCeti.unitSlope L (B - 1) ∧
      WithTop.some ((L B).untop₀ + ε) ≤ v B := by
    cases hvB : v B with
    | top =>
      refine ⟨(TauCeti.unitSlope L B - TauCeti.unitSlope L (B - 1)) / 2, by linarith, by linarith,
        le_top⟩
    | coe r =>
      have hLr : (L B).untop₀ < r := by
        rw [hvB, ← WithTop.coe_untop₀_of_ne_top (hfin B), WithTop.coe_lt_coe] at hlt; exact hlt
      set δ : ℝ := (TauCeti.unitSlope L B - TauCeti.unitSlope L (B - 1)) / 2
      have hδ : δ = (TauCeti.unitSlope L B - TauCeti.unitSlope L (B - 1)) / 2 := rfl
      have hml := min_le_left δ (r - (L B).untop₀)
      have hmr := min_le_right δ (r - (L B).untop₀)
      refine ⟨min δ (r - (L B).untop₀), lt_min (by linarith) (by linarith), by linarith, ?_⟩
      rw [WithTop.coe_le_coe]; linarith
  obtain ⟨ε, hε_pos, h2ε, hε_le⟩ := hex_eps
  set val : ℝ := (L B).untop₀ + ε
  let g : ℕ → WithTop ℝ := fun n ↦ if n = B then WithTop.some val else L n
  have hg_ne : ∀ n, g n ≠ ⊤ := fun n ↦ by
    dsimp only [g]; split_ifs <;> [exact WithTop.coe_ne_top; exact hfin n]
  have hg_un : ∀ n, (g n).untop₀ = if n = B then val else (L n).untop₀ := fun n ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hg_conv : TauCeti.IsConvexSeq g := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨by rw [show {n : ℕ | g n ≠ ⊤} = Set.univ from Set.eq_univ_of_forall hg_ne]
               exact Set.ordConnected_univ, fun n _ _ ↦ ?_⟩
    rw [hg_un n, hg_un (n + 1), hg_un (n + 2)]
    by_cases h1 : n + 1 = B
    · have h0 : n ≠ B := by omega
      have h2 : n + 2 ≠ B := by omega
      simp only [h1, h0, h2, ↓reduceIte]
      have hn_eq : n = B - 1 := by omega
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, show B - 1 + 1 = B by omega] at h2ε
      rw [hn_eq, show B - 1 + 2 = B + 1 by omega]
      dsimp only [val]; linarith
    · have hbase : 2 * (L (n + 1)).untop₀ ≤ (L n).untop₀ + (L (n + 2)).untop₀ :=
        hL_conv.2 n (hfin n) (hfin (n + 2))
      simp only [h1, ↓reduceIte]
      have hge0 : (L n).untop₀ ≤ if n = B then val else (L n).untop₀ := by
        split_ifs with h0
        · rw [h0]; dsimp only [val]; linarith
        · exact le_rfl
      have hge2 : (L (n + 2)).untop₀ ≤ if n + 2 = B then val else (L (n + 2)).untop₀ := by
        split_ifs with h2
        · rw [h2]; dsimp only [val]; linarith
        · exact le_rfl
      linarith
  have hg_le_v : g ≤ v := fun n ↦ by
    dsimp only [g]; split_ifs with hn
    · subst hn; exact hε_le
    · exact TauCeti.lowerConvexEnvelope_le hv_adm n
  have hle : WithTop.some val ≤ L B := by
    have := TauCeti.le_lowerConvexEnvelope hg_conv hg_le_v B
    dsimp only [g] at this; simpa using this
  rw [← WithTop.coe_untop₀_of_ne_top (hfin B), WithTop.coe_le_coe] at hle
  dsimp only [val] at hle; linarith

private lemma lce_eq_of_chord_above {v : ℕ → WithTop ℝ} (hv_adm : TauCeti.IsAdmissible v)
    {a b : ℕ} (hab : a ≤ b) {ya yb c : ℝ}
    (hva : v a = WithTop.some ya) (hvb : v b = WithTop.some yb)
    (hchord : yb = ya + ((b : ℝ) - (a : ℝ)) * c)
    (habove : ∀ n, a < n → n < b → WithTop.some (ya + ((n : ℝ) - (a : ℝ)) * c) ≤ v n) :
    TauCeti.lowerConvexEnvelope v =
      TauCeti.lowerConvexEnvelope (fun n ↦ if a < n ∧ n < b then ⊤ else v n) := by
  let v' : ℕ → WithTop ℝ := fun n ↦ if a < n ∧ n < b then ⊤ else v n
  have hv_le_v' : v ≤ v' := fun n ↦ by dsimp [v']; split_ifs <;> [exact le_top; exact le_rfl]
  have hv'_adm : TauCeti.IsAdmissible v' := by
    rw [TauCeti.isAdmissible_iff] at hv_adm ⊢
    obtain ⟨α, β, h⟩ := hv_adm
    exact ⟨α, β, fun n ↦ (h n).trans (hv_le_v' n)⟩
  have hle1 : TauCeti.lowerConvexEnvelope v ≤ TauCeti.lowerConvexEnvelope v' :=
    TauCeti.lowerConvexEnvelope_mono hv_adm hv_le_v'
  set L' := TauCeti.lowerConvexEnvelope v'
  have hL'_conv := TauCeti.isConvexSeq_lowerConvexEnvelope v'
  have hL'_le_v' : L' ≤ v' := TauCeti.lowerConvexEnvelope_le hv'_adm
  have hL'_a : L' a ≤ WithTop.some ya := by
    have := hL'_le_v' a; dsimp [v'] at this; simp only [lt_irrefl, false_and, ↓reduceIte] at this
    rwa [hva] at this
  have hL'_b : L' b ≤ WithTop.some yb := by
    have := hL'_le_v' b; dsimp [v'] at this; simp only [lt_irrefl, and_false, ↓reduceIte] at this
    rwa [hvb] at this
  have hL'_ne_a : L' a ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hL'_a
  have hL'_ne_b : L' b ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hL'_b
  have hL'_le_v : L' ≤ v := fun n ↦ by
    by_cases hmid : a < n ∧ n < b
    · have hne_n : L' n ≠ ⊤ := hL'_conv.ne_top_of_le_of_le hL'_ne_a hL'_ne_b hmid.1.le hmid.2.le
      -- By convexity on [a, b], L' n ≤ linear interpolation of L' a and L' b ≤ chord.
      have hconv_in : ∀ t ≤ b - a,
          ((b - a : ℕ) : ℝ) * (L' (a + t)).untop₀ ≤
            ((b - a - t : ℕ) : ℝ) * (L' a).untop₀ + (t : ℝ) * (L' b).untop₀ := by
        have hmono_slope : ∀ j k, a ≤ j → j ≤ k → k < b →
            TauCeti.unitSlope L' j ≤ TauCeti.unitSlope L' k := by
          intro j k hj hjk hkb
          induction k, hjk using Nat.le_induction with
          | base => rfl
          | succ k hjk' ih =>
            have h2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp hL'_conv).2 k
              (hL'_conv.ne_top_of_le_of_le hL'_ne_a hL'_ne_b (by omega) (by omega))
              (hL'_conv.ne_top_of_le_of_le hL'_ne_a hL'_ne_b (by omega) (by omega))
            have hstep : TauCeti.unitSlope L' k ≤ TauCeti.unitSlope L' (k + 1) := by
              rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]; linarith
            exact (ih (by omega)).trans hstep
        have havg_le : ∀ t, 1 ≤ t → t < b - a →
            ((L' (a + t)).untop₀ - (L' a).untop₀) / (t : ℝ) ≤
              ((L' b).untop₀ - (L' (a + t)).untop₀) / ((b - a - t : ℕ) : ℝ) := by
          intro t ht1 ht2
          have hleft : (L' (a + t)).untop₀ - (L' a).untop₀ ≤
              (t : ℝ) * TauCeti.unitSlope L' (a + t - 1) := by
            have hind : ∀ r ≤ t, (L' (a + r)).untop₀ - (L' a).untop₀ ≤
                (r : ℝ) * TauCeti.unitSlope L' (a + t - 1) := by
              intro r; induction r with
              | zero => intro _; simp
              | succ r ih =>
                intro hr
                have hst := hmono_slope (a + r) (a + t - 1) (by omega) (by omega) (by omega)
                rw [TauCeti.unitSlope_def] at hst
                have := ih (by omega)
                rw [show a + (r + 1) = a + r + 1 by omega]; push_cast; linarith
            exact hind t le_rfl
          have hright : ((b - a - t : ℕ) : ℝ) * TauCeti.unitSlope L' (a + t) ≤
              (L' b).untop₀ - (L' (a + t)).untop₀ := by
            have hind : ∀ r ≤ b - a - t, (r : ℝ) * TauCeti.unitSlope L' (a + t) ≤
                (L' (a + t + r)).untop₀ - (L' (a + t)).untop₀ := by
              intro r; induction r with
              | zero => intro _; simp
              | succ r ih =>
                intro hr
                have hst := hmono_slope (a + t) (a + t + r) (by omega) (by omega) (by omega)
                rw [TauCeti.unitSlope_def L' (a + t + r)] at hst
                have := ih (by omega)
                rw [show a + t + (r + 1) = a + t + r + 1 by omega]; push_cast; linarith
            simpa [show a + t + (b - a - t) = b by omega] using hind (b - a - t) le_rfl
          have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
          have hrem_pos : (0 : ℝ) < ((b - a - t : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < b - a - t)
          have hmid_le : TauCeti.unitSlope L' (a + t - 1) ≤ TauCeti.unitSlope L' (a + t) :=
            hmono_slope (a + t - 1) (a + t) (by omega) (by omega) (by omega)
          rw [div_le_div_iff₀ ht_pos hrem_pos]
          have hm1 := mul_le_mul_of_nonneg_right hleft hrem_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hright ht_pos.le
          have hm3 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmid_le hrem_pos.le) ht_pos.le
          linarith
        intro t ht
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
        · simp
        · rcases eq_or_lt_of_le ht with rfl | ht_lt
          · rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
              show a + (b - a) = b by omega]
          · have havg := havg_le t ht_pos ht_lt
            have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
            have hrem_r : (0 : ℝ) < ((b - a - t : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < b - a - t)
            rw [div_le_div_iff₀ ht_r hrem_r] at havg
            have hsum_cast : ((b - a - t : ℕ) : ℝ) + (t : ℝ) = ((b - a : ℕ) : ℝ) := by
              exact_mod_cast (by omega : b - a - t + t = b - a)
            rw [← hsum_cast]; linarith
      have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - a)
      have hin := hconv_in (n - a) (by omega)
      rw [show a + (n - a) = n by omega] at hin
      have hya : (L' a).untop₀ ≤ ya := by
        rw [← WithTop.coe_untop₀_of_ne_top hL'_ne_a, WithTop.coe_le_coe] at hL'_a; exact hL'_a
      have hyb : (L' b).untop₀ ≤ yb := by
        rw [← WithTop.coe_untop₀_of_ne_top hL'_ne_b, WithTop.coe_le_coe] at hL'_b; exact hL'_b
      have hna_r : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := by rw [Nat.cast_sub hmid.1.le]
      have hba_r : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by rw [Nat.cast_sub hab]
      have hrem_r : ((b - a - (n - a) : ℕ) : ℝ) = (b : ℝ) - (n : ℝ) := by
        have hz : ((b - a - (n - a) : ℕ) : ℤ) = (b : ℤ) - (n : ℤ) := by omega
        exact_mod_cast hz
      have hle_chord : (L' n).untop₀ ≤ ya + ((n : ℝ) - (a : ℝ)) * c := by
        have h1 : ((b - a - (n - a) : ℕ) : ℝ) * (L' a).untop₀ ≤
            ((b - a - (n - a) : ℕ) : ℝ) * ya :=
          mul_le_mul_of_nonneg_left hya (Nat.cast_nonneg _)
        have h2 : ((n - a : ℕ) : ℝ) * (L' b).untop₀ ≤ ((n - a : ℕ) : ℝ) * yb :=
          mul_le_mul_of_nonneg_left hyb (Nat.cast_nonneg _)
        have hlin : ((b : ℝ) - (a : ℝ)) * (ya + ((n : ℝ) - (a : ℝ)) * c) =
            ((b : ℝ) - (n : ℝ)) * ya + ((n : ℝ) - (a : ℝ)) * yb := by rw [hchord]; ring
        rw [hna_r, hba_r, hrem_r] at hin
        rw [hrem_r] at h1; rw [hna_r] at h2; rw [hba_r] at hba_pos
        exact le_of_mul_le_mul_left (by linarith) hba_pos
      refine le_trans ?_ (habove n hmid.1 hmid.2)
      rw [← WithTop.coe_untop₀_of_ne_top hne_n, WithTop.coe_le_coe]; exact hle_chord
    · have := hL'_le_v' n; dsimp [v'] at this; rwa [ite_eq_right hmid] at this
  exact le_antisymm hle1 (TauCeti.le_lowerConvexEnvelope hL'_conv hL'_le_v)

private lemma ghostVal_quad_bounds {p a s : ℕ} [hp_pr : Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℤ) :
    let v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
      (((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p])
    let NP : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v
    (v 0 = WithTop.some 0) ∧
    (NP 0 = WithTop.some 0) ∧
    (TauCeti.IsAdmissible v) ∧
    (∀ j : ℕ, NP j ≠ ⊤) ∧
    (∀ j : ℕ, WithTop.some ((j : ℝ) * ((j : ℝ) - 1) / 2) ≤ v j) ∧
    (∀ j : ℕ, (j : ℝ) * ((j : ℝ) - 1) / 2 ≤ (NP j).untop₀) ∧
    (Monotone (ghostClassicalSlope p a s k)) := by
  intro v NP
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.out.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.out.one_lt)
  have hwk_le : ‖((weightPoint p k : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := norm_weightPoint_le hp2 k
  have hv0 : v 0 = WithTop.some 0 := by
    dsimp only [v]; rw [ghostCoeffPoly_zero, Polynomial.eval_one, PadicInt.coe_one,
      AddValuation.map_one]; rfl
  have hv_ge_deg : ∀ n : ℕ, WithTop.some ((ghostCoeffPoly p a s n).natDegree : ℝ) ≤ v n := by
    intro n
    dsimp only [v]
    by_cases h0 : (((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p]) = 0
    · rw [h0, AddValuation.map_zero]; exact le_top
    · rw [padicNormAddVal_apply_of_ne_zero h0, WithTop.coe_le_coe, le_div_iff₀ hlogp]
      have hnorm_le : ‖(((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p])‖ ≤
          ((p : ℝ)⁻¹) ^ (ghostCoeffPoly p a s n).natDegree := by
        rw [natDegree_ghostCoeffPoly, ghostCoeffPoly_eq, Polynomial.eval_prod]
        change ‖PadicInt.Coe.ringHom _‖ ≤ _
        rw [map_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k' _ ↦ ?_
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          map_pow, map_sub, norm_pow]
        gcongr
        have h1 : ‖((weightPoint p k : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])‖ ≤
            max ‖((weightPoint p k : ℤ_[p]) : ℚ_[p])‖
              ‖((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])‖ := by
          simpa [sub_eq_add_neg, norm_neg] using
            Padic.nonarchimedean ((weightPoint p k : ℤ_[p]) : ℚ_[p])
              (-((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))
        exact h1.trans (max_le hwk_le (norm_weightPoint_le hp2 _))
      have hlog := Real.log_le_log (norm_pos_iff.mpr h0) hnorm_le
      rw [Real.log_pow, Real.log_inv] at hlog; linarith
  have hstrict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hinc_ge : ∀ m : ℕ, (m : ℤ) ≤ ((ghostCoeffPoly p a s (m + 1)).natDegree : ℤ) -
      (ghostCoeffPoly p a s m).natDegree := by
    intro m; induction m with
    | zero => simp
    | succ r ih =>
      have hlt : ((ghostCoeffPoly p a s (r + 1)).natDegree : ℤ) -
          (ghostCoeffPoly p a s r).natDegree <
          ((ghostCoeffPoly p a s (r + 2)).natDegree : ℤ) -
          (ghostCoeffPoly p a s (r + 1)).natDegree := hstrict (Nat.lt_succ_self r)
      rw [show r + 1 + 1 = r + 2 by omega]; omega
  have hdeg_quad : ∀ j : ℕ, (j : ℝ) * ((j : ℝ) - 1) / 2 ≤
      ((ghostCoeffPoly p a s j).natDegree : ℝ) := by
    intro j
    have hz : (j : ℤ) * ((j : ℤ) - 1) ≤ 2 * ((ghostCoeffPoly p a s j).natDegree : ℤ) := by
      induction j with
      | zero => simp
      | succ m ih => have := hinc_ge m; push_cast; linarith
    have hr : (j : ℝ) * ((j : ℝ) - 1) ≤ 2 * ((ghostCoeffPoly p a s j).natDegree : ℝ) := by
      exact_mod_cast hz
    linarith
  have hv_quad : ∀ j : ℕ, WithTop.some ((j : ℝ) * ((j : ℝ) - 1) / 2) ≤ v j := fun j ↦
    (WithTop.coe_le_coe.mpr (hdeg_quad j)).trans (hv_ge_deg j)
  have hv_adm : TauCeti.IsAdmissible v := TauCeti.isAdmissible_iff.mpr
    ⟨0, 0, fun n ↦ (WithTop.coe_le_coe.mpr (by simp)).trans (hv_ge_deg n)⟩
  have hNP0 : NP 0 = WithTop.some 0 := by
    dsimp only [NP]
    rw [TauCeti.lowerConvexEnvelope_eq_of_forall_lt hv_adm (fun i hi ↦ by omega)]; exact hv0
  have hfin : ∀ j : ℕ, NP j ≠ ⊤ := fun j ↦ by
    dsimp only [NP]
    rw [TauCeti.lowerConvexEnvelope_ne_top_iff hv_adm]
    refine ⟨0, Nat.zero_le j, max j (2 * Int.natAbs k + 6), le_max_left _ _,
      by rw [hv0]; exact WithTop.coe_ne_top, ?_⟩
    set N : ℕ := max j (2 * Int.natAbs k + 6)
    have hN_ge : 2 * Int.natAbs k + 6 ≤ N := le_max_right _ _
    have hne0 : (((ghostCoeffPoly p a s N).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      rw [ghostCoeffPoly_eq, Polynomial.eval_prod]
      change PadicInt.Coe.ringHom _ ≠ 0
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro k' _
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        map_pow, map_sub]
      by_cases hexp : ghostExp p a s N k' = 0
      · rw [hexp, pow_zero]; exact one_ne_zero
      · refine pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ ?_)
        have hk_eq : k = (ghostWeight p a s k' : ℤ) :=
          weightPoint_injective hp2 (PadicInt.coe_inj.mp heq)
        have hlt_N : (N : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k' := by
          rw [ghostExp_eq] at hexp
          have hN0 : N ≠ 0 := by omega
          simp only [hN0, ↓reduceIte] at hexp
          split_ifs at hexp with hcond
          · exact hcond.2
          · exact absurd rfl hexp
        have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le (by omega) ha1 ha2 hs k'
        have ⟨hd0, _⟩ := deltaShift_bounds_five (a := a) (by omega) hs
        have hk'_gt : (Int.natAbs k : ℤ) + 2 < (k' : ℤ) := by omega
        have hgw : (ghostWeight p a s k' : ℤ) =
            (ghostBaseWeight p a s : ℤ) + ((p : ℤ) - 1) * (k' : ℤ) := by
          rw [ghostWeight_eq]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hkw_gt : (Int.natAbs k : ℤ) < (ghostWeight p a s k' : ℤ) := by
          have : 6 * (k' : ℤ) ≤ ((p : ℤ) - 1) * (k' : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        omega
    dsimp only [v]; rw [padicNormAddVal_apply_of_ne_zero hne0]; exact WithTop.coe_ne_top
  have hdeg_conv : TauCeti.IsConvexSeq
      (fun n : ℕ ↦ WithTop.some ((ghostCoeffPoly p a s n).natDegree : ℝ)) := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨by rw [show {n : ℕ | WithTop.some ((ghostCoeffPoly p a s n).natDegree : ℝ) ≠ ⊤} =
        Set.univ from Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]
               exact Set.ordConnected_univ, fun n _ _ ↦ ?_⟩
    have hlt : ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) -
        (ghostCoeffPoly p a s n).natDegree <
        ((ghostCoeffPoly p a s (n + 2)).natDegree : ℤ) -
        (ghostCoeffPoly p a s (n + 1)).natDegree := hstrict (Nat.lt_succ_self n)
    have hz : 2 * ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) ≤
        ((ghostCoeffPoly p a s n).natDegree : ℤ) +
          ((ghostCoeffPoly p a s (n + 2)).natDegree : ℤ) := by omega
    change (2 : ℝ) * ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) ≤
      ((ghostCoeffPoly p a s n).natDegree : ℝ) + ((ghostCoeffPoly p a s (n + 2)).natDegree : ℝ)
    exact_mod_cast hz
  have hNP_quad : ∀ j : ℕ, (j : ℝ) * ((j : ℝ) - 1) / 2 ≤ (NP j).untop₀ := fun j ↦ by
    have hle : WithTop.some ((ghostCoeffPoly p a s j).natDegree : ℝ) ≤ NP j :=
      TauCeti.le_lowerConvexEnvelope hdeg_conv hv_ge_deg j
    rw [← WithTop.coe_untop₀_of_ne_top (hfin j), WithTop.coe_le_coe] at hle
    exact (hdeg_quad j).trans hle
  have hmono : Monotone (ghostClassicalSlope p a s k) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ r hir ih =>
      refine ih.trans ?_
      rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
        TauCeti.unitSlope_def, TauCeti.unitSlope_def]
      have h2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp
        (TauCeti.isConvexSeq_lowerConvexEnvelope v)).2 r (hfin r) (hfin (r + 2))
      linarith
  exact ⟨hv0, hNP0, hv_adm, hfin, hv_quad, hNP_quad, hmono⟩

/-! ### 4. Main proof of Ren's localized Gouvêa–Mazur theorem -/

private lemma lce_agree_of_newform_decomp
    {v₁ v₂ : ℕ → WithTop ℝ} {H : ℕ → ℝ} {e₁ e₂ : WithTop ℝ}
    {m B d_ur d M_bound : ℕ} {yB c c_new : ℝ}
    (hv₁0 : v₁ 0 = WithTop.some 0) (hv₂0 : v₂ 0 = WithTop.some 0)
    (hv₁_adm : TauCeti.IsAdmissible v₁) (hv₂_adm : TauCeti.IsAdmissible v₂)
    (hfin₁ : ∀ j, TauCeti.lowerConvexEnvelope v₁ j ≠ ⊤)
    (hB_pos : 1 ≤ B) (hB_le : B ≤ 2 * m - 7) (hM_ge : 2 * m ≤ M_bound)
    (hd_le_M : d ≤ M_bound) (hdu_le : d_ur ≤ d - d_ur) (hc_le : c ≤ (m : ℝ) - 4)
    (hB_strict : TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v₁) (B - 1) <
      TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v₁) B)
    (hB_lt_le : ∀ r < B, TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v₁) r ≤ c)
    (hNP₁_B : TauCeti.lowerConvexEnvelope v₁ B = v₁ B) (hv₁_B : v₁ B = WithTop.some yB)
    (hLc_le_v₁ : ∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ v₁ n)
    (hLc_le_v₂_tail : ∀ n : ℕ, 2 * m - 7 ≤ n → WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ v₂ n)
    (he₁_ge : WithTop.some ((m : ℝ) + 1) ≤ e₁) (he₂_ge : WithTop.some ((m : ℝ) + 1) ≤ e₂)
    (hv_decomp : ∀ n ≤ M_bound,
      let exp : ℕ := if d_ur < n ∧ n < d - d_ur then min (n - d_ur) (d - d_ur - n) else 0
      v₁ n = WithTop.some (H n) + exp • e₁ ∧ v₂ n = WithTop.some (H n) + exp • e₂)
    (hH_sym : ∀ n : ℕ, d_ur ≤ n → 2 * n ≤ d →
      H (d - n) - H n = (((d - n : ℕ) : ℝ) - (n : ℝ)) * c_new)
    (hH_step : ∀ n : ℕ, d_ur ≤ n → 2 * (n + 1) ≤ d → (-2 : ℝ) ≤ H (n + 1) - H n)
    (hH_ge_line : 0 < d → ∀ n : ℕ, d - d_ur ≤ n → H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c_new ≤ H n) :
    ∀ n ≤ B, TauCeti.lowerConvexEnvelope v₁ n = TauCeti.lowerConvexEnvelope v₂ n := by
  set NP₁ := TauCeti.lowerConvexEnvelope v₁
  set NP₂ := TauCeti.lowerConvexEnvelope v₂
  let exp : ℕ → ℕ := fun n ↦ if d_ur < n ∧ n < d - d_ur then min (n - d_ur) (d - d_ur - n) else 0
  have hfinish : ∀ {w₁ w₂ : ℕ → WithTop ℝ},
      TauCeti.lowerConvexEnvelope w₁ = NP₁ → TauCeti.lowerConvexEnvelope w₂ = NP₂ →
      w₁ 0 ≠ ⊤ → w₂ 0 ≠ ⊤ → w₁ B = WithTop.some yB → (∀ n ≤ B, w₁ n = w₂ n) →
      (∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ w₁ n) →
      (∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ w₂ n) →
      ∀ n ≤ B, NP₁ n = NP₂ n := by
    intro w₁ w₂ h1 h2 hw10 hw20 hw1B heq hs1 hs2 n hn
    have htr1 := lce_truncate_of_supporting_line hw10 hw1B hs1 n hn
    have htr2 := lce_truncate_of_supporting_line hw20 ((heq B le_rfl).symm.trans hw1B) hs2 n hn
    have htr_eq : (fun j ↦ if j ≤ B then w₁ j else ⊤) = (fun j ↦ if j ≤ B then w₂ j else ⊤) := by
      ext j; split_ifs with hj <;> [exact heq j hj; rfl]
    rw [← h1, ← h2, htr1, htr2, htr_eq]
  have hv_eq_out : ∀ n ≤ M_bound, n ≤ d_ur ∨ d - d_ur ≤ n →
      v₁ n = WithTop.some (H n) ∧ v₂ n = WithTop.some (H n) := fun n hn hout ↦ by
    obtain ⟨h1, h2⟩ := hv_decomp n hn
    rw [ite_eq_right (by omega : ¬(d_ur < n ∧ n < d - d_ur)), zero_nsmul, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  by_cases hchord : ∀ n : ℕ, d_ur < n → n < d - d_ur →
      H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c_new ≤ H n + (exp n : ℝ) * ((m : ℝ) + 1)
  · -- Subcase 2a: v₁, v₂ both lie on or above the newform chord on (d_ur, d - d_ur).
    let w₁ : ℕ → WithTop ℝ := fun n ↦ if d_ur < n ∧ n < d - d_ur then ⊤ else v₁ n
    let w₂ : ℕ → WithTop ℝ := fun n ↦ if d_ur < n ∧ n < d - d_ur then ⊤ else v₂ n
    have hH_end : H (d - d_ur) = H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c_new := by
      have := hH_sym d_ur le_rfl (by omega); linarith
    have hv_dur := hv_eq_out d_ur (by omega) (Or.inl le_rfl)
    have hv_end := hv_eq_out (d - d_ur) (by omega) (Or.inr le_rfl)
    have habove_w : ∀ (e : WithTop ℝ), WithTop.some ((m : ℝ) + 1) ≤ e →
        ∀ n : ℕ, d_ur < n → n < d - d_ur →
        WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c_new) ≤
          WithTop.some (H n) + exp n • e := fun e he n hn1 hn2 ↦ by
      have hns : WithTop.some ((exp n : ℝ) * ((m : ℝ) + 1)) ≤ exp n • e := by
        rw [← nsmul_eq_mul, WithTop.coe_nsmul]; exact nsmul_le_nsmul_right he _
      have h1 : WithTop.some (H n + (exp n : ℝ) * ((m : ℝ) + 1)) ≤
          WithTop.some (H n) + exp n • e := by rw [WithTop.coe_add]; exact add_le_add le_rfl hns
      exact (WithTop.coe_le_coe.mpr (hchord n hn1 hn2)).trans h1
    have hlce1 : TauCeti.lowerConvexEnvelope w₁ = NP₁ :=
      (lce_eq_of_chord_above hv₁_adm hdu_le hv_dur.1 hv_end.1 hH_end fun n hn1 hn2 ↦ by
        rw [(hv_decomp n (by omega)).1]; exact habove_w e₁ he₁_ge n hn1 hn2).symm
    have hlce2 : TauCeti.lowerConvexEnvelope w₂ = NP₂ :=
      (lce_eq_of_chord_above hv₂_adm hdu_le hv_dur.2 hv_end.2 hH_end fun n hn1 hn2 ↦ by
        rw [(hv_decomp n (by omega)).2]; exact habove_w e₂ he₂_ge n hn1 hn2).symm
    have hw_eq : ∀ n ≤ M_bound, w₁ n = w₂ n := fun n hn ↦ by
      dsimp only [w₁, w₂]; split_ifs with hmid
      · rfl
      · have ⟨h1, h2⟩ := hv_eq_out n hn (by omega); rw [h1, h2]
    have hw10 : w₁ 0 ≠ ⊤ := by
      dsimp only [w₁]; rw [ite_eq_right (by omega), hv₁0]; exact WithTop.coe_ne_top
    have hw20 : w₂ 0 ≠ ⊤ := by
      dsimp only [w₂]; rw [ite_eq_right (by omega), hv₂0]; exact WithTop.coe_ne_top
    have hw1B : w₁ B = WithTop.some yB := by
      have hw1_adm : TauCeti.IsAdmissible w₁ := by
        rw [TauCeti.isAdmissible_iff] at hv₁_adm ⊢
        obtain ⟨α, β, h⟩ := hv₁_adm
        exact ⟨α, β, fun n ↦ (h n).trans
          (by dsimp only [w₁]; split_ifs <;> [exact le_top; exact le_rfl])⟩
      have hB_eq := lce_eq_at_strict_bend hw1_adm (by rw [hlce1]; exact hfin₁) hB_pos
        (by rw [hlce1]; exact hB_strict)
      rw [hlce1, hNP₁_B, hv₁_B] at hB_eq; exact hB_eq.symm
    have hs1 : ∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ w₁ n := fun n ↦
      (hLc_le_v₁ n).trans (by dsimp only [w₁]; split_ifs <;> [exact le_top; exact le_rfl])
    have hs2 : ∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ w₂ n := fun n ↦ by
      rcases le_or_gt n M_bound with h | h
      · rw [← hw_eq n h]; exact hs1 n
      · exact (hLc_le_v₂_tail n (by omega)).trans
          (by dsimp only [w₂]; split_ifs <;> [exact le_top; exact le_rfl])
    exact hfinish hlce1 hlce2 hw10 hw20 hw1B (fun n hn ↦ hw_eq n (by omega)) hs1 hs2
  · -- Subcase 2b: some n₀ ∈ (d_ur, d - d_ur) dips below L_new ⇒ c_new > m - 1 > m - 4.
    push Not at hchord
    obtain ⟨n₀, hn₀1, hn₀2, hdip⟩ := hchord
    have hH_tele : ∀ n : ℕ, d_ur ≤ n → 2 * n ≤ d → H d_ur - 2 * ((n : ℝ) - (d_ur : ℝ)) ≤ H n := by
      intro n hn1 hn2
      have hind : ∀ t, 2 * (d_ur + t) ≤ d → H d_ur - 2 * (t : ℝ) ≤ H (d_ur + t) := by
        intro t; induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hst := hH_step (d_ur + t) (by omega) (by omega)
          have := ih (by omega); rw [show d_ur + (t + 1) = d_ur + t + 1 by omega]; push_cast
          linarith
      have hres := hind (n - d_ur) (by omega)
      rw [show d_ur + (n - d_ur) = n by omega, Nat.cast_sub hn1] at hres; exact hres
    have hex_half : ∃ n₁, d_ur < n₁ ∧ 2 * n₁ ≤ d ∧
        H n₁ + ((n₁ : ℝ) - (d_ur : ℝ)) * ((m : ℝ) + 1) <
          H d_ur + ((n₁ : ℝ) - (d_ur : ℝ)) * c_new := by
      rcases le_or_gt (2 * n₀) d with hle | hgt
      · refine ⟨n₀, hn₀1, hle, ?_⟩
        have hexp : (exp n₀ : ℝ) = (n₀ : ℝ) - (d_ur : ℝ) := by
          dsimp only [exp]; rw [ite_eq_left ⟨hn₀1, hn₀2⟩, min_eq_left (by omega)]
          exact Nat.cast_sub hn₀1.le
        rwa [hexp] at hdip
      · set n₁ : ℕ := d - n₀
        refine ⟨n₁, by omega, by omega, ?_⟩
        have hsym := hH_sym n₁ (by omega) (by omega)
        rw [show d - n₁ = n₀ by omega] at hsym
        have hexp : (exp n₀ : ℝ) = (n₁ : ℝ) - (d_ur : ℝ) := by
          dsimp only [exp]; rw [ite_eq_left ⟨hn₀1, hn₀2⟩, min_eq_right (by omega),
            show d - d_ur - n₀ = n₁ - d_ur by omega]
          exact Nat.cast_sub (by omega)
        rw [hexp] at hdip; linarith
    obtain ⟨n₁, hn₁1, hn₁2, hdip₁⟩ := hex_half
    have htele₁ := hH_tele n₁ hn₁1.le hn₁2
    have hpos₁ : (0 : ℝ) < (n₁ : ℝ) - (d_ur : ℝ) := by
      have : (d_ur : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁1
      linarith
    have hc_new_gt : (m : ℝ) - 1 < c_new :=
      lt_of_mul_lt_mul_left (by linarith : ((n₁ : ℝ) - (d_ur : ℝ)) * ((m : ℝ) - 1) <
        ((n₁ : ℝ) - (d_ur : ℝ)) * c_new) hpos₁.le
    have hgt_after : ∀ (v : ℕ → WithTop ℝ) (e : WithTop ℝ),
        WithTop.some ((m : ℝ) + 1) ≤ e →
        (∀ n ≤ M_bound, v n = WithTop.some (H n) + exp n • e) →
        ∀ n : ℕ, d_ur < n → n ≤ M_bound →
        WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * ((m : ℝ) - 4)) < v n := by
      intro v e he hv_eq n hn1 hnM
      have hpos_n : (0 : ℝ) < (n : ℝ) - (d_ur : ℝ) := by
        have : (d_ur : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        linarith
      rw [hv_eq n hnM]
      rcases le_or_gt (2 * n) d with h1 | h1
      · have hexp_n : exp n = n - d_ur := by
          dsimp only [exp]; rw [ite_eq_left (by omega), min_eq_left (by omega)]
        have hte := hH_tele n hn1.le h1
        have hstep1 : WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * ((m : ℝ) - 4)) <
            WithTop.some (H n + ((n - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) := by
          rw [WithTop.coe_lt_coe, Nat.cast_sub hn1.le]; linarith
        have hns : WithTop.some (((n - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤ (n - d_ur : ℕ) • e := by
          rw [← nsmul_eq_mul, WithTop.coe_nsmul]; exact nsmul_le_nsmul_right he _
        have hstep2 : WithTop.some (H n + ((n - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
            WithTop.some (H n) + (n - d_ur : ℕ) • e := by
          rw [WithTop.coe_add]; exact add_le_add le_rfl hns
        rw [hexp_n]; exact lt_of_lt_of_le hstep1 hstep2
      · rcases lt_or_ge n (d - d_ur) with h2 | h2
        · set n' : ℕ := d - n
          have hexp_n : exp n = n' - d_ur := by
            dsimp only [exp]; rw [ite_eq_left ⟨hn1, h2⟩, min_eq_right (by omega)]; omega
          have hsym := hH_sym n' (by omega) (by omega)
          rw [show d - n' = n by omega] at hsym
          have hte := hH_tele n' (by omega) (by omega)
          have hstep1 : WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * ((m : ℝ) - 4)) <
              WithTop.some (H n + ((n' - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) := by
            rw [WithTop.coe_lt_coe, Nat.cast_sub (by omega : d_ur ≤ n')]
            have hnn' : (0 : ℝ) < (n : ℝ) - (n' : ℝ) := by
              have : (n' : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n' < n)
              linarith
            have hn'd : (0 : ℝ) < (n' : ℝ) - (d_ur : ℝ) := by
              have : (d_ur : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : d_ur < n')
              linarith
            have hm1 := mul_lt_mul_of_pos_left (by linarith : (m : ℝ) - 4 < c_new) hnn'
            have hm2 := mul_lt_mul_of_pos_left (by linarith : (m : ℝ) - 4 < (m : ℝ) - 1) hn'd
            linarith
          have hns : WithTop.some (((n' - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
              (n' - d_ur : ℕ) • e := by
            rw [← nsmul_eq_mul, WithTop.coe_nsmul]; exact nsmul_le_nsmul_right he _
          have hstep2 : WithTop.some (H n + ((n' - d_ur : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
              WithTop.some (H n) + (n' - d_ur : ℕ) • e := by
            rw [WithTop.coe_add]; exact add_le_add le_rfl hns
          rw [hexp_n]; exact lt_of_lt_of_le hstep1 hstep2
        · have hexp0 : exp n = 0 := by dsimp only [exp]; rw [ite_eq_right (by omega)]
          rw [hexp0, zero_nsmul, add_zero, WithTop.coe_lt_coe]
          have hge := hH_ge_line (by omega) n h2
          have hmul := mul_lt_mul_of_pos_left (by linarith : (m : ℝ) - 4 < c_new) hpos_n
          linarith
    have hB_le_dur : B ≤ d_ur := by
      by_contra hgt; push Not at hgt
      have hlt_v1B := hgt_after v₁ e₁ he₁_ge (fun n hn ↦ (hv_decomp n hn).1) B hgt (by omega)
      rw [hv₁_B, WithTop.coe_lt_coe] at hlt_v1B
      have hdur_le : (NP₁ d_ur).untop₀ ≤ H d_ur := by
        have h1 : NP₁ d_ur ≤ v₁ d_ur := TauCeti.lowerConvexEnvelope_le hv₁_adm d_ur
        rw [(hv_eq_out d_ur (by omega) (Or.inl le_rfl)).1,
          ← WithTop.coe_untop₀_of_ne_top (hfin₁ d_ur), WithTop.coe_le_coe] at h1
        exact h1
      have hyB_eq : (NP₁ B).untop₀ = yB := by rw [hNP₁_B, hv₁_B]; simp
      have hslope_le : yB - (NP₁ d_ur).untop₀ ≤ ((B : ℝ) - (d_ur : ℝ)) * c := by
        have hind : ∀ t ≤ B - d_ur,
            (NP₁ (d_ur + t)).untop₀ - (NP₁ d_ur).untop₀ ≤ (t : ℝ) * c := by
          intro t; induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have hst := hB_lt_le (d_ur + t) (by omega)
            rw [TauCeti.unitSlope_def] at hst
            have := ih (by omega); rw [show d_ur + (t + 1) = d_ur + t + 1 by omega]
            push_cast; linarith
        have hres := hind (B - d_ur) le_rfl
        rw [show d_ur + (B - d_ur) = B by omega, hyB_eq, Nat.cast_sub hgt.le] at hres; exact hres
      have hpos_Bd : (0 : ℝ) < (B : ℝ) - (d_ur : ℝ) := by
        have : (d_ur : ℝ) < (B : ℝ) := by exact_mod_cast hgt
        linarith
      have hmul := mul_le_mul_of_nonneg_left hc_le hpos_Bd.le
      linarith
    have hv_eq_dur : ∀ n ≤ d_ur, v₁ n = v₂ n := fun n hn ↦ by
      have ⟨h1, h2⟩ := hv_eq_out n (by omega) (Or.inl hn); rw [h1, h2]
    have hLc_dur_le : yB + ((d_ur : ℝ) - (B : ℝ)) * c ≤ H d_ur := by
      have h1 := hLc_le_v₁ d_ur
      rw [(hv_eq_out d_ur (by omega) (Or.inl le_rfl)).1, WithTop.coe_le_coe] at h1; exact h1
    exact hfinish rfl rfl (by rw [hv₁0]; exact WithTop.coe_ne_top)
      (by rw [hv₂0]; exact WithTop.coe_ne_top) hv₁_B
      (fun n hn ↦ hv_eq_dur n (le_trans hn hB_le_dur)) hLc_le_v₁ fun n ↦ by
        rcases le_or_gt n d_ur with h | h
        · rw [← hv_eq_dur n h]; exact hLc_le_v₁ n
        · rcases le_or_gt n M_bound with hM | hM
          · refine le_trans (WithTop.coe_le_coe.mpr ?_)
              (hgt_after v₂ e₂ he₂_ge (fun t ht ↦ (hv_decomp t ht).2) n h hM).le
            have hpos_n : (0 : ℝ) < (n : ℝ) - (d_ur : ℝ) := by
              have : (d_ur : ℝ) < (n : ℝ) := by exact_mod_cast h
              linarith
            have hmul := mul_le_mul_of_nonneg_left hc_le hpos_n.le
            linarith
          · exact hLc_le_v₂_tail n (by omega)

private lemma ghostVal_eq_sum (p : ℕ) [Fact p.Prime] (a s : ℕ) (k : ℤ) (n : ℕ) :
    padicNormAddVal p ℚ_[p]
      (((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p]) =
    ∑ k' ∈ Finset.range (ghostSupportBound p n),
      (ghostExp p a s n k' : ℕ) • padicNormAddVal p ℚ_[p]
        (((weightPoint p k : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) := by
  have hev : (((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p]) =
      ∏ k' ∈ Finset.range (ghostSupportBound p n),
        (((weightPoint p k : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' := by
    rw [ghostCoeffPoly_eq, Polynomial.eval_prod]
    change PadicInt.Coe.ringHom _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      map_pow, map_sub]; rfl
  rw [hev, AddValuation.map_prod]
  exact Finset.sum_congr rfl fun k' _ ↦ AddValuation.map_pow _ _ _

private lemma ghostVal_decomp_of_congruent (p : ℕ) [hp_pr : Fact p.Prime]
    {a s m k₀ : ℕ} {k_w : ℤ} (hp5 : 5 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hk₀_lt : k₀ < p ^ m) (n : ℕ)
    (hactive : ∀ k', ghostExp p a s n k' ≠ 0 → k' < p ^ m)
    (hkw_dvd : p ^ m ∣ Int.natAbs (k_w - (ghostWeight p a s k₀ : ℤ))) :
    padicNormAddVal p ℚ_[p]
      (((ghostCoeffPoly p a s n).eval (weightPoint p k_w) : ℤ_[p]) : ℚ_[p]) =
    WithTop.some (ghostHatVal p a s {k₀} (ghostWeight p a s k₀ : ℤ) n) +
      (ghostExp p a s n k₀ : ℕ) • padicNormAddVal p ℚ_[p]
        (((weightPoint p k_w : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p])) := by
  have hp2 : p ≠ 2 := by omega
  set k : ℤ := (ghostWeight p a s k₀ : ℤ)
  have hH_sum := ghostHatVal_congruent_eq_sum (a := a) (s := s) hp5 k₀ n
  rw [ghostVal_eq_sum]
  have hrest : ∑ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k₀},
      (ghostExp p a s n k' : ℕ) • padicNormAddVal p ℚ_[p]
        (((weightPoint p k_w : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) =
      WithTop.some (ghostHatVal p a s {k₀} k n) := by
    rw [(congrArg WithTop.some hH_sum).trans (WithTop.coe_sum _ _)]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k' ≠ k₀ := fun h ↦
      (Finset.mem_sdiff.mp hk').2 (Finset.mem_singleton.mpr h)
    by_cases hexp : ghostExp p a s n k' = 0
    · rw [hexp]; simp
    · have hk'_lt : k' < p ^ m := hactive k' hexp
      have hndvd_k0 : ¬ p ^ m ∣ Int.natAbs (k - (ghostWeight p a s k' : ℤ)) := by
        intro hdvd
        have hsub_z : ((p ^ m : ℕ) : ℤ) ∣ k - (ghostWeight p a s k' : ℤ) :=
          Int.natCast_dvd.mpr hdvd
        have hdiff_w : k - (ghostWeight p a s k' : ℤ) =
            ((p - 1 : ℕ) : ℤ) * ((k₀ : ℤ) - (k' : ℤ)) := by
          dsimp [k]; rw [ghostWeight_eq, ghostWeight_eq]; push_cast; ring
        rw [hdiff_w] at hsub_z
        have hnat : p ^ m ∣ (p - 1) * Int.natAbs ((k₀ : ℤ) - (k' : ℤ)) := by
          have := Int.natCast_dvd.mp hsub_z
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        have hcop : Nat.Coprime (p ^ m) (p - 1) := Nat.Coprime.pow_left m
          ((hp_pr.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
        have hdvd_diff : p ^ m ∣ Int.natAbs ((k₀ : ℤ) - (k' : ℤ)) :=
          hcop.dvd_of_dvd_mul_left hnat
        have hpos : 0 < Int.natAbs ((k₀ : ℤ) - (k' : ℤ)) := Int.natAbs_pos.mpr (by omega)
        have hle := Nat.le_of_dvd hpos hdvd_diff
        omega
      have hkw_sub : p ^ m ∣ Int.natAbs (k - k_w) := by
        rwa [show Int.natAbs (k - k_w) = Int.natAbs (k_w - k) by rw [← Int.natAbs_neg]; ring_nf]
      rw [← padicNormAddVal_weightPoint_sub_congr hp2 hkw_sub hndvd_k0]
      have hw_ne : k ≠ (ghostWeight p a s k' : ℤ) := fun h ↦ by
        dsimp [k] at h; rw [ghostWeight_eq, ghostWeight_eq] at h
        have hnat : ghostBaseWeight p a s + (p - 1) * k₀ =
            ghostBaseWeight p a s + (p - 1) * k' := Nat.cast_inj.mp h
        exact hne (by nlinarith [show 0 < p - 1 by omega])
      have hsub_ne : ((weightPoint p k : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hw_ne (weightPoint_injective hp2 (PadicInt.coe_inj.mp h))
      have hne_top : padicNormAddVal p ℚ_[p]
          (((weightPoint p k : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ ⊤ := by
        rw [padicNormAddVal_apply_of_ne_zero hsub_ne]; exact WithTop.coe_ne_top
      rw [← WithTop.coe_untop₀_of_ne_top hne_top,
        padicNormAddVal_weightPoint_ghostWeight_sub (by omega) hne.symm]
      change (ghostExp p a s n k' : ℕ) • WithTop.some _ = WithTop.some _
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  by_cases hmem : k₀ ∈ Finset.range (ghostSupportBound p n)
  · rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton, hrest]
  · have hexp0 : ghostExp p a s n k₀ = 0 :=
      ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs
        (by rw [Finset.mem_range, not_lt] at hmem; exact hmem)
    have hsdiff : Finset.range (ghostSupportBound p n) \ {k₀} =
        Finset.range (ghostSupportBound p n) :=
      (Finset.sdiff_singleton_eq_erase _ _).trans (Finset.erase_eq_of_notMem hmem)
    rw [← hsdiff, hrest, hexp0, zero_nsmul, add_zero]

private lemma ren_ghost_gouvea_mazur_aux
    (p : ℕ) [Fact p.Prime] {a s m k₁ k₂ : ℕ} (hp : 11 ≤ p) (ha1 : 2 ≤ a)
    (ha2 : a ≤ p - 5) (hs : s < p - 1) (hm : 4 ≤ m)
    (hcong : p ^ m ∣ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))) (i : ℕ)
    (hslope : ghostClassicalSlope p a s (k₁ : ℤ) i ≤ (m : ℝ) - 4) :
    ghostClassicalSlope p a s (k₁ : ℤ) i = ghostClassicalSlope p a s (k₂ : ℤ) i := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by omega
  have hp7 : 7 ≤ p := by omega
  have ha1' : 1 ≤ a := by omega
  have ha2' : a ≤ p - 4 := by omega
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp5 hs
  have ⟨hdt1, ht1_u, ht13, _, ht2_u⟩ := urShift_bounds_five hp5 ha1' ha2' hs
  set v₁ : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p (k₁ : ℤ)) : ℤ_[p]) : ℚ_[p])
  set v₂ : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p (k₂ : ℤ)) : ℤ_[p]) : ℚ_[p])
  set NP₁ : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v₁
  set NP₂ : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v₂
  obtain ⟨hv₁0, hNP₁0, hv₁_adm, hfin₁, _, hNP₁_quad, hmono₁⟩ :=
    ghostVal_quad_bounds hp7 ha1' ha2' hs (k₁ : ℤ)
  obtain ⟨hv₂0, _, hv₂_adm, _, hv₂_quad, _, _⟩ :=
    ghostVal_quad_bounds hp7 ha1' ha2' hs (k₂ : ℤ)
  change v₁ 0 = WithTop.some 0 at hv₁0
  change NP₁ 0 = WithTop.some 0 at hNP₁0
  change TauCeti.IsAdmissible v₁ at hv₁_adm
  change ∀ j : ℕ, NP₁ j ≠ ⊤ at hfin₁
  change ∀ j : ℕ, (j : ℝ) * ((j : ℝ) - 1) / 2 ≤ (NP₁ j).untop₀ at hNP₁_quad
  change v₂ 0 = WithTop.some 0 at hv₂0
  change TauCeti.IsAdmissible v₂ at hv₂_adm
  change ∀ j : ℕ, WithTop.some ((j : ℝ) * ((j : ℝ) - 1) / 2) ≤ v₂ j at hv₂_quad
  set c : ℝ := ghostClassicalSlope p a s (k₁ : ℤ) i
  have hc_le : c ≤ (m : ℝ) - 4 := hslope
  -- Step 1: Find the first strict bend B > i of NP₁ with slope > c.
  have hNP₁_sum_le : ∀ j : ℕ, (∀ r < j, ghostClassicalSlope p a s (k₁ : ℤ) r ≤ c) →
      (NP₁ j).untop₀ ≤ (j : ℝ) * c := by
    intro j; induction j with
    | zero => intro _; rw [hNP₁0]; simp
    | succ r ih =>
      intro hr
      have h1 := ih fun t ht ↦ hr t (by omega)
      have h2 : (NP₁ (r + 1)).untop₀ - (NP₁ r).untop₀ ≤ c := by
        simpa [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint, TauCeti.unitSlope_def]
          using hr r (Nat.lt_succ_self r)
      push_cast; linarith
  have hex_gt : ∃ B : ℕ, c < ghostClassicalSlope p a s (k₁ : ℤ) B := by
    by_contra hall; push Not at hall
    have h1 := hNP₁_quad (2 * m)
    have h2 := hNP₁_sum_le (2 * m) fun r _ ↦ hall r
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at h1 h2; nlinarith
  set B : ℕ := Nat.find hex_gt
  have hB_gt : c < ghostClassicalSlope p a s (k₁ : ℤ) B := Nat.find_spec hex_gt
  have hB_lt_le : ∀ r < B, ghostClassicalSlope p a s (k₁ : ℤ) r ≤ c := fun r hr ↦
    le_of_not_gt (Nat.find_min hex_gt hr)
  have hi_lt_B : i < B := by
    by_contra hle; push Not at hle
    have := hmono₁ hle; linarith
  have hB_pos : 1 ≤ B := by omega
  have hB_le : B ≤ 2 * m - 7 := by
    have h1 := hNP₁_quad B
    have h2 := hNP₁_sum_le B hB_lt_le
    have hB_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hB_le_r : (B : ℝ) ≤ 2 * (m : ℝ) - 7 := by nlinarith
    have hB_le_z : (B : ℤ) ≤ 2 * (m : ℤ) - 7 := by exact_mod_cast hB_le_r
    omega
  have hB_slope_prev : ghostClassicalSlope p a s (k₁ : ℤ) (B - 1) = c :=
    le_antisymm (hB_lt_le (B - 1) (by omega)) (hmono₁ (by omega))
  have hB_strict_slope :
      ghostClassicalSlope p a s (k₁ : ℤ) (B - 1) < ghostClassicalSlope p a s (k₁ : ℤ) B := by
    rw [hB_slope_prev]; exact hB_gt
  have hNP₁_B_eq : NP₁ B = v₁ B := by
    refine lce_eq_at_strict_bend hv₁_adm hfin₁ hB_pos ?_
    simpa [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint] using hB_strict_slope
  set yB : ℝ := (NP₁ B).untop₀
  have hv₁_B : v₁ B = WithTop.some yB := by
    rw [← hNP₁_B_eq, WithTop.coe_untop₀_of_ne_top (hfin₁ B)]
  have hyB_le : yB ≤ (B : ℝ) * c := hNP₁_sum_le B hB_lt_le
  -- Supporting line L_c(n) = yB + (n - B) * c lies below NP₁ n (and below v₂ n for n ≥ 2*m - 7).
  have hLc_le_NP₁ : ∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ NP₁ n := by
    intro n
    rw [← WithTop.coe_untop₀_of_ne_top (hfin₁ n), WithTop.coe_le_coe]
    rcases le_or_gt n B with hnB | hBn
    · have hind : ∀ t ≤ B, yB - (t : ℝ) * c ≤ (NP₁ (B - t)).untop₀ := by
        intro t; induction t with
        | zero => intro _; simp [yB]
        | succ t ih =>
          intro ht
          have hst : (NP₁ (B - t)).untop₀ - (NP₁ (B - (t + 1))).untop₀ ≤ c := by
            have := hB_lt_le (B - (t + 1)) (by omega)
            rw [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
              TauCeti.unitSlope_def, show B - (t + 1) + 1 = B - t by omega] at this
            exact this
          have := ih (by omega); push_cast; linarith
      have hres := hind (B - n) (Nat.sub_le B n)
      rw [Nat.sub_sub_self hnB, Nat.cast_sub hnB] at hres; linarith
    · have hind : ∀ t : ℕ, yB + (t : ℝ) * c ≤ (NP₁ (B + t)).untop₀ := by
        intro t; induction t with
        | zero => simp [yB]
        | succ t ih =>
          have hst : c ≤ (NP₁ (B + t + 1)).untop₀ - (NP₁ (B + t)).untop₀ := by
            have := hB_gt.le.trans (hmono₁ (show B ≤ B + t by omega))
            rwa [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
              TauCeti.unitSlope_def] at this
          rw [show B + (t + 1) = B + t + 1 by omega]; push_cast; linarith
      have hres := hind (n - B)
      rw [show B + (n - B) = n by omega, Nat.cast_sub hBn.le] at hres; exact hres
  have hLc_le_v₁ : ∀ n : ℕ, WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ v₁ n := fun n ↦
    (hLc_le_NP₁ n).trans (TauCeti.lowerConvexEnvelope_le hv₁_adm n)
  have hLc_le_v₂_tail : ∀ n : ℕ, 2 * m - 7 ≤ n →
      WithTop.some (yB + ((n : ℝ) - (B : ℝ)) * c) ≤ v₂ n := fun n hn ↦ by
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (hv₂_quad n)
    have hn_r : 2 * (m : ℝ) - 7 ≤ (n : ℝ) := by
      have : (2 * m - 7 : ℤ) ≤ (n : ℤ) := by omega
      have h1 : ((2 * m - 7 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at h1; exact h1
    have hBn_r : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hB_le hn)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  -- Step 2: Evaluate v₁, v₂ on n ≤ M_bound := 2 * (p + 1) * m + 4 * p.
  set M_bound : ℕ := 2 * (p + 1) * m + 4 * p
  have hM_ge_2m : 2 * m ≤ M_bound := by
    have : 2 * m ≤ 2 * (p + 1) * m := Nat.mul_le_mul_right m (by omega)
    dsimp [M_bound]; omega
  have hactive_lt : ∀ n ≤ M_bound, ∀ k' : ℕ, ghostExp p a s n k' ≠ 0 → k' < p ^ m := by
    intro n hn k' hk'
    have hdur_lt : unramifiedClassicalRank p a s k' < (n : ℤ) := by
      rw [ghostExp_eq] at hk'
      by_cases hn0 : n = 0
      · simp [hn0] at hk'
      · simp only [hn0, ↓reduceIte] at hk'
        split_ifs at hk' with hcond
        · exact hcond.1
        · exact absurd rfl hk'
    have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1' ha2' hs k'
    have h1 := mul_le_mul_of_nonneg_left
      (show unramifiedClassicalRank p a s k' ≤ (M_bound : ℤ) - 1 by omega)
      (by omega : (0 : ℤ) ≤ (p : ℤ) + 1)
    have h2k : 2 * (k' : ℤ) < ((p : ℤ) + 1) * (M_bound : ℤ) + 2 * (p : ℤ) := by
      have : urShift1 p a s + urShift2 p a s ≤ 2 * (p : ℤ) - 1 := by omega
      linarith
    have hk'_lt : k' < 3 * p * p * m := by
      have hM_z : (M_bound : ℤ) = 2 * ((p : ℤ) + 1) * (m : ℤ) + 4 * (p : ℤ) := by
        simp [M_bound]
      have hp_z : (11 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hm_z : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hdiff_id : 6 * (p : ℤ) * (p : ℤ) * (m : ℤ) -
          (((p : ℤ) + 1) * (2 * ((p : ℤ) + 1) * (m : ℤ) + 4 * (p : ℤ)) + 2 * (p : ℤ)) =
          (4 * (p : ℤ) * (p : ℤ) - 4 * (p : ℤ) - 2) * (m : ℤ) -
            (4 * (p : ℤ) * (p : ℤ) + 6 * (p : ℤ)) := by ring
      have hq_ge : 3 * (p : ℤ) * (p : ℤ) ≤ 4 * (p : ℤ) * (p : ℤ) - 4 * (p : ℤ) - 2 := by
        have : (0 : ℤ) ≤ (p : ℤ) * ((p : ℤ) - 5) := mul_nonneg (by omega) (by omega)
        linarith
      have hmul_ge : (3 * (p : ℤ) * (p : ℤ)) * 4 ≤
          (4 * (p : ℤ) * (p : ℤ) - 4 * (p : ℤ) - 2) * (m : ℤ) :=
        mul_le_mul hq_ge hm_z (by omega)
          (by linarith [mul_nonneg (by omega : (0 : ℤ) ≤ p) (by omega : (0 : ℤ) ≤ p)])
      have hp2_ge : 11 * (p : ℤ) ≤ (p : ℤ) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hp_z (by omega)
      rw [hM_z] at h2k
      have hz : (k' : ℤ) < 3 * (p : ℤ) * (p : ℤ) * (m : ℤ) := by linarith
      exact_mod_cast hz
    exact lt_trans hk'_lt (three_mul_sq_mul_lt_pow hp hm)
  have hslope_of_eq : (∀ n ≤ B, NP₁ n = NP₂ n) →
      ghostClassicalSlope p a s (k₁ : ℤ) i = ghostClassicalSlope p a s (k₂ : ℤ) i := by
    intro hNP_eq
    rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint,
      ghostNewtonPolygon_at_weightPoint, TauCeti.unitSlope_def, TauCeti.unitSlope_def]
    change (NP₁ (i + 1)).untop₀ - (NP₁ i).untop₀ = (NP₂ (i + 1)).untop₀ - (NP₂ i).untop₀
    rw [hNP_eq (i + 1) (by omega), hNP_eq i (by omega)]
  -- Branch on whether there exists a nearby congruent k₀ < p^m with d_ur(k₀) < 2*m - 7.
  by_cases hex_k0 : ∃ k₀ : ℕ, k₀ < p ^ m ∧
      p ^ m ∣ Int.natAbs ((k₁ : ℤ) - (ghostWeight p a s k₀ : ℤ)) ∧
      unramifiedClassicalRank p a s k₀ < (2 * m - 7 : ℤ)
  swap
  · -- Case 1: No nearby congruent k₀ with d_ur(k₀) < 2*m - 7. Then v₁ = v₂ on [0, 2*m - 7].
    have hv_eq_2m : ∀ n ≤ 2 * m - 7, v₁ n = v₂ n := by
      intro n hn
      have hnM : n ≤ M_bound := by omega
      dsimp only [v₁, v₂]
      rw [ghostVal_eq_sum, ghostVal_eq_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      by_cases hexp : ghostExp p a s n k' = 0
      · rw [hexp]; simp
      · have hk'_lt : k' < p ^ m := hactive_lt n hnM k' hexp
        have hdur_lt : unramifiedClassicalRank p a s k' < (n : ℤ) := by
          rw [ghostExp_eq] at hexp
          by_cases hn0 : n = 0
          · simp [hn0] at hexp
          · simp only [hn0, ↓reduceIte] at hexp
            split_ifs at hexp with hcond
            · exact hcond.1
            · exact absurd rfl hexp
        have hndvd : ¬ p ^ m ∣ Int.natAbs ((k₁ : ℤ) - (ghostWeight p a s k' : ℤ)) := fun h ↦
          hex_k0 ⟨k', hk'_lt, h, by omega⟩
        rw [padicNormAddVal_weightPoint_sub_congr hp2 hcong hndvd]
    apply hslope_of_eq
    intro n hn
    have htr1 := lce_truncate_of_supporting_line
      (by rw [hv₁0]; exact WithTop.coe_ne_top) hv₁_B hLc_le_v₁ n hn
    have htr2 := lce_truncate_of_supporting_line (by rw [hv₂0]; exact WithTop.coe_ne_top)
      ((hv_eq_2m B hB_le).symm.trans hv₁_B) (fun j ↦ by
        rcases le_or_gt j (2 * m - 7) with h | h
        · rw [← hv_eq_2m j h]; exact hLc_le_v₁ j
        · exact hLc_le_v₂_tail j h.le) n hn
    have htr_eq : (fun j ↦ if j ≤ B then v₁ j else ⊤) = (fun j ↦ if j ≤ B then v₂ j else ⊤) := by
      ext j; split_ifs with hj <;> [exact hv_eq_2m j (le_trans hj hB_le); rfl]
    change TauCeti.lowerConvexEnvelope v₁ n = TauCeti.lowerConvexEnvelope v₂ n
    rw [htr1, htr2, htr_eq]
  -- Case 2: There exists k₀ < p^m with p^m ∣ |k₁ - k| and d_ur(k₀) < 2*m - 7.
  obtain ⟨k₀, hk₀_lt, hk₀_dvd, hk₀_dur_lt⟩ := hex_k0
  have hk₀_dvd₂ : p ^ m ∣ Int.natAbs ((k₂ : ℤ) - (ghostWeight p a s k₀ : ℤ)) := by
    have h1 := Int.natCast_dvd.mpr hcong
    have h2 := Int.natCast_dvd.mpr hk₀_dvd
    have h3 := dvd_sub h2 h1
    rw [show ((k₁ : ℤ) - (ghostWeight p a s k₀ : ℤ)) - ((k₁ : ℤ) - (k₂ : ℤ)) =
      (k₂ : ℤ) - (ghostWeight p a s k₀ : ℤ) by ring] at h3
    exact Int.natCast_dvd.mp h3
  set k : ℤ := (ghostWeight p a s k₀ : ℤ)
  set d_ur : ℕ := (unramifiedClassicalRank p a s k₀).toNat
  set d : ℕ := (2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s).toNat
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp5 ha1' ha2' hs k₀
  have hnew_nn := newClassicalRank_nonneg hp5 ha1' ha2' hs k₀
  have hnew_eq := newClassicalRank_eq p a s k₀
  have hdur_c : (d_ur : ℤ) = unramifiedClassicalRank p a s k₀ := Int.toNat_of_nonneg hdur_nn
  have hd_c : (d : ℤ) = 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s := by dsimp [d]; omega
  have hd_le_M : d ≤ M_bound := by
    have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp5 ha1' ha2' hs k₀
    have h1 := mul_le_mul_of_nonneg_left
      (show unramifiedClassicalRank p a s k₀ ≤ 2 * (m : ℤ) - 8 by omega)
      (by omega : (0 : ℤ) ≤ (p : ℤ) + 1)
    have hM_z : (M_bound : ℤ) = 2 * ((p : ℤ) + 1) * (m : ℤ) + 4 * (p : ℤ) := by
      simp [M_bound]
    have hexp_mul : ((p : ℤ) + 1) * (2 * (m : ℤ) - 8) =
        2 * ((p : ℤ) + 1) * (m : ℤ) - 8 * (p : ℤ) - 8 := by ring
    have hsh : urShift1 p a s + urShift2 p a s ≤ 2 * (p : ℤ) - 1 := by omega
    have hd_z : (d : ℤ) ≤ (M_bound : ℤ) := by linarith
    exact_mod_cast hd_z
  set H : ℕ → ℝ := ghostHatVal p a s {k₀} k
  set e₁ : WithTop ℝ := padicNormAddVal p ℚ_[p]
    (((weightPoint p (k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k : ℤ_[p]) : ℚ_[p]))
  set e₂ : WithTop ℝ := padicNormAddVal p ℚ_[p]
    (((weightPoint p (k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k : ℤ_[p]) : ℚ_[p]))
  have he₁_ge : WithTop.some ((m : ℝ) + 1) ≤ e₁ :=
    padicNormAddVal_weightPoint_sub_ge_of_dvd hp2 hk₀_dvd
  have he₂_ge : WithTop.some ((m : ℝ) + 1) ≤ e₂ :=
    padicNormAddVal_weightPoint_sub_ge_of_dvd hp2 hk₀_dvd₂
  have hexp_eq : ∀ n : ℕ, ghostExp p a s n k₀ =
      if d_ur < n ∧ n < d - d_ur then min (n - d_ur) (d - d_ur - n) else 0 := fun n ↦ by
    rw [ghostExp_eq]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]; split_ifs <;> omega
  have hv_decomp : ∀ n ≤ M_bound,
      let exp : ℕ := if d_ur < n ∧ n < d - d_ur then min (n - d_ur) (d - d_ur - n) else 0
      v₁ n = WithTop.some (H n) + exp • e₁ ∧ v₂ n = WithTop.some (H n) + exp • e₂ := by
    intro n hnM
    rw [← hexp_eq n]
    exact ⟨ghostVal_decomp_of_congruent p hp5 ha2' hs hk₀_lt n (hactive_lt n hnM) hk₀_dvd,
      ghostVal_decomp_of_congruent p hp5 ha2' hs hk₀_lt n (hactive_lt n hnM) hk₀_dvd₂⟩
  apply hslope_of_eq
  exact lce_agree_of_newform_decomp (c_new := ((k : ℝ) - 2) / 2) hv₁0 hv₂0 hv₁_adm hv₂_adm hfin₁
    hB_pos hB_le hM_ge_2m hd_le_M (by omega) hc_le
    (by simpa [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint] using hB_strict_slope)
    (fun r hr ↦ by
      simpa [ghostClassicalSlope_eq, ghostNewtonPolygon_at_weightPoint] using hB_lt_le r hr)
    hNP₁_B_eq hv₁_B hLc_le_v₁ hLc_le_v₂_tail he₁_ge he₂_ge hv_decomp
    (fun n hn1 hn2 ↦ ghostHatVal_punctured_symmetry hp5 ha1' ha2' hs k₀ n hn1 hn2)
    (fun n hn1 hn2 ↦ ghostHatVal_newform_step_ge_neg_two hp ha1' ha2' hs k₀ n (by omega) (by omega))
    (fun hd_pos n hn ↦ ghostHatVal_ge_newform_line p hp7 ha1' ha2' hs k₀ n (by omega) hn)

/-- **Ren's Gouvêa–Mazur theorem for ghost series** (proved unconditionally under standard Lean
axioms): for `p ≥ 11`, `2 ≤ a ≤ p - 5`, `s < p - 1`, `m ≥ 4`, and classical weights
`k₁, k₂ ≥ m - 2` satisfying `p^m ∣ |k₁ - k₂|`, the ghost slopes at `w_{k₁}` and `w_{k₂}` coincide
at every index `i` where either slope is at most `m - 4`.

Published source: R. Ren, "The localized Gouvêa–Mazur conjecture", *Math. Ann.* **390**
(2024), 3969–3993, Theorem 1.4. -/
theorem ren_ghost_gouvea_mazur_proved
    (p : ℕ) [Fact p.Prime] {a s m k₁ k₂ : ℕ} (hp : 11 ≤ p) (ha1 : 2 ≤ a) (ha2 : a ≤ p - 5)
    (hs : s < p - 1) (hm : 4 ≤ m) (_hk₁ : m - 2 ≤ k₁) (_hk₂ : m - 2 ≤ k₂)
    (hcong : p ^ m ∣ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))) (i : ℕ)
    (hslope : ghostClassicalSlope p a s (k₁ : ℤ) i ≤ (m : ℝ) - 4 ∨
      ghostClassicalSlope p a s (k₂ : ℤ) i ≤ (m : ℝ) - 4) :
    ghostClassicalSlope p a s (k₁ : ℤ) i = ghostClassicalSlope p a s (k₂ : ℤ) i := by
  rcases hslope with h1 | h2
  · exact ren_ghost_gouvea_mazur_aux p hp ha1 ha2 hs hm hcong i h1
  · have hcong' : p ^ m ∣ Int.natAbs ((k₂ : ℤ) - (k₁ : ℤ)) := by
      rwa [show Int.natAbs ((k₂ : ℤ) - (k₁ : ℤ)) = Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) by
        rw [← Int.natAbs_neg]; ring_nf]
    exact (ren_ghost_gouvea_mazur_aux p hp ha1 ha2 hs hm hcong' i h2).symm

end PaperLib.ModularForm.GhostSeries
