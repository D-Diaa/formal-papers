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
import PaperLib.NumberTheory.ModularForms.NearSteinbergExclusion

/-!
# Ghost Series Slope Multiplicity Parity

This module proves the slope multiplicity parity theorem for classical ghost Newton polygons
`NP(G_{a, s}(w_k, -))` and centered local polygons `\underline{\Delta}_{k_0}` under standard Lean
axioms, deduced from the near-Steinberg vertex characterization, interval nestedness, multiplicity
linearity, and punctured duality reflection.

## Main definitions

This module introduces no new public definitions; it proves theorems on the canonical carriers
`ModularForm.GhostSeries.ghostClassicalSlope`, `ModularForm.GhostSeries.ghostDeltaSeq`,
`ModularForm.GhostSeries.IsGhostPolygonVertex`, `ModularForm.GhostSeries.IsGhostDeltaVertex`,
and `ModularForm.GhostSeries.nearSteinbergInterval`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostSlopeMultiplicityParity`: for `7 ≤ p`, `1 ≤ a ≤ p - 4`,
  `s < p - 1`, assuming the five-part near-Steinberg vertex characterization and reflection symmetry
  of `Δ'` and `Δ`:
  1. every unit slope `μ` of `NP(G_{a, s}(w_k, -))` of multiplicity `1` lies in `ℤ`, and every
     unit slope of multiplicity `≥ 2` has even multiplicity and lies in `a / 2 + ℤ`;
  2. on `\underline{\Delta}_{k_0}`, every unit slope `μ` of multiplicity `1` satisfies
     `μ + (k_0 - 2) / 2 ∈ ℤ`, and every unit slope of multiplicity `≥ 2` has even multiplicity and
     lies in `ℤ`.

## References

* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture",
  *Int. Math. Res. Not.* (2019), 1125–1144.
* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344.
-/

public section

open scoped BigOperators
open ModularForm.GhostSeries

namespace PaperLib.ModularForm.GhostSeries

private lemma unitSlope_mono_of_isConvexSeq {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h)
    {b : ℕ} (hfin : ∀ j ≤ b, h j ≠ ⊤) {i j : ℕ} (hij : i ≤ j) (hjb : j < b) :
    TauCeti.unitSlope h i ≤ TauCeti.unitSlope h j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep : TauCeti.unitSlope h m ≤ TauCeti.unitSlope h (m + 1) := by
        obtain ⟨_, htwo⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hh
        have hmid := htwo m (hfin m (by omega)) (hfin (m + 2) (by omega))
        rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
        linarith
      exact hprev.trans hstep

private lemma unitSlope_telescoping (h : ℕ → WithTop ℝ) {a b : ℕ} (hab : a ≤ b) {μ : ℝ}
    (hconst : ∀ j : ℕ, a ≤ j → j < b → TauCeti.unitSlope h j = μ) :
    (h b).untop₀ - (h a).untop₀ = ((b - a : ℕ) : ℝ) * μ := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hih := ih (by omega) (fun j hj1 hj2 ↦ hconst j hj1 (by omega))
      have hlast := hconst m (by omega) (Nat.lt_succ_self m)
      rw [TauCeti.unitSlope_def] at hlast
      have hsub : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
        rw [show m + 1 - a = (m - a) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hsub]
      linarith

private lemma padicNormAddVal_padic_eq_int {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ m : ℤ, (padicNormAddVal p ℚ_[p] x).untop₀ = (m : ℝ) := by
  refine ⟨x.valuation, ?_⟩
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne'
  rw [padicNormAddVal_apply_of_ne_zero hx, WithTop.untop₀_coe,
    Padic.norm_eq_zpow_neg_valuation hx, Real.log_zpow]
  push_cast
  field_simp [hlogp]

private lemma padicNormAddVal_mul_untop₀ {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (padicNormAddVal p ℚ_[p] (x * y)).untop₀ =
      (padicNormAddVal p ℚ_[p] x).untop₀ + (padicNormAddVal p ℚ_[p] y).untop₀ := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [padicNormAddVal_apply_of_ne_zero hxy, padicNormAddVal_apply_of_ne_zero hx,
    padicNormAddVal_apply_of_ne_zero hy, WithTop.untop₀_coe, WithTop.untop₀_coe,
    WithTop.untop₀_coe, norm_mul,
    Real.log_mul (norm_pos_iff.mpr hx).ne' (norm_pos_iff.mpr hy).ne']
  ring

private lemma padicNormAddVal_pow_untop₀_qp {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (e : ℕ) :
    (padicNormAddVal p ℚ_[p] (x ^ e)).untop₀ = (e : ℝ) * (padicNormAddVal p ℚ_[p] x).untop₀ := by
  induction e with
  | zero => simp [padicNormAddVal_apply_of_ne_zero (one_ne_zero : (1 : ℚ_[p]) ≠ 0)]
  | succ d ih =>
    rw [pow_succ, padicNormAddVal_mul_untop₀ (pow_ne_zero d hx) hx, ih]
    push_cast; ring

private lemma padicNormAddVal_prod_untop₀_qp {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι)
    (f : ι → ℚ_[p]) (hf : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 ∧
      (padicNormAddVal p ℚ_[p] (∏ i ∈ S, f i)).untop₀ =
        ∑ i ∈ S, (padicNormAddVal p ℚ_[p] (f i)).untop₀ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨one_ne_zero, ?_⟩
    simp [padicNormAddVal_apply_of_ne_zero (one_ne_zero : (1 : ℚ_[p]) ≠ 0)]
  | @insert a S ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    obtain ⟨hp_ne, hp_val⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_ne_zero hfa hp_ne, (padicNormAddVal_mul_untop₀ hfa hp_ne).trans (by rw [hp_val])⟩

private lemma padicNormAddVal_sub_eq_left_of_lt_qp {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (padicNormAddVal p ℚ_[p] x).untop₀ < (padicNormAddVal p ℚ_[p] y).untop₀) :
    x - y ≠ 0 ∧
      (padicNormAddVal p ℚ_[p] (x - y)).untop₀ = (padicNormAddVal p ℚ_[p] x).untop₀ := by
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe] at hlt
  have hlog_lt : Real.log ‖y‖ < Real.log ‖x‖ := by
    have h1 := (div_lt_div_iff_of_pos_right hlogp).mp hlt
    linarith
  have hnorm_lt : ‖y‖ < ‖x‖ := (Real.log_lt_log_iff (norm_pos_iff.mpr hy)
    (norm_pos_iff.mpr hx)).mp hlog_lt
  have hnorm_ne : ‖x‖ ≠ ‖-y‖ := by rw [norm_neg]; exact hnorm_lt.ne'
  have hnorm_eq : ‖x - y‖ = ‖x‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm_ne,
      norm_neg, max_eq_left hnorm_lt.le]
  have hxy : x - y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_eq
    exact (norm_pos_iff.mpr hx).ne' hnorm_eq.symm
  refine ⟨hxy, ?_⟩
  rw [padicNormAddVal_apply_of_ne_zero hxy, padicNormAddVal_apply_of_ne_zero hx,
    WithTop.untop₀_coe, WithTop.untop₀_coe, hnorm_eq]

private lemma ghostWeight_sub_two_mod_two {p a s : ℕ} [Fact p.Prime] (hp : 2 < p) (k_bullet : ℕ) :
    ∃ m : ℤ, ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 = (a : ℝ) / 2 + (m : ℝ) := by
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
    · omega
    · exact h
  obtain ⟨q, hq⟩ : 2 ∣ (p - 1) := by omega
  have hgw : (ghostWeight p a s k_bullet : ℤ) =
      2 + (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) + ((p : ℤ) - 1) * (k_bullet : ℤ) := by
    rw [ghostWeight_eq, ghostBaseWeight_eq]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hp1]; norm_num
  have hmod := coe_modSubOne_eq_emod hp ((a : ℤ) + 2 * (s : ℤ))
  have hdiv := Int.emod_def ((a : ℤ) + 2 * (s : ℤ)) ((p : ℤ) - 1)
  set c : ℤ := ((a : ℤ) + 2 * (s : ℤ)) / ((p : ℤ) - 1)
  have hq_z : (p : ℤ) - 1 = 2 * (q : ℤ) := by omega
  rw [hq_z] at hmod hdiv hgw
  refine ⟨(s : ℤ) - (q : ℤ) * c + (q : ℤ) * (k_bullet : ℤ), ?_⟩
  have hz : (ghostWeight p a s k_bullet : ℤ) - 2 =
      (a : ℤ) + 2 * ((s : ℤ) - (q : ℤ) * c + (q : ℤ) * (k_bullet : ℤ)) := by linarith
  have hr : (ghostWeight p a s k_bullet : ℝ) - 2 =
      (a : ℝ) + 2 * (((s : ℤ) - (q : ℤ) * c + (q : ℤ) * (k_bullet : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hz
  linarith

private lemma ghostExp_symm_center {p a s k_bullet L : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet) :
    let c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    ghostExp p a s (c + (L : ℤ)).toNat k_bullet = ghostExp p a s (c - (L : ℤ)).toNat k_bullet := by
  intro c
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp hs k_bullet
  have hnew := newClassicalRank_eq p a s k_bullet
  have hc_ge_L : (L : ℤ) ≤ c := by dsimp [c] at hnew ⊢; omega
  have hplus_z : ((c + (L : ℤ)).toNat : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hminus_z : ((c - (L : ℤ)).toNat : ℤ) = c - (L : ℤ) := Int.toNat_of_nonneg (by omega)
  rw [ghostExp_eq, ghostExp_eq]
  by_cases hm0 : (c - (L : ℤ)).toNat = 0
  · have hcm0 : c - (L : ℤ) = 0 := by omega
    have hdur0 : unramifiedClassicalRank p a s k_bullet = 0 := by dsimp [c] at hnew hcm0; omega
    have hnot : ¬ (unramifiedClassicalRank p a s k_bullet < ((c + (L : ℤ)).toNat : ℤ) ∧
        ((c + (L : ℤ)).toNat : ℤ) <
          2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet) := by
      dsimp [c] at hnew hcm0 hplus_z ⊢; omega
    rw [ite_eq_left hm0]
    by_cases hp0 : (c + (L : ℤ)).toNat = 0
    · exact ite_eq_left hp0
    · rw [ite_eq_right hp0, ite_eq_right hnot]
  · have hp0 : (c + (L : ℤ)).toNat ≠ 0 := by omega
    rw [ite_eq_right hp0, ite_eq_right hm0]
    have hiff :
        (unramifiedClassicalRank p a s k_bullet < ((c + (L : ℤ)).toNat : ℤ) ∧
          ((c + (L : ℤ)).toNat : ℤ) <
            2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet) ↔
        (unramifiedClassicalRank p a s k_bullet < ((c - (L : ℤ)).toNat : ℤ) ∧
          ((c - (L : ℤ)).toNat : ℤ) <
            2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet) := by
      dsimp [c] at hnew hplus_z hminus_z ⊢; omega
    by_cases hcond :
        unramifiedClassicalRank p a s k_bullet < ((c - (L : ℤ)).toNat : ℤ) ∧
          ((c - (L : ℤ)).toNat : ℤ) <
            2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      congr 1
      have h1 : ((c + (L : ℤ)).toNat : ℤ) - unramifiedClassicalRank p a s k_bullet =
          2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet - ((c - (L : ℤ)).toNat : ℤ) := by
        dsimp [c] at hplus_z hminus_z ⊢; omega
      have h2 : 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet - ((c + (L : ℤ)).toNat : ℤ) =
          ((c - (L : ℤ)).toNat : ℤ) - unramifiedClassicalRank p a s k_bullet := by
        dsimp [c] at hplus_z hminus_z ⊢; omega
      rw [h1, h2, min_comm]
    · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]

private lemma eval₂_ghostHatFactor_eq_eval {p : ℕ} [Fact p.Prime] {a s : ℕ} (kb n' : ℕ)
    (S : Finset ℕ) :
    Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p])
        ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
        (ghostHatFactor p a s n' S) =
      (((ghostHatFactor p a s n' S).eval
        (weightPoint p (ghostWeight p a s kb : ℤ)) : ℤ_[p]) : ℚ_[p]) := by
  have hhom := (Polynomial.hom_eval₂ (ghostHatFactor p a s n' S)
    (RingHom.id ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p])
    (weightPoint p (ghostWeight p a s kb : ℤ))).symm
  rw [RingHom.comp_id] at hhom
  exact hhom

private lemma ghostHatFactor_singleton_duality {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {kb L n₁ n₂ : ℕ} (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s kb)
    (hn₁ : ((kb : ℤ) + 1 - deltaShift p a s - (L : ℤ)).toNat = n₁)
    (hn₂ : ((kb : ℤ) + 1 - deltaShift p a s + (L : ℤ)).toNat = n₂)
    (hdp_neg : ghostDeltaPrime p a s kb (-(L : ℤ)) = ghostDeltaPrime p a s kb (L : ℤ)) :
    let w_kb : ℚ_[p] := ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
    (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_kb (ghostHatFactor p a s n₂ {kb}))).untop₀ -
      (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_kb (ghostHatFactor p a s n₁ {kb}))).untop₀ =
      ((ghostWeight p a s kb : ℝ) - 2) * (L : ℝ) := by
  intro w_kb
  have _ := h2L
  rw [ghostDeltaPrime_eq, ghostDeltaPrime_eq] at hdp_neg
  have hidx_neg : ((kb : ℤ) + 1 - deltaShift p a s + -(L : ℤ)).toNat = n₁ := by
    rwa [← sub_eq_add_neg]
  rw [hn₂, hidx_neg] at hdp_neg
  have hrew : ∀ n' : ℕ,
      (((∏ k' ∈ (Finset.range (ghostSupportBound p n')).erase kb,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
          ghostExp p a s n' k').eval
        (weightPoint p (ghostWeight p a s kb : ℤ)) : ℤ_[p]) : ℚ_[p]) =
      Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_kb (ghostHatFactor p a s n' {kb}) := by
    intro n'
    rw [eval₂_ghostHatFactor_eq_eval, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
  rw [hrew n₂, hrew n₁] at hdp_neg
  push_cast at hdp_neg
  linarith

/-- Generic nested-interval covering lemma: if a family of symmetric open integer-endpoint
intervals `I k = (c k - L k, c k + L k)` (empty when `L k = 0`) is pairwise disjoint or nested,
covers every integer strictly between `n₁` and `n₂` (where `n₁ + 2 ≤ n₂`), and omits both `n₁`
and `n₂`, then a single interval `I k` has exact endpoints `c k - L k = n₁` and `c k + L k = n₂`.
-/
private lemma exists_single_nearSteinberg_covering
    (c : ℕ → ℤ) (L : ℕ → ℕ) (P : ℕ → Prop) (n₁ n₂ : ℕ) (hn : n₁ + 2 ≤ n₂)
    (I : ℕ → Set ℝ)
    (hI_eq : ∀ k, I k = if L k = 0 then ∅
      else Set.Ioo ((c k : ℝ) - (L k : ℝ)) ((c k : ℝ) + (L k : ℝ)))
    (h_nested : ∀ k₁ k₂, Disjoint (I k₁) (I k₂) ∨ I k₁ ⊆ I k₂ ∨ I k₂ ⊆ I k₁)
    (h_cover : ∀ n : ℕ, n₁ < n → n < n₂ → ∃ k, P k ∧ (n : ℝ) ∈ I k)
    (h_left : ∀ k, P k → (n₁ : ℝ) ∉ I k)
    (h_right : ∀ k, P k → (n₂ : ℝ) ∉ I k) :
    ∃ k, P k ∧ 1 ≤ L k ∧ c k - (L k : ℤ) = (n₁ : ℤ) ∧ c k + (L k : ℤ) = (n₂ : ℤ) := by
  have hmem_iff : ∀ k (x : ℝ), x ∈ I k ↔
      1 ≤ L k ∧ (c k : ℝ) - (L k : ℝ) < x ∧ x < (c k : ℝ) + (L k : ℝ) := by
    intro k x
    rw [hI_eq k]
    by_cases h0 : L k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
  have hstep : ∀ d : ℕ, ∀ k, P k → 1 ≤ L k →
      c k - (L k : ℤ) = (n₁ : ℤ) → c k + (L k : ℤ) ≤ (n₂ : ℤ) →
      ((n₂ : ℤ) - (c k + (L k : ℤ))).toNat ≤ d →
      ∃ k', P k' ∧ 1 ≤ L k' ∧ c k' - (L k' : ℤ) = (n₁ : ℤ) ∧ c k' + (L k' : ℤ) = (n₂ : ℤ) := by
    intro d
    induction d with
    | zero => intro k hk hLk hlo hhi hrem; exact ⟨k, hk, hLk, hlo, by omega⟩
    | succ d ih =>
      intro k hk hLk hlo hhi hrem
      by_cases heq : c k + (L k : ℤ) = (n₂ : ℤ)
      · exact ⟨k, hk, hLk, hlo, heq⟩
      · set r : ℕ := (c k + (L k : ℤ)).toNat
        have hr_z : (r : ℤ) = c k + (L k : ℤ) := Int.toNat_of_nonneg (by omega)
        obtain ⟨k', hk', hr_mem⟩ := h_cover r (by omega) (by omega)
        obtain ⟨hLk', hk'_lo, hk'_hi⟩ := (hmem_iff k' (r : ℝ)).mp hr_mem
        have hk'_lo_z : c k' - (L k' : ℤ) < (r : ℤ) := by exact_mod_cast hk'_lo
        have hk'_hi_z : (r : ℤ) < c k' + (L k' : ℤ) := by exact_mod_cast hk'_hi
        have hnot_disj : ¬ Disjoint (I k) (I k') := by
          intro hdisj
          have hx_k : ((r : ℝ) - 1 / 2) ∈ I k := by
            rw [hmem_iff]
            refine ⟨hLk, ?_, ?_⟩
            · have : (c k : ℝ) - (L k : ℝ) = (n₁ : ℝ) := by exact_mod_cast hlo
              have hle : (n₁ : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (by omega : n₁ + 2 ≤ r)
              linarith
            · have : (c k : ℝ) + (L k : ℝ) = (r : ℝ) := by exact_mod_cast hr_z.symm
              linarith
          have hx_k' : ((r : ℝ) - 1 / 2) ∈ I k' := by
            rw [hmem_iff]
            refine ⟨hLk', ?_, ?_⟩
            · have hle : (c k' : ℝ) - (L k' : ℝ) ≤ (r : ℝ) - 1 := by
                exact_mod_cast (by omega : c k' - (L k' : ℤ) ≤ (r : ℤ) - 1)
              linarith
            · linarith
          exact Set.disjoint_left.mp hdisj hx_k hx_k'
        have hnot_sub : ¬ I k' ⊆ I k := by
          intro hsub
          have hr_in_k := (hmem_iff k (r : ℝ)).mp (hsub hr_mem)
          have : (c k : ℝ) + (L k : ℝ) = (r : ℝ) := by exact_mod_cast hr_z.symm
          linarith
        have hsub : I k ⊆ I k' := by
          rcases h_nested k k' with hdisj | hsub | hsub'
          · exact False.elim (hnot_disj hdisj)
          · exact hsub
          · exact False.elim (hnot_sub hsub')
        have hn1_plus_in_k : ((n₁ + 1 : ℕ) : ℝ) ∈ I k := by
          rw [hmem_iff]
          refine ⟨hLk, ?_, ?_⟩
          · have : (c k : ℝ) - (L k : ℝ) = (n₁ : ℝ) := by exact_mod_cast hlo
            push_cast; linarith
          · have : (c k : ℝ) + (L k : ℝ) = (r : ℝ) := by exact_mod_cast hr_z.symm
            have : (n₁ + 1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : n₁ + 1 < r)
            push_cast; linarith
        obtain ⟨_, hk'_lo1, _⟩ := (hmem_iff k' ((n₁ + 1 : ℕ) : ℝ)).mp (hsub hn1_plus_in_k)
        have hk'_lo1_z : c k' - (L k' : ℤ) < (n₁ : ℤ) + 1 := by
          have : ((c k' - (L k' : ℤ) : ℤ) : ℝ) < (((n₁ : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast at hk'_lo1 ⊢; exact hk'_lo1
          exact_mod_cast this
        have hk'_lo_ge : (n₁ : ℤ) ≤ c k' - (L k' : ℤ) := by
          by_contra hlt
          apply h_left k' hk'
          rw [hmem_iff]
          refine ⟨hLk', by exact_mod_cast (show c k' - (L k' : ℤ) < (n₁ : ℤ) by omega), ?_⟩
          have : (n₁ : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : n₁ < r)
          linarith
        have hk'_lo_eq : c k' - (L k' : ℤ) = (n₁ : ℤ) := by omega
        have hk'_hi_le : c k' + (L k' : ℤ) ≤ (n₂ : ℤ) := by
          by_contra hgt
          apply h_right k' hk'
          rw [hmem_iff]
          refine ⟨hLk', ?_, by exact_mod_cast (show (n₂ : ℤ) < c k' + (L k' : ℤ) by omega)⟩
          have : (c k' : ℝ) - (L k' : ℝ) = (n₁ : ℝ) := by exact_mod_cast hk'_lo_eq
          have : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : n₁ < n₂)
          linarith
        exact ih k' hk' hLk' hk'_lo_eq hk'_hi_le (by omega)
  obtain ⟨k₀, hk₀, hmem₀⟩ := h_cover (n₁ + 1) (by omega) (by omega)
  obtain ⟨hLk₀, hlo₀, hhi₀⟩ := (hmem_iff k₀ ((n₁ + 1 : ℕ) : ℝ)).mp hmem₀
  have hlo₀_z : c k₀ - (L k₀ : ℤ) < (n₁ : ℤ) + 1 := by
    have : ((c k₀ - (L k₀ : ℤ) : ℤ) : ℝ) < (((n₁ : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast at hlo₀ ⊢; exact hlo₀
    exact_mod_cast this
  have hhi₀_z : (n₁ : ℤ) + 1 < c k₀ + (L k₀ : ℤ) := by
    have : (((n₁ : ℤ) + 1 : ℤ) : ℝ) < ((c k₀ + (L k₀ : ℤ) : ℤ) : ℝ) := by
      push_cast at hhi₀ ⊢; exact hhi₀
    exact_mod_cast this
  have hlo₀_ge : (n₁ : ℤ) ≤ c k₀ - (L k₀ : ℤ) := by
    by_contra hlt
    apply h_left k₀ hk₀
    rw [hmem_iff]
    exact ⟨hLk₀, by exact_mod_cast (show c k₀ - (L k₀ : ℤ) < (n₁ : ℤ) by omega),
      by exact_mod_cast (show (n₁ : ℤ) < c k₀ + (L k₀ : ℤ) by omega)⟩
  have hlo₀_eq : c k₀ - (L k₀ : ℤ) = (n₁ : ℤ) := by omega
  have hhi₀_le : c k₀ + (L k₀ : ℤ) ≤ (n₂ : ℤ) := by
    by_contra hgt
    apply h_right k₀ hk₀
    rw [hmem_iff]
    exact ⟨hLk₀, by exact_mod_cast (show c k₀ - (L k₀ : ℤ) < (n₂ : ℤ) by omega),
      by exact_mod_cast (show (n₂ : ℤ) < c k₀ + (L k₀ : ℤ) by omega)⟩
  exact hstep ((n₂ : ℤ) - (c k₀ + (L k₀ : ℤ))).toNat k₀ hk₀ hLk₀ hlo₀_eq hhi₀_le le_rfl

/-- Valuation-shift integrality across a punctured exclusion set `S_ex ∋ k_bullet`. -/
private lemma ghostHatFactor_diff_sub_eq_two_mul_int {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 7 ≤ p) (_ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    {k_bullet L : ℕ} (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet)
    (S_ex : Finset ℕ) (hk_in : k_bullet ∈ S_ex)
    {w_star : ℚ_[p]}
    (hw_ne : w_star ≠ ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))
    (h_lin : ∀ kb : ℕ, kb ≠ k_bullet →
      (padicNormAddVal p ℚ_[p]
        (w_star - ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      ∃ u v : ℤ, ∀ n' : ℕ,
        |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) →
        (ghostExp p a s n' kb : ℤ) = u * (n' : ℤ) + v)
    (hne₁ : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_star
      (ghostHatFactor p a s (((k_bullet : ℤ) + 1 - deltaShift p a s - (L : ℤ)).toNat) S_ex) ≠ 0)
    (hne₂ : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_star
      (ghostHatFactor p a s (((k_bullet : ℤ) + 1 - deltaShift p a s + (L : ℤ)).toNat) S_ex) ≠ 0) :
    let c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    let n₁ : ℕ := (c - (L : ℤ)).toNat
    let n₂ : ℕ := (c + (L : ℤ)).toNat
    let w_k : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    ∃ M : ℤ,
      ((padicNormAddVal p ℚ_[p]
          (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_star
            (ghostHatFactor p a s n₂ S_ex))).untop₀ -
        (padicNormAddVal p ℚ_[p]
          (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_star
            (ghostHatFactor p a s n₁ S_ex))).untop₀) -
      ((padicNormAddVal p ℚ_[p]
          (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k
            (ghostHatFactor p a s n₂ S_ex))).untop₀ -
        (padicNormAddVal p ℚ_[p]
          (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k
            (ghostHatFactor p a s n₁ S_ex))).untop₀) =
        2 * (L : ℝ) * (M : ℝ) := by
  classical
  intro c n₁ n₂ w_k
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k_bullet
  have hnew := newClassicalRank_eq p a s k_bullet
  have hc_ge_L : (L : ℤ) ≤ c := by dsimp [c] at hnew ⊢; omega
  have hn₁_z : (n₁ : ℤ) = c - (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn₂_z : (n₂ : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn₁_le_n₂ : n₁ ≤ n₂ := by omega
  let w_pt : ℕ → ℚ_[p] := fun kb ↦ ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
  let S_all : Finset ℕ := Finset.range (ghostSupportBound p n₂) \ S_ex
  have hhat_prod : ∀ n' : ℕ, n' ≤ n₂ →
      ghostHatFactor p a s n' S_ex = ∏ kb ∈ S_all,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
          ghostExp p a s n' kb := by
    intro n' hn'
    have hbd_le : ghostSupportBound p n' ≤ ghostSupportBound p n₂ := by
      rw [ghostSupportBound_eq, ghostSupportBound_eq]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hn' 2)
    rw [ghostHatFactor_eq]
    refine Finset.prod_subset
      (Finset.sdiff_subset_sdiff (Finset.range_mono hbd_le) Finset.Subset.rfl)
      fun kb hkb hnot ↦ ?_
    have hk_ge : ghostSupportBound p n' ≤ kb := by
      by_contra hlt
      exact hnot (Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), (Finset.mem_sdiff.mp hkb).2⟩)
    rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hk_ge, pow_zero]
  have heval_prod : ∀ (w : ℚ_[p]) (n' : ℕ), n' ≤ n₂ →
      Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w (ghostHatFactor p a s n' S_ex) =
        ∏ kb ∈ S_all, (w - w_pt kb) ^ ghostExp p a s n' kb := by
    intro w n' hn'
    rw [hhat_prod n' hn']
    change (Polynomial.eval₂RingHom (algebraMap ℤ_[p] ℚ_[p]) w) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun kb _ ↦ ?_
    change Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w _ = _
    simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, w_pt]
  have hfac_ne_star : ∀ (n' : ℕ), n' ≤ n₂ →
      Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_star (ghostHatFactor p a s n' S_ex) ≠ 0 →
      ∀ kb ∈ S_all, (w_star - w_pt kb) ^ ghostExp p a s n' kb ≠ 0 := by
    intro n' hn' hne kb hkb
    rw [heval_prod w_star n' hn'] at hne
    exact Finset.prod_ne_zero_iff.mp hne kb hkb
  have hfac_ne_k : ∀ (n' : ℕ) (kb : ℕ), kb ∈ S_all →
      (w_k - w_pt kb) ^ ghostExp p a s n' kb ≠ 0 := by
    intro n' kb hkb
    have hne_kb : kb ≠ k_bullet := fun heq ↦ (Finset.mem_sdiff.mp hkb).2 (heq ▸ hk_in)
    exact pow_ne_zero _ (ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb.symm)
  have hval_star₂ := (padicNormAddVal_prod_untop₀_qp S_all
    (fun kb ↦ (w_star - w_pt kb) ^ ghostExp p a s n₂ kb)
    (hfac_ne_star n₂ le_rfl hne₂)).2
  have hval_star₁ := (padicNormAddVal_prod_untop₀_qp S_all
    (fun kb ↦ (w_star - w_pt kb) ^ ghostExp p a s n₁ kb)
    (hfac_ne_star n₁ hn₁_le_n₂ hne₁)).2
  have hval_k₂ := (padicNormAddVal_prod_untop₀_qp S_all
    (fun kb ↦ (w_k - w_pt kb) ^ ghostExp p a s n₂ kb) (hfac_ne_k n₂)).2
  have hval_k₁ := (padicNormAddVal_prod_untop₀_qp S_all
    (fun kb ↦ (w_k - w_pt kb) ^ ghostExp p a s n₁ kb) (hfac_ne_k n₁)).2
  rw [heval_prod w_star n₂ le_rfl, heval_prod w_star n₁ hn₁_le_n₂,
    heval_prod w_k n₂ le_rfl, heval_prod w_k n₁ hn₁_le_n₂,
    hval_star₂, hval_star₁, hval_k₂, hval_k₁,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ kb ∈ S_all, ∃ M_kb : ℤ,
      ((padicNormAddVal p ℚ_[p] ((w_star - w_pt kb) ^ ghostExp p a s n₂ kb)).untop₀ -
        (padicNormAddVal p ℚ_[p] ((w_star - w_pt kb) ^ ghostExp p a s n₁ kb)).untop₀) -
      ((padicNormAddVal p ℚ_[p] ((w_k - w_pt kb) ^ ghostExp p a s n₂ kb)).untop₀ -
        (padicNormAddVal p ℚ_[p] ((w_k - w_pt kb) ^ ghostExp p a s n₁ kb)).untop₀) =
        2 * (L : ℝ) * (M_kb : ℝ) := by
    intro kb hkb
    have hne_kb : kb ≠ k_bullet := fun heq ↦ (Finset.mem_sdiff.mp hkb).2 (heq ▸ hk_in)
    have hwk_kb_ne : w_k - w_pt kb ≠ 0 := ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb.symm
    have hpow_k₂ := padicNormAddVal_pow_untop₀_qp hwk_kb_ne (ghostExp p a s n₂ kb)
    have hpow_k₁ := padicNormAddVal_pow_untop₀_qp hwk_kb_ne (ghostExp p a s n₁ kb)
    by_cases hnear :
        (padicNormAddVal p ℚ_[p] (w_star - w_k)).untop₀ ≤
          (padicNormAddVal p ℚ_[p] (w_pt kb - w_k)).untop₀
    · obtain ⟨u, v, huv⟩ := h_lin kb hne_kb hnear
      have hlin₁ := huv n₁ (by
        rw [hn₁_z, show c - (L : ℤ) - c = -(L : ℤ) by ring, abs_neg,
          abs_of_nonneg (by positivity)])
      have hlin₂ := huv n₂ (by
        rw [hn₂_z, show c + (L : ℤ) - c = (L : ℤ) by ring, abs_of_nonneg (by positivity)])
      have hdiff_exp : (ghostExp p a s n₂ kb : ℤ) - (ghostExp p a s n₁ kb : ℤ) =
          2 * (L : ℤ) * u := by
        rw [hlin₁, hlin₂, hn₁_z, hn₂_z]; ring
      have hdiff_exp_r : (ghostExp p a s n₂ kb : ℝ) - (ghostExp p a s n₁ kb : ℝ) =
          2 * (L : ℝ) * (u : ℝ) := by exact_mod_cast hdiff_exp
      obtain ⟨m₂, hm₂⟩ := padicNormAddVal_padic_eq_int hwk_kb_ne
      by_cases hw_kb : w_star = w_pt kb
      · have he₁ : ghostExp p a s n₁ kb = 0 := by
          have hnz := hfac_ne_star n₁ hn₁_le_n₂ hne₁ kb hkb
          rw [hw_kb, sub_self] at hnz
          by_contra hne0; exact hnz (zero_pow hne0)
        have he₂ : ghostExp p a s n₂ kb = 0 := by
          have hnz := hfac_ne_star n₂ le_rfl hne₂ kb hkb
          rw [hw_kb, sub_self] at hnz
          by_contra hne0; exact hnz (zero_pow hne0)
        refine ⟨0, ?_⟩
        rw [he₁, he₂, pow_zero]
        ring
      · have hws_kb_ne : w_star - w_pt kb ≠ 0 := sub_ne_zero.mpr hw_kb
        have hpow_s₂ := padicNormAddVal_pow_untop₀_qp hws_kb_ne (ghostExp p a s n₂ kb)
        have hpow_s₁ := padicNormAddVal_pow_untop₀_qp hws_kb_ne (ghostExp p a s n₁ kb)
        obtain ⟨m₁, hm₁⟩ := padicNormAddVal_padic_eq_int hws_kb_ne
        refine ⟨u * (m₁ - m₂), ?_⟩
        rw [hpow_s₂, hpow_s₁, hpow_k₂, hpow_k₁, hm₁, hm₂]
        push_cast
        have hfact :
            ((ghostExp p a s n₂ kb : ℝ) * (m₁ : ℝ) - (ghostExp p a s n₁ kb : ℝ) * (m₁ : ℝ)) -
            ((ghostExp p a s n₂ kb : ℝ) * (m₂ : ℝ) - (ghostExp p a s n₁ kb : ℝ) * (m₂ : ℝ)) =
            ((ghostExp p a s n₂ kb : ℝ) - (ghostExp p a s n₁ kb : ℝ)) * ((m₁ : ℝ) - (m₂ : ℝ)) := by
          ring
        rw [hfact, hdiff_exp_r]; ring
    · have hlt : (padicNormAddVal p ℚ_[p] (w_k - w_pt kb)).untop₀ <
          (padicNormAddVal p ℚ_[p] (w_k - w_star)).untop₀ := by
        have hsym1 : padicNormAddVal p ℚ_[p] (w_k - w_pt kb) =
            padicNormAddVal p ℚ_[p] (w_pt kb - w_k) := by
          rw [show w_k - w_pt kb = -(w_pt kb - w_k) by ring,
            padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr
              (ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb)),
            padicNormAddVal_apply_of_ne_zero (ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb),
            norm_neg]
        have hsym2 : padicNormAddVal p ℚ_[p] (w_k - w_star) =
            padicNormAddVal p ℚ_[p] (w_star - w_k) := by
          rw [show w_k - w_star = -(w_star - w_k) by ring,
            padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw_ne)),
            padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hw_ne), norm_neg]
        rw [hsym1, hsym2]
        exact lt_of_not_ge hnear
      obtain ⟨hsub_ne, hsub_val⟩ := padicNormAddVal_sub_eq_left_of_lt_qp hwk_kb_ne
        (sub_ne_zero.mpr hw_ne.symm) hlt
      have hrew : (w_k - w_pt kb) - (w_k - w_star) = w_star - w_pt kb := by ring
      rw [hrew] at hsub_ne hsub_val
      have hpow_s₂ := padicNormAddVal_pow_untop₀_qp hsub_ne (ghostExp p a s n₂ kb)
      have hpow_s₁ := padicNormAddVal_pow_untop₀_qp hsub_ne (ghostExp p a s n₁ kb)
      refine ⟨0, ?_⟩
      rw [hpow_s₂, hpow_s₁, hpow_k₂, hpow_k₁, hsub_val]
      ring
  choose M_fn hM_fn using hterm
  refine ⟨∑ kb ∈ S_all.attach, M_fn kb.1 kb.2, ?_⟩
  rw [← Finset.sum_attach S_all, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun kb _ ↦ hM_fn kb.1 kb.2

private lemma ghostDelta_unitSlope_reflect {p : ℕ} [Fact p.Prime] {a s : ℕ} (k₀ : ℕ)
    (hdelta_neg : ∀ ℓ : ℤ, 2 * |ℓ| ≤ newClassicalRank p a s k₀ →
      ghostDelta p a s k₀ (-ℓ) = ghostDelta p a s k₀ ℓ)
    {m : ℕ} (hm : m < 2 * (newClassicalRank p a s k₀ / 2).toNat) :
    TauCeti.unitSlope (ghostDeltaSeq p a s k₀)
        (2 * (newClassicalRank p a s k₀ / 2).toNat - 1 - m) =
      -TauCeti.unitSlope (ghostDeltaSeq p a s k₀) m := by
  set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  have hL_pos : 1 ≤ L_max := by omega
  have hnew_even : newClassicalRank p a s k₀ = 2 * (L_max : ℤ) := by
    have hnew := newClassicalRank_eq p a s k₀
    have hnn : 0 ≤ newClassicalRank p a s k₀ := by
      by_contra hneg
      have : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_pos ⊢; omega
  have hgd : ∀ j : ℕ, j ≤ 2 * L_max →
      (ghostDeltaSeq p a s k₀ j).untop₀ = ghostDelta p a s k₀ ((j : ℤ) - (L_max : ℤ)) := by
    intro j hj
    rw [ghostDelta_eq]; dsimp only
    rw [show ((L_max : ℤ) + ((j : ℤ) - (L_max : ℤ))).toNat = j by omega]
  rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
  rw [hgd (2 * L_max - 1 - m + 1) (by omega), hgd (2 * L_max - 1 - m) (by omega),
    hgd (m + 1) (by omega), hgd m (by omega)]
  have h1 : (((2 * L_max - 1 - m + 1 : ℕ) : ℤ) - (L_max : ℤ)) = -((m : ℤ) - (L_max : ℤ)) := by
    omega
  have h2 : (((2 * L_max - 1 - m : ℕ) : ℤ) - (L_max : ℤ)) =
      -(((m + 1 : ℕ) : ℤ) - (L_max : ℤ)) := by omega
  rw [h1, h2]
  have habs1 : |(m : ℤ) - (L_max : ℤ)| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have habs2 : |((m + 1 : ℕ) : ℤ) - (L_max : ℤ)| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  rw [hdelta_neg _ (by omega), hdelta_neg _ (by omega)]
  ring

private lemma isGhostDeltaVertex_endpoint {p : ℕ} [Fact p.Prime] {a s k₀ : ℕ}
    {ma mb : ℕ} {μ' : ℝ}
    (hL_pos : 1 ≤ (newClassicalRank p a s k₀ / 2).toNat)
    (hQ_mono : ∀ i j : ℕ, i ≤ j → j < 2 * (newClassicalRank p a s k₀ / 2).toNat →
      TauCeti.unitSlope (ghostDeltaSeq p a s k₀) i ≤
        TauCeti.unitSlope (ghostDeltaSeq p a s k₀) j)
    (hma_lt_mb : ma < mb) (hmb_le : mb ≤ 2 * (newClassicalRank p a s k₀ / 2).toNat)
    (hiff : ∀ m : ℕ, m < 2 * (newClassicalRank p a s k₀ / 2).toNat →
      (TauCeti.unitSlope (ghostDeltaSeq p a s k₀) m = μ' ↔ ma ≤ m ∧ m < mb)) :
    let L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
    IsGhostDeltaVertex p a s k₀ ((ma : ℤ) - (L_max : ℤ)) ∧
      IsGhostDeltaVertex p a s k₀ ((mb : ℤ) - (L_max : ℤ)) := by
  set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  constructor
  · rw [isGhostDeltaVertex_iff]; dsimp only
    by_cases h0 : ma = 0
    · left
      rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    · right
      refine ⟨abs_lt.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show ((L_max : ℤ) + ((ma : ℤ) - (L_max : ℤ))).toNat = ma by omega]
      have hle := hQ_mono (ma - 1) ma (by omega) (by omega)
      have hne_sl : TauCeti.unitSlope (ghostDeltaSeq p a s k₀) (ma - 1) ≠
          TauCeti.unitSlope (ghostDeltaSeq p a s k₀) ma := by
        intro heq
        have h1 := (hiff ma (by omega)).mpr ⟨le_rfl, hma_lt_mb⟩
        have h2 := (hiff (ma - 1) (by omega)).mp (heq.trans h1)
        omega
      exact lt_of_le_of_ne hle hne_sl
  · rw [isGhostDeltaVertex_iff]; dsimp only
    by_cases htop : mb = 2 * L_max
    · left; rw [htop, show ((2 * L_max : ℕ) : ℤ) - (L_max : ℤ) = (L_max : ℤ) by omega,
        abs_of_nonneg (by positivity)]
    · right
      refine ⟨abs_lt.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show ((L_max : ℤ) + ((mb : ℤ) - (L_max : ℤ))).toNat = mb by omega]
      have hle := hQ_mono (mb - 1) mb (by omega) (by omega)
      have hne_sl : TauCeti.unitSlope (ghostDeltaSeq p a s k₀) (mb - 1) ≠
          TauCeti.unitSlope (ghostDeltaSeq p a s k₀) mb := by
        intro heq
        have h1 := (hiff (mb - 1) (by omega)).mpr ⟨by omega, by omega⟩
        have h2 := (hiff mb (by omega)).mp (heq.symm.trans h1)
        omega
      exact lt_of_le_of_ne hle hne_sl

/-- **Liu–Truong–Xiao–Zhao classical ghost slope multiplicity parity** (proved under standard Lean
axioms from the near-Steinberg vertex characterization, interval nestedness, multiplicity linearity,
and punctured duality reflection): for `p ≥ 7`, `1 ≤ a ≤ p - 4`, and `s < p - 1`:
1. every unit slope `μ` of `NP(G_{a, s}(w_k, -))` of multiplicity `1` lies in `ℤ`, and every unit
   slope of multiplicity `≥ 2` has even multiplicity and lies in `a / 2 + ℤ`;
2. on `\underline{\Delta}_{k_0}`, every unit slope `μ` of multiplicity `1` satisfies
   `μ + (k_0 - 2) / 2 ∈ ℤ`, and every unit slope of multiplicity `≥ 2` has even multiplicity and
   lies in `ℤ`. -/
theorem ghostSlopeMultiplicityParity
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1)
    (hns_qp : ∀ {w_star : ℚ_[p]}, ‖w_star‖ < 1 →
      (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
        1 ≤ nearSteinbergRadius p a s w_star k_bullet →
        ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
        |(k'_bullet : ℤ) - (k_bullet : ℤ)| > (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
          |unramifiedClassicalRank p a s k'_bullet -
            ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
              (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
          |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k'_bullet) -
            ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
              (nearSteinbergRadius p a s w_star k_bullet : ℤ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (IsGhostPolygonVertex p a s w_star n ↔
          ¬ ∃ k_bullet : ℕ, (n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet)) ∧
      (∀ k₁ k₂ : ℕ,
        Disjoint (nearSteinbergInterval p a s w_star k₁)
          (nearSteinbergInterval p a s w_star k₂) ∨
        nearSteinbergInterval p a s w_star k₁ ⊆ nearSteinbergInterval p a s w_star k₂ ∨
        nearSteinbergInterval p a s w_star k₂ ⊆ nearSteinbergInterval p a s w_star k₁) ∧
      (∀ k₀ ℓ : ℕ, ℓ < (newClassicalRank p a s k₀ / 2).toNat →
        (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
          ∃ k₁ > k₀, (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
            nearSteinbergInterval p a s
              ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₁) ∧
        (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
          ∃ k₂ < k₀, (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
            nearSteinbergInterval p a s
              ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₂)) ∧
      (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
        1 ≤ nearSteinbergRadius p a s w_star k_bullet →
        ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
        ∃ u v : ℤ, ∀ n' : ℕ,
          |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
            (nearSteinbergRadius p a s w_star k_bullet : ℤ) →
          (ghostExp p a s n' k'_bullet : ℤ) = u * (n' : ℤ) + v))
    (hdelta_prime_neg : ∀ (k_b : ℕ) (ℓ : ℤ), 2 * |ℓ| ≤ newClassicalRank p a s k_b →
      ghostDeltaPrime p a s k_b (-ℓ) = ghostDeltaPrime p a s k_b ℓ)
    (hdelta_neg : ∀ (k_b : ℕ) (ℓ : ℤ), 2 * |ℓ| ≤ newClassicalRank p a s k_b →
      ghostDelta p a s k_b (-ℓ) = ghostDelta p a s k_b ℓ) :
    (∀ (k : ℤ) (μ : ℝ) (S_mult : Finset ℕ),
      (∀ i : ℕ, i ∈ S_mult ↔ ghostClassicalSlope p a s k i = μ) →
      1 ≤ S_mult.card →
      (S_mult.card = 1 → ∃ m : ℤ, μ = (m : ℝ)) ∧
      (2 ≤ S_mult.card → Even S_mult.card ∧ ∃ m : ℤ, μ = (a : ℝ) / 2 + (m : ℝ))) ∧
    (∀ (k₀ : ℕ) (μ : ℝ),
      let L_max := (newClassicalRank p a s k₀ / 2).toNat
      let S_mult := (Finset.range (2 * L_max)).filter fun m ↦
        TauCeti.unitSlope (ghostDeltaSeq p a s k₀) m = μ
      1 ≤ S_mult.card →
      (S_mult.card = 1 →
        ∃ m : ℤ, μ + ((ghostWeight p a s k₀ : ℝ) - 2) / 2 = (m : ℝ)) ∧
      (2 ≤ S_mult.card → Even S_mult.card ∧ ∃ m : ℤ, μ = (m : ℝ))) := by
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have hqp_lt1 : ∀ kk : ℤ, ‖((weightPoint p kk : ℤ_[p]) : ℚ_[p])‖ < 1 := fun kk ↦
    (norm_weightPoint_le hp2_ne kk).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  constructor
  · intro k μ S_mult hS_iff hcard
    set w_k : ℚ_[p] := ((weightPoint p k : ℤ_[p]) : ℚ_[p])
    have hwk_lt1 : ‖w_k‖ < 1 := hqp_lt1 k
    have hns := hns_qp hwk_lt1
    have hP_fin : ∀ m : ℕ, ghostNewtonPolygon p a s w_k m ≠ ⊤ :=
      ghostNewtonPolygon_ne_top hp2 (by omega) hs hwk_lt1.le
    have hP_conv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_k) := by
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
      exact TauCeti.isConvexSeq_lowerConvexEnvelope _
    have hslope_mono : ∀ i j : ℕ, i ≤ j →
        ghostClassicalSlope p a s k i ≤ ghostClassicalSlope p a s k j := by
      intro i j hij
      rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq]
      exact unitSlope_mono_of_isConvexSeq hP_conv (fun m _ ↦ hP_fin m) hij (Nat.lt_succ_self j)
    have hne : S_mult.Nonempty := Finset.card_pos.mp (by omega)
    set n₁ : ℕ := S_mult.min' hne
    set n₂ : ℕ := S_mult.max' hne + 1
    have hn₁_mem : n₁ ∈ S_mult := Finset.min'_mem S_mult hne
    have hn₂_prev_mem : n₂ - 1 ∈ S_mult := by simpa [n₂] using Finset.max'_mem S_mult hne
    have hS_eq : S_mult = Finset.Ico n₁ n₂ := by
      ext i; rw [Finset.mem_Ico]
      refine ⟨fun hi ↦ ⟨Finset.min'_le S_mult i hi, Nat.lt_succ_of_le (Finset.le_max' S_mult i hi)⟩,
        fun ⟨hi1, hi2⟩ ↦ (hS_iff i).mpr (le_antisymm
          (((hS_iff (n₂ - 1)).mp hn₂_prev_mem) ▸ hslope_mono i (n₂ - 1) (by omega))
          (((hS_iff n₁).mp hn₁_mem) ▸ hslope_mono n₁ i hi1))⟩
    have hcard_eq : S_mult.card = n₂ - n₁ := by rw [hS_eq, Nat.card_Ico]
    have hn₁_lt_n₂ : n₁ < n₂ := by omega
    have htele : (ghostNewtonPolygon p a s w_k n₂).untop₀ -
        (ghostNewtonPolygon p a s w_k n₁).untop₀ = ((n₂ - n₁ : ℕ) : ℝ) * μ := by
      refine unitSlope_telescoping (ghostNewtonPolygon p a s w_k) hn₁_lt_n₂.le fun j hj1 hj2 ↦ ?_
      rw [← ghostClassicalSlope_eq]
      exact (hS_iff j).mp (hS_eq.symm ▸ Finset.mem_Ico.mpr ⟨hj1, hj2⟩)
    have hvtx₂ : IsGhostPolygonVertex p a s w_k n₂ := by
      rw [isGhostPolygonVertex_iff]
      refine ⟨by omega, hP_fin (n₂ - 1), hP_fin (n₂ + 1), ?_⟩
      rw [← ghostClassicalSlope_eq, ← ghostClassicalSlope_eq]
      refine lt_of_le_of_ne (hslope_mono (n₂ - 1) n₂ (by omega)) fun heq ↦ ?_
      have hn₂_in : n₂ ∈ S_mult :=
        (hS_iff n₂).mpr (heq.symm.trans ((hS_iff (n₂ - 1)).mp hn₂_prev_mem))
      rw [hS_eq, Finset.mem_Ico] at hn₂_in; omega
    have hvtx₁_or : n₁ = 0 ∨ IsGhostPolygonVertex p a s w_k n₁ := by
      by_cases h0 : n₁ = 0
      · exact Or.inl h0
      · right
        rw [isGhostPolygonVertex_iff]
        refine ⟨by omega, hP_fin (n₁ - 1), hP_fin (n₁ + 1), ?_⟩
        rw [← ghostClassicalSlope_eq, ← ghostClassicalSlope_eq]
        refine lt_of_le_of_ne (hslope_mono (n₁ - 1) n₁ (by omega)) fun heq ↦ ?_
        have hn₁_prev_in : n₁ - 1 ∈ S_mult :=
          (hS_iff (n₁ - 1)).mpr (heq.trans ((hS_iff n₁).mp hn₁_mem))
        rw [hS_eq, Finset.mem_Ico] at hn₁_prev_in; omega
    have hP_eval_at : ∀ n : ℕ, (n = 0 ∨ IsGhostPolygonVertex p a s w_k n) →
        Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n) ≠ 0 ∧
        (ghostNewtonPolygon p a s w_k n).untop₀ =
          (padicNormAddVal p ℚ_[p]
            (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n))).untop₀ := by
      intro n hn
      rcases hn with rfl | hvtx
      · have heval0 : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s 0) = 1 :=
          by rw [ghostCoeffPoly_zero, Polynomial.eval₂_one]
        refine ⟨by rw [heval0]; exact one_ne_zero, ?_⟩
        have hP0 : ghostNewtonPolygon p a s w_k 0 = 0 := by
          have hfin0 := hP_fin 0
          rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def] at hfin0 ⊢
          have hadm := TauCeti.isAdmissible_of_lowerConvexEnvelope_ne_top hfin0
          rw [TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (p := 0) (fun i hi ↦ by omega),
            coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
        rw [hP0, heval0, WithTop.untop₀_zero, AddValuation.map_one, WithTop.untop₀_zero]
      · have htouch := ghostNewtonPolygon_eq_at_vertex hvtx
        have hfin_n := hP_fin n
        have hne_ev :
            Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n) ≠ 0 := by
          intro h0
          rw [htouch] at hfin_n
          have h0' : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
              (ghostCoeffPoly p a s n) = 0 := by simpa using h0
          rw [h0', AddValuation.map_zero] at hfin_n
          exact hfin_n rfl
        exact ⟨hne_ev, by rw [htouch]; congr 2⟩
    obtain ⟨hev₁_ne, hP₁_eq⟩ := hP_eval_at n₁ hvtx₁_or
    obtain ⟨hev₂_ne, hP₂_eq⟩ := hP_eval_at n₂ (Or.inr hvtx₂)
    constructor
    · intro hcard1
      rw [show n₂ - n₁ = 1 by omega, Nat.cast_one, one_mul, hP₁_eq, hP₂_eq] at htele
      obtain ⟨m₁, hm₁⟩ := padicNormAddVal_padic_eq_int hev₁_ne
      obtain ⟨m₂, hm₂⟩ := padicNormAddVal_padic_eq_int hev₂_ne
      refine ⟨m₂ - m₁, ?_⟩
      rw [hm₁, hm₂] at htele; push_cast; linarith
    · intro hcard2
      have h_cover : ∀ n : ℕ, n₁ < n → n < n₂ →
          ∃ kb : ℕ, True ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_k kb := by
        intro n hn1 hn2
        have hnv : ¬ IsGhostPolygonVertex p a s w_k n := by
          intro hvtx
          rcases (isGhostPolygonVertex_iff p a s w_k n).mp hvtx with ⟨_, _, _, hlt⟩
          rw [← ghostClassicalSlope_eq, ← ghostClassicalSlope_eq] at hlt
          have h1 : ghostClassicalSlope p a s k (n - 1) = μ :=
            (hS_iff (n - 1)).mp (hS_eq.symm ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have h2 : ghostClassicalSlope p a s k n = μ :=
            (hS_iff n).mp (hS_eq.symm ▸ Finset.mem_Ico.mpr ⟨by omega, hn2⟩)
          linarith
        obtain ⟨kb, hkb⟩ := not_not.mp (mt (hns.2.1 n (by omega)).mpr hnv)
        exact ⟨kb, trivial, hkb⟩
      have h_left : ∀ kb : ℕ, True → (n₁ : ℝ) ∉ nearSteinbergInterval p a s w_k kb := by
        intro kb _ hmem
        rcases hvtx₁_or with hn₁_zero | hvtx₁
        · rw [hn₁_zero, nearSteinbergInterval_eq] at hmem
          by_cases hL0 : nearSteinbergRadius p a s w_k kb = 0
          · simp [hL0] at hmem
          · simp only [hL0, ↓reduceIte, Set.mem_Ioo, Nat.cast_zero] at hmem
            have h2L := (nearSteinbergRadius_spec
              (show 1 ≤ nearSteinbergRadius p a s w_k kb by omega)).2.1
            have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs kb
            have hnew := newClassicalRank_eq p a s kb
            have hc_ge_L_r : (nearSteinbergRadius p a s w_k kb : ℝ) ≤
                (((kb : ℤ) + 1 - deltaShift p a s : ℤ) : ℝ) := by
              exact_mod_cast (show (nearSteinbergRadius p a s w_k kb : ℤ) ≤
                (kb : ℤ) + 1 - deltaShift p a s by omega)
            linarith
        · exact ((hns.2.1 n₁ ((isGhostPolygonVertex_iff _ _ _ _ _).mp hvtx₁).1).mp hvtx₁)
            ⟨kb, hmem⟩
      have h_right : ∀ kb : ℕ, True → (n₂ : ℝ) ∉ nearSteinbergInterval p a s w_k kb :=
        fun kb _ hmem ↦ ((hns.2.1 n₂ (by omega)).mp hvtx₂) ⟨kb, hmem⟩
      obtain ⟨kb, _, hL1, hlo, hhi⟩ := exists_single_nearSteinberg_covering
        (fun j ↦ (j : ℤ) + 1 - deltaShift p a s)
        (fun j ↦ nearSteinbergRadius p a s w_k j)
        (fun _ ↦ True) n₁ n₂ (by omega)
        (fun j ↦ nearSteinbergInterval p a s w_k j)
        (fun j ↦ nearSteinbergInterval_eq p a s w_k j)
        hns.2.2.1 h_cover h_left h_right
      set L : ℕ := nearSteinbergRadius p a s w_k kb
      set c : ℤ := (kb : ℤ) + 1 - deltaShift p a s
      have hsub_eq : n₂ - n₁ = 2 * L := by omega
      refine ⟨⟨L, by omega⟩, ?_⟩
      have hL_spec := nearSteinbergRadius_spec hL1
      have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s kb := hL_spec.2.1
      have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hn₁_toNat : (c - (L : ℤ)).toNat = n₁ := by omega
      have hn₂_toNat : (c + (L : ℤ)).toNat = n₂ := by omega
      set w_kb : ℚ_[p] := ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
      have hdual_hat := ghostHatFactor_singleton_duality h2L hn₁_toNat hn₂_toNat
        (hdelta_prime_neg kb (L : ℤ) (by rw [abs_of_nonneg (by positivity)]; exact h2L))
      obtain ⟨m_w, hm_w⟩ := ghostWeight_sub_two_mod_two (a := a) (s := s) hp2 kb
      by_cases hwk_eq : w_k = w_kb
      · have hL_eq_max : L = (newClassicalRank p a s kb / 2).toNat := by
          by_contra hne_max
          exact (hL_spec.2.2.2 (newClassicalRank p a s kb / 2).toNat
            (lt_of_le_of_ne hL_spec.1 hne_max) le_rfl).1 (by simpa [w_kb] using hwk_eq)
        have hnew_even : newClassicalRank p a s kb = 2 * (L : ℤ) := by
          have hnew := newClassicalRank_eq p a s kb
          have hnn : 0 ≤ newClassicalRank p a s kb := by omega
          have hL_z : (L : ℤ) = newClassicalRank p a s kb / 2 := by
            rw [hL_eq_max, Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
          omega
        have hexp0 : ∀ n' : ℕ, ((n' : ℤ) = c - (L : ℤ) ∨ (n' : ℤ) = c + (L : ℤ)) →
            ghostExp p a s n' kb = 0 := by
          intro n' hn'
          rw [ghostExp_eq]
          by_cases h0 : n' = 0
          · exact ite_eq_left h0
          · rw [ite_eq_right h0]
            have hnew := newClassicalRank_eq p a s kb
            refine ite_eq_right ?_
            dsimp [c] at hn' hnew; omega
        have hfac₁ : ghostCoeffPoly p a s n₁ = ghostHatFactor p a s n₁ {kb} := by
          rw [ghostCoeffPoly_eq_ghostHatFactor_mul hp2 (by omega) hs n₁ {kb},
            Finset.prod_singleton, hexp0 n₁ (Or.inl hlo.symm), pow_zero, mul_one]
        have hfac₂ : ghostCoeffPoly p a s n₂ = ghostHatFactor p a s n₂ {kb} := by
          rw [ghostCoeffPoly_eq_ghostHatFactor_mul hp2 (by omega) hs n₂ {kb},
            Finset.prod_singleton, hexp0 n₂ (Or.inr hhi.symm), pow_zero, mul_one]
        rw [hP₁_eq, hP₂_eq, hfac₁, hfac₂, hwk_eq, hdual_hat, hsub_eq] at htele
        push_cast at htele
        have hμ_eq : μ = ((ghostWeight p a s kb : ℝ) - 2) / 2 :=
          mul_left_cancel₀ (by positivity : (2 : ℝ) * (L : ℝ) ≠ 0) (by linarith)
        exact ⟨m_w, hμ_eq.trans hm_w⟩
      · have hinc_le : ghostDeltaIncrement p a s kb L ≤
            (padicNormAddVal p ℚ_[p] (w_k - w_kb)).untop₀ := by
          have hspec := hL_spec.2.2.1
          simpa [w_kb] using hspec.resolve_left (by simpa [w_kb] using hwk_eq)
        have hfac_eval : ∀ n' : ℕ,
            Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n') =
              Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostHatFactor p a s n' {kb}) *
                (w_k - w_kb) ^ ghostExp p a s n' kb := by
          intro n'
          rw [ghostCoeffPoly_eq_ghostHatFactor_mul hp2 (by omega) hs n' {kb},
            Finset.prod_singleton, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
          rfl
        have hhat₁_ne := left_ne_zero_of_mul (hfac_eval n₁ ▸ hev₁_ne)
        have hhat₂_ne := left_ne_zero_of_mul (hfac_eval n₂ ▸ hev₂_ne)
        have hexp_eq : ghostExp p a s n₂ kb = ghostExp p a s n₁ kb := by
          rw [← hn₂_toNat, ← hn₁_toNat]; exact ghostExp_symm_center hp2 hs h2L
        have hdiff_cancel :
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n₂))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s n₁))).untop₀ =
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k
                  (ghostHatFactor p a s n₂ {kb}))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k
                  (ghostHatFactor p a s n₁ {kb}))).untop₀ := by
          rw [hfac_eval n₂, hfac_eval n₁,
            padicNormAddVal_mul_untop₀ hhat₂_ne (pow_ne_zero _ (sub_ne_zero.mpr hwk_eq)),
            padicNormAddVal_mul_untop₀ hhat₁_ne (pow_ne_zero _ (sub_ne_zero.mpr hwk_eq)),
            hexp_eq]
          ring
        obtain ⟨M, hM⟩ := ghostHatFactor_diff_sub_eq_two_mul_int hp ha1 ha2 hs h2L {kb}
          (Finset.mem_singleton_self kb) hwk_eq
          (fun k' hk' hval ↦ hns.2.2.2.2 kb k' hk' hL1 (hinc_le.trans hval))
          (by rwa [hn₁_toNat]) (by rwa [hn₂_toNat])
        rw [hn₁_toNat, hn₂_toNat] at hM
        rw [hP₁_eq, hP₂_eq, hdiff_cancel, hsub_eq] at htele
        push_cast at htele
        have hμ_eq : μ = ((ghostWeight p a s kb : ℝ) - 2) / 2 + (M : ℝ) :=
          mul_left_cancel₀ (by positivity : (2 : ℝ) * (L : ℝ) ≠ 0) (by linarith)
        refine ⟨m_w + M, ?_⟩
        rw [hμ_eq, hm_w]; push_cast; ring
  · intro k₀ μ
    dsimp only
    set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
    set Q := ghostDeltaSeq p a s k₀
    set S_mult := (Finset.range (2 * L_max)).filter fun m ↦ TauCeti.unitSlope Q m = μ
    intro hcard
    have hne : S_mult.Nonempty := Finset.card_pos.mp (by omega)
    have hL_pos : 1 ≤ L_max := by
      obtain ⟨m, hm⟩ := hne
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
    have hnew_even : newClassicalRank p a s k₀ = 2 * (L_max : ℤ) := by
      have hnew := newClassicalRank_eq p a s k₀
      have hnn : 0 ≤ newClassicalRank p a s k₀ := by
        by_contra hneg
        have : L_max = 0 := by dsimp [L_max]; omega
        omega
      dsimp [L_max] at hL_pos ⊢; omega
    have hQ_conv : TauCeti.IsConvexSeq Q := by
      rw [show Q = TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k₀) from
        ghostDeltaSeq_eq p a s k₀]
      exact TauCeti.isConvexSeq_lowerConvexEnvelope _
    have hQ_mono : ∀ i j : ℕ, i ≤ j → j < 2 * L_max →
        TauCeti.unitSlope Q i ≤ TauCeti.unitSlope Q j :=
      fun i j hij hj ↦ unitSlope_mono_of_isConvexSeq hQ_conv (fun m hm ↦ ghostDeltaSeq_ne_top hm)
        hij hj
    set m₁ : ℕ := S_mult.min' hne
    set m₂ : ℕ := S_mult.max' hne + 1
    have hm₁_mem : m₁ ∈ S_mult := Finset.min'_mem S_mult hne
    have hm₂_prev_mem : m₂ - 1 ∈ S_mult := by simpa [m₂] using Finset.max'_mem S_mult hne
    have hm₂_le : m₂ ≤ 2 * L_max := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm₂_prev_mem).1; omega
    have hS_eq : S_mult = Finset.Ico m₁ m₂ := by
      ext m; rw [Finset.mem_Ico]
      refine ⟨fun hm ↦ ⟨Finset.min'_le S_mult m hm, Nat.lt_succ_of_le (Finset.le_max' S_mult m hm)⟩,
        fun ⟨hm1, hm2⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_antisymm
          ((Finset.mem_filter.mp hm₂_prev_mem).2 ▸ hQ_mono m (m₂ - 1) (by omega) (by omega))
          ((Finset.mem_filter.mp hm₁_mem).2 ▸ hQ_mono m₁ m hm1 (by omega))⟩⟩
    have hcard_eq : S_mult.card = m₂ - m₁ := by rw [hS_eq, Nat.card_Ico]
    have hm₁_lt_m₂ : m₁ < m₂ := by omega
    have hS_iff : ∀ m : ℕ, m < 2 * L_max → (TauCeti.unitSlope Q m = μ ↔ m₁ ≤ m ∧ m < m₂) := by
      intro m hm
      have hmem : m ∈ S_mult ↔ m₁ ≤ m ∧ m < m₂ := by rw [hS_eq, Finset.mem_Ico]
      simpa [S_mult, Finset.mem_filter, Finset.mem_range, hm] using hmem
    set ℓ₁ : ℤ := (m₁ : ℤ) - (L_max : ℤ)
    set ℓ₂ : ℤ := (m₂ : ℤ) - (L_max : ℤ)
    have hgd : ∀ m : ℕ, m ≤ 2 * L_max →
        (Q m).untop₀ = ghostDelta p a s k₀ ((m : ℤ) - (L_max : ℤ)) := by
      intro m hm; rw [ghostDelta_eq]; dsimp only
      rw [show ((L_max : ℤ) + ((m : ℤ) - (L_max : ℤ))).toNat = m by omega]
    have htele : ghostDelta p a s k₀ ℓ₂ - ghostDelta p a s k₀ ℓ₁ =
        ((m₂ - m₁ : ℕ) : ℝ) * μ := by
      rw [← hgd m₂ hm₂_le, ← hgd m₁ (by omega)]
      exact unitSlope_telescoping Q hm₁_lt_m₂.le fun j hj1 hj2 ↦
        (hS_iff j (by omega)).mpr ⟨hj1, hj2⟩
    obtain ⟨hvtx₁, hvtx₂⟩ := isGhostDeltaVertex_endpoint hL_pos hQ_mono hm₁_lt_m₂ hm₂_le hS_iff
    constructor
    · intro hcard1
      rw [show m₂ - m₁ = 1 by omega, Nat.cast_one, one_mul,
        ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx₁,
        ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx₂,
        ghostDeltaPrime_eq, ghostDeltaPrime_eq] at htele
      have hne_hat : ∀ ℓ : ℤ,
          (((∏ k' ∈ (Finset.range
              (ghostSupportBound p ((k₀ : ℤ) + 1 - deltaShift p a s + ℓ).toNat)).erase k₀,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s ((k₀ : ℤ) + 1 - deltaShift p a s + ℓ).toNat k').eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro ℓ
        have heq := eval_ghostHatFactor_ne_zero hp2
          ((k₀ : ℤ) + 1 - deltaShift p a s + ℓ).toNat (a := a) (s := s)
          (Finset.mem_singleton_self k₀)
        rwa [ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase] at heq
      obtain ⟨z₁, hz₁⟩ := padicNormAddVal_padic_eq_int (hne_hat ℓ₁)
      obtain ⟨z₂, hz₂⟩ := padicNormAddVal_padic_eq_int (hne_hat ℓ₂)
      rw [hz₁, hz₂] at htele
      have hm2_eq : (m₂ : ℝ) = (m₁ : ℝ) + 1 := by exact_mod_cast (show m₂ = m₁ + 1 by omega)
      refine ⟨z₂ - z₁, ?_⟩
      push_cast at htele ⊢
      rw [hm2_eq] at htele
      linarith
    · intro hcard2
      have hpos_case : ∀ (μ' : ℝ) (ma mb : ℕ),
          L_max ≤ ma → ma + 2 ≤ mb → mb ≤ 2 * L_max →
          (∀ m : ℕ, m < 2 * L_max → (TauCeti.unitSlope Q m = μ' ↔ ma ≤ m ∧ m < mb)) →
          Even (mb - ma) ∧ ∃ m : ℤ, μ' = (m : ℝ) := by
        intro μ' ma mb hma_ge hgap hmb_le hiff'
        set ℓa : ℤ := (ma : ℤ) - (L_max : ℤ)
        set ℓb : ℤ := (mb : ℤ) - (L_max : ℤ)
        set c₀ : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
        have hur₀_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k₀
        have hc₀_ge : (L_max : ℤ) ≤ c₀ := by
          have := newClassicalRank_eq p a s k₀; dsimp [c₀] at this ⊢; omega
        set n₁ : ℕ := (c₀ + ℓa).toNat
        set n₂ : ℕ := (c₀ + ℓb).toNat
        have hn₁_z : (n₁ : ℤ) = c₀ + ℓa := Int.toNat_of_nonneg (by dsimp [ℓa]; omega)
        have hn₂_z : (n₂ : ℤ) = c₀ + ℓb := Int.toNat_of_nonneg (by dsimp [ℓb]; omega)
        set w_k₀ : ℚ_[p] := ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p])
        have hns₀ := hns_qp (hqp_lt1 (ghostWeight p a s k₀ : ℤ))
        obtain ⟨hvtx_a', hvtx_b'⟩ := isGhostDeltaVertex_endpoint hL_pos hQ_mono (by omega) hmb_le
          hiff'
        have h_cover : ∀ n : ℕ, n₁ < n → n < n₂ →
            ∃ k₁ : ℕ, k₀ < k₁ ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_k₀ k₁ := by
          intro n hn1 hn2
          set ℓ : ℕ := ((n : ℤ) - c₀).toNat
          have hℓ_z : (ℓ : ℤ) = (n : ℤ) - c₀ := Int.toNat_of_nonneg (by dsimp [ℓa] at hn₁_z; omega)
          have hℓ_lt : ℓ < L_max := by dsimp [ℓb] at hn₂_z; omega
          have hnv : ¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) := by
            intro hvtx
            rcases (isGhostDeltaVertex_iff p a s k₀ (ℓ : ℤ)).mp hvtx with hend | ⟨_, hlt⟩
            · rw [abs_of_nonneg (by positivity)] at hend; omega
            · set m : ℕ := ((L_max : ℤ) + (ℓ : ℤ)).toNat
              have hm_eq : m = L_max + ℓ := by dsimp [m]; omega
              have h1 := (hiff' (m - 1) (by omega)).mpr
                ⟨by dsimp [ℓa] at hn₁_z; omega, by dsimp [ℓb] at hn₂_z; omega⟩
              have h2 := (hiff' m (by omega)).mpr
                ⟨by dsimp [ℓa] at hn₁_z; omega, by dsimp [ℓb] at hn₂_z; omega⟩
              change TauCeti.unitSlope Q (m - 1) < TauCeti.unitSlope Q m at hlt
              linarith
          obtain ⟨k₁, hk₁, hmem⟩ := (hns₀.2.2.2.1 k₀ ℓ hℓ_lt).1.mp hnv
          have hcast : (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (show (k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) = (n : ℤ) by
              dsimp [c₀] at hℓ_z; omega)
          rw [hcast] at hmem
          exact ⟨k₁, hk₁, hmem⟩
        have h_left : ∀ k₁ : ℕ, k₀ < k₁ → (n₁ : ℝ) ∉ nearSteinbergInterval p a s w_k₀ k₁ := by
          intro k₁ hk₁ hmem
          set ℓa_n : ℕ := ma - L_max
          have hℓa_lt : ℓa_n < L_max := by omega
          have hvtx_a : IsGhostDeltaVertex p a s k₀ (ℓa_n : ℤ) := by
            rwa [show (ℓa_n : ℤ) = (ma : ℤ) - (L_max : ℤ) by dsimp [ℓa_n]; omega]
          have hcast : (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓa_n : ℤ) : ℤ) : ℝ) = (n₁ : ℝ) := by
            exact_mod_cast (show (k₀ : ℤ) + 1 - deltaShift p a s + (ℓa_n : ℤ) = (n₁ : ℤ) by
              dsimp [c₀, ℓa, ℓa_n] at hn₁_z ⊢; omega)
          exact ((hns₀.2.2.2.1 k₀ ℓa_n hℓa_lt).1.mpr ⟨k₁, hk₁, hcast.symm ▸ hmem⟩) hvtx_a
        have h_right : ∀ k₁ : ℕ, k₀ < k₁ → (n₂ : ℝ) ∉ nearSteinbergInterval p a s w_k₀ k₁ := by
          intro k₁ hk₁ hmem
          by_cases htop : mb = 2 * L_max
          · rw [nearSteinbergInterval_eq] at hmem
            by_cases hL0 : nearSteinbergRadius p a s w_k₀ k₁ = 0
            · simp [hL0] at hmem
            · simp only [hL0, ↓reduceIte, Set.mem_Ioo] at hmem
              have hL1 : 1 ≤ nearSteinbergRadius p a s w_k₀ k₁ := by omega
              have hwk_ne : w_k₀ ≠
                  ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) :=
                sub_ne_zero.mp (ghostWeight_point_sub_ne_zero hp2_ne a s hk₁.ne)
              have hinc : ghostDeltaIncrement p a s k₁ (nearSteinbergRadius p a s w_k₀ k₁) ≤
                  (padicNormAddVal p ℚ_[p]
                    (w_k₀ - ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) :
                      ℚ_[p]))).untop₀ := by
                have hspec := (nearSteinbergRadius_spec hL1).2.2.1
                simpa using hspec.resolve_left (by simpa using hwk_ne)
              have hexcl := (hns₀.1 k₁ k₀ hk₁.ne hL1 hinc).2.2
              have hn₂_eq : (n₂ : ℤ) =
                  2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k₀ := by
                have := newClassicalRank_eq p a s k₀
                dsimp [c₀, ℓb] at hn₂_z this ⊢; omega
              rw [← hn₂_eq] at hexcl
              have hmem_z : |(n₂ : ℤ) - ((k₁ : ℤ) + 1 - deltaShift p a s)| <
                  (nearSteinbergRadius p a s w_k₀ k₁ : ℤ) := by
                have hlo_z : ((k₁ : ℤ) + 1 - deltaShift p a s) -
                    (nearSteinbergRadius p a s w_k₀ k₁ : ℤ) < (n₂ : ℤ) := by
                  exact_mod_cast (by push_cast at hmem ⊢; linarith :
                    ((((k₁ : ℤ) + 1 - deltaShift p a s) -
                      (nearSteinbergRadius p a s w_k₀ k₁ : ℤ) : ℤ) : ℝ) < (n₂ : ℝ))
                have hhi_z : (n₂ : ℤ) < ((k₁ : ℤ) + 1 - deltaShift p a s) +
                    (nearSteinbergRadius p a s w_k₀ k₁ : ℤ) := by
                  exact_mod_cast (by push_cast at hmem ⊢; linarith :
                    (n₂ : ℝ) < ((((k₁ : ℤ) + 1 - deltaShift p a s) +
                      (nearSteinbergRadius p a s w_k₀ k₁ : ℤ) : ℤ) : ℝ))
                exact abs_lt.mpr ⟨by omega, by omega⟩
              linarith
          · set ℓb_n : ℕ := mb - L_max
            have hℓb_lt : ℓb_n < L_max := by omega
            have hvtx_b : IsGhostDeltaVertex p a s k₀ (ℓb_n : ℤ) := by
              rwa [show (ℓb_n : ℤ) = (mb : ℤ) - (L_max : ℤ) by dsimp [ℓb_n]; omega]
            have hcast : (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓb_n : ℤ) : ℤ) : ℝ) = (n₂ : ℝ) := by
              exact_mod_cast (show (k₀ : ℤ) + 1 - deltaShift p a s + (ℓb_n : ℤ) = (n₂ : ℤ) by
                dsimp [c₀, ℓb, ℓb_n] at hn₂_z ⊢; omega)
            exact ((hns₀.2.2.2.1 k₀ ℓb_n hℓb_lt).1.mpr ⟨k₁, hk₁, hcast.symm ▸ hmem⟩) hvtx_b
        obtain ⟨k₁, hk₁, hL1, hlo, hhi⟩ := exists_single_nearSteinberg_covering
          (fun j ↦ (j : ℤ) + 1 - deltaShift p a s)
          (fun j ↦ nearSteinbergRadius p a s w_k₀ j)
          (fun j ↦ k₀ < j) n₁ n₂ (by dsimp [ℓa, ℓb] at hn₁_z hn₂_z; omega)
          (fun j ↦ nearSteinbergInterval p a s w_k₀ j)
          (fun j ↦ nearSteinbergInterval_eq p a s w_k₀ j)
          hns₀.2.2.1 h_cover h_left h_right
        set L₁ : ℕ := nearSteinbergRadius p a s w_k₀ k₁
        set c₁ : ℤ := (k₁ : ℤ) + 1 - deltaShift p a s
        have hsub_eq : mb - ma = 2 * L₁ := by dsimp [ℓa, ℓb] at hn₁_z hn₂_z; omega
        refine ⟨⟨L₁, by omega⟩, ?_⟩
        have h2L₁ : 2 * (L₁ : ℤ) ≤ newClassicalRank p a s k₁ :=
          (nearSteinbergRadius_spec hL1).2.1
        have hL₁_pos_r : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL1
        have hn₁_toNat : (c₁ - (L₁ : ℤ)).toNat = n₁ := by omega
        have hn₂_toNat : (c₁ + (L₁ : ℤ)).toNat = n₂ := by omega
        set w_k₁ : ℚ_[p] := ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p])
        have hwk_ne : w_k₀ ≠ w_k₁ :=
          sub_ne_zero.mp (ghostWeight_point_sub_ne_zero hp2_ne a s hk₁.ne)
        have hinc₁ : ghostDeltaIncrement p a s k₁ L₁ ≤
            (padicNormAddVal p ℚ_[p] (w_k₀ - w_k₁)).untop₀ := by
          have hspec := (nearSteinbergRadius_spec hL1).2.2.1
          simpa [w_k₁] using hspec.resolve_left (by simpa [w_k₁] using hwk_ne)
        have htele' : ghostDeltaPrime p a s k₀ ℓb - ghostDeltaPrime p a s k₀ ℓa =
            ((2 * L₁ : ℕ) : ℝ) * μ' := by
          rw [← ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_b',
            ← ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_a',
            ← hgd mb hmb_le, ← hgd ma (by omega), ← hsub_eq]
          exact unitSlope_telescoping Q (by omega) fun j hj1 hj2 ↦
            (hiff' j (by omega)).mpr ⟨hj1, hj2⟩
        have hdual_k₁ := ghostHatFactor_singleton_duality h2L₁ hn₁_toNat hn₂_toNat
          (hdelta_prime_neg k₁ (L₁ : ℤ) (by rw [abs_of_nonneg (by positivity)]; exact h2L₁))
        have hne_pair_k₀ : ∀ n', Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
            (ghostHatFactor p a s n' {k₀, k₁}) ≠ 0 := fun n' ↦ by
          dsimp [w_k₀]; rw [eval₂_ghostHatFactor_eq_eval]
          exact eval_ghostHatFactor_ne_zero hp2 n' (Finset.mem_insert_self k₀ {k₁})
        have hne_pair_k₁ : ∀ n', Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
            (ghostHatFactor p a s n' {k₀, k₁}) ≠ 0 := fun n' ↦ by
          dsimp [w_k₁]; rw [eval₂_ghostHatFactor_eq_eval]
          exact eval_ghostHatFactor_ne_zero hp2 n'
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self k₁))
        have hhat_k₀_diff :
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
                  (ghostHatFactor p a s n₂ {k₀}))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
                  (ghostHatFactor p a s n₁ {k₀}))).untop₀ =
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
                  (ghostHatFactor p a s n₂ {k₀, k₁}))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
                  (ghostHatFactor p a s n₁ {k₀, k₁}))).untop₀ := by
          have hf₂ := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n₂
            k₀ k₁ hk₁.ne'
          have hf₁ := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n₁
            k₀ k₁ hk₁.ne'
          have hexp_eq : ghostExp p a s n₂ k₁ = ghostExp p a s n₁ k₁ := by
            rw [← hn₂_toNat, ← hn₁_toNat]; exact ghostExp_symm_center hp2 hs h2L₁
          have hlin_f : ∀ n', Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀
              ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k₁ : ℤ))) ^
                ghostExp p a s n' k₁) = (w_k₀ - w_k₁) ^ ghostExp p a s n' k₁ := fun n' ↦ by
            simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
              Polynomial.eval₂_C, w_k₁]
          rw [hf₂, hf₁, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hlin_f n₂, hlin_f n₁,
            padicNormAddVal_mul_untop₀ (pow_ne_zero _ (sub_ne_zero.mpr hwk_ne)) (hne_pair_k₀ n₂),
            padicNormAddVal_mul_untop₀ (pow_ne_zero _ (sub_ne_zero.mpr hwk_ne)) (hne_pair_k₀ n₁),
            hexp_eq]
          ring
        obtain ⟨u₀, v₀, hu₀⟩ := hns₀.2.2.2.2 k₁ k₀ hk₁.ne hL1 hinc₁
        obtain ⟨m₀₁, hm₀₁⟩ := padicNormAddVal_padic_eq_int (sub_ne_zero.mpr hwk_ne.symm)
        have hhat_k₁_diff :
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
                  (ghostHatFactor p a s n₂ {k₁}))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
                  (ghostHatFactor p a s n₁ {k₁}))).untop₀ =
            (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
                  (ghostHatFactor p a s n₂ {k₀, k₁}))).untop₀ -
              (padicNormAddVal p ℚ_[p]
                (Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
                  (ghostHatFactor p a s n₁ {k₀, k₁}))).untop₀ +
              2 * (L₁ : ℝ) * ((u₀ * m₀₁ : ℤ) : ℝ) := by
          have hf₂ := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n₂
            k₁ k₀ hk₁.ne
          have hf₁ := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n₁
            k₁ k₀ hk₁.ne
          have hpair_comm : ({k₁, k₀} : Finset ℕ) = {k₀, k₁} := Finset.pair_comm k₁ k₀
          have hlin_f : ∀ n', Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₁
              ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k₀ : ℤ))) ^
                ghostExp p a s n' k₀) = (w_k₁ - w_k₀) ^ ghostExp p a s n' k₀ := fun n' ↦ by
            simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
              Polynomial.eval₂_C, w_k₀]
          rw [hf₂, hf₁, hpair_comm, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hlin_f n₂,
            hlin_f n₁,
            padicNormAddVal_mul_untop₀ (pow_ne_zero _ (sub_ne_zero.mpr hwk_ne.symm))
              (hne_pair_k₁ n₂),
            padicNormAddVal_mul_untop₀ (pow_ne_zero _ (sub_ne_zero.mpr hwk_ne.symm))
              (hne_pair_k₁ n₁),
            padicNormAddVal_pow_untop₀_qp (sub_ne_zero.mpr hwk_ne.symm),
            padicNormAddVal_pow_untop₀_qp (sub_ne_zero.mpr hwk_ne.symm), hm₀₁]
          have h1 := hu₀ n₁ (by
            have : (n₁ : ℤ) - c₁ = -(L₁ : ℤ) := by dsimp [c₁]; omega
            rw [this, abs_neg, abs_of_nonneg (by positivity)])
          have h2 := hu₀ n₂ (by
            have : (n₂ : ℤ) - c₁ = (L₁ : ℤ) := by dsimp [c₁]; omega
            rw [this, abs_of_nonneg (by positivity)])
          have hdiff_exp : (ghostExp p a s n₂ k₀ : ℝ) - (ghostExp p a s n₁ k₀ : ℝ) =
              2 * (L₁ : ℝ) * (u₀ : ℝ) := by
            have hz : (ghostExp p a s n₂ k₀ : ℤ) - (ghostExp p a s n₁ k₀ : ℤ) =
                2 * (L₁ : ℤ) * u₀ := by
              have hdiff_n : (n₂ : ℤ) - (n₁ : ℤ) = 2 * (L₁ : ℤ) := by omega
              calc
                (ghostExp p a s n₂ k₀ : ℤ) - (ghostExp p a s n₁ k₀ : ℤ)
                    = u₀ * ((n₂ : ℤ) - (n₁ : ℤ)) := by rw [h1, h2]; ring
                _ = 2 * (L₁ : ℤ) * u₀ := by rw [hdiff_n]; ring
            exact_mod_cast hz
          push_cast
          have hmul : (ghostExp p a s n₂ k₀ : ℝ) * (m₀₁ : ℝ) -
              (ghostExp p a s n₁ k₀ : ℝ) * (m₀₁ : ℝ) =
              2 * (L₁ : ℝ) * ((u₀ : ℝ) * (m₀₁ : ℝ)) := by
            calc
              (ghostExp p a s n₂ k₀ : ℝ) * (m₀₁ : ℝ) - (ghostExp p a s n₁ k₀ : ℝ) * (m₀₁ : ℝ)
                  = ((ghostExp p a s n₂ k₀ : ℝ) - (ghostExp p a s n₁ k₀ : ℝ)) * (m₀₁ : ℝ) := by ring
              _ = 2 * (L₁ : ℝ) * ((u₀ : ℝ) * (m₀₁ : ℝ)) := by rw [hdiff_exp]; ring
          linarith
        obtain ⟨M, hM⟩ := ghostHatFactor_diff_sub_eq_two_mul_int hp ha1 ha2 hs h2L₁ {k₀, k₁}
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self k₁)) hwk_ne
          (fun k' hk' hval ↦ hns₀.2.2.2.2 k₁ k' hk' hL1 (hinc₁.trans hval))
          (by rw [hn₁_toNat]; exact hne_pair_k₀ n₁) (by rw [hn₂_toNat]; exact hne_pair_k₀ n₂)
        rw [hn₁_toNat, hn₂_toNat] at hM
        rw [ghostDeltaPrime_eq, ghostDeltaPrime_eq] at htele'
        have hrew_k₀ : ∀ n' : ℕ,
            (((∏ k' ∈ (Finset.range (ghostSupportBound p n')).erase k₀,
              (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
                ghostExp p a s n' k').eval
              (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) =
            Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k₀ (ghostHatFactor p a s n' {k₀}) := by
          intro n'
          dsimp [w_k₀]
          rw [eval₂_ghostHatFactor_eq_eval, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
        change (padicNormAddVal p ℚ_[p] _).untop₀ - _ - ((padicNormAddVal p ℚ_[p] _).untop₀ - _) = _
          at htele'
        have hidx_a : ((k₀ : ℤ) + 1 - deltaShift p a s + ℓa).toNat = n₁ := rfl
        have hidx_b : ((k₀ : ℤ) + 1 - deltaShift p a s + ℓb).toNat = n₂ := rfl
        rw [hidx_a, hidx_b, hrew_k₀ n₁, hrew_k₀ n₂] at htele'
        have hℓ_diff : (ℓb : ℝ) - (ℓa : ℝ) = 2 * (L₁ : ℝ) := by
          exact_mod_cast (show ℓb - ℓa = 2 * (L₁ : ℤ) by dsimp [ℓa, ℓb]; omega)
        set q_half : ℕ := (p - 1) / 2
        have hgw_diff : (ghostWeight p a s k₁ : ℝ) - (ghostWeight p a s k₀ : ℝ) =
            2 * (q_half : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ)) := by
          have hodd : p % 2 = 1 := by
            rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
            · omega
            · exact h
          have hp1_r : ((p - 1 : ℕ) : ℝ) = 2 * (q_half : ℝ) := by
            exact_mod_cast (show p - 1 = 2 * q_half by dsimp [q_half]; omega)
          rw [ghostWeight_eq, ghostWeight_eq]
          push_cast; rw [hp1_r]; ring
        refine ⟨(q_half : ℤ) * ((k₁ : ℤ) - (k₀ : ℤ)) + M - u₀ * m₀₁, ?_⟩
        apply mul_left_cancel₀ (by positivity : (2 : ℝ) * (L₁ : ℝ) ≠ 0)
        dsimp only at hdual_k₁ hM
        dsimp only [w_k₀, w_k₁] at hdual_k₁ hM hhat_k₀_diff hhat_k₁_diff htele'
        have hcomb :
            ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓb : ℝ) -
              ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓa : ℝ) =
            ((ghostWeight p a s k₀ : ℝ) - 2) * (L₁ : ℝ) := by
          have : ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓb : ℝ) -
              ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓa : ℝ) =
              ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * ((ℓb : ℝ) - (ℓa : ℝ)) := by ring
          rw [this, hℓ_diff]; ring
        have hdiff_gw :
            ((ghostWeight p a s k₁ : ℝ) - 2) * (L₁ : ℝ) -
              ((ghostWeight p a s k₀ : ℝ) - 2) * (L₁ : ℝ) =
            2 * (L₁ : ℝ) * ((q_half : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ))) := by
          have : ((ghostWeight p a s k₁ : ℝ) - 2) * (L₁ : ℝ) -
              ((ghostWeight p a s k₀ : ℝ) - 2) * (L₁ : ℝ) =
              ((ghostWeight p a s k₁ : ℝ) - (ghostWeight p a s k₀ : ℝ)) * (L₁ : ℝ) := by ring
          rw [this, hgw_diff]; ring
        push_cast at htele' hhat_k₁_diff hcomb ⊢
        have hrhs_exp :
            2 * (L₁ : ℝ) *
              ((q_half : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ)) + (M : ℝ) - (u₀ : ℝ) * (m₀₁ : ℝ)) =
            2 * (L₁ : ℝ) * ((q_half : ℝ) * ((k₁ : ℝ) - (k₀ : ℝ))) +
              2 * (L₁ : ℝ) * (M : ℝ) - 2 * (L₁ : ℝ) * ((u₀ : ℝ) * (m₀₁ : ℝ)) := by ring
        linarith
      by_cases hge0 : L_max ≤ m₁
      · rw [hcard_eq]
        exact hpos_case μ m₁ m₂ hge0 (by omega) hm₂_le hS_iff
      · by_cases hle0 : m₂ ≤ L_max
        · set ma' : ℕ := 2 * L_max - m₂
          set mb' : ℕ := 2 * L_max - m₁
          have hcard' : mb' - ma' = S_mult.card := by dsimp [ma', mb']; omega
          have hiff_neg : ∀ m : ℕ, m < 2 * L_max →
              (TauCeti.unitSlope Q m = -μ ↔ ma' ≤ m ∧ m < mb') := by
            intro m hm
            have hrefl := ghostDelta_unitSlope_reflect k₀ (hdelta_neg k₀) (m := 2 * L_max - 1 - m)
              (by omega)
            have hinv : 2 * L_max - 1 - (2 * L_max - 1 - m) = m := by omega
            change TauCeti.unitSlope Q (2 * L_max - 1 - (2 * L_max - 1 - m)) =
              -TauCeti.unitSlope Q (2 * L_max - 1 - m) at hrefl
            rw [hinv] at hrefl
            have hmem := hS_iff (2 * L_max - 1 - m) (by omega)
            constructor
            · intro hμ
              have h2 := hmem.mp (by linarith)
              dsimp [ma', mb']; omega
            · intro h2
              have h1 := hmem.mpr (by dsimp [ma', mb'] at h2; omega)
              linarith
          obtain ⟨heven', m', hm'⟩ := hpos_case (-μ) ma' mb' (by dsimp [ma']; omega)
            (by dsimp [ma', mb']; omega) (by dsimp [mb']; omega) hiff_neg
          refine ⟨hcard' ▸ heven', -m', ?_⟩
          push_cast; linarith
        · have hL_in : L_max ∈ S_mult := hS_eq.symm ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hL_prev_in : L_max - 1 ∈ S_mult :=
            hS_eq.symm ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hμ_L := (Finset.mem_filter.mp hL_in).2
          have hμ_prev := (Finset.mem_filter.mp hL_prev_in).2
          have hrefl0 := ghostDelta_unitSlope_reflect k₀ (hdelta_neg k₀) (m := L_max) (by omega)
          change TauCeti.unitSlope Q (2 * L_max - 1 - L_max) = -TauCeti.unitSlope Q L_max at hrefl0
          rw [show 2 * L_max - 1 - L_max = L_max - 1 by omega] at hrefl0
          have hμ0 : μ = 0 := by linarith
          have hrefl_m₁ := ghostDelta_unitSlope_reflect k₀ (hdelta_neg k₀) (m := m₁) (by omega)
          change TauCeti.unitSlope Q (2 * L_max - 1 - m₁) = -TauCeti.unitSlope Q m₁ at hrefl_m₁
          have hm₁_refl_in : 2 * L_max - 1 - m₁ ∈ S_mult :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
              have := (Finset.mem_filter.mp hm₁_mem).2; linarith⟩
          have hrefl_m₂ := ghostDelta_unitSlope_reflect k₀ (hdelta_neg k₀) (m := m₂ - 1) (by omega)
          change TauCeti.unitSlope Q (2 * L_max - 1 - (m₂ - 1)) =
            -TauCeti.unitSlope Q (m₂ - 1) at hrefl_m₂
          have hm₂_refl_in : 2 * L_max - 1 - (m₂ - 1) ∈ S_mult :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
              have := (Finset.mem_filter.mp hm₂_prev_mem).2; linarith⟩
          rw [hS_eq, Finset.mem_Ico] at hm₁_refl_in hm₂_refl_in
          have hsum_eq : m₁ + m₂ = 2 * L_max := by omega
          refine ⟨⟨m₂ - L_max, by omega⟩, 0, by simp [hμ0]⟩

end PaperLib.ModularForm.GhostSeries
