/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostShiftingToolbox

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Chord Bounds and Maximal Near-Steinberg Intervals

This module establishes the convex-envelope chord inequalities, reflection symmetry of vertices on
`\underline{Δ}_k`, maximal-radius near-Steinberg interval selection, and the strict quadratic
slope-increment dominance required in Case B of the Hermite–Lagrange summand analysis.

## Main declarations

* `ModularForm.GhostSeries.lowerConvexEnvelope_le_chord`
* `ModularForm.GhostSeries.chord_le_of_affine_diff`
* `ModularForm.GhostSeries.isGhostDeltaVertex_iff_natAbs`
* `ModularForm.GhostSeries.exists_max_nearSteinberg_endpoints`
* `ModularForm.GhostSeries.exists_max_nearSteinberg_delta_chord`
* `ModularForm.GhostSeries.caseB_strict_when_val_le`
-/

public section

open scoped BigOperators

namespace ModularForm.GhostSeries

/-- Chord upper bound on `TauCeti.lowerConvexEnvelope a` at any interior point `n_minus < n <
n_plus` between two finite points of an admissible sequence `a`. -/
theorem lowerConvexEnvelope_le_chord {a : ℕ → WithTop ℝ} (ha : TauCeti.IsAdmissible a)
    {n_minus n n_plus : ℕ} (hlt1 : n_minus < n) (hlt2 : n < n_plus)
    (hm_ne : a n_minus ≠ ⊤) (hp_ne : a n_plus ≠ ⊤) :
    TauCeti.lowerConvexEnvelope a n ≤
      (((((n - n_minus : ℕ) : ℝ) * (a n_plus).untop₀ +
          ((n_plus - n : ℕ) : ℝ) * (a n_minus).untop₀) /
        ((n_plus - n_minus : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
  have hh_conv := TauCeti.isConvexSeq_lowerConvexEnvelope a
  have hh_le := TauCeti.lowerConvexEnvelope_le ha
  have hhm_ne : TauCeti.lowerConvexEnvelope a n_minus ≠ ⊤ :=
    ne_top_of_le_ne_top hm_ne (hh_le n_minus)
  have hhp_ne : TauCeti.lowerConvexEnvelope a n_plus ≠ ⊤ :=
    ne_top_of_le_ne_top hp_ne (hh_le n_plus)
  have hh_ne : TauCeti.lowerConvexEnvelope a n ≠ ⊤ :=
    hh_conv.ne_top_of_le_of_le hhm_ne hhp_ne hlt1.le hlt2.le
  rw [← WithTop.coe_untop₀_of_ne_top hh_ne, WithTop.coe_le_coe]
  have hhm_le : (TauCeti.lowerConvexEnvelope a n_minus).untop₀ ≤ (a n_minus).untop₀ :=
    WithTop.untop₀_le_untop₀ hm_ne (hh_le n_minus)
  have hhp_le : (TauCeti.lowerConvexEnvelope a n_plus).untop₀ ≤ (a n_plus).untop₀ :=
    WithTop.untop₀_le_untop₀ hp_ne (hh_le n_plus)
  have hedge_ne : TauCeti.lowerConvexEnvelope a (n - 1 + 1) ≠ ⊤ := by
    rwa [show n - 1 + 1 = n by omega]
  have hedge_prev : TauCeti.lowerConvexEnvelope a (n - 1) ≠ ⊤ :=
    hh_conv.ne_top_of_le_of_le hhm_ne hh_ne (by omega) (by omega)
  have hsec1 := hh_conv.sub_le_mul_slope hhm_ne hedge_ne hlt1.le (by omega)
  have hsec2 := hh_conv.mul_slope_le_sub hhp_ne hedge_prev hlt2.le (by omega)
  set d1 : ℝ := ((n - n_minus : ℕ) : ℝ)
  set d2 : ℝ := ((n_plus - n : ℕ) : ℝ)
  have hd1_pos : 0 < d1 := by dsimp [d1]; exact_mod_cast Nat.sub_pos_of_lt hlt1
  have hd2_pos : 0 < d2 := by dsimp [d2]; exact_mod_cast Nat.sub_pos_of_lt hlt2
  have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) = d1 + d2 := by
    dsimp [d1, d2]
    exact_mod_cast (by omega : n_plus - n_minus = (n - n_minus) + (n_plus - n))
  rw [le_div_iff₀ (by linarith), hd_sum]
  have hcomb : (d1 + d2) * (TauCeti.lowerConvexEnvelope a n).untop₀ ≤
      d1 * (TauCeti.lowerConvexEnvelope a n_plus).untop₀ +
        d2 * (TauCeti.lowerConvexEnvelope a n_minus).untop₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsec1 hd2_pos.le
    have h2 := mul_le_mul_of_nonneg_left hsec2 hd1_pos.le
    linarith
  have hmono := add_le_add (mul_le_mul_of_nonneg_left hhp_le hd1_pos.le)
    (mul_le_mul_of_nonneg_left hhm_le hd2_pos.le)
  linarith

/-- Chord dominance is preserved under adding an affine-linear function `m ↦ u * m + v` to the
ordinate values at `{n_minus, n, n_plus}`. -/
theorem chord_le_of_affine_diff {n_minus n n_plus : ℕ} (hlt1 : n_minus < n)
    (hlt2 : n < n_plus) {P_val R_m R_p P'_val R'_m R'_p u v : ℝ}
    (hP : P_val - P'_val = u * (n : ℝ) + v)
    (hRm : R_m - R'_m = u * (n_minus : ℝ) + v)
    (hRp : R_p - R'_p = u * (n_plus : ℝ) + v)
    (hle : (((n - n_minus : ℕ) : ℝ) * R'_p + ((n_plus - n : ℕ) : ℝ) * R'_m) /
        ((n_plus - n_minus : ℕ) : ℝ) ≤ P'_val) :
    (((n - n_minus : ℕ) : ℝ) * R_p + ((n_plus - n : ℕ) : ℝ) * R_m) /
        ((n_plus - n_minus : ℕ) : ℝ) ≤ P_val := by
  have hd1 : ((n - n_minus : ℕ) : ℝ) = (n : ℝ) - (n_minus : ℝ) := Nat.cast_sub hlt1.le
  have hd2 : ((n_plus - n : ℕ) : ℝ) = (n_plus : ℝ) - (n : ℝ) := Nat.cast_sub hlt2.le
  have hd : ((n_plus - n_minus : ℕ) : ℝ) = (n_plus : ℝ) - (n_minus : ℝ) :=
    Nat.cast_sub (hlt1.trans hlt2).le
  have hd_pos : 0 < (n_plus : ℝ) - (n_minus : ℝ) := by
    exact_mod_cast Int.sub_pos_of_lt (by omega : (n_minus : ℤ) < (n_plus : ℤ))
  rw [hd1, hd2, hd, div_le_iff₀ hd_pos] at hle ⊢
  have hRm' : R_m = R'_m + u * (n_minus : ℝ) + v := by linarith
  have hRp' : R_p = R'_p + u * (n_plus : ℝ) + v := by linarith
  have hP' : P_val = P'_val + u * (n : ℝ) + v := by linarith
  rw [hRm', hRp', hP']
  nlinarith

private lemma nearSteinbergRadius_spec_aux {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    let L := nearSteinbergRadius p a s w_star k_bullet
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    L ≤ L_max ∧
      2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
      (w_star = w_k ∨
        ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀) ∧
      (∀ r : ℕ, L < r → r ≤ L_max →
        w_star ≠ w_k ∧
          (padicNormAddVal p K (w_star - w_k)).untop₀ <
            ghostDeltaIncrement p a s k_bullet r) := by
  classical
  intro L L_max w_k
  let P_pred : ℕ → Prop := fun r ↦
    w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet r ≤ (padicNormAddVal p K (w_star - w_k)).untop₀
  let S := (Finset.Icc 1 L_max).filter P_pred
  have hL_sup : nearSteinbergRadius p a s w_star k_bullet = S.sup id := by
    rw [nearSteinbergRadius_eq]; dsimp only
    congr 1; ext r; simp only [S, P_pred, w_k, @Finset.mem_filter]; rfl
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : nearSteinbergRadius p a s w_star k_bullet = 0 := by rw [hL_sup, hemp]; rfl
    omega
  obtain ⟨r_max, hr_mem, hr_eq⟩ := S.exists_mem_eq_sup hS_ne id
  have hL_eq_rm : L = r_max := by dsimp [L, id] at hr_eq ⊢; rw [hL_sup, hr_eq]
  have hL_mem : L ∈ S := hL_eq_rm ▸ hr_mem
  obtain ⟨hL_icc, hL_pred⟩ := (Finset.mem_filter.mp hL_mem).imp Finset.mem_Icc.mp id
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet
    have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
      by_contra hneg
      have h0 : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_icc; omega
  refine ⟨hL_icc.2, h2L, hL_pred, fun r hr_gt hr_le ↦ ?_⟩
  have hr_not_S : r ∉ S := by
    intro hmem
    have hle : id r ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [id] at hle
    rw [← hL_sup] at hle
    dsimp [L] at hr_gt; omega
  have hr_icc : r ∈ Finset.Icc 1 L_max := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
  have hnot_P : ¬ P_pred r := fun hp ↦ hr_not_S (Finset.mem_filter.mpr ⟨hr_icc, hp⟩)
  dsimp [P_pred] at hnot_P
  push Not at hnot_P
  exact hnot_P

private lemma padicNormAddVal_weight_sub_eq_factorization {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 7 ≤ p) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
      (((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp2_ne : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  set diff_nat : ℕ := Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))
  have hdiff_pos : 1 ≤ diff_nat := Int.natAbs_pos.mpr (by omega)
  set v : ℕ := diff_nat.factorization p
  have hw_norm :
      ‖((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])‖ =
        (p : ℝ) ^ (- ((v + 1 : ℕ) : ℤ)) := by
    rw [norm_weightPoint_sub_eq hp2_ne]
    have hgw_sub : (ghostWeight p a s k₁ : ℤ) - (ghostWeight p a s k₂ : ℤ) =
        ((p - 1 : ℕ) : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rw [ghostWeight_eq, ghostWeight_eq]; push_cast; ring
    have hp1_unit : ‖(((p - 1 : ℕ) : ℤ) : ℚ_[p])‖ = 1 := by
      have hndvd : ¬ (p ∣ (p - 1)) := fun hdvd ↦ by
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne_qp : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Int.cast_natCast, Padic.norm_eq_zpow_neg_valuation hne_qp, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime, Nat.factorization_eq_zero_of_not_dvd hndvd]
      simp
    have hdiff_norm : ‖(((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (- (v : ℤ)) := by
      have habs_norm : ‖(((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p])‖ = ‖(diff_nat : ℚ_[p])‖ := by
        rcases Int.natAbs_eq ((k₁ : ℤ) - (k₂ : ℤ)) with heq | heq
        · have heq' : (k₁ : ℤ) - (k₂ : ℤ) = (diff_nat : ℤ) := heq
          rw [heq', Int.cast_natCast]
        · have heq' : (k₁ : ℤ) - (k₂ : ℤ) = - (diff_nat : ℤ) := heq
          rw [heq', Int.cast_neg, norm_neg, Int.cast_natCast]
      have hdn_ne : (diff_nat : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [habs_norm, Padic.norm_eq_zpow_neg_valuation hdn_ne, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime]
    rw [hgw_sub, Int.cast_mul, norm_mul, hp1_unit, one_mul, hdiff_norm, ← zpow_neg_one,
      ← zpow_add₀ hp_pos_r.ne']
    congr 1; push_cast; ring
  have hw_sub_ne :
      ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith [zpow_pos hp_pos_r (- ((v + 1 : ℕ) : ℤ))]
  rw [padicNormAddVal_apply_of_ne_zero hw_sub_ne, WithTop.untop₀_coe, hw_norm, Real.log_zpow]
  push_cast
  field_simp [hlogp.ne']

private lemma unramifiedClassicalRank_nonneg_aux {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (k_bullet : ℕ) : 0 ≤ unramifiedClassicalRank p a s k_bullet := by
  have hs_z : (s : ℤ) < (p : ℤ) - 1 := by omega
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  have hu_z : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) < (p : ℤ) - 1 := by omega
  have hd1 : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1 : urShift1 p a s ≤ (p : ℤ) + 1 := by
    rw [urShift1_eq]; split_ifs with h <;> omega
  have ht2 : urShift2 p a s ≤ (p : ℤ) + 1 := by
    rw [urShift2_eq]; split_ifs with h <;> omega
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

/-- Reflection invariance of `IsGhostDeltaVertex`: for `2 * |ℓ| ≤ d_k^new`, `(ℓ, Δ'_{k, ℓ})` is a
vertex of `\underline{Δ}_k` iff `(|ℓ|, Δ'_{k, |ℓ|})` is a vertex of `\underline{Δ}_k`. -/
theorem isGhostDeltaVertex_iff_natAbs {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    IsGhostDeltaVertex p a s k_bullet ℓ ↔ IsGhostDeltaVertex p a s k_bullet (Int.natAbs ℓ : ℤ) := by
  have habs_nn : 0 ≤ |ℓ| := abs_nonneg ℓ
  rcases le_or_gt 0 ℓ with hnn | hneg
  · have hz : (Int.natAbs ℓ : ℤ) = ℓ := by rw [Int.natCast_natAbs, abs_of_nonneg hnn]
    rw [hz]
  · set ℓ' : ℕ := Int.natAbs ℓ
    have hz' : (ℓ' : ℤ) = -ℓ := by rw [Int.natCast_natAbs, abs_of_neg hneg]
    have hz : ℓ = -(ℓ' : ℤ) := by omega
    set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
      have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
    have hℓ'_le : ℓ' ≤ L_max := by
      have : |ℓ| = (ℓ' : ℤ) := by rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      omega
    rw [hz, isGhostDeltaVertex_iff, isGhostDeltaVertex_iff]
    dsimp only
    rw [abs_neg]
    rcases eq_or_lt_of_le hℓ'_le with h_eq | h_lt
    · rw [h_eq]
      have hlhs : |(L_max : ℤ)| = ((newClassicalRank p a s k_bullet / 2).toNat : ℤ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      exact ⟨fun _ ↦ Or.inl hlhs, fun _ ↦ Or.inl hlhs⟩
    · have hne : |(ℓ' : ℤ)| ≠ ((newClassicalRank p a s k_bullet / 2).toNat : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt.ne
      have hlt' : |(ℓ' : ℤ)| < ((newClassicalRank p a s k_bullet / 2).toNat : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt
      simp only [hne, hlt', false_or, true_and]
      have hr1 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (ℓ' : ℤ))
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)
      have hr2 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (ℓ' : ℤ) - 1)
        (by rcases abs_cases ((ℓ' : ℤ) - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; omega))
      have hr3 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (ℓ' : ℤ) + 1)
        (by rw [abs_of_nonneg (by omega)]; omega)
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, TauCeti.unitSlope_def,
        TauCeti.unitSlope_def]
      rw [ghostDelta_eq, ghostDelta_eq] at hr1 hr2 hr3
      dsimp only at hr1 hr2 hr3
      set m_neg := ((L_max : ℤ) + -(ℓ' : ℤ)).toNat
      set m_pos := ((L_max : ℤ) + (ℓ' : ℤ)).toNat
      have im1 : ((L_max : ℤ) + -((ℓ' : ℤ) + 1)).toNat = m_neg - 1 := by dsimp [m_neg]; omega
      have ip1 : ((L_max : ℤ) + -((ℓ' : ℤ) - 1)).toNat = m_neg + 1 := by dsimp [m_neg]; omega
      have jm1 : ((L_max : ℤ) + ((ℓ' : ℤ) - 1)).toNat = m_pos - 1 := by dsimp [m_pos]; omega
      have jp1 : ((L_max : ℤ) + ((ℓ' : ℤ) + 1)).toNat = m_pos + 1 := by dsimp [m_pos]; omega
      have hmn1 : m_neg - 1 + 1 = m_neg := by dsimp [m_neg]; omega
      have hmp1 : m_pos - 1 + 1 = m_pos := by dsimp [m_pos]; omega
      change (ghostDeltaSeq p a s k_bullet (m_neg - 1 + 1)).untop₀ - _ < _ ↔
        (ghostDeltaSeq p a s k_bullet (m_pos - 1 + 1)).untop₀ - _ < _
      rw [hmn1, hmp1]
      change (ghostDeltaSeq p a s k_bullet m_neg).untop₀ =
        (ghostDeltaSeq p a s k_bullet m_pos).untop₀ at hr1
      rw [im1, jp1] at hr3; rw [ip1, jm1] at hr2
      constructor <;> intro h <;> linarith

/-- Maximal-radius near-Steinberg interval selection: given `1 ≤ n` and any predicate `P_allow`
admitting at least one `k'` with `(n : ℝ) ∈ nearSteinbergInterval p a s w_star k'`, choosing `k'` of
maximum radius `L'` yields endpoints `n_± = c_{k'} ± L' ≥ 0` straddling `n` that lie outside
`nearSteinbergInterval p a s w_star k''` for every `k''` satisfying `P_allow k''`. -/
theorem exists_max_nearSteinberg_endpoints {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (P_allow : ℕ → Prop)
    (hex : ∃ k' : ℕ, P_allow k' ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_star k') :
    ∃ k' : ℕ, P_allow k' ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_star k' ∧
      let L' : ℕ := nearSteinbergRadius p a s w_star k'
      let c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
      let n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
      let n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
      1 ≤ L' ∧ 0 ≤ c_k' - (L' : ℤ) ∧ n_minus < n ∧ n < n_plus ∧
        ∀ n_end : ℕ, (n_end = n_minus ∨ n_end = n_plus) →
          ∀ k'' : ℕ, P_allow k'' → (n_end : ℝ) ∉ nearSteinbergInterval p a s w_star k'' := by
  classical
  have hp2 : 2 < p := by omega
  have hmega := ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw
  let F_cand := (Finset.range (ghostSupportBound p n)).filter fun k' ↦
    P_allow k' ∧ (n : ℝ) ∈ nearSteinbergInterval p a s w_star k'
  have hmem_F : ∀ k' : ℕ, P_allow k' →
      (n : ℝ) ∈ nearSteinbergInterval p a s w_star k' → k' ∈ F_cand := by
    intro k' hP hmem
    have hexp' := ((mem_nearSteinbergInterval_nat_iff_increment a s w_star k' hn1).mp hmem).1
    have hlt_b : k' < ghostSupportBound p n := by
      by_contra hge
      exact hexp' (ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs (Nat.le_of_not_lt hge))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_b, hP, hmem⟩
  obtain ⟨k₀_wit, hP₀, hmem₀⟩ := hex
  have hF_ne : F_cand.Nonempty := ⟨k₀_wit, hmem_F k₀_wit hP₀ hmem₀⟩
  obtain ⟨k', hk'_in_F, hk'_max⟩ :=
    F_cand.exists_mem_eq_sup' hF_ne (fun kb ↦ nearSteinbergRadius p a s w_star kb)
  obtain ⟨hk'_allow, hn_in_k'⟩ := (Finset.mem_filter.mp hk'_in_F).2
  set L' : ℕ := nearSteinbergRadius p a s w_star k'
  set c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
  have hL'_pos : 1 ≤ L' := by
    by_contra h0
    rw [nearSteinbergInterval_eq] at hn_in_k'
    simp [L', show L' = 0 by omega] at hn_in_k'
  obtain ⟨_, h2L', _, _⟩ := nearSteinbergRadius_spec_aux hL'_pos
  have hc_minus_nn : 0 ≤ c_k' - (L' : ℤ) := by
    have := newClassicalRank_eq p a s k'
    have := unramifiedClassicalRank_nonneg_aux (a := a) hp2 hs k'
    dsimp [c_k']; omega
  set n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
  set n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
  have hnm_z : (n_minus : ℤ) = c_k' - (L' : ℤ) := Int.toNat_of_nonneg hc_minus_nn
  have hnp_z : (n_plus : ℤ) = c_k' + (L' : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn_bounds : (n_minus : ℤ) < (n : ℤ) ∧ (n : ℤ) < (n_plus : ℤ) := by
    rw [nearSteinbergInterval_eq] at hn_in_k'
    simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hn_in_k'
    have h1 : c_k' - (L' : ℤ) < (n : ℤ) := by exact_mod_cast hn_in_k'.1
    have h2 : (n : ℤ) < c_k' + (L' : ℤ) := by exact_mod_cast hn_in_k'.2
    exact ⟨by omega, by omega⟩
  refine ⟨k', hk'_allow, hn_in_k', hL'_pos, hc_minus_nn, by omega, by omega, ?_⟩
  intro n_end hend k'' hk''_allow hmem''
  set L'' := nearSteinbergRadius p a s w_star k''
  set c_k'' : ℤ := (k'' : ℤ) + 1 - deltaShift p a s
  have hL''_pos : 1 ≤ L'' := by
    by_contra h0
    rw [nearSteinbergInterval_eq] at hmem''
    simp [L'', show L'' = 0 by omega] at hmem''
  have hend_in : c_k'' - (L'' : ℤ) < (n_end : ℤ) ∧ (n_end : ℤ) < c_k'' + (L'' : ℤ) := by
    rw [nearSteinbergInterval_eq] at hmem''
    simp only [L'', show L'' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hmem''
    exact ⟨by exact_mod_cast hmem''.1, by exact_mod_cast hmem''.2⟩
  let x_mid : ℝ := if n_end = n_minus then (n_minus : ℝ) + 1 / 2 else (n_plus : ℝ) - 1 / 2
  have hx_I' : x_mid ∈ nearSteinbergInterval p a s w_star k' := by
    rw [nearSteinbergInterval_eq]
    simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
    dsimp [x_mid]
    split_ifs
    · have h1 : (c_k' : ℝ) - (L' : ℝ) = (n_minus : ℝ) := by exact_mod_cast hnm_z.symm
      have h2 : (n_minus : ℝ) + 2 ≤ (c_k' : ℝ) + (L' : ℝ) := by
        exact_mod_cast (by omega : (n_minus : ℤ) + 2 ≤ c_k' + (L' : ℤ))
      exact ⟨by linarith, by linarith⟩
    · have h1 : (c_k' : ℝ) + (L' : ℝ) = (n_plus : ℝ) := by exact_mod_cast hnp_z.symm
      have h2 : (c_k' : ℝ) - (L' : ℝ) + 2 ≤ (n_plus : ℝ) := by
        exact_mod_cast (by omega : c_k' - (L' : ℤ) + 2 ≤ (n_plus : ℤ))
      exact ⟨by linarith, by linarith⟩
  have hx_I'' : x_mid ∈ nearSteinbergInterval p a s w_star k'' := by
    rw [nearSteinbergInterval_eq]
    simp only [L'', show L'' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
    rcases hend with rfl | rfl
    · have hmid_eq : x_mid = (n_minus : ℝ) + 1 / 2 := ite_eq_left rfl
      rw [hmid_eq]
      have h1 : (c_k'' : ℝ) - (L'' : ℝ) ≤ (n_minus : ℝ) - 1 := by
        exact_mod_cast (by omega : c_k'' - (L'' : ℤ) ≤ (n_minus : ℤ) - 1)
      have h2 : (n_minus : ℝ) + 1 ≤ (c_k'' : ℝ) + (L'' : ℝ) := by
        exact_mod_cast (by omega : (n_minus : ℤ) + 1 ≤ c_k'' + (L'' : ℤ))
      exact ⟨by linarith, by linarith⟩
    · have hmid_eq : x_mid = (n_plus : ℝ) - 1 / 2 := ite_eq_right (by omega)
      rw [hmid_eq]
      have h1 : (c_k'' : ℝ) - (L'' : ℝ) ≤ (n_plus : ℝ) - 1 := by
        exact_mod_cast (by omega : c_k'' - (L'' : ℤ) ≤ (n_plus : ℤ) - 1)
      have h2 : (n_plus : ℝ) + 1 ≤ (c_k'' : ℝ) + (L'' : ℝ) := by
        exact_mod_cast (by omega : (n_plus : ℤ) + 1 ≤ c_k'' + (L'' : ℤ))
      exact ⟨by linarith, by linarith⟩
  have hnot_disj : ¬ Disjoint (nearSteinbergInterval p a s w_star k')
      (nearSteinbergInterval p a s w_star k'') :=
    Set.not_disjoint_iff.mpr ⟨x_mid, hx_I', hx_I''⟩
  have hnot_sub_right : ¬ (nearSteinbergInterval p a s w_star k'' ⊆
      nearSteinbergInterval p a s w_star k') := by
    intro hsub
    have hend_in_I' := hsub hmem''
    rw [nearSteinbergInterval_eq] at hend_in_I'
    simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hend_in_I'
    rcases hend with rfl | rfl
    · have : (c_k' : ℝ) - (L' : ℝ) = (n_minus : ℝ) := by exact_mod_cast hnm_z.symm
      linarith [hend_in_I'.1]
    · have : (c_k' : ℝ) + (L' : ℝ) = (n_plus : ℝ) := by exact_mod_cast hnp_z.symm
      linarith [hend_in_I'.2]
  rcases hmega.2.2.1 k' k'' with hdisj | hsub12 | hsub21
  · exact hnot_disj hdisj
  · have hn_in_I'' : (n : ℝ) ∈ nearSteinbergInterval p a s w_star k'' := hsub12 hn_in_k'
    have hk''_mem : k'' ∈ F_cand := hmem_F k'' hk''_allow hn_in_I''
    have hL''_le : L'' ≤ L' :=
      (Finset.le_sup' (fun kb ↦ nearSteinbergRadius p a s w_star kb) hk''_mem).trans_eq hk'_max
    have hlow_sub : (c_k'' : ℝ) - (L'' : ℝ) ≤ (c_k' : ℝ) - (L' : ℝ) := by
      by_contra hgt; push Not at hgt
      let y := min (((c_k' : ℝ) - (L' : ℝ) + ((c_k'' : ℝ) - (L'' : ℝ))) / 2)
        ((c_k' : ℝ) + (L' : ℝ) - 1 / 2)
      have hy_I' : y ∈ nearSteinbergInterval p a s w_star k' := by
        rw [nearSteinbergInterval_eq]
        simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
        have h2L'_r : (2 : ℝ) ≤ 2 * (L' : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * L')
        dsimp [y]
        exact ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      have hy_I'' := hsub12 hy_I'
      rw [nearSteinbergInterval_eq] at hy_I''
      simp only [L'', show L'' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hy_I''
      linarith [hy_I''.1, min_le_left (((c_k' : ℝ) - (L' : ℝ) + ((c_k'' : ℝ) - (L'' : ℝ))) / 2)
        ((c_k' : ℝ) + (L' : ℝ) - 1 / 2)]
    have hhigh_sub : (c_k' : ℝ) + (L' : ℝ) ≤ (c_k'' : ℝ) + (L'' : ℝ) := by
      by_contra hgt; push Not at hgt
      let y := max (((c_k' : ℝ) + (L' : ℝ) + ((c_k'' : ℝ) + (L'' : ℝ))) / 2)
        ((c_k' : ℝ) - (L' : ℝ) + 1 / 2)
      have hy_I' : y ∈ nearSteinbergInterval p a s w_star k' := by
        rw [nearSteinbergInterval_eq]
        simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
        have h2L'_r : (2 : ℝ) ≤ 2 * (L' : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * L')
        dsimp [y]
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
      have hy_I'' := hsub12 hy_I'
      rw [nearSteinbergInterval_eq] at hy_I''
      simp only [L'', show L'' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hy_I''
      linarith [hy_I''.2, le_max_left (((c_k' : ℝ) + (L' : ℝ) + ((c_k'' : ℝ) + (L'' : ℝ))) / 2)
        ((c_k' : ℝ) - (L' : ℝ) + 1 / 2)]
    rcases hend with rfl | rfl
    · have : (n_minus : ℝ) = (c_k' : ℝ) - (L' : ℝ) := by exact_mod_cast hnm_z
      have hlt_r : (c_k'' : ℝ) - (L'' : ℝ) < (n_minus : ℝ) := by exact_mod_cast hend_in.1
      have hlen_nat : L' < L'' := by exact_mod_cast (by linarith : (L' : ℝ) < (L'' : ℝ))
      omega
    · have : (n_plus : ℝ) = (c_k' : ℝ) + (L' : ℝ) := by exact_mod_cast hnp_z
      have hlt_r : (n_plus : ℝ) < (c_k'' : ℝ) + (L'' : ℝ) := by exact_mod_cast hend_in.2
      have hlen_nat : L' < L'' := by exact_mod_cast (by linarith : (L' : ℝ) < (L'' : ℝ))
      omega
  · exact hnot_sub_right hsub21

/-- Maximal near-Steinberg chord identity on `\underline{Δ}_k`: when `m_n(k) ≠ 0` and
`(|n - c_k|, Δ'_{k, |n - c_k|})` is not a vertex of `\underline{Δ}_k`, choosing `k' ≠ k_bullet` of
maximal radius `L'` with `n ∈ nS_{w_k, k'}` produces endpoints `n_± = c_{k'} ± L' ≥ 0` straddling
`n` whose `Δ'_{k, • - c_k}`-chord at `n` equals `Δ_{k, n - c_k}`. -/
theorem exists_max_nearSteinberg_delta_chord {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {n k_bullet : ℕ}
    (hexp : ghostExp p a s n k_bullet ≠ 0)
    (hnot_vtx : ¬ IsGhostDeltaVertex p a s k_bullet
      (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) : ℤ)) :
    let wk_qp : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    ∃ k' : ℕ, k' ≠ k_bullet ∧ (n : ℝ) ∈ nearSteinbergInterval p a s wk_qp k' ∧
      let L' : ℕ := nearSteinbergRadius p a s wk_qp k'
      let c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
      let n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
      let n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
      0 ≤ c_k' - (L' : ℤ) ∧ n_minus < n ∧ n < n_plus ∧
        (((n - n_minus : ℕ) : ℝ) * ghostDeltaPrime p a s k_bullet ((n_plus : ℤ) - c_k) +
            ((n_plus - n : ℕ) : ℝ) * ghostDeltaPrime p a s k_bullet ((n_minus : ℤ) - c_k)) /
          ((n_plus - n_minus : ℕ) : ℝ) =
        ghostDelta p a s k_bullet ((n : ℤ) - c_k) := by
  intro wk_qp c_k
  have hwk_lt1 : ‖wk_qp‖ < 1 :=
    (norm_weightPoint_le (by omega) _).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  obtain ⟨hn1, _, h2abs⟩ := ghostExp_eq_half_new_sub_abs hexp
  change 2 * |(n : ℤ) - c_k| + 2 ≤ newClassicalRank p a s k_bullet at h2abs
  have habs_nn : 0 ≤ |(n : ℤ) - c_k| := abs_nonneg _
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_k : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
  set ℓ : ℕ := Int.natAbs ((n : ℤ) - c_k)
  have hℓ_lt : ℓ < L_max := by
    have : (ℓ : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _; omega
  have hmega := ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hwk_lt1
  have hex_cand : ∃ k' : ℕ, k' ≠ k_bullet ∧ (n : ℝ) ∈ nearSteinbergInterval p a s wk_qp k' := by
    rcases le_or_gt c_k (n : ℤ) with hge | hlt
    · have hn_eq : (n : ℤ) = c_k + (ℓ : ℤ) := by
        have : (ℓ : ℤ) = (n : ℤ) - c_k := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
        omega
      obtain ⟨k₁, hk₁_gt, hmem₁⟩ := (hmega.2.2.2.1 k_bullet ℓ hℓ_lt).1.mp hnot_vtx
      rw [← hn_eq, Int.cast_natCast] at hmem₁
      exact ⟨k₁, by omega, hmem₁⟩
    · have hn_eq : (n : ℤ) = c_k - (ℓ : ℤ) := by
        have : (ℓ : ℤ) = c_k - (n : ℤ) := by rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
        omega
      obtain ⟨k₂, hk₂_lt, hmem₂⟩ := (hmega.2.2.2.1 k_bullet ℓ hℓ_lt).2.mp hnot_vtx
      rw [← hn_eq, Int.cast_natCast] at hmem₂
      exact ⟨k₂, by omega, hmem₂⟩
  obtain ⟨k', hk'_ne, hn_in_k', hL'_pos, hc_minus_nn, hnm_lt, hnp_gt, hend_not_ns⟩ :=
    exists_max_nearSteinberg_endpoints hp ha1 ha2 hs hwk_lt1 hn1 (· ≠ k_bullet) hex_cand
  set L' : ℕ := nearSteinbergRadius p a s wk_qp k'
  set c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
  set n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
  set n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
  have hnm_z : (n_minus : ℤ) = c_k' - (L' : ℤ) := Int.toNat_of_nonneg hc_minus_nn
  have hnp_z : (n_plus : ℤ) = c_k' + (L' : ℤ) := Int.toNat_of_nonneg (by omega)
  have hwk_ne_k' : wk_qp ≠ ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) := by
    intro heq
    have hw_eq := weightPoint_injective (by omega) (PadicInt.coe_inj.mp heq)
    rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
    have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (k' : ℤ) := by
      push_cast at hw_eq ⊢; linarith
    exact hk'_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
  obtain ⟨_, _, hL'_pred, _⟩ := nearSteinbergRadius_spec_aux (w_star := wk_qp) hL'_pos
  obtain ⟨hex_center, hex_ur, hex_hi⟩ :=
    hmega.1 k' k_bullet hk'_ne.symm hL'_pos (hL'_pred.resolve_left hwk_ne_k')
  have hur_eq : unramifiedClassicalRank p a s k_bullet = c_k - (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [c_k]; omega
  have hhi_eq : 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k_bullet = c_k + (L_max : ℤ) := by
    dsimp [c_k]; omega
  rw [hur_eq] at hex_ur
  rw [hhi_eq] at hex_hi
  have hn_in_hull : c_k - (L_max : ℤ) < (n : ℤ) ∧ (n : ℤ) < c_k + (L_max : ℤ) := by
    have habs := abs_lt.mp (by omega : |(n : ℤ) - c_k| < (L_max : ℤ)); omega
  have hnm_ge_hull : c_k - (L_max : ℤ) ≤ (n_minus : ℤ) := by
    have : |(c_k - (L_max : ℤ)) - c_k'| ≥ (L' : ℤ) := hex_ur
    rcases abs_cases ((c_k - (L_max : ℤ)) - c_k') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      (rw [h] at this; omega)
  have hnp_le_hull : (n_plus : ℤ) ≤ c_k + (L_max : ℤ) := by
    have : |(c_k + (L_max : ℤ)) - c_k'| ≥ (L' : ℤ) := hex_hi
    rcases abs_cases ((c_k + (L_max : ℤ)) - c_k') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      (rw [h] at this; omega)
  have hend_vtx : ∀ (n_end : ℕ), (n_end = n_minus ∨ n_end = n_plus) →
      ghostDelta p a s k_bullet ((n_end : ℤ) - c_k) =
        ghostDeltaPrime p a s k_bullet ((n_end : ℤ) - c_k) := by
    intro n_end hend
    set ℓ_e : ℕ := Int.natAbs ((n_end : ℤ) - c_k)
    have h2_e : 2 * |((n_end : ℤ) - c_k)| ≤ newClassicalRank p a s k_bullet := by
      have h_bds : c_k - (L_max : ℤ) ≤ (n_end : ℤ) ∧ (n_end : ℤ) ≤ c_k + (L_max : ℤ) := by
        rcases hend with rfl | rfl <;> exact ⟨by omega, by omega⟩
      have habs_le : |((n_end : ℤ) - c_k)| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      omega
    have hℓ_e_le : ℓ_e ≤ L_max := by
      have hz : (ℓ_e : ℤ) = |(n_end : ℤ) - c_k| := Int.natCast_natAbs _; omega
    have hvtx_e : IsGhostDeltaVertex p a s k_bullet (ℓ_e : ℤ) := by
      rcases eq_or_lt_of_le hℓ_e_le with h_eq | h_lt
      · rw [isGhostDeltaVertex_iff]; left
        rw [abs_of_nonneg (Nat.cast_nonneg _), h_eq]
      · by_contra hnv
        rcases le_or_gt c_k (n_end : ℤ) with hge_ck | hlt_ck
        · obtain ⟨k₁, hk₁_gt, hm₁⟩ := (hmega.2.2.2.1 k_bullet ℓ_e h_lt).1.mp hnv
          have heq_e : c_k + (ℓ_e : ℤ) = (n_end : ℤ) := by
            have : (ℓ_e : ℤ) = (n_end : ℤ) - c_k := by
              rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
            omega
          rw [heq_e, Int.cast_natCast] at hm₁
          exact hend_not_ns n_end hend k₁ (by omega) hm₁
        · obtain ⟨k₂, hk₂_lt, hm₂⟩ := (hmega.2.2.2.1 k_bullet ℓ_e h_lt).2.mp hnv
          have heq_e : c_k - (ℓ_e : ℤ) = (n_end : ℤ) := by
            have : (ℓ_e : ℤ) = c_k - (n_end : ℤ) := by
              rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
            omega
          rw [heq_e, Int.cast_natCast] at hm₂
          exact hend_not_ns n_end hend k₂ (by omega) hm₂
    exact ghostDelta_eq_ghostDeltaPrime_of_vertex
      ((isGhostDeltaVertex_iff_natAbs hp ha1 ha2 hs k_bullet h2_e).mpr hvtx_e)
  refine ⟨k', hk'_ne, hn_in_k', hc_minus_nn, hnm_lt, hnp_gt, ?_⟩
  rw [← hend_vtx n_plus (Or.inr rfl), ← hend_vtx n_minus (Or.inl rfl)]
  set m_minus : ℕ := ((L_max : ℤ) + ((n_minus : ℤ) - c_k)).toNat
  set m_n : ℕ := ((L_max : ℤ) + ((n : ℤ) - c_k)).toNat
  set m_plus : ℕ := ((L_max : ℤ) + ((n_plus : ℤ) - c_k)).toNat
  have hck_out : (n_plus : ℤ) < c_k ∨ c_k < (n_minus : ℤ) := by
    have hcd : c_k' - c_k = (k' : ℤ) - (k_bullet : ℤ) := by dsimp [c_k', c_k]; ring
    have hex_c : |(k_bullet : ℤ) - (k' : ℤ)| > (L' : ℤ) := hex_center
    rcases abs_cases ((k_bullet : ℤ) - (k' : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      (rw [h] at hex_c; omega)
  have hconst_slope : ∀ m : ℕ, m_minus < m → m < m_plus →
      TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) (m - 1) =
        TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) m := by
    intro m hm1 hm2
    have hm1_z : (m_minus : ℤ) < (m : ℤ) := by exact_mod_cast hm1
    have hm2_z : (m : ℤ) < (m_plus : ℤ) := by exact_mod_cast hm2
    have hmm_eq : (m_minus : ℤ) = (L_max : ℤ) + ((n_minus : ℤ) - c_k) :=
      Int.toNat_of_nonneg (by omega)
    have hmp_eq : (m_plus : ℤ) = (L_max : ℤ) + ((n_plus : ℤ) - c_k) :=
      Int.toNat_of_nonneg (by omega)
    have hconv := TauCeti.isConvexSeq_lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
    obtain ⟨_, htwo⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hconv
    have hm_prev_ne := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k_bullet)
      (m := m - 1) (by omega)
    have hm_next_ne := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k_bullet)
      (m := m + 1) (by omega)
    have hle_sl : TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) (m - 1) ≤
        TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) m := by
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
      have hmid := htwo (m - 1) (by rwa [← ghostDeltaSeq_eq])
        (by rw [show m - 1 + 2 = m + 1 by omega, ← ghostDeltaSeq_eq]; exact hm_next_ne)
      rw [← ghostDeltaSeq_eq] at hmid
      rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hmid
      rw [show m - 1 + 1 = m by omega]
      linarith
    set n' : ℕ := n_minus + (m - m_minus)
    have hn'_in : (n_minus : ℤ) < (n' : ℤ) ∧ (n' : ℤ) < (n_plus : ℤ) := by
      dsimp [n']; omega
    have hm_eq : m = ((L_max : ℤ) + ((n' : ℤ) - c_k)).toNat := by
      dsimp [n']; omega
    have hn'_ns : (n' : ℝ) ∈ nearSteinbergInterval p a s wk_qp k' := by
      rw [nearSteinbergInterval_eq]
      simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
      exact ⟨by exact_mod_cast (by omega : c_k' - (L' : ℤ) < (n' : ℤ)),
        by exact_mod_cast (by omega : (n' : ℤ) < c_k' + (L' : ℤ))⟩
    by_contra hne_sl
    have hlt_sl : TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) (m - 1) <
        TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) m := lt_of_le_of_ne hle_sl hne_sl
    have habs_n' : |(n' : ℤ) - c_k| < (L_max : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hvtx_signed : IsGhostDeltaVertex p a s k_bullet ((n' : ℤ) - c_k) := by
      rw [isGhostDeltaVertex_iff]; exact Or.inr ⟨habs_n', by rwa [← hm_eq]⟩
    have h2_n' : 2 * |((n' : ℤ) - c_k)| ≤ newClassicalRank p a s k_bullet := by omega
    have hvtx_abs := (isGhostDeltaVertex_iff_natAbs hp ha1 ha2 hs k_bullet h2_n').mp hvtx_signed
    set ℓ' : ℕ := Int.natAbs ((n' : ℤ) - c_k)
    have hℓ'_lt : ℓ' < L_max := by
      have : (ℓ' : ℤ) = |(n' : ℤ) - c_k| := Int.natCast_natAbs _; omega
    rcases hck_out with hleft_ck | hright_ck
    · have hk'_lt : k' < k_bullet := by dsimp [c_k', c_k] at hnp_z hleft_ck; omega
      have hnv' : ¬ IsGhostDeltaVertex p a s k_bullet (ℓ' : ℤ) := by
        rw [(hmega.2.2.2.1 k_bullet ℓ' hℓ'_lt).2]
        refine ⟨k', hk'_lt, ?_⟩
        have heq_n' : c_k - (ℓ' : ℤ) = (n' : ℤ) := by
          have : (ℓ' : ℤ) = c_k - (n' : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
          omega
        rwa [heq_n', Int.cast_natCast]
      exact hnv' hvtx_abs
    · have hk'_gt : k_bullet < k' := by dsimp [c_k', c_k] at hnm_z hright_ck; omega
      have hnv' : ¬ IsGhostDeltaVertex p a s k_bullet (ℓ' : ℤ) := by
        rw [(hmega.2.2.2.1 k_bullet ℓ' hℓ'_lt).1]
        refine ⟨k', hk'_gt, ?_⟩
        have heq_n' : c_k + (ℓ' : ℤ) = (n' : ℤ) := by
          have : (ℓ' : ℤ) = (n' : ℤ) - c_k := by
            rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
          omega
        rwa [heq_n', Int.cast_natCast]
      exact hnv' hvtx_abs
  set μ := TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) m_minus
  have hsl_eq_μ : ∀ j : ℕ, m_minus ≤ j → j < m_plus →
      TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) j = μ := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero => rfl
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      have hst := hconst_slope (m_minus + d + 1) (by omega) hj2
      rw [show m_minus + d + 1 - 1 = m_minus + d by omega] at hst
      exact hst.symm.trans ih'
  have hval_aff : ∀ d : ℕ, m_minus + d ≤ m_plus →
      (ghostDeltaSeq p a s k_bullet (m_minus + d)).untop₀ =
        (ghostDeltaSeq p a s k_bullet m_minus).untop₀ + (d : ℝ) * μ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd_le
      have ih' := ih (by omega)
      have hsl := hsl_eq_μ (m_minus + d) (by omega) (by omega)
      rw [TauCeti.unitSlope_def] at hsl
      have : m_minus + (d + 1) = m_minus + d + 1 := by omega
      rw [this]; push_cast; linarith
  have hd_n : m_minus + (n - n_minus) = m_n := by dsimp [m_minus, m_n]; omega
  have hd_p : m_minus + (n_plus - n_minus) = m_plus := by dsimp [m_minus, m_plus]; omega
  have hn_val := hval_aff (n - n_minus) (by dsimp [m_minus, m_plus]; omega)
  have hp_val := hval_aff (n_plus - n_minus) (by dsimp [m_minus, m_plus]; omega)
  rw [hd_n] at hn_val; rw [hd_p] at hp_val
  rw [ghostDelta_eq, ghostDelta_eq, ghostDelta_eq]; dsimp only
  change (((n - n_minus : ℕ) : ℝ) * (ghostDeltaSeq p a s k_bullet m_plus).untop₀ +
      ((n_plus - n : ℕ) : ℝ) * (ghostDeltaSeq p a s k_bullet m_minus).untop₀) /
        ((n_plus - n_minus : ℕ) : ℝ) =
    (ghostDeltaSeq p a s k_bullet m_n).untop₀
  rw [hn_val, hp_val]
  have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) =
      ((n - n_minus : ℕ) : ℝ) + ((n_plus - n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n_plus - n_minus = (n - n_minus) + (n_plus - n))
  have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n_plus - n_minus)
  rw [div_eq_iff hd_pos.ne', hd_sum]
  ring

/-- Case B1 / Case B2 strict bound: when `v_wk < Δ_{k, ℓ + 1} - Δ_{k, ℓ}` (`ℓ = |n - c_k| =
L_max - m_n(k)`) and either `IsGhostDeltaVertex p a s k_bullet ℓ` or `v_wk ≤ v_p(w_k - w_{k'})` for
some `k' ≠ k_bullet` with `n ∈ nS_{w_k, k'}`, we have
`(m_n(k) - i) * v_wk < Δ_{k, L_max - i} - Δ'_{k, L_max - m_n(k)}`. -/
theorem caseB_strict_when_val_le {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {n k_bullet i : ℕ}
    (hi : i < ghostExp p a s n k_bullet) {v_wk : ℝ}
    (hv_lt : v_wk < ghostDeltaIncrement p a s k_bullet
      (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1))
    (hbranch :
      IsGhostDeltaVertex p a s k_bullet
        (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) : ℤ) ∨
      ∃ k' : ℕ, k' ≠ k_bullet ∧
        (n : ℝ) ∈ nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) k' ∧
        v_wk ≤ (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let m_nk : ℕ := ghostExp p a s n k_bullet
    ((m_nk - i : ℕ) : ℝ) * v_wk <
      ghostDelta p a s k_bullet ((L_max - i : ℕ) : ℤ) -
        ghostDeltaPrime p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) := by
  intro L_max m_nk
  have hm_ne : ghostExp p a s n k_bullet ≠ 0 := by omega
  obtain ⟨_, hexp_z, h2abs⟩ := ghostExp_eq_half_new_sub_abs hm_ne
  set c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  set ℓ : ℕ := Int.natAbs ((n : ℤ) - c_k)
  have hℓ_z : (ℓ : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _
  have habs_nn : 0 ≤ |(n : ℤ) - c_k| := abs_nonneg _
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet
    dsimp [L_max]; omega
  have hm_eq : m_nk = L_max - ℓ := by dsimp [m_nk]; omega
  have hℓ_sub : L_max - m_nk = ℓ := by omega
  rw [hℓ_sub]
  rcases hbranch with hvtx | ⟨k', hk'_ne, hn_in_k', hv_le_kk'⟩
  · rw [← ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx]
    have hlt_step : ∀ r : ℕ, ℓ + 1 ≤ r → r ≤ L_max - i →
        v_wk < ghostDelta p a s k_bullet (r : ℤ) -
          ghostDelta p a s k_bullet (((r - 1 : ℕ) : ℤ)) := by
      intro r hr1 hr2
      have hmono := ghostDeltaIncrement_mono a s k_bullet (by omega) hr1
        (by omega : 2 * (r : ℤ) ≤ newClassicalRank p a s k_bullet)
      have hlt_r := hv_lt.trans_le hmono
      rw [ghostDeltaIncrement_eq] at hlt_r
      have hsub : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
      rwa [hsub] at hlt_r
    have hd_pos : 1 ≤ m_nk - i := by omega
    have hsum_eq : ℓ + (m_nk - i) = L_max - i := by omega
    rw [← hsum_eq]
    suffices ∀ d : ℕ, 1 ≤ d → ℓ + d ≤ L_max - i →
        (d : ℝ) * v_wk <
          ghostDelta p a s k_bullet ((ℓ + d : ℕ) : ℤ) - ghostDelta p a s k_bullet (ℓ : ℤ) by
      exact this (m_nk - i) hd_pos hsum_eq.le
    intro d hd1
    induction d with
    | zero => omega
    | succ d ih =>
      intro hd_le
      rcases eq_or_ne d 0 with rfl | hd_ne
      · simpa using hlt_step (ℓ + 1) le_rfl hd_le
      · have ih' := ih (by omega) (by omega)
        have hst := hlt_step (ℓ + d + 1) (by omega) hd_le
        have hsub : ℓ + d + 1 - 1 = ℓ + d := by omega
        rw [hsub] at hst
        have harg : ((ℓ + (d + 1) : ℕ) : ℤ) = ((ℓ + d + 1 : ℕ) : ℤ) := by omega
        have hcd : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [harg, hcd]
        linarith
  · set wk_qp : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    set wk'_qp : ℚ_[p] := ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
    set L' : ℕ := nearSteinbergRadius p a s wk_qp k'
    have hwk_ne : wk_qp ≠ wk'_qp := by
      intro heq
      have hw_eq := weightPoint_injective (by omega) (PadicInt.coe_inj.mp heq)
      rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
      have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (k' : ℤ) := by
        push_cast at hw_eq ⊢; linarith
      exact hk'_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
    have hL'_pos : 1 ≤ L' := by
      by_contra h0
      rw [nearSteinbergInterval_eq] at hn_in_k'
      simp [L', show L' = 0 by omega] at hn_in_k'
    have habs_k' : |(n : ℤ) - ((k' : ℤ) + 1 - deltaShift p a s)| < (L' : ℤ) := by
      rw [nearSteinbergInterval_eq] at hn_in_k'
      simp only [L', show L' ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hn_in_k'
      rw [abs_lt]
      have h1 : ((k' : ℤ) + 1 - deltaShift p a s) - (L' : ℤ) < (n : ℤ) := by
        exact_mod_cast hn_in_k'.1
      have h2 : (n : ℤ) < ((k' : ℤ) + 1 - deltaShift p a s) + (L' : ℤ) := by
        exact_mod_cast hn_in_k'.2
      omega
    obtain ⟨_, h2L', hL'_pred, _⟩ := nearSteinbergRadius_spec_aux (w_star := wk_qp) hL'_pos
    have hinc_L' : ghostDeltaIncrement p a s k' L' ≤
        (padicNormAddVal p ℚ_[p] (wk_qp - wk'_qp)).untop₀ := hL'_pred.resolve_left hwk_ne
    have hvtx_L' := isGhostDeltaVertex_nearSteinbergRadius (w_star := wk_qp) hL'_pos
    have hdel_L' : ghostDelta p a s k' (L' : ℤ) = ghostDeltaPrime p a s k' (L' : ℤ) :=
      ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_L'
    have hdel_prev : ghostDelta p a s k' (((L' - 1 : ℕ) : ℤ)) ≤
        ghostDeltaPrime p a s k' (((L' - 1 : ℕ) : ℤ)) := by
      refine ghostDelta_le_ghostDeltaPrime a s k' ?_
      have : 0 ≤ newClassicalRank p a s k' := by omega
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
    have hquad_k' := (ltxz_ghost_delta_sub_delta_prime p hp ha1 ha2 hs k').2 (L' - 1) L'
      (by omega) h2L'
    have hinc_lb : (L' : ℝ) + 1 / 2 ≤ ghostDeltaIncrement p a s k' L' := by
      rw [ghostDeltaIncrement_eq]
      have hsub1 : (L' : ℤ) - 1 = ((L' - 1 : ℕ) : ℤ) := by omega
      rw [hsub1]
      have hsq : (((L' : ℝ) ^ 2 - ((L' - 1 : ℕ) : ℝ) ^ 2) / 2) + 1 = (L' : ℝ) + 1 / 2 := by
        have hc : ((L' - 1 : ℕ) : ℝ) = (L' : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hL'_pos
        rw [hc]; ring
      linarith
    set diff_k := Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))
    have hdiff_pos : 1 ≤ diff_k := Int.natAbs_pos.mpr (by omega)
    set γ : ℕ := diff_k.factorization p
    have hval_γ : (padicNormAddVal p ℚ_[p] (wk_qp - wk'_qp)).untop₀ = ((γ + 1 : ℕ) : ℝ) :=
      padicNormAddVal_weight_sub_eq_factorization hp hk'_ne.symm
    have hL'_le_γ : L' ≤ γ := by
      have hle_r : (L' : ℝ) + 1 / 2 ≤ (γ : ℝ) + 1 := by
        have := hinc_lb.trans (hinc_L'.trans_eq hval_γ)
        push_cast at this; exact this
      have hlt_z : 2 * L' + 1 ≤ 2 * (γ + 1) := by
        have hr : ((2 * L' + 1 : ℕ) : ℝ) ≤ ((2 * (γ + 1) : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hr
      omega
    have hpγ_le : p ^ γ ≤ diff_k := Nat.le_of_dvd hdiff_pos (Nat.ordProj_dvd diff_k p)
    have hpγ_gt : 2 * γ + 2 < p ^ γ := by
      have hγ1 : 1 ≤ γ := hL'_pos.trans hL'_le_γ
      have hp_ind : ∀ m : ℕ, 2 * (1 + m) + 2 < p ^ (1 + m) := by
        intro m
        induction m with
        | zero => simp; omega
        | succ m ih =>
          have h7 : 7 * p ^ (1 + m) ≤ p ^ (1 + (m + 1)) := by
            rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ']
            exact Nat.mul_le_mul_right _ hp
          omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hγ1
      simpa [hm] using hp_ind m
    have hℓ_gt : γ + 1 < ℓ := by
      have hdiff_z : (diff_k : ℤ) = |(k_bullet : ℤ) - (k' : ℤ)| := Int.natCast_natAbs _
      have hc_diff : c_k - ((k' : ℤ) + 1 - deltaShift p a s) = (k_bullet : ℤ) - (k' : ℤ) := by
        dsimp [c_k]; ring
      have htri : |(k_bullet : ℤ) - (k' : ℤ)| ≤
          |(n : ℤ) - c_k| + |(n : ℤ) - ((k' : ℤ) + 1 - deltaShift p a s)| := by
        rw [← hc_diff]
        have h := abs_sub_le c_k (n : ℤ) ((k' : ℤ) + 1 - deltaShift p a s)
        rwa [abs_sub_comm c_k (n : ℤ)] at h
      omega
    have hquad_k := (ltxz_ghost_delta_sub_delta_prime p hp ha1 ha2 hs k_bullet).2 ℓ (L_max - i)
      (by omega) (by omega)
    have hsq_lb : ((m_nk - i : ℕ) : ℝ) * (ℓ : ℝ) + 1 ≤
        (((L_max - i : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2 + 1 := by
      have hsub_r : ((L_max - i : ℕ) : ℝ) - (ℓ : ℝ) = ((m_nk - i : ℕ) : ℝ) := by
        have h1 : L_max - i - ℓ = m_nk - i := by omega
        calc
          ((L_max - i : ℕ) : ℝ) - (ℓ : ℝ) = ((L_max - i - ℓ : ℕ) : ℝ) :=
            (Nat.cast_sub (by omega : ℓ ≤ L_max - i)).symm
          _ = ((m_nk - i : ℕ) : ℝ) := by rw [h1]
      have hle_r : (ℓ : ℝ) ≤ ((L_max - i : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ L_max - i)
      have hfac : ((L_max - i : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 =
          (((L_max - i : ℕ) : ℝ) - (ℓ : ℝ)) * (((L_max - i : ℕ) : ℝ) + (ℓ : ℝ)) := by ring
      rw [hfac, hsub_r]
      have hnn : (0 : ℝ) ≤ ((m_nk - i : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hℓ_r : ((γ + 1 : ℕ) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_gt
    have hm_pos_r : (0 : ℝ) < ((m_nk - i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m_nk - i)
    rw [hval_γ] at hv_le_kk'
    nlinarith

end ModularForm.GhostSeries
