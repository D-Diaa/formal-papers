/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.NearSteinbergDeformation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDeltaBounds
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian

/-!
# Deformation Slope Strictness Across Valuation-Profile Critical Points

This module establishes general-triple strict slope convexity from consecutive vertices and proves
that strict convexity of `valProfileSum` on `valProfileVertexSet` persists across any step
`[t₀, t₁]` containing no critical points from degree increment monotonicity, the `Δ - Δ'` quadratic
lower bounds, and `Δ / Δ'` duality reflection:

1. **General-triple convexity**: consecutive slope strictness (`ValProfileSlopeStrict`) implies
   strict chord convexity for arbitrary triples `m₁ < m < m₂` in `valProfileVertexSet`
   (`valProfileSlopeStrict_lt_of_mem`).
2. **Critical-point step**: across any step `[t₀, t₁]` with no critical points
   `val k ∈ (t₀, t₁)`, strict convexity persists at `t₁` (`valProfileSlopeStrict_step`).

## Main definitions

None (builds on `NearSteinbergDeformation`).

## Main results

* `PaperLib.ModularForm.GhostSeries.valProfileSlopeStrict_lt_of_mem`
* `PaperLib.ModularForm.GhostSeries.valProfileSlopeStrict_step`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5, Theorem 5.19.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 1. General-triple convexity and exact `Δ'` chord identity -/

private lemma two_mul_lt_seven_pow (r : ℕ) (hr : 1 ≤ r) : 2 * r < 7 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · decide
    · have ih' := ih (by omega)
      rw [pow_succ]
      omega

private lemma padicNormAddVal_weight_sub_symm {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp2 : p ≠ 2)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  rw [padicNormAddVal_weight_sub_eq_factorization hp2 hne,
    padicNormAddVal_weight_sub_eq_factorization hp2 hne.symm]
  congr 3
  rw [← Int.natAbs_neg ((k₁ : ℤ) - (k₂ : ℤ)), neg_sub]

/-- Any three points `m₁ < m < m₂` (not necessarily consecutive) in `valProfileVertexSet` satisfy
strict slope convexity whenever `ValProfileSlopeStrict` holds at `t`. -/
theorem valProfileSlopeStrict_lt_of_mem {p a s B_cut N_cut : ℕ} [Fact p.Prime] {val : ℕ → ℝ}
    {t : ℝ} (hstrict : ValProfileSlopeStrict p a s B_cut N_cut val t) {m₁ m m₂ : ℕ}
    (hm₁ : m₁ ∈ valProfileVertexSet p a s B_cut N_cut val t)
    (hm : m ∈ valProfileVertexSet p a s B_cut N_cut val t)
    (hm₂ : m₂ ∈ valProfileVertexSet p a s B_cut N_cut val t) (hlt1 : m₁ < m) (hlt2 : m < m₂) :
    ((m₂ - m : ℕ) : ℝ) *
        (valProfileSum p a s B_cut val t m - valProfileSum p a s B_cut val t m₁) <
      ((m - m₁ : ℕ) : ℝ) *
        (valProfileSum p a s B_cut val t m₂ - valProfileSum p a s B_cut val t m) := by
  let V := valProfileVertexSet p a s B_cut N_cut val t
  let f := valProfileSum p a s B_cut val t
  have hgen : ∀ n : ℕ, ∀ x y z : ℕ, x ∈ V → y ∈ V → z ∈ V → x < y → y < z →
      (V.filter fun w ↦ x < w ∧ w < z).card ≤ n →
      ((z - y : ℕ) : ℝ) * (f y - f x) < ((y - x : ℕ) : ℝ) * (f z - f y) := by
    intro n
    induction n with
    | zero =>
      intro x y z hx hy hz hxy hyz hcard
      have hnone : ∀ w : ℕ, ¬ (w ∈ V ∧ x < w ∧ w < z) := by
        intro w hw
        have hmem : w ∈ V.filter fun u ↦ x < u ∧ u < z := Finset.mem_filter.mpr hw
        have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
        omega
      exact hstrict x y z hx hy hz hxy hyz
        (fun w h1 h2 hV ↦ hnone w ⟨hV, h1, h2.trans hyz⟩)
        (fun w h1 h2 hV ↦ hnone w ⟨hV, hxy.trans h1, h2⟩)
    | succ n ih =>
      intro x y z hx hy hz hxy hyz hcard
      by_cases hL : ∃ w ∈ V, x < w ∧ w < y
      · obtain ⟨w, hw, hxw, hwy⟩ := hL
        have hc1 : (V.filter fun u ↦ x < u ∧ u < y).card <
            (V.filter fun u ↦ x < u ∧ u < z).card := by
          refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
          · rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, hu.2.1, hu.2.2.trans hyz⟩
          · intro hsub
            have hmy : y ∈ V.filter fun u ↦ x < u ∧ u < z := Finset.mem_filter.mpr ⟨hy, hxy, hyz⟩
            have hny := (Finset.mem_filter.mp (hsub hmy)).2.2
            omega
        have hc2 : (V.filter fun u ↦ w < u ∧ u < z).card <
            (V.filter fun u ↦ x < u ∧ u < z).card := by
          refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
          · rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, hxw.trans hu.2.1, hu.2.2⟩
          · intro hsub
            have hmw : w ∈ V.filter fun u ↦ x < u ∧ u < z :=
              Finset.mem_filter.mpr ⟨hw, hxw, hwy.trans hyz⟩
            have hnw := (Finset.mem_filter.mp (hsub hmw)).2.1
            omega
        have ih1 := ih x w y hx hw hy hxw hwy (by omega)
        have ih2 := ih w y z hw hy hz hwy hyz (by omega)
        have hdy : (0 : ℝ) < ((y - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y - w)
        have hdz : (0 : ℝ) < ((z - y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - y)
        have hsum_xy : ((y - x : ℕ) : ℝ) = ((w - x : ℕ) : ℝ) + ((y - w : ℕ) : ℝ) := by
          exact_mod_cast (by omega : y - x = (w - x) + (y - w))
        have hstep1 : ((y - w : ℕ) : ℝ) * (f y - f x) <
            ((y - x : ℕ) : ℝ) * (f y - f w) := by
          rw [hsum_xy]; linarith
        have hmul1 := mul_lt_mul_of_pos_left hstep1 hdz
        have hmul2 := mul_lt_mul_of_pos_left ih2 (by linarith : (0 : ℝ) < ((y - x : ℕ) : ℝ))
        have hcomb : ((y - w : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f y - f x)) <
            ((y - w : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f z - f y)) := by
          calc
            ((y - w : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f y - f x))
              = ((z - y : ℕ) : ℝ) * (((y - w : ℕ) : ℝ) * (f y - f x)) := by ring
            _ < ((z - y : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f y - f w)) := hmul1
            _ = ((y - x : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f y - f w)) := by ring
            _ < ((y - x : ℕ) : ℝ) * (((y - w : ℕ) : ℝ) * (f z - f y)) := hmul2
            _ = ((y - w : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f z - f y)) := by ring
        exact lt_of_mul_lt_mul_left hcomb hdy.le
      · by_cases hR : ∃ w ∈ V, y < w ∧ w < z
        · obtain ⟨w, hw, hyw, hwz⟩ := hR
          have hc1 : (V.filter fun u ↦ x < u ∧ u < w).card <
              (V.filter fun u ↦ x < u ∧ u < z).card := by
            refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
            · rw [Finset.mem_filter] at hu ⊢
              exact ⟨hu.1, hu.2.1, hu.2.2.trans hwz⟩
            · intro hsub
              have hmw : w ∈ V.filter fun u ↦ x < u ∧ u < z :=
                Finset.mem_filter.mpr ⟨hw, hxy.trans hyw, hwz⟩
              have hnw := (Finset.mem_filter.mp (hsub hmw)).2.2
              omega
          have hc2 : (V.filter fun u ↦ y < u ∧ u < z).card <
              (V.filter fun u ↦ x < u ∧ u < z).card := by
            refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
            · rw [Finset.mem_filter] at hu ⊢
              exact ⟨hu.1, hxy.trans hu.2.1, hu.2.2⟩
            · intro hsub
              have hmy : y ∈ V.filter fun u ↦ x < u ∧ u < z :=
                Finset.mem_filter.mpr ⟨hy, hxy, hyz⟩
              have hny := (Finset.mem_filter.mp (hsub hmy)).2.1
              omega
          have ih1 := ih x y w hx hy hw hxy hyw (by omega)
          have ih2 := ih y w z hy hw hz hyw hwz (by omega)
          have hdx : (0 : ℝ) < ((y - x : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y - x)
          have hdy : (0 : ℝ) < ((w - y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - y)
          have hsum_yz : ((z - y : ℕ) : ℝ) = ((w - y : ℕ) : ℝ) + ((z - w : ℕ) : ℝ) := by
            exact_mod_cast (by omega : z - y = (w - y) + (z - w))
          have hstep2 : ((z - y : ℕ) : ℝ) * (f w - f y) <
              ((w - y : ℕ) : ℝ) * (f z - f y) := by
            rw [hsum_yz]; linarith
          have hmul1 := mul_lt_mul_of_pos_left ih1 (by linarith : (0 : ℝ) < ((z - y : ℕ) : ℝ))
          have hmul2 := mul_lt_mul_of_pos_left hstep2 hdx
          have hcomb : ((w - y : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f y - f x)) <
              ((w - y : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f z - f y)) := by
            calc
              ((w - y : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f y - f x))
                = ((z - y : ℕ) : ℝ) * (((w - y : ℕ) : ℝ) * (f y - f x)) := by ring
              _ < ((z - y : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f w - f y)) := hmul1
              _ = ((y - x : ℕ) : ℝ) * (((z - y : ℕ) : ℝ) * (f w - f y)) := by ring
              _ < ((y - x : ℕ) : ℝ) * (((w - y : ℕ) : ℝ) * (f z - f y)) := hmul2
              _ = ((w - y : ℕ) : ℝ) * (((y - x : ℕ) : ℝ) * (f z - f y)) := by ring
          exact lt_of_mul_lt_mul_left hcomb hdy.le
        · exact hstrict x y z hx hy hz hxy hyz
            (fun w h1 h2 hV ↦ hL ⟨w, hV, h1, h2⟩)
            (fun w h1 h2 hV ↦ hR ⟨w, hV, h1, h2⟩)
  exact hgen _ m₁ m m₂ hm₁ hm hm₂ hlt1 hlt2 le_rfl

private noncomputable def profileChordDiff (f : ℕ → ℝ) (m₁ m m₂ : ℕ) : ℝ :=
  ((m - m₁ : ℕ) : ℝ) * (f m₂ - f m) - ((m₂ - m : ℕ) : ℝ) * (f m - f m₁)

private lemma valProfileSum_eval (p a s B_cut : ℕ) (val : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    valProfileSum p a s B_cut val t m =
      ∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ) * valProfileAt val t k :=
  rfl

private lemma profileChordDiff_valProfileSum {p a s B_cut : ℕ} (val : ℕ → ℝ) (t : ℝ)
    {m₁ m m₂ : ℕ} (hlt1 : m₁ ≤ m) (hlt2 : m ≤ m₂) :
    profileChordDiff (valProfileSum p a s B_cut val t) m₁ m m₂ =
      ∑ k ∈ Finset.range B_cut,
        (ghostExpChordDiff p a s m₁ m m₂ k : ℝ) * valProfileAt val t k := by
  have hd1 : ((m - m₁ : ℕ) : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hlt1
  have hd2 : ((m₂ - m : ℕ) : ℝ) = (m₂ : ℝ) - (m : ℝ) := Nat.cast_sub hlt2
  dsimp [profileChordDiff]
  simp_rw [valProfileSum_eval, ghostExpChordDiff_eq_sub]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hd1, hd2]
  push_cast
  ring

private lemma ghostDeltaPrime_eq_sum_range {p a s B_cut : ℕ} [Fact p.Prime] (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) {n' : ℕ} (hB : ghostSupportBound p n' ≤ B_cut) (k : ℕ) :
    ghostDeltaPrime p a s k ((n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)) =
      (∑ k' ∈ (Finset.range B_cut).erase k, (ghostExp p a s n' k' : ℝ) *
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) -
        ((ghostWeight p a s k : ℝ) - 2) / 2 *
          (((n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s) : ℤ) : ℝ) := by
  have hp2 : p ≠ 2 := by omega
  set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
  rw [ghostDeltaPrime_eq]
  have hidx : ((k : ℤ) + 1 - deltaShift p a s + ((n' : ℤ) - c)).toNat = n' := by
    dsimp [c]; omega
  rw [hidx]
  set S := (Finset.range (ghostSupportBound p n')).erase k
  have hsub : S ⊆ (Finset.range B_cut).erase k :=
    Finset.erase_subset_erase k (Finset.range_mono hB)
  have hev :
      (((∏ k' ∈ S, (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
            ghostExp p a s n' k').eval
          (weightPoint p (ghostWeight p a s k : ℤ)) : ℤ_[p]) : ℚ_[p]) =
        ∏ k' ∈ S,
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n' k' := by
    change (algebraMap ℤ_[p] ℚ_[p])
      ((∏ k' ∈ S, (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
          ghostExp p a s n' k').eval (weightPoint p (ghostWeight p a s k : ℤ))) = _
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, map_prod, map_pow, map_sub]
    rfl
  have hprod : ∀ T : Finset ℕ, (∀ k' ∈ T, k' ≠ k) →
      (padicNormAddVal p ℚ_[p] (∏ k' ∈ T,
        (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
          ghostExp p a s n' k')).untop₀ =
      ∑ k' ∈ T, (ghostExp p a s n' k' : ℝ) *
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k' T hk' ih =>
      have hk'ne : k' ≠ k := hT k' (Finset.mem_insert_self _ _)
      have h1 : (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p])) ^
          ghostExp p a s n' k' ≠ 0 :=
        pow_ne_zero _ (ghostWeight_point_sub_ne_zero hp2 a s hk'ne.symm)
      have h2 : (∏ j ∈ T,
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s j : ℤ) : ℚ_[p]) : ℚ_[p])) ^
            ghostExp p a s n' j) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        exact pow_ne_zero _
          (ghostWeight_point_sub_ne_zero hp2 a s (hT j (Finset.mem_insert_of_mem hj)).symm)
      rw [Finset.prod_insert hk', Finset.sum_insert hk']
      have hmul : (padicNormAddVal p ℚ_[p]
          ((((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p])) ^
              ghostExp p a s n' k' *
            ∏ j ∈ T, (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s j : ℤ) : ℚ_[p]) : ℚ_[p])) ^
              ghostExp p a s n' j)).untop₀ =
          (padicNormAddVal p ℚ_[p]
            ((((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p])) ^
              ghostExp p a s n' k')).untop₀ +
          (padicNormAddVal p ℚ_[p]
            (∏ j ∈ T, (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s j : ℤ) : ℚ_[p]) : ℚ_[p])) ^
              ghostExp p a s n' j)).untop₀ := by
        rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero h1,
          padicNormAddVal_apply_of_ne_zero h2, ← WithTop.coe_add, WithTop.untop₀_coe,
          WithTop.untop₀_coe, WithTop.untop₀_coe]
      rw [hmul, ih (fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)),
        padicNormAddVal_pow_untop₀ (ghostWeight_point_sub_ne_zero hp2 a s hk'ne.symm)]
  have hsum_ext :
      (∑ k' ∈ S, (ghostExp p a s n' k' : ℝ) *
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p]))).untop₀) =
      ∑ k' ∈ (Finset.range B_cut).erase k, (ghostExp p a s n' k' : ℝ) *
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p]))).untop₀ := by
    refine Finset.sum_subset hsub fun k' hk' hk'_not ↦ ?_
    have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
    have hge : ghostSupportBound p n' ≤ k' := by
      by_contra hlt
      exact hk'_not (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩)
    rw [ghostExp_eq_zero_of_ge_bound hp ha hs hge, Nat.cast_zero, zero_mul]
  rw [hev, hprod S (fun k' hk' ↦ (Finset.mem_erase.mp hk').1), hsum_ext]

private lemma valProfileSum_eq_deltaPrime_add_sum {p a s B_cut N_cut : ℕ} [Fact p.Prime]
    (hp : 2 < p) (ha : a < p - 1) (hs : s < p - 1) {val : ℕ → ℝ} {t₁ : ℝ}
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut)
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {kStar : ℕ} (hkStar : kStar ∈ (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k)
    {n' : ℕ} (hn' : n' ≤ N_cut) :
    valProfileSum p a s B_cut val t₁ n' =
      (ghostExp p a s n' kStar : ℝ) * t₁ +
        ghostDeltaPrime p a s kStar ((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s)) +
        (((ghostWeight p a s kStar : ℝ) - 2) / 2) *
          (((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) : ℤ) : ℝ) +
        ∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
          (ghostExp p a s n' k' : ℝ) *
            (t₁ - (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hk_mem, hk_ge⟩ := Finset.mem_filter.mp hkStar
  have hB_n' : ghostSupportBound p n' ≤ B_cut := by
    refine le_trans ?_ hB_cut
    rw [ghostSupportBound_eq, ghostSupportBound_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [ghostDeltaPrime_eq_sum_range hp ha hs hB_n' kStar]
  rw [valProfileSum_eval]
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have hval_k : valProfileAt val t₁ kStar = t₁ := min_eq_left hk_ge
  let B_r := (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k
  have hdiff_sum :
      (∑ k' ∈ (Finset.range B_cut).erase kStar,
          (ghostExp p a s n' k' : ℝ) * valProfileAt val t₁ k') -
        (∑ k' ∈ (Finset.range B_cut).erase kStar,
          (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
      ∑ k' ∈ B_r.erase kStar,
        (ghostExp p a s n' k' : ℝ) *
          (t₁ - (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
    rw [← Finset.sum_sub_distrib]
    have hsub_set : B_r.erase kStar ⊆ (Finset.range B_cut).erase kStar :=
      Finset.erase_subset_erase kStar (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub_set]
    · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hk'_ge : t₁ ≤ val k' := (Finset.mem_filter.mp (Finset.mem_erase.mp hk').2).2
      rw [show valProfileAt val t₁ k' = t₁ from min_eq_left hk'_ge]
      ring
    · intro k' hk' hk'_not
      have hne : k' ≠ kStar := (Finset.mem_erase.mp hk').1
      have hk'_range : k' ∈ Finset.range B_cut := (Finset.mem_erase.mp hk').2
      have hlt_t1 : val k' < t₁ := by
        by_contra hge
        exact hk'_not (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hk'_range, not_lt.mp hge⟩⟩)
      have hval_eq : valProfileAt val t₁ k' = val k' := min_eq_right hlt_t1.le
      have hwt_eq := hval_lt_eq k' kStar hne (hlt_t1.trans_le hk_ge)
      rw [hval_eq, hwt_eq, padicNormAddVal_weight_sub_symm hp2 hne, sub_self]
  rw [hval_k]
  linarith

private lemma profileChordDiff_valProfileSum_eq_deltaPrime {p a s B_cut N_cut : ℕ} [Fact p.Prime]
    (hp : 2 < p) (ha : a < p - 1) (hs : s < p - 1) {val : ℕ → ℝ} {t₁ : ℝ}
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut)
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {kStar : ℕ} (hkStar : kStar ∈ (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k)
    {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ N_cut) :
    profileChordDiff (valProfileSum p a s B_cut val t₁) x y z =
      (ghostExpChordDiff p a s x y z kStar : ℝ) * t₁ +
        profileChordDiff
          (fun n' ↦ ghostDeltaPrime p a s kStar ((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s)))
          x y z +
        ∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
          (ghostExpChordDiff p a s x y z k' : ℝ) *
            (t₁ - (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
  have hfx := valProfileSum_eq_deltaPrime_add_sum hp ha hs hB_cut hval_lt_eq hkStar
    (hxy.trans (hyz.trans hz))
  have hfy := valProfileSum_eq_deltaPrime_add_sum hp ha hs hB_cut hval_lt_eq hkStar (hyz.trans hz)
  have hfz := valProfileSum_eq_deltaPrime_add_sum hp ha hs hB_cut hval_lt_eq hkStar hz
  have hdyx : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := Nat.cast_sub hxy
  have hdzy : ((z - y : ℕ) : ℝ) = (z : ℝ) - (y : ℝ) := Nat.cast_sub hyz
  dsimp [profileChordDiff]
  rw [hfx, hfy, hfz]
  set α : ℝ := ((ghostWeight p a s kStar : ℝ) - 2) / 2
  set c : ℤ := (kStar : ℤ) + 1 - deltaShift p a s
  have hlin : ((y - x : ℕ) : ℝ) * (α * (((z : ℤ) - c : ℤ) : ℝ) - α * (((y : ℤ) - c : ℤ) : ℝ)) -
      ((z - y : ℕ) : ℝ) * (α * (((y : ℤ) - c : ℤ) : ℝ) - α * (((x : ℤ) - c : ℤ) : ℝ)) = 0 := by
    rw [hdyx, hdzy]; push_cast; ring
  have hsum_k' :
      ((y - x : ℕ) : ℝ) *
          ((∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
              (ghostExp p a s z k' : ℝ) * (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)) -
            ∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
              (ghostExp p a s y k' : ℝ) * (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)) -
        ((z - y : ℕ) : ℝ) *
          ((∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
              (ghostExp p a s y k' : ℝ) * (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)) -
            ∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
              (ghostExp p a s x k' : ℝ) * (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)) =
      ∑ k' ∈ ((Finset.range B_cut).filter fun k ↦ t₁ ≤ val k).erase kStar,
        (ghostExpChordDiff p a s x y z k' : ℝ) *
          (t₁ - (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [ghostExpChordDiff_eq_sub]
    rw [hdyx, hdzy]
    push_cast
    ring
  have hmain_k :
      ((y - x : ℕ) : ℝ) * ((ghostExp p a s z kStar : ℝ) * t₁ - (ghostExp p a s y kStar : ℝ) * t₁) -
        ((z - y : ℕ) : ℝ) *
          ((ghostExp p a s y kStar : ℝ) * t₁ - (ghostExp p a s x kStar : ℝ) * t₁) =
      (ghostExpChordDiff p a s x y z kStar : ℝ) * t₁ := by
    rw [ghostExpChordDiff_eq_sub]
    rw [hdyx, hdzy]
    push_cast
    ring
  linarith

/-! ### 2. Exponent bounds and classification helpers for `valProfileSlopeStrict_step` -/

private lemma ghostExp_eq_half_sub_dist {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1) (k n' : ℕ)
    (h_abs : |(n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)| <
      ((newClassicalRank p a s k / 2).toNat : ℤ)) :
    (ghostExp p a s n' k : ℤ) =
      ((newClassicalRank p a s k / 2).toNat : ℤ) -
        |(n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)| := by
  set L_max := (newClassicalRank p a s k / 2).toNat
  have hnew_even : newClassicalRank p a s k = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k
    have hnn : 0 ≤ newClassicalRank p a s k := by
      have := abs_nonneg ((n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s))
      dsimp [L_max] at h_abs; omega
    dsimp [L_max]; omega
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp hs k
  have hnew_eq := newClassicalRank_eq p a s k
  have hn'_pos : n' ≠ 0 := by have := abs_lt.mp h_abs; omega
  rw [ghostExp_eq]
  simp only [hn'_pos, ↓reduceIte]
  have hcond : unramifiedClassicalRank p a s k < (n' : ℤ) ∧
      (n' : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k := by
    have := abs_lt.mp h_abs; omega
  rw [ite_eq_left hcond]
  rcases le_total ((n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)) 0 with hle0 | hge0
  · have habs : |(n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)| =
        ((k : ℤ) + 1 - deltaShift p a s) - (n' : ℤ) := by rw [abs_of_nonpos hle0]; ring
    have hmin : min ((n' : ℤ) - unramifiedClassicalRank p a s k)
        (2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (n' : ℤ)) =
        (n' : ℤ) - unramifiedClassicalRank p a s k := min_eq_left (by omega)
    rw [hmin, habs]
    have hval : (n' : ℤ) - unramifiedClassicalRank p a s k =
        (L_max : ℤ) - (((k : ℤ) + 1 - deltaShift p a s) - (n' : ℤ)) := by omega
    rw [hval]
    exact Int.toNat_of_nonneg (by omega)
  · have habs : |(n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)| =
        (n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s) := abs_of_nonneg hge0
    have hmin : min ((n' : ℤ) - unramifiedClassicalRank p a s k)
        (2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (n' : ℤ)) =
        2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (n' : ℤ) :=
      min_eq_right (by omega)
    rw [hmin, habs]
    have hval : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k -
        (n' : ℤ) = (L_max : ℤ) - ((n' : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)) := by omega
    rw [hval]
    exact Int.toNat_of_nonneg (by omega)

private lemma ghostExpChordDiff_interval_left_bounds {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    {m₁ m m₂ kStar LStar : ℕ} (hlt1 : m₁ < m) (hlt2 : m < m₂) (hL1 : 1 ≤ LStar)
    (hL_le : LStar ≤ (newClassicalRank p a s kStar / 2).toNat)
    (hm₁ : (m₁ : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s - (LStar : ℤ))
    (hm : (m : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s + (LStar : ℤ)) :
    (LStar = (newClassicalRank p a s kStar / 2).toNat → ghostExpChordDiff p a s m₁ m m₂ kStar = 0) ∧
    (LStar < (newClassicalRank p a s kStar / 2).toNat →
      -((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) ≤ ghostExpChordDiff p a s m₁ m m₂ kStar ∧
        ghostExpChordDiff p a s m₁ m m₂ kStar < 0) := by
  set L_max := (newClassicalRank p a s kStar / 2).toNat
  set c : ℤ := (kStar : ℤ) + 1 - deltaShift p a s
  have hnew_even : newClassicalRank p a s kStar = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s kStar
    have hnn : 0 ≤ newClassicalRank p a s kStar := by dsimp [L_max] at hL_le; omega
    dsimp [L_max]; omega
  have hdur : unramifiedClassicalRank p a s kStar = c - (L_max : ℤ) := by
    have := newClassicalRank_eq p a s kStar; dsimp [c] at *; omega
  constructor
  · intro heq
    have hm1_e : ghostExp p a s m₁ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    have hm_e : ghostExp p a s m kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    have hm2_e : ghostExp p a s m₂ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    rw [ghostExpChordDiff_eq_sub]; rw [hm1_e, hm_e, hm2_e, Nat.cast_zero]; ring
  · intro hlt
    have hm1_val : (ghostExp p a s m₁ kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
      have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m₁ (by
        rw [show (m₁ : ℤ) - c = -(LStar : ℤ) by omega, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hlt)
      rwa [show (m₁ : ℤ) - c = -(LStar : ℤ) by omega, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have hm_val : (ghostExp p a s m kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
      have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m (by
        rw [show (m : ℤ) - c = (LStar : ℤ) by omega, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hlt)
      rwa [show (m : ℤ) - c = (LStar : ℤ) by omega, abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have hm2_bounds :
        (L_max : ℤ) - (LStar : ℤ) - ((m₂ : ℤ) - (m : ℤ)) ≤ (ghostExp p a s m₂ kStar : ℤ) ∧
          (ghostExp p a s m₂ kStar : ℤ) ≤ (L_max : ℤ) - (LStar : ℤ) - 1 := by
      by_cases hlt_hi : (m₂ : ℤ) < c + (L_max : ℤ)
      · have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m₂ (by
          dsimp [c] at hlt_hi ⊢; rw [abs_lt]; omega)
        rw [abs_of_nonneg (by omega)] at h1
        omega
      · have hm2_zero : ghostExp p a s m₂ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
        rw [hm2_zero, Nat.cast_zero]; omega
    have h1 : (m : ℤ) - (m₁ : ℤ) > 0 := by omega
    rw [ghostExpChordDiff_eq_sub]
    rw [hm1_val, hm_val, sub_self, mul_zero, sub_zero]
    refine ⟨?_, mul_neg_of_pos_of_neg h1 (by omega)⟩
    calc -((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ))
        = ((m : ℤ) - (m₁ : ℤ)) * (-((m₂ : ℤ) - (m : ℤ))) := by ring
      _ ≤ ((m : ℤ) - (m₁ : ℤ)) * ((ghostExp p a s m₂ kStar : ℤ) - ((L_max : ℤ) - (LStar : ℤ))) :=
        mul_le_mul_of_nonneg_left (by omega) h1.le

private lemma ghostExpChordDiff_interval_right_bounds {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    {m₁ m m₂ kStar LStar : ℕ} (hlt1 : m₁ < m) (hlt2 : m < m₂) (hL1 : 1 ≤ LStar)
    (hL_le : LStar ≤ (newClassicalRank p a s kStar / 2).toNat)
    (hm : (m : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s - (LStar : ℤ))
    (hm₂ : (m₂ : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s + (LStar : ℤ)) :
    (LStar = (newClassicalRank p a s kStar / 2).toNat → ghostExpChordDiff p a s m₁ m m₂ kStar = 0) ∧
    (LStar < (newClassicalRank p a s kStar / 2).toNat →
      -((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) ≤ ghostExpChordDiff p a s m₁ m m₂ kStar ∧
        ghostExpChordDiff p a s m₁ m m₂ kStar < 0) := by
  set L_max := (newClassicalRank p a s kStar / 2).toNat
  set c : ℤ := (kStar : ℤ) + 1 - deltaShift p a s
  have hnew_even : newClassicalRank p a s kStar = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s kStar
    have hnn : 0 ≤ newClassicalRank p a s kStar := by dsimp [L_max] at hL_le; omega
    dsimp [L_max]; omega
  have hdur : unramifiedClassicalRank p a s kStar = c - (L_max : ℤ) := by
    have := newClassicalRank_eq p a s kStar; dsimp [c] at *; omega
  constructor
  · intro heq
    have hm1_e : ghostExp p a s m₁ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    have hm_e : ghostExp p a s m kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    have hm2_e : ghostExp p a s m₂ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    rw [ghostExpChordDiff_eq_sub]; rw [hm1_e, hm_e, hm2_e, Nat.cast_zero]; ring
  · intro hlt
    have hm_val : (ghostExp p a s m kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
      have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m (by
        rw [show (m : ℤ) - c = -(LStar : ℤ) by omega, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hlt)
      rwa [show (m : ℤ) - c = -(LStar : ℤ) by omega, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have hm2_val : (ghostExp p a s m₂ kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
      have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m₂ (by
        rw [show (m₂ : ℤ) - c = (LStar : ℤ) by omega, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hlt)
      rwa [show (m₂ : ℤ) - c = (LStar : ℤ) by omega, abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have hm1_bounds :
        (L_max : ℤ) - (LStar : ℤ) - ((m : ℤ) - (m₁ : ℤ)) ≤ (ghostExp p a s m₁ kStar : ℤ) ∧
          (ghostExp p a s m₁ kStar : ℤ) ≤ (L_max : ℤ) - (LStar : ℤ) - 1 := by
      by_cases hgt_ur : unramifiedClassicalRank p a s kStar < (m₁ : ℤ)
      · have h1 := ghostExp_eq_half_sub_dist (a := a) hp hs kStar m₁ (by rw [abs_lt]; omega)
        rw [abs_of_nonpos (by omega)] at h1
        omega
      · have hm1_zero : ghostExp p a s m₁ kStar = 0 := ghostExp_eq_zero_of_not_mem (by omega)
        rw [hm1_zero, Nat.cast_zero]; omega
    have h2 : (m₂ : ℤ) - (m : ℤ) > 0 := by omega
    rw [ghostExpChordDiff_eq_sub]
    rw [hm_val, hm2_val, sub_self, mul_zero, zero_sub]
    refine ⟨?_, neg_lt_zero.mpr (mul_pos h2 (by omega))⟩
    have hle : ((m₂ : ℤ) - (m : ℤ)) * ((L_max : ℤ) - (LStar : ℤ) - (ghostExp p a s m₁ kStar : ℤ)) ≤
        ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) := by
      calc ((m₂ : ℤ) - (m : ℤ)) * ((L_max : ℤ) - (LStar : ℤ) - (ghostExp p a s m₁ kStar : ℤ))
          ≤ ((m₂ : ℤ) - (m : ℤ)) * ((m : ℤ) - (m₁ : ℤ)) :=
            mul_le_mul_of_nonneg_left (by omega) h2.le
        _ = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) := mul_comm _ _
    linarith

private lemma step_center_chord_pos {p a s B_cut N_cut : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {val : ℕ → ℝ} {t₁ : ℝ}
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut)
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℚ_[p]) : ℚ_[p]))).untop₀)
    {m₁ m m₂ kStar : ℕ} (hm : m ∈ valProfileVertexSet p a s B_cut N_cut val t₁)
    (hm₂_cut : m₂ ≤ N_cut) (hm1_e : m₁ = m - 1) (hm2_eq : m₂ = m + 1) (hlt1 : m₁ < m)
    (hkStar : kStar ∈ (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k)
    (hcStar : (kStar : ℤ) + 1 - deltaShift p a s = (m : ℤ))
    (hsum_neg : ∑ k ∈ (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k,
      ghostExpChordDiff p a s m₁ m m₂ k < 0) :
    0 < profileChordDiff (valProfileSum p a s B_cut val t₁) m₁ m m₂ := by
  classical
  have hp2 : 2 < p := by omega
  have hp5 : 5 ≤ p := by omega
  let B_r := (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k
  have hk_range : kStar ∈ Finset.range B_cut := (Finset.mem_filter.mp hkStar).1
  have hk_ge : t₁ ≤ val kStar := (Finset.mem_filter.mp hkStar).2
  have hsd_eq : ∀ k' : ℕ, ghostExpChordDiff p a s m₁ m m₂ k' =
      ((ghostExp p a s (m + 1) k' : ℤ) - 2 * (ghostExp p a s m k' : ℤ) +
        (ghostExp p a s (m - 1) k' : ℤ)) := fun k' ↦ by
    have hm_sub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub (by omega : 1 ≤ m)
    rw [ghostExpChordDiff_eq_sub]; rw [hm1_e, hm2_eq, hm_sub]; push_cast; ring
  have hkStar_diff_neg : ghostExpChordDiff p a s m₁ m m₂ kStar < 0 := by
    by_contra hk_nn
    have hother_nn : ∀ k' ∈ B_r.erase kStar, 0 ≤ ghostExpChordDiff p a s m₁ m m₂ k' := by
      intro k' hk'
      have hne : k' ≠ kStar := (Finset.mem_erase.mp hk').1
      rw [hsd_eq, ghostExp_secondDiff_eq hp5 ha1 ha2 hs (by omega : 1 ≤ m) k']
      split_ifs <;> omega
    have hsum_split : ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k =
        ghostExpChordDiff p a s m₁ m m₂ kStar +
          ∑ k' ∈ B_r.erase kStar, ghostExpChordDiff p a s m₁ m m₂ k' :=
      (Finset.add_sum_erase B_r _ hkStar).symm
    have hsum_er := Finset.sum_nonneg hother_nn
    change ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k < 0 at hsum_neg
    omega
  have hnew_pos : 0 < newClassicalRank p a s kStar := by
    by_contra h0
    have hnn := newClassicalRank_nonneg hp5 ha1 ha2 hs kStar
    have heq0 : newClassicalRank p a s kStar = 0 := by omega
    rw [hsd_eq, ghostExp_secondDiff_eq hp5 ha1 ha2 hs (by omega : 1 ≤ m) kStar] at hkStar_diff_neg
    simp [heq0] at hkStar_diff_neg
  set L_max := (newClassicalRank p a s kStar / 2).toNat
  have hL_max_pos : 1 ≤ L_max := by have := newClassicalRank_eq p a s kStar; dsimp [L_max]; omega
  have hdiff_kStar : ghostExpChordDiff p a s m₁ m m₂ kStar = -2 := by
    have hnew_e := newClassicalRank_eq p a s kStar
    have hur_ne : (m : ℤ) ≠ unramifiedClassicalRank p a s kStar := by omega
    have hhi_ne : (m : ℤ) ≠ 2 * (kStar : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s kStar := by omega
    rw [hsd_eq, ghostExp_secondDiff_eq hp5 ha1 ha2 hs (by omega : 1 ≤ m) kStar,
      ite_eq_left hnew_pos, ite_eq_left hcStar.symm, ite_eq_right hur_ne, ite_eq_right hhi_ne]
    ring
  have hrad0 : valNearSteinbergRadius p a s (valProfileAt val t₁) kStar = 0 := by
    by_contra hrad_pos
    have hm_in : (m : ℝ) ∈ valNearSteinbergInterval p a s (valProfileAt val t₁) kStar := by
      rw [mem_valNearSteinbergInterval_iff (by omega)]
      have hL_r : (1 : ℝ) ≤ (valNearSteinbergRadius p a s (valProfileAt val t₁) kStar : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ valNearSteinbergRadius p a s (valProfileAt val t₁) kStar)
      have hm_c : (((kStar : ℤ) + 1 - deltaShift p a s : ℤ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hcStar
      rw [hm_c]; exact ⟨by linarith, by linarith⟩
    exact (mem_valProfileVertexSet_iff.mp hm).2 kStar hk_range hm_in
  have ht1_lt_inc : t₁ < ghostDeltaIncrement p a s kStar 1 := by
    by_contra hge
    have hrad1 : 1 ≤ valNearSteinbergRadius p a s (valProfileAt val t₁) kStar := by
      rw [valNearSteinbergRadius_eq]
      refine Finset.le_sup (f := id) ?_
      simp only [@Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, hL_max_pos⟩, ?_⟩
      rw [show valProfileAt val t₁ kStar = t₁ from min_eq_left hk_ge]
      exact not_lt.mp hge
    omega
  have hk''_01 : ∀ k'' ∈ B_r.erase kStar,
      ghostExpChordDiff p a s m₁ m m₂ k'' = 0 ∨
        (ghostExpChordDiff p a s m₁ m m₂ k'' = 1 ∧
          (unramifiedClassicalRank p a s k'' = (m : ℤ) ∨
            2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k'' = (m : ℤ))) := by
    intro k'' hk''
    have hne : k'' ≠ kStar := (Finset.mem_erase.mp hk'').1
    rw [hsd_eq, ghostExp_secondDiff_eq hp5 ha1 ha2 hs (by omega : 1 ≤ m) k'']
    have hc_ne : (m : ℤ) ≠ (k'' : ℤ) + 1 - deltaShift p a s := by omega
    by_cases hpos'' : 0 < newClassicalRank p a s k''
    · rw [ite_eq_left hpos'', ite_eq_right hc_ne]
      have hne_both : ¬ (unramifiedClassicalRank p a s k'' = (m : ℤ) ∧
          2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'' = (m : ℤ)) := by
        intro hboth; rw [newClassicalRank_eq] at hpos''; omega
      by_cases hur_e : (m : ℤ) = unramifiedClassicalRank p a s k''
      · have hhi_ne : (m : ℤ) ≠ 2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'' := fun h ↦ hne_both ⟨hur_e.symm, h.symm⟩
        rw [ite_eq_left hur_e, ite_eq_right hhi_ne]
        exact Or.inr ⟨by ring, Or.inl hur_e.symm⟩
      · by_cases hhi_e : (m : ℤ) = 2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k''
        · rw [ite_eq_right hur_e, ite_eq_left hhi_e]
          exact Or.inr ⟨by ring, Or.inr hhi_e.symm⟩
        · rw [ite_eq_right hur_e, ite_eq_right hhi_e]; exact Or.inl (by ring)
    · rw [ite_eq_right hpos'']; exact Or.inl rfl
  let S₁ := (B_r.erase kStar).filter fun k'' ↦ ghostExpChordDiff p a s m₁ m m₂ k'' = 1
  have hS₁_card : S₁.card ≤ 1 := by
    have hsum_s : ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k = -2 + (S₁.card : ℤ) := by
      rw [← Finset.add_sum_erase B_r _ hkStar, hdiff_kStar]
      congr 1
      have hsub_S₁ : S₁ ⊆ B_r.erase kStar := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub_S₁]
      · calc ∑ k'' ∈ S₁, ghostExpChordDiff p a s m₁ m m₂ k''
            = ∑ _k'' ∈ S₁, (1 : ℤ) :=
              Finset.sum_congr rfl fun k'' hk'' ↦ (Finset.mem_filter.mp hk'').2
          _ = (S₁.card : ℤ) := by simp
      · intro k'' hk'' hk''_not
        rcases hk''_01 k'' hk'' with h0 | ⟨h1, _⟩
        · exact h0
        · exact False.elim (hk''_not (Finset.mem_filter.mpr ⟨hk'', h1⟩))
    change ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k < 0 at hsum_neg; omega
  have hvtx0 : IsGhostDeltaVertex p a s kStar 0 :=
    isGhostDeltaVertex_zero hp ha1 ha2 hs (by have := newClassicalRank_eq p a s kStar; omega)
  have hdp0 : ghostDeltaPrime p a s kStar 0 = ghostDelta p a s kStar 0 :=
    (ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx0).symm
  have hdp1_ge : ghostDelta p a s kStar 1 ≤ ghostDeltaPrime p a s kStar 1 :=
    ghostDelta_le_ghostDeltaPrime a s kStar (by
      rw [abs_one]; have := newClassicalRank_eq p a s kStar; dsimp [L_max] at hL_max_pos; omega)
  have hdp_m1 : ghostDeltaPrime p a s kStar (-1) = ghostDeltaPrime p a s kStar 1 :=
    ghostDeltaPrime_neg_eq hp ha1 ha2 hs kStar
      (by simp; have := newClassicalRank_eq p a s kStar; omega)
  have ha_lt : a < p - 1 := by omega
  have hcd_eq : profileChordDiff (valProfileSum p a s B_cut val t₁) m₁ m m₂ =
      -2 * t₁ + 2 * (ghostDeltaPrime p a s kStar 1 - ghostDelta p a s kStar 0) +
        ∑ k' ∈ B_r.erase kStar, (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
          (t₁ - (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
    rw [profileChordDiff_valProfileSum_eq_deltaPrime hp2 ha_lt hs hB_cut hval_lt_eq hkStar
      (by omega) (by omega) hm₂_cut, hdiff_kStar]
    have hcd_dp : profileChordDiff (fun n' ↦
          ghostDeltaPrime p a s kStar ((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s))) m₁ m m₂ =
        2 * (ghostDeltaPrime p a s kStar 1 - ghostDelta p a s kStar 0) := by
      dsimp [profileChordDiff]
      rw [show (m₁ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -1 by omega,
        show (m : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = 0 by omega,
        show (m₂ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = 1 by omega,
        hdp_m1, hdp0, show ((m - m₁ : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : m - m₁ = 1),
        show ((m₂ - m : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : m₂ - m = 1)]
      ring
    rw [hcd_dp]; push_cast; ring
  rw [hcd_eq]
  have hinc1_eq : ghostDeltaIncrement p a s kStar 1 =
      ghostDelta p a s kStar 1 - ghostDelta p a s kStar 0 := by
    rw [ghostDeltaIncrement_eq]; ring_nf
  rcases (by omega : S₁.card = 0 ∨ S₁.card = 1) with hcard0 | hcard1
  · have hzero_er : ∑ k' ∈ B_r.erase kStar, (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
        (t₁ - (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) = 0 := by
      refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      rcases hk''_01 k' hk' with h0 | ⟨h1, _⟩
      · simp [h0]
      · exfalso
        have hk'_mem : k' ∈ S₁ := Finset.mem_filter.mpr ⟨hk', h1⟩
        rw [Finset.card_eq_zero.mp hcard0] at hk'_mem; exact Finset.notMem_empty k' hk'_mem
    rw [hzero_er, add_zero]; linarith [hdp1_ge, hinc1_eq, ht1_lt_inc]
  · obtain ⟨k'', hk''_mem⟩ := Finset.card_eq_one.mp hcard1
    have hk''_S₁ : k'' ∈ S₁ := by rw [hk''_mem]; exact Finset.mem_singleton_self _
    have hk''_er : k'' ∈ B_r.erase kStar := (Finset.mem_filter.mp hk''_S₁).1
    have hk''_ne : k'' ≠ kStar := (Finset.mem_erase.mp hk''_er).1
    rcases (hk''_01 k'' hk''_er).resolve_left (by
      have := (Finset.mem_filter.mp hk''_S₁).2; omega) with ⟨hdiff1, hor_rank⟩
    have hsum_er : ∑ k' ∈ B_r.erase kStar, (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
        (t₁ - (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
        t₁ - (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k'' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
      rw [← Finset.add_sum_erase _ _ hk''_er, hdiff1, Int.cast_one, one_mul]
      have hrest0 : ∑ k' ∈ (B_r.erase kStar).erase k'',
          (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
            (t₁ - (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) = 0 := by
        refine Finset.sum_eq_zero fun k' hk' ↦ ?_
        have hk'_ne : k' ≠ k'' := (Finset.mem_erase.mp hk').1
        have hk'_er := (Finset.mem_erase.mp hk').2
        rcases hk''_01 k' hk'_er with h0 | ⟨h1, _⟩
        · simp [h0]
        · exfalso
          have : k' ∈ S₁ := Finset.mem_filter.mpr ⟨hk'_er, h1⟩
          rw [hk''_mem, Finset.mem_singleton] at this; exact hk'_ne this
      linarith [hrest0]
    have hp1_bd := (ghostDelta_sub_deltaPrime_bounds p hp ha1 ha2 hs kStar).1
      0 0 1 k'' le_rfl (by decide) (by decide)
      (by have := newClassicalRank_eq p a s kStar; omega) (by decide) hk''_ne
      (by rcases hor_rank with h | h <;> [left; right] <;> simp [h, hcStar])
    norm_num at hp1_bd; rw [hdp0] at hp1_bd; rw [hsum_er]
    linarith [hdp1_ge, hinc1_eq, ht1_lt_inc, hp1_bd]

/-- Advances `ValProfileSlopeStrict` across an interval `[t₀, t₁]` containing no `val k`
(`k < B_cut`) in the open interval `(t₀, t₁)`. -/
theorem valProfileSlopeStrict_step {p a s B_cut N_cut : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {val : ℕ → ℝ} {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁)
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut)
    (hno_crit : ∀ k ∈ Finset.range B_cut, ¬ (t₀ < val k ∧ val k < t₁))
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    (htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    (hstrict0 : ValProfileSlopeStrict p a s B_cut N_cut val t₀) :
    ValProfileSlopeStrict p a s B_cut N_cut val t₁ := by
  classical
  have hp2 : 2 < p := by omega
  have hp5 : 5 ≤ p := by omega
  have hp2_ne : p ≠ 2 := by omega
  intro m₁ m m₂ hm₁ hm hm₂ hlt1 hlt2 hcon1 hcon2
  have hmem_sub : ∀ x : ℕ, x ∈ valProfileVertexSet p a s B_cut N_cut val t₁ →
      x ∈ valProfileVertexSet p a s B_cut N_cut val t₀ := fun x hx ↦ by
    rw [mem_valProfileVertexSet_iff] at hx ⊢
    exact ⟨hx.1, fun k hk hmem ↦ hx.2 k hk
      (valNearSteinbergInterval_mono (p := p) a s (fun j ↦ min_le_min hlt.le le_rfl) k hmem)⟩
  have hm₁_sub := hmem_sub m₁ hm₁
  have hm_sub := hmem_sub m hm
  have hm₂_sub := hmem_sub m₂ hm₂
  have hD0_pos : 0 < profileChordDiff (valProfileSum p a s B_cut val t₀) m₁ m m₂ := by
    have hlt := valProfileSlopeStrict_lt_of_mem hstrict0 hm₁_sub hm_sub hm₂_sub hlt1 hlt2
    dsimp [profileChordDiff]; linarith
  suffices hD1_pos : 0 < profileChordDiff (valProfileSum p a s B_cut val t₁) m₁ m m₂ by
    dsimp [profileChordDiff] at hD1_pos; linarith
  let B_r : Finset ℕ := (Finset.range B_cut).filter fun k ↦ t₁ ≤ val k
  have hdiff_D :
      profileChordDiff (valProfileSum p a s B_cut val t₁) m₁ m m₂ -
        profileChordDiff (valProfileSum p a s B_cut val t₀) m₁ m m₂ =
      (t₁ - t₀) * (∑ k ∈ B_r, (ghostExpChordDiff p a s m₁ m m₂ k : ℝ)) := by
    rw [profileChordDiff_valProfileSum val t₁ hlt1.le hlt2.le]
    rw [profileChordDiff_valProfileSum val t₀ hlt1.le hlt2.le, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine (Finset.sum_subset (Finset.filter_subset (fun k ↦ t₁ ≤ val k) (Finset.range B_cut))
      fun k hk hk_not ↦ ?_).symm.trans ?_
    · have hlt_t1 : val k < t₁ := by
        by_contra hge
        exact hk_not (Finset.mem_filter.mpr ⟨hk, not_lt.mp hge⟩)
      have hle_t0 : val k ≤ t₀ := by
        by_contra hgt_t0
        exact hno_crit k hk ⟨not_le.mp hgt_t0, hlt_t1⟩
      rw [show valProfileAt val t₁ k = val k from min_eq_right hlt_t1.le,
        show valProfileAt val t₀ k = val k from min_eq_right hle_t0]
      ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : t₁ ≤ val k := (Finset.mem_filter.mp hk).2
      rw [show valProfileAt val t₁ k = t₁ from min_eq_left hk_ge,
        show valProfileAt val t₀ k = t₀ from min_eq_left (hlt.le.trans hk_ge)]
      ring
  by_cases hsum_nn : (0 : ℤ) ≤ ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k
  · have hsum_r : (0 : ℝ) ≤ ∑ k ∈ B_r, (ghostExpChordDiff p a s m₁ m m₂ k : ℝ) := by
      have : (0 : ℝ) ≤ ((∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k : ℤ) : ℝ) := by
        exact_mod_cast hsum_nn
      simpa using this
    linarith [mul_nonneg (sub_pos.mpr hlt).le hsum_r, hdiff_D]
  · have hsum_neg : ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k < 0 := lt_of_not_ge hsum_nn
    have ha_lt : a < p - 1 := by omega
    have hm₂_cut : m₂ ≤ N_cut := (mem_valProfileVertexSet_iff.mp hm₂).1
    have hcon_L := consec_eq_succ_or_interval_of_valProfile hp ha1 ha2 hs t₁ htri
      hm₁ hm hlt1 hcon1
    have hcon_R := consec_eq_succ_or_interval_of_valProfile hp ha1 ha2 hs t₁ htri
      hm hm₂ hlt2 hcon2
    have hexcl : ∀ k_int L_int : ℕ, 1 ≤ L_int →
        L_int = valNearSteinbergRadius p a s (valProfileAt val t₁) k_int →
        ∀ k ∈ B_r, k ≠ k_int →
          ((L_int : ℤ) < (k : ℤ) - (k_int : ℤ) ∨ (L_int : ℤ) < -((k : ℤ) - (k_int : ℤ))) ∧
          ((L_int : ℤ) ≤ unramifiedClassicalRank p a s k - ((k_int : ℤ) + 1 - deltaShift p a s) ∨
            (L_int : ℤ) ≤ -(unramifiedClassicalRank p a s k -
              ((k_int : ℤ) + 1 - deltaShift p a s))) ∧
          ((L_int : ℤ) ≤ (2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k) - ((k_int : ℤ) + 1 - deltaShift p a s) ∨
            (L_int : ℤ) ≤ -((2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k) - ((k_int : ℤ) + 1 - deltaShift p a s))) := by
      intro k_int L_int hL_int hL_eq k hk hne
      have hk_ge : t₁ ≤ val k := (Finset.mem_filter.mp hk).2
      have hspec := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
        (val := valProfileAt val t₁) (k_bullet := k_int) (by rw [← hL_eq]; exact hL_int)
      rw [← hL_eq] at hspec
      have hinc_le : ghostDeltaIncrement p a s k_int L_int ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k_int : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        have h1 : ghostDeltaIncrement p a s k_int L_int ≤ min (val k) (val k_int) :=
          le_min (hspec.2.2.1.trans ((min_le_left _ _).trans hk_ge))
            (hspec.2.2.1.trans (min_le_right _ _))
        exact h1.trans (htri k k_int hne)
      obtain ⟨h1, h2, h3⟩ := nearSteinberg_exclusion hp ha1 ha2 hs hne hL_int hspec.2.1 hinc_le
      exact ⟨lt_abs.mp h1, le_abs.mp h2, le_abs.mp h3⟩
    by_cases hcenter : ∃ kStar ∈ B_r, (kStar : ℤ) + 1 - deltaShift p a s = (m : ℤ)
    · obtain ⟨kStar, hkStar, hcStar⟩ := hcenter
      have hm1_eq : m = m₁ + 1 := by
        rcases hcon_L with hsucc | ⟨k_1, _, hL1, _, hm_e⟩
        · exact hsucc
        · exfalso
          by_cases hk_eq : kStar = k_1
          · subst hk_eq; omega
          · obtain ⟨hk_gt, _⟩ := hexcl k_1 _ hL1 rfl kStar hkStar hk_eq
            rcases hk_gt with h | h <;> omega
      have hm2_eq : m₂ = m + 1 := by
        rcases hcon_R with hsucc | ⟨k_2, _, hL2, hm_e, _⟩
        · exact hsucc
        · exfalso
          by_cases hk_eq : kStar = k_2
          · subst hk_eq; omega
          · obtain ⟨hk_gt, _⟩ := hexcl k_2 _ hL2 rfl kStar hkStar hk_eq
            rcases hk_gt with h | h <;> omega
      exact step_center_chord_pos hp ha1 ha2 hs hB_cut hval_lt_eq
        hm hm₂_cut (by omega) hm2_eq hlt1 hkStar hcStar hsum_neg
    · have hno_center : ∀ k ∈ B_r, (k : ℤ) + 1 - deltaShift p a s ≠ (m : ℤ) :=
        fun k hk heq ↦ hcenter ⟨k, hk, heq⟩
      have hnot_both : ¬ ((∃ k_1 ∈ B_r, ∃ L_1 : ℕ, 1 ≤ L_1 ∧
            (m₁ : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) ∧
            (m : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) ∧
            L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_1) ∧
          (∃ k_2 ∈ B_r, ∃ L_2 : ℕ, 1 ≤ L_2 ∧
            (m : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) ∧
            (m₂ : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) ∧
            L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_2)) := by
        rintro ⟨⟨k_1, hk_1, L_1, hL1_pos, hm1_e, hm_e1, hrad1⟩,
          ⟨k_2, hk_2, L_2, hL2_pos, hm_e2, _hm2_e, hrad2⟩⟩
        have hk_lt : k_1 < k_2 := by omega
        have hk_ne : k_1 ≠ k_2 := hk_lt.ne
        have htri_val : t₁ ≤ (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k_1 : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k_2 : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ :=
          (le_min (Finset.mem_filter.mp hk_1).2 (Finset.mem_filter.mp hk_2).2).trans
            (htri k_1 k_2 hk_ne)
        rw [padicNormAddVal_weight_sub_eq_factorization hp2_ne hk_ne] at htri_val
        set r := (Int.natAbs ((k_1 : ℤ) - (k_2 : ℤ))).factorization p
        have hspec1 := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := k_1) (by rw [← hrad1]; exact hL1_pos)
        rw [← hrad1] at hspec1
        have hlb1 := (ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs hL1_pos
            hspec1.2.1).trans (hspec1.2.2.1.trans (min_le_left _ _))
        have hspec2 := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := k_2) (by rw [← hrad2]; exact hL2_pos)
        rw [← hrad2] at hspec2
        have hlb2 := (ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs hL2_pos
            hspec2.2.1).trans (hspec2.2.2.1.trans (min_le_left _ _))
        have hr_le1 : L_1 ≤ r := by
          have : (L_1 : ℝ) + 1 / 2 ≤ ((r + 1 : ℕ) : ℝ) := hlb1.trans htri_val
          push_cast at this
          exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (L_1 : ℝ) < (r : ℝ) + 1))
        have hr_le2 : L_2 ≤ r := by
          have : (L_2 : ℝ) + 1 / 2 ≤ ((r + 1 : ℕ) : ℝ) := hlb2.trans htri_val
          push_cast at this
          exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (L_2 : ℝ) < (r : ℝ) + 1))
        have hr1 : 1 ≤ r := hL1_pos.trans hr_le1
        have hdiff_nat : Int.natAbs ((k_1 : ℤ) - (k_2 : ℤ)) = L_1 + L_2 := by omega
        have hp_le : p ^ r ≤ L_1 + L_2 :=
          Nat.le_of_dvd (by omega) (by rw [← hdiff_nat]; exact Nat.ordProj_dvd _ p)
        have h7_le : 7 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp r
        have h2r : 2 * r < 7 ^ r := two_mul_lt_seven_pow r hr1
        omega
      have hc_not_orig : ∀ k ∈ B_r,
          (∀ k_1 L_1 : ℕ, (m₁ : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) →
            (m : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) →
            L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_1 → k ≠ k_1) →
          (∀ k_2 L_2 : ℕ, (m : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) →
            (m₂ : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) →
            L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_2 → k ≠ k_2) →
          (k : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ) := by
        intro k hk hne1 hne2 ⟨_, _⟩
        rcases lt_trichotomy ((k : ℤ) + 1 - deltaShift p a s) (m : ℤ) with hlt_c | heq_c | hgt_c
        · rcases hcon_L with hsucc | ⟨k_1, _, hL1, hm1_e, hm_e⟩
          · omega
          · obtain ⟨hk_gt, _⟩ := hexcl k_1 _ hL1 rfl k hk (hne1 k_1 _ hm1_e hm_e rfl)
            rcases hk_gt with h | h <;> omega
        · exact hno_center k hk heq_c
        · rcases hcon_R with hsucc | ⟨k_2, _, hL2, hm_e, hm2_e⟩
          · omega
          · obtain ⟨hk_gt, _⟩ := hexcl k_2 _ hL2 rfl k hk (hne2 k_2 _ hm_e hm2_e rfl)
            rcases hk_gt with h | h <;> omega
      have havoid_pair : ∀ k ∈ B_r,
          (∀ k_1 L_1 : ℕ, (m₁ : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) →
            (m : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) →
            L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_1 → k ≠ k_1) →
          (∀ k_2 L_2 : ℕ, (m : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) →
            (m₂ : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) →
            L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_2 → k ≠ k_2) →
          ghostExpChordDiff p a s m₁ m m₂ k = 0 ∨
            ghostExpChordDiff p a s m₁ m m₂ k = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) := by
        intro k hk hne1 hne2
        have hc_not := hc_not_orig k hk hne1 hne2
        have hur_not_L : unramifiedClassicalRank p a s k ∉ Set.Ioo (m₁ : ℤ) (m : ℤ) := by
          rintro ⟨_, _⟩
          rcases hcon_L with hsucc | ⟨k_1, _, hL1, hm1_e, hm_e⟩
          · omega
          · obtain ⟨_, hur_ge, _⟩ := hexcl k_1 _ hL1 rfl k hk (hne1 k_1 _ hm1_e hm_e rfl)
            rcases hur_ge with h | h <;> omega
        have hur_not_R : unramifiedClassicalRank p a s k ∉ Set.Ioo (m : ℤ) (m₂ : ℤ) := by
          rintro ⟨_, _⟩
          rcases hcon_R with hsucc | ⟨k_2, _, hL2, hm_e, hm2_e⟩
          · omega
          · obtain ⟨_, hur_ge, _⟩ := hexcl k_2 _ hL2 rfl k hk (hne2 k_2 _ hm_e hm2_e rfl)
            rcases hur_ge with h | h <;> omega
        have hhi_not_L : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k ∉ Set.Ioo (m₁ : ℤ) (m : ℤ) := by
          rintro ⟨_, _⟩
          rcases hcon_L with hsucc | ⟨k_1, _, hL1, hm1_e, hm_e⟩
          · omega
          · obtain ⟨_, _, hhi_ge⟩ := hexcl k_1 _ hL1 rfl k hk (hne1 k_1 _ hm1_e hm_e rfl)
            rcases hhi_ge with h | h <;> omega
        have hhi_not_R : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k ∉ Set.Ioo (m : ℤ) (m₂ : ℤ) := by
          rintro ⟨_, _⟩
          rcases hcon_R with hsucc | ⟨k_2, _, hL2, hm_e, hm2_e⟩
          · omega
          · obtain ⟨_, _, hhi_ge⟩ := hexcl k_2 _ hL2 rfl k hk (hne2 k_2 _ hm_e hm2_e rfl)
            rcases hhi_ge with h | h <;> omega
        by_cases hur_m : unramifiedClassicalRank p a s k = (m : ℤ)
        · exact ghostExpChordDiff_eq_zero_or_prod_of_ur hlt1 hlt2 hur_m hc_not
        · by_cases hhi_m : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k = (m : ℤ)
          · exact ghostExpChordDiff_eq_zero_or_prod_of_hi hp2 hs hlt1 hlt2 hhi_m hc_not
          · left
            refine ghostExpChordDiff_eq_zero_of_avoid hp5 ha1 ha2 hs hlt1 hlt2 hc_not ?_ ?_
            · rintro ⟨h1, h2⟩
              rcases lt_trichotomy (unramifiedClassicalRank p a s k) (m : ℤ) with h | h | h
              · exact hur_not_L ⟨h1, h⟩
              · exact hur_m h
              · exact hur_not_R ⟨h, h2⟩
            · rintro ⟨h1, h2⟩
              rcases lt_trichotomy (2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
                  unramifiedClassicalRank p a s k) (m : ℤ) with h | h | h
              · exact hhi_not_L ⟨h1, h⟩
              · exact hhi_m h
              · exact hhi_not_R ⟨h, h2⟩
      have hP_pos : (0 : ℤ) < ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) :=
        mul_pos (by omega) (by omega)
      have hor_active :
          (∃ kStar ∈ B_r, ∃ L_1 : ℕ, 1 ≤ L_1 ∧
            (m₁ : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) ∧
            (m : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) ∧
            L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) kStar) ∨
          (∃ kStar ∈ B_r, ∃ L_2 : ℕ, 1 ≤ L_2 ∧
            (m : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) ∧
            (m₂ : ℤ) = (kStar : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) ∧
            L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) kStar) := by
        by_contra hneither
        push Not at hneither
        have hnn_all : ∀ k ∈ B_r, 0 ≤ ghostExpChordDiff p a s m₁ m m₂ k := fun k hk ↦ by
          rcases havoid_pair k hk (fun k_1 L_1 hm1_e hm_e hrad heq ↦ by
              subst heq; exact hneither.1 k hk L_1 (by omega) hm1_e hm_e hrad)
            (fun k_2 L_2 hm_e hm2_e hrad heq ↦ by
              subst heq; exact hneither.2 k hk L_2 (by omega) hm_e hm2_e hrad) with h0 | hP
          · omega
          · omega
        have := Finset.sum_nonneg hnn_all; omega
      have hunique_erase_zero : ∀ kStar ∈ B_r,
          -((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) ≤ ghostExpChordDiff p a s m₁ m m₂ kStar →
          (∀ k' ∈ B_r, k' ≠ kStar → ghostExpChordDiff p a s m₁ m m₂ k' = 0 ∨
            ghostExpChordDiff p a s m₁ m m₂ k' = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ))) →
          ∀ k' ∈ B_r.erase kStar, ghostExpChordDiff p a s m₁ m m₂ k' = 0 := by
        intro kStar hkStar hlb hnot k' hk'
        rcases hnot k' (Finset.mem_erase.mp hk').2 (Finset.mem_erase.mp hk').1 with h0 | hP
        · exact h0
        · exfalso
          have hrest_nn : 0 ≤ ∑ k'' ∈ (B_r.erase kStar).erase k',
              ghostExpChordDiff p a s m₁ m m₂ k'' := by
            refine Finset.sum_nonneg fun k'' hk'' ↦ ?_
            have hk''_mem := Finset.mem_erase.mp (Finset.mem_erase.mp hk'').2
            rcases hnot k'' hk''_mem.2 hk''_mem.1 with h0 | hP' <;> omega
          have hsum_eq : ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k =
              ghostExpChordDiff p a s m₁ m m₂ kStar +
                (ghostExpChordDiff p a s m₁ m m₂ k' +
                  ∑ k'' ∈ (B_r.erase kStar).erase k', ghostExpChordDiff p a s m₁ m m₂ k'') := by
            rw [← Finset.add_sum_erase B_r _ hkStar, ← Finset.add_sum_erase _ _ hk']
          have hnegP : -((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) =
              -(((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ))) := neg_mul _ _
          linarith [hnegP, hlb, hP, hrest_nn, hsum_eq, hsum_neg]
      rcases hor_active with ⟨kStar, hkStar, LStar, hL1_pos, hm1_e, hm_e, hrad_eq⟩ |
          ⟨kStar, hkStar, LStar, hL1_pos, hm_e, hm2_e, hrad_eq⟩
      · have hne_pair : ∀ k ∈ B_r, k ≠ kStar →
            (∀ k_1 L_1 : ℕ, (m₁ : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) →
              (m : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) →
              L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_1 → k ≠ k_1) ∧
            (∀ k_2 L_2 : ℕ, (m : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) →
              (m₂ : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) →
              L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_2 → k ≠ k_2) :=
          fun k hk hne ↦ ⟨fun k_1 L_1 _ _ _ heq ↦ by subst heq; omega,
            fun k_2 L_2 hm_e' hm2_e' hrad2 heq ↦ by
              subst heq
              exact hnot_both ⟨⟨kStar, hkStar, LStar, hL1_pos, hm1_e, hm_e, hrad_eq⟩,
                ⟨k, hk, L_2, by omega, hm_e', hm2_e', hrad2⟩⟩⟩
        have hnot_R : ∀ k ∈ B_r, k ≠ kStar →
            ghostExpChordDiff p a s m₁ m m₂ k = 0 ∨
              ghostExpChordDiff p a s m₁ m m₂ k = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) :=
          fun k hk hne ↦ havoid_pair k hk (hne_pair k hk hne).1 (hne_pair k hk hne).2
        have hspec := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := kStar) (by rw [← hrad_eq]; exact hL1_pos)
        rw [← hrad_eq] at hspec
        have hbounds := ghostExpChordDiff_interval_left_bounds hp2 hs hlt1 hlt2 hL1_pos hspec.1
          hm1_e hm_e
        set L_max := (newClassicalRank p a s kStar / 2).toNat
        have hL_lt_max : LStar < L_max := by
          by_contra hge
          have heq_max : LStar = L_max := le_antisymm hspec.1 (not_lt.mp hge)
          have hk0 := hbounds.1 heq_max
          have hsum_nn : 0 ≤ ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k := by
            rw [← Finset.add_sum_erase B_r _ hkStar, hk0, zero_add]
            refine Finset.sum_nonneg fun k hk ↦ ?_
            rcases hnot_R k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1 with h0 | hP <;>
              omega
          omega
        obtain ⟨hkStar_lb, _⟩ := hbounds.2 hL_lt_max
        have hother_zero := hunique_erase_zero kStar hkStar hkStar_lb hnot_R
        have hkStar_ge : t₁ ≤ val kStar := (Finset.mem_filter.mp hkStar).2
        have ht1_lt_inc : t₁ < ghostDeltaIncrement p a s kStar (LStar + 1) := by
          have := hspec.2.2.2 (LStar + 1) (Nat.lt_succ_self LStar) hL_lt_max
          rw [show valProfileAt val t₁ kStar = t₁ from min_eq_left hkStar_ge] at this; exact this
        have hnew_e := newClassicalRank_eq p a s kStar
        have hnew_even : newClassicalRank p a s kStar = 2 * (L_max : ℤ) := by
          have hnn : 0 ≤ newClassicalRank p a s kStar := by omega
          dsimp [L_max]; omega
        have hm2_le_end : (m₂ : ℤ) ≤ (kStar : ℤ) + 1 - deltaShift p a s + (L_max : ℤ) := by
          rcases hcon_R with hsucc | ⟨k_2, _, hL2_pos, hm_e2, hm2_e2⟩
          · omega
          · have hk_ne : kStar ≠ k_2 := by intro heq; subst heq; omega
            have hspec2 := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
              (val := valProfileAt val t₁) (k_bullet := k_2) hL2_pos
            have hinc_le2 : ghostDeltaIncrement p a s k_2
                  (valNearSteinbergRadius p a s (valProfileAt val t₁) k_2) ≤
                (padicNormAddVal p ℚ_[p]
                  (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s k_2 : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
              have h1 : ghostDeltaIncrement p a s k_2
                    (valNearSteinbergRadius p a s (valProfileAt val t₁) k_2) ≤
                  min (val kStar) (val k_2) :=
                le_min (hspec2.2.2.1.trans ((min_le_left _ _).trans hkStar_ge))
                  (hspec2.2.2.1.trans (min_le_right _ _))
              exact h1.trans (htri kStar k_2 hk_ne)
            have hhi_ge := (nearSteinberg_exclusion hp ha1 ha2 hs hk_ne hL2_pos hspec2.2.1
              hinc_le2).2.2
            rcases le_abs.mp hhi_ge with h | h <;> omega
        set ℓ'' : ℕ := LStar + (m₂ - m)
        have hℓ''_gt : LStar < ℓ'' := by dsimp [ℓ'']; omega
        have hℓ''_le : ℓ'' ≤ L_max := by dsimp [ℓ'']; omega
        have h2ℓ'' : 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s kStar := by omega
        rw [profileChordDiff_valProfileSum_eq_deltaPrime hp2 ha_lt hs hB_cut hval_lt_eq
          hkStar hlt1.le hlt2.le hm₂_cut]
        have hsum_er0 : ∑ k' ∈ B_r.erase kStar,
            (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
              (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) = 0 :=
          Finset.sum_eq_zero fun k' hk' ↦ by rw [hother_zero k' hk', Int.cast_zero, zero_mul]
        have hm1_k : (ghostExp p a s m₁ kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
          have hd : (m₁ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(LStar : ℤ) := by omega
          have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m₁ (by
            rw [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hL_lt_max)
          rwa [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hm_k : (ghostExp p a s m kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
          have hd : (m : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (LStar : ℤ) := by omega
          have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m (by
            rw [hd, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hL_lt_max)
          rwa [hd, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hm2_k : (ghostExp p a s m₂ kStar : ℤ) = (L_max : ℤ) - (ℓ'' : ℤ) := by
          rcases eq_or_lt_of_le hℓ''_le with h_end | h_lt_end
          · rw [ghostExp_eq_zero_of_not_mem (by omega), Nat.cast_zero]; omega
          · have hd : (m₂ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (ℓ'' : ℤ) := by
              dsimp [ℓ'']; omega
            have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m₂ (by
              rw [hd, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt_end)
            rwa [hd, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hkStar_cd : ghostExpChordDiff p a s m₁ m m₂ kStar =
            -2 * (LStar : ℤ) * ((m₂ : ℤ) - (m : ℤ)) := by
          rw [ghostExpChordDiff_eq_sub]
          rw [hm1_k, hm_k, hm2_k, show (m : ℤ) - (m₁ : ℤ) = 2 * (LStar : ℤ) by omega]
          dsimp [ℓ'']; rw [Int.ofNat_sub hlt2.le]; ring
        have hvtx_L := isGhostDeltaVertex_valNearSteinbergRadius (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := kStar) (by rw [← hrad_eq]; exact hL1_pos)
        rw [← hrad_eq] at hvtx_L
        have hdp_L := (ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_L).symm
        have hdp_negL : ghostDeltaPrime p a s kStar (-(LStar : ℤ)) =
            ghostDeltaPrime p a s kStar (LStar : ℤ) :=
          ghostDeltaPrime_neg_eq hp ha1 ha2 hs kStar
            (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hspec.2.1)
        have hdp_ℓ'' : ghostDelta p a s kStar (ℓ'' : ℤ) ≤
            ghostDeltaPrime p a s kStar (ℓ'' : ℤ) :=
          ghostDelta_le_ghostDeltaPrime a s kStar (by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hℓ''_le)
        have hcd_dp : profileChordDiff (fun n' ↦
              ghostDeltaPrime p a s kStar ((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s))) m₁ m
              m₂ =
            2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
              ghostDelta p a s kStar (LStar : ℤ)) := by
          dsimp [profileChordDiff]
          rw [show (m₁ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(LStar : ℤ) by omega,
            show (m : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (LStar : ℤ) by omega,
            show (m₂ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (ℓ'' : ℤ) by
              dsimp [ℓ'']; omega,
            hdp_negL, hdp_L, show ((m - m₁ : ℕ) : ℝ) = 2 * (LStar : ℝ) by
              exact_mod_cast (by omega : m - m₁ = 2 * LStar)]
          ring
        rw [hsum_er0, add_zero, hkStar_cd, hcd_dp]
        have hsub_ge := ghostDelta_sub_ge_mul_inc a s kStar hℓ''_gt h2ℓ''
        have hℓ''_sub : ((ℓ'' - LStar : ℕ) : ℝ) = ((m₂ - m : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [ℓ'']; omega : ℓ'' - LStar = m₂ - m)
        rw [hℓ''_sub] at hsub_ge
        have hdm_pos : (0 : ℝ) < ((m₂ - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₂ - m)
        have hmul_t1 := mul_lt_mul_of_pos_left ht1_lt_inc hdm_pos
        have hdm : ((m₂ - m : ℕ) : ℝ) = (m₂ : ℝ) - (m : ℝ) := Nat.cast_sub hlt2.le
        have hL_pos_r : (0 : ℝ) < (LStar : ℝ) := by exact_mod_cast hL1_pos
        have hinner : 0 < ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
            ghostDelta p a s kStar (LStar : ℤ) - ((m₂ - m : ℕ) : ℝ) * t₁ := by linarith
        calc
          (0 : ℝ) < 2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
              ghostDelta p a s kStar (LStar : ℤ) - ((m₂ - m : ℕ) : ℝ) * t₁) :=
            mul_pos (by linarith) hinner
          _ = ((-2 * (LStar : ℤ) * ((m₂ : ℤ) - (m : ℤ)) : ℤ) : ℝ) * t₁ +
              2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
                ghostDelta p a s kStar (LStar : ℤ)) := by
            push_cast; rw [← hdm]; ring
      · have hne_pair : ∀ k ∈ B_r, k ≠ kStar →
            (∀ k_1 L_1 : ℕ, (m₁ : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s - (L_1 : ℤ) →
              (m : ℤ) = (k_1 : ℤ) + 1 - deltaShift p a s + (L_1 : ℤ) →
              L_1 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_1 → k ≠ k_1) ∧
            (∀ k_2 L_2 : ℕ, (m : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s - (L_2 : ℤ) →
              (m₂ : ℤ) = (k_2 : ℤ) + 1 - deltaShift p a s + (L_2 : ℤ) →
              L_2 = valNearSteinbergRadius p a s (valProfileAt val t₁) k_2 → k ≠ k_2) :=
          fun k hk hne ↦ ⟨fun k_1 L_1 hm1_e' hm_e' hrad1 heq ↦ by
            subst heq
            exact hnot_both ⟨⟨k, hk, L_1, by omega, hm1_e', hm_e', hrad1⟩,
              ⟨kStar, hkStar, LStar, hL1_pos, hm_e, hm2_e, hrad_eq⟩⟩,
            fun k_2 L_2 _ _ _ heq ↦ by subst heq; omega⟩
        have hnot_L : ∀ k ∈ B_r, k ≠ kStar →
            ghostExpChordDiff p a s m₁ m m₂ k = 0 ∨
              ghostExpChordDiff p a s m₁ m m₂ k = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) :=
          fun k hk hne ↦ havoid_pair k hk (hne_pair k hk hne).1 (hne_pair k hk hne).2
        have hspec := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := kStar) (by rw [← hrad_eq]; exact hL1_pos)
        rw [← hrad_eq] at hspec
        have hbounds := ghostExpChordDiff_interval_right_bounds hp2 hs hlt1 hlt2 hL1_pos hspec.1
          hm_e hm2_e
        set L_max := (newClassicalRank p a s kStar / 2).toNat
        have hL_lt_max : LStar < L_max := by
          by_contra hge
          have heq_max : LStar = L_max := le_antisymm hspec.1 (not_lt.mp hge)
          have hk0 := hbounds.1 heq_max
          have hsum_nn : 0 ≤ ∑ k ∈ B_r, ghostExpChordDiff p a s m₁ m m₂ k := by
            rw [← Finset.add_sum_erase B_r _ hkStar, hk0, zero_add]
            refine Finset.sum_nonneg fun k hk ↦ ?_
            rcases hnot_L k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1 with h0 | hP <;>
              omega
          omega
        obtain ⟨hkStar_lb, _⟩ := hbounds.2 hL_lt_max
        have hother_zero := hunique_erase_zero kStar hkStar hkStar_lb hnot_L
        have hkStar_ge : t₁ ≤ val kStar := (Finset.mem_filter.mp hkStar).2
        have ht1_lt_inc : t₁ < ghostDeltaIncrement p a s kStar (LStar + 1) := by
          have := hspec.2.2.2 (LStar + 1) (Nat.lt_succ_self LStar) hL_lt_max
          rw [show valProfileAt val t₁ kStar = t₁ from min_eq_left hkStar_ge] at this; exact this
        have hnew_e := newClassicalRank_eq p a s kStar
        have hnew_even : newClassicalRank p a s kStar = 2 * (L_max : ℤ) := by
          have hnn : 0 ≤ newClassicalRank p a s kStar := by omega
          dsimp [L_max]; omega
        have hm1_ge_start : (kStar : ℤ) + 1 - deltaShift p a s - (L_max : ℤ) ≤ (m₁ : ℤ) := by
          rcases hcon_L with hsucc | ⟨k_1, _, hL1_pos', hm1_e1, hm_e1⟩
          · omega
          · have hk_ne : kStar ≠ k_1 := by intro heq; subst heq; omega
            have hspec1 := valNearSteinbergRadius_spec (p := p) (a := a) (s := s)
              (val := valProfileAt val t₁) (k_bullet := k_1) hL1_pos'
            have hinc_le1 : ghostDeltaIncrement p a s k_1
                  (valNearSteinbergRadius p a s (valProfileAt val t₁) k_1) ≤
                (padicNormAddVal p ℚ_[p]
                  (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s k_1 : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
              have h1 : ghostDeltaIncrement p a s k_1
                    (valNearSteinbergRadius p a s (valProfileAt val t₁) k_1) ≤
                  min (val kStar) (val k_1) :=
                le_min (hspec1.2.2.1.trans ((min_le_left _ _).trans hkStar_ge))
                  (hspec1.2.2.1.trans (min_le_right _ _))
              exact h1.trans (htri kStar k_1 hk_ne)
            have hur_ge := (nearSteinberg_exclusion hp ha1 ha2 hs hk_ne hL1_pos' hspec1.2.1
              hinc_le1).2.1
            rcases le_abs.mp hur_ge with h | h <;> omega
        set ℓ'' : ℕ := LStar + (m - m₁)
        have hℓ''_gt : LStar < ℓ'' := by dsimp [ℓ'']; omega
        have hℓ''_le : ℓ'' ≤ L_max := by dsimp [ℓ'']; omega
        have h2ℓ'' : 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s kStar := by omega
        rw [profileChordDiff_valProfileSum_eq_deltaPrime hp2 ha_lt hs hB_cut hval_lt_eq
          hkStar hlt1.le hlt2.le hm₂_cut]
        have hsum_er0 : ∑ k' ∈ B_r.erase kStar,
            (ghostExpChordDiff p a s m₁ m m₂ k' : ℝ) *
              (t₁ - (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s kStar : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) = 0 :=
          Finset.sum_eq_zero fun k' hk' ↦ by rw [hother_zero k' hk', Int.cast_zero, zero_mul]
        have hm_k : (ghostExp p a s m kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
          have hd : (m : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(LStar : ℤ) := by omega
          have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m (by
            rw [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hL_lt_max)
          rwa [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hm2_k : (ghostExp p a s m₂ kStar : ℤ) = (L_max : ℤ) - (LStar : ℤ) := by
          have hd : (m₂ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (LStar : ℤ) := by omega
          have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m₂ (by
            rw [hd, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hL_lt_max)
          rwa [hd, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hm1_k : (ghostExp p a s m₁ kStar : ℤ) = (L_max : ℤ) - (ℓ'' : ℤ) := by
          rcases eq_or_lt_of_le hℓ''_le with h_end | h_lt_end
          · rw [ghostExp_eq_zero_of_not_mem (by omega), Nat.cast_zero]; omega
          · have hd : (m₁ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(ℓ'' : ℤ) := by
              dsimp [ℓ'']; omega
            have h1 := ghostExp_eq_half_sub_dist (a := a) hp2 hs kStar m₁ (by
              rw [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt_end)
            rwa [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        have hkStar_cd : ghostExpChordDiff p a s m₁ m m₂ kStar =
            -2 * (LStar : ℤ) * ((m : ℤ) - (m₁ : ℤ)) := by
          rw [ghostExpChordDiff_eq_sub]
          rw [hm1_k, hm_k, hm2_k, show (m₂ : ℤ) - (m : ℤ) = 2 * (LStar : ℤ) by omega]
          dsimp [ℓ'']; rw [Int.ofNat_sub hlt1.le]; ring
        have hvtx_L := isGhostDeltaVertex_valNearSteinbergRadius (p := p) (a := a) (s := s)
          (val := valProfileAt val t₁) (k_bullet := kStar) (by rw [← hrad_eq]; exact hL1_pos)
        rw [← hrad_eq] at hvtx_L
        have hdp_L := (ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_L).symm
        have hdp_negL : ghostDeltaPrime p a s kStar (-(LStar : ℤ)) =
            ghostDeltaPrime p a s kStar (LStar : ℤ) :=
          ghostDeltaPrime_neg_eq hp ha1 ha2 hs kStar
            (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hspec.2.1)
        have hdp_neg_ℓ'' : ghostDeltaPrime p a s kStar (-(ℓ'' : ℤ)) =
            ghostDeltaPrime p a s kStar (ℓ'' : ℤ) :=
          ghostDeltaPrime_neg_eq hp ha1 ha2 hs kStar
            (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2ℓ'')
        have hdp_ℓ'' : ghostDelta p a s kStar (ℓ'' : ℤ) ≤
            ghostDeltaPrime p a s kStar (ℓ'' : ℤ) :=
          ghostDelta_le_ghostDeltaPrime a s kStar (by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hℓ''_le)
        have hcd_dp : profileChordDiff (fun n' ↦
              ghostDeltaPrime p a s kStar ((n' : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s))) m₁ m
              m₂ =
            2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
              ghostDelta p a s kStar (LStar : ℤ)) := by
          dsimp [profileChordDiff]
          rw [show (m₁ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(ℓ'' : ℤ) by
              dsimp [ℓ'']; omega,
            show (m : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = -(LStar : ℤ) by omega,
            show (m₂ : ℤ) - ((kStar : ℤ) + 1 - deltaShift p a s) = (LStar : ℤ) by omega,
            hdp_negL, hdp_neg_ℓ'', hdp_L, show ((m₂ - m : ℕ) : ℝ) = 2 * (LStar : ℝ) by
              exact_mod_cast (by omega : m₂ - m = 2 * LStar)]
          ring
        rw [hsum_er0, add_zero, hkStar_cd, hcd_dp]
        have hsub_ge := ghostDelta_sub_ge_mul_inc a s kStar hℓ''_gt h2ℓ''
        have hℓ''_sub : ((ℓ'' - LStar : ℕ) : ℝ) = ((m - m₁ : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [ℓ'']; omega : ℓ'' - LStar = m - m₁)
        rw [hℓ''_sub] at hsub_ge
        have hdm_pos : (0 : ℝ) < ((m - m₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - m₁)
        have hmul_t1 := mul_lt_mul_of_pos_left ht1_lt_inc hdm_pos
        have hdm : ((m - m₁ : ℕ) : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hlt1.le
        have hL_pos_r : (0 : ℝ) < (LStar : ℝ) := by exact_mod_cast hL1_pos
        have hinner : 0 < ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
            ghostDelta p a s kStar (LStar : ℤ) - ((m - m₁ : ℕ) : ℝ) * t₁ := by linarith
        calc
          (0 : ℝ) < 2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
              ghostDelta p a s kStar (LStar : ℤ) - ((m - m₁ : ℕ) : ℝ) * t₁) :=
            mul_pos (by linarith) hinner
          _ = ((-2 * (LStar : ℤ) * ((m : ℤ) - (m₁ : ℤ)) : ℤ) : ℝ) * t₁ +
              2 * (LStar : ℝ) * (ghostDeltaPrime p a s kStar (ℓ'' : ℤ) -
                ghostDelta p a s kStar (LStar : ℤ)) := by
            push_cast; rw [← hdm]; ring

end PaperLib.ModularForm.GhostSeries
