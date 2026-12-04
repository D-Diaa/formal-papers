/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.NearSteinbergExclusion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian

/-!
# Non-Near-Steinberg Necessity, `Δ_{k₀}` Non-Vertex Sufficiency, and Interval Nestedness

This module establishes the local consequences of near-Steinberg exclusion and punctured shifting
from the `[LTXZ24]` `Δ - Δ'` quadratic lower bounds and `Δ / Δ'` duality reflection:

1. **Non-near-Steinberg necessity**
   (`PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_not_mem_nearSteinberg`):
   every Newton polygon vertex `n ≥ 1` of `G_{a, s}(w_⋆, -)` (`‖w_⋆‖ < 1`) lies outside every
   `nearSteinbergInterval p a s w_⋆ k_bullet`.
2. **`\underline{Δ}_{k₀}` non-vertex sufficiency**
   (`PaperLib.ModularForm.GhostSeries.not_isGhostDeltaVertex_of_mem_nearSteinberg`):
   any `0 ≤ ℓ < L_max(k₀)` with `c_{k₀} ± ℓ ∈ nearSteinbergInterval p a s w_{k₀} k'` (`k' ≠ k₀`)
   witnesses `k' > k₀` (for `+ℓ`), `k' < k₀` (for `-ℓ`), and `¬ IsGhostDeltaVertex p a s k₀ ℓ`.
3. **Near-Steinberg interval nestedness**
   (`PaperLib.ModularForm.GhostSeries.valNearSteinbergInterval_nested`,
   `PaperLib.ModularForm.GhostSeries.nearSteinbergInterval_nested`):
   any two open near-Steinberg intervals for an ultrametric valuation profile or element `w_⋆ : K`
   are either disjoint or nested.

## Main definitions

None (builds on `GhostNearSteinberg` and `NearSteinbergExclusion`).

## Main results

* `PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_not_mem_nearSteinberg`
* `PaperLib.ModularForm.GhostSeries.not_isGhostDeltaVertex_of_mem_nearSteinberg`
* `PaperLib.ModularForm.GhostSeries.valNearSteinbergInterval_nested`
* `PaperLib.ModularForm.GhostSeries.nearSteinbergInterval_nested`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

private lemma padicNormAddVal_algebraMap_local {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (x : ℚ_[p]) :
    padicNormAddVal p K (algebraMap ℚ_[p] K x) = padicNormAddVal p ℚ_[p] x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hax : algebraMap ℚ_[p] K x ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ_[p] K)).mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hax, padicNormAddVal_apply_of_ne_zero hx,
      norm_algebraMap']

private lemma padicNormAddVal_mul_untop₀_local {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (padicNormAddVal p K (x * y)).untop₀ =
      (padicNormAddVal p K x).untop₀ + (padicNormAddVal p K y).untop₀ := by
  rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero hx,
    padicNormAddVal_apply_of_ne_zero hy, ← WithTop.coe_add, WithTop.untop₀_coe,
    WithTop.untop₀_coe, WithTop.untop₀_coe]

/-- **Non-near-Steinberg necessity** (`LTXZ24` Theorem 5.19(1), Conjunct 2 `→`): if `n ≥ 1` is a
vertex of `NP(G_{a, s}(w_star, -))` for `‖w_star‖ < 1`, then `(n : ℝ) ∉ nearSteinbergInterval p
a s w_star k_bullet`. -/
theorem isGhostPolygonVertex_not_mem_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {n k_bullet : ℕ} (hn : 1 ≤ n) (hvtx : IsGhostPolygonVertex p a s w_star n) :
    (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet := by
  intro hmem
  have hp2 : 2 < p := by omega
  have hfin : ∀ m : ℕ, ghostNewtonPolygon p a s w_star m ≠ ⊤ :=
    ghostNewtonPolygon_ne_top hp2 (by omega) hs hw.le
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  let w_k : K := algebraMap ℚ_[p] K
    ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
  have hvtx_eq := ghostNewtonPolygon_eq_at_vertex hvtx
  have hgn_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hvtx_eq
    exact hfin n hvtx_eq
  rw [nearSteinbergInterval_eq] at hmem
  set L := nearSteinbergRadius p a s w_star k_bullet
  have hL1 : 1 ≤ L := by
    by_contra h0
    simp [show L = 0 by omega] at hmem
  simp only [show L ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hmem
  obtain ⟨hL_le, h2L, hspec, hstrict⟩ := nearSteinbergRadius_spec hL1
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet
    dsimp [L_max]; omega
  have hmem1 : c - (L : ℤ) < (n : ℤ) := by exact_mod_cast hmem.1
  have hmem2 : (n : ℤ) < c + (L : ℤ) := by exact_mod_cast hmem.2
  have habs_n : |(n : ℤ) - c| < (L : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hm_eq : ∀ n' : ℕ, |(n' : ℤ) - c| ≤ (L : ℤ) →
      (ghostExp p a s n' k_bullet : ℤ) = (L_max : ℤ) - |(n' : ℤ) - c| := by
    intro n' hn'
    have hL_le' : (L : ℤ) ≤ (L_max : ℤ) := by exact_mod_cast (hL_le : L ≤ L_max)
    rcases eq_or_lt_of_le (hn'.trans hL_le') with heq | hlt
    · rw [heq, sub_self, ghostExp_eq]
      by_cases h0 : n' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hnot : ¬ (unramifiedClassicalRank p a s k_bullet < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet) := by
          have := newClassicalRank_eq p a s k_bullet
          have := abs_eq (Nat.cast_nonneg L_max) |>.mp heq
          dsimp [c] at this; omega
        rw [ite_eq_right hnot, Nat.cast_zero]
    · have hexp_ne : ghostExp p a s n' k_bullet ≠ 0 := by
        have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k_bullet
        have := newClassicalRank_eq p a s k_bullet
        have hn'_pos : n' ≠ 0 := by
          have := abs_lt.mp hlt; dsimp [c] at this; omega
        rw [ghostExp_eq]
        simp only [hn'_pos, ↓reduceIte]
        have hcond : unramifiedClassicalRank p a s k_bullet < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet := by
          have := abs_lt.mp hlt; dsimp [c] at this; omega
        rw [ite_eq_left hcond]
        omega
      rw [(ghostExp_eq_half_new_sub_abs hexp_ne).2.1, hnew_even, mul_comm,
        Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hm_n_pos : 1 ≤ ghostExp p a s n k_bullet := by
    have := hm_eq n habs_n.le; omega
  have hw_ne : w_star ≠ w_k := by
    intro hw_eq
    have hfac := ghostCoeffPoly_eq_ghostHatFactor_mul (a := a) (s := s) hp2 (by omega) hs n
      {k_bullet}
    rw [Finset.prod_singleton] at hfac
    apply hgn_ne
    rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hw_eq]
    rw [show w_k - ι_K (weightPoint p (ghostWeight p a s k_bullet : ℤ)) = 0 from sub_self _,
      zero_pow (by omega), mul_zero]
  have hinc_val : ghostDeltaIncrement p a s k_bullet L ≤
      (padicNormAddVal p K (w_star - w_k)).untop₀ := hspec.resolve_left hw_ne
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k_bullet
  have hc_ge_L : (L : ℤ) ≤ c := by
    have := newClassicalRank_eq p a s k_bullet
    dsimp [c, L_max] at hnew_even hL_le ⊢
    omega
  set n_lo : ℕ := (c - (L : ℤ)).toNat
  set n_hi : ℕ := (c + (L : ℤ)).toNat
  have hn_lo_z : (n_lo : ℤ) = c - (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn_hi_z : (n_hi : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hno_root : ∀ kb : ℕ, kb ∉ ({k_bullet} : Finset ℕ) →
      w_star = algebraMap ℚ_[p] K
        ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
      ∀ n' : ℕ, |(n' : ℤ) - c| ≤ (L : ℤ) → ghostExp p a s n' kb = 0 := by
    intro kb hkb hw_kb n' hn'
    have hkb_ne : kb ≠ k_bullet := by simpa using hkb
    have hn_exp0 : ghostExp p a s n kb = 0 := by
      by_contra hexp_pos
      apply hgn_ne
      have hfac := ghostCoeffPoly_eq_ghostHatFactor_mul (a := a) (s := s) hp2 (by omega) hs n {kb}
      rw [Finset.prod_singleton] at hfac
      rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hw_kb]
      have hsub0 : algebraMap ℚ_[p] K
            ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) = 0 := sub_self _
      rw [hsub0, zero_pow hexp_pos, mul_zero]
    have hval_kb : (padicNormAddVal p K (w_star - w_k)).untop₀ =
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
      rw [hw_kb]
      dsimp [w_k]
      rw [← map_sub, padicNormAddVal_algebraMap_local]
    obtain ⟨u, v, huv⟩ := ghostExp_affine_of_le_val hp ha1 ha2 hs hkb_ne hL1 h2L
      (hval_kb ▸ hinc_val)
    have h_n := huv n habs_n.le
    rw [hn_exp0, Nat.cast_zero] at h_n
    have h_lo := huv n_lo (by rw [hn_lo_z, abs_le]; omega)
    have h_hi := huv n_hi (by rw [hn_hi_z, abs_le]; omega)
    have h_n' := huv n' hn'
    have habs_lt := abs_lt.mp habs_n
    have hlt1 : (n_lo : ℤ) < (n : ℤ) := by omega
    have hlt2 : (n : ℤ) < (n_hi : ℤ) := by omega
    have hnn_lo : (0 : ℤ) ≤ u * (n_lo : ℤ) + v := by rw [← h_lo]; positivity
    have hnn_hi : (0 : ℤ) ≤ u * (n_hi : ℤ) + v := by rw [← h_hi]; positivity
    have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by rw [hu0, zero_mul, zero_add] at h_n; exact h_n.symm
    rw [hu0, hv0] at h_n'
    omega
  obtain ⟨α, β, hshift⟩ := ghostHatFactor_padicNormAddVal_eq_shift hp ha1 ha2 hs hL1 h2L
    {k_bullet} (Finset.mem_singleton_self k_bullet) (Or.inr hinc_val) hno_root
  let α_tot : ℝ := α + ((ghostWeight p a s k_bullet : ℝ) - 2) / 2
  let β_tot : ℝ := β - (((ghostWeight p a s k_bullet : ℝ) - 2) / 2) * (c : ℝ)
  set μ : ℝ := (padicNormAddVal p K (w_star - w_k)).untop₀
  have hval_g : ∀ n' : ℕ, |(n' : ℤ) - c| ≤ (L : ℤ) →
      Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n') ≠ 0 ∧
      (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n'))).untop₀ =
        ((ghostExp p a s n' k_bullet : ℤ) : ℝ) * μ +
          ghostDeltaPrime p a s k_bullet ((n' : ℤ) - c) + α_tot * (n' : ℝ) + β_tot := by
    intro n' hn'
    obtain ⟨hhat_ne, hhat_val⟩ := hshift n' hn'
    have hfac := ghostCoeffPoly_eq_ghostHatFactor_mul (a := a) (s := s) hp2 (by omega) hs n'
      {k_bullet}
    rw [Finset.prod_singleton] at hfac
    have hsub_ne : w_star - w_k ≠ 0 := sub_ne_zero.mpr hw_ne
    have hpow_ne : (w_star - ι_K (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
        ghostExp p a s n' k_bullet ≠ 0 :=
      pow_ne_zero _ (by change w_star - w_k ≠ 0; exact hsub_ne)
    have hmul_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n') ≠ 0 := by
      rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact mul_ne_zero hhat_ne hpow_ne
    refine ⟨hmul_ne, ?_⟩
    have hpow_val : (padicNormAddVal p K
        ((w_star - ι_K (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
          ghostExp p a s n' k_bullet)).untop₀ =
        ((ghostExp p a s n' k_bullet : ℤ) : ℝ) * μ := by
      rw [padicNormAddVal_pow_untop₀ (p := p)
        (show w_star - ι_K (weightPoint p (ghostWeight p a s k_bullet : ℤ)) ≠ 0 from hsub_ne)]
      push_cast
      rfl
    have hdp_eq : ghostDeltaPrime p a s k_bullet ((n' : ℤ) - c) =
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' {k_bullet}).eval
            (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((n' : ℝ) - (c : ℝ)) := by
      rw [ghostDeltaPrime_eq, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
      have hidx_eq : ((k_bullet : ℤ) + 1 - deltaShift p a s + ((n' : ℤ) - c)).toNat = n' := by
        dsimp [c]; omega
      rw [hidx_eq]
      push_cast; rfl
    rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C,
      padicNormAddVal_mul_untop₀_local (p := p) hhat_ne hpow_ne]
    change (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star
        (ghostHatFactor p a s n' {k_bullet}))).untop₀ +
      (padicNormAddVal p K
        ((w_star - ι_K (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
          ghostExp p a s n' k_bullet)).untop₀ = _
    rw [hpow_val]
    dsimp [α_tot, β_tot]
    linarith [hhat_val, hdp_eq]
  have hlo_in : |(n_lo : ℤ) - c| ≤ (L : ℤ) := by rw [hn_lo_z, abs_le]; omega
  have hhi_in : |(n_hi : ℤ) - c| ≤ (L : ℤ) := by rw [hn_hi_z, abs_le]; omega
  obtain ⟨hg_lo_ne, hg_lo_val⟩ := hval_g n_lo hlo_in
  obtain ⟨hg_hi_ne, hg_hi_val⟩ := hval_g n_hi hhi_in
  obtain ⟨_, hg_n_val⟩ := hval_g n habs_n.le
  have hvtx_delta := isGhostDeltaVertex_nearSteinbergRadius hL1
  have hdp_L := ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_delta
  have hdp_negL := ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2L)
  have hdp_lo : ghostDeltaPrime p a s k_bullet ((n_lo : ℤ) - c) =
      ghostDelta p a s k_bullet (L : ℤ) := by
    rw [show (n_lo : ℤ) - c = -(L : ℤ) by omega, hdp_negL, hdp_L]
  have hdp_hi : ghostDeltaPrime p a s k_bullet ((n_hi : ℤ) - c) =
      ghostDelta p a s k_bullet (L : ℤ) := by
    rw [show (n_hi : ℤ) - c = (L : ℤ) by omega, hdp_L]
  have hdp_n_ge : ghostDelta p a s k_bullet ((n : ℤ) - c) ≤
      ghostDeltaPrime p a s k_bullet ((n : ℤ) - c) :=
    ghostDelta_le_ghostDeltaPrime a s k_bullet
      (habs_n.le.trans (by exact_mod_cast (hL_le : L ≤ L_max)))
  have hinc_lt : L = L_max ∨ (L < L_max ∧ μ < ghostDeltaIncrement p a s k_bullet (L + 1)) := by
    rcases eq_or_lt_of_le hL_le with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (hstrict (L + 1) (Nat.lt_succ_self L) h).2⟩
  have hconv_val := ghostDelta_add_mul_val_ge_of_spec hp ha1 ha2 hs hL1 hL_le hinc_val hinc_lt
    (r := (n : ℤ) - c) (habs_n.le.trans (by exact_mod_cast (hL_le : L ≤ L_max)))
  push_cast at hconv_val
  have hm_lo_z : (ghostExp p a s n_lo k_bullet : ℤ) = (L_max : ℤ) - (L : ℤ) := by
    rw [hm_eq n_lo hlo_in, show (n_lo : ℤ) - c = -(L : ℤ) by omega, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hm_hi_z : (ghostExp p a s n_hi k_bullet : ℤ) = (L_max : ℤ) - (L : ℤ) := by
    rw [hm_eq n_hi hhi_in, show (n_hi : ℤ) - c = (L : ℤ) by omega,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hm_n_z : (ghostExp p a s n k_bullet : ℤ) = (L_max : ℤ) - |(n : ℤ) - c| :=
    hm_eq n habs_n.le
  rw [hm_lo_z, hdp_lo] at hg_lo_val
  rw [hm_hi_z, hdp_hi] at hg_hi_val
  rw [hm_n_z] at hg_n_val
  push_cast at hg_lo_val hg_hi_val hg_n_val
  have hadm : TauCeti.IsAdmissible (fun j ↦ padicNormAddVal p K
      ((evalGhostSeries p a s ι_K w_star).coeff j)) :=
    TauCeti.isAdmissible_of_lowerConvexEnvelope_ne_top (n := 0) (by
      rw [← PowerSeries.newtonPolygon_def (evalGhostSeries p a s ι_K w_star) (padicNormAddVal p K),
        ← ghostNewtonPolygon_eq]
      exact hfin 0)
  have hNP_lo : (ghostNewtonPolygon p a s w_star n_lo).untop₀ ≤
      (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n_lo))).untop₀ := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    refine WithTop.untop₀_le_untop₀ ?_ ?_
    · rw [padicNormAddVal_apply_of_ne_zero hg_lo_ne]
      exact WithTop.coe_ne_top
    · simpa only [coeff_evalGhostSeries] using TauCeti.lowerConvexEnvelope_le hadm n_lo
  have hNP_hi : (ghostNewtonPolygon p a s w_star n_hi).untop₀ ≤
      (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n_hi))).untop₀ := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    refine WithTop.untop₀_le_untop₀ ?_ ?_
    · rw [padicNormAddVal_apply_of_ne_zero hg_hi_ne]
      exact WithTop.coe_ne_top
    · simpa only [coeff_evalGhostSeries] using TauCeti.lowerConvexEnvelope_le hadm n_hi
  have hNP_n : (ghostNewtonPolygon p a s w_star n).untop₀ =
      (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n))).untop₀ := by
    rw [hvtx_eq]
  have hd1 : ((n - n_lo : ℕ) : ℝ) = (n : ℝ) - (n_lo : ℝ) := by
    exact_mod_cast (by omega : ((n - n_lo : ℕ) : ℤ) = (n : ℤ) - (n_lo : ℤ))
  have hd2 : ((n_hi - n : ℕ) : ℝ) = (n_hi : ℝ) - (n : ℝ) := by
    exact_mod_cast (by omega : ((n_hi - n : ℕ) : ℤ) = (n_hi : ℤ) - (n : ℤ))
  have hd : ((n_hi - n_lo : ℕ) : ℝ) = (n_hi : ℝ) - (n_lo : ℝ) := by
    exact_mod_cast (by omega : ((n_hi - n_lo : ℕ) : ℤ) = (n_hi : ℤ) - (n_lo : ℤ))
  have hch_g : ((n - n_lo : ℕ) : ℝ) *
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n_hi))).untop₀ +
      ((n_hi - n : ℕ) : ℝ) *
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n_lo))).untop₀ ≤
      ((n_hi - n_lo : ℕ) : ℝ) *
        (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n))).untop₀ := by
    rw [hg_lo_val, hg_hi_val, hg_n_val]
    have hmid_le : ghostDelta p a s k_bullet (L : ℤ) - (L : ℝ) * μ ≤
        ghostDeltaPrime p a s k_bullet ((n : ℤ) - c) - |(n : ℝ) - (c : ℝ)| * μ :=
      hconv_val.trans (sub_le_sub_right hdp_n_ge _)
    have hmul_mid := mul_le_mul_of_nonneg_left hmid_le (Nat.cast_nonneg (n_hi - n_lo))
    have hlhs_eq :
        ((n - n_lo : ℕ) : ℝ) * (((L_max : ℝ) - (L : ℝ)) * μ + ghostDelta p a s k_bullet (L : ℤ) +
            α_tot * (n_hi : ℝ) + β_tot) +
          ((n_hi - n : ℕ) : ℝ) * (((L_max : ℝ) - (L : ℝ)) * μ +
            ghostDelta p a s k_bullet (L : ℤ) + α_tot * (n_lo : ℝ) + β_tot) =
        ((n_hi - n_lo : ℕ) : ℝ) * (ghostDelta p a s k_bullet (L : ℤ) - (L : ℝ) * μ) +
          ((n_hi - n_lo : ℕ) : ℝ) * ((L_max : ℝ) * μ + α_tot * (n : ℝ) + β_tot) := by
      rw [hd1, hd2, hd]; ring
    have hrhs_eq :
        ((n_hi - n_lo : ℕ) : ℝ) * (((L_max : ℝ) - |(n : ℝ) - (c : ℝ)|) * μ +
            ghostDeltaPrime p a s k_bullet ((n : ℤ) - c) + α_tot * (n : ℝ) + β_tot) =
        ((n_hi - n_lo : ℕ) : ℝ) *
            (ghostDeltaPrime p a s k_bullet ((n : ℤ) - c) - |(n : ℝ) - (c : ℝ)| * μ) +
          ((n_hi - n_lo : ℕ) : ℝ) * ((L_max : ℝ) * μ + α_tot * (n : ℝ) + β_tot) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact add_le_add hmul_mid le_rfl
  have hch_NP : ((n - n_lo : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_star n_hi).untop₀ +
      ((n_hi - n : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_star n_lo).untop₀ ≤
      ((n_hi - n_lo : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_star n).untop₀ := by
    have h1 := mul_le_mul_of_nonneg_left hNP_hi (Nat.cast_nonneg (n - n_lo))
    have h2 := mul_le_mul_of_nonneg_left hNP_lo (Nat.cast_nonneg (n_hi - n))
    rw [hNP_n]
    linarith
  have hconv_seq : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_star) := by
    rw [ghostNewtonPolygon_eq]; exact PowerSeries.isConvexSeq_newtonPolygon _ _
  exact unitSlope_lt_false_of_chord_ge hconv_seq (by omega : n_lo < n) (by omega : n < n_hi)
    (hfin n_lo) (hfin n) (hfin n_hi) hch_NP
    ((isGhostPolygonVertex_iff p a s w_star n).mp hvtx).2.2.2

/-- **Sufficiency for `\underline{Δ}_{k₀}` non-vertices** (`LTXZ24` Proposition 5.26, Conjunct 4
`←`): if `ℓ < L_max(k₀)` and `c_{k₀} ± ℓ ∈ nearSteinbergInterval p a s w_{k₀} k'` with
`k' ≠ k₀`, then `(k' > k₀` for `+ℓ`, `k' < k₀` for `-ℓ`) and `¬ IsGhostDeltaVertex p a s k₀ ℓ`. -/
theorem not_isGhostDeltaVertex_of_mem_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₀ ℓ k' : ℕ}
    (hℓ_lt : ℓ < (newClassicalRank p a s k₀ / 2).toNat) (hk_ne : k' ≠ k₀)
    (hmem : (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
        nearSteinbergInterval p a s ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p])
          k' ∨
      (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
        nearSteinbergInterval p a s ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p])
          k') :
    (((((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
        nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k') → k₀ < k') ∧
    (((((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
        nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k') → k' < k₀) ∧
    ¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) := by
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  let w0 : ℚ_[p] := ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p])
  let wk' : ℚ_[p] := ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
  set L' := nearSteinbergRadius p a s w0 k'
  have hL'1 : 1 ≤ L' := by
    by_contra h0
    have hL0 : nearSteinbergRadius p a s w0 k' = 0 := by dsimp [L'] at h0; omega
    change _ ∈ nearSteinbergInterval p a s w0 k' ∨ _ ∈ nearSteinbergInterval p a s w0 k' at hmem
    rw [nearSteinbergInterval_eq] at hmem
    simp [hL0] at hmem
  obtain ⟨hL'_le, h2L', hspec, hstrict⟩ := nearSteinbergRadius_spec hL'1
  change L' ≤ (newClassicalRank p a s k' / 2).toNat at hL'_le
  change 2 * (L' : ℤ) ≤ newClassicalRank p a s k' at h2L'
  have hw_ne : w0 ≠ wk' := ghostWeight_point_sub_ne_zero hp2_ne a s hk_ne.symm |> sub_ne_zero.mp
  have hinc_val : ghostDeltaIncrement p a s k' L' ≤
      (padicNormAddVal p ℚ_[p] (w0 - wk')).untop₀ := hspec.resolve_left hw_ne
  obtain ⟨hk_gt, hur0_ge, hhi0_ge⟩ :=
    nearSteinberg_exclusion hp ha1 ha2 hs hk_ne.symm hL'1 h2L' hinc_val
  set c0 : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
  set c' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
  have hplus_imp : (((c0 + (ℓ : ℤ) : ℤ) : ℝ) ∈ nearSteinbergInterval p a s w0 k') → k₀ < k' := by
    intro hmp
    rw [nearSteinbergInterval_eq] at hmp
    simp only [show nearSteinbergRadius p a s w0 k' ≠ 0 by dsimp [L'] at hL'1; omega,
      ↓reduceIte, Set.mem_Ioo] at hmp
    change ((c' : ℝ) - (L' : ℝ)) < ((c0 + (ℓ : ℤ) : ℤ) : ℝ) ∧
      ((c0 + (ℓ : ℤ) : ℤ) : ℝ) < ((c' : ℝ) + (L' : ℝ)) at hmp
    have h1 : c' - (L' : ℤ) < c0 + (ℓ : ℤ) := by exact_mod_cast hmp.1
    have h2 : c0 + (ℓ : ℤ) < c' + (L' : ℤ) := by exact_mod_cast hmp.2
    have := newClassicalRank_eq p a s k₀
    have hur0_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k₀
    dsimp [c0, c'] at h1 h2
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_abs : |(k₀ : ℤ) - (k' : ℤ)| = (k₀ : ℤ) - (k' : ℤ) := abs_of_pos (by omega)
      rw [hk_abs] at hk_gt
      omega
    · exact hgt
  have hminus_imp : (((c0 - (ℓ : ℤ) : ℤ) : ℝ) ∈ nearSteinbergInterval p a s w0 k') → k' < k₀ := by
    intro hmm
    rw [nearSteinbergInterval_eq] at hmm
    simp only [show nearSteinbergRadius p a s w0 k' ≠ 0 by dsimp [L'] at hL'1; omega,
      ↓reduceIte, Set.mem_Ioo] at hmm
    change ((c' : ℝ) - (L' : ℝ)) < ((c0 - (ℓ : ℤ) : ℤ) : ℝ) ∧
      ((c0 - (ℓ : ℤ) : ℤ) : ℝ) < ((c' : ℝ) + (L' : ℝ)) at hmm
    have h1 : c' - (L' : ℤ) < c0 - (ℓ : ℤ) := by exact_mod_cast hmm.1
    have h2 : c0 - (ℓ : ℤ) < c' + (L' : ℤ) := by exact_mod_cast hmm.2
    have := newClassicalRank_eq p a s k₀
    have hur0_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k₀
    dsimp [c0, c'] at h1 h2
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact hlt
    · have hk_abs : |(k₀ : ℤ) - (k' : ℤ)| = (k' : ℤ) - (k₀ : ℤ) := by
        rw [abs_of_neg (by omega)]; ring
      rw [hk_abs] at hk_gt
      omega
  refine ⟨hplus_imp, hminus_imp, fun hvtx0 ↦ ?_⟩
  set L_max0 : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  set L_max' : ℕ := (newClassicalRank p a s k' / 2).toNat
  have hnew0_even : newClassicalRank p a s k₀ = 2 * (L_max0 : ℤ) := by
    have := newClassicalRank_eq p a s k₀; dsimp [L_max0]; omega
  have hnew'_even : newClassicalRank p a s k' = 2 * (L_max' : ℤ) := by
    have := newClassicalRank_eq p a s k'; dsimp [L_max']; omega
  have hur0_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k₀
  have hur'_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k'
  have hc'_ge_L' : (L' : ℤ) ≤ c' := by
    have := newClassicalRank_eq p a s k'
    dsimp [c', L_max'] at hnew'_even ⊢
    omega
  set n_lo : ℕ := (c' - (L' : ℤ)).toNat
  set n_hi : ℕ := (c' + (L' : ℤ)).toNat
  have hn_lo_z : (n_lo : ℤ) = c' - (L' : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn_hi_z : (n_hi : ℤ) = c' + (L' : ℤ) := Int.toNat_of_nonneg (by omega)
  obtain ⟨r0, hr0_abs, hn_mem⟩ :
      ∃ r0 : ℤ, |r0| = (ℓ : ℤ) ∧
        (((c0 + r0 : ℤ) : ℝ) ∈ nearSteinbergInterval p a s w0 k') := by
    rcases hmem with hp_m | hm_m
    · exact ⟨(ℓ : ℤ), abs_of_nonneg (Nat.cast_nonneg ℓ), hp_m⟩
    · exact ⟨-(ℓ : ℤ), by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg ℓ)], by
        simpa [sub_eq_add_neg] using hm_m⟩
  rw [nearSteinbergInterval_eq] at hn_mem
  simp only [show nearSteinbergRadius p a s w0 k' ≠ 0 by dsimp [L'] at hL'1; omega,
    ↓reduceIte, Set.mem_Ioo] at hn_mem
  change ((c' : ℝ) - (L' : ℝ)) < ((c0 + r0 : ℤ) : ℝ) ∧
    ((c0 + r0 : ℤ) : ℝ) < ((c' : ℝ) + (L' : ℝ)) at hn_mem
  have hn_lo_lt : (n_lo : ℤ) < c0 + r0 := by
    rw [hn_lo_z]; exact_mod_cast hn_mem.1
  have hn_lt_hi : c0 + r0 < (n_hi : ℤ) := by
    rw [hn_hi_z]; exact_mod_cast hn_mem.2
  have hc0_lmax_pre : (L_max0 : ℤ) = c0 - unramifiedClassicalRank p a s k₀ := by
    have := newClassicalRank_eq p a s k₀; dsimp [c0]; omega
  have hc0_lo_bound : unramifiedClassicalRank p a s k₀ ≤ (n_lo : ℤ) ∧
      (n_hi : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k₀ := by
    have habs_r0 := abs_le.mp (le_of_eq hr0_abs)
    have hr0_rng : unramifiedClassicalRank p a s k₀ < c0 + r0 ∧
        c0 + r0 < 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k₀ := by
      dsimp [c0] at hc0_lmax_pre ⊢; omega
    have hdur0 : unramifiedClassicalRank p a s k₀ ≤ c' - (L' : ℤ) ∨
        c' + (L' : ℤ) ≤ unramifiedClassicalRank p a s k₀ := by
      rcases le_total (unramifiedClassicalRank p a s k₀) c' with hle | hle
      · left; rw [abs_of_nonpos (by omega)] at hur0_ge; omega
      · right; rw [abs_of_nonneg (by omega)] at hur0_ge; omega
    have hdhi0 : 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k₀ ≤
          c' - (L' : ℤ) ∨
        c' + (L' : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k₀ := by
      rcases le_total
          (2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k₀) c' with
        hle | hle
      · left; rw [abs_of_nonpos (by omega)] at hhi0_ge; omega
      · right; rw [abs_of_nonneg (by omega)] at hhi0_ge; omega
    omega
  set n : ℕ := (c0 + r0).toNat
  have hn_z : (n : ℤ) = c0 + r0 := Int.toNat_of_nonneg (by omega)
  have hc0_not : c0 ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hm
    rw [hn_lo_z, hn_hi_z, Set.mem_Ioo] at hm
    dsimp [c0, c'] at hm
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rw [abs_of_pos (by omega)] at hk_gt; omega
    · rw [show (k₀ : ℤ) - (k' : ℤ) = -((k' : ℤ) - (k₀ : ℤ)) by ring, abs_neg,
        abs_of_pos (by omega)] at hk_gt; omega
  have hur0_not : unramifiedClassicalRank p a s k₀ ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hm; rw [Set.mem_Ioo] at hm; omega
  have hhi0_not : 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k₀ ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hm; rw [Set.mem_Ioo] at hm; omega
  obtain ⟨u0, v0, hu0v0⟩ := ghostExp_affine_of_disjoint_centers (by omega) ha1 ha2 hs
    (by omega : n_lo ≤ n_hi) hc0_not hur0_not hhi0_not
  have hno_root : ∀ kb : ℕ, kb ∉ ({k', k₀} : Finset ℕ) →
      w0 = algebraMap ℚ_[p] ℚ_[p]
        ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
      ∀ n' : ℕ, |(n' : ℤ) - c'| ≤ (L' : ℤ) → ghostExp p a s n' kb = 0 := by
    intro kb hkb hw_kb
    exfalso
    have heq_wt := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp hw_kb)
    rw [ghostWeight_eq, ghostWeight_eq] at heq_wt
    have hmul : ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) = ((p - 1 : ℕ) : ℤ) * (kb : ℤ) := by
      push_cast at heq_wt ⊢; linarith
    have hk_eq : k₀ = kb := Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)
    exact hkb (by simp [hk_eq])
  obtain ⟨α, β, hshift⟩ := ghostHatFactor_padicNormAddVal_eq_shift hp ha1 ha2 hs hL'1 h2L'
    {k', k₀} (Finset.mem_insert_self k' {k₀})
    (by simpa [w0, wk'] using Or.inr hinc_val) hno_root
  set μ : ℝ := (padicNormAddVal p ℚ_[p] (w0 - wk')).untop₀
  have hsym_μ : (padicNormAddVal p ℚ_[p] (wk' - w0)).untop₀ = μ := by
    dsimp [μ]
    have hneg : wk' - w0 = -(w0 - wk') := by ring
    rw [hneg, padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw_ne)),
      padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hw_ne), norm_neg]
  have hm'_eq : ∀ n' : ℕ, |(n' : ℤ) - c'| ≤ (L' : ℤ) →
      (ghostExp p a s n' k' : ℤ) = (L_max' : ℤ) - |(n' : ℤ) - c'| := by
    intro n' hn'
    have hL'_le_z : (L' : ℤ) ≤ (L_max' : ℤ) := by exact_mod_cast (hL'_le : L' ≤ L_max')
    rcases eq_or_lt_of_le (hn'.trans hL'_le_z) with heq | hlt
    · rw [heq, sub_self, ghostExp_eq]
      by_cases h0 : n' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hnot : ¬ (unramifiedClassicalRank p a s k' < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k') := by
          have := newClassicalRank_eq p a s k'
          have := abs_eq (Nat.cast_nonneg L_max') |>.mp heq
          dsimp [c'] at this; omega
        rw [ite_eq_right hnot, Nat.cast_zero]
    · have hexp_ne : ghostExp p a s n' k' ≠ 0 := by
        have := newClassicalRank_eq p a s k'
        have hn'_pos : n' ≠ 0 := by
          have := abs_lt.mp hlt; dsimp [c'] at this; omega
        rw [ghostExp_eq]
        simp only [hn'_pos, ↓reduceIte]
        have hcond : unramifiedClassicalRank p a s k' < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k' := by
          have := abs_lt.mp hlt; dsimp [c'] at this; omega
        rw [ite_eq_left hcond]
        omega
      rw [(ghostExp_eq_half_new_sub_abs hexp_ne).2.1, hnew'_even, mul_comm,
        Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  let α_tot : ℝ := α - (u0 : ℝ) * μ +
    ((ghostWeight p a s k' : ℝ) - (ghostWeight p a s k₀ : ℝ)) / 2
  let β_tot : ℝ := β - (v0 : ℝ) * μ -
    (((ghostWeight p a s k' : ℝ) - 2) / 2) * (c' : ℝ) +
    (((ghostWeight p a s k₀ : ℝ) - 2) / 2) * (c0 : ℝ)
  have hdp0_eq : ∀ n' : ℕ, |(n' : ℤ) - c'| ≤ (L' : ℤ) →
      ghostDeltaPrime p a s k₀ ((n' : ℤ) - c0) =
        ((ghostExp p a s n' k' : ℤ) : ℝ) * μ +
          ghostDeltaPrime p a s k' ((n' : ℤ) - c') + α_tot * (n' : ℝ) + β_tot := by
    intro n' hn'
    have hn'_lo : n_lo ≤ n' := by have := (abs_le.mp hn').1; omega
    have hn'_hi : n' ≤ n_hi := by have := (abs_le.mp hn').2; omega
    have hfac0 := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n' k₀ k'
      hk_ne
    have hfac' := eval_ghostHatFactor_erase_eq_mul (a := a) (s := s) hp2 (by omega) hs n' k' k₀
      hk_ne.symm
    have hpair_comm : ({k₀, k'} : Finset ℕ) = ({k', k₀} : Finset ℕ) := Finset.pair_comm k₀ k'
    have hshift_n' := (hshift n' hn').2
    have hpow0_val : ∀ e : ℕ, (padicNormAddVal p ℚ_[p]
        (((w0 - wk') ^ e : ℚ_[p]))).untop₀ = (e : ℝ) * μ := by
      intro e
      simpa [μ] using padicNormAddVal_pow_untop₀ (p := p) (sub_ne_zero.mpr hw_ne) e
    have hpow'_val : ∀ e : ℕ, (padicNormAddVal p ℚ_[p]
        (((wk' - w0) ^ e : ℚ_[p]))).untop₀ = (e : ℝ) * μ := by
      intro e
      simpa [hsym_μ] using padicNormAddVal_pow_untop₀ (p := p) (sub_ne_zero.mpr hw_ne.symm) e
    have hev_eq0 :
        (((ghostHatFactor p a s n' {k₀}).eval
          (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) =
        (w0 - wk') ^ ghostExp p a s n' k' *
          (((ghostHatFactor p a s n' {k', k₀}).eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) := by
      rw [hfac0, hpair_comm, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      push_cast; rfl
    have hev_eq' :
        (((ghostHatFactor p a s n' {k'}).eval
          (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p]) =
        (wk' - w0) ^ ghostExp p a s n' k₀ *
          (((ghostHatFactor p a s n' {k', k₀}).eval
            (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p]) := by
      rw [hfac', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      push_cast; rfl
    have hhat0_ne : (((ghostHatFactor p a s n' {k', k₀}).eval
        (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      eval_ghostHatFactor_ne_zero hp2 n' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hhat'_ne : (((ghostHatFactor p a s n' {k', k₀}).eval
        (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      eval_ghostHatFactor_ne_zero hp2 n' (Finset.mem_insert_self _ _)
    have hpow0_ne : (w0 - wk') ^ ghostExp p a s n' k' ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hw_ne)
    have hpow'_ne0 : (wk' - w0) ^ ghostExp p a s n' k₀ ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hw_ne.symm)
    have hv0_split : (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n' {k₀}).eval
          (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
        (ghostExp p a s n' k' : ℝ) * μ +
          (padicNormAddVal p ℚ_[p]
            (((ghostHatFactor p a s n' {k', k₀}).eval
              (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ := by
      rw [hev_eq0, padicNormAddVal_mul_untop₀_local (p := p) hpow0_ne hhat0_ne, hpow0_val]
    have hv'_split : (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s n' {k'}).eval
          (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
        (ghostExp p a s n' k₀ : ℝ) * μ +
          (padicNormAddVal p ℚ_[p]
            (((ghostHatFactor p a s n' {k', k₀}).eval
              (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ := by
      rw [hev_eq', padicNormAddVal_mul_untop₀_local (p := p) hpow'_ne0 hhat'_ne, hpow'_val]
    have hshift_qp : (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' {k', k₀}).eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' {k', k₀}).eval
            (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
        α * (n' : ℝ) + β := by
      have hhom : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w0
            (ghostHatFactor p a s n' {k', k₀}) =
          (((ghostHatFactor p a s n' {k', k₀}).eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p]) := by
        have hhom' := (Polynomial.hom_eval₂ (ghostHatFactor p a s n' {k', k₀})
          (RingHom.id ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p])
          (weightPoint p (ghostWeight p a s k₀ : ℤ))).symm
        rw [RingHom.comp_id] at hhom'
        exact hhom'
      rw [hhom] at hshift_n'
      exact hshift_n'
    have hdp0_def : ghostDeltaPrime p a s k₀ ((n' : ℤ) - c0) =
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' {k₀}).eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
          ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * ((n' : ℝ) - (c0 : ℝ)) := by
      rw [ghostDeltaPrime_eq, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
      have hidx : ((k₀ : ℤ) + 1 - deltaShift p a s + ((n' : ℤ) - c0)).toNat = n' := by
        dsimp [c0]; omega
      rw [hidx]; push_cast; rfl
    have hdp'_def : ghostDeltaPrime p a s k' ((n' : ℤ) - c') =
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' {k'}).eval
            (weightPoint p (ghostWeight p a s k' : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
          ((ghostWeight p a s k' : ℝ) - 2) / 2 * ((n' : ℝ) - (c' : ℝ)) := by
      rw [ghostDeltaPrime_eq, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
      have hidx : ((k' : ℤ) + 1 - deltaShift p a s + ((n' : ℤ) - c')).toNat = n' := by
        dsimp [c']; omega
      rw [hidx]; push_cast; rfl
    have hm0_r : (ghostExp p a s n' k₀ : ℝ) = (u0 : ℝ) * (n' : ℝ) + (v0 : ℝ) := by
      exact_mod_cast hu0v0 n' hn'_lo hn'_hi
    rw [hdp0_def, hdp'_def, hv0_split, hv'_split, hm0_r]
    dsimp [α_tot, β_tot]
    push_cast
    linarith [hshift_qp]
  have hlo_in : |(n_lo : ℤ) - c'| ≤ (L' : ℤ) := by rw [hn_lo_z, abs_le]; omega
  have hhi_in : |(n_hi : ℤ) - c'| ≤ (L' : ℤ) := by rw [hn_hi_z, abs_le]; omega
  have hn_in : |(n : ℤ) - c'| ≤ (L' : ℤ) := by rw [hn_z, abs_le]; omega
  have hvtx_delta' := isGhostDeltaVertex_nearSteinbergRadius (p := p) (a := a) (s := s)
    (w_star := w0) (k_bullet := k') hL'1
  have hdp'_L' := ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_delta'
  have hdp'_negL' := ghostDeltaPrime_neg_eq hp ha1 ha2 hs k'
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2L')
  have hdp'_lo : ghostDeltaPrime p a s k' ((n_lo : ℤ) - c') = ghostDelta p a s k' (L' : ℤ) := by
    rw [show (n_lo : ℤ) - c' = -(L' : ℤ) by omega, hdp'_negL', hdp'_L']
  have hdp'_hi : ghostDeltaPrime p a s k' ((n_hi : ℤ) - c') = ghostDelta p a s k' (L' : ℤ) := by
    rw [show (n_hi : ℤ) - c' = (L' : ℤ) by omega, hdp'_L']
  have hdp'_n_ge : ghostDelta p a s k' ((n : ℤ) - c') ≤
      ghostDeltaPrime p a s k' ((n : ℤ) - c') := by
    refine ghostDelta_le_ghostDeltaPrime a s k' ?_
    change |(n : ℤ) - c'| ≤ (L_max' : ℤ)
    exact hn_in.trans (by exact_mod_cast (hL'_le : L' ≤ L_max'))
  have hinc_lt' : L' = L_max' ∨
      (L' < L_max' ∧ μ < ghostDeltaIncrement p a s k' (L' + 1)) := by
    rcases eq_or_lt_of_le hL'_le with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (hstrict (L' + 1) (Nat.lt_succ_self L') h).2⟩
  have hconv_val := ghostDelta_add_mul_val_ge_of_spec hp ha1 ha2 hs hL'1 hL'_le hinc_val hinc_lt'
    (r := (n : ℤ) - c') (by
      change |(n : ℤ) - c'| ≤ (L_max' : ℤ)
      exact hn_in.trans (by exact_mod_cast (hL'_le : L' ≤ L_max')))
  push_cast at hconv_val
  have heq_lo' : ghostDeltaPrime p a s k₀ ((n_lo : ℤ) - c0) =
      ((L_max' : ℝ) - (L' : ℝ)) * μ + ghostDelta p a s k' (L' : ℤ) +
        α_tot * (n_lo : ℝ) + β_tot := by
    have h1 := hdp0_eq n_lo hlo_in
    have h2 : (n_lo : ℤ) - c' = -(L' : ℤ) := by omega
    rw [hm'_eq n_lo hlo_in, show |(n_lo : ℤ) - c'| = (L' : ℤ) by
      rw [h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg L')]] at h1
    rw [hdp'_lo] at h1
    push_cast at h1
    exact h1
  have heq_hi' : ghostDeltaPrime p a s k₀ ((n_hi : ℤ) - c0) =
      ((L_max' : ℝ) - (L' : ℝ)) * μ + ghostDelta p a s k' (L' : ℤ) +
        α_tot * (n_hi : ℝ) + β_tot := by
    have h1 := hdp0_eq n_hi hhi_in
    have h2 : (n_hi : ℤ) - c' = (L' : ℤ) := by omega
    rw [hm'_eq n_hi hhi_in, show |(n_hi : ℤ) - c'| = (L' : ℤ) by
      rw [h2, abs_of_nonneg (Nat.cast_nonneg L')]] at h1
    rw [hdp'_hi] at h1
    push_cast at h1
    exact h1
  have heq_n' : ghostDeltaPrime p a s k₀ ((n : ℤ) - c0) =
      ((L_max' : ℝ) - |(n : ℝ) - (c' : ℝ)|) * μ +
        ghostDeltaPrime p a s k' ((n : ℤ) - c') + α_tot * (n : ℝ) + β_tot := by
    have h1 := hdp0_eq n hn_in
    rw [hm'_eq n hn_in] at h1
    push_cast at h1
    exact h1
  have hd1 : ((n - n_lo : ℕ) : ℝ) = (n : ℝ) - (n_lo : ℝ) := by
    exact_mod_cast (by omega : ((n - n_lo : ℕ) : ℤ) = (n : ℤ) - (n_lo : ℤ))
  have hd2 : ((n_hi - n : ℕ) : ℝ) = (n_hi : ℝ) - (n : ℝ) := by
    exact_mod_cast (by omega : ((n_hi - n : ℕ) : ℤ) = (n_hi : ℤ) - (n : ℤ))
  have hd : ((n_hi - n_lo : ℕ) : ℝ) = (n_hi : ℝ) - (n_lo : ℝ) := by
    exact_mod_cast (by omega : ((n_hi - n_lo : ℕ) : ℤ) = (n_hi : ℤ) - (n_lo : ℤ))
  have hch_dp : ((n - n_lo : ℕ) : ℝ) * ghostDeltaPrime p a s k₀ ((n_hi : ℤ) - c0) +
      ((n_hi - n : ℕ) : ℝ) * ghostDeltaPrime p a s k₀ ((n_lo : ℤ) - c0) ≤
      ((n_hi - n_lo : ℕ) : ℝ) * ghostDeltaPrime p a s k₀ ((n : ℤ) - c0) := by
    rw [heq_lo', heq_hi', heq_n']
    have hmid_le : ghostDelta p a s k' (L' : ℤ) - (L' : ℝ) * μ ≤
        ghostDeltaPrime p a s k' ((n : ℤ) - c') - |(n : ℝ) - (c' : ℝ)| * μ :=
      hconv_val.trans (sub_le_sub_right hdp'_n_ge _)
    have hmul_mid := mul_le_mul_of_nonneg_left hmid_le (Nat.cast_nonneg (n_hi - n_lo))
    have hlhs_eq :
        ((n - n_lo : ℕ) : ℝ) * (((L_max' : ℝ) - (L' : ℝ)) * μ + ghostDelta p a s k' (L' : ℤ) +
            α_tot * (n_hi : ℝ) + β_tot) +
          ((n_hi - n : ℕ) : ℝ) * (((L_max' : ℝ) - (L' : ℝ)) * μ +
            ghostDelta p a s k' (L' : ℤ) + α_tot * (n_lo : ℝ) + β_tot) =
        ((n_hi - n_lo : ℕ) : ℝ) * (ghostDelta p a s k' (L' : ℤ) - (L' : ℝ) * μ) +
          ((n_hi - n_lo : ℕ) : ℝ) * ((L_max' : ℝ) * μ + α_tot * (n : ℝ) + β_tot) := by
      rw [hd1, hd2, hd]; ring
    have hrhs_eq :
        ((n_hi - n_lo : ℕ) : ℝ) * (((L_max' : ℝ) - |(n : ℝ) - (c' : ℝ)|) * μ +
            ghostDeltaPrime p a s k' ((n : ℤ) - c') + α_tot * (n : ℝ) + β_tot) =
        ((n_hi - n_lo : ℕ) : ℝ) *
            (ghostDeltaPrime p a s k' ((n : ℤ) - c') - |(n : ℝ) - (c' : ℝ)| * μ) +
          ((n_hi - n_lo : ℕ) : ℝ) * ((L_max' : ℝ) * μ + α_tot * (n : ℝ) + β_tot) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact add_le_add hmul_mid le_rfl
  have hvtx0_r0 : IsGhostDeltaVertex p a s k₀ r0 :=
    (isGhostDeltaVertex_iff_natAbs hp ha1 ha2 hs k₀).mpr
      (by rw [Int.natCast_natAbs, hr0_abs]; exact hvtx0)
  have hdelta0_n : ghostDelta p a s k₀ r0 = ghostDeltaPrime p a s k₀ r0 :=
    ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx0_r0
  have hc0_lmax : (L_max0 : ℤ) = c0 - unramifiedClassicalRank p a s k₀ := by
    have := newClassicalRank_eq p a s k₀
    dsimp [c0]
    omega
  have hc0_rng : -(L_max0 : ℤ) ≤ (n_lo : ℤ) - c0 ∧ (n_lo : ℤ) - c0 < r0 ∧
      r0 < (n_hi : ℤ) - c0 ∧ (n_hi : ℤ) - c0 ≤ (L_max0 : ℤ) := by
    have := abs_le.mp (le_of_eq hr0_abs)
    dsimp [c0] at hc0_lo_bound hn_lo_lt hn_lt_hi hn_z ⊢
    omega
  have hdelta0_lo : ghostDelta p a s k₀ ((n_lo : ℤ) - c0) ≤
      ghostDeltaPrime p a s k₀ ((n_lo : ℤ) - c0) :=
    ghostDelta_le_ghostDeltaPrime a s k₀ (by
      change |(n_lo : ℤ) - c0| ≤ (L_max0 : ℤ)
      rw [abs_le]; omega)
  have hdelta0_hi : ghostDelta p a s k₀ ((n_hi : ℤ) - c0) ≤
      ghostDeltaPrime p a s k₀ ((n_hi : ℤ) - c0) :=
    ghostDelta_le_ghostDeltaPrime a s k₀ (by
      change |(n_hi : ℤ) - c0| ≤ (L_max0 : ℤ)
      rw [abs_le]; omega)
  have hch_delta0 : ((n - n_lo : ℕ) : ℝ) * ghostDelta p a s k₀ ((n_hi : ℤ) - c0) +
      ((n_hi - n : ℕ) : ℝ) * ghostDelta p a s k₀ ((n_lo : ℤ) - c0) ≤
      ((n_hi - n_lo : ℕ) : ℝ) * ghostDelta p a s k₀ r0 := by
    have h1 := mul_le_mul_of_nonneg_left hdelta0_hi (Nat.cast_nonneg (n - n_lo))
    have h2 := mul_le_mul_of_nonneg_left hdelta0_lo (Nat.cast_nonneg (n_hi - n))
    rw [hdelta0_n, show r0 = (n : ℤ) - c0 by omega]
    linarith
  set i0 : ℕ := ((L_max0 : ℤ) + ((n_lo : ℤ) - c0)).toNat
  set m0 : ℕ := ((L_max0 : ℤ) + r0).toNat
  set j0 : ℕ := ((L_max0 : ℤ) + ((n_hi : ℤ) - c0)).toNat
  have hi0_le : i0 ≤ 2 * L_max0 := by dsimp [i0]; omega
  have hj0_le : j0 ≤ 2 * L_max0 := by dsimp [j0]; omega
  have hm0_le : m0 ≤ 2 * L_max0 := by dsimp [m0]; omega
  have hi0_lt : i0 < m0 := by dsimp [i0, m0]; omega
  have hm0_lt : m0 < j0 := by dsimp [m0, j0]; omega
  have hne_i0 : ghostDeltaSeq p a s k₀ i0 ≠ ⊤ := ghostDeltaSeq_ne_top hi0_le
  have hne_m0 : ghostDeltaSeq p a s k₀ m0 ≠ ⊤ := ghostDeltaSeq_ne_top hm0_le
  have hne_j0 : ghostDeltaSeq p a s k₀ j0 ≠ ⊤ := ghostDeltaSeq_ne_top hj0_le
  have hdiff1 : m0 - i0 = n - n_lo := by dsimp [m0, i0]; omega
  have hdiff2 : j0 - m0 = n_hi - n := by dsimp [j0, m0]; omega
  have hdiff : j0 - i0 = n_hi - n_lo := by dsimp [j0, i0]; omega
  have hch_seq : ((m0 - i0 : ℕ) : ℝ) * (ghostDeltaSeq p a s k₀ j0).untop₀ +
      ((j0 - m0 : ℕ) : ℝ) * (ghostDeltaSeq p a s k₀ i0).untop₀ ≤
      ((j0 - i0 : ℕ) : ℝ) * (ghostDeltaSeq p a s k₀ m0).untop₀ := by
    rw [ghostDelta_eq, ghostDelta_eq, ghostDelta_eq] at hch_delta0
    rw [hdiff1, hdiff2, hdiff]
    exact hch_delta0
  have hconv_d := TauCeti.isConvexSeq_lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k₀)
  rw [← ghostDeltaSeq_eq] at hconv_d
  have hnot_sl := unitSlope_lt_false_of_chord_ge hconv_d hi0_lt hm0_lt hne_i0 hne_m0 hne_j0 hch_seq
  rw [isGhostDeltaVertex_iff] at hvtx0_r0
  rcases hvtx0_r0 with hend | ⟨_, hsl⟩
  · omega
  · exact hnot_sl hsl

/-- **Valuation-profile interval nestedness** (`LTXZ24` Proposition 5.16(2)): for any valuation
profile `val : ℕ → ℝ` and pair `k₁, k₂ : ℕ` satisfying `min (val k₁) (val k₂) ≤ v_p(w_{k₁} -
w_{k₂})`, the intervals `valNearSteinbergInterval p a s val k₁` and `valNearSteinbergInterval p a s
val k₂` are either disjoint or nested. -/
theorem valNearSteinbergInterval_nested {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (val : ℕ → ℝ) (k₁ k₂ : ℕ)
    (htri : k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    Disjoint (valNearSteinbergInterval p a s val k₁) (valNearSteinbergInterval p a s val k₂) ∨
      valNearSteinbergInterval p a s val k₁ ⊆ valNearSteinbergInterval p a s val k₂ ∨
      valNearSteinbergInterval p a s val k₂ ⊆ valNearSteinbergInterval p a s val k₁ := by
  have hp2_ne : p ≠ 2 := by omega
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hndisj, hnsub12, hnsub21⟩
  have hne : k₁ ≠ k₂ := by
    rintro rfl; exact hnsub12 Set.Subset.rfl
  have hsym : ∀ u₁ u₂ : ℕ, u₁ ≠ u₂ → val u₂ ≤ val u₁ →
      min (val u₁) (val u₂) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s u₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      valNearSteinbergInterval p a s val u₁ ∩ valNearSteinbergInterval p a s val u₂ ≠ ∅ →
      ¬ valNearSteinbergInterval p a s val u₁ ⊆ valNearSteinbergInterval p a s val u₂ →
      ¬ valNearSteinbergInterval p a s val u₂ ⊆ valNearSteinbergInterval p a s val u₁ →
      False := by
    intro u₁ u₂ hu_ne hu_le hmin_le hinter_ne hns12 hns21
    set L₁ := valNearSteinbergRadius p a s val u₁
    set L₂ := valNearSteinbergRadius p a s val u₂
    have hL₁_pos : 1 ≤ L₁ := by
      by_contra h0
      apply hns12
      rw [valNearSteinbergInterval_eq]
      simp [show valNearSteinbergRadius p a s val u₁ = 0 by omega]
    have hL₂_pos : 1 ≤ L₂ := by
      by_contra h0
      apply hns21
      rw [valNearSteinbergInterval_eq]
      simp [show valNearSteinbergRadius p a s val u₂ = 0 by omega]
    obtain ⟨hL₁_le, _, _, _⟩ := valNearSteinbergRadius_spec hL₁_pos
    obtain ⟨hL₂_le, h2L₂, hinc₂, _⟩ := valNearSteinbergRadius_spec hL₂_pos
    have hinc2_le : ghostDeltaIncrement p a s u₂ L₂ ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s u₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ :=
      hinc₂.trans ((le_min hu_le le_rfl).trans hmin_le)
    obtain ⟨_, hur1_ge, hhi1_ge⟩ := nearSteinberg_exclusion hp ha1 ha2 hs hu_ne hL₂_pos h2L₂
      hinc2_le
    have hL1_ne : valNearSteinbergRadius p a s val u₁ ≠ 0 := Nat.ne_of_gt hL₁_pos
    have hL2_ne : valNearSteinbergRadius p a s val u₂ ≠ 0 := Nat.ne_of_gt hL₂_pos
    rw [valNearSteinbergInterval_eq, valNearSteinbergInterval_eq] at hinter_ne hns12 hns21
    simp only [hL1_ne, hL2_ne, ↓reduceIte] at hinter_ne hns12 hns21
    set c₁ : ℤ := (u₁ : ℤ) + 1 - deltaShift p a s
    set c₂ : ℤ := (u₂ : ℤ) + 1 - deltaShift p a s
    obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hinter_ne
    rw [Set.mem_Ioo] at hx1 hx2
    have h12_non : ¬ ((c₁ : ℝ) - (L₁ : ℝ) ≤ (c₂ : ℝ) - (L₂ : ℝ) ∧
        (c₂ : ℝ) + (L₂ : ℝ) ≤ (c₁ : ℝ) + (L₁ : ℝ)) := by
      rintro ⟨hla, hlb⟩
      apply hns21
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hor_end : (((c₁ - (L₁ : ℤ) : ℤ) : ℝ) ∈ Set.Ioo ((c₂ : ℝ) - (L₂ : ℝ))
          ((c₂ : ℝ) + (L₂ : ℝ))) ∨
        (((c₁ + (L₁ : ℤ) : ℤ) : ℝ) ∈ Set.Ioo ((c₂ : ℝ) - (L₂ : ℝ))
          ((c₂ : ℝ) + (L₂ : ℝ))) := by
      by_contra hneither
      push Not at hneither
      have hnot_lo : ¬ ((c₂ : ℝ) - (L₂ : ℝ) < (c₁ : ℝ) - (L₁ : ℝ) ∧
          (c₁ : ℝ) - (L₁ : ℝ) < (c₂ : ℝ) + (L₂ : ℝ)) := by simpa using hneither.1
      have hnot_hi : ¬ ((c₂ : ℝ) - (L₂ : ℝ) < (c₁ : ℝ) + (L₁ : ℝ) ∧
          (c₁ : ℝ) + (L₁ : ℝ) < (c₂ : ℝ) + (L₂ : ℝ)) := by simpa using hneither.2
      have ha_lt_b : (c₁ : ℝ) - (L₁ : ℝ) < (c₂ : ℝ) + (L₂ : ℝ) := hx1.1.trans hx2.2
      have hc_lt_d : (c₂ : ℝ) - (L₂ : ℝ) < (c₁ : ℝ) + (L₁ : ℝ) := hx2.1.trans hx1.2
      apply h12_non
      refine ⟨?_, ?_⟩
      · by_contra hgt; exact hnot_lo ⟨lt_of_not_ge hgt, ha_lt_b⟩
      · by_contra hgt; exact hnot_hi ⟨hc_lt_d, lt_of_not_ge hgt⟩
    have hL₁_lt_max : L₁ < (newClassicalRank p a s u₁ / 2).toNat := by
      rcases eq_or_lt_of_le hL₁_le with h_eq | h_lt
      · exfalso
        have hdur1 : unramifiedClassicalRank p a s u₁ = c₁ - (L₁ : ℤ) := by
          have := newClassicalRank_eq p a s u₁; dsimp [c₁]; omega
        have hdhi1 : 2 * (u₁ : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s u₁ = c₁ + (L₁ : ℤ) := by
          have := newClassicalRank_eq p a s u₁; dsimp [c₁]; omega
        rcases hor_end with hlo | hhi
        · rw [Set.mem_Ioo] at hlo
          have : c₂ - (L₂ : ℤ) < unramifiedClassicalRank p a s u₁ ∧
              unramifiedClassicalRank p a s u₁ < c₂ + (L₂ : ℤ) := by
            rw [hdur1]
            exact ⟨by exact_mod_cast hlo.1, by exact_mod_cast hlo.2⟩
          have h_abs : |unramifiedClassicalRank p a s u₁ - ((u₂ : ℤ) + 1 - deltaShift p a s)| <
              (L₂ : ℤ) := by
            dsimp [c₂] at this
            exact abs_lt.mpr ⟨by omega, by omega⟩
          exact absurd h_abs (not_lt.mpr hur1_ge)
        · rw [Set.mem_Ioo] at hhi
          have : c₂ - (L₂ : ℤ) < 2 * (u₁ : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s u₁ ∧
              2 * (u₁ : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s u₁ < c₂ + (L₂ : ℤ) := by
            rw [hdhi1]
            exact ⟨by exact_mod_cast hhi.1, by exact_mod_cast hhi.2⟩
          have h_abs : |2 * (u₁ : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s u₁ - ((u₂ : ℤ) + 1 - deltaShift p a s)| <
              (L₂ : ℤ) := by
            dsimp [c₂] at this
            exact abs_lt.mpr ⟨by omega, by omega⟩
          exact absurd h_abs (not_lt.mpr hhi1_ge)
      · exact h_lt
    have hL₂_le_rad : L₂ ≤ nearSteinbergRadius p a s
        ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂ := by
      classical
      rw [nearSteinbergRadius_eq]
      dsimp only
      refine Finset.le_sup (f := id) ?_
      simp only [@Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hL₂_pos, hL₂_le⟩, Or.inr hinc2_le⟩
    have hsub_int : ∀ x_int : ℤ,
        ((x_int : ℝ) ∈ Set.Ioo ((c₂ : ℝ) - (L₂ : ℝ)) ((c₂ : ℝ) + (L₂ : ℝ))) →
        (x_int : ℝ) ∈ nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂ := by
      intro x_int hx
      rw [nearSteinbergInterval_eq]
      simp only [show nearSteinbergRadius p a s
          ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂ ≠ 0 by omega,
        ↓reduceIte, Set.mem_Ioo]
      have hreal : (L₂ : ℝ) ≤ (nearSteinbergRadius p a s
          ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂ : ℝ) := by
        exact_mod_cast hL₂_le_rad
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hor_nS : (((c₁ + (L₁ : ℤ) : ℤ) : ℝ) ∈ nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂) ∨
        (((c₁ - (L₁ : ℤ) : ℤ) : ℝ) ∈ nearSteinbergInterval p a s
          ((weightPoint p (ghostWeight p a s u₁ : ℤ) : ℤ_[p]) : ℚ_[p]) u₂) := by
      rcases hor_end with hlo | hhi
      · exact Or.inr (hsub_int _ hlo)
      · exact Or.inl (hsub_int _ hhi)
    have hnot_vtx := (not_isGhostDeltaVertex_of_mem_nearSteinberg hp ha1 ha2 hs hL₁_lt_max
      hu_ne.symm hor_nS).2.2
    exact hnot_vtx (isGhostDeltaVertex_valNearSteinbergRadius hL₁_pos)
  have hinter_ne :
      valNearSteinbergInterval p a s val k₁ ∩ valNearSteinbergInterval p a s val k₂ ≠ ∅ := by
    intro hemp
    exact hndisj (Set.disjoint_iff_inter_eq_empty.mpr hemp)
  rcases le_total (val k₂) (val k₁) with hle | hle
  · exact hsym k₁ k₂ hne hle (htri hne) hinter_ne hnsub12 hnsub21
  · have hsym_val :
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
      rw [padicNormAddVal_weight_sub_eq_factorization hp2_ne hne.symm,
        padicNormAddVal_weight_sub_eq_factorization hp2_ne hne]
      congr 3
      rw [← Int.natAbs_neg ((k₂ : ℤ) - (k₁ : ℤ)), neg_sub]
    have htri_sym : min (val k₂) (val k₁) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
      rw [min_comm, hsym_val]; exact htri hne
    rw [Set.inter_comm] at hinter_ne
    exact hsym k₂ k₁ hne.symm hle htri_sym hinter_ne hnsub21 hnsub12

/-- **Near-Steinberg interval nestedness** (`LTXZ24` Proposition 5.16(2), Conjunct 3): for any
ultrametric `ℚ_[p]`-field `K`, `w_star : K`, and `k₁, k₂ : ℕ`, the open intervals
`nearSteinbergInterval p a s w_star k₁` and `nearSteinbergInterval p a s w_star k₂` are either
disjoint or nested. -/
theorem nearSteinbergInterval_nested {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k₁ k₂ : ℕ) :
    Disjoint (nearSteinbergInterval p a s w_star k₁) (nearSteinbergInterval p a s w_star k₂) ∨
      nearSteinbergInterval p a s w_star k₁ ⊆ nearSteinbergInterval p a s w_star k₂ ∨
      nearSteinbergInterval p a s w_star k₂ ⊆ nearSteinbergInterval p a s w_star k₁ := by
  classical
  have hp2_ne : p ≠ 2 := by omega
  let w_pt : ℕ → ℚ_[p] := fun k ↦ ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p])
  let V_top : ℝ := max (ghostDeltaIncrement p a s k₁ (newClassicalRank p a s k₁ / 2).toNat)
      (ghostDeltaIncrement p a s k₂ (newClassicalRank p a s k₂ / 2).toNat) +
    |(padicNormAddVal p ℚ_[p] (w_pt k₁ - w_pt k₂)).untop₀| + 1
  let val : ℕ → ℝ := fun k ↦
    if w_star = algebraMap ℚ_[p] K (w_pt k) then V_top
    else (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K (w_pt k))).untop₀
  have hrad_eq : ∀ k : ℕ, k = k₁ ∨ k = k₂ →
      valNearSteinbergRadius p a s val k = nearSteinbergRadius p a s w_star k := by
    intro k hk
    rw [valNearSteinbergRadius_eq, nearSteinbergRadius_eq]
    dsimp only
    congr 1; ext L
    simp only [@Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hL, hcond⟩
      refine ⟨hL, ?_⟩
      by_cases hw : w_star = algebraMap ℚ_[p] K (w_pt k)
      · exact Or.inl hw
      · refine Or.inr ?_
        dsimp [val] at hcond
        rwa [ite_eq_right hw] at hcond
    · rintro ⟨hL, hcond⟩
      refine ⟨hL, ?_⟩
      by_cases hw : w_star = algebraMap ℚ_[p] K (w_pt k)
      · dsimp [val]
        rw [ite_eq_left hw]
        have h2Lmax :
            2 * ((newClassicalRank p a s k / 2).toNat : ℤ) ≤ newClassicalRank p a s k := by
          have := newClassicalRank_eq p a s k; omega
        have hmono := ghostDeltaIncrement_mono a s k hL.1 hL.2 h2Lmax
        have hle_max : ghostDeltaIncrement p a s k (newClassicalRank p a s k / 2).toNat ≤
            max (ghostDeltaIncrement p a s k₁ (newClassicalRank p a s k₁ / 2).toNat)
              (ghostDeltaIncrement p a s k₂ (newClassicalRank p a s k₂ / 2).toNat) := by
          rcases hk with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have habs_nn : 0 ≤ |(padicNormAddVal p ℚ_[p] (w_pt k₁ - w_pt k₂)).untop₀| := abs_nonneg _
        dsimp [V_top]
        linarith
      · dsimp [val]
        rw [ite_eq_right hw]
        exact hcond.resolve_left hw
  have hint_eq : ∀ k : ℕ, k = k₁ ∨ k = k₂ →
      valNearSteinbergInterval p a s val k = nearSteinbergInterval p a s w_star k := by
    intro k hk
    rw [valNearSteinbergInterval_eq, nearSteinbergInterval_eq, hrad_eq k hk]
  have htri : k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p] (w_pt k₁ - w_pt k₂)).untop₀ := by
    intro hne
    by_cases hw1 : w_star = algebraMap ℚ_[p] K (w_pt k₁)
    · have hw2 : w_star ≠ algebraMap ℚ_[p] K (w_pt k₂) := by
        intro hw2; rw [hw1] at hw2
        exact ghostWeight_point_sub_ne_zero hp2_ne a s hne
          (sub_eq_zero.mpr (RingHom.injective (algebraMap ℚ_[p] K) hw2))
      have hval2 : val k₂ = (padicNormAddVal p ℚ_[p] (w_pt k₁ - w_pt k₂)).untop₀ := by
        dsimp [val]
        rw [ite_eq_right hw2, hw1, ← map_sub, padicNormAddVal_algebraMap_local]
      exact (min_le_right _ _).trans_eq hval2
    · by_cases hw2 : w_star = algebraMap ℚ_[p] K (w_pt k₂)
      · have hval1 : val k₁ = (padicNormAddVal p ℚ_[p] (w_pt k₁ - w_pt k₂)).untop₀ := by
          dsimp [val]
          rw [ite_eq_right hw1, hw2, ← map_sub, padicNormAddVal_algebraMap_local]
          have hneg : w_pt k₂ - w_pt k₁ = -(w_pt k₁ - w_pt k₂) := by ring
          have hd0 := ghostWeight_point_sub_ne_zero hp2_ne a s hne
          rw [hneg, padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr hd0),
            padicNormAddVal_apply_of_ne_zero hd0, norm_neg]
        exact (min_le_left _ _).trans_eq hval1
      · dsimp [val]
        rw [ite_eq_right hw1, ite_eq_right hw2]
        have hd0 := ghostWeight_point_sub_ne_zero hp2_ne a s hne
        have h1_ne : w_star - algebraMap ℚ_[p] K (w_pt k₁) ≠ 0 := sub_ne_zero.mpr hw1
        have h2_ne : w_star - algebraMap ℚ_[p] K (w_pt k₂) ≠ 0 := sub_ne_zero.mpr hw2
        have hdiff_eq : algebraMap ℚ_[p] K (w_pt k₁ - w_pt k₂) =
            (w_star - algebraMap ℚ_[p] K (w_pt k₂)) +
              (-(w_star - algebraMap ℚ_[p] K (w_pt k₁))) := by
          rw [map_sub]; ring
        have htri_add := (padicNormAddVal p K).map_add
          (w_star - algebraMap ℚ_[p] K (w_pt k₂))
          (-(w_star - algebraMap ℚ_[p] K (w_pt k₁)))
        rw [← hdiff_eq, padicNormAddVal_algebraMap_local] at htri_add
        have hneg_val : padicNormAddVal p K (-(w_star - algebraMap ℚ_[p] K (w_pt k₁))) =
            padicNormAddVal p K (w_star - algebraMap ℚ_[p] K (w_pt k₁)) := by
          rw [padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr h1_ne),
            padicNormAddVal_apply_of_ne_zero h1_ne, norm_neg]
        rw [hneg_val, padicNormAddVal_apply_of_ne_zero h2_ne,
          padicNormAddVal_apply_of_ne_zero h1_ne, padicNormAddVal_apply_of_ne_zero hd0,
          ← WithTop.coe_min, WithTop.coe_le_coe] at htri_add
        rw [padicNormAddVal_apply_of_ne_zero h1_ne, padicNormAddVal_apply_of_ne_zero h2_ne,
          padicNormAddVal_apply_of_ne_zero hd0, WithTop.untop₀_coe, WithTop.untop₀_coe,
          WithTop.untop₀_coe, min_comm]
        exact htri_add
  rw [← hint_eq k₁ (Or.inl rfl), ← hint_eq k₂ (Or.inr rfl)]
  exact valNearSteinbergInterval_nested hp ha1 ha2 hs val k₁ k₂ htri

end PaperLib.ModularForm.GhostSeries
