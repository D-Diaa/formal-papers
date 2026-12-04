/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.NearSteinbergLocal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

import PaperLib.NumberTheory.ModularForms.GhostDegreeGrowth
import PaperLib.NumberTheory.ModularForms.GhostDeltaBounds
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian

/-!
# Valuation-Profile Deformation Infrastructure and Gap Chord Inequalities

This module develops the valuation-profile deformation machinery for the converse (`←`) direction
of the near-Steinberg vertex characterization (`LTXZ24` Theorem 5.19(1)) from degree increment
monotonicity, the `Δ - Δ'` quadratic lower bounds, and `Δ / Δ'` duality reflection:

1. **Halo case and valuation decomposition**: when `(p : ℝ)⁻¹ < ‖w_⋆‖ < 1`, every `n ≥ 1` is a
   vertex of `NP(G_{a, s}(w_⋆, -))`; on `‖w_⋆‖ ≤ (p : ℝ)⁻¹`, non-near-Steinberg indices satisfy
   `g_n(w_⋆) ≠ 0` and additive valuation decomposition over `Finset.range B`.
2. **Active vertex sets and gap chord inequalities**: for any truncated valuation profile
   `val_t(k) = min t (val k)`, consecutive points of `valProfileVertexSet` are either adjacent
   integers or maximal `valNearSteinbergInterval` intervals, and `valProfileSum` satisfies the
   lower chord inequality across every maximal gap (`valProfileGapChord`).
3. **Slope induction base and chord discrepancies**: strict convexity at `t = 1` and exact
   exponent chord discrepancy classifications at classical centers `d_k^ur`, `d_k^Iw - d_k^ur`.

## Main definitions

* `PaperLib.ModularForm.GhostSeries.valProfileAt`
* `PaperLib.ModularForm.GhostSeries.valProfileVertexSet`
* `PaperLib.ModularForm.GhostSeries.valProfileSum`
* `PaperLib.ModularForm.GhostSeries.ValProfileSlopeStrict`
* `PaperLib.ModularForm.GhostSeries.ghostExpChordDiff`

## Main results

* `PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_halo`
* `PaperLib.ModularForm.GhostSeries.eval₂_ne_zero_of_not_mem_nearSteinberg`
* `PaperLib.ModularForm.GhostSeries.padicNormAddVal_eval₂_eq_sum`
* `PaperLib.ModularForm.GhostSeries.consec_eq_succ_or_interval_of_valProfile`
* `PaperLib.ModularForm.GhostSeries.valProfileGapChord`
* `PaperLib.ModularForm.GhostSeries.valProfileSlopeStrict_base`
* `PaperLib.ModularForm.GhostSeries.ghostDelta_sub_ge_mul_inc`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5, Theorem 5.19.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 1. Halo case, support bounds, and valuation profile construction -/

/-- Halo case (`(p : ℝ)⁻¹ < ‖w_star‖ < 1`): every `n ≥ 1` is a vertex of `NP(G_{a, s}(w_star, -))`.
-/
theorem isGhostPolygonVertex_halo {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K}
    (hw_gt : (p : ℝ)⁻¹ < ‖w_star‖) (hw_lt : ‖w_star‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    IsGhostPolygonVertex p a s w_star n := by
  have hdeg_strict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hp2_ne : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  have hw_pos : 0 < ‖w_star‖ := (by positivity : (0 : ℝ) < (p : ℝ)⁻¹).trans hw_gt
  set c_w : ℝ := -Real.log ‖w_star‖ / Real.log (p : ℝ)
  have hcw_pos : 0 < c_w :=
    div_pos (neg_pos.mpr (Real.log_neg hw_pos hw_lt)) hlogp
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hval_seq : ∀ m : ℕ, padicNormAddVal p K
      ((evalGhostSeries p a s ι_K w_star).coeff m) =
      ((((ghostCoeffPoly p a s m).natDegree : ℝ) * c_w : ℝ) : WithTop ℝ) := by
    intro m
    rw [coeff_evalGhostSeries]
    have hnorm := norm_eval₂_ghostCoeffPoly_halo hp2_ne a s m hw_gt
    have hne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      linarith [pow_pos hw_pos (ghostCoeffPoly p a s m).natDegree]
    rw [padicNormAddVal_apply_of_ne_zero hne, hnorm, Real.log_pow, WithTop.coe_eq_coe]
    dsimp [c_w]; ring
  let seq : ℕ → WithTop ℝ :=
    fun m ↦ ((((ghostCoeffPoly p a s m).natDegree : ℝ) * c_w : ℝ) : WithTop ℝ)
  have hconv_seq : TauCeti.IsConvexSeq seq := by
    refine TauCeti.isConvexSeq_ite (s := Set.univ) Set.ordConnected_univ ?_
    intro i _ j _ hij
    have hinc_le := hdeg_strict.monotone hij
    have hinc_r : ((ghostCoeffPoly p a s (i + 1)).natDegree : ℝ) -
        ((ghostCoeffPoly p a s i).natDegree : ℝ) ≤
        ((ghostCoeffPoly p a s (j + 1)).natDegree : ℝ) -
        ((ghostCoeffPoly p a s j).natDegree : ℝ) := by exact_mod_cast hinc_le
    nlinarith
  have hnp_eq : ghostNewtonPolygon p a s w_star = seq := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    have hfun : (fun m ↦ padicNormAddVal p K ((evalGhostSeries p a s ι_K w_star).coeff m)) =
        seq := funext hval_seq
    rw [hfun]
    exact hconv_seq.lowerConvexEnvelope_eq
  have hfin : ∀ m : ℕ, ghostNewtonPolygon p a s w_star m ≠ ⊤ := by
    intro m; rw [hnp_eq]; exact WithTop.coe_ne_top
  rw [isGhostPolygonVertex_iff]
  refine ⟨hn, hfin (n - 1), hfin (n + 1), ?_⟩
  rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hnp_eq]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  dsimp only [seq]
  rw [hn1, WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe]
  have hlt_deg := hdeg_strict (show n - 1 < n by omega)
  dsimp only at hlt_deg
  rw [hn1] at hlt_deg
  have hlt_r : ((ghostCoeffPoly p a s n).natDegree : ℝ) -
      ((ghostCoeffPoly p a s (n - 1)).natDegree : ℝ) <
      ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) -
      ((ghostCoeffPoly p a s n).natDegree : ℝ) := by exact_mod_cast hlt_deg
  nlinarith

/-- Decomposition of `v_p(g_m(w_star))` as a sum over `k < B` when `ghostSupportBound p m ≤ B` and
`g_m(w_star) ≠ 0`. -/
theorem padicNormAddVal_eval₂_eq_sum {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] (w_star : K) {m B : ℕ} (hB : ghostSupportBound p m ≤ B)
    (hne : Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostCoeffPoly p a s m) ≠ 0) :
    (∀ k : ℕ, 0 < ghostExp p a s m k →
      w_star ≠ algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p])) ∧
    (padicNormAddVal p K
      (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
        (ghostCoeffPoly p a s m))).untop₀ =
      ∑ k ∈ Finset.range B, (ghostExp p a s m k : ℝ) *
    (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hroot_ne : ∀ k : ℕ, 0 < ghostExp p a s m k →
      w_star ≠ algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) := by
    intro k hexp hw_eq
    apply hne
    have hfac := ghostCoeffPoly_eq_ghostHatFactor_mul hp ha hs m {k}
    rw [Finset.prod_singleton] at hfac
    rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hw_eq]
    have hsub0 : algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ι_K (weightPoint p (ghostWeight p a s k : ℤ)) = 0 := sub_self _
    rw [hsub0, zero_pow hexp.ne', mul_zero]
  refine ⟨hroot_ne, ?_⟩
  have hpoly : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m) =
      ∏ k ∈ Finset.range B,
        (w_star - ι_K (weightPoint p (ghostWeight p a s k : ℤ))) ^ ghostExp p a s m k := by
    rw [ghostCoeffPoly_eq]
    let φ := Polynomial.eval₂RingHom ι_K w_star
    change φ _ = _
    rw [map_prod]
    have hprod_split := Finset.prod_subset (Finset.range_mono hB) (fun k _ hk_not ↦ by
      have hk_ge : ghostSupportBound p m ≤ k := by simpa [Finset.mem_range] using hk_not
      change Polynomial.eval₂ ι_K w_star
        ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
          ghostExp p a s m k) = 1
      rw [ghostExp_eq_zero_of_ge_bound hp ha hs hk_ge, pow_zero, Polynomial.eval₂_one])
    change ∏ x ∈ Finset.range (ghostSupportBound p m), Polynomial.eval₂ ι_K w_star
      ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s x : ℤ))) ^
        ghostExp p a s m x) = _
    rw [hprod_split]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [hpoly]
  have hterm : ∀ S : Finset ℕ, (∀ k ∈ S, 0 < ghostExp p a s m k →
      w_star ≠ ι_K (weightPoint p (ghostWeight p a s k : ℤ))) →
      (padicNormAddVal p K (∏ k ∈ S,
        (w_star - ι_K (weightPoint p (ghostWeight p a s k : ℤ))) ^
          ghostExp p a s m k)).untop₀ =
      ∑ k ∈ S, (ghostExp p a s m k : ℝ) *
        (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
          ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hkS ihS =>
      have hk_ne_prod : (w_star - ι_K (weightPoint p (ghostWeight p a s k : ℤ))) ^
          ghostExp p a s m k ≠ 0 := by
        rcases Nat.eq_zero_or_pos (ghostExp p a s m k) with h0 | hpos
        · simp [h0]
        · exact pow_ne_zero _ (sub_ne_zero.mpr (hS k (Finset.mem_insert_self _ _) hpos))
      have hS_ne_prod : (∏ j ∈ S,
          (w_star - ι_K (weightPoint p (ghostWeight p a s j : ℤ))) ^
            ghostExp p a s m j) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rcases Nat.eq_zero_or_pos (ghostExp p a s m j) with h0 | hpos
        · simp [h0]
        · exact pow_ne_zero _ (sub_ne_zero.mpr (hS j (Finset.mem_insert_of_mem hj) hpos))
      rw [Finset.prod_insert hkS, Finset.sum_insert hkS]
      have hmul_val : (padicNormAddVal p K
          (((w_star - ι_K (weightPoint p (ghostWeight p a s k : ℤ))) ^ ghostExp p a s m k) *
            ∏ j ∈ S, (w_star - ι_K (weightPoint p (ghostWeight p a s j : ℤ))) ^
              ghostExp p a s m j)).untop₀ =
          (padicNormAddVal p K
            ((w_star - ι_K (weightPoint p (ghostWeight p a s k : ℤ))) ^
              ghostExp p a s m k)).untop₀ +
          (padicNormAddVal p K
            (∏ j ∈ S, (w_star - ι_K (weightPoint p (ghostWeight p a s j : ℤ))) ^
              ghostExp p a s m j)).untop₀ := by
        rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero hk_ne_prod,
          padicNormAddVal_apply_of_ne_zero hS_ne_prod, ← WithTop.coe_add, WithTop.untop₀_coe,
          WithTop.untop₀_coe, WithTop.untop₀_coe]
      rw [hmul_val, ihS (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))]
      congr 1
      rcases Nat.eq_zero_or_pos (ghostExp p a s m k) with h0 | hpos
      · simp [h0]
      · exact padicNormAddVal_pow_untop₀ (sub_ne_zero.mpr (hS k (Finset.mem_insert_self _ _) hpos))
          (ghostExp p a s m k)
  exact hterm _ (fun k _ hk ↦ hroot_ne k hk)

/-- Nonvanishing of `g_n(w_star)` whenever `(n : ℝ)` lies outside every near-Steinberg open
interval `nearSteinbergInterval p a s w_star k_bullet`. -/
theorem eval₂_ne_zero_of_not_mem_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} {n : ℕ}
    (hnot : ∀ k_bullet : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet) :
    Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostCoeffPoly p a s n) ≠ 0 := by
  classical
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  intro h0
  rw [ghostCoeffPoly_eq] at h0
  let φ := Polynomial.eval₂RingHom ι_K w_star
  change φ _ = 0 at h0
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨k, _, hk0⟩ := h0
  change Polynomial.eval₂ ι_K w_star
    ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
      ghostExp p a s n k) = 0 at hk0
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hk0
  rcases eq_or_ne (ghostExp p a s n k) 0 with hexp0 | hexp_ne
  · rw [hexp0, pow_zero] at hk0; exact one_ne_zero hk0
  · have hw_eq : w_star = ι_K (weightPoint p (ghostWeight p a s k : ℤ)) :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero hk0)
    obtain ⟨_, _, h2abs⟩ := ghostExp_eq_half_new_sub_abs hexp_ne
    have hpos_abs := abs_nonneg ((n : ℤ) - ((k : ℤ) + 1 - deltaShift p a s))
    have hnew_nn : 2 ≤ newClassicalRank p a s k := by omega
    set L_max := (newClassicalRank p a s k / 2).toNat
    have hnew_even : newClassicalRank p a s k = 2 * (L_max : ℤ) := by
      have := newClassicalRank_eq p a s k; dsimp [L_max]; omega
    have hL_max_pos : 1 ≤ L_max := by rw [hnew_even] at h2abs; omega
    have hrad_eq : nearSteinbergRadius p a s w_star k = L_max := by
      rw [nearSteinbergRadius_eq]
      dsimp only
      apply le_antisymm
      · exact Finset.sup_le fun L hL ↦ by
          simp only [@Finset.mem_filter, Finset.mem_Icc] at hL; exact hL.1.2
      · refine Finset.le_sup (f := id) ?_
        simp only [@Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hL_max_pos, le_rfl⟩, Or.inl hw_eq⟩
    apply hnot k
    rw [nearSteinbergInterval_eq, hrad_eq]
    simp only [show L_max ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
    rw [hnew_even] at h2abs
    have habs_lt : |(n : ℤ) - ((k : ℤ) + 1 - deltaShift p a s)| < (L_max : ℤ) := by omega
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs_lt
    exact ⟨by exact_mod_cast (by omega : ((k : ℤ) + 1 - deltaShift p a s - (L_max : ℤ)) < (n : ℤ)),
      by exact_mod_cast (by omega : (n : ℤ) < ((k : ℤ) + 1 - deltaShift p a s + (L_max : ℤ)))⟩

/-! ### 2. Valuation profile, active vertex sets, and gap chord inequality -/

/-- When `‖w_star‖ ≤ (p : ℝ)⁻¹` and `w_star ≠ ι_K (weightPoint p k_z)`,
`1 ≤ v_p(w_star - ι_K (weightPoint p k_z))`. -/
theorem padicNormAddVal_sub_weightPoint_ge_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} (hw_le : ‖w_star‖ ≤ (p : ℝ)⁻¹) (k_z : ℤ)
    (hne : w_star ≠ algebraMap ℚ_[p] K ((weightPoint p k_z : ℤ_[p]) : ℚ_[p])) :
    1 ≤ (padicNormAddVal p K
      (w_star - algebraMap ℚ_[p] K ((weightPoint p k_z : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  have hsub_ne : w_star - algebraMap ℚ_[p] K ((weightPoint p k_z : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr hne
  have hnorm_le : ‖w_star - algebraMap ℚ_[p] K ((weightPoint p k_z : ℤ_[p]) : ℚ_[p])‖ ≤
      (p : ℝ)⁻¹ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw_le ?_)
    rw [norm_neg, norm_algebraMap']
    exact norm_weightPoint_le hp2 k_z
  rw [padicNormAddVal_apply_of_ne_zero hsub_ne, WithTop.untop₀_coe, le_div_iff₀ hlogp]
  have hlog_le := Real.log_le_log (norm_pos_iff.mpr hsub_ne) hnorm_le
  rw [Real.log_inv] at hlog_le
  linarith

/-- Monotonicity comparing `valNearSteinbergRadius p a s val k` with `nearSteinbergRadius p a s
w_star k`. -/
theorem valNearSteinbergRadius_le_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} {val : ℕ → ℝ} {k : ℕ}
    (hle : w_star ≠ algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) →
      val k ≤ (padicNormAddVal p K
        (w_star - algebraMap ℚ_[p] K
          ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    valNearSteinbergRadius p a s val k ≤ nearSteinbergRadius p a s w_star k := by
  classical
  rw [valNearSteinbergRadius_eq, nearSteinbergRadius_eq]
  dsimp only
  refine Finset.sup_mono ?_
  intro L hL
  simp only [@Finset.mem_filter, Finset.mem_Icc] at hL ⊢
  refine ⟨hL.1, ?_⟩
  by_cases hw : w_star =
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p])
  · exact Or.inl hw
  · exact Or.inr (hL.2.trans (hle hw))

/-- Inclusion `valNearSteinbergInterval p a s val k ⊆ nearSteinbergInterval p a s w_star k`. -/
theorem valNearSteinbergInterval_subset_nearSteinberg {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} {val : ℕ → ℝ} {k : ℕ}
    (hle : w_star ≠ algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) →
      val k ≤ (padicNormAddVal p K
        (w_star - algebraMap ℚ_[p] K
          ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    valNearSteinbergInterval p a s val k ⊆ nearSteinbergInterval p a s w_star k := by
  intro x hx
  rw [valNearSteinbergInterval_eq] at hx
  rw [nearSteinbergInterval_eq]
  have hrad := valNearSteinbergRadius_le_nearSteinberg hle
  by_cases h0 : valNearSteinbergRadius p a s val k = 0
  · simp [h0] at hx
  · simp only [h0, ↓reduceIte, Set.mem_Ioo] at hx
    simp only [show nearSteinbergRadius p a s w_star k ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
    have hr : (valNearSteinbergRadius p a s val k : ℝ) ≤
        (nearSteinbergRadius p a s w_star k : ℝ) := by exact_mod_cast hrad
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Truncated valuation profile `k ↦ min t (val k)` along the deformation parameter `t`. -/
@[expose] noncomputable def valProfileAt (val : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ := min t (val k)

@[simp]
theorem valProfileAt_eq_left {val : ℕ → ℝ} {t : ℝ} {k : ℕ} (h : t ≤ val k) :
    valProfileAt val t k = t :=
  min_eq_left h

@[simp]
theorem valProfileAt_eq_right {val : ℕ → ℝ} {t : ℝ} {k : ℕ} (h : val k ≤ t) :
    valProfileAt val t k = val k :=
  min_eq_right h

@[gcongr]
theorem valProfileAt_mono_left {val : ℕ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (k : ℕ) :
    valProfileAt val t₁ k ≤ valProfileAt val t₂ k :=
  min_le_min_right _ ht

/-- Finite set of non-near-Steinberg vertices in `[0, N_cut]` under the truncated profile
`valProfileAt val t`. -/
noncomputable def valProfileVertexSet (p a s B_cut N_cut : ℕ) [Fact p.Prime] (val : ℕ → ℝ)
    (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (N_cut + 1)).filter
    fun m ↦ ∀ k ∈ Finset.range B_cut,
      (m : ℝ) ∉ valNearSteinbergInterval p a s (valProfileAt val t) k

/-- Membership characterization for `valProfileVertexSet`. -/
theorem mem_valProfileVertexSet_iff {p a s B_cut N_cut : ℕ} [Fact p.Prime] {val : ℕ → ℝ}
    {t : ℝ} {m : ℕ} :
    m ∈ valProfileVertexSet p a s B_cut N_cut val t ↔
      m ≤ N_cut ∧ ∀ k ∈ Finset.range B_cut,
        (m : ℝ) ∉ valNearSteinbergInterval p a s (valProfileAt val t) k := by
  classical
  rw [valProfileVertexSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hm, h⟩; exact ⟨Nat.lt_succ_iff.mp hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨Nat.lt_succ_iff.mpr hm, h⟩

/-- Model valuation sum `∑_{k < B_cut} m_m(k) * min t (val k)` at index `m`. -/
@[expose] noncomputable def valProfileSum (p a s B_cut : ℕ) (val : ℕ → ℝ) (t : ℝ)
    (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ) * valProfileAt val t k

/-- Zero always belongs to `valProfileVertexSet`. -/
theorem zero_mem_valProfileVertexSet {p a s B_cut N_cut : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hs : s < p - 1) (val : ℕ → ℝ) (t : ℝ) :
    0 ∈ valProfileVertexSet p a s B_cut N_cut val t := by
  rw [mem_valProfileVertexSet_iff]
  refine ⟨Nat.zero_le N_cut, fun k _ hmem ↦ ?_⟩
  rw [valNearSteinbergInterval_eq] at hmem
  set L := valNearSteinbergRadius p a s (valProfileAt val t) k
  by_cases hL0 : L = 0
  · simp [hL0] at hmem
  · simp only [hL0, ↓reduceIte, Set.mem_Ioo] at hmem
    obtain ⟨_, h2L, _, _⟩ := valNearSteinbergRadius_spec (show 1 ≤ L by omega)
    have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp hs k
    have hnew := newClassicalRank_eq p a s k
    have hlt_0 : (((k : ℤ) + 1 - deltaShift p a s - (L : ℤ) : ℤ) : ℝ) < ((0 : ℕ) : ℝ) := by
      simpa using hmem.1
    have hlt_z : (k : ℤ) + 1 - deltaShift p a s - (L : ℤ) < 0 := by exact_mod_cast hlt_0
    omega

/-- Open-interval membership equivalence for `valNearSteinbergInterval p a s val k` when `1 ≤ L`.
-/
theorem mem_valNearSteinbergInterval_iff {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {val : ℕ → ℝ} {k : ℕ} (hL : 1 ≤ valNearSteinbergRadius p a s val k) (x : ℝ) :
    x ∈ valNearSteinbergInterval p a s val k ↔
      (((k : ℤ) + 1 - deltaShift p a s : ℤ) : ℝ) -
          (valNearSteinbergRadius p a s val k : ℝ) < x ∧
        x < (((k : ℤ) + 1 - deltaShift p a s : ℤ) : ℝ) +
          (valNearSteinbergRadius p a s val k : ℝ) := by
  rw [valNearSteinbergInterval_eq]
  simp only [show valNearSteinbergRadius p a s val k ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]

/-- Any pair of consecutive vertices `m_lo < m_hi` in `valProfileVertexSet` is either adjacent
(`m_hi = m_lo + 1`) or the exact endpoints of a maximal `valNearSteinbergInterval`. -/
theorem consec_eq_succ_or_interval_of_valProfile {p a s B_cut N_cut : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {val : ℕ → ℝ} (t : ℝ)
    (htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {m_lo m_hi : ℕ} (hlo : m_lo ∈ valProfileVertexSet p a s B_cut N_cut val t)
    (hhi : m_hi ∈ valProfileVertexSet p a s B_cut N_cut val t) (hlt : m_lo < m_hi)
    (hconsec : ∀ x : ℕ, m_lo < x → x < m_hi → x ∉ valProfileVertexSet p a s B_cut N_cut val t) :
    m_hi = m_lo + 1 ∨
      ∃ k ∈ Finset.range B_cut,
        1 ≤ valNearSteinbergRadius p a s (valProfileAt val t) k ∧
        ((m_lo : ℤ) = (k : ℤ) + 1 - deltaShift p a s -
          (valNearSteinbergRadius p a s (valProfileAt val t) k : ℤ)) ∧
        ((m_hi : ℤ) = (k : ℤ) + 1 - deltaShift p a s +
          (valNearSteinbergRadius p a s (valProfileAt val t) k : ℤ)) := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hsucc_lt
  · exact Or.inl heq.symm
  · right
    rw [mem_valProfileVertexSet_iff] at hlo hhi
    have hm1_not : m_lo + 1 ∉ valProfileVertexSet p a s B_cut N_cut val t :=
      hconsec (m_lo + 1) (Nat.lt_succ_self m_lo) hsucc_lt
    rw [mem_valProfileVertexSet_iff] at hm1_not
    push Not at hm1_not
    obtain ⟨k₁, hk₁_mem, hk₁_in⟩ := hm1_not (by omega)
    let S_cand : Finset ℕ := (Finset.range B_cut).filter
      fun k ↦ ((m_lo + 1 : ℕ) : ℝ) ∈ valNearSteinbergInterval p a s (valProfileAt val t) k
    have hk₁_S : k₁ ∈ S_cand := Finset.mem_filter.mpr ⟨hk₁_mem, hk₁_in⟩
    obtain ⟨k, hk_S, hk_max⟩ := S_cand.exists_max_image
      (fun j ↦ valNearSteinbergRadius p a s (valProfileAt val t) j) ⟨k₁, hk₁_S⟩
    rw [Finset.mem_filter] at hk_S
    obtain ⟨hk_mem, hk_in⟩ := hk_S
    set L := valNearSteinbergRadius p a s (valProfileAt val t) k
    have hL1 : 1 ≤ L := by
      by_contra h0
      rw [valNearSteinbergInterval_eq] at hk_in
      simp [show valNearSteinbergRadius p a s (valProfileAt val t) k = 0 by omega] at hk_in
    set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
    have hk_in_bounds := (mem_valNearSteinbergInterval_iff hL1 ((m_lo + 1 : ℕ) : ℝ)).mp hk_in
    have hc_lo_lt : c - (L : ℤ) < (m_lo : ℤ) + 1 := by exact_mod_cast hk_in_bounds.1
    have hm1_lt_hi : (m_lo : ℤ) + 1 < c + (L : ℤ) := by exact_mod_cast hk_in_bounds.2
    have hlo_not_in : ¬ (c - (L : ℤ) < (m_lo : ℤ) ∧ (m_lo : ℤ) < c + (L : ℤ)) := by
      intro hboth
      apply hlo.2 k hk_mem
      rw [mem_valNearSteinbergInterval_iff hL1]
      exact ⟨by exact_mod_cast hboth.1, by exact_mod_cast hboth.2⟩
    have hm_lo_eq : (m_lo : ℤ) = c - (L : ℤ) := by omega
    have hhi_not_in : ¬ (c - (L : ℤ) < (m_hi : ℤ) ∧ (m_hi : ℤ) < c + (L : ℤ)) := by
      intro hboth
      apply hhi.2 k hk_mem
      rw [mem_valNearSteinbergInterval_iff hL1]
      exact ⟨by exact_mod_cast hboth.1, by exact_mod_cast hboth.2⟩
    have h_le_hi : c + (L : ℤ) ≤ (m_hi : ℤ) := by omega
    have hm_hi_eq : (m_hi : ℤ) = c + (L : ℤ) := by
      by_contra hne
      have h_lt_hi : c + (L : ℤ) < (m_hi : ℤ) := by omega
      set m_mid : ℕ := (c + (L : ℤ)).toNat
      have hm_mid_z : (m_mid : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
      have hm_mid_not : m_mid ∉ valProfileVertexSet p a s B_cut N_cut val t :=
        hconsec m_mid (by omega) (by omega)
      rw [mem_valProfileVertexSet_iff] at hm_mid_not
      push Not at hm_mid_not
      obtain ⟨k', hk'_mem, hk'_in⟩ := hm_mid_not (by omega)
      set L' := valNearSteinbergRadius p a s (valProfileAt val t) k'
      have hL'1 : 1 ≤ L' := by
        by_contra h0
        rw [valNearSteinbergInterval_eq] at hk'_in
        simp [show valNearSteinbergRadius p a s (valProfileAt val t) k' = 0 by omega] at hk'_in
      set c' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
      have hk'_bounds := (mem_valNearSteinbergInterval_iff hL'1 (m_mid : ℝ)).mp hk'_in
      have hmid_lo' : c' - (L' : ℤ) < (m_mid : ℤ) := by exact_mod_cast hk'_bounds.1
      have hmid_hi' : (m_mid : ℤ) < c' + (L' : ℤ) := by exact_mod_cast hk'_bounds.2
      have htri_t : k ≠ k' → min (valProfileAt val t k) (valProfileAt val t k') ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        intro hne_kk
        have hmin_le : min (valProfileAt val t k) (valProfileAt val t k') ≤ min (val k) (val k') :=
          min_le_min (min_le_right _ _) (min_le_right _ _)
        exact hmin_le.trans (htri k k' hne_kk)
      have hnest := valNearSteinbergInterval_nested hp ha1 ha2 hs (valProfileAt val t) k k' htri_t
      have hpt_inter : (((m_mid : ℝ) - 1 / 2) ∈
            valNearSteinbergInterval p a s (valProfileAt val t) k) ∧
          (((m_mid : ℝ) - 1 / 2) ∈ valNearSteinbergInterval p a s (valProfileAt val t) k') := by
        rw [mem_valNearSteinbergInterval_iff hL1, mem_valNearSteinbergInterval_iff hL'1]
        change ((c : ℝ) - (L : ℝ) < (m_mid : ℝ) - 1 / 2 ∧
            (m_mid : ℝ) - 1 / 2 < (c : ℝ) + (L : ℝ)) ∧
          ((c' : ℝ) - (L' : ℝ) < (m_mid : ℝ) - 1 / 2 ∧
            (m_mid : ℝ) - 1 / 2 < (c' : ℝ) + (L' : ℝ))
        have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have hc_mid : (m_mid : ℝ) = (c : ℝ) + (L : ℝ) := by exact_mod_cast hm_mid_z
        have hlo_r : ((c' : ℝ) - (L' : ℝ)) ≤ (m_mid : ℝ) - 1 := by
          exact_mod_cast (by omega : c' - (L' : ℤ) ≤ (m_mid : ℤ) - 1)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hnot_disj : ¬ Disjoint (valNearSteinbergInterval p a s (valProfileAt val t) k)
          (valNearSteinbergInterval p a s (valProfileAt val t) k') :=
        Set.not_disjoint_iff.mpr ⟨(m_mid : ℝ) - 1 / 2, hpt_inter.1, hpt_inter.2⟩
      have hnot_sub21 : ¬ valNearSteinbergInterval p a s (valProfileAt val t) k' ⊆
          valNearSteinbergInterval p a s (valProfileAt val t) k := by
        intro hsub
        have hmem_k := (mem_valNearSteinbergInterval_iff hL1 (m_mid : ℝ)).mp (hsub hk'_in)
        have h_absurd : (m_mid : ℤ) < c + (L : ℤ) := by exact_mod_cast hmem_k.2
        omega
      have hsub12 : valNearSteinbergInterval p a s (valProfileAt val t) k ⊆
          valNearSteinbergInterval p a s (valProfileAt val t) k' :=
        (hnest.resolve_left hnot_disj).resolve_right hnot_sub21
      have hk'_S : k' ∈ S_cand := Finset.mem_filter.mpr ⟨hk'_mem, hsub12 hk_in⟩
      have hL'_le_L : L' ≤ L := hk_max k' hk'_S
      have hlo_in' := (mem_valNearSteinbergInterval_iff hL'1 ((m_lo + 1 : ℕ) : ℝ)).mp
        (hsub12 hk_in)
      have h1 : c' - (L' : ℤ) < (m_lo : ℤ) + 1 := by exact_mod_cast hlo_in'.1
      omega
    exact ⟨k, hk_mem, hL1, hm_lo_eq, hm_hi_eq⟩

/-- Universal gap chord inequality: on any `valNearSteinbergInterval p a s (valProfileAt val t) k`
with endpoints `m_lo, m_hi` (`L ≥ 1`), every interior point `x` lies on or above the chord of
`valProfileSum` from `m_lo` to `m_hi`. -/
theorem valProfileGapChord {p a s B_cut : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (val : ℕ → ℝ)
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    (htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {t : ℝ} {k m_lo m_hi x : ℕ} (hB_ge : ghostSupportBound p m_hi ≤ B_cut)
    (hk_mem : k ∈ Finset.range B_cut)
    (hL1 : 1 ≤ valNearSteinbergRadius p a s (valProfileAt val t) k)
    (hm_lo : (m_lo : ℤ) = (k : ℤ) + 1 - deltaShift p a s -
      (valNearSteinbergRadius p a s (valProfileAt val t) k : ℤ))
    (hm_hi : (m_hi : ℤ) = (k : ℤ) + 1 - deltaShift p a s +
      (valNearSteinbergRadius p a s (valProfileAt val t) k : ℤ))
    (hx_lo : m_lo ≤ x) (hx_hi : x ≤ m_hi) :
    ((m_hi - x : ℕ) : ℝ) * valProfileSum p a s B_cut val t m_lo +
        ((x - m_lo : ℕ) : ℝ) * valProfileSum p a s B_cut val t m_hi ≤
      ((m_hi - m_lo : ℕ) : ℝ) * valProfileSum p a s B_cut val t x := by
  classical
  have hp2 : 2 < p := by omega
  set L := valNearSteinbergRadius p a s (valProfileAt val t) k
  set L_max := (newClassicalRank p a s k / 2).toNat
  set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
  obtain ⟨hL_le, h2L, hinc_le, hstrict⟩ := valNearSteinbergRadius_spec hL1
  have hnew_even : newClassicalRank p a s k = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k; dsimp [L_max]; omega
  have hm_x : ∀ n' : ℕ, m_lo ≤ n' → n' ≤ m_hi →
      (ghostExp p a s n' k : ℤ) = (L_max : ℤ) - |(n' : ℤ) - c| := by
    intro n' hn1 hn2
    have hn_in : |(n' : ℤ) - c| ≤ (L : ℤ) := by rw [abs_le]; omega
    have hL_le_z : (L : ℤ) ≤ (L_max : ℤ) := by exact_mod_cast (hL_le : L ≤ L_max)
    rcases eq_or_lt_of_le (hn_in.trans hL_le_z) with heq | hlt
    · rw [heq, sub_self, ghostExp_eq]
      by_cases h0 : n' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hnot : ¬ (unramifiedClassicalRank p a s k < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k) := by
          have := newClassicalRank_eq p a s k
          have := abs_eq (Nat.cast_nonneg L_max) |>.mp heq
          dsimp [c] at this; omega
        rw [ite_eq_right hnot, Nat.cast_zero]
    · have hexp_ne : ghostExp p a s n' k ≠ 0 := by
        have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k
        have := newClassicalRank_eq p a s k
        have hn'_pos : n' ≠ 0 := by
          have := abs_lt.mp hlt; dsimp [c] at this; omega
        rw [ghostExp_eq]
        simp only [hn'_pos, ↓reduceIte]
        have hcond : unramifiedClassicalRank p a s k < (n' : ℤ) ∧
            (n' : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k := by
          have := abs_lt.mp hlt; dsimp [c] at this; omega
        rw [ite_eq_left hcond]
        omega
      rw [(ghostExp_eq_half_new_sub_abs hexp_ne).2.1, hnew_even, mul_comm,
        Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  let μ : ℝ := valProfileAt val t k
  have hp2_ne : p ≠ 2 := by omega
  have hterm_aff : ∀ k' ∈ (Finset.range B_cut).erase k,
      ∃ u v : ℝ, ∀ n' : ℕ, m_lo ≤ n' → n' ≤ m_hi →
        (ghostExp p a s n' k' : ℝ) * valProfileAt val t k' -
          (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
          u * (n' : ℝ) + v := by
    intro k' hk'
    have hne_kk' : k' ≠ k := (Finset.mem_erase.mp hk').1
    by_cases hlt_val : valProfileAt val t k' < valProfileAt val t k
    · have hval_lt : val k' < val k := by
        dsimp [valProfileAt] at hlt_val
        rcases le_total t (val k') with h1 | h1 <;> rcases le_total t (val k) with h2 | h2
        · exfalso; rw [min_eq_left h1, min_eq_left h2] at hlt_val; exact lt_irrefl _ hlt_val
        · exfalso; rw [min_eq_left h1, min_eq_right h2] at hlt_val; linarith
        · rw [min_eq_right h1, min_eq_left h2] at hlt_val; exact hlt_val.trans_le h2
        · rw [min_eq_right h1, min_eq_right h2] at hlt_val; exact hlt_val
      have hval_k'_le_t : val k' ≤ t := by
        dsimp [valProfileAt] at hlt_val
        by_contra ht
        push Not at ht
        simp [min_eq_left ht.le] at hlt_val
      have heq_wt : valProfileAt val t k' =
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        have h1 : valProfileAt val t k' = val k' := min_eq_right hval_k'_le_t
        have h2 := hval_lt_eq k' k hne_kk' hval_lt
        have hsym : (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
          rw [padicNormAddVal_weight_sub_eq_factorization hp2_ne hne_kk',
            padicNormAddVal_weight_sub_eq_factorization hp2_ne hne_kk'.symm]
          congr 3; rw [← Int.natAbs_neg ((k' : ℤ) - (k : ℤ)), neg_sub]
        linarith
      refine ⟨0, 0, fun n' _ _ ↦ by rw [heq_wt, sub_self]; ring⟩
    · push Not at hlt_val
      have hdist_ge : ghostDeltaIncrement p a s k L ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        have hsym : (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
          rw [padicNormAddVal_weight_sub_eq_factorization hp2_ne hne_kk',
            padicNormAddVal_weight_sub_eq_factorization hp2_ne hne_kk'.symm]
          congr 3; rw [← Int.natAbs_neg ((k' : ℤ) - (k : ℤ)), neg_sub]
        rw [hsym]
        have h1 : ghostDeltaIncrement p a s k L ≤ min (val k) (val k') :=
          hinc_le.trans ((le_min le_rfl hlt_val).trans
            (min_le_min (min_le_right _ _) (min_le_right _ _)))
        exact h1.trans (htri k k' hne_kk'.symm)
      obtain ⟨u_z, v_z, huv⟩ := ghostExp_affine_of_le_val hp ha1 ha2 hs hne_kk' hL1 h2L
        hdist_ge
      set diff_c := valProfileAt val t k' -
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
      refine ⟨(u_z : ℝ) * diff_c, (v_z : ℝ) * diff_c, fun n' hn1 hn2 ↦ ?_⟩
      have h_abs : |(n' : ℤ) - c| ≤ (L : ℤ) := by rw [abs_le]; omega
      have hexp_r : (ghostExp p a s n' k' : ℝ) = (u_z : ℝ) * (n' : ℝ) + (v_z : ℝ) := by
        exact_mod_cast huv n' h_abs
      have hsub_fac :
          (ghostExp p a s n' k' : ℝ) * valProfileAt val t k' -
            (ghostExp p a s n' k' : ℝ) *
              (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
            (ghostExp p a s n' k' : ℝ) * diff_c := by
        dsimp [diff_c]; ring
      rw [hsub_fac, hexp_r]; ring
  choose u_fn v_fn huv_fn using hterm_aff
  let α_sum : ℝ := ∑ k' ∈ (Finset.range B_cut).erase k,
    if hk' : k' ∈ (Finset.range B_cut).erase k then u_fn k' hk' else 0
  let β_sum : ℝ := ∑ k' ∈ (Finset.range B_cut).erase k,
    if hk' : k' ∈ (Finset.range B_cut).erase k then v_fn k' hk' else 0
  let α_tot : ℝ := α_sum + ((ghostWeight p a s k : ℝ) - 2) / 2
  let β_tot : ℝ := β_sum - (((ghostWeight p a s k : ℝ) - 2) / 2) * (c : ℝ)
  have hf_eq : ∀ n' : ℕ, m_lo ≤ n' → n' ≤ m_hi →
      valProfileSum p a s B_cut val t n' =
        ((ghostExp p a s n' k : ℤ) : ℝ) * μ +
          ghostDeltaPrime p a s k ((n' : ℤ) - c) + α_tot * (n' : ℝ) + β_tot := by
    intro n' hn1 hn2
    have hB_n' : ghostSupportBound p n' ≤ B_cut := by
      have hsb_le : ghostSupportBound p n' ≤ ghostSupportBound p m_hi := by
        rw [ghostSupportBound_eq, ghostSupportBound_eq]; exact Nat.mul_le_mul_left _ (by omega)
      exact hsb_le.trans hB_ge
    have hdp_eq : ghostDeltaPrime p a s k ((n' : ℤ) - c) =
        (∑ k' ∈ (Finset.range B_cut).erase k, (ghostExp p a s n' k' : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) -
          ((ghostWeight p a s k : ℝ) - 2) / 2 * ((n' : ℝ) - (c : ℝ)) := by
      rw [ghostDeltaPrime_eq]
      have hidx : ((k : ℤ) + 1 - deltaShift p a s + ((n' : ℤ) - c)).toNat = n' := by
        dsimp [c]; omega
      rw [hidx]
      set S_n' := (Finset.range (ghostSupportBound p n')).erase k
      have hsub_S : S_n' ⊆ (Finset.range B_cut).erase k :=
        Finset.erase_subset_erase k (Finset.range_mono hB_n')
      have hval_prod : (padicNormAddVal p ℚ_[p]
          (((∏ k' ∈ S_n', (Polynomial.X -
              Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s n' k').eval
            (weightPoint p (ghostWeight p a s k : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
          ∑ k' ∈ S_n', (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        have hev_eq :
            (((∏ k' ∈ S_n', (Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
                ghostExp p a s n' k').eval
              (weightPoint p (ghostWeight p a s k : ℤ)) : ℤ_[p]) : ℚ_[p]) =
            ∏ k' ∈ S_n',
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
                ghostExp p a s n' k' := by
          change (algebraMap ℤ_[p] ℚ_[p])
            ((∏ k' ∈ S_n', (Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
                ghostExp p a s n' k').eval
              (weightPoint p (ghostWeight p a s k : ℤ))) = _
          simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, map_prod, map_pow, map_sub]
          rfl
        rw [hev_eq]
        have hS_ne : ∀ S : Finset ℕ, (∀ k' ∈ S, k' ≠ k) →
            (padicNormAddVal p ℚ_[p] (∏ k' ∈ S,
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
                ghostExp p a s n' k')).untop₀ =
            ∑ k' ∈ S, (ghostExp p a s n' k' : ℝ) *
              (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | @insert k' S hk' ihS =>
            have hk'ne : k' ≠ k := hS k' (Finset.mem_insert_self _ _)
            have h1_ne : (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]))) ^
                ghostExp p a s n' k' ≠ 0 :=
              pow_ne_zero _ (ghostWeight_point_sub_ne_zero hp2_ne a s hk'ne.symm)
            have h2_ne : (∏ j ∈ S, (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s j : ℤ) : ℚ_[p]) : ℚ_[p])) ^
                ghostExp p a s n' j) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro j hj
              exact pow_ne_zero _
                (ghostWeight_point_sub_ne_zero hp2_ne a s (hS j (Finset.mem_insert_of_mem hj)).symm)
            rw [Finset.prod_insert hk', Finset.sum_insert hk']
            have hmul_val : (padicNormAddVal p ℚ_[p]
                ((((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p])) ^
                    ghostExp p a s n' k' *
                  ∏ j ∈ S, (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s j : ℤ) : ℤ_[p]) : ℚ_[p])) ^
                    ghostExp p a s n' j)).untop₀ =
                (padicNormAddVal p ℚ_[p]
                  ((((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p])) ^
                    ghostExp p a s n' k')).untop₀ +
                (padicNormAddVal p ℚ_[p]
                  (∏ j ∈ S, (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                    ((weightPoint p (ghostWeight p a s j : ℤ) : ℚ_[p]) : ℚ_[p])) ^
                    ghostExp p a s n' j)).untop₀ := by
              rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero h1_ne,
                padicNormAddVal_apply_of_ne_zero h2_ne, ← WithTop.coe_add, WithTop.untop₀_coe,
                WithTop.untop₀_coe, WithTop.untop₀_coe]
            rw [hmul_val, ihS (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)),
              padicNormAddVal_pow_untop₀ (ghostWeight_point_sub_ne_zero hp2_ne a s hk'ne.symm)]
        exact hS_ne S_n' (fun k' hk' ↦ (Finset.mem_erase.mp hk').1)
      have hsum_ext :
          (∑ k' ∈ S_n', (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
          ∑ k' ∈ (Finset.range B_cut).erase k, (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℚ_[p]) : ℚ_[p]))).untop₀ := by
        refine Finset.sum_subset hsub_S fun k' hk' hk'_not ↦ ?_
        have hne_kk' : k' ≠ k := (Finset.mem_erase.mp hk').1
        have hge : ghostSupportBound p n' ≤ k' := by
          by_contra hlt_k'
          exact hk'_not (Finset.mem_erase.mpr ⟨hne_kk', Finset.mem_range.mpr (by omega)⟩)
        rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hge, Nat.cast_zero, zero_mul]
      rw [hval_prod, hsum_ext]
      push_cast; rfl
    have hsplit_f : valProfileSum p a s B_cut val t n' =
        (ghostExp p a s n' k : ℝ) * μ +
          ∑ k' ∈ (Finset.range B_cut).erase k,
            (ghostExp p a s n' k' : ℝ) * valProfileAt val t k' := by
      dsimp [valProfileSum, μ]
      rw [← Finset.add_sum_erase _ _ hk_mem]
    have hdiff_sum :
        (∑ k' ∈ (Finset.range B_cut).erase k,
            (ghostExp p a s n' k' : ℝ) * valProfileAt val t k') -
          (∑ k' ∈ (Finset.range B_cut).erase k, (ghostExp p a s n' k' : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
        α_sum * (n' : ℝ) + β_sum := by
      rw [← Finset.sum_sub_distrib]
      have hcongr : ∑ k' ∈ (Finset.range B_cut).erase k,
          ((ghostExp p a s n' k' : ℝ) * valProfileAt val t k' -
            (ghostExp p a s n' k' : ℝ) *
              (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
          ∑ k' ∈ (Finset.range B_cut).erase k,
            ((if hk' : k' ∈ (Finset.range B_cut).erase k then u_fn k' hk' else 0) * (n' : ℝ) +
              (if hk' : k' ∈ (Finset.range B_cut).erase k then v_fn k' hk' else 0)) := by
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        simp only [hk', ↓reduceDIte]
        exact huv_fn k' hk' n' hn1 hn2
      rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplit_f, hdp_eq]
    dsimp [α_tot, β_tot]
    push_cast
    linarith [hdiff_sum]
  have hvtx_delta := isGhostDeltaVertex_valNearSteinbergRadius hL1
  have hdp_L := ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_delta
  have hdp_negL := ghostDeltaPrime_neg_eq hp ha1 ha2 hs k
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2L)
  have hdp_lo : ghostDeltaPrime p a s k ((m_lo : ℤ) - c) = ghostDelta p a s k (L : ℤ) := by
    rw [show (m_lo : ℤ) - c = -(L : ℤ) by omega, hdp_negL, hdp_L]
  have hdp_hi : ghostDeltaPrime p a s k ((m_hi : ℤ) - c) = ghostDelta p a s k (L : ℤ) := by
    rw [show (m_hi : ℤ) - c = (L : ℤ) by omega, hdp_L]
  have hdp_x_ge : ghostDelta p a s k ((x : ℤ) - c) ≤ ghostDeltaPrime p a s k ((x : ℤ) - c) := by
    refine ghostDelta_le_ghostDeltaPrime a s k ?_
    change |(x : ℤ) - c| ≤ (L_max : ℤ)
    rw [abs_le]; omega
  have hinc_lt : L = L_max ∨
      (L < L_max ∧ μ < ghostDeltaIncrement p a s k (L + 1)) := by
    rcases eq_or_lt_of_le hL_le with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hstrict (L + 1) (Nat.lt_succ_self L) h⟩
  have hconv_val := ghostDelta_add_mul_val_ge_of_spec hp ha1 ha2 hs hL1 hL_le hinc_le hinc_lt
    (r := (x : ℤ) - c) (by
      change |(x : ℤ) - c| ≤ (L_max : ℤ)
      rw [abs_le]; omega)
  push_cast at hconv_val
  have hm_lo_eq := hf_eq m_lo le_rfl (by omega)
  have hm_hi_eq := hf_eq m_hi (by omega) le_rfl
  have hm_x_eq := hf_eq x hx_lo hx_hi
  rw [hm_x m_lo le_rfl (by omega), show |(m_lo : ℤ) - c| = (L : ℤ) by
    rw [show (m_lo : ℤ) - c = -(L : ℤ) by omega, abs_neg, abs_of_nonneg (Nat.cast_nonneg L)],
    hdp_lo] at hm_lo_eq
  rw [hm_x m_hi (by omega) le_rfl, show |(m_hi : ℤ) - c| = (L : ℤ) by
    rw [show (m_hi : ℤ) - c = (L : ℤ) by omega, abs_of_nonneg (Nat.cast_nonneg L)],
    hdp_hi] at hm_hi_eq
  rw [hm_x x hx_lo hx_hi] at hm_x_eq
  push_cast at hm_lo_eq hm_hi_eq hm_x_eq
  rw [hm_lo_eq, hm_hi_eq, hm_x_eq]
  have hd1 : ((x - m_lo : ℕ) : ℝ) = (x : ℝ) - (m_lo : ℝ) := by
    exact_mod_cast (by omega : ((x - m_lo : ℕ) : ℤ) = (x : ℤ) - (m_lo : ℤ))
  have hd2 : ((m_hi - x : ℕ) : ℝ) = (m_hi : ℝ) - (x : ℝ) := by
    exact_mod_cast (by omega : ((m_hi - x : ℕ) : ℤ) = (m_hi : ℤ) - (x : ℤ))
  have hd : ((m_hi - m_lo : ℕ) : ℝ) = (m_hi : ℝ) - (m_lo : ℝ) := by
    exact_mod_cast (by omega : ((m_hi - m_lo : ℕ) : ℤ) = (m_hi : ℤ) - (m_lo : ℤ))
  have hmid_le : ghostDelta p a s k (L : ℤ) - (L : ℝ) * μ ≤
      ghostDeltaPrime p a s k ((x : ℤ) - c) - |(x : ℝ) - (c : ℝ)| * μ :=
    hconv_val.trans (sub_le_sub_right hdp_x_ge _)
  have hmul_mid := mul_le_mul_of_nonneg_left hmid_le (Nat.cast_nonneg (m_hi - m_lo))
  have hlhs_eq :
      ((m_hi - x : ℕ) : ℝ) * (((L_max : ℝ) - (L : ℝ)) * μ + ghostDelta p a s k (L : ℤ) +
          α_tot * (m_lo : ℝ) + β_tot) +
        ((x - m_lo : ℕ) : ℝ) * (((L_max : ℝ) - (L : ℝ)) * μ + ghostDelta p a s k (L : ℤ) +
          α_tot * (m_hi : ℝ) + β_tot) =
      ((m_hi - m_lo : ℕ) : ℝ) * (ghostDelta p a s k (L : ℤ) - (L : ℝ) * μ) +
        ((m_hi - m_lo : ℕ) : ℝ) * ((L_max : ℝ) * μ + α_tot * (x : ℝ) + β_tot) := by
    rw [hd1, hd2, hd]; ring
  have hrhs_eq :
      ((m_hi - m_lo : ℕ) : ℝ) * (((L_max : ℝ) - |(x : ℝ) - (c : ℝ)|) * μ +
          ghostDeltaPrime p a s k ((x : ℤ) - c) + α_tot * (x : ℝ) + β_tot) =
      ((m_hi - m_lo : ℕ) : ℝ) *
          (ghostDeltaPrime p a s k ((x : ℤ) - c) - |(x : ℝ) - (c : ℝ)| * μ) +
        ((m_hi - m_lo : ℕ) : ℝ) * ((L_max : ℝ) * μ + α_tot * (x : ℝ) + β_tot) := by ring
  rw [hlhs_eq, hrhs_eq]
  exact add_le_add hmul_mid le_rfl

/-! ### 3. Critical-point slope base and multiplicity chord-difference lemmas -/

/-- Strict convexity predicate on consecutive vertices of `valProfileVertexSet` for `valProfileSum`.
-/
@[expose] def ValProfileSlopeStrict (p a s B_cut N_cut : ℕ) [Fact p.Prime] (val : ℕ → ℝ)
    (t : ℝ) : Prop :=
  ∀ m₁ m m₂ : ℕ, m₁ ∈ valProfileVertexSet p a s B_cut N_cut val t →
    m ∈ valProfileVertexSet p a s B_cut N_cut val t →
    m₂ ∈ valProfileVertexSet p a s B_cut N_cut val t →
    m₁ < m → m < m₂ →
    (∀ x : ℕ, m₁ < x → x < m → x ∉ valProfileVertexSet p a s B_cut N_cut val t) →
    (∀ x : ℕ, m < x → x < m₂ → x ∉ valProfileVertexSet p a s B_cut N_cut val t) →
    ((m₂ - m : ℕ) : ℝ) *
        (valProfileSum p a s B_cut val t m - valProfileSum p a s B_cut val t m₁) <
      ((m - m₁ : ℕ) : ℝ) *
        (valProfileSum p a s B_cut val t m₂ - valProfileSum p a s B_cut val t m)

/-- Base strict convexity at `t = 1` when `∀ k, 1 ≤ val k`: all near-Steinberg radii vanish and
`valProfileSum` agrees with `deg g_m`. -/
theorem valProfileSlopeStrict_base {p a s B_cut N_cut : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {val : ℕ → ℝ} (hval1 : ∀ k : ℕ, 1 ≤ val k)
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut) :
    ValProfileSlopeStrict p a s B_cut N_cut val 1 := by
  classical
  have hdeg_strict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hp2 : 2 < p := by omega
  have hrad0 : ∀ k : ℕ, valNearSteinbergRadius p a s (valProfileAt val 1) k = 0 := by
    intro k
    by_contra hne
    have hL1 : 1 ≤ valNearSteinbergRadius p a s (valProfileAt val 1) k := by omega
    obtain ⟨_, h2L, hinc, _⟩ := valNearSteinbergRadius_spec hL1
    have hlb := ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs hL1 h2L
    have hval_le1 : valProfileAt val 1 k = 1 := min_eq_left (hval1 k)
    have hL_r : (1 : ℝ) ≤ (valNearSteinbergRadius p a s (valProfileAt val 1) k : ℝ) := by
      exact_mod_cast hL1
    linarith
  have hvSet1 : ∀ m : ℕ, m ∈ valProfileVertexSet p a s B_cut N_cut val 1 ↔ m ≤ N_cut := by
    intro m
    rw [mem_valProfileVertexSet_iff]
    refine ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, fun k _ hmem ↦ ?_⟩⟩
    rw [valNearSteinbergInterval_eq, hrad0 k] at hmem
    simp at hmem
  have hf1 : ∀ m ≤ N_cut,
      valProfileSum p a s B_cut val 1 m = ((ghostCoeffPoly p a s m).natDegree : ℝ) := by
    intro m hm
    dsimp [valProfileSum]
    have hval1_k : ∀ k : ℕ, valProfileAt val 1 k = 1 := fun k ↦ min_eq_left (hval1 k)
    simp_rw [hval1_k, mul_one]
    rw [natDegree_ghostCoeffPoly, Nat.cast_sum]
    refine (Finset.sum_subset (Finset.range_mono (le_trans (by
      rw [ghostSupportBound_eq, ghostSupportBound_eq]; exact Nat.mul_le_mul_left _ (by omega))
      hB_cut)) fun k _ hk_not ↦ ?_).symm
    have hge : ghostSupportBound p m ≤ k := by simpa [Finset.mem_range] using hk_not
    rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hge, Nat.cast_zero]
  intro m₁ m m₂ hm₁ hm hm₂ hlt1 hlt2 hcon1 hcon2
  rw [hvSet1] at hm₁ hm hm₂
  have hm1_eq : m₁ = m - 1 := by
    by_contra hne
    exact hcon1 (m - 1) (by omega) (by omega) ((hvSet1 _).mpr (by omega))
  have hm2_eq : m₂ = m + 1 := by
    by_contra hne
    exact hcon2 (m + 1) (by omega) (by omega) ((hvSet1 _).mpr (by omega))
  subst hm1_eq hm2_eq
  rw [hf1 (m - 1) (by omega), hf1 m hm, hf1 (m + 1) hm₂]
  have h1 : ((m + 1 - m : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : m + 1 - m = 1)
  have h2 : ((m - (m - 1) : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : m - (m - 1) = 1)
  rw [h1, h2, one_mul, one_mul]
  have hlt_deg := hdeg_strict (show m - 1 < m by omega)
  dsimp only at hlt_deg
  rw [show m - 1 + 1 = m by omega] at hlt_deg
  exact_mod_cast hlt_deg

/-- Chord discrepancy of `n ↦ ghostExp p a s n k` on the triple `(m₁, m, m₂)`. -/
@[expose] def ghostExpChordDiff (p a s m₁ m m₂ k : ℕ) : ℤ :=
  (m - m₁ : ℤ) * ((ghostExp p a s m₂ k : ℤ) - (ghostExp p a s m k : ℤ)) -
    (m₂ - m : ℤ) * ((ghostExp p a s m k : ℤ) - (ghostExp p a s m₁ k : ℤ))

/-- Expansion of `ghostExpChordDiff` as a weighted difference of ghost exponents. -/
theorem ghostExpChordDiff_eq_sub (p a s m₁ m m₂ k : ℕ) :
    ghostExpChordDiff p a s m₁ m m₂ k =
      (m - m₁ : ℤ) * ((ghostExp p a s m₂ k : ℤ) - (ghostExp p a s m k : ℤ)) -
        (m₂ - m : ℤ) * ((ghostExp p a s m k : ℤ) - (ghostExp p a s m₁ k : ℤ)) :=
  rfl

/-- When none of `c_k`, `d_k^ur`, `d_k^Iw - d_k^ur` lies in `(m₁, m₂)`, `ghostExpChordDiff = 0`.
-/
theorem ghostExpChordDiff_eq_zero_of_avoid {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {m₁ m m₂ k : ℕ} (hlt1 : m₁ < m) (hlt2 : m < m₂)
    (hc : (k : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ))
    (hur : unramifiedClassicalRank p a s k ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ))
    (hhi : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ)) :
    ghostExpChordDiff p a s m₁ m m₂ k = 0 := by
  obtain ⟨u, v, huv⟩ := ghostExp_affine_of_disjoint_centers hp ha1 ha2 hs
    (by omega : m₁ ≤ m₂) hc hur hhi
  have h1 := huv m₁ le_rfl (by omega)
  have h2 := huv m hlt1.le hlt2.le
  have h3 := huv m₂ (by omega) le_rfl
  rw [ghostExpChordDiff_eq_sub, h1, h2, h3]
  ring

/-- Vanishing of `ghostExp p a s m k` when `m` is outside `(d_k^ur, d_k^Iw - d_k^ur)`. -/
theorem ghostExp_eq_zero_of_not_mem {p a s m k : ℕ}
    (hnot : ¬ (unramifiedClassicalRank p a s k < (m : ℤ) ∧
      (m : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k)) :
    ghostExp p a s m k = 0 := by
  rw [ghostExp_eq]
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, ite_eq_right_iff]
    intro h; exact absurd h hnot

/-- When `d_k^ur = m` and `c_k ∉ (m₁, m₂)`, `ghostExpChordDiff` equals either `0` or
`(m - m₁) * (m₂ - m)`. -/
theorem ghostExpChordDiff_eq_zero_or_prod_of_ur {p a s m₁ m m₂ k : ℕ} (hlt1 : m₁ < m)
    (hlt2 : m < m₂) (hur_eq : unramifiedClassicalRank p a s k = (m : ℤ))
    (hc_not : (k : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ)) :
    ghostExpChordDiff p a s m₁ m m₂ k = 0 ∨
      ghostExpChordDiff p a s m₁ m m₂ k = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) := by
  have hm1_exp : ghostExp p a s m₁ k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
  have hm_exp : ghostExp p a s m k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
  rw [ghostExpChordDiff_eq_sub, hm1_exp, hm_exp, Nat.cast_zero, sub_zero, sub_zero]
  set hi := 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k
  by_cases hhi_gt : (m₂ : ℤ) < hi
  · have hc_ge : (m₂ : ℤ) ≤ (k : ℤ) + 1 - deltaShift p a s := by
      rw [Set.mem_Ioo] at hc_not
      push Not at hc_not
      exact hc_not (by dsimp [hi] at hhi_gt; omega)
    have hm2_exp : (ghostExp p a s m₂ k : ℤ) = (m₂ : ℤ) - (m : ℤ) := by
      rw [ghostExp_eq]
      have hm2_ne : m₂ ≠ 0 := by omega
      simp only [hm2_ne, ↓reduceIte]
      have hcond : unramifiedClassicalRank p a s k < (m₂ : ℤ) ∧
          (m₂ : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k := ⟨by omega, hhi_gt⟩
      rw [ite_eq_left hcond]
      have hmin_le : (m₂ : ℤ) - unramifiedClassicalRank p a s k ≤
          2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (m₂ : ℤ) := by
        dsimp [hi] at *; omega
      have hmin : min ((m₂ : ℤ) - unramifiedClassicalRank p a s k)
          (2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (m₂ : ℤ)) =
          (m₂ : ℤ) - (m : ℤ) := (min_eq_left hmin_le).trans (by omega)
      rw [hmin]
      exact Int.toNat_of_nonneg (by omega)
    right
    rw [hm2_exp]
    ring
  · have hm2_exp : ghostExp p a s m₂ k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    left
    rw [hm2_exp, Nat.cast_zero]
    ring

/-- Symmetrically, when `d_k^Iw - d_k^ur = m` and `c_k ∉ (m₁, m₂)`, `ghostExpChordDiff` equals `0`
or `(m - m₁) * (m₂ - m)`. -/
theorem ghostExpChordDiff_eq_zero_or_prod_of_hi {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    {m₁ m m₂ k : ℕ} (hlt1 : m₁ < m) (hlt2 : m < m₂)
    (hhi_eq : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k = (m : ℤ))
    (hc_not : (k : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (m₁ : ℤ) (m₂ : ℤ)) :
    ghostExpChordDiff p a s m₁ m m₂ k = 0 ∨
      ghostExpChordDiff p a s m₁ m m₂ k = ((m : ℤ) - (m₁ : ℤ)) * ((m₂ : ℤ) - (m : ℤ)) := by
  have hm_exp : ghostExp p a s m k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
  have hm2_exp : ghostExp p a s m₂ k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
  rw [ghostExpChordDiff_eq_sub, hm_exp, hm2_exp, Nat.cast_zero, sub_zero, zero_sub]
  by_cases hur_lt : unramifiedClassicalRank p a s k < (m₁ : ℤ)
  · have hc_le : (k : ℤ) + 1 - deltaShift p a s ≤ (m₁ : ℤ) := by
      rw [Set.mem_Ioo] at hc_not
      push Not at hc_not
      by_contra hgt_c
      have hc_ge : (m₂ : ℤ) ≤ (k : ℤ) + 1 - deltaShift p a s := hc_not (by omega)
      omega
    have hm1_exp : (ghostExp p a s m₁ k : ℤ) = (m : ℤ) - (m₁ : ℤ) := by
      by_cases hm1_0 : m₁ = 0
      · have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k
        exfalso; omega
      · rw [ghostExp_eq]
        simp only [hm1_0, ↓reduceIte]
        have hcond : unramifiedClassicalRank p a s k < (m₁ : ℤ) ∧
            (m₁ : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k := ⟨hur_lt, by omega⟩
        rw [ite_eq_left hcond]
        have hmin_le :
            2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (m₁ : ℤ) ≤
              (m₁ : ℤ) - unramifiedClassicalRank p a s k := by omega
        have hmin : min ((m₁ : ℤ) - unramifiedClassicalRank p a s k)
            (2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k - (m₁ : ℤ)) =
            (m : ℤ) - (m₁ : ℤ) := (min_eq_right hmin_le).trans (by omega)
        rw [hmin]
        exact Int.toNat_of_nonneg (by omega)
    right
    rw [hm1_exp]
    ring
  · have hm1_exp : ghostExp p a s m₁ k = 0 := ghostExp_eq_zero_of_not_mem (by omega)
    left
    rw [hm1_exp, Nat.cast_zero]
    ring

/-- Convexity slope lower bound for `ghostDelta`: `(ℓ'' - ℓ) * (Δ_{k, ℓ + 1} - Δ_{k, ℓ}) ≤
Δ_{k, ℓ''} - Δ_{k, ℓ}`. -/
theorem ghostDelta_sub_ge_mul_inc {p : ℕ} [Fact p.Prime] (a s k_b : ℕ) {ℓ ℓ'' : ℕ}
    (h_lt : ℓ < ℓ'') (h2ℓ'' : 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_b) :
    ((ℓ'' - ℓ : ℕ) : ℝ) * ghostDeltaIncrement p a s k_b (ℓ + 1) ≤
      ghostDelta p a s k_b (ℓ'' : ℤ) - ghostDelta p a s k_b (ℓ : ℤ) := by
  have hconv := TauCeti.isConvexSeq_lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_b)
  rw [← ghostDeltaSeq_eq] at hconv
  set L_max := (newClassicalRank p a s k_b / 2).toNat
  have hnew_even : newClassicalRank p a s k_b = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_b; dsimp [L_max]; omega
  have hmono := (TauCeti.isConvexSeq_iff.mp hconv).2
  have hstep : ∀ i : ℕ, ℓ ≤ i → i < L_max →
      ghostDeltaIncrement p a s k_b (ℓ + 1) ≤
        ghostDelta p a s k_b ((i + 1 : ℕ) : ℤ) - ghostDelta p a s k_b (i : ℤ) := by
    intro i hi1 hi2
    have he1 : L_max + ℓ ∈ TauCeti.finiteEdges (ghostDeltaSeq p a s k_b) :=
      TauCeti.mem_finiteEdges.mpr ⟨ghostDeltaSeq_ne_top (by omega), ghostDeltaSeq_ne_top (by omega)⟩
    have he2 : L_max + i ∈ TauCeti.finiteEdges (ghostDeltaSeq p a s k_b) :=
      TauCeti.mem_finiteEdges.mpr ⟨ghostDeltaSeq_ne_top (by omega), ghostDeltaSeq_ne_top (by omega)⟩
    have hsl := hmono he1 he2 (by omega)
    rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def] at hsl
    rw [ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq, ghostDelta_eq, ghostDelta_eq]
    have ha : ((L_max : ℤ) + ((ℓ + 1 : ℕ) : ℤ)).toNat = L_max + ℓ + 1 := by omega
    have hb : ((L_max : ℤ) + (((ℓ + 1 : ℕ) : ℤ) - 1)).toNat = L_max + ℓ := by omega
    have hc : ((L_max : ℤ) + ((i + 1 : ℕ) : ℤ)).toNat = L_max + i + 1 := by omega
    have hd : ((L_max : ℤ) + (i : ℤ)).toNat = L_max + i := by omega
    dsimp only at *
    rw [ha, hb, hc, hd]
    exact hsl
  induction ℓ'' with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h_lt) with h_eq | h_lt_m
    · have hsub1 : m + 1 - ℓ = 1 := by omega
      rw [hsub1, Nat.cast_one, one_mul, ← h_eq]
      exact hstep ℓ le_rfl (by omega)
    · have ihm := ih h_lt_m (by omega)
      have hst := hstep m h_lt_m.le (by omega)
      have hcast : ((m + 1 - ℓ : ℕ) : ℝ) = ((m - ℓ : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m + 1 - ℓ = m - ℓ + 1)
      rw [hcast, add_mul, one_mul]
      calc
        ((m - ℓ : ℕ) : ℝ) * ghostDeltaIncrement p a s k_b (ℓ + 1) +
            ghostDeltaIncrement p a s k_b (ℓ + 1)
          ≤ (ghostDelta p a s k_b (m : ℤ) - ghostDelta p a s k_b (ℓ : ℤ)) +
              (ghostDelta p a s k_b ((m + 1 : ℕ) : ℤ) - ghostDelta p a s k_b (m : ℤ)) :=
            add_le_add ihm hst
        _ = ghostDelta p a s k_b ((m + 1 : ℕ) : ℤ) - ghostDelta p a s k_b (ℓ : ℤ) := by ring

end PaperLib.ModularForm.GhostSeries
