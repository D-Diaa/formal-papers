/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.NearSteinbergSlope

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDegreeGrowth

/-!
# Finite Convex Hulls and Converse Ghost Polygon Vertices

This module constructs the finite piecewise-linear valuation profile hull on `[0, N_cut]` and
establishes the converse (`←`) direction of the near-Steinberg vertex characterization (`LTXZ24`
Theorem 5.19(1)) from degree increment monotonicity, the `Δ - Δ'` quadratic lower bounds, and
`Δ / Δ'` duality reflection:

1. **Finite convex hull**: piecewise-linear interpolation `NP_fin` of `valProfileSum` across
   maximal gaps of `valProfileVertexSet` up to cutoff `N_cut` (`valProfile_finite_hull`).
2. **Converse ghost polygon vertex**: combining `isGhostPolygonVertex_halo` (for `p⁻¹ < ‖w_⋆‖ < 1`)
   and `isGhostPolygonVertex_of_finite_hull` (for `‖w_⋆‖ ≤ p⁻¹`) yields
   `isGhostPolygonVertex_of_not_mem_nearSteinberg`.

## Main results

* `PaperLib.ModularForm.GhostSeries.valProfileSlopeStrict_of_le`
* `PaperLib.ModularForm.GhostSeries.valProfile_finite_hull`
* `PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_of_not_mem_nearSteinberg`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5, Theorem 5.19.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

private lemma valProfileSum_eval (p a s B_cut : ℕ) (val : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    valProfileSum p a s B_cut val t m =
      ∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ) * valProfileAt val t k :=
  rfl

/-- Induction from `t = 1` to any cutoff `V₀ ≥ 1` preserving `ValProfileSlopeStrict`. -/
theorem valProfileSlopeStrict_of_le {p a s B_cut N_cut : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {val : ℕ → ℝ} (hval1 : ∀ k : ℕ, 1 ≤ val k)
    (hB_cut : ghostSupportBound p N_cut ≤ B_cut)
    (hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    (htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {V₀ : ℝ} (hV₀ : 1 ≤ V₀) :
    ValProfileSlopeStrict p a s B_cut N_cut val V₀ := by
  classical
  have hbase := valProfileSlopeStrict_base hp ha1 ha2 hs hval1 hB_cut
  let pts : Finset ℝ := (Finset.range B_cut).image val
  have hgen : ∀ c : ℕ, ∀ t : ℝ, t ≤ V₀ →
      (pts.filter fun x ↦ t < x ∧ x < V₀).card ≤ c →
      ValProfileSlopeStrict p a s B_cut N_cut val t →
      ValProfileSlopeStrict p a s B_cut N_cut val V₀ := by
    intro c
    induction c with
    | zero =>
      intro t ht_le hc hstrict
      rcases eq_or_lt_of_le ht_le with rfl | hlt
      · exact hstrict
      · have hno : ∀ k ∈ Finset.range B_cut, ¬ (t < val k ∧ val k < V₀) := by
          intro k hk hboth
          have hmem : val k ∈ pts.filter fun x ↦ t < x ∧ x < V₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem val hk, hboth⟩
          have hpos := Finset.card_pos.mpr ⟨val k, hmem⟩
          omega
        exact valProfileSlopeStrict_step hp ha1 ha2 hs hlt hB_cut hno hval_lt_eq htri hstrict
    | succ c ih =>
      intro t ht_le hc hstrict
      rcases eq_or_lt_of_le ht_le with rfl | hlt
      · exact hstrict
      · by_cases hempty : (pts.filter fun x ↦ t < x ∧ x < V₀).Nonempty
        · let t_next : ℝ := (pts.filter fun x ↦ t < x ∧ x < V₀).min' hempty
          have ht_next_mem : t_next ∈ pts.filter fun x ↦ t < x ∧ x < V₀ :=
            Finset.min'_mem _ hempty
          obtain ⟨_, ht_lt, ht_lt_V⟩ := Finset.mem_filter.mp ht_next_mem
          have hno : ∀ k ∈ Finset.range B_cut, ¬ (t < val k ∧ val k < t_next) := by
            intro k hk ⟨h1, h2⟩
            have hmem : val k ∈ pts.filter fun x ↦ t < x ∧ x < V₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem val hk, h1, h2.trans ht_lt_V⟩
            have hle := Finset.min'_le _ (val k) hmem
            linarith
          have hstrict_next := valProfileSlopeStrict_step hp ha1 ha2 hs ht_lt hB_cut hno
            hval_lt_eq htri hstrict
          have hc_lt : (pts.filter fun x ↦ t_next < x ∧ x < V₀).card <
              (pts.filter fun x ↦ t < x ∧ x < V₀).card := by
            refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
            · rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, ht_lt.trans hx.2.1, hx.2.2⟩
            · intro hsub
              have := (Finset.mem_filter.mp (hsub ht_next_mem)).2.1
              linarith
          exact ih t_next ht_lt_V.le (by omega) hstrict_next
        · rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hno : ∀ k ∈ Finset.range B_cut, ¬ (t < val k ∧ val k < V₀) := by
            intro k hk hboth
            have hmem : val k ∈ pts.filter fun x ↦ t < x ∧ x < V₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem val hk, hboth⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty _ hmem
          exact valProfileSlopeStrict_step hp ha1 ha2 hs hlt hB_cut hno hval_lt_eq htri hstrict
  exact hgen _ 1 hV₀ le_rfl hbase

/-- Constructive finite convex hull `NP_fin : ℕ → ℝ` on `[0, N_cut]` interpolating
`valProfileSum` linearly across maximal gaps of `valProfileVertexSet`, satisfying all hypotheses of
`isGhostPolygonVertex_of_finite_hull`. -/
theorem valProfile_finite_hull {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K} (hw_le : ‖w_star‖ ≤ (p : ℝ)⁻¹) {n : ℕ} (hn1 : 1 ≤ n)
    (hnot : ∀ k_bullet : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet) :
    ∃ N_cut : ℕ, n < N_cut ∧ ∃ NP_fin : ℕ → ℝ,
      (∀ m : ℕ, m + 2 ≤ N_cut → 2 * NP_fin (m + 1) ≤ NP_fin m + NP_fin (m + 2)) ∧
      (∀ m : ℕ, m ≤ N_cut → (NP_fin m : WithTop ℝ) ≤
        padicNormAddVal p K (Polynomial.eval₂
          ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star (ghostCoeffPoly p a s m))) ∧
      padicNormAddVal p K (Polynomial.eval₂
        ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star (ghostCoeffPoly p a s n)) =
        (NP_fin n : WithTop ℝ) ∧
      (NP_fin n - NP_fin (n - 1) < NP_fin (n + 1) - NP_fin n) ∧
      (∀ m ∈ ({n - 1, n, n + 1} : Finset ℕ), ∀ j : ℕ, N_cut < j →
        NP_fin m ≤ (((j : ℝ) - 1) / 2)) := by
  classical
  have hdeg_strict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hgn_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n) ≠ 0 :=
    eval₂_ne_zero_of_not_mem_nearSteinberg hnot
  set a_n : ℝ := (padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n))).untop₀
  have hgn_sum := padicNormAddVal_eval₂_eq_sum hp2 (by omega) hs w_star
    (le_refl (ghostSupportBound p n)) hgn_ne
  set V₀ : ℝ := max 2 (a_n + 2)
  have hV₀_ge2 : 2 ≤ V₀ := le_max_left _ _
  have hV₀_ge1 : 1 ≤ V₀ := by linarith
  have han_lt_V₀ : a_n < V₀ := by linarith [le_max_right (2 : ℝ) (a_n + 2)]
  let val : ℕ → ℝ := fun k ↦
    if w_star = algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p])
    then V₀
    else min V₀ (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
  have hval1 : ∀ k : ℕ, 1 ≤ val k := by
    intro k
    dsimp [val]
    split_ifs with hw
    · exact hV₀_ge1
    · exact le_min hV₀_ge1 (padicNormAddVal_sub_weightPoint_ge_one hp2_ne hw_le _ hw)
  have hval_le_V₀ : ∀ k : ℕ, val k ≤ V₀ := by
    intro k; dsimp [val]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hval_le_w : ∀ k : ℕ,
      w_star ≠ algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]) →
      val k ≤ (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
        ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    intro k hne; dsimp [val]; rw [ite_eq_right hne]; exact min_le_right _ _
  have htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → min (val k₁) (val k₂) ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    intro k₁ k₂ hne
    let u₁ : K := algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p])
    let u₂ : K := algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])
    have hu_sub_ne : (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ 0 :=
      ghostWeight_point_sub_ne_zero hp2_ne a s hne
    have hval_map : (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
        (padicNormAddVal p K (u₁ - u₂)).untop₀ := by
      have hu_ne : u₁ - u₂ ≠ 0 := by
        dsimp [u₁, u₂]; rw [← map_sub]; exact (map_ne_zero (algebraMap ℚ_[p] K)).mpr hu_sub_ne
      rw [padicNormAddVal_apply_of_ne_zero hu_sub_ne, padicNormAddVal_apply_of_ne_zero hu_ne]
      dsimp [u₁, u₂]
      rw [← map_sub, norm_algebraMap']
    rw [hval_map]
    have hu12_ne : u₁ - u₂ ≠ 0 := by
      dsimp [u₁, u₂]; rw [← map_sub]; exact (map_ne_zero (algebraMap ℚ_[p] K)).mpr hu_sub_ne
    have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
    by_cases h1 : w_star = u₁
    · by_cases h2 : w_star = u₂
      · exfalso; exact hu12_ne (sub_eq_zero.mpr (h1.symm.trans h2))
      · have hle2 : val k₂ ≤ (padicNormAddVal p K (w_star - u₂)).untop₀ := hval_le_w k₂ h2
        rw [show u₁ - u₂ = w_star - u₂ by rw [h1]]
        exact (min_le_right _ _).trans hle2
    · by_cases h2 : w_star = u₂
      · have hle1 : val k₁ ≤ (padicNormAddVal p K (w_star - u₁)).untop₀ := hval_le_w k₁ h1
        have hnorm_eq : ‖u₁ - u₂‖ = ‖w_star - u₁‖ := by
          rw [← h2, ← norm_neg (u₁ - w_star), neg_sub]
        have hrew : (padicNormAddVal p K (u₁ - u₂)).untop₀ =
            (padicNormAddVal p K (w_star - u₁)).untop₀ := by
          rw [padicNormAddVal_apply_of_ne_zero hu12_ne,
            padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr h1), hnorm_eq]
        rw [hrew]
        exact (min_le_left _ _).trans hle1
      · have hle1 : val k₁ ≤ (padicNormAddVal p K (w_star - u₁)).untop₀ := hval_le_w k₁ h1
        have hle2 : val k₂ ≤ (padicNormAddVal p K (w_star - u₂)).untop₀ := hval_le_w k₂ h2
        have hultra : ‖u₁ - u₂‖ ≤ max ‖w_star - u₂‖ ‖w_star - u₁‖ := by
          rw [show u₁ - u₂ = (w_star - u₂) + (-(w_star - u₁)) by ring]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
          rw [norm_neg]
        rcases le_max_iff.mp hultra with h_a | h_b
        · have hlog := Real.log_le_log (norm_pos_iff.mpr hu12_ne) h_a
          have hval_le : (padicNormAddVal p K (w_star - u₂)).untop₀ ≤
              (padicNormAddVal p K (u₁ - u₂)).untop₀ := by
            rw [padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr h2),
              padicNormAddVal_apply_of_ne_zero hu12_ne, WithTop.untop₀_coe, WithTop.untop₀_coe,
              div_le_div_iff_of_pos_right hlogp]
            linarith
          exact (min_le_right _ _).trans (hle2.trans hval_le)
        · have hlog := Real.log_le_log (norm_pos_iff.mpr hu12_ne) h_b
          have hval_le : (padicNormAddVal p K (w_star - u₁)).untop₀ ≤
              (padicNormAddVal p K (u₁ - u₂)).untop₀ := by
            rw [padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr h1),
              padicNormAddVal_apply_of_ne_zero hu12_ne, WithTop.untop₀_coe, WithTop.untop₀_coe,
              div_le_div_iff_of_pos_right hlogp]
            linarith
          exact (min_le_left _ _).trans (hle1.trans hval_le)
  have hval_lt_eq : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → val k₁ < val k₂ →
      val k₁ = (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    intro k₁ k₂ hne hlt
    let u₁ : K := algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p])
    let u₂ : K := algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])
    have hu_sub_ne : (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ 0 :=
      ghostWeight_point_sub_ne_zero hp2_ne a s hne
    have hval_map : (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
        (padicNormAddVal p K (u₁ - u₂)).untop₀ := by
      have hu_ne : u₁ - u₂ ≠ 0 := by
        dsimp [u₁, u₂]; rw [← map_sub]; exact (map_ne_zero (algebraMap ℚ_[p] K)).mpr hu_sub_ne
      rw [padicNormAddVal_apply_of_ne_zero hu_sub_ne, padicNormAddVal_apply_of_ne_zero hu_ne]
      dsimp [u₁, u₂]; rw [← map_sub, norm_algebraMap']
    rw [hval_map]
    have hlt_V₀ : val k₁ < V₀ := hlt.trans_le (hval_le_V₀ k₂)
    have hne1 : w_star ≠ u₁ := by
      intro h0
      have : val k₁ = V₀ := by dsimp [val]; rw [ite_eq_left h0]
      linarith
    have hval1_eq : val k₁ = (padicNormAddVal p K (w_star - u₁)).untop₀ := by
      have h1 : val k₁ = min V₀ (padicNormAddVal p K (w_star - u₁)).untop₀ := by
        dsimp [val]; exact ite_eq_right hne1
      rw [h1] at hlt_V₀ ⊢
      have hlt_side : (padicNormAddVal p K (w_star - u₁)).untop₀ < V₀ := by
        by_contra hge
        rw [min_eq_left (not_lt.mp hge)] at hlt_V₀
        exact lt_irrefl _ hlt_V₀
      exact min_eq_right hlt_side.le
    have hu12_ne : u₁ - u₂ ≠ 0 := by
      dsimp [u₁, u₂]; rw [← map_sub]; exact (map_ne_zero (algebraMap ℚ_[p] K)).mpr hu_sub_ne
    by_cases h2 : w_star = u₂
    · have hnorm_eq : ‖u₁ - u₂‖ = ‖w_star - u₁‖ := by
        rw [← h2, ← norm_neg (u₁ - w_star), neg_sub]
      rw [hval1_eq, padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hne1),
        padicNormAddVal_apply_of_ne_zero hu12_ne, hnorm_eq]
    · have hle2 : val k₂ ≤ (padicNormAddVal p K (w_star - u₂)).untop₀ := hval_le_w k₂ h2
      have : (padicNormAddVal p K (w_star - u₁)).untop₀ <
          (padicNormAddVal p K (w_star - u₂)).untop₀ := by linarith
      have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hnorm_lt : ‖w_star - u₂‖ < ‖w_star - u₁‖ := by
        rw [norm_eq_rpow_padicNormAddVal (p := p) (sub_ne_zero.mpr h2),
          norm_eq_rpow_padicNormAddVal (p := p) (sub_ne_zero.mpr hne1)]
        exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith)
      have hnorm_eq : ‖u₁ - u₂‖ = ‖w_star - u₁‖ := by
        rw [show u₁ - u₂ = (w_star - u₂) + (-(w_star - u₁)) by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hnorm_lt.ne),
          norm_neg, max_eq_right hnorm_lt.le]
      rw [hval1_eq, padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hne1),
        padicNormAddVal_apply_of_ne_zero hu12_ne, hnorm_eq]
  have htri_wt : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → (min (val k₁) (val k₂) : WithTop ℝ) ≤
      padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])) := by
    intro k₁ k₂ hne
    have hsub_ne := ghostWeight_point_sub_ne_zero hp2_ne a s hne
    rw [padicNormAddVal_apply_of_ne_zero hsub_ne, ← WithTop.coe_min, WithTop.coe_le_coe]
    have h1 := htri k₁ k₂ hne
    rw [padicNormAddVal_apply_of_ne_zero hsub_ne, WithTop.untop₀_coe] at h1
    exact h1
  set M₀ : ℕ := max (n + 2)
    (2 * Nat.ceil (max 0 (((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀)) + 5)
  obtain ⟨N_cut, hN_ge, hN_not⟩ := exists_not_mem_valNearSteinberg_ge hp hs hval_le_V₀ htri_wt
    (fun k L hL h2L ↦ ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs hL h2L) M₀
  have hn_lt_N : n < N_cut := by omega
  have hn1_le_N : n + 1 ≤ N_cut := by omega
  set B_cut : ℕ := ghostSupportBound p N_cut
  have hstrict_V₀ := valProfileSlopeStrict_of_le hp ha1 ha2 hs hval1 (le_refl B_cut)
    hval_lt_eq htri hV₀_ge1
  let V := valProfileVertexSet p a s B_cut N_cut val V₀
  let f := valProfileSum p a s B_cut val V₀
  have hval_V₀_eq : ∀ k : ℕ, valProfileAt val V₀ k = val k := fun k ↦ min_eq_right (hval_le_V₀ k)
  have hN_mem : N_cut ∈ V := by
    rw [mem_valProfileVertexSet_iff]
    refine ⟨le_rfl, fun k _ hmem ↦ hN_not k ?_⟩
    exact valNearSteinbergInterval_mono a s (fun j ↦ (hval_V₀_eq j).le) k hmem
  have h0_mem : 0 ∈ V := zero_mem_valProfileVertexSet hp2 hs val V₀
  have hn_mem : n ∈ V := by
    rw [mem_valProfileVertexSet_iff]
    refine ⟨by omega, fun k _ hmem ↦ hnot k ?_⟩
    have hsub1 : valNearSteinbergInterval p a s (valProfileAt val V₀) k ⊆
        valNearSteinbergInterval p a s val k :=
      valNearSteinbergInterval_mono a s (fun j ↦ (hval_V₀_eq j).le) k
    have hsub2 : valNearSteinbergInterval p a s val k ⊆ nearSteinbergInterval p a s w_star k :=
      valNearSteinbergInterval_subset_nearSteinberg (hval_le_w k)
    exact hsub2 (hsub1 hmem)
  let prevV (m : ℕ) : ℕ := (V.filter fun x ↦ x ≤ m).sup id
  let nextV (m : ℕ) : ℕ :=
    if hm : m ≤ N_cut then
      (V.filter fun x ↦ m ≤ x).min' ⟨N_cut, Finset.mem_filter.mpr ⟨hN_mem, hm⟩⟩
    else N_cut
  have hprev_spec : ∀ m : ℕ, prevV m ∈ V ∧ prevV m ≤ m ∧
      (∀ x ∈ V, x ≤ m → x ≤ prevV m) := by
    intro m
    have hne : (V.filter fun x ↦ x ≤ m).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨h0_mem, Nat.zero_le m⟩⟩
    obtain ⟨p_m, hp_mem, hp_eq⟩ := (V.filter fun x ↦ x ≤ m).exists_mem_eq_sup hne id
    have hpeq : prevV m = p_m := by dsimp [prevV]; rw [hp_eq]; rfl
    rw [hpeq]
    obtain ⟨hp_V, hp_le⟩ := Finset.mem_filter.mp hp_mem
    refine ⟨hp_V, hp_le, fun x hxV hx_le ↦ ?_⟩
    have hx_mem : x ∈ V.filter fun u ↦ u ≤ m := Finset.mem_filter.mpr ⟨hxV, hx_le⟩
    have hle := Finset.le_sup (f := id) hx_mem
    dsimp [id] at hle
    change x ≤ prevV m at hle
    omega
  have hnext_spec : ∀ m : ℕ, m ≤ N_cut → nextV m ∈ V ∧ m ≤ nextV m ∧
      (∀ x ∈ V, m ≤ x → nextV m ≤ x) := by
    intro m hm
    dsimp [nextV]
    rw [dite_eq_left hm]
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).1,
      (Finset.mem_filter.mp (Finset.min'_mem _ _)).2, fun x hxV hx_ge ↦ ?_⟩
    exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hxV, hx_ge⟩)
  have hprev_eq_of_mem : ∀ m ∈ V, prevV m = m := fun m hm ↦
    le_antisymm (hprev_spec m).2.1 ((hprev_spec m).2.2 m hm le_rfl)
  have hnext_eq_of_mem : ∀ m ∈ V, nextV m = m := fun m hm ↦
    le_antisymm ((hnext_spec m (mem_valProfileVertexSet_iff.mp hm).1).2.2 m hm le_rfl)
      (hnext_spec m (mem_valProfileVertexSet_iff.mp hm).1).2.1
  let NP_fin : ℕ → ℝ := fun m ↦
    if m ∈ V then f m
    else (((nextV m - m : ℕ) : ℝ) * f (prevV m) +
      ((m - prevV m : ℕ) : ℝ) * f (nextV m)) / ((nextV m - prevV m : ℕ) : ℝ)
  have hNP_mem : ∀ m ∈ V, NP_fin m = f m := fun m hm ↦ by dsimp [NP_fin]; rw [ite_eq_left hm]
  have hNP_gap : ∀ m ≤ N_cut, m ∉ V →
      prevV m < m ∧ m < nextV m ∧
      (∀ x : ℕ, prevV m < x → x < nextV m → x ∉ V) ∧
      NP_fin m = (((nextV m - m : ℕ) : ℝ) * f (prevV m) +
        ((m - prevV m : ℕ) : ℝ) * f (nextV m)) / ((nextV m - prevV m : ℕ) : ℝ) := by
    intro m hm hnot_V
    obtain ⟨hpV, hple, hpmax⟩ := hprev_spec m
    obtain ⟨hnV, hnle, hnmin⟩ := hnext_spec m hm
    have hlt1 : prevV m < m := lt_of_le_of_ne hple (fun h ↦ hnot_V (h ▸ hpV))
    have hlt2 : m < nextV m := lt_of_le_of_ne hnle (fun h ↦ hnot_V (h.symm ▸ hnV))
    refine ⟨hlt1, hlt2, fun x h1 h2 hxV ↦ ?_, ?_⟩
    · rcases le_or_gt x m with hxm | hmx
      · exact absurd (hpmax x hxV hxm) (not_le.mpr h1)
      · exact absurd (hnmin x hxV hmx.le) (not_le.mpr h2)
    · dsimp [NP_fin]; rw [ite_eq_right hnot_V]
  have hNP_gap_le_f : ∀ m ≤ N_cut, NP_fin m ≤ f m := by
    intro m hm
    by_cases hmV : m ∈ V
    · rw [hNP_mem m hmV]
    · obtain ⟨hlt1, hlt2, hno, hformula⟩ := hNP_gap m hm hmV
      rw [hformula]
      have hcon := consec_eq_succ_or_interval_of_valProfile hp ha1 ha2 hs V₀ htri (hprev_spec m).1
        (hnext_spec m hm).1 (hlt1.trans hlt2) hno
      rcases hcon with hsucc | ⟨k, hk_range, hL1, hlo_e, hhi_e⟩
      · omega
      · have hnext_le : nextV m ≤ N_cut :=
          (mem_valProfileVertexSet_iff.mp (hnext_spec m hm).1).1
        have hB_m : ghostSupportBound p (nextV m) ≤ B_cut := by
          dsimp [B_cut]; rw [ghostSupportBound_eq, ghostSupportBound_eq]
          exact Nat.mul_le_mul_left _ (by omega : nextV m + 2 ≤ N_cut + 2)
        have hchord := valProfileGapChord hp ha1 ha2 hs val hval_lt_eq htri
          hB_m hk_range hL1 hlo_e hhi_e hlt1.le hlt2.le
        have hd_pos : (0 : ℝ) < ((nextV m - prevV m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < nextV m - prevV m)
        exact (div_le_iff₀ hd_pos).mpr (by linarith)
  have hNP_conv_and_break :
      (∀ m : ℕ, m + 2 ≤ N_cut → 2 * NP_fin (m + 1) ≤ NP_fin m + NP_fin (m + 2)) ∧
      (∀ m : ℕ, 1 ≤ m → m + 1 ≤ N_cut → m ∈ V →
        NP_fin m - NP_fin (m - 1) < NP_fin (m + 1) - NP_fin m) := by
    have haux : ∀ m : ℕ, m + 2 ≤ N_cut →
        (m + 1 ∉ V → 2 * NP_fin (m + 1) = NP_fin m + NP_fin (m + 2)) ∧
        (m + 1 ∈ V → NP_fin (m + 1) - NP_fin m < NP_fin (m + 2) - NP_fin (m + 1)) := by
      intro m hm2
      constructor
      · intro hnot1
        obtain ⟨hlt1, hlt2, _, hf1⟩ := hNP_gap (m + 1) (by omega) hnot1
        have hp_le_m : prevV (m + 1) ≤ m := by
          have : prevV (m + 1) ≠ m + 1 := fun h ↦ hnot1 (h ▸ (hprev_spec (m + 1)).1)
          have := (hprev_spec (m + 1)).2.1
          omega
        have hc_ge_m2 : m + 2 ≤ nextV (m + 1) := by
          have : nextV (m + 1) ≠ m + 1 :=
            fun h ↦ hnot1 (h ▸ (hnext_spec (m + 1) (by omega)).1)
          have := (hnext_spec (m + 1) (by omega)).2.1
          omega
        have hp_eq_m : prevV m = prevV (m + 1) := by
          have hle_m := (hprev_spec m).2.1
          refine le_antisymm ((hprev_spec (m + 1)).2.2 _ (hprev_spec m).1 (by omega))
            ((hprev_spec m).2.2 _ (hprev_spec (m + 1)).1 hp_le_m)
        have hn_eq_m2 : nextV (m + 2) = nextV (m + 1) := by
          have hge_m2 := (hnext_spec (m + 2) hm2).2.1
          refine le_antisymm
            ((hnext_spec (m + 2) hm2).2.2 _ (hnext_spec (m + 1) (by omega)).1 hc_ge_m2)
            ((hnext_spec (m + 1) (by omega)).2.2 _ (hnext_spec (m + 2) hm2).1 (by omega))
        set a := prevV (m + 1)
        set c := nextV (m + 1)
        have hNP_m : NP_fin m = (((c - m : ℕ) : ℝ) * f a + ((m - a : ℕ) : ℝ) * f c) /
            ((c - a : ℕ) : ℝ) := by
          by_cases hmV : m ∈ V
          · have hma : m = a :=
              le_antisymm ((hprev_spec (m + 1)).2.2 m hmV (by omega)) hp_le_m
            rw [hNP_mem m hmV, ← hma]
            have hnz : ((c - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : c - m ≠ 0)
            rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, mul_div_cancel_left₀ _ hnz]
          · have hn_eq_m : nextV m = c := by
              have hge : m + 1 ≤ nextV m := by
                have hne : nextV m ≠ m := fun h ↦ hmV (h ▸ (hnext_spec m (by omega)).1)
                have hle := (hnext_spec m (by omega)).2.1
                omega
              refine le_antisymm ((hnext_spec m (by omega)).2.2 c (hnext_spec (m + 1) (by omega)).1
                (by omega)) ((hnext_spec (m + 1) (by omega)).2.2 _ (hnext_spec m (by omega)).1 hge)
            dsimp [NP_fin]; rw [ite_eq_right hmV, hp_eq_m, hn_eq_m]
        have hNP_m2 : NP_fin (m + 2) = (((c - (m + 2) : ℕ) : ℝ) * f a +
            ((m + 2 - a : ℕ) : ℝ) * f c) / ((c - a : ℕ) : ℝ) := by
          by_cases hm2V : m + 2 ∈ V
          · have hm2c : m + 2 = c :=
              le_antisymm hc_ge_m2 ((hnext_spec (m + 1) (by omega)).2.2 _ hm2V (by omega))
            rw [hNP_mem (m + 2) hm2V, ← hm2c]
            have hnz : ((m + 2 - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + 2 - a ≠ 0)
            rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, mul_div_cancel_left₀ _ hnz]
          · have hp_eq_m2 : prevV (m + 2) = a := by
              have hle : prevV (m + 2) ≤ m + 1 := by
                have hne : prevV (m + 2) ≠ m + 2 := fun h ↦ hm2V (h ▸ (hprev_spec (m + 2)).1)
                have hle' := (hprev_spec (m + 2)).2.1
                omega
              refine le_antisymm ((hprev_spec (m + 1)).2.2 _ (hprev_spec (m + 2)).1 hle)
                ((hprev_spec (m + 2)).2.2 a (hprev_spec (m + 1)).1 (by omega))
            dsimp [NP_fin]; rw [ite_eq_right hm2V, hp_eq_m2, hn_eq_m2]
        rw [hf1, hNP_m, hNP_m2]
        have hnz : ((c - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : c - a ≠ 0)
        field_simp [hnz]
        have hc1 : ((c - m : ℕ) : ℝ) + ((c - (m + 2) : ℕ) : ℝ) =
            2 * ((c - (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (c - m) + (c - (m + 2)) = 2 * (c - (m + 1)))
        have hc2 : ((m - a : ℕ) : ℝ) + ((m + 2 - a : ℕ) : ℝ) =
            2 * ((m + 1 - a : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (m - a) + (m + 2 - a) = 2 * (m + 1 - a))
        have hfa := congrArg (f a * ·) hc1
        have hfc := congrArg (f c * ·) hc2
        rw [mul_add] at hfa hfc
        linarith
      · intro hm1V
        set a := prevV m
        set c := nextV (m + 2)
        have ha_V : a ∈ V := (hprev_spec m).1
        have hc_V : c ∈ V := (hnext_spec (m + 2) hm2).1
        have ha_lt : a < m + 1 := Nat.lt_succ_of_le (hprev_spec m).2.1
        have hc_gt : m + 1 < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 1))
          (hnext_spec (m + 2) hm2).2.1
        have hslope_ac := valProfileSlopeStrict_lt_of_mem hstrict_V₀ ha_V hm1V hc_V ha_lt hc_gt
        have hd_m1_a : (0 : ℝ) < ((m + 1 - a : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < m + 1 - a)
        have hd_c_m1 : (0 : ℝ) < ((c - (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < c - (m + 1))
        have hleft_diff : NP_fin (m + 1) - NP_fin m =
            (f (m + 1) - f a) / ((m + 1 - a : ℕ) : ℝ) := by
          rw [hNP_mem (m + 1) hm1V]
          by_cases hmV : m ∈ V
          · have hma : m = a := (hprev_eq_of_mem m hmV).symm
            have h1 : ((m + 1 - a : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : m + 1 - a = 1)
            rw [h1, div_one, hNP_mem m hmV, hma]
          · have hnext_m : nextV m = m + 1 :=
              le_antisymm ((hnext_spec m (by omega)).2.2 _ hm1V (by omega))
                (by rcases eq_or_lt_of_le (hnext_spec m (by omega)).2.1 with h | h
                    · exact absurd (h ▸ (hnext_spec m (by omega)).1) hmV
                    · exact h)
            dsimp [NP_fin]
            rw [ite_eq_right hmV, hnext_m]
            have hm_eq1 : ((m + 1 - m : ℕ) : ℝ) = 1 := by
              exact_mod_cast (by omega : m + 1 - m = 1)
            have hsum_d : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : m + 1 - a = (m - a) + 1)
            rw [hm_eq1]
            change f (m + 1) - (1 * f a + ((m - a : ℕ) : ℝ) * f (m + 1)) /
                ((m + 1 - a : ℕ) : ℝ) =
              (f (m + 1) - f a) / ((m + 1 - a : ℕ) : ℝ)
            have hsub_num : f (m + 1) * ((m + 1 - a : ℕ) : ℝ) -
                (1 * f a + ((m - a : ℕ) : ℝ) * f (m + 1)) = f (m + 1) - f a := by
              rw [hsum_d]; ring
            rw [eq_div_iff hd_m1_a.ne', sub_mul, div_mul_cancel₀ _ hd_m1_a.ne', hsub_num]
        have hright_diff : NP_fin (m + 2) - NP_fin (m + 1) =
            (f c - f (m + 1)) / ((c - (m + 1) : ℕ) : ℝ) := by
          rw [hNP_mem (m + 1) hm1V]
          by_cases hm2V : m + 2 ∈ V
          · have hm2c : m + 2 = c := (hnext_eq_of_mem (m + 2) hm2V).symm
            have h1 : ((c - (m + 1) : ℕ) : ℝ) = 1 := by
              exact_mod_cast (by omega : c - (m + 1) = 1)
            rw [h1, div_one, hNP_mem (m + 2) hm2V, hm2c]
          · have hprev_m2 : prevV (m + 2) = m + 1 :=
              le_antisymm
                (by rcases eq_or_lt_of_le (hprev_spec (m + 2)).2.1 with h | h
                    · exact absurd (h ▸ (hprev_spec (m + 2)).1) hm2V
                    · omega)
                ((hprev_spec (m + 2)).2.2 _ hm1V (by omega))
            dsimp [NP_fin]
            rw [ite_eq_right hm2V, hprev_m2]
            have hm2_eq1 : ((m + 2 - (m + 1) : ℕ) : ℝ) = 1 := by
              exact_mod_cast (by omega : m + 2 - (m + 1) = 1)
            have hsum_d : ((c - (m + 1) : ℕ) : ℝ) = ((c - (m + 2) : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : c - (m + 1) = (c - (m + 2)) + 1)
            rw [hm2_eq1]
            change (((c - (m + 2) : ℕ) : ℝ) * f (m + 1) + 1 * f c) /
                ((c - (m + 1) : ℕ) : ℝ) - f (m + 1) =
              (f c - f (m + 1)) / ((c - (m + 1) : ℕ) : ℝ)
            have hsub_num : (((c - (m + 2) : ℕ) : ℝ) * f (m + 1) + 1 * f c) -
                f (m + 1) * ((c - (m + 1) : ℕ) : ℝ) = f c - f (m + 1) := by
              rw [hsum_d]; ring
            rw [eq_div_iff hd_c_m1.ne', sub_mul, div_mul_cancel₀ _ hd_c_m1.ne', hsub_num]
        rw [hleft_diff, hright_diff, div_lt_div_iff₀ hd_m1_a hd_c_m1]
        linarith
    refine ⟨fun m hm2 ↦ ?_, fun m hm1 hm1_cut hmV ↦ ?_⟩
    · by_cases hm1V : m + 1 ∈ V
      · linarith [(haux m hm2).2 hm1V]
      · linarith [(haux m hm2).1 hm1V]
    · have haux' := (haux (m - 1) (by omega)).2 (by rwa [show m - 1 + 1 = m by omega])
      rwa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at haux'
  have hNP_le_poly : ∀ m : ℕ, m ≤ N_cut → (NP_fin m : WithTop ℝ) ≤
      padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m)) := by
    intro m hm
    set cm := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m)
    by_cases hcm : cm = 0
    · rw [hcm, AddValuation.map_zero]
      exact le_top
    · have hB_m : ghostSupportBound p m ≤ B_cut := by
        dsimp [B_cut]; rw [ghostSupportBound_eq, ghostSupportBound_eq]
        exact Nat.mul_le_mul_left _ (by omega : m + 2 ≤ N_cut + 2)
      have hsum_cm := padicNormAddVal_eval₂_eq_sum hp2 (by omega) hs w_star hB_m hcm
      have hf_le_cm : f m ≤ (padicNormAddVal p K cm).untop₀ := by
        dsimp [f]
        rw [valProfileSum_eval, hsum_cm.2]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rcases Nat.eq_zero_or_pos (ghostExp p a s m k) with h0 | hpos
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [hval_V₀_eq]
          exact hval_le_w k (hsum_cm.1 k hpos)
      have hne_top : padicNormAddVal p K cm ≠ ⊤ := by
        rw [padicNormAddVal_apply_of_ne_zero hcm]; exact WithTop.coe_ne_top
      rw [← WithTop.coe_untop₀_of_ne_top hne_top, WithTop.coe_le_coe]
      exact (hNP_gap_le_f m hm).trans hf_le_cm
  have hNP_n_eq : padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n)) =
      (NP_fin n : WithTop ℝ) := by
    rw [hNP_mem n hn_mem]
    have hf_n_eq : f n = a_n := by
      dsimp [f, a_n]
      rw [valProfileSum_eval]
      have hB_n : ghostSupportBound p n ≤ B_cut := by
        dsimp [B_cut]
        rw [ghostSupportBound_eq, ghostSupportBound_eq]
        exact Nat.mul_le_mul_left _ (by omega : n + 2 ≤ N_cut + 2)
      have hsum_n := padicNormAddVal_eval₂_eq_sum hp2 (by omega) hs w_star hB_n hgn_ne
      rw [hsum_n.2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases Nat.eq_zero_or_pos (ghostExp p a s n k) with h0 | hpos
      · simp [h0]
      · congr 1
        rw [hval_V₀_eq]
        have hne_wk := hsum_n.1 k hpos
        have hterm_le : (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
            ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤ a_n := by
          have h1 : (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤
              (ghostExp p a s n k : ℝ) * (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
                ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
            have hge1 : (1 : ℝ) ≤ (ghostExp p a s n k : ℝ) := by exact_mod_cast hpos
            have hv_nn : 0 ≤ (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
                ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ :=
              (by positivity : (0 : ℝ) ≤ 1).trans
                (padicNormAddVal_sub_weightPoint_ge_one hp2_ne hw_le _ hne_wk)
            nlinarith
          have hk_B : k ∈ Finset.range B_cut := by
            by_contra hk_not
            have hk_ge : ghostSupportBound p n ≤ k := by
              have : B_cut ≤ k := by simpa [Finset.mem_range] using hk_not
              omega
            exact absurd (ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hk_ge) hpos.ne'
          have h2 : (ghostExp p a s n k : ℝ) * (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤ a_n := by
            dsimp [a_n]
            rw [hsum_n.2]
            refine Finset.single_le_sum
              (f := fun j ↦ (ghostExp p a s n j : ℝ) * (padicNormAddVal p K
                (w_star - algebraMap ℚ_[p] K
                  ((weightPoint p (ghostWeight p a s j : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
              (fun j _ ↦ ?_) hk_B
            rcases Nat.eq_zero_or_pos (ghostExp p a s n j) with hj0 | hjpos
            · simp [hj0]
            · refine mul_nonneg (Nat.cast_nonneg _) ?_
              exact (by positivity : (0 : ℝ) ≤ 1).trans
                (padicNormAddVal_sub_weightPoint_ge_one hp2_ne hw_le _ (hsum_n.1 j hjpos))
          exact h1.trans h2
        dsimp [val]
        rw [ite_eq_right hne_wk]
        exact min_eq_right (hterm_le.trans han_lt_V₀.le)
    rw [hf_n_eq]
    dsimp [a_n]
    exact (WithTop.coe_untop₀_of_ne_top (by
      rw [padicNormAddVal_apply_of_ne_zero hgn_ne]; exact WithTop.coe_ne_top)).symm
  have hdeg_mono : Monotone fun m : ℕ ↦ (ghostCoeffPoly p a s m).natDegree := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    induction m with
    | zero => simp
    | succ r ihr =>
      have hlt := hdeg_strict (Nat.lt_succ_self r)
      dsimp only at hlt
      simp only [Nat.succ_eq_add_one] at *
      omega
  have htail : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℕ), ∀ j : ℕ, N_cut < j →
      NP_fin m ≤ (((j : ℝ) - 1) / 2) := by
    intro m hm j hj
    have hm_le_n1 : m ≤ n + 1 := by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · omega
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · omega
        · rw [Finset.mem_singleton.mp hm'']
    have hm_cut : m ≤ N_cut := by omega
    have hf_le_deg : f m ≤ ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀ := by
      dsimp [f]
      rw [valProfileSum_eval]
      have hB_m : ghostSupportBound p m ≤ B_cut := by
        dsimp [B_cut]; rw [ghostSupportBound_eq, ghostSupportBound_eq]
        exact Nat.mul_le_mul_left _ (by omega : m + 2 ≤ N_cut + 2)
      calc
        ∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ) * valProfileAt val V₀ k
          ≤ ∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ) * V₀ := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [hval_V₀_eq]; exact hval_le_V₀ k
        _ = (∑ k ∈ Finset.range B_cut, (ghostExp p a s m k : ℝ)) * V₀ := by rw [← Finset.sum_mul]
        _ = ((ghostCoeffPoly p a s m).natDegree : ℝ) * V₀ := by
            congr 1
            rw [natDegree_ghostCoeffPoly, Nat.cast_sum]
            refine (Finset.sum_subset (Finset.range_mono hB_m) fun k _ hk_not ↦ ?_).symm
            have hk_ge : ghostSupportBound p m ≤ k := by simpa [Finset.mem_range] using hk_not
            rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hk_ge, Nat.cast_zero]
        _ ≤ ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg_mono hm_le_n1)) (by linarith)
    have hceil_le : ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀ ≤
        (Nat.ceil (max 0 (((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀)) : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    have hj_ge : 2 * (Nat.ceil (max 0
        (((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀)) : ℝ) + 6 ≤ (j : ℝ) := by
      have hnat : 2 * Nat.ceil (max 0
          (((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) * V₀)) + 6 ≤ j := by omega
      exact_mod_cast hnat
    linarith [hNP_gap_le_f m hm_cut]
  exact ⟨N_cut, hn_lt_N, NP_fin, hNP_conv_and_break.1, hNP_le_poly, hNP_n_eq,
    hNP_conv_and_break.2 n hn1 hn1_le_N hn_mem, htail⟩

/-- **Converse ghost polygon vertex characterization** (`LTXZ24` Theorem 5.19(1), Conjunct 2 `←`):
if `‖w_star‖ < 1`, `1 ≤ n`, and `(n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet` for all
`k_bullet : ℕ`, then `IsGhostPolygonVertex p a s w_star n`. -/
theorem isGhostPolygonVertex_of_not_mem_nearSteinberg {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (hnot : ∀ k_bullet : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet) :
    IsGhostPolygonVertex p a s w_star n := by
  have hdeg_strict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  rcases lt_or_ge ((p : ℝ)⁻¹) ‖w_star‖ with hw_halo | hw_le
  · exact isGhostPolygonVertex_halo hp ha1 ha2 hs hw_halo hw hn
  · obtain ⟨N_cut, hn_lt, NP_fin, hconv, hle, hn_eq, hbreak, htail⟩ :=
      valProfile_finite_hull hp ha1 ha2 hs hw_le hn hnot
    have hdeg_quad : ∀ j : ℕ, j * (j - 1) / 2 ≤ (ghostCoeffPoly p a s j).natDegree := by
      have hinc_ge : ∀ m : ℕ,
          (m : ℤ) ≤ ((ghostCoeffPoly p a s (m + 1)).natDegree : ℤ) -
            (ghostCoeffPoly p a s m).natDegree := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          have hlt := hdeg_strict (Nat.lt_succ_self k)
          dsimp only at hlt
          simp only [Nat.succ_eq_add_one] at *
          omega
      intro j
      induction j with
      | zero => simp
      | succ m ih =>
        have hstep := hinc_ge m
        have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
          rcases m with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]
            have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        simp only [Nat.add_sub_cancel]
        rw [htri]
        omega
    exact isGhostPolygonVertex_of_finite_hull (by omega) (by omega) hs hw_le hn hn_lt NP_fin
      hconv hle hn_eq hbreak htail hdeg_quad

end PaperLib.ModularForm.GhostSeries
