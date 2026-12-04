/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Berkovich.Spectrum
public import PaperLib.NumberTheory.ModularForms.GhostSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Berkovich Residue Valuation Fields and Continuity of Fredholm Newton Polygons

This module connects bounded Berkovich spectra (`BerkovichSpectrum A`) over `p`-adic Banach and
seminormed `ℚ_[p]`-algebras with `TauCeti`'s Newton polygon theory (`PowerSeries.newtonPolygon`),
proving continuity of Newton polygon heights and uniform positive slope-gap bounds on compact
Berkovich spaces under standard Lean axioms:

1. **Strict vertex criterion and two-point chord characterization for lower convex envelopes**
   (`PowerSeries.lowerConvexEnvelope_eq_of_unitSlope_lt`,
   `PowerSeries.coe_le_lowerConvexEnvelope_iff_chords`): proves that any strict slope break
   `unitSlope h (n₀ - 1) < unitSlope h n₀` of `h = lowerConvexEnvelope a` forces `h n₀ = a n₀`,
   and characterizes `(r : WithTop ℝ) ≤ lowerConvexEnvelope a n₀` (when `0 < n₀` and `a 0 ≠ ⊤`)
    purely in terms of `a n₀` and two-point chords `(n_-, n_+)` with `n_- < n₀ < n_+`.
2. **`p`-adic additive valuations and residue valuation fields of Berkovich seminorms**
   (`BerkovichSeminorm.padicAddValuation`, `BerkovichSeminorm.ResidueField`,
   `BerkovichSeminorm.residueFieldHom`, `BerkovichSeminorm.norm_residueFieldHom`,
   `BerkovichSeminorm.padicNormAddVal_residueFieldHom`, `BerkovichSpectrum.apply_algebraMap_padic`,
   `BerkovichSpectrum.newtonPolygon`, `BerkovichSpectrum.newtonPolygon_eq_map_residueField`):
   equips `FractionRing (A ⧸ v.toValuation.supp)` with its canonical ultrametric `NormedField`
   structure so `residueFieldHom : A →+* v.ResidueField` satisfies `‖residueFieldHom a‖ = v a`,
   shows every `z : BerkovichSpectrum A` on a `NormedAlgebra ℚ_[p] A` with `[NormOneClass A]` is
   isometric on `ℚ_[p]`, and identifies the fiberwise Newton polygon `z.newtonPolygon p F` with
   the `padicNormAddVal` Newton polygon over `z.toBerkovichSeminorm.ResidueField`.
3. **Continuity of Fredholm Newton polygons and compact slope-gap lower bounds**
   (`BerkovichSpectrum.continuous_newtonPolygon_untop0`,
   `BerkovichSpectrum.exists_pos_le_slope_diff_of_forall_lt`): proves that if `F ∈ A⟦t⟧` has
   constant term `1`, is Fredholm-entire (`∀ r > 0, F.IsRestricted r`), and its coefficients
   `{F.coeff i | n₀ ≤ i ≤ n₁}` generate the unit ideal in `A`, then
   `z ↦ (z.newtonPolygon p F n₀).untop₀` is finite and continuous on `BerkovichSpectrum A`;
   consequently, pointwise strict convexity at `n₀` across `BerkovichSpectrum A` implies a uniform
   positive lower bound `ε > 0` on the slope jump `unitSlope n₀ - unitSlope (n₀ - 1)`.

## Main declarations

* `PowerSeries.lowerConvexEnvelope_eq_of_unitSlope_lt`,
  `PowerSeries.coe_le_lowerConvexEnvelope_iff_chords`.
* `BerkovichSeminorm.padicAddValuation`, `BerkovichSeminorm.ResidueField`,
  `BerkovichSeminorm.residueFieldHom`, `BerkovichSeminorm.norm_residueFieldHom`,
  `BerkovichSeminorm.padicNormAddVal_residueFieldHom`.
* `BerkovichSpectrum.apply_algebraMap_padic`, `BerkovichSpectrum.newtonPolygon`,
  `BerkovichSpectrum.newtonPolygon_eq_map_residueField`,
  `BerkovichSpectrum.continuous_newtonPolygon_untop0`,
  `BerkovichSpectrum.exists_pos_le_slope_diff_of_forall_lt`.
-/

public section

open Filter Topology
open scoped BigOperators NNReal

namespace PowerSeries

open TauCeti

/-- If the lower convex envelope `h = lowerConvexEnvelope a` of an admissible sequence `a` has
finite heights around `n₀ ≥ 1` and a strict slope increase
`unitSlope h (n₀ - 1) < unitSlope h n₀`, then `(n₀, h n₀)` touches the input point `(n₀, a n₀)`
(`h n₀ = a n₀`). -/
theorem lowerConvexEnvelope_eq_of_unitSlope_lt {a : ℕ → WithTop ℝ} (ha : IsAdmissible a)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hprev : lowerConvexEnvelope a (n₀ - 1) ≠ ⊤)
    (hnext : lowerConvexEnvelope a (n₀ + 1) ≠ ⊤)
    (hslope : unitSlope (lowerConvexEnvelope a) (n₀ - 1) <
      unitSlope (lowerConvexEnvelope a) n₀) :
    lowerConvexEnvelope a n₀ = a n₀ := by
  set h := lowerConvexEnvelope a
  have hh_conv : IsConvexSeq h := isConvexSeq_lowerConvexEnvelope a
  have hcur : h n₀ ≠ ⊤ := hh_conv.ne_top_of_le_of_le hprev hnext (by omega) (by omega)
  have hle_an : h n₀ ≤ a n₀ := lowerConvexEnvelope_le ha n₀
  by_contra hne
  have hlt_an : h n₀ < a n₀ := lt_of_le_of_ne hle_an hne
  have hsucc_prev : n₀ - 1 + 1 = n₀ := by omega
  have htwo_lt : 2 * (h n₀).untop₀ < (h (n₀ - 1)).untop₀ + (h (n₀ + 1)).untop₀ := by
    rw [unitSlope_def, unitSlope_def, hsucc_prev] at hslope
    linarith
  let mid : ℝ := ((h (n₀ - 1)).untop₀ + (h (n₀ + 1)).untop₀) / 2
  let y : ℝ := @ite ℝ (a n₀ = ⊤) (Classical.propDecidable _) mid (min (a n₀).untop₀ mid)
  have hy_gt : (h n₀).untop₀ < y := by
    dsimp [y, mid]
    split_ifs with han
    · linarith
    · have han_gt : (h n₀).untop₀ < (a n₀).untop₀ := by
        rw [← WithTop.coe_untop₀_of_ne_top hcur, ← WithTop.coe_untop₀_of_ne_top han,
          WithTop.coe_lt_coe] at hlt_an
        exact hlt_an
      exact lt_min han_gt (by linarith)
  have hy_le_an : (y : WithTop ℝ) ≤ a n₀ := by
    dsimp [y]
    split_ifs with han
    · simp [han]
    · rw [← WithTop.coe_untop₀_of_ne_top han, WithTop.coe_le_coe]
      exact min_le_left _ _
  have hy_le_mid : 2 * y ≤ (h (n₀ - 1)).untop₀ + (h (n₀ + 1)).untop₀ := by
    dsimp [y, mid]
    split_ifs with han
    · linarith
    · have hle : min (a n₀).untop₀ (((h (n₀ - 1)).untop₀ + (h (n₀ + 1)).untop₀) / 2) ≤
          ((h (n₀ - 1)).untop₀ + (h (n₀ + 1)).untop₀) / 2 := min_le_right _ _
      linarith
  let h' : ℕ → WithTop ℝ := fun m ↦ if m = n₀ then (y : WithTop ℝ) else h m
  have h'_ne_top_iff : ∀ m : ℕ, h' m ≠ ⊤ ↔ h m ≠ ⊤ := by
    intro m
    dsimp [h']
    split_ifs with hm
    · subst hm; simp [hcur]
    · rfl
  have h'_conv : IsConvexSeq h' := by
    rw [isConvexSeq_iff_two_mul_le]
    refine ⟨?_, fun m hm0 hm2 ↦ ?_⟩
    · refine ⟨fun i hi k hk j hj ↦ ?_⟩
      rw [Set.mem_ofPred_eq, h'_ne_top_iff] at hi hk ⊢
      exact hh_conv.ne_top_of_le_of_le hi hk hj.1 hj.2
    · have hm0_h : h m ≠ ⊤ := (h'_ne_top_iff m).mp hm0
      have hm2_h : h (m + 2) ≠ ⊤ := (h'_ne_top_iff (m + 2)).mp hm2
      have hbase := (isConvexSeq_iff_two_mul_le.mp hh_conv).2 m hm0_h hm2_h
      by_cases hm1 : m + 1 = n₀
      · have hm_eq : m = n₀ - 1 := by omega
        have hm2_eq : m + 2 = n₀ + 1 := by omega
        have h1 : (h' (m + 1)).untop₀ = y := by simp [h', hm1]
        have h0 : (h' m).untop₀ = (h (n₀ - 1)).untop₀ := by
          dsimp [h']; rw [ite_eq_right (by omega), hm_eq]
        have h2 : (h' (m + 2)).untop₀ = (h (n₀ + 1)).untop₀ := by
          dsimp [h']; rw [ite_eq_right (by omega), hm2_eq]
        rw [h1, h0, h2]
        exact hy_le_mid
      · have h1 : (h' (m + 1)).untop₀ = (h (m + 1)).untop₀ := by
          dsimp [h']; rw [ite_eq_right hm1]
        have h0_ge : (h m).untop₀ ≤ (h' m).untop₀ := by
          dsimp [h']
          split_ifs with h_eq
          · subst h_eq; simp [hy_gt.le]
          · rfl
        have h2_ge : (h (m + 2)).untop₀ ≤ (h' (m + 2)).untop₀ := by
          dsimp [h']
          split_ifs with h_eq
          · rw [h_eq] at hbase ⊢; simp [hy_gt.le]
          · rfl
        linarith
  have h'_le_a : h' ≤ a := by
    intro m
    dsimp [h']
    split_ifs with hm
    · subst hm; exact hy_le_an
    · exact lowerConvexEnvelope_le ha m
  have h'_le_h : h' n₀ ≤ h n₀ := le_lowerConvexEnvelope h'_conv h'_le_a n₀
  have hy_le : y ≤ (h n₀).untop₀ := by
    dsimp [h'] at h'_le_h
    rw [ite_eq_left rfl, ← WithTop.coe_untop₀_of_ne_top hcur, WithTop.coe_le_coe] at h'_le_h
    exact h'_le_h
  linarith

/-- Two-point chord characterization of `lowerConvexEnvelope a n₀` at `n₀ ≥ 1` for an admissible
sequence `a` with `a 0 ≠ ⊤`: a real height `r` satisfies
`(r : WithTop ℝ) ≤ lowerConvexEnvelope a n₀` if and only if `(r : WithTop ℝ) ≤ a n₀` and `r` lies
on or below every chord joining `(n_-, a n_-)` and `(n_+, a n_+)` across `n_- < n₀ < n_+`. -/
theorem coe_le_lowerConvexEnvelope_iff_chords {a : ℕ → WithTop ℝ} (ha : IsAdmissible a)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (ha0 : a 0 ≠ ⊤) (r : ℝ) :
    (r : WithTop ℝ) ≤ lowerConvexEnvelope a n₀ ↔
      (r : WithTop ℝ) ≤ a n₀ ∧
        ∀ n_minus n_plus : ℕ, n_minus < n₀ → n₀ < n_plus →
          a n_minus ≠ ⊤ → a n_plus ≠ ⊤ →
          r ≤ (((n₀ - n_minus : ℕ) : ℝ) * (a n_plus).untop₀ +
                ((n_plus - n₀ : ℕ) : ℝ) * (a n_minus).untop₀) /
              ((n_plus - n_minus : ℕ) : ℝ) := by
  classical
  constructor
  · intro hr
    have hh_conv : IsConvexSeq (lowerConvexEnvelope a) := isConvexSeq_lowerConvexEnvelope a
    have hh_le : lowerConvexEnvelope a ≤ a := lowerConvexEnvelope_le ha
    refine ⟨hr.trans (hh_le n₀), fun n_minus n_plus hlt1 hlt2 hm_ne hp_ne ↦ ?_⟩
    have hhm_ne : lowerConvexEnvelope a n_minus ≠ ⊤ := ne_top_of_le_ne_top hm_ne (hh_le n_minus)
    have hhp_ne : lowerConvexEnvelope a n_plus ≠ ⊤ := ne_top_of_le_ne_top hp_ne (hh_le n_plus)
    have hh_ne : lowerConvexEnvelope a n₀ ≠ ⊤ :=
      hh_conv.ne_top_of_le_of_le hhm_ne hhp_ne hlt1.le hlt2.le
    set hm_r := (lowerConvexEnvelope a n_minus).untop₀
    set h0_r := (lowerConvexEnvelope a n₀).untop₀
    set hp_r := (lowerConvexEnvelope a n_plus).untop₀
    have hr_le_h0 : r ≤ h0_r := by
      rw [← WithTop.coe_untop₀_of_ne_top hh_ne, WithTop.coe_le_coe] at hr
      exact hr
    have hhm_le : hm_r ≤ (a n_minus).untop₀ := WithTop.untop₀_le_untop₀ hm_ne (hh_le n_minus)
    have hhp_le : hp_r ≤ (a n_plus).untop₀ := WithTop.untop₀_le_untop₀ hp_ne (hh_le n_plus)
    have hedge_ne : lowerConvexEnvelope a (n₀ - 1 + 1) ≠ ⊤ := by
      have hsub1 : n₀ - 1 + 1 = n₀ := by omega
      rwa [hsub1]
    have hedge_prev : lowerConvexEnvelope a (n₀ - 1) ≠ ⊤ :=
      hh_conv.ne_top_of_le_of_le hhm_ne hh_ne (by omega) (by omega)
    have hsec1 := hh_conv.sub_le_mul_slope hhm_ne hedge_ne hlt1.le (by omega)
    have hsec2 := hh_conv.mul_slope_le_sub hhp_ne hedge_prev hlt2.le (by omega)
    set s := unitSlope (lowerConvexEnvelope a) (n₀ - 1)
    set d1 : ℝ := ((n₀ - n_minus : ℕ) : ℝ)
    set d2 : ℝ := ((n_plus - n₀ : ℕ) : ℝ)
    have hd1_pos : 0 < d1 := by dsimp [d1]; exact_mod_cast Nat.sub_pos_of_lt hlt1
    have hd2_pos : 0 < d2 := by dsimp [d2]; exact_mod_cast Nat.sub_pos_of_lt hlt2
    have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) = d1 + d2 := by
      dsimp [d1, d2]
      exact_mod_cast (by omega : n_plus - n_minus = (n₀ - n_minus) + (n_plus - n₀))
    have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by linarith
    rw [le_div_iff₀ hd_pos, hd_sum]
    have hcomb : (d1 + d2) * h0_r ≤ d1 * hp_r + d2 * hm_r := by
      have h1 : d2 * (h0_r - hm_r) ≤ d2 * (d1 * s) :=
        mul_le_mul_of_nonneg_left hsec1 hd2_pos.le
      have h2 : d1 * (d2 * s) ≤ d1 * (hp_r - h0_r) :=
        mul_le_mul_of_nonneg_left hsec2 hd1_pos.le
      linarith
    have hmono : d1 * hp_r + d2 * hm_r ≤
        d1 * (a n_plus).untop₀ + d2 * (a n_minus).untop₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hhp_le hd1_pos.le)
        (mul_le_mul_of_nonneg_left hhm_le hd2_pos.le)
    nlinarith
  · rintro ⟨hr_n0, hchords⟩
    let S_left : Finset ℕ := (Finset.range n₀).filter fun i ↦ a i ≠ ⊤
    have h0_mem : 0 ∈ S_left := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn₀, ha0⟩
    let slopeLeft : ℕ → ℝ := fun i ↦ (r - (a i).untop₀) / ((n₀ - i : ℕ) : ℝ)
    let σ : ℝ := S_left.sup' ⟨0, h0_mem⟩ slopeLeft
    obtain ⟨i_star, hi_star_mem, hσ_eq⟩ : ∃ i_star ∈ S_left, σ = slopeLeft i_star :=
      Finset.exists_mem_eq_sup' ⟨0, h0_mem⟩ slopeLeft
    obtain ⟨hi_star_lt, hai_star_ne⟩ :=
      (Finset.mem_filter.mp hi_star_mem).imp Finset.mem_range.mp id
    let L : ℕ → WithTop ℝ := fun n ↦ (((r - σ * (n₀ : ℝ)) + σ * (n : ℝ) : ℝ) : WithTop ℝ)
    have hL_conv : IsConvexSeq L := isConvexSeq_affine (r - σ * (n₀ : ℝ)) σ
    have hL_le : L ≤ a := by
      intro n
      by_cases han : a n = ⊤
      · simp [han]
      · rcases lt_trichotomy n n₀ with hlt | rfl | hgt
        · have hn_mem : n ∈ S_left := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, han⟩
          have hle_σ : slopeLeft n ≤ σ := Finset.le_sup' slopeLeft hn_mem
          have hd_pos : 0 < ((n₀ - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
          have hd_eq : ((n₀ - n : ℕ) : ℝ) = (n₀ : ℝ) - (n : ℝ) := by
            rw [Nat.cast_sub hlt.le]
          dsimp [slopeLeft] at hle_σ
          rw [div_le_iff₀ hd_pos, hd_eq] at hle_σ
          change (((r - σ * (n₀ : ℝ)) + σ * (n : ℝ) : ℝ) : WithTop ℝ) ≤ a n
          rw [← WithTop.coe_untop₀_of_ne_top han, WithTop.coe_le_coe]
          linarith
        · change (((r - σ * (n : ℝ)) + σ * (n : ℝ) : ℝ) : WithTop ℝ) ≤ a n
          have h0 : (r - σ * (n : ℝ)) + σ * (n : ℝ) = r := by ring
          rw [h0]
          exact hr_n0
        · have hchord := hchords i_star n hi_star_lt hgt hai_star_ne han
          set d1 : ℝ := ((n₀ - i_star : ℕ) : ℝ)
          set d2 : ℝ := ((n - n₀ : ℕ) : ℝ)
          have hd1_pos : 0 < d1 := by dsimp [d1]; exact_mod_cast Nat.sub_pos_of_lt hi_star_lt
          have hd2_pos : 0 < d2 := by dsimp [d2]; exact_mod_cast Nat.sub_pos_of_lt hgt
          have hd_sum : ((n - i_star : ℕ) : ℝ) = d1 + d2 := by
            dsimp [d1, d2]
            exact_mod_cast (by omega : n - i_star = (n₀ - i_star) + (n - n₀))
          rw [le_div_iff₀ (by linarith), hd_sum] at hchord
          have hσ_d1 : σ * d1 = r - (a i_star).untop₀ := by
            rw [hσ_eq]
            dsimp [slopeLeft, d1]
            exact div_mul_cancel₀ _ hd1_pos.ne'
          have hd2_eq : d2 = (n : ℝ) - (n₀ : ℝ) := by
            dsimp [d2]
            rw [Nat.cast_sub hgt.le]
          have hineq : r + σ * d2 ≤ (a n).untop₀ := by
            have hmul : d1 * (r + σ * d2) = d1 * r + d2 * (σ * d1) := by ring
            nlinarith
          rw [hd2_eq] at hineq
          change (((r - σ * (n₀ : ℝ)) + σ * (n : ℝ) : ℝ) : WithTop ℝ) ≤ a n
          rw [← WithTop.coe_untop₀_of_ne_top han, WithTop.coe_le_coe]
          linarith
    have hle_env : (((r - σ * (n₀ : ℝ)) + σ * (n₀ : ℝ) : ℝ) : WithTop ℝ) ≤
        lowerConvexEnvelope a n₀ :=
      le_lowerConvexEnvelope hL_conv hL_le n₀
    have h0 : (r - σ * (n₀ : ℝ)) + σ * (n₀ : ℝ) = r := by ring
    rwa [h0] at hle_env

end PowerSeries

namespace BerkovichSeminorm

section PadicValuationAndResidueField

/-- Normalized base-`p` additive real valuation `AddValuation R (WithTop ℝ)` attached to any
Berkovich multiplicative seminorm `v : BerkovichSeminorm R`, mapping `r ↦ ⊤` when `v r = 0` and
`r ↦ -log (v r) / log p` when `v r ≠ 0`. -/
noncomputable def padicAddValuation {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (v : BerkovichSeminorm R) : AddValuation R (WithTop ℝ) :=
  AddValuation.of
    (fun x : R ↦
      @ite (WithTop ℝ) (v x = 0) (Classical.propDecidable _) ⊤
        ((-Real.log (v x) / Real.log (p : ℝ)) : ℝ))
    (by simp)
    (by simp)
    (fun x y ↦ by
      classical
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      by_cases hx : v x = 0
      · by_cases hy : v y = 0
        · have hxy0 : v (x + y) = 0 :=
            le_antisymm ((v.map_add_le_max x y).trans (by simp [hx, hy])) (v.apply_nonneg _)
          simp [hx, hy, hxy0]
        · by_cases hxy : v (x + y) = 0
          · simp [hx, hy, hxy]
          · simp only [hx, hy, hxy, ↓reduceIte, top_inf_eq, WithTop.coe_le_coe]
            have hle : v (x + y) ≤ v y :=
              (v.map_add_le_max x y).trans (by simp [hx, v.apply_nonneg y])
            have hpos : 0 < v (x + y) := lt_of_le_of_ne (v.apply_nonneg _) (Ne.symm hxy)
            exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos hle)) hlogp.le
      · by_cases hy : v y = 0
        · by_cases hxy : v (x + y) = 0
          · simp [hx, hy, hxy]
          · simp only [hx, hy, hxy, ↓reduceIte, inf_top_eq, WithTop.coe_le_coe]
            have hle : v (x + y) ≤ v x :=
              (v.map_add_le_max x y).trans (by simp [hy, v.apply_nonneg x])
            have hpos : 0 < v (x + y) := lt_of_le_of_ne (v.apply_nonneg _) (Ne.symm hxy)
            exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos hle)) hlogp.le
        · by_cases hxy : v (x + y) = 0
          · simp [hx, hy, hxy]
          · simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
            have hxy_pos : 0 < v (x + y) := lt_of_le_of_ne (v.apply_nonneg _) (Ne.symm hxy)
            have hlog_le : Real.log (v (x + y)) ≤ Real.log (max (v x) (v y)) :=
              Real.log_le_log hxy_pos (v.map_add_le_max x y)
            rcases le_total (v x) (v y) with hle | hle
            · rw [max_eq_right hle] at hlog_le
              exact (min_le_right _ _).trans
                (div_le_div_of_nonneg_right (neg_le_neg hlog_le) hlogp.le)
            · rw [max_eq_left hle] at hlog_le
              exact (min_le_left _ _).trans
                (div_le_div_of_nonneg_right (neg_le_neg hlog_le) hlogp.le))
    (fun x y ↦ by
      classical
      by_cases hx : v x = 0
      · have hxy : v (x * y) = 0 := by rw [map_mul, hx, zero_mul]
        simp [hx, hxy]
      · by_cases hy : v y = 0
        · have hxy : v (x * y) = 0 := by rw [map_mul, hy, mul_zero]
          simp [hy, hxy]
        · have hmul_ne : v x * v y ≠ 0 := mul_ne_zero hx hy
          have hx_pos : 0 < v x := lt_of_le_of_ne (v.apply_nonneg x) (Ne.symm hx)
          have hy_pos : 0 < v y := lt_of_le_of_ne (v.apply_nonneg y) (Ne.symm hy)
          simp only [hx, hy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_inj, map_mul,
            hmul_ne, Real.log_mul hx_pos.ne' hy_pos.ne']
          ring)

@[simp]
theorem padicAddValuation_apply_of_eq_zero {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (v : BerkovichSeminorm R) {x : R} (hx : v x = 0) :
    v.padicAddValuation p x = ⊤ := by
  classical
  simp [padicAddValuation, hx]

@[simp]
theorem padicAddValuation_apply_of_ne_zero {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (v : BerkovichSeminorm R) {x : R} (hx : v x ≠ 0) :
    v.padicAddValuation p x = ((-Real.log (v x) / Real.log (p : ℝ)) : ℝ) := by
  classical
  simp [padicAddValuation, hx]

theorem padicAddValuation_eq_top_iff {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (v : BerkovichSeminorm R) (x : R) :
    v.padicAddValuation p x = ⊤ ↔ v x = 0 := by
  by_cases hx : v x = 0
  · simp [hx]
  · simp [hx]

section ResidueField
variable {A : Type*} [CommRing A]

instance isPrime_supp_toValuation (v : BerkovichSeminorm A) :
    v.toValuation.supp.IsPrime := by
  rw [v.supp_toValuation]
  exact v.isPrime_supp

/-- Algebraic residue field `Frac(A ⧸ supp v)` of a Berkovich multiplicative seminorm `v` on a
commutative ring `A`, carrying the induced ultrametric `NormedField` structure. -/
def ResidueField (v : BerkovichSeminorm A) : Type _ :=
  FractionRing (A ⧸ v.toValuation.supp)

noncomputable instance instFieldResidueField (v : BerkovichSeminorm A) :
    Field v.ResidueField :=
  inferInstanceAs (Field (FractionRing (A ⧸ v.toValuation.supp)))

theorem nonZeroDivisors_le_supp_primeCompl (v : BerkovichSeminorm A) :
    nonZeroDivisors (A ⧸ v.toValuation.supp) ≤
      (v.toValuation.onQuot (le_refl v.toValuation.supp)).supp.primeCompl := by
  intro x hx hmem
  simp only [Valuation.supp_quot_supp, Ideal.zero_eq_bot] at hmem
  exact nonZeroDivisors.ne_zero hx hmem

/-- Valuation on `v.ResidueField` extending `v.toValuation` across `A ⧸ supp v`. -/
noncomputable def residueFieldValuation (v : BerkovichSeminorm A) :
    Valuation v.ResidueField ℝ≥0 :=
  (v.toValuation.onQuot (le_refl v.toValuation.supp)).extendToLocalization
    (nonZeroDivisors_le_supp_primeCompl v) (FractionRing (A ⧸ v.toValuation.supp))

/-- Real-valued absolute value on `v.ResidueField` induced by `v`. -/
noncomputable def residueFieldAbsVal (v : BerkovichSeminorm A) :
    AbsoluteValue v.ResidueField ℝ :=
  let w := residueFieldValuation v
  { toFun := fun x ↦ (w x : ℝ)
    map_mul' := fun x y ↦ by exact_mod_cast w.map_mul x y
    nonneg' := fun x ↦ (w x).2
    eq_zero' := fun x ↦ by
      constructor
      · intro h0
        have hw0 : w x = 0 := NNReal.coe_eq_zero.mp h0
        by_contra hx
        have h1 : w x * w x⁻¹ = 1 := by
          rw [← w.map_mul, mul_inv_cancel₀ hx, w.map_one]
        simp [hw0] at h1
      · rintro rfl
        simp
    add_le' := fun x y ↦ by
      have hmax : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y : ℝ) := by
        exact_mod_cast w.map_add x y
      exact hmax.trans (max_le_add_of_nonneg (w x).2 (w y).2) }

noncomputable instance instNormedFieldResidueField (v : BerkovichSeminorm A) :
    NormedField v.ResidueField :=
  (residueFieldAbsVal v).toNormedField

instance instIsUltrametricDistResidueField (v : BerkovichSeminorm A) :
    IsUltrametricDist v.ResidueField := by
  refine ⟨fun x y z ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  change (residueFieldValuation v (x - z) : ℝ) ≤
    max (residueFieldValuation v (x - y) : ℝ) (residueFieldValuation v (y - z) : ℝ)
  have hsub : x - z = (x - y) + (y - z) := by ring
  rw [hsub]
  exact_mod_cast (residueFieldValuation v).map_add (x - y) (y - z)

/-- Canonical ring homomorphism `A →+* v.ResidueField` into the valued residue field of `v`. -/
noncomputable def residueFieldHom (v : BerkovichSeminorm A) : A →+* v.ResidueField :=
  let f : A →+* FractionRing (A ⧸ v.toValuation.supp) :=
    (algebraMap (A ⧸ v.toValuation.supp) (FractionRing (A ⧸ v.toValuation.supp))).comp
      (Ideal.Quotient.mk v.toValuation.supp)
  { toFun := fun a ↦ (f a : v.ResidueField)
    map_one' := f.map_one
    map_mul' := f.map_mul
    map_zero' := f.map_zero
    map_add' := f.map_add }

/-- The canonical map `v.residueFieldHom : A →+* v.ResidueField` recovers `v` via the residue
field norm: `‖v.residueFieldHom a‖ = v a`. -/
@[simp]
theorem norm_residueFieldHom (v : BerkovichSeminorm A) (a : A) :
    ‖v.residueFieldHom a‖ = v a := by
  have h : ((v.toValuation.onQuot (le_refl v.toValuation.supp)).extendToLocalization
      (nonZeroDivisors_le_supp_primeCompl v) (FractionRing (A ⧸ v.toValuation.supp))
      (algebraMap (A ⧸ v.toValuation.supp) (FractionRing (A ⧸ v.toValuation.supp))
        (Ideal.Quotient.mk v.toValuation.supp a)) : ℝ) = v a := by
    rw [Valuation.extendToLocalization_apply_map_apply]
    rfl
  exact h

/-- Compatibility between `ModularForm.GhostSeries.padicNormAddVal` on `v.ResidueField` and
`v.padicAddValuation p` on `A`. -/
@[simp]
theorem padicNormAddVal_residueFieldHom (p : ℕ) [Fact p.Prime] (v : BerkovichSeminorm A) (a : A) :
    ModularForm.GhostSeries.padicNormAddVal p v.ResidueField (v.residueFieldHom a) =
      v.padicAddValuation p a := by
  by_cases ha : v a = 0
  · have h0 : v.residueFieldHom a = 0 :=
      norm_eq_zero.mp (by rw [norm_residueFieldHom, ha])
    rw [h0, AddValuation.map_zero, padicAddValuation_apply_of_eq_zero p v ha]
  · have hne : v.residueFieldHom a ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_residueFieldHom, norm_zero] at this
      exact ha this
    rw [ModularForm.GhostSeries.padicNormAddVal_apply_of_ne_zero hne, norm_residueFieldHom,
      padicAddValuation_apply_of_ne_zero p v ha]

end ResidueField

end PadicValuationAndResidueField

end BerkovichSeminorm

namespace BerkovichSpectrum

section PadicIsometryAndResidue

/-- Every point `z : BerkovichSpectrum A` of a seminormed `ℚ_[p]`-algebra with `‖1‖ = 1` restricts
isometrically to `ℚ_[p]`: `z (algebraMap ℚ_[p] A c) = ‖c‖` for all `c ∈ ℚ_[p]`. -/
@[simp]
theorem apply_algebraMap_padic {p : ℕ} [Fact p.Prime] {A : Type*} [SeminormedCommRing A]
    [NormOneClass A] [NormedAlgebra ℚ_[p] A] (z : BerkovichSpectrum A) (c : ℚ_[p]) :
    z (algebraMap ℚ_[p] A c) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hle1 : z (algebraMap ℚ_[p] A c) ≤ ‖c‖ := by
      refine (z.le_norm (algebraMap ℚ_[p] A c)).trans ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact (norm_smul_le c (1 : A)).trans_eq (by rw [norm_one, mul_one])
    have hle2 : z (algebraMap ℚ_[p] A c⁻¹) ≤ ‖c‖⁻¹ := by
      refine (z.le_norm (algebraMap ℚ_[p] A c⁻¹)).trans ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact (norm_smul_le c⁻¹ (1 : A)).trans_eq (by rw [norm_one, mul_one, norm_inv])
    have hprod : z (algebraMap ℚ_[p] A c) * z (algebraMap ℚ_[p] A c⁻¹) = 1 := by
      change z.toBerkovichSeminorm (algebraMap ℚ_[p] A c) *
        z.toBerkovichSeminorm (algebraMap ℚ_[p] A c⁻¹) = 1
      rw [← map_mul z.toBerkovichSeminorm, ← map_mul (algebraMap ℚ_[p] A),
        mul_inv_cancel₀ hc, map_one, map_one]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    by_contra hne
    have hlt : z (algebraMap ℚ_[p] A c) < ‖c‖ := lt_of_le_of_ne hle1 hne
    have hnonneg2 : 0 ≤ z (algebraMap ℚ_[p] A c⁻¹) :=
      z.toBerkovichSeminorm.apply_nonneg _
    rcases eq_or_lt_of_le hnonneg2 with h0 | hpos2
    · rw [← h0, mul_zero] at hprod
      norm_num at hprod
    · have hlt_prod : z (algebraMap ℚ_[p] A c) * z (algebraMap ℚ_[p] A c⁻¹) < ‖c‖ * ‖c‖⁻¹ := by
        calc
          z (algebraMap ℚ_[p] A c) * z (algebraMap ℚ_[p] A c⁻¹)
            < ‖c‖ * z (algebraMap ℚ_[p] A c⁻¹) := mul_lt_mul_of_pos_right hlt hpos2
          _ ≤ ‖c‖ * ‖c‖⁻¹ := mul_le_mul_of_nonneg_left hle2 hc_pos.le
      rw [hprod, mul_inv_cancel₀ hc_pos.ne'] at hlt_prod
      exact lt_irrefl 1 hlt_prod

noncomputable instance instNormedAlgebraPadicResidueField {p : ℕ} [Fact p.Prime] {A : Type*}
    [SeminormedCommRing A] [NormOneClass A] [NormedAlgebra ℚ_[p] A] (z : BerkovichSpectrum A) :
    NormedAlgebra ℚ_[p] z.toBerkovichSeminorm.ResidueField :=
  let φ : ℚ_[p] →+* z.toBerkovichSeminorm.ResidueField :=
    z.toBerkovichSeminorm.residueFieldHom.comp (algebraMap ℚ_[p] A)
  { toAlgebra := φ.toAlgebra
    norm_smul_le := fun c x ↦ by
      change ‖φ c * x‖ ≤ ‖c‖ * ‖x‖
      rw [norm_mul]
      have hφ : ‖φ c‖ = ‖c‖ := by
        dsimp [φ]
        rw [BerkovichSeminorm.norm_residueFieldHom]
        exact z.apply_algebraMap_padic c
      rw [hφ] }

theorem algebraMap_padic_residueField_eq {p : ℕ} [Fact p.Prime] {A : Type*}
    [SeminormedCommRing A] [NormOneClass A] [NormedAlgebra ℚ_[p] A] (z : BerkovichSpectrum A)
    (c : ℚ_[p]) :
    algebraMap ℚ_[p] z.toBerkovichSeminorm.ResidueField c =
      z.toBerkovichSeminorm.residueFieldHom (algebraMap ℚ_[p] A c) := by
  rfl

/-- Fiberwise Newton polygon `NP(F(z, -))` of `F ∈ A⟦t⟧` at a Berkovich point
`z : BerkovichSpectrum A` with respect to `z.toBerkovichSeminorm.padicAddValuation p`. -/
noncomputable def newtonPolygon {A : Type*} [SeminormedRing A] (p : ℕ) [Fact p.Prime]
    (z : BerkovichSpectrum A) (F : PowerSeries A) : ℕ → WithTop ℝ :=
  F.newtonPolygon (z.toBerkovichSeminorm.padicAddValuation p)

theorem newtonPolygon_def {A : Type*} [SeminormedRing A] (p : ℕ) [Fact p.Prime]
    (z : BerkovichSpectrum A) (F : PowerSeries A) :
    z.newtonPolygon p F = F.newtonPolygon (z.toBerkovichSeminorm.padicAddValuation p) := by
  rfl

/-- Fiberwise Newton polygon invariance under passing to the residue valuation field
`z.toBerkovichSeminorm.ResidueField`. -/
theorem newtonPolygon_eq_map_residueField {A : Type*} [SeminormedCommRing A] (p : ℕ) [Fact p.Prime]
    (z : BerkovichSpectrum A) (F : PowerSeries A) :
    z.newtonPolygon p F =
      (PowerSeries.map z.toBerkovichSeminorm.residueFieldHom F).newtonPolygon
        (ModularForm.GhostSeries.padicNormAddVal p z.toBerkovichSeminorm.ResidueField) := by
  symm
  exact PowerSeries.newtonPolygon_map F (z.toBerkovichSeminorm.padicAddValuation p)
    z.toBerkovichSeminorm.residueFieldHom
    (BerkovichSeminorm.padicNormAddVal_residueFieldHom p z.toBerkovichSeminorm)

end PadicIsometryAndResidue

section ContinuityAndCompactness

private noncomputable def cappedPadicVal {A : Type*} [SeminormedRing A] (p : ℕ) (C : ℝ)
    (z : BerkovichSpectrum A) (a : A) : ℝ :=
  -Real.log (max ((p : ℝ) ^ (-C)) (z a)) / Real.log (p : ℝ)

private lemma continuous_cappedPadicVal {A : Type*} [SeminormedRing A] (p : ℕ) [Fact p.Prime]
    (C : ℝ) (a : A) : Continuous (fun z : BerkovichSpectrum A ↦ cappedPadicVal p C z a) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc_pos : 0 < (p : ℝ) ^ (-C) := Real.rpow_pos_of_pos hp0 (-C)
  have hmax_cont : Continuous (fun z : BerkovichSpectrum A ↦ max ((p : ℝ) ^ (-C)) (z a)) :=
    continuous_const.max (continuous_eval a)
  have hmax_ne : ∀ z : BerkovichSpectrum A, max ((p : ℝ) ^ (-C)) (z a) ≠ 0 :=
    fun z ↦ (hc_pos.trans_le (le_max_left _ _)).ne'
  exact (hmax_cont.log hmax_ne).neg.div_const _

private lemma cappedPadicVal_le_padicAddValuation {A : Type*} [SeminormedRing A] (p : ℕ)
    [Fact p.Prime] (C : ℝ) (z : BerkovichSpectrum A) (a : A) :
    (cappedPadicVal p C z a : WithTop ℝ) ≤ z.toBerkovichSeminorm.padicAddValuation p a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  by_cases ha : z a = 0
  · simp [ha]
  · rw [BerkovichSeminorm.padicAddValuation_apply_of_ne_zero p z.toBerkovichSeminorm ha,
      WithTop.coe_le_coe]
    unfold cappedPadicVal
    have hza_pos : 0 < z a :=
      lt_of_le_of_ne (z.toBerkovichSeminorm.apply_nonneg a) (Ne.symm ha)
    have hle : Real.log (z a) ≤ Real.log (max ((p : ℝ) ^ (-C)) (z a)) :=
      Real.log_le_log hza_pos (le_max_right _ _)
    exact div_le_div_of_nonneg_right (neg_le_neg hle) hlogp.le

private lemma cappedPadicVal_eq_or_eq_cap {A : Type*} [SeminormedRing A] (p : ℕ) [Fact p.Prime]
    (C : ℝ) (z : BerkovichSpectrum A) (a : A) :
    (z.toBerkovichSeminorm.padicAddValuation p a ≠ ⊤ ∧
      cappedPadicVal p C z a = (z.toBerkovichSeminorm.padicAddValuation p a).untop₀) ∨
      cappedPadicVal p C z a = C := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  rcases le_total ((p : ℝ) ^ (-C)) (z a) with hge | hle
  · left
    have hza_pos : 0 < z a := (Real.rpow_pos_of_pos hp0 (-C)).trans_le hge
    have hza_ne : z a ≠ 0 := hza_pos.ne'
    refine ⟨(BerkovichSeminorm.padicAddValuation_eq_top_iff p _ a).not.mpr hza_ne, ?_⟩
    unfold cappedPadicVal
    rw [max_eq_right hge,
      BerkovichSeminorm.padicAddValuation_apply_of_ne_zero p z.toBerkovichSeminorm hza_ne,
      WithTop.untop₀_coe]
    rfl
  · right
    unfold cappedPadicVal
    rw [max_eq_left hle, Real.log_rpow hp0]
    field_simp [hlogp]

/-- **Continuity of Fredholm Newton polygons on `BerkovichSpectrum A`** (`L:continuity of NP`):
let `A` be a normed commutative ring, `p` a prime, and `F ∈ A⟦t⟧` a power series
such that:
1. `F.constantCoeff = 1`;
2. `F` is Fredholm-entire over `A` (`∀ r > 0, F.IsRestricted r`);
3. for a given `n₀ ≥ 1`, there exist `n₁ ≥ n₀` and `h : ℕ → A` with
   `∑ i ∈ Finset.Icc n₀ n₁, F.coeff i * h i = 1` (no common zero of `{F.coeff i | i ≥ n₀}`).

Then for every `z : BerkovichSpectrum A`, `z.newtonPolygon p F n₀ ≠ ⊤`, and the real height
`z ↦ (z.newtonPolygon p F n₀).untop₀` is continuous on `BerkovichSpectrum A`. -/
theorem continuous_newtonPolygon_untop0 {A : Type*} [NormedCommRing A]
    (p : ℕ) [Fact p.Prime] {F : PowerSeries A}
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hF_entire : ∀ r : ℝ, 0 < r → F.IsRestricted r)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {n₁ : ℕ} (hn₁ : n₀ ≤ n₁) {h : ℕ → A}
    (hunit : ∑ i ∈ Finset.Icc n₀ n₁, F.coeff i * h i = 1) :
    (∀ z : BerkovichSpectrum A, z.newtonPolygon p F n₀ ≠ ⊤) ∧
      Continuous (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F n₀).untop₀) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hF_coeff0 : F.coeff 0 = 1 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  -- 1. Uniform upper norm bound `‖F.coeff n‖ ≤ p ^ B` (`B ≥ 0`) from `F.IsRestricted 1`.
  obtain ⟨A_norm, hA_nonneg, hA_bound⟩ :=
    (hF_entire 1 zero_lt_one).exists_nonneg_norm_coeff_mul_pow_le
  let B : ℝ := max 0 (Real.log (max 1 A_norm) / Real.log (p : ℝ))
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  have hnorm_coeff_le_pB : ∀ n : ℕ, ‖F.coeff n‖ ≤ (p : ℝ) ^ B := by
    intro n
    have hn1 : ‖F.coeff n‖ ≤ max 1 A_norm := by
      have h := hA_bound n
      rw [abs_of_pos zero_lt_one, one_pow, mul_one] at h
      exact h.trans (le_max_right _ _)
    have hmax_pos : 0 < max 1 A_norm := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog_le : Real.log (max 1 A_norm) / Real.log (p : ℝ) ≤ B := le_max_right _ _
    calc
      ‖F.coeff n‖ ≤ max 1 A_norm := hn1
      _ = (p : ℝ) ^ (Real.log (max 1 A_norm) / Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp.ne', Real.exp_log hmax_pos]
      _ ≤ (p : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hp1.le hlog_le
  have hv_ge_negB : ∀ (z : BerkovichSpectrum A) (n : ℕ), z (F.coeff n) ≠ 0 →
      -B ≤ (z.toBerkovichSeminorm.padicAddValuation p (F.coeff n)).untop₀ := by
    intro z n hzn
    rw [BerkovichSeminorm.padicAddValuation_apply_of_ne_zero p z.toBerkovichSeminorm hzn,
      WithTop.untop₀_coe, le_div_iff₀ hlogp]
    have hpos : 0 < z (F.coeff n) :=
      lt_of_le_of_ne (z.toBerkovichSeminorm.apply_nonneg _) (Ne.symm hzn)
    have hle : z (F.coeff n) ≤ (p : ℝ) ^ B :=
      (z.le_norm (F.coeff n)).trans (hnorm_coeff_le_pB n)
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_rpow hp0] at hlog
    change Real.log (z.toBerkovichSeminorm (F.coeff n)) ≤ B * Real.log (p : ℝ) at hlog
    linarith
  -- 2. Bezout bound `M ≥ 1` so `‖h i‖ ≤ p ^ M` for `n₀ ≤ i ≤ n₁`.
  let H_sup : ℝ := (Finset.Icc n₀ n₁).sup' (Finset.nonempty_Icc.mpr hn₁) fun i ↦ max 1 ‖h i‖
  let M : ℝ := max 1 (Real.log H_sup / Real.log (p : ℝ))
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hh_le_pM : ∀ i ∈ Finset.Icc n₀ n₁, ‖h i‖ ≤ (p : ℝ) ^ M := by
    intro i hi
    have hi_le : max 1 ‖h i‖ ≤ H_sup :=
      Finset.le_sup' (fun j ↦ max 1 ‖h j‖) hi
    have hH_pos : 0 < H_sup :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hi_le)
    calc
      ‖h i‖ ≤ max 1 ‖h i‖ := le_max_right _ _
      _ ≤ H_sup := hi_le
      _ = (p : ℝ) ^ (Real.log H_sup / Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp.ne', Real.exp_log hH_pos]
      _ ≤ (p : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le hp1.le (le_max_right _ _)
  have hexists_nstar : ∀ z : BerkovichSpectrum A, ∃ n_star ∈ Finset.Icc n₀ n₁,
      z (F.coeff n_star) ≠ 0 ∧
        (z.toBerkovichSeminorm.padicAddValuation p (F.coeff n_star)).untop₀ ≤ M := by
    intro z
    have h1_le_sup : (1 : ℝ) ≤
        (Finset.Icc n₀ n₁).sup' (Finset.nonempty_Icc.mpr hn₁)
          (fun i ↦ z (F.coeff i * h i)) := by
      have hultra : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          z (∑ i ∈ s, F.coeff i * h i) ≤ s.sup' hs (fun i ↦ z (F.coeff i * h i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact absurd hs (Finset.not_nonempty_empty)
        | @insert a s has ih =>
          intro _
          rw [Finset.sum_insert has]
          rcases s.eq_empty_or_nonempty with rfl | hs_ne
          · simp
          · refine (z.toBerkovichSeminorm.map_add_le_max _ _).trans (max_le ?_ ?_)
            · exact Finset.le_sup' (fun i ↦ z (F.coeff i * h i)) (Finset.mem_insert_self a s)
            · exact (ih hs_ne).trans (Finset.sup'_mono (fun i ↦ z (F.coeff i * h i))
                (Finset.subset_insert a s) hs_ne)
      have h := hultra (Finset.Icc n₀ n₁) (Finset.nonempty_Icc.mpr hn₁)
      have hz1 : z 1 = 1 := map_one z.toBerkovichSeminorm
      rwa [hunit, hz1] at h
    obtain ⟨n_star, hn_star_mem, hn_star_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn₁) (fun i ↦ z (F.coeff i * h i))
    have hmul_z : z (F.coeff n_star * h n_star) = z (F.coeff n_star) * z (h n_star) :=
      map_mul z.toBerkovichSeminorm _ _
    rw [hn_star_eq, hmul_z] at h1_le_sup
    have hzh_le : z (h n_star) ≤ (p : ℝ) ^ M :=
      (z.le_norm (h n_star)).trans (hh_le_pM n_star hn_star_mem)
    have hpM_pos : 0 < (p : ℝ) ^ M := Real.rpow_pos_of_pos hp0 M
    have hmul_le : 1 ≤ z (F.coeff n_star) * (p : ℝ) ^ M :=
      h1_le_sup.trans (mul_le_mul_of_nonneg_left hzh_le
        (z.toBerkovichSeminorm.apply_nonneg _))
    have hzf_ge : (p : ℝ) ^ (-M) ≤ z (F.coeff n_star) := by
      rw [Real.rpow_neg hp0.le]
      rwa [inv_le_iff_one_le_mul₀' hpM_pos, mul_comm]
    have hzf_pos : 0 < z (F.coeff n_star) := (Real.rpow_pos_of_pos hp0 (-M)).trans_le hzf_ge
    refine ⟨n_star, hn_star_mem, hzf_pos.ne', ?_⟩
    rw [BerkovichSeminorm.padicAddValuation_apply_of_ne_zero p z.toBerkovichSeminorm hzf_pos.ne',
      WithTop.untop₀_coe, div_le_iff₀ hlogp]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp0 (-M)) hzf_ge
    rw [Real.log_rpow hp0] at hlog
    change -M * Real.log (p : ℝ) ≤ Real.log (z.toBerkovichSeminorm (F.coeff n_star)) at hlog
    linarith
  -- 3. Fredholm superlinear decay: pick `N ≥ n₁ + 2` so for `n ≥ N`,
  --    `‖F.coeff n‖ ≤ p ^ (-n * (M + B + 1))`.
  let R_big : ℝ := (p : ℝ) ^ (M + B + 1)
  have hR_pos : 0 < R_big := Real.rpow_pos_of_pos hp0 _
  have htend : Tendsto (fun n : ℕ ↦ ‖F.coeff n‖ * R_big ^ n) atTop (𝓝 0) :=
    (PowerSeries.isRestricted_iff' _ _).mp (hF_entire R_big hR_pos)
  have hev : ∀ᶠ n : ℕ in atTop, ‖F.coeff n‖ * R_big ^ n < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max (n₁ + 2) N₀
  have hN_gt_n1 : n₁ + 1 < N := by omega
  have hN_gt_n0 : n₀ + 1 < N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hv_tail : ∀ (z : BerkovichSpectrum A) (n : ℕ), N ≤ n → z (F.coeff n) ≠ 0 →
      (n : ℝ) * (M + B + 1) ≤
        (z.toBerkovichSeminorm.padicAddValuation p (F.coeff n)).untop₀ := by
    intro z n hnN hzn
    have hlt1 : ‖F.coeff n‖ * R_big ^ n ≤ 1 := (hN₀ n ((le_max_right _ _).trans hnN)).le
    have hRpow : R_big ^ n = (p : ℝ) ^ ((n : ℝ) * (M + B + 1)) := by
      dsimp [R_big]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      ring_nf
    have hpos : 0 < z (F.coeff n) :=
      lt_of_le_of_ne (z.toBerkovichSeminorm.apply_nonneg _) (Ne.symm hzn)
    have hzn_le : z (F.coeff n) ≤ (p : ℝ) ^ (-((n : ℝ) * (M + B + 1))) := by
      have hpos_p : 0 < (p : ℝ) ^ ((n : ℝ) * (M + B + 1)) := Real.rpow_pos_of_pos hp0 _
      rw [Real.rpow_neg hp0.le, inv_eq_one_div, le_div_iff₀ hpos_p, ← hRpow]
      exact (mul_le_mul_of_nonneg_right (z.le_norm (F.coeff n)) (pow_nonneg hR_pos.le n)).trans hlt1
    rw [BerkovichSeminorm.padicAddValuation_apply_of_ne_zero p z.toBerkovichSeminorm hzn,
      WithTop.untop₀_coe, le_div_iff₀ hlogp]
    have hlog := Real.log_le_log hpos hzn_le
    rw [Real.log_rpow hp0] at hlog
    change Real.log (z.toBerkovichSeminorm (F.coeff n)) ≤
      -((n : ℝ) * (M + B + 1)) * Real.log (p : ℝ) at hlog
    linarith
  -- 4. Define the capped finite minimum `H_cont : BerkovichSpectrum A → ℝ` at `C_cap`.
  let C_cap : ℝ := (N : ℝ) * (M + B + 2)
  have hM_lt_C : M < C_cap := by
    dsimp [C_cap]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    nlinarith
  have hcap_ge_negB : ∀ (z : BerkovichSpectrum A) (i : ℕ),
      -B ≤ cappedPadicVal p C_cap z (F.coeff i) := by
    intro z i
    rcases cappedPadicVal_eq_or_eq_cap p C_cap z (F.coeff i) with ⟨hne, heq⟩ | heq
    · rw [heq]
      exact hv_ge_negB z i ((BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mp hne)
    · rw [heq]
      nlinarith
  let Pairs : Finset (ℕ × ℕ) := Finset.range n₀ ×ˢ Finset.Ioo n₀ N
  have hPairs_ne : Pairs.Nonempty :=
    ⟨(0, n₀ + 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn₀,
      Finset.mem_Ioo.mpr ⟨by omega, hN_gt_n0⟩⟩⟩
  let chordCap : BerkovichSpectrum A → ℕ × ℕ → ℝ := fun z ij ↦
    (((n₀ - ij.1 : ℕ) : ℝ) * cappedPadicVal p C_cap z (F.coeff ij.2) +
      ((ij.2 - n₀ : ℕ) : ℝ) * cappedPadicVal p C_cap z (F.coeff ij.1)) /
      ((ij.2 - ij.1 : ℕ) : ℝ)
  let H_cont : BerkovichSpectrum A → ℝ := fun z ↦
    min (cappedPadicVal p C_cap z (F.coeff n₀)) (Pairs.inf' hPairs_ne (chordCap z))
  -- 5. Show `H_cont z ≤ M` and `(H_cont z : WithTop ℝ) = z.newtonPolygon p F n₀` for every `z`.
  have hH_le_M : ∀ z : BerkovichSpectrum A, H_cont z ≤ M := by
    intro z
    obtain ⟨n_star, hn_star_mem, hzf_ne, hv_star_le⟩ := hexists_nstar z
    obtain ⟨hn_star_ge, hn_star_le⟩ := Finset.mem_Icc.mp hn_star_mem
    have hcap_star : cappedPadicVal p C_cap z (F.coeff n_star) ≤ M := by
      have hc := cappedPadicVal_le_padicAddValuation p C_cap z (F.coeff n_star)
      have hne : z.toBerkovichSeminorm.padicAddValuation p (F.coeff n_star) ≠ ⊤ :=
        (BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mpr hzf_ne
      rw [← WithTop.coe_untop₀_of_ne_top hne, WithTop.coe_le_coe] at hc
      exact hc.trans hv_star_le
    rcases eq_or_lt_of_le hn_star_ge with rfl | hgt_n0
    · exact (min_le_left _ _).trans hcap_star
    · have h0_pair : (0, n_star) ∈ Pairs :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn₀,
          Finset.mem_Ioo.mpr ⟨hgt_n0, by omega⟩⟩
      have hcap0 : cappedPadicVal p C_cap z (F.coeff 0) = 0 := by
        have hC_pos : 0 < C_cap := by nlinarith
        have hp_le1 : (p : ℝ) ^ (-C_cap) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
        have hz1 : z 1 = 1 := map_one z.toBerkovichSeminorm
        unfold cappedPadicVal
        rw [hF_coeff0, hz1, max_eq_right hp_le1, Real.log_one]
        ring
      have hchord0 : chordCap z (0, n_star) ≤ M := by
        dsimp [chordCap]
        rw [hcap0, mul_zero, add_zero]
        have hn_star_pos : 0 < (n_star : ℝ) := by exact_mod_cast (by omega : 0 < n_star)
        rw [div_le_iff₀ hn_star_pos]
        have hle_ns : (n₀ : ℝ) ≤ (n_star : ℝ) := by exact_mod_cast hgt_n0.le
        rcases le_or_gt 0 (cappedPadicVal p C_cap z (F.coeff n_star)) with hnn | hneg
        · exact (mul_le_mul_of_nonneg_right hle_ns hnn).trans
            (mul_le_mul_of_nonneg_left hcap_star hn_star_pos.le |>.trans_eq (mul_comm _ _))
        · have hneg_prod : (n₀ : ℝ) * cappedPadicVal p C_cap z (F.coeff n_star) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n₀) hneg.le
          nlinarith
      exact (min_le_right _ _).trans ((Finset.inf'_le (chordCap z) h0_pair).trans hchord0)
  have hNP_eq : ∀ z : BerkovichSpectrum A,
      z.newtonPolygon p F n₀ = (H_cont z : WithTop ℝ) := by
    intro z
    let a_seq : ℕ → WithTop ℝ := fun n ↦ z.toBerkovichSeminorm.padicAddValuation p (F.coeff n)
    have ha0_zero : a_seq 0 = 0 := by
      dsimp [a_seq]
      rw [hF_coeff0, AddValuation.map_one]
    have ha0_ne : a_seq 0 ≠ ⊤ := by rw [ha0_zero]; exact WithTop.zero_ne_top
    have ha_adm : TauCeti.IsAdmissible a_seq := by
      refine TauCeti.isAdmissible_iff.mpr ⟨-B, 0, fun n ↦ ?_⟩
      by_cases hzn : z (F.coeff n) = 0
      · dsimp [a_seq]; simp [hzn]
      · have hne_top : a_seq n ≠ ⊤ :=
          (BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mpr hzn
        rw [← WithTop.coe_untop₀_of_ne_top hne_top, WithTop.coe_le_coe, zero_mul, add_zero]
        exact hv_ge_negB z n hzn
    -- First show `(H_cont z : WithTop ℝ) ≤ z.newtonPolygon p F n₀` via chords.
    have hle_NP : (H_cont z : WithTop ℝ) ≤ TauCeti.lowerConvexEnvelope a_seq n₀ := by
      rw [PowerSeries.coe_le_lowerConvexEnvelope_iff_chords ha_adm hn₀ ha0_ne]
      refine ⟨?_, fun n_minus n_plus hlt1 hlt2 hm_ne hp_ne ↦ ?_⟩
      · exact (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans
          (cappedPadicVal_le_padicAddValuation p C_cap z (F.coeff n₀))
      · by_cases hp_lt_N : n_plus < N
        · have hmem : (n_minus, n_plus) ∈ Pairs :=
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt1,
              Finset.mem_Ioo.mpr ⟨hlt2, hp_lt_N⟩⟩
          have hH_le : H_cont z ≤ chordCap z (n_minus, n_plus) :=
            (min_le_right _ _).trans (Finset.inf'_le (chordCap z) hmem)
          refine hH_le.trans ?_
          dsimp [chordCap]
          have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < n_plus - n_minus)
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hd_pos.le
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hc : (cappedPadicVal p C_cap z (F.coeff n_plus) : WithTop ℝ) ≤ a_seq n_plus :=
              cappedPadicVal_le_padicAddValuation p C_cap z (F.coeff n_plus)
            rwa [← WithTop.coe_untop₀_of_ne_top hp_ne, WithTop.coe_le_coe] at hc
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hc : (cappedPadicVal p C_cap z (F.coeff n_minus) : WithTop ℝ) ≤ a_seq n_minus :=
              cappedPadicVal_le_padicAddValuation p C_cap z (F.coeff n_minus)
            rwa [← WithTop.coe_untop₀_of_ne_top hm_ne, WithTop.coe_le_coe] at hc
        · have hp_ge_N : N ≤ n_plus := Nat.le_of_not_lt hp_lt_N
          have hzp_ne : z (F.coeff n_plus) ≠ 0 :=
            (BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mp hp_ne
          have hzm_ne : z (F.coeff n_minus) ≠ 0 :=
            (BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mp hm_ne
          have hv_p := hv_tail z n_plus hp_ge_N hzp_ne
          have hv_m := hv_ge_negB z n_minus hzm_ne
          set d1 : ℝ := ((n₀ - n_minus : ℕ) : ℝ)
          set d2 : ℝ := ((n_plus - n₀ : ℕ) : ℝ)
          have hd1_ge1 : (1 : ℝ) ≤ d1 := by dsimp [d1]; exact_mod_cast (by omega : 1 ≤ n₀ - n_minus)
          have hd2_nonneg : 0 ≤ d2 := Nat.cast_nonneg _
          have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) = d1 + d2 := by
            dsimp [d1, d2]
            exact_mod_cast (by omega : n_plus - n_minus = (n₀ - n_minus) + (n_plus - n₀))
          have hd_le_np : d1 + d2 ≤ (n_plus : ℝ) := by
            rw [← hd_sum]
            exact_mod_cast Nat.sub_le n_plus n_minus
          have hd2_le_d : d2 ≤ d1 + d2 := by linarith
          have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by linarith
          have hchord_ge : M + 1 ≤
              (d1 * (a_seq n_plus).untop₀ + d2 * (a_seq n_minus).untop₀) /
                ((n_plus - n_minus : ℕ) : ℝ) := by
            rw [le_div_iff₀ hd_pos, hd_sum]
            have h1 : (n_plus : ℝ) * (M + B + 1) ≤ d1 * (a_seq n_plus).untop₀ := by
              have hnp_nonneg : 0 ≤ (n_plus : ℝ) * (M + B + 1) := by positivity
              calc
                (n_plus : ℝ) * (M + B + 1) = 1 * ((n_plus : ℝ) * (M + B + 1)) := (one_mul _).symm
                _ ≤ d1 * (a_seq n_plus).untop₀ :=
                    mul_le_mul hd1_ge1 hv_p hnp_nonneg (by linarith)
            have h2 : -(d2 * B) ≤ d2 * (a_seq n_minus).untop₀ := by
              have := mul_le_mul_of_nonneg_left hv_m hd2_nonneg
              linarith
            nlinarith
          exact (hH_le_M z).trans ((by linarith : M ≤ M + 1).trans hchord_ge)
    -- Next show `z.newtonPolygon p F n₀ ≤ (H_cont z : WithTop ℝ)`.
    -- First deduce `z.newtonPolygon p F n₀ ≤ (M : WithTop ℝ)`, hence `≠ ⊤`.
    have hNP_le_M : TauCeti.lowerConvexEnvelope a_seq n₀ ≤ (M : WithTop ℝ) := by
      obtain ⟨n_star, hn_star_mem, hzf_ne, hv_star_le⟩ := hexists_nstar z
      obtain ⟨hn_star_ge, _⟩ := Finset.mem_Icc.mp hn_star_mem
      have han_star_ne : a_seq n_star ≠ ⊤ :=
        (BerkovichSeminorm.padicAddValuation_eq_top_iff p _ _).not.mpr hzf_ne
      rcases eq_or_lt_of_le hn_star_ge with rfl | hgt_n0
      · exact (TauCeti.lowerConvexEnvelope_le ha_adm n₀).trans
          (by rw [← WithTop.coe_untop₀_of_ne_top han_star_ne, WithTop.coe_le_coe]; exact hv_star_le)
      · have hNP_ne : TauCeti.lowerConvexEnvelope a_seq n₀ ≠ ⊤ := by
          have hh_conv := TauCeti.isConvexSeq_lowerConvexEnvelope a_seq
          have h0_ne : TauCeti.lowerConvexEnvelope a_seq 0 ≠ ⊤ := by
            rw [TauCeti.lowerConvexEnvelope_eq_of_forall_lt ha_adm (fun i hi ↦ by omega)]
            exact ha0_ne
          have hns_ne : TauCeti.lowerConvexEnvelope a_seq n_star ≠ ⊤ :=
            ne_top_of_le_ne_top han_star_ne (TauCeti.lowerConvexEnvelope_le ha_adm n_star)
          exact hh_conv.ne_top_of_le_of_le h0_ne hns_ne (Nat.zero_le _) hgt_n0.le
        rw [← WithTop.coe_untop₀_of_ne_top hNP_ne, WithTop.coe_le_coe]
        have hch := ((PowerSeries.coe_le_lowerConvexEnvelope_iff_chords ha_adm hn₀ ha0_ne
          (TauCeti.lowerConvexEnvelope a_seq n₀).untop₀).mp
            (by rw [WithTop.coe_untop₀_of_ne_top hNP_ne])).2 0 n_star hn₀ hgt_n0 ha0_ne han_star_ne
        rw [ha0_zero, WithTop.untop₀_zero, mul_zero, add_zero, Nat.sub_zero, Nat.sub_zero] at hch
        have hns_pos : 0 < (n_star : ℝ) := by exact_mod_cast (by omega : 0 < n_star)
        have hle_ns : (n₀ : ℝ) ≤ (n_star : ℝ) := by exact_mod_cast hgt_n0.le
        refine hch.trans ?_
        rw [div_le_iff₀ hns_pos]
        rcases le_or_gt 0 (a_seq n_star).untop₀ with hnn | hneg
        · nlinarith
        · have : (n₀ : ℝ) * (a_seq n_star).untop₀ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
          nlinarith
    have hNP_ne : TauCeti.lowerConvexEnvelope a_seq n₀ ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hNP_le_M
    set r_env := (TauCeti.lowerConvexEnvelope a_seq n₀).untop₀
    have hr_le_M : r_env ≤ M := by
      rw [← WithTop.coe_untop₀_of_ne_top hNP_ne, WithTop.coe_le_coe] at hNP_le_M
      exact hNP_le_M
    obtain ⟨hr_an0, hr_chords⟩ :=
      (PowerSeries.coe_le_lowerConvexEnvelope_iff_chords ha_adm hn₀ ha0_ne
        r_env).mp (by rw [WithTop.coe_untop₀_of_ne_top hNP_ne])
    have hr_le_H : r_env ≤ H_cont z := by
      refine le_min ?_ ((Finset.le_inf'_iff hPairs_ne (chordCap z)).mpr fun ij hij ↦ ?_)
      · rcases cappedPadicVal_eq_or_eq_cap p C_cap z (F.coeff n₀) with ⟨hne, heq⟩ | heq
        · rw [heq]
          dsimp [a_seq] at hr_an0
          rwa [← WithTop.coe_untop₀_of_ne_top hne, WithTop.coe_le_coe] at hr_an0
        · rw [heq]; linarith
      · obtain ⟨hij1, hij2⟩ := Finset.mem_product.mp hij
        have hlt1 : ij.1 < n₀ := Finset.mem_range.mp hij1
        obtain ⟨hlt2, hltN⟩ := Finset.mem_Ioo.mp hij2
        rcases cappedPadicVal_eq_or_eq_cap p C_cap z (F.coeff ij.1) with ⟨hne1, heq1⟩ | heq1
        · rcases cappedPadicVal_eq_or_eq_cap p C_cap z (F.coeff ij.2) with ⟨hne2, heq2⟩ | heq2
          · dsimp [chordCap]
            rw [heq1, heq2]
            exact hr_chords ij.1 ij.2 hlt1 hlt2 hne1 hne2
          · dsimp [chordCap]
            rw [heq2]
            have hv1 : -B ≤ cappedPadicVal p C_cap z (F.coeff ij.1) := hcap_ge_negB z ij.1
            set d1 : ℝ := ((n₀ - ij.1 : ℕ) : ℝ)
            set d2 : ℝ := ((ij.2 - n₀ : ℕ) : ℝ)
            have hd1_ge1 : (1 : ℝ) ≤ d1 := by dsimp [d1]; exact_mod_cast (by omega : 1 ≤ n₀ - ij.1)
            have hd2_nonneg : 0 ≤ d2 := Nat.cast_nonneg _
            have hd_lt_N : ((ij.2 - ij.1 : ℕ) : ℝ) < (N : ℝ) := by
              exact_mod_cast (by omega : ij.2 - ij.1 < N)
            have hd2_lt_N : d2 < (N : ℝ) := by dsimp [d2]; exact_mod_cast (by omega : ij.2 - n₀ < N)
            have hd_pos : 0 < ((ij.2 - ij.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < ij.2 - ij.1)
            rw [le_div_iff₀ hd_pos]
            have h1 : C_cap ≤ d1 * C_cap := by
              have : 0 ≤ C_cap := by dsimp [C_cap]; positivity
              nlinarith
            have h2 : -((N : ℝ) * B) ≤ d2 * cappedPadicVal p C_cap z (F.coeff ij.1) := by
              have := mul_le_mul_of_nonneg_left hv1 hd2_nonneg
              nlinarith
            dsimp [C_cap] at h1
            nlinarith
        · dsimp [chordCap]
          rw [heq1]
          have hv2 : -B ≤ cappedPadicVal p C_cap z (F.coeff ij.2) := hcap_ge_negB z ij.2
          set d1 : ℝ := ((n₀ - ij.1 : ℕ) : ℝ)
          set d2 : ℝ := ((ij.2 - n₀ : ℕ) : ℝ)
          have hd1_nonneg : 0 ≤ d1 := Nat.cast_nonneg _
          have hd2_ge1 : (1 : ℝ) ≤ d2 := by dsimp [d2]; exact_mod_cast (by omega : 1 ≤ ij.2 - n₀)
          have hd_lt_N : ((ij.2 - ij.1 : ℕ) : ℝ) < (N : ℝ) := by
            exact_mod_cast (by omega : ij.2 - ij.1 < N)
          have hd1_lt_N : d1 < (N : ℝ) := by dsimp [d1]; exact_mod_cast (by omega : n₀ - ij.1 < N)
          have hd_pos : 0 < ((ij.2 - ij.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < ij.2 - ij.1)
          rw [le_div_iff₀ hd_pos]
          have h2 : C_cap ≤ d2 * C_cap := by
            have : 0 ≤ C_cap := by dsimp [C_cap]; positivity
            nlinarith
          have h1 : -((N : ℝ) * B) ≤ d1 * cappedPadicVal p C_cap z (F.coeff ij.2) := by
            have := mul_le_mul_of_nonneg_left hv2 hd1_nonneg
            nlinarith
          dsimp [C_cap] at h2
          nlinarith
    have hge_NP : TauCeti.lowerConvexEnvelope a_seq n₀ ≤ (H_cont z : WithTop ℝ) := by
      rw [← WithTop.coe_untop₀_of_ne_top hNP_ne, WithTop.coe_le_coe]
      exact hr_le_H
    rw [newtonPolygon_def, PowerSeries.newtonPolygon_def]
    exact le_antisymm hge_NP hle_NP
  -- 6. Conclude finiteness and continuity.
  refine ⟨fun z ↦ by rw [hNP_eq z]; exact WithTop.coe_ne_top, ?_⟩
  have huntop_eq : (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F n₀).untop₀) = H_cont := by
    funext z
    rw [hNP_eq z, WithTop.untop₀_coe]
  rw [huntop_eq]
  refine (continuous_cappedPadicVal p C_cap (F.coeff n₀)).min ?_
  rw [continuous_iff_continuousAt]
  intro z
  refine ContinuousAt.finset_inf'_apply hPairs_ne fun ij _ ↦ ?_
  refine Continuous.continuousAt ?_
  exact (((continuous_const.mul (continuous_cappedPadicVal p C_cap (F.coeff ij.2))).add
    (continuous_const.mul (continuous_cappedPadicVal p C_cap (F.coeff ij.1)))).div_const _)

/-- **Compactness lower bound for strict Newton polygon vertices on `BerkovichSpectrum A`**
(`C:Berkovich argument` general form): if `F ∈ A⟦t⟧` satisfies the Fredholm and finite-generation
hypotheses at `n₀ - 1` (automatically trivial when `n₀ = 1`), `n₀`, and `n₀ + 1`, and if
`unitSlope (z.newtonPolygon p F) (n₀ - 1) < unitSlope (z.newtonPolygon p F) n₀` at every Berkovich
point `z : BerkovichSpectrum A`, then there exists `ε > 0` such that
`ε ≤ unitSlope (z.newtonPolygon p F) n₀ - unitSlope (z.newtonPolygon p F) (n₀ - 1)` uniformly across
all `z : BerkovichSpectrum A`. -/
theorem exists_pos_le_slope_diff_of_forall_lt {A : Type*} [NormedCommRing A]
    (p : ℕ) [Fact p.Prime] {F : PowerSeries A}
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hF_entire : ∀ r : ℝ, 0 < r → F.IsRestricted r)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hgen_prev : n₀ = 1 ∨ ∃ n₁ ≥ n₀ - 1, ∃ h : ℕ → A,
      ∑ i ∈ Finset.Icc (n₀ - 1) n₁, F.coeff i * h i = 1)
    (hgen_cur : ∃ n₁ ≥ n₀, ∃ h : ℕ → A,
      ∑ i ∈ Finset.Icc n₀ n₁, F.coeff i * h i = 1)
    (hgen_next : ∃ n₁ ≥ n₀ + 1, ∃ h : ℕ → A,
      ∑ i ∈ Finset.Icc (n₀ + 1) n₁, F.coeff i * h i = 1)
    (hstrict : ∀ z : BerkovichSpectrum A,
      TauCeti.unitSlope (z.newtonPolygon p F) (n₀ - 1) <
        TauCeti.unitSlope (z.newtonPolygon p F) n₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : BerkovichSpectrum A,
      ε ≤ TauCeti.unitSlope (z.newtonPolygon p F) n₀ -
        TauCeti.unitSlope (z.newtonPolygon p F) (n₀ - 1) := by
  obtain ⟨n₁_c, hn₁_c, hc_fun, hunit_c⟩ := hgen_cur
  obtain ⟨n₁_n, hn₁_n, hn_fun, hunit_n⟩ := hgen_next
  have hcont_cur : Continuous (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F n₀).untop₀) :=
    (continuous_newtonPolygon_untop0 p hF0 hF_entire hn₀ hn₁_c hunit_c).2
  have hcont_next : Continuous
      (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F (n₀ + 1)).untop₀) :=
    (continuous_newtonPolygon_untop0 p hF0 hF_entire (by omega) hn₁_n hunit_n).2
  have hcont_prev : Continuous
      (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F (n₀ - 1)).untop₀) := by
    by_cases hn₀_eq1 : n₀ = 1
    · subst hn₀_eq1
      simp only [Nat.sub_self]
      have hzero : (fun z : BerkovichSpectrum A ↦ (z.newtonPolygon p F 0).untop₀) =
          fun _ ↦ 0 := by
        funext z
        have hne_cur : z.newtonPolygon p F 1 ≠ ⊤ :=
          (continuous_newtonPolygon_untop0 p hF0 hF_entire le_rfl hn₁_c hunit_c).1 z
        rw [newtonPolygon_def, PowerSeries.newtonPolygon_def] at hne_cur ⊢
        have hadm : TauCeti.IsAdmissible
            (fun n ↦ z.toBerkovichSeminorm.padicAddValuation p (F.coeff n)) :=
          TauCeti.isAdmissible_of_lowerConvexEnvelope_ne_top hne_cur
        have h0_eq : TauCeti.lowerConvexEnvelope
            (fun n ↦ z.toBerkovichSeminorm.padicAddValuation p (F.coeff n)) 0 =
            z.toBerkovichSeminorm.padicAddValuation p (F.coeff 0) :=
          TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)
        rw [h0_eq, PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, AddValuation.map_one,
          WithTop.untop₀_zero]
      rw [hzero]
      exact continuous_const
    · obtain ⟨n₁_p, hn₁_p, hp_fun, hunit_p⟩ := hgen_prev.resolve_left hn₀_eq1
      exact (continuous_newtonPolygon_untop0 p hF0 hF_entire (by omega) hn₁_p hunit_p).2
  let gap : BerkovichSpectrum A → ℝ := fun z ↦
    TauCeti.unitSlope (z.newtonPolygon p F) n₀ -
      TauCeti.unitSlope (z.newtonPolygon p F) (n₀ - 1)
  have hgap_cont : Continuous gap := by
    have hsucc : n₀ - 1 + 1 = n₀ := by omega
    have hgap_eq : gap = fun z ↦
        (z.newtonPolygon p F (n₀ + 1)).untop₀ - (z.newtonPolygon p F n₀).untop₀ -
          ((z.newtonPolygon p F n₀).untop₀ - (z.newtonPolygon p F (n₀ - 1)).untop₀) := by
      funext z
      dsimp [gap]
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hsucc]
    rw [hgap_eq]
    exact (hcont_next.sub hcont_cur).sub (hcont_cur.sub hcont_prev)
  rcases isEmpty_or_nonempty (BerkovichSpectrum A) with hemp | hne
  · exact ⟨1, zero_lt_one, fun z ↦ IsEmpty.elim hemp z⟩
  · obtain ⟨z₀⟩ := hne
    obtain ⟨z_min, _, hz_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨z₀, Set.mem_univ z₀⟩ hgap_cont.continuousOn
    refine ⟨gap z_min, ?_, fun z ↦ hz_min (Set.mem_univ z)⟩
    dsimp [gap]
    linarith [hstrict z_min]

end ContinuityAndCompactness

end BerkovichSpectrum
