/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.GleasonMetric

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Escape Norm Subadditivity and Haar L¹ Translation Estimates

This module establishes the reciprocal escape time `escapeNorm`, subadditive `L¹` continuity
estimates for left and modular-weighted right Haar translations, and Gleason's escape
subadditivity theorem (`exists_escapeNorm_word_subset`) on any locally compact Hausdorff group
with a compact symmetric NSS identity neighborhood.

## Main Results

- `TopologicalGroup.escapeNorm`: reciprocal escape time from a compact symmetric NSS neighborhood.
- `TopologicalGroup.exists_escapeNorm_word_subset`: escape subadditivity — words of sufficiently
  small total `escapeNorm` weight stay inside a prescribed identity neighborhood.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Pointwise Topology NNReal ENNReal

namespace TopologicalGroup

section EscapeNorm

variable {G : Type*} [Group G]

/-- Reciprocal escape time `α(g)` of `g ∈ G` from a subset `K₀ ⊆ G`: equals `0` if every integer
power of `g` stays in `K₀`, and `1 / n` where `n` is the smallest positive natural number for which
some integer power `g ^ j` (`|j| ≤ n`) leaves `K₀`. -/
noncomputable def escapeNorm (K₀ : Set G) (g : G) : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 0 < n ∧ (¬ ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀) ∧ r = 1 / (n : ℝ)}

private theorem escapeNorm_set_bddAbove (K₀ : Set G) (g : G) :
    BddAbove {r : ℝ | ∃ n : ℕ, 0 < n ∧ (¬ ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀) ∧
      r = 1 / (n : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨n, hn, _, rfl⟩
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_le_one_of_le₀ hge1 (by positivity)

theorem escapeNorm_one {K₀ : Set G} (h1 : (1 : G) ∈ K₀) : escapeNorm K₀ 1 = 0 := by
  unfold escapeNorm
  have hemp : {r : ℝ | ∃ n : ℕ, 0 < n ∧ (¬ ∀ j : ℤ, j.natAbs ≤ n → (1 : G) ^ j ∈ K₀) ∧
      r = 1 / (n : ℝ)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n _ hnot _
    exact hnot fun j _ ↦ by simpa using h1
  rw [hemp, Real.sSup_empty]

theorem escapeNorm_inv (K₀ : Set G) (g : G) : escapeNorm K₀ g⁻¹ = escapeNorm K₀ g := by
  have heq : ∀ n : ℕ, (∀ j : ℤ, j.natAbs ≤ n → (g⁻¹) ^ j ∈ K₀) ↔
      (∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀) := fun n ↦ by
    constructor <;> intro h j hj
    · simpa [inv_zpow, zpow_neg] using h (-j) (by simpa using hj)
    · simpa [inv_zpow, zpow_neg] using h (-j) (by simpa using hj)
  unfold escapeNorm
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, heq]

theorem escapeNorm_nonneg (K₀ : Set G) (g : G) : 0 ≤ escapeNorm K₀ g := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨n, hn, _, rfl⟩
  positivity

theorem escapeNorm_le_one (K₀ : Set G) (g : G) : escapeNorm K₀ g ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨n, hn, _, rfl⟩
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_le_one_of_le₀ hge1 (by positivity)

theorem exists_escape_of_ne_one {K₀ : Set G}
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K₀ → H = ⊥) {g : G} (hg : g ≠ 1) :
    ∃ n : ℕ, ¬ ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀ := by
  by_contra hall
  push Not at hall
  have hsub : (Subgroup.zpowers g : Set G) ⊆ K₀ := by
    rintro _ ⟨j, rfl⟩
    exact hall j.natAbs j le_rfl
  have hbot : Subgroup.zpowers g = ⊥ := hNSS _ hsub
  have hg1 : g = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g)
  exact hg hg1

theorem escapeNorm_witness {K₀ : Set G} (h1 : (1 : G) ∈ K₀) (hsym : K₀⁻¹ = K₀)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K₀ → H = ⊥) {g : G} (hg : g ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ escapeNorm K₀ g = 1 / (n : ℝ) ∧
      (∀ j : ℤ, j.natAbs < n → g ^ j ∈ K₀) ∧ g ^ n ∉ K₀ := by
  classical
  have hex := exists_escape_of_ne_one hNSS hg
  set n := Nat.find hex
  have hspec : ¬ ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hspec
    exact hspec fun j hj ↦ by
      have hj0 : j = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hj)
      simpa [hj0] using h1
  have hlt : ∀ j : ℤ, j.natAbs < n → g ^ j ∈ K₀ := by
    intro j hj
    have hmin := Nat.find_min hex hj
    push Not at hmin
    exact hmin j le_rfl
  have hout : g ^ n ∉ K₀ := by
    intro hmem
    apply hspec
    intro j hj
    rcases lt_or_eq_of_le hj with hjlt | hjeq
    · exact hlt j hjlt
    · cases j with
      | ofNat k =>
          simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] at hjeq ⊢
          rw [hjeq]
          exact hmem
      | negSucc k =>
          simp only [Int.natAbs_negSucc] at hjeq
          rw [zpow_negSucc, ← hsym, show k + 1 = n by omega]
          exact Set.inv_mem_inv.mpr hmem
  have heq : escapeNorm K₀ g = 1 / (n : ℝ) := by
    unfold escapeNorm
    apply le_antisymm
    · refine Real.sSup_le ?_ (by positivity)
      rintro r ⟨m, hm, hm_not, rfl⟩
      have hnm : n ≤ m := Nat.find_min' hex hm_not
      exact one_div_le_one_div_of_le (by exact_mod_cast hn_pos) (by exact_mod_cast hnm)
    · exact le_csSup (escapeNorm_set_bddAbove K₀ g) ⟨n, hn_pos, hspec, rfl⟩
  exact ⟨n, hn_pos, heq, hlt, hout⟩

theorem escapeNorm_pos_of_ne_one {K₀ : Set G} (h1 : (1 : G) ∈ K₀)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K₀ → H = ⊥) {g : G} (hg : g ≠ 1) :
    0 < escapeNorm K₀ g := by
  classical
  have hex := exists_escape_of_ne_one hNSS hg
  set n := Nat.find hex
  have hspec : ¬ ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hspec
    exact hspec fun j hj ↦ by
      have hj0 : j = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hj)
      simpa [hj0] using h1
  have hmem : 1 / (n : ℝ) ∈ {r : ℝ | ∃ m : ℕ, 0 < m ∧
      (¬ ∀ j : ℤ, j.natAbs ≤ m → g ^ j ∈ K₀) ∧ r = 1 / (m : ℝ)} :=
    ⟨n, hn_pos, hspec, rfl⟩
  exact lt_of_lt_of_le (by positivity) (le_csSup (escapeNorm_set_bddAbove K₀ g) hmem)

theorem escapeNorm_eq_one_of_notMem {K₀ : Set G} {g : G} (hg : g ∉ K₀) :
    escapeNorm K₀ g = 1 := by
  apply le_antisymm (escapeNorm_le_one K₀ g)
  have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ m : ℕ, 0 < m ∧
      (¬ ∀ j : ℤ, j.natAbs ≤ m → g ^ j ∈ K₀) ∧ r = 1 / (m : ℝ)} :=
    ⟨1, zero_lt_one, fun h ↦ hg (by simpa using h 1 le_rfl), by norm_num⟩
  exact le_csSup (escapeNorm_set_bddAbove K₀ g) hmem

theorem escapeNorm_le_inv_of_forall_zpow_mem {K₀ : Set G} {g : G} {m : ℕ}
    (hpow : ∀ j : ℤ, j.natAbs ≤ m → g ^ j ∈ K₀) :
    escapeNorm K₀ g ≤ 1 / ((m : ℝ) + 1) := by
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨k, hk, hk_not, rfl⟩
  have hmk : m < k := by
    by_contra hle
    push Not at hle
    exact hk_not fun j hj ↦ hpow j (le_trans hj hle)
  have hge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
  exact one_div_le_one_div_of_le (by positivity) hge

theorem setPow_triple_subset_zpow (g : G) :
    ∀ m : ℕ, setPow ({1, g, g⁻¹} : Set G) m ⊆ {x : G | ∃ j : ℤ, j.natAbs ≤ m ∧ x = g ^ j}
  | 0 => by
      rintro x hx
      simp only [setPow_zero, mem_singleton_iff] at hx
      exact ⟨0, le_rfl, by simp [hx]⟩
  | m + 1 => by
      rintro x hx
      rw [setPow_succ] at hx
      rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨j, hj, rfl⟩ := setPow_triple_subset_zpow g m ha
      rcases hb with rfl | rfl | rfl
      · exact ⟨j, Nat.le_succ_of_le hj, by simp⟩
      · refine ⟨j + 1, ?_, by rw [zpow_add_one]⟩
        calc (j + 1).natAbs ≤ j.natAbs + (1 : ℤ).natAbs := Int.natAbs_add_le j 1
          _ ≤ m + 1 := Nat.add_le_add_right hj 1
      · refine ⟨j - 1, ?_, by rw [zpow_sub_one]⟩
        calc (j - 1).natAbs = (j + (-1)).natAbs := rfl
          _ ≤ j.natAbs + (-1 : ℤ).natAbs := Int.natAbs_add_le j (-1)
          _ ≤ m + 1 := Nat.add_le_add_right hj 1

theorem symm_triple (g : G) : ({1, g, g⁻¹} : Set G)⁻¹ = {1, g, g⁻¹} := by
  ext x
  simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inr (by rw [← h, inv_inv]))
    · exact Or.inr (Or.inl (by simpa using h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (inv_inv g))

end EscapeNorm

section ModRightAlgebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem hasCompactSupport_modRightTrans {u : G → ℝ} (hu_comp : HasCompactSupport u) (g : G) :
    HasCompactSupport (modRightTrans g u) :=
  HasCompactSupport.mul_left (f := fun _ ↦ (Measure.modularCharacter g : ℝ))
    (hu_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹))

theorem continuous_modRightTrans {u : G → ℝ} (hu_cont : Continuous u) (g : G) :
    Continuous (modRightTrans g u) :=
  continuous_const.mul (hu_cont.comp (continuous_id.mul continuous_const))

theorem modRightTrans_mul (g h : G) (u : G → ℝ) :
    modRightTrans (g * h) u = modRightTrans h (modRightTrans g u) := by
  ext y
  simp only [modRightTrans_apply]
  rw [map_mul, NNReal.coe_mul, mul_inv_rev, ← mul_assoc]
  ring

theorem modRightTrans_one (u : G → ℝ) : modRightTrans (1 : G) u = u := by
  ext y
  simp [modRightTrans_apply]

end ModRightAlgebra

section HaarEstimates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem integral_modRightTrans_eq (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (g : G) :
    ∫ y, modRightTrans g u y ∂μ = ∫ y, u y ∂μ := by
  simp only [modRightTrans_apply]
  have hshift := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ)
    (hu_cont.comp (continuous_mul_const g⁻¹))
    (hu_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹)) g
  simp only [Function.comp_apply, mul_inv_cancel_right, smul_eq_mul] at hshift
  rw [integral_const_mul, ← hshift]

theorem integral_abs_modRightTrans_eq (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (g : G) :
    ∫ y, |modRightTrans g u y| ∂μ = ∫ y, |u y| ∂μ := by
  have heq : (fun y ↦ |modRightTrans g u y|) = modRightTrans g (fun y ↦ |u y|) := by
    ext y
    simp only [modRightTrans_apply]
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  rw [heq]
  exact integral_modRightTrans_eq μ hu_cont.abs hu_comp.abs g

omit [LocallyCompactSpace G] in
theorem integral_abs_leftTrans_sub_inv (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ} (g : G) :
    ∫ y, |u ((g⁻¹)⁻¹ * y) - u y| ∂μ = ∫ y, |u (g⁻¹ * y) - u y| ∂μ := by
  have hshift := integral_mul_left_eq_self (μ := μ) (fun y ↦ |u (g * y) - u y|) g⁻¹
  simp only [inv_inv]
  rw [← hshift]
  congr 1
  ext y
  rw [mul_inv_cancel_left, abs_sub_comm]

omit [LocallyCompactSpace G] in
theorem integral_abs_leftTrans_sub_mul_le (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (g h : G) :
    ∫ y, |u ((g * h)⁻¹ * y) - u y| ∂μ ≤
      (∫ y, |u (g⁻¹ * y) - u y| ∂μ) + (∫ y, |u (h⁻¹ * y) - u y| ∂μ) := by
  have hint1 : Integrable (fun y ↦ |u ((g * h)⁻¹ * y) - u (g⁻¹ * y)|) μ :=
    ((hu_cont.comp (continuous_const.mul continuous_id)).sub
      (hu_cont.comp (continuous_const.mul continuous_id))).abs.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulLeft (g * h)⁻¹)).sub
          (hu_comp.comp_homeomorph (Homeomorph.mulLeft g⁻¹))).abs
  have hint2 : Integrable (fun y ↦ |u (g⁻¹ * y) - u y|) μ :=
    ((hu_cont.comp (continuous_const.mul continuous_id)).sub hu_cont).abs
      |>.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulLeft g⁻¹)).sub hu_comp).abs
  have hint12 : Integrable (fun y ↦ |u ((g * h)⁻¹ * y) - u y|) μ :=
    ((hu_cont.comp (continuous_const.mul continuous_id)).sub hu_cont).abs
      |>.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulLeft (g * h)⁻¹)).sub hu_comp).abs
  have hfirst : ∫ y, |u ((g * h)⁻¹ * y) - u (g⁻¹ * y)| ∂μ = ∫ y, |u (h⁻¹ * y) - u y| ∂μ := by
    have hshift := integral_mul_left_eq_self (μ := μ) (fun y ↦ |u (h⁻¹ * y) - u y|) g⁻¹
    rw [← hshift]
    congr 1
    ext y
    rw [mul_inv_rev, mul_assoc]
  calc ∫ y, |u ((g * h)⁻¹ * y) - u y| ∂μ
      ≤ ∫ y, (|u ((g * h)⁻¹ * y) - u (g⁻¹ * y)| + |u (g⁻¹ * y) - u y|) ∂μ := by
          refine integral_mono hint12 (hint1.add hint2) fun y ↦ ?_
          simpa using abs_sub_le (u ((g * h)⁻¹ * y)) (u (g⁻¹ * y)) (u y)
    _ = (∫ y, |u ((g * h)⁻¹ * y) - u (g⁻¹ * y)| ∂μ) + (∫ y, |u (g⁻¹ * y) - u y| ∂μ) :=
          integral_add hint1 hint2
    _ = (∫ y, |u (g⁻¹ * y) - u y| ∂μ) + (∫ y, |u (h⁻¹ * y) - u y| ∂μ) := by
          rw [hfirst, add_comm]

theorem integral_abs_modRightTrans_sub_inv (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (g : G) :
    ∫ y, |modRightTrans g⁻¹ u y - u y| ∂μ = ∫ y, |modRightTrans g u y - u y| ∂μ := by
  have hrew : (fun y ↦ |modRightTrans g⁻¹ u y - u y|) =
      fun y ↦ |modRightTrans g⁻¹ (fun z ↦ u z - modRightTrans g u z) y| := by
    ext y
    simp only [modRightTrans_apply]
    rw [mul_sub, ← mul_assoc, ← NNReal.coe_mul, ← map_mul, inv_mul_cancel, map_one,
      NNReal.coe_one, one_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [hrew]
  have hsub_cont : Continuous (fun z ↦ u z - modRightTrans g u z) :=
    hu_cont.sub (continuous_modRightTrans hu_cont g)
  have hsub_comp : HasCompactSupport (fun z ↦ u z - modRightTrans g u z) :=
    hu_comp.sub (hasCompactSupport_modRightTrans hu_comp g)
  rw [integral_abs_modRightTrans_eq μ hsub_cont hsub_comp g⁻¹]
  congr 1
  ext y
  exact abs_sub_comm _ _

theorem integral_abs_modRightTrans_sub_mul_le (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) (g h : G) :
    ∫ y, |modRightTrans (g * h) u y - u y| ∂μ ≤
      (∫ y, |modRightTrans g u y - u y| ∂μ) + (∫ y, |modRightTrans h u y - u y| ∂μ) := by
  have h1c : Continuous (fun y ↦ modRightTrans (g * h) u y - modRightTrans h u y) :=
    (continuous_modRightTrans hu_cont (g * h)).sub (continuous_modRightTrans hu_cont h)
  have h1s : HasCompactSupport (fun y ↦ modRightTrans (g * h) u y - modRightTrans h u y) :=
    (hasCompactSupport_modRightTrans hu_comp (g * h)).sub
      (hasCompactSupport_modRightTrans hu_comp h)
  have h2c : Continuous (fun y ↦ modRightTrans h u y - u y) :=
    (continuous_modRightTrans hu_cont h).sub hu_cont
  have h2s : HasCompactSupport (fun y ↦ modRightTrans h u y - u y) :=
    (hasCompactSupport_modRightTrans hu_comp h).sub hu_comp
  have h12c : Continuous (fun y ↦ modRightTrans (g * h) u y - u y) :=
    (continuous_modRightTrans hu_cont (g * h)).sub hu_cont
  have h12s : HasCompactSupport (fun y ↦ modRightTrans (g * h) u y - u y) :=
    (hasCompactSupport_modRightTrans hu_comp (g * h)).sub hu_comp
  have hfirst : ∫ y, |modRightTrans (g * h) u y - modRightTrans h u y| ∂μ =
      ∫ y, |modRightTrans g u y - u y| ∂μ := by
    have hrew : (fun y ↦ |modRightTrans (g * h) u y - modRightTrans h u y|) =
        fun y ↦ |modRightTrans h (fun z ↦ modRightTrans g u z - u z) y| := by
      ext y
      rw [modRightTrans_mul]
      simp only [modRightTrans_apply]
      ring_nf
    rw [hrew]
    exact integral_abs_modRightTrans_eq μ ((continuous_modRightTrans hu_cont g).sub hu_cont)
      ((hasCompactSupport_modRightTrans hu_comp g).sub hu_comp) h
  calc ∫ y, |modRightTrans (g * h) u y - u y| ∂μ
      ≤ ∫ y, (|modRightTrans (g * h) u y - modRightTrans h u y| +
            |modRightTrans h u y - u y|) ∂μ := by
          refine integral_mono (h12c.abs.integrable_of_hasCompactSupport h12s.abs)
            ((h1c.abs.integrable_of_hasCompactSupport h1s.abs).add
              (h2c.abs.integrable_of_hasCompactSupport h2s.abs)) fun y ↦ ?_
          simpa using abs_sub_le (modRightTrans (g * h) u y) (modRightTrans h u y) (u y)
    _ = (∫ y, |modRightTrans (g * h) u y - modRightTrans h u y| ∂μ) +
          (∫ y, |modRightTrans h u y - u y| ∂μ) :=
          integral_add (h1c.abs.integrable_of_hasCompactSupport h1s.abs)
            (h2c.abs.integrable_of_hasCompactSupport h2s.abs)
    _ = (∫ y, |modRightTrans g u y - u y| ∂μ) + (∫ y, |modRightTrans h u y - u y| ∂μ) := by
          rw [hfirst]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem integral_abs_sub_le_of_tsupport_subset [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {φ : G → ℝ} {K : Set G} (hK_comp : IsCompact K) (hφ_cont : Continuous φ)
    (hφ_supp : tsupport φ ⊆ K) {M : ℝ} (hbound : ∀ x, |φ x| ≤ M) :
    ∫ x, |φ x| ∂μ ≤ M * (μ K).toReal := by
  have hφ_comp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK_comp
    (subset_tsupport φ |>.trans hφ_supp)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_fin : μ K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hint_ind : Integrable (K.indicator (fun _ : G ↦ M)) μ :=
    (integrableOn_const hK_fin).integrable_indicator hK_meas
  calc ∫ x, |φ x| ∂μ
      ≤ ∫ x, K.indicator (fun _ : G ↦ M) x ∂μ := by
          refine integral_mono (hφ_cont.abs.integrable_of_hasCompactSupport hφ_comp.abs)
            hint_ind fun x ↦ ?_
          by_cases hxK : x ∈ K
          · simp [Set.indicator_of_mem hxK, hbound x]
          · have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hφ_supp h))
            simp [Set.indicator_of_notMem hxK, hx0]
    _ = (μ K).toReal * M := by
          rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, Measure.real]
    _ = M * (μ K).toReal := mul_comm _ _

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_of_subadditive_continuousAt_one {d : G → ℝ}
    (hd_nn : ∀ g, 0 ≤ d g) (hd_one : d 1 = 0) (hd_inv : ∀ g, d g⁻¹ = d g)
    (hd_mul : ∀ g h, d (g * h) ≤ d g + d h) (hd_cont1 : ContinuousAt d 1) :
    Continuous d := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have ht1 : Tendsto d (𝓝 1) (𝓝 0) := hd_one ▸ hd_cont1.tendsto
  have hW : {w : G | d w < ε} ∈ 𝓝 (1 : G) := by
    filter_upwards [ht1 (Metric.ball_mem_nhds 0 hε)] with w hw
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn w)] at hw
    exact hw
  have hmem : (fun w ↦ g₀ * w) '' {w : G | d w < ε} ∈ 𝓝 g₀ := by
    have hmap := (Homeomorph.mulLeft g₀).map_nhds_eq (1 : G)
    simp only [Homeomorph.coe_mulLeft, mul_one] at hmap
    rw [← hmap]
    exact Filter.image_mem_map hW
  filter_upwards [hmem] with g hg
  rcases hg with ⟨w, hw, rfl⟩
  change d w < ε at hw
  dsimp only
  rw [Real.dist_eq, abs_lt]
  have h1 : d (g₀ * w) ≤ d g₀ + d w := hd_mul g₀ w
  have h2 : d g₀ ≤ d (g₀ * w) + d w := by
    have := hd_mul (g₀ * w) w⁻¹
    rw [mul_inv_cancel_right, hd_inv w] at this
    exact this
  constructor <;> linarith

theorem continuous_integral_abs_leftTrans_sub [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {u : G → ℝ} (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) :
    Continuous (fun g : G ↦ ∫ y, |u (g⁻¹ * y) - u y| ∂μ) := by
  refine continuous_of_subadditive_continuousAt_one
    (fun g ↦ integral_nonneg fun y ↦ abs_nonneg _) (by simp)
    (fun g ↦ integral_abs_leftTrans_sub_inv μ g)
    (fun g h ↦ integral_abs_leftTrans_sub_mul_le μ hu_cont hu_comp g h) ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM_comp, hM_nhds, _, _⟩ :=
    exists_compact_symm_nhds_one_pow_subset (G := G) (U := Set.univ) Filter.univ_mem 1
  let K := M * tsupport u
  have hK_comp : IsCompact K := hM_comp.mul hu_comp
  have hvol_nn : 0 ≤ (μ K).toReal := ENNReal.toReal_nonneg
  obtain ⟨W, hW_nhds, hW_left, _⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport hu_cont hu_comp
      (η := ε / ((μ K).toReal + 1)) (by positivity)
  have hnhds : M ∩ W⁻¹ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hM_nhds (by simpa using inv_mem_nhds_one G hW_nhds)
  filter_upwards [hnhds] with g ⟨hgM, hgW⟩
  rw [Real.dist_eq]
  simp only [inv_one, one_mul, sub_self, abs_zero, integral_zero, sub_zero]
  rw [abs_of_nonneg (integral_nonneg fun y ↦ abs_nonneg _)]
  have hsupp : tsupport (fun y ↦ u (g⁻¹ * y) - u y) ⊆ K := by
    refine closure_minimal ?_ hK_comp.isClosed
    intro y hy
    by_contra hyK
    have h1 : g⁻¹ * y ∉ tsupport u := fun hmem ↦ hyK (by
      have : y = g * (g⁻¹ * y) := by group
      rw [this]
      exact Set.mul_mem_mul hgM hmem)
    have h2 : y ∉ tsupport u := fun hmem ↦ hyK (by
      simpa using Set.mul_mem_mul (mem_of_mem_nhds hM_nhds) hmem)
    exact hy (by simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])
  have hle := integral_abs_sub_le_of_tsupport_subset μ hK_comp
    ((hu_cont.comp (continuous_const.mul continuous_id)).sub hu_cont) hsupp
    (fun y ↦ (hW_left y g⁻¹ hgW).le)
  calc ∫ y, |u (g⁻¹ * y) - u y| ∂μ
      ≤ (ε / ((μ K).toReal + 1)) * (μ K).toReal := hle
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

theorem continuous_integral_abs_modRightTrans_sub [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {u : G → ℝ} (hu_cont : Continuous u) (hu_comp : HasCompactSupport u) :
    Continuous (fun g : G ↦ ∫ y, |modRightTrans g u y - u y| ∂μ) := by
  refine continuous_of_subadditive_continuousAt_one
    (fun g ↦ integral_nonneg fun y ↦ abs_nonneg _) (by simp)
    (fun g ↦ integral_abs_modRightTrans_sub_inv μ hu_cont hu_comp g)
    (fun g h ↦ integral_abs_modRightTrans_sub_mul_le μ hu_cont hu_comp g h) ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM_comp, hM_nhds, _, _⟩ :=
    exists_compact_symm_nhds_one_pow_subset (G := G) (U := Set.univ) Filter.univ_mem 1
  let K := tsupport u * M
  have hK_comp : IsCompact K := hu_comp.mul hM_comp
  have hvol_nn : 0 ≤ (μ K).toReal := ENNReal.toReal_nonneg
  have hL_nn : 0 ≤ ∫ y, |u y| ∂μ := integral_nonneg fun y ↦ abs_nonneg _
  set L : ℝ := ∫ y, |u y| ∂μ
  obtain ⟨W, hW_nhds, _, hW_right⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport hu_cont hu_comp
      (η := ε / (4 * ((μ K).toReal + 1))) (by positivity)
  have hΔ_cont : ContinuousAt (fun g : G ↦ (Measure.modularCharacter g : ℝ)) 1 :=
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).continuousAt
  have hΔ_nhds : {g : G | |(Measure.modularCharacter g : ℝ) - 1| <
      min 1 (ε / (2 * (L + 1)))} ∈ 𝓝 (1 : G) := by
    have hball : Metric.ball (1 : ℝ) (min 1 (ε / (2 * (L + 1)))) ∈ 𝓝 (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (lt_min zero_lt_one (by positivity))
    filter_upwards [hΔ_cont (by simpa using hball)] with g hg
    simpa [Real.dist_eq] using hg
  have hnhds : M ∩ (W⁻¹ ∩ {g : G | |(Measure.modularCharacter g : ℝ) - 1| <
      min 1 (ε / (2 * (L + 1)))}) ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hM_nhds (Filter.inter_mem (by simpa using inv_mem_nhds_one G hW_nhds) hΔ_nhds)
  filter_upwards [hnhds] with g ⟨hgM, hgW, hgΔ⟩
  change |(Measure.modularCharacter g : ℝ) - 1| < min 1 (ε / (2 * (L + 1))) at hgΔ
  rw [Real.dist_eq]
  simp only [modRightTrans_one, sub_self, abs_zero, integral_zero, sub_zero]
  rw [abs_of_nonneg (integral_nonneg fun y ↦ abs_nonneg _)]
  have hΔ_le2 : (Measure.modularCharacter g : ℝ) ≤ 2 := by
    have := (abs_lt.mp (lt_of_lt_of_le hgΔ (min_le_left _ _))).2
    linarith
  have hΔ_eps : |(Measure.modularCharacter g : ℝ) - 1| < ε / (2 * (L + 1)) :=
    lt_of_lt_of_le hgΔ (min_le_right _ _)
  have hsupp : tsupport (fun y ↦ u (y * g⁻¹) - u y) ⊆ K := by
    refine closure_minimal ?_ hK_comp.isClosed
    intro y hy
    by_contra hyK
    have h1 : y * g⁻¹ ∉ tsupport u := fun hmem ↦ hyK (by
      have : y = (y * g⁻¹) * g := by group
      rw [this]
      exact Set.mul_mem_mul hmem hgM)
    have h2 : y ∉ tsupport u := fun hmem ↦ hyK (by
      simpa using Set.mul_mem_mul hmem (mem_of_mem_nhds hM_nhds))
    exact hy (by simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])
  have hint_main : Integrable (fun y ↦ |modRightTrans g u y - u y|) μ :=
    ((continuous_modRightTrans hu_cont g).sub hu_cont).abs.integrable_of_hasCompactSupport
      ((hasCompactSupport_modRightTrans hu_comp g).sub hu_comp).abs
  have hint1 : Integrable (fun y ↦ (Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y|) μ :=
    (((hu_cont.comp (continuous_id.mul continuous_const)).sub hu_cont).abs
      |>.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹)).sub hu_comp).abs).const_mul _
  have hint2 : Integrable (fun y ↦ |(Measure.modularCharacter g : ℝ) - 1| * |u y|) μ :=
    (hu_cont.abs.integrable_of_hasCompactSupport hu_comp.abs).const_mul _
  have hsplit : ∫ y, |modRightTrans g u y - u y| ∂μ ≤
      (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) +
      |(Measure.modularCharacter g : ℝ) - 1| * L := by
    calc ∫ y, |modRightTrans g u y - u y| ∂μ
        ≤ ∫ y, ((Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y| +
            |(Measure.modularCharacter g : ℝ) - 1| * |u y|) ∂μ := by
          refine integral_mono hint_main (hint1.add hint2) fun y ↦ ?_
          have hrew : modRightTrans g u y - u y =
              (Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y) +
                ((Measure.modularCharacter g : ℝ) - 1) * u y := by
            simp only [modRightTrans_apply]; ring
          rw [hrew]
          calc |(Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y) +
                  ((Measure.modularCharacter g : ℝ) - 1) * u y|
              ≤ |(Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y)| +
                  |((Measure.modularCharacter g : ℝ) - 1) * u y| := abs_add_le _ _
            _ = (Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y| +
                  |(Measure.modularCharacter g : ℝ) - 1| * |u y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      _ = (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) +
            |(Measure.modularCharacter g : ℝ) - 1| * L := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hterm1 : (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) < ε / 2 := by
    have hle := integral_abs_sub_le_of_tsupport_subset μ hK_comp
      ((hu_cont.comp (continuous_id.mul continuous_const)).sub hu_cont) hsupp
      (fun y ↦ (hW_right y g⁻¹ hgW).le)
    have hnn_int : 0 ≤ ∫ y, |u (y * g⁻¹) - u y| ∂μ := integral_nonneg fun y ↦ abs_nonneg _
    have h1 : (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) ≤
        2 * ((ε / (4 * ((μ K).toReal + 1))) * (μ K).toReal) :=
      mul_le_mul hΔ_le2 hle hnn_int zero_le_two
    have h2 : 2 * ((ε / (4 * ((μ K).toReal + 1))) * (μ K).toReal) < ε / 2 := by
      have hpos : 0 < (μ K).toReal + 1 := by linarith
      rw [show 2 * (ε / (4 * ((μ K).toReal + 1)) * (μ K).toReal) =
        (ε * (μ K).toReal) / (2 * ((μ K).toReal + 1)) by field_simp [hpos.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hterm2 : |(Measure.modularCharacter g : ℝ) - 1| * L < ε / 2 := by
    have h1 : |(Measure.modularCharacter g : ℝ) - 1| * L ≤ (ε / (2 * (L + 1))) * L :=
      mul_le_mul_of_nonneg_right hΔ_eps.le hL_nn
    have h2 : (ε / (2 * (L + 1))) * L < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  linarith

theorem continuous_convLeft [T2Space G] (μ : Measure G) [μ.IsHaarMeasure] {u ψ : G → ℝ}
    (hu_cont : Continuous u) (hu_comp : HasCompactSupport u)
    (hψ_cont : Continuous ψ) (hψ_comp : HasCompactSupport ψ) :
    Continuous (convLeft μ u ψ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hu_int : Integrable (fun y ↦ |u y|) μ :=
    hu_cont.abs.integrable_of_hasCompactSupport hu_comp.abs
  set L : ℝ := ∫ y, |u y| ∂μ
  have hL_nn : 0 ≤ L := integral_nonneg fun y ↦ abs_nonneg _
  obtain ⟨W, hW_nhds, _, hW_right⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport hψ_cont hψ_comp (η := ε / (L + 1))
      (by positivity)
  have hmem : (fun w ↦ x₀ * w) '' W ∈ 𝓝 x₀ := by
    have hmap := (Homeomorph.mulLeft x₀).map_nhds_eq (1 : G)
    simp only [Homeomorph.coe_mulLeft, mul_one] at hmap
    rw [← hmap]
    exact Filter.image_mem_map hW_nhds
  filter_upwards [hmem] with x hx
  rcases hx with ⟨w, hw, rfl⟩
  rw [Real.dist_eq]
  have h1 : Integrable (fun y ↦ u y * ψ (y⁻¹ * (x₀ * w))) μ :=
    (hu_cont.mul (hψ_cont.comp (continuous_inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport hu_comp.mul_right
  have h2 : Integrable (fun y ↦ u y * ψ (y⁻¹ * x₀)) μ :=
    (hu_cont.mul (hψ_cont.comp (continuous_inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport hu_comp.mul_right
  have hsub : convLeft μ u ψ (x₀ * w) - convLeft μ u ψ x₀ =
      ∫ y, u y * (ψ ((y⁻¹ * x₀) * w) - ψ (y⁻¹ * x₀)) ∂μ := by
    rw [convLeft_apply, convLeft_apply, ← integral_sub h1 h2]
    congr 1; ext y; rw [mul_assoc, mul_sub]
  rw [hsub]
  calc |∫ y, u y * (ψ ((y⁻¹ * x₀) * w) - ψ (y⁻¹ * x₀)) ∂μ|
      ≤ ∫ y, |u y * (ψ ((y⁻¹ * x₀) * w) - ψ (y⁻¹ * x₀))| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ u y * (ψ ((y⁻¹ * x₀) * w) - ψ (y⁻¹ * x₀)))
    _ ≤ ∫ y, |u y| * (ε / (L + 1)) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all μ fun y ↦ abs_nonneg _)
            (hu_int.mul_const _) (ae_of_all μ fun y ↦ ?_)
          dsimp only
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hW_right (y⁻¹ * x₀) w hw).le (abs_nonneg _)
    _ = L * (ε / (L + 1)) := integral_mul_const _ _
    _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith

omit [LocallyCompactSpace G] in
theorem integral_abs_leftTrans_sub_normalized_le [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {V₀ K₀ : Set G} (hV₀_comp : IsCompact V₀) (hK₀_comp : IsCompact K₀) (h1K₀ : (1 : G) ∈ K₀)
    {f : G → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ setPow V₀ 3)
    {I : ℝ} (hI_pos : 0 < I) {g : G} (hgK₀ : g ∈ K₀) {Lip : ℝ}
    (hLip : ∀ y, |f (g⁻¹ * y) - f y| ≤ Lip) :
    ∫ y, |(fun z ↦ f z / I) (g⁻¹ * y) - (fun z ↦ f z / I) y| ∂μ ≤
      (Lip / I) * (μ (K₀ * setPow V₀ 3)).toReal := by
  have hcomp : IsCompact (K₀ * setPow V₀ 3) := hK₀_comp.mul (isCompact_setPow hV₀_comp 3)
  have hsupp : tsupport (fun y ↦ f (g⁻¹ * y) / I - f y / I) ⊆ K₀ * setPow V₀ 3 := by
    refine closure_minimal ?_ hcomp.isClosed
    intro y hy
    by_contra hyK
    have h1 : g⁻¹ * y ∉ tsupport f := fun hmem ↦ hyK (by
      have : y = g * (g⁻¹ * y) := by group
      rw [this]
      exact Set.mul_mem_mul hgK₀ (hf_supp hmem))
    have h2 : y ∉ tsupport f := fun hmem ↦ hyK (by
      simpa using Set.mul_mem_mul h1K₀ (hf_supp hmem))
    exact hy (by simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])
  refine integral_abs_sub_le_of_tsupport_subset μ hcomp
    ((hf_cont.comp (continuous_const.mul continuous_id)).div_const I |>.sub
      (hf_cont.div_const I)) hsupp fun y ↦ ?_
  change |f (g⁻¹ * y) / I - f y / I| ≤ Lip / I
  rw [← sub_div, abs_div, abs_of_pos hI_pos]
  exact div_le_div_of_nonneg_right (hLip y) hI_pos.le

theorem integral_abs_modRightTrans_sub_normalized_le [T2Space G] (μ : Measure G)
    [μ.IsHaarMeasure] {V₀ K₀ : Set G} (hV₀_comp : IsCompact V₀) (hK₀_comp : IsCompact K₀)
    (h1K₀ : (1 : G) ∈ K₀) {f : G → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_supp : tsupport f ⊆ setPow V₀ 3) (hI_pos : 0 < ∫ y, f y ∂μ)
    {g : G} (hgK₀ : g ∈ K₀) {MΔ Lip Δlip : ℝ} (hΔ_le : (Measure.modularCharacter g : ℝ) ≤ MΔ)
    (hLip : ∀ y, |f (y * g⁻¹) - f y| ≤ Lip)
    (hΔlip : |(Measure.modularCharacter g : ℝ) - 1| ≤ Δlip) :
    ∫ y, |modRightTrans g (fun z ↦ f z / ∫ w, f w ∂μ) y - (f y / ∫ w, f w ∂μ)| ∂μ ≤
      MΔ * (Lip / ∫ w, f w ∂μ) * (μ (setPow V₀ 3 * K₀)).toReal + Δlip := by
  set I := ∫ w, f w ∂μ
  let u : G → ℝ := fun z ↦ f z / I
  have hu_cont : Continuous u := hf_cont.div_const I
  have hf_comp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_setPow hV₀_comp 3) (subset_tsupport f |>.trans hf_supp)
  have hu_comp : HasCompactSupport u := hf_comp.comp_left (g := fun r ↦ r / I) (zero_div I)
  have hu_abs_int : ∫ y, |u y| ∂μ = 1 := by
    have heq : (fun y ↦ |u y|) = fun y ↦ f y / I := by
      ext y; exact abs_of_nonneg (div_nonneg (hf_nn y) hI_pos.le)
    rw [heq, integral_div, div_self hI_pos.ne']
  have hcomp : IsCompact (setPow V₀ 3 * K₀) := (isCompact_setPow hV₀_comp 3).mul hK₀_comp
  have hsupp : tsupport (fun y ↦ u (y * g⁻¹) - u y) ⊆ setPow V₀ 3 * K₀ := by
    refine closure_minimal ?_ hcomp.isClosed
    intro y hy
    by_contra hyK
    have h1 : y * g⁻¹ ∉ tsupport f := fun hmem ↦ hyK (by
      have : y = (y * g⁻¹) * g := by group
      rw [this]
      exact Set.mul_mem_mul (hf_supp hmem) hgK₀)
    have h2 : y ∉ tsupport f := fun hmem ↦ hyK (by
      simpa using Set.mul_mem_mul (hf_supp hmem) h1K₀)
    exact hy (by simp [u, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])
  have hint_main : Integrable (fun y ↦ |modRightTrans g u y - u y|) μ :=
    ((continuous_modRightTrans hu_cont g).sub hu_cont).abs.integrable_of_hasCompactSupport
      ((hasCompactSupport_modRightTrans hu_comp g).sub hu_comp).abs
  have hint1 : Integrable (fun y ↦ (Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y|) μ :=
    (((hu_cont.comp (continuous_id.mul continuous_const)).sub hu_cont).abs
      |>.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹)).sub hu_comp).abs).const_mul _
  have hint2 : Integrable (fun y ↦ |(Measure.modularCharacter g : ℝ) - 1| * |u y|) μ :=
    (hu_cont.abs.integrable_of_hasCompactSupport hu_comp.abs).const_mul _
  have hsplit : ∫ y, |modRightTrans g u y - u y| ∂μ ≤
      (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) +
      |(Measure.modularCharacter g : ℝ) - 1| * 1 := by
    calc ∫ y, |modRightTrans g u y - u y| ∂μ
        ≤ ∫ y, ((Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y| +
            |(Measure.modularCharacter g : ℝ) - 1| * |u y|) ∂μ := by
          refine integral_mono hint_main (hint1.add hint2) fun y ↦ ?_
          have hrew : modRightTrans g u y - u y =
              (Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y) +
                ((Measure.modularCharacter g : ℝ) - 1) * u y := by
            simp only [modRightTrans_apply]; ring
          rw [hrew]
          calc |(Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y) +
                  ((Measure.modularCharacter g : ℝ) - 1) * u y|
              ≤ |(Measure.modularCharacter g : ℝ) * (u (y * g⁻¹) - u y)| +
                  |((Measure.modularCharacter g : ℝ) - 1) * u y| := abs_add_le _ _
            _ = (Measure.modularCharacter g : ℝ) * |u (y * g⁻¹) - u y| +
                  |(Measure.modularCharacter g : ℝ) - 1| * |u y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      _ = (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) +
            |(Measure.modularCharacter g : ℝ) - 1| * (∫ y, |u y| ∂μ) := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ = (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) +
            |(Measure.modularCharacter g : ℝ) - 1| * 1 := by
          rw [hu_abs_int]
  have hdiff : ∫ y, |u (y * g⁻¹) - u y| ∂μ ≤ (Lip / I) * (μ (setPow V₀ 3 * K₀)).toReal := by
    refine integral_abs_sub_le_of_tsupport_subset μ hcomp
      ((hu_cont.comp (continuous_id.mul continuous_const)).sub hu_cont) hsupp fun y ↦ ?_
    change |f (y * g⁻¹) / I - f y / I| ≤ Lip / I
    rw [← sub_div, abs_div, abs_of_pos hI_pos]
    exact div_le_div_of_nonneg_right (hLip y) hI_pos.le
  have hterm1 : (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ) ≤
      MΔ * (Lip / I) * (μ (setPow V₀ 3 * K₀)).toReal := by
    have hnn_int : 0 ≤ ∫ y, |u (y * g⁻¹) - u y| ∂μ := integral_nonneg fun y ↦ abs_nonneg _
    have hMΔ_nn : 0 ≤ MΔ := le_trans (NNReal.coe_nonneg _) hΔ_le
    calc (Measure.modularCharacter g : ℝ) * (∫ y, |u (y * g⁻¹) - u y| ∂μ)
        ≤ MΔ * ((Lip / I) * (μ (setPow V₀ 3 * K₀)).toReal) :=
            mul_le_mul hΔ_le hdiff hnn_int hMΔ_nn
      _ = MΔ * (Lip / I) * (μ (setPow V₀ 3 * K₀)).toReal := by ring
  linarith

end HaarEstimates

section EscapeSubadditivity

private theorem finite_words_of_length_le {G : Type*} (F : Finset G) :
    ∀ L : ℕ, {w : List G | (∀ h ∈ w, h ∈ F) ∧ w.length ≤ L}.Finite
  | 0 => by
      refine (Set.finite_singleton ([] : List G)).subset fun w hw ↦ ?_
      simp only [mem_singleton_iff]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw.2)
  | L + 1 => by
      have hprev := finite_words_of_length_le F L
      have hprod : ((F : Set G) ×ˢ {w : List G | (∀ h ∈ w, h ∈ F) ∧ w.length ≤ L}).Finite :=
        F.finite_toSet.prod hprev
      refine ((Set.finite_singleton ([] : List G)).union
        (hprod.image fun p : G × List G ↦ p.1 :: p.2)).subset fun w hw ↦ ?_
      cases w with
      | nil => exact Or.inl rfl
      | cons a t =>
          refine Or.inr ⟨(a, t), ⟨hw.1 a (by simp), fun h hh ↦ hw.1 h (by simp [hh]), ?_⟩, rfl⟩
          exact Nat.le_of_succ_le_succ hw.2

private theorem exists_min_weight_word {G : Type*} [Group G] {F : Finset G} {α : G → ℝ}
    {α_min B : ℝ} (hmin_pos : 0 < α_min) (hF_ge : ∀ h ∈ F, α_min ≤ α h)
    {P : G → Prop} (hex : ∃ w : List G, (∀ h ∈ w, h ∈ F) ∧ (w.map α).sum ≤ B ∧ P w.prod) :
    ∃ w : List G, (∀ h ∈ w, h ∈ F) ∧ (w.map α).sum ≤ B ∧ P w.prod ∧
      ∀ v : List G, (∀ h ∈ v, h ∈ F) → P v.prod → (w.map α).sum ≤ (v.map α).sum := by
  have hlen_bound : ∀ w : List G, (∀ h ∈ w, h ∈ F) → (w.length : ℝ) * α_min ≤ (w.map α).sum := by
    intro w hw
    induction w with
    | nil => simp
    | cons a t ih =>
        have ha : α_min ≤ α a := hF_ge a (hw a (by simp))
        have ht := ih (fun h hh ↦ hw h (by simp [hh]))
        simp only [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons]
        linarith
  set Lmax : ℕ := Nat.floor (max B 0 / α_min)
  let S : Set (List G) := {w : List G | (∀ h ∈ w, h ∈ F) ∧ (w.map α).sum ≤ B ∧ P w.prod}
  have hS_sub : S ⊆ {w : List G | (∀ h ∈ w, h ∈ F) ∧ w.length ≤ Lmax} := by
    intro w ⟨hwF, hwB, _⟩
    refine ⟨hwF, ?_⟩
    have h1 : (w.length : ℝ) * α_min ≤ max B 0 :=
      le_trans (hlen_bound w hwF) (hwB.trans (le_max_left B 0))
    have h2 : (w.length : ℝ) ≤ max B 0 / α_min := (le_div_iff₀ hmin_pos).mpr h1
    exact Nat.le_floor h2
  have hS_fin : S.Finite := (finite_words_of_length_le F Lmax).subset hS_sub
  have hS_ne : S.Nonempty := hex
  let Sf : Finset (List G) := hS_fin.toFinset
  have hSf_ne : Sf.Nonempty := by
    rcases hS_ne with ⟨w, hw⟩
    exact ⟨w, hS_fin.mem_toFinset.mpr hw⟩
  obtain ⟨w, hwSf, hw_min⟩ := Sf.exists_min_image (fun v : List G ↦ (v.map α).sum) hSf_ne
  have hwS : w ∈ S := hS_fin.mem_toFinset.mp hwSf
  refine ⟨w, hwS.1, hwS.2.1, hwS.2.2, fun v hvF hvP ↦ ?_⟩
  by_cases hvB : (v.map α).sum ≤ B
  · exact hw_min v (hS_fin.mem_toFinset.mpr ⟨hvF, hvB, hvP⟩)
  · push Not at hvB
    exact le_trans hwS.2.1 hvB.le

/-- **Escape subadditivity**: in any locally compact Hausdorff topological group `G`, if `K₀` is a
compact symmetric identity neighborhood containing no nontrivial subgroup and `V₀` is a compact
symmetric identity neighborhood with `setPow V₀ 4 ⊆ K₀`, then there exists `ε₀ > 0` such that
every finite word whose `escapeNorm K₀`-weights sum to at most `ε₀` has product inside `V₀`. -/
theorem exists_escapeNorm_word_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {K₀ V₀ : Set G}
    (hK₀_comp : IsCompact K₀) (hK₀_nhds : K₀ ∈ 𝓝 (1 : G)) (hK₀_sym : K₀⁻¹ = K₀)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K₀ → H = ⊥)
    (hV₀_comp : IsCompact V₀) (hV₀_nhds : V₀ ∈ 𝓝 (1 : G)) (hV₀_sym : V₀⁻¹ = V₀)
    (hV₀_pow4 : setPow V₀ 4 ⊆ K₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ l : List G, (l.map (escapeNorm K₀)).sum ≤ ε₀ → l.prod ∈ V₀ := by
  classical
  have h1K₀ : (1 : G) ∈ K₀ := mem_of_mem_nhds hK₀_nhds
  have h1V₀ : (1 : G) ∈ V₀ := mem_of_mem_nhds hV₀_nhds
  let α : G → ℝ := escapeNorm K₀
  have hα_one : α 1 = 0 := escapeNorm_one h1K₀
  have hα_nn : ∀ g, 0 ≤ α g := escapeNorm_nonneg K₀
  have hα_sym : ∀ g, α g⁻¹ = α g := escapeNorm_inv K₀
  -- Fixed bump function `ψ` supported in `V₀` and uniform Haar constants independent of `δ`.
  obtain ⟨ψ, hψ1, hψIcc, hψsym, hψ_comp, hψ_tsupp, hIψ_pos⟩ :=
    exists_symm_bump_nhds_one μ hV₀_nhds
  set Iψ : ℝ := ∫ y, ψ y ∂μ
  have hψ2_pos : 0 < ∫ y, (ψ y) ^ 2 ∂μ :=
    (ψ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hψ_comp.comp_left (g := fun r : ℝ ↦ r ^ 2) (zero_pow (by norm_num : 2 ≠ 0)))
      (fun y ↦ sq_nonneg _) (x := (1 : G)) (by simp [hψ1])
  have hV3_pos : 0 < (μ (setPow V₀ 3)).toReal := by
    have hV3_nhds : setPow V₀ 3 ∈ 𝓝 (1 : G) := Filter.mem_of_superset hV₀_nhds (by
      simpa [setPow_one] using setPow_mono_le h1V₀ (show 1 ≤ 3 by omega))
    have hne0 : μ (setPow V₀ 3) ≠ 0 := by
      have hopen := (isOpen_interior.measure_pos μ
        ⟨1, mem_interior_iff_mem_nhds.mpr hV3_nhds⟩).ne'
      exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hopen) (measure_mono interior_subset))
    have hneTop : μ (setPow V₀ 3) ≠ ⊤ := (isCompact_setPow hV₀_comp 3).measure_lt_top.ne
    exact ENNReal.toReal_pos hne0 hneTop
  set c₀ : ℝ := (∫ y, (ψ y) ^ 2 ∂μ) / (μ (setPow V₀ 3)).toReal
  have hc₀_pos : 0 < c₀ := div_pos hψ2_pos hV3_pos
  obtain ⟨N, hN_pos, hN_esc⟩ :=
    nss_no_rapid_escape hK₀_comp hNSS isOpen_interior (mem_interior_iff_mem_nhds.mpr hV₀_nhds)
  obtain ⟨MΔ_raw, hMΔ_raw⟩ := hK₀_comp.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).continuousOn
  set MΔ : ℝ := max MΔ_raw 1
  have hMΔ_bound : ∀ g ∈ K₀, (Measure.modularCharacter g : ℝ) ≤ MΔ := fun g hg ↦ by
    have h := hMΔ_raw g hg
    dsimp only [Function.comp_apply] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨CΔ, hCΔ_nn, hCΔ_bound⟩ := exists_modularCharacter_sub_one_le hK₀_comp h1K₀
  set Mvol : ℝ := (μ (setPow V₀ 3 * K₀)).toReal
  have hMvol_nn : 0 ≤ Mvol := ENNReal.toReal_nonneg
  set C₂ : ℝ := MΔ * Mvol / Iψ + CΔ
  have hC₂_nn : 0 ≤ C₂ := by
    have hMΔ_nn : 0 ≤ MΔ := le_trans zero_le_one (le_max_right _ _)
    positivity
  set η : ℝ := c₀ / (4 * (N : ℝ) * (2 + C₂) + 1)
  have hη_pos : 0 < η := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    positivity
  obtain ⟨W, hW_nhds, hW_left, _⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport ψ.continuous hψ_comp hη_pos
  obtain ⟨W', hW'_nhds, hW'_conj⟩ := exists_nhds_one_conj_subset_of_isCompact hK₀_comp hW_nhds
  obtain ⟨NW, hNW_pos, hNW_esc⟩ :=
    nss_no_rapid_escape hK₀_comp hNSS isOpen_interior (mem_interior_iff_mem_nhds.mpr hW'_nhds)
  -- Choose `δ > 0` small enough that `δ < 1/2` and `NW * √δ ≤ 1/2`.
  set δ : ℝ := min (1 / 4) (1 / (4 * ((NW : ℝ) ^ 2)))
  have hNW_posR : (0 : ℝ) < (NW : ℝ) := by exact_mod_cast hNW_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_NW : δ ≤ 1 / (4 * (NW : ℝ) ^ 2) := min_le_right _ _
  have hsqrt_le : Real.sqrt δ ≤ 1 / (2 * (NW : ℝ)) := by
    have h1 : Real.sqrt δ ≤ Real.sqrt (1 / (4 * (NW : ℝ) ^ 2)) := Real.sqrt_le_sqrt hδ_le_NW
    have h2 : Real.sqrt (1 / (4 * (NW : ℝ) ^ 2)) = 1 / (2 * (NW : ℝ)) := by
      rw [show (1 : ℝ) / (4 * (NW : ℝ) ^ 2) = (1 / (2 * (NW : ℝ))) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    exact h1.trans_eq h2
  -- Prove `ε₀ = δ` works by contradiction.
  refine ⟨δ, hδ_pos, ?_⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨l₀, hl₀_sum, hl₀_out⟩ := hbad
  -- Strip `1`s from `l₀` and build the finite symmetric alphabet `F`.
  let p : G → Bool := fun g ↦ decide (g ≠ 1)
  have hfilt_prod : ∀ s : List G, (s.filter p).prod = s.prod := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
        by_cases ha : a = 1
        · subst ha
          have hp : p 1 = false := by simp [p]
          simp [hp, ih]
        · have hp : p a = true := by simp [p, ha]
          simp [hp, ih]
  have hfilt_sum : ∀ s : List G, ((s.filter p).map α).sum = (s.map α).sum := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
        by_cases ha : a = 1
        · subst ha
          have hp : p 1 = false := by simp [p]
          simp [hp, hα_one, ih]
        · have hp : p a = true := by simp [p, ha]
          simp [hp, ih]
  let l : List G := l₀.filter p
  have hl_ne1 : ∀ g ∈ l, g ≠ 1 := fun g hg ↦ by
    simpa [l, p] using (List.mem_filter.mp hg).2
  have hl_prod : l.prod = l₀.prod := hfilt_prod l₀
  have hl_sum : (l.map α).sum = (l₀.map α).sum := hfilt_sum l₀
  have hl_sum_le : (l.map α).sum ≤ δ := hl_sum.le.trans hl₀_sum
  have hl_out : l.prod ∉ V₀ := hl_prod.symm ▸ hl₀_out
  let F : Finset G := l.toFinset ∪ l.toFinset.image Inv.inv
  have hF_ne1 : ∀ h ∈ F, h ≠ 1 := by
    intro h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · exact hl_ne1 h (List.mem_toFinset.mp h1)
    · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      exact inv_ne_one.mpr (hl_ne1 a (List.mem_toFinset.mp ha))
  have hF_sym : ∀ h, h ∈ F → h⁻¹ ∈ F := by
    intro h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ ha
  have hF_le_δ : ∀ h ∈ F, α h ≤ δ := by
    have hmem_le : ∀ (s : List G) (a : G), a ∈ s → α a ≤ (s.map α).sum := by
      intro s a ha
      induction s with
      | nil => simp at ha
      | cons b t ih =>
          rcases List.mem_cons.mp ha with rfl | ht
          · simp only [List.map_cons, List.sum_cons]
            have ht_nn : 0 ≤ (t.map α).sum := List.sum_nonneg (fun r hr ↦ by
              rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact hα_nn x)
            linarith
          · simp only [List.map_cons, List.sum_cons]
            linarith [hα_nn b, ih ht]
    intro h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · exact (hmem_le l h (List.mem_toFinset.mp h1)).trans hl_sum_le
    · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      rw [hα_sym a]
      exact (hmem_le l a (List.mem_toFinset.mp ha)).trans hl_sum_le
  have hF_ne : F.Nonempty := by
    cases hl_nil : l with
    | nil =>
        exfalso
        rw [hl_nil, List.prod_nil] at hl_out
        exact hl_out h1V₀
    | cons a t =>
        exact ⟨a, Finset.mem_union_left _ (List.mem_toFinset.mpr (by simp [hl_nil]))⟩
  obtain ⟨hmin_el, hhmin_mem, hhmin_le⟩ := F.exists_min_image α hF_ne
  set α_min : ℝ := α hmin_el
  have hα_min_pos : 0 < α_min := escapeNorm_pos_of_ne_one h1K₀ hNSS (hF_ne1 hmin_el hhmin_mem)
  -- Find minimum-weight word `v` over `F` escaping `V₀`.
  obtain ⟨v, hvF, hv_le_δ, hv_outV, hv_min⟩ :=
    exists_min_weight_word hα_min_pos hhmin_le (B := δ) (P := fun x ↦ x ∉ V₀)
      ⟨l, fun h hh ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr hh), hl_sum_le, hl_out⟩
  set mV : ℝ := (v.map α).sum
  have hmV_pos : 0 < mV := by
    cases hv_nil : v with
    | nil =>
        exfalso
        rw [hv_nil, List.prod_nil] at hv_outV
        exact hv_outV h1V₀
    | cons a t =>
        have ha_pos : 0 < α a := escapeNorm_pos_of_ne_one h1K₀ hNSS
          (hF_ne1 a (hvF a (by simp [hv_nil])))
        have ht_nn : 0 ≤ (t.map α).sum := List.sum_nonneg (fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact hα_nn x)
        simp only [mV, hv_nil, List.map_cons, List.sum_cons]
        linarith
  -- Some power `(v.prod) ^ r` with `1 ≤ r ≤ N` leaves `K₀`.
  have hex_r : ∃ r : ℕ, r ≤ N ∧ (v.prod) ^ r ∉ K₀ := by
    by_contra hall
    push Not at hall
    have htriple : setPow ({1, v.prod, (v.prod)⁻¹} : Set G) N ⊆ K₀ := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := setPow_triple_subset_zpow v.prod N hx
      cases j with
      | ofNat k =>
          simpa using hall k (by simpa using hj)
      | negSucc k =>
          rw [zpow_negSucc, ← hK₀_sym]
          exact Set.inv_mem_inv.mpr (hall (k + 1) (by simpa using hj))
    have h1 := hN_esc {1, v.prod, (v.prod)⁻¹} N 1 (by simp) (symm_triple v.prod) htriple
      (by omega)
    have hv_in : v.prod ∈ setPow ({1, v.prod, (v.prod)⁻¹} : Set G) 1 := by
      rw [setPow_one]; simp
    exact hv_outV (interior_subset (h1 hv_in))
  obtain ⟨r, hr_le, hr_out⟩ := hex_r
  let w₀ : List G := (List.replicate r v).flatten
  have hw₀_F : ∀ h ∈ w₀, h ∈ F := by
    intro h hh
    rcases List.mem_flatten.mp hh with ⟨s, hs, hhs⟩
    have hsv : s = v := (List.mem_replicate.mp hs).2
    exact hvF h (hsv ▸ hhs)
  have hw₀_prod : w₀.prod = v.prod ^ r := by
    clear hr_out hr_le hw₀_F
    induction r with
    | zero => simp [w₀]
    | succ k ih => simp [w₀, List.replicate_succ, pow_succ', ih]
  have hw₀_sum : (w₀.map α).sum = (r : ℝ) * mV := by
    clear hr_out hr_le hw₀_F hw₀_prod
    induction r with
    | zero => simp [w₀]
    | succ k ih =>
        simp only [w₀, List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append,
          Nat.cast_succ, add_mul, one_mul]
        linarith [ih]
  have hw₀_le : (w₀.map α).sum ≤ (N : ℝ) * mV := by
    rw [hw₀_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le) hmV_pos.le
  -- Pick minimum-weight word `w` over `F` escaping `K₀`.
  obtain ⟨w, hwF, hw_le, hw_outK, hw_min⟩ :=
    exists_min_weight_word hα_min_pos hhmin_le (B := (N : ℝ) * mV) (P := fun x ↦ x ∉ K₀)
      ⟨w₀, hw₀_F, hw₀_le, hw₀_prod.symm ▸ hr_out⟩
  -- Build Gleason weight function `f` for `α_F` and `ε_F = mV / 2`.
  set εF : ℝ := mV / 2
  have hεF_pos : 0 < εF := by positivity
  have hεF_le : εF ≤ δ / 2 := by dsimp only [εF]; linarith [hv_le_δ]
  let αF : G → ℝ := fun g ↦ if g = 1 then 0 else if g ∈ F then α g else 1
  have hαF_nn : ∀ g, 0 ≤ αF g := fun g ↦ by
    dsimp only [αF]
    split_ifs <;> [exact le_rfl; exact hα_nn g; exact zero_le_one]
  have hαF_sym : ∀ g, αF g⁻¹ = αF g := fun g ↦ by
    dsimp only [αF]
    by_cases hg1 : g = 1
    · subst hg1; simp
    · have hginv1 : g⁻¹ ≠ 1 := inv_ne_one.mpr hg1
      simp only [hginv1, hg1, ↓reduceIte]
      by_cases hgF : g ∈ F
      · simp only [hF_sym g hgF, hgF, ↓reduceIte, hα_sym g]
      · have hginvF : g⁻¹ ∉ F := fun h ↦ hgF (by simpa using hF_sym g⁻¹ h)
        simp only [hginvF, hgF, ↓reduceIte]
  have hword_F : ∀ s ≤ εF, ∀ y : G, HasWordWeight αF s y → y ∈ V₀ := by
    rintro s hs y ⟨t, rfl, ht⟩
    have ht_le : (t.map αF).sum ≤ εF := ht.trans hs
    have ht_mem : ∀ g ∈ t, g = 1 ∨ g ∈ F := by
      intro g hg
      by_contra hnot
      push Not at hnot
      have hg_val : αF g = 1 := by simp [αF, hnot.1, hnot.2]
      have hge1 : (1 : ℝ) ≤ (t.map αF).sum := by
        have hstep : ∀ (u : List G), g ∈ u → αF g ≤ (u.map αF).sum := by
          intro u hu
          induction u with
          | nil => simp at hu
          | cons b rest ih =>
              rcases List.mem_cons.mp hu with rfl | hrest
              · simp only [List.map_cons, List.sum_cons]
                have hrest_nn : 0 ≤ (rest.map αF).sum := List.sum_nonneg fun r hr ↦ by
                  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact hαF_nn x
                linarith
              · simp only [List.map_cons, List.sum_cons]
                linarith [hαF_nn b, ih hrest]
        rw [← hg_val]; exact hstep t hg
      linarith
    let t' := t.filter p
    have ht'_prod : t'.prod = t.prod := hfilt_prod t
    have ht'_F : ∀ g ∈ t', g ∈ F := fun g hg ↦ by
      have hm := List.mem_filter.mp hg
      have hne : g ≠ 1 := by simpa [p] using hm.2
      exact (ht_mem g hm.1).resolve_left hne
    have ht'_sum : (t'.map α).sum = (t.map αF).sum := by
      clear ht ht_le ht'_prod ht'_F
      induction t with
      | nil => simp [t']
      | cons a rest ih =>
          have ha_or := ht_mem a (by simp)
          have ih' := ih (fun g hg ↦ ht_mem g (by simp [hg]))
          by_cases ha : a = 1
          · subst ha
            have hp : p 1 = false := by simp [p]
            have hαF1 : αF 1 = 0 := by simp [αF]
            simpa [t', hp, hαF1] using ih'
          · have haF : a ∈ F := ha_or.resolve_left ha
            have hp : p a = true := by simp [p, ha]
            have hαFa : αF a = α a := by simp [αF, ha, haF]
            simpa [t', hp, hαFa] using ih'
    by_contra hout
    have hmin_v := hv_min t' ht'_F (ht'_prod.symm ▸ hout)
    dsimp only [εF] at ht_le
    linarith
  let f : G → ℝ := gleasonWeightFun αF εF ψ
  have hf_Icc : ∀ x, f x ∈ Icc (0 : ℝ) 1 := gleasonWeightFun_mem_Icc hεF_pos hψIcc
  have hf_ge_ψ : ∀ x, ψ x ≤ f x := le_gleasonWeightFun hεF_pos hψIcc
  have hf_supp : tsupport f ⊆ setPow V₀ 3 :=
    tsupport_gleasonWeightFun_subset hεF_pos hV₀_comp hV₀_sym hword_F hψIcc hψ_tsupp
  have hf_cont : Continuous f :=
    continuous_gleasonWeightFun hεF_pos hV₀_comp hword_F ψ.continuous hψ_comp hψIcc
  have hf_comp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_setPow hV₀_comp 3) (subset_tsupport f |>.trans hf_supp)
  set If : ℝ := ∫ y, f y ∂μ
  have hIf_ge : Iψ ≤ If :=
    integral_mono (ψ.continuous.integrable_of_hasCompactSupport hψ_comp)
      (hf_cont.integrable_of_hasCompactSupport hf_comp) hf_ge_ψ
  have hIf_pos : 0 < If := lt_of_lt_of_le hIψ_pos hIf_ge
  have hIf_le : If ≤ (μ (setPow V₀ 3)).toReal := by
    have h1 := integral_abs_sub_le_of_tsupport_subset μ (isCompact_setPow hV₀_comp 3)
      hf_cont hf_supp (M := 1) (fun y ↦ by rw [abs_of_nonneg (hf_Icc y).1]; exact (hf_Icc y).2)
    have heq : ∫ y, |f y| ∂μ = If := by
      congr 1; ext y; exact abs_of_nonneg (hf_Icc y).1
    linarith
  let u : G → ℝ := fun y ↦ f y / If
  have hu_cont : Continuous u := hf_cont.div_const If
  have hu_comp : HasCompactSupport u := hf_comp.comp_left (g := fun r ↦ r / If) (zero_div If)
  have hu_abs_int : ∫ y, |u y| ∂μ = 1 := by
    have heq : (fun y ↦ |u y|) = fun y ↦ f y / If := by
      ext y; exact abs_of_nonneg (div_nonneg (hf_Icc y).1 hIf_pos.le)
    rw [heq, integral_div, div_self hIf_pos.ne']
  -- Lower bound at `x = 1`: `convLeft μ u ψ 1 ≥ c₀` and `convLeft μ u (L_{w.prod} ψ) 1 = 0`.
  have hconv_low : c₀ ≤ convLeft μ u ψ 1 := by
    have heq_conv : convLeft μ u ψ 1 = ∫ y, u y * ψ y ∂μ := by
      rw [convLeft_apply]
      congr 1; ext y; rw [mul_one, hψsym y]
    rw [heq_conv]
    have hge_sq : (∫ y, (ψ y) ^ 2 ∂μ) / If ≤ ∫ y, u y * ψ y ∂μ := by
      rw [← integral_div]
      refine integral_mono
        (((ψ.continuous.pow 2).div_const If).integrable_of_hasCompactSupport
          ((hψ_comp.comp_left (g := fun r : ℝ ↦ r ^ 2)
            (zero_pow (by norm_num : 2 ≠ 0))).comp_left (g := fun r ↦ r / If) (zero_div If)))
        ((hu_cont.mul ψ.continuous).integrable_of_hasCompactSupport hu_comp.mul_right) fun y ↦ ?_
      change (ψ y) ^ 2 / If ≤ (f y / If) * ψ y
      rw [div_mul_eq_mul_div, sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hf_ge_ψ y) (hψIcc y).1) hIf_pos.le
    have hdiv_le : c₀ ≤ (∫ y, (ψ y) ^ 2 ∂μ) / If :=
      div_le_div_of_nonneg_left hψ2_pos.le hIf_pos hIf_le
    exact hdiv_le.trans hge_sq
  have hconv_zero : convLeft μ u (leftTrans w.prod ψ) 1 = 0 := by
    rw [convLeft_apply]
    simp only [leftTrans_apply]
    have hpt : ∀ y : G, u y * ψ (w.prod⁻¹ * (y⁻¹ * 1)) = 0 := fun y ↦ by
      by_cases hy : y ∈ setPow V₀ 3
      · have harg_not : w.prod⁻¹ * (y⁻¹ * 1) ∉ tsupport ψ := fun hmem ↦ by
          have hV : w.prod⁻¹ * (y⁻¹ * 1) ∈ V₀ := hψ_tsupp hmem
          have hVinv : (w.prod⁻¹ * (y⁻¹ * 1))⁻¹ ∈ V₀ := by
            rw [← hV₀_sym]; exact Set.inv_mem_inv.mpr hV
          have hyinv : y⁻¹ ∈ setPow V₀ 3 := inv_mem_setPow hV₀_sym hy
          have hdecomp : w.prod = y⁻¹ * (w.prod⁻¹ * (y⁻¹ * 1))⁻¹ := by group
          have hw4 : w.prod ∈ setPow V₀ 4 := by
            rw [hdecomp, show (4 : ℕ) = 3 + 1 by rfl, setPow_add, setPow_one]
            exact Set.mul_mem_mul hyinv hVinv
          exact hw_outK (hV₀_pow4 hw4)
        rw [image_eq_zero_of_notMem_tsupport harg_not, mul_zero]
      · have hy_not : y ∉ tsupport f := fun hmem ↦ hy (hf_supp hmem)
        have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy_not
        simp [u, hfy]
    simp_rw [hpt]
    exact integral_zero _ _
  -- Uniform single-step bound for every letter `h ∈ F` and every `q ∈ K₀`.
  have hstep_letter : ∀ h ∈ F, ∀ q ∈ K₀,
      |convLeft μ u (fun z ↦ leftTrans h (leftTrans q ψ) z - leftTrans q ψ z) 1| ≤
        (2 + C₂) * (α h / εF) * η := by
    intro h hhF q hqK
    have hh_ne1 : h ≠ 1 := hF_ne1 h hhF
    have hh_le_δ : α h ≤ δ := hF_le_δ h hhF
    obtain ⟨nh, hnh_pos, hαh_eq, hnh_in, _⟩ := escapeNorm_witness h1K₀ hK₀_sym hNSS hh_ne1
    have hnh_ge4 : 4 ≤ nh := by
      have h1 : 1 / (nh : ℝ) ≤ 1 / 4 := by rw [← hαh_eq]; exact hh_le_δ.trans hδ_le_quarter
      have hnh_posR : (0 : ℝ) < (nh : ℝ) := by exact_mod_cast hnh_pos
      have h4 : (4 : ℝ) ≤ (nh : ℝ) := by
        rw [one_div_le_one_div hnh_posR (by norm_num)] at h1
        exact h1
      exact_mod_cast h4
    have hh_inK : h ∈ K₀ := by
      simpa using hnh_in 1 (by simp; omega)
    have hΔlip : |(Measure.modularCharacter h : ℝ) - 1| ≤ CΔ * α h := by
      have hm1 : 1 ≤ nh - 1 := by omega
      have hpow : ∀ j : ℤ, j.natAbs ≤ nh - 1 → h ^ j ∈ K₀ := fun j hj ↦
        hnh_in j (by omega)
      have hbound := hCΔ_bound h (nh - 1) hm1 hpow
      have hcast : ((nh - 1 : ℕ) : ℝ) + 1 = (nh : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      rw [hcast, div_eq_mul_one_div, ← hαh_eq] at hbound
      exact hbound
    have hR_bound : ∫ y, |modRightTrans h u y - u y| ∂μ ≤ C₂ * (α h / εF) := by
      have hLip_f : ∀ y, |f (y * h⁻¹) - f y| ≤ α h / εF := fun y ↦ by
        have h1 := gleasonWeightFun_abs_sub_mul_right_le hαF_nn hαF_sym hεF_pos hψIcc h⁻¹ y
        rw [hαF_sym h] at h1
        have hαFh : αF h = α h := by simp [αF, hh_ne1, hhF]
        simpa [f, hαFh] using h1
      have hmod := integral_abs_modRightTrans_sub_normalized_le μ hV₀_comp hK₀_comp h1K₀
        hf_cont (fun y ↦ (hf_Icc y).1) hf_supp hIf_pos hh_inK (hMΔ_bound h hh_inK) hLip_f hΔlip
      have hMΔ_nn : 0 ≤ MΔ := le_trans zero_le_one (le_max_right _ _)
      have hterm1 : MΔ * ((α h / εF) / If) * Mvol ≤ (MΔ * Mvol / Iψ) * (α h / εF) := by
        have h1 : (α h / εF) / If ≤ (α h / εF) / Iψ :=
          div_le_div_of_nonneg_left (div_nonneg (hα_nn h) hεF_pos.le) hIψ_pos hIf_ge
        calc MΔ * ((α h / εF) / If) * Mvol
            ≤ MΔ * ((α h / εF) / Iψ) * Mvol :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMΔ_nn) hMvol_nn
          _ = (MΔ * Mvol / Iψ) * (α h / εF) := by ring
      have hterm2 : CΔ * α h ≤ CΔ * (α h / εF) := by
        have hεF_le1 : εF ≤ 1 := by linarith
        have hle_div : α h ≤ α h / εF := le_div_self (hα_nn h) hεF_pos hεF_le1
        exact mul_le_mul_of_nonneg_left hle_div hCΔ_nn
      calc ∫ y, |modRightTrans h u y - u y| ∂μ
          ≤ MΔ * ((α h / εF) / If) * Mvol + CΔ * α h := hmod
        _ ≤ (MΔ * Mvol / Iψ) * (α h / εF) + CΔ * (α h / εF) := add_le_add hterm1 hterm2
        _ = C₂ * (α h / εF) := by simp only [C₂]; ring
    -- Choose `kh = ⌊√δ / α h⌋ ≥ 1`.
    set kh : ℕ := Nat.floor (Real.sqrt δ / α h)
    have hαh_pos : 0 < α h := escapeNorm_pos_of_ne_one h1K₀ hNSS hh_ne1
    have hsqrt_ge_δ : δ ≤ Real.sqrt δ := by
      calc δ = Real.sqrt (δ * δ) := (Real.sqrt_mul_self hδ_pos.le).symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt (by nlinarith)
    have hratio_ge1 : 1 ≤ Real.sqrt δ / α h :=
      (one_le_div hαh_pos).mpr (hh_le_δ.trans hsqrt_ge_δ)
    have hkh_pos : 0 < kh := Nat.floor_pos.mpr hratio_ge1
    have hkh_le : (kh : ℝ) ≤ Real.sqrt δ / α h := Nat.floor_le (by positivity)
    have hkh_inv : 1 / (kh : ℝ) ≤ 2 * (α h / εF) := by
      have hlt : Real.sqrt δ / α h < (kh : ℝ) + 1 := Nat.lt_floor_add_one _
      have hkh1 : (1 : ℝ) ≤ (kh : ℝ) := by exact_mod_cast hkh_pos
      have h2k : Real.sqrt δ / α h ≤ 2 * (kh : ℝ) := by linarith
      have h1 : 1 / (kh : ℝ) ≤ 2 * α h / Real.sqrt δ := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hδ_pos)]
        have hmul := mul_le_mul_of_nonneg_right h2k hαh_pos.le
        rw [div_mul_cancel₀ _ hαh_pos.ne'] at hmul
        linarith
      have hε_le_sqrt : εF ≤ Real.sqrt δ := le_trans (by linarith) hsqrt_ge_δ
      have h2 : 2 * α h / Real.sqrt δ ≤ 2 * (α h / εF) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hεF_pos hε_le_sqrt
      exact h1.trans h2
    -- Every power `(h ^ j)⁻¹` (`j ≤ kh`) lies in `W'`, so `q⁻¹ * (h ^ j)⁻¹ * q ∈ W`.
    have hpow_W' : ∀ j ≤ kh, (h ^ j)⁻¹ ∈ W' := by
      have hNW_kh : NW * kh ≤ nh - 1 := by
        have hR : (NW : ℝ) * (kh : ℝ) ≤ (nh : ℝ) / 2 := by
          calc (NW : ℝ) * (kh : ℝ)
              ≤ (NW : ℝ) * (Real.sqrt δ / α h) :=
                  mul_le_mul_of_nonneg_left hkh_le hNW_posR.le
            _ = ((NW : ℝ) * Real.sqrt δ) * (nh : ℝ) := by
                  change (NW : ℝ) * (Real.sqrt δ / escapeNorm K₀ h) = _
                  rw [hαh_eq]; field_simp
            _ ≤ (1 / 2) * (nh : ℝ) := by
                  have hNW_sq : (NW : ℝ) * Real.sqrt δ ≤ 1 / 2 := by
                    calc (NW : ℝ) * Real.sqrt δ
                        ≤ (NW : ℝ) * (1 / (2 * (NW : ℝ))) :=
                            mul_le_mul_of_nonneg_left hsqrt_le hNW_posR.le
                      _ = 1 / 2 := by field_simp [hNW_posR.ne']
                  exact mul_le_mul_of_nonneg_right hNW_sq (Nat.cast_nonneg nh)
            _ = (nh : ℝ) / 2 := by ring
        have hnh_half : (nh : ℝ) / 2 ≤ ((nh - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have : (4 : ℝ) ≤ (nh : ℝ) := by exact_mod_cast hnh_ge4
          linarith
        have hR' : ((NW * kh : ℕ) : ℝ) ≤ ((nh - 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_mul] using hR.trans hnh_half
        exact_mod_cast hR'
      have htriple : setPow ({1, h, h⁻¹} : Set G) (nh - 1) ⊆ K₀ := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := setPow_triple_subset_zpow h (nh - 1) hx
        exact hnh_in j (by omega)
      have hsub := hNW_esc {1, h, h⁻¹} (nh - 1) kh (by simp) (symm_triple h) htriple hNW_kh
      intro j hj
      have hj_mem : (h ^ j)⁻¹ ∈ setPow ({1, h, h⁻¹} : Set G) kh := by
        rw [← inv_pow]
        exact setPow_mono_le (by simp) hj (pow_mem_setPow (by simp) j)
      exact interior_subset (hsub hj_mem)
    have hχ_est : ∀ j ≤ kh, ∀ z : G,
        |leftTrans q ψ ((h ^ j)⁻¹ * z) - leftTrans q ψ z| ≤ η := fun j hj z ↦ by
      simp only [leftTrans_apply]
      have hconj : q⁻¹ * (h ^ j)⁻¹ * q ∈ W := hW'_conj q hqK (h ^ j)⁻¹ (hpow_W' j hj)
      have harg : q⁻¹ * ((h ^ j)⁻¹ * z) = (q⁻¹ * (h ^ j)⁻¹ * q) * (q⁻¹ * z) := by group
      rw [harg]
      exact (hW_left (q⁻¹ * z) (q⁻¹ * (h ^ j)⁻¹ * q) hconj).le
    have htele := abs_convLeft_leftTrans_sub_le μ hu_cont hu_comp
      (ψ.continuous.comp (continuous_const.mul continuous_id)) h hkh_pos
      (hχ_est kh le_rfl) (fun j hj ↦ hχ_est j hj.le) 1
    rw [hu_abs_int, mul_one] at htele
    calc |convLeft μ u (fun z ↦ leftTrans h (leftTrans q ψ) z - leftTrans q ψ z) 1|
        ≤ 1 / (kh : ℝ) * η + (∫ y, |modRightTrans h u y - u y| ∂μ) * η := htele
      _ ≤ (2 * (α h / εF)) * η + (C₂ * (α h / εF)) * η :=
          add_le_add (mul_le_mul_of_nonneg_right hkh_inv hη_pos.le)
            (mul_le_mul_of_nonneg_right hR_bound hη_pos.le)
      _ = (2 + C₂) * (α h / εF) * η := by ring
  -- Telescope over `w` by induction on suffixes: every proper suffix of `w` has product in `K₀`.
  have htel_word : ∀ s : List G, (∀ h ∈ s, h ∈ F) →
      (∀ p q : List G, s = p ++ q → p ≠ [] → q.prod ∈ K₀) →
      |convLeft μ u (fun z ↦ leftTrans s.prod ψ z - ψ z) 1| ≤
        ((2 + C₂) * η / εF) * (s.map α).sum := by
    intro s
    induction s with
    | nil =>
        intro _ _
        simp [convLeft_apply, leftTrans_apply]
    | cons a t ih =>
        intro hsF hsuf
        have haF : a ∈ F := hsF a (by simp)
        have htF : ∀ h ∈ t, h ∈ F := fun h hh ↦ hsF h (by simp [hh])
        have htK : t.prod ∈ K₀ := hsuf [a] t rfl (by simp)
        have ht_suf : ∀ p q : List G, t = p ++ q → p ≠ [] → q.prod ∈ K₀ := by
          intro p q hpq hpne
          exact hsuf (a :: p) q (by simp [hpq]) (by simp)
        have h1 := hstep_letter a haF t.prod htK
        have h2 := ih htF ht_suf
        have hsplit : convLeft μ u (fun z ↦ leftTrans (a :: t).prod ψ z - ψ z) 1 =
            convLeft μ u (fun z ↦ leftTrans a (leftTrans t.prod ψ) z - leftTrans t.prod ψ z) 1 +
            convLeft μ u (fun z ↦ leftTrans t.prod ψ z - ψ z) 1 := by
          have hi1 : Integrable (fun y ↦ u y * (leftTrans a (leftTrans t.prod ψ) (y⁻¹ * 1) -
              leftTrans t.prod ψ (y⁻¹ * 1))) μ :=
            (hu_cont.mul (((ψ.continuous.comp (continuous_const.mul (continuous_const.mul
              (continuous_inv.mul continuous_const)))).sub
              (ψ.continuous.comp (continuous_const.mul
                (continuous_inv.mul continuous_const)))))).integrable_of_hasCompactSupport
              hu_comp.mul_right
          have hi2 : Integrable (fun y ↦ u y * (leftTrans t.prod ψ (y⁻¹ * 1) -
              ψ (y⁻¹ * 1))) μ :=
            (hu_cont.mul ((ψ.continuous.comp (continuous_const.mul
              (continuous_inv.mul continuous_const))).sub
              (ψ.continuous.comp (continuous_inv.mul continuous_const))))
              |>.integrable_of_hasCompactSupport hu_comp.mul_right
          rw [convLeft_apply, convLeft_apply, convLeft_apply, ← integral_add hi1 hi2]
          congr 1
          ext y
          simp only [List.prod_cons, leftTrans_apply, mul_inv_rev, mul_assoc]
          ring
        rw [hsplit]
        calc |convLeft μ u (fun z ↦ leftTrans a (leftTrans t.prod ψ) z - leftTrans t.prod ψ z) 1 +
                convLeft μ u (fun z ↦ leftTrans t.prod ψ z - ψ z) 1|
            ≤ |convLeft μ u (fun z ↦ leftTrans a (leftTrans t.prod ψ) z - leftTrans t.prod ψ z) 1| +
              |convLeft μ u (fun z ↦ leftTrans t.prod ψ z - ψ z) 1| := abs_add_le _ _
          _ ≤ (2 + C₂) * (α a / εF) * η + ((2 + C₂) * η / εF) * (t.map α).sum :=
              add_le_add h1 h2
          _ = ((2 + C₂) * η / εF) * ((a :: t).map α).sum := by
              simp only [List.map_cons, List.sum_cons]
              ring
  have hw_suf : ∀ p q : List G, w = p ++ q → p ≠ [] → q.prod ∈ K₀ := by
    intro p q hpq hpne
    by_contra hqout
    have hqF : ∀ h ∈ q, h ∈ F := fun h hh ↦ hwF h (by rw [hpq]; exact List.mem_append_right p hh)
    have hp_pos : 0 < (p.map α).sum := by
      cases p with
      | nil => exact absurd rfl hpne
      | cons a rest =>
          have haF : a ∈ F := hwF a (by rw [hpq]; simp)
          have ha_pos : 0 < α a := escapeNorm_pos_of_ne_one h1K₀ hNSS (hF_ne1 a haF)
          have hrest_nn : 0 ≤ (rest.map α).sum := List.sum_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact hα_nn x
          simp only [List.map_cons, List.sum_cons]
          linarith
    have hsum_eq : (w.map α).sum = (p.map α).sum + (q.map α).sum := by
      rw [hpq, List.map_append, List.sum_append]
    have hmin_q := hw_min q hqF hqout
    linarith
  have hupper := htel_word w hwF hw_suf
  have hupper_lt : |convLeft μ u (fun z ↦ leftTrans w.prod ψ z - ψ z) 1| < c₀ := by
    have h1 : ((2 + C₂) * η / εF) * (w.map α).sum ≤ ((2 + C₂) * η / εF) * ((N : ℝ) * mV) :=
      mul_le_mul_of_nonneg_left hw_le (by positivity)
    have h2 : ((2 + C₂) * η / εF) * ((N : ℝ) * mV) = 2 * (N : ℝ) * (2 + C₂) * η := by
      simp only [εF]
      field_simp [hmV_pos.ne']
    have h3 : 2 * (N : ℝ) * (2 + C₂) * η < c₀ := by
      have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hden_pos : 0 < 4 * (N : ℝ) * (2 + C₂) + 1 := by positivity
      simp only [η]
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith
    exact lt_of_le_of_lt (hupper.trans (h1.trans_eq h2)) h3
  have hlower_ge : c₀ ≤ |convLeft μ u (fun z ↦ leftTrans w.prod ψ z - ψ z) 1| := by
    have hi1 : Integrable (fun y ↦ u y * leftTrans w.prod ψ (y⁻¹ * 1)) μ :=
      (hu_cont.mul (ψ.continuous.comp (continuous_const.mul
        (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport hu_comp.mul_right
    have hi2 : Integrable (fun y ↦ u y * ψ (y⁻¹ * 1)) μ :=
      (hu_cont.mul (ψ.continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport hu_comp.mul_right
    rw [convLeft_sub μ hi1 hi2, hconv_zero, zero_sub, abs_neg,
      abs_of_nonneg (le_trans hc₀_pos.le hconv_low)]
    exact hconv_low
  linarith

end EscapeSubadditivity

end TopologicalGroup
