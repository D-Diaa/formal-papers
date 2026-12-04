/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.EscapeMetric

import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Construction of Gleason Length Functions on NSS Groups

This module combines escape subadditivity (`TopologicalGroup.exists_escapeNorm_word_subset`) with
two-sided `L¹` translation seminorms to construct a `GleasonLength G` on every locally compact
Hausdorff topological group `G` with no small subgroups (`HasNoSmallSubgroups G`).

## Main Results

- `TopologicalGroup.exists_gleasonLength_of_hasNoSmallSubgroups`: every locally compact Hausdorff
  topological group with no small subgroups admits a `GleasonLength G` satisfying the linear escape
  estimate and Gleason's quadratic commutator bound.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Pointwise Topology NNReal ENNReal

namespace TopologicalGroup

section GleasonNormProof

private theorem integral_abs_modRightTrans_sub_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {u : G → ℝ} (hu_cont : Continuous u)
    (hu_comp : HasCompactSupport u) (y a : G) :
    ∫ w, |modRightTrans (y * a) u w - modRightTrans y u w| ∂μ =
      ∫ w, |modRightTrans (y * a * y⁻¹) u w - u w| ∂μ := by
  have hrew : (fun w ↦ |modRightTrans (y * a) u w - modRightTrans y u w|) =
      fun w ↦ |modRightTrans y (fun z ↦ modRightTrans (y * a * y⁻¹) u z - u z) w| := by
    ext w
    have hmul : y * a = (y * a * y⁻¹) * y := by group
    conv_lhs => rw [hmul, modRightTrans_mul]
    simp only [modRightTrans_apply]
    ring_nf
  rw [hrew]
  exact integral_abs_modRightTrans_eq μ
    ((continuous_modRightTrans hu_cont (y * a * y⁻¹)).sub hu_cont)
    ((hasCompactSupport_modRightTrans hu_comp (y * a * y⁻¹)).sub hu_comp) y

private theorem abs_leftTrans_convLeft_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {u ψ : G → ℝ} (hu_cont : Continuous u)
    (hu_comp : HasCompactSupport u) (hψ_cont : Continuous ψ)
    (hψ_le1 : ∀ z, |ψ z| ≤ 1) (c x : G) :
    |convLeft μ u ψ (c⁻¹ * x) - convLeft μ u ψ x| ≤ ∫ r, |u (c⁻¹ * r) - u r| ∂μ := by
  have hshift : convLeft μ u ψ (c⁻¹ * x) = ∫ r, u (c⁻¹ * r) * ψ (r⁻¹ * x) ∂μ := by
    rw [convLeft_apply]
    have h := integral_mul_left_eq_self (μ := μ) (fun r ↦ u r * ψ (r⁻¹ * (c⁻¹ * x))) c⁻¹
    rw [← h]
    congr 1
    ext r
    have harg : (c⁻¹ * r)⁻¹ * (c⁻¹ * x) = r⁻¹ * x := by group
    rw [harg]
  have hi1 : Integrable (fun r ↦ u (c⁻¹ * r) * ψ (r⁻¹ * x)) μ :=
    ((hu_cont.comp (continuous_const.mul continuous_id)).mul
      (hψ_cont.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (hu_comp.comp_homeomorph (Homeomorph.mulLeft c⁻¹)).mul_right
  have hi2 : Integrable (fun r ↦ u r * ψ (r⁻¹ * x)) μ :=
    (hu_cont.mul (hψ_cont.comp (continuous_inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport hu_comp.mul_right
  have hsub : convLeft μ u ψ (c⁻¹ * x) - convLeft μ u ψ x =
      ∫ r, (u (c⁻¹ * r) - u r) * ψ (r⁻¹ * x) ∂μ := by
    rw [hshift, convLeft_apply]
    rw [← integral_sub hi1 hi2]
    congr 1; ext r; ring
  have hdu_int : Integrable (fun r ↦ |u (c⁻¹ * r) - u r|) μ :=
    ((hu_cont.comp (continuous_const.mul continuous_id)).sub hu_cont).abs
      |>.integrable_of_hasCompactSupport
        ((hu_comp.comp_homeomorph (Homeomorph.mulLeft c⁻¹)).sub hu_comp).abs
  rw [hsub]
  calc |∫ r, (u (c⁻¹ * r) - u r) * ψ (r⁻¹ * x) ∂μ|
      ≤ ∫ r, |(u (c⁻¹ * r) - u r) * ψ (r⁻¹ * x)| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r ↦ (u (c⁻¹ * r) - u r) * ψ (r⁻¹ * x))
    _ ≤ ∫ r, |u (c⁻¹ * r) - u r| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all μ fun r ↦ abs_nonneg _) hdu_int
            (ae_of_all μ fun r ↦ ?_)
          dsimp only
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ_le1 _)

private theorem exists_gleasonLength_of_hasNoSmallSubgroups_aux {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hNSS : HasNoSmallSubgroups G) :
    Nonempty (GleasonLength G) := by
  -- Step 1: Compact symmetric NSS neighborhood `K₀` and `V₀` with `setPow V₀ 14 ⊆ K₀`.
  obtain ⟨U_nss, hU_nhds, hU_nss⟩ := hNSS
  obtain ⟨K₀, hK₀_comp, hK₀_nhds, hK₀_sym, hK₀_sub⟩ :=
    exists_compact_symm_nhds_one_pow_subset hU_nhds 1
  rw [setPow_one] at hK₀_sub
  have h1K₀ : (1 : G) ∈ K₀ := mem_of_mem_nhds hK₀_nhds
  have hK₀_nss : ∀ H : Subgroup G, (H : Set G) ⊆ K₀ → H = ⊥ :=
    fun H hH ↦ hU_nss H (hH.trans hK₀_sub)
  obtain ⟨V₀, hV₀_comp, hV₀_nhds, hV₀_sym, hV₀_pow14⟩ :=
    exists_compact_symm_nhds_one_pow_subset hK₀_nhds 14
  have h1V₀ : (1 : G) ∈ V₀ := mem_of_mem_nhds hV₀_nhds
  have hV₀_pow4 : setPow V₀ 4 ⊆ K₀ :=
    (setPow_mono_le h1V₀ (show 4 ≤ 14 by omega)).trans hV₀_pow14
  have hV₀_pow6 : setPow V₀ 6 ⊆ K₀ :=
    (setPow_mono_le h1V₀ (show 6 ≤ 14 by omega)).trans hV₀_pow14
  have hV₀_pow7 : setPow V₀ 7 ⊆ K₀ :=
    (setPow_mono_le h1V₀ (show 7 ≤ 14 by omega)).trans hV₀_pow14
  -- Step 2: Escape subadditivity gives `ε ∈ (0, 1]` and Gleason kernel `u = f / ∫ f`.
  let α : G → ℝ := escapeNorm K₀
  have hα_one : α 1 = 0 := escapeNorm_one h1K₀
  have hα_nn : ∀ g, 0 ≤ α g := escapeNorm_nonneg K₀
  have hα_sym : ∀ g, α g⁻¹ = α g := escapeNorm_inv K₀
  obtain ⟨ε₀, hε₀_pos, hε₀_word⟩ :=
    exists_escapeNorm_word_subset μ hK₀_comp hK₀_nhds hK₀_sym hK₀_nss hV₀_comp hV₀_nhds hV₀_sym
      hV₀_pow4
  set ε : ℝ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀_pos zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hword : ∀ s ≤ ε, ∀ y : G, HasWordWeight α s y → y ∈ V₀ := by
    rintro s hs y ⟨l, rfl, hl⟩
    exact hε₀_word l ((hl.trans hs).trans (min_le_left _ _))
  obtain ⟨ψ, hψ1, hψIcc, hψsym, hψ_comp, hψ_tsupp, hIψ_pos⟩ :=
    exists_symm_bump_nhds_one μ hV₀_nhds
  let f : G → ℝ := gleasonWeightFun α ε ψ
  have hf_Icc : ∀ x, f x ∈ Icc (0 : ℝ) 1 := gleasonWeightFun_mem_Icc hε_pos hψIcc
  have hf_ge_ψ : ∀ x, ψ x ≤ f x := le_gleasonWeightFun hε_pos hψIcc
  have hf_supp : tsupport f ⊆ setPow V₀ 3 :=
    tsupport_gleasonWeightFun_subset hε_pos hV₀_comp hV₀_sym hword hψIcc hψ_tsupp
  have hf_cont : Continuous f :=
    continuous_gleasonWeightFun hε_pos hV₀_comp hword ψ.continuous hψ_comp hψIcc
  have hf_comp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_setPow hV₀_comp 3) (subset_tsupport f |>.trans hf_supp)
  set If : ℝ := ∫ y, f y ∂μ
  have hIf_pos : 0 < If := lt_of_lt_of_le hIψ_pos
    (integral_mono (ψ.continuous.integrable_of_hasCompactSupport hψ_comp)
      (hf_cont.integrable_of_hasCompactSupport hf_comp) hf_ge_ψ)
  let u : G → ℝ := fun y ↦ f y / If
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ div_nonneg (hf_Icc y).1 hIf_pos.le
  have hu_cont : Continuous u := hf_cont.div_const If
  have hu_comp : HasCompactSupport u := hf_comp.comp_left (g := fun r ↦ r / If) (zero_div If)
  have hu_int : ∫ y, u y ∂μ = 1 := by
    change ∫ y, f y / If ∂μ = 1
    rw [integral_div, div_self hIf_pos.ne']
  have hu_abs_int : ∫ y, |u y| ∂μ = 1 := by
    have heq : (fun y ↦ |u y|) = u := by ext y; exact abs_of_nonneg (hu_nn y)
    rw [heq, hu_int]
  -- Step 3: Two-sided `L¹` translation length `len`.
  let len : G → ℝ :=
    fun g ↦ (∫ y, |u (g⁻¹ * y) - u y| ∂μ) + (∫ y, |modRightTrans g u y - u y| ∂μ)
  have hlen_nn : ∀ g, 0 ≤ len g := fun g ↦
    add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hlen_one : len 1 = 0 := by simp [len]
  have hlen_inv : ∀ g, len g⁻¹ = len g := fun g ↦ by
    dsimp only [len]
    rw [integral_abs_leftTrans_sub_inv μ g, integral_abs_modRightTrans_sub_inv μ hu_cont hu_comp g]
  have hlen_mul : ∀ g h, len (g * h) ≤ len g + len h := fun g h ↦ by
    have h1 := integral_abs_leftTrans_sub_mul_le μ hu_cont hu_comp g h
    have h2 := integral_abs_modRightTrans_sub_mul_le μ hu_cont hu_comp g h
    dsimp only [len]; linarith
  have hlen_cont : Continuous len :=
    (continuous_integral_abs_leftTrans_sub μ hu_cont hu_comp).add
      (continuous_integral_abs_modRightTrans_sub μ hu_cont hu_comp)
  have hlen_pow : ∀ (g : G) (n : ℕ), len (g ^ n) ≤ (n : ℝ) * len g := fun g n ↦ by
    induction n with
    | zero => simp [hlen_one]
    | succ k ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact (hlen_mul _ _).trans (add_le_add ih le_rfl)
  -- Step 4: Disjoint support lower bound `g ∉ K₀ → 2 ≤ len g`, hence `2 * α g ≤ len g`.
  have hlen_ge2 : ∀ g : G, g ∉ K₀ → 2 ≤ len g := by
    intro g hgK
    have hg6 : g ∉ setPow V₀ 6 := fun h6 ↦ hgK (hV₀_pow6 h6)
    have hdisj : ∀ y : G, |u (g⁻¹ * y) - u y| = u (g⁻¹ * y) + u y := fun y ↦ by
      by_cases hy : y ∈ setPow V₀ 3
      · have hgy_not : g⁻¹ * y ∉ tsupport f := fun hmem ↦ by
          have h3 : g⁻¹ * y ∈ setPow V₀ 3 := hf_supp hmem
          have h3inv : (g⁻¹ * y)⁻¹ ∈ setPow V₀ 3 := inv_mem_setPow hV₀_sym h3
          have hg_eq : g = y * (g⁻¹ * y)⁻¹ := by group
          have : g ∈ setPow V₀ 6 := by
            rw [hg_eq, show (6 : ℕ) = 3 + 3 by rfl, setPow_add]
            exact Set.mul_mem_mul hy h3inv
          exact hg6 this
        have hu0 : u (g⁻¹ * y) = 0 := by simp [u, image_eq_zero_of_notMem_tsupport hgy_not]
        rw [hu0, zero_sub, abs_neg, abs_of_nonneg (hu_nn y), zero_add]
      · have hy_not : y ∉ tsupport f := fun hmem ↦ hy (hf_supp hmem)
        have hu0 : u y = 0 := by simp [u, image_eq_zero_of_notMem_tsupport hy_not]
        rw [hu0, sub_zero, abs_of_nonneg (hu_nn _), add_zero]
    have hleft_eq2 : ∫ y, |u (g⁻¹ * y) - u y| ∂μ = 2 := by
      simp_rw [hdisj]
      have hint_shift : Integrable (fun y ↦ u (g⁻¹ * y)) μ :=
        (hu_cont.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
          (hu_comp.comp_homeomorph (Homeomorph.mulLeft g⁻¹))
      rw [integral_add hint_shift (hu_cont.integrable_of_hasCompactSupport hu_comp)]
      have hshift : ∫ y, u (g⁻¹ * y) ∂μ = ∫ y, u y ∂μ := integral_mul_left_eq_self u g⁻¹
      rw [hshift, hu_int]; norm_num
    have hright_nn : 0 ≤ ∫ y, |modRightTrans g u y - u y| ∂μ :=
      integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only [len]; linarith
  have htwo_α_le : ∀ g : G, 2 * α g ≤ len g := by
    intro g
    by_cases hg1 : g = 1
    · subst hg1; simp [hα_one, hlen_one]
    · obtain ⟨n, hn_pos, hαg_eq, _, hgn_out⟩ := escapeNorm_witness h1K₀ hK₀_sym hK₀_nss hg1
      have hge2 : 2 ≤ len (g ^ n) := hlen_ge2 (g ^ n) hgn_out
      have hle_n : len (g ^ n) ≤ (n : ℝ) * len g := hlen_pow g n
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hdiv : 2 / (n : ℝ) ≤ len g := (div_le_iff₀ hn_posR).mpr (by linarith)
      change 2 * escapeNorm K₀ g ≤ len g
      rw [hαg_eq, mul_one_div]
      exact hdiv
  -- Step 5: Global upper bound `len g ≤ C_len * α g`.
  obtain ⟨MΔ_raw, hMΔ_raw⟩ := hK₀_comp.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).continuousOn
  set MΔ : ℝ := max MΔ_raw 1
  have hMΔ_bound : ∀ g ∈ K₀, (Measure.modularCharacter g : ℝ) ≤ MΔ := fun g hg ↦ by
    have h := hMΔ_raw g hg
    dsimp only [Function.comp_apply] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨CΔ, hCΔ_nn, hCΔ_bound⟩ := exists_modularCharacter_sub_one_le hK₀_comp h1K₀
  set Cl : ℝ := (μ (K₀ * setPow V₀ 3)).toReal / (ε * If)
  set Cr : ℝ := MΔ * (μ (setPow V₀ 3 * K₀)).toReal / (ε * If) + CΔ
  set Clen : ℝ := max 4 (Cl + Cr)
  have hClen_pos : 0 < Clen := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlen_le : ∀ g : G, len g ≤ Clen * α g := by
    intro g
    by_cases hg1 : g = 1
    · subst hg1; simp [hα_one, hlen_one]
    · by_cases hgK : g ∈ K₀
      · obtain ⟨n, hn_pos, hαg_eq, hlt, hout⟩ := escapeNorm_witness h1K₀ hK₀_sym hK₀_nss hg1
        have hn_ge2 : 2 ≤ n := by
          by_contra hlt2
          have hn1 : n = 1 := by omega
          exact hout (by simpa [hn1] using hgK)
        have hΔlip : |(Measure.modularCharacter g : ℝ) - 1| ≤ CΔ * α g := by
          have hbound := hCΔ_bound g (n - 1) (by omega) (fun j hj ↦ hlt j (by omega))
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
          rw [hcast, div_eq_mul_one_div, ← hαg_eq] at hbound
          exact hbound
        have hL_lip : ∀ y, |f (g⁻¹ * y) - f y| ≤ α g / ε := fun y ↦ by
          simpa [f, hα_sym g] using gleasonWeightFun_abs_sub_mul_left_le hα_nn hα_sym hε_pos hψIcc
            g⁻¹ y
        have hR_lip : ∀ y, |f (y * g⁻¹) - f y| ≤ α g / ε := fun y ↦ by
          simpa [f, hα_sym g] using gleasonWeightFun_abs_sub_mul_right_le hα_nn hα_sym hε_pos hψIcc
            g⁻¹ y
        have hL_int := integral_abs_leftTrans_sub_normalized_le μ hV₀_comp hK₀_comp h1K₀ hf_cont
          hf_supp hIf_pos hgK hL_lip
        have hR_int := integral_abs_modRightTrans_sub_normalized_le μ hV₀_comp hK₀_comp h1K₀
          hf_cont (fun y ↦ (hf_Icc y).1) hf_supp hIf_pos hgK (hMΔ_bound g hgK) hR_lip hΔlip
        have hsum_le : len g ≤ (Cl + Cr) * α g := by
          have hL' : ((α g / ε) / If) * (μ (K₀ * setPow V₀ 3)).toReal = Cl * α g := by
            simp only [Cl]; ring
          have hR' : MΔ * ((α g / ε) / If) * (μ (setPow V₀ 3 * K₀)).toReal + CΔ * α g =
              Cr * α g := by
            simp only [Cr]; ring
          dsimp only [len]
          linarith
        exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hα_nn g))
      · have hα1 : α g = 1 := escapeNorm_eq_one_of_notMem hgK
        have hL2 : ∫ y, |u (g⁻¹ * y) - u y| ∂μ ≤ 2 := by
          have hi1 : Integrable (fun y ↦ |u (g⁻¹ * y) - u y|) μ :=
            ((hu_cont.comp (continuous_const.mul continuous_id)).sub hu_cont).abs
              |>.integrable_of_hasCompactSupport
                ((hu_comp.comp_homeomorph (Homeomorph.mulLeft g⁻¹)).sub hu_comp).abs
          have hi_g : Integrable (fun y ↦ u (g⁻¹ * y)) μ :=
            (hu_cont.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
              (hu_comp.comp_homeomorph (Homeomorph.mulLeft g⁻¹))
          have hi_u : Integrable u μ := hu_cont.integrable_of_hasCompactSupport hu_comp
          calc ∫ y, |u (g⁻¹ * y) - u y| ∂μ
              ≤ ∫ y, (u (g⁻¹ * y) + u y) ∂μ := by
                  refine integral_mono hi1 (hi_g.add hi_u) fun y ↦ ?_
                  calc |u (g⁻¹ * y) - u y| ≤ |u (g⁻¹ * y)| + |u y| := abs_sub _ _
                    _ = u (g⁻¹ * y) + u y := by
                        rw [abs_of_nonneg (hu_nn _), abs_of_nonneg (hu_nn _)]
            _ = (∫ y, u (g⁻¹ * y) ∂μ) + (∫ y, u y ∂μ) := integral_add hi_g hi_u
            _ = 2 := by rw [integral_mul_left_eq_self u g⁻¹, hu_int]; norm_num
        have hR2 : ∫ y, |modRightTrans g u y - u y| ∂μ ≤ 2 := by
          have hi1 : Integrable (fun y ↦ |modRightTrans g u y - u y|) μ :=
            ((continuous_modRightTrans hu_cont g).sub hu_cont).abs.integrable_of_hasCompactSupport
              ((hasCompactSupport_modRightTrans hu_comp g).sub hu_comp).abs
          have hi_g : Integrable (fun y ↦ |modRightTrans g u y|) μ :=
            (continuous_modRightTrans hu_cont g).abs.integrable_of_hasCompactSupport
              (hasCompactSupport_modRightTrans hu_comp g).abs
          have hi_u : Integrable (fun y ↦ |u y|) μ :=
            hu_cont.abs.integrable_of_hasCompactSupport hu_comp.abs
          calc ∫ y, |modRightTrans g u y - u y| ∂μ
              ≤ ∫ y, (|modRightTrans g u y| + |u y|) ∂μ :=
                  integral_mono hi1 (hi_g.add hi_u) fun y ↦ abs_sub _ _
            _ = (∫ y, |modRightTrans g u y| ∂μ) + (∫ y, |u y| ∂μ) := integral_add hi_g hi_u
            _ = 2 := by
                  rw [integral_abs_modRightTrans_eq μ hu_cont hu_comp g, hu_abs_int]; norm_num
        have h4 : len g ≤ 4 := by dsimp only [len]; linarith
        rw [hα1, mul_one]
        exact h4.trans (le_max_left _ _)
  -- Step 6: `tendsto_len_nhds_one`, `escape` (at `r₀ = 1`), and conjugation bound on `setPow K₀ 2`.
  have htendsto : ∀ U ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ g, len g < δ → g ∈ U := by
    intro U hU
    obtain ⟨NU, hNU_pos, hNU_esc⟩ :=
      nss_no_rapid_escape hK₀_comp hK₀_nss isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
    refine ⟨2 / ((NU : ℝ) + 1), by positivity, fun g hg ↦ ?_⟩
    by_cases hg1 : g = 1
    · subst hg1; exact mem_of_mem_nhds hU
    · obtain ⟨n, hn_pos, hαg_eq, hlt, _⟩ := escapeNorm_witness h1K₀ hK₀_sym hK₀_nss hg1
      have hα_lt : 1 / (n : ℝ) < 1 / ((NU : ℝ) + 1) := by
        have h1 : 2 * escapeNorm K₀ g ≤ len g := htwo_α_le g
        rw [hαg_eq] at h1
        have h2 : 2 / ((NU : ℝ) + 1) = 2 * (1 / ((NU : ℝ) + 1)) := by ring
        linarith
      have hNU_lt : (NU : ℝ) + 1 < (n : ℝ) := by
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        rwa [one_div_lt_one_div hn_posR (by positivity)] at hα_lt
      have hNU_ltN : NU < n := by
        have h1 : ((NU + 1 : ℕ) : ℝ) < (n : ℝ) := by simpa [Nat.cast_add] using hNU_lt
        have h2 : NU + 1 < n := by exact_mod_cast h1
        omega
      have htriple : setPow ({1, g, g⁻¹} : Set G) NU ⊆ K₀ := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := setPow_triple_subset_zpow g NU hx
        exact hlt j (lt_of_le_of_lt hj hNU_ltN)
      have hsub := hNU_esc {1, g, g⁻¹} NU 1 (by simp) (symm_triple g) htriple (by omega)
      exact interior_subset (hsub (by rw [setPow_one]; simp))
  have hescape : ∀ (g : G) (n : ℕ), 0 < n → (∀ j ≤ n, len (g ^ j) ≤ 1) →
      (1 / Clen) * (n : ℝ) * len g ≤ 1 := by
    intro g n hn hpow
    have hmem_K : ∀ j : ℤ, j.natAbs ≤ n → g ^ j ∈ K₀ := fun j hj ↦ by
      by_contra hout
      have hge2 : 2 ≤ len (g ^ j) := hlen_ge2 (g ^ j) hout
      have hle1 : len (g ^ j) ≤ 1 := by
        cases j with
        | ofNat k =>
            rw [Int.ofNat_eq_natCast, zpow_natCast]
            exact hpow k (by simpa using hj)
        | negSucc k =>
            rw [zpow_negSucc, hlen_inv]
            exact hpow (k + 1) (by simpa using hj)
      linarith
    have hα_le : α g ≤ 1 / ((n : ℝ) + 1) := escapeNorm_le_inv_of_forall_zpow_mem hmem_K
    have h1 : α g ≤ 1 / (n : ℝ) :=
      hα_le.trans (one_div_le_one_div_of_le (by exact_mod_cast hn) (by linarith))
    have h2 : len g ≤ Clen / (n : ℝ) := by
      calc len g ≤ Clen * α g := hlen_le g
        _ ≤ Clen * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 hClen_pos.le
        _ = Clen / (n : ℝ) := by ring
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) * len g ≤ Clen := by
      have := (le_div_iff₀ hn_posR).mp h2
      linarith
    calc (1 / Clen) * (n : ℝ) * len g
        = ((n : ℝ) * len g) / Clen := by ring
      _ ≤ Clen / Clen := div_le_div_of_nonneg_right h3 hClen_pos.le
      _ = 1 := div_self hClen_pos.ne'
  -- Step 7: Uniform conjugation bound on `setPow K₀ 2`.
  have hK₀2_comp : IsCompact (setPow K₀ 2) := isCompact_setPow hK₀_comp 2
  obtain ⟨Wc, hWc_nhds, hWc_conj⟩ := exists_nhds_one_conj_subset_of_isCompact hK₀2_comp hK₀_nhds
  obtain ⟨Nc, hNc_pos, hNc_esc⟩ :=
    nss_no_rapid_escape hK₀_comp hK₀_nss isOpen_interior (mem_interior_iff_mem_nhds.mpr hWc_nhds)
  set Cconj : ℝ := Clen * (Nc : ℝ) / 2
  have hCconj_nn : 0 ≤ Cconj := by positivity
  have hconj_bound : ∀ y ∈ setPow K₀ 2, ∀ a : G, len (y * a * y⁻¹) ≤ Cconj * len a := by
    intro y hy a
    by_cases ha1 : a = 1
    · subst ha1; simp [hlen_one]
    · obtain ⟨n, hn_pos, hαa_eq, hlt, _⟩ := escapeNorm_witness h1K₀ hK₀_sym hK₀_nss ha1
      set m := n - 1
      set k := m / Nc
      have hNck_le : Nc * k ≤ m := Nat.mul_div_le m Nc
      have htriple : setPow ({1, a, a⁻¹} : Set G) m ⊆ K₀ := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := setPow_triple_subset_zpow a m hx
        exact hlt j (by omega)
      have hsub_Wc := hNc_esc {1, a, a⁻¹} m k (by simp) (symm_triple a) htriple hNck_le
      have hyinv : y⁻¹ ∈ setPow K₀ 2 := inv_mem_setPow hK₀_sym hy
      have hpow_conj : ∀ j : ℤ, j.natAbs ≤ k → (y * a * y⁻¹) ^ j ∈ K₀ := fun j hj ↦ by
        have haj_in : a ^ j ∈ Wc := by
          have hj_set : a ^ j ∈ setPow ({1, a, a⁻¹} : Set G) k := by
            cases j with
            | ofNat r =>
                simpa using setPow_mono_le (by simp) (by simpa using hj)
                  (pow_mem_setPow (by simp : a ∈ ({1, a, a⁻¹} : Set G)) r)
            | negSucc r =>
                rw [zpow_negSucc, ← inv_pow]
                exact setPow_mono_le (by simp) (by simpa using hj)
                  (pow_mem_setPow (by simp : a⁻¹ ∈ ({1, a, a⁻¹} : Set G)) (r + 1))
          exact interior_subset (hsub_Wc hj_set)
        have hconj_eq : (y * a * y⁻¹) ^ j = (y⁻¹)⁻¹ * (a ^ j) * y⁻¹ := by
          rw [inv_inv, conj_zpow]
        rw [hconj_eq]
        exact hWc_conj y⁻¹ hyinv (a ^ j) haj_in
      have hα_conj : α (y * a * y⁻¹) ≤ 1 / ((k : ℝ) + 1) :=
        escapeNorm_le_inv_of_forall_zpow_mem hpow_conj
      have hnk : (n : ℝ) ≤ (Nc : ℝ) * ((k : ℝ) + 1) := by
        have h1 : m < Nc * (k + 1) := by
          have := Nat.lt_mul_div_succ m hNc_pos
          simpa [k, mul_comm] using this
        have h2 : n ≤ Nc * (k + 1) := by omega
        exact_mod_cast h2
      have hα_ratio : α (y * a * y⁻¹) ≤ (Nc : ℝ) * α a := by
        have hNc_posR : (0 : ℝ) < (Nc : ℝ) := by exact_mod_cast hNc_pos
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiv : 1 / ((k : ℝ) + 1) ≤ (Nc : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hk1_pos hn_posR]
          linarith
        calc α (y * a * y⁻¹) ≤ 1 / ((k : ℝ) + 1) := hα_conj
          _ ≤ (Nc : ℝ) / (n : ℝ) := hdiv
          _ = (Nc : ℝ) * α a := by
                change (Nc : ℝ) / (n : ℝ) = (Nc : ℝ) * escapeNorm K₀ a
                rw [hαa_eq]; ring
      calc len (y * a * y⁻¹)
          ≤ Clen * α (y * a * y⁻¹) := hlen_le _
        _ ≤ Clen * ((Nc : ℝ) * α a) := mul_le_mul_of_nonneg_left hα_ratio hClen_pos.le
        _ = Cconj * (2 * α a) := by simp only [Cconj]; ring
        _ ≤ Cconj * len a := mul_le_mul_of_nonneg_left (htwo_α_le a) hCconj_nn
  -- Step 8: Direct quadratic commutator estimate via `Φ = convLeft μ u ψ`.
  let Φ : G → ℝ := convLeft μ u ψ
  have hΦ_cont : Continuous Φ := continuous_convLeft μ hu_cont hu_comp ψ.continuous hψ_comp
  have hΦ_nn : ∀ z, 0 ≤ Φ z := fun z ↦
    integral_nonneg fun y ↦ mul_nonneg (hu_nn y) (hψIcc _).1
  have hΦ_supp : ∀ z, z ∉ setPow V₀ 4 → Φ z = 0 := fun z hz4 ↦ by
    dsimp only [Φ]
    rw [convLeft_apply]
    have hpt : ∀ y, u y * ψ (y⁻¹ * z) = 0 := fun y ↦ by
      by_cases hy : y ∈ setPow V₀ 3
      · have harg : y⁻¹ * z ∉ tsupport ψ := fun hmem ↦ by
          have hz_eq : z = y * (y⁻¹ * z) := by group
          have hz_in : z ∈ setPow V₀ 4 := by
            rw [hz_eq, show (4 : ℕ) = 3 + 1 by rfl, setPow_add, setPow_one]
            exact Set.mul_mem_mul hy (hψ_tsupp hmem)
          exact hz4 hz_in
        rw [image_eq_zero_of_notMem_tsupport harg, mul_zero]
      · have hy0 : f y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hf_supp hmem)
        simp [u, hy0]
    simp_rw [hpt]
    exact integral_zero _ _
  have hψ_half_nhds : {z : G | (1 : ℝ) / 2 ≤ ψ z} ∈ 𝓝 (1 : G) := by
    have hopen : IsOpen {z : G | (1 : ℝ) / 2 < ψ z} := isOpen_lt continuous_const ψ.continuous
    exact Filter.mem_of_superset (hopen.mem_nhds (by change (1 : ℝ) / 2 < ψ 1; rw [hψ1]; norm_num))
      fun z hz ↦ (le_of_lt hz : (1 : ℝ) / 2 ≤ ψ z)
  obtain ⟨U₁, hU₁_comp, hU₁_nhds, hU₁_sym, hU₁_pow2⟩ :=
    exists_compact_symm_nhds_one_pow_subset hψ_half_nhds 2
  have h1U₁ : (1 : G) ∈ U₁ := mem_of_mem_nhds hU₁_nhds
  have hU₁_meas : MeasurableSet U₁ := hU₁_comp.isClosed.measurableSet
  have hU₁_fin : μ U₁ ≠ ⊤ := hU₁_comp.measure_lt_top.ne
  have hU₁_vol_pos : 0 < (μ U₁).toReal := by
    have hne0 : μ U₁ ≠ 0 := by
      have hopen := (isOpen_interior.measure_pos μ
        ⟨1, mem_interior_iff_mem_nhds.mpr hU₁_nhds⟩).ne'
      exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hopen) (measure_mono interior_subset))
    exact ENNReal.toReal_pos hne0 hU₁_fin
  have hU₁_u_ge : ∀ w ∈ U₁, (1 / 2) / If ≤ u w := fun w hw ↦ by
    have hw2 : w ∈ setPow U₁ 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, setPow_add, setPow_one]
      simpa using Set.mul_mem_mul h1U₁ hw
    have hψw : 1 / 2 ≤ ψ w := hU₁_pow2 hw2
    exact div_le_div_of_nonneg_right (hψw.trans (hf_ge_ψ w)) hIf_pos.le
  have hΦ_ge_U₁ : ∀ z ∈ U₁, (μ U₁).toReal / (4 * If) ≤ Φ z := fun z hz ↦ by
    have hint_ind : Integrable (U₁.indicator (fun _ : G ↦ (1 / 2) / If * (1 / 2))) μ :=
      (integrableOn_const hU₁_fin).integrable_indicator hU₁_meas
    have hint_Φ : Integrable (fun w ↦ u w * ψ (w⁻¹ * z)) μ :=
      (hu_cont.mul (ψ.continuous.comp (continuous_inv.mul continuous_const)))
        |>.integrable_of_hasCompactSupport hu_comp.mul_right
    calc (μ U₁).toReal / (4 * If)
        = (μ U₁).toReal * ((1 / 2) / If * (1 / 2)) := by ring
      _ = ∫ w, U₁.indicator (fun _ : G ↦ (1 / 2) / If * (1 / 2)) w ∂μ := by
          rw [integral_indicator hU₁_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ w, u w * ψ (w⁻¹ * z) ∂μ := by
          refine integral_mono hint_ind hint_Φ fun w ↦ ?_
          by_cases hw : w ∈ U₁
          · rw [Set.indicator_of_mem hw]
            have hwinv : w⁻¹ ∈ U₁ := by rw [← hU₁_sym]; exact Set.inv_mem_inv.mpr hw
            have hprod2 : w⁻¹ * z ∈ setPow U₁ 2 := by
              rw [show (2 : ℕ) = 1 + 1 by rfl, setPow_add, setPow_one]
              exact Set.mul_mem_mul hwinv hz
            exact mul_le_mul (hU₁_u_ge w hw) (hU₁_pow2 hprod2) (by norm_num) (hu_nn w)
          · rw [Set.indicator_of_notMem hw]
            exact mul_nonneg (hu_nn w) (hψIcc _).1
  set c₁ : ℝ := ((μ U₁).toReal) ^ 2 / (8 * If ^ 2)
  have hc₁_pos : 0 < c₁ := by positivity
  have hconvΦ_low : c₁ ≤ convLeft μ u Φ 1 := by
    have hint_ind : Integrable (U₁.indicator (fun _ : G ↦
        ((1 / 2) / If) * ((μ U₁).toReal / (4 * If)))) μ :=
      (integrableOn_const hU₁_fin).integrable_indicator hU₁_meas
    have hint_c : Integrable (fun y ↦ u y * Φ (y⁻¹ * 1)) μ :=
      (hu_cont.mul (hΦ_cont.comp (continuous_inv.mul continuous_const)))
        |>.integrable_of_hasCompactSupport hu_comp.mul_right
    calc c₁
        = (μ U₁).toReal * (((1 / 2) / If) * ((μ U₁).toReal / (4 * If))) := by
            simp only [c₁]; ring
      _ = ∫ y, U₁.indicator (fun _ : G ↦ ((1 / 2) / If) * ((μ U₁).toReal / (4 * If))) y ∂μ := by
          rw [integral_indicator hU₁_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ convLeft μ u Φ 1 := by
          rw [convLeft_apply]
          refine integral_mono hint_ind hint_c fun y ↦ ?_
          by_cases hy : y ∈ U₁
          · rw [Set.indicator_of_mem hy, mul_one]
            have hyinv : y⁻¹ ∈ U₁ := by rw [← hU₁_sym]; exact Set.inv_mem_inv.mpr hy
            exact mul_le_mul (hU₁_u_ge y hy) (hΦ_ge_U₁ y⁻¹ hyinv) (by positivity) (hu_nn y)
          · rw [Set.indicator_of_notMem hy]
            exact mul_nonneg (hu_nn y) (hΦ_nn _)
  set C₀ : ℝ := 2 * Clen * Cconj ^ 2 / c₁
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hcomm : ∀ g h : G, len g ≤ 1 → len h ≤ 1 → len (g * h * g⁻¹ * h⁻¹) ≤ C₀ * len g * len h := by
    intro g h hg1 hh1
    have hgK : g ∈ K₀ := by by_contra hout; linarith [hlen_ge2 g hout]
    have hhK : h ∈ K₀ := by by_contra hout; linarith [hlen_ge2 h hout]
    set z : G := g⁻¹ * h⁻¹
    have hzK2 : z ∈ setPow K₀ 2 := by
      have hginv : g⁻¹ ∈ K₀ := by rw [← hK₀_sym]; exact Set.inv_mem_inv.mpr hgK
      have hhinv : h⁻¹ ∈ K₀ := by rw [← hK₀_sym]; exact Set.inv_mem_inv.mpr hhK
      rw [show (2 : ℕ) = 1 + 1 by rfl, setPow_add, setPow_one]
      exact Set.mul_mem_mul hginv hhinv
    have hzinvK2 : z⁻¹ ∈ setPow K₀ 2 := inv_mem_setPow hK₀_sym hzK2
    set x : G := g * h * g⁻¹ * h⁻¹
    by_cases hx1 : x = 1
    · rw [hx1, hlen_one]
      exact mul_nonneg (mul_nonneg hC₀_nn (hlen_nn g)) (hlen_nn h)
    · obtain ⟨n, hn_pos, hαx_eq, hx_lt, hxn_out⟩ := escapeNorm_witness h1K₀ hK₀_sym hK₀_nss hx1
      have hconv_xn0 : convLeft μ u (leftTrans (x ^ n) Φ) 1 = 0 := by
        rw [convLeft_apply]
        simp only [leftTrans_apply]
        have hpt : ∀ y, u y * Φ ((x ^ n)⁻¹ * (y⁻¹ * 1)) = 0 := fun y ↦ by
          by_cases hy : y ∈ setPow V₀ 3
          · have harg_not : (x ^ n)⁻¹ * (y⁻¹ * 1) ∉ setPow V₀ 4 := fun h4 ↦ by
              have h4inv : ((x ^ n)⁻¹ * (y⁻¹ * 1))⁻¹ ∈ setPow V₀ 4 := inv_mem_setPow hV₀_sym h4
              have hyinv : y⁻¹ ∈ setPow V₀ 3 := inv_mem_setPow hV₀_sym hy
              have hdecomp : x ^ n = y⁻¹ * ((x ^ n)⁻¹ * (y⁻¹ * 1))⁻¹ := by group
              have hx7 : x ^ n ∈ setPow V₀ 7 := by
                rw [hdecomp, show (7 : ℕ) = 3 + 4 by rfl, setPow_add]
                exact Set.mul_mem_mul hyinv h4inv
              exact hxn_out (hV₀_pow7 hx7)
            rw [hΦ_supp _ harg_not, mul_zero]
          · have hy0 : f y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hf_supp hmem)
            simp [u, hy0]
        simp_rw [hpt]
        exact integral_zero _ _
      -- Bound each single term `|convLeft μ u (L_y (L_a η_b - η_b)) 1| ≤ Cconj^2 * len a * len b`.
      have hterm_bound : ∀ (y a b : G), y ∈ setPow K₀ 2 →
          |convLeft μ u (fun w ↦
              leftTrans y (fun t ↦ leftTrans a (fun s ↦ leftTrans b (leftTrans z Φ) s -
                leftTrans z Φ s) t - (leftTrans b (leftTrans z Φ) t - leftTrans z Φ t)) w) 1| ≤
            Cconj ^ 2 * len a * len b := by
        intro y a b hyK2
        let ηb : G → ℝ := fun s ↦ leftTrans b (leftTrans z Φ) s - leftTrans z Φ s
        have hηb_cont : Continuous ηb :=
          (hΦ_cont.comp (continuous_const.mul (continuous_const.mul continuous_id))).sub
            (hΦ_cont.comp (continuous_const.mul continuous_id))
        have hηb_sup : ∀ s, |ηb s| ≤ Cconj * len b := fun s ↦ by
          dsimp only [ηb]
          simp only [leftTrans_apply]
          set c := z⁻¹ * b * z
          have harg : z⁻¹ * (b⁻¹ * s) = c⁻¹ * (z⁻¹ * s) := by simp only [c]; group
          rw [harg]
          have h1 := abs_leftTrans_convLeft_sub_le μ hu_cont hu_comp ψ.continuous
            (fun w ↦ by rw [abs_of_nonneg (hψIcc w).1]; exact (hψIcc w).2) c (z⁻¹ * s)
          have h2 : ∫ r, |u (c⁻¹ * r) - u r| ∂μ ≤ len c := by
            have hr_nn : 0 ≤ ∫ r, |modRightTrans c u r - u r| ∂μ :=
              integral_nonneg fun _ ↦ abs_nonneg _
            dsimp only [len]; linarith
          have h3 : len c ≤ Cconj * len b := by
            have hc_eq : c = z⁻¹ * b * (z⁻¹)⁻¹ := by simp [c]
            rw [hc_eq]
            exact hconj_bound z⁻¹ hzinvK2 b
          exact h1.trans (h2.trans h3)
        have hconv_eq : convLeft μ u (fun w ↦
            leftTrans y (fun t ↦ leftTrans a ηb t - ηb t) w) 1 =
            convLeft μ (fun r ↦ modRightTrans (y * a) u r - modRightTrans y u r) ηb 1 := by
          have hfun : (fun w ↦ leftTrans y (fun t ↦ leftTrans a ηb t - ηb t) w) =
              fun w ↦ leftTrans (y * a) ηb w - leftTrans y ηb w := by
            ext w; simp [leftTrans_apply, mul_inv_rev, mul_assoc]
          rw [hfun]
          have hi1 : Integrable (fun r ↦ u r * leftTrans (y * a) ηb (r⁻¹ * 1)) μ :=
            (hu_cont.mul (hηb_cont.comp (continuous_const.mul
              (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport
              hu_comp.mul_right
          have hi2 : Integrable (fun r ↦ u r * leftTrans y ηb (r⁻¹ * 1)) μ :=
            (hu_cont.mul (hηb_cont.comp (continuous_const.mul
              (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport
              hu_comp.mul_right
          rw [convLeft_sub μ hi1 hi2,
            convLeft_leftTrans μ hu_cont hu_comp hηb_cont (y * a) 1,
            convLeft_leftTrans μ hu_cont hu_comp hηb_cont y 1]
          have hj1 : Integrable (fun r ↦ modRightTrans (y * a) u r * ηb (r⁻¹ * 1)) μ :=
            ((continuous_modRightTrans hu_cont (y * a)).mul
              (hηb_cont.comp (continuous_inv.mul continuous_const)))
              |>.integrable_of_hasCompactSupport
                (hasCompactSupport_modRightTrans hu_comp (y * a)).mul_right
          have hj2 : Integrable (fun r ↦ modRightTrans y u r * ηb (r⁻¹ * 1)) μ :=
            ((continuous_modRightTrans hu_cont y).mul
              (hηb_cont.comp (continuous_inv.mul continuous_const)))
              |>.integrable_of_hasCompactSupport
                (hasCompactSupport_modRightTrans hu_comp y).mul_right
          rw [convLeft_apply, convLeft_apply, convLeft_apply, ← integral_sub hj1 hj2]
          congr 1; ext r; ring
        rw [hconv_eq]
        have hdu_int : Integrable (fun r ↦ |modRightTrans (y * a) u r - modRightTrans y u r|) μ :=
          ((continuous_modRightTrans hu_cont (y * a)).sub
            (continuous_modRightTrans hu_cont y)).abs.integrable_of_hasCompactSupport
            ((hasCompactSupport_modRightTrans hu_comp (y * a)).sub
              (hasCompactSupport_modRightTrans hu_comp y)).abs
        have h1 := abs_convLeft_le μ hdu_int hηb_sup 1
        rw [integral_abs_modRightTrans_sub_conj μ hu_cont hu_comp y a] at h1
        have h2 : ∫ r, |modRightTrans (y * a * y⁻¹) u r - u r| ∂μ ≤ Cconj * len a := by
          have hl_nn : 0 ≤ ∫ r, |u ((y * a * y⁻¹)⁻¹ * r) - u r| ∂μ :=
            integral_nonneg fun _ ↦ abs_nonneg _
          have hle_len : ∫ r, |modRightTrans (y * a * y⁻¹) u r - u r| ∂μ ≤ len (y * a * y⁻¹) := by
            dsimp only [len]; linarith
          exact hle_len.trans (hconj_bound y hyK2 a)
        calc |convLeft μ (fun r ↦ modRightTrans (y * a) u r - modRightTrans y u r) ηb 1|
            ≤ (∫ r, |modRightTrans (y * a * y⁻¹) u r - u r| ∂μ) * (Cconj * len b) := h1
          _ ≤ (Cconj * len a) * (Cconj * len b) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hCconj_nn (hlen_nn b))
          _ = Cconj ^ 2 * len a * len b := by ring
      -- Telescope `convLeft μ u (L_{x^n} Φ - Φ) 1` over `j = 0 .. n - 1`.
      have htel_step : ∀ j < n,
          |convLeft μ u (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) 1| ≤
            2 * Cconj ^ 2 * len g * len h := by
        intro j hj
        have hxjK : x ^ j ∈ K₀ := by simpa using hx_lt j (by simpa using hj)
        have hxjK2 : x ^ j ∈ setPow K₀ 2 :=
          setPow_mono_le h1K₀ (show 1 ≤ 2 by omega) (by simpa [setPow_one] using hxjK)
        let F₁ : G → ℝ := fun w ↦ leftTrans (x ^ j) (fun t ↦
          leftTrans g (fun s ↦ leftTrans h (leftTrans z Φ) s - leftTrans z Φ s) t -
            (leftTrans h (leftTrans z Φ) t - leftTrans z Φ t)) w
        let F₂ : G → ℝ := fun w ↦ leftTrans (x ^ j) (fun t ↦
          leftTrans h (fun s ↦ leftTrans g (leftTrans z Φ) s - leftTrans z Φ s) t -
            (leftTrans g (leftTrans z Φ) t - leftTrans z Φ t)) w
        have hpt_id : (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) =
            fun w ↦ F₁ w - F₂ w := by
          ext w
          dsimp only [F₁, F₂]
          simp only [leftTrans_apply]
          have ha1 : z⁻¹ * (h⁻¹ * (g⁻¹ * ((x ^ j)⁻¹ * w))) = (x ^ (j + 1))⁻¹ * w := by
            rw [pow_succ, mul_inv_rev]; simp only [x]; group
          have ha2 : z⁻¹ * (g⁻¹ * (h⁻¹ * ((x ^ j)⁻¹ * w))) = (x ^ j)⁻¹ * w := by
            simp only [z]; group
          rw [ha1, ha2]
          ring
        have hF₁_cont : Continuous F₁ :=
          ((hΦ_cont.comp (continuous_const.mul (continuous_const.mul (continuous_const.mul
            (continuous_const.mul continuous_id))))).sub
            (hΦ_cont.comp (continuous_const.mul (continuous_const.mul
              (continuous_const.mul continuous_id))))).sub
            ((hΦ_cont.comp (continuous_const.mul (continuous_const.mul
              (continuous_const.mul continuous_id)))).sub
              (hΦ_cont.comp (continuous_const.mul (continuous_const.mul continuous_id))))
        have hF₂_cont : Continuous F₂ :=
          ((hΦ_cont.comp (continuous_const.mul (continuous_const.mul (continuous_const.mul
            (continuous_const.mul continuous_id))))).sub
            (hΦ_cont.comp (continuous_const.mul (continuous_const.mul
              (continuous_const.mul continuous_id))))).sub
            ((hΦ_cont.comp (continuous_const.mul (continuous_const.mul
              (continuous_const.mul continuous_id)))).sub
              (hΦ_cont.comp (continuous_const.mul (continuous_const.mul continuous_id))))
        rw [hpt_id, convLeft_sub μ
          ((hu_cont.mul (hF₁_cont.comp (continuous_inv.mul continuous_const)))
            |>.integrable_of_hasCompactSupport hu_comp.mul_right)
          ((hu_cont.mul (hF₂_cont.comp (continuous_inv.mul continuous_const)))
            |>.integrable_of_hasCompactSupport hu_comp.mul_right)]
        have hb1 := hterm_bound (x ^ j) g h hxjK2
        have hb2 := hterm_bound (x ^ j) h g hxjK2
        calc |convLeft μ u F₁ 1 - convLeft μ u F₂ 1|
            ≤ |convLeft μ u F₁ 1| + |convLeft μ u F₂ 1| := abs_sub _ _
          _ ≤ Cconj ^ 2 * len g * len h + Cconj ^ 2 * len h * len g := add_le_add hb1 hb2
          _ = 2 * Cconj ^ 2 * len g * len h := by ring
      have hint_pow : ∀ k : ℕ, Integrable (fun y ↦ u y * leftTrans (x ^ k) Φ (y⁻¹ * 1)) μ :=
        fun k ↦ (hu_cont.mul (hΦ_cont.comp (continuous_const.mul
          (continuous_inv.mul continuous_const)))).integrable_of_hasCompactSupport hu_comp.mul_right
      have htel_sum : convLeft μ u (leftTrans (x ^ n) Φ) 1 - convLeft μ u Φ 1 =
          ∑ j ∈ Finset.range n,
            convLeft μ u (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) 1 := by
        have hsplit : ∀ j : ℕ,
            convLeft μ u (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) 1 =
            convLeft μ u (leftTrans (x ^ (j + 1)) Φ) 1 - convLeft μ u (leftTrans (x ^ j) Φ) 1 :=
          fun j ↦ convLeft_sub μ (hint_pow (j + 1)) (hint_pow j)
        simp_rw [hsplit]
        rw [Finset.sum_range_sub (fun j ↦ convLeft μ u (leftTrans (x ^ j) Φ) 1) n]
        have h0 : leftTrans (x ^ 0) Φ = Φ := by ext w; simp [leftTrans_apply]
        rw [h0]
      have hmain : c₁ ≤ (n : ℝ) * (2 * Cconj ^ 2 * len g * len h) := by
        calc c₁
            ≤ convLeft μ u Φ 1 := hconvΦ_low
          _ = |convLeft μ u (leftTrans (x ^ n) Φ) 1 - convLeft μ u Φ 1| := by
                rw [hconv_xn0, zero_sub, abs_neg,
                  abs_of_nonneg (le_trans hc₁_pos.le hconvΦ_low)]
          _ = |∑ j ∈ Finset.range n,
                convLeft μ u (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) 1| := by
                rw [htel_sum]
          _ ≤ ∑ j ∈ Finset.range n,
                |convLeft μ u (fun w ↦ leftTrans (x ^ (j + 1)) Φ w - leftTrans (x ^ j) Φ w) 1| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range n, (2 * Cconj ^ 2 * len g * len h) := by
                gcongr with j hj
                exact htel_step j (Finset.mem_range.mp hj)
          _ = (n : ℝ) * (2 * Cconj ^ 2 * len g * len h) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hα_le : α x ≤ (2 * Cconj ^ 2 / c₁) * len g * len h := by
        change escapeNorm K₀ x ≤ _
        rw [hαx_eq, div_le_iff₀ hn_posR]
        have hdiv : 1 ≤ (n : ℝ) * ((2 * Cconj ^ 2 / c₁) * len g * len h) := by
          have hrew : (n : ℝ) * ((2 * Cconj ^ 2 / c₁) * len g * len h) =
              ((n : ℝ) * (2 * Cconj ^ 2 * len g * len h)) / c₁ := by ring
          rw [hrew, one_le_div hc₁_pos]
          exact hmain
        linarith
      calc len x
          ≤ Clen * α x := hlen_le x
        _ ≤ Clen * ((2 * Cconj ^ 2 / c₁) * len g * len h) :=
            mul_le_mul_of_nonneg_left hα_le hClen_pos.le
        _ = C₀ * len g * len h := by simp only [C₀]; ring
  exact ⟨{
    len := len
    len_nonneg := hlen_nn
    len_one := hlen_one
    len_inv := hlen_inv
    len_mul_le := hlen_mul
    continuous_len := hlen_cont
    tendsto_len_nhds_one := htendsto
    r₀ := 1
    hr₀_pos := zero_lt_one
    c₀ := 1 / Clen
    hc₀_pos := by positivity
    escape := hescape
    C₀ := C₀
    hC₀_nonneg := hC₀_nn
    commutator_le := hcomm
  }⟩

end GleasonNormProof

/-- **Gleason's Metric Theorem**: every locally compact Hausdorff topological group with no small
subgroups admits a `GleasonLength` satisfying the linear escape estimate and the quadratic
commutator bound. -/
theorem exists_gleasonLength_of_hasNoSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hNSS : HasNoSmallSubgroups G) :
    Nonempty (GleasonLength G) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact exists_gleasonLength_of_hasNoSmallSubgroups_aux Measure.haar hNSS

end TopologicalGroup
