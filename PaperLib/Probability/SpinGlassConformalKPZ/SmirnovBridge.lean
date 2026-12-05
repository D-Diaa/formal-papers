/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovCorners

/-!
# Smirnov Boundary Bridge: Triangle-Side Localization, Short Walks, and Crossing Bridge

Instantiates `PaperLib.Probability.CardyChart.bdryArc_eventually_near_image` on all three sides of
`equilateralTriangle` (both CCW and CW orientations) and the upper-left sub-arc `[idx2, idxMark)`,
establishes short interior/boundary primal walks (`exists_interior_walk_close`,
`exists_walk_to_cornerAt`), proves `exists_true_walk_along_path`, and proves the Crossing Bridge
Theorem `smirnovHB_markEdge_eventually_le_shrunk`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Complex Metric Set Filter Topology MeasureTheory
open PaperLib.Probability

private lemma sqrt3_pos_sb : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_sb : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

namespace CardyChart

variable (S : CardyChart)

private lemma markParam_mem_Ioo : 1 - S.x + 3 * S.ε ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [S.hx.2, S.hε0], by linarith [S.hε_lt_x_div_8, S.hx.1]⟩

private lemma markParam_mem_Icc : 1 - S.x + 3 * S.ε ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self S.markParam_mem_Ioo

/-! #### Instantiations on the 3 sides of `equilateralTriangle` and the upper-left sub-arc -/

private lemma openSegment_connected {a b : ℂ} : IsPreconnected (openSegment ℝ a b) := by
  rw [openSegment_eq_image]
  exact isPreconnected_Ioo.image _ (by fun_prop)

private lemma segment_sdiff_endpoints {a b : ℂ} (hab : a ≠ b) :
    segment ℝ a b \ {a, b} = openSegment ℝ a b := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    segment_eq_image, openSegment_eq_image, mem_image, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht0 fun h ↦ hne (Or.inl (by simp [← h])),
      lt_of_le_of_ne ht1 fun h ↦ hne (Or.inr (by simp [h]))⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ?_⟩
    rintro (h | h)
    · have ht0' : t • (b - a) = 0 := by
        calc t • (b - a) = (1 - t) • a + t • b - a := by module
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp ht0' with h0 | hba
      · linarith
      · exact hab (sub_eq_zero.mp hba).symm
    · have ht1' : (1 - t) • (a - b) = 0 := by
        calc (1 - t) • (a - b) = (1 - t) • a + t • b - b := by module
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp ht1' with h0 | hab'
      · linarith
      · exact hab (sub_eq_zero.mp hab')

private lemma isPreconnected_segment_sdiff_left {a b : ℂ} (hab : a ≠ b) :
    IsPreconnected (segment ℝ a b \ {a}) := by
  have heq : segment ℝ a b \ {a} = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Ioc 0 1 := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, segment_eq_image, mem_image, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht0 fun h ↦ hne (by simp [← h]), ht1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨⟨t, ⟨ht0.le, ht1⟩, rfl⟩, fun h ↦ ?_⟩
      have h' : t • (b - a) = 0 := by
        calc t • (b - a) = (1 - t) • a + t • b - a := by module
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h' with h0 | hba
      · linarith
      · exact hab (sub_eq_zero.mp hba).symm
  rw [heq]
  exact isPreconnected_Ioc.image _ (by fun_prop)

private lemma isPreconnected_segment_sdiff_right {a b : ℂ} (hab : a ≠ b) :
    IsPreconnected (segment ℝ a b \ {b}) := by
  rw [segment_symm]; exact isPreconnected_segment_sdiff_left hab.symm

private lemma isPreconnected_union_two_sides_sdiff {a b c : ℂ} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ∉ segment ℝ a b) (hac' : a ∉ segment ℝ b c) :
    IsPreconnected ((segment ℝ a b ∪ segment ℝ b c) \ {a, c}) := by
  have heq : (segment ℝ a b ∪ segment ℝ b c) \ {a, c} =
      (segment ℝ a b \ {a}) ∪ (segment ℝ b c \ {c}) := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz | hz, hne⟩
      · exact Or.inl ⟨hz, fun h ↦ hne (Or.inl h)⟩
      · exact Or.inr ⟨hz, fun h ↦ hne (Or.inr h)⟩
    · rintro (⟨hz, hza⟩ | ⟨hz, hzc⟩)
      · exact ⟨Or.inl hz, fun h ↦ h.elim (fun hr ↦ hza hr) (fun hr ↦ hca (hr ▸ hz))⟩
      · exact ⟨Or.inr hz, fun h ↦ h.elim (fun hr ↦ hac' (hr ▸ hz)) (fun hr ↦ hzc hr)⟩
  rw [heq]
  exact (isPreconnected_segment_sdiff_left hab).union b
    ⟨right_mem_segment ℝ a b, hab.symm⟩ ⟨left_mem_segment ℝ b c, hbc⟩
    (isPreconnected_segment_sdiff_right hbc)

private lemma bdryArc_near_triangle_arc {wa wb wc : ℂ}
    (hwa : wa ∈ frontier equilateralTriangle) (hwb : wb ∈ frontier equilateralTriangle)
    (hwc : wc ∈ frontier equilateralTriangle) (hab : wa ≠ wb) (hac : wa ≠ wc) (hbc : wb ≠ wc)
    (SA SB : Set ℂ) (hSA_fr : SA ⊆ frontier equilateralTriangle)
    (hSB_fr : SB ⊆ frontier equilateralTriangle)
    (hAB_u : SA ∪ SB = frontier equilateralTriangle) (hAB_i : SA ∩ SB = {wa, wb})
    (hA_conn : IsPreconnected (SA \ {wa, wb})) (hB_conn : IsPreconnected (SB \ {wa, wb}))
    (hwcB : wc ∈ SB \ {wa, wb})
    {ea eb ec : ℝ → HexDirEdge}
    (hea : ∀ᶠ δ in 𝓝[>] 0, ea δ ∈ bdryEdges (S.approxDom δ))
    (heb : ∀ᶠ δ in 𝓝[>] 0, eb δ ∈ bdryEdges (S.approxDom δ))
    (hec : ∀ᶠ δ in 𝓝[>] 0, ec δ ∈ bdryEdges (S.approxDom δ))
    (ha_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ea δ)))
      (𝓝[>] 0) (𝓝 (S.φInv wa)))
    (hb_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (eb δ)))
      (𝓝[>] 0) (𝓝 (S.φInv wb)))
    (hc_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ec δ)))
      (𝓝[>] 0) (𝓝 (S.φInv wc)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (jb jc : ℕ),
        jb < jc → jc < bdryOrbitLen (S.approxDom δ) (ea δ) →
        (bdryNext (S.approxDom δ))^[jb] (ea δ) = eb δ →
        (bdryNext (S.approxDom δ))^[jc] (ea δ) = ec δ →
        ∀ e ∈ bdryArc (S.approxDom δ) (ea δ) 0 jb,
          ∃ z ∈ S.φInv '' SA, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  let sp := PaperLib.Probability.CardyChart.spherePt S
  have hinj : Set.InjOn sp (frontier equilateralTriangle) :=
    (PaperLib.Probability.CardyChart.spherePt_injOn S).mono frontier_subset_closure
  have hua : sp wa ∈ sphere (0 : ℂ) 1 := PaperLib.Probability.CardyChart.spherePt_mem_sphere S hwa
  have hub : sp wb ∈ sphere (0 : ℂ) 1 := PaperLib.Probability.CardyChart.spherePt_mem_sphere S hwb
  have huc : sp wc ∈ sphere (0 : ℂ) 1 := PaperLib.Probability.CardyChart.spherePt_mem_sphere S hwc
  have huab : sp wa ≠ sp wb := fun h ↦ hab (hinj hwa hwb h)
  have huac : sp wa ≠ sp wc := fun h ↦ hac (hinj hwa hwc h)
  have hubc : sp wb ≠ sp wc := fun h ↦ hbc (hinj hwb hwc h)
  have huU : sp '' SA ∪ sp '' SB = sphere (0 : ℂ) 1 := by
    rw [← Set.image_union, hAB_u, PaperLib.Probability.CardyChart.spherePt_image_frontier S]
  have huI : sp '' SA ∩ sp '' SB = {sp wa, sp wb} := by
    rw [← Set.image_inter_on (fun x hx y hy h ↦ hinj (hSB_fr hx) (hSA_fr hy) h), hAB_i,
      Set.image_pair]
  have hdiff_img : ∀ {X : Set ℂ}, X ⊆ frontier equilateralTriangle →
      sp '' X \ {sp wa, sp wb} = sp '' (X \ {wa, wb}) := by
    intro X hX; ext u; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hne⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rintro (rfl | rfl) <;> exact hne (by simp)
    · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro (h | h)
      · exact hne (Or.inl (hinj (hX hw) hwa h))
      · exact hne (Or.inr (hinj (hX hw) hwb h))
  have hAc : IsPreconnected (sp '' SA \ {sp wa, sp wb}) := by
    rw [hdiff_img hSA_fr]
    exact hA_conn.image _ ((PaperLib.Probability.CardyChart.continuousOn_spherePt S).mono
      (Set.sdiff_subset.trans (hSA_fr.trans frontier_subset_closure)))
  have hBc : IsPreconnected (sp '' SB \ {sp wa, sp wb}) := by
    rw [hdiff_img hSB_fr]
    exact hB_conn.image _ ((PaperLib.Probability.CardyChart.continuousOn_spherePt S).mono
      (Set.sdiff_subset.trans (hSB_fr.trans frontier_subset_closure)))
  have hucB : sp wc ∈ sp '' SB \ {sp wa, sp wb} := by
    rw [hdiff_img hSB_fr]; exact ⟨wc, hwcB, rfl⟩
  have himg_eq : S.schoenflies '' (sp '' SA) = S.φInv '' SA := by
    rw [← Set.image_comp]; ext z
    simp [sp, Function.comp_apply, PaperLib.Probability.CardyChart.schoenflies_spherePt]
  have hres := PaperLib.Probability.CardyChart.bdryArc_eventually_near_image S hua hub huc
    huab huac hubc huU huI hAc hBc hucB hea heb hec
    (PaperLib.Probability.CardyChart.schoenflies_spherePt S wa ▸ ha_lim)
    (PaperLib.Probability.CardyChart.schoenflies_spherePt S wb ▸ hb_lim)
    (PaperLib.Probability.CardyChart.schoenflies_spherePt S wc ▸ hc_lim) hη
  simpa only [himg_eq] using hres

private lemma mem_sideA_iff {w : ℂ} :
    w ∈ segment ℝ (0 : ℂ) 1 ↔ w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp [Complex.real_smul], by simp [Complex.real_smul, hb],
      by simp [Complex.real_smul]; linarith⟩
  · rintro ⟨him, h0, h1⟩
    refine ⟨1 - w.re, w.re, by linarith, h0, by ring, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul, him]

private lemma mem_sideB_iff {w : ℂ} :
    w ∈ segment ℝ (1 : ℂ) equilateralTopVertex ↔
      w.re + w.im / Real.sqrt 3 = 1 ∧ 0 ≤ w.im ∧ w.im ≤ Real.sqrt 3 / 2 := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • (1 : ℂ) + b • equilateralTopVertex).re = a + b / 2 := by
      simp [Complex.real_smul, re_equilateralTopVertex]; ring
    have him : (a • (1 : ℂ) + b • equilateralTopVertex).im = b * Real.sqrt 3 / 2 := by
      simp [Complex.real_smul, im_equilateralTopVertex]; ring
    have hdiv : (a • (1 : ℂ) + b • equilateralTopVertex).im / Real.sqrt 3 = b / 2 := by
      rw [him]; field_simp
    exact ⟨by rw [hre, hdiv]; linarith, by rw [him]; positivity,
      by rw [him]; nlinarith [sqrt3_pos_sb]⟩
  · rintro ⟨heq, h0, h1⟩
    set b : ℝ := 2 * w.im / Real.sqrt 3
    have hb0 : 0 ≤ b := by positivity
    have hb1 : b ≤ 1 := by
      have : 2 * w.im ≤ Real.sqrt 3 := by linarith
      exact (div_le_one sqrt3_pos_sb).mpr this
    have heq' : w.re * Real.sqrt 3 + w.im = Real.sqrt 3 := by
      have := congrArg (· * Real.sqrt 3) heq
      simp only [add_mul, div_mul_cancel₀ _ hne, one_mul] at this
      exact this
    refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, mul_one, zero_mul, sub_zero, b]
      field_simp; linarith
    · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, one_im,
        re_equilateralTopVertex, im_equilateralTopVertex, mul_zero, zero_mul, add_zero, b]
      field_simp; ring

private lemma mem_sideC_iff {w : ℂ} :
    w ∈ segment ℝ equilateralTopVertex (0 : ℂ) ↔
      w.re - w.im / Real.sqrt 3 = 0 ∧ 0 ≤ w.im ∧ w.im ≤ Real.sqrt 3 / 2 := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • equilateralTopVertex + b • (0 : ℂ)).re = a / 2 := by
      simp [Complex.real_smul, re_equilateralTopVertex]; ring
    have him : (a • equilateralTopVertex + b • (0 : ℂ)).im = a * Real.sqrt 3 / 2 := by
      simp [Complex.real_smul, im_equilateralTopVertex]; ring
    have hdiv : (a • equilateralTopVertex + b • (0 : ℂ)).im / Real.sqrt 3 = a / 2 := by
      rw [him]; field_simp
    exact ⟨by rw [hre, hdiv]; ring, by rw [him]; positivity,
      by rw [him]; nlinarith [sqrt3_pos_sb]⟩
  · rintro ⟨heq, h0, h1⟩
    set a : ℝ := 2 * w.im / Real.sqrt 3
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := (div_le_one sqrt3_pos_sb).mpr (by linarith)
    have heq' : w.re * Real.sqrt 3 = w.im := by
      have := congrArg (· * Real.sqrt 3) heq
      simp only [sub_mul, div_mul_cancel₀ _ hne, zero_mul] at this
      linarith
    refine ⟨a, 1 - a, ha0, by linarith, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, smul_zero, add_zero, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero, a]
      field_simp; linarith
    · simp only [Complex.real_smul, smul_zero, add_zero, mul_im, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, a]
      field_simp

private lemma mem_sideC_upper_iff {w : ℂ} :
    w ∈ segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex ↔
      w.re - w.im / Real.sqrt 3 = 0 ∧
      (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) ≤ w.im ∧ w.im ≤ Real.sqrt 3 / 2 := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
  set m : ℝ := 1 - S.x + 3 * S.ε
  have hm_lt : m < 1 := by linarith [S.hε_lt_x_div_8, S.hx.1]
  have hm_pos : 0 < m := by linarith [S.hx.2, S.hε0]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • markPt m + b • equilateralTopVertex).re = (a * m + b) / 2 := by
      simp [Complex.real_smul, markPt_def, re_equilateralTopVertex]; ring
    have him : (a • markPt m + b • equilateralTopVertex).im = (a * m + b) * (Real.sqrt 3 / 2) := by
      simp [Complex.real_smul, markPt_def, im_equilateralTopVertex]; ring
    have hdiv : (a • markPt m + b • equilateralTopVertex).im / Real.sqrt 3 = (a * m + b) / 2 := by
      rw [him]; field_simp
    have hlo' : m ≤ a * m + b := by nlinarith
    have hhi' : a * m + b ≤ 1 := by nlinarith
    exact ⟨by rw [hre, hdiv]; ring, by rw [him]; nlinarith [sqrt3_pos_sb],
      by rw [him]; nlinarith [sqrt3_pos_sb]⟩
  · rintro ⟨heq, hlo, hhi⟩
    set t : ℝ := 2 * w.im / Real.sqrt 3
    have ht_lo : m ≤ t := by
      have ht_eq : t = w.im / (Real.sqrt 3 / 2) := by simp only [t]; field_simp
      rw [ht_eq]; exact (le_div_iff₀ (by positivity)).mpr hlo
    have ht_hi : t ≤ 1 := (div_le_one sqrt3_pos_sb).mpr (by linarith)
    set b : ℝ := (t - m) / (1 - m)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - b) * m + b = t := by
      have : b * (1 - m) = t - m := div_mul_cancel₀ _ (by linarith)
      linarith
    have heq' : w.re * Real.sqrt 3 = w.im := by
      have := congrArg (· * Real.sqrt 3) heq
      simp only [sub_mul, div_mul_cancel₀ _ hne, zero_mul] at this
      linarith
    refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, markPt_def,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
      have hre_eq : ((1 - b) * m + b) * (1 / 2) = t / 2 := by rw [hcomb]; ring
      have ht_re : t / 2 = w.re := by simp only [t]; field_simp; linarith
      linarith [hre_eq, ht_re]
    · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, markPt_def,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero]
      have him_eq : ((1 - b) * m + b) * (Real.sqrt 3 / 2) = t * (Real.sqrt 3 / 2) := by rw [hcomb]
      have ht_im : t * (Real.sqrt 3 / 2) = w.im := by simp only [t]; field_simp
      linarith [him_eq, ht_im]

private lemma mem_sideC_lower_iff {w : ℂ} :
    w ∈ segment ℝ (0 : ℂ) (markPt (1 - S.x + 3 * S.ε)) ↔
      w.re - w.im / Real.sqrt 3 = 0 ∧ 0 ≤ w.im ∧
      w.im ≤ (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
  set m : ℝ := 1 - S.x + 3 * S.ε
  have hm_pos : 0 < m := by linarith [S.hx.2, S.hε0]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • (0 : ℂ) + b • markPt m).re = (b * m) / 2 := by
      simp [Complex.real_smul, markPt_def, re_equilateralTopVertex]; ring
    have him : (a • (0 : ℂ) + b • markPt m).im = (b * m) * (Real.sqrt 3 / 2) := by
      simp [Complex.real_smul, markPt_def, im_equilateralTopVertex]; ring
    have hdiv : (a • (0 : ℂ) + b • markPt m).im / Real.sqrt 3 = (b * m) / 2 := by
      rw [him]; field_simp
    have hbm_le : b * m ≤ m := by nlinarith
    exact ⟨by rw [hre, hdiv]; ring, by rw [him]; positivity,
      by rw [him]; nlinarith [sqrt3_pos_sb]⟩
  · rintro ⟨heq, h0, hhi⟩
    set b : ℝ := w.im / (m * (Real.sqrt 3 / 2))
    have hb0 : 0 ≤ b := div_nonneg h0 (by positivity)
    have hb1 : b ≤ 1 := (div_le_one (by positivity)).mpr hhi
    have hbm : b * m * (Real.sqrt 3 / 2) = w.im := by
      rw [mul_assoc]; exact div_mul_cancel₀ _ (by positivity)
    refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, smul_zero, zero_add, mul_re, ofReal_re, ofReal_im, markPt_def,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
      have hdiv : w.im / Real.sqrt 3 = b * m / 2 := by rw [← hbm]; field_simp
      linarith
    · simp only [Complex.real_smul, smul_zero, zero_add, mul_im, ofReal_re, ofReal_im, markPt_def,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero]
      linarith [hbm]

private lemma top_re_add_im_div :
    equilateralTopVertex.re + equilateralTopVertex.im / Real.sqrt 3 = 1 := by
  rw [re_equilateralTopVertex, im_equilateralTopVertex]; field_simp [sqrt3_pos_sb.ne']; ring

private lemma top_re_sub_im_div :
    equilateralTopVertex.re - equilateralTopVertex.im / Real.sqrt 3 = 0 := by
  rw [re_equilateralTopVertex, im_equilateralTopVertex]; field_simp [sqrt3_pos_sb.ne']; ring

private lemma top_notMem_sideA : equilateralTopVertex ∉ segment ℝ (0 : ℂ) 1 := fun h ↦ by
  have := (mem_sideA_iff.mp h).1; rw [im_equilateralTopVertex] at this; linarith [sqrt3_pos_sb]

private lemma zero_notMem_sideB : (0 : ℂ) ∉ segment ℝ (1 : ℂ) equilateralTopVertex := fun h ↦ by
  have := (mem_sideB_iff.mp h).1; simp at this

private lemma one_notMem_sideC : (1 : ℂ) ∉ segment ℝ equilateralTopVertex (0 : ℂ) := fun h ↦ by
  have := (mem_sideC_iff.mp h).1; simp at this

private lemma bdryArc_sideA_helper {ea eb ec : ℝ → HexDirEdge}
    (hea : ∀ᶠ δ in 𝓝[>] 0, ea δ ∈ bdryEdges (S.approxDom δ))
    (heb : ∀ᶠ δ in 𝓝[>] 0, eb δ ∈ bdryEdges (S.approxDom δ))
    (hec : ∀ᶠ δ in 𝓝[>] 0, ec δ ∈ bdryEdges (S.approxDom δ))
    (ha : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ea δ)))
      (𝓝[>] 0) (𝓝 (S.φInv 0)))
    (hb : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (eb δ)))
      (𝓝[>] 0) (𝓝 (S.φInv 1)))
    (hc : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ec δ)))
      (𝓝[>] 0) (𝓝 (S.φInv equilateralTopVertex)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (jb jc : ℕ), jb < jc → jc < bdryOrbitLen (S.approxDom δ) (ea δ) →
        (bdryNext (S.approxDom δ))^[jb] (ea δ) = eb δ →
        (bdryNext (S.approxDom δ))^[jc] (ea δ) = ec δ →
        ∀ e ∈ bdryArc (S.approxDom δ) (ea δ) 0 jb,
          ∃ z ∈ S.φInv '' segment ℝ (0 : ℂ) 1,
            dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  refine S.bdryArc_near_triangle_arc zero_mem_frontier_equilateralTriangle
    one_mem_frontier_equilateralTriangle top_mem_frontier_equilateralTriangle
    zero_ne_one top_ne_zero.symm top_ne_one.symm
    (segment ℝ (0 : ℂ) 1)
    (segment ℝ (1 : ℂ) equilateralTopVertex ∪ segment ℝ equilateralTopVertex (0 : ℂ))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inl h))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr h))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff])
    (by
      ext w; simp only [mem_inter_iff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_sideA_iff, mem_sideB_iff, mem_sideC_iff]
      constructor
      · rintro ⟨⟨him, h0, h1⟩, ⟨hB, _, _⟩ | ⟨hC, _, _⟩⟩
        · right; apply Complex.ext <;> simp [him] at hB ⊢ ; linarith
        · left; apply Complex.ext <;> simp [him] at hC ⊢ ; linarith
      · rintro (rfl | rfl)
        · exact ⟨⟨by simp, le_rfl, zero_le_one⟩, Or.inr ⟨by simp, le_rfl, by positivity⟩⟩
        · exact ⟨⟨by simp, zero_le_one, le_rfl⟩, Or.inl ⟨by simp, le_rfl, by positivity⟩⟩)
    (by rw [segment_sdiff_endpoints zero_ne_one]; exact openSegment_connected)
    (by
      rw [Set.union_comm (segment ℝ (1 : ℂ) equilateralTopVertex),
        segment_symm ℝ equilateralTopVertex (0 : ℂ),
        segment_symm ℝ (1 : ℂ) equilateralTopVertex]
      exact isPreconnected_union_two_sides_sdiff top_ne_zero.symm top_ne_one
        (fun h ↦ one_notMem_sideC (segment_symm ℝ (0 : ℂ) equilateralTopVertex ▸ h))
        (fun h ↦ zero_notMem_sideB (segment_symm ℝ equilateralTopVertex (1 : ℂ) ▸ h)))
    ⟨Or.inl (right_mem_segment ℝ _ _), fun h ↦ h.elim top_ne_zero top_ne_one⟩
    hea heb hec ha hb hc hη

/-- CCW `arcA = [0, idx1)` localizes uniformly to `φ⁻¹([0, 1])`. -/
theorem bdryArc_A_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0
        (PaperLib.Probability.CardyChart.idx1 S δ),
        ∃ z ∈ S.φInv '' segment ℝ (0 : ℂ) 1,
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  filter_upwards [hdich,
    S.bdryArc_sideA_helper (hdich.mono fun _ h ↦ h.2.1)
      (hdich.mono fun _ h ↦ h.2.2.1) (hdich.mono fun _ h ↦ h.2.2.2.1)
      (PaperLib.Probability.CardyChart.tendsto_corner0 S)
      (PaperLib.Probability.CardyChart.tendsto_corner1 S)
      (PaperLib.Probability.CardyChart.tendsto_corner2 S) hη] with δ hd hloc h12
  obtain ⟨_, _, _, _, _, _, _, hi2_lt, _, hi1_eq, hi2_eq, _, _⟩ := hd
  exact hloc (PaperLib.Probability.CardyChart.idx1 S δ)
    (PaperLib.Probability.CardyChart.idx2 S δ) h12 hi2_lt hi1_eq hi2_eq

private lemma sideB_inter_sideC_union_sideA :
    segment ℝ (1 : ℂ) equilateralTopVertex ∩
      (segment ℝ equilateralTopVertex (0 : ℂ) ∪ segment ℝ (0 : ℂ) 1) =
      {1, equilateralTopVertex} := by
  ext w; simp only [mem_inter_iff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_sideA_iff, mem_sideB_iff, mem_sideC_iff]
  constructor
  · rintro ⟨⟨hB, _, _⟩, ⟨hC, _, _⟩ | ⟨hA, _, _⟩⟩
    · right; apply Complex.ext
      · rw [re_equilateralTopVertex]; linarith
      · rw [im_equilateralTopVertex]
        have : w.im / Real.sqrt 3 = 1 / 2 := by linarith
        rw [div_eq_iff sqrt3_pos_sb.ne'] at this; linarith
    · left; apply Complex.ext <;> simp [hA] at hB ⊢ ; linarith
  · rintro (rfl | rfl)
    · exact ⟨⟨by simp, le_rfl, by positivity⟩, Or.inr ⟨by simp, zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨top_re_add_im_div, by rw [im_equilateralTopVertex]; positivity,
        by rw [im_equilateralTopVertex]⟩,
        Or.inl ⟨top_re_sub_im_div, by rw [im_equilateralTopVertex]; positivity,
          by rw [im_equilateralTopVertex]⟩⟩

private lemma sideC_inter_sideA_union_sideB :
    segment ℝ equilateralTopVertex (0 : ℂ) ∩
      (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex) =
      {equilateralTopVertex, 0} := by
  ext w; simp only [mem_inter_iff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_sideA_iff, mem_sideB_iff, mem_sideC_iff]
  constructor
  · rintro ⟨⟨hC, _, _⟩, ⟨hA, _, _⟩ | ⟨hB, _, _⟩⟩
    · right; apply Complex.ext <;> simp [hA] at hC ⊢ ; linarith
    · left; apply Complex.ext
      · rw [re_equilateralTopVertex]; linarith
      · rw [im_equilateralTopVertex]
        have : w.im / Real.sqrt 3 = 1 / 2 := by linarith
        rw [div_eq_iff sqrt3_pos_sb.ne'] at this; linarith
  · rintro (rfl | rfl)
    · exact ⟨⟨top_re_sub_im_div, by rw [im_equilateralTopVertex]; positivity,
        by rw [im_equilateralTopVertex]⟩,
        Or.inr ⟨top_re_add_im_div, by rw [im_equilateralTopVertex]; positivity,
          by rw [im_equilateralTopVertex]⟩⟩
    · exact ⟨⟨by simp, le_rfl, by positivity⟩, Or.inl ⟨by simp, le_rfl, zero_le_one⟩⟩

private lemma bdryArc_mid_apply {D : Finset (ℤ × ℤ)} {c0 c1 c2 : HexDirEdge} {k1 k2 : ℕ}
    (he0 : c0 ∈ bdryEdges D) (hc : IsThreeArcCorners D c0 k1 k2)
    (h1 : (bdryNext D)^[k1] c0 = c1) (h2 : (bdryNext D)^[k2] c0 = c2)
    {P : HexDirEdge → Prop}
    (hl : ∀ jb jc : ℕ, jb < jc → jc < bdryOrbitLen D c1 →
      (bdryNext D)^[jb] c1 = c2 → (bdryNext D)^[jc] c1 = c0 → ∀ e ∈ bdryArc D c1 0 jb, P e) :
    ∀ e ∈ bdryArc D c0 k1 k2, P e := by
  have hjb : (bdryNext D)^[k2 - k1] c1 = c2 := by
    rw [← h1, ← Function.iterate_add_apply,
      show k2 - k1 + k1 = k2 by have := hc.k1_lt_k2; omega, h2]
  have hjc : (bdryNext D)^[bdryOrbitLen D c0 - k1] c1 = c0 := by
    rw [← h1, ← Function.iterate_add_apply,
      show bdryOrbitLen D c0 - k1 + k1 = bdryOrbitLen D c0 by
        have := hc.k1_lt_k2; have := hc.k2_lt_N; omega,
      (bdryOrbitLen_spec he0).2.1]
  have hN1 : bdryOrbitLen D c1 = bdryOrbitLen D c0 := by rw [← h1]; exact bdryOrbitLen_shift he0 k1
  intro e he
  have he' : e ∈ bdryArc D c1 0 (k2 - k1) := by rw [← h1, bdryArc_rot_A he0 hc]; exact he
  exact hl (k2 - k1) (bdryOrbitLen D c0 - k1)
    (by have := hc.k1_lt_k2; have := hc.k2_lt_N; omega)
    (by rw [hN1]; have := hc.k1_pos; have := hc.k2_lt_N; omega) hjb hjc e he'

private lemma bdryArc_tail_apply {D : Finset (ℤ × ℤ)} {c0 c1 c2 : HexDirEdge} {k1 k2 : ℕ}
    (he0 : c0 ∈ bdryEdges D) (hc : IsThreeArcCorners D c0 k1 k2)
    (h1 : (bdryNext D)^[k1] c0 = c1) (h2 : (bdryNext D)^[k2] c0 = c2)
    {P : HexDirEdge → Prop}
    (hl : ∀ jb jc : ℕ, jb < jc → jc < bdryOrbitLen D c2 →
      (bdryNext D)^[jb] c2 = c0 → (bdryNext D)^[jc] c2 = c1 → ∀ e ∈ bdryArc D c2 0 jb, P e) :
    ∀ e ∈ bdryArc D c0 k2 (bdryOrbitLen D c0), P e := by
  set N := bdryOrbitLen D c0
  have hjb : (bdryNext D)^[N - k2] c2 = c0 := by
    rw [← h2, ← Function.iterate_add_apply,
      show N - k2 + k2 = N by have := hc.k2_lt_N; omega, (bdryOrbitLen_spec he0).2.1]
  have hjc : (bdryNext D)^[N - k2 + k1] c2 = c1 := by
    rw [add_comm, Function.iterate_add_apply, hjb, h1]
  have hN2 : bdryOrbitLen D c2 = N := by rw [← h2]; exact bdryOrbitLen_shift he0 k2
  intro e he
  have he' : e ∈ bdryArc D c2 0 (N - k2) := by
    rw [← h2, bdryArc_shift_add, zero_add, show N - k2 + k2 = N by have := hc.k2_lt_N; omega]
    exact he
  exact hl (N - k2) (N - k2 + k1) (by have := hc.k1_pos; omega)
    (by rw [hN2]; have := hc.k1_lt_k2; have := hc.k2_lt_N; omega) hjb hjc e he'

/-- CCW `arcB = [idx1, idx2)` localizes uniformly to `φ⁻¹([1, τ])`. -/
theorem bdryArc_B_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx1 S δ)
        (PaperLib.Probability.CardyChart.idx2 S δ),
        ∃ z ∈ S.φInv '' segment ℝ (1 : ℂ) equilateralTopVertex,
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hloc := S.bdryArc_near_triangle_arc one_mem_frontier_equilateralTriangle
    top_mem_frontier_equilateralTriangle zero_mem_frontier_equilateralTriangle
    top_ne_one.symm one_ne_zero top_ne_zero
    (segment ℝ (1 : ℂ) equilateralTopVertex)
    (segment ℝ equilateralTopVertex (0 : ℂ) ∪ segment ℝ (0 : ℂ) 1)
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl h)))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr
      (h.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff]; tauto)
    sideB_inter_sideC_union_sideA
    (by rw [segment_sdiff_endpoints top_ne_one.symm]; exact openSegment_connected)
    (by
      rw [Set.union_comm, segment_symm ℝ (0 : ℂ) 1,
        segment_symm ℝ equilateralTopVertex (0 : ℂ)]
      exact isPreconnected_union_two_sides_sdiff one_ne_zero top_ne_zero.symm
        (fun h ↦ top_notMem_sideA (segment_symm ℝ (1 : ℂ) 0 ▸ h))
        (fun h ↦ one_notMem_sideC (segment_symm ℝ (0 : ℂ) equilateralTopVertex ▸ h)))
    ⟨Or.inr (left_mem_segment ℝ _ _), fun h ↦ h.elim zero_ne_one top_ne_zero.symm⟩
    (hdich.mono fun _ h ↦ h.2.2.1)
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (hdich.mono fun _ h ↦ h.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner1 S)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S) hη
  filter_upwards [hdich, hloc] with δ hd hl h12
  obtain ⟨_, he0, _, _, _, _, _, _, _, hi1_eq, hi2_eq, hccw, _⟩ := hd
  exact bdryArc_mid_apply he0 (hccw h12) hi1_eq hi2_eq hl

/-- CCW `arcC = [idx2, N)` localizes uniformly to `φ⁻¹([τ, 0])`. -/
theorem bdryArc_C_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx2 S δ)
        (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
        ∃ z ∈ S.φInv '' segment ℝ equilateralTopVertex (0 : ℂ),
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hloc := S.bdryArc_near_triangle_arc top_mem_frontier_equilateralTriangle
    zero_mem_frontier_equilateralTriangle one_mem_frontier_equilateralTriangle
    top_ne_zero top_ne_one zero_ne_one
    (segment ℝ equilateralTopVertex (0 : ℂ))
    (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex)
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr h)))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr
      (h.elim Or.inl (fun h ↦ Or.inr (Or.inl h))))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff]; tauto)
    sideC_inter_sideA_union_sideB
    (by rw [segment_sdiff_endpoints top_ne_zero]; exact openSegment_connected)
    (by
      rw [Set.union_comm, segment_symm ℝ (1 : ℂ) equilateralTopVertex,
        segment_symm ℝ (0 : ℂ) 1]
      exact isPreconnected_union_two_sides_sdiff top_ne_one one_ne_zero
        (fun h ↦ zero_notMem_sideB (segment_symm ℝ equilateralTopVertex (1 : ℂ) ▸ h))
        (fun h ↦ top_notMem_sideA (segment_symm ℝ (1 : ℂ) 0 ▸ h)))
    ⟨Or.inl (right_mem_segment ℝ _ _), fun h ↦ h.elim top_ne_one.symm one_ne_zero⟩
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (hdich.mono fun _ h ↦ h.2.1)
    (hdich.mono fun _ h ↦ h.2.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S)
    (PaperLib.Probability.CardyChart.tendsto_corner1 S) hη
  filter_upwards [hdich, hloc] with δ hd hl h12
  obtain ⟨_, he0, _, _, _, _, _, _, _, hi1_eq, hi2_eq, hccw, _⟩ := hd
  exact bdryArc_tail_apply he0 (hccw h12) hi1_eq hi2_eq hl

/-- In the CCW orientation, `markEdge` eventually lies strictly inside `arcC`:
`idx2 < idxMark < N`. -/
theorem idxMark_eventually_in_arcC :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      PaperLib.Probability.CardyChart.idx2 S δ <
        PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ ∧
      PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ <
        bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) := by
  set mPt : ℂ := markPt (1 - S.x + 3 * S.ε)
  have hm_fr : mPt ∈ frontier equilateralTriangle :=
    markPt_mem_frontier_equilateralTriangle S.markParam_mem_Icc
  have hKAB :
      IsCompact (S.φInv '' (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex)) := by
    have h1 : IsCompact (segment ℝ (0 : ℂ) 1) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    have h2 : IsCompact (segment ℝ (1 : ℂ) equilateralTopVertex) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    exact (h1.union h2).image_of_continuousOn (S.continuousOn_φInv.mono fun w hw ↦
      frontier_subset_closure (mem_frontier_equilateralTriangle_iff.mpr
        (hw.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))))
  have hnot_AB : S.φInv mPt ∉
      S.φInv '' (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex) := by
    rintro ⟨w, hw, hEq⟩
    have hw_fr : w ∈ frontier equilateralTriangle := mem_frontier_equilateralTriangle_iff.mpr
      (hw.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
    have hmw : w = mPt := by
      have h1 := congrArg S.φ hEq
      rwa [S.φ_φInv (frontier_subset_closure hw_fr),
        S.φ_φInv (frontier_subset_closure hm_fr)] at h1
    subst hmw
    rcases hw with hw | hw
    · have him := (mem_sideA_iff.mp hw).1
      simp only [mPt, markPt_def, mul_im, ofReal_re, ofReal_im, im_equilateralTopVertex,
        re_equilateralTopVertex, zero_mul, add_zero] at him
      have hpos : 0 < (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) :=
        mul_pos (by linarith [S.hx.2, S.hε0]) (by positivity)
      linarith
    · have hB := (mem_sideB_iff.mp hw).1
      have hC := (S.mem_sideC_upper_iff.mp (left_mem_segment ℝ mPt equilateralTopVertex)).1
      have him : mPt.im = (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) := by
        simp [mPt, markPt_def, im_equilateralTopVertex]
      have hdiv : mPt.im / Real.sqrt 3 = (1 - S.x + 3 * S.ε) / 2 := by
        rw [him]; field_simp [sqrt3_pos_sb.ne']
      linarith [S.hε_lt_x_div_8, S.hx.1]
  have hneAB :
      (S.φInv '' (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex)).Nonempty :=
    ⟨S.φInv 0, 0, Or.inl (left_mem_segment ℝ _ _), rfl⟩
  set dAB := Metric.infDist (S.φInv mPt)
    (S.φInv '' (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex))
  have hdAB_pos : 0 < dAB := (hKAB.isClosed.notMem_iff_infDist_pos hneAB).mp hnot_AB
  filter_upwards [PaperLib.Probability.CardyChart.eventually_idxMark S S.markParam_mem_Ioo,
    S.bdryArc_A_eventually_near (half_pos hdAB_pos),
    S.bdryArc_B_eventually_near (half_pos hdAB_pos),
    (Metric.tendsto_nhds.mp (PaperLib.Probability.CardyChart.tendsto_markEdge S
      S.markParam_mem_Icc)) (dAB / 2) (half_pos hdAB_pos)]
    with δ him hA hB hm_close h12
  obtain ⟨_, _, hm_lt, _, hm_ne2, hm_eq⟩ := him
  refine ⟨?_, hm_lt⟩
  by_contra hle; push Not at hle
  have hlt : PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ <
      PaperLib.Probability.CardyChart.idx2 S δ := lt_of_le_of_ne hle hm_ne2
  set me := PaperLib.Probability.CardyChart.markEdge S (1 - S.x + 3 * S.ε) δ
  set im := PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ
  have hnear : ∃ z ∈ S.φInv '' (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex),
      dist ((δ : ℂ) * triangularEmbed (hexLeft me)) z < dAB / 2 := by
    by_cases hlt1 : im < PaperLib.Probability.CardyChart.idx1 S δ
    · obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
        hA h12 me (mem_bdryArc_iff.mpr ⟨im, Nat.zero_le _, hlt1, hm_eq⟩)
      exact ⟨S.φInv w, ⟨w, Or.inl hw, rfl⟩, hz⟩
    · obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
        hB h12 me (mem_bdryArc_iff.mpr ⟨im, by omega, hlt, hm_eq⟩)
      exact ⟨S.φInv w, ⟨w, Or.inr hw, rfl⟩, hz⟩
  obtain ⟨z, hz, hdz⟩ := hnear
  have hinf := Metric.infDist_le_dist_of_mem (x := S.φInv mPt) hz
  have htri := dist_triangle (S.φInv mPt) ((δ : ℂ) * triangularEmbed (hexLeft me)) z
  rw [dist_comm (S.φInv mPt) ((δ : ℂ) * triangularEmbed (hexLeft me))] at htri
  linarith [hm_close]

/-- CCW upper-left sub-arc `[idx2, idxMark)` localizes uniformly to
`φ⁻¹([markPt (1 - S.x + 3 * S.ε), τ])`. -/
theorem bdryArc_C_upper_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx2 S δ)
        (PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ),
        ∃ z ∈ S.φInv '' segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex,
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  let mPt : ℂ := markPt (1 - S.x + 3 * S.ε)
  have hm_fr : mPt ∈ frontier equilateralTriangle :=
    markPt_mem_frontier_equilateralTriangle S.markParam_mem_Icc
  have hm_ne0 : mPt ≠ 0 := markPt_ne_zero S.markParam_mem_Ioo.1.ne'
  have hm_ne_top : mPt ≠ equilateralTopVertex := markPt_ne_top S.markParam_mem_Ioo.2.ne
  let SA : Set ℂ := segment ℝ mPt equilateralTopVertex
  let SB : Set ℂ := (segment ℝ (0 : ℂ) mPt ∪ segment ℝ (0 : ℂ) 1) ∪
    segment ℝ (1 : ℂ) equilateralTopVertex
  have hSA_fr : SA ⊆ frontier equilateralTriangle := fun w hw ↦
    mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr (by
      have h := S.mem_sideC_upper_iff.mp hw
      exact mem_sideC_iff.mpr ⟨h.1, by nlinarith [S.hx.2, S.hε0, sqrt3_pos_sb], h.2.2⟩)))
  have hSB_fr : SB ⊆ frontier equilateralTriangle := by
    rintro w ((hw | hw) | hw)
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr (by
        have h := S.mem_sideC_lower_iff.mp hw
        exact mem_sideC_iff.mpr ⟨h.1, h.2.1,
          by nlinarith [S.hε_lt_x_div_8, S.hx.1, sqrt3_pos_sb]⟩)))
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inl hw)
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl hw))
  have hAB_u : SA ∪ SB = frontier equilateralTriangle := by
    ext w; constructor
    · exact fun h ↦ h.elim (fun h ↦ hSA_fr h) (fun h ↦ hSB_fr h)
    · intro hw
      rcases mem_frontier_equilateralTriangle_iff.mp hw with hA | hB | hC
      · exact Or.inr (Or.inl (Or.inr hA))
      · exact Or.inr (Or.inr hB)
      · obtain ⟨heq, h0, h1⟩ := mem_sideC_iff.mp hC
        by_cases hle : w.im ≤ (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2)
        · exact Or.inr (Or.inl (Or.inl (S.mem_sideC_lower_iff.mpr ⟨heq, h0, hle⟩)))
        · exact Or.inl (S.mem_sideC_upper_iff.mpr ⟨heq, le_of_not_ge hle, h1⟩)
  have hAB_i : SA ∩ SB = {equilateralTopVertex, mPt} := by
    ext w
    simp only [SA, SB, mPt, mem_inter_iff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      S.mem_sideC_upper_iff, S.mem_sideC_lower_iff, mem_sideA_iff, mem_sideB_iff]
    constructor
    · rintro ⟨⟨hC, hlo, hhi⟩, (⟨_, _, hlo'⟩ | ⟨hA, _, _⟩) | ⟨hB, _, _⟩⟩
      · right; have him : w.im = (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) := le_antisymm hlo' hlo
        apply Complex.ext
        · simp only [markPt_def, mul_re, ofReal_re, ofReal_im, re_equilateralTopVertex,
            im_equilateralTopVertex, zero_mul, sub_zero]
          have hdiv : w.im / Real.sqrt 3 = (1 - S.x + 3 * S.ε) / 2 := by
            rw [him]; field_simp [sqrt3_pos_sb.ne']
          linarith
        · simp [markPt_def, im_equilateralTopVertex, him]
      · exfalso; have hpos : 0 < (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) :=
          mul_pos (by linarith [S.hx.2, S.hε0]) (by positivity)
        linarith
      · left; apply Complex.ext
        · rw [re_equilateralTopVertex]; linarith
        · rw [im_equilateralTopVertex]
          have : w.im / Real.sqrt 3 = 1 / 2 := by linarith
          rw [div_eq_iff sqrt3_pos_sb.ne'] at this; linarith
    · rintro (rfl | rfl)
      · refine ⟨⟨top_re_sub_im_div,
          by rw [im_equilateralTopVertex]; nlinarith [S.hε_lt_x_div_8, S.hx.1, sqrt3_pos_sb],
          by rw [im_equilateralTopVertex]⟩,
          Or.inr ⟨top_re_add_im_div,
            by rw [im_equilateralTopVertex]; positivity, by rw [im_equilateralTopVertex]⟩⟩
      · have h1 : mPt.im = (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) := by
          simp [mPt, markPt_def, im_equilateralTopVertex]
        have h2 : mPt.re - mPt.im / Real.sqrt 3 = 0 := by
          rw [h1]; simp only [mPt, markPt_def, mul_re, ofReal_re, ofReal_im,
            re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
          field_simp [sqrt3_pos_sb.ne']; ring
        refine ⟨⟨h2, h1.symm.le, by rw [h1]; nlinarith [S.hε_lt_x_div_8, S.hx.1, sqrt3_pos_sb]⟩,
          Or.inl (Or.inl ⟨h2, by
            rw [h1]; exact mul_nonneg (by linarith [S.hx.2, S.hε0]) (by positivity), h1.le⟩)⟩
  have hAc : IsPreconnected (SA \ {equilateralTopVertex, mPt}) := by
    rw [show SA = segment ℝ equilateralTopVertex mPt from segment_symm ℝ _ _,
      segment_sdiff_endpoints hm_ne_top.symm]
    exact openSegment_connected
  have hBc : IsPreconnected (SB \ {equilateralTopVertex, mPt}) := by
    have heq : SB \ {equilateralTopVertex, mPt} =
        ((segment ℝ (0 : ℂ) mPt \ {mPt}) ∪ segment ℝ (0 : ℂ) 1) ∪
        (segment ℝ (1 : ℂ) equilateralTopVertex \ {equilateralTopVertex}) := by
      ext w; simp only [SB, Set.mem_sdiff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(h1 | h2) | h3, hne⟩
        · exact Or.inl (Or.inl ⟨h1, fun h ↦ hne (Or.inr h)⟩)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h3, fun h ↦ hne (Or.inl h)⟩
      · rintro ((⟨h1, h1'⟩ | h2) | ⟨h3, h3'⟩)
        · refine ⟨Or.inl (Or.inl h1), ?_⟩
          rintro (rfl | rfl)
          · have := (S.mem_sideC_lower_iff.mp h1).2.2
            rw [im_equilateralTopVertex] at this; nlinarith [S.hε_lt_x_div_8, S.hx.1, sqrt3_pos_sb]
          · exact h1' rfl
        · refine ⟨Or.inl (Or.inr h2), ?_⟩
          rintro (rfl | rfl)
          · exact top_notMem_sideA h2
          · have := (mem_sideA_iff.mp h2).1
            simp only [mPt, markPt_def, mul_im, ofReal_re, ofReal_im, im_equilateralTopVertex,
              re_equilateralTopVertex, zero_mul, add_zero] at this
            nlinarith [S.hx.2, S.hε0, sqrt3_pos_sb]
        · refine ⟨Or.inr h3, ?_⟩
          rintro (rfl | rfl)
          · exact h3' rfl
          · have hB := (mem_sideB_iff.mp h3).1
            have hC := (S.mem_sideC_upper_iff.mp (left_mem_segment ℝ mPt equilateralTopVertex)).1
            have him : mPt.im = (1 - S.x + 3 * S.ε) * (Real.sqrt 3 / 2) := by
              simp [mPt, markPt_def, im_equilateralTopVertex]
            have hdiv : mPt.im / Real.sqrt 3 = (1 - S.x + 3 * S.ε) / 2 := by
              rw [him]; field_simp [sqrt3_pos_sb.ne']
            linarith [S.hε_lt_x_div_8, S.hx.1]
    rw [heq]
    have h12 : IsPreconnected ((segment ℝ (0 : ℂ) mPt \ {mPt}) ∪ segment ℝ (0 : ℂ) 1) :=
      (isPreconnected_segment_sdiff_right hm_ne0.symm).union (0 : ℂ)
        ⟨left_mem_segment ℝ _ _, hm_ne0.symm⟩ (left_mem_segment ℝ _ _)
        (by rw [segment_eq_image]; exact isPreconnected_Icc.image _ (by fun_prop))
    exact h12.union (1 : ℂ) (Or.inr (right_mem_segment ℝ _ _))
      ⟨left_mem_segment ℝ _ _, top_ne_one.symm⟩
      (isPreconnected_segment_sdiff_right top_ne_one.symm)
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hidxm := PaperLib.Probability.CardyChart.eventually_idxMark S S.markParam_mem_Ioo
  have hloc := S.bdryArc_near_triangle_arc top_mem_frontier_equilateralTriangle
    hm_fr zero_mem_frontier_equilateralTriangle
    hm_ne_top.symm top_ne_zero hm_ne0 SA SB hSA_fr hSB_fr hAB_u hAB_i hAc hBc
    ⟨Or.inl (Or.inr (left_mem_segment ℝ _ _)),
      fun h ↦ h.elim top_ne_zero.symm hm_ne0.symm⟩
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (hidxm.mono fun _ h ↦ h.1)
    (hdich.mono fun _ h ↦ h.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S)
    (PaperLib.Probability.CardyChart.tendsto_markEdge S S.markParam_mem_Icc)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S) hη
  filter_upwards [hdich, hidxm, S.idxMark_eventually_in_arcC, hloc]
    with δ hd him hm hl h12
  obtain ⟨_, he0, _, _, _, _, _, _, _, _, hi2_eq, hccw, _⟩ := hd
  obtain ⟨_, _, _, _, _, hm_eq⟩ := him
  have hc := hccw h12
  have ⟨h2m, hmN⟩ := hm h12
  set c0 := PaperLib.Probability.CardyChart.corner0 S δ
  set c2 := PaperLib.Probability.CardyChart.corner2 S δ
  set me := PaperLib.Probability.CardyChart.markEdge S (1 - S.x + 3 * S.ε) δ
  set i2 := PaperLib.Probability.CardyChart.idx2 S δ
  set im := PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ
  set N := bdryOrbitLen (S.approxDom δ) c0
  have hjb : (bdryNext (S.approxDom δ))^[im - i2] c2 = me := by
    rw [← hi2_eq, ← Function.iterate_add_apply, show im - i2 + i2 = im by omega, hm_eq]
  have hjc : (bdryNext (S.approxDom δ))^[N - i2] c2 = c0 := by
    rw [← hi2_eq, ← Function.iterate_add_apply,
      show N - i2 + i2 = N by have := hc.k2_lt_N; omega, (bdryOrbitLen_spec he0).2.1]
  have hN2 : bdryOrbitLen (S.approxDom δ) c2 = N := by
    rw [← hi2_eq]; exact bdryOrbitLen_shift he0 i2
  intro e he
  have he' : e ∈ bdryArc (S.approxDom δ) c2 0 (im - i2) := by
    rw [← hi2_eq, bdryArc_shift_add, zero_add, show im - i2 + i2 = im by omega]
    exact he
  exact hl (im - i2) (N - i2) (by omega)
    (by rw [hN2]; have := hc.k1_pos; have := hc.k1_lt_k2; omega) hjb hjc e he'

/-- CW `arcA' = [0, idx2)` localizes uniformly to `φ⁻¹([0, τ])`. -/
theorem bdryArc_cw_A_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx2 S δ < PaperLib.Probability.CardyChart.idx1 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0
        (PaperLib.Probability.CardyChart.idx2 S δ),
        ∃ z ∈ S.φInv '' segment ℝ equilateralTopVertex (0 : ℂ),
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hloc := S.bdryArc_near_triangle_arc zero_mem_frontier_equilateralTriangle
    top_mem_frontier_equilateralTriangle one_mem_frontier_equilateralTriangle
    top_ne_zero.symm zero_ne_one top_ne_one
    (segment ℝ equilateralTopVertex (0 : ℂ))
    (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (1 : ℂ) equilateralTopVertex)
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr h)))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr
      (h.elim Or.inl (fun h ↦ Or.inr (Or.inl h))))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff]; tauto)
    (sideC_inter_sideA_union_sideB.trans (Set.pair_comm _ _))
    (by
      rw [segment_symm ℝ equilateralTopVertex 0, segment_sdiff_endpoints top_ne_zero.symm]
      exact openSegment_connected)
    (isPreconnected_union_two_sides_sdiff zero_ne_one top_ne_one.symm
      top_notMem_sideA zero_notMem_sideB)
    ⟨Or.inl (right_mem_segment ℝ _ _),
      fun h ↦ h.elim one_ne_zero top_ne_one.symm⟩
    (hdich.mono fun _ h ↦ h.2.1)
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (hdich.mono fun _ h ↦ h.2.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S)
    (PaperLib.Probability.CardyChart.tendsto_corner1 S) hη
  filter_upwards [hdich, hloc] with δ hd hl h21
  obtain ⟨_, _, _, _, _, hi1_lt, _, _, _, hi1_eq, hi2_eq, _, _⟩ := hd
  exact hl (PaperLib.Probability.CardyChart.idx2 S δ)
    (PaperLib.Probability.CardyChart.idx1 S δ) h21 hi1_lt hi2_eq hi1_eq

/-- CW `arcB' = [idx2, idx1)` localizes uniformly to `φ⁻¹([1, τ])`. -/
theorem bdryArc_cw_B_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx2 S δ < PaperLib.Probability.CardyChart.idx1 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx2 S δ)
        (PaperLib.Probability.CardyChart.idx1 S δ),
        ∃ z ∈ S.φInv '' segment ℝ (1 : ℂ) equilateralTopVertex,
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hloc := S.bdryArc_near_triangle_arc top_mem_frontier_equilateralTriangle
    one_mem_frontier_equilateralTriangle zero_mem_frontier_equilateralTriangle
    top_ne_one top_ne_zero one_ne_zero
    (segment ℝ (1 : ℂ) equilateralTopVertex)
    (segment ℝ equilateralTopVertex (0 : ℂ) ∪ segment ℝ (0 : ℂ) 1)
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl h)))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr
      (h.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff]; tauto)
    (sideB_inter_sideC_union_sideA.trans (Set.pair_comm _ _))
    (by
      rw [segment_symm ℝ (1 : ℂ) equilateralTopVertex, segment_sdiff_endpoints top_ne_one]
      exact openSegment_connected)
    (isPreconnected_union_two_sides_sdiff top_ne_zero zero_ne_one
      one_notMem_sideC top_notMem_sideA)
    ⟨Or.inr (left_mem_segment ℝ _ _),
      fun h ↦ h.elim top_ne_zero.symm zero_ne_one⟩
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (hdich.mono fun _ h ↦ h.2.2.1)
    (hdich.mono fun _ h ↦ h.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S)
    (PaperLib.Probability.CardyChart.tendsto_corner1 S)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S) hη
  filter_upwards [hdich, hloc] with δ hd hl h21
  obtain ⟨_, he0, _, _, _, _, _, _, _, hi1_eq, hi2_eq, _, hcw⟩ := hd
  exact bdryArc_mid_apply he0 (hcw h21) hi2_eq hi1_eq hl

/-- CW `arcC' = [idx1, N)` localizes uniformly to `φ⁻¹([0, 1])`. -/
theorem bdryArc_cw_C_eventually_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx2 S δ < PaperLib.Probability.CardyChart.idx1 S δ →
      ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx1 S δ)
        (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
        ∃ z ∈ S.φInv '' segment ℝ (0 : ℂ) 1,
          dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  have hloc := S.bdryArc_near_triangle_arc one_mem_frontier_equilateralTriangle
    zero_mem_frontier_equilateralTriangle top_mem_frontier_equilateralTriangle
    one_ne_zero top_ne_one.symm top_ne_zero.symm
    (segment ℝ (0 : ℂ) 1)
    (segment ℝ (1 : ℂ) equilateralTopVertex ∪ segment ℝ equilateralTopVertex (0 : ℂ))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inl h))
    (fun _ h ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr h))
    (by ext w; simp [mem_frontier_equilateralTriangle_iff])
    (by
      ext w; simp only [mem_inter_iff, mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_sideA_iff, mem_sideB_iff, mem_sideC_iff]
      constructor
      · rintro ⟨⟨him, _, _⟩, ⟨hB, _, _⟩ | ⟨hC, _, _⟩⟩
        · left; apply Complex.ext <;> simp [him] at hB ⊢ ; linarith
        · right; apply Complex.ext <;> simp [him] at hC ⊢ ; linarith
      · rintro (rfl | rfl)
        · exact ⟨⟨by simp, zero_le_one, le_rfl⟩, Or.inl ⟨by simp, le_rfl, by positivity⟩⟩
        · exact ⟨⟨by simp, le_rfl, zero_le_one⟩, Or.inr ⟨by simp, le_rfl, by positivity⟩⟩)
    (by
      rw [segment_symm ℝ (0 : ℂ) 1, segment_sdiff_endpoints one_ne_zero]
      exact openSegment_connected)
    (isPreconnected_union_two_sides_sdiff top_ne_one.symm top_ne_zero
      zero_notMem_sideB one_notMem_sideC)
    ⟨Or.inl (right_mem_segment ℝ _ _),
      fun h ↦ h.elim top_ne_one top_ne_zero⟩
    (hdich.mono fun _ h ↦ h.2.2.1)
    (hdich.mono fun _ h ↦ h.2.1)
    (hdich.mono fun _ h ↦ h.2.2.2.1)
    (PaperLib.Probability.CardyChart.tendsto_corner1 S)
    (PaperLib.Probability.CardyChart.tendsto_corner0 S)
    (PaperLib.Probability.CardyChart.tendsto_corner2 S) hη
  filter_upwards [hdich, hloc] with δ hd hl h21
  obtain ⟨_, he0, _, _, _, _, _, _, _, hi1_eq, hi2_eq, _, hcw⟩ := hd
  exact bdryArc_tail_apply he0 (hcw h21) hi2_eq hi1_eq hl

/-! ### Section 3: Short Interior/Boundary Walks and the Crossing Bridge Theorem -/

/-- For any compact `K ⊆ S.Ω`, there exists `ρ > 0` such that eventually for all `δ`, every two
interior sites `p, q` with centers in `K` at distance `r < ρ` are joined by a primal walk in
`approxDom δ` staying inside `closedBall (δ * embed p) (r + δ)`. -/
theorem exists_interior_walk_close {K : Set ℂ} (hKcpt : IsCompact K) (hKΩ : K ⊆ S.Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (∀ z : HexVertex, (δ : ℂ) * hexEmbed z ∈ K → IsInteriorHexVertex (S.approxDom δ) z) ∧
      ∀ p q : ℤ × ℤ, (δ : ℂ) * triangularEmbed p ∈ K → (δ : ℂ) * triangularEmbed q ∈ K →
        ∀ r : ℝ, dist ((δ : ℂ) * triangularEmbed p) ((δ : ℂ) * triangularEmbed q) ≤ r → r < ρ →
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk p q,
            ∀ u ∈ w.support, u ∈ S.approxDom δ ∧
              dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed p) ≤ r + δ := by
  by_cases hKne : K.Nonempty
  · have hKcpt' : IsCompact (S.schoenflies.symm '' K) := hKcpt.image S.schoenflies.symm.continuous
    have hKball : S.schoenflies.symm '' K ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      have hzΩ := hKΩ hz
      rw [← S.schoenflies_spec.2.1] at hzΩ
      obtain ⟨w, hw, hwEq⟩ := hzΩ
      rwa [← hwEq, Homeomorph.symm_apply_apply]
    obtain ⟨w₀, hw₀, hmax⟩ := hKcpt'.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
    set r₀ : ℝ := ‖w₀‖
    have hr₀_lt1 : r₀ < 1 := mem_ball_zero_iff.mp (hKball hw₀)
    set r₁ : ℝ := (1 + r₀) / 2
    have hr₀_r₁ : r₀ < r₁ := by dsimp only [r₁]; linarith
    have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
    have hU_open : IsOpen (S.schoenflies '' ball (0 : ℂ) r₁) :=
      S.schoenflies.isOpenMap _ isOpen_ball
    have hKU : K ⊆ S.schoenflies '' ball (0 : ℂ) r₁ := fun z hz ↦
      ⟨S.schoenflies.symm z, mem_ball_zero_iff.mpr (lt_of_le_of_lt (hmax ⟨z, hz, rfl⟩) hr₀_r₁),
        S.schoenflies.apply_symm_apply z⟩
    have hU_compl_ne : (S.schoenflies '' ball (0 : ℂ) r₁)ᶜ.Nonempty :=
      ⟨S.schoenflies 2, fun ⟨w, hw, hEq⟩ ↦ by
        have := S.schoenflies.injective hEq; subst this
        rw [mem_ball_zero_iff] at hw; norm_num at hw; linarith⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hKcpt.exists_isMinOn hKne
      (Metric.continuous_infDist_pt (S.schoenflies '' ball (0 : ℂ) r₁)ᶜ).continuousOn
    set ρ : ℝ := Metric.infDist z₀ (S.schoenflies '' ball (0 : ℂ) r₁)ᶜ
    have hρ_pos : 0 < ρ := (hU_open.isClosed_compl.notMem_iff_infDist_pos hU_compl_ne).mp
      (fun h ↦ h (hKU hz₀))
    refine ⟨ρ / 2, half_pos hρ_pos, ?_⟩
    have hi_sm := (Metric.tendsto_nhds.mp S.innerR_props.1) (1 - r₁) (by linarith)
    filter_upwards [self_mem_nhdsWithin, S.bumpR_props.2, S.innerR_props.2, hi_sm,
      Ioo_mem_nhdsGT (div_pos hρ_pos (by norm_num : (0 : ℝ) < 4))] with δ hδ hb hi hi_lt hδ4
    have hr₁_le : r₁ ≤ 1 - S.innerR δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hi.1] at hi_lt; linarith
    have hball_in : ∀ {z : ℂ}, z ∈ S.schoenflies '' ball (0 : ℂ) r₁ →
        ∀ u, z ∈ triangularVoronoiCell δ u → u ∈ S.approxDom δ := by
      rintro z ⟨w, hw, rfl⟩ u hu
      exact S.mem_approxDom_of_inner hδ hb.1.le hb.2.1 hi.1 hi.2.1 hi.2.2
        ⟨S.schoenflies w, hu, w, mem_closedBall_zero_iff.mpr
          ((mem_ball_zero_iff.mp hw).le.trans hr₁_le), rfl⟩
    constructor
    · intro z hz j
      have hdist_fz :
          dist ((δ : ℂ) * triangularEmbed (hexFace z j)) ((δ : ℂ) * hexEmbed z) < ρ := by
        rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        have h1 : ‖triangularEmbed (hexFace z j) - hexEmbed z‖ ≤ 1 := by
          have := dist_le_of_mem_triangularVoronoiCell one_pos (hexEmbed_mem_voronoi_hexFace z j)
          rwa [dist_comm, Complex.dist_eq, Complex.ofReal_one, one_mul] at this
        have h2 : δ * ‖triangularEmbed (hexFace z j) - hexEmbed z‖ ≤ δ :=
          mul_le_of_le_one_right hδ.le h1
        linarith [hδ4.2, hρ_pos]
      have hf_in : (δ : ℂ) * triangularEmbed (hexFace z j) ∈ S.schoenflies '' ball (0 : ℂ) r₁ := by
        by_contra hnot
        have h1 : ρ ≤ Metric.infDist ((δ : ℂ) * hexEmbed z) (S.schoenflies '' ball (0 : ℂ) r₁)ᶜ :=
          hmin hz
        have h2 := Metric.infDist_le_dist_of_mem (x := (δ : ℂ) * hexEmbed z) (Set.mem_compl hnot)
        rw [dist_comm] at h2; linarith
      exact hball_in hf_in _ (by simp)
    · intro p q hpK hqK r hdr hr_lt
      let γ : ℝ → ℂ := fun t ↦ (1 - t) • ((δ : ℂ) * triangularEmbed p) +
        t • ((δ : ℂ) * triangularEmbed q)
      have hγc : ContinuousOn γ (Icc 0 1) := by fun_prop
      obtain ⟨w, hw⟩ := exists_walk_along_path (u := p) (v := q) hδ hγc (by simp [γ]) (by simp [γ])
      refine ⟨w, fun u hu ↦ ?_⟩
      obtain ⟨z, hzu, t, ht, rfl⟩ := hw u hu
      have hdt : dist (γ t) ((δ : ℂ) * triangularEmbed p) ≤ r := by
        rw [dist_eq_norm, show γ t - (δ : ℂ) * triangularEmbed p =
          t • ((δ : ℂ) * triangularEmbed q - (δ : ℂ) * triangularEmbed p) by simp only [γ]; module,
          norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
        nlinarith [ht.2, dist_nonneg (x := (δ : ℂ) * triangularEmbed p)
          (y := (δ : ℂ) * triangularEmbed q)]
      have hγ_U : γ t ∈ S.schoenflies '' ball (0 : ℂ) r₁ := by
        by_contra hnot
        have h1 : ρ ≤ Metric.infDist ((δ : ℂ) * triangularEmbed p)
            (S.schoenflies '' ball (0 : ℂ) r₁)ᶜ := hmin hpK
        have h2 := Metric.infDist_le_dist_of_mem
          (x := (δ : ℂ) * triangularEmbed p) (Set.mem_compl hnot)
        rw [dist_comm] at h2; linarith
      refine ⟨hball_in hγ_U u hzu, ?_⟩
      calc dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed p)
          ≤ dist ((δ : ℂ) * triangularEmbed u) (γ t) +
            dist (γ t) ((δ : ℂ) * triangularEmbed p) := dist_triangle _ _ _
        _ ≤ δ + r := by
            rw [dist_comm ((δ : ℂ) * triangularEmbed u)]
            linarith [dist_le_of_mem_triangularVoronoiCell hδ hzu]
        _ = r + δ := add_comm _ _
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ ⟨fun _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩⟩

/-- From any interior point `z ∈ S.Ω` sufficiently close to `e(u)` (`u ∈ sphere 0 1`), there is a
primal walk in `approxDom δ` to `hexLeft (PaperLib.Probability.CardyChart.cornerAt S u δ)`
staying inside `closedBall (e u) r`. -/
theorem exists_walk_to_cornerAt {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.schoenflies u) < r' →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ p : ℤ × ℤ, z ∈ triangularVoronoiCell δ p →
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk p
              (hexLeft (PaperLib.Probability.CardyChart.cornerAt S u δ)),
            ∀ q ∈ w.support, q ∈ S.approxDom δ ∧
              dist ((δ : ℂ) * triangularEmbed q) (S.schoenflies u) ≤ r := by
  obtain ⟨ρ, hρ, hρ_map⟩ := Metric.continuousAt_iff.mp
    (S.schoenflies.continuous.continuousAt (x := u)) (r / 2) (half_pos hr)
  obtain ⟨r', hr', hr'_map⟩ := Metric.continuousAt_iff.mp
    (S.schoenflies.symm.continuous.continuousAt (x := S.schoenflies u)) (ρ / 2) (half_pos hρ)
  have hsymm_u : S.schoenflies.symm (S.schoenflies u) = u := S.schoenflies.symm_apply_apply u
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine ⟨r', hr', fun z hzΩ hdz ↦ ?_⟩
  set wz := S.schoenflies.symm z
  have hwz_ball : ‖wz‖ < 1 := by
    rw [← S.schoenflies_spec.2.1] at hzΩ; obtain ⟨w, hw, hwEq⟩ := hzΩ
    have : wz = w := by simp only [wz, ← hwEq, Homeomorph.symm_apply_apply]
    rw [this]; exact mem_ball_zero_iff.mp hw
  have hwz_u : dist wz u < ρ / 2 := by simpa [wz, hsymm_u] using hr'_map hdz
  have hi_sm1 := (Metric.tendsto_nhds.mp S.innerR_props.1) (1 - ‖wz‖) (by linarith)
  have hi_sm2 := (Metric.tendsto_nhds.mp S.innerR_props.1) (ρ / 2) (half_pos hρ)
  have hb_sm := (Metric.tendsto_nhds.mp S.bumpR_props.1) (ρ / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, PaperLib.Probability.CardyChart.cornerAt_spec S hu,
    S.bumpR_props.2, S.innerR_props.2, hi_sm1, hi_sm2, hb_sm,
    Ioo_mem_nhdsGT (div_pos (half_pos hr) (by norm_num : (0 : ℝ) < 7))]
    with δ hδ hspec hb hi hi1 hi2 hb2 hδ7 p hpz
  have hi_le1 : ‖wz‖ ≤ 1 - S.innerR δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hi.1] at hi1; linarith
  have hi_lt2 : S.innerR δ < ρ / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hi.1] at hi2; exact hi2
  have hb_lt2 : S.bumpR δ < ρ / 4 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hb.1] at hb2; exact hb2
  obtain ⟨_, _, q₀, hq₀, w₂, hw₂⟩ := hspec
  let γ : ℝ → ℂ := fun t ↦ S.schoenflies ((1 - t) • wz + t • ((1 - S.innerR δ) • u))
  have hγc : ContinuousOn γ (Icc 0 1) := by
    have hlin : Continuous (fun t : ℝ ↦ (1 - t) • wz + t • ((1 - S.innerR δ) • u)) := by fun_prop
    exact (S.schoenflies.continuous.comp hlin).continuousOn
  have hγ0 : γ 0 ∈ triangularVoronoiCell δ p := by
    simpa [γ, wz, S.schoenflies.apply_symm_apply] using hpz
  have hγ1 : γ 1 ∈ triangularVoronoiCell δ q₀ := by simpa [γ] using hq₀
  obtain ⟨w₁, hw₁⟩ := exists_walk_along_path hδ hγc hγ0 hγ1
  refine ⟨w₁.append w₂, fun q hq ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hq
  rcases hq with hq1 | hq2
  · obtain ⟨y, hyq, t, ht, rfl⟩ := hw₁ q hq1
    set wt := (1 - t) • wz + t • ((1 - S.innerR δ) • u)
    have hwt_ball : wt ∈ closedBall (0 : ℂ) (1 - S.innerR δ) :=
      (convex_closedBall (0 : ℂ) (1 - S.innerR δ)) (mem_closedBall_zero_iff.mpr hi_le1)
        (mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith [hi.2.1])]))
        (by linarith [ht.2]) ht.1 (by ring)
    have hqD : q ∈ S.approxDom δ :=
      S.mem_approxDom_of_inner hδ hb.1.le hb.2.1 hi.1 hi.2.1 hi.2.2 ⟨γ t, hyq, wt, hwt_ball, rfl⟩
    have hwt_u : dist wt u < ρ := by
      have h1 : dist ((1 - S.innerR δ) • u) u < ρ / 2 := by
        rw [dist_eq_norm, show (1 - S.innerR δ) • u - u = (-S.innerR δ) • u by module,
          norm_smul, hun, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hi.1]
        exact hi_lt2
      have hsub : wt - u = (1 - t) • (wz - u) + t • ((1 - S.innerR δ) • u - u) := by
        simp only [wt]; module
      rw [dist_eq_norm, hsub]
      calc ‖(1 - t) • (wz - u) + t • ((1 - S.innerR δ) • u - u)‖
          ≤ ‖(1 - t) • (wz - u)‖ + ‖t • ((1 - S.innerR δ) • u - u)‖ := norm_add_le _ _
        _ = (1 - t) * dist wz u + t * dist ((1 - S.innerR δ) • u) u := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1, dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - t) * (ρ / 2) + t * (ρ / 2) := by nlinarith [ht.1, ht.2, hwz_u, h1]
        _ < ρ := by linarith
    have hγt_d : dist (γ t) (S.schoenflies u) < r / 2 := hρ_map hwt_u
    have hqd : dist ((δ : ℂ) * triangularEmbed q) (γ t) ≤ δ := by
      rw [dist_comm]; exact dist_le_of_mem_triangularVoronoiCell hδ hyq
    exact ⟨hqD, (dist_triangle _ _ _).trans (by linarith [hδ7.2])⟩
  · obtain ⟨hqD, t, ht, hd7⟩ := hw₂ q (List.mem_of_mem_tail hq2)
    have hrad_d : dist (PaperLib.Probability.CardyChart.radialPt S u δ t)
        (S.schoenflies u) < r / 2 := by
      apply hρ_map
      rw [dist_eq_norm, show ((1 - S.innerR δ) + t * (S.innerR δ + 2 * S.bumpR δ)) • u - u =
        ((t * (S.innerR δ + 2 * S.bumpR δ) - S.innerR δ) : ℝ) • u by module,
        norm_smul, hun, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith [ht.1, ht.2, hi.1, hb.1]
    exact ⟨hqD, (dist_triangle _ _ _).trans (by linarith [hδ7.2])⟩

/-- **Open-Region Voronoi Connectedness**: if a continuous curve `γ : [0, 1] → ℂ` stays inside
`triangularOpenRegion δ σ` from `u` to `v` (`σ u = true`, `σ v = true`), there is a `true`-open
primal walk from `u` to `v` whose every vertex has Voronoi cell meeting `γ '' [0, 1]`. -/
theorem exists_true_walk_along_path {δ : ℝ} (hδ : 0 < δ) {σ : (ℤ × ℤ) → Bool}
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγ_open : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ triangularOpenRegion δ σ)
    {u v : ℤ × ℤ} (huσ : σ u = true) (hvσ : σ v = true)
    (hu : γ 0 ∈ triangularVoronoiCell δ u) (hv : γ 1 ∈ triangularVoronoiCell δ v) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ p ∈ w.support, σ p = true ∧ (triangularVoronoiCell δ p ∩ γ '' Icc 0 1).Nonempty := by
  let K : Set ℂ := γ '' Icc 0 1
  have hKcpt : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have hKconn : IsPreconnected K :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected.image γ hγ
  have hSfin : {p : ℤ × ℤ | (triangularVoronoiCell δ p ∩ K).Nonempty}.Finite :=
    finite_triangularVoronoiCell_inter_of_isBounded hδ hKcpt.isBounded
  let S : Finset (ℤ × ℤ) :=
    @Finset.filter (ℤ × ℤ) (fun p ↦ σ p = true) (fun _ ↦ Classical.propDecidable _) hSfin.toFinset
  have hmemS : ∀ p, p ∈ S ↔ (triangularVoronoiCell δ p ∩ K).Nonempty ∧ σ p = true := fun p ↦ by
    simp only [S, Finset.mem_filter, hSfin.mem_toFinset, Set.mem_ofPred_eq]
  have huS : u ∈ S := (hmemS u).mpr ⟨⟨γ 0, hu, ⟨0, by simp, rfl⟩⟩, huσ⟩
  have hvS : v ∈ S := (hmemS v).mpr ⟨⟨γ 1, hv, ⟨1, by simp, rfl⟩⟩, hvσ⟩
  let C : Finset (ℤ × ℤ) := primalComp S u
  let R : Finset (ℤ × ℤ) := S \ C
  have hvC : v ∈ C := by
    by_contra hv_notC
    have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, hv_notC⟩
    have huC : u ∈ C := mem_primalComp_iff.mpr ⟨huS, .nil, fun p hp ↦ by
      obtain rfl : p = u := List.mem_singleton.mp hp; exact huS⟩
    let F₁ : Set ℂ := ⋃ p ∈ C, triangularVoronoiCell δ p
    let F₂ : Set ℂ := ⋃ p ∈ R, triangularVoronoiCell δ p
    have hF₁ : IsClosed F₁ :=
      C.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_triangularVoronoiCell δ p
    have hF₂ : IsClosed F₂ :=
      R.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_triangularVoronoiCell δ p
    have hcover : K ⊆ F₁ ∪ F₂ := by
      rintro z ⟨t, ht, rfl⟩
      obtain ⟨p, hpσ, hzp⟩ := mem_triangularOpenRegion.mp (hγ_open t ht)
      have hpS : p ∈ S := (hmemS p).mpr ⟨⟨γ t, hzp, ⟨t, ht, rfl⟩⟩, hpσ⟩
      by_cases hpC : p ∈ C
      · exact Or.inl (Set.mem_biUnion hpC hzp)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hpS, hpC⟩) hzp)
    have hne1 : (K ∩ F₁).Nonempty := ⟨γ 0, ⟨0, by simp, rfl⟩, Set.mem_biUnion huC hu⟩
    have hne2 : (K ∩ F₂).Nonempty := ⟨γ 1, ⟨1, by simp, rfl⟩, Set.mem_biUnion hvR hv⟩
    have hinter : (K ∩ (F₁ ∩ F₂)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hKconn)
          F₁ F₂ hF₁ hF₂ hcover hempty with hsub1 | hsub2
      · obtain ⟨z, hzK, hz2⟩ := hne2
        exact Set.notMem_empty z (hempty ▸ ⟨hzK, hsub1 hzK, hz2⟩)
      · obtain ⟨z, hzK, hz1⟩ := hne1
        exact Set.notMem_empty z (hempty ▸ ⟨hzK, hz1, hsub2 hzK⟩)
    obtain ⟨z, _, hz1, hz2⟩ := hinter
    obtain ⟨p, hpC, hzp⟩ := Set.mem_iUnion₂.mp hz1
    obtain ⟨q, hqR, hzq⟩ := Set.mem_iUnion₂.mp hz2
    have hqS : q ∈ S := (Finset.mem_sdiff.mp hqR).1
    have hq_notC : q ∉ C := (Finset.mem_sdiff.mp hqR).2
    have hadj := adj_of_inter_triangularVoronoiCell hδ
      (show p ≠ q from fun h ↦ hq_notC (h ▸ hpC)) hzp hzq
    obtain ⟨_, wu, hwu⟩ := mem_primalComp_iff.mp hpC
    apply hq_notC
    refine mem_primalComp_iff.mpr ⟨hqS, wu.append (.cons hadj .nil), fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact hwu x hx1
    · exact hqS
  obtain ⟨_, w, hw⟩ := mem_primalComp_iff.mp hvC
  exact ⟨w, fun p hp ↦ ((hmemS p).mp (hw p hp)).symm⟩

/-- **Crossing Bridge Theorem**: in the CCW orientation, `smirnovHB` at `markEdge` is bounded
above by the shrunk continuum Voronoi crossing probability plus three corner one-arm bounds. -/
theorem smirnovHB_markEdge_eventually_le_shrunk
    {r_tip R_arc : ℝ} (hr_tip : 0 < r_tip) (hR_arc : 0 < R_arc)
    (htip0 : ∀ t ∈ Icc (0 : ℝ) (3 * S.ε), dist (S.φInv (t : ℂ)) (S.φInv 0) < r_tip)
    (htip1 : ∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ), dist (S.φInv (t : ℂ)) (S.φInv 1) < r_tip)
    (htip2 : ∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ),
      dist (S.φInv ((t : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex) < r_tip)
    (hfar0 : ∀ w ∈ segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex,
      R_arc < dist (S.φInv w) (S.φInv 0))
    (hfar1 : ∀ w ∈ segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex,
      R_arc < dist (S.φInv w) (S.φInv 1))
    (hfar2 : ∀ w ∈ segment ℝ (0 : ℂ) 1,
      R_arc < dist (S.φInv w) (S.φInv equilateralTopVertex)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ →
      smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
        (PaperLib.Probability.CardyChart.markEdge S (1 - S.x + 3 * S.ε) δ).1 ≤
        triangularCrossingProb S.Ω
          (closure S.Ω ∩ S.φ ⁻¹' shrunkBottomArc S.ε)
          (closure S.Ω ∩ S.φ ⁻¹' shrunkUpperLeftArc S.x S.ε)
          δ criticalTriangularSiteProb +
        3 * armConst * ((r_tip + 4 * δ) / R_arc) ^ armExp := by
  set mPt : ℂ := markPt (1 - S.x + 3 * S.ε)
  -- Extract strict margins for `htip0, htip1, htip2, hfar0, hfar1, hfar2` by compactness.
  have hmargin : ∃ η > 0,
      (∀ t ∈ Icc (0 : ℝ) (3 * S.ε), dist (S.φInv (t : ℂ)) (S.φInv 0) + η ≤ r_tip) ∧
      (∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ), dist (S.φInv (t : ℂ)) (S.φInv 1) + η ≤ r_tip) ∧
      (∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ),
        dist (S.φInv ((t : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex) + η ≤ r_tip) ∧
      (∀ w ∈ segment ℝ mPt equilateralTopVertex, R_arc + η ≤ dist (S.φInv w) (S.φInv 0)) ∧
      (∀ w ∈ segment ℝ mPt equilateralTopVertex, R_arc + η ≤ dist (S.φInv w) (S.φInv 1)) ∧
      (∀ w ∈ segment ℝ (0 : ℂ) 1, R_arc + η ≤ dist (S.φInv w) (S.φInv equilateralTopVertex)) := by
    have hcont_t : ContinuousOn (fun t : ℝ ↦ S.φInv (t : ℂ)) (Icc 0 1) :=
      S.continuousOn_φInv.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
        frontier_subset_closure (mem_frontier_equilateralTriangle_iff.mpr
          (Or.inl (mem_sideA_iff.mpr ⟨by simp, ht.1, ht.2⟩)))
    have hcont_top : ContinuousOn (fun t : ℝ ↦ S.φInv ((t : ℂ) * equilateralTopVertex)) (Icc 0 1) :=
      S.continuousOn_φInv.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦
        frontier_subset_closure (mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr (by
          refine ⟨t, 1 - t, ht.1, by linarith [ht.2], by ring, by simp [Complex.real_smul]⟩))))
    have hdist : ∀ c : ℂ, Continuous (fun z : ℂ ↦ dist z c) :=
      fun _ ↦ continuous_id.dist continuous_const
    have hε3 : 3 * S.ε < 1 := by linarith [S.hε_lt_x_div_8, S.hx.2]
    obtain ⟨t0, ht0, hmax0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3 * S.ε)).exists_isMaxOn
      ⟨0, le_rfl, by linarith [S.hε0]⟩
      ((hdist (S.φInv 0)).comp_continuousOn (hcont_t.mono (Icc_subset_Icc le_rfl hε3.le)))
    obtain ⟨t1, ht1, hmax1⟩ := (isCompact_Icc (a := 1 - 3 * S.ε) (b := (1 : ℝ))).exists_isMaxOn
      ⟨1, by linarith [S.hε0], le_rfl⟩
      ((hdist (S.φInv 1)).comp_continuousOn (hcont_t.mono (Icc_subset_Icc (by linarith) le_rfl)))
    obtain ⟨t2, ht2, hmax2⟩ := (isCompact_Icc (a := 1 - 3 * S.ε) (b := (1 : ℝ))).exists_isMaxOn
      ⟨1, by linarith [S.hε0], le_rfl⟩
      ((hdist (S.φInv equilateralTopVertex)).comp_continuousOn
        (hcont_top.mono (Icc_subset_Icc (by linarith) le_rfl)))
    have hKcU : IsCompact (segment ℝ mPt equilateralTopVertex) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    have hKcA : IsCompact (segment ℝ (0 : ℂ) 1) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    have hU_cl : segment ℝ mPt equilateralTopVertex ⊆ closure equilateralTriangle := fun w hw ↦
      frontier_subset_closure (mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr (by
        have h := S.mem_sideC_upper_iff.mp hw
        exact mem_sideC_iff.mpr ⟨h.1, by nlinarith [S.hx.2, S.hε0, sqrt3_pos_sb], h.2.2⟩))))
    have hA_cl : segment ℝ (0 : ℂ) 1 ⊆ closure equilateralTriangle :=
      segment_zero_one_subset_closure_equilateralTriangle
    obtain ⟨w0, hw0, hmin0⟩ := hKcU.exists_isMinOn ⟨mPt, left_mem_segment ℝ _ _⟩
      ((hdist (S.φInv 0)).comp_continuousOn (S.continuousOn_φInv.mono hU_cl))
    obtain ⟨w1, hw1, hmin1⟩ := hKcU.exists_isMinOn ⟨mPt, left_mem_segment ℝ _ _⟩
      ((hdist (S.φInv 1)).comp_continuousOn (S.continuousOn_φInv.mono hU_cl))
    obtain ⟨w2, hw2, hmin2⟩ := hKcA.exists_isMinOn ⟨0, left_mem_segment ℝ _ _⟩
      ((hdist (S.φInv equilateralTopVertex)).comp_continuousOn (S.continuousOn_φInv.mono hA_cl))
    set η := min (min (r_tip - dist (S.φInv (t0 : ℂ)) (S.φInv 0))
        (min (r_tip - dist (S.φInv (t1 : ℂ)) (S.φInv 1))
          (r_tip - dist (S.φInv ((t2 : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex))))
      (min (dist (S.φInv w0) (S.φInv 0) - R_arc)
        (min (dist (S.φInv w1) (S.φInv 1) - R_arc)
          (dist (S.φInv w2) (S.φInv equilateralTopVertex) - R_arc)))
    have hη_pos : 0 < η := by
      simp only [η, lt_min_iff]
      exact ⟨⟨by linarith [htip0 t0 ht0], by linarith [htip1 t1 ht1], by linarith [htip2 t2 ht2]⟩,
        ⟨by linarith [hfar0 w0 hw0], by linarith [hfar1 w1 hw1], by linarith [hfar2 w2 hw2]⟩⟩
    refine ⟨η, hη_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_,
      fun w hw ↦ ?_⟩
    · have hle : dist (S.φInv (t : ℂ)) (S.φInv 0) ≤ dist (S.φInv (t0 : ℂ)) (S.φInv 0) := hmax0 ht
      have : η ≤ r_tip - dist (S.φInv (t0 : ℂ)) (S.φInv 0) :=
        (min_le_left _ _).trans (min_le_left _ _); linarith
    · have hle : dist (S.φInv (t : ℂ)) (S.φInv 1) ≤ dist (S.φInv (t1 : ℂ)) (S.φInv 1) := hmax1 ht
      have : η ≤ r_tip - dist (S.φInv (t1 : ℂ)) (S.φInv 1) :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have hle : dist (S.φInv ((t : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex) ≤
          dist (S.φInv ((t2 : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex) := hmax2 ht
      have : η ≤ r_tip - dist (S.φInv ((t2 : ℂ) * equilateralTopVertex))
        (S.φInv equilateralTopVertex) :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
    · have hle : dist (S.φInv w0) (S.φInv 0) ≤ dist (S.φInv w) (S.φInv 0) := hmin0 hw
      have : η ≤ dist (S.φInv w0) (S.φInv 0) - R_arc :=
        (min_le_right _ _).trans (min_le_left _ _); linarith
    · have hle : dist (S.φInv w1) (S.φInv 1) ≤ dist (S.φInv w) (S.φInv 1) := hmin1 hw
      have : η ≤ dist (S.φInv w1) (S.φInv 1) - R_arc :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have hle : dist (S.φInv w2) (S.φInv equilateralTopVertex) ≤
          dist (S.φInv w) (S.φInv equilateralTopVertex) := hmin2 hw
      have : η ≤ dist (S.φInv w2) (S.φInv equilateralTopVertex) - R_arc :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  obtain ⟨η_m, hη_m, hm0, hm1, hm2, hmf0, hmf1, hmf2⟩ := hmargin
  obtain ⟨r1, hr1, hcol1⟩ := S.center_mem_collar1_sdiff
  obtain ⟨r2, hr2, hcol2⟩ := S.center_mem_collar2_sdiff
  set η : ℝ := min η_m (min (r1 / 2) (r2 / 2))
  have hη_pos : 0 < η := by positivity
  filter_upwards [self_mem_nhdsWithin,
    PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S,
    PaperLib.Probability.CardyChart.eventually_idxMark S S.markParam_mem_Ioo,
    S.idxMark_eventually_in_arcC, S.bumpR_props.2, hcol1, hcol2,
    S.bdryArc_A_eventually_near hη_pos, S.bdryArc_C_upper_eventually_near hη_pos]
    with δ hδ hd him hm_in hb hc1 hc2 hlocA hlocC h12
  obtain ⟨hD, he0, _, _, _, _, _, _, _, _, _, hccw, _⟩ := hd
  obtain ⟨_, _, _, _, _, hm_eq⟩ := him
  have hc := hccw h12
  have ⟨h2m, hmN⟩ := hm_in h12
  set c0 := PaperLib.Probability.CardyChart.corner0 S δ
  set i1 := PaperLib.Probability.CardyChart.idx1 S δ
  set i2 := PaperLib.Probability.CardyChart.idx2 S δ
  set im := PaperLib.Probability.CardyChart.idxMark S (1 - S.x + 3 * S.ε) δ
  rw [← hm_eq, smirnovHB_on_arcC_eq_walkEvent hD he0 hc h2m.le hmN.le]
  let E_cross := triangularCrossingEvent S.Ω (closure S.Ω ∩ S.φ ⁻¹' shrunkBottomArc S.ε)
    (closure S.Ω ∩ S.φ ⁻¹' shrunkUpperLeftArc S.x S.ε) δ
  let A0 := euclideanArmEvent δ (S.φInv 0) r_tip R_arc true
  let A1 := euclideanArmEvent δ (S.φInv 1) r_tip R_arc true
  let A2 := euclideanArmEvent δ (S.φInv equilateralTopVertex) r_tip R_arc true
  have hsub : walkEvent (S.approxDom δ)
      (edgeFaces (bdryArc (S.approxDom δ) c0 i2 im))
      (edgeFaces (bdryArc (S.approxDom δ) c0 0 i1)) true ⊆
      E_cross ∪ (A0 ∪ (A1 ∪ A2)) := by
    intro σ hσ
    obtain ⟨u, huC, v, hvA, w, hw⟩ := hσ
    obtain ⟨eu, heu, rfl⟩ := mem_edgeFaces.mp huC
    obtain ⟨ev, hev, rfl⟩ := mem_edgeFaces.mp hvA
    have heu_B : eu ∈ bdryEdges (S.approxDom δ) := by
      rw [mem_bdryArc_iff] at heu; obtain ⟨k, _, _, rfl⟩ := heu; exact bdryNext_iterate_mem he0 k
    have hev_B : ev ∈ bdryEdges (S.approxDom δ) := by
      rw [mem_bdryArc_iff] at hev; obtain ⟨k, _, _, rfl⟩ := hev; exact bdryNext_iterate_mem he0 k
    obtain ⟨_, ⟨wu, hwu, rfl⟩, hdu⟩ := hlocC h12 eu heu
    obtain ⟨_, ⟨wv, hwv, rfl⟩, hdv⟩ := hlocA h12 ev hev
    have hη_le_m : η ≤ η_m := min_le_left _ _
    have hη_le_r1 : η ≤ r1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_r2 : η ≤ r2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    -- Case split on whether `wv` is near `0` or `1`, or `wu` is near `τ`.
    have hwv_side := mem_sideA_iff.mp hwv
    have hwu_side := S.mem_sideC_upper_iff.mp hwu
    have hwu_re : wu.re * Real.sqrt 3 = wu.im := by
      have := congrArg (· * Real.sqrt 3) hwu_side.1
      simp only [sub_mul, div_mul_cancel₀ _ sqrt3_pos_sb.ne', zero_mul] at this
      linarith
    by_cases hv_low : wv.re ≤ 3 * S.ε
    · right; left
      refine ⟨hexLeft ev, hexLeft eu, ?_, ?_, w.reverse, fun p hp ↦ (hw p (by simpa using hp)).2⟩
      · have hwv_eq : wv = (wv.re : ℂ) := by apply Complex.ext <;> simp [hwv_side.1]
        rw [← dist_eq_norm]
        calc dist ((δ : ℂ) * triangularEmbed (hexLeft ev)) (S.φInv 0)
            ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft ev)) (S.φInv wv) +
              dist (S.φInv wv) (S.φInv 0) := dist_triangle _ _ _
          _ ≤ r_tip := by rw [hwv_eq] at hdv ⊢; linarith [hm0 wv.re ⟨hwv_side.2.1, hv_low⟩]
      · rw [← dist_eq_norm]
        have htri := dist_triangle (S.φInv wu) ((δ : ℂ) * triangularEmbed (hexLeft eu)) (S.φInv 0)
        rw [dist_comm (S.φInv wu) ((δ : ℂ) * triangularEmbed (hexLeft eu))] at htri
        linarith [hmf0 wu hwu]
    · by_cases hv_high : 1 - 3 * S.ε ≤ wv.re
      · right; right; left
        refine ⟨hexLeft ev, hexLeft eu, ?_, ?_, w.reverse, fun p hp ↦ (hw p (by simpa using hp)).2⟩
        · have hwv_eq : wv = (wv.re : ℂ) := by apply Complex.ext <;> simp [hwv_side.1]
          rw [← dist_eq_norm]
          calc dist ((δ : ℂ) * triangularEmbed (hexLeft ev)) (S.φInv 1)
              ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft ev)) (S.φInv wv) +
                dist (S.φInv wv) (S.φInv 1) := dist_triangle _ _ _
            _ ≤ r_tip := by rw [hwv_eq] at hdv ⊢; linarith [hm1 wv.re ⟨hv_high, hwv_side.2.2⟩]
        · rw [← dist_eq_norm]
          have htri := dist_triangle (S.φInv wu) ((δ : ℂ) * triangularEmbed (hexLeft eu)) (S.φInv 1)
          rw [dist_comm (S.φInv wu) ((δ : ℂ) * triangularEmbed (hexLeft eu))] at htri
          linarith [hmf1 wu hwu]
      · by_cases hu_high : (1 - 3 * S.ε) * (Real.sqrt 3 / 2) ≤ wu.im
        · right; right; right
          refine ⟨hexLeft eu, hexLeft ev, ?_, ?_, w, fun p hp ↦ (hw p hp).2⟩
          · set tu : ℝ := 2 * wu.im / Real.sqrt 3
            have htu_lo : 1 - 3 * S.ε ≤ tu := by
              rw [show tu = wu.im / (Real.sqrt 3 / 2) by
                simp only [tu]; field_simp [sqrt3_pos_sb.ne']]
              exact (le_div_iff₀ (by positivity)).mpr hu_high
            have htu_hi : tu ≤ 1 := (div_le_one sqrt3_pos_sb).mpr (by linarith [hwu_side.2.2])
            have hwu_eq : wu = (tu : ℂ) * equilateralTopVertex := by
              apply Complex.ext
              · simp only [mul_re, ofReal_re, ofReal_im, re_equilateralTopVertex,
                  im_equilateralTopVertex, zero_mul, sub_zero, tu]
                field_simp [sqrt3_pos_sb.ne']; linarith [hwu_re]
              · simp only [mul_im, ofReal_re, ofReal_im, re_equilateralTopVertex,
                  im_equilateralTopVertex, zero_mul, add_zero, tu]
                field_simp [sqrt3_pos_sb.ne']
            rw [← dist_eq_norm]
            calc dist ((δ : ℂ) * triangularEmbed (hexLeft eu)) (S.φInv equilateralTopVertex)
                ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft eu)) (S.φInv wu) +
                  dist (S.φInv wu) (S.φInv equilateralTopVertex) := dist_triangle _ _ _
              _ ≤ r_tip := by rw [hwu_eq] at hdu ⊢; linarith [hm2 tu ⟨htu_lo, htu_hi⟩]
          · rw [← dist_eq_norm]
            have htri := dist_triangle (S.φInv wv) ((δ : ℂ) * triangularEmbed (hexLeft ev))
              (S.φInv equilateralTopVertex)
            rw [dist_comm (S.φInv wv) ((δ : ℂ) * triangularEmbed (hexLeft ev))] at htri
            linarith [hmf2 wv hwv]
        · -- Main case: `wv ∈ shrunkBottomArc (3 * ε)` and `wu ∈ shrunkUpperLeftArc x (3 * ε)`!
          left
          push Not at hv_low hv_high hu_high
          have hwv_sh : wv ∈ shrunkBottomArc (3 * S.ε) := by
            rw [shrunkBottomArc_def]
            have hden : 0 < 1 - 6 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.2]
            set b : ℝ := (wv.re - 3 * S.ε) / (1 - 6 * S.ε)
            refine ⟨1 - b, b, ?_, div_nonneg (by linarith) hden.le, by ring, ?_⟩
            · have : b ≤ 1 := (div_le_one hden).mpr (by linarith); linarith
            · have hbm : b * (1 - 6 * S.ε) = wv.re - 3 * S.ε := div_mul_cancel₀ _ hden.ne'
              apply Complex.ext
              · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
                  zero_mul, sub_zero]
                linarith
              · simp [Complex.real_smul, hwv_side.1]
          have hwu_sh : wu ∈ shrunkUpperLeftArc S.x (3 * S.ε) := by
            rw [shrunkUpperLeftArc_def]
            set tu : ℝ := 2 * wu.im / Real.sqrt 3
            have htu_lo : 1 - S.x + 3 * S.ε ≤ tu := by
              rw [show tu = wu.im / (Real.sqrt 3 / 2) by
                simp only [tu]; field_simp [sqrt3_pos_sb.ne']]
              exact (le_div_iff₀ (by positivity)).mpr hwu_side.2.1
            have htu_hi : tu ≤ 1 - 3 * S.ε := by
              rw [show tu = wu.im / (Real.sqrt 3 / 2) by
                simp only [tu]; field_simp [sqrt3_pos_sb.ne']]
              exact (div_le_iff₀ (by positivity)).mpr hu_high.le
            have hden : 0 < S.x - 6 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.1]
            set b : ℝ := (tu - (1 - S.x + 3 * S.ε)) / (S.x - 6 * S.ε)
            refine ⟨1 - b, b, ?_, div_nonneg (by linarith) hden.le, by ring, ?_⟩
            · have : b ≤ 1 := (div_le_one hden).mpr (by linarith); linarith
            · have hbm : b * (S.x - 6 * S.ε) = tu - (1 - S.x + 3 * S.ε) :=
                div_mul_cancel₀ _ hden.ne'
              have hcomb : (1 - b) * (1 - S.x + 3 * S.ε) + b * (1 - 3 * S.ε) = tu := by linarith
              apply Complex.ext
              · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
                  re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
                have htu_re : tu / 2 = wu.re := by
                  simp only [tu]; field_simp [sqrt3_pos_sb.ne']; linarith [hwu_re]
                linarith
              · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
                  re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero]
                have htu_im : tu * (Real.sqrt 3 / 2) = wu.im := by
                  simp only [tu]; field_simp [sqrt3_pos_sb.ne']
                linear_combination hcomb * (Real.sqrt 3 / 2) + htu_im
          have hp1 : (δ : ℂ) * triangularEmbed (hexLeft ev) ∈ closure S.collar1 \ S.Ω := by
            rw [S.isClosed_collar1.closure_eq]
            exact hc1 ev hev_B ⟨wv, hwv_sh, lt_of_lt_of_le hdv (by linarith [hη_le_r1, hr1])⟩
          have hp2 : (δ : ℂ) * triangularEmbed (hexLeft eu) ∈ closure S.collar2 \ S.Ω := by
            rw [S.isClosed_collar2.closure_eq]
            exact hc2 eu heu_B ⟨wu, hwu_sh, lt_of_lt_of_le hdu (by linarith [hη_le_r2, hr2])⟩
          exact mem_triangularCrossingEvent_of_discrete_walk S.hΩ.isOpen
            (by rw [S.isClosed_collar1.closure_eq, S.isClosed_collar2.closure_eq]
                exact S.disjoint_collars)
            (by rw [S.isClosed_collar1.closure_eq]; exact S.collar1_inter_frontier_subset)
            (by rw [S.isClosed_collar2.closure_eq]; exact S.collar2_inter_frontier_subset)
            hδ w.reverse (fun q hq ↦ (hw q (by simpa using hq)).2)
            (fun q hq ↦ by
              rw [S.isClosed_collar1.closure_eq, S.isClosed_collar2.closure_eq]
              exact S.voronoi_subset_union_collars hδ hb.1 hb.2.1
                (hw q (by simpa using hq)).1)
            (by simp) hp1 (by simp) hp2
  have hbound : critProb (walkEvent (S.approxDom δ)
      (edgeFaces (bdryArc (S.approxDom δ) c0 i2 im))
      (edgeFaces (bdryArc (S.approxDom δ) c0 0 i1)) true) ≤
      critProb E_cross + (critProb A0 + (critProb A1 + critProb A2)) := by
    linarith [critProb_mono hsub, critProb_union_le E_cross (A0 ∪ (A1 ∪ A2)),
      critProb_union_le A0 (A1 ∪ A2), critProb_union_le A1 A2]
  have hA0 := critProb_euclideanArmEvent_le hδ (S.φInv 0) hr_tip.le hR_arc true
  have hA1 := critProb_euclideanArmEvent_le hδ (S.φInv 1) hr_tip.le hR_arc true
  have hA2 := critProb_euclideanArmEvent_le hδ (S.φInv equilateralTopVertex) hr_tip.le hR_arc true
  have hEq_prob : critProb E_cross = triangularCrossingProb S.Ω
      (closure S.Ω ∩ S.φ ⁻¹' shrunkBottomArc S.ε)
      (closure S.Ω ∩ S.φ ⁻¹' shrunkUpperLeftArc S.x S.ε) δ criticalTriangularSiteProb := rfl
  linarith

end CardyChart

end ProbabilityTheory

