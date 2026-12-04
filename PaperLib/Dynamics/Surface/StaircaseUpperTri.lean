module

public import PaperLib.Dynamics.Surface.AffineVeechSymmetry
public import PaperLib.Dynamics.Surface.StaircaseGeodesicSlope
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry

/-!
# Upper-Triangular Affine Maps on Hooper's `λ`-Staircase

This file establishes the geometric rigidity of upper-triangular orientation-preserving affine
homeomorphisms `f` on Hooper's `λ`-staircase `S_λ` (`λ ≥ 2`) with derivative
`B = [[a, b], [0, d]]` (`a, d > 0`):
1. `f` preserves the horizontal seam `staircaseHSeam` (`upperTri_preserves_hSeam`), because
   global horizontal geodesics avoid the removed vertices.
2. Each horizontal cylinder `staircaseHorizCyl n` is preconnected
   (`isPreconnected_staircaseHorizCyl`), so `f` maps `staircaseHorizCyl n` bijectively onto
   some `staircaseHorizCyl m` (`upperTri_maps_horizCyl`).
3. On `staircaseHorizCyl n`, `f` satisfies `d * H_n = H_m`, `a * W_n = W_m`, and the exact
   affine cylinder formula `f (cylPt n X Y) = cylPt m (c₀ + a * X + b * Y) (d * Y)`
   (`upperTri_cyl_formula`).

## Main Results

- `PaperLib.Dynamics.upperTri_preserves_hSeam`
- `PaperLib.Dynamics.isPreconnected_staircaseHorizCyl`
- `PaperLib.Dynamics.upperTri_maps_horizCyl`
- `PaperLib.Dynamics.upperTri_cyl_formula`

## References

- W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  Geom. Topol. **19** (2015), no. 4, 1895–2038. DOI: `10.2140/gt.2015.19.1895`.
- P. Hubert, W. P. Hooper, and B. Weiss, *Dynamics on the infinite staircase*,
  Discrete Contin. Dyn. Syst. **33** (2013), no. 9, 4341–4347.
  DOI: `10.3934/dcds.2013.33.4341`.
-/

public section

namespace PaperLib.Dynamics

open scoped MatrixGroups
open Filter Topology Complex _root_.Dynamics

/-! ### 1. Horizontal Seam Endpoint Obstruction and Seam Preservation -/

theorem horizL_re_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (m : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartHorizL lam hlam m).source) :
    (lambdaChartHorizL lam hlam m q).re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m)) ∧
      -lambdaStepHeight lam m < (lambdaChartHorizL lam hlam m q).im ∧
      (lambdaChartHorizL lam hlam m q).im < lambdaStepHeight lam (m + 1) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hL : 0 < lambdaStaircaseRoot lam ^ (2 * m) := zpow_pos hr _
  have hHm : 0 < lambdaStepHeight lam m := lambdaStepHeight_pos hlam m
  have hHm1 : 0 < lambdaStepHeight lam (m + 1) := lambdaStepHeight_pos hlam (m + 1)
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartHorizL_source_iff hlam m p).mp hq
  rw [lambdaChartHorizL_apply_mk hlam m hsrc]
  rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
  · simp only [h1, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
    exact ⟨⟨mul_pos hL hx.1, by nlinarith [hx.2]⟩, by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · simp only [show p.1.1 ≠ m by omega, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im,
      mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
    exact ⟨⟨mul_pos hL (by linarith [hx.1]), by nlinarith [hx.2]⟩,
      by nlinarith [hy.1], by nlinarith [hy.2]⟩

theorem horizR_re_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (m : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartHorizR lam hlam m).source) :
    (lambdaChartHorizR lam hlam m q).re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m - 2)) ∧
      -lambdaStepHeight lam m < (lambdaChartHorizR lam hlam m q).im ∧
      (lambdaChartHorizR lam hlam m q).im < lambdaStepHeight lam (m - 1) := by
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hR : 0 < lambdaStaircaseRoot lam ^ (2 * m - 2) := zpow_pos hr _
  have hHm : 0 < lambdaStepHeight lam m := lambdaStepHeight_pos hlam m
  have hHm1 : 0 < lambdaStepHeight lam (m - 1) := lambdaStepHeight_pos hlam (m - 1)
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartHorizR_source_iff hlam m p).mp hq
  rw [lambdaChartHorizR_apply_mk hlam m hsrc]
  rcases hsrc with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
  · simp only [h1, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
    exact ⟨⟨mul_pos hR (by linarith [hx.1]), by nlinarith [hx.2]⟩,
      by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · simp only [show p.1.1 ≠ m by omega, ↓reduceIte, add_re, add_im, ofReal_re, ofReal_im,
      mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
    exact ⟨⟨mul_pos hR hx.1, by nlinarith [hx.2]⟩, by nlinarith [hy.1], by nlinarith [hy.2]⟩

theorem chartInt_im_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (k : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartInt lam hlam k).source) :
    (lambdaChartInt lam hlam k q).im ∈ Set.Ioo 0 (lambdaStepHeight lam k) := by
  have hHk : 0 < lambdaStepHeight lam k := lambdaStepHeight_pos hlam k
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartInt_source_iff hlam k p).mp hq
  rw [lambdaChartInt_apply_mk hlam k hsrc.1 hsrc.2.1 hsrc.2.2]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add]
  exact ⟨mul_pos hHk hsrc.2.2.1, by nlinarith [hsrc.2.2.2]⟩

theorem chartVert_im_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (k : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ (lambdaChartVert lam hlam k).source) :
    (lambdaChartVert lam hlam k q).im ∈ Set.Ioo 0 (lambdaStepHeight lam k) := by
  have hHk : 0 < lambdaStepHeight lam k := lambdaStepHeight_pos hlam k
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  have hsrc := (mem_lambdaChartVert_source_iff hlam k p).mp hq
  rw [lambdaChartVert_apply_mk hlam k hsrc.1 hsrc.2.1 hsrc.2.2]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add]
  exact ⟨mul_pos hHk hsrc.2.2.1, by nlinarith [hsrc.2.2.2]⟩

private lemma not_continuousAt_horizL_right_end {lam : ℝ} (hlam : 2 ≤ lam) (m : ℤ)
    {u₀ a t₀ t₁ : ℝ} (ht : t₀ < t₁) {γ : ℝ → InfiniteStaircaseRegular}
    (hcont : ContinuousAt γ t₁)
    (hγ : ∀ t ∈ Set.Ioo t₀ t₁,
      γ t ∈ (lambdaChartHorizL lam hlam m).source ∧
      lambdaChartHorizL lam hlam m (γ t) = ((u₀ + a * (t - t₀) : ℝ) : ℂ))
    (hIn : ∀ t ∈ Set.Ioo t₀ t₁, u₀ + a * (t - t₀) ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m)))
    (hEnd : u₀ + a * (t₁ - t₀) = lambdaStaircaseRoot lam ^ (2 * m)) : False := by
  have hL : 0 < lambdaStaircaseRoot lam ^ (2 * m) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have hrep : ∀ t (ht' : t ∈ Set.Ioo t₀ t₁),
      ∃ p : StaircaseRegPt, γ t = staircaseRegMk p ∧ p.1.1 = m ∧
        p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 = 1 := fun t ht' ↦ by
    have hIoo := hIn t ht'
    let x : ℝ := (u₀ + a * (t - t₀)) / lambdaStaircaseRoot lam ^ (2 * m)
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hIoo.1 hL, (div_lt_one hL).mpr hIoo.2⟩
    let p : StaircaseRegPt :=
      ⟨(m, ⟨x, hx.1.le, hx.2.le.trans (by norm_num)⟩, ⟨1, by norm_num, le_rfl⟩),
        fun h ↦ by
          rcases h.1 with h0 | h1 | h2
          · exact hx.1.ne' h0
          · exact hx.2.ne h1
          · linarith [hx.2]⟩
    have hp_src : staircaseRegMk p ∈ (lambdaChartHorizL lam hlam m).source :=
      (mem_lambdaChartHorizL_source_iff hlam m p).mpr (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)
    have hp_val : lambdaChartHorizL lam hlam m (staircaseRegMk p) =
        ((u₀ + a * (t - t₀) : ℝ) : ℂ) := by
      rw [lambdaChartHorizL_apply_mk hlam m (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)]
      simp only [↓reduceIte, p, x, mul_div_cancel₀ _ hL.ne', sub_self, mul_zero, ofReal_zero,
        zero_mul, add_zero]
    exact ⟨p, (lambdaChartHorizL lam hlam m).injOn (hγ t ht').1 hp_src
      ((hγ t ht').2.trans hp_val.symm), rfl, hx, rfl⟩
  obtain ⟨⟨k, c⟩, hq_src⟩ := exists_lambdaChartIdx_mem_source lam hlam (γ t₁)
  have hev_src : ∀ᶠ t in 𝓝[<] t₁, γ t ∈ (lambdaChartIdx lam hlam (k, c)).source :=
    nhdsWithin_le_nhds (hcont.preimage_mem_nhds
      ((lambdaChartIdx lam hlam (k, c)).open_source.mem_nhds hq_src))
  have hev_Ioo : ∀ᶠ t in 𝓝[<] t₁, t ∈ Set.Ioo t₀ t₁ := Ioo_mem_nhdsLT ht
  fin_cases c
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, _, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hmem := (mem_lambdaChartInt_source_iff hlam k p).mp ht_src
    linarith [hmem.2.2.2]
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, _, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hmem := (mem_lambdaChartVert_source_iff hlam k p).mp ht_src
    linarith [hmem.2.2.2]
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, hm1, hx1, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hkm : k = m := by
      rcases (mem_lambdaChartHorizL_source_iff hlam k p).mp ht_src with ⟨h1, _, _⟩ | ⟨_, hx', _⟩
      · omega
      · linarith [hx1.2, hx'.1]
    subst hkm
    have hcont_re : ContinuousAt (fun t ↦ (lambdaChartHorizL lam hlam k (γ t)).re) t₁ :=
      Complex.continuous_re.continuousAt.comp
        (((lambdaChartHorizL lam hlam k).continuousOn.continuousAt
          ((lambdaChartHorizL lam hlam k).open_source.mem_nhds hq_src)).comp hcont)
    have ht1 : Tendsto (fun t ↦ (lambdaChartHorizL lam hlam k (γ t)).re)
        (𝓝[<] t₁) (𝓝 (lambdaChartHorizL lam hlam k (γ t₁)).re) :=
      hcont_re.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ u₀ + a * (t - t₀))
        (𝓝[<] t₁) (𝓝 (lambdaStaircaseRoot lam ^ (2 * k))) := by
      rw [← hEnd]
      exact (by fun_prop : Continuous fun t ↦ u₀ + a * (t - t₀)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev_re : (fun t ↦ (lambdaChartHorizL lam hlam k (γ t)).re) =ᶠ[𝓝[<] t₁]
        (fun t ↦ u₀ + a * (t - t₀)) := by
      filter_upwards [hev_Ioo] with t ht'
      rw [(hγ t ht').2, ofReal_re]
    have hEq := tendsto_nhds_unique ht1 (ht2.congr' hev_re.symm)
    exact (horizL_re_mem_Ioo hlam k hq_src).1.2.ne hEq
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, hx1, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    rcases (mem_lambdaChartHorizR_source_iff hlam k p).mp ht_src with ⟨_, hx', _⟩ | ⟨_, _, hy'⟩
    · linarith [hx1.2, hx'.1]
    · linarith [hy1, hy'.2]

private lemma not_continuousAt_horizR_right_end {lam : ℝ} (hlam : 2 ≤ lam) (m : ℤ)
    {u₀ a t₀ t₁ : ℝ} (ht : t₀ < t₁) {γ : ℝ → InfiniteStaircaseRegular}
    (hcont : ContinuousAt γ t₁)
    (hγ : ∀ t ∈ Set.Ioo t₀ t₁,
      γ t ∈ (lambdaChartHorizR lam hlam m).source ∧
      lambdaChartHorizR lam hlam m (γ t) = ((u₀ + a * (t - t₀) : ℝ) : ℂ))
    (hIn : ∀ t ∈ Set.Ioo t₀ t₁,
      u₀ + a * (t - t₀) ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m - 2)))
    (hEnd : u₀ + a * (t₁ - t₀) = lambdaStaircaseRoot lam ^ (2 * m - 2)) : False := by
  have hR : 0 < lambdaStaircaseRoot lam ^ (2 * m - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have hrep : ∀ t (ht' : t ∈ Set.Ioo t₀ t₁),
      ∃ p : StaircaseRegPt, γ t = staircaseRegMk p ∧ p.1.1 = m ∧
        p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 = 1 := fun t ht' ↦ by
    have hIoo := hIn t ht'
    let x : ℝ := 1 + (u₀ + a * (t - t₀)) / lambdaStaircaseRoot lam ^ (2 * m - 2)
    have hfrac : (u₀ + a * (t - t₀)) / lambdaStaircaseRoot lam ^ (2 * m - 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hIoo.1 hR, (div_lt_one hR).mpr hIoo.2⟩
    have hx : x ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith [hfrac.1], by linarith [hfrac.2]⟩
    let p : StaircaseRegPt :=
      ⟨(m, ⟨x, by linarith [hx.1], hx.2.le⟩, ⟨1, by norm_num, le_rfl⟩),
        fun h ↦ by
          rcases h.1 with h0 | h1 | h2
          · linarith [hx.1]
          · linarith [hx.1]
          · exact hx.2.ne h2⟩
    have hp_src : staircaseRegMk p ∈ (lambdaChartHorizR lam hlam m).source :=
      (mem_lambdaChartHorizR_source_iff hlam m p).mpr (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)
    have hp_val : lambdaChartHorizR lam hlam m (staircaseRegMk p) =
        ((u₀ + a * (t - t₀) : ℝ) : ℂ) := by
      rw [lambdaChartHorizR_apply_mk hlam m (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)]
      simp only [↓reduceIte, p, x, add_sub_cancel_left, mul_div_cancel₀ _ hR.ne', sub_self,
        mul_zero, ofReal_zero, zero_mul, add_zero]
    exact ⟨p, (lambdaChartHorizR lam hlam m).injOn (hγ t ht').1 hp_src
      ((hγ t ht').2.trans hp_val.symm), rfl, hx, rfl⟩
  obtain ⟨⟨k, c⟩, hq_src⟩ := exists_lambdaChartIdx_mem_source lam hlam (γ t₁)
  have hev_src : ∀ᶠ t in 𝓝[<] t₁, γ t ∈ (lambdaChartIdx lam hlam (k, c)).source :=
    nhdsWithin_le_nhds (hcont.preimage_mem_nhds
      ((lambdaChartIdx lam hlam (k, c)).open_source.mem_nhds hq_src))
  have hev_Ioo : ∀ᶠ t in 𝓝[<] t₁, t ∈ Set.Ioo t₀ t₁ := Ioo_mem_nhdsLT ht
  fin_cases c
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, _, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hmem := (mem_lambdaChartInt_source_iff hlam k p).mp ht_src
    linarith [hmem.2.2.2]
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, _, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hmem := (mem_lambdaChartVert_source_iff hlam k p).mp ht_src
    linarith [hmem.2.2.2]
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, _, hx1, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    rcases (mem_lambdaChartHorizL_source_iff hlam k p).mp ht_src with ⟨_, hx', _⟩ | ⟨_, _, hy'⟩
    · linarith [hx1.1, hx'.2]
    · linarith [hy1, hy'.2]
  · obtain ⟨t, ht_src, ht_Ioo⟩ := (hev_src.and hev_Ioo).exists
    obtain ⟨p, hp_eq, hm1, hx1, hy1⟩ := hrep t ht_Ioo
    rw [hp_eq] at ht_src
    have hkm : k = m := by
      rcases (mem_lambdaChartHorizR_source_iff hlam k p).mp ht_src with ⟨h1, _, _⟩ | ⟨_, hx', _⟩
      · omega
      · linarith [hx1.1, hx'.2]
    subst hkm
    have hcont_re : ContinuousAt (fun t ↦ (lambdaChartHorizR lam hlam k (γ t)).re) t₁ :=
      Complex.continuous_re.continuousAt.comp
        (((lambdaChartHorizR lam hlam k).continuousOn.continuousAt
          ((lambdaChartHorizR lam hlam k).open_source.mem_nhds hq_src)).comp hcont)
    have ht1 : Tendsto (fun t ↦ (lambdaChartHorizR lam hlam k (γ t)).re)
        (𝓝[<] t₁) (𝓝 (lambdaChartHorizR lam hlam k (γ t₁)).re) :=
      hcont_re.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ u₀ + a * (t - t₀))
        (𝓝[<] t₁) (𝓝 (lambdaStaircaseRoot lam ^ (2 * k - 2))) := by
      rw [← hEnd]
      exact (by fun_prop : Continuous fun t ↦ u₀ + a * (t - t₀)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev_re : (fun t ↦ (lambdaChartHorizR lam hlam k (γ t)).re) =ᶠ[𝓝[<] t₁]
        (fun t ↦ u₀ + a * (t - t₀)) := by
      filter_upwards [hev_Ioo] with t ht'
      rw [(hγ t ht').2, ofReal_re]
    have hEq := tendsto_nhds_unique ht1 (ht2.congr' hev_re.symm)
    exact (horizR_re_mem_Ioo hlam k hq_src).1.2.ne hEq

private lemma global_horiz_geodesic_avoids_hSeam {lam : ℝ} (hlam : 2 ≤ lam) {a : ℝ} (ha : 0 < a)
    {γ : ℝ → InfiniteStaircaseRegular} (hγ : IsFlatGeodesic hlam ![a, 0] γ) (t₀ : ℝ) :
    γ t₀ ∉ staircaseHSeam := by
  intro hmem
  have hr : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  obtain ⟨p, hp_eq, hy⟩ := hmem
  have hxne : p.1.2.1.1 ≠ 0 ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.1.1 ≠ 2 :=
    ⟨fun h ↦ p.2 ⟨Or.inl h, hy⟩, fun h ↦ p.2 ⟨Or.inr (Or.inl h), hy⟩,
      fun h ↦ p.2 ⟨Or.inr (Or.inr h), hy⟩⟩
  have hchart :
      (∃ m : ℤ, γ t₀ ∈ (lambdaChartHorizL lam hlam m).source ∧
        (lambdaChartHorizL lam hlam m (γ t₀)).im = 0 ∧
        (lambdaChartHorizL lam hlam m (γ t₀)).re ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m))) ∨
      (∃ m : ℤ, γ t₀ ∈ (lambdaChartHorizR lam hlam m).source ∧
        (lambdaChartHorizR lam hlam m (γ t₀)).im = 0 ∧
        (lambdaChartHorizR lam hlam m (γ t₀)).re ∈
          Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * m - 2))) := by
    rw [← hp_eq]
    rcases lt_or_gt_of_ne hxne.2.1 with hx1 | hx1
    · have hx01 : p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p.1.2.1.2.1 hxne.1.symm, hx1⟩
      rcases hy with hy0 | hy1
      · refine Or.inr ⟨p.1.1 + 1, ?_, ?_, ?_⟩
        · exact (mem_lambdaChartHorizR_source_iff hlam (p.1.1 + 1) p).mpr
            (Or.inr ⟨by omega, hx01, ⟨by linarith, by linarith⟩⟩)
        · rw [lambdaChartHorizR_apply_mk hlam (p.1.1 + 1)
            (Or.inr ⟨by omega, hx01, ⟨by linarith, by linarith⟩⟩)]
          simp [show p.1.1 ≠ p.1.1 + 1 by omega, hy0, -Complex.ofReal_zpow]
        · exact (horizR_re_mem_Ioo hlam (p.1.1 + 1)
            ((mem_lambdaChartHorizR_source_iff hlam (p.1.1 + 1) p).mpr
              (Or.inr ⟨by omega, hx01, ⟨by linarith, by linarith⟩⟩))).1
      · refine Or.inl ⟨p.1.1, ?_, ?_, ?_⟩
        · exact (mem_lambdaChartHorizL_source_iff hlam p.1.1 p).mpr
            (Or.inl ⟨rfl, hx01, ⟨by linarith, by linarith⟩⟩)
        · rw [lambdaChartHorizL_apply_mk hlam p.1.1
            (Or.inl ⟨rfl, hx01, ⟨by linarith, by linarith⟩⟩)]
          simp [hy1, -Complex.ofReal_zpow]
        · exact (horizL_re_mem_Ioo hlam p.1.1
            ((mem_lambdaChartHorizL_source_iff hlam p.1.1 p).mpr
              (Or.inl ⟨rfl, hx01, ⟨by linarith, by linarith⟩⟩))).1
    · have hx12 : p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 :=
        ⟨hx1, lt_of_le_of_ne p.1.2.1.2.2 hxne.2.2⟩
      rcases hy with hy0 | hy1
      · refine Or.inl ⟨p.1.1 - 1, ?_, ?_, ?_⟩
        · exact (mem_lambdaChartHorizL_source_iff hlam (p.1.1 - 1) p).mpr
            (Or.inr ⟨by omega, hx12, ⟨by linarith, by linarith⟩⟩)
        · rw [lambdaChartHorizL_apply_mk hlam (p.1.1 - 1)
            (Or.inr ⟨by omega, hx12, ⟨by linarith, by linarith⟩⟩)]
          simp [show p.1.1 ≠ p.1.1 - 1 by omega, hy0, -Complex.ofReal_zpow]
        · exact (horizL_re_mem_Ioo hlam (p.1.1 - 1)
            ((mem_lambdaChartHorizL_source_iff hlam (p.1.1 - 1) p).mpr
              (Or.inr ⟨by omega, hx12, ⟨by linarith, by linarith⟩⟩))).1
      · refine Or.inr ⟨p.1.1, ?_, ?_, ?_⟩
        · exact (mem_lambdaChartHorizR_source_iff hlam p.1.1 p).mpr
            (Or.inl ⟨rfl, hx12, ⟨by linarith, by linarith⟩⟩)
        · rw [lambdaChartHorizR_apply_mk hlam p.1.1
            (Or.inl ⟨rfl, hx12, ⟨by linarith, by linarith⟩⟩)]
          simp [hy1, -Complex.ofReal_zpow]
        · exact (horizR_re_mem_Ioo hlam p.1.1
            ((mem_lambdaChartHorizR_source_iff hlam p.1.1 p).mpr
              (Or.inl ⟨rfl, hx12, ⟨by linarith, by linarith⟩⟩))).1
  rcases hchart with ⟨m, hsrc, him0, hre0⟩ | ⟨m, hsrc, him0, hre0⟩
  · let L : ℝ := lambdaStaircaseRoot lam ^ (2 * m)
    have hL : 0 < L := zpow_pos hr _
    let u₀ : ℝ := (lambdaChartHorizL lam hlam m (γ t₀)).re
    let tL : ℝ := t₀ - u₀ / a
    let tR : ℝ := t₀ + (L - u₀) / a
    have ht0_mem : t₀ ∈ Set.Ioo tL tR :=
      ⟨by dsimp only [tL]; linarith [div_pos hre0.1 ha],
       by dsimp only [tR]; linarith [div_pos (sub_pos.mpr hre0.2) ha]⟩
    have hIn : ∀ t ∈ Set.Ioo tL tR, u₀ + a * (t - t₀) ∈ Set.Ioo 0 L := fun t ht ↦ by
      have h1 : -u₀ < a * (t - t₀) := by
        have := mul_lt_mul_of_pos_left
          (show -(u₀ / a) < t - t₀ by dsimp only [tL] at ht; linarith [ht.1]) ha
        rwa [mul_neg, mul_div_cancel₀ _ ha.ne'] at this
      have h2 : a * (t - t₀) < L - u₀ := by
        have := mul_lt_mul_of_pos_left
          (show t - t₀ < (L - u₀) / a by dsimp only [tR] at ht; linarith [ht.2]) ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      exact ⟨by linarith, by linarith⟩
    let mkL : ∀ t (ht : t ∈ Set.Ioo tL tR), StaircaseRegPt := fun t ht ↦
      let hIoo := hIn t ht
      let x : ℝ := (u₀ + a * (t - t₀)) / L
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hIoo.1 hL, (div_lt_one hL).mpr hIoo.2⟩
      ⟨(m, ⟨x, hx.1.le, hx.2.le.trans (by norm_num)⟩, ⟨1, by norm_num, le_rfl⟩),
        fun h ↦ by rcases h.1 with h0 | h1 | h2 <;> linarith [hx.1, hx.2]⟩
    let γc : ℝ → InfiniteStaircaseRegular := fun t ↦
      if h : t ∈ Set.Ioo tL tR then staircaseRegMk (mkL t h) else γ t₀
    have hγc_val : ∀ t (ht : t ∈ Set.Ioo tL tR),
        γc t ∈ (lambdaChartHorizL lam hlam m).source ∧
        lambdaChartHorizL lam hlam m (γc t) = ((u₀ + a * (t - t₀) : ℝ) : ℂ) := fun t ht ↦ by
      have hIoo := hIn t ht
      have hx : (u₀ + a * (t - t₀)) / L ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hIoo.1 hL, (div_lt_one hL).mpr hIoo.2⟩
      have heq : γc t = staircaseRegMk (mkL t ht) := by dsimp only [γc]; rw [dite_eq_left ht]
      rw [heq]
      refine ⟨(mem_lambdaChartHorizL_source_iff hlam m (mkL t ht)).mpr
        (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩), ?_⟩
      rw [lambdaChartHorizL_apply_mk hlam m (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)]
      dsimp only [mkL]
      apply Complex.ext
      · simp [-Complex.ofReal_zpow, L, mul_div_cancel₀ _ hL.ne']
      · simp [-Complex.ofReal_zpow]
    have hγc_cont : ContinuousOn γc (Set.Ioo tL tR) := by
      intro t ht
      have hnhds : Set.Ioo tL tR ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hloc : γc =ᶠ[𝓝 t] fun s ↦ (lambdaChartHorizL lam hlam m).symm
          ((u₀ + a * (s - t₀) : ℝ) : ℂ) := by
        filter_upwards [hnhds] with s hs
        rw [← (hγc_val s hs).2, (lambdaChartHorizL lam hlam m).left_inv (hγc_val s hs).1]
      have hcont_rhs : ContinuousAt
          (fun s : ℝ ↦ (lambdaChartHorizL lam hlam m).symm ((u₀ + a * (s - t₀) : ℝ) : ℂ)) t := by
        refine ((lambdaChartHorizL lam hlam m).continuousOn_invFun.continuousAt ?_).comp
          (by fun_prop : Continuous fun s : ℝ ↦ ((u₀ + a * (s - t₀) : ℝ) : ℂ)).continuousAt
        rw [← (hγc_val t ht).2]
        exact (lambdaChartHorizL lam hlam m).open_target.mem_nhds
          ((lambdaChartHorizL lam hlam m).map_source (hγc_val t ht).1)
      exact (hcont_rhs.congr hloc.symm).continuousWithinAt
    have hγc_geo : IsFlatGeodesicOn hlam ![a, 0] (Set.Ioo tL tR) γc := by
      refine isFlatGeodesicOn_of_exists_chart hlam isOpen_Ioo hγc_cont fun t ht ↦
        ⟨(m, 2), (hγc_val t ht).1, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change lambdaChartHorizL lam hlam m (γc s) =
        lambdaChartHorizL lam hlam m (γc t) + ((s - t : ℝ) : ℂ) * vecToComplex ![a, 0]
      rw [(hγc_val s hs).2, (hγc_val t ht).2]
      apply Complex.ext
      · simp [vecToComplex_apply]; ring
      · simp [vecToComplex_apply]
    have hEq0 : γ t₀ = γc t₀ := by
      refine (lambdaChartHorizL lam hlam m).injOn hsrc (hγc_val t₀ ht0_mem).1 ?_
      rw [(hγc_val t₀ ht0_mem).2]
      apply Complex.ext
      · simp [u₀]
      · simp [him0]
    have hEq := isFlatGeodesicOn_eq_of_eq hlam isOpen_Ioo isPreconnected_Ioo
      (isFlatGeodesicOn_mono hlam hγ (Set.subset_univ _)) hγc_geo ht0_mem hEq0
    exact not_continuousAt_horizL_right_end hlam m ht0_mem.2
      (continuousOn_univ.mp hγ.1).continuousAt
      (fun t ht ↦ by
        rw [hEq t ⟨ht0_mem.1.trans ht.1, ht.2⟩]
        exact hγc_val t ⟨ht0_mem.1.trans ht.1, ht.2⟩)
      (fun t ht ↦ hIn t ⟨ht0_mem.1.trans ht.1, ht.2⟩)
      (by dsimp only [tR]; rw [add_sub_cancel_left, mul_div_cancel₀ _ ha.ne']; ring)
  · let R : ℝ := lambdaStaircaseRoot lam ^ (2 * m - 2)
    have hR : 0 < R := zpow_pos hr _
    let u₀ : ℝ := (lambdaChartHorizR lam hlam m (γ t₀)).re
    let tL : ℝ := t₀ - u₀ / a
    let tR : ℝ := t₀ + (R - u₀) / a
    have ht0_mem : t₀ ∈ Set.Ioo tL tR :=
      ⟨by dsimp only [tL]; linarith [div_pos hre0.1 ha],
       by dsimp only [tR]; linarith [div_pos (sub_pos.mpr hre0.2) ha]⟩
    have hIn : ∀ t ∈ Set.Ioo tL tR, u₀ + a * (t - t₀) ∈ Set.Ioo 0 R := fun t ht ↦ by
      have h1 : -u₀ < a * (t - t₀) := by
        have := mul_lt_mul_of_pos_left
          (show -(u₀ / a) < t - t₀ by dsimp only [tL] at ht; linarith [ht.1]) ha
        rwa [mul_neg, mul_div_cancel₀ _ ha.ne'] at this
      have h2 : a * (t - t₀) < R - u₀ := by
        have := mul_lt_mul_of_pos_left
          (show t - t₀ < (R - u₀) / a by dsimp only [tR] at ht; linarith [ht.2]) ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      exact ⟨by linarith, by linarith⟩
    let mkR : ∀ t (ht : t ∈ Set.Ioo tL tR), StaircaseRegPt := fun t ht ↦
      let hIoo := hIn t ht
      let x : ℝ := 1 + (u₀ + a * (t - t₀)) / R
      have hfr : (u₀ + a * (t - t₀)) / R ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hIoo.1 hR, (div_lt_one hR).mpr hIoo.2⟩
      have hx : x ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith [hfr.1], by linarith [hfr.2]⟩
      ⟨(m, ⟨x, by linarith [hx.1], hx.2.le⟩, ⟨1, by norm_num, le_rfl⟩),
        fun h ↦ by rcases h.1 with h0 | h1 | h2 <;> linarith [hx.1, hx.2]⟩
    let γc : ℝ → InfiniteStaircaseRegular := fun t ↦
      if h : t ∈ Set.Ioo tL tR then staircaseRegMk (mkR t h) else γ t₀
    have hγc_val : ∀ t (ht : t ∈ Set.Ioo tL tR),
        γc t ∈ (lambdaChartHorizR lam hlam m).source ∧
        lambdaChartHorizR lam hlam m (γc t) = ((u₀ + a * (t - t₀) : ℝ) : ℂ) := fun t ht ↦ by
      have hIoo := hIn t ht
      have hfr : (u₀ + a * (t - t₀)) / R ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hIoo.1 hR, (div_lt_one hR).mpr hIoo.2⟩
      have hx : 1 + (u₀ + a * (t - t₀)) / R ∈ Set.Ioo (1 : ℝ) 2 :=
        ⟨by linarith [hfr.1], by linarith [hfr.2]⟩
      have heq : γc t = staircaseRegMk (mkR t ht) := by dsimp only [γc]; rw [dite_eq_left ht]
      rw [heq]
      refine ⟨(mem_lambdaChartHorizR_source_iff hlam m (mkR t ht)).mpr
        (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩), ?_⟩
      rw [lambdaChartHorizR_apply_mk hlam m (Or.inl ⟨rfl, hx, ⟨zero_lt_one, le_rfl⟩⟩)]
      dsimp only [mkR]
      apply Complex.ext
      · simp [-Complex.ofReal_zpow, R, mul_div_cancel₀ _ hR.ne']
      · simp [-Complex.ofReal_zpow]
    have hγc_cont : ContinuousOn γc (Set.Ioo tL tR) := by
      intro t ht
      have hnhds : Set.Ioo tL tR ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hloc : γc =ᶠ[𝓝 t] fun s ↦ (lambdaChartHorizR lam hlam m).symm
          ((u₀ + a * (s - t₀) : ℝ) : ℂ) := by
        filter_upwards [hnhds] with s hs
        rw [← (hγc_val s hs).2, (lambdaChartHorizR lam hlam m).left_inv (hγc_val s hs).1]
      have hcont_rhs : ContinuousAt
          (fun s : ℝ ↦ (lambdaChartHorizR lam hlam m).symm ((u₀ + a * (s - t₀) : ℝ) : ℂ)) t := by
        refine ((lambdaChartHorizR lam hlam m).continuousOn_invFun.continuousAt ?_).comp
          (by fun_prop : Continuous fun s : ℝ ↦ ((u₀ + a * (s - t₀) : ℝ) : ℂ)).continuousAt
        rw [← (hγc_val t ht).2]
        exact (lambdaChartHorizR lam hlam m).open_target.mem_nhds
          ((lambdaChartHorizR lam hlam m).map_source (hγc_val t ht).1)
      exact (hcont_rhs.congr hloc.symm).continuousWithinAt
    have hγc_geo : IsFlatGeodesicOn hlam ![a, 0] (Set.Ioo tL tR) γc := by
      refine isFlatGeodesicOn_of_exists_chart hlam isOpen_Ioo hγc_cont fun t ht ↦
        ⟨(m, 3), (hγc_val t ht).1, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change lambdaChartHorizR lam hlam m (γc s) =
        lambdaChartHorizR lam hlam m (γc t) + ((s - t : ℝ) : ℂ) * vecToComplex ![a, 0]
      rw [(hγc_val s hs).2, (hγc_val t ht).2]
      apply Complex.ext
      · simp [vecToComplex_apply]; ring
      · simp [vecToComplex_apply]
    have hEq0 : γ t₀ = γc t₀ := by
      refine (lambdaChartHorizR lam hlam m).injOn hsrc (hγc_val t₀ ht0_mem).1 ?_
      rw [(hγc_val t₀ ht0_mem).2]
      apply Complex.ext
      · simp [u₀]
      · simp [him0]
    have hEq := isFlatGeodesicOn_eq_of_eq hlam isOpen_Ioo isPreconnected_Ioo
      (isFlatGeodesicOn_mono hlam hγ (Set.subset_univ _)) hγc_geo ht0_mem hEq0
    exact not_continuousAt_horizR_right_end hlam m ht0_mem.2
      (continuousOn_univ.mp hγ.1).continuousAt
      (fun t ht ↦ by
        rw [hEq t ⟨ht0_mem.1.trans ht.1, ht.2⟩]
        exact hγc_val t ⟨ht0_mem.1.trans ht.1, ht.2⟩)
      (fun t ht ↦ hIn t ⟨ht0_mem.1.trans ht.1, ht.2⟩)
      (by dsimp only [tR]; rw [add_sub_cancel_left, mul_div_cancel₀ _ ha.ne']; ring)

theorem upperTri_preserves_hSeam {lam : ℝ} (hlam : 2 ≤ lam) {B : GL (Fin 2) ℝ}
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular}
    (hf : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) B)
    (h10 : B.val 1 0 = 0) (ha : 0 < B.val 0 0) (hd : 0 < B.val 1 1) :
    ∀ q : InfiniteStaircaseRegular, f q ∈ staircaseHSeam ↔ q ∈ staircaseHSeam := by
  have hnot : ∀ {B' : GL (Fin 2) ℝ} {g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular},
      IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam g) B' →
      B'.val 1 0 = 0 → 0 < B'.val 0 0 →
      ∀ q : InfiniteStaircaseRegular, q ∉ staircaseHSeam → g q ∉ staircaseHSeam := by
    intro B' g hg h10' ha' q hq
    have hq_cyl : q ∈ ⋃ n : ℤ, staircaseHorizCyl n := by
      rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hq
    obtain ⟨n, hqn⟩ := Set.mem_iUnion.mp hq_cyl
    obtain ⟨X, Y, hY, _, hq_eq⟩ := exists_cylPt_of_mem_horizCyl hlam hqn
    let γ : ℝ → InfiniteStaircaseRegular := fun t ↦ horizCoreGeodesic hlam n hY (t + X)
    have hγ : IsFlatGeodesic hlam ![1, 0] γ :=
      isFlatGeodesic_shift hlam (horizCoreGeodesic_isFlatGeodesic hlam n hY) X
    have hfg : IsFlatGeodesic hlam ![B'.val 0 0, 0] (g ∘ γ) := by
      have h := isFlatGeodesic_comp_affine hlam hg hγ
      have hvec : B'.val.mulVec ![1, 0] = ![B'.val 0 0, 0] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10']
      rwa [hvec] at h
    have h0 := global_horiz_geodesic_avoids_hSeam hlam ha' hfg 0
    simpa [γ, horizCoreGeodesic_apply, hq_eq] using h0
  have hsymm_tr : transportRegularHomeo lam hlam f.symm =
      (transportRegularHomeo lam hlam f).symm := by ext x; rfl
  have hf_inv : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f.symm) B⁻¹ := by
    rw [hsymm_tr]; exact isAffineOneFormHomeomorph_symm hf
  have hBinv : B⁻¹.val 1 0 = 0 ∧ 0 < B⁻¹.val 0 0 ∧ 0 < B⁻¹.val 1 1 := by
    have hmul : B⁻¹.val * B.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h10_eq : B⁻¹.val 1 0 * B.val 0 0 + B⁻¹.val 1 1 * B.val 1 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h00_eq : B⁻¹.val 0 0 * B.val 0 0 + B⁻¹.val 0 1 * B.val 1 0 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11_eq : B⁻¹.val 1 0 * B.val 0 1 + B⁻¹.val 1 1 * B.val 1 1 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [h10, mul_zero, add_zero] at h10_eq h00_eq
    have hi10 : B⁻¹.val 1 0 = 0 := (mul_eq_zero.mp h10_eq).resolve_right ha.ne'
    rw [hi10, zero_mul, zero_add] at h11_eq
    exact ⟨hi10, by nlinarith, by nlinarith⟩
  intro q
  constructor
  · intro hfq
    by_contra hq
    exact hnot hf h10 ha q hq hfq
  · intro hq
    by_contra hfq
    have h1 := hnot hf_inv hBinv.1 hBinv.2.1 (f q) hfq
    rw [f.symm_apply_apply] at h1
    exact h1 hq

/-! ### 2. Connectedness of Cylinders and Exact Affine Cylinder Formula -/

theorem isPreconnected_staircaseHorizCyl {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) :
    IsPreconnected (staircaseHorizCyl n) := by
  intro U V hU hV hcov ⟨p₁, hp₁C, hp₁U⟩ ⟨p₂, hp₂C, hp₂V⟩
  obtain ⟨X₁, Y₁, hY₁, _, rfl⟩ := exists_cylPt_of_mem_horizCyl hlam hp₁C
  obtain ⟨X₂, Y₂, hY₂, _, rfl⟩ := exists_cylPt_of_mem_horizCyl hlam hp₂C
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  let a : ℝ := X₂ - X₁
  let c : ℝ := Y₂ - Y₁
  have hY_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Y₁ + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n) := fun t ht ↦ by
    have hrew : Y₁ + c * t = (1 - t) * Y₁ + t * Y₂ := by dsimp only [c]; ring
    rw [hrew]
    exact ⟨lt_of_lt_of_le (lt_min hY₁.1 hY₂.1)
      (by nlinarith [min_le_left Y₁ Y₂, min_le_right Y₁ Y₂, ht.1, ht.2]),
      lt_of_le_of_lt (by nlinarith [le_max_left Y₁ Y₂, le_max_right Y₁ Y₂, ht.1, ht.2])
      (max_lt hY₁.2 hY₂.2)⟩
  let δ : ℝ := min (min Y₁ (lambdaStepHeight lam n - Y₁))
      (min Y₂ (lambdaStepHeight lam n - Y₂))
  have hδ : 0 < δ := lt_min (lt_min hY₁.1 (sub_pos.mpr hY₁.2))
    (lt_min hY₂.1 (sub_pos.mpr hY₂.2))
  let ε : ℝ := δ / (|c| + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hY_Ioo : ∀ t ∈ Set.Ioo (-ε) (1 + ε),
      Y₁ + c * t ∈ Set.Ioo 0 (lambdaStepHeight lam n) := fun t ht ↦ by
    have hmul : |c| * ε < δ := by
      dsimp only [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
    by_cases ht0 : t < 0
    · have habs : |c * t| < δ := by
        rw [abs_mul, abs_of_neg ht0]
        have : -t < ε := by linarith [ht.1]
        nlinarith [abs_nonneg c]
      have hle : δ ≤ Y₁ ∧ δ ≤ lambdaStepHeight lam n - Y₁ :=
        ⟨(min_le_left _ _).trans (min_le_left _ _),
         (min_le_left _ _).trans (min_le_right _ _)⟩
      have := abs_lt.mp habs
      exact ⟨by linarith, by linarith⟩
    · by_cases ht1 : 1 < t
      · have hrew : Y₁ + c * t = Y₂ + c * (t - 1) := by dsimp only [c]; ring
        rw [hrew]
        have habs : |c * (t - 1)| < δ := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr ht1)]
          have : t - 1 < ε := by linarith [ht.2]
          nlinarith [abs_nonneg c]
        have hle : δ ≤ Y₂ ∧ δ ≤ lambdaStepHeight lam n - Y₂ :=
          ⟨(min_le_right _ _).trans (min_le_left _ _),
           (min_le_right _ _).trans (min_le_right _ _)⟩
        have := abs_lt.mp habs
        exact ⟨by linarith, by linarith⟩
      · exact hY_Icc t ⟨not_lt.mp ht0, not_lt.mp ht1⟩
  let γ : ℝ → InfiniteStaircaseRegular := fun t ↦
    if h : t ∈ Set.Ioo (-ε) (1 + ε) then cylPt hlam n (X₁ + a * t) (hY_Ioo t h)
    else cylPt hlam n X₁ hY₁
  have hγ_eq : ∀ t (ht : t ∈ Set.Ioo (-ε) (1 + ε)),
      γ t = cylPt hlam n (X₁ + a * t) (hY_Ioo t ht) := fun t ht ↦ by
    dsimp only [γ]; rw [dite_eq_left ht]
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    (isFlatGeodesicOn_cylCurve hlam n X₁ Y₁ a c isOpen_Ioo hY_Ioo hγ_eq).1.mono
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hconn : IsPreconnected (γ '' Set.Icc 0 1) := isPreconnected_Icc.image γ hγ_cont
  have hsub : γ '' Set.Icc 0 1 ⊆ staircaseHorizCyl n := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hγ_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact cylPt_mem_horizCyl hlam n _ _
  have hγ0 : γ 0 = cylPt hlam n X₁ hY₁ := by
    rw [hγ_eq 0 ⟨by linarith, by linarith⟩, cylPt_eq_iff]
    exact ⟨⟨0, by simp⟩, by simp⟩
  have hγ1 : γ 1 = cylPt hlam n X₂ hY₂ := by
    rw [hγ_eq 1 ⟨by linarith, by linarith⟩, cylPt_eq_iff]
    exact ⟨⟨0, by dsimp only [a]; ring⟩, by dsimp only [c]; ring⟩
  obtain ⟨q, hq_im, hqU, hqV⟩ := hconn U V hU hV (hsub.trans hcov)
    ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hγ0.symm ▸ hp₁U⟩
    ⟨γ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hγ1.symm ▸ hp₂V⟩
  exact ⟨q, hsub hq_im, hqU, hqV⟩

theorem upperTri_maps_horizCyl {lam : ℝ} (hlam : 2 ≤ lam) {B : GL (Fin 2) ℝ}
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular}
    (hf : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) B)
    (h10 : B.val 1 0 = 0) (ha : 0 < B.val 0 0) (hd : 0 < B.val 1 1) (n : ℤ) :
    ∃ m : ℤ, f '' staircaseHorizCyl n = staircaseHorizCyl m := by
  have hH : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hpres := upperTri_preserves_hSeam hlam hf h10 ha hd
  let q₀ : InfiniteStaircaseRegular :=
    cylPt hlam n 0 (show lambdaStepHeight lam n / 2 ∈ Set.Ioo 0 (lambdaStepHeight lam n) from
      ⟨half_pos hH, half_lt_self hH⟩)
  have hq₀C : q₀ ∈ staircaseHorizCyl n := cylPt_mem_horizCyl hlam n 0 _
  have hfq₀_not : f q₀ ∉ staircaseHSeam := by
    rw [hpres]
    have : q₀ ∈ staircaseHSeamᶜ := by
      rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n, hq₀C⟩
    exact this
  have hfq₀_u : f q₀ ∈ ⋃ m : ℤ, staircaseHorizCyl m := by
    rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hfq₀_not
  obtain ⟨m, hfq₀_m⟩ := Set.mem_iUnion.mp hfq₀_u
  have hsub_fwd : ∀ {g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular},
      (∀ q, g q ∈ staircaseHSeam ↔ q ∈ staircaseHSeam) →
      ∀ (n₁ m₁ : ℤ), (∃ r ∈ staircaseHorizCyl n₁, g r ∈ staircaseHorizCyl m₁) →
      g '' staircaseHorizCyl n₁ ⊆ staircaseHorizCyl m₁ := by
    intro g hg_pres n₁ m₁ ⟨r, hrn₁, hgm₁⟩
    rintro _ ⟨q, hqn₁, rfl⟩
    have hconn : IsPreconnected (g '' staircaseHorizCyl n₁) :=
      (isPreconnected_staircaseHorizCyl hlam n₁).image g g.continuous.continuousOn
    let U : Set InfiniteStaircaseRegular := staircaseHorizCyl m₁
    let V : Set InfiniteStaircaseRegular := ⋃ k ≠ m₁, staircaseHorizCyl k
    have hU : IsOpen U := isOpen_staircaseHorizCyl m₁
    have hV : IsOpen V := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_staircaseHorizCyl k
    have hcov : g '' staircaseHorizCyl n₁ ⊆ U ∪ V := by
      rintro _ ⟨x, hxn₁, rfl⟩
      have hxnot : g x ∉ staircaseHSeam := by
        rw [hg_pres]
        have : x ∈ staircaseHSeamᶜ := by
          rw [staircaseHSeam_compl_eq_iUnion_horizCyl]; exact Set.mem_iUnion.mpr ⟨n₁, hxn₁⟩
        exact this
      have hxu : g x ∈ ⋃ k : ℤ, staircaseHorizCyl k := by
        rw [← staircaseHSeam_compl_eq_iUnion_horizCyl]; exact hxnot
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxu
      by_cases hkm : k = m₁
      · exact Or.inl (by dsimp only [U]; rwa [← hkm])
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkm, hxk⟩)
    by_contra hnotm
    have hqV : g q ∈ V := (hcov ⟨q, hqn₁, rfl⟩).resolve_left hnotm
    obtain ⟨y, _, hyU, hyV⟩ := hconn U V hU hV hcov
      ⟨g r, ⟨r, hrn₁, rfl⟩, hgm₁⟩ ⟨g q, ⟨q, hqn₁, rfl⟩, hqV⟩
    obtain ⟨k, hkm, hyk⟩ := Set.mem_iUnion₂.mp hyV
    exact Set.disjoint_left.mp (staircaseHorizCyl_disjoint hkm) hyk hyU
  have h1 : f '' staircaseHorizCyl n ⊆ staircaseHorizCyl m :=
    hsub_fwd hpres n m ⟨q₀, hq₀C, hfq₀_m⟩
  have hsymm_pres : ∀ q, f.symm q ∈ staircaseHSeam ↔ q ∈ staircaseHSeam := fun q ↦ by
    have := hpres (f.symm q); rw [f.apply_symm_apply] at this; exact this.symm
  have h2 : f.symm '' staircaseHorizCyl m ⊆ staircaseHorizCyl n :=
    hsub_fwd hsymm_pres m n ⟨f q₀, hfq₀_m, by rwa [f.symm_apply_apply]⟩
  refine ⟨m, Set.Subset.antisymm h1 ?_⟩
  intro y hym
  exact ⟨f.symm y, h2 ⟨y, hym, rfl⟩, f.apply_symm_apply y⟩

private lemma not_mem_horizCyl_of_tendsto_top' {lam : ℝ} (hlam : 2 ≤ lam) {n : ℤ}
    {X₀ Y₀ b d t₀ tMax : ℝ} (ht₀ : t₀ < tMax)
    {γ : ℝ → InfiniteStaircaseRegular} (hcont : ContinuousAt γ tMax)
    (hγ_eq : ∀ t ∈ Set.Ioo t₀ tMax,
      ∃ hY : Y₀ + d * t ∈ Set.Ioo 0 (lambdaStepHeight lam n),
        γ t = cylPt hlam n (X₀ + b * t) hY)
    (htop : Y₀ + d * tMax = lambdaStepHeight lam n) :
    γ tMax ∉ staircaseHorizCyl n := by
  intro hmem
  obtain ⟨e, Ys, hYs, hsrc, him_eq, hchart_im⟩ := cylPt_chart_im hlam hmem
  have he_cont : ContinuousAt (fun t ↦ (e (γ t)).im) tMax :=
    Complex.continuous_im.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp hcont)
  have ht1 : Tendsto (fun t ↦ (e (γ t)).im) (𝓝[<] tMax) (𝓝 Ys) := by
    rw [← him_eq]; exact he_cont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t ↦ Y₀ + d * t) (𝓝[<] tMax) (𝓝 (lambdaStepHeight lam n)) := by
    rw [← htop]
    exact (by fun_prop : Continuous fun t ↦ Y₀ + d * t).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun t ↦ (e (γ t)).im) =ᶠ[𝓝[<] tMax] (fun t ↦ Y₀ + d * t) := by
    have hmem_src : ∀ᶠ t in 𝓝[<] tMax, γ t ∈ e.source :=
      nhdsWithin_le_nhds (hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
    filter_upwards [hmem_src, Ioo_mem_nhdsLT ht₀] with t ht_src ht_Ioo
    obtain ⟨hY, hγt⟩ := hγ_eq t ht_Ioo
    rw [hγt] at ht_src ⊢
    exact hchart_im _ _ hY ht_src
  exact hYs.2.ne (tendsto_nhds_unique ht1 (ht2.congr' hev.symm))

private lemma not_mem_horizCyl_of_tendsto_bot' {lam : ℝ} (hlam : 2 ≤ lam) {n : ℤ}
    {X₀ Y₀ b d tMin t₁ : ℝ} (ht₁ : tMin < t₁)
    {γ : ℝ → InfiniteStaircaseRegular} (hcont : ContinuousAt γ tMin)
    (hγ_eq : ∀ t ∈ Set.Ioo tMin t₁,
      ∃ hY : Y₀ + d * t ∈ Set.Ioo 0 (lambdaStepHeight lam n),
        γ t = cylPt hlam n (X₀ + b * t) hY)
    (hbot : Y₀ + d * tMin = 0) :
    γ tMin ∉ staircaseHorizCyl n := by
  intro hmem
  obtain ⟨e, Ys, hYs, hsrc, him_eq, hchart_im⟩ := cylPt_chart_im hlam hmem
  have he_cont : ContinuousAt (fun t ↦ (e (γ t)).im) tMin :=
    Complex.continuous_im.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp hcont)
  have ht1 : Tendsto (fun t ↦ (e (γ t)).im) (𝓝[>] tMin) (𝓝 Ys) := by
    rw [← him_eq]; exact he_cont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t ↦ Y₀ + d * t) (𝓝[>] tMin) (𝓝 0) := by
    rw [← hbot]
    exact (by fun_prop : Continuous fun t ↦ Y₀ + d * t).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun t ↦ (e (γ t)).im) =ᶠ[𝓝[>] tMin] (fun t ↦ Y₀ + d * t) := by
    have hmem_src : ∀ᶠ t in 𝓝[>] tMin, γ t ∈ e.source :=
      nhdsWithin_le_nhds (hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
    filter_upwards [hmem_src, Ioo_mem_nhdsGT ht₁] with t ht_src ht_Ioo
    obtain ⟨hY, hγt⟩ := hγ_eq t ht_Ioo
    rw [hγt] at ht_src ⊢
    exact hchart_im _ _ hY ht_src
  exact hYs.1.ne' (tendsto_nhds_unique ht1 (ht2.congr' hev.symm))

private lemma isFlatGeodesicOn_comp_affine {lam : ℝ} (hlam : 2 ≤ lam)
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular} {A : GL (Fin 2) ℝ}
    (hf : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) A)
    {v : Fin 2 → ℝ} {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → InfiniteStaircaseRegular}
    (hγ : IsFlatGeodesicOn hlam v s γ) :
    IsFlatGeodesicOn hlam (A.val.mulVec v) s (f ∘ γ) := by
  refine isFlatGeodesicOn_of_exists_chart hlam hs (f.continuous.comp_continuousOn hγ.1)
    fun t₀ ht₀ ↦ ?_
  obtain ⟨i₁, hi₁⟩ := exists_lambdaChartIdx_mem_source lam hlam (γ t₀)
  obtain ⟨i₂, hi₂⟩ := exists_lambdaChartIdx_mem_source lam hlam (f (γ t₀))
  refine ⟨i₂, hi₂, ?_⟩
  have hnot0 : (⟨γ t₀⟩ : LambdaStaircaseCarrier lam hlam) ∉
      oneFormZeroSet (lambdaStaircaseSurface lam hlam).form := by
    rw [oneFormZeroSet_lambdaStaircaseSurface]; exact Set.notMem_empty _
  obtain ⟨u, hu⟩ := hf.2 hnot0
    (lambdaCarrierChart lam hlam i₁) (lambdaCarrierChart lam hlam i₂)
    (isFlatChart_lambdaCarrierChart hlam i₁)
    (isFlatChart_lambdaCarrierChart hlam i₂) hi₁ hi₂
  have hγ_loc := hγ.2 t₀ ht₀ i₁ hi₁
  have hcont_t₀ : ContinuousAt γ t₀ := hγ.1.continuousAt (hs.mem_nhds ht₀)
  have htend : Tendsto (fun t ↦ lambdaChartIdx lam hlam i₁ (γ t))
      (𝓝 t₀) (𝓝 (lambdaChartIdx lam hlam i₁ (γ t₀))) :=
    ((lambdaChartIdx lam hlam i₁).continuousOn.continuousAt
      ((lambdaChartIdx lam hlam i₁).open_source.mem_nhds hi₁)).comp hcont_t₀
  have hu_t : ∀ᶠ t in 𝓝 t₀,
      lambdaChartIdx lam hlam i₂ (f ((lambdaChartIdx lam hlam i₁).symm
        (lambdaChartIdx lam hlam i₁ (γ t)))) =
        vecToComplex (A.val.mulVec (complexToVec (lambdaChartIdx lam hlam i₁ (γ t))) + u) :=
    htend.eventually hu
  have hu₀ : lambdaChartIdx lam hlam i₂ (f (γ t₀)) =
      vecToComplex (A.val.mulVec (complexToVec (lambdaChartIdx lam hlam i₁ (γ t₀))) + u) := by
    have h0 := hu.self_of_nhds
    change lambdaChartIdx lam hlam i₂ (f ((lambdaChartIdx lam hlam i₁).symm
      (lambdaChartIdx lam hlam i₁ (γ t₀)))) = _ at h0
    rwa [(lambdaChartIdx lam hlam i₁).left_inv hi₁] at h0
  filter_upwards [hγ_loc, hu_t] with t ⟨htsrc, hteq⟩ hut
  rw [(lambdaChartIdx lam hlam i₁).left_inv htsrc] at hut
  change lambdaChartIdx lam hlam i₂ (f (γ t)) =
    lambdaChartIdx lam hlam i₂ (f (γ t₀)) +
      ((t - t₀ : ℝ) : ℂ) * vecToComplex (A.val.mulVec v)
  rw [hut, hteq, hu₀]
  apply Complex.ext <;>
    simp only [vecToComplex_apply, complexToVec_apply, Pi.add_apply, add_re, add_im, ofReal_re,
      ofReal_im, mul_re, mul_im, zero_mul, sub_zero, add_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

theorem upperTri_cyl_formula {lam : ℝ} (hlam : 2 ≤ lam) {B : GL (Fin 2) ℝ}
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular}
    (hf : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f) B)
    (h10 : B.val 1 0 = 0) (ha : 0 < B.val 0 0) (hd : 0 < B.val 1 1)
    {n m : ℤ} (himg : f '' staircaseHorizCyl n = staircaseHorizCyl m) :
    B.val 1 1 * lambdaStepHeight lam n = lambdaStepHeight lam m ∧
    B.val 0 0 * lambdaStepWidth lam n = lambdaStepWidth lam m ∧
    ∃ c₀ : ℝ, ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)),
      ∃ hY' : B.val 1 1 * Y ∈ Set.Ioo 0 (lambdaStepHeight lam m),
        f (cylPt hlam n X hY) =
          cylPt hlam m (c₀ + B.val 0 0 * X + B.val 0 1 * Y) hY' := by
  have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hHm : 0 < lambdaStepHeight lam m := lambdaStepHeight_pos hlam m
  have hWn : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hWm : 0 < lambdaStepWidth lam m := lambdaStepWidth_pos hlam m
  -- One-sided height and width inequalities for any upper-triangular `g` mapping `C_{n₁} → C_{m₁}`.
  have hbounds : ∀ {B' : GL (Fin 2) ℝ} {g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular},
      IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam g) B' →
      B'.val 1 0 = 0 → 0 < B'.val 0 0 → 0 < B'.val 1 1 →
      ∀ {n₁ m₁ : ℤ}, g '' staircaseHorizCyl n₁ = staircaseHorizCyl m₁ →
      B'.val 1 1 * lambdaStepHeight lam n₁ ≤ lambdaStepHeight lam m₁ ∧
      (B'.val 1 1 * lambdaStepHeight lam n₁ = lambdaStepHeight lam m₁ →
        ∃ c₀ : ℝ, (∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n₁)),
          ∃ hY' : B'.val 1 1 * Y ∈ Set.Ioo 0 (lambdaStepHeight lam m₁),
            g (cylPt hlam n₁ X hY) =
              cylPt hlam m₁ (c₀ + B'.val 0 0 * X + B'.val 0 1 * Y) hY') ∧
        lambdaStepWidth lam m₁ ≤ B'.val 0 0 * lambdaStepWidth lam n₁) := by
    intro B' g hg h10' ha' hd' n₁ m₁ himg'
    have hHn₁ : 0 < lambdaStepHeight lam n₁ := lambdaStepHeight_pos hlam n₁
    have hHm₁ : 0 < lambdaStepHeight lam m₁ := lambdaStepHeight_pos hlam m₁
    have hWn₁ : 0 < lambdaStepWidth lam n₁ := lambdaStepWidth_pos hlam n₁
    have hWm₁ : 0 < lambdaStepWidth lam m₁ := lambdaStepWidth_pos hlam m₁
    have hmid : lambdaStepHeight lam n₁ / 2 ∈ Set.Ioo 0 (lambdaStepHeight lam n₁) :=
      ⟨half_pos hHn₁, half_lt_self hHn₁⟩
    have hfq0_m : g (cylPt hlam n₁ 0 hmid) ∈ staircaseHorizCyl m₁ := by
      rw [← himg']; exact ⟨cylPt hlam n₁ 0 hmid, cylPt_mem_horizCyl hlam n₁ 0 hmid, rfl⟩
    obtain ⟨X₀, Y₀, hY₀, _, hfq0_eq⟩ := exists_cylPt_of_mem_horizCyl hlam hfq0_m
    -- Vertical geodesic `t ↦ cylPt n₁ 0 (H/2 + t)` on `Ioo (-H/2) (H/2)`.
    let I0 : Set ℝ := Set.Ioo (-(lambdaStepHeight lam n₁ / 2)) (lambdaStepHeight lam n₁ / 2)
    have hY_v : ∀ t ∈ I0, lambdaStepHeight lam n₁ / 2 + 1 * t ∈
        Set.Ioo 0 (lambdaStepHeight lam n₁) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let γv : ℝ → InfiniteStaircaseRegular := fun t ↦
      if h : t ∈ I0 then cylPt hlam n₁ (0 + 0 * t) (hY_v t h) else cylPt hlam n₁ 0 hmid
    have hγv_eq : ∀ t (ht : t ∈ I0), γv t = cylPt hlam n₁ (0 + 0 * t) (hY_v t ht) := fun t ht ↦ by
      dsimp only [γv]; rw [dite_eq_left ht]
    have hγv_geo : IsFlatGeodesicOn hlam ![0, 1] I0 γv :=
      isFlatGeodesicOn_cylCurve hlam n₁ 0 (lambdaStepHeight lam n₁ / 2) 0 1 isOpen_Ioo hY_v hγv_eq
    have hfgv_geo : IsFlatGeodesicOn hlam ![B'.val 0 1, B'.val 1 1] I0 (g ∘ γv) := by
      have h := isFlatGeodesicOn_comp_affine hlam hg isOpen_Ioo hγv_geo
      have hvec : B'.val.mulVec ![0, 1] = ![B'.val 0 1, B'.val 1 1] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rwa [hvec] at h
    let tL : ℝ := max (-(lambdaStepHeight lam n₁ / 2)) (-(Y₀ / B'.val 1 1))
    let tR : ℝ := min (lambdaStepHeight lam n₁ / 2) ((lambdaStepHeight lam m₁ - Y₀) / B'.val 1 1)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo tL tR := by
      refine ⟨max_lt (neg_lt_zero.mpr (half_pos hHn₁)) (neg_lt_zero.mpr (div_pos hY₀.1 hd')),
        lt_min (half_pos hHn₁) (div_pos (sub_pos.mpr hY₀.2) hd')⟩
    have hY_c : ∀ t ∈ Set.Ioo tL tR,
        Y₀ + B'.val 1 1 * t ∈ Set.Ioo 0 (lambdaStepHeight lam m₁) := fun t ht ↦ by
      have h1 : -Y₀ < B'.val 1 1 * t := by
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) ht.1) hd'
        rwa [mul_neg, mul_div_cancel₀ _ hd'.ne'] at this
      have h2 : B'.val 1 1 * t < lambdaStepHeight lam m₁ - Y₀ := by
        have := mul_lt_mul_of_pos_left (lt_of_lt_of_le ht.2 (min_le_right _ _)) hd'
        rwa [mul_div_cancel₀ _ hd'.ne'] at this
      exact ⟨by linarith, by linarith⟩
    let γc : ℝ → InfiniteStaircaseRegular := fun t ↦
      if h : t ∈ Set.Ioo tL tR then cylPt hlam m₁ (X₀ + B'.val 0 1 * t) (hY_c t h)
      else cylPt hlam m₁ X₀ hY₀
    have hγc_eq : ∀ t (ht : t ∈ Set.Ioo tL tR),
        γc t = cylPt hlam m₁ (X₀ + B'.val 0 1 * t) (hY_c t ht) := fun t ht ↦ by
      dsimp only [γc]; rw [dite_eq_left ht]
    have hγc_geo : IsFlatGeodesicOn hlam ![B'.val 0 1, B'.val 1 1] (Set.Ioo tL tR) γc :=
      isFlatGeodesicOn_cylCurve hlam m₁ X₀ Y₀ (B'.val 0 1) (B'.val 1 1) isOpen_Ioo hY_c hγc_eq
    have hsub_I0 : Set.Ioo tL tR ⊆ I0 := fun t ht ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hEq0 : (g ∘ γv) 0 = γc 0 := by
      simp only [Function.comp_apply, hγv_eq 0 (hsub_I0 h0_mem), hγc_eq 0 h0_mem]
      have h1 : cylPt hlam n₁ (0 + 0 * 0) (hY_v 0 (hsub_I0 h0_mem)) = cylPt hlam n₁ 0 hmid := by
        rw [cylPt_eq_iff]; exact ⟨⟨0, by simp⟩, by simp⟩
      rw [h1, hfq0_eq, cylPt_eq_iff]; exact ⟨⟨0, by simp⟩, by simp⟩
    have hEq_I : ∀ t ∈ Set.Ioo tL tR, (g ∘ γv) t = γc t :=
      isFlatGeodesicOn_eq_of_eq hlam isOpen_Ioo isPreconnected_Ioo
        (isFlatGeodesicOn_mono hlam hfgv_geo hsub_I0) hγc_geo h0_mem hEq0
    have htop_le : lambdaStepHeight lam n₁ / 2 ≤ (lambdaStepHeight lam m₁ - Y₀) / B'.val 1 1 := by
      by_contra hgt; push Not at hgt
      have htR_eq : tR = (lambdaStepHeight lam m₁ - Y₀) / B'.val 1 1 := min_eq_right hgt.le
      have htR_I0 : tR ∈ I0 := ⟨(h0_mem.1.trans h0_mem.2) |> fun h ↦
        (le_max_left _ _).trans_lt h, htR_eq ▸ hgt⟩
      have hnot := not_mem_horizCyl_of_tendsto_top' hlam
        (X₀ := X₀) (Y₀ := Y₀) (b := B'.val 0 1) (d := B'.val 1 1) h0_mem.2
        (hfgv_geo.1.continuousAt (isOpen_Ioo.mem_nhds htR_I0))
        (fun t ht ↦ ⟨hY_c t ⟨h0_mem.1.trans ht.1, ht.2⟩,
          (hEq_I t ⟨h0_mem.1.trans ht.1, ht.2⟩).trans (hγc_eq t ⟨h0_mem.1.trans ht.1, ht.2⟩)⟩)
        (by rw [htR_eq, mul_div_cancel₀ _ hd'.ne']; ring)
      have hmem : (g ∘ γv) tR ∈ staircaseHorizCyl m₁ := by
        rw [← himg']
        exact ⟨γv tR, by rw [hγv_eq tR htR_I0]; exact cylPt_mem_horizCyl hlam n₁ _ _, rfl⟩
      exact hnot hmem
    have hbot_le : -(Y₀ / B'.val 1 1) ≤ -(lambdaStepHeight lam n₁ / 2) := by
      by_contra hgt; push Not at hgt
      have htL_eq : tL = -(Y₀ / B'.val 1 1) := max_eq_right hgt.le
      have htL_I0 : tL ∈ I0 := ⟨htL_eq ▸ hgt, h0_mem.1.trans (half_pos hHn₁)⟩
      have hnot := not_mem_horizCyl_of_tendsto_bot' hlam
        (X₀ := X₀) (Y₀ := Y₀) (b := B'.val 0 1) (d := B'.val 1 1) h0_mem.1
        (hfgv_geo.1.continuousAt (isOpen_Ioo.mem_nhds htL_I0))
        (fun t ht ↦ ⟨hY_c t ⟨ht.1, ht.2.trans h0_mem.2⟩,
          (hEq_I t ⟨ht.1, ht.2.trans h0_mem.2⟩).trans (hγc_eq t ⟨ht.1, ht.2.trans h0_mem.2⟩)⟩)
        (by rw [htL_eq, mul_neg, mul_div_cancel₀ _ hd'.ne']; ring)
      have hmem : (g ∘ γv) tL ∈ staircaseHorizCyl m₁ := by
        rw [← himg']
        exact ⟨γv tL, by rw [hγv_eq tL htL_I0]; exact cylPt_mem_horizCyl hlam n₁ _ _, rfl⟩
      exact hnot hmem
    have htop_mul : B'.val 1 1 * (lambdaStepHeight lam n₁ / 2) ≤ lambdaStepHeight lam m₁ - Y₀ := by
      have := mul_le_mul_of_nonneg_left htop_le hd'.le
      rwa [mul_div_cancel₀ _ hd'.ne'] at this
    have hbot_mul : B'.val 1 1 * (lambdaStepHeight lam n₁ / 2) ≤ Y₀ := by
      have h1 : lambdaStepHeight lam n₁ / 2 ≤ Y₀ / B'.val 1 1 := by linarith
      have := mul_le_mul_of_nonneg_left h1 hd'.le
      rwa [mul_div_cancel₀ _ hd'.ne'] at this
    refine ⟨by linarith, fun hH_eq ↦ ?_⟩
    have hY0_eq : Y₀ = lambdaStepHeight lam m₁ / 2 := by linarith
    have htL_eq : tL = -(lambdaStepHeight lam n₁ / 2) := max_eq_left hbot_le
    have htR_eq : tR = lambdaStepHeight lam n₁ / 2 := min_eq_left htop_le
    let c₀ : ℝ := X₀ - B'.val 0 1 * (lambdaStepHeight lam n₁ / 2)
    have hform : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n₁)),
        ∃ hY' : B'.val 1 1 * Y ∈ Set.Ioo 0 (lambdaStepHeight lam m₁),
          g (cylPt hlam n₁ X hY) =
            cylPt hlam m₁ (c₀ + B'.val 0 0 * X + B'.val 0 1 * Y) hY' := fun X Y hY ↦ by
      have hY' : B'.val 1 1 * Y ∈ Set.Ioo 0 (lambdaStepHeight lam m₁) :=
        ⟨mul_pos hd' hY.1, by nlinarith [hY.2, hH_eq]⟩
      refine ⟨hY', ?_⟩
      have ht_mem : Y - lambdaStepHeight lam n₁ / 2 ∈ Set.Ioo tL tR := by
        rw [htL_eq, htR_eq]; exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
      have h0_eq : g (cylPt hlam n₁ 0 hY) =
          cylPt hlam m₁ (c₀ + B'.val 0 1 * Y) hY' := by
        have h1 := (hEq_I _ ht_mem).trans (hγc_eq _ ht_mem)
        simp only [Function.comp_apply, hγv_eq _ (hsub_I0 ht_mem)] at h1
        have h2 : cylPt hlam n₁ (0 + 0 * (Y - lambdaStepHeight lam n₁ / 2))
            (hY_v _ (hsub_I0 ht_mem)) = cylPt hlam n₁ 0 hY := by
          rw [cylPt_eq_iff]; exact ⟨⟨0, by simp⟩, by ring⟩
        rw [h2] at h1
        rw [h1, cylPt_eq_iff]
        exact ⟨⟨0, by dsimp only [c₀]; ring⟩, by rw [hY0_eq]; linarith⟩
      -- Horizontal geodesic `t ↦ cylPt n₁ t hY` mapped by `g`.
      let γh := horizCoreGeodesic hlam n₁ hY
      have hfg_h : IsFlatGeodesic hlam ![B'.val 0 0, 0] (g ∘ γh) := by
        have h := isFlatGeodesic_comp_affine hlam hg (horizCoreGeodesic_isFlatGeodesic hlam n₁ hY)
        have hvec : B'.val.mulVec ![1, 0] = ![B'.val 0 0, 0] := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10']
        rwa [hvec] at h
      let γch : ℝ → InfiniteStaircaseRegular := fun t ↦
        cylPt hlam m₁ ((c₀ + B'.val 0 1 * Y) + B'.val 0 0 * t) hY'
      have hγch_geo : IsFlatGeodesic hlam ![B'.val 0 0, 0] γch :=
        isFlatGeodesicOn_cylCurve hlam m₁ (c₀ + B'.val 0 1 * Y) (B'.val 1 1 * Y)
          (B'.val 0 0) 0 isOpen_univ (fun _ _ ↦ by simpa using hY')
          (fun t _ ↦ by simp [γch])
      have hEqh0 : (g ∘ γh) 0 = γch 0 := by
        simpa [Function.comp_apply, γh, horizCoreGeodesic_apply, γch] using h0_eq
      have hEqh := isFlatGeodesicOn_eq_of_eq hlam isOpen_univ isPreconnected_univ
        hfg_h hγch_geo trivial hEqh0 X trivial
      simp only [Function.comp_apply, γh, horizCoreGeodesic_apply, γch] at hEqh
      rw [hEqh, cylPt_eq_iff]
      exact ⟨⟨0, by ring⟩, rfl⟩
    refine ⟨c₀, hform, ?_⟩
    obtain ⟨hY'1, heq1⟩ := hform (lambdaStepWidth lam n₁) (lambdaStepHeight lam n₁ / 2) hmid
    obtain ⟨hY'0, heq0⟩ := hform 0 (lambdaStepHeight lam n₁ / 2) hmid
    have hper : cylPt hlam n₁ (lambdaStepWidth lam n₁) hmid = cylPt hlam n₁ 0 hmid := by
      simpa using cylPt_add_zsmul_width hlam n₁ 0 1 hmid
    have hcmp := (cylPt_eq_iff hlam m₁ hY'1 hY'0).mp
      (heq1.symm.trans (congrArg g hper |>.trans heq0))
    obtain ⟨k, hk⟩ := hcmp.1
    have hk_eq : B'.val 0 0 * lambdaStepWidth lam n₁ = (k : ℝ) * lambdaStepWidth lam m₁ := by
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [mul_pos ha' hWn₁, hWm₁]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith
  -- Apply `hbounds` to both `f` and `f.symm`.
  have hsymm_tr : transportRegularHomeo lam hlam f.symm =
      (transportRegularHomeo lam hlam f).symm := by ext x; rfl
  have hf_inv : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam f.symm) B⁻¹ := by
    rw [hsymm_tr]; exact isAffineOneFormHomeomorph_symm hf
  have hBinv : B⁻¹.val 1 0 = 0 ∧ B⁻¹.val 0 0 * B.val 0 0 = 1 ∧ B⁻¹.val 1 1 * B.val 1 1 = 1 := by
    have hmul : B⁻¹.val * B.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h10_eq : B⁻¹.val 1 0 * B.val 0 0 + B⁻¹.val 1 1 * B.val 1 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h00_eq : B⁻¹.val 0 0 * B.val 0 0 + B⁻¹.val 0 1 * B.val 1 0 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11_eq : B⁻¹.val 1 0 * B.val 0 1 + B⁻¹.val 1 1 * B.val 1 1 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmul
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [h10, mul_zero, add_zero] at h10_eq h00_eq
    have hi10 : B⁻¹.val 1 0 = 0 := (mul_eq_zero.mp h10_eq).resolve_right ha.ne'
    rw [hi10, zero_mul, zero_add] at h11_eq
    exact ⟨hi10, h00_eq, h11_eq⟩
  have hinv_img : f.symm '' staircaseHorizCyl m = staircaseHorizCyl n := by
    rw [← himg]; ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [f.symm_apply_apply]
    · intro hx; exact ⟨f x, ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
  have hfwd := hbounds hf h10 ha hd himg
  have hbwd := hbounds hf_inv hBinv.1 (by nlinarith) (by nlinarith) hinv_img
  have hH_eq : B.val 1 1 * lambdaStepHeight lam n = lambdaStepHeight lam m := by
    have hle1 : B.val 1 1 * lambdaStepHeight lam n ≤ lambdaStepHeight lam m := hfwd.1
    have hle2 : lambdaStepHeight lam m ≤ B.val 1 1 * lambdaStepHeight lam n := by
      have := mul_le_mul_of_nonneg_left hbwd.1 hd.le
      have hrew : B.val 1 1 * (B⁻¹.val 1 1 * lambdaStepHeight lam m) = lambdaStepHeight lam m := by
        nlinarith [hBinv.2.2]
      linarith
    linarith
  have hH_eq_inv : B⁻¹.val 1 1 * lambdaStepHeight lam m = lambdaStepHeight lam n := by
    nlinarith [hH_eq, hBinv.2.2]
  obtain ⟨c₀, hform, hW_le1⟩ := hfwd.2 hH_eq
  obtain ⟨_, _, hW_le2⟩ := hbwd.2 hH_eq_inv
  have hW_eq : B.val 0 0 * lambdaStepWidth lam n = lambdaStepWidth lam m := by
    have h2 : B.val 0 0 * lambdaStepWidth lam n ≤ lambdaStepWidth lam m := by
      have := mul_le_mul_of_nonneg_left hW_le2 ha.le
      have hrew : B.val 0 0 * (B⁻¹.val 0 0 * lambdaStepWidth lam m) = lambdaStepWidth lam m := by
        nlinarith [hBinv.2.1]
      linarith
    linarith
  exact ⟨hH_eq, hW_eq, c₀, hform⟩


end PaperLib.Dynamics
