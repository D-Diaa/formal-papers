module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickGlue
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBridge

/-!
# Local Geometry, Edge Regularity, and Vertex Localization for the Raw Skeleton

This module establishes the local coordinate smoothness, interior uniqueness, edge-exponential
regularity, and finite-cover localization helpers for `rawSkeleton D xc`:

1. **Box-Coordinate Smoothness, Interior Uniqueness & Open Infill Disks**:
   `contDiffAt_boxCoords`, `mem_cellSet_interior_unique`, `rawSkeleton_eq_inner_frameUnitPow`,
   `isOpen_infillDisk`, and `infillDisk_disjoint`.
2. **Edge Exponential Regularity & `∂̄` Bounds**: `C²` smoothness and `g₁'`-free `∂̄` bounds for
   horizontal and vertical mixed-edge exponentials.
3. **Finite-Cover Localization**: `rawSkeleton_eq_of_pieces_eventually`, core localization
   `rawSkeleton_local_core`, above-grid localization `rawSkeleton_local_above_grid`, and
   grid-vertex localization `rawSkeleton_local_grid_vertex`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickSkeleton

open Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickInterior
open Complex.WickReduce Complex.WickCutoff Complex.WickDyadic PaperLib.Complex.WickTiles
open Complex.WickPacking Complex.WickDomain
open Complex.WickComplex Complex.WickBridge Complex.WickFrame
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge
open Complex.WickGrid Complex.WickGlue

/-! ### Section 1: Box-Coordinate Smoothness, Interior Uniqueness, and Open Infill Disks -/

private lemma two_mul_sub_mid_div_eq_neg_one {a b : ℝ} (h : a < b) :
    2 * (a - (a + b) / 2) / (b - a) = -1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp [hne]; ring

private lemma two_mul_sub_mid_div_eq_one {a b : ℝ} (h : a < b) :
    2 * (b - (a + b) / 2) / (b - a) = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp [hne]; ring

lemma contDiffAt_boxCoords {rMid Δr θMid Δθ r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) (hθ₀ : |θ₀ - θMid| < π) :
    ContDiffAt ℝ 2 (boxCoords rMid Δr θMid Δθ) (polar r₀ θ₀) := by
  let K : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I
  have hK : ContDiff ℝ 2 K :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hpb := contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
    hr₀ hθ₀ hK.contDiffAt
  have hne : polar r₀ θ₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  have hev : boxCoords rMid Δr θMid Δθ =ᶠ[𝓝 (polar r₀ θ₀)]
      fun z ↦ ((boxPullback rMid Δr θMid Δθ K z).re, (boxPullback rMid Δr θMid Δθ K z).im) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    rw [boxPullback_eq_of_ne_zero hz]
    simp only [K, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp _ hpb).prodMk
    (Complex.imCLM.contDiff.contDiffAt.comp _ hpb)).congr_of_eventuallyEq hev

lemma contDiffAt_cellBoxCoords {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {z : ℂ} (hz : z ∈ cellSet δ S) :
    ContDiffAt ℝ 2 (cellBoxCoords δ S) z := by
  rcases hz with ⟨r, hr, θ, hθ, rfl⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (cellRBot_pos hV) hr.1
  have hθ_lt : |θ - cellθMid δ S| < π := by
    have hlen := (cellAngInt δ S).right_sub_left
    have hle : |θ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
      rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
  exact contDiffAt_boxCoords hr_pos hθ_lt

lemma rawSkeleton_eq_inner_frameUnitPow {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) {z : ℂ} (hz : z ∈ cellSet δ S)
    (hmax : max |(cellBoxCoords δ S z).1| |(cellBoxCoords δ S z).2| ≤ 7 / 8) :
    rawSkeleton D xc z =
      frameUnitPow (xc S) (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding
        (cellBoxCoords δ S z) := by
  rw [rawSkeleton_eq_cellEval D hxc hB.1 hz, cellEval_eq_of_bdy hB]
  exact cellModel_eq_inner _ _ _ hmax

lemma abs_cellSpec_winding_le {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) :
    |(cellSpec δ D.maxLevel D.inDom g₁ xc S).winding| ≤ 5 :=
  (cellSpec δ D.maxLevel D.inDom g₁ xc S).abs_winding_le (cellSpec_valid D hB (hxc S))

lemma mem_cellSet_strict_polar_iff {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {r θ : ℝ} (hr : r ∈ Icc (cellRBot δ S) (cellRTop δ S)) (hθ : θ ∈ (cellAngInt δ S).toIcc) :
    (|(cellBoxCoords δ S (polar r θ)).1| < 1 ∧ |(cellBoxCoords δ S (polar r θ)).2| < 1) ↔
      (cellAngInt δ S).left < θ ∧ θ < (cellAngInt δ S).right ∧
      cellRBot δ S < r ∧ r < cellRTop δ S := by
  rw [cellBoxCoords_polar_mem hV hr hθ]
  dsimp only
  have hΔθ := cellΔθ_pos δ S
  have hΔr := cellΔr_pos δ S
  have hlen := (cellAngInt δ S).right_sub_left
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hΔθ,
    div_lt_one hΔθ, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hΔr, div_lt_one hΔr,
    show 2 * |θ - cellθMid δ S| < cellΔθ δ S ↔ |θ - cellθMid δ S| < cellΔθ δ S / 2 by
      constructor <;> intro h <;> linarith,
    show 2 * |r - cellRMid δ S| < cellΔr δ S ↔ |r - cellRMid δ S| < cellΔr δ S / 2 by
      constructor <;> intro h <;> linarith,
    abs_lt, abs_lt, cellθMid_eq, cellΔθ_eq, cellRMid_eq, cellΔr_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma cellRTop_le_cellRBot_of_lt {δ : ℝ} {K₀ : ℕ} {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ K₀ S₁) (_hV₂ : ValidCell δ K₀ S₂)
    (hlt : S₁.band < S₂.band ∨ S₁.band = S₂.band ∧ S₁.row < S₂.row) :
    cellRTop δ S₁ ≤ cellRBot δ S₂ := by
  rcases hlt with hblt | ⟨hbeq, hrlt⟩
  · by_cases hb10 : S₁.band = 0
    · have htop1 : cellRTop δ S₁ ≤ 1 / 2 := cellRTop_le_half_of_band_zero hV₁ hb10
      have hb2_ne : S₂.band ≠ 0 := by omega
      have hbot2 : (1 / 2 : ℝ) ≤ cellRBot δ S₂ := by
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S₂.band :=
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ S₂.band := pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
        change (1 / 2 : ℝ) ≤ (if S₂.band = 0 then _ else _)
        simp only [hb2_ne, ↓reduceIte]
        have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
        linarith
      linarith
    · have hb1_ge : 1 ≤ S₁.band := by omega
      have hb2_ne : S₂.band ≠ 0 := by omega
      have htop1 : cellRTop δ S₁ ≤ 1 - 1 / (2 : ℝ) ^ (S₁.band + 1) := by
        have hsub := cellSet_subset_parentCoarse hV₁ hb1_ge
        have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S₁))
          (hsub (edgeMidT_mem_cellSet δ S₁))
        rw [mem_closedBall_zero_iff, edgeMidT_eq,
          norm_polar ((cellRBot_pos hV₁).trans (cellRBot_lt_cellRTop δ S₁)).le] at hnorm
        exact hnorm
      have hbot2 : 1 - 1 / (2 : ℝ) ^ S₂.band ≤ cellRBot δ S₂ := by
        change _ ≤ (if S₂.band = 0 then _ else _)
        simp only [hb2_ne, ↓reduceIte]
        have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
        linarith
      have hpow : (2 : ℝ) ^ (S₁.band + 1) ≤ (2 : ℝ) ^ S₂.band :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / (2 : ℝ) ^ (S₁.band + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
      linarith
  · have hle : (S₁.row : ℝ) + 1 ≤ (S₂.row : ℝ) := by exact_mod_cast hrlt
    change (if S₁.band = 0 then _ else _) ≤ (if S₂.band = 0 then _ else _)
    rw [hbeq]
    split_ifs with hb
    · have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have h1 : (((S₁.row + 1 : ℕ) : ℝ)) ≤ (S₂.row : ℝ) := by push_cast; exact hle
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have h1 : (((S₁.row + 1 : ℕ) : ℝ)) ≤ (S₂.row : ℝ) := by push_cast; exact hle
      have h2 := div_le_div_of_nonneg_right h1
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ) by positivity)
      linarith

lemma mem_cellSet_interior_unique {δ σ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : |(cellBoxCoords δ S z).1| < 1) (hy : |(cellBoxCoords δ S z).2| < 1) :
    z ∉ closedBall (0 : ℂ) (rMin δ) ∧
    (∀ S', ValidCell δ K₀ S' → S' ≠ S → z ∉ cellSet δ S') ∧
    (∀ c < colCount δ K₀, z ∉ topStripSet δ K₀ σ c) := by
  rcases hz with ⟨r, hr, θ, hθ, rfl⟩
  have hstr := (mem_cellSet_strict_polar_iff hV hr hθ).mp ⟨hx, hy⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (cellRBot_pos hV) hr.1
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_polar hr_pos.le, not_le]
    exact lt_of_le_of_lt (cellRBot_ge_rMin hV) hstr.2.2.1
  · intro S' hV' hne hz'
    rcases hz' with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (cellRBot_pos hV') hr'.1
    obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr_pos hr'_pos).mp hpol
    have hbr : S.band = S'.band ∧ S.row = S'.row := by
      by_contra hbr
      have htri : (S.band < S'.band ∨ S.band = S'.band ∧ S.row < S'.row) ∨
          (S'.band < S.band ∨ S'.band = S.band ∧ S'.row < S.row) := by
        by_cases hb : S.band = S'.band
        · rcases lt_or_gt_of_ne (fun hr_eq ↦ hbr ⟨hb, hr_eq⟩) with h1 | h2
          · exact Or.inl (Or.inr ⟨hb, h1⟩)
          · exact Or.inr (Or.inr ⟨hb.symm, h2⟩)
        · rcases lt_or_gt_of_ne hb with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
      rcases htri with hlt | hgt
      · linarith [cellRTop_le_cellRBot_of_lt hV hV' hlt, hr'.1, hstr.2.2.2]
      · linarith [cellRTop_le_cellRBot_of_lt hV' hV hgt, hr'.2, hstr.2.2.1]
    have hcol : S.col ≠ S'.col := fun hc ↦ hne (by cases S; cases S'; simp_all)
    have hc₂' : S'.col < colCount δ S.band := by rw [hbr.1]; exact hV'.2.1
    have hθ'₂ : θ' ∈ (cellAngInt δ ⟨S.band, S'.row, S'.col⟩).toIcc := by
      have : cellAngInt δ ⟨S.band, S'.row, S'.col⟩ = cellAngInt δ S' := by
        cases S'; dsimp only at hbr; rw [hbr.1]
      rwa [this]
    have hend := sameBand_diffCol_endpoints hV.2.1 hc₂' hcol hθ hθ'₂ hmod
    rcases hend with ⟨hR, _⟩ | ⟨hL, _⟩
    · linarith [hstr.2.1]
    · linarith [hstr.1]
  · intro c _ hzT
    rcases hzT with ⟨r', hr', _, _, hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
    obtain ⟨rfl, _⟩ := (polar_eq_polar_iff hr_pos hr'_pos).mp hpol
    linarith [cellRTop_le_rTopGrid hV, hr'.1, hstr.2.2.2]

lemma boxCoords_strict_of_norm_frameZeta_le {xc : ℝ} (hxc : -1 / 2 ≤ xc ∧ xc ≤ 0)
    {p : ℝ × ℝ} (hζ : ‖frameZeta xc p‖ ≤ 1 / 4) :
    |p.1| ≤ 3 / 4 ∧ |p.2| ≤ 1 / 4 := by
  have h1 : |p.1 - xc| ≤ 1 / 4 := by
    have hre : (frameZeta xc p).re = p.1 - xc := by
      change ((p.1 - xc : ℝ) : ℂ).re + (((p.2 : ℝ) : ℂ) * I).re = p.1 - xc
      simp
    have := Complex.abs_re_le_norm (frameZeta xc p)
    rw [hre] at this; linarith
  have h2 : |p.2| ≤ 1 / 4 := by
    have him : (frameZeta xc p).im = p.2 := by
      change ((p.1 - xc : ℝ) : ℂ).im + (((p.2 : ℝ) : ℂ) * I).im = p.2
      simp
    have := Complex.abs_im_le_norm (frameZeta xc p)
    rw [him] at this; linarith
  rw [abs_le] at h1 ⊢
  exact ⟨⟨by linarith, by linarith⟩, h2⟩

/-- Openness of the infill disk `{z ∈ cellSet δ S | ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < ρ}`
for `0 < ρ ≤ 1 / 4`. -/
lemma isOpen_infillDisk {δ : ℝ} {K₀ : ℕ} {xc : RefCell → ℝ} {S : RefCell}
    (hK : 1 ≤ K₀) (hV : ValidCell δ K₀ S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {ρ : ℝ} (hρ : ρ ≤ 1 / 4) :
    IsOpen {z : ℂ | z ∈ cellSet δ S ∧ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < ρ} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ ⟨hz₀, hζ₀⟩
  have hbd := boxCoords_strict_of_norm_frameZeta_le hxc (hζ₀.le.trans hρ)
  have huniq := mem_cellSet_interior_unique (σ := 1) hV hz₀ (by linarith [hbd.1])
    (by linarith [hbd.2])
  have hcont_bc : ContinuousAt (cellBoxCoords δ S) z₀ :=
    (contDiffAt_cellBoxCoords hV hz₀).continuousAt
  have hcont_ζ : ContinuousAt (fun z ↦ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖) z₀ := by
    have hfz : Continuous (frameZeta (xc S)) := by
      change Continuous (fun p : ℝ × ℝ ↦ ((p.1 - xc S : ℝ) : ℂ) + (p.2 : ℂ) * I)
      exact (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (continuous_norm.comp hfz).continuousAt.comp hcont_bc
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) (1 + 1) := by
    have hlt := cellSet_subset_ball_one hV hz₀
    rw [mem_ball_zero_iff] at hlt ⊢; linarith
  have hS_nhd : cellSet δ S ∈ 𝓝 z₀ := by
    let U : Set ℂ := ball (0 : ℂ) (1 + 1) ∩ (closedBall (0 : ℂ) (rMin δ))ᶜ ∩
      (⋂ S' ∈ (allValidCells δ K₀).filter (fun S' ↦ S' ≠ S), (cellSet δ S')ᶜ) ∩
      (⋂ c ∈ Finset.range (colCount δ K₀), (topStripSet δ K₀ 1 c)ᶜ)
    have hU_open : IsOpen U :=
      ((isOpen_ball.inter isClosed_closedBall.isOpen_compl).inter
        (isOpen_biInter_finset fun S' _ ↦ (isClosed_cellSet δ S').isOpen_compl)).inter
        (isOpen_biInter_finset fun c _ ↦ (isClosed_topStripSet δ K₀ 1 c).isOpen_compl)
    have hU_mem : z₀ ∈ U := by
      refine ⟨⟨⟨hz₀_ball, huniq.1⟩, ?_⟩, ?_⟩
      · simp only [mem_iInter, Finset.mem_filter, mem_allValidCells_iff, mem_compl_iff]
        intro S' ⟨hV', hne⟩; exact huniq.2.1 S' hV' hne
      · simp only [mem_iInter, Finset.mem_range, mem_compl_iff]
        intro c hc; exact huniq.2.2 c hc
    refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun z hz ↦ ?_
    rcases mem_grid_cover hK (ball_subset_closedBall hz.1.1.1) with
      hcore | ⟨S', hV', hzS'⟩ | ⟨c, hc, hzT⟩
    · exact absurd hcore hz.1.1.2
    · by_cases hEq : S' = S
      · rwa [← hEq]
      · exfalso
        have hnot := hz.1.2
        simp only [mem_iInter, Finset.mem_filter, mem_allValidCells_iff, mem_compl_iff] at hnot
        exact hnot S' ⟨hV', hEq⟩ hzS'
    · exfalso
      have hnot := hz.2
      simp only [mem_iInter, Finset.mem_range, mem_compl_iff] at hnot
      exact hnot c hc hzT
  have hζ_nhd : {z : ℂ | ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < ρ} ∈ 𝓝 z₀ :=
    hcont_ζ.preimage_mem_nhds (isOpen_Iio.mem_nhds hζ₀)
  exact Filter.inter_mem hS_nhd hζ_nhd

/-- Pairwise disjointness of closed infill disks `{‖ζ_S‖ ≤ 1/4}` for distinct valid cells. -/
lemma infillDisk_disjoint {δ : ℝ} {K₀ : ℕ} {xc : RefCell → ℝ} {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ K₀ S₁) (hV₂ : ValidCell δ K₀ S₂) (hne : S₁ ≠ S₂)
    (hxc₁ : -1 / 2 ≤ xc S₁ ∧ xc S₁ ≤ 0) {z : ℂ}
    (hz₁ : z ∈ cellSet δ S₁) (hζ₁ : ‖frameZeta (xc S₁) (cellBoxCoords δ S₁ z)‖ ≤ 1 / 4) :
    z ∉ cellSet δ S₂ := by
  have hbd := boxCoords_strict_of_norm_frameZeta_le hxc₁ hζ₁
  exact (mem_cellSet_interior_unique (σ := 1) hV₁ hz₁ (by linarith [hbd.1])
    (by linarith [hbd.2])).2.1 S₂ hV₂ hne.symm

/-! ### Section 2: Edge Exponential Regularity and `∂̄` Bounds -/

private lemma contDiffAt_and_dbar_edgeExp
    {rMid Δr θMid Δθ r₀ θ₀ c₀ Mx My : ℝ} {w₀ : ℂ} {g₁ : ℂ → ℂ} {K : ℝ × ℝ → ℝ}
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0)
    (hg₁_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), DifferentiableAt ℂ g₁ z)
    (hg_lo : c₀ ≤ ‖g₁ (polar r₀ θ₀)‖)
    (hosc : ‖g₁ (polar r₀ θ₀) - w₀‖ < ‖w₀‖)
    (hK_cd : ContDiff ℝ 2 K) (hK_range : ∀ p, 0 ≤ K p ∧ K p ≤ 1)
    (hMx : ‖fderiv ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) (1, 0)‖ ≤ Mx)
    (hMy : ‖fderiv ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) (0, 1)‖ ≤ My) :
    let u : ℂ → ℂ := boxPullback rMid Δr θMid Δθ (fun p ↦ (K p : ℂ))
    ContDiffAt ℝ 2 (fun z ↦ cexp (u z * smallLog w₀ (g₁ z))) (polar r₀ θ₀) ∧
    (‖g₁ (polar r₀ θ₀)‖ ≤ 1 →
      ‖TauCeti.conjWirtingerDeriv (fun z ↦ cexp (u z * smallLog w₀ (g₁ z))) (polar r₀ θ₀) 1‖ ≤
        (|Real.log c₀| + 7) * (My / Δr + Mx / (r₀ * Δθ))) := by
  intro u
  set z₀ := polar r₀ θ₀
  set p₀ : ℝ × ℝ := (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr)
  let Kc : ℝ × ℝ → ℂ := fun p ↦ (K p : ℂ)
  have hKc_cd : ContDiff ℝ 2 Kc := Complex.ofRealCLM.contDiff.comp hK_cd
  have hu_cd : ContDiffAt ℝ 2 u z₀ :=
    contDiffAt_boxPullback (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
      hr₀ hθ₀ hKc_cd.contDiffAt
  have hL_cd : ContDiffAt ℝ 2 (fun z ↦ smallLog w₀ (g₁ z)) z₀ :=
    contDiffAt_smallLog hw₀ hg₁_nhd hosc
  have hexp_cd : ContDiffAt ℝ 2 (fun z ↦ cexp (u z * smallLog w₀ (g₁ z))) z₀ :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).contDiffAt.comp z₀
      (hu_cd.mul hL_cd)
  refine ⟨hexp_cd, fun hg_hi ↦ ?_⟩
  have hu_d : DifferentiableAt ℝ u z₀ := hu_cd.differentiableAt (by norm_num)
  have hL_dc : DifferentiableAt ℂ (fun z ↦ smallLog w₀ (g₁ z)) z₀ :=
    differentiableAt_smallLog hw₀ hg₁_nhd.self_of_nhds hosc
  have hL_dr : DifferentiableAt ℝ (fun z ↦ smallLog w₀ (g₁ z)) z₀ := hL_dc.restrictScalars ℝ
  have harg_d : DifferentiableAt ℝ (fun z ↦ u z * smallLog w₀ (g₁ z)) z₀ := hu_d.mul hL_dr
  rw [conjWirtingerDeriv_cexp_apply harg_d, conjWirtingerDeriv_mul_apply hu_d hL_dr,
    conjWirtingerDeriv_holo_apply hL_dc, mul_zero, zero_add, norm_mul, norm_mul]
  have hE_norm : ‖cexp (u z₀ * smallLog w₀ (g₁ z₀))‖ ≤ 1 := by
    dsimp only [u, z₀]
    rw [boxPullback_polar hr₀ hθ₀]
    exact (norm_cexp_real_mul_smallLog_le_of_le_one hc₀ hw₀ hg_lo hg_hi
      (hK_range p₀).1 (hK_range p₀).2).2
  have hL_norm : ‖smallLog w₀ (g₁ z₀)‖ ≤ |Real.log c₀| + 7 := by
    have h1 := norm_smallLog_le hc₀ hw₀ hg_lo hg_hi hosc
    rw [Real.log_one, abs_zero, max_eq_left (abs_nonneg (Real.log c₀))] at h1
    linarith [Real.pi_le_four]
  have hKc_fd : ∀ e : ℝ × ℝ, ‖fderiv ℝ Kc p₀ e‖ = ‖fderiv ℝ K p₀ e‖ := fun e ↦ by
    have hfd : HasFDerivAt Kc (Complex.ofRealCLM.comp (fderiv ℝ K p₀)) p₀ :=
      Complex.ofRealCLM.hasFDerivAt.comp p₀
        ((hK_cd.differentiable (by norm_num) p₀).hasFDerivAt)
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  have hu_dbar : ‖TauCeti.conjWirtingerDeriv u z₀ 1‖ ≤ My / Δr + Mx / (r₀ * Δθ) := by
    have h1 := norm_conjWirtingerDeriv_boxPullback_le (rMid := rMid) (Δr := Δr)
      (θMid := θMid) (Δθ := Δθ) (K := Kc) hr₀ hΔr hΔθ hθ₀
      (hKc_cd.differentiable (by norm_num) p₀)
    rw [hKc_fd (0, 1), hKc_fd (1, 0)] at h1
    have h2 : (1 / Δr) * ‖fderiv ℝ K p₀ (0, 1)‖ ≤ My / Δr := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hMy hΔr.le
    have h3 : (1 / (r₀ * Δθ)) * ‖fderiv ℝ K p₀ (1, 0)‖ ≤ Mx / (r₀ * Δθ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hMx (by positivity)
    linarith
  have hprod1 : ‖cexp (u z₀ * smallLog w₀ (g₁ z₀))‖ *
      (‖smallLog w₀ (g₁ z₀)‖ * ‖TauCeti.conjWirtingerDeriv u z₀ 1‖) ≤
      1 * ((|Real.log c₀| + 7) * (My / Δr + Mx / (r₀ * Δθ))) := by
    refine mul_le_mul hE_norm ?_ (by positivity) zero_le_one
    exact mul_le_mul hL_norm hu_dbar (norm_nonneg _) (by linarith [abs_nonneg (Real.log c₀)])
  linarith

private lemma contDiffAt_and_dbar_edgeInterp_coord
    {lu lv : Bool} {rMid Δr θMid Δθ r₀ θ₀ c₀ Mx My : ℝ} {w₀ : ℂ} {g₁ : ℂ → ℂ}
    (coord : ℝ × ℝ →L[ℝ] ℝ)
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0)
    (hg₁_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), DifferentiableAt ℂ g₁ z)
    (hg_lo : c₀ ≤ ‖g₁ (polar r₀ θ₀)‖)
    (hosc : ‖g₁ (polar r₀ θ₀) - w₀‖ < ‖w₀‖)
    (hMx : 2 * |coord (1, 0)| ≤ Mx) (hMy : 2 * |coord (0, 1)| ≤ My) :
    let f : ℂ → ℂ := fun z ↦
      edgeInterp lu lv ((coord (boxCoords rMid Δr θMid Δθ z) + 1) / 2) w₀ (g₁ z)
    ContDiffAt ℝ 2 f (polar r₀ θ₀) ∧
    (‖g₁ (polar r₀ θ₀)‖ ≤ 1 →
      ‖TauCeti.conjWirtingerDeriv f (polar r₀ θ₀) 1‖ ≤
        (|Real.log c₀| + 7) * (My / Δr + Mx / (r₀ * Δθ))) := by
  intro f
  set z₀ := polar r₀ θ₀
  let K : ℝ × ℝ → ℝ := fun p ↦ edgeWeight lu lv ((coord p + 1) / 2)
  have hK_cd : ContDiff ℝ 2 K :=
    (contDiff_edgeWeight lu lv).comp ((coord.contDiff.add contDiff_const).div_const 2)
  have hK_fd : ∀ p : ℝ × ℝ, HasFDerivAt K
      ((deriv (edgeWeight lu lv) ((coord p + 1) / 2) * (1 / 2)) • coord) p := fun p ↦ by
    have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ (coord q + 1) / 2) ((1 / 2 : ℝ) • coord) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (coord q + 1) * (1 / 2))
          ((1 / 2 : ℝ) • coord) p := by
        simpa [smul_eq_mul, mul_comm] using (coord.hasFDerivAt.add_const 1).mul_const (1 / 2 : ℝ)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by ring)
    have hcomp := ((contDiff_edgeWeight lu lv).differentiable (by norm_num)
      ((coord p + 1) / 2)).hasDerivAt.comp_hasFDerivAt p hlin
    exact hcomp.congr_fderiv (mul_smul _ _ _).symm
  have hbd_e : ∀ e : ℝ × ℝ,
      ‖fderiv ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) e‖ ≤ 2 * |coord e| := fun e ↦ by
    rw [(hK_fd _).fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := abs_deriv_edgeWeight_le lu lv
      ((coord (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) + 1) / 2)
    nlinarith [abs_nonneg (coord e)]
  obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeExp (K := K) (Mx := Mx) (My := My)
    hr₀ hΔr hΔθ hθ₀ hc₀ hw₀ hg₁_nhd hg_lo hosc hK_cd
    (fun p ↦ edgeWeight_mem_Icc lu lv _) ((hbd_e (1, 0)).trans hMx) ((hbd_e (0, 1)).trans hMy)
  have hne0 : z₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  have hg_cont : ContinuousAt g₁ z₀ := hg₁_nhd.self_of_nhds.continuousAt
  have hg_ne0 : g₁ z₀ ≠ 0 := norm_pos_iff.mp (hc₀.trans_le hg_lo)
  have hev : f =ᶠ[𝓝 z₀]
      fun z ↦ cexp (boxPullback rMid Δr θMid Δθ (fun p ↦ (K p : ℂ)) z *
        smallLog w₀ (g₁ z)) := by
    filter_upwards [isOpen_ne.mem_nhds hne0,
      hg_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hg_ne0)] with z hz hgz
    dsimp only [f]
    rw [edgeInterp_eq_cexp lu lv _ hw₀ hgz, boxPullback_eq_of_ne_zero hz]
  refine ⟨hcd.congr_of_eventuallyEq hev, fun hg_hi ↦ ?_⟩
  rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
  exact hdbar hg_hi

lemma contDiffAt_and_dbar_edgeInterp_horiz
    {lu lv : Bool} {rMid Δr θMid Δθ r₀ θ₀ c₀ : ℝ} {w₀ : ℂ} {g₁ : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0)
    (hg₁_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), DifferentiableAt ℂ g₁ z)
    (hg_lo : c₀ ≤ ‖g₁ (polar r₀ θ₀)‖)
    (hosc : ‖g₁ (polar r₀ θ₀) - w₀‖ < ‖w₀‖) :
    let f : ℂ → ℂ := fun z ↦
      edgeInterp lu lv (((boxCoords rMid Δr θMid Δθ z).1 + 1) / 2) w₀ (g₁ z)
    ContDiffAt ℝ 2 f (polar r₀ θ₀) ∧
    (‖g₁ (polar r₀ θ₀)‖ ≤ 1 →
      ‖TauCeti.conjWirtingerDeriv f (polar r₀ θ₀) 1‖ ≤
        14 * (1 + |Real.log c₀|) / (r₀ * Δθ)) := by
  obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeInterp_coord (lu := lu) (lv := lv)
    (rMid := rMid) (ContinuousLinearMap.fst ℝ ℝ ℝ) (Mx := 2) (My := 0)
    hr₀ hΔr hΔθ hθ₀ hc₀ hw₀ hg₁_nhd hg_lo hosc (by norm_num) (by norm_num)
  refine ⟨hcd, fun hg_hi ↦ (hdbar hg_hi).trans ?_⟩
  have hrθ : 0 ≤ 1 / (r₀ * Δθ) := by positivity
  have habs : 0 ≤ |Real.log c₀| := abs_nonneg _
  rw [zero_div, zero_add,
    show (|Real.log c₀| + 7) * (2 / (r₀ * Δθ)) = (2 * |Real.log c₀| + 14) * (1 / (r₀ * Δθ)) by
      ring,
    show 14 * (1 + |Real.log c₀|) / (r₀ * Δθ) = (14 + 14 * |Real.log c₀|) * (1 / (r₀ * Δθ)) by
      ring]
  exact mul_le_mul_of_nonneg_right (by linarith) hrθ

lemma contDiffAt_and_dbar_edgeInterp_vert
    {lu lv : Bool} {rMid Δr θMid Δθ r₀ θ₀ c₀ : ℝ} {w₀ : ℂ} {g₁ : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0)
    (hg₁_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), DifferentiableAt ℂ g₁ z)
    (hg_lo : c₀ ≤ ‖g₁ (polar r₀ θ₀)‖)
    (hosc : ‖g₁ (polar r₀ θ₀) - w₀‖ < ‖w₀‖) :
    let f : ℂ → ℂ := fun z ↦
      edgeInterp lu lv (((boxCoords rMid Δr θMid Δθ z).2 + 1) / 2) w₀ (g₁ z)
    ContDiffAt ℝ 2 f (polar r₀ θ₀) ∧
    (‖g₁ (polar r₀ θ₀)‖ ≤ 1 →
      ‖TauCeti.conjWirtingerDeriv f (polar r₀ θ₀) 1‖ ≤
        14 * (1 + |Real.log c₀|) / Δr) := by
  obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeInterp_coord (lu := lu) (lv := lv)
    (rMid := rMid) (ContinuousLinearMap.snd ℝ ℝ ℝ) (Mx := 0) (My := 2)
    hr₀ hΔr hΔθ hθ₀ hc₀ hw₀ hg₁_nhd hg_lo hosc (by norm_num) (by norm_num)
  refine ⟨hcd, fun hg_hi ↦ (hdbar hg_hi).trans ?_⟩
  have hr : 0 ≤ 1 / Δr := by positivity
  have habs : 0 ≤ |Real.log c₀| := abs_nonneg _
  rw [zero_div, add_zero,
    show (|Real.log c₀| + 7) * (2 / Δr) = (2 * |Real.log c₀| + 14) * (1 / Δr) by ring,
    show 14 * (1 + |Real.log c₀|) / Δr = (14 + 14 * |Real.log c₀|) * (1 / Δr) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) hr

/-! ### Section 3: Finite-Cover Localization and Global `C²` / `∂̄` Regularity -/

lemma rawSkeleton_eq_of_pieces_eventually {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma)) {f : ℂ → ℂ}
    (hcore : z₀ ∈ closedBall (0 : ℂ) (rMin δ) →
      ∀ᶠ z in 𝓝 z₀, z ∈ closedBall (0 : ℂ) (rMin δ) → rawSkeleton D xc z = f z)
    (hcell : ∀ S, ValidCell δ D.maxLevel S → z₀ ∈ cellSet δ S →
      ∀ᶠ z in 𝓝 z₀, z ∈ cellSet δ S →
        cellEval δ D.maxLevel D.inDom g₁ xc S z = f z)
    (htop : ∀ c < colCount δ D.maxLevel, z₀ ∈ topStripSet δ D.maxLevel D.sigma c →
      ∀ᶠ z in 𝓝 z₀, z ∈ topStripSet δ D.maxLevel D.sigma c →
        topStripEval δ D.maxLevel D.inDom g₁ c z = f z) :
    rawSkeleton D xc =ᶠ[𝓝 z₀] f := by
  set K₀ := D.maxLevel
  have hball_nhd : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) (1 + D.sigma) := isOpen_ball.mem_nhds hz₀
  have hcore_all : ∀ᶠ z in 𝓝 z₀, z ∈ closedBall (0 : ℂ) (rMin δ) → rawSkeleton D xc z = f z := by
    by_cases hc : z₀ ∈ closedBall (0 : ℂ) (rMin δ)
    · exact hcore hc
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hc] with z hz hmem
      exact absurd hmem hz
  have hcell_all : ∀ᶠ z in 𝓝 z₀, ∀ S ∈ allValidCells δ K₀,
      z ∈ cellSet δ S → cellEval δ K₀ D.inDom g₁ xc S z = f z := by
    refine Filter.eventually_all_finset (allValidCells δ K₀) |>.mpr fun S hS ↦ ?_
    have hV : ValidCell δ K₀ S := mem_allValidCells_iff.mp hS
    by_cases hm : z₀ ∈ cellSet δ S
    · exact hcell S hV hm
    · filter_upwards [(isClosed_cellSet δ S).isOpen_compl.mem_nhds hm] with z hz hmem
      exact absurd hmem hz
  have htop_all : ∀ᶠ z in 𝓝 z₀, ∀ c ∈ Finset.range (colCount δ K₀),
      z ∈ topStripSet δ K₀ D.sigma c → topStripEval δ K₀ D.inDom g₁ c z = f z := by
    refine Filter.eventually_all_finset (Finset.range (colCount δ K₀)) |>.mpr fun c hc ↦ ?_
    have hc' : c < colCount δ K₀ := Finset.mem_range.mp hc
    by_cases hm : z₀ ∈ topStripSet δ K₀ D.sigma c
    · exact htop c hc' hm
    · filter_upwards [(isClosed_topStripSet δ K₀ D.sigma c).isOpen_compl.mem_nhds hm] with z hz hm'
      exact absurd hm' hz
  filter_upwards [hball_nhd, hcore_all, hcell_all, htop_all] with z hzb hzc hzS hzT
  rcases mem_grid_cover D.hmaxLevel (ball_subset_closedBall hzb) with
    h1 | ⟨S, hV, h2⟩ | ⟨c, hc, h3⟩
  · exact hzc h1
  · rw [rawSkeleton_eq_cellEval D hxc hV h2]
    exact hzS S (mem_allValidCells_iff.mpr hV) h2
  · rw [rawSkeleton_eq_topStripEval D hxc hc h3]
    exact hzT c (Finset.mem_range.mpr hc) h3

lemma radial_boundary_of_band_row_ne {δ : ℝ} {K₀ : ℕ} {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ K₀ S₁) (hV₂ : ValidCell δ K₀ S₂)
    (hne : ¬ (S₁.band = S₂.band ∧ S₁.row = S₂.row))
    {z : ℂ} (hz₁ : z ∈ cellSet δ S₁) (hz₂ : z ∈ cellSet δ S₂) :
    |(cellBoxCoords δ S₁ z).2| = 1 ∧ |(cellBoxCoords δ S₂ z).2| = 1 := by
  have hle₁ := cellBoxCoords_mem_Icc_of_mem_cellSet hV₁ hz₁
  have hle₂ := cellBoxCoords_mem_Icc_of_mem_cellSet hV₂ hz₂
  rcases hz₁ with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hz₂ with ⟨r₂, hr₂, θ₂, hθ₂, hpol⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (cellRBot_pos hV₁) hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le (cellRBot_pos hV₂) hr₂.1
  obtain ⟨rfl, _⟩ := (polar_eq_polar_iff hr₁_pos hr₂_pos).mp hpol
  have htri : (S₁.band < S₂.band ∨ S₁.band = S₂.band ∧ S₁.row < S₂.row) ∨
      (S₂.band < S₁.band ∨ S₂.band = S₁.band ∧ S₂.row < S₁.row) := by
    by_cases hb : S₁.band = S₂.band
    · rcases lt_or_gt_of_ne (fun h ↦ hne ⟨hb, h⟩) with h1 | h2
      · exact Or.inl (Or.inr ⟨hb, h1⟩)
      · exact Or.inr (Or.inr ⟨hb.symm, h2⟩)
    · rcases lt_or_gt_of_ne hb with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
  have hbc₁ := cellBoxCoords_polar_mem hV₁ hr₁ hθ₁
  have hbc₂ := cellBoxCoords_polar_mem hV₂ hr₂ hθ₂
  rcases htri with hlt | hgt
  · have hrb := cellRTop_le_cellRBot_of_lt hV₁ hV₂ hlt
    have hr1_top : r₁ = cellRTop δ S₁ := le_antisymm hr₁.2 (hrb.trans hr₂.1)
    have hr1_bot : r₁ = cellRBot δ S₂ := le_antisymm (hr₁.2.trans hrb) hr₂.1
    rw [hbc₁, hpol, hbc₂]; dsimp only; constructor
    · rw [hr1_top, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_one (cellRBot_lt_cellRTop δ S₁)]; norm_num
    · rw [hr1_bot, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one (cellRBot_lt_cellRTop δ S₂)]; norm_num
  · have hrb := cellRTop_le_cellRBot_of_lt hV₂ hV₁ hgt
    have hr1_top : r₁ = cellRTop δ S₂ := le_antisymm hr₂.2 (hrb.trans hr₁.1)
    have hr1_bot : r₁ = cellRBot δ S₁ := le_antisymm (hr₂.2.trans hrb) hr₁.1
    rw [hbc₁, hpol, hbc₂]; dsimp only; constructor
    · rw [hr1_bot, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one (cellRBot_lt_cellRTop δ S₁)]; norm_num
    · rw [hr1_top, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_one (cellRBot_lt_cellRTop δ S₂)]; norm_num

lemma band_le_succ_of_inter {δ : ℝ} {K₀ : ℕ} {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ K₀ S₁) (hV₂ : ValidCell δ K₀ S₂)
    {z : ℂ} (hz₁ : z ∈ cellSet δ S₁) (hz₂ : z ∈ cellSet δ S₂) :
    S₂.band ≤ S₁.band + 1 := by
  by_contra hgt; push Not at hgt
  rcases hz₁ with ⟨r₁, hr₁, θ₁, _, rfl⟩
  rcases hz₂ with ⟨r₂, hr₂, θ₂, _, hpol⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (cellRBot_pos hV₁) hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le (cellRBot_pos hV₂) hr₂.1
  obtain ⟨rfl, _⟩ := (polar_eq_polar_iff hr₁_pos hr₂_pos).mp hpol
  have hb2_ne : S₂.band ≠ 0 := by omega
  have hbot2 : 1 - 1 / (2 : ℝ) ^ S₂.band ≤ cellRBot δ S₂ := by
    change _ ≤ (if S₂.band = 0 then _ else _)
    simp only [hb2_ne, ↓reduceIte]
    have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
    linarith
  have htop1 : cellRTop δ S₁ ≤ 1 - 1 / (2 : ℝ) ^ (S₁.band + 1) := by
    by_cases hb10 : S₁.band = 0
    · rw [hb10]; norm_num; exact cellRTop_le_half_of_band_zero hV₁ hb10
    · have hsub := cellSet_subset_parentCoarse hV₁ (by omega)
      have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S₁))
        (hsub (edgeMidT_mem_cellSet δ S₁))
      rw [mem_closedBall_zero_iff, edgeMidT_eq,
        norm_polar ((cellRBot_pos hV₁).trans (cellRBot_lt_cellRTop δ S₁)).le] at hnorm
      exact hnorm
  have hpow : (2 : ℝ) ^ (S₁.band + 1) < (2 : ℝ) ^ S₂.band :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hdiv : 1 / (2 : ℝ) ^ S₂.band < 1 / (2 : ℝ) ^ (S₁.band + 1) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
  linarith [hr₁.2, hr₂.1]

lemma rawSkeleton_local_core {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) (rMin δ)) :
    rawSkeleton D xc =ᶠ[𝓝 z₀]
      fun z ↦ if @decide D.coreIn (Classical.propDecidable _) then 1 else g₁ z := by
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) (1 + D.sigma) := by
    rw [mem_ball_zero_iff]
    have h1 := mem_closedBall_zero_iff.mp hz₀
    have h2 : rMin δ < 1 := by
      have hN : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
      change 1 / (2 * (refN δ : ℝ)) < 1
      rw [div_lt_one (by positivity)]; linarith
    linarith [D.hsigma_pos]
  refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀_ball ?_ ?_ ?_
  · intro _; exact Filter.Eventually.of_forall fun z hz ↦ rawSkeleton_eq_core D xc hz
  · intro S hV hzS
    have hnr : ‖z₀‖ = rMin δ := by
      rcases hzS with ⟨r, hr, θ, _, rfl⟩
      rw [norm_polar ((cellRBot_pos hV).le.trans hr.1)]
      have hle := mem_closedBall_zero_iff.mp hz₀
      rw [norm_polar ((cellRBot_pos hV).le.trans hr.1)] at hle
      exact le_antisymm hle ((cellRBot_ge_rMin hV).trans hr.1)
    have hbot : cellRBot δ S = rMin δ := by
      rcases hzS with ⟨r, hr, θ, _, rfl⟩
      rw [norm_polar ((cellRBot_pos hV).le.trans hr.1)] at hnr
      exact le_antisymm (hr.1.trans hnr.le) (cellRBot_ge_rMin hV)
    have hbr : S.band = 0 ∧ S.row = 2 := by
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have hb0 : S.band = 0 := by
        by_contra hb
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S.band :=
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ S.band := pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv : 1 / (2 : ℝ) ^ S.band ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
        have hge : (1 / 2 : ℝ) ≤ cellRBot δ S := by
          change (1 / 2 : ℝ) ≤ (if S.band = 0 then _ else _)
          simp only [hb, ↓reduceIte]
          have : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
          linarith
        have hlt : rMin δ < 1 / 2 := by
          have h16 : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
          change 1 / (2 * (refN δ : ℝ)) < 1 / 2
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      refine ⟨hb0, ?_⟩
      change (if S.band = 0 then _ else _) = 1 / (2 * (refN δ : ℝ)) at hbot
      simp only [hb0, ↓reduceIte] at hbot
      have h2 : (S.row : ℝ) = 2 := by
        have hne : (4 * (refN δ : ℝ)) ≠ 0 := by positivity
        have := congrArg (· * (4 * (refN δ : ℝ))) hbot
        field_simp [hne] at this; linarith
      exact_mod_cast h2
    have hy0 : (cellBoxCoords δ S z₀).2 = -1 := by
      rcases hzS with ⟨r, hr, θ, hθ, rfl⟩
      rw [norm_polar ((cellRBot_pos hV).le.trans hr.1)] at hnr
      rw [cellBoxCoords_polar_mem hV hr hθ]; dsimp only
      rw [hnr, ← hbot, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one (cellRBot_lt_cellRTop δ S)]
    have hcont : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).2) z₀ :=
      continuous_snd.continuousAt.comp (contDiffAt_cellBoxCoords hV hzS).continuousAt
    have hy_nhd : ∀ᶠ z in 𝓝 z₀, (cellBoxCoords δ S z).2 < -15 / 16 :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rw [hy0]; norm_num))
    filter_upwards [hy_nhd] with z hy hz
    exact cellEval_eq_core_of_inner_collar D hV (hxc S) hbr.1 hbr.2 hz hy.le
  · intro c _ hzT
    exfalso
    rcases hzT with ⟨r, hr, θ, _, rfl⟩
    have h1 := mem_closedBall_zero_iff.mp hz₀
    rw [norm_polar ((rTopGrid_pos D.maxLevel).le.trans hr.1)] at h1
    have h2 : 1 / 2 ≤ rTopGrid D.maxLevel := by
      rw [rTopGrid_eq]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (D.maxLevel + 1) :=
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (D.maxLevel + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow; linarith
    have h3 : rMin δ < 1 / 2 := by
      have h16 : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
      change 1 / (2 * (refN δ : ℝ)) < 1 / 2
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hr.1]

lemma polarWrap_eq_polarWrap_near {r₀ θ₀ a b : ℝ} (hr₀ : 0 < r₀)
    (ha : |θ₀ - a| < π / 2) (hb : |θ₀ - b| < π / 2) :
    ∀ᶠ z in 𝓝 (polar r₀ θ₀), polarWrap a (Complex.arg z) = polarWrap b (Complex.arg z) := by
  have hcont : ContinuousAt (boxCoords r₀ 1 θ₀ 1) (polar r₀ θ₀) :=
    (contDiffAt_boxCoords hr₀ (by simpa using Real.pi_pos)).continuousAt
  have hval : (boxCoords r₀ 1 θ₀ 1 (polar r₀ θ₀)).1 = 0 := by
    rw [boxCoords_polar hr₀ (by simpa using Real.pi_pos)]; simp
  have hne0 : polar r₀ θ₀ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr₀.le]; exact hr₀.ne'
  have hopen : IsOpen {p : ℝ × ℝ | |p.1| < π / 2} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hmem0 : boxCoords r₀ 1 θ₀ 1 (polar r₀ θ₀) ∈ {p : ℝ × ℝ | |p.1| < π / 2} := by
    change |(boxCoords r₀ 1 θ₀ 1 (polar r₀ θ₀)).1| < π / 2
    rw [hval, abs_zero]; positivity
  filter_upwards [isOpen_ne.mem_nhds hne0,
    hcont.preimage_mem_nhds (hopen.mem_nhds hmem0)] with z hzne hz
  have hclose : |polarWrap θ₀ (Complex.arg z) - θ₀| < π / 4 := by
    have h1 : |2 * (polarWrap θ₀ (Complex.arg z) - θ₀) / 1| < π / 2 := hz
    rw [div_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  set θ := polarWrap θ₀ (Complex.arg z)
  have hmod : ∃ k : ℤ, Complex.arg z = θ + (k : ℝ) * (2 * π) := by
    have hz_eq : polar ‖z‖ (Complex.arg z) = polar ‖z‖ θ := by
      have h1 : polar ‖z‖ (Complex.arg z) = z := by
        rw [polar_def]; exact Complex.norm_mul_exp_arg_mul_I z
      have h2 : cexp (((θ - θ₀ : ℝ) : ℂ) * I) = cexp (((Complex.arg z - θ₀ : ℝ) : ℂ) * I) := by
        dsimp only [θ]
        change cexp
          (((θ₀ + Complex.arg (cexp (((Complex.arg z - θ₀ : ℝ) : ℂ) * I)) - θ₀ : ℝ) : ℂ) * I) = _
        rw [add_sub_cancel_left]
        have hnorm : ‖cexp (((Complex.arg z - θ₀ : ℝ) : ℂ) * I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I _
        have h3 := Complex.norm_mul_exp_arg_mul_I (cexp (((Complex.arg z - θ₀ : ℝ) : ℂ) * I))
        rw [hnorm, Complex.ofReal_one, one_mul] at h3; exact h3
      have h3 : cexp ((θ : ℂ) * I) = cexp ((Complex.arg z : ℂ) * I) := by
        have hmul := congrArg (· * cexp ((θ₀ : ℂ) * I)) h2
        simp only [← Complex.exp_add] at hmul
        convert hmul using 2 <;> (push_cast; ring)
      rw [h1, polar_def, h3, ← polar_def, h1]
    exact ((polar_eq_polar_iff (norm_pos_iff.mpr hzne) (norm_pos_iff.mpr hzne)).mp hz_eq).2
  have hwrap_mod : ∀ c : ℝ, polarWrap c (Complex.arg z) = polarWrap c θ := fun c ↦ by
    rcases hmod with ⟨k, hk⟩
    rw [hk]
    change c + Complex.arg (cexp (((θ + (k : ℝ) * (2 * π) - c : ℝ) : ℂ) * I)) =
      c + Complex.arg (cexp (((θ - c : ℝ) : ℂ) * I))
    have hsplit : (((θ + (k : ℝ) * (2 * π) - c : ℝ) : ℂ) * I) =
        (((θ - c : ℝ) : ℂ) * I) + (k : ℂ) * (2 * π * I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hwrap_mod a, hwrap_mod b]
  have hta : |θ - a| < π := by
    have := abs_add_le (θ - θ₀) (θ₀ - a); rw [sub_add_sub_cancel] at this; linarith [Real.pi_pos]
  have htb : |θ - b| < π := by
    have := abs_add_le (θ - θ₀) (θ₀ - b); rw [sub_add_sub_cancel] at this; linarith [Real.pi_pos]
  rw [polarWrap_eq_self hta, polarWrap_eq_self htb]

lemma topStripEval_near_endpoint {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {c : ℕ} (hc : c < colCount δ D.maxLevel)
    {r₀ θ₀ : ℝ} (hr₀ : r₀ ∈ Icc (rTopGrid D.maxLevel) (1 + D.sigma))
    (hθ₀ : θ₀ = (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).left ∨
      θ₀ = (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).right) :
    ∀ᶠ z in 𝓝 (polar r₀ θ₀),
      z ∈ topStripSet δ D.maxLevel D.sigma c →
      topStripEval δ D.maxLevel D.inDom g₁ c z =
        if vLabel δ D.maxLevel D.inDom (polar (rTopGrid D.maxLevel) θ₀)
        then 1 else g₁ z := by
  set K₀ := D.maxLevel
  set S : RefCell := ⟨K₀, refN δ - 1, c⟩
  have hK : 1 ≤ K₀ := D.hmaxLevel
  have hrt : cellRTop δ S = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid hK
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₀.1
  have hθ_mem : θ₀ ∈ (cellAngInt δ S).toIcc := by
    rcases hθ₀ with rfl | rfl
    · exact ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩
    · exact ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩
  have hθ_lt : |θ₀ - cellθMid δ S| < π := by
    have hlen := (cellAngInt δ S).right_sub_left
    have hle : |θ₀ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
      rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ_mem.1, hθ_mem.2]
    linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
  have hcont : ContinuousAt (fun z ↦ ((cellBoxCoords δ S z).1 + 1) / 2) (polar r₀ θ₀) :=
    ((continuous_fst.add continuous_const).div_const 2).continuousAt.comp
      (contDiffAt_boxCoords hr₀_pos hθ_lt).continuousAt
  have hbc0 : cellBoxCoords δ S (polar r₀ θ₀) =
      (2 * (θ₀ - cellθMid δ S) / cellΔθ δ S, 2 * (r₀ - cellRMid δ S) / cellΔr δ S) :=
    boxCoords_polar hr₀_pos hθ_lt
  have hmid_mem : edgeMidT δ S ∈ topStripSet δ K₀ D.sigma c :=
    ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩,
      cellθMid δ S, ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩,
      by rw [edgeMidT_eq, hrt]⟩
  have hnz_of_mix : ∀ {z}, z ∈ topStripSet δ K₀ D.sigma c →
      vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left) ≠
      vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).right) →
      g₁ (edgeMidT δ S) ≠ 0 ∧ g₁ z ≠ 0 := fun {z} hzT hmix ↦
    ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_topStrip_mixed D hc hmix hmid_mem).1),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_topStrip_mixed D hc hmix hzT).1)⟩
  rcases hθ₀ with rfl | rfl
  · have hval : ((cellBoxCoords δ S (polar r₀ (cellAngInt δ S).left)).1 + 1) / 2 = 0 := by
      rw [hbc0]; dsimp only
      rw [cellθMid_eq, cellΔθ_eq, ← (cellAngInt δ S).right_sub_left,
        two_mul_sub_mid_div_eq_neg_one (cellAngInt δ S).left_lt_right]
      norm_num
    have hnhd : ∀ᶠ z in 𝓝 (polar r₀ (cellAngInt δ S).left),
        ((cellBoxCoords δ S z).1 + 1) / 2 < (1 / 4 : ℝ) :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rw [hval]; norm_num))
    filter_upwards [hnhd] with z ht hzT
    rw [topStripEval_eq]; dsimp only
    rw [hrt, ← cellBoxCoords_fst_add_one_div_two]
    exact edgeInterp_of_le_quarter _ _ ht.le fun hl1 hl2 ↦
      hnz_of_mix hzT (by rw [hl1, hl2]; decide)
  · have hval : ((cellBoxCoords δ S (polar r₀ (cellAngInt δ S).right)).1 + 1) / 2 = 1 := by
      rw [hbc0]; dsimp only
      rw [cellθMid_eq, cellΔθ_eq, ← (cellAngInt δ S).right_sub_left,
        two_mul_sub_mid_div_eq_one (cellAngInt δ S).left_lt_right]
      norm_num
    have hnhd : ∀ᶠ z in 𝓝 (polar r₀ (cellAngInt δ S).right),
        (3 / 4 : ℝ) < ((cellBoxCoords δ S z).1 + 1) / 2 :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hval]; norm_num))
    filter_upwards [hnhd] with z ht hzT
    rw [topStripEval_eq]; dsimp only
    rw [hrt, ← cellBoxCoords_fst_add_one_div_two]
    exact edgeInterp_of_three_quarters_le _ _ ht.le fun hl1 hl2 ↦
      hnz_of_mix hzT (by rw [hl1, hl2]; decide)

lemma rawSkeleton_local_above_grid {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma)) (hgt : rTopGrid D.maxLevel < ‖z₀‖) :
    (∃ b : Bool, rawSkeleton D xc =ᶠ[𝓝 z₀] fun z ↦ if b then 1 else g₁ z) ∨
    (∃ c < colCount δ D.maxLevel, z₀ ∈ topStripSet δ D.maxLevel D.sigma c ∧
      rawSkeleton D xc =ᶠ[𝓝 z₀] topStripEval δ D.maxLevel D.inDom g₁ c) := by
  set K₀ := D.maxLevel
  have hno_core : z₀ ∉ closedBall (0 : ℂ) (rMin δ) := by
    rw [mem_closedBall_zero_iff, not_le]
    have h1 : 1 / 2 ≤ rTopGrid K₀ := by
      rw [rTopGrid_eq]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) :=
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow]
    have h2 : rMin δ < 1 / 2 := by
      have h16 : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
      change 1 / (2 * (refN δ : ℝ)) < 1 / 2
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hno_cell : ∀ S, ValidCell δ K₀ S → z₀ ∉ cellSet δ S := fun S hV hzS ↦ by
    rcases hzS with ⟨r, hr, θ, _, rfl⟩
    rw [norm_polar ((cellRBot_pos hV).le.trans hr.1)] at hgt
    linarith [hr.2, cellRTop_le_rTopGrid hV]
  rcases mem_grid_cover D.hmaxLevel (ball_subset_closedBall hz₀) with
    h1 | ⟨S, hV, h2⟩ | ⟨c₀, hc₀, hzT₀⟩
  · exact absurd h1 hno_core
  · exact absurd h2 (hno_cell S hV)
  · rcases hzT₀ with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₀.1
    by_cases hend : θ₀ = (cellAngInt δ ⟨K₀, refN δ - 1, c₀⟩).left ∨
        θ₀ = (cellAngInt δ ⟨K₀, refN δ - 1, c₀⟩).right
    · left
      refine ⟨vLabel δ K₀ D.inDom (polar (rTopGrid K₀) θ₀), ?_⟩
      refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
        (fun h ↦ absurd h hno_core) (fun S hV h ↦ absurd h (hno_cell S hV)) ?_
      intro c hc hzT
      rcases hzT with ⟨r', hr', θ', hθ', hpol⟩
      have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
      obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
      have hv_eq : polar (rTopGrid K₀) θ' = polar (rTopGrid K₀) θ₀ := by
        rcases hmod with ⟨k, rfl⟩; exact (polar_add_int_mul_two_pi (rTopGrid K₀) θ' k).symm
      by_cases hceq : c = c₀
      · subst hceq
        have hθ'_eq : θ' = θ₀ := by
          rcases hmod with ⟨k, hk⟩
          have hlen := (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).right_sub_left
          have hle4 := cellΔθ_le_pi_div_4 δ ⟨K₀, refN δ - 1, c⟩
          rw [cellΔθ_eq] at hle4
          have hdiff : |θ₀ - θ'| ≤ π / 4 := by
            rw [abs_le]; constructor <;> linarith [hθ₀.1, hθ₀.2, hθ'.1, hθ'.2]
          have hk0 : k = 0 := by
            have h1 : |(k : ℝ)| * (2 * π) ≤ π / 4 := by
              have : (k : ℝ) * (2 * π) = θ₀ - θ' := by linarith
              rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, this]; exact hdiff
            have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
            have hkZ : |k| < 1 := by
              have : ((|k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
              exact_mod_cast this
            have := abs_lt.mp hkZ; omega
          simpa [hk0] using hk.symm
        subst hθ'_eq
        exact topStripEval_near_endpoint D hc hr₀ hend
      · have h2 := sameBand_diffCol_endpoints hc₀ hc (Ne.symm hceq) hθ₀ hθ' hmod
        have hend' : θ' = (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).left ∨
            θ' = (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).right := by
          rcases h2 with ⟨_, hL⟩ | ⟨_, hR⟩
          · exact Or.inl hL
          · exact Or.inr hR
        rw [hpol, ← hv_eq]
        exact topStripEval_near_endpoint D hc hr' hend'
    · right
      refine ⟨c₀, hc₀, ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩, ?_⟩
      refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
        (fun h ↦ absurd h hno_core) (fun S hV h ↦ absurd h (hno_cell S hV)) ?_
      intro c hc hzT
      by_cases hceq : c = c₀
      · subst hceq; exact Filter.Eventually.of_forall fun _ _ ↦ rfl
      · exfalso
        rcases hzT with ⟨r', hr', θ', hθ', hpol⟩
        have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
        obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
        rcases sameBand_diffCol_endpoints hc₀ hc (Ne.symm hceq) hθ₀ hθ' hmod with
          ⟨hR, _⟩ | ⟨hL, _⟩
        · exact hend (Or.inr hR)
        · exact hend (Or.inl hL)

lemma cellBoxCoords_fst_eq_iff {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {r θ : ℝ} (hr : r ∈ Icc (cellRBot δ S) (cellRTop δ S)) (hθ : θ ∈ (cellAngInt δ S).toIcc) :
    ((cellBoxCoords δ S (polar r θ)).1 = -1 ↔ θ = (cellAngInt δ S).left) ∧
    ((cellBoxCoords δ S (polar r θ)).1 = 1 ↔ θ = (cellAngInt δ S).right) ∧
    ((cellBoxCoords δ S (polar r θ)).1 = 0 ↔ θ = cellθMid δ S) := by
  rw [cellBoxCoords_polar_mem hV hr hθ]; dsimp only
  have hΔ := cellΔθ_pos δ S
  have hlen := (cellAngInt δ S).right_sub_left
  rw [cellΔθ_eq] at hΔ
  rw [cellθMid_eq, cellΔθ_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hΔ.ne']; constructor <;> intro h <;> linarith
  · rw [div_eq_iff hΔ.ne']; constructor <;> intro h <;> linarith
  · rw [div_eq_zero_iff]; simp only [hΔ.ne', or_false]; constructor <;> intro h <;> linarith

lemma cellBoxCoords_snd_eq_iff {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {r θ : ℝ} (hr : r ∈ Icc (cellRBot δ S) (cellRTop δ S)) (hθ : θ ∈ (cellAngInt δ S).toIcc) :
    ((cellBoxCoords δ S (polar r θ)).2 = -1 ↔ r = cellRBot δ S) ∧
    ((cellBoxCoords δ S (polar r θ)).2 = 1 ↔ r = cellRTop δ S) := by
  rw [cellBoxCoords_polar_mem hV hr hθ]; dsimp only
  have hΔ := cellΔr_pos δ S
  rw [cellΔr_eq] at hΔ
  rw [cellRMid_eq, cellΔr_eq]
  constructor
  · rw [div_eq_iff hΔ.ne']; constructor <;> intro h <;> linarith
  · rw [div_eq_iff hΔ.ne']; constructor <;> intro h <;> linarith

lemma cellEval_near_corner {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell} (hV : ValidCell δ D.maxLevel S)
    {r θ : ℝ} (hr : r ∈ Icc (cellRBot δ S) (cellRTop δ S)) (hθ : θ ∈ (cellAngInt δ S).toIcc)
    (hry : r = cellRBot δ S ∨ r = cellRTop δ S)
    (hθx : θ = (cellAngInt δ S).left ∨ θ = (cellAngInt δ S).right ∨
      (r = cellRTop δ S ∧ cellSplitTop δ D.maxLevel S = true ∧ θ = cellθMid δ S)) :
    ∀ᶠ z in 𝓝 (polar r θ), z ∈ cellSet δ S →
      cellEval δ D.maxLevel D.inDom g₁ xc S z =
        if vLabel δ D.maxLevel D.inDom (polar r θ) then 1 else g₁ z := by
  have hz₀ : polar r θ ∈ cellSet δ S := ⟨r, hr, θ, hθ, rfl⟩
  have hcont := (contDiffAt_cellBoxCoords hV hz₀).continuousAt
  have hcont1 : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).1) (polar r θ) :=
    continuous_fst.continuousAt.comp hcont
  have hcont2 : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).2) (polar r θ) :=
    continuous_snd.continuousAt.comp hcont
  have hx_iff := cellBoxCoords_fst_eq_iff hV hr hθ
  have hy_iff := cellBoxCoords_snd_eq_iff hV hr hθ
  rcases hθx with hL | hR | ⟨hT, hsp, hM⟩
  · have hx0 : (cellBoxCoords δ S (polar r θ)).1 = -1 := hx_iff.1.mpr hL
    have hx_nhd : ∀ᶠ z in 𝓝 (polar r θ), (cellBoxCoords δ S z).1 < -3 / 4 :=
      hcont1.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hx0]; norm_num))
    rcases hry with hB | hT
    · have hy0 : (cellBoxCoords δ S (polar r θ)).2 = -1 := hy_iff.1.mpr hB
      have hy_nhd : ∀ᶠ z in 𝓝 (polar r θ), (cellBoxCoords δ S z).2 < -15 / 16 :=
        hcont2.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hy0]; norm_num))
      filter_upwards [hx_nhd, hy_nhd] with z hx hy hz
      rw [hB, hL]; exact cellEval_eq_of_near_SW D hV (hxc S) hz (by linarith) hy.le
    · have hy0 : (cellBoxCoords δ S (polar r θ)).2 = 1 := hy_iff.2.mpr hT
      have hy_nhd : ∀ᶠ z in 𝓝 (polar r θ), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
        hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
      filter_upwards [hx_nhd, hy_nhd] with z hx hy hz
      rw [hT, hL]; exact cellEval_eq_of_near_NW D hV (hxc S) hz hx.le hy.le
  · have hx0 : (cellBoxCoords δ S (polar r θ)).1 = 1 := hx_iff.2.1.mpr hR
    have hx_nhd : ∀ᶠ z in 𝓝 (polar r θ), (3 / 4 : ℝ) < (cellBoxCoords δ S z).1 :=
      hcont1.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hx0]; norm_num))
    rcases hry with hB | hT
    · have hy0 : (cellBoxCoords δ S (polar r θ)).2 = -1 := hy_iff.1.mpr hB
      have hy_nhd : ∀ᶠ z in 𝓝 (polar r θ), (cellBoxCoords δ S z).2 < -15 / 16 :=
        hcont2.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hy0]; norm_num))
      filter_upwards [hx_nhd, hy_nhd] with z hx hy hz
      rw [hB, hR]; exact cellEval_eq_of_near_SE D hV (hxc S) hz (by linarith) hy.le
    · have hy0 : (cellBoxCoords δ S (polar r θ)).2 = 1 := hy_iff.2.mpr hT
      have hy_nhd : ∀ᶠ z in 𝓝 (polar r θ), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
        hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
      filter_upwards [hx_nhd, hy_nhd] with z hx hy hz
      rw [hT, hR]; exact cellEval_eq_of_near_NE D hV (hxc S) hz hx.le hy.le
  · have hx0 : (cellBoxCoords δ S (polar r θ)).1 = 0 := hx_iff.2.2.mpr hM
    have hy0 : (cellBoxCoords δ S (polar r θ)).2 = 1 := hy_iff.2.mpr hT
    have hx_nhd : ∀ᶠ z in 𝓝 (polar r θ), |(cellBoxCoords δ S z).1| < 1 / 4 :=
      (continuous_abs.continuousAt.comp hcont1).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by
          change |(cellBoxCoords δ S (polar r θ)).1| < _; rw [hx0, abs_zero]; norm_num))
    have hy_nhd : ∀ᶠ z in 𝓝 (polar r θ), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
      hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
    filter_upwards [hx_nhd, hy_nhd] with z hx hy hz
    rw [hT, hM]; exact cellEval_eq_of_near_TM D hV (hxc S) hsp hz hx.le hy.le

lemma colCount_eq_mul_Δθ (δ : ℝ) (S : RefCell) :
    (colCount δ S.band : ℝ) * cellΔθ δ S = 2 * π := by
  rw [cellΔθ_eq]
  change (colCount δ S.band : ℝ) * (2 * π / (2 : ℝ) ^ colExp δ S.band) = 2 * π
  have hcol : (colCount δ S.band : ℝ) = (2 : ℝ) ^ colExp δ S.band := by
    exact_mod_cast colCount_eq_two_pow δ S.band
  rw [hcol]; field_simp [(show (2 : ℝ) ^ colExp δ S.band ≠ 0 by positivity)]

lemma rawSkeleton_local_grid_vertex {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma)) (hncore : z₀ ∉ closedBall (0 : ℂ) (rMin δ))
    {S_hi : RefCell} (hV_hi : ValidCell δ D.maxLevel S_hi) (hz_hi : z₀ ∈ cellSet δ S_hi)
    (hmax : ∀ S, ValidCell δ D.maxLevel S → z₀ ∈ cellSet δ S → S.band ≤ S_hi.band)
    (hx_hi : |(cellBoxCoords δ S_hi z₀).1| = 1) (hy_hi : |(cellBoxCoords δ S_hi z₀).2| = 1) :
    rawSkeleton D xc =ᶠ[𝓝 z₀]
      fun z ↦ if vLabel δ D.maxLevel D.inDom z₀ then 1 else g₁ z := by
  set K₀ := D.maxLevel
  rcases hz_hi with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (cellRBot_pos hV_hi) hr₀.1
  have hθ₀_end : θ₀ = (cellAngInt δ S_hi).left ∨ θ₀ = (cellAngInt δ S_hi).right := by
    have hiff := cellBoxCoords_fst_eq_iff hV_hi hr₀ hθ₀
    rcases eq_or_eq_neg_of_abs_eq hx_hi with h1 | h1
    · exact Or.inr (hiff.2.1.mp h1)
    · exact Or.inl (hiff.1.mp h1)
  have hm₀ : ∃ m : ℤ, θ₀ = (m : ℝ) * cellΔθ δ S_hi := by
    rcases hθ₀_end with rfl | rfl
    · exact ⟨S_hi.col, rfl⟩
    · exact ⟨(S_hi.col : ℤ) + 1, rfl⟩
  obtain ⟨m₀, hm₀_eq⟩ := hm₀
  have hM_hi := colCount_eq_mul_Δθ δ S_hi
  refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
    (fun h ↦ absurd h hncore) ?_ ?_
  · intro S hV hzS
    rcases hzS with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (cellRBot_pos hV) hr'.1
    obtain ⟨rfl, k, hk⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    have hble : S.band ≤ S_hi.band := hmax S hV ⟨r₀, hr', θ', hθ', hpol⟩
    have hble1 : S_hi.band ≤ S.band + 1 := band_le_succ_of_inter hV hV_hi
      ⟨r₀, hr', θ', hθ', hpol⟩ ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
    have hry : r₀ = cellRBot δ S ∨ r₀ = cellRTop δ S := by
      have hy_abs : |(cellBoxCoords δ S (polar r₀ θ')).2| = 1 := by
        by_cases hbr : S.band = S_hi.band ∧ S.row = S_hi.row
        · have hbd : cellRBot δ S = cellRBot δ S_hi ∧ cellRTop δ S = cellRTop δ S_hi := by
            cases S; cases S_hi; dsimp only at hbr; rcases hbr with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          have hy_hi' := (cellBoxCoords_snd_eq_iff hV_hi hr₀ hθ₀)
          rcases eq_or_eq_neg_of_abs_eq hy_hi with h1 | h1
          · rw [(cellBoxCoords_snd_eq_iff hV hr' hθ').2.mpr ((hy_hi'.2.mp h1).trans hbd.2.symm)]
            norm_num
          · rw [(cellBoxCoords_snd_eq_iff hV hr' hθ').1.mpr ((hy_hi'.1.mp h1).trans hbd.1.symm)]
            norm_num
        · exact (radial_boundary_of_band_row_ne hV hV_hi hbr
            ⟨r₀, hr', θ', hθ', rfl⟩ ⟨r₀, hr₀, θ₀, hθ₀, hpol.symm⟩).1
      rcases eq_or_eq_neg_of_abs_eq hy_abs with h1 | h1
      · exact Or.inr ((cellBoxCoords_snd_eq_iff hV hr' hθ').2.mp h1)
      · exact Or.inl ((cellBoxCoords_snd_eq_iff hV hr' hθ').1.mp h1)
    have hΔpos := cellΔθ_pos δ S
    have hk_eq : (k : ℝ) * (2 * π) = (k : ℝ) * (colCount δ S_hi.band : ℝ) * cellΔθ δ S_hi := by
      rw [← hM_hi]; ring
    have hθx : θ' = (cellAngInt δ S).left ∨ θ' = (cellAngInt δ S).right ∨
        (r₀ = cellRTop δ S ∧ cellSplitTop δ K₀ S = true ∧ θ' = cellθMid δ S) := by
      by_cases hsame : colCount δ S.band = colCount δ S_hi.band
      · have hΔeq : cellΔθ δ S_hi = cellΔθ δ S := by
          have hM := colCount_eq_mul_Δθ δ S
          rw [hsame] at hM
          have hMpos : (0 : ℝ) < colCount δ S_hi.band := by
            have := cellΔθ_pos δ S_hi; nlinarith [Real.pi_pos]
          nlinarith
        set m' : ℤ := m₀ - k * (colCount δ S_hi.band : ℤ)
        have hθ'_eq : θ' = (m' : ℝ) * cellΔθ δ S := by
          dsimp only [m']; push_cast; rw [← hΔeq]; linarith
        have hlo : ((S.col : ℤ) : ℝ) * cellΔθ δ S ≤ (m' : ℝ) * cellΔθ δ S := by
          rw [← hθ'_eq]; exact hθ'.1
        have hhi : (m' : ℝ) * cellΔθ δ S ≤ (((S.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S := by
          rw [← hθ'_eq]; exact hθ'.2
        have hloZ : (S.col : ℤ) ≤ m' := by
          have : ((S.col : ℤ) : ℝ) ≤ (m' : ℝ) := le_of_mul_le_mul_right hlo hΔpos
          exact_mod_cast this
        have hhiZ : m' ≤ (S.col : ℤ) + 1 := by
          have : (m' : ℝ) ≤ (((S.col : ℤ) + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right hhi hΔpos
          exact_mod_cast this
        have hm_cases : m' = (S.col : ℤ) ∨ m' = (S.col : ℤ) + 1 := by omega
        rcases hm_cases with hm | hm
        · left; rw [hm] at hθ'_eq; exact hθ'_eq
        · right; left; rw [hm] at hθ'_eq; exact hθ'_eq
      · have hne_b : S.band ≠ S_hi.band := fun h ↦ hsame (by rw [h])
        have hb1 : 1 ≤ S.band ∧ S_hi.band = S.band + 1 := by
          by_cases hb0 : S.band = 0
          · exfalso; apply hsame; rw [hb0]
            have h1 : S_hi.band = 0 ∨ S_hi.band = 1 := by omega
            rcases h1 with h0 | h1
            · rw [h0]
            · rw [h1]; change 16 * refN δ = (if (1 : ℕ) = 0 then _ else _)
              simp only [Nat.one_ne_zero, ↓reduceIte]; norm_num
          · omega
        have hr_top : r₀ = cellRTop δ S :=
          le_antisymm hr'.2 ((cellRTop_le_cellRBot_of_lt hV hV_hi (Or.inl (by omega))).trans hr₀.1)
        have hrow_top : S.row = refN δ - 1 := by
          have hbS0 : S.band ≠ 0 := by omega
          have hbH0 : S_hi.band ≠ 0 := by omega
          have hbot_hi : 1 - 1 / (2 : ℝ) ^ (S.band + 1) ≤ cellRBot δ S_hi := by
            rw [← hb1.2]
            change _ ≤ (if S_hi.band = 0 then _ else _)
            simp only [hbH0, ↓reduceIte]
            have : 0 ≤ (S_hi.row : ℝ) / ((2 : ℝ) ^ (S_hi.band + 1) * (refN δ : ℝ)) := by positivity
            linarith
          have htop_S : cellRTop δ S =
              1 - 1 / (2 : ℝ) ^ S.band +
                ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
            change (if S.band = 0 then _ else _) = _; simp only [hbS0, ↓reduceIte]
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (S.band + 1) := by positivity
          have hpow : 1 / (2 : ℝ) ^ S.band - 1 / (2 : ℝ) ^ (S.band + 1) =
              1 / (2 : ℝ) ^ (S.band + 1) := by
            rw [pow_succ]; field_simp [(show (2 : ℝ) ^ S.band ≠ 0 by positivity)]; ring
          have hge : (refN δ : ℝ) ≤ ((S.row + 1 : ℕ) : ℝ) := by
            have h1 : 1 / (2 : ℝ) ^ (S.band + 1) ≤
                ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
              linarith [hr₀.1]
            rw [div_le_div_iff₀ h2 (by positivity)] at h1; nlinarith
          have hgeN : refN δ ≤ S.row + 1 := by exact_mod_cast hge
          have hrow_lt : S.row < refN δ := by
            have := hV.2.2; simp only [hbS0, ↓reduceIte] at this; exact this
          omega
        have hsp : cellSplitTop δ K₀ S = true :=
          cellSplitTop_eq_true_iff.mpr ⟨hb1.1, by have := hV_hi.1; omega, hrow_top⟩
        have hΔ2 : cellΔθ δ S = 2 * cellΔθ δ S_hi := by
          have hM := colCount_eq_mul_Δθ δ S
          have hcol2 : colCount δ S_hi.band = 2 * colCount δ S.band := by
            have hbS0 : S.band ≠ 0 := by omega
            rw [colCount_eq_two_pow, colCount_eq_two_pow]
            change 2 ^ (if S_hi.band = 0 then _ else _) = 2 * 2 ^ (if S.band = 0 then _ else _)
            simp only [hbS0, hb1.2, Nat.succ_ne_zero, ↓reduceIte,
              show S.band + 1 + 3 + refExp δ = (S.band + 3 + refExp δ) + 1 by omega, pow_succ']
          have hcol2R : (colCount δ S_hi.band : ℝ) = 2 * (colCount δ S.band : ℝ) := by
            exact_mod_cast hcol2
          rw [hcol2R] at hM_hi
          have hMpos : (0 : ℝ) < colCount δ S.band := by nlinarith [Real.pi_pos]
          nlinarith
        set m' : ℤ := m₀ - k * (colCount δ S_hi.band : ℤ)
        have hθ'_eq : θ' = (m' : ℝ) * cellΔθ δ S_hi := by
          dsimp only [m']; push_cast; linarith
        have hΔhi_pos := cellΔθ_pos δ S_hi
        have hlo : (2 * (S.col : ℤ) : ℝ) * cellΔθ δ S_hi ≤ (m' : ℝ) * cellΔθ δ S_hi := by
          rw [← hθ'_eq]; have h1 : ((S.col : ℤ) : ℝ) * cellΔθ δ S ≤ θ' := hθ'.1
          rw [hΔ2] at h1; linarith
        have hhi : (m' : ℝ) * cellΔθ δ S_hi ≤ (2 * (S.col : ℤ) + 2 : ℝ) * cellΔθ δ S_hi := by
          rw [← hθ'_eq]; have h1 : θ' ≤ (((S.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S := hθ'.2
          rw [hΔ2] at h1; push_cast at h1 ⊢; linarith
        have hloZ : 2 * (S.col : ℤ) ≤ m' := by
          have : ((2 * (S.col : ℤ) : ℤ) : ℝ) ≤ (m' : ℝ) := by
            push_cast; exact le_of_mul_le_mul_right hlo hΔhi_pos
          exact_mod_cast this
        have hhiZ : m' ≤ 2 * (S.col : ℤ) + 2 := by
          have : (m' : ℝ) ≤ ((2 * (S.col : ℤ) + 2 : ℤ) : ℝ) := by
            push_cast; exact le_of_mul_le_mul_right hhi hΔhi_pos
          exact_mod_cast this
        have hm_cases : m' = 2 * (S.col : ℤ) ∨ m' = 2 * (S.col : ℤ) + 1 ∨
            m' = 2 * (S.col : ℤ) + 2 := by omega
        rcases hm_cases with hm | hm | hm
        · left; change θ' = ((S.col : ℤ) : ℝ) * cellΔθ δ S
          rw [hm] at hθ'_eq; rw [hθ'_eq, hΔ2]; push_cast; ring
        · right; right; refine ⟨hr_top, hsp, ?_⟩
          rw [hm] at hθ'_eq
          rw [cellθMid_eq, hθ'_eq]; change _ = (((S.col : ℤ) : ℝ) * cellΔθ δ S +
            (((S.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S) / 2
          rw [hΔ2]; push_cast; ring
        · right; left; change θ' = (((S.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S
          rw [hm] at hθ'_eq; rw [hθ'_eq, hΔ2]; push_cast; ring
    rw [hpol]
    exact cellEval_near_corner D hxc hV hr' hθ' hry hθx
  · intro c hc hzT
    rcases hzT with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
    obtain ⟨rfl, k, hk⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    have hr_top : r₀ = rTopGrid K₀ := le_antisymm (hr₀.2.trans (cellRTop_le_rTopGrid hV_hi)) hr'.1
    have hbK : S_hi.band = K₀ := by
      by_contra hne
      have hlt : S_hi.band < K₀ := lt_of_le_of_ne hV_hi.1 hne
      have htop1 : cellRTop δ S_hi ≤ 1 - 1 / (2 : ℝ) ^ (S_hi.band + 1) := by
        by_cases hb0 : S_hi.band = 0
        · rw [hb0]; norm_num; exact cellRTop_le_half_of_band_zero hV_hi hb0
        · have hsub := cellSet_subset_parentCoarse hV_hi (by omega)
          have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S_hi))
            (hsub (edgeMidT_mem_cellSet δ S_hi))
          rw [mem_closedBall_zero_iff, edgeMidT_eq,
            norm_polar ((cellRBot_pos hV_hi).trans (cellRBot_lt_cellRTop δ S_hi)).le] at hnorm
          exact hnorm
      have hpow : (2 : ℝ) ^ (S_hi.band + 1) < (2 : ℝ) ^ (K₀ + 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) < 1 / (2 : ℝ) ^ (S_hi.band + 1) :=
        div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
      rw [rTopGrid_eq] at hr_top; linarith [hr₀.2]
    set S_c : RefCell := ⟨K₀, refN δ - 1, c⟩
    have hΔeq : cellΔθ δ S_hi = cellΔθ δ S_c := by
      have h1 := colCount_eq_mul_Δθ δ S_hi
      have h2 := colCount_eq_mul_Δθ δ S_c
      have hcc : colCount δ S_hi.band = colCount δ S_c.band := by rw [hbK]
      rw [hcc] at h1
      have hMpos : (0 : ℝ) < colCount δ S_c.band := by
        have := cellΔθ_pos δ S_c; nlinarith [Real.pi_pos]
      nlinarith
    have hk_eq : (k : ℝ) * (2 * π) = (k : ℝ) * (colCount δ S_hi.band : ℝ) * cellΔθ δ S_hi := by
      rw [← hM_hi]; ring
    set m' : ℤ := m₀ - k * (colCount δ S_hi.band : ℤ)
    have hθ'_eq : θ' = (m' : ℝ) * cellΔθ δ S_c := by
      dsimp only [m']; push_cast; rw [← hΔeq]; linarith
    have hΔpos := cellΔθ_pos δ S_c
    have hloZ : (c : ℤ) ≤ m' := by
      have h1 : ((c : ℤ) : ℝ) * cellΔθ δ S_c ≤ (m' : ℝ) * cellΔθ δ S_c := by
        rw [← hθ'_eq]; exact hθ'.1
      have : ((c : ℤ) : ℝ) ≤ (m' : ℝ) := le_of_mul_le_mul_right h1 hΔpos
      exact_mod_cast this
    have hhiZ : m' ≤ (c : ℤ) + 1 := by
      have h1 : (m' : ℝ) * cellΔθ δ S_c ≤ (((c : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S_c := by
        rw [← hθ'_eq]; exact hθ'.2
      have : (m' : ℝ) ≤ (((c : ℤ) + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right h1 hΔpos
      exact_mod_cast this
    have hend' : θ' = (cellAngInt δ S_c).left ∨ θ' = (cellAngInt δ S_c).right := by
      have : m' = (c : ℤ) ∨ m' = (c : ℤ) + 1 := by omega
      rcases this with hm | hm
      · left; rw [hm] at hθ'_eq; exact hθ'_eq
      · right; rw [hm] at hθ'_eq; exact hθ'_eq
    rw [hpol, show polar r₀ θ' = polar (rTopGrid K₀) θ' by rw [hr_top]]
    have hev := topStripEval_near_endpoint D hc hr' hend'
    simpa [hr_top] using hev

end Complex.WickSkeleton





