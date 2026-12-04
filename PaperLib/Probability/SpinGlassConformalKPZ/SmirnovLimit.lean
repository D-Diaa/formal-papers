/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularCrossing

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovHolomorphic

/-!
# Continuum Limit of Critical Triangular Percolation Crossings (Smirnov's Cardy Formula)

This module closes the proof of `ProbabilityTheory.smirnov_cardy_formula` by combining:
1. Boundary convergence `CardyChart.tendsto_smirnovHB_markEdge` (`SmirnovHolomorphic.lean`),
2. The discrete-to-continuum crossing bridge `CardyChart.smirnovHB_markEdge_eventually_le_shrunk`
   (`SmirnovBridge.lean`), yielding the shrunk-arc lower bound `x - η ≤ P_shrunk ≤ P_full`,
3. Exact exclusivity between full primary crossings and shrunk dual crossings (adapting the
   Poincaré–Miranda Voronoi interior push-in from `VoronoiCrossing.lean`), and
4. Reflection duality `(Ω, φ, x) ↦ (conj '' Ω, equilateralReflection ∘ φ ∘ conj, 1 - x)`,
   which turns the shrunk-arc lower bound for `1 - x` into the matching upper bound
   `P_full ≤ x + η`.

## Main declaration

* `ProbabilityTheory.smirnov_cardy_formula_proof`: complete proof under standard Lean axioms of
  Smirnov's Cardy
  formula in Carleson's equilateral normalization.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib.Probability

namespace ProbabilityTheory

private lemma sqrt3_pos_sl : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma isCompact_segment_sl (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

private lemma eventually_three_arm_small {R η : ℝ} (_hR : 0 < R) (hη : 0 < η) :
    ∃ r > 0, 3 * armConst * ((2 * r) / R) ^ armExp < η := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 3 * armConst * ((2 * t) / R) ^ armExp) 0 :=
    (continuous_const.mul ((Real.continuous_rpow_const armExp_pos.le).comp
      ((continuous_const.mul continuous_id).div_const R))).continuousAt
  have hval : 3 * armConst * ((2 * (0 : ℝ)) / R) ^ armExp = 0 := by
    rw [mul_zero, zero_div, Real.zero_rpow armExp_pos.ne', mul_zero]
  obtain ⟨r, hr, hmap⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hd : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  have hlt := hmap hd
  rw [hval, Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

/-! ### Section 1: Lower Bound via `smirnovHB` Convergence and the Crossing Bridge -/

/-- For every `η > 0`, there is a shrunk-arc parameter `ε ∈ (0, min x (1 - x) / 4)` such that the
shrunk-arc critical crossing probability is eventually at least `x - η` as `δ → 0+`. -/
private lemma eventually_le_triangularCrossingProb_shrunk
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε < min x (1 - x) / 4 ∧
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        x - η ≤ triangularCrossingProb Ω
          (closure Ω ∩ φ ⁻¹' shrunkBottomArc ε)
          (closure Ω ∩ φ ⁻¹' shrunkUpperLeftArc x ε)
          δ criticalTriangularSiteProb := by
  have hm_pos : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
  let S₀ : CardyChart :=
    ⟨Ω, hΩ, φ, hφ_diff, hφ_cont, hφ_bij, hφ_cl, x, hx, min x (1 - x) / 16,
      by positivity, by linarith⟩
  let K_U : Set ℂ := segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex
  let K_A : Set ℂ := segment ℝ (0 : ℂ) 1
  have h1x_mem : (((1 - x : ℝ) : ℂ) * equilateralTopVertex) ∈ closure equilateralTriangle :=
    segment_zero_top_subset_closure_equilateralTriangle
      ⟨x, 1 - x, hx.1.le, sub_nonneg.mpr hx.2.le, by ring, by simp [Complex.real_smul]⟩
  have hKU_cl : K_U ⊆ closure equilateralTriangle :=
    convex_equilateralTriangle.closure.segment_subset h1x_mem equilateralTopVertex_mem_closure
  have hKA_cl : K_A ⊆ closure equilateralTriangle :=
    segment_zero_one_subset_closure_equilateralTriangle
  have h0_cl : (0 : ℂ) ∈ closure equilateralTriangle := hKA_cl (left_mem_segment ℝ _ _)
  have h1_cl : (1 : ℂ) ∈ closure equilateralTriangle := hKA_cl (right_mem_segment ℝ _ _)
  have htop_cl : equilateralTopVertex ∈ closure equilateralTriangle :=
    equilateralTopVertex_mem_closure
  have h0_not_KU : (0 : ℂ) ∉ K_U := by
    rintro ⟨a, b, ha, hb, hab, heq⟩
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      zero_im, im_equilateralTopVertex] at him
    have hpos : 0 < a * (1 - x) + b := by nlinarith [hx.1, hx.2]
    nlinarith [sqrt3_pos_sl]
  have h1_not_KU : (1 : ℂ) ∉ K_U := by
    rintro ⟨a, b, ha, hb, hab, heq⟩
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      one_im, im_equilateralTopVertex] at him
    have hpos : 0 < a * (1 - x) + b := by nlinarith [hx.1, hx.2]
    nlinarith [sqrt3_pos_sl]
  have htop_not_KA : equilateralTopVertex ∉ K_A := by
    rintro ⟨a, b, _, _, _, heq⟩
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, smul_zero, zero_add, mul_im, ofReal_re, ofReal_im, one_re,
      one_im, mul_zero, zero_mul, add_zero, im_equilateralTopVertex] at him
    linarith [sqrt3_pos_sl]
  have hinj_img : ∀ {K : Set ℂ} {p : ℂ}, K ⊆ closure equilateralTriangle →
      p ∈ closure equilateralTriangle → p ∉ K → S₀.φInv p ∉ S₀.φInv '' K := by
    rintro K p hK hp hpK ⟨w, hw, heq⟩
    have h1 := congrArg S₀.φ heq
    rw [S₀.φ_φInv (hK hw), S₀.φ_φInv hp] at h1
    exact hpK (h1 ▸ hw)
  have hKU_img_cpt : IsCompact (S₀.φInv '' K_U) :=
    (isCompact_segment_sl _ _).image_of_continuousOn (S₀.continuousOn_φInv.mono hKU_cl)
  have hKA_img_cpt : IsCompact (S₀.φInv '' K_A) :=
    (isCompact_segment_sl _ _).image_of_continuousOn (S₀.continuousOn_φInv.mono hKA_cl)
  have hKU_ne : (S₀.φInv '' K_U).Nonempty := ⟨_, ⟨_, left_mem_segment ℝ _ _, rfl⟩⟩
  have hKA_ne : (S₀.φInv '' K_A).Nonempty := ⟨_, ⟨_, left_mem_segment ℝ _ _, rfl⟩⟩
  have hd0 : 0 < infDist (S₀.φInv 0) (S₀.φInv '' K_U) :=
    (hKU_img_cpt.isClosed.notMem_iff_infDist_pos hKU_ne).mp (hinj_img hKU_cl h0_cl h0_not_KU)
  have hd1 : 0 < infDist (S₀.φInv 1) (S₀.φInv '' K_U) :=
    (hKU_img_cpt.isClosed.notMem_iff_infDist_pos hKU_ne).mp (hinj_img hKU_cl h1_cl h1_not_KU)
  have hd2 : 0 < infDist (S₀.φInv equilateralTopVertex) (S₀.φInv '' K_A) :=
    (hKA_img_cpt.isClosed.notMem_iff_infDist_pos hKA_ne).mp (hinj_img hKA_cl htop_cl htop_not_KA)
  set R_arc : ℝ := min (infDist (S₀.φInv 0) (S₀.φInv '' K_U))
    (min (infDist (S₀.φInv 1) (S₀.φInv '' K_U))
      (infDist (S₀.φInv equilateralTopVertex) (S₀.φInv '' K_A))) / 2
  have hR_arc : 0 < R_arc := by positivity
  obtain ⟨r_tip, hr_tip, harm⟩ := eventually_three_arm_small hR_arc
    (div_pos hη (by norm_num : (0 : ℝ) < 3))
  have huc : UniformContinuousOn S₀.φInv (closure equilateralTriangle) :=
    isJordanDomain_equilateralTriangle.isCompact_closure.uniformContinuousOn_of_continuous
      S₀.continuousOn_φInv
  obtain ⟨ρ_uc, hρ_uc, huc_map⟩ := Metric.uniformContinuousOn_iff.mp huc r_tip hr_tip
  set ε : ℝ := min (min (min x (1 - x) / 16) (η / 12)) (ρ_uc / 6)
  have hε0 : 0 < ε := by positivity
  have hε_le_16 : ε ≤ min x (1 - x) / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_η : ε ≤ η / 12 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_ρ : ε ≤ ρ_uc / 6 := min_le_right _ _
  have hε1_8 : ε < min x (1 - x) / 8 := by linarith
  have hε1_4 : ε < min x (1 - x) / 4 := by linarith
  have h3ε_lt_η : 3 * ε < η / 3 := by linarith
  have h3ε_lt_ρ : 3 * ε < ρ_uc := by linarith
  let S : CardyChart := ⟨Ω, hΩ, φ, hφ_diff, hφ_cont, hφ_bij, hφ_cl, x, hx, ε, hε0, hε1_8⟩
  have hφInv_eq : ∀ w ∈ closure equilateralTriangle, S.φInv w = S₀.φInv w := fun w hw ↦
    hφ_cl.injOn (S.φInv_mem_closure hw) (S₀.φInv_mem_closure hw)
      ((S.φ_φInv hw).trans (S₀.φ_φInv hw).symm)
  have hεx : ε < x / 8 := S.hε_lt_x_div_8
  have h3ε_lt_1 : 3 * ε < 1 := by linarith [hx.2]
  have htip0 : ∀ t ∈ Icc (0 : ℝ) (3 * S.ε), dist (S.φInv (t : ℂ)) (S.φInv 0) < r_tip := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.trans h3ε_lt_1.le
    have htcl : (t : ℂ) ∈ closure equilateralTriangle :=
      hKA_cl ⟨1 - t, t, sub_nonneg.mpr ht1, ht.1, by ring, by simp [Complex.real_smul]⟩
    rw [hφInv_eq _ htcl, hφInv_eq _ h0_cl]
    apply huc_map _ htcl _ h0_cl
    rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 h3ε_lt_ρ
  have htip1 : ∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ), dist (S.φInv (t : ℂ)) (S.φInv 1) < r_tip := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1, h3ε_lt_1]
    have htcl : (t : ℂ) ∈ closure equilateralTriangle :=
      hKA_cl ⟨1 - t, t, sub_nonneg.mpr ht.2, ht0, by ring, by simp [Complex.real_smul]⟩
    rw [hφInv_eq _ htcl, hφInv_eq _ h1_cl]
    apply huc_map _ htcl _ h1_cl
    rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  have htip2 : ∀ t ∈ Icc (1 - 3 * S.ε) (1 : ℝ),
      dist (S.φInv ((t : ℂ) * equilateralTopVertex)) (S.φInv equilateralTopVertex) < r_tip := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1, h3ε_lt_1]
    have htcl : (t : ℂ) * equilateralTopVertex ∈ closure equilateralTriangle :=
      segment_zero_top_subset_closure_equilateralTriangle
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht0, by ring, by simp [Complex.real_smul]⟩
    rw [hφInv_eq _ htcl, hφInv_eq _ htop_cl]
    apply huc_map _ htcl _ htop_cl
    rw [Complex.dist_eq,
      show (t : ℂ) * equilateralTopVertex - equilateralTopVertex =
        ((t - 1 : ℝ) : ℂ) * equilateralTopVertex by push_cast; ring,
      norm_mul, norm_equilateralTopVertex, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  have hmark_mem_KU : markPt (1 - S.x + 3 * S.ε) ∈ K_U := by
    have hdiv_le : 3 * ε / x ≤ 1 := (div_le_one hx.1).mpr (by linarith)
    refine ⟨1 - 3 * ε / x, 3 * ε / x, sub_nonneg.mpr hdiv_le, div_nonneg (by positivity) hx.1.le,
      sub_add_cancel _ _, ?_⟩
    rw [markPt_def (1 - S.x + 3 * S.ε)]
    simp only [Complex.real_smul]
    push_cast
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    field_simp [hxne]
    ring
  have hmark_sub_KU : segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex ⊆ K_U :=
    (convex_segment _ _).segment_subset hmark_mem_KU (right_mem_segment ℝ _ _)
  have h2R : 2 * R_arc = min (infDist (S₀.φInv 0) (S₀.φInv '' K_U))
      (min (infDist (S₀.φInv 1) (S₀.φInv '' K_U))
        (infDist (S₀.φInv equilateralTopVertex) (S₀.φInv '' K_A))) := by
    dsimp only [R_arc]; ring
  have hfar0 : ∀ w ∈ segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex,
      R_arc < dist (S.φInv w) (S.φInv 0) := by
    intro w hw
    have hwU : w ∈ K_U := hmark_sub_KU hw
    rw [hφInv_eq _ (hKU_cl hwU), hφInv_eq _ h0_cl, dist_comm]
    have hinf : infDist (S₀.φInv 0) (S₀.φInv '' K_U) ≤ dist (S₀.φInv 0) (S₀.φInv w) :=
      Metric.infDist_le_dist_of_mem ⟨w, hwU, rfl⟩
    have hle : 2 * R_arc ≤ infDist (S₀.φInv 0) (S₀.φInv '' K_U) := by
      rw [h2R]; exact min_le_left _ _
    linarith
  have hfar1 : ∀ w ∈ segment ℝ (markPt (1 - S.x + 3 * S.ε)) equilateralTopVertex,
      R_arc < dist (S.φInv w) (S.φInv 1) := by
    intro w hw
    have hwU : w ∈ K_U := hmark_sub_KU hw
    rw [hφInv_eq _ (hKU_cl hwU), hφInv_eq _ h1_cl, dist_comm]
    have hinf : infDist (S₀.φInv 1) (S₀.φInv '' K_U) ≤ dist (S₀.φInv 1) (S₀.φInv w) :=
      Metric.infDist_le_dist_of_mem ⟨w, hwU, rfl⟩
    have hle : 2 * R_arc ≤ infDist (S₀.φInv 1) (S₀.φInv '' K_U) := by
      rw [h2R]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hfar2 : ∀ w ∈ segment ℝ (0 : ℂ) 1,
      R_arc < dist (S.φInv w) (S.φInv equilateralTopVertex) := by
    intro w hw
    rw [hφInv_eq _ (hKA_cl hw), hφInv_eq _ htop_cl, dist_comm]
    have hinf : infDist (S₀.φInv equilateralTopVertex) (S₀.φInv '' K_A) ≤
        dist (S₀.φInv equilateralTopVertex) (S₀.φInv w) :=
      Metric.infDist_le_dist_of_mem ⟨w, hw, rfl⟩
    have hle : 2 * R_arc ≤ infDist (S₀.φInv equilateralTopVertex) (S₀.φInv '' K_A) := by
      rw [h2R]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨ε, hε0, hε1_4, ?_⟩
  filter_upwards [self_mem_nhdsWithin, S.eventually_idx1_lt_idx2,
    S.smirnovHB_markEdge_eventually_le_shrunk hr_tip hR_arc htip0 htip1 htip2 hfar0 hfar1 hfar2,
    (Metric.tendsto_nhds.mp S.tendsto_smirnovHB_markEdge) (η / 3) (by positivity),
    Ioo_mem_nhdsGT (div_pos hr_tip (by norm_num : (0 : ℝ) < 4))]
    with δ hδ h12 hbridge hlim hδ4
  have hbr := hbridge h12
  have harm_δ : 3 * armConst * ((r_tip + 4 * δ) / R_arc) ^ armExp < η / 3 := by
    have hdiv : (r_tip + 4 * δ) / R_arc ≤ (2 * r_tip) / R_arc :=
      div_le_div_of_nonneg_right (by linarith [hδ4.2]) hR_arc.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (by linarith [hδ4.1]) hR_arc.le) hdiv armExp_pos.le)
      (mul_nonneg (by norm_num) armConst_pos.le)) harm
  rw [Real.dist_eq, abs_lt] at hlim
  change smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
      (PaperLib.Probability.CardyChart.markEdge S (1 - S.x + 3 * S.ε) δ).1 ≤
    triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' shrunkBottomArc ε)
      (closure Ω ∩ φ ⁻¹' shrunkUpperLeftArc x ε) δ criticalTriangularSiteProb +
    3 * armConst * ((r_tip + 4 * δ) / R_arc) ^ armExp at hbr
  linarith [hlim.1]

/-- Full-arc asymptotic lower bound: for every `η > 0`, eventually `x - η ≤ P_full(δ)`. -/
private lemma eventually_le_triangularCrossingProb
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      x - η ≤ triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex)
        δ criticalTriangularSiteProb := by
  obtain ⟨ε, hε0, hε1, hshrunk⟩ :=
    eventually_le_triangularCrossingProb_shrunk hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx hη
  have hsides := shrunkArcs_subset_sides hx hε0 hε1
  exact hshrunk.mono fun δ hδ ↦ hδ.trans (triangularCrossingProb_mono_arcs subset_rfl
    (inter_subset_inter_right _ (preimage_mono hsides.1))
    (inter_subset_inter_right _ (preimage_mono hsides.2.1))
    δ criticalTriangularSiteProb)

/-! ### Section 2: Full-Primary vs. Shrunk-Dual Exclusivity and Upper Bound -/

/-- The full primary arcs `[0, 1] ∪ [(1 - x) τ, τ]` are disjoint from the shrunk dual arcs
`shrunkRightArc ε ∪ shrunkLowerLeftArc x ε`. -/
private lemma disjoint_full_shrunkArcs {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4) :
    Disjoint
      (segment ℝ (0 : ℂ) 1 ∪
        segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex)
      (shrunkRightArc ε ∪ shrunkLowerLeftArc x ε) := by
  have hεx : ε < x / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_left _ _)
  have hε1x : ε < (1 - x) / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_right _ _)
  have hs3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  rw [Set.disjoint_left]
  rintro z (hB | hUL) (hR | hLL)
  · rw [shrunkRightArc_def] at hR
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hB
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hR
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, smul_zero, zero_add, add_im, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, sub_im, one_re, one_im, mul_zero, im_equilateralTopVertex] at him
    have hmul : (c * ε + d * (1 - ε)) * (Real.sqrt 3 / 2) = 0 := by linarith
    have hzero : c * ε + d * (1 - ε) = 0 := (mul_eq_zero.mp hmul).resolve_right hs3.ne'
    nlinarith
  · rw [shrunkLowerLeftArc_def] at hLL
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hB
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hLL
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, smul_zero, zero_add, add_im, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, one_re, one_im, mul_zero, im_equilateralTopVertex] at him
    have hmul : (c * ε + d * (1 - x - ε)) * (Real.sqrt 3 / 2) = 0 := by linarith
    have hzero : c * ε + d * (1 - x - ε) = 0 := (mul_eq_zero.mp hmul).resolve_right hs3.ne'
    nlinarith
  · rw [shrunkRightArc_def] at hR
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hUL
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hR
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero, sub_re, sub_im, one_re, one_im,
      re_equilateralTopVertex, im_equilateralTopVertex] at hre him
    have h2 : a * (1 - x) + b = c * ε + d * (1 - ε) :=
      mul_right_cancel₀ hs3.ne' (by linarith)
    nlinarith
  · rw [shrunkLowerLeftArc_def] at hLL
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hUL
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hLL
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      im_equilateralTopVertex] at him
    have h2 : a * (1 - x) + b = c * ε + d * (1 - x - ε) :=
      mul_right_cancel₀ hs3.ne' (by linarith)
    nlinarith

/-- An open crossing between the full primary arcs and a closed crossing between the shrunk
complementary arcs are mutually exclusive for every `δ > 0`. -/
private lemma disjoint_full_shrunk_triangularCrossingEvent
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : BijOn φ Ω equilateralTriangle)
    (hφ_cl : BijOn φ (closure Ω) (closure equilateralTriangle))
    {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4)
    {δ : ℝ} (hδ : 0 < δ) :
    Disjoint
      (triangularCrossingEvent Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ)
      (flipConfig ⁻¹' triangularCrossingEvent Ω
        (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ) := by
  rw [Set.disjoint_left]
  intro σ hσ1 hσ2
  obtain ⟨γ₁, hγ₁c, hγ₁0, hγ₁1, hγ₁m⟩ := hσ1
  obtain ⟨γ₂, hγ₂c, hγ₂0, hγ₂1, hγ₂m⟩ := hσ2
  have hB : Bornology.IsBounded (thickening (δ / 10) (closure Ω)) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
      hΩ.isCompact_closure.isBounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨R + δ / 10 + 1, fun z hz ↦ ?_⟩
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
    have hyR : dist y 0 ≤ R := hR hy
    have htri : dist z 0 ≤ dist z y + dist y 0 := dist_triangle _ _ _
    simp only [Metric.mem_closedBall]; linarith
  have hFfin : {v : ℤ × ℤ | (triangularVoronoiCell δ v ∩
      thickening (δ / 10) (closure Ω)).Nonempty}.Finite :=
    finite_triangularVoronoiCell_inter_of_isBounded hδ hB
  let F : Finset (ℤ × ℤ) := hFfin.toFinset
  have hF_cov : ∀ z ∈ closure Ω, ∀ v : ℤ × ℤ,
      infDist z (triangularVoronoiCell δ v) < δ / 10 → v ∈ F := by
    intro z hz v hv
    obtain ⟨y, hy, hzy⟩ := (Metric.infDist_lt_iff ⟨(δ : ℂ) * triangularEmbed v, by simp⟩).mp hv
    exact hFfin.mem_toFinset.mpr ⟨y, hy, Metric.mem_thickening_iff.mpr ⟨z, hz, by rwa [dist_comm]⟩⟩
  let step : ℝ → ℝ := fun t ↦ min (1 / 100) (infDist (γ₁ t) Ωᶜ / (4 * δ))
  let γ₁' : ℝ → ℂ := fun t ↦
    if t ∈ Ioo (0 : ℝ) 1 then
      ((1 - step t : ℝ) : ℂ) * γ₁ t + (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t)
    else γ₁ t
  have hγ₁_cl : MapsTo γ₁ (Icc 0 1) (closure Ω) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hγ₁0.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hγ₁1.1
    exact subset_closure (hγ₁m t ⟨ht0, ht1⟩).1
  have hγ₂_cl : MapsTo γ₂ (Icc 0 1) (closure Ω) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hγ₂0.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hγ₂1.1
    exact subset_closure (hγ₂m t ⟨ht0, ht1⟩).1
  have hstep_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < step t ∧ step t ≤ 1 / 100 := by
    intro t ht
    have hΩne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ.ne_univ
    have hinf_pos : 0 < infDist (γ₁ t) Ωᶜ :=
      (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩne).mp
        (not_not_intro (hγ₁m t ht).1)
    exact ⟨lt_min (by norm_num) (div_pos hinf_pos (by positivity)), min_le_left _ _⟩
  have hγ₁'_in : ∀ t ∈ Ioo (0 : ℝ) 1,
      γ₁' t ∈ Ω ∧ γ₁' t ∉ triangularOpenRegion δ (flipConfig σ) := by
    intro t ht
    obtain ⟨hs0, hs1⟩ := hstep_pos t ht
    have hpush := voronoiPushIn_mem_compl_flip hδ
      (hF_cov (γ₁ t) (subset_closure (hγ₁m t ht).1)) (hγ₁m t ht).2 hs0 hs1
    simp only [γ₁', ht, ↓reduceIte]
    refine ⟨?_, hpush.2⟩
    have hdist_le : dist (γ₁' t) (γ₁ t) < infDist (γ₁ t) Ωᶜ := by
      have hΩne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ.ne_univ
      have hinf_pos : 0 < infDist (γ₁ t) Ωᶜ :=
        (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩne).mp
          (not_not_intro (hγ₁m t ht).1)
      have hd : dist (((1 - step t : ℝ) : ℂ) * γ₁ t +
          (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t)) (γ₁ t) ≤ 2 * step t * δ := by
        rw [Complex.dist_eq, show ((1 - step t : ℝ) : ℂ) * γ₁ t +
            (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t) - γ₁ t =
            (step t : ℂ) * (voronoiPushTarget F δ σ (γ₁ t) - γ₁ t) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        nlinarith [hpush.1]
      have hsle : step t ≤ infDist (γ₁ t) Ωᶜ / (4 * δ) := min_le_right _ _
      simp only [γ₁', ht, ↓reduceIte]
      have hmul : 2 * step t * δ ≤ infDist (γ₁ t) Ωᶜ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsle (by positivity : (0 : ℝ) ≤ 2 * δ)
        have h2 : 2 * δ * (infDist (γ₁ t) Ωᶜ / (4 * δ)) = infDist (γ₁ t) Ωᶜ / 2 := by
          field_simp [hδ.ne']; ring
        linarith
      linarith
    by_contra hnot
    have hle := Metric.infDist_le_dist_of_mem (x := γ₁ t) (s := Ωᶜ) hnot
    simp only [γ₁', ht, ↓reduceIte] at hdist_le
    rw [dist_comm] at hdist_le
    linarith
  have hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1) := by
    intro t ht
    by_cases ht_in : t ∈ Ioo (0 : ℝ) 1
    · have hW_cont : Continuous (fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
          voronoiPushWeight δ v z) := by
        refine Finset.induction_on (F.filter (fun v ↦ σ v = true))
          (by simpa using continuous_const) (fun a s ha ih ↦ ?_)
        simp_rw [Finset.sum_insert ha]
        exact (continuous_voronoiPushWeight δ a).add ih
      have hW_pos : 0 < ∑ v ∈ F.filter (fun v ↦ σ v = true),
          voronoiPushWeight δ v (γ₁ t) := by
        obtain ⟨v₀, hv₀, hzv₀⟩ := mem_triangularOpenRegion.mp (hγ₁m t ht_in).2
        have hv₀_S : v₀ ∈ F.filter (fun v ↦ σ v = true) :=
          Finset.mem_filter.mpr ⟨hF_cov _ (subset_closure (hγ₁m t ht_in).1) v₀
            (by rw [Metric.infDist_zero_of_mem hzv₀]; positivity), hv₀⟩
        have hge : δ / 10 ≤ ∑ v ∈ F.filter (fun v ↦ σ v = true),
            voronoiPushWeight δ v (γ₁ t) := by
          calc δ / 10 = voronoiPushWeight δ v₀ (γ₁ t) := by
                rw [voronoiPushWeight_def, Metric.infDist_zero_of_mem hzv₀, sub_zero,
                  max_eq_right (by positivity)]
            _ ≤ _ := Finset.single_le_sum (f := fun v ↦ voronoiPushWeight δ v (γ₁ t))
                  (fun v _ ↦ le_max_left 0 _) hv₀_S
        linarith
      let num : ℂ → ℂ := fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
        ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v)
      have hnum_cont : Continuous num := by
        change Continuous (fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
          ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v))
        refine Finset.induction_on (F.filter (fun v ↦ σ v = true))
          (by simpa using continuous_const) (fun a s ha ih ↦ ?_)
        simp_rw [Finset.sum_insert ha]
        exact ((Complex.continuous_ofReal.comp (continuous_voronoiPushWeight δ a)).mul
          continuous_const).add ih
      have hW_ev : ∀ᶠ s in 𝓝[Icc 0 1] t,
          s ∈ Ioo (0 : ℝ) 1 ∧
          0 < ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s) := by
        have h1 : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ Ioo (0 : ℝ) 1 :=
          nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht_in)
        have h2 : ∀ᶠ s in 𝓝[Icc 0 1] t,
            0 < ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s) :=
          (hW_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht)).eventually
            (isOpen_lt continuous_const continuous_id |>.mem_nhds hW_pos)
        exact h1.and h2
      have hstep_c : ContinuousWithinAt step (Icc 0 1) t :=
        continuous_const.continuousWithinAt.min
          (((Metric.continuous_infDist_pt Ωᶜ).continuousAt.comp_continuousWithinAt
            (hγ₁c t ht)).div_const _)
      have htarget_c : ContinuousWithinAt (fun s ↦ voronoiPushTarget F δ σ (γ₁ s))
          (Icc 0 1) t := by
        have hform : ContinuousWithinAt (fun s ↦
            (((∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s))⁻¹ : ℝ) : ℂ) *
              num (γ₁ s)) (Icc 0 1) t :=
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hW_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht)).inv₀ hW_pos.ne')).mul
            (hnum_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht))
        refine hform.congr_of_eventuallyEq (hW_ev.mono fun s hs ↦ ?_) ?_
        · dsimp only; rw [voronoiPushTarget_def]; simp only [hs.2.ne', ↓reduceIte]; rfl
        · rw [voronoiPushTarget_def]; simp only [hW_pos.ne', ↓reduceIte]; rfl
      have hcomb : ContinuousWithinAt (fun s ↦
          ((1 - step s : ℝ) : ℂ) * γ₁ s + (step s : ℂ) * voronoiPushTarget F δ σ (γ₁ s))
          (Icc 0 1) t :=
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.sub hstep_c)).mul (hγ₁c t ht)).add
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hstep_c).mul htarget_c)
      exact hcomb.congr_of_eventuallyEq
        (hW_ev.mono fun s hs ↦ by simp only [γ₁', hs.1, ↓reduceIte])
        (by simp only [γ₁', ht_in, ↓reduceIte])
    · have hnotΩ : γ₁ t ∉ Ω := by
        have hφ_not : φ (γ₁ t) ∉ equilateralTriangle := by
          rcases (show t = 0 ∨ t = 1 by
            have h1 := ht.1; have h2 := ht.2
            simp only [mem_Ioo, not_and_or, not_lt] at ht_in
            rcases ht_in with h | h
            · exact Or.inl (le_antisymm h h1)
            · exact Or.inr (le_antisymm h2 h)) with rfl | rfl
          · obtain ⟨a, b, ha, hb, hab, heq⟩ := hγ₁0.2
            intro hm; have him := hm.1
            rw [← heq] at him; simp [Complex.real_smul] at him
          · obtain ⟨a, b, ha, hb, hab, heq⟩ := hγ₁1.2
            intro hm; have h2 := hm.2.1
            rw [← heq] at h2
            simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
              zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
              im_equilateralTopVertex] at h2
            have hdiv : (a * ((1 - x) * (Real.sqrt 3 / 2)) + b * (Real.sqrt 3 / 2)) /
                Real.sqrt 3 = (a * (1 - x) + b) / 2 := by
              field_simp [sqrt3_pos_sl.ne']
            linarith
        exact fun hmem ↦ hφ_not (hφ_bij.mapsTo hmem)
      have hstep_0 : step t = 0 := by
        have hinf0 : infDist (γ₁ t) Ωᶜ = 0 := Metric.infDist_zero_of_mem hnotΩ
        simp only [step, hinf0, zero_div, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      have hstep_tend : Tendsto step (𝓝[Icc 0 1] t) (𝓝 0) := by
        have hc : ContinuousWithinAt step (Icc 0 1) t :=
          continuous_const.continuousWithinAt.min
            (((Metric.continuous_infDist_pt Ωᶜ).continuousAt.comp_continuousWithinAt
              (hγ₁c t ht)).div_const _)
        simpa [ContinuousWithinAt, hstep_0] using hc
      have hdist_le : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ₁' s) (γ₁ s) ≤ 2 * δ * step s := by
        intro s _
        by_cases hs : s ∈ Ioo (0 : ℝ) 1
        · obtain ⟨hs0, hs1⟩ := hstep_pos s hs
          have hpush := voronoiPushIn_mem_compl_flip hδ
            (hF_cov (γ₁ s) (subset_closure (hγ₁m s hs).1)) (hγ₁m s hs).2 hs0 hs1
          simp only [γ₁', hs, ↓reduceIte, Complex.dist_eq,
            show ((1 - step s : ℝ) : ℂ) * γ₁ s +
              (step s : ℂ) * voronoiPushTarget F δ σ (γ₁ s) - γ₁ s =
              (step s : ℂ) * (voronoiPushTarget F δ σ (γ₁ s) - γ₁ s) by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          nlinarith [hpush.1]
        · simp only [γ₁', hs, ↓reduceIte, dist_self]
          have hnonneg : 0 ≤ step s := le_min (by norm_num)
            (div_nonneg Metric.infDist_nonneg (by positivity))
          positivity
      rw [ContinuousWithinAt, show γ₁' t = γ₁ t by simp only [γ₁', ht_in, ↓reduceIte]]
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp (hγ₁c t ht)) (r / 2) (half_pos hr)
      have h2 := (Metric.tendsto_nhds.mp hstep_tend) (r / (4 * δ)) (div_pos hr (by positivity))
      filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs_mem
      have h3 := hdist_le s hs_mem
      rw [Real.dist_eq, sub_zero] at hs2
      have hstep_s_le : step s < r / (4 * δ) := (le_abs_self _).trans_lt hs2
      have hmul : 2 * δ * step s < r / 2 := by
        have hlt := mul_lt_mul_of_pos_left hstep_s_le (by positivity : (0 : ℝ) < 2 * δ)
        have heq : 2 * δ * (r / (4 * δ)) = r / 2 := by field_simp [hδ.ne']; ring
        linarith
      calc dist (γ₁' s) (γ₁ t) ≤ dist (γ₁' s) (γ₁ s) + dist (γ₁ s) (γ₁ t) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (lt_of_le_of_lt h3 hmul) hs1
        _ = r := add_halves r
  have hγ₁'_cl : MapsTo γ₁' (Icc 0 1) (closure Ω) := by
    intro t ht
    by_cases ht_in : t ∈ Ioo (0 : ℝ) 1
    · exact subset_closure (hγ₁'_in t ht_in).1
    · simp only [γ₁', ht_in, ↓reduceIte]; exact hγ₁_cl ht
  have hsides := shrunkArcs_subset_sides hx hε0 hε1
  have hγ₁'_0 : γ₁' 0 = γ₁ 0 := by simp [γ₁']
  have hγ₁'_1 : γ₁' 1 = γ₁ 1 := by simp [γ₁']
  let rev : ℝ → ℝ := fun r ↦ 1 - r
  have hrev_cont : ContinuousOn rev (Icc 0 1) := by
    change ContinuousOn (fun r : ℝ ↦ 1 - r) (Icc 0 1); fun_prop
  have hrev_maps : MapsTo rev (Icc 0 1) (Icc 0 1) := fun r hr ↦
    ⟨by simp only [rev]; linarith [hr.2], by simp only [rev]; linarith [hr.1]⟩
  obtain ⟨s, hs, t, ht, hφeq⟩ := equilateralTriangle_crossing_inter hx
    (hφ_cont.comp hγ₁'_cont hγ₁'_cl)
    (hφ_cont.comp (hγ₂c.comp hrev_cont hrev_maps) (fun r hr ↦ hγ₂_cl (hrev_maps hr)))
    (fun r hr ↦ hφ_cl.mapsTo (hγ₁'_cl hr))
    (fun r hr ↦ hφ_cl.mapsTo (hγ₂_cl (hrev_maps hr)))
    (by simp only [Function.comp_apply, hγ₁'_0]; exact hγ₁0.2)
    (by simp only [Function.comp_apply, hγ₁'_1]; exact hγ₁1.2)
    (by simp only [Function.comp_apply, rev, sub_zero]; exact hsides.2.2.2 hγ₂1.2)
    (by simp only [Function.comp_apply, rev, sub_self]; exact hsides.2.2.1 hγ₂0.2)
  simp only [Function.comp_apply, rev] at hφeq
  set t' : ℝ := 1 - t
  have ht' : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hEq : γ₁' s = γ₂ t' := hφ_cl.injOn (hγ₁'_cl hs) (hγ₂_cl ht') hφeq
  have hs_in : s ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    have hs_end : s = 0 ∨ s = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · exact Or.inl (le_antisymm h hs.1)
      · exact Or.inr (le_antisymm hs.2 h)
    have hφ1 : φ (γ₁' s) ∈ segment ℝ (0 : ℂ) 1 ∪
        segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex := by
      rcases hs_end with rfl | rfl
      · rw [hγ₁'_0]; exact Or.inl hγ₁0.2
      · rw [hγ₁'_1]; exact Or.inr hγ₁1.2
    by_cases ht'_in : t' ∈ Ioo (0 : ℝ) 1
    · have hmemΔ : φ (γ₂ t') ∈ equilateralTriangle := hφ_bij.mapsTo (hγ₂m t' ht'_in).1
      rw [← hφeq] at hmemΔ
      rcases hφ1 with hB | hUL
      · obtain ⟨a, b, ha, hb, hab, heq⟩ := hB
        have him := hmemΔ.1; rw [← heq] at him; simp [Complex.real_smul] at him
      · obtain ⟨a, b, ha, hb, hab, heq⟩ := hUL
        have h2 := hmemΔ.2.1; rw [← heq] at h2
        simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
          zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
          im_equilateralTopVertex] at h2
        have hdiv : (a * ((1 - x) * (Real.sqrt 3 / 2)) + b * (Real.sqrt 3 / 2)) /
            Real.sqrt 3 = (a * (1 - x) + b) / 2 := by
          field_simp [sqrt3_pos_sl.ne']
        linarith
    · have ht'_end : t' = 0 ∨ t' = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at ht'_in
        rcases ht'_in with h | h
        · exact Or.inl (le_antisymm h ht'.1)
        · exact Or.inr (le_antisymm ht'.2 h)
      have hφ2 : φ (γ₂ t') ∈ shrunkRightArc ε ∪ shrunkLowerLeftArc x ε := by
        rcases ht'_end with h0 | h1
        · rw [h0]; exact Or.inl hγ₂0.2
        · rw [h1]; exact Or.inr hγ₂1.2
      exact Set.disjoint_left.mp (disjoint_full_shrunkArcs hε0 hε1) hφ1 (hφeq ▸ hφ2)
  have ht'_in : t' ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    have ht'_end : t' = 0 ∨ t' = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · exact Or.inl (le_antisymm h ht'.1)
      · exact Or.inr (le_antisymm ht'.2 h)
    have hmemΔ : φ (γ₁' s) ∈ equilateralTriangle := hφ_bij.mapsTo (hγ₁'_in s hs_in).1
    rw [hφeq] at hmemΔ
    rcases ht'_end with h0 | h1
    · rw [h0] at hmemΔ
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.2.2.1 hγ₂0.2
      have h3 := hmemΔ.2.2; rw [← heq] at h3
      simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero, zero_add, mul_one,
        re_equilateralTopVertex, im_equilateralTopVertex] at h3
      have hdiv : (b * (Real.sqrt 3 / 2)) / Real.sqrt 3 = b / 2 := by
        field_simp [sqrt3_pos_sl.ne']
      linarith
    · rw [h1] at hmemΔ
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.2.2.2 hγ₂1.2
      have h2 := hmemΔ.2.1; rw [← heq] at h2
      simp only [Complex.real_smul, smul_zero, zero_add, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
        im_equilateralTopVertex] at h2
      have hdiv : (b * ((1 - x) * (Real.sqrt 3 / 2))) / Real.sqrt 3 = b * (1 - x) / 2 := by
        field_simp [sqrt3_pos_sl.ne']
      linarith
  exact (hγ₁'_in s hs_in).2 (hEq ▸ (hγ₂m t' ht'_in).2)

/-- At `p_c = 1/2`, the sum of the full primary crossing probability and the shrunk complementary
crossing probability is at most `1` for every `δ > 0`. -/
private lemma full_shrunk_triangularCrossingProb_add_le_one
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : BijOn φ Ω equilateralTriangle)
    (hφ_cl : BijOn φ (closure Ω) (closure equilateralTriangle))
    {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4)
    {δ : ℝ} (hδ : 0 < δ) :
    triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb +
      triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ criticalTriangularSiteProb ≤ 1 := by
  let μ := SimpleGraph.triangularLatticeGraph.siteMeasure criticalTriangularSiteProb
  let E₁ := triangularCrossingEvent Ω
    (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
    (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
      equilateralTopVertex) δ
  let E₂ := triangularCrossingEvent Ω
    (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
    (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ
  have hE₂m : MeasurableSet E₂ := measurableSet_triangularCrossingEvent hΩ.isBounded _ _ hδ
  have hflip_eq : μ.real (flipConfig ⁻¹' E₂) = μ.real E₂ := by
    rw [← map_measureReal_apply measurable_flipConfig hE₂m]
    have hmap : Measure.map flipConfig μ = μ := by
      simp only [μ, SimpleGraph.siteMeasure_def]
      rw [map_flipConfig_bernoulliHomMeasure]
      congr 1; apply Subtype.ext
      rw [unitInterval.coe_symm_eq, criticalTriangularSiteProb_coe]; norm_num
    rw [hmap]
  have hdisj :=
    disjoint_full_shrunk_triangularCrossingEvent hΩ hφ_cont hφ_bij hφ_cl hx hε0 hε1 hδ
  rw [triangularCrossingProb_def, triangularCrossingProb_def, ← hflip_eq,
    ← measureReal_union hdisj (measurable_flipConfig hE₂m), measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Full-arc asymptotic upper bound via reflection duality and shrunk-dual exclusivity: for every
`η > 0`, eventually `P_full(δ) ≤ x + η`. -/
private lemma eventually_triangularCrossingProb_le
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex)
        δ criticalTriangularSiteProb ≤ x + η := by
  have hbij : ∀ S : Set ℂ, Set.BijOn (starRingEnd ℂ) (starRingEnd ℂ '' S) S := fun _ ↦
    ⟨by rintro _ ⟨w, hw, rfl⟩; simpa using hw, (starRingEnd ℂ).injective.injOn,
      fun w hw ↦ ⟨starRingEnd ℂ w, ⟨w, hw, rfl⟩, by simp⟩⟩
  have hcl' : closure (starRingEnd ℂ '' Ω) = starRingEnd ℂ '' closure Ω :=
    (Complex.conjCLE.toHomeomorph.image_closure Ω).symm
  obtain ⟨ε, hε0, hε1', hlim⟩ := eventually_le_triangularCrossingProb_shrunk
    (isJordanDomain_conj hΩ)
    (differentiableOn_equilateralReflection_comp_conj hΩ.isOpen hφ_diff)
    (isometry_equilateralReflection.continuous.continuousOn.comp
      (hφ_cont.comp Complex.continuous_conj.continuousOn (hcl'.symm ▸ (hbij _).mapsTo))
      (Set.mapsTo_univ _ _))
    (bijOn_equilateralReflection_equilateralTriangle.comp (hφ_bij.comp (hbij Ω)))
    (bijOn_equilateralReflection_closure_equilateralTriangle.comp
      (hφ_cl.comp (hcl'.symm ▸ hbij _)))
    ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩ hη
  have hε1 : ε < min x (1 - x) / 4 := by
    rwa [sub_sub_cancel, min_comm] at hε1'
  rw [conj_preimage_reflection_arc Ω _ _ φ (image_equilateralReflection_shrunkBottomArc ε),
    conj_preimage_reflection_arc Ω _ _ φ (image_equilateralReflection_shrunkUpperLeftArc x ε)]
    at hlim
  filter_upwards [self_mem_nhdsWithin, hlim] with δ hδ hdual
  rw [triangularCrossingProb_conj hΩ.isBounded _ _ hδ criticalTriangularSiteProb] at hdual
  have hsum := full_shrunk_triangularCrossingProb_add_le_one hΩ hφ_cont hφ_bij hφ_cl hx hε0 hε1 hδ
  linarith

/-! ### Section 3: Main Theorem (`smirnov_cardy_formula_proof`) -/

/-- Complete proof under standard Lean axioms of **Smirnov's Cardy Formula (2001)** for critical
site percolation
(`p_c = 1/2`) on `SimpleGraph.triangularLatticeGraph`. -/
theorem smirnov_cardy_formula_proof
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex)
        δ criticalTriangularSiteProb)
      (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_le_triangularCrossingProb hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx
      (half_pos hη),
    eventually_triangularCrossingProb_le hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx (half_pos hη)]
    with δ hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end ProbabilityTheory
