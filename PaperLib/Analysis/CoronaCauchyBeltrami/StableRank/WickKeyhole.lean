/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickInfill
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBlaschke
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDomain
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Keyhole Assembly and Complex Non-Schwarz Stabilization (`SmoothComplexTreil`)

This module assembles the smooth nonvanishing keyhole modification `keyholeF0` from `rawSkeleton`,
`infillFactor`, and `coneFactor`, verifies all six hypotheses of
`WickBlaschke.exists_unit_bezout_of_smooth_nonvanishing_complex` with `σ₀`-independent constants
depending only on `δ`, and deduces `WickSymmetrize.SmoothComplexTreil`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickKeyhole

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickCutoff
open Complex.WickDyadic Complex.WickComplex Complex.WickBridge
open PaperLib.Complex.WickTiles Complex.WickPacking Complex.WickFrame
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge
open Complex.WickGrid
open Complex.WickGlue Complex.WickSkeleton Complex.WickRegular
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds
open Complex.WickCone Complex.WickInfill Complex.WickDomain Complex.WickBlaschke
open Complex.WickSymmetrize

/-! ### Section 1: Finite-Product Regularity, `∂̄` Leibniz Bound, and Open-Set Measurability -/

private lemma contDiffAt_finset_prod {ι : Type*} (F : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ F, ContDiffAt ℝ 2 (f i) z) :
    ContDiffAt ℝ 2 (fun u ↦ ∏ i ∈ F, f i u) z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℂ)))
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_prod {ι : Type*} (F : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ F, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun u ↦ ∏ i ∈ F, f i u) z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_dbar_finset_prod_le {ι : Type*} (F : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ F, DifferentiableAt ℝ (f i) z) (hnorm : ∀ i ∈ F, ‖f i z‖ = 1) :
    ‖TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ F, f i u) z 1‖ ≤
      ∑ i ∈ F, ‖TauCeti.conjWirtingerDeriv (f i) z 1‖ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [conjWirtingerDeriv_holo_apply (differentiableAt_const (1 : ℂ)), norm_zero]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    have hdiff_s : DifferentiableAt ℝ (fun u ↦ ∏ i ∈ s, f i u) z :=
      differentiableAt_finset_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hnorm_s : ‖∏ i ∈ s, f i z‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi)
    rw [hfun, conjWirtingerDeriv_mul_apply (hf a (Finset.mem_insert_self a s)) hdiff_s,
      Finset.sum_insert ha]
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi))
    calc ‖f a z * TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ s, f i u) z 1 +
            (∏ i ∈ s, f i z) * TauCeti.conjWirtingerDeriv (f a) z 1‖
        ≤ ‖f a z * TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ s, f i u) z 1‖ +
            ‖(∏ i ∈ s, f i z) * TauCeti.conjWirtingerDeriv (f a) z 1‖ := norm_add_le _ _
      _ = ‖TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ s, f i u) z 1‖ +
            ‖TauCeti.conjWirtingerDeriv (f a) z 1‖ := by
          rw [norm_mul, norm_mul, hnorm a (Finset.mem_insert_self a s), hnorm_s, one_mul, one_mul]
      _ ≤ ‖TauCeti.conjWirtingerDeriv (f a) z 1‖ +
            ∑ i ∈ s, ‖TauCeti.conjWirtingerDeriv (f i) z 1‖ := by linarith

private lemma norm_dbar_mul_finset_prod_le {ι : Type*}
    {A : ℂ → ℂ} (F : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hAn : ‖A z‖ ≤ 1)
    (hf : ∀ i ∈ F, DifferentiableAt ℝ (f i) z) (hnorm : ∀ i ∈ F, ‖f i z‖ = 1) :
    ‖TauCeti.conjWirtingerDeriv (fun u ↦ A u * ∏ i ∈ F, f i u) z 1‖ ≤
      ‖TauCeti.conjWirtingerDeriv A z 1‖ +
        ∑ i ∈ F, ‖TauCeti.conjWirtingerDeriv (f i) z 1‖ := by
  have hdiff_p : DifferentiableAt ℝ (fun u ↦ ∏ i ∈ F, f i u) z :=
    differentiableAt_finset_prod F f hf
  have hnorm_p : ‖∏ i ∈ F, f i z‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one hnorm
  rw [conjWirtingerDeriv_mul_apply hA hdiff_p]
  have hp := norm_dbar_finset_prod_le F f hf hnorm
  calc ‖A z * TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ F, f i u) z 1 +
          (∏ i ∈ F, f i z) * TauCeti.conjWirtingerDeriv A z 1‖
      ≤ ‖A z * TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ F, f i u) z 1‖ +
          ‖(∏ i ∈ F, f i z) * TauCeti.conjWirtingerDeriv A z 1‖ := norm_add_le _ _
    _ = ‖A z‖ * ‖TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ F, f i u) z 1‖ +
          ‖TauCeti.conjWirtingerDeriv A z 1‖ := by
        rw [norm_mul, norm_mul, hnorm_p, one_mul]
    _ ≤ 1 * ‖TauCeti.conjWirtingerDeriv (fun u ↦ ∏ i ∈ F, f i u) z 1‖ +
          ‖TauCeti.conjWirtingerDeriv A z 1‖ := by
        gcongr
    _ ≤ ‖TauCeti.conjWirtingerDeriv A z 1‖ +
          ∑ i ∈ F, ‖TauCeti.conjWirtingerDeriv (f i) z 1‖ := by linarith

private lemma measurable_indicator_of_continuousOn_open {U : Set ℂ} {f : ℂ → ℝ≥0∞}
    (hU : IsOpen U) (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ≥0∞) ∈ V then Uᶜ else ∅) := by
    ext z
    by_cases hz : z ∈ U <;> by_cases h0 : (0 : ℝ≥0∞) ∈ V <;> simp [hz, h0]
  rw [hpre]
  have hopen_inter : IsOpen (U ∩ f ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzV⟩
    exact Filter.inter_mem (hU.mem_nhds hzU)
      ((hf.continuousAt (hU.mem_nhds hzU)).preimage_mem_nhds (hV.mem_nhds hzV))
  refine hopen_inter.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

/-! ### Section 2: Global Keyhole Function `keyholeF0`, Local Representations, and Bounds -/

/-- Global smooth keyhole modification `F₀`: equals `infillFactor S₀ * ∏_{S ≠ S₀} coneFactor S` on
each boundary-cell infill disk `infillDisk δ xc S₀` and `rawSkeleton D xc * ∏_{S} coneFactor S`
outside the union of infill disks. -/
def keyholeF0 {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc θs : RefCell → ℝ) (σ₀ : ℝ) (z : ℂ) : ℂ :=
  let B := bdyCells δ D.maxLevel D.inDom
  @dite ℂ (∃ S ∈ B, z ∈ infillDisk δ xc S) (Classical.propDecidable _)
    (fun h ↦
      let S₀ := Classical.choose h
      infillFactor (coneSlope δ) σ₀ δ xc θs
        (cellSpec δ D.maxLevel D.inDom g₁ xc S₀).winding S₀ z *
        ∏ S ∈ B.erase S₀,
          coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
            (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z)
    (fun _ ↦
      rawSkeleton D xc z *
        ∏ S ∈ B,
          coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
            (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z)

/-- Explicit `σ₀`-independent pointwise `(1 - ‖z‖) * ‖∂̄ F₀ z 1‖` bound constant. -/
def keyholePointwiseBound (δ K_bdy : ℝ) : ℝ :=
  max (skeletonPointwiseBound δ) (8 * (refN δ : ℝ) * infillDerivConst δ) +
    24 * (max K_bdy 0 + 2 * (refN δ : ℝ)) * (coneDerivConst δ / coneSlope δ)

/-- Explicit `σ₀`-independent disc Carleson constant for `‖∂̄ F₀ z 1‖`. -/
def keyholeCarlesonConst (δ K_bdy K_coarse : ℝ) : ℝ≥0 :=
  skeletonCarlesonConst δ K_bdy K_coarse +
    bdyCellsCarlesonConst δ K_bdy (infillDerivConst δ) +
    ⟨slimConeCarlesonConst (coneSlope δ) (64 * (refN δ : ℝ))
        (max K_bdy 0 + 2 * (refN δ : ℝ)) (coneDerivConst δ), by
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have hc := coneSlope_pos δ
      have hd := coneDerivConst_pos δ
      change 0 ≤ coneDerivConst δ * (max K_bdy 0 + 2 * (refN δ : ℝ)) *
        max (48 * π / coneSlope δ)
          (max (48 * π * (64 * (refN δ : ℝ)))
            (72 * (2 * π + 2) * (64 * (refN δ : ℝ)) + 1332))
      positivity⟩

/-- Matching threshold `η(δ) = min (coneEta δ / 2) (δ / 2)` for `F₀ = g₁` on `{‖g₂‖ < η}`. -/
def keyholeEta (δ : ℝ) : ℝ := min (coneEta δ / 2) (δ / 2)

@[simp]
lemma keyholeEta_def (δ : ℝ) : keyholeEta δ = min (coneEta δ / 2) (δ / 2) := rfl

private lemma keyholeEta_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < keyholeEta δ :=
  lt_min (div_pos (coneEta_pos δ) two_pos) (div_pos hδ0 two_pos)

private lemma carlesonDomain_K_nonneg' {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) : 0 ≤ K_bdy ∧ 0 ≤ K_coarse := by
  have hL : 0 < (DyadicInt.mk 0 0).len := (DyadicInt.mk 0 0).len_pos
  have h1 := D.hbdy_carleson (DyadicInt.mk 0 0) ∅ (by simp)
  have h2 := D.htop_bdy_carleson (DyadicInt.mk 0 0) ∅ (by simp)
  simp only [Finset.sum_empty] at h1 h2
  exact ⟨nonneg_of_mul_nonneg_left h1 hL, nonneg_of_mul_nonneg_left h2 hL⟩

private lemma cellRMid_bounds {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    rMin δ ≤ cellRMid δ S ∧ 0 < cellRMid δ S ∧ cellRMid δ S < 1 := by
  have hbot_lt_mid : cellRBot δ S < cellRMid δ S := by
    rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
  have hmid_lt_top : cellRMid δ S < cellRTop δ S := by
    rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
  refine ⟨(cellRBot_ge_rMin hV).trans hbot_lt_mid.le, (cellRBot_pos hV).trans hbot_lt_mid,
    hmid_lt_top.trans ((cellRTop_le_rTopGrid hV).trans_lt (rTopGrid_lt_one K₀))⟩

private lemma one_sub_norm_le_of_mem_cellSet {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) {z₀ : ℂ} (hz₀ : z₀ ∈ cellSet δ S) :
    1 - ‖z₀‖ ≤ 8 * (refN δ : ℝ) * (cellAngInt δ S).len := by
  have hcc := colCount_eq_mul_Δθ δ S
  rw [cellΔθ_eq] at hcc
  by_cases hb0 : S.band = 0
  · have h1m_le : 1 - ‖z₀‖ ≤ 1 := by linarith [norm_nonneg z₀]
    have hcc_nat : colCount δ S.band = 16 * refN δ := by rw [hb0]; rfl
    have hcc0 : (colCount δ S.band : ℝ) = 16 * (refN δ : ℝ) := by
      rw [hcc_nat]; push_cast; rfl
    rw [hcc0] at hcc
    nlinarith [Real.two_le_pi]
  · have hsub := cellSet_subset_parentCoarse hV (by omega)
    rcases hsub hz₀ with ⟨r, hr, θ, _, rfl⟩
    have hr_nn : 0 ≤ r := (CoarseTile.rBot_nonneg _).trans hr.1
    rw [norm_polar hr_nn]
    have h1m_le : 1 - r ≤ 1 / (2 : ℝ) ^ S.band := by
      have : (parentCoarse δ S).rBot = 1 - 1 / (2 : ℝ) ^ S.band := rfl
      linarith [hr.1]
    have hcc_nat : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
      change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
    have hcc1 : (colCount δ S.band : ℝ) = (2 : ℝ) ^ (S.band + 3) * (refN δ : ℝ) := by
      rw [hcc_nat]; push_cast; rfl
    rw [hcc1] at hcc
    have hpow : (2 : ℝ) ^ (S.band + 3) = 8 * (2 : ℝ) ^ S.band := by
      rw [pow_add]; norm_num; ring
    rw [hpow] at hcc
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ S.band := by positivity
    have hlen_ge : 1 / (2 : ℝ) ^ S.band ≤ 8 * (refN δ : ℝ) * (cellAngInt δ S).len := by
      rw [div_le_iff₀ h2b_pos]
      nlinarith [Real.two_le_pi]
    linarith

private lemma not_bottom_cap_of_not_closedPuncture {δ σ₀ : ℝ} {K₀ : ℕ} {xc θs : RefCell → ℝ}
    {S : RefCell} (hV : ValidCell δ K₀ S) (hσ₀ : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ 1 / (2 : ℝ) ^ (K₀ + 2))
    (hθs : θs S ∈ (coneQuarterInt δ S).toSet)
    (hxc : xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S)
    {z : ℂ} (hncp : z ∉ closedPuncture δ xc S) :
    z ∉ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S) ∨ cellRMid δ S < ‖z‖ := by
  by_cases hmem : z ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
  · by_cases hlt : cellRMid δ S < ‖z‖
    · exact Or.inr hlt
    · exfalso
      rcases hmem with ⟨⟨r, θ⟩, ⟨hr, hθ_dist⟩, rfl⟩
      have hr_pos : 0 < r := (cellRMid_bounds hV).2.1.trans_le hr.1
      have hnorm : ‖polar r θ‖ = cellRMid δ S := by
        rw [norm_polar hr_pos.le] at hlt ⊢; linarith [hr.1]
      have hp := mem_puncture_of_norm_eq_cellRMid_of_mem_slimCone hV hσ₀ hσ₀_le hθs
        ⟨⟨r, θ⟩, ⟨hr, hθ_dist⟩, rfl⟩ hnorm
      rw [← hxc] at hp
      exact hncp ⟨hp.1, by linarith [hp.2]⟩
  · exact Or.inl hmem

private lemma keyholeF0_eventuallyEq_infill {δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc θs : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {S₀ : RefCell} (hS₀ : S₀ ∈ bdyCells δ D.maxLevel D.inDom)
    {z₀ : ℂ} (hz₀ : z₀ ∈ infillDisk δ xc S₀) :
    keyholeF0 D xc θs σ₀ =ᶠ[𝓝 z₀]
      fun z ↦ infillFactor (coneSlope δ) σ₀ δ xc θs
        (cellSpec δ D.maxLevel D.inDom g₁ xc S₀).winding S₀ z *
        ∏ S ∈ (bdyCells δ D.maxLevel D.inDom).erase S₀,
          coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
            (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z := by
  have hV₀ := (mem_bdyCells_iff.mp hS₀).1
  have hopen := isOpen_infillDisk_set D.hmaxLevel hV₀ (hxc S₀)
  filter_upwards [hopen.mem_nhds hz₀] with z hz
  have hex : ∃ S ∈ bdyCells δ D.maxLevel D.inDom, z ∈ infillDisk δ xc S := ⟨S₀, hS₀, hz⟩
  unfold keyholeF0
  dsimp only
  simp only [hex, ↓reduceDIte]
  have huniq : Classical.choose hex = S₀ := by
    by_contra hne
    have hc := Classical.choose_spec hex
    exact infillDisk_disjoint_cellSet hV₀ (mem_bdyCells_iff.mp hc.1).1 (Ne.symm hne) (hxc S₀)
      hz hc.2.1
  rw [huniq]

private lemma keyholeF0_eventuallyEq_rawSkeleton {δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc θs : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z₀ : ℂ} (hncp : ∀ S ∈ bdyCells δ D.maxLevel D.inDom, z₀ ∉ closedPuncture δ xc S) :
    keyholeF0 D xc θs σ₀ =ᶠ[𝓝 z₀]
      fun z ↦ rawSkeleton D xc z *
        ∏ S ∈ bdyCells δ D.maxLevel D.inDom,
          coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
            (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z := by
  set B := bdyCells δ D.maxLevel D.inDom
  let U : Set ℂ := ⋂ S ∈ B, (closedPuncture δ xc S)ᶜ
  have hU_open : IsOpen U := isOpen_biInter_finset fun S hS ↦
    (isClosed_closedPuncture (mem_bdyCells_iff.mp hS).1).isOpen_compl
  have hU_mem : z₀ ∈ U := by simpa [U] using hncp
  filter_upwards [hU_open.mem_nhds hU_mem] with z hz
  have hz_ncp : ∀ S ∈ B, z ∉ closedPuncture δ xc S := by simpa [U] using hz
  unfold keyholeF0
  dsimp only
  split_ifs with hex
  · set S₀ := Classical.choose hex
    have hS₀ : S₀ ∈ B := (Classical.choose_spec hex).1
    have hzS₀ : z ∈ infillDisk δ xc S₀ := (Classical.choose_spec hex).2
    have hζ_ge : 5 / 32 ≤ ‖frameZeta (xc S₀) (cellBoxCoords δ S₀ z)‖ := by
      by_contra hlt; push Not at hlt
      exact hz_ncp S₀ hS₀ ⟨hzS₀.1, hlt.le⟩
    rw [infillFactor_eq_rawSkeleton_mul_coneFactor D hxc (mem_bdyCells_iff.mp hS₀) hzS₀ hζ_ge,
      mul_assoc]
    congr 1
    exact Finset.mul_prod_erase (bdyCells δ D.maxLevel D.inDom)
      (fun S ↦ coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
        (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z) hS₀
  · rfl

private lemma norm_keyholeF0_bounds {δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc θs : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    (hσ₀_le : σ₀ ≤ D.sigma)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 + σ₀)) :
    (15 / 16) * epsLo δ ≤ ‖keyholeF0 D xc θs σ₀ z‖ ∧
      (z ∈ ball (0 : ℂ) 1 → ‖keyholeF0 D xc θs σ₀ z‖ ≤ 1) := by
  have hc₀_le1 : (15 / 16 : ℝ) * epsLo δ ≤ 1 := by linarith [epsLo_le_inv64 hδ0 hδ1]
  unfold keyholeF0
  dsimp only
  split_ifs with hex
  · rw [norm_mul, norm_infillFactor, norm_prod,
      Finset.prod_eq_one fun S _ ↦ norm_coneFactor _ _ _ _ _ _, one_mul]
    exact ⟨hc₀_le1, fun _ ↦ le_rfl⟩
  · push Not at hex
    have hpunc : ∀ S ∈ bdyCells δ D.maxLevel D.inDom, z ∉ punctureDisk δ xc S := fun S hS hp ↦
      hex S hS ⟨hp.1, by linarith [hp.2]⟩
    rw [norm_mul, norm_prod, Finset.prod_eq_one fun S _ ↦ norm_coneFactor _ _ _ _ _ _, mul_one]
    exact norm_rawSkeleton_bounds hδ0 hδ1 D hxc hg₁_bd
      (ball_subset_ball (by linarith) hz) hpunc

private lemma contDiffAt_and_dbar_keyholeF0 {R₀ δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    {xc θs : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hθs : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      θs S ∈ (coneQuarterInt δ S).toSet ∧
      xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S)
    (hσ₀ : 0 < σ₀) (hσ₀_D : σ₀ ≤ D.sigma) (hσ₀_K : σ₀ ≤ 1 / (2 : ℝ) ^ (D.maxLevel + 2))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + σ₀)) :
    ContDiffAt ℝ 2 (keyholeF0 D xc θs σ₀) z₀ ∧
      (z₀ ∈ ball (0 : ℂ) 1 →
        (∃ S₀ ∈ bdyCells δ D.maxLevel D.inDom, z₀ ∈ infillDisk δ xc S₀ ∧
          ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z₀ 1‖ ≤
            infillDerivConst δ / (cellAngInt δ S₀).len +
              ∑ S ∈ bdyCells δ D.maxLevel D.inDom,
                (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
                  (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀) ∨
        ((∀ S ∈ bdyCells δ D.maxLevel D.inDom, z₀ ∉ closedPuncture δ xc S) ∧
          ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z₀ 1‖ ≤
            ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1‖ +
              ∑ S ∈ bdyCells δ D.maxLevel D.inDom,
                (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
                  (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀)) := by
  set B := bdyCells δ D.maxLevel D.inDom
  have hσ₀_half : σ₀ ≤ 1 / 2 := by
    have hK := D.hmaxLevel
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (D.maxLevel + 2) := by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (D.maxLevel + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using h1
    exact hσ₀_K.trans (one_div_le_one_div_of_le two_pos hpow)
  let E : RefCell → ℂ → ℂ := fun S ↦
    coneFactor (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
      (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding
  have hE_info : ∀ S ∈ B, z₀ ∉ closedPuncture δ xc S →
      ContDiffAt ℝ 2 (E S) z₀ ∧
        ‖TauCeti.conjWirtingerDeriv (E S) z₀ 1‖ ≤
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀ := by
    intro S hS hncp
    have hB := mem_bdyCells_iff.mp hS
    have hcap := not_bottom_cap_of_not_closedPuncture hB.1 hσ₀ hσ₀_K (hθs S hS).1 (hθs S hS).2 hncp
    obtain ⟨hcd, hd0, hdb⟩ := contDiffAt_and_dbar_coneFactor (coneSlope_pos δ) (coneSlope_le_half δ)
      hσ₀ hσ₀_half (cellRMid_bounds hB.1).1 (abs_cellSpec_winding_le D hxc hB) hz₀ hcap
    refine ⟨hcd, ?_⟩
    by_cases hin : z₀ ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
    · rw [indicator_of_mem hin]; exact hdb
    · rw [indicator_of_notMem hin, hd0 hin, norm_zero]
  by_cases hcp : ∃ S₀ ∈ B, z₀ ∈ closedPuncture δ xc S₀
  · -- Open Set A: `z₀ ∈ closedPuncture δ xc S₀ ⊆ infillDisk δ xc S₀`
    obtain ⟨S₀, hS₀, hz_cp⟩ := hcp
    have hz_inf : z₀ ∈ infillDisk δ xc S₀ := ⟨hz_cp.1, by linarith [hz_cp.2]⟩
    have hB₀ := mem_bdyCells_iff.mp hS₀
    have hev := keyholeF0_eventuallyEq_infill (θs := θs) (σ₀ := σ₀) D hxc hS₀ hz_inf
    obtain ⟨hI_cd, hI_db⟩ := contDiffAt_and_dbar_infillFactor hB₀.1 hσ₀ hσ₀_K
      (hθs S₀ hS₀).1 (hθs S₀ hS₀).2 (abs_cellSpec_winding_le D hxc hB₀) hz_inf
    have hE_er : ∀ S ∈ B.erase S₀, ContDiffAt ℝ 2 (E S) z₀ ∧
        ‖TauCeti.conjWirtingerDeriv (E S) z₀ 1‖ ≤
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀ := fun S hS ↦ by
      have hne : S ≠ S₀ := (Finset.mem_erase.mp hS).1
      have hSB : S ∈ B := (Finset.mem_erase.mp hS).2
      have hnc : z₀ ∉ closedPuncture δ xc S := fun hp ↦
        infillDisk_disjoint_cellSet hB₀.1 (mem_bdyCells_iff.mp hSB).1 (Ne.symm hne) (hxc S₀)
          hz_inf hp.1
      exact hE_info S hSB hnc
    have hprod_cd : ContDiffAt ℝ 2 (fun z ↦ ∏ S ∈ B.erase S₀, E S z) z₀ :=
      contDiffAt_finset_prod (B.erase S₀) E fun S hS ↦ (hE_er S hS).1
    refine ⟨(hI_cd.mul hprod_cd).congr_of_eventuallyEq hev, fun _ ↦ Or.inl ⟨S₀, hS₀, hz_inf, ?_⟩⟩
    rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
    have hdb := norm_dbar_mul_finset_prod_le (B.erase S₀) E
      (hI_cd.differentiableAt (by norm_num)) (by rw [norm_infillFactor])
      (fun S hS ↦ ((hE_er S hS).1).differentiableAt (by norm_num))
      (fun S _ ↦ norm_coneFactor _ _ _ _ _ _)
    have hsum_er : ∑ S ∈ B.erase S₀, ‖TauCeti.conjWirtingerDeriv (E S) z₀ 1‖ ≤
        ∑ S ∈ B,
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀ := by
      refine (Finset.sum_le_sum fun S hS ↦ (hE_er S hS).2).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset S₀ B) fun S _ _ ↦ ?_
      exact indicator_nonneg
        (fun _ _ ↦ div_nonneg (coneDerivConst_pos δ).le
          (coneWidth_pos (coneSlope_pos δ) hσ₀ ‖z₀‖).le) _
    linarith
  · -- Open Set B: `∀ S ∈ B, z₀ ∉ closedPuncture δ xc S`
    push Not at hcp
    have hev := keyholeF0_eventuallyEq_rawSkeleton (θs := θs) (σ₀ := σ₀) D hxc hcp
    have hz₀_D : z₀ ∈ ball (0 : ℂ) (1 + D.sigma) := ball_subset_ball (by linarith) hz₀
    have hnpunc : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
        frameZeta (xc S) (cellBoxCoords δ S z₀) ≠ 0 := fun S hB hzS h0 ↦
      hcp S (mem_bdyCells_iff.mpr hB) ⟨hzS, by rw [h0, norm_zero]; norm_num⟩
    have hR_cd : ContDiffAt ℝ 2 (rawSkeleton D xc) z₀ :=
      (contDiffAt_and_dbar_rawSkeleton D hR₀ hg₁ hxc hz₀_D hnpunc).1
    have hprod_cd : ContDiffAt ℝ 2 (fun z ↦ ∏ S ∈ B, E S z) z₀ :=
      contDiffAt_finset_prod B E fun S hS ↦ (hE_info S hS (hcp S hS)).1
    refine ⟨(hR_cd.mul hprod_cd).congr_of_eventuallyEq hev, fun hz1 ↦ Or.inr ⟨hcp, ?_⟩⟩
    rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
    have hR_le : ‖rawSkeleton D xc z₀‖ ≤ 1 :=
      (norm_rawSkeleton_bounds hδ0 hδ1 D hxc hg₁_bd hz₀_D fun S hS hp ↦
        hcp S hS ⟨hp.1, by linarith [hp.2]⟩).2 hz1
    have hdb := norm_dbar_mul_finset_prod_le B E
      (hR_cd.differentiableAt (by norm_num)) hR_le
      (fun S hS ↦ ((hE_info S hS (hcp S hS)).1).differentiableAt (by norm_num))
      (fun S _ ↦ norm_coneFactor _ _ _ _ _ _)
    have hsum_B : ∑ S ∈ B, ‖TauCeti.conjWirtingerDeriv (E S) z₀ 1‖ ≤
        ∑ S ∈ B,
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀ :=
      Finset.sum_le_sum fun S hS ↦ (hE_info S hS (hcp S hS)).2
    linarith

private lemma pointwise_dbar_keyholeF0 {R₀ δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    {xc θs : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hθs : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      θs S ∈ (coneQuarterInt δ S).toSet ∧
      xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S)
    (hsparse : ∀ L : DyadicInt, ∀ T ⊆ bdyCells δ D.maxLevel D.inDom,
      (∀ S ∈ T, (coneQuarterInt δ S).level ≤ L.level ∧ θs S ∈ L.toSet) →
      (T.card : ℝ) ≤ 4 * (K_bdy + 2 * (refN δ : ℝ)))
    (hσ₀ : 0 < σ₀) (hσ₀_D : σ₀ ≤ D.sigma) (hσ₀_K : σ₀ ≤ 1 / (2 : ℝ) ^ (D.maxLevel + 2))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (1 - ‖z₀‖) * ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z₀ 1‖ ≤
      keyholePointwiseBound δ K_bdy := by
  classical
  set B := bdyCells δ D.maxLevel D.inDom
  have hz₀_sig : z₀ ∈ ball (0 : ℂ) (1 + σ₀) := ball_subset_ball (by linarith) hz₀
  have h1m_nn : 0 ≤ 1 - ‖z₀‖ := by rw [mem_ball_zero_iff] at hz₀; linarith
  have hK_nn := (carlesonDomain_K_nonneg' D).1
  have hN_nn : (0 : ℝ) ≤ refN δ := by positivity
  -- Bound the slim-cone sum `(1 - ‖z₀‖) * ∑_{active} coneDerivConst / coneWidth`
  have hcone_sum : (1 - ‖z₀‖) * (∑ S ∈ B,
      (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
        (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀) ≤
      24 * (max K_bdy 0 + 2 * (refN δ : ℝ)) * (coneDerivConst δ / coneSlope δ) := by
    by_cases hz0 : z₀ = 0
    · have hall0 : ∀ S ∈ B, z₀ ∉ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S) := by
        intro S hS ⟨⟨r, θ⟩, ⟨hr, _⟩, heq⟩
        have hr_pos : 0 < r := (cellRMid_bounds (mem_bdyCells_iff.mp hS).1).2.1.trans_le hr.1
        have h := congrArg norm heq
        rw [hz0, norm_zero, norm_polar hr_pos.le] at h; linarith
      have hsum0 : (∑ S ∈ B,
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ indicator_of_notMem (hall0 S hS) _
      rw [hsum0, mul_zero]
      have := coneDerivConst_pos δ; have := coneSlope_pos δ; positivity
    · have hr_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
      have hz_pol : z₀ = polar ‖z₀‖ (Complex.arg z₀) := by
        rw [polar_def]; exact (Complex.norm_mul_exp_arg_mul_I z₀).symm
      set F_act := B.filter fun S ↦ z₀ ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
      have hcard : (F_act.card : ℝ) ≤ 24 * (K_bdy + 2 * (refN δ : ℝ)) := by
        refine slimCone_overlap_le B (coneQuarterInt δ) (cellRMid δ) θs
          (coneSlope_pos δ) hσ₀ (by linarith) hr_pos
          (fun S hS ↦ coneQuarterInt_toSet_subset_Ico (mem_bdyCells_iff.mp hS).1)
          (fun S hS ↦ (hθs S hS).1)
          (fun S hS ↦ (cellRMid_bounds (mem_bdyCells_iff.mp hS).1).2.1)
          (fun S hS hr ↦ (coneWidth_cell_bounds (mem_bdyCells_iff.mp hS).1 hσ₀ hσ₀_K
            ⟨hr, by linarith [mem_ball_zero_iff.mp hz₀]⟩).1)
          hsparse (Finset.filter_subset _ _) fun S hS ↦ by
            rw [← hz_pol]; exact (Finset.mem_filter.mp hS).2
      have hratio : (1 - ‖z₀‖) * (coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) ≤
          coneDerivConst δ / coneSlope δ := by
        have hW_pos := coneWidth_pos (coneSlope_pos δ) hσ₀ ‖z₀‖
        have hc_pos := coneSlope_pos δ
        have hW_ge : coneSlope δ * (1 - ‖z₀‖) ≤ coneWidth (coneSlope δ) σ₀ ‖z₀‖ := by
          have hsq : 1 - ‖z₀‖ ≤ Real.sqrt ((1 - ‖z₀‖) ^ 2 + σ₀ ^ 2) :=
            calc 1 - ‖z₀‖ = Real.sqrt ((1 - ‖z₀‖) ^ 2) := (Real.sqrt_sq h1m_nn).symm
              _ ≤ Real.sqrt ((1 - ‖z₀‖) ^ 2 + σ₀ ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg σ₀])
          change _ ≤ coneSlope δ * Real.sqrt ((1 - ‖z₀‖) ^ 2 + σ₀ ^ 2)
          exact mul_le_mul_of_nonneg_left hsq hc_pos.le
        rw [mul_div_assoc', div_le_div_iff₀ hW_pos hc_pos]
        have := (coneDerivConst_pos δ).le
        nlinarith
      have hsum_eq : (∑ S ∈ B,
          (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
            (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀) =
          (F_act.card : ℝ) * (coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) := by
        have hite : ∀ S ∈ B,
            (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
              (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖) z₀ =
            if z₀ ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S) then
              coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z₀‖
            else 0 := fun S _ ↦ by
          by_cases h : z₀ ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S) <;> simp [h]
        rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, ← mul_assoc, mul_comm (1 - ‖z₀‖), mul_assoc, max_eq_left hK_nn]
      exact mul_le_mul hcard hratio
        (mul_nonneg h1m_nn (div_nonneg (coneDerivConst_pos δ).le
          (coneWidth_pos (coneSlope_pos δ) hσ₀ ‖z₀‖).le))
        (by positivity)
  rcases (contDiffAt_and_dbar_keyholeF0 hδ0 hδ1 D hR₀ hg₁ hg₁_bd hxc hθs hσ₀ hσ₀_D hσ₀_K
      hz₀_sig).2 hz₀ with ⟨S₀, hS₀, hz_inf, hdb⟩ | ⟨hncp, hdb⟩
  · have hlen_pos := (cellAngInt δ S₀).len_pos
    have hrat := one_sub_norm_le_of_mem_cellSet (mem_bdyCells_iff.mp hS₀).1 hz_inf.1
    have hinf_pt : (1 - ‖z₀‖) * (infillDerivConst δ / (cellAngInt δ S₀).len) ≤
        8 * (refN δ : ℝ) * infillDerivConst δ := by
      rw [show (1 - ‖z₀‖) * (infillDerivConst δ / (cellAngInt δ S₀).len) =
        ((1 - ‖z₀‖) / (cellAngInt δ S₀).len) * infillDerivConst δ by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlen_pos).mpr hrat)
        (infillDerivConst_pos δ).le
    have h1 := mul_le_mul_of_nonneg_left hdb h1m_nn
    rw [mul_add] at h1
    unfold keyholePointwiseBound
    linarith [le_max_right (skeletonPointwiseBound δ) (8 * (refN δ : ℝ) * infillDerivConst δ)]
  · have hζ_ge : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
        1 / 16 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z₀)‖ := fun S hB hzS ↦ by
      by_contra hlt; push Not at hlt
      exact hncp S (mem_bdyCells_iff.mpr hB) ⟨hzS, by linarith⟩
    have hsk_pt := pointwise_dbar_rawSkeleton D hR₀ hg₁ hxc le_rfl hz₀
      (hg₁_bd z₀ (ball_subset_closedBall hz₀)) hζ_ge
    rw [Complex.planarWirtingerDerivBar_apply] at hsk_pt
    have h1 := mul_le_mul_of_nonneg_left hdb h1m_nn
    rw [mul_add] at h1
    unfold keyholePointwiseBound
    linarith [le_max_left (skeletonPointwiseBound δ) (8 * (refN δ : ℝ) * infillDerivConst δ)]

private lemma carleson_dbar_keyholeF0 {R₀ δ K_bdy K_coarse σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    {xc θs : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hθs : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      θs S ∈ (coneQuarterInt δ S).toSet ∧
      xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S)
    (hsparse : ∀ L : DyadicInt, ∀ T ⊆ bdyCells δ D.maxLevel D.inDom,
      (∀ S ∈ T, (coneQuarterInt δ S).level ≤ L.level ∧ θs S ∈ L.toSet) →
      (T.card : ℝ) ≤ 4 * (K_bdy + 2 * (refN δ : ℝ)))
    (hσ₀ : 0 < σ₀) (hσ₀_D : σ₀ ≤ D.sigma) (hσ₀_K : σ₀ ≤ 1 / (2 : ℝ) ^ (D.maxLevel + 2)) :
    IsDiscCarlesonWith (keyholeCarlesonConst δ K_bdy K_coarse)
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z 1‖)) := by
  classical
  set B := bdyCells δ D.maxLevel D.inDom
  have hK_nn := (carlesonDomain_K_nonneg' D).1
  let U_B : Set ℂ := ⋂ S ∈ B, (closedPuncture δ xc S)ᶜ
  have hUB_open : IsOpen U_B := isOpen_biInter_finset fun S hS ↦
    (isClosed_closedPuncture (mem_bdyCells_iff.mp hS).1).isOpen_compl
  let U_out : Set ℂ := ball (0 : ℂ) 1 ∩ U_B
  have hUout_open : IsOpen U_out := isOpen_ball.inter hUB_open
  let w_skel : ℂ → ℝ≥0∞ := U_B.indicator
    (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖)
  let w_infill : ℂ → ℝ≥0∞ := fun z ↦ ∑ S ∈ B,
    (cellSet δ S).indicator (fun _ ↦ ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S).len)) z
  let w_cone : ℂ → ℝ≥0∞ := fun z ↦ ∑ S ∈ B,
    (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
      (fun u ↦ ENNReal.ofReal (coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖u‖)) z
  -- Measurability of the three dominating weights on `ball 0 1`
  have hm_skel : Measurable ((ball (0 : ℂ) 1).indicator w_skel) := by
    have heq : (ball (0 : ℂ) 1).indicator w_skel =
        U_out.indicator
          (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖) := by
      ext z
      by_cases h1 : z ∈ ball (0 : ℂ) 1 <;> by_cases h2 : z ∈ U_B <;>
        simp [w_skel, U_out, h1, h2]
    rw [heq]
    refine measurable_indicator_of_continuousOn_open hUout_open ?_
    have hcd_on : ContDiffOn ℝ 2 (rawSkeleton D xc) U_out := by
      intro z ⟨hz1, hzB⟩
      have hz_ncp : ∀ S ∈ B, z ∉ closedPuncture δ xc S := by simpa [U_B] using hzB
      have hz_D : z ∈ ball (0 : ℂ) (1 + D.sigma) :=
        ball_subset_ball (by linarith [D.hsigma_pos]) hz1
      have hnpunc : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z ∈ cellSet δ S →
          frameZeta (xc S) (cellBoxCoords δ S z) ≠ 0 := fun S hB hzS h0 ↦
        hz_ncp S (mem_bdyCells_iff.mpr hB) ⟨hzS, by rw [h0, norm_zero]; norm_num⟩
      exact (contDiffAt_and_dbar_rawSkeleton D hR₀ hg₁ hxc hz_D hnpunc).1.contDiffWithinAt
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ (rawSkeleton D xc)) U_out :=
      (hcd_on.fderivWithin hUout_open.uniqueDiffOn (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen hUout_open hz).symm
    have hfd_cont : ContinuousOn (fderiv ℝ (rawSkeleton D xc)) U_out := hfd_c1.continuousOn
    have h1_cont : ContinuousOn (fun z ↦ fderiv ℝ (rawSkeleton D xc) z 1) U_out :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfd_cont
    have hI_cont : ContinuousOn (fun z ↦ fderiv ℝ (rawSkeleton D xc) z I) U_out :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hfd_cont
    have hdbar_cont : ContinuousOn (fun z ↦ TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1)
        U_out := by
      have heq' : (fun z ↦ TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1) =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (rawSkeleton D xc) z 1 +
            I * fderiv ℝ (rawSkeleton D xc) z I) := by
        ext z; rw [TauCeti.conjWirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]
      rw [heq']
      exact continuousOn_const.mul (h1_cont.add (continuousOn_const.mul hI_cont))
    exact ENNReal.continuous_ofReal.comp_continuousOn hdbar_cont.norm
  have hm_infill : Measurable ((ball (0 : ℂ) 1).indicator w_infill) :=
    (Finset.measurable_sum B fun S _ ↦
      measurable_const.indicator (measurableSet_polarBox _ _ _ _)).indicator measurableSet_ball
  have hm_cone : Measurable ((ball (0 : ℂ) 1).indicator w_cone) := by
    have hcont_w : Continuous (fun u : ℂ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖u‖) := by
      have hcw : Continuous (fun u : ℂ ↦ coneWidth (coneSlope δ) σ₀ ‖u‖) := by
        change Continuous (fun u : ℂ ↦ coneSlope δ * Real.sqrt ((1 - ‖u‖) ^ 2 + σ₀ ^ 2))
        fun_prop
      exact continuous_const.div hcw fun u ↦ (coneWidth_pos (coneSlope_pos δ) hσ₀ ‖u‖).ne'
    exact (Finset.measurable_sum B fun S _ ↦
      (ENNReal.continuous_ofReal.measurable.comp hcont_w.measurable).indicator
        (measurableSet_slimConeSet _ _ _ _)).indicator measurableSet_ball
  -- Carleson bounds for each of the three weights
  have hC_skel : IsDiscCarlesonWith (skeletonCarlesonConst δ K_bdy K_coarse)
      ((ball (0 : ℂ) 1).indicator w_skel) := by
    refine carleson_dbar_rawSkeleton D hR₀ hg₁ (fun z hz ↦ hg₁_bd z (ball_subset_closedBall hz))
      hxc le_rfl (fun z _ _ _ ↦ ?_) (fun z _ ⟨S, hB, hzS, hζ⟩ ↦ ?_)
    · rw [Complex.planarWirtingerDerivBar_apply]
      dsimp only [w_skel]; by_cases h : z ∈ U_B <;> simp [h]
    · have hnot : z ∉ U_B := fun h ↦
        (by simpa [U_B] using h : ∀ S' ∈ B, z ∉ closedPuncture δ xc S') S
          (mem_bdyCells_iff.mpr hB) ⟨hzS, by linarith⟩
      exact indicator_of_notMem hnot _
  have hC_infill : IsDiscCarlesonWith (bdyCellsCarlesonConst δ K_bdy (infillDerivConst δ))
      ((ball (0 : ℂ) 1).indicator w_infill) :=
    bdyCells_packed_carleson D (infillDerivConst_pos δ).le fun _ _ _ ↦ le_rfl
  have hC_cone : IsDiscCarlesonWith
      ⟨slimConeCarlesonConst (coneSlope δ) (64 * (refN δ : ℝ))
        (max K_bdy 0 + 2 * (refN δ : ℝ)) (coneDerivConst δ), by
        have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
        have hc := coneSlope_pos δ
        have hd := coneDerivConst_pos δ
        change 0 ≤ coneDerivConst δ * (max K_bdy 0 + 2 * (refN δ : ℝ)) *
          max (48 * π / coneSlope δ)
            (max (48 * π * (64 * (refN δ : ℝ)))
              (72 * (2 * π + 2) * (64 * (refN δ : ℝ)) + 1332))
        positivity⟩ ((ball (0 : ℂ) 1).indicator w_cone) := by
    have hconst : (⟨slimConeCarlesonConst (coneSlope δ) (64 * (refN δ : ℝ))
          (max K_bdy 0 + 2 * (refN δ : ℝ)) (coneDerivConst δ), by
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have hc := coneSlope_pos δ
          have hd := coneDerivConst_pos δ
          change 0 ≤ coneDerivConst δ * (max K_bdy 0 + 2 * (refN δ : ℝ)) *
            max (48 * π / coneSlope δ)
              (max (48 * π * (64 * (refN δ : ℝ)))
                (72 * (2 * π + 2) * (64 * (refN δ : ℝ)) + 1332))
          positivity⟩ : ℝ≥0) =
        ⟨slimConeCarlesonConst (coneSlope δ) (64 * (refN δ : ℝ))
          (K_bdy + 2 * (refN δ : ℝ)) (coneDerivConst δ), by
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have hc := coneSlope_pos δ
          have hd := coneDerivConst_pos δ
          change 0 ≤ coneDerivConst δ * (K_bdy + 2 * (refN δ : ℝ)) *
            max (48 * π / coneSlope δ)
              (max (48 * π * (64 * (refN δ : ℝ)))
                (72 * (2 * π + 2) * (64 * (refN δ : ℝ)) + 1332))
          positivity⟩ := by
      ext; simp [max_eq_left hK_nn]
    rw [hconst]
    refine slimCone_carleson B (coneQuarterInt δ) (cellRMid δ) θs
      (coneSlope_pos δ) (coneSlope_le_half δ) hσ₀ (by positivity)
      (by positivity) (coneDerivConst_pos δ).le
      (fun S hS ↦ coneQuarterInt_toSet_subset_Ico (mem_bdyCells_iff.mp hS).1)
      (fun S hS ↦ (hθs S hS).1)
      (fun S hS ↦ ⟨(cellRMid_bounds (mem_bdyCells_iff.mp hS).1).2.1,
        (cellRMid_bounds (mem_bdyCells_iff.mp hS).1).2.2⟩)
      (fun S hS ↦ one_sub_cellRMid_le_depth (mem_bdyCells_iff.mp hS).1)
      (fun S hS r hr ↦ (coneWidth_cell_bounds (mem_bdyCells_iff.mp hS).1 hσ₀ hσ₀_K
        ⟨hr.1, hr.2.trans (by linarith)⟩).1)
      (fun L T hT hsub ↦ coneQuarterInt_carleson_packing D L T hT hsub)
      hsparse (fun _ _ _ ↦ le_rfl)
  -- Sum the three Carleson measures and dominate `‖∂̄ keyholeF0 z 1‖` pointwise on `ball 0 1 \ {0}`
  have hC_sum := isDiscCarlesonWith_add
    (isDiscCarlesonWith_add hC_skel hC_infill hm_skel hm_infill) hC_cone
    (hm_skel.add hm_infill) hm_cone
  refine isDiscCarlesonWith_mono ?_ hC_sum
  intro z hz _
  simp only [indicator_of_mem hz]
  have hz_sig : z ∈ ball (0 : ℂ) (1 + σ₀) := ball_subset_ball (by linarith) hz
  have hcone_ofReal : ENNReal.ofReal (∑ S ∈ B,
      (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
        (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z‖) z) ≤ w_cone z := by
    rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ indicator_nonneg
      (fun _ _ ↦ div_nonneg (coneDerivConst_pos δ).le
        (coneWidth_pos (coneSlope_pos δ) hσ₀ ‖z‖).le) _]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hmem : z ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)
    · simp [hmem]
    · simp [hmem]
  rcases (contDiffAt_and_dbar_keyholeF0 hδ0 hδ1 D hR₀ hg₁ hg₁_bd hxc hθs hσ₀ hσ₀_D hσ₀_K
      hz_sig).2 hz with ⟨S₀, hS₀, hz_inf, hdb⟩ | ⟨hncp, hdb⟩
  · have hinf_term : ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S₀).len) ≤ w_infill z := by
      calc ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S₀).len)
          = (cellSet δ S₀).indicator
              (fun _ ↦ ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S₀).len)) z := by
            rw [indicator_of_mem hz_inf.1]
        _ ≤ w_infill z := Finset.single_le_sum (f := fun S ↦ (cellSet δ S).indicator
              (fun _ ↦ ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S).len)) z)
              (fun _ _ ↦ zero_le) hS₀
    calc ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z 1‖
        ≤ ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S₀).len + ∑ S ∈ B,
            (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
              (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z‖) z) :=
          ENNReal.ofReal_le_ofReal hdb
      _ ≤ ENNReal.ofReal (infillDerivConst δ / (cellAngInt δ S₀).len) +
            ENNReal.ofReal (∑ S ∈ B,
              (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
                (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z‖) z) :=
          ENNReal.ofReal_add_le
      _ ≤ w_infill z + w_cone z := add_le_add hinf_term hcone_ofReal
      _ ≤ w_skel z + w_infill z + w_cone z := add_le_add (le_add_left le_rfl) le_rfl
  · have hz_UB : z ∈ U_B := Set.mem_iInter₂.mpr hncp
    have hsk_term : ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖ =
        w_skel z := by
      dsimp only [w_skel]; rw [indicator_of_mem hz_UB]
    calc ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (keyholeF0 D xc θs σ₀) z 1‖
        ≤ ENNReal.ofReal (‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖ + ∑ S ∈ B,
            (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
              (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z‖) z) :=
          ENNReal.ofReal_le_ofReal hdb
      _ ≤ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖ +
            ENNReal.ofReal (∑ S ∈ B,
              (slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S)).indicator
                (fun _ ↦ coneDerivConst δ / coneWidth (coneSlope δ) σ₀ ‖z‖) z) :=
          ENNReal.ofReal_add_le
      _ ≤ w_skel z + w_cone z := by rw [hsk_term]; exact add_le_add le_rfl hcone_ofReal
      _ ≤ w_skel z + w_infill z + w_cone z := add_le_add (le_add_right le_rfl) le_rfl

/-! ### Section 3: Matching `keyholeF0 = g₁` on `{‖g₂‖ < keyholeEta δ}` and `SmoothComplexTreil` -/

private lemma keyholeF0_eq_g1_of_small_g2 {R₀ δ K_bdy K_coarse σ₀ : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hR₀ : 1 < R₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse)
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) R₀))
    (hg₂_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1)
    (hlow_cb : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖g₁ z‖ + ‖g₂ z‖)
    {xc θs : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hθs : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      ∀ r ∈ Icc (cellRMid δ S) 1, coneEta δ ≤ ‖g₂ (polar r (θs S))‖)
    (hσ₀ : 0 < σ₀) (hσ₀_D : σ₀ ≤ D.sigma) (hσ₀_R : 1 + σ₀ ≤ 1 + (R₀ - 1) / 2)
    (hlow_sig : ∀ z ∈ ball (0 : ℂ) (1 + σ₀), (3 / 4) * δ ≤ ‖g₁ z‖ + ‖g₂ z‖)
    (huc_g2 : ∀ u ∈ closedBall (0 : ℂ) (1 + (R₀ - 1) / 2),
      ∀ v ∈ closedBall (0 : ℂ) (1 + (R₀ - 1) / 2),
        ‖u - v‖ ≤ 4 * σ₀ → ‖g₂ u - g₂ v‖ < coneEta δ / 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 + σ₀)) (hg₂_lt : ‖g₂ z‖ < keyholeEta δ) :
    keyholeF0 D xc θs σ₀ z = g₁ z := by
  have hg₂_lt_eta : ‖g₂ z‖ < coneEta δ / 2 := hg₂_lt.trans_le (min_le_left _ _)
  have hg₂_lt_half : ‖g₂ z‖ < δ / 2 := hg₂_lt.trans_le (min_le_right _ _)
  -- Step 1: `z ∉ infillDisk δ xc S` for all `S ∈ bdyCells`
  have hnot_inf : ¬ ∃ S ∈ bdyCells δ D.maxLevel D.inDom, z ∈ infillDisk δ xc S := by
    rintro ⟨S, hS, hz_inf⟩
    have hB := mem_bdyCells_iff.mp hS
    have hg₁_lt : ‖g₁ z‖ < alphaHi δ := (D.hcell_bd S hB.1 z hz_inf.1).1 hB.2.1
    have hcb : z ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (cellSet_subset_ball_one hB.1 hz_inf.1)
    have hlow := hlow_cb z hcb
    have ha_eq : alphaHi δ = δ / 8 := rfl
    linarith
  -- Step 2: `z ∉ slimConeSet` for all `S ∈ bdyCells`
  have hnot_cone : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      z ∉ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) (θs S) := by
    intro S hS ⟨⟨r, θ⟩, ⟨hr, hθ_dist⟩, heq⟩
    dsimp only at hr hθ_dist heq
    have hV := (mem_bdyCells_iff.mp hS).1
    have hr_pos : 0 < r := (cellRMid_bounds hV).2.1.trans_le hr.1
    have hmid_lt1 : cellRMid δ S < 1 := (cellRMid_bounds hV).2.2
    have hη_pos := coneEta_pos δ
    have hη_le1 : coneEta δ ≤ 1 := (coneEta_le_quarter hδ0 hδ1).trans (by linarith)
    by_cases hdeep : r ≤ 1 - 2 * σ₀
    · -- Interior regime `r ≤ 1 - 2 σ₀`: Cauchy-Schwarz Lipschitz from `WickDyadic`
      have hw_ball : polar r (θs S) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_polar hr_pos.le]; linarith
      have hg₂_ray : coneEta δ ≤ ‖g₂ (polar r (θs S))‖ :=
        hθs S hS r ⟨hr.1, by linarith⟩
      have hdist : ‖polar r θ - polar r (θs S)‖ ≤
          (coneEta δ / 4) * (1 - ‖polar r (θs S)‖) := by
        rw [norm_polar hr_pos.le]
        have h1 : ‖polar r θ - polar r (θs S)‖ ≤ |θ - θs S| := by
          have := norm_polar_sub_le hr_pos.le (by linarith) hr_pos.le (by linarith) θ (θs S)
          simpa using this
        have h2 : coneWidth (coneSlope δ) σ₀ r ≤ coneSlope δ * ((1 - r) + σ₀) := by
          have h := coneWidth_le_add (coneSlope_pos δ).le hσ₀.le r
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r)] at h; exact h
        have h3 : (1 - r) + σ₀ ≤ (3 / 2) * (1 - r) := by linarith
        have h4 := coneSlope_le_coneEta_div δ
        have h5 : coneSlope δ * ((1 - r) + σ₀) ≤ (coneEta δ / 32) * ((3 / 2) * (1 - r)) :=
          mul_le_mul h4 h3 (by linarith) (by positivity)
        have h6 : (coneEta δ / 32) * ((3 / 2) * (1 - r)) ≤ (coneEta δ / 4) * (1 - r) := by
          nlinarith [show 0 ≤ 1 - r by linarith]
        linarith
      have hge := norm_ge_half_of_close hR₀ hg₂ hg₂_bd hη_pos hη_le1 hw_ball hg₂_ray hdist
      rw [← heq] at hg₂_lt_eta; linarith
    · -- Boundary collar `1 - 2 σ₀ < r ≤ 1 + σ₀`: uniform continuity of `g₂`
      push Not at hdeep
      set r' : ℝ := min r 1
      have hr'_pos : 0 < r' := lt_min hr_pos zero_lt_one
      have hr'_Icc : r' ∈ Icc (cellRMid δ S) 1 := ⟨le_min hr.1 hmid_lt1.le, min_le_right _ _⟩
      have hg₂_ray : coneEta δ ≤ ‖g₂ (polar r' (θs S))‖ := hθs S hS r' hr'_Icc
      have hclose : ‖polar r θ - polar r' (θs S)‖ ≤ 4 * σ₀ := by
        have hrad : ‖polar r θ - polar r' θ‖ ≤ σ₀ := by
          have hsub : polar r θ - polar r' θ = ((r - r' : ℝ) : ℂ) * cexp ((θ : ℂ) * I) := by
            rw [polar_def, polar_def, ← sub_mul, Complex.ofReal_sub]
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one, abs_le]
          constructor
          · linarith [min_le_left r 1]
          · rcases le_total r 1 with hle | hge
            · dsimp only [r']; rw [min_eq_left hle]; linarith
            · dsimp only [r']; rw [min_eq_right hge]; linarith [hr.2]
        have hang : ‖polar r' θ - polar r' (θs S)‖ ≤ (3 / 2) * σ₀ := by
          have h1 : ‖polar r' θ - polar r' (θs S)‖ ≤ |θ - θs S| := by
            have := norm_polar_sub_le hr'_pos.le (min_le_right _ _) hr'_pos.le
              (min_le_right _ _) θ (θs S)
            simpa using this
          have h2 : coneWidth (coneSlope δ) σ₀ r ≤ (1 / 2) * (2 * σ₀ + σ₀) := by
            have h := coneWidth_le_add (coneSlope_pos δ).le hσ₀.le r
            have habs : |1 - r| ≤ 2 * σ₀ := by rw [abs_le]; constructor <;> linarith [hr.2]
            have h3 : |1 - r| + σ₀ ≤ 2 * σ₀ + σ₀ := by linarith
            exact h.trans (mul_le_mul (coneSlope_le_half δ) h3 (by positivity) (by norm_num))
          linarith
        have htri : ‖polar r θ - polar r' (θs S)‖ ≤
            ‖polar r θ - polar r' θ‖ + ‖polar r' θ - polar r' (θs S)‖ := by
          calc ‖polar r θ - polar r' (θs S)‖
              = ‖(polar r θ - polar r' θ) + (polar r' θ - polar r' (θs S))‖ := by ring_nf
            _ ≤ ‖polar r θ - polar r' θ‖ + ‖polar r' θ - polar r' (θs S)‖ := norm_add_le _ _
        linarith
      have hz_cb : polar r θ ∈ closedBall (0 : ℂ) (1 + (R₀ - 1) / 2) := by
        rw [mem_closedBall_zero_iff, norm_polar hr_pos.le]; linarith [hr.2]
      have hw_cb : polar r' (θs S) ∈ closedBall (0 : ℂ) (1 + (R₀ - 1) / 2) := by
        rw [mem_closedBall_zero_iff, norm_polar hr'_pos.le]; linarith [min_le_right r 1]
      have hdiff := huc_g2 (polar r θ) hz_cb (polar r' (θs S)) hw_cb hclose
      have htri : ‖g₂ (polar r' (θs S))‖ - ‖g₂ (polar r θ)‖ ≤
          ‖g₂ (polar r θ) - g₂ (polar r' (θs S))‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [← heq] at hg₂_lt_eta; linarith
  -- Step 3: `rawSkeleton D xc z = g₁ z` since `‖g₁ z‖ ≥ δ / 4 ≥ alphaHi δ`
  have hg₁_ge : alphaHi δ ≤ ‖g₁ z‖ := by
    have hlow := hlow_sig z hz
    have ha_eq : alphaHi δ = δ / 8 := rfl
    linarith
  have hsk : rawSkeleton D xc z = g₁ z :=
    rawSkeleton_eq_g1_of_norm_ge_alphaHi D hxc (ball_subset_ball (by linarith) hz) hg₁_ge
  unfold keyholeF0
  dsimp only
  simp only [hnot_inf, ↓reduceDIte]
  rw [hsk, Finset.prod_eq_one fun S hS ↦
    coneFactor_eq_one_of_not_mem_slimCone (coneSlope_pos δ) hσ₀ (ball_subset_closedBall hz)
      (hnot_cone S hS), mul_one]

/-- **Complex Non-Schwarz Treil Stabilization Theorem (`SmoothComplexTreil`)**:
every holomorphic corona pair `(g₁, g₂)` on a larger disc `ball 0 R₀` (`1 < R₀`) bounded by `1`
with lower bound `δ₀ ≤ ‖g₁‖ + ‖g₂‖` on `closedBall 0 1` admits a `C(δ₀)`-bounded unit-Bézout
solution `g₁ + h_sol * g₂ = u` on `ball 0 1`. -/
theorem smoothComplexTreil : SmoothComplexTreil := by
  refine smoothComplexTreil_of_nonvanishing_sphere fun {δ₀} hδ₀ ↦ ?_
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ0 : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  set K_bdy : ℝ := domainCarlesonConst δ
  set K_coarse : ℝ := coarseCarlesonConst δ
  set c₀ : ℝ := (15 / 16 : ℝ) * epsLo δ
  set η : ℝ := keyholeEta δ
  set B₁ : ℝ := keyholePointwiseBound δ K_bdy
  set B₂ : ℝ≥0 := keyholeCarlesonConst δ K_bdy K_coarse
  refine ⟨complexReduceBound c₀ 1 η B₁ (B₂ : ℝ),
    one_le_complexReduceBound c₀ 1 η B₁ (B₂ : ℝ),
    fun {R₀ g₁ g₂} hR₀ hg₁ hg₂ hg₁_bd hg₂_bd hlow₀ hne ↦ ?_⟩
  have hlow : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖g₁ z‖ + ‖g₂ z‖ :=
    fun z hz ↦ hδ_le.trans (hlow₀ z hz)
  set σ_max : ℝ := min (1 / 2) ((R₀ - 1) / 2)
  have hσ_max_pos : 0 < σ_max := lt_min (by norm_num) (by linarith)
  have hR_σ : 1 + σ_max < R₀ := by linarith [min_le_right (1 / 2 : ℝ) ((R₀ - 1) / 2)]
  -- Step 1: Build the Carleson domain `D` for `g₁`
  obtain ⟨D, hD_sig⟩ := exists_carlesonDomain hR₀ hg₁ hg₁_bd (fun z hz ↦ (hne z hz).1)
    hδ0 hδ1 hσ_max_pos hR_σ
  have hR₀_D : 1 + D.sigma ≤ R₀ := by linarith
  -- Step 2: Select cone-sparse vertical escape angles for `g₂`
  obtain ⟨θs, xc, hxc, hθs_all, hsparse⟩ := exists_escape_angles hR₀ hδ0 hδ1 D
    hg₂ hg₂_bd (fun z hz ↦ (hne z hz).2) hlow
  -- Step 3: Choose `σ₀ > 0` small enough for uniform continuity of `g₁, g₂` on `closedBall 0 R_mid`
  set R_mid : ℝ := 1 + (R₀ - 1) / 2
  have hR_mid_lt : R_mid < R₀ := by dsimp only [R_mid]; linarith
  have hsub_mid : closedBall (0 : ℂ) R_mid ⊆ ball (0 : ℂ) R₀ := closedBall_subset_ball hR_mid_lt
  have huc1 : UniformContinuousOn g₁ (closedBall (0 : ℂ) R_mid) :=
    (isCompact_closedBall (0 : ℂ) R_mid).uniformContinuousOn_of_continuous
      (hg₁.continuousOn.mono hsub_mid)
  have huc2 : UniformContinuousOn g₂ (closedBall (0 : ℂ) R_mid) :=
    (isCompact_closedBall (0 : ℂ) R_mid).uniformContinuousOn_of_continuous
      (hg₂.continuousOn.mono hsub_mid)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.uniformContinuousOn_iff.mp huc1 (δ / 8) (by positivity)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.uniformContinuousOn_iff.mp huc2
    (min (δ / 8) (coneEta δ / 2)) (lt_min (by positivity) (div_pos (coneEta_pos δ) two_pos))
  set σ₀ : ℝ := min D.sigma (min (1 / (2 : ℝ) ^ (D.maxLevel + 2))
    (min ((R₀ - 1) / 4) (min (ρ₁ / 2) (ρ₂ / 5))))
  have hσ₀ : 0 < σ₀ := lt_min D.hsigma_pos (lt_min (by positivity)
    (lt_min (by linarith) (lt_min (by positivity) (by positivity))))
  have hσ₀_D : σ₀ ≤ D.sigma := min_le_left _ _
  have hσ₀_K : σ₀ ≤ 1 / (2 : ℝ) ^ (D.maxLevel + 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₀_R4 : σ₀ ≤ (R₀ - 1) / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hσ₀_R : 1 + σ₀ ≤ R_mid := by dsimp only [R_mid]; linarith
  have hσ₀_ρ₁ : σ₀ < ρ₁ :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
  have hσ₀_ρ₂ : 4 * σ₀ < ρ₂ := by
    have h : σ₀ ≤ ρ₂ / 5 :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)
    linarith
  have huc_g2 : ∀ u ∈ closedBall (0 : ℂ) R_mid, ∀ v ∈ closedBall (0 : ℂ) R_mid,
      ‖u - v‖ ≤ 4 * σ₀ → ‖g₂ u - g₂ v‖ < coneEta δ / 2 := fun u hu v hv hd ↦ by
    have hlt := hρ₂ u hu v hv (by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm] at hlt
    exact hlt.trans_le (min_le_right _ _)
  have hlow_sig : ∀ z ∈ ball (0 : ℂ) (1 + σ₀), (3 / 4) * δ ≤ ‖g₁ z‖ + ‖g₂ z‖ := fun z hz ↦ by
    by_cases hle1 : ‖z‖ ≤ 1
    · exact (by linarith : (3 / 4) * δ ≤ δ).trans (hlow z (mem_closedBall_zero_iff.mpr hle1))
    · push Not at hle1
      have hnorm_pos : 0 < ‖z‖ := by linarith
      set w : ℂ := ((‖z‖ : ℝ)⁻¹ : ℂ) * z
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hw_cb1 : w ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hw_norm]
      have hw_mid : w ∈ closedBall (0 : ℂ) R_mid :=
        closedBall_subset_closedBall (by linarith) hw_cb1
      have hz_mid : z ∈ closedBall (0 : ℂ) R_mid :=
        closedBall_subset_closedBall hσ₀_R (ball_subset_closedBall hz)
      have hzw_norm : ‖z - w‖ < σ₀ := by
        have hfac : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by
          dsimp only [w]; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1pos : 0 ≤ 1 - ‖z‖⁻¹ := by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hle1.le
        rw [abs_of_nonneg h1pos, sub_mul, one_mul, inv_mul_cancel₀ hnorm_pos.ne']
        have hz_lt : ‖z‖ < 1 + σ₀ := mem_ball_zero_iff.mp hz
        linarith
      have h1 := hρ₁ z hz_mid w hw_mid (by rw [dist_eq_norm]; linarith)
      have h2 := hρ₂ z hz_mid w hw_mid (by rw [dist_eq_norm]; linarith)
      rw [dist_eq_norm] at h1 h2
      have h2' : ‖g₂ z - g₂ w‖ < δ / 8 := h2.trans_le (min_le_left _ _)
      have ht1 : ‖g₁ w‖ - ‖g₁ z‖ ≤ ‖g₁ z - g₁ w‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have ht2 : ‖g₂ w‖ - ‖g₂ z‖ ≤ ‖g₂ z - g₂ w‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith [hlow w hw_cb1]
  have hθs_pair : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      θs S ∈ (coneQuarterInt δ S).toSet ∧
      xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S := fun S hS ↦
    ⟨(hθs_all S hS).1, (hθs_all S hS).2.1⟩
  -- Step 4: Apply the non-Schwarz `C²` nonvanishing reduction (`WickBlaschke`)
  exact exists_unit_bezout_of_smooth_nonvanishing_complex
    (R := R₀) (R' := 1 + σ₀) (η := η) (c₀ := c₀) (C₀ := 1) (B₁ := B₁) (B₂ := B₂)
    (F₀ := keyholeF0 D xc θs σ₀)
    hR₀ (by linarith) (keyholeEta_pos hδ0) (by dsimp only [c₀]; linarith [epsLo_pos δ]) zero_lt_one
    hg₁ hg₂ hg₁_bd hg₂_bd
    (fun z hz ↦ (contDiffAt_and_dbar_keyholeF0 hδ0 hδ1 D hR₀_D hg₁ hg₁_bd hxc hθs_pair
      hσ₀ hσ₀_D hσ₀_K hz).1.contDiffWithinAt)
    (fun z hz ↦ (norm_keyholeF0_bounds hδ0 hδ1 D hxc hg₁_bd hσ₀_D hz).1)
    (fun z hz ↦ (norm_keyholeF0_bounds hδ0 hδ1 D hxc hg₁_bd hσ₀_D
      (ball_subset_ball (by linarith) hz)).2 hz)
    (fun z hz hg₂_lt ↦ keyholeF0_eq_g1_of_small_g2 hR₀ hδ0 hδ1 D hg₂ hg₂_bd hlow hxc
      (fun S hS ↦ (hθs_all S hS).2.2) hσ₀ hσ₀_D hσ₀_R hlow_sig huc_g2
      (ball_subset_ball (min_le_right _ _) hz) hg₂_lt)
    (fun z hz ↦ pointwise_dbar_keyholeF0 hδ0 hδ1 D hR₀_D hg₁ hg₁_bd hxc hθs_pair hsparse
      hσ₀ hσ₀_D hσ₀_K hz)
    (carleson_dbar_keyholeF0 hδ0 hδ1 D hR₀_D hg₁ hg₁_bd hxc hθs_pair hsparse
      hσ₀ hσ₀_D hσ₀_K)

end Complex.WickKeyhole
