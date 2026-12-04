/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Escape-Angle Selection and Unitary Slim-Cone Factors

This module constructs the cone-sparse vertical escape angles and the unitary slim-cone winding
factors used to cancel the puncture winding numbers of `rawSkeleton`:
1. **`coneQuarterInt` & `exists_escape_angles`**: selects for every boundary cell
   `S ∈ bdyCells δ D.maxLevel D.inDom` a cone-sparse escape angle `θs S ∈ [θMid - Δθ/4, θMid)`
   along which `‖g₂ (polar r (θs S))‖ ≥ coneEta δ` for all `r ∈ [cellRMid δ S, 1]`, yielding
   abscissa `xc S ∈ [-1/2, 0]`.
2. **`coneFactor` & `contDiffAt_and_dbar_coneFactor`**: defines the smooth unitary slim-cone
   factor `E_S(z) = exp(i * conePhase ...)` supported inside `slimConeSet`, proves it is `C²`
   on `ball 0 (1 + σ₀)` away from the bottom cap `‖z‖ = rStart` of the slim cone, equals `1`
   on an open neighborhood of every point outside `slimConeSet`, and satisfies
   `‖∂̄ E_S z 1‖ ≤ coneDerivConst δ / coneWidth c σ₀ ‖z‖`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickCone

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickCutoff
open Complex.WickDyadic Complex.WickComplex Complex.WickBridge
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape
open PaperLib.Complex.WickTiles Complex.WickPacking
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge Complex.WickFrame
open Complex.WickGrid
open Complex.WickGlue Complex.WickSkeleton Complex.WickRegular
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds

/-! ### Section 1: Quarter-Intervals and Cone-Sparse Escape Angle Selection -/

/-- The second quarter `[θMid - Δθ/4, θMid)` of `cellAngInt δ S`, giving abscissa
`xc ∈ [-1/2, 0]`. -/
def coneQuarterInt (δ : ℝ) (S : RefCell) : DyadicInt :=
  ⟨(cellAngInt δ S).level + 2, 4 * (S.col : ℤ) + 1⟩

@[simp]
lemma coneQuarterInt_level (δ : ℝ) (S : RefCell) :
    (coneQuarterInt δ S).level = (cellAngInt δ S).level + 2 := rfl

lemma coneQuarterInt_len (δ : ℝ) (S : RefCell) :
    (coneQuarterInt δ S).len = (cellAngInt δ S).len / 4 := by
  change 2 * π / (2 : ℝ) ^ ((cellAngInt δ S).level + 2) =
    (2 * π / (2 : ℝ) ^ (cellAngInt δ S).level) / 4
  rw [pow_add, div_div]; norm_num

lemma coneQuarterInt_left (δ : ℝ) (S : RefCell) :
    (coneQuarterInt δ S).left = cellθMid δ S - cellΔθ δ S / 4 := by
  have hL : (coneQuarterInt δ S).left =
      (4 * (S.col : ℝ) + 1) * (coneQuarterInt δ S).len := by
    change (((4 * (S.col : ℤ) + 1 : ℤ) : ℝ)) * (coneQuarterInt δ S).len = _
    push_cast; rfl
  have hLA : (cellAngInt δ S).left = (S.col : ℝ) * cellΔθ δ S := rfl
  have hRA : (cellAngInt δ S).right = (S.col : ℝ) * cellΔθ δ S + cellΔθ δ S := by
    have h := (cellAngInt δ S).right_sub_left
    rw [← cellΔθ_eq] at h; linarith
  rw [hL, coneQuarterInt_len, ← cellΔθ_eq, cellθMid_eq, hLA, hRA]
  ring

lemma coneQuarterInt_right (δ : ℝ) (S : RefCell) :
    (coneQuarterInt δ S).right = cellθMid δ S := by
  have h1 := (coneQuarterInt δ S).right_sub_left
  rw [coneQuarterInt_left, coneQuarterInt_len, ← cellΔθ_eq] at h1
  linarith

lemma coneQuarterInt_toSet_subset_cellAngInt (δ : ℝ) (S : RefCell) :
    (coneQuarterInt δ S).toSet ⊆ (cellAngInt δ S).toSet := by
  intro θ hθ
  have hΔ : 0 < cellΔθ δ S := cellΔθ_pos δ S
  have hsub := (cellAngInt δ S).right_sub_left
  rw [← cellΔθ_eq] at hsub
  have hL : (cellAngInt δ S).left = cellθMid δ S - cellΔθ δ S / 2 := by
    rw [cellθMid_eq]; linarith
  have hR : (cellAngInt δ S).right = cellθMid δ S + cellΔθ δ S / 2 := by
    rw [cellθMid_eq]; linarith
  have h1 : (coneQuarterInt δ S).left ≤ θ := hθ.1
  have h2 : θ < (coneQuarterInt δ S).right := hθ.2
  rw [coneQuarterInt_left] at h1
  rw [coneQuarterInt_right] at h2
  exact ⟨by linarith, by linarith⟩

lemma coneQuarterInt_toSet_subset_Ico {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    (coneQuarterInt δ S).toSet ⊆ Ico (0 : ℝ) (2 * π) :=
  (coneQuarterInt_toSet_subset_cellAngInt δ S).trans (cellAngInt_toSet_subset_Ico hV)

lemma xc_mem_Icc_of_mem_coneQuarterInt {δ θ : ℝ} {S : RefCell}
    (hθ : θ ∈ (coneQuarterInt δ S).toSet) :
    -1 / 2 ≤ 2 * (θ - cellθMid δ S) / cellΔθ δ S ∧
      2 * (θ - cellθMid δ S) / cellΔθ δ S ≤ 0 := by
  have hΔ := cellΔθ_pos δ S
  have h1 : cellθMid δ S - cellΔθ δ S / 4 ≤ θ := by
    rw [← coneQuarterInt_left]; exact hθ.1
  have h2 : θ < cellθMid δ S := by
    rw [← coneQuarterInt_right]; exact hθ.2
  constructor
  · rw [le_div_iff₀ hΔ]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le

/-- **Carleson Packing of Escape Quarter-Intervals**: `coneQuarterInt δ` inherits the exact
packing constant `K_bdy + 2 * refN δ` of `bdyCells`. -/
theorem coneQuarterInt_carleson_packing {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (L : DyadicInt) (T : Finset RefCell)
    (hT : T ⊆ bdyCells δ D.maxLevel D.inDom)
    (hsub : ∀ S ∈ T, (coneQuarterInt δ S).toSet ⊆ L.toSet) :
    ∑ S ∈ T, (coneQuarterInt δ S).len ≤ (K_bdy + 2 * (refN δ : ℝ)) * L.len := by
  have hsum_eq : ∑ S ∈ T, (coneQuarterInt δ S).len =
      (1 / 4) * ∑ S ∈ T, (cellAngInt δ S).len := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [coneQuarterInt_len]; ring
  rw [hsum_eq]
  by_cases hlev : 2 ≤ L.level
  · let L' : DyadicInt := ⟨L.level - 2, L.idx / 4⟩
    have hL'_len : L'.len = 4 * L.len := by
      change 2 * π / (2 : ℝ) ^ (L.level - 2) = 4 * (2 * π / (2 : ℝ) ^ L.level)
      have hpow : (2 : ℝ) ^ L.level = 4 * (2 : ℝ) ^ (L.level - 2) := by
        rw [show L.level = (L.level - 2) + 2 by omega, pow_add]; norm_num; ring
      rw [hpow]
      have hne : (2 : ℝ) ^ (L.level - 2) ≠ 0 := by positivity
      field_simp [hne]
    have hL_sub_L' : L.toSet ⊆ L'.toSet := by
      intro x hx
      have hq : 4 * (L.idx / 4) ≤ L.idx ∧ L.idx + 1 ≤ 4 * (L.idx / 4 + 1) := by omega
      have hq1 : 4 * ((L.idx / 4 : ℤ) : ℝ) ≤ (L.idx : ℝ) := by exact_mod_cast hq.1
      have hq2 : ((L.idx + 1 : ℤ) : ℝ) ≤ 4 * ((L.idx / 4 + 1 : ℤ) : ℝ) := by exact_mod_cast hq.2
      have hL'_L : L'.left ≤ L.left := by
        change ((L.idx / 4 : ℤ) : ℝ) * L'.len ≤ (L.idx : ℝ) * L.len
        rw [hL'_len]; nlinarith [L.len_pos]
      have hL'_R : L.right ≤ L'.right := by
        change ((L.idx + 1 : ℤ) : ℝ) * L.len ≤ ((L.idx / 4 + 1 : ℤ) : ℝ) * L'.len
        rw [hL'_len]; nlinarith [L.len_pos]
      exact ⟨hL'_L.trans hx.1, lt_of_lt_of_le hx.2 hL'_R⟩
    have hsub' : ∀ S ∈ T, (cellAngInt δ S).toSet ⊆ L'.toSet := by
      intro S hS
      have hlen_le : (coneQuarterInt δ S).len ≤ L.len := by
        have hvol : volume (coneQuarterInt δ S).toSet ≤ volume L.toSet := measure_mono (hsub S hS)
        rw [DyadicInt.volume_toSet, DyadicInt.volume_toSet] at hvol
        exact (ENNReal.ofReal_le_ofReal_iff L.len_pos.le).mp hvol
      have hlev_S : L.level ≤ (coneQuarterInt δ S).level := by
        change 2 * π / (2 : ℝ) ^ (coneQuarterInt δ S).level ≤
          2 * π / (2 : ℝ) ^ L.level at hlen_le
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hlen_le
        have hpow : (2 : ℝ) ^ L.level ≤ (2 : ℝ) ^ (coneQuarterInt δ S).level := by
          nlinarith [Real.pi_pos]
        exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
      have hlev_L' : L'.level ≤ (cellAngInt δ S).level := by
        change L.level - 2 ≤ (cellAngInt δ S).level
        rw [coneQuarterInt_level] at hlev_S; omega
      rcases DyadicInt.dyadic_subset_or_disjoint hlev_L' with hinc | hdisj
      · exact hinc
      · exfalso
        have hm : (coneQuarterInt δ S).left ∈ (coneQuarterInt δ S).toSet :=
          ⟨le_rfl, (coneQuarterInt δ S).left_lt_right⟩
        exact Set.disjoint_left.mp hdisj
          (hL_sub_L' (hsub S hS hm)) (coneQuarterInt_toSet_subset_cellAngInt δ S hm)
    have hpack := bdyCells_carleson_packing D L' T hT hsub'
    rw [hL'_len] at hpack
    linarith
  · let L₀ : DyadicInt := ⟨0, 0⟩
    have hL₀_toSet : L₀.toSet = Ico (0 : ℝ) (2 * π) := by
      have hlen : L₀.len = 2 * π := by change 2 * π / (2 : ℝ) ^ 0 = _; simp
      have hL : L₀.left = 0 := by change ((0 : ℤ) : ℝ) * L₀.len = _; simp
      have hR : L₀.right = 2 * π := by linarith [L₀.right_sub_left]
      change Ico L₀.left L₀.right = _; rw [hL, hR]
    have hL₀_len : L₀.len = 2 * π := by change 2 * π / (2 : ℝ) ^ 0 = _; simp
    have hpack := bdyCells_carleson_packing D L₀ T hT fun S hS ↦ by
      rw [hL₀_toSet]; exact cellAngInt_toSet_subset_Ico (mem_bdyCells_iff.mp (hT hS)).1
    rw [hL₀_len] at hpack
    have h2pi_le : 2 * π ≤ 2 * L.len := by
      change 2 * π ≤ 2 * (2 * π / (2 : ℝ) ^ L.level)
      have hpow : (2 : ℝ) ^ L.level ≤ 2 := by
        rcases (show L.level = 0 ∨ L.level = 1 by omega) with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ L.level := by positivity
      rw [mul_div_assoc', le_div_iff₀ h2pos]
      nlinarith [Real.pi_pos]
    have hK_nn : 0 ≤ K_bdy + 2 * (refN δ : ℝ) := by
      have h0 := D.hbdy_carleson L₀ ∅ (by simp)
      simp only [Finset.sum_empty] at h0
      have hKb : 0 ≤ K_bdy := nonneg_of_mul_nonneg_left h0 L₀.len_pos
      positivity
    calc (1 / 4 : ℝ) * ∑ S ∈ T, (cellAngInt δ S).len
        ≤ (1 / 4) * ((K_bdy + 2 * (refN δ : ℝ)) * (2 * π)) := by linarith
      _ ≤ (1 / 4) * ((K_bdy + 2 * (refN δ : ℝ)) * (2 * L.len)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2pi_le hK_nn) (by norm_num)
      _ = (1 / 2) * ((K_bdy + 2 * (refN δ : ℝ)) * L.len) := by ring
      _ ≤ (K_bdy + 2 * (refN δ : ℝ)) * L.len := by
          have : 0 ≤ (K_bdy + 2 * (refN δ : ℝ)) * L.len := mul_nonneg hK_nn L.len_pos.le
          linarith

/-- Uniform scale parameter `c₁(δ) = 1 / (64 * refN δ)` for the vertical escape lemma. -/
def escapeScale (δ : ℝ) : ℝ := 1 / (64 * (refN δ : ℝ))

lemma escapeScale_pos (δ : ℝ) : 0 < escapeScale δ := by
  unfold escapeScale
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  positivity

/-- Uniform vertical-escape lower bound `η_esc(δ)` on `‖g₂‖` along selected escape rays. -/
def coneEta (δ : ℝ) : ℝ := escapeEta (δ / 2) (escapeScale δ) (1 / 4)

lemma coneEta_pos (δ : ℝ) : 0 < coneEta δ :=
  escapeEta_pos _ _ _

lemma coneEta_le_quarter {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : coneEta δ ≤ δ / 4 := by
  have h := escapeEta_le_half (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1)
    (escapeScale_pos δ) (by norm_num : (0 : ℝ) < 1 / 4)
  unfold coneEta; linarith

/-- Uniform slim-cone slope `c(δ)`, small enough both for quarter-interval confinement and for
`g₂` oscillation control inside every slim cone. -/
def coneSlope (δ : ℝ) : ℝ := min (1 / (2048 * (refN δ : ℝ))) (coneEta δ / 32)

lemma coneSlope_pos (δ : ℝ) : 0 < coneSlope δ := by
  unfold coneSlope
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  exact lt_min (by positivity) (div_pos (coneEta_pos δ) (by norm_num))

lemma coneSlope_le_half (δ : ℝ) : coneSlope δ ≤ 1 / 2 := by
  have hN : (1 : ℝ) ≤ refN δ := by exact_mod_cast refN_pos δ
  refine (min_le_left _ _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma coneSlope_le_inv_refN (δ : ℝ) : coneSlope δ ≤ 1 / (2048 * (refN δ : ℝ)) :=
  min_le_left _ _

lemma coneSlope_le_coneEta_div (δ : ℝ) : coneSlope δ ≤ coneEta δ / 32 :=
  min_le_right _ _

/-- Radial-to-angular comparability for `coneQuarterInt δ S` across both band `0` and
bands `1 ≤ band ≤ K₀`. -/
lemma coneQuarterInt_len_bounds {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    escapeScale δ * (1 - cellRMid δ S) ≤ (coneQuarterInt δ S).len ∧
      (coneQuarterInt δ S).len ≤ 2 * (1 - cellRMid δ S) := by
  have hN : (1 : ℝ) ≤ refN δ := by exact_mod_cast refN_pos δ
  have hcc := colCount_eq_mul_Δθ δ S
  rw [cellΔθ_eq] at hcc
  have hq := coneQuarterInt_len δ S
  have hmid_lt_top : cellRMid δ S < cellRTop δ S := by
    rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
  have hbot_lt_mid : cellRBot δ S < cellRMid δ S := by
    rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
  by_cases hb0 : S.band = 0
  · have hcc0 : (colCount δ S.band : ℝ) = 16 * (refN δ : ℝ) := by
      have hn : colCount δ S.band = 16 * refN δ := by
        change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
      rw [hn]; push_cast; rfl
    rw [hcc0] at hcc
    have hq_eq : (coneQuarterInt δ S).len = π / (32 * (refN δ : ℝ)) := by
      rw [hq]; field_simp [(by positivity : (refN δ : ℝ) ≠ 0)]; linarith
    have h1m_lo : 1 / 2 ≤ 1 - cellRMid δ S := by
      linarith [cellRTop_le_half_of_band_zero hV hb0]
    have h1m_hi : 1 - cellRMid δ S ≤ 1 := by
      linarith [cellRBot_pos hV]
    rw [hq_eq]
    constructor
    · unfold escapeScale
      have h1 : 1 / (64 * (refN δ : ℝ)) * (1 - cellRMid δ S) ≤ 1 / (64 * (refN δ : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ 1 / (64 * (refN δ : ℝ)) by positivity]
      have h2 : 1 / (64 * (refN δ : ℝ)) ≤ π / (32 * (refN δ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.two_le_pi]
      linarith
    · have h1 : π / (32 * (refN δ : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four]
      linarith
  · have hsub := cellSet_subset_parentCoarse hV (by omega)
    have htop_le : cellRTop δ S ≤ 1 - 1 / (2 : ℝ) ^ (S.band + 1) := by
      have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S))
        (hsub (edgeMidT_mem_cellSet δ S))
      rw [mem_closedBall_zero_iff, edgeMidT_eq,
        norm_polar ((cellRBot_pos hV).trans (cellRBot_lt_cellRTop δ S)).le] at hnorm
      exact hnorm
    have hbot_ge : 1 - 1 / (2 : ℝ) ^ S.band ≤ cellRBot δ S := by
      have hrb : cellRBot δ S =
          1 - 1 / (2 : ℝ) ^ S.band + (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
        change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
      have hnn : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
      linarith
    have h1m_lo : 1 / (2 : ℝ) ^ (S.band + 1) ≤ 1 - cellRMid δ S := by linarith
    have h1m_hi : 1 - cellRMid δ S ≤ 2 / (2 : ℝ) ^ (S.band + 1) := by
      have hpow : (2 : ℝ) ^ (S.band + 1) = 2 * (2 : ℝ) ^ S.band := by rw [pow_succ]; ring
      have h2eq : 2 / (2 : ℝ) ^ (S.band + 1) = 1 / (2 : ℝ) ^ S.band := by
        rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ S.band ≠ 0)]
      linarith
    have hcc1 : (colCount δ S.band : ℝ) = 4 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ) := by
      have hn : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
        change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (S.band + 3) = 4 * (2 : ℝ) ^ (S.band + 1) := by
        rw [show S.band + 3 = (S.band + 1) + 2 by omega, pow_add]; norm_num; ring
      rw [hn]; push_cast; rw [hpow]
    rw [hcc1] at hcc
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (S.band + 1) := by positivity
    have hq_eq : (coneQuarterInt δ S).len =
        π / (8 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
      rw [hq]
      field_simp [(by positivity : (2 : ℝ) ^ (S.band + 1) ≠ 0),
        (by positivity : (refN δ : ℝ) ≠ 0)]
      linarith
    rw [hq_eq]
    constructor
    · unfold escapeScale
      have h1 : 1 / (64 * (refN δ : ℝ)) * (1 - cellRMid δ S) ≤
          1 / (32 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
        calc 1 / (64 * (refN δ : ℝ)) * (1 - cellRMid δ S)
            ≤ 1 / (64 * (refN δ : ℝ)) * (2 / (2 : ℝ) ^ (S.band + 1)) :=
              mul_le_mul_of_nonneg_left h1m_hi (by positivity)
          _ = 1 / (32 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
              field_simp [(by positivity : (refN δ : ℝ) ≠ 0), h2pos.ne']; ring
      have h2 : 1 / (32 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) ≤
          π / (8 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.two_le_pi, mul_pos h2pos (show (0 : ℝ) < refN δ by linarith)]
      linarith
    · have h1 : π / (8 * (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) ≤
          2 / (2 : ℝ) ^ (S.band + 1) := by
        rw [div_le_div_iff₀ (by positivity) h2pos]
        nlinarith [Real.pi_lt_four, h2pos]
      have h2 : 2 / (2 : ℝ) ^ (S.band + 1) = 2 * (1 / (2 : ℝ) ^ (S.band + 1)) := by ring
      linarith

lemma one_sub_cellRMid_le_depth {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    1 - cellRMid δ S ≤ (64 * (refN δ : ℝ)) * (coneQuarterInt δ S).len := by
  have h := (coneQuarterInt_len_bounds hV).1
  unfold escapeScale at h
  have hpos : (0 : ℝ) < 64 * (refN δ : ℝ) := by
    have : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    positivity
  rw [one_div, inv_mul_le_iff₀ hpos] at h
  exact h

lemma coneWidth_cell_bounds {δ σ₀ r : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    (hσ₀ : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / (2 : ℝ) ^ (K₀ + 2))
    (hr : r ∈ Icc (cellRMid δ S) (1 + σ₀)) :
    4 * coneWidth (coneSlope δ) σ₀ r ≤ (coneQuarterInt δ S).len ∧
      2 * coneWidth (coneSlope δ) σ₀ r ≤ (1 / 32) * cellΔθ δ S := by
  have h1m_ge : 2 * σ₀ ≤ 1 - cellRMid δ S := by
    have h2K : 2 * (1 / (2 : ℝ) ^ (K₀ + 2)) = 1 / (2 : ℝ) ^ (K₀ + 1) := by
      rw [show K₀ + 2 = (K₀ + 1) + 1 by omega, pow_succ]
      field_simp [(by positivity : (2 : ℝ) ^ (K₀ + 1) ≠ 0)]
    have htop_le : cellRTop δ S ≤ 1 - 1 / (2 : ℝ) ^ (K₀ + 1) := by
      rw [← rTopGrid_eq]; exact cellRTop_le_rTopGrid hV
    have hmid_lt : cellRMid δ S < cellRTop δ S := by
      rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
    linarith
  have habs_le : |1 - r| ≤ 1 - cellRMid δ S := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hw_le : coneWidth (coneSlope δ) σ₀ r ≤ 2 * coneSlope δ * (1 - cellRMid δ S) := by
    have h1 := coneWidth_le_add (coneSlope_pos δ).le hσ₀.le r
    have hc_nn := (coneSlope_pos δ).le
    have h2 : |1 - r| + σ₀ ≤ 2 * (1 - cellRMid δ S) := by linarith
    calc coneWidth (coneSlope δ) σ₀ r
        ≤ coneSlope δ * (|1 - r| + σ₀) := h1
      _ ≤ coneSlope δ * (2 * (1 - cellRMid δ S)) := mul_le_mul_of_nonneg_left h2 hc_nn
      _ = 2 * coneSlope δ * (1 - cellRMid δ S) := by ring
  have h1m_nn : 0 ≤ 1 - cellRMid δ S := by linarith
  have h8c : 8 * coneSlope δ ≤ (1 / 4) * escapeScale δ := by
    have h1 := coneSlope_le_inv_refN δ
    unfold escapeScale
    have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    have heq : (1 / 4 : ℝ) * (1 / (64 * (refN δ : ℝ))) = 8 * (1 / (2048 * (refN δ : ℝ))) := by
      field_simp [hN.ne']; ring
    linarith
  have h4w : 4 * coneWidth (coneSlope δ) σ₀ r ≤ (1 / 4) * (coneQuarterInt δ S).len := by
    calc 4 * coneWidth (coneSlope δ) σ₀ r
        ≤ 4 * (2 * coneSlope δ * (1 - cellRMid δ S)) := by linarith
      _ = (8 * coneSlope δ) * (1 - cellRMid δ S) := by ring
      _ ≤ ((1 / 4) * escapeScale δ) * (1 - cellRMid δ S) :=
          mul_le_mul_of_nonneg_right h8c h1m_nn
      _ = (1 / 4) * (escapeScale δ * (1 - cellRMid δ S)) := by ring
      _ ≤ (1 / 4) * (coneQuarterInt δ S).len := by
          linarith [(coneQuarterInt_len_bounds hV).1]
  refine ⟨by linarith [(coneQuarterInt δ S).len_pos], ?_⟩
  have hq := coneQuarterInt_len δ S
  rw [← cellΔθ_eq] at hq
  linarith

/-- **Cone-Sparse Escape-Angle Selection**: selects for every boundary cell
`S ∈ bdyCells δ D.maxLevel D.inDom` a cone-sparse escape angle `θs S ∈ (coneQuarterInt δ S).toSet`
and corresponding abscissa `xc S ∈ [-1/2, 0]` along which `‖g₂ (polar r (θs S))‖ ≥ coneEta δ` for
all `r ∈ [cellRMid δ S, 1]`. -/
theorem exists_escape_angles {R₀ δ K_bdy K_coarse : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hR₀ : 1 < R₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse)
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) R₀))
    (hg₂_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1)
    (hg₂_ne : ∀ z ∈ sphere (0 : ℂ) 1, g₂ z ≠ 0)
    (hlow : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖g₁ z‖ + ‖g₂ z‖) :
    ∃ (θs : RefCell → ℝ) (xc : RefCell → ℝ),
      (∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) ∧
      (∀ S ∈ bdyCells δ D.maxLevel D.inDom,
        θs S ∈ (coneQuarterInt δ S).toSet ∧
        xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S ∧
        ∀ r ∈ Icc (cellRMid δ S) 1, coneEta δ ≤ ‖g₂ (polar r (θs S))‖) ∧
      (∀ L : DyadicInt, ∀ T ⊆ bdyCells δ D.maxLevel D.inDom,
        (∀ S ∈ T, (coneQuarterInt δ S).level ≤ L.level ∧ θs S ∈ L.toSet) →
        (T.card : ℝ) ≤ 4 * (K_bdy + 2 * (refN δ : ℝ))) := by
  classical
  let bad : RefCell → Set ℝ := fun S ↦
    {θ : ℝ | ∃ r ∈ Icc (cellRMid δ S) 1, ‖g₂ (polar r θ)‖ < coneEta δ}
  have hK_pos : 0 < K_bdy + 2 * (refN δ : ℝ) := by
    have h0 := D.hbdy_carleson ⟨0, 0⟩ ∅ (by simp)
    simp only [Finset.sum_empty] at h0
    have hKb : 0 ≤ K_bdy := nonneg_of_mul_nonneg_left h0 (DyadicInt.mk 0 0).len_pos
    have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    linarith
  have hbad : ∀ S ∈ bdyCells δ D.maxLevel D.inDom,
      volume (bad S ∩ (coneQuarterInt δ S).toSet) ≤
        ENNReal.ofReal ((1 / 4) * (coneQuarterInt δ S).len) := by
    intro S hS
    have hB := mem_bdyCells_iff.mp hS
    have hV := hB.1
    set a := (coneQuarterInt δ S).left
    set b := (coneQuarterInt δ S).right
    set θ₀ := (a + b) / 2
    have hab : a < b := (coneQuarterInt δ S).left_lt_right
    have hθ₀_q : θ₀ ∈ (coneQuarterInt δ S).toSet := by
      change a ≤ (a + b) / 2 ∧ (a + b) / 2 < b; constructor <;> linarith
    have hθ₀_Icc : θ₀ ∈ Icc a b := ⟨hθ₀_q.1, hθ₀_q.2.le⟩
    have hr₀_pos : 0 < cellRMid δ S := by
      rw [cellRMid_eq]; linarith [cellRBot_pos hV, cellRBot_lt_cellRTop δ S]
    have hr₀_lt1 : cellRMid δ S < 1 := by
      have h1 : cellRMid δ S < cellRTop δ S := by
        rw [cellRMid_eq]; linarith [cellRBot_lt_cellRTop δ S]
      exact h1.trans ((cellRTop_le_rTopGrid hV).trans_lt (rTopGrid_lt_one D.maxLevel))
    have hz₀_cell : polar (cellRMid δ S) θ₀ ∈ cellSet δ S := by
      refine ⟨cellRMid δ S, ?_, θ₀, ?_, rfl⟩
      · rw [cellRMid_eq]; constructor <;> linarith [cellRBot_lt_cellRTop δ S]
      · have hmem := coneQuarterInt_toSet_subset_cellAngInt δ S hθ₀_q
        exact ⟨hmem.1, hmem.2.le⟩
    have hg₁_lt : ‖g₁ (polar (cellRMid δ S) θ₀)‖ < alphaHi δ :=
      (D.hcell_bd S hV _ hz₀_cell).1 hB.2.1
    have hg₂_ge : δ / 2 ≤ ‖g₂ (polar (cellRMid δ S) θ₀)‖ := by
      have hz₀_cb : polar (cellRMid δ S) θ₀ ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (cellSet_subset_ball_one hV hz₀_cell)
      have hl := hlow _ hz₀_cb
      have ha_eq : alphaHi δ = δ / 8 := rfl
      linarith
    have hba_eq : b - a = (coneQuarterInt δ S).len := (coneQuarterInt δ S).right_sub_left
    have hbounds := coneQuarterInt_len_bounds hV
    have hvol := vertical_escape_measure_bound hR₀ hg₂ hg₂_bd hg₂_ne
      (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1) (escapeScale_pos δ)
      (by norm_num : (0 : ℝ) < 1 / 4) hr₀_pos.le hr₀_lt1 hg₂_ge hab hθ₀_Icc
      (by rw [hba_eq]; exact hbounds.1) (by rw [hba_eq]; exact hbounds.2)
    rw [hba_eq] at hvol
    refine (measure_mono ?_).trans hvol
    intro θ ⟨hθ_bad, hθ_in⟩
    exact ⟨⟨hθ_in.1, hθ_in.2.le⟩, hθ_bad⟩
  obtain ⟨θs, hθ_good, hsparse⟩ := exists_carleson_coneSparse_points
    (bdyCells δ D.maxLevel D.inDom) (coneQuarterInt δ) bad hK_pos
    (fun L T hT hsub ↦ coneQuarterInt_carleson_packing D L T hT hsub) hbad
  let xc : RefCell → ℝ := fun S ↦
    if S ∈ bdyCells δ D.maxLevel D.inDom then 2 * (θs S - cellθMid δ S) / cellΔθ δ S else 0
  refine ⟨θs, xc, fun S ↦ ?_, fun S hS ↦ ?_, hsparse⟩
  · dsimp only [xc]
    split_ifs with hS
    · exact xc_mem_Icc_of_mem_coneQuarterInt (hθ_good S hS).1
    · norm_num
  · refine ⟨(hθ_good S hS).1, by simp only [xc, hS, ↓reduceIte], fun r hr ↦ ?_⟩
    have hnb := (hθ_good S hS).2
    by_contra hlt; push Not at hlt
    exact hnb ⟨r, hr, hlt⟩

/-! ### Section 2: Unitary Slim-Cone Factor `coneFactor` and `∂̄` Bounds -/

/-- Normalized angular coordinate inside a slim cone of slope `c` and regularization `σ₀`. -/
def conePhaseArg (c σ₀ θs : ℝ) (z : ℂ) : ℝ :=
  (polarWrap θs (Complex.arg z) - θs) / coneWidth c σ₀ ‖z‖

/-- Smooth phase step `0 → 2πw` across the slim cone above `rStart`. -/
def conePhase (c σ₀ rStart θs : ℝ) (w : ℤ) (z : ℂ) : ℝ :=
  if rStart < ‖z‖ then
    2 * π * (w : ℝ) * (1 - quinticStep ((conePhaseArg c σ₀ θs z + 1) / 2))
  else 0

/-- Unitary slim-cone winding factor `E_S(z) = exp(i * conePhase ...)`. -/
def coneFactor (c σ₀ rStart θs : ℝ) (w : ℤ) (z : ℂ) : ℂ :=
  cexp (I * (conePhase c σ₀ rStart θs w z : ℂ))

lemma conePhase_of_gt {c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ} (hr : rStart < ‖z‖) :
    conePhase c σ₀ rStart θs w z =
      2 * π * (w : ℝ) * (1 - quinticStep (((polarWrap θs (Complex.arg z) - θs) /
        coneWidth c σ₀ ‖z‖ + 1) / 2)) := by
  simp only [conePhase, conePhaseArg, hr, ↓reduceIte]

lemma conePhase_of_le {c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ} (hr : ‖z‖ ≤ rStart) :
    conePhase c σ₀ rStart θs w z = 0 := by
  simp only [conePhase, not_lt.mpr hr, ↓reduceIte]

lemma coneFactor_eq (c σ₀ rStart θs : ℝ) (w : ℤ) (z : ℂ) :
    coneFactor c σ₀ rStart θs w z = cexp (I * (conePhase c σ₀ rStart θs w z : ℂ)) := rfl

/-- Explicit `δ`-only constant in the `∂̄` estimate
`‖∂̄ E_S z 1‖ ≤ coneDerivConst δ / coneWidth`. -/
def coneDerivConst (δ : ℝ) : ℝ := 5 * π * (1 + 2 * (refN δ : ℝ))

lemma coneDerivConst_pos (δ : ℝ) : 0 < coneDerivConst δ := by
  unfold coneDerivConst
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  positivity

@[simp]
lemma norm_coneFactor (c σ₀ rStart θs : ℝ) (w : ℤ) (z : ℂ) :
    ‖coneFactor c σ₀ rStart θs w z‖ = 1 := by
  unfold coneFactor
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma isClosed_slimConeSet {c σ₀ : ℝ} (hc : 0 ≤ c) (hσ₀ : 0 ≤ σ₀) (rStart θs : ℝ) :
    IsClosed (slimConeSet c σ₀ rStart θs) := by
  have hcont_w : Continuous (fun r : ℝ ↦ coneWidth c σ₀ r) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (((continuous_const.sub continuous_id).pow 2).add continuous_const))
  let S_dom : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc rStart (1 + σ₀) ∧ |p.2 - θs| ≤ coneWidth c σ₀ p.1}
  have hclosed : IsClosed S_dom :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.sub continuous_const))
        (hcont_w.comp continuous_fst))
  set M : ℝ := c * (max |1 - rStart| σ₀ + σ₀)
  have hsub : S_dom ⊆ Icc rStart (1 + σ₀) ×ˢ Icc (θs - M) (θs + M) := by
    intro p hp
    have h1 : |1 - p.1| ≤ max |1 - rStart| σ₀ := by
      rw [abs_le]
      have hL : -(max |1 - rStart| σ₀) ≤ -σ₀ := by linarith [le_max_right |1 - rStart| σ₀]
      have hR : 1 - rStart ≤ max |1 - rStart| σ₀ :=
        (le_abs_self _).trans (le_max_left _ _)
      constructor <;> linarith [hp.1.1, hp.1.2]
    have hw : coneWidth c σ₀ p.1 ≤ M :=
      (coneWidth_le_add hc hσ₀ p.1).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    have hθ := abs_le.mp (hp.2.trans hw)
    exact ⟨hp.1, by linarith, by linarith⟩
  have hcomp : IsCompact S_dom :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hcont_p : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ polar p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp ((p.2 : ℂ) * I) := by
      ext p; exact polar_def p.1 p.2
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))
  exact (hcomp.image hcont_p).isClosed

lemma coneWidth_lt_pi_div_two {c σ₀ r : ℝ} (hc : 0 < c) (hc_le : c ≤ 1 / 2)
    (hσ₀ : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 + σ₀) :
    coneWidth c σ₀ r < π / 2 := by
  have habs : |1 - r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hw := coneWidth_le_add hc.le hσ₀.le r
  have h1 : coneWidth c σ₀ r ≤ 3 / 4 := by nlinarith
  linarith [Real.two_le_pi]

private lemma polarWrap_sub_exists_int (θs θ : ℝ) :
    ∃ k : ℤ, polarWrap θs θ = θ + (k : ℝ) * (2 * π) := by
  have hexp : cexp (((polarWrap θs θ - θ : ℝ) : ℂ) * I) = 1 := by
    have h1 : cexp (((Complex.arg (cexp (((θ - θs : ℝ) : ℂ) * I)) : ℝ) : ℂ) * I) =
        cexp (((θ - θs : ℝ) : ℂ) * I) := by
      have hsc := Complex.norm_mul_exp_arg_mul_I (cexp (((θ - θs : ℝ) : ℂ) * I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at hsc
      exact hsc
    have heq : polarWrap θs θ - θ =
        Complex.arg (cexp (((θ - θs : ℝ) : ℂ) * I)) - (θ - θs) := by
      change θs + Complex.arg (cexp (((θ - θs : ℝ) : ℂ) * I)) - θ = _; ring
    rw [heq, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.ofReal_re, mul_re, Complex.intCast_re, Complex.ofReal_im, mul_im,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, I_im, mul_one, I_re,
    show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl] at him
  linarith

lemma coneFactor_eq_one_of_not_mem_slimCone {c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ}
    (hc : 0 < c) (hσ₀ : 0 < σ₀) (hz : z ∈ closedBall (0 : ℂ) (1 + σ₀))
    (hout : z ∉ slimConeSet c σ₀ rStart θs) :
    coneFactor c σ₀ rStart θs w z = 1 := by
  unfold coneFactor conePhase
  split_ifs with hr
  · have hzne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hr
      by_cases hrp : 0 ≤ rStart
      · linarith
      · push Not at hrp
        apply hout
        refine ⟨(0, θs), ⟨⟨hrp.le, by linarith⟩, by simpa using (coneWidth_pos hc hσ₀ 0).le⟩, ?_⟩
        simp [polar_def, h0]
    have hgt : coneWidth c σ₀ ‖z‖ < |polarWrap θs (Complex.arg z) - θs| := by
      by_contra hle; push Not at hle
      apply hout
      refine ⟨(‖z‖, polarWrap θs (Complex.arg z)),
        ⟨⟨hr.le, mem_closedBall_zero_iff.mp hz⟩, hle⟩, ?_⟩
      dsimp only
      obtain ⟨k, hk⟩ := polarWrap_sub_exists_int θs (Complex.arg z)
      rw [hk, polar_add_int_mul_two_pi, polar_def]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hw_pos : 0 < coneWidth c σ₀ ‖z‖ := coneWidth_pos hc hσ₀ ‖z‖
    rcases lt_abs.mp hgt with hpos | hneg
    · have harg : 1 ≤ (conePhaseArg c σ₀ θs z + 1) / 2 := by
        unfold conePhaseArg
        have : 1 < (polarWrap θs (Complex.arg z) - θs) / coneWidth c σ₀ ‖z‖ :=
          (one_lt_div hw_pos).mpr hpos
        linarith
      rw [quinticStep_of_one_le harg, sub_zero, mul_one]
      have heq : I * ((2 * π * (w : ℝ) : ℝ) : ℂ) = (w : ℤ) * (2 * π * I) := by
        push_cast; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    · have harg : (conePhaseArg c σ₀ θs z + 1) / 2 ≤ 0 := by
        unfold conePhaseArg
        have : (polarWrap θs (Complex.arg z) - θs) / coneWidth c σ₀ ‖z‖ < -1 := by
          rw [div_lt_iff₀ hw_pos]; linarith
        linarith
      rw [quinticStep_of_nonpos harg, sub_self, mul_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
  · simp

lemma coneFactor_eventually_one_of_not_mem_slimCone {c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ}
    (hc : 0 < c) (hσ₀ : 0 < σ₀) (hz : z ∈ ball (0 : ℂ) (1 + σ₀))
    (hout : z ∉ slimConeSet c σ₀ rStart θs) :
    coneFactor c σ₀ rStart θs w =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
  have hopen : IsOpen (ball (0 : ℂ) (1 + σ₀) ∩ (slimConeSet c σ₀ rStart θs)ᶜ) :=
    isOpen_ball.inter (isClosed_slimConeSet hc.le hσ₀.le rStart θs).isOpen_compl
  filter_upwards [hopen.mem_nhds ⟨hz, hout⟩] with u ⟨hu_b, hu_out⟩
  exact coneFactor_eq_one_of_not_mem_slimCone hc hσ₀ (ball_subset_closedBall hu_b) hu_out

/-- Any point on the bottom cap `‖z‖ = cellRMid δ S` of `S`'s slim cone lies strictly inside the
puncture disk `{z ∈ cellSet δ S | ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < 1 / 16}`. -/
lemma mem_puncture_of_norm_eq_cellRMid_of_mem_slimCone {δ σ₀ θs_S : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hσ₀ : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / (2 : ℝ) ^ (K₀ + 2))
    (hθs : θs_S ∈ (coneQuarterInt δ S).toSet)
    {z : ℂ} (hmem : z ∈ slimConeSet (coneSlope δ) σ₀ (cellRMid δ S) θs_S)
    (hnorm : ‖z‖ = cellRMid δ S) :
    z ∈ cellSet δ S ∧
      ‖frameZeta (2 * (θs_S - cellθMid δ S) / cellΔθ δ S) (cellBoxCoords δ S z)‖ < 1 / 16 := by
  rcases hmem with ⟨⟨r, θ⟩, ⟨hr, hθ_dist⟩, rfl⟩
  dsimp only at hr hθ_dist
  have hr_pos : 0 < r := lt_of_lt_of_le
    (by rw [cellRMid_eq]; linarith [cellRBot_pos hV, cellRBot_lt_cellRTop δ S]) hr.1
  rw [norm_polar hr_pos.le] at hnorm
  subst hnorm
  have hcw := (coneWidth_cell_bounds hV hσ₀ hσ₀_le hr).2
  have hΔ := cellΔθ_pos δ S
  have hθ_cell : θ ∈ (cellAngInt δ S).toIcc := by
    have hL : (cellAngInt δ S).left = cellθMid δ S - cellΔθ δ S / 2 := by
      have h := (cellAngInt δ S).right_sub_left; rw [← cellΔθ_eq] at h
      rw [cellθMid_eq]; linarith
    have hR : (cellAngInt δ S).right = cellθMid δ S + cellΔθ δ S / 2 := by
      have h := (cellAngInt δ S).right_sub_left; rw [← cellΔθ_eq] at h
      rw [cellθMid_eq]; linarith
    have hq1 : cellθMid δ S - cellΔθ δ S / 4 ≤ θs_S := by
      rw [← coneQuarterInt_left]; exact hθs.1
    have hq2 : θs_S < cellθMid δ S := by
      rw [← coneQuarterInt_right]; exact hθs.2
    have hcw_le : coneWidth (coneSlope δ) σ₀ (cellRMid δ S) ≤ cellΔθ δ S / 64 := by linarith
    have hd := abs_le.mp (hθ_dist.trans hcw_le)
    exact ⟨by linarith, by linarith⟩
  have hr_cell : cellRMid δ S ∈ Icc (cellRBot δ S) (cellRTop δ S) := by
    rw [cellRMid_eq]; constructor <;> linarith [cellRBot_lt_cellRTop δ S]
  have hz_cell : polar (cellRMid δ S) θ ∈ cellSet δ S :=
    ⟨cellRMid δ S, hr_cell, θ, hθ_cell, rfl⟩
  refine ⟨hz_cell, ?_⟩
  rw [cellBoxCoords_polar_mem hV hr_cell hθ_cell]
  have hsub_eq : 2 * (θ - cellθMid δ S) / cellΔθ δ S -
      2 * (θs_S - cellθMid δ S) / cellΔθ δ S = 2 * (θ - θs_S) / cellΔθ δ S := by ring
  have hy0 : 2 * (cellRMid δ S - cellRMid δ S) / cellΔr δ S = 0 := by simp
  change ‖(((2 * (θ - cellθMid δ S) / cellΔθ δ S -
      2 * (θs_S - cellθMid δ S) / cellΔθ δ S : ℝ) : ℂ) +
      ((2 * (cellRMid δ S - cellRMid δ S) / cellΔr δ S : ℝ) : ℂ) * I)‖ < 1 / 16
  rw [hsub_eq, hy0, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hΔ, div_lt_iff₀ hΔ]
  linarith

/-- Polar helper formula for `coneFactor` above `rStart`. -/
private def coneFactorPolar (c σ₀ θs : ℝ) (w : ℤ) (p : ℝ × ℝ) : ℂ :=
  cexp (I * ((2 * π * (w : ℝ) *
    (1 - quinticStep (((polarWrap θs p.2 - θs) / coneWidth c σ₀ p.1 + 1) / 2)) : ℝ) : ℂ))

private lemma isPolarPeriodic_coneFactorPolar (c σ₀ θs : ℝ) (w : ℤ) :
    IsPolarPeriodic (coneFactorPolar c σ₀ θs w) := fun r θ ↦ by
  unfold coneFactorPolar
  rw [polarWrap_add_two_pi]

private lemma coneFactor_eq_fromPolar_of_gt {c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ}
    (hr : rStart < ‖z‖) :
    coneFactor c σ₀ rStart θs w z = fromPolar (coneFactorPolar c σ₀ θs w) z := by
  change coneFactor c σ₀ rStart θs w z = coneFactorPolar c σ₀ θs w (‖z‖, Complex.arg z)
  simp [coneFactor, conePhase, conePhaseArg, coneFactorPolar, hr]

private lemma hasDerivAt_coneWidth {c σ₀ : ℝ} (hσ₀ : 0 < σ₀) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ coneWidth c σ₀ t)
      (c * (-(1 - r) / Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2))) r := by
  have hpos : 0 < (1 - r) ^ 2 + σ₀ ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := (hasDerivAt_id r).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + σ₀ ^ 2) (2 * (1 - r) * (-1)) r := by
    have h := (h1.pow 2).add_const (σ₀ ^ 2)
    rw [show ((2 : ℕ) : ℝ) * (1 - r) ^ (2 - 1) * (-1) = 2 * (1 - r) * (-1) by norm_num] at h
    exact h
  have h3 := (hasDerivAt_sqrt hpos.ne').comp r h2
  have h4 := h3.const_mul c
  rw [show c * (1 / (2 * Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2)) * (2 * (1 - r) * (-1))) =
      c * (-(1 - r) / Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2)) by
    field_simp [(Real.sqrt_pos.mpr hpos).ne']] at h4
  exact h4

private lemma contDiff_coneWidth {c σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ContDiff ℝ 2 (fun t : ℝ ↦ coneWidth c σ₀ t) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t) ^ 2 + σ₀ ^ 2) r :=
    ((contDiffAt_const.sub contDiffAt_id).pow 2).add contDiffAt_const
  have hne : (1 - r) ^ 2 + σ₀ ^ 2 ≠ 0 := by positivity
  exact contDiffAt_const.mul ((contDiffAt_sqrt hne).comp r h1)

/-- Smooth unwrapped polar formula for the slim-cone phase near `|θ - θs| < π`. -/
def conePhaseSmooth (c σ₀ θs : ℝ) (w : ℤ) (p : ℝ × ℝ) : ℝ :=
  2 * π * (w : ℝ) * (1 - quinticStep (((p.2 - θs) / coneWidth c σ₀ p.1 + 1) / 2))

lemma contDiffAt_and_fderiv_conePhaseSmooth {c σ₀ θs r₀ θ₀ : ℝ} {w : ℤ}
    (hc : 0 < c) (hc_le : c ≤ 1 / 2) (hσ₀ : 0 < σ₀) (hw : |w| ≤ 5) :
    ContDiffAt ℝ 2 (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) ∧
      |fderiv ℝ (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) (1, 0)| ≤
        10 * π / coneWidth c σ₀ r₀ ∧
      |fderiv ℝ (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) (0, 1)| ≤
        10 * π / coneWidth c σ₀ r₀ := by
  set W := coneWidth c σ₀ r₀
  have hW_pos : 0 < W := coneWidth_pos hc hσ₀ r₀
  let u : ℝ × ℝ → ℝ := fun p ↦ ((p.2 - θs) / coneWidth c σ₀ p.1 + 1) / 2
  have hu_cd : ContDiffAt ℝ 2 u (r₀, θ₀) := by
    have hnum : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.2 - θs) (r₀, θ₀) :=
      contDiffAt_snd.sub contDiffAt_const
    have hden : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ coneWidth c σ₀ p.1) (r₀, θ₀) :=
      (contDiff_coneWidth hσ₀).contDiffAt.comp (r₀, θ₀) contDiffAt_fst
    exact ((hnum.div hden hW_pos.ne').add contDiffAt_const).div_const 2
  have hcd : ContDiffAt ℝ 2 (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) :=
    contDiffAt_const.mul (contDiffAt_const.sub
      (contDiff_quinticStep.contDiffAt.comp (r₀, θ₀) hu_cd))
  set W' : ℝ := c * (-(1 - r₀) / Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2))
  have hW_fd := (hasDerivAt_coneWidth (c := c) hσ₀ r₀).hasFDerivAt.comp (r₀, θ₀)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀)))
  have hnum_fd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀))).sub
    (hasFDerivAt_const θs (r₀, θ₀))
  have hinv_fd := (hasDerivAt_inv hW_pos.ne').hasFDerivAt.comp (r₀, θ₀) hW_fd
  have hdiv_fd := (hnum_fd.mul hinv_fd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
  have hu_fd := ((hdiv_fd.add (hasFDerivAt_const (1 : ℝ) (r₀, θ₀))).mul_const
    (2 : ℝ)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
  have hq_fd := (hasDerivAt_quinticStep (u (r₀, θ₀))).hasFDerivAt.comp (r₀, θ₀) hu_fd
  have hφ_fd := ((hasFDerivAt_const (1 : ℝ) (r₀, θ₀)).sub hq_fd).const_mul (2 * π * (w : ℝ))
  set qd : ℝ := quinticStepDeriv (u (r₀, θ₀))
  have hfd_val : ∀ v : ℝ × ℝ,
      |fderiv ℝ (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) v| =
        2 * π * |(w : ℝ)| * |qd| *
          |((v.2 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * v.1))) / 2)| := by
    intro v
    have hfun : (fun y : ℝ × ℝ ↦
        2 * π * (w : ℝ) * ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - quinticStep ∘ u) y) =
        conePhaseSmooth c σ₀ θs w := rfl
    rw [hfun] at hφ_fd
    rw [hφ_fd.fderiv]
    change |2 * π * (w : ℝ) * (0 - (2⁻¹ * ((θ₀ - θs) * (v.1 * W' * -(W ^ 2)⁻¹) +
        W⁻¹ * (v.2 - 0) + 0)) * qd)| = _
    have hval' : 2 * π * (w : ℝ) * (0 - (2⁻¹ * ((θ₀ - θs) * (v.1 * W' * -(W ^ 2)⁻¹) +
        W⁻¹ * (v.2 - 0) + 0)) * qd) =
        -(2 * π * (w : ℝ) * qd *
          ((v.2 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * v.1))) / 2)) := by ring
    rw [hval', abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
  by_cases hθ : |θ₀ - θs| ≤ W
  · have hwR : |(w : ℝ)| ≤ 5 := by exact_mod_cast hw
    have hqd : |qd| ≤ 2 := abs_quinticStepDeriv_le _
    have hW'_le : |W'| ≤ c := by
      have hsq : 0 < Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hnum : |1 - r₀| ≤ Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ₀])
      dsimp only [W']
      rw [abs_mul, abs_of_pos hc, abs_div, abs_neg, abs_of_pos hsq]
      have hfrac : |1 - r₀| / Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) ≤ 1 := (div_le_one hsq).mpr hnum
      nlinarith
    have hcoeff : 2 * π * |(w : ℝ)| * |qd| ≤ 20 * π := by
      have h1 : |(w : ℝ)| * |qd| ≤ 10 := by nlinarith [abs_nonneg (w : ℝ), abs_nonneg qd]
      nlinarith [Real.pi_pos]
    refine ⟨hcd, ?_, ?_⟩
    · rw [hfd_val (1, 0)]
      have hLu1 : |((0 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 1))) / 2)| ≤ 1 / (2 * W) := by
        have heq : (0 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 1))) / 2 =
            -(θ₀ - θs) * W' / (2 * W ^ 2) := by field_simp [hW_pos.ne']; ring
        rw [heq, abs_div, abs_mul, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * W ^ 2),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : |θ₀ - θs| * |W'| ≤ W * c := mul_le_mul hθ hW'_le (abs_nonneg _) hW_pos.le
        have h2 : W * c ≤ W := by nlinarith
        nlinarith
      calc 2 * π * |(w : ℝ)| * |qd| * |((0 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 1))) / 2)|
          ≤ (20 * π) * (1 / (2 * W)) := mul_le_mul hcoeff hLu1 (abs_nonneg _) (by positivity)
        _ = 10 * π / W := by field_simp [hW_pos.ne']; ring
    · rw [hfd_val (0, 1)]
      have hLu2 : |((1 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 0))) / 2)| ≤ 1 / (2 * W) := by
        have heq : (1 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 0))) / 2 = 1 / (2 * W) := by
          field_simp [hW_pos.ne']; ring
        rw [heq, abs_of_pos (by positivity)]
      calc 2 * π * |(w : ℝ)| * |qd| * |((1 * W⁻¹ - (θ₀ - θs) * ((W ^ 2)⁻¹ * (W' * 0))) / 2)|
          ≤ (20 * π) * (1 / (2 * W)) := mul_le_mul hcoeff hLu2 (abs_nonneg _) (by positivity)
        _ = 10 * π / W := by field_simp [hW_pos.ne']; ring
  · push Not at hθ
    have hqd0 : qd = 0 := by
      rcases lt_abs.mp hθ with hpos | hneg
      · refine quinticStepDeriv_of_one_le ?_
        have : 1 < (θ₀ - θs) / W := (one_lt_div hW_pos).mpr hpos
        change 1 ≤ ((θ₀ - θs) / W + 1) / 2; linarith
      · refine quinticStepDeriv_of_nonpos ?_
        have : (θ₀ - θs) / W < -1 := by rw [div_lt_iff₀ hW_pos]; linarith
        change ((θ₀ - θs) / W + 1) / 2 ≤ 0; linarith
    refine ⟨hcd, ?_, ?_⟩
    · rw [hfd_val (1, 0), hqd0, abs_zero, mul_zero, zero_mul]; positivity
    · rw [hfd_val (0, 1), hqd0, abs_zero, mul_zero, zero_mul]; positivity

/-- Smooth unwrapped polar formula for `coneFactor` near `|θ - θs| < π`. -/
private def coneFactorSmooth (c σ₀ θs : ℝ) (w : ℤ) (p : ℝ × ℝ) : ℂ :=
  cexp (I * (conePhaseSmooth c σ₀ θs w p : ℂ))

private lemma contDiffAt_and_fderiv_coneFactorSmooth {c σ₀ θs r₀ θ₀ : ℝ} {w : ℤ}
    (hc : 0 < c) (hc_le : c ≤ 1 / 2) (hσ₀ : 0 < σ₀) (hw : |w| ≤ 5) :
    ContDiffAt ℝ 2 (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) ∧
      ‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) (1, 0)‖ ≤
        10 * π / coneWidth c σ₀ r₀ ∧
      ‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) (0, 1)‖ ≤
        10 * π / coneWidth c σ₀ r₀ := by
  obtain ⟨hφ_cd, hφ_r, hφ_θ⟩ :=
    contDiffAt_and_fderiv_conePhaseSmooth (θs := θs) (r₀ := r₀) (θ₀ := θ₀) hc hc_le hσ₀ hw
  have hcd : ContDiffAt ℝ 2 (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).contDiffAt.comp (r₀, θ₀)
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (r₀, θ₀) hφ_cd))
  have h1_fd := (Complex.ofRealCLM.hasFDerivAt.comp (r₀, θ₀)
    (hφ_cd.differentiableAt (by norm_num)).hasFDerivAt).const_mul I
  have hexp_fd := (Complex.hasDerivAt_exp
    (I * (conePhaseSmooth c σ₀ θs w (r₀, θ₀) : ℂ))).hasFDerivAt.restrictScalars ℝ
  have hE_fd := hexp_fd.comp (r₀, θ₀) h1_fd
  have hnorm_E : ‖coneFactorSmooth c σ₀ θs w (r₀, θ₀)‖ = 1 := by
    unfold coneFactorSmooth; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_fd : ∀ v : ℝ × ℝ,
      ‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) v‖ =
        |fderiv ℝ (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) v| := by
    intro v
    have hfun : (cexp ∘ fun y ↦ I * (Complex.ofRealCLM ∘ conePhaseSmooth c σ₀ θs w) y) =
        coneFactorSmooth c σ₀ θs w := rfl
    rw [hfun] at hE_fd
    rw [hE_fd.fderiv]
    change ‖(I * (fderiv ℝ (conePhaseSmooth c σ₀ θs w) (r₀, θ₀) v : ℂ)) *
        cexp (I * (conePhaseSmooth c σ₀ θs w (r₀, θ₀) : ℂ))‖ = _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖cexp (I * (conePhaseSmooth c σ₀ θs w (r₀, θ₀) : ℂ))‖ = 1 from hnorm_E, mul_one]
  exact ⟨hcd, by rw [hnorm_fd (1, 0)]; exact hφ_r, by rw [hnorm_fd (0, 1)]; exact hφ_θ⟩

/-- **Regularity and `∂̄` Estimate for `coneFactor`**: away from the bottom cap `‖z‖ = rStart` of
`slimConeSet`, `coneFactor` is `C²`, has `∂̄ = 0` outside `slimConeSet`, and satisfies
`‖∂̄ E_S z 1‖ ≤ coneDerivConst δ / coneWidth c σ₀ ‖z‖`. -/
theorem contDiffAt_and_dbar_coneFactor {δ c σ₀ rStart θs : ℝ} {w : ℤ} {z : ℂ}
    (hc : 0 < c) (hc_le : c ≤ 1 / 2) (hσ₀ : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / 2)
    (hrMin : rMin δ ≤ rStart) (hw : |w| ≤ 5)
    (hz : z ∈ ball (0 : ℂ) (1 + σ₀))
    (hcap : z ∉ slimConeSet c σ₀ rStart θs ∨ rStart < ‖z‖) :
    ContDiffAt ℝ 2 (coneFactor c σ₀ rStart θs w) z ∧
      (z ∉ slimConeSet c σ₀ rStart θs →
        TauCeti.conjWirtingerDeriv (coneFactor c σ₀ rStart θs w) z 1 = 0) ∧
      ‖TauCeti.conjWirtingerDeriv (coneFactor c σ₀ rStart θs w) z 1‖ ≤
        coneDerivConst δ / coneWidth c σ₀ ‖z‖ := by
  by_cases hout : z ∉ slimConeSet c σ₀ rStart θs
  · have hev := coneFactor_eventually_one_of_not_mem_slimCone (w := w) hc hσ₀ hz hout
    have hcd : ContDiffAt ℝ 2 (coneFactor c σ₀ rStart θs w) z :=
      contDiffAt_const.congr_of_eventuallyEq hev
    have hdbar : TauCeti.conjWirtingerDeriv (coneFactor c σ₀ rStart θs w) z 1 = 0 := by
      rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
      exact conjWirtingerDeriv_holo_apply (differentiableAt_const (1 : ℂ))
    refine ⟨hcd, fun _ ↦ hdbar, ?_⟩
    rw [hdbar, norm_zero]
    exact div_nonneg (coneDerivConst_pos δ).le (coneWidth_pos hc hσ₀ ‖z‖).le
  · push Not at hout
    have hr_gt : rStart < ‖z‖ := hcap.resolve_left (not_not.mpr hout)
    rcases hout with ⟨⟨r₀, θ₀⟩, ⟨hr₀_Icc, hθ₀_dist⟩, rfl⟩
    have hr₀_pos : 0 < r₀ := (rMin_pos δ).trans_le (hrMin.trans hr₀_Icc.1)
    have hnorm_eq : ‖polar r₀ θ₀‖ = r₀ := norm_polar hr₀_pos.le θ₀
    rw [hnorm_eq] at hr_gt ⊢
    have hw_lt : coneWidth c σ₀ r₀ < π / 2 :=
      coneWidth_lt_pi_div_two hc hc_le hσ₀ hσ₀_le hr₀_pos.le hr₀_Icc.2
    have hθ_lt_pi : |θ₀ - θs| < π := by linarith [Real.pi_pos]
    have hev_z : coneFactor c σ₀ rStart θs w =ᶠ[𝓝 (polar r₀ θ₀)]
        fromPolar (coneFactorPolar c σ₀ θs w) := by
      have hopen : IsOpen {u : ℂ | rStart < ‖u‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show rStart < ‖polar r₀ θ₀‖ by rwa [hnorm_eq])] with u hu
      exact coneFactor_eq_fromPolar_of_gt hu
    have hev_p : coneFactorPolar c σ₀ θs w =ᶠ[𝓝 (r₀, θ₀)] coneFactorSmooth c σ₀ θs w := by
      have hopen : IsOpen {p : ℝ × ℝ | |p.2 - θs| < π} :=
        isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds hθ_lt_pi] with p hp
      unfold coneFactorPolar coneFactorSmooth conePhaseSmooth
      rw [polarWrap_eq_self hp]
    obtain ⟨hcd_s, hfd_r, hfd_θ⟩ :=
      contDiffAt_and_fderiv_coneFactorSmooth (θs := θs) (r₀ := r₀) (θ₀ := θ₀) hc hc_le hσ₀ hw
    have hcd_p : ContDiffAt ℝ 2 (coneFactorPolar c σ₀ θs w) (r₀, θ₀) :=
      hcd_s.congr_of_eventuallyEq hev_p
    have hcd_fp : ContDiffAt ℝ 2 (fromPolar (coneFactorPolar c σ₀ θs w)) (polar r₀ θ₀) :=
      contDiffAt_fromPolar (isPolarPeriodic_coneFactorPolar c σ₀ θs w) hr₀_pos hcd_p
    have hcd_z : ContDiffAt ℝ 2 (coneFactor c σ₀ rStart θs w) (polar r₀ θ₀) :=
      hcd_fp.congr_of_eventuallyEq hev_z
    refine ⟨hcd_z, fun h ↦ absurd (by
      exact ⟨(r₀, θ₀), ⟨hr₀_Icc, hθ₀_dist⟩, rfl⟩) h, ?_⟩
    have hdbar_eq : TauCeti.conjWirtingerDeriv (coneFactor c σ₀ rStart θs w) (polar r₀ θ₀) 1 =
        TauCeti.conjWirtingerDeriv (fromPolar (coneFactorPolar c σ₀ θs w)) (polar r₀ θ₀) 1 := by
      rw [TauCeti.conjWirtingerDeriv_apply, hev_z.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
    rw [hdbar_eq]
    have hdiff_p : DifferentiableAt ℝ (coneFactorPolar c σ₀ θs w) (r₀, θ₀) :=
      hcd_p.differentiableAt (by norm_num)
    have hbd := norm_conjWirtingerDeriv_fromPolar_le
      (isPolarPeriodic_coneFactorPolar c σ₀ θs w) hr₀_pos hdiff_p
    rw [hev_p.fderiv_eq] at hbd
    have h1r : 1 / r₀ ≤ 2 * (refN δ : ℝ) := by
      have hr_ge : rMin δ ≤ r₀ := hrMin.trans hr₀_Icc.1
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have hrm : rMin δ = 1 / (2 * (refN δ : ℝ)) := rfl
      rw [div_le_iff₀ hr₀_pos]
      have h1 : 1 ≤ r₀ * (2 * (refN δ : ℝ)) := by
        rw [hrm, div_le_iff₀ (by positivity)] at hr_ge; linarith
      linarith
    have h2 : (1 / r₀) * ‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) (0, 1)‖ ≤
        (2 * (refN δ : ℝ)) * (10 * π / coneWidth c σ₀ r₀) :=
      mul_le_mul h1r hfd_θ (norm_nonneg _) (by positivity)
    calc ‖TauCeti.conjWirtingerDeriv (fromPolar (coneFactorPolar c σ₀ θs w)) (polar r₀ θ₀) 1‖
        ≤ (1 / 2) * (‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) (1, 0)‖ +
            (1 / r₀) * ‖fderiv ℝ (coneFactorSmooth c σ₀ θs w) (r₀, θ₀) (0, 1)‖) := hbd
      _ ≤ (1 / 2) * (10 * π / coneWidth c σ₀ r₀ +
            (2 * (refN δ : ℝ)) * (10 * π / coneWidth c σ₀ r₀)) := by linarith
      _ = coneDerivConst δ / coneWidth c σ₀ r₀ := by unfold coneDerivConst; ring

end Complex.WickCone
