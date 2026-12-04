/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickCone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Puncture-Disk Keyhole Infill Factors

This module constructs the smooth unitary infill factor `infillFactor` on each boundary-cell
infill disk `infillDisk δ xc S = {z ∈ cellSet δ S | ‖ζ_S(z)‖ < 3/16}`:
1. **`infillDisk`, `closedPuncture`, `infillFactor`**: multiplies the constant unitary rotation
   `(conj (frameUSW (xc S))) ^ w` by `cexp (I * (infillCutoff * annulusPhase))`, which equals the
   constant `(conj (frameUSW (xc S))) ^ w` on `{‖ζ_S‖ ≤ 1/8}` and matches
   `rawSkeleton D xc z * coneFactor ... z` identically on the collar `{5/32 ≤ ‖ζ_S‖ < 3/16}`.
2. **`contDiffAt_and_dbar_infillFactor`**: covers the annulus `{1/8 ≤ ‖ζ_S‖ < 3/16}` by four open
   half-plane charts (`ζ.re > 1/16`, `ζ.re < -1/16`, `ζ.im < 0`, `ζ.im > 0`) to establish `C²`
   regularity and the `σ₀`-independent estimate
   `‖∂̄ (infillFactor ...) z₀ 1‖ ≤ infillDerivConst δ / (cellAngInt δ S).len`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickInfill

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickCutoff
open Complex.WickDyadic Complex.WickComplex Complex.WickBridge
open PaperLib.Complex.WickTiles Complex.WickPacking Complex.WickFrame
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge
open Complex.WickGrid
open Complex.WickGlue Complex.WickSkeleton Complex.WickRegular
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds
open Complex.WickCone

/-! ### Section 1: Infill Disks, Closed Punctures, and Keyhole Matching -/

/-- Open infill disk `{z ∈ cellSet δ S | ‖ζ_S(z)‖ < 3/16}` around the puncture of `S`. -/
def infillDisk (δ : ℝ) (xc : RefCell → ℝ) (S : RefCell) : Set ℂ :=
  {z : ℂ | z ∈ cellSet δ S ∧ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < 3 / 16}

/-- Closed inner puncture disk `{z ∈ cellSet δ S | ‖ζ_S(z)‖ ≤ 5/32}` strictly inside
`infillDisk δ xc S`. -/
def closedPuncture (δ : ℝ) (xc : RefCell → ℝ) (S : RefCell) : Set ℂ :=
  {z : ℂ | z ∈ cellSet δ S ∧ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ ≤ 5 / 32}

lemma isOpen_infillDisk_set {δ : ℝ} {K₀ : ℕ} {xc : RefCell → ℝ} {S : RefCell}
    (hK : 1 ≤ K₀) (hV : ValidCell δ K₀ S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0) :
    IsOpen (infillDisk δ xc S) :=
  isOpen_infillDisk hK hV hxc (by norm_num : (3 / 16 : ℝ) ≤ 1 / 4)

lemma isClosed_closedPuncture {δ : ℝ} {K₀ : ℕ} {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ K₀ S) :
    IsClosed (closedPuncture δ xc S) := by
  have hcont_bc : ContinuousOn (cellBoxCoords δ S) (cellSet δ S) :=
    fun z hz ↦ (contDiffAt_cellBoxCoords hV hz).continuousAt.continuousWithinAt
  have hcont_fz : Continuous (frameZeta (xc S)) := by
    change Continuous (fun p : ℝ × ℝ ↦ ((p.1 - xc S : ℝ) : ℂ) + (p.2 : ℂ) * I)
    exact (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hcont_n : ContinuousOn (fun z ↦ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖) (cellSet δ S) :=
    (continuous_norm.comp hcont_fz).comp_continuousOn hcont_bc
  exact hcont_n.preimage_isClosed_of_isClosed (isClosed_cellSet δ S) isClosed_Iic

lemma infillDisk_disjoint_cellSet {δ : ℝ} {K₀ : ℕ} {xc : RefCell → ℝ} {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ K₀ S₁) (hV₂ : ValidCell δ K₀ S₂) (hne : S₁ ≠ S₂)
    (hxc₁ : -1 / 2 ≤ xc S₁ ∧ xc S₁ ≤ 0) {z : ℂ} (hz₁ : z ∈ infillDisk δ xc S₁) :
    z ∉ cellSet δ S₂ :=
  infillDisk_disjoint hV₁ hV₂ hne hxc₁ hz₁.1 (by linarith [hz₁.2])

/-- Radial smooth cutoff `0 → 1` across the annulus `1/8 ≤ ‖ζ‖ ≤ 5/32`. -/
def infillCutoff (xc : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - quinticStep (32 * (‖frameZeta xc p‖ - 1 / 8))

/-- Single-valued continuous phase on the punctured annulus `{1/16 < ‖ζ_S‖ < 3/16}`, combining
`w * (arg(-ζ_S) + π)` with the slim-cone phase step `conePhase`. -/
def annulusPhase (c σ₀ δ xc_S θs_S : ℝ) (w : ℤ) (S : RefCell) (z : ℂ) : ℝ :=
  (w : ℝ) * (Complex.arg (-frameZeta xc_S (cellBoxCoords δ S z)) + π) +
    conePhase c σ₀ (cellRMid δ S) θs_S w z

/-- Smooth unitary keyhole infill factor on `infillDisk δ xc S`. -/
def infillFactor (c σ₀ δ : ℝ) (xc θs : RefCell → ℝ) (w : ℤ) (S : RefCell) (z : ℂ) : ℂ :=
  (conj (frameUSW (xc S))) ^ w *
    cexp (I * ((infillCutoff (xc S) (cellBoxCoords δ S z) *
      annulusPhase c σ₀ δ (xc S) (θs S) w S z : ℝ) : ℂ))

@[simp]
lemma norm_infillFactor (c σ₀ δ : ℝ) (xc θs : RefCell → ℝ) (w : ℤ) (S : RefCell) (z : ℂ) :
    ‖infillFactor c σ₀ δ xc θs w S z‖ = 1 := by
  unfold infillFactor
  rw [norm_mul, norm_zpow, RCLike.norm_conj, norm_frameUSW, one_zpow, one_mul,
    mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma infillFactor_eq_frameUnitPow_mul_coneFactor {c σ₀ δ : ℝ} {xc θs : RefCell → ℝ} {w : ℤ}
    {S : RefCell} {z : ℂ} (hζ : 5 / 32 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖) :
    infillFactor c σ₀ δ xc θs w S z =
      frameUnitPow (xc S) w (cellBoxCoords δ S z) *
        coneFactor c σ₀ (cellRMid δ S) (θs S) w z := by
  set p := cellBoxCoords δ S z
  set ζ := frameZeta (xc S) p
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hcut : infillCutoff (xc S) p = 1 := by
    unfold infillCutoff
    rw [quinticStep_of_one_le (by linarith : (1 : ℝ) ≤ 32 * (‖ζ‖ - 1 / 8)), sub_zero]
  have hunit : cexp (I * (((w : ℝ) * (Complex.arg (-ζ) + π) : ℝ) : ℂ)) =
      (ζ / (‖ζ‖ : ℂ)) ^ w := by
    have heq : I * (((w : ℝ) * (Complex.arg (-ζ) + π) : ℝ) : ℂ) =
        (w : ℂ) * ((Complex.arg (-ζ) : ℂ) * I + (π : ℂ) * I) := by
      push_cast; ring
    rw [heq, Complex.exp_int_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have harg : cexp ((Complex.arg (-ζ) : ℂ) * I) = (-ζ) / (‖ζ‖ : ℂ) := by
      have hsc := Complex.norm_mul_exp_arg_mul_I (-ζ)
      rw [norm_neg] at hsc
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hζ_pos.ne'), mul_comm]
      exact hsc
    rw [harg]
    congr 1
    ring
  have hpow : (conj (frameUSW (xc S))) ^ w * (ζ / (‖ζ‖ : ℂ)) ^ w =
      frameUnitPow (xc S) w p := by
    rw [← mul_zpow]
    change (conj (frameUSW (xc S)) * (ζ / (‖ζ‖ : ℂ))) ^ w =
      (-(-ζ * conj (frameUSW (xc S))) / (‖ζ‖ : ℂ)) ^ w
    congr 1
    ring
  unfold infillFactor annulusPhase
  rw [hcut, one_mul, Complex.ofReal_add, mul_add, Complex.exp_add, ← coneFactor_eq,
    hunit, ← mul_assoc, hpow]

lemma infillFactor_eq_rawSkeleton_mul_coneFactor {δ K_bdy K_coarse c σ₀ : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc θs : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) {z : ℂ} (hz : z ∈ infillDisk δ xc S)
    (hζ : 5 / 32 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖) :
    infillFactor c σ₀ δ xc θs (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding S z =
      rawSkeleton D xc z *
        coneFactor c σ₀ (cellRMid δ S) (θs S)
          (cellSpec δ D.maxLevel D.inDom g₁ xc S).winding z := by
  have hle : ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ ≤ 1 / 4 := by linarith [hz.2]
  have hbd := boxCoords_strict_of_norm_frameZeta_le (hxc S) hle
  have hmax : max |(cellBoxCoords δ S z).1| |(cellBoxCoords δ S z).2| ≤ 7 / 8 :=
    max_le (by linarith [hbd.1]) (by linarith [hbd.2])
  rw [infillFactor_eq_frameUnitPow_mul_coneFactor hζ,
    rawSkeleton_eq_inner_frameUnitPow D hxc hB hz.1 hmax]

/-! ### Section 2: Four-Chart Regularity and `σ₀`-Independent `∂̄` Estimate -/

/-- Explicit `δ`-only constant in `‖∂̄ (infillFactor ...) z₀ 1‖ ≤ infillDerivConst δ / len(S)`. -/
def infillDerivConst (δ : ℝ) : ℝ :=
  2 * (refN δ : ℝ) * (2560 * π + 80) +
    10 * π * (1 + 2 * (refN δ : ℝ)) / coneSlope δ

lemma infillDerivConst_pos (δ : ℝ) : 0 < infillDerivConst δ := by
  unfold infillDerivConst
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hc : 0 < coneSlope δ := coneSlope_pos δ
  positivity

private lemma one_sub_cellRTop_ge_half_len {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) :
    (1 / 2 : ℝ) * (cellAngInt δ S).len ≤ 1 - cellRTop δ S := by
  by_cases hb0 : S.band = 0
  · have htop : cellRTop δ S ≤ 1 / 2 := cellRTop_le_half_of_band_zero hV hb0
    have hlen : (cellAngInt δ S).len ≤ π / 4 := by
      rw [← cellΔθ_eq]; exact cellΔθ_le_pi_div_4 δ S
    linarith [Real.pi_lt_four]
  · have hsub := cellSet_subset_parentCoarse hV (by omega)
    have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S))
      (hsub (edgeMidT_mem_cellSet δ S))
    rw [mem_closedBall_zero_iff, edgeMidT_eq,
      norm_polar ((cellRBot_pos hV).trans (cellRBot_lt_cellRTop δ S)).le] at hnorm
    have htop : 1 / (2 : ℝ) ^ (S.band + 1) ≤ 1 - cellRTop δ S := by
      have : (parentCoarse δ S).rTop = 1 - 1 / (2 : ℝ) ^ (S.band + 1) := rfl
      linarith
    have hcc := colCount_eq_mul_Δθ δ S
    rw [cellΔθ_eq] at hcc
    have hcc_nat : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
      change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
    have hcc1 : (colCount δ S.band : ℝ) = (2 : ℝ) ^ (S.band + 3) * (refN δ : ℝ) := by
      rw [hcc_nat]; push_cast; rfl
    rw [hcc1] at hcc
    have hpow : (2 : ℝ) ^ (S.band + 3) = 4 * (2 : ℝ) ^ (S.band + 1) := by
      rw [show S.band + 3 = (S.band + 1) + 2 by omega, pow_add]; norm_num; ring
    rw [hpow] at hcc
    have hN : (1 : ℝ) ≤ refN δ := by exact_mod_cast refN_pos δ
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (S.band + 1) := by positivity
    have hlen_le : (1 / 2 : ℝ) * (cellAngInt δ S).len ≤ 1 / (2 : ℝ) ^ (S.band + 1) := by
      rw [le_div_iff₀ h2pos]
      nlinarith [Real.pi_lt_four, (cellAngInt δ S).len_pos]
    linarith

private lemma polarWrap_arg_polar {r θ θs : ℝ} (hr : 0 < r) (hθ : |θ - θs| < π) :
    polarWrap θs (Complex.arg (polar r θ)) = θ := by
  have hexp : cexp ((Complex.arg (polar r θ) : ℂ) * I) = cexp ((θ : ℂ) * I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (polar r θ)
    rw [norm_polar hr.le, polar_def] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h1
  have hpw : polarWrap θs (Complex.arg (polar r θ)) = polarWrap θs θ := by
    change θs + Complex.arg (cexp (((Complex.arg (polar r θ) - θs : ℝ) : ℂ) * I)) =
      θs + Complex.arg (cexp (((θ - θs : ℝ) : ℂ) * I))
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, ← Complex.exp_sub, ← sub_mul,
      ← Complex.ofReal_sub]
  rw [hpw, polarWrap_eq_self hθ]

private lemma contDiffAt_arg_of_slit {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hslit : u p ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (fun q ↦ (u q).arg) p := by
  have hlog : ContDiffAt ℝ 2 Complex.log (u p) := by
    have hdo : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun w hw ↦ (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
    exact (((hdo.contDiffOn Complex.isOpen_slitPlane) _ hslit).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds hslit)).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (fun q ↦ (Complex.log (u q)).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p (hlog.comp p hu)
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ (Complex.log_im (u q)).symm)

private lemma abs_fderiv_arg_le_of_slit {u : ℝ × ℝ → ℂ} {p e : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hslit : u p ∈ Complex.slitPlane) :
    |fderiv ℝ (fun q ↦ (u q).arg) p e| ≤ ‖fderiv ℝ u p e‖ / ‖u p‖ := by
  have hlog : HasFDerivAt Complex.log
      ((ContinuousLinearMap.toSpanSingleton ℂ (u p)⁻¹).restrictScalars ℝ) (u p) :=
    (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  have hfd : HasFDerivAt (fun q ↦ (u q).arg) _ p :=
    (Complex.imCLM.hasFDerivAt.comp p (hlog.comp p hu.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (Complex.log_im (u q)).symm)
  rw [hfd.fderiv]
  change |(fderiv ℝ u p e * (u p)⁻¹).im| ≤ _
  calc |(fderiv ℝ u p e * (u p)⁻¹).im|
      ≤ ‖fderiv ℝ u p e * (u p)⁻¹‖ := Complex.abs_im_le_norm _
    _ = ‖fderiv ℝ u p e‖ / ‖u p‖ := by rw [norm_mul, norm_inv, div_eq_mul_inv]

/-- Polar expression for `frameZeta (xc S) (cellBoxCoords δ S (polar r θ))`. -/
private def polarZeta (δ θs_S : ℝ) (S : RefCell) (p : ℝ × ℝ) : ℂ :=
  ((2 * (p.2 - θs_S) / cellΔθ δ S : ℝ) : ℂ) +
    ((2 * (p.1 - cellRMid δ S) / cellΔr δ S : ℝ) : ℂ) * I

private lemma contDiff_polarZeta (δ θs_S : ℝ) (S : RefCell) :
    ContDiff ℝ 2 (polarZeta δ θs_S S) := by
  have hre : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 * (p.2 - θs_S) / cellΔθ δ S) :=
    (contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const _
  have him : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 * (p.1 - cellRMid δ S) / cellΔr δ S) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const _
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

private lemma norm_fderiv_polarZeta (δ θs_S : ℝ) (S : RefCell) (p : ℝ × ℝ) :
    ‖fderiv ℝ (polarZeta δ θs_S S) p (1, 0)‖ = 2 / cellΔr δ S ∧
      ‖fderiv ℝ (polarZeta δ θs_S S) p (0, 1)‖ = 2 / cellΔθ δ S := by
  have hre_fd := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    (hasFDerivAt_const θs_S p)).const_mul 2).mul_const (cellΔθ δ S)⁻¹
  have him_fd := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    (hasFDerivAt_const (cellRMid δ S) p)).const_mul 2).mul_const (cellΔr δ S)⁻¹
  have hre_fd' := hre_fd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv (2 * (q.2 - θs_S)) (cellΔθ δ S))
  have him_fd' := him_fd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv (2 * (q.1 - cellRMid δ S)) (cellΔr δ S))
  have hfd := (Complex.ofRealCLM.hasFDerivAt.comp p hre_fd').add
    ((Complex.ofRealCLM.hasFDerivAt.comp p him_fd').mul_const I)
  have hfun : ((Complex.ofRealCLM ∘ fun q : ℝ × ℝ ↦ 2 * (q.2 - θs_S) / cellΔθ δ S) +
      fun q : ℝ × ℝ ↦ (Complex.ofRealCLM ∘ fun q : ℝ × ℝ ↦
        2 * (q.1 - cellRMid δ S) / cellΔr δ S) q * I) = polarZeta δ θs_S S := rfl
  rw [hfun] at hfd
  rw [hfd.fderiv]
  have hΔr := cellΔr_pos δ S
  have hΔθ := cellΔθ_pos δ S
  constructor
  · change ‖(((cellΔθ δ S)⁻¹ * (2 * (0 - 0)) : ℝ) : ℂ) +
        I * (((cellΔr δ S)⁻¹ * (2 * (1 - 0)) : ℝ) : ℂ)‖ = _
    rw [sub_self, mul_zero, mul_zero, Complex.ofReal_zero, zero_add, sub_zero, mul_one,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_pos hΔr, abs_two, mul_comm, div_eq_mul_inv]
  · change ‖(((cellΔθ δ S)⁻¹ * (2 * (1 - 0)) : ℝ) : ℂ) +
        I * (((cellΔr δ S)⁻¹ * (2 * (0 - 0)) : ℝ) : ℂ)‖ = _
    rw [sub_self, mul_zero, mul_zero, Complex.ofReal_zero, mul_zero, add_zero, sub_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hΔθ, abs_two,
      mul_comm, div_eq_mul_inv]

private lemma contDiffAt_and_fderiv_norm_polarZeta {δ θs_S : ℝ} {S : RefCell} {p : ℝ × ℝ}
    (hζ : polarZeta δ θs_S S p ≠ 0) :
    ContDiffAt ℝ 2 (fun q ↦ ‖polarZeta δ θs_S S q‖) p ∧
      |fderiv ℝ (fun q ↦ ‖polarZeta δ θs_S S q‖) p (1, 0)| ≤ 2 / cellΔr δ S ∧
      |fderiv ℝ (fun q ↦ ‖polarZeta δ θs_S S q‖) p (0, 1)| ≤ 2 / cellΔθ δ S := by
  let a : ℝ × ℝ → ℝ := fun q ↦ 2 * (q.2 - θs_S) / cellΔθ δ S
  let b : ℝ × ℝ → ℝ := fun q ↦ 2 * (q.1 - cellRMid δ S) / cellΔr δ S
  have ha_cd : ContDiff ℝ 2 a := (contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const _
  have hb_cd : ContDiff ℝ 2 b := (contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const _
  have hsq_pos : 0 < a p ^ 2 + b p ^ 2 := by
    by_contra hle; push Not at hle
    apply hζ
    have h1 : a p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p)]
    have h2 : b p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p)]
    simp [polarZeta, show 2 * (p.2 - θs_S) / cellΔθ δ S = 0 from h1,
      show 2 * (p.1 - cellRMid δ S) / cellΔr δ S = 0 from h2]
  have hnorm_eq : ∀ q, Real.sqrt (a q ^ 2 + b q ^ 2) = ‖polarZeta δ θs_S S q‖ := fun q ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [polarZeta, a, b, sq]
  have hcd : ContDiffAt ℝ 2 (fun q ↦ ‖polarZeta δ θs_S S q‖) p :=
    ((contDiffAt_sqrt hsq_pos.ne').comp p
      ((ha_cd.pow 2).add (hb_cd.pow 2)).contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (hnorm_eq q).symm)
  have ha_fd := ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    (hasFDerivAt_const θs_S p)).const_mul 2).mul_const (cellΔθ δ S)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv (2 * (q.2 - θs_S)) (cellΔθ δ S))
  have hb_fd := ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
    (hasFDerivAt_const (cellRMid δ S) p)).const_mul 2).mul_const
      (cellΔr δ S)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv (2 * (q.1 - cellRMid δ S)) (cellΔr δ S))
  have hsq_fd := (ha_fd.pow 2).add (hb_fd.pow 2)
  have hfd := ((hasDerivAt_sqrt hsq_pos.ne').hasFDerivAt.comp p hsq_fd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ (hnorm_eq q).symm)
  set r := Real.sqrt (a p ^ 2 + b p ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = a p ^ 2 + b p ^ 2 := Real.sq_sqrt hsq_pos.le
  have hΔr := cellΔr_pos δ S
  have hΔθ := cellΔθ_pos δ S
  refine ⟨hcd, ?_, ?_⟩
  · rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, mul_zero, mul_one, zero_add]
    have hval : 2 * b p * ((cellΔr δ S)⁻¹ * 2) * (1 / (2 * r)) =
        (b p / r) * (2 / cellΔr δ S) := by field_simp [hr_pos.ne', hΔr.ne']
    rw [show 2 * (2 * (p.1 - cellRMid δ S) / cellΔr δ S) * ((cellΔr δ S)⁻¹ * 2) * (1 / (2 * r)) =
      2 * b p * ((cellΔr δ S)⁻¹ * 2) * (1 / (2 * r)) from rfl, hval, abs_mul, abs_div,
      abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < 2 / cellΔr δ S)]
    have hbr : |b p| / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have : b p ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (a p)]
      nlinarith [sq_abs (b p)]
    nlinarith [div_pos zero_lt_two hΔr]
  · rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, mul_zero, mul_one, add_zero]
    have hval : 2 * a p * ((cellΔθ δ S)⁻¹ * 2) * (1 / (2 * r)) =
        (a p / r) * (2 / cellΔθ δ S) := by field_simp [hr_pos.ne', hΔθ.ne']
    rw [show 2 * (2 * (p.2 - θs_S) / cellΔθ δ S) * ((cellΔθ δ S)⁻¹ * 2) * (1 / (2 * r)) =
      2 * a p * ((cellΔθ δ S)⁻¹ * 2) * (1 / (2 * r)) from rfl, hval, abs_mul, abs_div,
      abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < 2 / cellΔθ δ S)]
    have har : |a p| / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have : a p ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (b p)]
      nlinarith [sq_abs (a p)]
    nlinarith [div_pos zero_lt_two hΔθ]

/-- Unified `C²` regularity and directional derivative bound for `c₀ * cexp (I * (χ * ψ))`. -/
private lemma contDiffAt_and_fderiv_exp_cutoff_mul {c₀ : ℂ} {χ ψ : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {Mχr Mχθ Mψ Mψr Mψθ : ℝ}
    (hc₀ : ‖c₀‖ = 1) (hχ_cd : ContDiffAt ℝ 2 χ p₀) (hψ_cd : ContDiffAt ℝ 2 ψ p₀)
    (hχ_le : |χ p₀| ≤ 1) (hψ_le : |ψ p₀| ≤ Mψ)
    (hMχr : 0 ≤ Mχr) (hMχθ : 0 ≤ Mχθ)
    (hχr : |fderiv ℝ χ p₀ (1, 0)| ≤ Mχr) (hχθ : |fderiv ℝ χ p₀ (0, 1)| ≤ Mχθ)
    (hψr : |fderiv ℝ ψ p₀ (1, 0)| ≤ Mψr) (hψθ : |fderiv ℝ ψ p₀ (0, 1)| ≤ Mψθ) :
    let F : ℝ × ℝ → ℂ := fun q ↦ c₀ * cexp (I * ((χ q * ψ q : ℝ) : ℂ))
    ContDiffAt ℝ 2 F p₀ ∧
      ‖fderiv ℝ F p₀ (1, 0)‖ ≤ Mχr * Mψ + Mψr ∧
      ‖fderiv ℝ F p₀ (0, 1)‖ ≤ Mχθ * Mψ + Mψθ := by
  intro F
  have hφ_cd : ContDiffAt ℝ 2 (fun q ↦ χ q * ψ q) p₀ := hχ_cd.mul hψ_cd
  have hcd : ContDiffAt ℝ 2 F p₀ :=
    contDiffAt_const.mul
      (((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).contDiffAt.comp p₀
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ hφ_cd)))
  have hφ_fd := (hχ_cd.differentiableAt (by norm_num)).hasFDerivAt.mul
    (hψ_cd.differentiableAt (by norm_num)).hasFDerivAt
  have h1_fd := (Complex.ofRealCLM.hasFDerivAt.comp p₀ hφ_fd).const_mul I
  have hexp_fd := (Complex.hasDerivAt_exp
    (I * ((χ p₀ * ψ p₀ : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ
  have hF_fd := (hexp_fd.comp p₀ h1_fd).const_mul c₀
  have hfun : (fun q ↦ c₀ * (cexp ∘ fun q ↦ I * (Complex.ofRealCLM ∘ (χ * ψ)) q) q) = F := rfl
  rw [hfun] at hF_fd
  have hnorm_v : ∀ v : ℝ × ℝ,
      ‖fderiv ℝ F p₀ v‖ ≤ |fderiv ℝ χ p₀ v| * |ψ p₀| + |χ p₀| * |fderiv ℝ ψ p₀ v| := by
    intro v
    rw [hF_fd.fderiv]
    change ‖c₀ * ((I * ((χ p₀ * fderiv ℝ ψ p₀ v + ψ p₀ * fderiv ℝ χ p₀ v : ℝ) : ℂ)) *
      cexp (I * ((χ p₀ * ψ p₀ : ℝ) : ℂ)))‖ ≤ _
    rw [norm_mul, hc₀, one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs,
      show ‖cexp (I * ((χ p₀ * ψ p₀ : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]
    calc |χ p₀ * fderiv ℝ ψ p₀ v + ψ p₀ * fderiv ℝ χ p₀ v|
        ≤ |χ p₀ * fderiv ℝ ψ p₀ v| + |ψ p₀ * fderiv ℝ χ p₀ v| := abs_add_le _ _
      _ = |fderiv ℝ χ p₀ v| * |ψ p₀| + |χ p₀| * |fderiv ℝ ψ p₀ v| := by
          rw [abs_mul, abs_mul]; ring
  refine ⟨hcd, ?_, ?_⟩
  · calc ‖fderiv ℝ F p₀ (1, 0)‖
        ≤ |fderiv ℝ χ p₀ (1, 0)| * |ψ p₀| + |χ p₀| * |fderiv ℝ ψ p₀ (1, 0)| := hnorm_v (1, 0)
      _ ≤ Mχr * Mψ + 1 * Mψr := add_le_add
          (mul_le_mul hχr hψ_le (abs_nonneg _) hMχr)
          (mul_le_mul hχ_le hψr (abs_nonneg _) zero_le_one)
      _ = Mχr * Mψ + Mψr := by ring
  · calc ‖fderiv ℝ F p₀ (0, 1)‖
        ≤ |fderiv ℝ χ p₀ (0, 1)| * |ψ p₀| + |χ p₀| * |fderiv ℝ ψ p₀ (0, 1)| := hnorm_v (0, 1)
      _ ≤ Mχθ * Mψ + 1 * Mψθ := add_le_add
          (mul_le_mul hχθ hψ_le (abs_nonneg _) hMχθ)
          (mul_le_mul hχ_le hψθ (abs_nonneg _) zero_le_one)
      _ = Mχθ * Mψ + Mψθ := by ring

/-- Polar pullback of `infillFactor`, automatically `2π`-periodic in `θ`. -/
private def infillPolar (c σ₀ δ : ℝ) (xc θs : RefCell → ℝ) (w : ℤ) (S : RefCell)
    (p : ℝ × ℝ) : ℂ :=
  infillFactor c σ₀ δ xc θs w S (polar p.1 p.2)

private lemma isPolarPeriodic_infillPolar (c σ₀ δ : ℝ) (xc θs : RefCell → ℝ) (w : ℤ)
    (S : RefCell) : IsPolarPeriodic (infillPolar c σ₀ δ xc θs w S) := fun r θ ↦ by
  unfold infillPolar
  rw [polar_add_two_pi]

private lemma fromPolar_infillPolar (c σ₀ δ : ℝ) (xc θs : RefCell → ℝ) (w : ℤ) (S : RefCell) :
    fromPolar (infillPolar c σ₀ δ xc θs w S) = infillFactor c σ₀ δ xc θs w S := by
  ext z
  change infillPolar c σ₀ δ xc θs w S (‖z‖, Complex.arg z) = infillFactor c σ₀ δ xc θs w S z
  simp only [infillPolar, polar_def, Complex.norm_mul_exp_arg_mul_I]

/-- **Regularity and `σ₀`-Independent `∂̄` Estimate for `infillFactor`**: on `infillDisk δ xc S`,
`infillFactor` is `C²` and satisfies
`‖∂̄ (infillFactor ...) z₀ 1‖ ≤ infillDerivConst δ / (cellAngInt δ S).len`. -/
theorem contDiffAt_and_dbar_infillFactor {δ σ₀ : ℝ} {K₀ : ℕ} {xc θs : RefCell → ℝ} {w : ℤ}
    {S : RefCell} {z₀ : ℂ}
    (hV : ValidCell δ K₀ S) (hσ₀ : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / (2 : ℝ) ^ (K₀ + 2))
    (hθs : θs S ∈ (coneQuarterInt δ S).toSet)
    (hxc : xc S = 2 * (θs S - cellθMid δ S) / cellΔθ δ S)
    (hw : |w| ≤ 5) (hz₀ : z₀ ∈ infillDisk δ xc S) :
    ContDiffAt ℝ 2 (infillFactor (coneSlope δ) σ₀ δ xc θs w S) z₀ ∧
      ‖TauCeti.conjWirtingerDeriv (infillFactor (coneSlope δ) σ₀ δ xc θs w S) z₀ 1‖ ≤
        infillDerivConst δ / (cellAngInt δ S).len := by
  have hxc_bd : -1 / 2 ≤ xc S ∧ xc S ≤ 0 := by
    rw [hxc]; exact xc_mem_Icc_of_mem_coneQuarterInt hθs
  -- Inner constant disk `‖ζ₀‖ < 1 / 8`: `infillFactor` is locally constant
  by_cases hinner : ‖frameZeta (xc S) (cellBoxCoords δ S z₀)‖ < 1 / 8
  · have hcont_bc : ContinuousAt (cellBoxCoords δ S) z₀ :=
      (contDiffAt_cellBoxCoords hV hz₀.1).continuousAt
    have hcont_fz : Continuous (frameZeta (xc S)) := by
      change Continuous (fun p : ℝ × ℝ ↦ ((p.1 - xc S : ℝ) : ℂ) + (p.2 : ℂ) * I)
      exact (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hnhd : {z : ℂ | ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < 1 / 8} ∈ 𝓝 z₀ :=
      ((continuous_norm.comp hcont_fz).continuousAt.comp hcont_bc).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hinner)
    have hev : infillFactor (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 z₀]
        fun _ ↦ (conj (frameUSW (xc S))) ^ w := by
      filter_upwards [hnhd] with z hz
      unfold infillFactor infillCutoff
      rw [quinticStep_of_nonpos (by linarith : 32 * (‖frameZeta (xc S) (cellBoxCoords δ S z)‖ -
        1 / 8) ≤ 0), sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcd : ContDiffAt ℝ 2 (infillFactor (coneSlope δ) σ₀ δ xc θs w S) z₀ :=
      contDiffAt_const.congr_of_eventuallyEq hev
    have hdbar : TauCeti.conjWirtingerDeriv
        (infillFactor (coneSlope δ) σ₀ δ xc θs w S) z₀ 1 = 0 := by
      rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
      exact conjWirtingerDeriv_holo_apply (differentiableAt_const _)
    refine ⟨hcd, ?_⟩
    rw [hdbar, norm_zero]
    exact div_nonneg (infillDerivConst_pos δ).le (cellAngInt δ S).len_pos.le
  -- Outer annulus `1 / 8 ≤ ‖ζ₀‖ < 3 / 16`: polar 4-chart cover
  push Not at hinner
  rcases hz₀.1 with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
  have hle_box : ‖frameZeta (xc S) (cellBoxCoords δ S (polar r₀ θ₀))‖ ≤ 1 / 4 := by
    linarith [hz₀.2]
  have hbd_box := boxCoords_strict_of_norm_frameZeta_le hxc_bd hle_box
  have hstr := (mem_cellSet_strict_polar_iff hV hr₀ hθ₀).mp
    ⟨by linarith [hbd_box.1], by linarith [hbd_box.2]⟩
  have hr₀_pos : 0 < r₀ := (cellRBot_pos hV).trans hstr.2.2.1
  have hΔr := cellΔr_pos δ S
  have hΔθ := cellΔθ_pos δ S
  have hlen_pos := (cellAngInt δ S).len_pos
  -- Open polar rectangle strictly inside `cellSet δ S`
  let U_rect : Set (ℝ × ℝ) :=
    Ioo (cellRBot δ S) (cellRTop δ S) ×ˢ Ioo (cellAngInt δ S).left (cellAngInt δ S).right
  have hU_open : IsOpen U_rect := isOpen_Ioo.prod isOpen_Ioo
  have hU_mem : (r₀, θ₀) ∈ U_rect := ⟨⟨hstr.2.2.1, hstr.2.2.2⟩, ⟨hstr.1, hstr.2.1⟩⟩
  have hζ_eq_on : ∀ p ∈ U_rect,
      frameZeta (xc S) (cellBoxCoords δ S (polar p.1 p.2)) = polarZeta δ (θs S) S p := by
    intro p hp
    have hrp : p.1 ∈ Icc (cellRBot δ S) (cellRTop δ S) := ⟨hp.1.1.le, hp.1.2.le⟩
    have hθp : p.2 ∈ (cellAngInt δ S).toIcc := ⟨hp.2.1.le, hp.2.2.le⟩
    rw [cellBoxCoords_polar_mem hV hrp hθp]
    change (((2 * (p.2 - cellθMid δ S) / cellΔθ δ S - xc S : ℝ) : ℂ) +
      ((2 * (p.1 - cellRMid δ S) / cellΔr δ S : ℝ) : ℂ) * I) = polarZeta δ (θs S) S p
    unfold polarZeta
    rw [hxc]
    congr 2; ring
  have hpw_on : ∀ p ∈ U_rect, polarWrap (θs S) (Complex.arg (polar p.1 p.2)) = p.2 := by
    intro p hp
    have hrp_pos : 0 < p.1 := (cellRBot_pos hV).trans hp.1.1
    have hθs_in := coneQuarterInt_toSet_subset_cellAngInt δ S hθs
    have hsub := (cellAngInt δ S).right_sub_left
    have hdiff : |p.2 - θs S| < π := by
      have hle : |p.2 - θs S| ≤ (cellAngInt δ S).len := by
        rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hθs_in.1, hθs_in.2]
      rw [← cellΔθ_eq] at hle
      linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
    exact polarWrap_arg_polar hrp_pos hdiff
  -- `polarZeta` at `(r₀, θ₀)` has norm `≥ 1/8`
  have hζ₀_eq : frameZeta (xc S) (cellBoxCoords δ S (polar r₀ θ₀)) =
      polarZeta δ (θs S) S (r₀, θ₀) := hζ_eq_on (r₀, θ₀) hU_mem
  have hζ₀_ge : 1 / 8 ≤ ‖polarZeta δ (θs S) S (r₀, θ₀)‖ := by rwa [← hζ₀_eq]
  have hζ₀_ne : polarZeta δ (θs S) S (r₀, θ₀) ≠ 0 := norm_pos_iff.mp (by linarith)
  -- Smooth cutoff `χ_pol` and its derivatives at `(r₀, θ₀)`
  let χ_pol : ℝ × ℝ → ℝ := fun p ↦ 1 - quinticStep (32 * (‖polarZeta δ (θs S) S p‖ - 1 / 8))
  obtain ⟨hn_cd, hn_r, hn_θ⟩ := contDiffAt_and_fderiv_norm_polarZeta hζ₀_ne
  have hχ_cd : ContDiffAt ℝ 2 χ_pol (r₀, θ₀) :=
    contDiffAt_const.sub (contDiff_quinticStep.contDiffAt.comp (r₀, θ₀)
      (contDiffAt_const.mul (hn_cd.sub contDiffAt_const)))
  have hχ_le : |χ_pol (r₀, θ₀)| ≤ 1 := by
    have hq := quinticStep_mem_Icc (32 * (‖polarZeta δ (θs S) S (r₀, θ₀)‖ - 1 / 8))
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  have hχ_fd_le : ∀ v : ℝ × ℝ,
      |fderiv ℝ χ_pol (r₀, θ₀) v| ≤
        64 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) v| := by
    intro v
    have h1 := ((hn_cd.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hasFDerivAt_const (1 / 8 : ℝ) (r₀, θ₀))).const_mul (32 : ℝ)
    have h2 := (hasDerivAt_quinticStep _).hasFDerivAt.comp (r₀, θ₀) h1
    have h3 : HasFDerivAt χ_pol _ (r₀, θ₀) := (hasFDerivAt_const (1 : ℝ) (r₀, θ₀)).sub h2
    rw [h3.fderiv]
    change |0 - 32 * (fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) v - 0) *
      quinticStepDeriv (32 * (‖polarZeta δ (θs S) S (r₀, θ₀)‖ - 1 / 8))| ≤ _
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have hqd := abs_quinticStepDeriv_le (32 * (‖polarZeta δ (θs S) S (r₀, θ₀)‖ - 1 / 8))
    calc 32 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) v| *
            |quinticStepDeriv (32 * (‖polarZeta δ (θs S) S (r₀, θ₀)‖ - 1 / 8))|
        ≤ 32 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) v| * 2 :=
          mul_le_mul_of_nonneg_left hqd (by positivity)
      _ = 64 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) v| := by ring
  have hχ_r : |fderiv ℝ χ_pol (r₀, θ₀) (1, 0)| ≤ 128 / cellΔr δ S :=
    calc |fderiv ℝ χ_pol (r₀, θ₀) (1, 0)|
        ≤ 64 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) (1, 0)| := hχ_fd_le (1, 0)
      _ ≤ 64 * (2 / cellΔr δ S) := mul_le_mul_of_nonneg_left hn_r (by norm_num)
      _ = 128 / cellΔr δ S := by ring
  have hχ_θ : |fderiv ℝ χ_pol (r₀, θ₀) (0, 1)| ≤ 128 / cellΔθ δ S :=
    calc |fderiv ℝ χ_pol (r₀, θ₀) (0, 1)|
        ≤ 64 * |fderiv ℝ (fun q ↦ ‖polarZeta δ (θs S) S q‖) (r₀, θ₀) (0, 1)| := hχ_fd_le (0, 1)
      _ ≤ 64 * (2 / cellΔθ δ S) := mul_le_mul_of_nonneg_left hn_θ (by norm_num)
      _ = 128 / cellΔθ δ S := by ring
  -- `W(r₀)` lower bound independent of `σ₀`
  have hW_pos : 0 < coneWidth (coneSlope δ) σ₀ r₀ := coneWidth_pos (coneSlope_pos δ) hσ₀ r₀
  have hW_ge : (coneSlope δ / 2) * (cellAngInt δ S).len ≤ coneWidth (coneSlope δ) σ₀ r₀ := by
    have h1 : (1 / 2 : ℝ) * (cellAngInt δ S).len ≤ 1 - r₀ :=
      (one_sub_cellRTop_ge_half_len hV).trans (by linarith [hr₀.2])
    have h2 : 1 - r₀ ≤ Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) :=
      calc 1 - r₀ = Real.sqrt ((1 - r₀) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σ₀])
    have hc_pos := coneSlope_pos δ
    change _ ≤ coneSlope δ * Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2)
    calc (coneSlope δ / 2) * (cellAngInt δ S).len
        = coneSlope δ * ((1 / 2 : ℝ) * (cellAngInt δ S).len) := by ring
      _ ≤ coneSlope δ * Real.sqrt ((1 - r₀) ^ 2 + σ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hc_pos.le
  have h10pi_W : 10 * π / coneWidth (coneSlope δ) σ₀ r₀ ≤
      (20 * π / coneSlope δ) / (cellAngInt δ S).len := by
    have hc_pos := coneSlope_pos δ
    rw [div_le_div_iff₀ hW_pos hlen_pos, div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    calc 10 * π * (cellAngInt δ S).len * coneSlope δ
        = 20 * π * ((coneSlope δ / 2) * (cellAngInt δ S).len) := by ring
      _ ≤ 20 * π * coneWidth (coneSlope δ) σ₀ r₀ :=
          mul_le_mul_of_nonneg_left hW_ge (by positivity)
  -- Existence of a smooth chart `ψ` matching `annulusPhase` near `(r₀, θ₀)`
  have hchart : ∃ ψ : ℝ × ℝ → ℝ,
      infillPolar (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 (r₀, θ₀)]
        (fun p ↦ (conj (frameUSW (xc S))) ^ w * cexp (I * ((χ_pol p * ψ p : ℝ) : ℂ))) ∧
      ContDiffAt ℝ 2 ψ (r₀, θ₀) ∧
      |ψ (r₀, θ₀)| ≤ 20 * π ∧
      |fderiv ℝ ψ (r₀, θ₀) (1, 0)| ≤
        80 / cellΔr δ S + 10 * π / coneWidth (coneSlope δ) σ₀ r₀ ∧
      |fderiv ℝ ψ (r₀, θ₀) (0, 1)| ≤
        80 / cellΔθ δ S + 10 * π / coneWidth (coneSlope δ) σ₀ r₀ := by
    have hwR : |(w : ℝ)| ≤ 5 := by exact_mod_cast hw
    have harg_pi : ∀ z : ℂ, |Complex.arg z + π| ≤ 2 * π := fun z ↦ by
      rw [abs_le]; constructor <;> linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z]
    have hcd_pz : ContDiffAt ℝ 2 (polarZeta δ (θs S) S) (r₀, θ₀) :=
      (contDiff_polarZeta δ (θs S) S).contDiffAt
    have hfd_pz := norm_fderiv_polarZeta δ (θs S) S (r₀, θ₀)
    have harg_bd : ∀ {u : ℝ × ℝ → ℂ} (hu_cd : ContDiffAt ℝ 2 u (r₀, θ₀))
        (hslit : u (r₀, θ₀) ∈ Complex.slitPlane)
        (hnu : ‖u (r₀, θ₀)‖ = ‖polarZeta δ (θs S) S (r₀, θ₀)‖)
        (hfr : ‖fderiv ℝ u (r₀, θ₀) (1, 0)‖ = 2 / cellΔr δ S)
        (hfθ : ‖fderiv ℝ u (r₀, θ₀) (0, 1)‖ = 2 / cellΔθ δ S) (C_shift : ℝ),
        ContDiffAt ℝ 2 (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) (r₀, θ₀) ∧
        |fderiv ℝ (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) (r₀, θ₀) (1, 0)| ≤
          80 / cellΔr δ S ∧
        |fderiv ℝ (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) (r₀, θ₀) (0, 1)| ≤
          80 / cellΔθ δ S := by
      intro u hu_cd hslit hnu hfr hfθ C_shift
      have ha_cd := contDiffAt_arg_of_slit hu_cd hslit
      have hcd' : ContDiffAt ℝ 2 (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) (r₀, θ₀) :=
        contDiffAt_const.mul (ha_cd.add contDiffAt_const)
      have hfd' : HasFDerivAt (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) _ (r₀, θ₀) :=
        ((ha_cd.differentiableAt (by norm_num)).hasFDerivAt.add
          (hasFDerivAt_const C_shift (r₀, θ₀))).const_mul (w : ℝ)
      have hstep : ∀ e : ℝ × ℝ,
          |fderiv ℝ (fun q ↦ (w : ℝ) * (Complex.arg (u q) + C_shift)) (r₀, θ₀) e| ≤
            |(w : ℝ)| * (‖fderiv ℝ u (r₀, θ₀) e‖ / ‖polarZeta δ (θs S) S (r₀, θ₀)‖) := by
        intro e
        rw [hfd'.fderiv]
        change |(w : ℝ) * (fderiv ℝ (fun q ↦ (u q).arg) (r₀, θ₀) e + 0)| ≤ _
        rw [add_zero, abs_mul]
        have h1 := abs_fderiv_arg_le_of_slit (e := e) (hu_cd.differentiableAt (by norm_num)) hslit
        rw [hnu] at h1
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      refine ⟨hcd', ?_, ?_⟩
      · refine (hstep (1, 0)).trans ?_
        rw [hfr]
        have hinv : (2 / cellΔr δ S) / ‖polarZeta δ (θs S) S (r₀, θ₀)‖ ≤ 16 / cellΔr δ S := by
          rw [div_le_div_iff₀ (by linarith) hΔr, div_mul_cancel₀ 2 hΔr.ne']
          linarith [hζ₀_ge]
        calc |(w : ℝ)| * ((2 / cellΔr δ S) / ‖polarZeta δ (θs S) S (r₀, θ₀)‖)
            ≤ 5 * (16 / cellΔr δ S) := mul_le_mul hwR hinv (by positivity) (by norm_num)
          _ = 80 / cellΔr δ S := by ring
      · refine (hstep (0, 1)).trans ?_
        rw [hfθ]
        have hinv : (2 / cellΔθ δ S) / ‖polarZeta δ (θs S) S (r₀, θ₀)‖ ≤ 16 / cellΔθ δ S := by
          rw [div_le_div_iff₀ (by linarith) hΔθ, div_mul_cancel₀ 2 hΔθ.ne']
          linarith [hζ₀_ge]
        calc |(w : ℝ)| * ((2 / cellΔθ δ S) / ‖polarZeta δ (θs S) S (r₀, θ₀)‖)
            ≤ 5 * (16 / cellΔθ δ S) := mul_le_mul hwR hinv (by positivity) (by norm_num)
          _ = 80 / cellΔθ δ S := by ring
    have hneg_fd : ‖fderiv ℝ (fun q ↦ -polarZeta δ (θs S) S q) (r₀, θ₀) (1, 0)‖ = 2 / cellΔr δ S ∧
        ‖fderiv ℝ (fun q ↦ -polarZeta δ (θs S) S q) (r₀, θ₀) (0, 1)‖ = 2 / cellΔθ δ S := by
      have hfd : HasFDerivAt (fun q ↦ -polarZeta δ (θs S) S q) _ (r₀, θ₀) :=
        (hcd_pz.differentiableAt (by norm_num)).hasFDerivAt.neg
      rw [hfd.fderiv]
      simp only [neg_apply, norm_neg]
      exact hfd_pz
    -- 4-chart case split on `polarZeta δ (θs S) S (r₀, θ₀)`
    by_cases him_pos : 0 < (polarZeta δ (θs S) S (r₀, θ₀)).im
    · -- Chart U (`ζ.im > 0`, i.e., `r > cellRMid δ S`)
      let ψ : ℝ × ℝ → ℝ := fun q ↦
        (w : ℝ) * (Complex.arg (-polarZeta δ (θs S) S q) + π) +
          conePhaseSmooth (coneSlope δ) σ₀ (θs S) w q
      have hslit : -polarZeta δ (θs S) S (r₀, θ₀) ∈ Complex.slitPlane :=
        Or.inr (by simp [him_pos.ne'])
      obtain ⟨ha_cd, ha_r, ha_θ⟩ := harg_bd hcd_pz.neg hslit (norm_neg _) hneg_fd.1 hneg_fd.2 π
      obtain ⟨hc_cd, hc_r, hc_θ⟩ := contDiffAt_and_fderiv_conePhaseSmooth
        (θs := θs S) (r₀ := r₀) (θ₀ := θ₀) (coneSlope_pos δ) (coneSlope_le_half δ) hσ₀ hw
      have hψ_cd : ContDiffAt ℝ 2 ψ (r₀, θ₀) := ha_cd.add hc_cd
      have hψ_bd : |ψ (r₀, θ₀)| ≤ 20 * π := by
        have h2 : |(w : ℝ) * (Complex.arg (-polarZeta δ (θs S) S (r₀, θ₀)) + π)| ≤ 10 * π := by
          rw [abs_mul]
          calc |(w : ℝ)| * |Complex.arg (-polarZeta δ (θs S) S (r₀, θ₀)) + π|
              ≤ 5 * (2 * π) := mul_le_mul hwR (harg_pi _) (abs_nonneg _) (by norm_num)
            _ = 10 * π := by ring
        have h3 : |conePhaseSmooth (coneSlope δ) σ₀ (θs S) w (r₀, θ₀)| ≤ 10 * π := by
          set u₀ : ℝ := ((θ₀ - θs S) / coneWidth (coneSlope δ) σ₀ r₀ + 1) / 2
          change |2 * π * (w : ℝ) * (1 - quinticStep u₀)| ≤ 10 * π
          have hq := quinticStep_mem_Icc u₀
          have h1q : |1 - quinticStep u₀| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
          calc 2 * π * |(w : ℝ)| * |1 - quinticStep u₀|
              ≤ (2 * π * 5) * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left hwR (by positivity)) h1q (abs_nonneg _) (by positivity)
            _ = 10 * π := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have hψ_fd : HasFDerivAt ψ _ (r₀, θ₀) :=
        (ha_cd.differentiableAt (by norm_num)).hasFDerivAt.add
          (hc_cd.differentiableAt (by norm_num)).hasFDerivAt
      have hev : infillPolar (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 (r₀, θ₀)]
          (fun p ↦ (conj (frameUSW (xc S))) ^ w * cexp (I * ((χ_pol p * ψ p : ℝ) : ℂ))) := by
        have hopen : IsOpen (U_rect ∩ {p : ℝ × ℝ | cellRMid δ S < p.1}) :=
          hU_open.inter (isOpen_lt continuous_const continuous_fst)
        have hrm_lt : cellRMid δ S < r₀ := by
          have him_eq : (polarZeta δ (θs S) S (r₀, θ₀)).im =
              2 * (r₀ - cellRMid δ S) / cellΔr δ S := by simp [polarZeta]
          rw [him_eq, div_pos_iff_of_pos_right hΔr] at him_pos; linarith
        filter_upwards [hopen.mem_nhds ⟨hU_mem, hrm_lt⟩] with p ⟨hpU, hpr⟩
        have hrp_pos : 0 < p.1 := (cellRBot_pos hV).trans hpU.1.1
        unfold infillPolar infillFactor infillCutoff annulusPhase
        rw [hζ_eq_on p hpU]
        have hnorm_p : ‖polar p.1 p.2‖ = p.1 := norm_polar hrp_pos.le p.2
        rw [conePhase_of_gt (by rwa [hnorm_p]), hnorm_p, hpw_on p hpU]
        rfl
      refine ⟨ψ, hev, hψ_cd, hψ_bd, ?_, ?_⟩
      · rw [hψ_fd.fderiv]; simp only [FunLike.coe_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add ha_r hc_r)
      · rw [hψ_fd.fderiv]; simp only [FunLike.coe_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add ha_θ hc_θ)
    · by_cases him_neg : (polarZeta δ (θs S) S (r₀, θ₀)).im < 0
      · -- Chart D (`ζ.im < 0`, i.e., `r < cellRMid δ S`)
        let ψ : ℝ × ℝ → ℝ := fun q ↦ (w : ℝ) * (Complex.arg (-polarZeta δ (θs S) S q) + π)
        have hslit : -polarZeta δ (θs S) S (r₀, θ₀) ∈ Complex.slitPlane :=
          Or.inr (by simp [him_neg.ne])
        obtain ⟨ha_cd, ha_r, ha_θ⟩ := harg_bd hcd_pz.neg hslit (norm_neg _) hneg_fd.1 hneg_fd.2 π
        have hψ_bd : |ψ (r₀, θ₀)| ≤ 20 * π := by
          dsimp only [ψ]; rw [abs_mul]
          calc |(w : ℝ)| * |Complex.arg (-polarZeta δ (θs S) S (r₀, θ₀)) + π|
              ≤ 5 * (2 * π) := mul_le_mul hwR (harg_pi _) (abs_nonneg _) (by norm_num)
            _ ≤ 20 * π := by linarith [Real.pi_pos]
        have hev : infillPolar (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 (r₀, θ₀)]
            (fun p ↦ (conj (frameUSW (xc S))) ^ w * cexp (I * ((χ_pol p * ψ p : ℝ) : ℂ))) := by
          have hopen : IsOpen (U_rect ∩ {p : ℝ × ℝ | p.1 < cellRMid δ S}) :=
            hU_open.inter (isOpen_lt continuous_fst continuous_const)
          have hrm_gt : r₀ < cellRMid δ S := by
            have him_eq : (polarZeta δ (θs S) S (r₀, θ₀)).im =
                2 * (r₀ - cellRMid δ S) / cellΔr δ S := by simp [polarZeta]
            rw [him_eq, div_neg_iff] at him_neg
            rcases him_neg with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
          filter_upwards [hopen.mem_nhds ⟨hU_mem, hrm_gt⟩] with p ⟨hpU, hpr⟩
          have hrp_pos : 0 < p.1 := (cellRBot_pos hV).trans hpU.1.1
          unfold infillPolar infillFactor infillCutoff annulusPhase
          rw [hζ_eq_on p hpU, conePhase_of_le (by rw [norm_polar hrp_pos.le]; exact hpr.le),
            add_zero]
        refine ⟨ψ, hev, ha_cd, hψ_bd,
          ha_r.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos]),
          ha_θ.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos])⟩
      · -- `ζ.im = 0`, so `|ζ.re| = ‖ζ‖ ≥ 1/8 > 1/16`: either Chart R or Chart L
        have him_eq0 : (polarZeta δ (θs S) S (r₀, θ₀)).im = 0 := by linarith
        have hre_abs : |(polarZeta δ (θs S) S (r₀, θ₀)).re| =
            ‖polarZeta δ (θs S) S (r₀, θ₀)‖ := by
          rw [Complex.norm_def, Complex.normSq_apply, him_eq0, mul_zero, add_zero, ← sq,
            Real.sqrt_sq_eq_abs]
        have hgt16 : 1 / 16 < |(polarZeta δ (θs S) S (r₀, θ₀)).re| := by linarith
        rcases lt_abs.mp hgt16 with hre_pos | hre_neg
        · -- Chart R (`ζ.re > 1 / 16`)
          let ψ : ℝ × ℝ → ℝ := fun q ↦ (w : ℝ) * (Complex.arg (polarZeta δ (θs S) S q) + 2 * π)
          have hslit : polarZeta δ (θs S) S (r₀, θ₀) ∈ Complex.slitPlane :=
            Or.inl (by linarith)
          obtain ⟨ha_cd, ha_r, ha_θ⟩ := harg_bd hcd_pz hslit rfl hfd_pz.1 hfd_pz.2 (2 * π)
          have hψ_bd : |ψ (r₀, θ₀)| ≤ 20 * π := by
            have h1 : |Complex.arg (polarZeta δ (θs S) S (r₀, θ₀)) + 2 * π| ≤ 3 * π := by
              rw [abs_le]; constructor <;> linarith [
                Complex.neg_pi_lt_arg (polarZeta δ (θs S) S (r₀, θ₀)),
                Complex.arg_le_pi (polarZeta δ (θs S) S (r₀, θ₀))]
            dsimp only [ψ]; rw [abs_mul]
            calc |(w : ℝ)| * |Complex.arg (polarZeta δ (θs S) S (r₀, θ₀)) + 2 * π|
                ≤ 5 * (3 * π) := mul_le_mul hwR h1 (abs_nonneg _) (by norm_num)
              _ ≤ 20 * π := by linarith [Real.pi_pos]
          have hev : infillPolar (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 (r₀, θ₀)]
              (fun p ↦ (conj (frameUSW (xc S))) ^ w * cexp (I * ((χ_pol p * ψ p : ℝ) : ℂ))) := by
            have hopen : IsOpen (U_rect ∩ {p : ℝ × ℝ | 1 / 16 < (polarZeta δ (θs S) S p).re}) :=
              hU_open.inter (isOpen_lt continuous_const
                (Complex.continuous_re.comp (contDiff_polarZeta δ (θs S) S).continuous))
            filter_upwards [hopen.mem_nhds ⟨hU_mem, hre_pos⟩] with p ⟨hpU, hpre⟩
            change 1 / 16 < (polarZeta δ (θs S) S p).re at hpre
            have hrp_pos : 0 < p.1 := (cellRBot_pos hV).trans hpU.1.1
            have hnorm_p : ‖polar p.1 p.2‖ = p.1 := norm_polar hrp_pos.le p.2
            have hre_val : (polarZeta δ (θs S) S p).re = 2 * (p.2 - θs S) / cellΔθ δ S := by
              simp [polarZeta]
            have him_val : (polarZeta δ (θs S) S p).im =
                2 * (p.1 - cellRMid δ S) / cellΔr δ S := by
              simp [polarZeta]
            unfold infillPolar infillFactor infillCutoff annulusPhase
            rw [hζ_eq_on p hpU]
            suffices hph : (w : ℝ) * (Complex.arg (-polarZeta δ (θs S) S p) + π) +
                conePhase (coneSlope δ) σ₀ (cellRMid δ S) (θs S) w (polar p.1 p.2) = ψ p by
              rw [hph]
            dsimp only [ψ]
            rcases lt_trichotomy (cellRMid δ S) p.1 with hgt | heq | hlt
            · have him_p : 0 < (polarZeta δ (θs S) S p).im := by
                rw [him_val]; exact div_pos (by linarith) hΔr
              have hr_Icc : p.1 ∈ Icc (cellRMid δ S) (1 + σ₀) :=
                ⟨hgt.le, (hpU.1.2.le.trans (cellRTop_le_rTopGrid hV)).trans
                  (by linarith [rTopGrid_lt_one K₀])⟩
              have hcw := (coneWidth_cell_bounds hV hσ₀ hσ₀_le hr_Icc).2
              have hWp : 0 < coneWidth (coneSlope δ) σ₀ p.1 :=
                coneWidth_pos (coneSlope_pos δ) hσ₀ p.1
              have hθ_gt : coneWidth (coneSlope δ) σ₀ p.1 < p.2 - θs S := by
                rw [hre_val, lt_div_iff₀ hΔθ] at hpre; linarith
              have harg1 : 1 ≤ ((p.2 - θs S) / coneWidth (coneSlope δ) σ₀ p.1 + 1) / 2 := by
                have := (one_lt_div hWp).mpr hθ_gt; linarith
              rw [conePhase_of_gt (by rwa [hnorm_p]), hnorm_p, hpw_on p hpU,
                quinticStep_of_one_le harg1, sub_zero, mul_one,
                Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_p]
              ring
            · have him_p : (polarZeta δ (θs S) S p).im = 0 := by rw [him_val, ← heq]; simp
              have harg0 : Complex.arg (polarZeta δ (θs S) S p) = 0 :=
                Complex.arg_eq_zero_iff.mpr ⟨by linarith, him_p⟩
              have hargpi : Complex.arg (-polarZeta δ (θs S) S p) = π :=
                Complex.arg_eq_pi_iff.mpr ⟨by simp; linarith, by simp [him_p]⟩
              rw [conePhase_of_le (by rw [hnorm_p, heq]), add_zero, harg0, hargpi]
              ring
            · have him_p : (polarZeta δ (θs S) S p).im < 0 := by
                rw [him_val]; exact div_neg_of_neg_of_pos (by linarith) hΔr
              rw [conePhase_of_le (by rw [hnorm_p]; exact hlt.le), add_zero,
                Complex.arg_neg_eq_arg_add_pi_of_im_neg him_p]
              ring
          refine ⟨ψ, hev, ha_cd, hψ_bd,
            ha_r.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos]),
            ha_θ.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos])⟩
        · -- Chart L (`ζ.re < -1 / 16`)
          let ψ : ℝ × ℝ → ℝ := fun q ↦ (w : ℝ) * (Complex.arg (-polarZeta δ (θs S) S q) + π)
          have hslit : -polarZeta δ (θs S) S (r₀, θ₀) ∈ Complex.slitPlane :=
            Or.inl (by simp; linarith)
          obtain ⟨ha_cd, ha_r, ha_θ⟩ := harg_bd hcd_pz.neg hslit (norm_neg _) hneg_fd.1 hneg_fd.2 π
          have hψ_bd : |ψ (r₀, θ₀)| ≤ 20 * π := by
            dsimp only [ψ]; rw [abs_mul]
            calc |(w : ℝ)| * |Complex.arg (-polarZeta δ (θs S) S (r₀, θ₀)) + π|
                ≤ 5 * (2 * π) := mul_le_mul hwR (harg_pi _) (abs_nonneg _) (by norm_num)
              _ ≤ 20 * π := by linarith [Real.pi_pos]
          have hev : infillPolar (coneSlope δ) σ₀ δ xc θs w S =ᶠ[𝓝 (r₀, θ₀)]
              (fun p ↦ (conj (frameUSW (xc S))) ^ w * cexp (I * ((χ_pol p * ψ p : ℝ) : ℂ))) := by
            have hopen : IsOpen
                (U_rect ∩ {p : ℝ × ℝ | (polarZeta δ (θs S) S p).re < -1 / 16}) :=
              hU_open.inter (isOpen_lt
                (Complex.continuous_re.comp (contDiff_polarZeta δ (θs S) S).continuous)
                continuous_const)
            have hre_lt : (polarZeta δ (θs S) S (r₀, θ₀)).re < -1 / 16 := by linarith
            filter_upwards [hopen.mem_nhds ⟨hU_mem, hre_lt⟩] with p ⟨hpU, hpre⟩
            change (polarZeta δ (θs S) S p).re < -1 / 16 at hpre
            have hrp_pos : 0 < p.1 := (cellRBot_pos hV).trans hpU.1.1
            have hnorm_p : ‖polar p.1 p.2‖ = p.1 := norm_polar hrp_pos.le p.2
            have hre_val : (polarZeta δ (θs S) S p).re = 2 * (p.2 - θs S) / cellΔθ δ S := by
              simp [polarZeta]
            unfold infillPolar infillFactor infillCutoff annulusPhase
            rw [hζ_eq_on p hpU]
            have hcp0 : conePhase (coneSlope δ) σ₀ (cellRMid δ S) (θs S) w
                (polar p.1 p.2) = 0 := by
              by_cases hgt : cellRMid δ S < p.1
              · have hr_Icc : p.1 ∈ Icc (cellRMid δ S) (1 + σ₀) :=
                  ⟨hgt.le, (hpU.1.2.le.trans (cellRTop_le_rTopGrid hV)).trans
                    (by linarith [rTopGrid_lt_one K₀])⟩
                have hcw := (coneWidth_cell_bounds hV hσ₀ hσ₀_le hr_Icc).2
                have hWp : 0 < coneWidth (coneSlope δ) σ₀ p.1 :=
                  coneWidth_pos (coneSlope_pos δ) hσ₀ p.1
                have hθ_lt : p.2 - θs S < -coneWidth (coneSlope δ) σ₀ p.1 := by
                  rw [hre_val, div_lt_iff₀ hΔθ] at hpre; linarith
                have harg0 : ((p.2 - θs S) / coneWidth (coneSlope δ) σ₀ p.1 + 1) / 2 ≤ 0 := by
                  have : (p.2 - θs S) / coneWidth (coneSlope δ) σ₀ p.1 < -1 := by
                    rw [div_lt_iff₀ hWp]; linarith
                  linarith
                rw [conePhase_of_gt (by rwa [hnorm_p]), hnorm_p, hpw_on p hpU,
                  quinticStep_of_nonpos harg0, sub_self, mul_zero]
              · exact conePhase_of_le (by rw [hnorm_p]; linarith)
            rw [hcp0, add_zero]
          refine ⟨ψ, hev, ha_cd, hψ_bd,
            ha_r.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos]),
            ha_θ.trans (by linarith [div_pos (by positivity : 0 < 10 * π) hW_pos])⟩
  -- Combine chart derivatives into polar `∂̄` estimate
  obtain ⟨ψ, hev_p, hψ_cd, hψ_bd, hψ_r, hψ_θ⟩ := hchart
  have hc₀_norm : ‖(conj (frameUSW (xc S))) ^ w‖ = 1 := by
    rw [norm_zpow, RCLike.norm_conj, norm_frameUSW, one_zpow]
  obtain ⟨hF_cd, hF_r, hF_θ⟩ := contDiffAt_and_fderiv_exp_cutoff_mul hc₀_norm hχ_cd hψ_cd
    hχ_le hψ_bd (by positivity) (by positivity)
    hχ_r hχ_θ hψ_r hψ_θ
  have hcd_p : ContDiffAt ℝ 2 (infillPolar (coneSlope δ) σ₀ δ xc θs w S) (r₀, θ₀) :=
    hF_cd.congr_of_eventuallyEq hev_p
  have hcd_z : ContDiffAt ℝ 2 (infillFactor (coneSlope δ) σ₀ δ xc θs w S) (polar r₀ θ₀) := by
    rw [← fromPolar_infillPolar]
    exact contDiffAt_fromPolar (isPolarPeriodic_infillPolar _ _ _ _ _ _ _) hr₀_pos hcd_p
  refine ⟨hcd_z, ?_⟩
  rw [← fromPolar_infillPolar]
  have hbd := norm_conjWirtingerDeriv_fromPolar_le (isPolarPeriodic_infillPolar _ _ _ _ _ _ _)
    hr₀_pos (hcd_p.differentiableAt (by norm_num))
  rw [hev_p.fderiv_eq] at hbd
  have h1r : 1 / r₀ ≤ 2 * (refN δ : ℝ) := by
    have hr_ge : rMin δ ≤ r₀ := (cellRBot_ge_rMin hV).trans hr₀.1
    have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    have hrm : rMin δ = 1 / (2 * (refN δ : ℝ)) := rfl
    rw [div_le_iff₀ hr₀_pos]
    have h1 : 1 ≤ r₀ * (2 * (refN δ : ℝ)) := by
      rw [hrm, div_le_iff₀ (by positivity)] at hr_ge; linarith
    linarith
  have hinv_sum : 1 / cellΔr δ S + 1 / (r₀ * cellΔθ δ S) ≤
      4 * (refN δ : ℝ) / (cellAngInt δ S).len := by
    have hΔr_eq := cellΔr_eq_two_div_pi_mul_Δθ δ S
    have h1 : 1 / cellΔr δ S = (π / 2) / (cellAngInt δ S).len := by
      rw [hΔr_eq, cellΔθ_eq]; field_simp [Real.pi_pos.ne', hlen_pos.ne']
    have h2 : 1 / (r₀ * cellΔθ δ S) ≤ (2 * (refN δ : ℝ)) / (cellAngInt δ S).len := by
      rw [cellΔθ_eq, show 1 / (r₀ * (cellAngInt δ S).len) =
        (1 / r₀) / (cellAngInt δ S).len by field_simp [hr₀_pos.ne', hlen_pos.ne']]
      exact div_le_div_of_nonneg_right h1r hlen_pos.le
    have hN : (1 : ℝ) ≤ refN δ := by exact_mod_cast refN_pos δ
    rw [h1]
    refine (add_le_add le_rfl h2).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hlen_pos.le
  have hF_r' : ‖fderiv ℝ (fun q ↦ (conj (frameUSW (xc S))) ^ w *
      cexp (I * ((χ_pol q * ψ q : ℝ) : ℂ))) (r₀, θ₀) (1, 0)‖ ≤
      (2560 * π + 80) * (1 / cellΔr δ S) + 10 * π / coneWidth (coneSlope δ) σ₀ r₀ := by
    refine hF_r.trans (le_of_eq ?_); ring
  have hF_θ' : ‖fderiv ℝ (fun q ↦ (conj (frameUSW (xc S))) ^ w *
      cexp (I * ((χ_pol q * ψ q : ℝ) : ℂ))) (r₀, θ₀) (0, 1)‖ ≤
      (2560 * π + 80) * (1 / cellΔθ δ S) + 10 * π / coneWidth (coneSlope δ) σ₀ r₀ := by
    refine hF_θ.trans (le_of_eq ?_); ring
  have hprod_θ : (1 / r₀) * ‖fderiv ℝ (fun q ↦ (conj (frameUSW (xc S))) ^ w *
      cexp (I * ((χ_pol q * ψ q : ℝ) : ℂ))) (r₀, θ₀) (0, 1)‖ ≤
      (2560 * π + 80) * (1 / (r₀ * cellΔθ δ S)) +
        (2 * (refN δ : ℝ)) * (10 * π / coneWidth (coneSlope δ) σ₀ r₀) := by
    have h1 := mul_le_mul_of_nonneg_left hF_θ' (by positivity : (0 : ℝ) ≤ 1 / r₀)
    have h2 : (1 / r₀) * (10 * π / coneWidth (coneSlope δ) σ₀ r₀) ≤
        (2 * (refN δ : ℝ)) * (10 * π / coneWidth (coneSlope δ) σ₀ r₀) :=
      mul_le_mul_of_nonneg_right h1r (by positivity)
    have h3 : (1 / r₀) * ((2560 * π + 80) * (1 / cellΔθ δ S)) =
        (2560 * π + 80) * (1 / (r₀ * cellΔθ δ S)) := by
      field_simp [hr₀_pos.ne', hΔθ.ne']
    linarith
  have hN_nn : (0 : ℝ) ≤ refN δ := by positivity
  calc ‖TauCeti.conjWirtingerDeriv (fromPolar (infillPolar (coneSlope δ) σ₀ δ xc θs w S))
          (polar r₀ θ₀) 1‖
      ≤ (1 / 2) * ((2560 * π + 80) * (1 / cellΔr δ S + 1 / (r₀ * cellΔθ δ S)) +
          (1 + 2 * (refN δ : ℝ)) * (10 * π / coneWidth (coneSlope δ) σ₀ r₀)) := by linarith
    _ ≤ (1 / 2) * ((2560 * π + 80) * (4 * (refN δ : ℝ) / (cellAngInt δ S).len) +
          (1 + 2 * (refN δ : ℝ)) * ((20 * π / coneSlope δ) / (cellAngInt δ S).len)) := by
        have hA : (2560 * π + 80) * (1 / cellΔr δ S + 1 / (r₀ * cellΔθ δ S)) ≤
            (2560 * π + 80) * (4 * (refN δ : ℝ) / (cellAngInt δ S).len) :=
          mul_le_mul_of_nonneg_left hinv_sum (by positivity)
        have hB : (1 + 2 * (refN δ : ℝ)) * (10 * π / coneWidth (coneSlope δ) σ₀ r₀) ≤
            (1 + 2 * (refN δ : ℝ)) * ((20 * π / coneSlope δ) / (cellAngInt δ S).len) :=
          mul_le_mul_of_nonneg_left h10pi_W (by positivity)
        linarith
    _ = infillDerivConst δ / (cellAngInt δ S).len := by unfold infillDerivConst; ring

end Complex.WickInfill
