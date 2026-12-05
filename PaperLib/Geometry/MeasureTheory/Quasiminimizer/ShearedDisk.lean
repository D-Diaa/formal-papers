/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.Quasiminimizer.SuperlevelCalibration

import TauCeti.Analysis.Calculus.FDeriv.LevelSet

/-!
# Vertically Sheared `C² \ C³` Disk Counterexample to `C^{1,α}` Normal-Graph Regularity

Concrete planar counterexample proving that `C³` regularity of the reference domain `E₀` is
indispensable in Tamanini's normal-graph `C^{1,1/2}` (and `C^{1,α}` for `α > 1 / 4`) convergence
theorem when boundaries are parameterized along the unit outer normal `ν_{E₀}`:

- `PaperLib.Geometry.MeasureTheory.c2ShearProfile`: the `C² \ C³` vertical shear
  `f(t) = (16 / 45) * |t| ^ (9 / 4)`.
- `PaperLib.Geometry.MeasureTheory.c2ShearedDisk`: the bounded regular `C²` planar superlevel
  domain `{x : ℝ² | 0 < 1 - x₀² - (x₁ - f(x₀))²}`, which satisfies `TauCeti.IsC2BoundedDomain`
  and global perimeter `ω`-quasiminimality
  (`PaperLib.Geometry.MeasureTheory.exists_isPerimeterQuasiminimizerOn_c2ShearedDisk`), yet
  violates `TauCeti.IsC3BoundedDomain`
  (`PaperLib.Geometry.MeasureTheory.not_isC3BoundedDomain_c2ShearedDisk`).
- `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq`: horizontal rigid translates
  `E_h = (· + (h + 10)⁻¹ e₀)⁻¹' c2ShearedDisk`, which are uniformly bounded `ω`-quasiminimizers
  converging in `L¹` to `c2ShearedDisk` with `∂^* E_h = ∂(E_h^{(1)}) = ∂E_h`, yet admit **no**
  `C^{1,α}` normal-graph parameterization along `outerNormal volume ⊤ c2ShearedDisk` for any
  `α > 1 / 4`
  (`PaperLib.Geometry.MeasureTheory.not_exists_c1Holder_normalGraph_c2ShearedTranslateSeq`,
  `PaperLib.Geometry.MeasureTheory.not_tamanini_c2_without_c3`), because `ν_{E₀}` is only
  `C^{1,1/4}` at `(0, 1)`.

## Main declarations

- `PaperLib.Geometry.MeasureTheory.c2ShearProfile`,
  `PaperLib.Geometry.MeasureTheory.c2ShearProfile_def`,
  `PaperLib.Geometry.MeasureTheory.contDiff_c2ShearProfile`
- `PaperLib.Geometry.MeasureTheory.c2ShearedDisk`,
  `PaperLib.Geometry.MeasureTheory.c2ShearedDisk_def`,
  `PaperLib.Geometry.MeasureTheory.mem_c2ShearedDisk`,
  `PaperLib.Geometry.MeasureTheory.isC2BoundedDomain_c2ShearedDisk`,
  `PaperLib.Geometry.MeasureTheory.not_isC3BoundedDomain_c2ShearedDisk`,
  `PaperLib.Geometry.MeasureTheory.exists_isPerimeterQuasiminimizerOn_c2ShearedDisk`
- `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq`,
  `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq_def`,
  `PaperLib.Geometry.MeasureTheory.mem_c2ShearedTranslateSeq`,
  `PaperLib.Geometry.MeasureTheory.reducedBoundary_c2ShearedTranslateSeq_eq_frontier`,
  `PaperLib.Geometry.MeasureTheory.tendsto_volume_symmDiff_c2ShearedTranslateSeq`
- `PaperLib.Geometry.MeasureTheory.not_exists_c1Holder_normalGraph_c2ShearedTranslateSeq`,
  `PaperLib.Geometry.MeasureTheory.not_tamanini_c2_without_c3`
-/

public section

noncomputable section

open MeasureTheory Metric Filter Set TopologicalSpace Module InnerProductSpace
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section ShearedDisk

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable def e₀ : E₂ := EuclideanSpace.single 0 1

private noncomputable def e₁ : E₂ := EuclideanSpace.single 1 1

private lemma e_decomp (x : E₂) : x = x 0 • e₀ + x 1 • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁]

@[simp] private lemma e₀_coord_zero : e₀ 0 = 1 := by simp [e₀]

@[simp] private lemma e₀_coord_one : e₀ 1 = 0 := by simp [e₀]

@[simp] private lemma e₁_coord_zero : e₁ 0 = 0 := by simp [e₁]

@[simp] private lemma e₁_coord_one : e₁ 1 = 1 := by simp [e₁]

private lemma inner_e₀ (x : E₂) : ⟪e₀, x⟫ = x 0 := by
  rw [e₀, EuclideanSpace.inner_single_left]; simp

private lemma inner_e₁ (x : E₂) : ⟪e₁, x⟫ = x 1 := by
  rw [e₁, EuclideanSpace.inner_single_left]; simp

private lemma norm_sq_e_lin (a b : ℝ) : ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by simp [inner_e₀]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁,
    mul_one, mul_one, sq_abs, sq_abs]

/-! ### 1. The `C² \ C³` Shear Profile `f(t) = (16 / 45) |t|^{9/4}` -/

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s ↦ |s| ^ p) (p * t * |t| ^ (p - 2)) t := by
  have hpos : ∀ {s : ℝ}, 0 < s → HasDerivAt (fun r ↦ |r| ^ p) (p * s * |s| ^ (p - 2)) s := by
    intro s hs
    have heq : (fun r ↦ |r| ^ p) =ᶠ[𝓝 s] fun r ↦ r ^ p := by
      filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r) using by rw [abs_of_pos hr]
    refine ((Real.hasDerivAt_rpow_const (x := s) (p := p)
      (Or.inl hs.ne')).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hs, mul_assoc,
      show s * s ^ (p - 2) = s ^ (1 : ℝ) * s ^ (p - 2) by rw [Real.rpow_one],
      ← Real.rpow_add hs, show 1 + (p - 2) = p - 1 by ring]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd := (hpos (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)
    exact (hd.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [abs_neg])).congr_deriv
      (by rw [abs_neg]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero, mul_zero, zero_mul]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have h0 : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
      simpa [Real.zero_rpow hp1.ne'] using hc.tendsto 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ((h0.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have ha : 0 < |h| := abs_pos.mpr hh
    have hp_split : |h| ^ p = |h| * |h| ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add ha, Real.rpow_one]
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos ha _), hp_split,
      ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact hpos ht

private lemma hasDerivAt_mul_abs_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun s ↦ s * |s| ^ p) ((p + 1) * |t| ^ p) t := by
  have hpos : ∀ {s : ℝ}, 0 < s → HasDerivAt (fun r ↦ r * |r| ^ p) ((p + 1) * |s| ^ p) s := by
    intro s hs
    have heq : (fun r ↦ r * |r| ^ p) =ᶠ[𝓝 s] fun r ↦ r ^ (p + 1) := by
      filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
      rw [abs_of_pos hr, show r * r ^ p = r ^ (1 : ℝ) * r ^ p by rw [Real.rpow_one],
        ← Real.rpow_add hr, add_comm]
    refine ((Real.hasDerivAt_rpow_const (x := s) (p := p + 1)
      (Or.inl hs.ne')).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hs, add_sub_cancel_right]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd := (hpos (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)
    exact (hd.neg.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [abs_neg])).congr_deriv
      (by rw [abs_neg]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow hp.ne', mul_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h| ^ p) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ |h| ^ p) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
      simpa [Real.zero_rpow hp.ne'] using hc.tendsto 0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  · exact hpos ht

private lemma contDiff_two_abs_rpow {p : ℝ} (hp : 2 < p) : ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ p) := by
  have hp1 : 1 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow hp1 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦ |t| ^ p) = fun t ↦ p * (t * |t| ^ (p - 2)) from
    funext fun t ↦ by rw [(hasDerivAt_abs_rpow hp1 t).deriv, mul_assoc], contDiff_one_iff_deriv]
  have hd2 (t : ℝ) : HasDerivAt (fun s ↦ p * (s * |s| ^ (p - 2)))
      (p * ((p - 1) * |t| ^ (p - 2))) t :=
    ((hasDerivAt_mul_abs_rpow hp2 t).const_mul p).congr_deriv
      (by rw [show p - 2 + 1 = p - 1 by ring])
  refine ⟨fun t ↦ (hd2 t).differentiableAt, ?_⟩
  rw [show deriv (fun s ↦ p * (s * |s| ^ (p - 2))) = fun t ↦ p * ((p - 1) * |t| ^ (p - 2)) from
    funext fun t ↦ (hd2 t).deriv]
  exact continuous_const.mul
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le))

/-- The `C² \ C³` vertical shear profile `f(t) = (16 / 45) * |t| ^ (9 / 4)`. -/
@[expose]
def c2ShearProfile (t : ℝ) : ℝ := (16 / 45) * |t| ^ (9 / 4 : ℝ)

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.c2ShearProfile`. -/
theorem c2ShearProfile_def (t : ℝ) : c2ShearProfile t = (16 / 45) * |t| ^ (9 / 4 : ℝ) := rfl

private def shearD1 (t : ℝ) : ℝ := (4 / 5) * t * |t| ^ (1 / 4 : ℝ)

private def shearD2 (t : ℝ) : ℝ := |t| ^ (1 / 4 : ℝ)

@[simp] private lemma c2ShearProfile_zero : c2ShearProfile 0 = 0 := by
  simp [c2ShearProfile, Real.zero_rpow (by norm_num : (9 / 4 : ℝ) ≠ 0)]

@[simp] private lemma shearD1_zero : shearD1 0 = 0 := by simp [shearD1]

@[simp] private lemma shearD2_zero : shearD2 0 = 0 := by simp [shearD2]

private lemma continuous_shearD2 : Continuous shearD2 :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)

private lemma hasDerivAt_shearD1 (t : ℝ) : HasDerivAt shearD1 (shearD2 t) t := by
  have hd := (hasDerivAt_mul_abs_rpow (by norm_num : (0 : ℝ) < 1 / 4) t).const_mul (4 / 5 : ℝ)
  exact (hd.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp [shearD1]; ring)).congr_deriv
    (by dsimp [shearD2]; ring)

private lemma hasDerivAt_c2ShearProfile (t : ℝ) : HasDerivAt c2ShearProfile (shearD1 t) t := by
  have hd := (hasDerivAt_abs_rpow (by norm_num : (1 : ℝ) < 9 / 4) t).const_mul (16 / 45 : ℝ)
  exact hd.congr_deriv (by dsimp [shearD1]; rw [show (9 / 4 - 2 : ℝ) = 1 / 4 by norm_num]; ring)

private lemma contDiff_shearD1 : ContDiff ℝ 1 shearD1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_shearD1 t).differentiableAt, ?_⟩
  rw [show deriv shearD1 = shearD2 from funext fun t ↦ (hasDerivAt_shearD1 t).deriv]
  exact continuous_shearD2

/-- `PaperLib.Geometry.MeasureTheory.c2ShearProfile` is globally `C²` on `ℝ`. -/
theorem contDiff_c2ShearProfile : ContDiff ℝ 2 c2ShearProfile :=
  contDiff_const.mul (contDiff_two_abs_rpow (by norm_num))

private lemma not_differentiableAt_shearD2_zero : ¬ DifferentiableAt ℝ shearD2 0 := by
  intro hd
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let τ : ℕ → ℝ := fun n ↦ (a n) ^ 4
  have ha_pos (n : ℕ) : 0 < a n := inv_pos.mpr (by positivity)
  have hτ_tend : Tendsto τ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (pow_pos (ha_pos n) 4).ne'⟩
    have ha0 : Tendsto a atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [τ] using ha0.pow 4
  have hcomp := hsl.comp hτ_tend
  have heq : (fun n : ℕ ↦ (τ n)⁻¹ • (shearD2 (0 + τ n) - shearD2 0)) =
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 := by
    ext n
    have hap := ha_pos n
    have hf2 : shearD2 (τ n) = a n := by
      dsimp [shearD2, τ]
      rw [abs_of_pos (pow_pos hap 4), ← Real.rpow_natCast (a n) 4, ← Real.rpow_mul hap.le]
      norm_num
    rw [zero_add, hf2, shearD2_zero, sub_zero, smul_eq_mul]
    dsimp [τ, a]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  rw [Function.comp_def, heq] at hcomp
  have hatTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact not_tendsto_nhds_of_tendsto_atTop hatTop _ hcomp

/-! ### 2. The Vertically Sheared Disk `c2ShearedDisk` (`C²`, Quasiminimizer, Not `C³`) -/

/-- The planar vertically sheared unit disk
`{x : EuclideanSpace ℝ (Fin 2) | 0 < 1 - x 0 ^ 2 - (x 1 - c2ShearProfile (x 0)) ^ 2}`. -/
@[expose]
def c2ShearedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < 1 - x 0 ^ 2 - (x 1 - c2ShearProfile (x 0)) ^ 2}

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.c2ShearedDisk`. -/
theorem c2ShearedDisk_def :
    c2ShearedDisk = {x : EuclideanSpace ℝ (Fin 2) |
      0 < 1 - x 0 ^ 2 - (x 1 - c2ShearProfile (x 0)) ^ 2} := rfl

@[simp, grind =]
theorem mem_c2ShearedDisk {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ c2ShearedDisk ↔ 0 < 1 - x 0 ^ 2 - (x 1 - c2ShearProfile (x 0)) ^ 2 := Iff.rfl

private def shearFun (x : E₂) : ℝ := 1 - x 0 ^ 2 - (x 1 - c2ShearProfile (x 0)) ^ 2

private lemma contDiff_shearFun : ContDiff ℝ 2 shearFun := by
  have h0 : ContDiff ℝ 2 (fun x : E₂ ↦ x 0) := by simpa [inner_e₀] using (innerSL ℝ e₀).contDiff
  have h1 : ContDiff ℝ 2 (fun x : E₂ ↦ x 1) := by simpa [inner_e₁] using (innerSL ℝ e₁).contDiff
  exact (contDiff_const.sub (h0.pow 2)).sub ((h1.sub (contDiff_c2ShearProfile.comp h0)).pow 2)

private def shearGradVec (x : E₂) : E₂ :=
  (-2 * x 0 + 2 * (x 1 - c2ShearProfile (x 0)) * shearD1 (x 0)) • e₀ +
    (-2 * (x 1 - c2ShearProfile (x 0))) • e₁

private lemma hasFDerivAt_shearFun (x : E₂) :
    HasFDerivAt shearFun (toDual ℝ E₂ (shearGradVec x)) x := by
  have hp0 : HasFDerivAt (fun y : E₂ ↦ y 0) (innerSL ℝ e₀) x := by
    simpa [inner_e₀] using (innerSL ℝ e₀).hasFDerivAt (x := x)
  have hp1 : HasFDerivAt (fun y : E₂ ↦ y 1) (innerSL ℝ e₁) x := by
    simpa [inner_e₁] using (innerSL ℝ e₁).hasFDerivAt (x := x)
  have hf0 : HasFDerivAt (fun y : E₂ ↦ c2ShearProfile (y 0)) (shearD1 (x 0) • innerSL ℝ e₀) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := c2ShearProfile) x (hasDerivAt_c2ShearProfile (x 0)) hp0
  have hsq0 : HasFDerivAt (fun y : E₂ ↦ y 0 ^ 2) ((2 * x 0) • innerSL ℝ e₀) x :=
    (hp0.pow 2).congr_fderiv (by ext v; simp)
  have hsq1 : HasFDerivAt (fun y : E₂ ↦ (y 1 - c2ShearProfile (y 0)) ^ 2)
      ((2 * (x 1 - c2ShearProfile (x 0))) • (innerSL ℝ e₁ - shearD1 (x 0) • innerSL ℝ e₀)) x :=
    ((hp1.sub hf0).pow 2).congr_fderiv (by ext v; simp)
  refine (((hasFDerivAt_const (1 : ℝ) x).sub hsq0).sub hsq1).congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, inner_e₀, inner_e₁,
    smul_eq_mul, toDual_apply_apply, shearGradVec, inner_add_left, real_inner_smul_left]
  ring

private lemma fderiv_shearFun (x : E₂) : fderiv ℝ shearFun x = toDual ℝ E₂ (shearGradVec x) :=
  (hasFDerivAt_shearFun x).fderiv

private lemma gradient_shearFun (x : E₂) : ∇ shearFun x = shearGradVec x := by
  rw [gradient, fderiv_shearFun, LinearIsometryEquiv.symm_apply_apply]

private lemma fderiv_shearFun_ne_zero {x : E₂} (hx : shearFun x = 0) :
    fderiv ℝ shearFun x ≠ 0 := by
  intro h0
  have h1 : fderiv ℝ shearFun x e₁ = 0 := by rw [h0]; simp
  have h2 : fderiv ℝ shearFun x e₀ = 0 := by rw [h0]; simp
  rw [fderiv_shearFun, toDual_apply_apply, shearGradVec, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_e₀, inner_e₁, e₁_coord_zero, e₁_coord_one] at h1
  rw [fderiv_shearFun, toDual_apply_apply, shearGradVec, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_e₀, inner_e₁, e₀_coord_zero, e₀_coord_one] at h2
  have hy : x 1 - c2ShearProfile (x 0) = 0 := by linarith
  have hx0 : x 0 = 0 := by rw [hy] at h2; linarith
  dsimp [shearFun] at hx
  nlinarith [sq_eq_zero_iff.mpr hy, sq_eq_zero_iff.mpr hx0]

private lemma isCompact_sublevel_shearFun : IsCompact {x : E₂ | -1 ≤ shearFun x} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E₂) 6)
    (isClosed_le continuous_const contDiff_shearFun.continuous) fun x hx ↦ ?_
  dsimp [shearFun] at hx
  have hx0_sq : x 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x 1 - c2ShearProfile (x 0))]
  have hdiff_sq : (x 1 - c2ShearProfile (x 0)) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x 0)]
  have hx0_abs : |x 0| ≤ 2 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hdiff_abs : |x 1 - c2ShearProfile (x 0)| ≤ 2 := by
    nlinarith [sq_abs (x 1 - c2ShearProfile (x 0)), abs_nonneg (x 1 - c2ShearProfile (x 0))]
  have hf_le : c2ShearProfile (x 0) ≤ 3 := by
    dsimp [c2ShearProfile]
    by_cases hle1 : |x 0| ≤ 1
    · have h1 : |x 0| ^ (9 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle1 (by norm_num)
      linarith
    · push Not at hle1
      have hpow : |x 0| ^ (9 / 4 : ℝ) ≤ 2 ^ (3 : ℝ) :=
        (Real.rpow_le_rpow_left_iff hle1).mpr (by norm_num) |>.trans
          (Real.rpow_le_rpow (abs_nonneg _) hx0_abs (by norm_num))
      rw [show (2 : ℝ) ^ (3 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num] at hpow
      norm_num at hpow; linarith
  have hf_nn : 0 ≤ c2ShearProfile (x 0) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have hx1_abs : |x 1| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hdiff_abs).1, (abs_le.mp hdiff_abs).2]
  have hx1_sq : x 1 ^ 2 ≤ 25 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 36 := by
    have := norm_sq_e_lin (x 0) (x 1); rw [← e_decomp x] at this; linarith
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

private lemma c2ShearedDisk_subset_ball_nine_fifths :
    c2ShearedDisk ⊆ ball (0 : E₂) (9 / 5) := by
  intro x hx
  rw [mem_c2ShearedDisk] at hx
  have hx0_sq : x 0 ^ 2 < 1 := by nlinarith [sq_nonneg (x 1 - c2ShearProfile (x 0))]
  have hdiff_sq : (x 1 - c2ShearProfile (x 0)) ^ 2 < 1 := by nlinarith [sq_nonneg (x 0)]
  have hx0_abs : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hdiff_abs : |x 1 - c2ShearProfile (x 0)| < 1 := by
    nlinarith [sq_abs (x 1 - c2ShearProfile (x 0)), abs_nonneg (x 1 - c2ShearProfile (x 0))]
  have hf_le : c2ShearProfile (x 0) ≤ 16 / 45 := by
    dsimp [c2ShearProfile]
    have h1 : |x 0| ^ (9 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx0_abs (by norm_num)
    linarith
  have hf_nn : 0 ≤ c2ShearProfile (x 0) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have hx1_abs : |x 1| < 61 / 45 := by
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hdiff_abs).1, (abs_lt.mp hdiff_abs).2]
  have hx1_sq : x 1 ^ 2 < (61 / 45) ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hnorm_sq : ‖x‖ ^ 2 < (9 / 5) ^ 2 := by
    have := norm_sq_e_lin (x 0) (x 1); rw [← e_decomp x] at this; linarith
  rw [mem_ball, dist_zero_right]
  nlinarith [norm_nonneg x]

/-- `PaperLib.Geometry.MeasureTheory.c2ShearedDisk` is a bounded `C²` domain in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isC2BoundedDomain_c2ShearedDisk : IsC2BoundedDomain c2ShearedDisk :=
  isC2BoundedDomain_setOf_pos contDiff_shearFun isCompact_sublevel_shearFun
    fun _ hx ↦ fderiv_shearFun_ne_zero hx

/-- `PaperLib.Geometry.MeasureTheory.c2ShearedDisk` is a global perimeter `ω`-quasiminimizer
for some `ω ≥ 0`. -/
theorem exists_isPerimeterQuasiminimizerOn_c2ShearedDisk :
    ∃ ω : ℝ, 0 ≤ ω ∧ IsPerimeterQuasiminimizerOn ω ⊤ c2ShearedDisk := by
  obtain ⟨ω, hq⟩ := exists_isPerimeterQuasiminimizerOn_setOf_pos contDiff_shearFun
    isCompact_sublevel_shearFun fun _ hx ↦ fderiv_shearFun_ne_zero hx
  exact ⟨ω, hq.1, hq⟩

private lemma frontier_c2ShearedDisk : frontier c2ShearedDisk = {x : E₂ | shearFun x = 0} :=
  contDiff_shearFun.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero
    fun _ hx ↦ fderiv_shearFun_ne_zero hx

private def capS (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

private def capS' (t : ℝ) : ℝ := -t / Real.sqrt (1 - t ^ 2)

private def topCap (t : ℝ) : E₂ := t • e₀ + (c2ShearProfile t + capS t) • e₁

private def topCap' (t : ℝ) : E₂ := e₀ + (shearD1 t + capS' t) • e₁

@[simp] private lemma capS_zero : capS 0 = 1 := by simp [capS]

@[simp] private lemma capS'_zero : capS' 0 = 0 := by simp [capS']

private lemma one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

private lemma capS_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < capS t :=
  Real.sqrt_pos.mpr (one_sub_sq_pos ht)

private lemma capS_sq {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : (capS t) ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (one_sub_sq_pos ht).le

private lemma hasDerivAt_capS {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt capS (capS' t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2) using 1
    · ext s; rfl
    · simp
  refine (hd.sqrt (one_sub_sq_pos ht).ne').congr_deriv ?_
  dsimp [capS']; ring

private lemma contDiffAt_capS {n : WithTop ℕ∞} {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ContDiffAt ℝ n capS t :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos ht).ne'

private lemma contDiffAt_capS' {n : WithTop ℕ∞} {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ContDiffAt ℝ n capS' t :=
  contDiffAt_id.neg.div (contDiffAt_capS ht) (capS_pos ht).ne'

private lemma hasDerivAt_topCap {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt topCap (topCap' t) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
    simpa using (hasDerivAt_id t).smul_const e₀
  have h1 : HasDerivAt (fun s : ℝ ↦ (c2ShearProfile s + capS s) • e₁)
      ((shearD1 t + capS' t) • e₁) t :=
    ((hasDerivAt_c2ShearProfile t).add (hasDerivAt_capS ht)).smul_const e₁
  convert h0.add h1 using 1
  · ext s; rfl
  · rfl

private lemma contDiffAt_topCap_two_zero : ContDiffAt ℝ 2 topCap 0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  exact (contDiffAt_id.smul contDiffAt_const).add
    ((contDiff_c2ShearProfile.contDiffAt.add (contDiffAt_capS ht0)).smul contDiffAt_const)

private lemma topCap_zero : topCap 0 = e₁ := by simp [topCap]

private lemma topCap_mem_frontier {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    topCap t ∈ frontier c2ShearedDisk := by
  rw [frontier_c2ShearedDisk, mem_ofPred_eq]
  have hc0 : (topCap t) 0 = t := by simp [topCap]
  have hc1 : (topCap t) 1 = c2ShearProfile t + capS t := by simp [topCap]
  dsimp [shearFun]
  rw [hc0, hc1, add_sub_cancel_left, capS_sq ht]
  ring

/-- `PaperLib.Geometry.MeasureTheory.c2ShearedDisk` is **not** a `C³` bounded domain
(`¬ IsC3BoundedDomain c2ShearedDisk`), establishing that `IsC3BoundedDomain` is strictly stronger
than `IsC2BoundedDomain`. -/
theorem not_isC3BoundedDomain_c2ShearedDisk : ¬ IsC3BoundedDomain c2ShearedDisk := by
  intro hC3
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have he₁_fr : e₁ ∈ frontier c2ShearedDisk := topCap_zero ▸ topCap_mem_frontier ht0
  obtain ⟨U, φ, he₁U, hφ_c3, hφ_reg, _, hU_fr⟩ := hC3.2.2.2 e₁ he₁_fr
  have hγ_cont : ContinuousAt topCap 0 := (hasDerivAt_topCap ht0).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, topCap t ∈ U ∧ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    (hγ_cont.eventually (U.isOpen.mem_nhds (topCap_zero.symm ▸ he₁U))).and
      (isOpen_Ioo.mem_nhds ht0)
  have hφγ_zero : (fun t ↦ φ (topCap t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hev] with t ⟨htU, htI⟩
    have hmem : topCap t ∈ frontier c2ShearedDisk ∩ U := ⟨topCap_mem_frontier htI, htU⟩
    rw [hU_fr] at hmem; exact hmem.2
  have hd_zero : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s ↦ φ (topCap s)) 0 t := by
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hφγ_zero
    filter_upwards [hV_open.mem_nhds h0V] with t htV
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds htV, fun s hs ↦ hV_sub hs⟩)
  let φ₀ : E₂ → ℝ := fun y ↦ fderiv ℝ φ y e₀
  let φ₁ : E₂ → ℝ := fun y ↦ fderiv ℝ φ y e₁
  have hchain : ∀ {t : ℝ}, t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
      HasDerivAt (fun s ↦ φ (topCap s))
        (φ₀ (topCap t) + φ₁ (topCap t) * (shearD1 t + capS' t)) t := by
    intro t ht
    have hd := (hφ_c3.differentiable (by norm_num) (topCap t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_topCap ht)
    exact hd.congr_deriv (by simp [topCap', φ₀, φ₁, map_add, map_smul, smul_eq_mul, mul_comm])
  have hφ₀_zero : φ₀ e₁ = 0 := by
    have h1 := topCap_zero ▸ hchain ht0
    simp at h1
    exact h1.unique hd_zero.self_of_nhds
  have hφ₁_ne : φ₁ e₁ ≠ 0 := by
    intro h1; apply hφ_reg; ext v
    rw [e_decomp v, map_add, map_smul, map_smul, zero_apply]
    simp [φ₀, φ₁] at hφ₀_zero h1; simp [hφ₀_zero, h1]
  have hφ_fd : ContDiff ℝ 2 (fderiv ℝ φ) := hφ_c3.fderiv_right (m := 2) (by norm_num)
  have hA : ContDiffAt ℝ 2 (fun t ↦ φ₀ (topCap t)) 0 :=
    ((hφ_fd.clm_apply contDiff_const).contDiffAt (x := topCap 0)).comp 0 contDiffAt_topCap_two_zero
  have hB : ContDiffAt ℝ 2 (fun t ↦ φ₁ (topCap t)) 0 :=
    ((hφ_fd.clm_apply contDiff_const).contDiffAt (x := topCap 0)).comp 0 contDiffAt_topCap_two_zero
  have hB0 : φ₁ (topCap 0) ≠ 0 := by rwa [topCap_zero]
  have hR_c2 : ContDiffAt ℝ 2 (fun t ↦ -(φ₀ (topCap t)) / φ₁ (topCap t) - capS' t) 0 :=
    (hA.neg.div hB hB0).sub (contDiffAt_capS' ht0)
  have hf₁_eq : shearD1 =ᶠ[𝓝 0] fun t ↦ -(φ₀ (topCap t)) / φ₁ (topCap t) - capS' t := by
    filter_upwards [hev, hd_zero, hB.continuousAt.eventually_ne hB0] with t ⟨_, htI⟩ hdt hBt
    have heq0 := (hchain htI).unique hdt
    have hdiv : shearD1 t + capS' t = -(φ₀ (topCap t)) / φ₁ (topCap t) :=
      (eq_div_iff hBt).mpr (by linarith)
    linarith
  have hf₁_c2 : ContDiffAt ℝ 2 shearD1 0 := hR_c2.congr_of_eventuallyEq hf₁_eq
  have hf₂_c1 : ContDiffAt ℝ 1 (fun t ↦ fderiv ℝ shearD1 t 1) 0 :=
    (hf₁_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hf₂_eq : (fun t ↦ fderiv ℝ shearD1 t 1) = shearD2 :=
    funext fun t ↦ (hasDerivAt_shearD1 t).deriv
  rw [hf₂_eq] at hf₂_c1
  exact not_differentiableAt_shearD2_zero (hf₂_c1.differentiableAt one_ne_zero)

/-! ### 3. Horizontal Translates `c2ShearedTranslateSeq` -/

/-- Horizontal rigid translates `E_h = (· + (h + 10)⁻¹ e₀) ⁻¹' c2ShearedDisk` of
`PaperLib.Geometry.MeasureTheory.c2ShearedDisk`. -/
@[expose]
def c2ShearedTranslateSeq (h : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (· + ((h : ℝ) + 10)⁻¹ • EuclideanSpace.single 0 1) ⁻¹' c2ShearedDisk

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq`. -/
theorem c2ShearedTranslateSeq_def (h : ℕ) :
    c2ShearedTranslateSeq h =
      (· + ((h : ℝ) + 10)⁻¹ • EuclideanSpace.single 0 1) ⁻¹' c2ShearedDisk := rfl

@[simp, grind =]
theorem mem_c2ShearedTranslateSeq {h : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ c2ShearedTranslateSeq h ↔
      x + ((h : ℝ) + 10)⁻¹ • EuclideanSpace.single 0 1 ∈ c2ShearedDisk := Iff.rfl

private def shiftVec (h : ℕ) : E₂ := ((h : ℝ) + 10)⁻¹ • e₀

private def shiftShearFun (h : ℕ) (x : E₂) : ℝ := shearFun (x + shiftVec h)

private lemma contDiff_shiftShearFun (h : ℕ) : ContDiff ℝ 2 (shiftShearFun h) :=
  contDiff_shearFun.comp (contDiff_id.add contDiff_const)

private lemma fderiv_shiftShearFun_ne_zero (h : ℕ) {x : E₂} (hx : shiftShearFun h x = 0) :
    fderiv ℝ (shiftShearFun h) x ≠ 0 := by
  have hin : HasFDerivAt (fun y : E₂ ↦ y + shiftVec h) (ContinuousLinearMap.id ℝ E₂) x :=
    ((hasFDerivAt_id x).add (hasFDerivAt_const (shiftVec h) x)).congr_fderiv (add_zero _)
  have hd : HasFDerivAt (shiftShearFun h) (toDual ℝ E₂ (shearGradVec (x + shiftVec h))) x :=
    ((hasFDerivAt_shearFun (x + shiftVec h)).comp x hin).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  rw [hd.fderiv, ← fderiv_shearFun]
  exact fderiv_shearFun_ne_zero hx

private lemma isCompact_sublevel_shiftShearFun (h : ℕ) :
    IsCompact {x : E₂ | -1 ≤ shiftShearFun h x} := by
  have heq : {x : E₂ | -1 ≤ shiftShearFun h x} =
      (· + -(shiftVec h)) '' {y : E₂ | -1 ≤ shearFun y} := by
    ext x; constructor
    · intro hx; exact ⟨x + shiftVec h, hx, add_neg_cancel_right x (shiftVec h)⟩
    · rintro ⟨y, hy, rfl⟩; simpa [shiftShearFun] using hy
  rw [heq]
  exact isCompact_sublevel_shearFun.image (continuous_add_const _)

private lemma essentialInterior_c2ShearedTranslateSeq (h : ℕ) :
    essentialInterior volume (c2ShearedTranslateSeq h) = c2ShearedTranslateSeq h :=
  essentialInterior_setOf_pos (by simp) (contDiff_shiftShearFun h |>.of_le (by norm_num))
    fun _ hx ↦ fderiv_shiftShearFun_ne_zero h hx

private lemma frontier_c2ShearedTranslateSeq (h : ℕ) :
    frontier (c2ShearedTranslateSeq h) = {x : E₂ | shiftShearFun h x = 0} :=
  (contDiff_shiftShearFun h).continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero
    fun _ hx ↦ fderiv_shiftShearFun_ne_zero h hx

/-- For every `h : ℕ`, the reduced boundary, measure-theoretic essential frontier, and topological
frontier of `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq h` coincide. -/
theorem reducedBoundary_c2ShearedTranslateSeq_eq_frontier (h : ℕ) :
    reducedBoundary volume ⊤ (c2ShearedTranslateSeq h) =
      frontier (essentialInterior volume (c2ShearedTranslateSeq h)) := by
  rw [essentialInterior_c2ShearedTranslateSeq h]
  exact Subset.antisymm reducedBoundary_subset_frontier fun x hx ↦
    (outerNormal_setOf_pos (by simp) (contDiff_shiftShearFun h) (isCompact_sublevel_shiftShearFun h)
      (fun _ hy ↦ fderiv_shiftShearFun_ne_zero h hy) hx).1

private lemma c2ShearedTranslateSeq_subset_ball (h : ℕ) :
    c2ShearedTranslateSeq h ⊆ ball (0 : E₂) 2 := by
  intro x hx
  have hy := c2ShearedDisk_subset_ball_nine_fifths hx
  rw [mem_ball, dist_zero_right] at hy ⊢
  change ‖x + shiftVec h‖ < 9 / 5 at hy
  have hsh : ‖shiftVec h‖ ≤ 1 / 10 := by
    have hge : (10 : ℝ) ≤ (h : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) h]
    dsimp [shiftVec]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      show ‖e₀‖ = 1 by simp [e₀], mul_one, one_div]
    exact inv_anti₀ (by norm_num) hge
  calc ‖x‖ = ‖(x + shiftVec h) - shiftVec h‖ := by abel_nf
    _ ≤ ‖x + shiftVec h‖ + ‖shiftVec h‖ := norm_sub_le _ _
    _ < 9 / 5 + 1 / 10 := by linarith
    _ < 2 := by norm_num

/-- The horizontal translates `PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq h` converge
in `L¹` to `PaperLib.Geometry.MeasureTheory.c2ShearedDisk`. -/
theorem tendsto_volume_symmDiff_c2ShearedTranslateSeq :
    Tendsto (fun h ↦ volume (c2ShearedTranslateSeq h ∆ c2ShearedDisk)) atTop (𝓝 0) := by
  have hopen : IsOpen c2ShearedDisk :=
    isOpen_lt continuous_const contDiff_shearFun.continuous
  have hnull_fr : volume (frontier c2ShearedDisk) = 0 := by
    rw [frontier_c2ShearedDisk]
    exact measure_setOf_eq_zero_of_fderiv_ne_zero (by simp)
      (contDiff_shearFun.of_le (by norm_num)) fun _ hx ↦ fderiv_shearFun_ne_zero hx
  have hsh_zero : Tendsto shiftVec atTop (𝓝 0) := by
    have hinv : Tendsto (fun h : ℕ ↦ ((h : ℝ) + 10)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [show shiftVec = fun h : ℕ ↦ ((h : ℝ) + 10)⁻¹ • e₀ from rfl]
    simpa using hinv.smul_const e₀
  let F : ℕ → E₂ → ℝ := fun h x ↦ (c2ShearedTranslateSeq h ∆ c2ShearedDisk).indicator 1 x
  let B : E₂ → ℝ := (ball (0 : E₂) 2).indicator 1
  have hB_int : Integrable B volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)
  have hF_meas (h : ℕ) : AEStronglyMeasurable (F h) volume := by
    have hm1 : MeasurableSet (c2ShearedTranslateSeq h) :=
      hopen.preimage (continuous_add_const _) |>.measurableSet
    exact (measurable_const.indicator (hm1.symmDiff hopen.measurableSet)).aestronglyMeasurable
  have hF_bound (h : ℕ) : ∀ᵐ x ∂volume, ‖F h x‖ ≤ B x := .of_forall fun x ↦ by
    have hsub : c2ShearedTranslateSeq h ∆ c2ShearedDisk ⊆ ball (0 : E₂) 2 :=
      symmDiff_subset_union.trans (union_subset (c2ShearedTranslateSeq_subset_ball h)
        (c2ShearedDisk_subset_ball_nine_fifths.trans (ball_subset_ball (by norm_num))))
    by_cases hx : x ∈ c2ShearedTranslateSeq h ∆ c2ShearedDisk
    · simp [F, B, hx, hsub hx]
    · by_cases hxB : x ∈ ball (0 : E₂) 2 <;> simp [F, B, hx, hxB]
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun h ↦ F h x) atTop (𝓝 0) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull_fr] with x (hx_nfr : x ∉ frontier c2ShearedDisk)
    have hpt : Tendsto (fun h ↦ x + shiftVec h) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hsh_zero
    by_cases hx_in : x ∈ c2ShearedDisk
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpt.eventually (hopen.mem_nhds hx_in)] with h hh
      change x ∈ c2ShearedTranslateSeq h at hh
      have hnot : x ∉ c2ShearedTranslateSeq h ∆ c2ShearedDisk := by simp [mem_symmDiff, hx_in, hh]
      simp [F, hnot]
    · have hx_ncl : x ∉ closure c2ShearedDisk := fun hcl ↦
        hx_nfr ⟨hcl, by rwa [hopen.interior_eq]⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpt.eventually (isClosed_closure.isOpen_compl.mem_nhds hx_ncl)] with h hh
      have hh' : x ∉ c2ShearedTranslateSeq h := fun hm ↦ hh (subset_closure hm)
      have hnot : x ∉ c2ShearedTranslateSeq h ∆ c2ShearedDisk := by simp [mem_symmDiff, hx_in, hh']
      simp [F, hnot]
  have hint_tend : Tendsto (fun h ↦ ∫ x, F h x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence B hF_meas hB_int hF_bound hF_lim
  have heq_vol (h : ℕ) : volume (c2ShearedTranslateSeq h ∆ c2ShearedDisk) =
      ENNReal.ofReal (∫ x, F h x) := by
    have hm1 : MeasurableSet (c2ShearedTranslateSeq h) :=
      hopen.preimage (continuous_add_const _) |>.measurableSet
    have hm : MeasurableSet (c2ShearedTranslateSeq h ∆ c2ShearedDisk) :=
      hm1.symmDiff hopen.measurableSet
    have hsub : c2ShearedTranslateSeq h ∆ c2ShearedDisk ⊆ ball (0 : E₂) 2 :=
      symmDiff_subset_union.trans (union_subset (c2ShearedTranslateSeq_subset_ball h)
        (c2ShearedDisk_subset_ball_nine_fifths.trans (ball_subset_ball (by norm_num))))
    have hfin : volume (c2ShearedTranslateSeq h ∆ c2ShearedDisk) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
    rw [integral_indicator_one hm, measureReal_def, ENNReal.ofReal_toReal hfin]
  simpa [heq_vol] using ENNReal.tendsto_ofReal hint_tend

/-! ### 4. Outer-Normal Singularity Along `topCap` and Refutation of `C^{1,α}` (`α > 1 / 4`) -/

private def capRadSq (t : ℝ) : ℝ :=
  1 - (9 / 2) * capS t * c2ShearProfile t + (1 - t ^ 2) * (shearD1 t) ^ 2

private lemma capRadSq_eq_sum_sq {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    capRadSq t = (t - capS t * shearD1 t) ^ 2 + (capS t) ^ 2 := by
  have htf1 : t * shearD1 t = (9 / 4) * c2ShearProfile t := by
    dsimp [shearD1, c2ShearProfile]
    by_cases ht0 : t = 0
    · simp [ht0, Real.zero_rpow (by norm_num : (9 / 4 : ℝ) ≠ 0)]
    · have hp : 0 < |t| := abs_pos.mpr ht0
      have htsq : t * t = |t| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs, sq]
      calc t * ((4 / 5) * t * |t| ^ (1 / 4 : ℝ))
          = (4 / 5) * ((t * t) * |t| ^ (1 / 4 : ℝ)) := by ring
        _ = (4 / 5) * (|t| ^ (9 / 4 : ℝ)) := by rw [htsq, ← Real.rpow_add hp]; norm_num
        _ = (9 / 4) * ((16 / 45) * |t| ^ (9 / 4 : ℝ)) := by ring
  dsimp [capRadSq]
  have hsq := capS_sq ht
  calc 1 - (9 / 2) * capS t * c2ShearProfile t + (1 - t ^ 2) * (shearD1 t) ^ 2
      = 1 - 2 * capS t * (t * shearD1 t) + (capS t) ^ 2 * (shearD1 t) ^ 2 := by
          rw [htf1, hsq]; ring
    _ = (t - capS t * shearD1 t) ^ 2 + (capS t) ^ 2 := by
          have : t ^ 2 + (capS t) ^ 2 = 1 := by linarith
          nlinarith

private lemma capRadSq_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < capRadSq t := by
  rw [capRadSq_eq_sum_sq ht]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (capS_pos ht))

private lemma contDiffAt_capRadSq_two_zero : ContDiffAt ℝ 2 capRadSq 0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - (9 / 2) * capS t * c2ShearProfile t) 0 :=
    contDiffAt_const.sub
      ((contDiffAt_const.mul (contDiffAt_capS ht0)).mul contDiff_c2ShearProfile.contDiffAt)
  have hf1_sq : ContDiff ℝ 2 (fun t : ℝ ↦ (shearD1 t) ^ 2) := by
    have heq : (fun t : ℝ ↦ (shearD1 t) ^ 2) = fun t : ℝ ↦ (16 / 25) * |t| ^ (5 / 2 : ℝ) := by
      ext t; dsimp [shearD1]
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
      · have hp : 0 < |t| := abs_pos.mpr ht
        calc ((4 / 5) * t * |t| ^ (1 / 4 : ℝ)) ^ 2
            = (16 / 25) * (t ^ 2 * (|t| ^ (1 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ))) := by ring
          _ = (16 / 25) * (|t| ^ (2 : ℝ) * (|t| ^ (1 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ))) := by
              rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
          _ = (16 / 25) * |t| ^ (5 / 2 : ℝ) := by
              rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    rw [heq]
    exact contDiff_const.mul (contDiff_two_abs_rpow (by norm_num))
  exact h1.add ((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul hf1_sq.contDiffAt)

private def capQ (t : ℝ) : ℝ := Real.sqrt (capRadSq t)

private def capNu (t : ℝ) : E₂ :=
  ((t - capS t * shearD1 t) / capQ t) • e₀ + (capS t / capQ t) • e₁

@[simp] private lemma capQ_zero : capQ 0 = 1 := by simp [capQ, capRadSq]

private lemma capQ_pos {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < capQ t :=
  Real.sqrt_pos.mpr (capRadSq_pos ht)

private lemma outerNormal_topCap {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    outerNormal volume ⊤ c2ShearedDisk (topCap t) = capNu t := by
  have hout := (outerNormal_setOf_pos (by simp) contDiff_shearFun isCompact_sublevel_shearFun
    (fun _ hx ↦ fderiv_shearFun_ne_zero hx) (topCap_mem_frontier ht)).2
  rw [show {y : E₂ | 0 < shearFun y} = c2ShearedDisk from rfl] at hout
  rw [hout, gradient_shearFun]
  have hc0 : (topCap t) 0 = t := by simp [topCap]
  have hc1 : (topCap t) 1 - c2ShearProfile ((topCap t) 0) = capS t := by simp [topCap]
  have hg : shearGradVec (topCap t) =
      (-2 : ℝ) • ((t - capS t * shearD1 t) • e₀ + capS t • e₁) := by
    dsimp [shearGradVec]; rw [hc1, hc0]; ext i; fin_cases i <;> simp [e₀, e₁]; ring
  have hnorm_vec : ‖(t - capS t * shearD1 t) • e₀ + capS t • e₁‖ = capQ t := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_e_lin, ← capRadSq_eq_sum_sq ht, capQ]
  have hq_pos := capQ_pos ht
  rw [hg, norm_smul, hnorm_vec, show ‖(-2 : ℝ)‖ = 2 by norm_num]
  dsimp [capNu]
  ext i; fin_cases i <;> simp [e₀, e₁] <;> field_simp [hq_pos.ne']

private lemma capNu_zero : capNu 0 = e₁ := by simp [capNu]

private lemma contDiffAt_capQ_two_zero : ContDiffAt ℝ 2 capQ 0 :=
  contDiffAt_capRadSq_two_zero.sqrt (by
    have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
    exact (capRadSq_pos ht0).ne')

private lemma contDiff_on_capQ {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ContDiffAt ℝ 1 capQ t := by
  have h1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s - capS s * shearD1 s) ^ 2 + (capS s) ^ 2) t :=
    ((contDiffAt_id.sub ((contDiffAt_capS ht).mul contDiff_shearD1.contDiffAt)).pow 2).add
      ((contDiffAt_capS ht).pow 2)
  have heq : capRadSq =ᶠ[𝓝 t] fun s ↦ (s - capS s * shearD1 s) ^ 2 + (capS s) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using capRadSq_eq_sum_sq hs
  exact (h1.congr_of_eventuallyEq heq).sqrt (capRadSq_pos ht).ne'

private def capQ' (t : ℝ) : ℝ := deriv capQ t

private lemma hasDerivAt_capQ {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt capQ (capQ' t) t :=
  ((contDiff_on_capQ ht).differentiableAt one_ne_zero).hasDerivAt

private lemma differentiableAt_capQ'_zero : DifferentiableAt ℝ capQ' 0 := by
  have hc1 : ContDiffAt ℝ 1 (fun t ↦ fderiv ℝ capQ t 1) 0 :=
    (contDiffAt_capQ_two_zero.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have heq : (fun t ↦ fderiv ℝ capQ t 1) = capQ' := rfl
  rw [heq] at hc1
  exact hc1.differentiableAt one_ne_zero

@[simp] private lemma capQ'_zero : capQ' 0 = 0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - capS s * shearD1 s) ^ 2 + (capS s) ^ 2) 0 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - capS s * shearD1 s) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).sub
        ((hasDerivAt_capS ht0).mul (hasDerivAt_shearD1 0))).congr_deriv (by simp))
    have hd2 : HasDerivAt (fun s : ℝ ↦ (capS s) ^ 2) 0 0 :=
      ((hasDerivAt_capS ht0).pow 2).congr_deriv (by simp)
    exact ((hd1.pow 2).add hd2).congr_deriv (by simp)
  have heq : capRadSq =ᶠ[𝓝 0] fun s ↦ (s - capS s * shearD1 s) ^ 2 + (capS s) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0] with s hs using capRadSq_eq_sum_sq hs
  have hd_sqrt := (h1.congr_of_eventuallyEq heq).sqrt (capRadSq_pos ht0).ne'
  simp only [zero_div] at hd_sqrt
  exact (hasDerivAt_capQ ht0).unique hd_sqrt

private def capNuRem0 (t : ℝ) : ℝ :=
  ((1 - capS' t * shearD1 t) * capQ t - (t - capS t * shearD1 t) * capQ' t) / (capQ t) ^ 2

private def capNu1' (t : ℝ) : ℝ :=
  (capS' t * capQ t - capS t * capQ' t) / (capQ t) ^ 2

private def capNu' (t : ℝ) : E₂ :=
  (-(capS t / capQ t) * shearD2 t + capNuRem0 t) • e₀ + capNu1' t • e₁

private lemma hasDerivAt_capNu {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt capNu (capNu' t) t := by
  have hq0 : capQ t ≠ 0 := (capQ_pos ht).ne'
  have hnum0 : HasDerivAt (fun s ↦ s - capS s * shearD1 s)
      (1 - (capS' t * shearD1 t + capS t * shearD2 t)) t :=
    (hasDerivAt_id t).sub ((hasDerivAt_capS ht).mul (hasDerivAt_shearD1 t))
  refine (((hnum0.div (hasDerivAt_capQ ht) hq0).smul_const e₀).add
    (((hasDerivAt_capS ht).div (hasDerivAt_capQ ht) hq0).smul_const e₁)).congr_deriv ?_
  ext i; dsimp [capNu', capNuRem0, capNu1']; fin_cases i <;> simp [e₀, e₁]; field_simp [hq0]; ring

private lemma capNu'_zero : capNu' 0 = e₀ := by simp [capNu', capNuRem0, capNu1']

private lemma differentiableAt_capNuRem_zero :
    DifferentiableAt ℝ (fun t ↦ (capNuRem0 t - capNuRem0 0) • e₀ + (capNu1' t - capNu1' 0) • e₁)
      0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hq0 : (capQ 0) ^ 2 ≠ 0 := by simp
  have hd_S : DifferentiableAt ℝ capS 0 := (hasDerivAt_capS ht0).differentiableAt
  have hd_S' : DifferentiableAt ℝ capS' 0 := (contDiffAt_capS' (n := 1) ht0).differentiableAt
    one_ne_zero
  have hd_f1 : DifferentiableAt ℝ shearD1 0 := (hasDerivAt_shearD1 0).differentiableAt
  have hd_Q : DifferentiableAt ℝ capQ 0 := (hasDerivAt_capQ ht0).differentiableAt
  have hd_Q' : DifferentiableAt ℝ capQ' 0 := differentiableAt_capQ'_zero
  have hd0 : DifferentiableAt ℝ capNuRem0 0 :=
    ((((differentiableAt_const 1).sub (hd_S'.mul hd_f1)).mul hd_Q).sub
      ((differentiableAt_id.sub (hd_S.mul hd_f1)).mul hd_Q')).div (hd_Q.pow 2) hq0
  have hd1 : DifferentiableAt ℝ capNu1' 0 :=
    ((hd_S'.mul hd_Q).sub (hd_S.mul hd_Q')).div (hd_Q.pow 2) hq0
  exact ((hd0.sub (differentiableAt_const _)).smul_const e₀).add
    ((hd1.sub (differentiableAt_const _)).smul_const e₁)

private lemma continuousAt_capNu'_zero : ContinuousAt capNu' 0 := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hc_main : ContinuousAt (fun t ↦ (-(capS t / capQ t) * shearD2 t) • e₀) 0 :=
    ((((hasDerivAt_capS ht0).continuousAt.div (hasDerivAt_capQ ht0).continuousAt
      (by simp)).neg.mul continuous_shearD2.continuousAt).smul_const e₀)
  have heq : capNu' = fun t ↦ (-(capS t / capQ t) * shearD2 t) • e₀ +
      ((capNuRem0 t - capNuRem0 0) • e₀ + (capNu1' t - capNu1' 0) • e₁) +
      (capNuRem0 0 • e₀ + capNu1' 0 • e₁) := by
    ext t i; dsimp [capNu']; fin_cases i <;> simp [e₀, e₁]; ring
  rw [heq]
  exact (hc_main.add differentiableAt_capNuRem_zero.continuousAt).add continuousAt_const

private def fourthScale (k : ℕ) : ℝ := (((k : ℝ) + 3)⁻¹) ^ 4

private lemma fourthScale_mem_Ioo (k : ℕ) : fourthScale k ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hp : 0 < ((k : ℝ) + 3)⁻¹ := inv_pos.mpr (by positivity)
  have hle : ((k : ℝ) + 3)⁻¹ ≤ 1 / 3 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hp4 : (((k : ℝ) + 3)⁻¹) ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hp.le hle 4
  constructor <;> dsimp [fourthScale] <;> linarith [pow_pos hp 4]

private lemma tendsto_fourthScale_zero : Tendsto fourthScale atTop (𝓝 0) := by
  have ha0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [show (0 : ℝ) = 0 ^ 4 by norm_num]
  exact ha0.pow 4

private lemma tendsto_fourth_scale_diff_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : ℝ → F} (hΦ : DifferentiableAt ℝ Φ 0) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) • (Φ (fourthScale k) - Φ 0)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
  have ha_pos (k : ℕ) : 0 < a k := inv_pos.mpr (by positivity)
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hτ_tend : Tendsto fourthScale atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_fourthScale_zero,
      Eventually.of_forall fun k ↦ (pow_pos (ha_pos k) 4).ne'⟩
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hΦ.hasDerivAt).comp hτ_tend
  have ha3 : Tendsto (fun k ↦ (a k) ^ 3) atTop (𝓝 0) := by simpa using ha0.pow 3
  have hprod : Tendsto (fun k : ℕ ↦ ((a k) ^ 3) • ((fourthScale k)⁻¹ •
      (Φ (0 + fourthScale k) - Φ 0))) atTop (𝓝 ((0 : ℝ) • deriv Φ 0)) := ha3.smul hsl
  rw [zero_smul] at hprod
  refine hprod.congr fun k ↦ ?_
  have hk : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [zero_add, smul_smul]
  congr 1
  dsimp [a, fourthScale]
  field_simp [hk]

private lemma top_pole_profile_and_grad_neg {ε g₀ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hg₀_abs : |g₀| < 1 / 10) (hu0 : shearFun (ε • e₀ + (1 + g₀) • e₁) = 0) :
    g₀ < 0 ∧ fderiv ℝ shearFun (ε • e₀ + (1 + g₀) • e₁) e₀ < 0 := by
  dsimp [shearFun] at hu0
  simp only [e₀_coord_zero, e₁_coord_zero, e₀_coord_one, e₁_coord_one, mul_one, mul_zero,
    add_zero, zero_add] at hu0
  have hfε_le : c2ShearProfile ε ≤ (16 / 45) * ε ^ 2 := by
    dsimp [c2ShearProfile]
    rw [abs_of_pos hε_pos, show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.rpow_add hε_pos,
      show ε ^ (2 : ℝ) = ε ^ 2 by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    have hle1 : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε_pos.le (by linarith) (by norm_num)
    nlinarith
  have hfε_nn : 0 ≤ c2ShearProfile ε :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have hpos_term : 0 < 1 + g₀ - c2ShearProfile ε := by
    have : c2ShearProfile ε ≤ 16 / 4500 := by nlinarith
    linarith [(abs_lt.mp hg₀_abs).1]
  have hsq_eq : (1 + g₀ - c2ShearProfile ε) ^ 2 = 1 - ε ^ 2 := by linarith
  have hle_half : 1 + g₀ - c2ShearProfile ε ≤ 1 - ε ^ 2 / 2 := by
    have : (1 + g₀ - c2ShearProfile ε) ^ 2 ≤ (1 - ε ^ 2 / 2) ^ 2 := by
      rw [hsq_eq]; nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [fderiv_shearFun, toDual_apply_apply, shearGradVec, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_e₀, inner_e₁]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀_coord_zero, e₁_coord_zero,
    e₀_coord_one, e₁_coord_one, mul_one, mul_zero, add_zero, zero_add]
  have hdiff_le : |1 + g₀ - c2ShearProfile ε| ≤ 1 := by
    have : (1 + g₀ - c2ShearProfile ε) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_abs (1 + g₀ - c2ShearProfile ε), abs_nonneg (1 + g₀ - c2ShearProfile ε)]
  have hf1_le : shearD1 ε ≤ (4 / 5) * ε := by
    dsimp [shearD1]
    rw [abs_of_pos hε_pos]
    have : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε_pos.le (by linarith) (by norm_num)
    nlinarith
  have hf1_nn : 0 ≤ shearD1 ε := by
    dsimp [shearD1]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
  nlinarith [(abs_le.mp hdiff_le).2]

private lemma tendsto_fourth_scale_holder_deriv_zero {α : ℝ} (hα : 1 / 4 < α)
    {dv : E₂ → (E₂ →L[ℝ] ℝ)} {C : ℝ} (hC0 : 0 ≤ C)
    (hH : ∀ x ∈ frontier c2ShearedDisk, ∀ y ∈ frontier c2ShearedDisk,
      ‖dv x - dv y‖ ≤ C * dist x y ^ α) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      (dv (topCap (fourthScale k)) (topCap' (fourthScale k)) - dv (topCap 0) (topCap' 0)))
      atTop (𝓝 0) := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hd_γ' : DifferentiableAt ℝ topCap' 0 :=
    (differentiableAt_const e₀).add
      (((hasDerivAt_shearD1 0).differentiableAt.add
        ((contDiffAt_capS' (n := 1) ht0).differentiableAt one_ne_zero)).smul_const e₁)
  have ht_part2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      dv (topCap 0) (topCap' (fourthScale k) - topCap' 0)) atTop (𝓝 0) := by
    have h0 := ((dv (topCap 0)).continuous.tendsto 0).comp (tendsto_fourth_scale_diff_zero hd_γ')
    rw [map_zero] at h0
    exact h0.congr fun k ↦ by simp [map_smul, smul_eq_mul]
  have ht_part1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      (dv (topCap (fourthScale k)) - dv (topCap 0)) (topCap' (fourthScale k))) atTop (𝓝 0) := by
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
    have ha_pos (k : ℕ) : 0 < a k := inv_pos.mpr (by positivity)
    have ha0 : Tendsto a atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlip_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖topCap s - topCap 0‖ ≤ 2 * ‖s‖ := by
      have hd0 : HasDerivAt topCap e₀ 0 := by simpa [topCap'] using hasDerivAt_topCap ht0
      filter_upwards [hd0.hasFDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [sub_zero] at hs
      have hs' : ‖topCap s - topCap 0 - s • e₀‖ ≤ 1 * ‖s‖ := by
        simpa [ContinuousLinearMap.smulRight_apply] using hs
      have h2 : ‖s • e₀‖ = ‖s‖ := by simp [norm_smul, e₀]
      calc ‖topCap s - topCap 0‖
          = ‖(topCap s - topCap 0 - s • e₀) + s • e₀‖ := by abel_nf
        _ ≤ ‖topCap s - topCap 0 - s • e₀‖ + ‖s • e₀‖ := norm_add_le _ _
        _ ≤ 2 * ‖s‖ := by linarith
    have hγ'_cont : Tendsto (fun k ↦ ‖topCap' (fourthScale k)‖) atTop (𝓝 ‖topCap' 0‖) :=
      (hd_γ'.continuousAt.norm.tendsto).comp tendsto_fourthScale_zero
    have hpow_zero : Tendsto (fun k ↦ C * (2 ^ α * (‖topCap' 0‖ + 1)) * (a k) ^ (4 * α - 1))
        atTop (𝓝 0) := by
      have hp : 0 < 4 * α - 1 := by linarith
      have hc : Continuous (fun s : ℝ ↦ |s| ^ (4 * α - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
      have ht := (hc.tendsto 0).comp ha0
      rw [abs_zero, Real.zero_rpow hp.ne'] at ht
      have hrp : Tendsto (fun k ↦ (a k) ^ (4 * α - 1)) atTop (𝓝 0) :=
        ht.congr fun k ↦ by dsimp; rw [abs_of_pos (ha_pos k)]
      simpa using hrp.const_mul (C * (2 ^ α * (‖topCap' 0‖ + 1)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow_zero)
    filter_upwards [tendsto_fourthScale_zero.eventually hlip_ev,
      hγ'_cont.eventually (gt_mem_nhds (lt_add_one ‖topCap' 0‖))] with k hlip hk_norm
    have hap := ha_pos k
    have hτp : 0 < fourthScale k := pow_pos hap 4
    have hα_pos : 0 < α := by linarith
    have hdist_le : dist (topCap (fourthScale k)) (topCap 0) ≤ 2 * fourthScale k := by
      rw [dist_eq_norm]; rwa [Real.norm_eq_abs, abs_of_pos hτp] at hlip
    have hrpow_le : dist (topCap (fourthScale k)) (topCap 0) ^ α ≤ 2 ^ α * (a k) ^ (4 * α) := by
      calc dist (topCap (fourthScale k)) (topCap 0) ^ α
          ≤ (2 * fourthScale k) ^ α := Real.rpow_le_rpow dist_nonneg hdist_le hα_pos.le
        _ = 2 ^ α * (fourthScale k) ^ α := Real.mul_rpow (by norm_num) hτp.le
        _ = 2 ^ α * (a k) ^ (4 * α) := by
            change 2 ^ α * ((a k) ^ 4) ^ α = 2 ^ α * (a k) ^ (4 * α)
            rw [← Real.rpow_natCast (a k) 4, ← Real.rpow_mul hap.le]; norm_num
    have hclm : ‖(dv (topCap (fourthScale k)) - dv (topCap 0)) (topCap' (fourthScale k))‖ ≤
        C * dist (topCap (fourthScale k)) (topCap 0) ^ α * (‖topCap' 0‖ + 1) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul (hH _ (topCap_mem_frontier (fourthScale_mem_Ioo k)) _ (topCap_mem_frontier ht0))
          hk_norm.le (norm_nonneg _) (mul_nonneg hC0 (Real.rpow_nonneg dist_nonneg _))
    have hak_inv : (k : ℝ) + 3 = (a k) ^ (-1 : ℝ) := by dsimp [a]; rw [Real.rpow_neg_one, inv_inv]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3),
      ← Real.norm_eq_abs]
    calc ((k : ℝ) + 3) * ‖(dv (topCap (fourthScale k)) - dv (topCap 0))
            (topCap' (fourthScale k))‖
        ≤ ((a k) ^ (-1 : ℝ)) * (C * (2 ^ α * (a k) ^ (4 * α)) * (‖topCap' 0‖ + 1)) := by
          rw [← hak_inv]
          exact mul_le_mul_of_nonneg_left (hclm.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le hC0) (by positivity))) (by positivity)
      _ = C * (2 ^ α * (‖topCap' 0‖ + 1)) * ((a k) ^ (-1 : ℝ) * (a k) ^ (4 * α)) := by ring
      _ = C * (2 ^ α * (‖topCap' 0‖ + 1)) * (a k) ^ (4 * α - 1) := by
          rw [← Real.rpow_add hap]; ring_nf
  simpa using (ht_part1.add ht_part2).congr fun k ↦ by simp [sub_apply, map_sub]; ring

private lemma tendsto_fourth_scale_capNu'_diff (L₀ : E₂ →L[ℝ] ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * L₀ (capNu' (fourthScale k) - capNu' 0))
      atTop (𝓝 (-(L₀ e₀))) := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  let H : ℝ → E₂ := fun t ↦ (capNuRem0 t - capNuRem0 0) • e₀ + (capNu1' t - capNu1' 0) • e₁
  have hH0 : H 0 = 0 := by simp [H]
  have ht_H : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * L₀ (H (fourthScale k))) atTop (𝓝 0) := by
    have h0 := (L₀.continuous.tendsto 0).comp
      (tendsto_fourth_scale_diff_zero differentiableAt_capNuRem_zero)
    rw [map_zero] at h0
    refine h0.congr fun k ↦ ?_
    change L₀ (((k : ℝ) + 3) • (H (fourthScale k) - H 0)) = ((k : ℝ) + 3) * L₀ (H (fourthScale k))
    rw [hH0, sub_zero, map_smul, smul_eq_mul]
  have ht_sing : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      L₀ ((-(capS (fourthScale k) / capQ (fourthScale k)) * shearD2 (fourthScale k)) • e₀))
      atTop (𝓝 (-(L₀ e₀))) := by
    have hSQ : Tendsto (fun k ↦ -(capS (fourthScale k) / capQ (fourthScale k)) * L₀ e₀) atTop
        (𝓝 (-(capS 0 / capQ 0) * L₀ e₀)) :=
      ((((hasDerivAt_capS ht0).continuousAt.div (hasDerivAt_capQ ht0).continuousAt
        (by simp)).neg.tendsto.comp tendsto_fourthScale_zero)).mul_const (L₀ e₀)
    rw [capS_zero, capQ_zero, div_one, neg_one_mul] at hSQ
    refine hSQ.congr fun k ↦ ?_
    let a : ℝ := ((k : ℝ) + 3)⁻¹
    have hap : 0 < a := inv_pos.mpr (by positivity)
    have hf2 : shearD2 (fourthScale k) = a := by
      change |a ^ 4| ^ (1 / 4 : ℝ) = a
      rw [abs_of_pos (pow_pos hap 4), ← Real.rpow_natCast a 4, ← Real.rpow_mul hap.le]
      norm_num
    have hk : ((k : ℝ) + 3) * a = 1 := mul_inv_cancel₀ (by positivity)
    rw [map_smul, smul_eq_mul, hf2]
    calc -(capS (fourthScale k) / capQ (fourthScale k)) * L₀ e₀
        = (((k : ℝ) + 3) * a) * (-(capS (fourthScale k) / capQ (fourthScale k)) * L₀ e₀) := by
          rw [hk, one_mul]
      _ = ((k : ℝ) + 3) * (-(capS (fourthScale k) / capQ (fourthScale k)) * a * L₀ e₀) := by ring
  have hsplit (t : ℝ) : capNu' t - capNu' 0 =
      (-(capS t / capQ t) * shearD2 t) • e₀ + H t := by
    have h0rem : capNuRem0 0 = 1 := by simp [capNuRem0]
    have h1rem : capNu1' 0 = 0 := by simp [capNu1']
    rw [capNu'_zero]; dsimp [capNu', H]
    rw [h0rem, h1rem]
    ext i; fin_cases i <;> simp [e₀, e₁]; ring
  simpa [hsplit, map_add, mul_add] using ht_sing.add ht_H

/-- **Single-step `C^{1,α}` normal-graph obstruction (`α > 1 / 4`)**: for every `α > 1 / 4` and
every `h : ℕ`, there does **not** exist a `C^{1,α}` profile `(v, dv)` on `frontier c2ShearedDisk`
with `|v (0, 1)| < 1 / 10` whose normal graph along `outerNormal volume ⊤ c2ShearedDisk` lies in
`frontier (essentialInterior volume (c2ShearedTranslateSeq h))`. -/
theorem not_exists_c1Holder_normalGraph_c2ShearedTranslateSeq {α : ℝ} (hα : 1 / 4 < α) (h : ℕ)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dv : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hmem : MemC1HolderOn (frontier c2ShearedDisk) α v dv)
    (hv_small : |v (EuclideanSpace.single 1 1)| < 1 / 10)
    (hgraph : {x + v x • outerNormal volume ⊤ c2ShearedDisk x | x ∈ frontier c2ShearedDisk} ⊆
      frontier (essentialInterior volume (c2ShearedTranslateSeq h))) :
    False := by
  have ht0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  set ε : ℝ := ((h : ℝ) + 10)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  have hε_le : ε ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) h])
  let g : ℝ → ℝ := fun t ↦ v (topCap t)
  let g' : ℝ → ℝ := fun t ↦ dv (topCap t) (topCap' t)
  have hg_deriv {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : HasDerivAt g (g' t) t :=
    (hmem.1 (topCap t) (topCap_mem_frontier ht)).comp_hasDerivAt t (hasDerivAt_topCap ht)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ topCap_mem_frontier hs)
  let W : ℝ → E₂ := fun t ↦ topCap t + g t • capNu t + shiftVec h
  have hW_zero {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : shearFun (W t) = 0 := by
    have hmem_gr : topCap t + g t • outerNormal volume ⊤ c2ShearedDisk (topCap t) ∈
        frontier (essentialInterior volume (c2ShearedTranslateSeq h)) :=
      hgraph ⟨topCap t, topCap_mem_frontier ht, rfl⟩
    rw [essentialInterior_c2ShearedTranslateSeq h, frontier_c2ShearedTranslateSeq h,
      outerNormal_topCap ht] at hmem_gr
    exact hmem_gr
  have hW0_eq : W 0 = ε • e₀ + (1 + g 0) • e₁ := by
    dsimp [W, shiftVec, ε]; rw [topCap_zero, capNu_zero]
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hg0_abs : |g 0| < 1 / 10 := by simpa [g, topCap_zero, e₁] using hv_small
  let L : ℝ → (E₂ →L[ℝ] ℝ) := fun t ↦ fderiv ℝ shearFun (W t)
  obtain ⟨hg0_neg, hL0_neg⟩ : g 0 < 0 ∧ L 0 e₀ < 0 := by
    dsimp [L]; rw [hW0_eq]
    exact top_pole_profile_and_grad_neg hε_pos hε_le hg0_abs (hW0_eq ▸ hW_zero ht0)
  have hW_deriv {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt W (topCap' t + g' t • capNu t + g t • capNu' t) t :=
    ((((hasDerivAt_topCap ht).add ((hg_deriv ht).smul (hasDerivAt_capNu ht))).add
      (hasDerivAt_const t (shiftVec h))).congr_deriv (by abel))
  have heq_deriv {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
      L t (topCap' t) + g' t * L t (capNu t) + g t * L t (capNu' t) = 0 := by
    have hchain := (hasFDerivAt_shearFun (W t)).comp_hasDerivAt t (hW_deriv ht)
    have hconst : HasDerivAt (fun s ↦ shearFun (W s)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ hW_zero hs)
    have hu := hchain.unique hconst
    rw [← fderiv_shearFun] at hu
    simpa [L, map_add, map_smul, smul_eq_mul] using hu
  have hd_L : DifferentiableAt ℝ L 0 :=
    ((contDiff_shearFun.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      (W 0)).comp 0 (hW_deriv ht0).differentiableAt
  have hd_γ' : DifferentiableAt ℝ topCap' 0 :=
    (differentiableAt_const e₀).add
      (((hasDerivAt_shearD1 0).differentiableAt.add
        ((contDiffAt_capS' (n := 1) ht0).differentiableAt one_ne_zero)).smul_const e₁)
  have hd_ν : DifferentiableAt ℝ capNu 0 := (hasDerivAt_capNu ht0).differentiableAt
  let τ : ℕ → ℝ := fourthScale
  have ht_Lγ' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * (L (τ k) (topCap' (τ k)) - L 0 (topCap' 0)))
      atTop (𝓝 0) := tendsto_fourth_scale_diff_zero (hd_L.clm_apply hd_γ')
  have ht_Lν : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * (L (τ k) (capNu (τ k)) - L 0 (capNu 0)))
      atTop (𝓝 0) := tendsto_fourth_scale_diff_zero (hd_L.clm_apply hd_ν)
  obtain ⟨_, _, hC0, _, hH⟩ := hmem
  have ht_g' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * (g' (τ k) - g' 0)) atTop (𝓝 0) :=
    tendsto_fourth_scale_holder_deriv_zero hα hC0 hH
  have ht_term2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      (g' (τ k) * L (τ k) (capNu (τ k)) - g' 0 * L 0 (capNu 0))) atTop (𝓝 0) := by
    have hLν_cont : Tendsto (fun k ↦ L (τ k) (capNu (τ k))) atTop (𝓝 (L 0 (capNu 0))) :=
      ((hd_L.clm_apply hd_ν).continuousAt.tendsto).comp tendsto_fourthScale_zero
    simpa using ((ht_g'.mul hLν_cont).add (ht_Lν.const_mul (g' 0))).congr fun k ↦ by ring
  have ht_g_diff : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * (g (τ k) - g 0)) atTop (𝓝 0) :=
    tendsto_fourth_scale_diff_zero (hg_deriv ht0).differentiableAt
  have ht_L_diff : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 3) • (L (τ k) - L 0)) (capNu' (τ k)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) • (L (τ k) - L 0)) atTop (𝓝 0) :=
      tendsto_fourth_scale_diff_zero hd_L
    have h2 := h1.norm.mul ((continuousAt_capNu'_zero.tendsto.comp tendsto_fourthScale_zero).norm)
    rw [norm_zero, zero_mul] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ ContinuousLinearMap.le_opNorm _ _) h2
  have ht_term3 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) *
      (g (τ k) * L (τ k) (capNu' (τ k)) - g 0 * L 0 (capNu' 0)))
      atTop (𝓝 (-(g 0 * L 0 e₀))) := by
    have hLν'_cont : Tendsto (fun k ↦ L (τ k) (capNu' (τ k))) atTop (𝓝 (L 0 (capNu' 0))) :=
      ((hd_L.continuousAt.clm_apply continuousAt_capNu'_zero).tendsto).comp tendsto_fourthScale_zero
    have hsum := ((ht_g_diff.mul hLν'_cont).add (ht_L_diff.const_mul (g 0))).add
      ((tendsto_fourth_scale_capNu'_diff (L 0)).const_mul (g 0))
    rw [zero_mul, zero_add, mul_zero, zero_add, mul_neg] at hsum
    refine hsum.congr fun k ↦ ?_
    simp only [smul_apply, sub_apply, map_sub, smul_eq_mul]
    ring
  have ht_all : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (-(g 0 * L 0 e₀))) := by
    have hsum := (ht_Lγ'.add ht_term2).add ht_term3
    rw [zero_add, zero_add] at hsum
    refine hsum.congr fun k ↦ ?_
    have hk_eq := heq_deriv (fourthScale_mem_Ioo k)
    have h0_eq := heq_deriv ht0
    linarith [mul_eq_zero_of_right ((k : ℝ) + 3) (by linarith :
      (L (τ k) (topCap' (τ k)) + g' (τ k) * L (τ k) (capNu (τ k)) +
        g (τ k) * L (τ k) (capNu' (τ k))) -
      (L 0 (topCap' 0) + g' 0 * L 0 (capNu 0) + g 0 * L 0 (capNu' 0)) = 0)]
  have hzero_lim : -(g 0 * L 0 e₀) = 0 := tendsto_nhds_unique ht_all tendsto_const_nhds
  nlinarith [mul_pos_of_neg_of_neg hg0_neg hL0_neg]

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (`C³` vs `C²`
reference-domain regularity)**: in `EuclideanSpace ℝ (Fin 2)`,
`PaperLib.Geometry.MeasureTheory.c2ShearedDisk` is a nonempty bounded `C²` perimeter
`ω`-quasiminimizer (`¬ IsC3BoundedDomain`) inside `ball 0 2` and
`PaperLib.Geometry.MeasureTheory.c2ShearedTranslateSeq` is a uniformly bounded sequence of
`ω`-quasiminimizers converging in `L¹` to `c2ShearedDisk` with
`reducedBoundary = frontier ∘ essentialInterior`, yet **neither**
`HasNormalGraphC1HolderConvergence (1 / 2) c2ShearedDisk c2ShearedTranslateSeq` **nor** any
normal-graph `C^{1,α}` convergence (`α > 1 / 4`) along `outerNormal volume ⊤ c2ShearedDisk`
holds. -/
theorem not_tamanini_c2_without_c3 :
    let E := EuclideanSpace ℝ (Fin 2)
    IsC2BoundedDomain c2ShearedDisk ∧
      ¬ IsC3BoundedDomain c2ShearedDisk ∧
      c2ShearedDisk.Nonempty ∧
      c2ShearedDisk ⊆ ball (0 : E) 2 ∧
      (∀ h, c2ShearedTranslateSeq h ⊆ ball (0 : E) 2) ∧
      (∃ ω : ℝ, 0 ≤ ω ∧ IsPerimeterQuasiminimizerOn ω ⊤ c2ShearedDisk ∧
        ∀ h, IsPerimeterQuasiminimizerOn ω ⊤ (c2ShearedTranslateSeq h)) ∧
      Tendsto (fun h ↦ volume (c2ShearedTranslateSeq h ∆ c2ShearedDisk)) atTop (𝓝 0) ∧
      ¬ HasNormalGraphC1HolderConvergence (1 / 2) c2ShearedDisk c2ShearedTranslateSeq ∧
      ∀ α : ℝ, 1 / 4 < α →
        ¬ ∃ (h₀ : ℕ) (v : ℕ → E → ℝ) (dv : ℕ → E → (E →L[ℝ] ℝ)),
          (∀ h ≥ h₀, MemC1HolderOn (frontier c2ShearedDisk) α (v h) (dv h)) ∧
          (∀ h ≥ h₀, reducedBoundary volume ⊤ (c2ShearedTranslateSeq h) =
            {x + v h x • outerNormal volume ⊤ c2ShearedDisk x | x ∈ frontier c2ShearedDisk}) ∧
          Tendsto (fun h ↦ c1HolderNormOn (frontier c2ShearedDisk) (v h) (dv h) α) atTop (𝓝 0) := by
  have hne : c2ShearedDisk.Nonempty := ⟨0, by simp [c2ShearedDisk]⟩
  obtain ⟨ω, hω0, hq0⟩ := exists_isPerimeterQuasiminimizerOn_c2ShearedDisk
  have hqh (h : ℕ) : IsPerimeterQuasiminimizerOn ω ⊤ (c2ShearedTranslateSeq h) := by
    simpa [c2ShearedTranslateSeq_def] using hq0.preimage_addRight
      (((h : ℝ) + 10)⁻¹ • EuclideanSpace.single 0 1)
  have hno_alpha : ∀ α : ℝ, 1 / 4 < α →
      ¬ ∃ (h₀ : ℕ) (v : ℕ → E₂ → ℝ) (dv : ℕ → E₂ → (E₂ →L[ℝ] ℝ)),
        (∀ h ≥ h₀, MemC1HolderOn (frontier c2ShearedDisk) α (v h) (dv h)) ∧
        (∀ h ≥ h₀, reducedBoundary volume ⊤ (c2ShearedTranslateSeq h) =
          {x + v h x • outerNormal volume ⊤ c2ShearedDisk x | x ∈ frontier c2ShearedDisk}) ∧
        Tendsto (fun h ↦ c1HolderNormOn (frontier c2ShearedDisk) (v h) (dv h) α) atTop (𝓝 0) := by
    rintro α hα ⟨h₀, v, dv, hmem, hgr, hnorm⟩
    obtain ⟨N, hN⟩ := (tendsto_order.mp hnorm).2 (1 / 10) (by norm_num) |>.exists_forall_of_atTop
    set h := max h₀ N
    have hh₀ : h ≥ h₀ := le_max_left _ _
    have hnorm_lt : c1HolderNormOn (frontier c2ShearedDisk) (v h) (dv h) α < 1 / 10 :=
      hN h (le_max_right _ _)
    have he₁_fr : e₁ ∈ frontier c2ShearedDisk :=
      topCap_zero ▸ topCap_mem_frontier (by constructor <;> norm_num)
    have hv_lt : |v h e₁| < 1 / 10 :=
      lt_of_le_of_lt ((hmem h hh₀).abs_le_c1HolderNormOn he₁_fr) hnorm_lt
    have hsub : {x + v h x • outerNormal volume ⊤ c2ShearedDisk x | x ∈ frontier c2ShearedDisk} ⊆
        frontier (essentialInterior volume (c2ShearedTranslateSeq h)) := by
      rw [← reducedBoundary_c2ShearedTranslateSeq_eq_frontier h, hgr h hh₀]
    exact not_exists_c1Holder_normalGraph_c2ShearedTranslateSeq hα h (hmem h hh₀) hv_lt hsub
  have hno_tamanini :
      ¬ HasNormalGraphC1HolderConvergence (1 / 2) c2ShearedDisk c2ShearedTranslateSeq := by
    rintro ⟨_, h₀, _, v, dv, _, hreg, hgr, hnorm⟩
    have h38_mem : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
    obtain ⟨N, hN⟩ := (tendsto_order.mp (hnorm (3 / 8) h38_mem)).2 (1 / 10) (by norm_num)
      |>.exists_forall_of_atTop
    set h := max h₀ N
    have hh₀ : h ≥ h₀ := le_max_left _ _
    have he₁_fr : e₁ ∈ frontier c2ShearedDisk :=
      topCap_zero ▸ topCap_mem_frontier (by constructor <;> norm_num)
    have hv_lt : |v h e₁| < 1 / 10 :=
      lt_of_le_of_lt ((hreg h hh₀).1.abs_le_c1HolderNormOn he₁_fr) (hN h (le_max_right _ _))
    exact not_exists_c1Holder_normalGraph_c2ShearedTranslateSeq (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      h (hreg h hh₀).1 hv_lt (hgr h hh₀).1.symm.subset
  exact ⟨isC2BoundedDomain_c2ShearedDisk, not_isC3BoundedDomain_c2ShearedDisk, hne,
    c2ShearedDisk_subset_ball_nine_fifths.trans (ball_subset_ball (by norm_num)),
    c2ShearedTranslateSeq_subset_ball, ⟨ω, hω0, hq0, hqh⟩,
    tendsto_volume_symmDiff_c2ShearedTranslateSeq, hno_tamanini, hno_alpha⟩

end ShearedDisk

end PaperLib.Geometry.MeasureTheory

end
