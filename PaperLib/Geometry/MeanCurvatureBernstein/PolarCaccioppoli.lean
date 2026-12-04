module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphCutoff
public import PaperLib.Analysis.PDE.Green.FluxDivergence

import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Stereographic Gauss Map and Polar-Form Weighted Caccioppoli Inequalities

Establishes the compact-support planar divergence theorem on `ℂ`, the stereographic Gauss map
`f = (f₁, f₂) = (-u_x / (W + 1), u_y / (W + 1))` with exact Jacobian and energy identities,
the polar-form divergence identity for `C²` graphs (via smooth bump mollification of `(f₁, f₂)`),
the pre-Young Cauchy–Schwarz Caccioppoli inequality (`φ ≡ 1`), and the log-weighted Caccioppoli
inequality (`φ(s) = 1 - log (1 - s)`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex
open scoped Topology ContDiff RealInnerProductSpace

namespace TauCeti

section PolarCaccioppoliSection

private theorem hasCompactSupport_sq {f : ℂ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun z ↦ f z ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun z hz ↦
    subset_tsupport f fun h0 ↦ hz (by simp [h0])

private theorem continuous_cInvMetricForm_grad {u ζ : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hζ : ContDiff ℝ 1 ζ) :
    Continuous (fun z ↦ cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
  have heq : (fun z ↦ cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) =
      fun z ↦ ((1 + cDerivY u z ^ 2) * cDerivX ζ z ^ 2 -
        2 * cDerivX u z * cDerivY u z * cDerivX ζ z * cDerivY ζ z +
        (1 + cDerivX u z ^ 2) * cDerivY ζ z ^ 2) / cAreaElem u z ^ 2 := by
    ext z; exact cInvMetricForm_apply u z (cDerivX ζ z) (cDerivY ζ z)
  rw [heq]
  have hW := (contDiff_cAreaElem (n := 1) hu).continuous
  have hux := (contDiff_cDerivX (n := 1) hu).continuous
  have huy := (contDiff_cDerivY (n := 1) hu).continuous
  have hζx := (contDiff_cDerivX (n := 0) hζ).continuous
  have hζy := (contDiff_cDerivY (n := 0) hζ).continuous
  exact (((((continuous_const.add (huy.pow 2)).mul (hζx.pow 2)).sub
    ((((continuous_const.mul hux).mul huy).mul hζx).mul hζy)).add
    ((continuous_const.add (hux.pow 2)).mul (hζy.pow 2))).div (hW.pow 2)
      fun z ↦ pow_ne_zero 2 (cAreaElem_pos u z).ne')

private theorem hasCompactSupport_cInvMetricForm_grad {u ζ : ℂ → ℝ}
    (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun z ↦ cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
  refine HasCompactSupport.of_support_subset_isCompact hζc.isCompact fun z hz ↦ ?_
  by_contra hn
  have hdx : cDerivX ζ z = 0 := by rw [cDerivX_apply, fderiv_of_notMem_tsupport ℝ hn]; simp
  have hdy : cDerivY ζ z = 0 := by rw [cDerivY_apply, fderiv_of_notMem_tsupport ℝ hn]; simp
  exact hz (by simp [cInvMetricForm_apply, hdx, hdy])

/-- Compactly supported `C¹` vector fields on `ℂ` have zero total planar divergence. -/
theorem integral_planarDiv_eq_zero {X Y : ℂ → ℝ}
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (hXc : HasCompactSupport X) (hYc : HasCompactSupport Y) :
    (∫ z : ℂ, PaperLib.Green.planarDiv X Y z) = 0 := by
  obtain ⟨R₀, hR₀⟩ := (hXc.isCompact.union hYc.isCompact).isBounded.subset_ball (0 : ℂ)
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsubX : tsupport X ⊆ ball (0 : ℂ) R :=
    (subset_union_left.trans hR₀).trans (ball_subset_ball (le_max_left R₀ 1))
  have hsubY : tsupport Y ⊆ ball (0 : ℂ) R :=
    (subset_union_right.trans hR₀).trans (ball_subset_ball (le_max_left R₀ 1))
  have hgreen := PaperLib.Green.green_ac_flux_global Real.two_pi_pos
    (absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi))
    (by simp [circleMap]) hX hY
  have hflux0 : ∀ t : ℝ, PaperLib.Green.fluxFun X Y (circleMap 0 R) t = 0 := by
    intro t
    have hnot : circleMap 0 R t ∉ ball (0 : ℂ) R := by
      simp [norm_circleMap_zero, abs_of_pos hR]
    have hXt : X (circleMap 0 R t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hsubX h)
    have hYt : Y (circleMap 0 R t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hsubY h)
    simp [PaperLib.Green.fluxFun_apply, hXt, hYt]
  have heq_fn : (fun z : ℂ ↦
      Green.windingWeight (circleMap 0 R) 0 (2 * Real.pi) z * PaperLib.Green.planarDiv X Y z) =
      PaperLib.Green.planarDiv X Y := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · have hnot_tr : z ∉ circleMap 0 R '' uIcc 0 (2 * Real.pi) := by
        rintro ⟨t, -, rfl⟩
        simp [norm_circleMap_zero, abs_of_pos hR] at hz
      have hw : Contour.windingNumber (circleMap 0 R) 0 (2 * Real.pi) z = 1 :=
        Contour.windingNumber_circleMap_eq_one_of_dist_lt (by simpa [mem_ball] using hz)
      rw [Green.windingWeight_eq_of_notMem hnot_tr, hw, Complex.one_re, one_mul]
    · have hnotX : z ∉ tsupport X := fun h ↦ hz (hsubX h)
      have hnotY : z ∉ tsupport Y := fun h ↦ hz (hsubY h)
      have hdiv0 : PaperLib.Green.planarDiv X Y z = 0 := by
        simp [PaperLib.Green.planarDiv_apply, fderiv_of_notMem_tsupport ℝ hnotX,
          fderiv_of_notMem_tsupport ℝ hnotY]
      rw [hdiv0, mul_zero]
  have hres := hgreen.2.2
  simp_rw [hflux0, intervalIntegral.integral_zero] at hres
  rw [heq_fn] at hres
  exact hres.symm

/-- First component `f₁ = -u_x / (W + 1)` of the stereographic Gauss map on `ℂ`. -/
def cStereo1 (u : ℂ → ℝ) (z : ℂ) : ℝ := -cDerivX u z / (cAreaElem u z + 1)

/-- Second component `f₂ = u_y / (W + 1)` of the stereographic Gauss map on `ℂ`. -/
def cStereo2 (u : ℂ → ℝ) (z : ℂ) : ℝ := cDerivY u z / (cAreaElem u z + 1)

/-- Squared radius `s = f₁² + f₂² = (W - 1) / (W + 1)` of the stereographic Gauss map. -/
def cStereoSq (u : ℂ → ℝ) (z : ℂ) : ℝ := cStereo1 u z ^ 2 + cStereo2 u z ^ 2

/-- Planar Jacobian `J_f = f₁_x f₂_y - f₁_y f₂_x` of the stereographic Gauss map. -/
def cStereoJac (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  cDerivX (cStereo1 u) z * cDerivY (cStereo2 u) z -
    cDerivY (cStereo1 u) z * cDerivX (cStereo2 u) z

/-- Polar angular flux `q_x = f₁ f₂_x - f₂ f₁_x`. -/
def cStereoQx (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  cStereo1 u z * cDerivX (cStereo2 u) z - cStereo2 u z * cDerivX (cStereo1 u) z

/-- Polar angular flux `q_y = f₁ f₂_y - f₂ f₁_y`. -/
def cStereoQy (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  cStereo1 u z * cDerivY (cStereo2 u) z - cStereo2 u z * cDerivY (cStereo1 u) z

theorem cStereo1_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereo1 u z = -cDerivX u z / (cAreaElem u z + 1) := by rfl

theorem cStereo2_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereo2 u z = cDerivY u z / (cAreaElem u z + 1) := by rfl

theorem cStereoSq_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereoSq u z = cStereo1 u z ^ 2 + cStereo2 u z ^ 2 := by rfl

theorem cStereoJac_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereoJac u z = cDerivX (cStereo1 u) z * cDerivY (cStereo2 u) z -
      cDerivY (cStereo1 u) z * cDerivX (cStereo2 u) z := by rfl

theorem cStereoQx_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereoQx u z = cStereo1 u z * cDerivX (cStereo2 u) z -
      cStereo2 u z * cDerivX (cStereo1 u) z := by rfl

theorem cStereoQy_apply (u : ℂ → ℝ) (z : ℂ) :
    cStereoQy u z = cStereo1 u z * cDerivY (cStereo2 u) z -
      cStereo2 u z * cDerivY (cStereo1 u) z := by rfl

@[simp] theorem cStereo1_const (c : ℝ) (z : ℂ) : cStereo1 (fun _ ↦ c) z = 0 := by
  simp [cStereo1_apply, cDerivX_apply, fderiv_const_apply]

@[simp] theorem cStereo2_const (c : ℝ) (z : ℂ) : cStereo2 (fun _ ↦ c) z = 0 := by
  simp [cStereo2_apply, cDerivY_apply, fderiv_const_apply]

@[simp] theorem cStereoSq_const (c : ℝ) (z : ℂ) : cStereoSq (fun _ ↦ c) z = 0 := by
  simp [cStereoSq_apply]

@[simp] theorem cStereoJac_const (c : ℝ) (z : ℂ) : cStereoJac (fun _ ↦ c) z = 0 := by
  have h1 : cStereo1 (fun _ ↦ c) = fun _ ↦ 0 := funext (cStereo1_const c)
  rw [cStereoJac_apply, h1]
  simp [cDerivX_apply, cDerivY_apply, fderiv_const_apply]

theorem cStereoSq_eq (u : ℂ → ℝ) (z : ℂ) :
    cStereoSq u z = (cAreaElem u z - 1) / (cAreaElem u z + 1) := by
  have hW : 0 < cAreaElem u z + 1 := by linarith [cAreaElem_pos u z]
  have hW2 : cAreaElem u z ^ 2 = 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 := sq_cAreaElem u z
  rw [cStereoSq_apply, cStereo1_apply, cStereo2_apply]
  field_simp [hW.ne']
  linear_combination -hW2

theorem one_sub_cStereoSq (u : ℂ → ℝ) (z : ℂ) :
    1 - cStereoSq u z = 2 / (cAreaElem u z + 1) := by
  have hW : 0 < cAreaElem u z + 1 := by linarith [cAreaElem_pos u z]
  rw [cStereoSq_eq]; field_simp [hW.ne']; ring

theorem cStereoSq_nonneg (u : ℂ → ℝ) (z : ℂ) : 0 ≤ cStereoSq u z := by
  rw [cStereoSq_apply]; positivity

theorem cStereoSq_lt_one (u : ℂ → ℝ) (z : ℂ) : cStereoSq u z < 1 := by
  have hW : 0 < cAreaElem u z + 1 := by linarith [cAreaElem_pos u z]
  have h : 0 < 1 - cStereoSq u z := by rw [one_sub_cStereoSq]; positivity
  linarith

theorem contDiff_cStereo1 {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (cStereo1 u) := by
  unfold cStereo1
  exact (contDiff_cDerivX hu).neg.div ((contDiff_cAreaElem hu).add contDiff_const)
    fun z ↦ by linarith [cAreaElem_pos u z]

theorem contDiff_cStereo2 {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (cStereo2 u) := by
  unfold cStereo2
  exact (contDiff_cDerivY hu).div ((contDiff_cAreaElem hu).add contDiff_const)
    fun z ↦ by linarith [cAreaElem_pos u z]

private theorem cDeriv_cAreaElem {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    cDerivX (cAreaElem u) z =
      (cDerivX u z * cDerivXX u z + cDerivY u z * cDerivXY u z) / cAreaElem u z ∧
    cDerivY (cAreaElem u) z =
      (cDerivX u z * cDerivXY u z + cDerivY u z * cDerivYY u z) / cAreaElem u z := by
  have hdx : DifferentiableAt ℝ (cDerivX u) z :=
    (contDiff_cDerivX (n := 1) hu).differentiable one_ne_zero z
  have hdy : DifferentiableAt ℝ (cDerivY u) z :=
    (contDiff_cDerivY (n := 1) hu).differentiable one_ne_zero z
  have hrad : HasFDerivAt (fun w ↦ 1 + cDerivX u w ^ 2 + cDerivY u w ^ 2)
      ((2 * cDerivX u z) • fderiv ℝ (cDerivX u) z +
        (2 * cDerivY u z) • fderiv ℝ (cDerivY u) z) z := by
    have hpx : HasFDerivAt (fun w ↦ cDerivX u w ^ 2)
        ((2 * cDerivX u z) • fderiv ℝ (cDerivX u) z) z := by
      simpa [smul_eq_mul] using hdx.hasFDerivAt.pow 2
    have hpy : HasFDerivAt (fun w ↦ cDerivY u w ^ 2)
        ((2 * cDerivY u z) • fderiv ℝ (cDerivY u) z) z := by
      simpa [smul_eq_mul] using hdy.hasFDerivAt.pow 2
    exact (hpx.const_add (1 : ℝ)).add hpy
  have hpos : (1 + cDerivX u z ^ 2 + cDerivY u z ^ 2) ≠ 0 := by positivity
  have hW : HasFDerivAt (cAreaElem u)
      ((2 * cAreaElem u z)⁻¹ • ((2 * cDerivX u z) • fderiv ℝ (cDerivX u) z +
        (2 * cDerivY u z) • fderiv ℝ (cDerivY u) z)) z := by
    have hsqrt : HasDerivAt Real.sqrt (2 * √(1 + cDerivX u z ^ 2 + cDerivY u z ^ 2))⁻¹
        (1 + cDerivX u z ^ 2 + cDerivY u z ^ 2) :=
      (Real.hasDerivAt_sqrt hpos).congr_deriv (one_div _)
    have hcomp := hsqrt.comp_hasFDerivAt z hrad
    have heq : (Real.sqrt ∘ fun w ↦ 1 + cDerivX u w ^ 2 + cDerivY u w ^ 2) = cAreaElem u :=
      funext fun w ↦ (cAreaElem_apply u w).symm
    rw [← cAreaElem_apply u z, heq] at hcomp
    exact hcomp
  have hsymm : fderiv ℝ (cDerivY u) z 1 = cDerivXY u z :=
    cDerivY_cDerivX_eq_cDerivX_cDerivY hu.contDiffAt
  have hWpos : cAreaElem u z ≠ 0 := (cAreaElem_pos u z).ne'
  constructor
  · rw [cDerivX_apply, hW.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul, hsymm]
    rw [← cDerivXX_apply]
    field_simp [hWpos]
  · rw [cDerivY_apply, hW.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]
    rw [← cDerivXY_apply, ← cDerivYY_apply]
    field_simp [hWpos]

private theorem cDeriv_cStereo {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    cDerivX (cStereo1 u) z =
      -(cDerivXX u z * (cAreaElem u z + 1) - cDerivX u z * cDerivX (cAreaElem u) z) /
        (cAreaElem u z + 1) ^ 2 ∧
    cDerivY (cStereo1 u) z =
      -(cDerivXY u z * (cAreaElem u z + 1) - cDerivX u z * cDerivY (cAreaElem u) z) /
        (cAreaElem u z + 1) ^ 2 ∧
    cDerivX (cStereo2 u) z =
      (cDerivXY u z * (cAreaElem u z + 1) - cDerivY u z * cDerivX (cAreaElem u) z) /
        (cAreaElem u z + 1) ^ 2 ∧
    cDerivY (cStereo2 u) z =
      (cDerivYY u z * (cAreaElem u z + 1) - cDerivY u z * cDerivY (cAreaElem u) z) /
        (cAreaElem u z + 1) ^ 2 := by
  have hdx := ((contDiff_cDerivX (n := 1) hu).differentiable one_ne_zero z).hasFDerivAt
  have hdy := ((contDiff_cDerivY (n := 1) hu).differentiable one_ne_zero z).hasFDerivAt
  have hdW := ((contDiff_cAreaElem (n := 1) hu).differentiable one_ne_zero z).hasFDerivAt
  have hdW1 : HasFDerivAt (fun w ↦ cAreaElem u w + 1) (fderiv ℝ (cAreaElem u) z) z :=
    hdW.add_const (1 : ℝ)
  have hden : cAreaElem u z + 1 ≠ 0 := by linarith [cAreaElem_pos u z]
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt z hdW1
  have hnegx : HasFDerivAt (fun w ↦ -cDerivX u w) (-fderiv ℝ (cDerivX u) z) z := hdx.neg
  have hf1_eq : cStereo1 u =
      (fun w ↦ -cDerivX u w) * ((fun y ↦ y⁻¹) ∘ fun w ↦ cAreaElem u w + 1) :=
    funext fun w ↦ by rw [cStereo1_apply, div_eq_mul_inv]; rfl
  have hf2_eq : cStereo2 u = cDerivY u * ((fun y ↦ y⁻¹) ∘ fun w ↦ cAreaElem u w + 1) :=
    funext fun w ↦ by rw [cStereo2_apply, div_eq_mul_inv]; rfl
  have hf1 := hnegx.mul hinv
  have hf2 := hdy.mul hinv
  have hsymm : fderiv ℝ (cDerivY u) z 1 = cDerivXY u z :=
    cDerivY_cDerivX_eq_cDerivX_cDerivY hu.contDiffAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cDerivX_apply, hf1_eq, hf1.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Function.comp_apply]
    rw [← cDerivXX_apply, ← cDerivX_apply]
    field_simp [hden]; ring
  · rw [cDerivY_apply, hf1_eq, hf1.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Function.comp_apply]
    rw [← cDerivXY_apply, ← cDerivY_apply]
    field_simp [hden]; ring
  · rw [cDerivX_apply, hf2_eq, hf2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hsymm, Function.comp_apply]
    rw [← cDerivX_apply]
    field_simp [hden]; ring
  · rw [cDerivY_apply, hf2_eq, hf2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    rw [← cDerivYY_apply, ← cDerivY_apply]
    field_simp [hden]; ring

theorem cStereoJac_eq {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    cStereoJac u z = (-cGaussCurv u z) * cAreaElem u z ^ 3 / (cAreaElem u z + 1) ^ 2 := by
  obtain ⟨hWx, hWy⟩ := cDeriv_cAreaElem hu z
  obtain ⟨hf1x, hf1y, hf2x, hf2y⟩ := cDeriv_cStereo hu z
  have hWpos : cAreaElem u z ≠ 0 := (cAreaElem_pos u z).ne'
  have hW1 : cAreaElem u z + 1 ≠ 0 := by linarith [cAreaElem_pos u z]
  have hW2 : cAreaElem u z ^ 2 = 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 := sq_cAreaElem u z
  rw [cStereoJac_apply, cGaussCurv_apply, hf1x, hf1y, hf2x, hf2y, hWx, hWy]
  field_simp [hWpos, hW1]
  set p := cDerivX u z; set q := cDerivY u z; set W := cAreaElem u z
  set a := cDerivXX u z; set b := cDerivXY u z; set c := cDerivYY u z
  linear_combination -(a * c - b ^ 2) * W * (W + 1) * hW2

theorem cStereoEnergy_eq {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    cInvMetricForm u z (cDerivX (cStereo1 u) z) (cDerivY (cStereo1 u) z) +
      cInvMetricForm u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z) =
      cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 := by
  obtain ⟨hWx, hWy⟩ := cDeriv_cAreaElem hu z
  obtain ⟨hf1x, hf1y, hf2x, hf2y⟩ := cDeriv_cStereo hu z
  have hWpos : cAreaElem u z ≠ 0 := (cAreaElem_pos u z).ne'
  have hW1 : cAreaElem u z + 1 ≠ 0 := by linarith [cAreaElem_pos u z]
  have hW2 : cAreaElem u z ^ 2 = 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 := sq_cAreaElem u z
  rw [cInvMetricForm_apply, cInvMetricForm_apply, cEnergy_apply, cMeanCurv_apply, cGaussCurv_apply,
    hf1x, hf1y, hf2x, hf2y, hWx, hWy]
  field_simp [hWpos, hW1]
  set p := cDerivX u z; set q := cDerivY u z; set W := cAreaElem u z
  set a := cDerivXX u z; set b := cDerivXY u z; set c := cDerivYY u z
  set Q2 := (a + c) ^ 2 + q ^ 2 * (a ^ 2 + b ^ 2) + p ^ 2 * (b ^ 2 + c ^ 2) -
    2 * p * q * b * (a + c)
  set Q0 := (a + c) ^ 2 + (q ^ 2 - p ^ 2) * (a ^ 2 - c ^ 2) - 4 * p * q * b * (a + c) -
    (q ^ 2 - p ^ 2) ^ 2 * b ^ 2 + 2 * p * q * (q ^ 2 - p ^ 2) * b * (c - a) -
    p ^ 2 * q ^ 2 * (a - c) ^ 2
  linear_combination (Q0 + (2 * W + W ^ 2) * Q2) * hW2

/-- Exact Lagrange identity for `g⁻¹(q_x, q_y) ≤ s · |Df|_g²`. -/
theorem cInvMetricForm_cStereoQ_le {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    cInvMetricForm u z (cStereoQx u z) (cStereoQy u z) ≤
      cStereoSq u z * (cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2) := by
  rw [← cStereoEnergy_eq hu z]
  set f1 := cStereo1 u z; set f2 := cStereo2 u z
  set f1x := cDerivX (cStereo1 u) z; set f1y := cDerivY (cStereo1 u) z
  set f2x := cDerivX (cStereo2 u) z; set f2y := cDerivY (cStereo2 u) z
  set rx := f1 * f1x + f2 * f2x; set ry := f1 * f1y + f2 * f2y
  have hid : cStereoSq u z * (cInvMetricForm u z f1x f1y + cInvMetricForm u z f2x f2y) =
      cInvMetricForm u z (cStereoQx u z) (cStereoQy u z) + cInvMetricForm u z rx ry := by
    rw [cStereoSq_apply, cStereoQx_apply, cStereoQy_apply, cInvMetricForm_apply,
      cInvMetricForm_apply, cInvMetricForm_apply, cInvMetricForm_apply]
    ring
  linarith [cInvMetricForm_nonneg u z rx ry]

/-- Exact skew Cauchy–Schwarz identity
`(a q_y - b q_x)² ≤ W² · g⁻¹(a, b) · g⁻¹(q_x, q_y)`. -/
theorem sq_skew_cStereoQ_le (u : ℂ → ℝ) (z : ℂ) (a b : ℝ) :
    (a * cStereoQy u z - b * cStereoQx u z) ^ 2 ≤
      cAreaElem u z ^ 2 * cInvMetricForm u z a b *
        cInvMetricForm u z (cStereoQx u z) (cStereoQy u z) := by
  have hWpos : 0 < cAreaElem u z ^ 2 := sq_pos_of_pos (cAreaElem_pos u z)
  have hW2 : cAreaElem u z ^ 2 = 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 := sq_cAreaElem u z
  rw [cInvMetricForm_apply, cInvMetricForm_apply]
  set p := cDerivX u z; set q := cDerivY u z; set W := cAreaElem u z
  set qx := cStereoQx u z; set qy := cStereoQy u z
  have hrew : W ^ 2 * (((1 + q ^ 2) * a ^ 2 - 2 * p * q * a * b + (1 + p ^ 2) * b ^ 2) / W ^ 2) *
      (((1 + q ^ 2) * qx ^ 2 - 2 * p * q * qx * qy + (1 + p ^ 2) * qy ^ 2) / W ^ 2) =
      (((1 + q ^ 2) * a ^ 2 - 2 * p * q * a * b + (1 + p ^ 2) * b ^ 2) *
        ((1 + q ^ 2) * qx ^ 2 - 2 * p * q * qx * qy + (1 + p ^ 2) * qy ^ 2)) / W ^ 2 := by
    field_simp [hWpos.ne']
  rw [hrew, le_div_iff₀ hWpos, hW2]
  have hid :
      ((1 + q ^ 2) * a ^ 2 - 2 * p * q * a * b + (1 + p ^ 2) * b ^ 2) *
          ((1 + q ^ 2) * qx ^ 2 - 2 * p * q * qx * qy + (1 + p ^ 2) * qy ^ 2) -
        (a * qy - b * qx) ^ 2 * (1 + p ^ 2 + q ^ 2) =
      ((1 + q ^ 2) * a * qx - p * q * (a * qy + b * qx) + (1 + p ^ 2) * b * qy) ^ 2 := by ring
  linarith [sq_nonneg ((1 + q ^ 2) * a * qx - p * q * (a * qy + b * qx) + (1 + p ^ 2) * b * qy)]

/-- Polar-form divergence identity for smooth `C²` maps `(f₁, f₂)` with `f₁² + f₂² < 1` on
`tsupport ζ`. -/
private theorem polar_divergence_identity_smooth
    {f₁ f₂ ζ : ℂ → ℝ} {φ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hφ : ContDiffOn ℝ 1 φ (Iio 1))
    (hs_lt : ∀ z ∈ tsupport ζ, f₁ z ^ 2 + f₂ z ^ 2 < 1) :
    (∫ z : ℂ, ζ z ^ 2 *
        (φ (f₁ z ^ 2 + f₂ z ^ 2) + (f₁ z ^ 2 + f₂ z ^ 2) * deriv φ (f₁ z ^ 2 + f₂ z ^ 2)) *
        (cDerivX f₁ z * cDerivY f₂ z - cDerivY f₁ z * cDerivX f₂ z)) =
      -∫ z : ℂ, ζ z * φ (f₁ z ^ 2 + f₂ z ^ 2) *
        (cDerivX ζ z * (f₁ z * cDerivY f₂ z - f₂ z * cDerivY f₁ z) -
         cDerivY ζ z * (f₁ z * cDerivX f₂ z - f₂ z * cDerivX f₁ z)) := by
  let s : ℂ → ℝ := fun z ↦ f₁ z ^ 2 + f₂ z ^ 2
  let qx : ℂ → ℝ := fun z ↦ f₁ z * cDerivX f₂ z - f₂ z * cDerivX f₁ z
  let qy : ℂ → ℝ := fun z ↦ f₁ z * cDerivY f₂ z - f₂ z * cDerivY f₁ z
  let X : ℂ → ℝ := fun z ↦ ζ z ^ 2 * φ (s z) * qy z
  let Y : ℂ → ℝ := fun z ↦ -(ζ z ^ 2 * φ (s z) * qx z)
  have hs_cd : ContDiff ℝ 2 s := (hf₁.pow 2).add (hf₂.pow 2)
  have hqx_cd : ContDiff ℝ 1 qx :=
    ((hf₁.of_le (by norm_num)).mul (contDiff_cDerivX (n := 1) hf₂)).sub
      ((hf₂.of_le (by norm_num)).mul (contDiff_cDerivX (n := 1) hf₁))
  have hqy_cd : ContDiff ℝ 1 qy :=
    ((hf₁.of_le (by norm_num)).mul (contDiff_cDerivY (n := 1) hf₂)).sub
      ((hf₂.of_le (by norm_num)).mul (contDiff_cDerivY (n := 1) hf₁))
  have hφs_cd : ContDiff ℝ 1 (fun z ↦ ζ z ^ 2 * φ (s z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport ζ
    · have hlt : s z < 1 := hs_lt z hz
      have hφ_at : ContDiffAt ℝ 1 φ (s z) := hφ.contDiffAt (Iio_mem_nhds hlt)
      exact (hζ.pow 2).contDiffAt.mul (hφ_at.comp z (hs_cd.of_le (by norm_num)).contDiffAt)
    · have hev : (fun w ↦ ζ w ^ 2 * φ (s w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz)
          fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hX_cd : ContDiff ℝ 1 X := hφs_cd.mul hqy_cd
  have hY_cd : ContDiff ℝ 1 Y := (hφs_cd.mul hqx_cd).neg
  have hXc : HasCompactSupport X := (hasCompactSupport_sq hζc).mul_right.mul_right
  have hYc : HasCompactSupport Y := ((hasCompactSupport_sq hζc).mul_right.mul_right).neg
  have hdiv_zero : (∫ z : ℂ, PaperLib.Green.planarDiv X Y z) = 0 :=
    integral_planarDiv_eq_zero hX_cd hY_cd hXc hYc
  have hdiv_eq : ∀ z : ℂ, PaperLib.Green.planarDiv X Y z =
      2 * (ζ z ^ 2 * (φ (s z) + s z * deriv φ (s z)) *
        (cDerivX f₁ z * cDerivY f₂ z - cDerivY f₁ z * cDerivX f₂ z) +
        ζ z * φ (s z) * (cDerivX ζ z * qy z - cDerivY ζ z * qx z)) := by
    intro z
    by_cases hz : z ∈ tsupport ζ
    · have hlt : s z < 1 := hs_lt z hz
      have hdζ := (hζ.differentiable one_ne_zero z).hasFDerivAt
      have hds : HasFDerivAt s ((2 * f₁ z) • fderiv ℝ f₁ z + (2 * f₂ z) • fderiv ℝ f₂ z) z := by
        have h1 : HasFDerivAt (fun w ↦ f₁ w ^ 2) ((2 * f₁ z) • fderiv ℝ f₁ z) z := by
          simpa [smul_eq_mul] using
            ((hf₁.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.pow 2
        have h2 : HasFDerivAt (fun w ↦ f₂ w ^ 2) ((2 * f₂ z) • fderiv ℝ f₂ z) z := by
          simpa [smul_eq_mul] using
            ((hf₂.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.pow 2
        exact h1.add h2
      have hdφ : HasDerivAt φ (deriv φ (s z)) (s z) :=
        ((hφ.contDiffAt (Iio_mem_nhds hlt)).differentiableAt one_ne_zero).hasDerivAt
      have hdφs : HasFDerivAt (fun w ↦ φ (s w)) (deriv φ (s z) • fderiv ℝ s z) z := by
        rw [hds.fderiv]; exact hdφ.comp_hasFDerivAt z hds
      have hdqx := (hqx_cd.differentiable one_ne_zero z).hasFDerivAt
      have hdqy := (hqy_cd.differentiable one_ne_zero z).hasFDerivAt
      have h1x : cDerivX qy z - cDerivY qx z =
          2 * (cDerivX f₁ z * cDerivY f₂ z - cDerivY f₁ z * cDerivX f₂ z) := by
        have hdf1 := ((hf₁.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
        have hdf2 := ((hf₂.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
        have hdf1x := ((contDiff_cDerivX (n := 1) hf₁).differentiable one_ne_zero z).hasFDerivAt
        have hdf1y := ((contDiff_cDerivY (n := 1) hf₁).differentiable one_ne_zero z).hasFDerivAt
        have hdf2x := ((contDiff_cDerivX (n := 1) hf₂).differentiable one_ne_zero z).hasFDerivAt
        have hdf2y := ((contDiff_cDerivY (n := 1) hf₂).differentiable one_ne_zero z).hasFDerivAt
        have hqyd : HasFDerivAt qy
            (f₁ z • fderiv ℝ (cDerivY f₂) z + cDerivY f₂ z • fderiv ℝ f₁ z -
              (f₂ z • fderiv ℝ (cDerivY f₁) z + cDerivY f₁ z • fderiv ℝ f₂ z)) z :=
          (hdf1.mul hdf2y).sub (hdf2.mul hdf1y)
        have hqxd : HasFDerivAt qx
            (f₁ z • fderiv ℝ (cDerivX f₂) z + cDerivX f₂ z • fderiv ℝ f₁ z -
              (f₂ z • fderiv ℝ (cDerivX f₁) z + cDerivX f₁ z • fderiv ℝ f₂ z)) z :=
          (hdf1.mul hdf2x).sub (hdf2.mul hdf1x)
        have hsym1 : fderiv ℝ (cDerivY f₁) z 1 = cDerivXY f₁ z :=
          cDerivY_cDerivX_eq_cDerivX_cDerivY hf₁.contDiffAt
        have hsym2 : fderiv ℝ (cDerivY f₂) z 1 = cDerivXY f₂ z :=
          cDerivY_cDerivX_eq_cDerivX_cDerivY hf₂.contDiffAt
        rw [cDerivX_apply, cDerivY_apply, hqyd.fderiv, hqxd.fderiv]
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hsym1, hsym2]
        rw [← cDerivXY_apply, ← cDerivXY_apply, ← cDerivX_apply, ← cDerivX_apply,
          ← cDerivY_apply, ← cDerivY_apply]
        ring
      have hsx : cDerivX s z = 2 * (f₁ z * cDerivX f₁ z + f₂ z * cDerivX f₂ z) := by
        rw [cDerivX_apply, hds.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
        rw [← cDerivX_apply, ← cDerivX_apply]; ring
      have hsy : cDerivY s z = 2 * (f₁ z * cDerivY f₁ z + f₂ z * cDerivY f₂ z) := by
        rw [cDerivY_apply, hds.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
        rw [← cDerivY_apply, ← cDerivY_apply]; ring
      have hdζ2 : HasFDerivAt (fun w ↦ ζ w ^ 2) ((2 * ζ z) • fderiv ℝ ζ z) z := by
        simpa [smul_eq_mul] using hdζ.pow 2
      have hdX : HasFDerivAt X
          ((ζ z ^ 2 * φ (s z)) • fderiv ℝ qy z +
            qy z • (ζ z ^ 2 • (deriv φ (s z) • fderiv ℝ s z) +
              φ (s z) • ((2 * ζ z) • fderiv ℝ ζ z))) z :=
        (hdζ2.mul hdφs).mul hdqy
      have hdY : HasFDerivAt Y
          (-((ζ z ^ 2 * φ (s z)) • fderiv ℝ qx z +
            qx z • (ζ z ^ 2 • (deriv φ (s z) • fderiv ℝ s z) +
              φ (s z) • ((2 * ζ z) • fderiv ℝ ζ z)))) z :=
        ((hdζ2.mul hdφs).mul hdqx).neg
      rw [PaperLib.Green.planarDiv_apply, hdX.fderiv, hdY.fderiv]
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
      rw [← cDerivX_apply, ← cDerivX_apply, ← cDerivX_apply,
        ← cDerivY_apply, ← cDerivY_apply, ← cDerivY_apply, hsx, hsy]
      linear_combination (ζ z ^ 2 * φ (s z)) * h1x
    · have hopen := (isClosed_tsupport ζ).isOpen_compl.mem_nhds hz
      have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hevX : X =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hopen fun w hw ↦ by
          simp [X, image_eq_zero_of_notMem_tsupport hw]
      have hevY : Y =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem hopen fun w hw ↦ by
          simp [Y, image_eq_zero_of_notMem_tsupport hw]
      have hdx : fderiv ℝ X z = 0 := by rw [hevX.fderiv_eq]; simp
      have hdy : fderiv ℝ Y z = 0 := by rw [hevY.fderiv_eq]; simp
      simp [PaperLib.Green.planarDiv_apply, hdx, hdy, hζ0]
  let A : ℂ → ℝ := fun z ↦ ζ z ^ 2 * (φ (s z) + s z * deriv φ (s z)) *
    (cDerivX f₁ z * cDerivY f₂ z - cDerivY f₁ z * cDerivX f₂ z)
  let B : ℂ → ℝ := fun z ↦ ζ z * φ (s z) * (cDerivX ζ z * qy z - cDerivY ζ z * qx z)
  have hA_cont : Continuous A := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ tsupport ζ
    · have hφc := (hφ.contDiffAt (Iio_mem_nhds (hs_lt z hz))).continuousAt
      have hdφc : ContinuousAt (deriv φ) (s z) := by
        have hd1 : ContDiffOn ℝ 0 (deriv φ) (Iio 1) :=
          hφ.deriv_of_isOpen isOpen_Iio (m := 0) (by simp)
        exact hd1.continuousOn.continuousAt (Iio_mem_nhds (hs_lt z hz))
      have hJ : Continuous (fun w ↦ cDerivX f₁ w * cDerivY f₂ w - cDerivY f₁ w * cDerivX f₂ w) :=
        ((contDiff_cDerivX (n := 1) hf₁).continuous.mul
          (contDiff_cDerivY (n := 1) hf₂).continuous).sub
        ((contDiff_cDerivY (n := 1) hf₁).continuous.mul
          (contDiff_cDerivX (n := 1) hf₂).continuous)
      have hφs_at : ContinuousAt (fun w ↦ φ (s w)) z :=
        ContinuousAt.comp (f := s) hφc hs_cd.continuous.continuousAt
      have hdφs_at : ContinuousAt (fun w ↦ deriv φ (s w)) z :=
        ContinuousAt.comp (f := s) hdφc hs_cd.continuous.continuousAt
      exact (((hζ.continuous.pow 2).continuousAt.mul
        (hφs_at.add (hs_cd.continuous.continuousAt.mul hdφs_at))).mul hJ.continuousAt)
    · have hev : A =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz) fun w hw ↦ by
          simp [A, image_eq_zero_of_notMem_tsupport hw]
      exact continuousAt_const.congr hev.symm
  have hB_cont : Continuous B := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ tsupport ζ
    · have hφc := (hφ.contDiffAt (Iio_mem_nhds (hs_lt z hz))).continuousAt
      have hφs_at : ContinuousAt (fun w ↦ φ (s w)) z :=
        ContinuousAt.comp (f := s) hφc hs_cd.continuous.continuousAt
      have hq : Continuous (fun w ↦ cDerivX ζ w * qy w - cDerivY ζ w * qx w) :=
        ((contDiff_cDerivX (n := 0) hζ).continuous.mul hqy_cd.continuous).sub
          ((contDiff_cDerivY (n := 0) hζ).continuous.mul hqx_cd.continuous)
      exact ((hζ.continuous.continuousAt.mul hφs_at).mul hq.continuousAt)
    · have hev : B =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz) fun w hw ↦ by
          simp [B, image_eq_zero_of_notMem_tsupport hw]
      exact continuousAt_const.congr hev.symm
  have hA_int : Integrable A := hA_cont.integrable_of_hasCompactSupport
    ((hasCompactSupport_sq hζc).mul_right.mul_right)
  have hB_int : Integrable B := hB_cont.integrable_of_hasCompactSupport (hζc.mul_right.mul_right)
  have hsum : (∫ z : ℂ, A z) + (∫ z : ℂ, B z) = 0 := by
    have h2 : 2 * ((∫ z : ℂ, A z) + (∫ z : ℂ, B z)) = 0 := by
      rw [← integral_add hA_int hB_int, ← integral_const_mul]
      simpa only [A, B, hdiv_eq] using hdiv_zero
    linarith
  linarith

/-- Polar-form divergence identity for any `C²` function `u : ℂ → ℝ` (proved via mollifying the
`C¹` stereographic Gauss map `(f₁, f₂)` to `C^∞`). -/
theorem polar_divergence_identity_c2 {u ζ : ℂ → ℝ} {φ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hφ : ContDiffOn ℝ 1 φ (Iio 1)) :
    (∫ z : ℂ, ζ z ^ 2 *
        (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) =
      -∫ z : ℂ, ζ z * φ (cStereoSq u z) *
        (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) := by
  set K := tsupport ζ
  have hK : IsCompact K := hζc.isCompact
  by_cases hKne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hs_cont : Continuous (cStereoSq u) :=
      ((contDiff_cStereo1 (n := 1) hu).continuous.pow 2).add
        ((contDiff_cStereo2 (n := 1) hu).continuous.pow 2)
    have hf1_cd : ContDiff ℝ 1 (cStereo1 u) := contDiff_cStereo1 (n := 1) hu
    have hf2_cd : ContDiff ℝ 1 (cStereo2 u) := contDiff_cStereo2 (n := 1) hu
    have hclose : ∀ η > 0,
        |(∫ z : ℂ, ζ z ^ 2 *
            (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) +
          (∫ z : ℂ, ζ z * φ (cStereoSq u z) *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))| ≤ η := by
      intro η hη
      set M_vol : ℝ := (volume K).toReal
      have hvol_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
      have hMvol_nn : 0 ≤ M_vol := ENNReal.toReal_nonneg
      have hdφ_contOn : ContinuousOn (deriv φ) (Iio 1) :=
        (hφ.deriv_of_isOpen isOpen_Iio (m := 0) (by simp)).continuousOn
      let pack : ℂ → (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) := fun z ↦
        ((cStereo1 u z, cStereo2 u z),
         ((cDerivX (cStereo1 u) z, cDerivY (cStereo1 u) z),
          (cDerivX (cStereo2 u) z, cDerivY (cStereo2 u) z)))
      have hpack_cont : Continuous pack :=
        (hf1_cd.continuous.prodMk hf2_cd.continuous).prodMk
          (((contDiff_cDerivX (n := 0) hf1_cd).continuous.prodMk
            (contDiff_cDerivY (n := 0) hf1_cd).continuous).prodMk
           ((contDiff_cDerivX (n := 0) hf2_cd).continuous.prodMk
            (contDiff_cDerivY (n := 0) hf2_cd).continuous))
      let G : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ := fun ⟨z, ⟨⟨a1, a2⟩, ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩⟩⟩ ↦
        let s := a1 ^ 2 + a2 ^ 2
        ζ z ^ 2 * (φ s + s * deriv φ s) * (x1 * y2 - y1 * x2) +
          ζ z * φ s * (cDerivX ζ z * (a1 * y2 - a2 * y1) - cDerivY ζ z * (a1 * x2 - a2 * x1))
      let U : Set (ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))) :=
        {p | p.2.1.1 ^ 2 + p.2.1.2 ^ 2 < 1}
      have hU_open : IsOpen U := isOpen_lt
        (((continuous_fst.comp (continuous_fst.comp continuous_snd)).pow 2).add
          ((continuous_snd.comp (continuous_fst.comp continuous_snd)).pow 2)) continuous_const
      have hG_cont : ContinuousOn G U := by
        intro p hp
        let sf : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ :=
          fun q ↦ q.2.1.1 ^ 2 + q.2.1.2 ^ 2
        have hcomp_s : ContinuousAt sf p :=
          (((continuous_fst.comp (continuous_fst.comp continuous_snd)).pow 2).add
            ((continuous_snd.comp (continuous_fst.comp continuous_snd)).pow 2)).continuousAt
        have hφp : ContinuousAt (fun q ↦ φ (sf q)) p :=
          ContinuousAt.comp (f := sf) (hφ.continuousOn.continuousAt (Iio_mem_nhds hp)) hcomp_s
        have hdφp : ContinuousAt (fun q ↦ deriv φ (sf q)) p :=
          ContinuousAt.comp (f := sf) (hdφ_contOn.continuousAt (Iio_mem_nhds hp)) hcomp_s
        have hζp : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ ζ q.1) p :=
          hζ.continuous.continuousAt.comp continuous_fst.continuousAt
        have hζxp : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦
            cDerivX ζ q.1) p :=
          (contDiff_cDerivX (n := 0) hζ).continuous.continuousAt.comp continuous_fst.continuousAt
        have hζyp : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦
            cDerivY ζ q.1) p :=
          (contDiff_cDerivY (n := 0) hζ).continuous.continuousAt.comp continuous_fst.continuousAt
        have ha1 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.1.1) p :=
          (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousAt
        have ha2 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.1.2) p :=
          (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousAt
        have hx1 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.2.1.1) p :=
          (continuous_fst.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt
        have hy1 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.2.1.2) p :=
          (continuous_snd.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt
        have hx2 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.2.2.1) p :=
          (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
        have hy2 : ContinuousAt (fun q : ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) ↦ q.2.2.2.2) p :=
          (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
        exact ((((hζp.pow 2).mul (hφp.add (hcomp_s.mul hdφp))).mul
          ((hx1.mul hy2).sub (hy1.mul hx2))).add
          ((hζp.mul hφp).mul ((hζxp.mul ((ha1.mul hy2).sub (ha2.mul hy1))).sub
            (hζyp.mul ((ha1.mul hx2).sub (ha2.mul hx1)))))).continuousWithinAt
      let imgK : Set (ℂ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))) := (fun z ↦ (z, pack z)) '' K
      have himgK : IsCompact imgK := hK.image (continuous_id.prodMk hpack_cont)
      have himgK_sub : imgK ⊆ U := by
        rintro _ ⟨z, _, rfl⟩
        change cStereoSq u z < 1
        exact cStereoSq_lt_one u z
      obtain ⟨r_u, hr_u, hthick_u⟩ := himgK.exists_cthickening_subset_open hU_open himgK_sub
      obtain ⟨r_c, hr_c, hcth_c⟩ := himgK.exists_isCompact_cthickening
      set r₀ := min r_u r_c
      have hr₀ : 0 < r₀ := lt_min hr_u hr_c
      have hthick : cthickening r₀ imgK ⊆ U :=
        (cthickening_mono (min_le_left r_u r_c) imgK).trans hthick_u
      have hcth_comp : IsCompact (cthickening r₀ imgK) :=
        hcth_c.of_isClosed_subset isClosed_cthickening
          (cthickening_mono (min_le_right r_u r_c) imgK)
      have huc := hcth_comp.uniformContinuousOn_of_continuous (hG_cont.mono hthick)
      rw [Metric.uniformContinuousOn_iff] at huc
      set η' := η / (M_vol + 1)
      have hη' : 0 < η' := div_pos hη (by linarith)
      obtain ⟨δ₁, hδ₁, hδ₁_dist⟩ := huc η' hη'
      set δ := min δ₁ r₀ / 2
      have hδ : 0 < δ := by positivity
      obtain ⟨ε₁, hε₁, hm1⟩ := exists_mollifyC_uniform_close hf1_cd.continuous R hδ
      obtain ⟨ε₂, hε₂, hm2⟩ := exists_mollifyC_uniform_close hf2_cd.continuous R hδ
      obtain ⟨ε₃, hε₃, hm3⟩ := exists_mollifyC_uniform_close
        (hf1_cd.continuous_fderiv one_ne_zero) R hδ
      obtain ⟨ε₄, hε₄, hm4⟩ := exists_mollifyC_uniform_close
        (hf2_cd.continuous_fderiv one_ne_zero) R hδ
      set ε := min (min ε₁ ε₂) (min ε₃ ε₄) / 2
      have hε : 0 < ε := by positivity
      have hεlt1 : ε < ε₁ :=
        (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hεlt2 : ε < ε₂ :=
        (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hεlt3 : ε < ε₃ :=
        (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hεlt4 : ε < ε₄ :=
        (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      let g₁ := mollifyC ε hε (cStereo1 u)
      let g₂ := mollifyC ε hε (cStereo2 u)
      have hg1_cd : ContDiff ℝ 2 g₁ := (contDiff_mollifyC ε hε hf1_cd.continuous).of_le (by simp)
      have hg2_cd : ContDiff ℝ 2 g₂ := (contDiff_mollifyC ε hε hf2_cd.continuous).of_le (by simp)
      let packε : ℂ → (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) := fun z ↦
        ((g₁ z, g₂ z), ((cDerivX g₁ z, cDerivY g₁ z), (cDerivX g₂ z, cDerivY g₂ z)))
      have hpack_dist : ∀ z ∈ K, dist (z, packε z) (z, pack z) ≤ δ := by
        intro z hz
        have hzB : z ∈ closedBall (0 : ℂ) R := hR hz
        have hd1 : dist (g₁ z) (cStereo1 u z) ≤ δ := hm1 ε hε hεlt1 z hzB
        have hd2 : dist (g₂ z) (cStereo2 u z) ≤ δ := hm2 ε hε hεlt2 z hzB
        have hdf1 : dist (fderiv ℝ g₁ z) (fderiv ℝ (cStereo1 u) z) ≤ δ := by
          rw [show fderiv ℝ g₁ z = mollifyC ε hε (fderiv ℝ (cStereo1 u)) z from
            congrFun (fderiv_mollifyC ε hε hf1_cd) z]
          exact hm3 ε hε hεlt3 z hzB
        have hdf2 : dist (fderiv ℝ g₂ z) (fderiv ℝ (cStereo2 u) z) ≤ δ := by
          rw [show fderiv ℝ g₂ z = mollifyC ε hε (fderiv ℝ (cStereo2 u)) z from
            congrFun (fderiv_mollifyC ε hε hf2_cd) z]
          exact hm4 ε hε hεlt4 z hzB
        have hdir : ∀ (g f : ℂ → ℝ) (v : ℂ), ‖v‖ = 1 →
            dist (fderiv ℝ g z) (fderiv ℝ f z) ≤ δ →
            dist (fderiv ℝ g z v) (fderiv ℝ f z v) ≤ δ := fun g f v hv hle ↦ by
          rw [dist_eq_norm, ← sub_apply]
          calc ‖(fderiv ℝ g z - fderiv ℝ f z) v‖
              ≤ ‖fderiv ℝ g z - fderiv ℝ f z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ = dist (fderiv ℝ g z) (fderiv ℝ f z) := by rw [hv, mul_one, dist_eq_norm]
            _ ≤ δ := hle
        have hdx1 : dist (cDerivX g₁ z) (cDerivX (cStereo1 u) z) ≤ δ := by
          rw [cDerivX_apply, cDerivX_apply]; exact hdir g₁ (cStereo1 u) 1 norm_one hdf1
        have hdy1 : dist (cDerivY g₁ z) (cDerivY (cStereo1 u) z) ≤ δ := by
          rw [cDerivY_apply, cDerivY_apply]; exact hdir g₁ (cStereo1 u) I Complex.norm_I hdf1
        have hdx2 : dist (cDerivX g₂ z) (cDerivX (cStereo2 u) z) ≤ δ := by
          rw [cDerivX_apply, cDerivX_apply]; exact hdir g₂ (cStereo2 u) 1 norm_one hdf2
        have hdy2 : dist (cDerivY g₂ z) (cDerivY (cStereo2 u) z) ≤ δ := by
          rw [cDerivY_apply, cDerivY_apply]; exact hdir g₂ (cStereo2 u) I Complex.norm_I hdf2
        simp only [Prod.dist_eq, dist_self, max_le_iff]
        exact ⟨hδ.le, ⟨hd1, hd2⟩, ⟨hdx1, hdy1⟩, ⟨hdx2, hdy2⟩⟩
      have hmem_cth : ∀ z ∈ K, (z, packε z) ∈ cthickening r₀ imgK := by
        intro z hz
        refine mem_cthickening_of_dist_le (z, packε z) (z, pack z) r₀ _ ⟨z, hz, rfl⟩ ?_
        exact (hpack_dist z hz).trans
          ((half_le_self (by positivity)).trans (min_le_right δ₁ r₀))
      have hsε_lt : ∀ z ∈ K, g₁ z ^ 2 + g₂ z ^ 2 < 1 := fun z hz ↦ hthick (hmem_cth z hz)
      have hsmooth := polar_divergence_identity_smooth hg1_cd hg2_cd hζ hζc hφ hsε_lt
      have hG_diff : ∀ z ∈ K, |G (z, pack z) - G (z, packε z)| ≤ η' := by
        intro z hz
        rw [← Real.dist_eq]
        have hmem_self : (z, pack z) ∈ cthickening r₀ imgK :=
          mem_cthickening_of_dist_le (z, pack z) (z, pack z) r₀ _ ⟨z, hz, rfl⟩
            (by rw [dist_self]; exact hr₀.le)
        refine (hδ₁_dist (z, pack z) hmem_self (z, packε z) (hmem_cth z hz) ?_).le
        rw [dist_comm]
        exact (hpack_dist z hz).trans_lt
          ((half_lt_self (by positivity)).trans_le (min_le_left δ₁ r₀))
      have hzero_out : ∀ z ∉ K, G (z, pack z) = 0 ∧ G (z, packε z) = 0 := by
        intro z hz
        have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [G, hζ0]
      have hG_cont_pack : Continuous (fun z ↦ G (z, pack z)) := by
        rw [continuous_iff_continuousAt]; intro z
        exact (hG_cont.continuousAt (hU_open.mem_nhds (cStereoSq_lt_one u z))).comp
          (continuous_id.prodMk hpack_cont).continuousAt
      have hG_cont_packε : Continuous (fun z ↦ G (z, packε z)) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hz : z ∈ K
        · have hpackε_cont : Continuous packε :=
            (hg1_cd.continuous.prodMk hg2_cd.continuous).prodMk
              (((contDiff_cDerivX (n := 1) hg1_cd).continuous.prodMk
                (contDiff_cDerivY (n := 1) hg1_cd).continuous).prodMk
               ((contDiff_cDerivX (n := 1) hg2_cd).continuous.prodMk
                (contDiff_cDerivY (n := 1) hg2_cd).continuous))
          exact (hG_cont.continuousAt (hU_open.mem_nhds (hsε_lt z hz))).comp
            (continuous_id.prodMk hpackε_cont).continuousAt
        · have hev : (fun w ↦ G (w, packε w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz) fun w hw ↦
              (hzero_out w hw).2
          exact continuousAt_const.congr hev.symm
      have hInt_pack : Integrable (fun z ↦ G (z, pack z)) :=
        hG_cont_pack.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
            by_contra h; exact hz (hzero_out z h).1)
      have hInt_packε : Integrable (fun z ↦ G (z, packε z)) :=
        hG_cont_packε.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
            by_contra h; exact hz (hzero_out z h).2)
      have hφ_cs_cont : Continuous (fun z ↦ φ (cStereoSq u z)) := by
        rw [continuous_iff_continuousAt]; intro z
        exact ContinuousAt.comp (f := cStereoSq u)
          (hφ.continuousOn.continuousAt (Iio_mem_nhds (cStereoSq_lt_one u z))) hs_cont.continuousAt
      have hInt_A : Integrable (fun z ↦ ζ z ^ 2 *
          (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) := by
        have hdφc : Continuous (fun z ↦ deriv φ (cStereoSq u z)) := by
          rw [continuous_iff_continuousAt]; intro z
          exact ContinuousAt.comp (f := cStereoSq u)
            (hdφ_contOn.continuousAt (Iio_mem_nhds (cStereoSq_lt_one u z))) hs_cont.continuousAt
        have hJ : Continuous (cStereoJac u) :=
          ((contDiff_cDerivX (n := 0) hf1_cd).continuous.mul
            (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
          ((contDiff_cDerivY (n := 0) hf1_cd).continuous.mul
            (contDiff_cDerivX (n := 0) hf2_cd).continuous)
        exact (((hζ.continuous.pow 2).mul (hφ_cs_cont.add (hs_cont.mul hdφc))).mul hJ
          ).integrable_of_hasCompactSupport ((hasCompactSupport_sq hζc).mul_right.mul_right)
      have hInt_B : Integrable (fun z ↦ ζ z * φ (cStereoSq u z) *
          (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) := by
        have hqy : Continuous (cStereoQy u) :=
          (hf1_cd.continuous.mul (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
            (hf2_cd.continuous.mul (contDiff_cDerivY (n := 0) hf1_cd).continuous)
        have hqx : Continuous (cStereoQx u) :=
          (hf1_cd.continuous.mul (contDiff_cDerivX (n := 0) hf2_cd).continuous).sub
            (hf2_cd.continuous.mul (contDiff_cDerivX (n := 0) hf1_cd).continuous)
        exact ((hζ.continuous.mul hφ_cs_cont).mul
          (((contDiff_cDerivX (n := 0) hζ).continuous.mul hqy).sub
            ((contDiff_cDerivY (n := 0) hζ).continuous.mul hqx))
          ).integrable_of_hasCompactSupport (hζc.mul_right.mul_right)
      have hGε_int_zero : (∫ z : ℂ, G (z, packε z)) = 0 := by
        let sε : ℂ → ℝ := fun w ↦ g₁ w ^ 2 + g₂ w ^ 2
        have hsε_c : Continuous sε := (hg1_cd.continuous.pow 2).add (hg2_cd.continuous.pow 2)
        have hAε : Integrable (fun z ↦ ζ z ^ 2 *
            (φ (sε z) + sε z * deriv φ (sε z)) *
            (cDerivX g₁ z * cDerivY g₂ z - cDerivY g₁ z * cDerivX g₂ z)) := by
          have hc : Continuous (fun z ↦ ζ z ^ 2 *
              (φ (sε z) + sε z * deriv φ (sε z)) *
              (cDerivX g₁ z * cDerivY g₂ z - cDerivY g₁ z * cDerivX g₂ z)) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hz : z ∈ K
            · have hφc : ContinuousAt (fun w ↦ φ (sε w)) z :=
                ContinuousAt.comp (f := sε)
                  (hφ.continuousOn.continuousAt (Iio_mem_nhds (hsε_lt z hz))) hsε_c.continuousAt
              have hdφc : ContinuousAt (fun w ↦ deriv φ (sε w)) z :=
                ContinuousAt.comp (f := sε)
                  (hdφ_contOn.continuousAt (Iio_mem_nhds (hsε_lt z hz))) hsε_c.continuousAt
              have hJ : Continuous (fun w ↦
                  cDerivX g₁ w * cDerivY g₂ w - cDerivY g₁ w * cDerivX g₂ w) :=
                ((contDiff_cDerivX (n := 1) hg1_cd).continuous.mul
                  (contDiff_cDerivY (n := 1) hg2_cd).continuous).sub
                ((contDiff_cDerivY (n := 1) hg1_cd).continuous.mul
                  (contDiff_cDerivX (n := 1) hg2_cd).continuous)
              exact ((hζ.continuous.pow 2).continuousAt.mul
                (hφc.add (hsε_c.continuousAt.mul hdφc))).mul hJ.continuousAt
            · have hev : (fun w ↦ ζ w ^ 2 * (φ (sε w) + sε w * deriv φ (sε w)) *
                  (cDerivX g₁ w * cDerivY g₂ w - cDerivY g₁ w * cDerivX g₂ w)) =ᶠ[𝓝 z]
                  fun _ ↦ (0 : ℝ) :=
                Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz)
                  fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
              exact continuousAt_const.congr hev.symm
          exact hc.integrable_of_hasCompactSupport ((hasCompactSupport_sq hζc).mul_right.mul_right)
        have hBε : Integrable (fun z ↦ ζ z * φ (sε z) *
            (cDerivX ζ z * (g₁ z * cDerivY g₂ z - g₂ z * cDerivY g₁ z) -
             cDerivY ζ z * (g₁ z * cDerivX g₂ z - g₂ z * cDerivX g₁ z))) := by
          have hc : Continuous (fun z ↦ ζ z * φ (sε z) *
              (cDerivX ζ z * (g₁ z * cDerivY g₂ z - g₂ z * cDerivY g₁ z) -
               cDerivY ζ z * (g₁ z * cDerivX g₂ z - g₂ z * cDerivX g₁ z))) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hz : z ∈ K
            · have hφc : ContinuousAt (fun w ↦ φ (sε w)) z :=
                ContinuousAt.comp (f := sε)
                  (hφ.continuousOn.continuousAt (Iio_mem_nhds (hsε_lt z hz))) hsε_c.continuousAt
              have hq : Continuous (fun w ↦
                  cDerivX ζ w * (g₁ w * cDerivY g₂ w - g₂ w * cDerivY g₁ w) -
                  cDerivY ζ w * (g₁ w * cDerivX g₂ w - g₂ w * cDerivX g₁ w)) :=
                ((contDiff_cDerivX (n := 0) hζ).continuous.mul
                  ((hg1_cd.continuous.mul (contDiff_cDerivY (n := 1) hg2_cd).continuous).sub
                    (hg2_cd.continuous.mul (contDiff_cDerivY (n := 1) hg1_cd).continuous))).sub
                ((contDiff_cDerivY (n := 0) hζ).continuous.mul
                  ((hg1_cd.continuous.mul (contDiff_cDerivX (n := 1) hg2_cd).continuous).sub
                    (hg2_cd.continuous.mul (contDiff_cDerivX (n := 1) hg1_cd).continuous)))
              exact (hζ.continuous.continuousAt.mul hφc).mul hq.continuousAt
            · have hev : (fun w ↦ ζ w * φ (sε w) *
                  (cDerivX ζ w * (g₁ w * cDerivY g₂ w - g₂ w * cDerivY g₁ w) -
                   cDerivY ζ w * (g₁ w * cDerivX g₂ w - g₂ w * cDerivX g₁ w))) =ᶠ[𝓝 z]
                  fun _ ↦ (0 : ℝ) :=
                Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hz)
                  fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
              exact continuousAt_const.congr hev.symm
          exact hc.integrable_of_hasCompactSupport (hζc.mul_right.mul_right)
        have hadd := integral_add hAε hBε
        change (∫ z : ℂ, G (z, packε z)) = _ at hadd
        rw [hadd, hsmooth]; ring
      have hG_sum : (∫ z : ℂ, ζ z ^ 2 *
            (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) +
          (∫ z : ℂ, ζ z * φ (cStereoSq u z) *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) =
          ∫ z : ℂ, (G (z, pack z) - G (z, packε z)) := by
        rw [← integral_add hInt_A hInt_B, integral_sub hInt_pack hInt_packε, hGε_int_zero,
          sub_zero]
        rfl
      rw [hG_sum]
      have hrestrict : (∫ z : ℂ, (G (z, pack z) - G (z, packε z))) =
          ∫ z in K, (G (z, pack z) - G (z, packε z)) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          rw [(hzero_out z hz).1, (hzero_out z hz).2, sub_self]
      rw [hrestrict]
      calc |∫ z in K, (G (z, pack z) - G (z, packε z))|
          ≤ ∫ z in K, |G (z, pack z) - G (z, packε z)| := abs_integral_le_integral_abs
        _ ≤ ∫ _z in K, η' :=
            setIntegral_mono_on (hInt_pack.sub hInt_packε).abs.integrableOn
              (integrableOn_const hvol_fin) hK.measurableSet hG_diff
        _ = M_vol * η' := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ ≤ (M_vol + 1) * η' := by nlinarith [hη'.le]
        _ = η := mul_div_cancel₀ η (by linarith)
    have hzero : (∫ z : ℂ, ζ z ^ 2 *
          (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) +
        (∫ z : ℂ, ζ z * φ (cStereoSq u z) *
          (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) = 0 := by
      by_contra hne
      have hpos : 0 < |(∫ z : ℂ, ζ z ^ 2 *
            (φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)) * cStereoJac u z) +
          (∫ z : ℂ, ζ z * φ (cStereoSq u z) *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))| := abs_pos.mpr hne
      have := hclose _ (half_pos hpos)
      linarith
    linarith
  · rw [not_nonempty_iff_eq_empty] at hKne
    have hζ0 : ∀ z : ℂ, ζ z = 0 := fun z ↦ image_eq_zero_of_notMem_tsupport (by simp [K, hKne])
    simp [hζ0]

/-- Elementary AM-GM implication for Cauchy–Schwarz without `L²` norms:
if `0 ≤ I, I_S, B` and `I ≤ (t / 2) * I_S + B / (2 * t)` for all `t > 0`, then `I² ≤ I_S * B`. -/
theorem sq_le_mul_of_forall_amgm {I I_S B : ℝ} (hI : 0 ≤ I) (hIS : 0 ≤ I_S) (hB : 0 ≤ B)
    (h : ∀ t > 0, I ≤ t / 2 * I_S + B / (2 * t)) : I ^ 2 ≤ I_S * B := by
  by_contra hlt
  push Not at hlt
  have hIpos : 0 < I := by
    by_contra h0; push Not at h0
    have hI0 : I = 0 := le_antisymm h0 hI
    rw [hI0] at hlt; nlinarith [mul_nonneg hIS hB]
  by_cases hIS0 : I_S = 0
  · have ht := h ((B + 1) / I) (div_pos (by linarith) hIpos)
    rw [hIS0, mul_zero, zero_add] at ht
    have h1 : B / (2 * ((B + 1) / I)) = B * I / (2 * (B + 1)) := by field_simp [hIpos.ne']
    rw [h1] at ht
    have h2 : I * (2 * (B + 1)) ≤ B * I := (le_div_iff₀ (by linarith)).mp ht
    nlinarith
  · have hISpos : 0 < I_S := lt_of_le_of_ne hIS (Ne.symm hIS0)
    have ht := h (I / I_S) (div_pos hIpos hISpos)
    have h1 : I / I_S / 2 * I_S = I / 2 := by field_simp [hISpos.ne']
    have h2 : B / (2 * (I / I_S)) = I_S * B / (2 * I) := by field_simp [hISpos.ne', hIpos.ne']
    rw [h1, h2] at ht
    have h3 : I / 2 ≤ I_S * B / (2 * I) := by linarith
    have h4 : I / 2 * (2 * I) ≤ I_S * B := (le_div_iff₀ (by positivity)).mp h3
    nlinarith

private theorem cEnergy_nonneg_of_contDiff {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    0 ≤ cEnergy u z := by
  have hJ : 0 ≤ cInvMetricForm u z (cDerivX (cStereo1 u) z) (cDerivY (cStereo1 u) z) +
      cInvMetricForm u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z) :=
    add_nonneg (cInvMetricForm_nonneg _ _ _ _) (cInvMetricForm_nonneg _ _ _ _)
  rw [cStereoEnergy_eq hu z] at hJ
  have hpos : 0 < cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 := by
    have := cAreaElem_pos u z; positivity
  exact nonneg_of_mul_nonneg_left (by simpa [mul_div_assoc] using hJ) hpos

private theorem sq_skew_cStereoQ_le_qr {u ζ : ℂ → ℝ} {Λ : ℝ}
    (hu : ContDiff ℝ 2 u) (hΛ : 0 < Λ)
    (hqr : ∀ z, cEnergy u z ≤ Λ * (-cGaussCurv u z)) (z : ℂ) :
    (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) ^ 2 ≤
      Λ * cStereoJac u z * cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
  have hW := cAreaElem_pos u z
  have hE_nn := cEnergy_nonneg_of_contDiff hu z
  have hsq1 := sq_skew_cStereoQ_le u z (cDerivX ζ z) (cDerivY ζ z)
  have hsq2 := cInvMetricForm_cStereoQ_le hu z
  have hs1 : cStereoSq u z ≤ 1 := (cStereoSq_lt_one u z).le
  have h1 : cInvMetricForm u z (cStereoQx u z) (cStereoQy u z) ≤
      cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 := by
    have hnn : 0 ≤ cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 := by positivity
    exact hsq2.trans (by nlinarith)
  have h2 : cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 ≤
      Λ * cStereoJac u z / cAreaElem u z := by
    rw [cStereoJac_eq hu z]
    calc cEnergy u z * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2
        ≤ Λ * (-cGaussCurv u z) * cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hqr z) (sq_nonneg _)) (by positivity)
      _ = Λ * ((-cGaussCurv u z) * cAreaElem u z ^ 3 / (cAreaElem u z + 1) ^ 2) /
            cAreaElem u z := by field_simp [hW.ne']
  calc (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) ^ 2
      ≤ cAreaElem u z ^ 2 * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) *
          (Λ * cStereoJac u z / cAreaElem u z) :=
        hsq1.trans (mul_le_mul_of_nonneg_left (h1.trans h2)
          (mul_nonneg (sq_nonneg _) (cInvMetricForm_nonneg _ _ _ _)))
    _ = Λ * cStereoJac u z * cAreaElem u z *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by field_simp [hW.ne']

/-- **Pre-Young Cauchy–Schwarz Caccioppoli inequality (`φ ≡ 1`)**: for any `u ∈ C²(ℂ)` satisfying
`E_u ≤ Λ (-K_u)` (`Λ > 0`), any `ζ ∈ C¹_c(ℂ)`, and any measurable set `S` containing `{∇ζ ≠ 0}`,
`(∫ ζ² J_f)² ≤ Λ · (∫_S ζ² J_f) · (∫ W g⁻¹(∇ζ))`. -/
theorem caccioppoli_preYoung_one {u ζ : ℂ → ℝ} {Λ : ℝ} {S : Set ℂ}
    (hu : ContDiff ℝ 2 u) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hΛ : 0 < Λ) (hqr : ∀ z, cEnergy u z ≤ Λ * (-cGaussCurv u z))
    (hSm : MeasurableSet S)
    (hgrad0 : ∀ z ∉ S, cDerivX ζ z = 0 ∧ cDerivY ζ z = 0) :
    (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ^ 2 ≤
      Λ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) *
        (∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
  have hK_nn : ∀ z, 0 ≤ -cGaussCurv u z := fun z ↦
    nonneg_of_mul_nonneg_right ((cEnergy_nonneg_of_contDiff hu z).trans (hqr z)) hΛ
  have hJ_nn : ∀ z, 0 ≤ cStereoJac u z := fun z ↦ by
    rw [cStereoJac_eq hu z]; have := cAreaElem_pos u z; have := hK_nn z; positivity
  have hid := polar_divergence_identity_c2 hu hζ hζc (φ := fun _ ↦ (1 : ℝ)) contDiffOn_const
  simp only [deriv_const', mul_zero, add_zero, mul_one] at hid
  have hf1_cd : ContDiff ℝ 1 (cStereo1 u) := contDiff_cStereo1 (n := 1) hu
  have hf2_cd : ContDiff ℝ 1 (cStereo2 u) := contDiff_cStereo2 (n := 1) hu
  have hJ_cont : Continuous (cStereoJac u) :=
    ((contDiff_cDerivX (n := 0) hf1_cd).continuous.mul
      (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
    ((contDiff_cDerivY (n := 0) hf1_cd).continuous.mul
      (contDiff_cDerivX (n := 0) hf2_cd).continuous)
  have hInt_I : Integrable (fun z ↦ ζ z ^ 2 * cStereoJac u z) :=
    ((hζ.continuous.pow 2).mul hJ_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hζc).mul_right)
  have hInt_B : Integrable (fun z ↦
      cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) :=
    ((contDiff_cAreaElem (n := 1) hu).continuous.mul
      (continuous_cInvMetricForm_grad hu hζ)).integrable_of_hasCompactSupport
      (hasCompactSupport_cInvMetricForm_grad hζc).mul_left
  have hqy_cont : Continuous (cStereoQy u) :=
    (hf1_cd.continuous.mul (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
      (hf2_cd.continuous.mul (contDiff_cDerivY (n := 0) hf1_cd).continuous)
  have hqx_cont : Continuous (cStereoQx u) :=
    (hf1_cd.continuous.mul (contDiff_cDerivX (n := 0) hf2_cd).continuous).sub
      (hf2_cd.continuous.mul (contDiff_cDerivX (n := 0) hf1_cd).continuous)
  have hInt_rhs : Integrable (fun z ↦
      ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) :=
    (hζ.continuous.mul (((contDiff_cDerivX (n := 0) hζ).continuous.mul hqy_cont).sub
      ((contDiff_cDerivY (n := 0) hζ).continuous.mul hqx_cont))).integrable_of_hasCompactSupport
      (hζc.mul_right)
  set I := ∫ z : ℂ, ζ z ^ 2 * cStereoJac u z
  set I_S := ∫ z in S, ζ z ^ 2 * cStereoJac u z
  set B := Λ * ∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)
  have hI_nn : 0 ≤ I := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hJ_nn z)
  have hIS_nn : 0 ≤ I_S := setIntegral_nonneg hSm fun z _ ↦ mul_nonneg (sq_nonneg _) (hJ_nn z)
  have hB_nn : 0 ≤ B := mul_nonneg hΛ.le (integral_nonneg fun z ↦
    mul_nonneg (cAreaElem_pos u z).le (cInvMetricForm_nonneg _ _ _ _))
  have hamgm : ∀ t > 0, I ≤ t / 2 * I_S + B / (2 * t) := by
    intro t ht
    have hrew : I = ∫ z in S,
        -(ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) := by
      rw [show I = ∫ z : ℂ, -(ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))
        from by rw [integral_neg]; exact hid]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        obtain ⟨hx, hy⟩ := hgrad0 z hz; simp [hx, hy]
    have hpt_t : ∀ z ∈ S, -(ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) ≤
        t / 2 * (ζ z ^ 2 * cStereoJac u z) +
          Λ / (2 * t) * (cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
      intro z _
      set x := -(ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))
      set a := t / 2 * (ζ z ^ 2 * cStereoJac u z)
      set b := Λ / (2 * t) * (cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z))
      have ha : 0 ≤ a := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hJ_nn z))
      have hb : 0 ≤ b := mul_nonneg (by positivity)
        (mul_nonneg (cAreaElem_pos u z).le (cInvMetricForm_nonneg _ _ _ _))
      have hx2 : x ^ 2 ≤ 4 * a * b := by
        have h1 : x ^ 2 = ζ z ^ 2 *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) ^ 2 := by
          dsimp only [x]; ring
        have h2 : 4 * a * b = ζ z ^ 2 * (Λ * cStereoJac u z * cAreaElem u z *
            cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
          dsimp only [a, b]; field_simp [ht.ne']; ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (sq_skew_cStereoQ_le_qr hu hΛ hqr z) (sq_nonneg _)
      nlinarith [sq_nonneg (a - b), sq_nonneg (x - (a + b))]
    rw [hrew]
    calc (∫ z in S, -(ζ z * (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)))
        ≤ ∫ z in S, (t / 2 * (ζ z ^ 2 * cStereoJac u z) +
            Λ / (2 * t) * (cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z))) :=
          setIntegral_mono_on hInt_rhs.neg.integrableOn
            ((hInt_I.const_mul (t / 2)).add (hInt_B.const_mul (Λ / (2 * t)))).integrableOn
            hSm hpt_t
      _ = t / 2 * I_S + Λ / (2 * t) *
            ∫ z in S, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
          rw [integral_add (hInt_I.const_mul _).integrableOn (hInt_B.const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ t / 2 * I_S + Λ / (2 * t) *
            ∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
          have hle : (∫ z in S, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) ≤
              ∫ z in univ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) :=
            setIntegral_mono_set hInt_B.integrableOn
              (Eventually.of_forall fun z ↦
                mul_nonneg (cAreaElem_pos u z).le (cInvMetricForm_nonneg _ _ _ _))
              (Eventually.of_forall (subset_univ S))
          rw [setIntegral_univ] at hle
          have hpos : 0 ≤ Λ / (2 * t) := by positivity
          linarith [mul_le_mul_of_nonneg_left hle hpos]
      _ = t / 2 * I_S + B / (2 * t) := by dsimp only [B]; ring
  calc I ^ 2 ≤ I_S * B := sq_le_mul_of_forall_amgm hI_nn hIS_nn hB_nn hamgm
    _ = Λ * I_S * ∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
        dsimp only [B]; ring

/-- Elementary bound `1 + log W ≤ 2 * log (e² + W)` for all `W ≥ 1`. -/
theorem one_add_log_le_two_mul_log_exp_two_add {W : ℝ} (hW : 1 ≤ W) :
    1 + Real.log W ≤ 2 * Real.log (Real.exp 2 + W) := by
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have h1 : Real.exp 1 * W ≤ (Real.exp 2 + W) ^ 2 := by
    have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [sq_nonneg (Real.exp 2), sq_nonneg W]
  have hlog : Real.log (Real.exp 1 * W) ≤ Real.log ((Real.exp 2 + W) ^ 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos 1).ne' hWpos.ne', Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- **Log-weighted polar Caccioppoli inequality (`φ(s) = 1 - log (1 - s)`)**: for any `u ∈ C²(ℂ)`
satisfying `E_u ≤ Λ (-K_u)` (`Λ > 0`) and any `ζ ∈ C¹_c(ℂ)`,
`∫ ζ² (-K_u) W² ≤ 32 Λ ∫ (log (e² + W))² g⁻¹(∇ζ)`. -/
theorem caccioppoli_log_weighted {u ζ : ℂ → ℝ} {Λ : ℝ}
    (hu : ContDiff ℝ 2 u) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hΛ : 0 < Λ) (hqr : ∀ z, cEnergy u z ≤ Λ * (-cGaussCurv u z)) :
    (∫ z : ℂ, ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2) ≤
      32 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
        cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
  let φ : ℝ → ℝ := fun s ↦ 1 - Real.log (1 - s)
  have hφ_cd : ContDiffOn ℝ 1 φ (Iio 1) :=
    contDiffOn_const.sub ((contDiffOn_const.sub contDiffOn_id).log fun s hs ↦
      sub_ne_zero.mpr (ne_of_gt hs))
  have hderiv_φ : ∀ s < (1 : ℝ), deriv φ s = (1 - s)⁻¹ := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((0 - 1) / (1 - s)) s :=
      h1.log (sub_ne_zero.mpr (ne_of_gt hs))
    have h3 : HasDerivAt φ (0 - (0 - 1) / (1 - s)) s := (hasDerivAt_const s (1 : ℝ)).sub h2
    rw [h3.deriv]; field_simp [sub_ne_zero.mpr (ne_of_gt hs)]; ring
  have hid := polar_divergence_identity_c2 hu hζ hζc hφ_cd
  let P : ℂ → ℝ := fun z ↦ φ (cStereoSq u z) + cStereoSq u z * deriv φ (cStereoSq u z)
  have hK_nn : ∀ z, 0 ≤ -cGaussCurv u z := fun z ↦
    nonneg_of_mul_nonneg_right ((cEnergy_nonneg_of_contDiff hu z).trans (hqr z)) hΛ
  have hJ_nn : ∀ z, 0 ≤ cStereoJac u z := fun z ↦ by
    rw [cStereoJac_eq hu z]; have := cAreaElem_pos u z; have := hK_nn z; positivity
  have hP_ge : ∀ z, (cAreaElem u z + 1) / 2 ≤ P z := by
    intro z
    have hlt := cStereoSq_lt_one u z
    have h1ms : 1 - cStereoSq u z = 2 / (cAreaElem u z + 1) := one_sub_cStereoSq u z
    have hW1 : 1 ≤ cAreaElem u z := one_le_cAreaElem u z
    have hlog_le : Real.log (1 - cStereoSq u z) ≤ 0 := by
      refine Real.log_nonpos (by rw [h1ms]; positivity) ?_
      rw [h1ms, div_le_one (by linarith)]; linarith
    have hP_eq : P z = (1 - cStereoSq u z)⁻¹ - Real.log (1 - cStereoSq u z) := by
      simp only [P, φ, hderiv_φ _ hlt]
      have hne : 1 - cStereoSq u z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne]; ring
    rw [hP_eq, h1ms, inv_div]
    rw [h1ms] at hlog_le
    linarith
  have hP_pos : ∀ z, 0 < P z := fun z ↦
    lt_of_lt_of_le (by linarith [cAreaElem_pos u z]) (hP_ge z)
  have hφ_bound : ∀ z, 0 ≤ φ (cStereoSq u z) ∧
      φ (cStereoSq u z) ≤ 2 * Real.log (Real.exp 2 + cAreaElem u z) := by
    intro z
    have h1ms : 1 - cStereoSq u z = 2 / (cAreaElem u z + 1) := one_sub_cStereoSq u z
    have hW1 : 1 ≤ cAreaElem u z := one_le_cAreaElem u z
    have hφ_eq : φ (cStereoSq u z) = 1 + Real.log ((cAreaElem u z + 1) / 2) := by
      simp only [φ, h1ms]
      rw [show (2 / (cAreaElem u z + 1)) = ((cAreaElem u z + 1) / 2)⁻¹ by rw [inv_div],
        Real.log_inv]; ring
    rw [hφ_eq]
    constructor
    · have hge1 : 1 ≤ (cAreaElem u z + 1) / 2 := by linarith
      linarith [Real.log_nonneg hge1]
    · have hleW : (cAreaElem u z + 1) / 2 ≤ cAreaElem u z := by linarith
      have hlog_le : Real.log ((cAreaElem u z + 1) / 2) ≤ Real.log (cAreaElem u z) :=
        Real.log_le_log (by linarith) hleW
      linarith [one_add_log_le_two_mul_log_exp_two_add hW1]
  have hpt_young : ∀ z,
      -(ζ z * φ (cStereoSq u z) *
        (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) ≤
      (1 / 2) * (ζ z ^ 2 * P z * cStereoJac u z) +
        4 * Λ * (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
    intro z
    have hq_bound := sq_skew_cStereoQ_le_qr (ζ := ζ) hu hΛ hqr z
    set x := -(ζ z * φ (cStereoSq u z) *
      (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))
    set a := (1 / 2) * (ζ z ^ 2 * P z * cStereoJac u z)
    set b := 4 * Λ * (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
      cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)
    have ha : 0 ≤ a := by have := hP_pos z; have := hJ_nn z; positivity
    have hb : 0 ≤ b := mul_nonneg (by positivity) (cInvMetricForm_nonneg _ _ _ _)
    have hφ2 : φ (cStereoSq u z) ^ 2 ≤ 4 * (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 := by
      have ⟨h0, hle⟩ := hφ_bound z
      have hsq : φ (cStereoSq u z) ^ 2 ≤ (2 * Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 :=
        (sq_le_sq₀ h0 (h0.trans hle)).mpr hle
      linarith
    have hWP : cAreaElem u z ≤ 2 * P z := by linarith [hP_ge z]
    have hx2 : x ^ 2 ≤ 4 * a * b := by
      have hx_eq : x ^ 2 = ζ z ^ 2 * φ (cStereoSq u z) ^ 2 *
          (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) ^ 2 := by
        dsimp only [x]; ring
      rw [hx_eq]
      calc ζ z ^ 2 * φ (cStereoSq u z) ^ 2 *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z) ^ 2
          ≤ ζ z ^ 2 * φ (cStereoSq u z) ^ 2 *
              (Λ * cStereoJac u z * cAreaElem u z *
                cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) :=
            mul_le_mul_of_nonneg_left hq_bound (by positivity)
        _ ≤ ζ z ^ 2 * (4 * (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) *
              (Λ * cStereoJac u z * (2 * P z) *
                cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
            have h1 : 0 ≤ Λ * cStereoJac u z * cAreaElem u z *
                cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) :=
              mul_nonneg (by have := hJ_nn z; have := cAreaElem_pos u z; positivity)
                (cInvMetricForm_nonneg _ _ _ _)
            have h2 : Λ * cStereoJac u z * cAreaElem u z *
                cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) ≤
                Λ * cStereoJac u z * (2 * P z) *
                  cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hWP (mul_nonneg hΛ.le (hJ_nn z)))
                (cInvMetricForm_nonneg _ _ _ _)
            have h3 : ζ z ^ 2 * φ (cStereoSq u z) ^ 2 ≤
                ζ z ^ 2 * (4 * (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) :=
              mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _)
            exact mul_le_mul h3 h2 h1 (by positivity)
        _ = 4 * a * b := by dsimp only [a, b]; ring
    nlinarith [sq_nonneg (a - b), sq_nonneg (x - (a + b))]
  have hf1_cd : ContDiff ℝ 1 (cStereo1 u) := contDiff_cStereo1 (n := 1) hu
  have hf2_cd : ContDiff ℝ 1 (cStereo2 u) := contDiff_cStereo2 (n := 1) hu
  have hs_cont : Continuous (cStereoSq u) :=
    (hf1_cd.continuous.pow 2).add (hf2_cd.continuous.pow 2)
  have hφ_cont : Continuous (fun z ↦ φ (cStereoSq u z)) := by
    rw [continuous_iff_continuousAt]; intro z
    exact ContinuousAt.comp (f := cStereoSq u)
      (hφ_cd.continuousOn.continuousAt (Iio_mem_nhds (cStereoSq_lt_one u z))) hs_cont.continuousAt
  have hdφ_cont : Continuous (fun z ↦ deriv φ (cStereoSq u z)) := by
    have hd1 : ContinuousOn (deriv φ) (Iio 1) :=
      (hφ_cd.deriv_of_isOpen isOpen_Iio (m := 0) (by simp)).continuousOn
    rw [continuous_iff_continuousAt]; intro z
    exact ContinuousAt.comp (f := cStereoSq u)
      (hd1.continuousAt (Iio_mem_nhds (cStereoSq_lt_one u z))) hs_cont.continuousAt
  have hP_cont : Continuous P := hφ_cont.add (hs_cont.mul hdφ_cont)
  have hJ_cont : Continuous (cStereoJac u) :=
    ((contDiff_cDerivX (n := 0) hf1_cd).continuous.mul
      (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
    ((contDiff_cDerivY (n := 0) hf1_cd).continuous.mul
      (contDiff_cDerivX (n := 0) hf2_cd).continuous)
  have hInt_P : Integrable (fun z ↦ ζ z ^ 2 * P z * cStereoJac u z) :=
    (((hζ.continuous.pow 2).mul hP_cont).mul hJ_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hζc).mul_right.mul_right)
  have hqy_cont : Continuous (cStereoQy u) :=
    (hf1_cd.continuous.mul (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
      (hf2_cd.continuous.mul (contDiff_cDerivY (n := 0) hf1_cd).continuous)
  have hqx_cont : Continuous (cStereoQx u) :=
    (hf1_cd.continuous.mul (contDiff_cDerivX (n := 0) hf2_cd).continuous).sub
      (hf2_cd.continuous.mul (contDiff_cDerivX (n := 0) hf1_cd).continuous)
  have hInt_neg : Integrable (fun z ↦
      -(ζ z * φ (cStereoSq u z) *
        (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))) := by
    have hc : Continuous (fun z ↦ -(ζ z * φ (cStereoSq u z) *
        (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z))) :=
      ((hζ.continuous.mul hφ_cont).mul
        (((contDiff_cDerivX (n := 0) hζ).continuous.mul hqy_cont).sub
          ((contDiff_cDerivY (n := 0) hζ).continuous.mul hqx_cont))).neg
    exact hc.integrable_of_hasCompactSupport (hζc.mul_right.mul_right).neg
  have hW_cont : Continuous (cAreaElem u) := (contDiff_cAreaElem (n := 1) hu).continuous
  have hlogW_cont : Continuous (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) :=
    ((continuous_const.add hW_cont).log fun z ↦
      ne_of_gt (add_pos (Real.exp_pos 2) (cAreaElem_pos u z))).pow 2
  have hInt_R : Integrable (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
      cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) :=
    (hlogW_cont.mul (continuous_cInvMetricForm_grad hu hζ)).integrable_of_hasCompactSupport
      (hasCompactSupport_cInvMetricForm_grad hζc).mul_left
  have hstep1 : (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z) ≤
      (1 / 2) * (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z) +
        4 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
    have hrew : (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z) =
        ∫ z : ℂ, -(ζ z * φ (cStereoSq u z) *
          (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) := by
      rw [integral_neg]; exact hid
    calc (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z)
        = ∫ z : ℂ, -(ζ z * φ (cStereoSq u z) *
            (cDerivX ζ z * cStereoQy u z - cDerivY ζ z * cStereoQx u z)) := hrew
      _ ≤ ∫ z : ℂ, ((1 / 2) * (ζ z ^ 2 * P z * cStereoJac u z) +
            4 * Λ * ((Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
              cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z))) :=
          integral_mono hInt_neg
            ((hInt_P.const_mul (1 / 2)).add (hInt_R.const_mul (4 * Λ)))
            fun z ↦ by simpa [mul_assoc] using hpt_young z
      _ = (1 / 2) * (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z) +
            4 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
              cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
          rw [integral_add (hInt_P.const_mul _) (hInt_R.const_mul _),
            integral_const_mul, integral_const_mul]
  have hstep2 : (∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z) ≤
      8 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
        cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by linarith
  have hKW_le : ∀ z, ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2 ≤
      4 * (ζ z ^ 2 * P z * cStereoJac u z) := by
    intro z
    rw [cStereoJac_eq hu z]
    have hW := cAreaElem_pos u z
    have hW1 := one_le_cAreaElem u z
    have hP := hP_ge z
    have hK := hK_nn z
    have hden : 0 < cAreaElem u z + 1 := by linarith
    have hfrac : 1 ≤ 4 * ((cAreaElem u z + 1) / 2) * cAreaElem u z / (cAreaElem u z + 1) ^ 2 := by
      rw [one_le_div (by positivity)]
      nlinarith
    have h1 : (-cGaussCurv u z) * cAreaElem u z ^ 2 ≤
        4 * P z * ((-cGaussCurv u z) * cAreaElem u z ^ 3 / (cAreaElem u z + 1) ^ 2) := by
      have hnnKW : 0 ≤ (-cGaussCurv u z) * cAreaElem u z ^ 2 := by positivity
      have h2 : (-cGaussCurv u z) * cAreaElem u z ^ 2 ≤
          (-cGaussCurv u z) * cAreaElem u z ^ 2 *
            (4 * ((cAreaElem u z + 1) / 2) * cAreaElem u z / (cAreaElem u z + 1) ^ 2) := by
        simpa using mul_le_mul_of_nonneg_left hfrac hnnKW
      have h3 : 4 * ((cAreaElem u z + 1) / 2) * cAreaElem u z / (cAreaElem u z + 1) ^ 2 ≤
          4 * P z * cAreaElem u z / (cAreaElem u z + 1) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hW.le) (sq_nonneg _)
      calc (-cGaussCurv u z) * cAreaElem u z ^ 2
          ≤ (-cGaussCurv u z) * cAreaElem u z ^ 2 *
              (4 * P z * cAreaElem u z / (cAreaElem u z + 1) ^ 2) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = 4 * P z * ((-cGaussCurv u z) * cAreaElem u z ^ 3 / (cAreaElem u z + 1) ^ 2) := by
            ring
    nlinarith [sq_nonneg (ζ z)]
  have hK_cont : Continuous (cGaussCurv u) := by
    have heq : cGaussCurv u = fun z ↦
        (cDerivX (cDerivX u) z * cDerivY (cDerivY u) z - cDerivY (cDerivX u) z ^ 2) /
          cAreaElem u z ^ 4 := by
      ext z
      rw [cGaussCurv_apply, cDerivXX_apply, cDerivYY_apply, cDerivXY_apply,
        ← cDerivX_apply, ← cDerivY_apply, ← cDerivY_apply]
    rw [heq]
    have hxx := (contDiff_cDerivX (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hxy := (contDiff_cDerivY (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hyy := (contDiff_cDerivY (n := 0) (contDiff_cDerivY (n := 1) hu)).continuous
    exact ((hxx.mul hyy).sub (hxy.pow 2)).div (hW_cont.pow 4)
      fun z ↦ pow_ne_zero 4 (cAreaElem_pos u z).ne'
  have hInt_KW : Integrable (fun z ↦ ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2) :=
    (((hζ.continuous.pow 2).mul hK_cont.neg).mul (hW_cont.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hζc).mul_right.mul_right)
  calc (∫ z : ℂ, ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2)
      ≤ ∫ z : ℂ, 4 * (ζ z ^ 2 * P z * cStereoJac u z) :=
        integral_mono hInt_KW (hInt_P.const_mul 4) hKW_le
    _ = 4 * ∫ z : ℂ, ζ z ^ 2 * P z * cStereoJac u z := integral_const_mul 4 _
    _ ≤ 32 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by linarith

end PolarCaccioppoliSection

end TauCeti
