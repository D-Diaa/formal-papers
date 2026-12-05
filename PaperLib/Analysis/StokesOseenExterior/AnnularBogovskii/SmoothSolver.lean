/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.AnnularBogovskii.RadialDiffeo

import PaperLib.Analysis.StokesOseenExterior.BogovskiiExtend
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth Compactly Supported Annular Bogovskii Solver

This module constructs a smooth, compactly supported divergence right inverse on arbitrary
three-dimensional spherical shells
$A_{R, L} = \{y \in \mathbb{R}^3 : R < \|y\| < L R\}$ ($R > 0$, $1 < L \le L_{\max}$) via
pullback along the radial diffeomorphism $\Psi_{R, L} : U \to A_{R, L}$ to the unit reference
shell $U = \{x \in \mathbb{R}^3 : 1 < \|x\| < 2\}$, application of the smooth reference annular
Bogovskii solver on $U$, and contravariant Piola pushforward back to $A_{R, L}$, achieving
pointwise divergence $\mathrm{div}\,w = f$ everywhere on $\mathbb{R}^3$ and simultaneous
$L^{q_1}, L^{q_2}$ gradient estimates with explicit $(L - 1)^{-q_k}$ dependence.

## Main declarations

* `AnnularBogovskii.exists_annularBogovskii_smooth_of_le`: smooth compactly supported annular
  Bogovskii solver $w \in C_c^\infty(A_{R, L}; \mathbb{R}^3)$ solving $\mathrm{div}\,w = f$
  everywhere on $\mathbb{R}^3$ for zero-mean $f \in C_c^\infty(A_{R, L})$ with simultaneous
  $L^{q_1}$ and $L^{q_2}$ gradient bounds scaling as $O((L - 1)^{-q_k})$.

## Source correspondence

* Smooth compactly supported annular Bogovskii solver on thin spherical shells $A_{R, L}$ with
  simultaneous $L^{q_1}$ and $L^{q_2}$ gradient bounds.
-/

public section

noncomputable section

namespace AnnularBogovskii

open Filter TauCeti TauCeti.PDE _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev shellU : Set E3 := sphericalShell 3 1 2

private abbrev shellA (R L : ℝ) : Set E3 := sphericalShell 3 R (L * R)

private def shellOpens (r₁ r₂ : ℝ) : Opens E3 :=
  ⟨sphericalShell 3 r₁ r₂, isOpen_sphericalShell 3 r₁ r₂⟩

/-! ### Change-of-variables, measure-pushforward, and Piola helpers on shells -/

section RadialMeasureHelpers

private lemma gradient_apply_coord (g : E3 → ℝ) (z : E3) (i : Fin 3) :
    _root_.gradient g z i = fderiv ℝ g z (EuclideanSpace.single i 1) := by
  have hinner : ∀ v : E3, v.ofLp i = ⟪v, EuclideanSpace.single i 1⟫_ℝ := fun v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    fin_cases i <;> simp
  rw [gradient, hinner, InnerProductSpace.toDual_symm_apply]

private lemma sphericalShell_image_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    annularRadialFromUnit R L '' shellU = shellA R L := by
  ext y; simp only [mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mapsTo_annularRadialFromUnit hR hL hx,
    fun hy ↦ ⟨annularRadialToUnit R L y, mapsTo_annularRadialToUnit hR hL hy,
      leftInvOn_annularRadialFromUnit hR hL hy⟩⟩

private lemma det_fderiv_annularRadialFromUnit_ge {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {x : E3} (hx : x ∈ shellU) :
    (L - 1) * R ^ 3 / 4 ≤ (fderiv ℝ (annularRadialFromUnit R L) x).det := by
  rw [det_fderiv_annularRadialFromUnit hx, mem_sphericalShell] at *
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  have hden : 0 < (L - 1) * R := mul_pos (sub_pos.mpr hL) hR
  have hpsi_gt : R < R + (L - 1) * R * (‖x‖ - 1) := by
    have : 0 < (L - 1) * R * (‖x‖ - 1) := mul_pos hden (sub_pos.mpr hx.1)
    linarith
  have hquot : R / 2 ≤ (R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖ :=
    div_le_div₀ (hR.trans hpsi_gt).le hpsi_gt.le hx_pos hx.2.le
  calc (L - 1) * R ^ 3 / 4 = ((L - 1) * R) * (R / 2) ^ 2 := by ring
    _ ≤ ((L - 1) * R) * ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sq_le_sq₀ (by positivity) ((by positivity : (0 : ℝ) ≤ R / 2).trans hquot) |>.mpr hquot)
          hden.le

private lemma fderivWithin_annularRadialFromUnit_eq {R L : ℝ}
    {x : E3} (hx : x ∈ shellU) :
    fderivWithin ℝ (annularRadialFromUnit R L) shellU x =
      fderiv ℝ (annularRadialFromUnit R L) x := by
  have hdiff : DifferentiableOn ℝ (annularRadialFromUnit R L) shellU :=
    (contDiffOn_annularRadialFromUnit).differentiableOn
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  exact ((hdiff x hx).differentiableAt ((isOpen_sphericalShell 3 1 2).mem_nhds hx)).fderivWithin
    ((isOpen_sphericalShell 3 1 2).uniqueDiffWithinAt hx)

private lemma map_restrict_props_of_differentiableOn {U V : Set E3} (hU : IsOpen U) {f : E3 → E3}
    (hdiff : DifferentiableOn ℝ f U) (hinj : Set.InjOn f U) (hmaps : Set.MapsTo f U V)
    {c : ℝ} (hc_pos : 0 < c) (hc_bdd : ∀ x ∈ U, c ≤ |(fderiv ℝ f x).det|) :
    AEMeasurable f (volume.restrict U) ∧
    Measure.map f (volume.restrict U) ≤ (ENNReal.ofReal c)⁻¹ • volume.restrict V ∧
    (Measure.map f (volume.restrict U)).AbsolutelyContinuous (volume.restrict V) := by
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (μ := volume)
    hU hdiff hinj hmaps hc_pos hc_bdd
  exact ⟨hdiff.continuousOn.aemeasurable hU.measurableSet, hmap,
    Measure.absolutelyContinuous_of_le_smul hmap⟩

private lemma annularRadialToUnit_map_props {R L cΦ : ℝ} (hR : 0 < R) (hL : 1 < L)
    (hcΦ_pos : 0 < cΦ)
    (hcΦ_bdd : ∀ y ∈ shellA R L, cΦ ≤ |(fderiv ℝ (annularRadialToUnit R L) y).det|) :
    AEMeasurable (annularRadialToUnit R L) (volume.restrict (shellA R L)) ∧
    Measure.map (annularRadialToUnit R L) (volume.restrict (shellA R L)) ≤
      (ENNReal.ofReal cΦ)⁻¹ • volume.restrict shellU ∧
    (Measure.map (annularRadialToUnit R L) (volume.restrict (shellA R L))).AbsolutelyContinuous
      (volume.restrict shellU) :=
  map_restrict_props_of_differentiableOn (isOpen_sphericalShell 3 R (L * R))
    ((contDiffOn_annularRadialToUnit hR hL).differentiableOn
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
    (injOn_annularRadialToUnit hR hL) (mapsTo_annularRadialToUnit hR hL) hcΦ_pos hcΦ_bdd

private lemma annularRadialFromUnit_map_props {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    let cΨ : ℝ := (L - 1) * R ^ 3 / 4
    AEMeasurable (annularRadialFromUnit R L) (volume.restrict shellU) ∧
    Measure.map (annularRadialFromUnit R L) (volume.restrict shellU) ≤
      (ENNReal.ofReal cΨ)⁻¹ • volume.restrict (shellA R L) ∧
    (Measure.map (annularRadialFromUnit R L) (volume.restrict shellU)).AbsolutelyContinuous
      (volume.restrict (shellA R L)) := by
  intro cΨ
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  refine map_restrict_props_of_differentiableOn (isOpen_sphericalShell 3 1 2)
    ((contDiffOn_annularRadialFromUnit).differentiableOn
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
    (injOn_annularRadialFromUnit hR hL) (mapsTo_annularRadialFromUnit hR hL)
    (by dsimp only [cΨ]; positivity) fun x hx ↦ ?_
  rw [abs_of_pos (det_fderiv_annularRadialFromUnit_pos hR hL hx)]
  exact det_fderiv_annularRadialFromUnit_ge hR hL hx

private lemma setIntegral_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L) (g : E3 → ℝ) :
    ∫ x in shellU,
        (fderiv ℝ (annularRadialFromUnit R L) x).det * g (annularRadialFromUnit R L x) =
      ∫ y in shellA R L, g y := by
  have hdiff : DifferentiableOn ℝ (annularRadialFromUnit R L) shellU :=
    (contDiffOn_annularRadialFromUnit).differentiableOn
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  rw [← sphericalShell_image_annularRadialFromUnit hR hL,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_sphericalShell 3 1 2).measurableSet
      (fun x hx ↦ (hdiff x hx).hasFDerivWithinAt) (injOn_annularRadialFromUnit hR hL)]
  refine setIntegral_congr_fun (isOpen_sphericalShell 3 1 2).measurableSet fun x hx ↦ ?_
  rw [fderivWithin_annularRadialFromUnit_eq hx,
    abs_of_pos (det_fderiv_annularRadialFromUnit_pos hR hL hx), smul_eq_mul]

private lemma integrableOn_annularRadialFromUnit {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {g : E3 → ℝ} (hg : IntegrableOn g (shellA R L) volume) :
    IntegrableOn (fun x ↦ (fderiv ℝ (annularRadialFromUnit R L) x).det *
      g (annularRadialFromUnit R L x)) shellU volume := by
  rw [← sphericalShell_image_annularRadialFromUnit hR hL] at hg
  have hdiff : DifferentiableOn ℝ (annularRadialFromUnit R L) shellU :=
    (contDiffOn_annularRadialFromUnit).differentiableOn
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := annularRadialFromUnit R L)
    volume (isOpen_sphericalShell 3 1 2).measurableSet
    (fun x hx ↦ (hdiff x hx).hasFDerivWithinAt) (injOn_annularRadialFromUnit hR hL)] at hg
  exact hg.congr_fun (fun x hx ↦ by
    dsimp only [Function.comp_def]
    rw [fderivWithin_annularRadialFromUnit_eq hx,
      abs_of_pos (det_fderiv_annularRadialFromUnit_pos hR hL hx), smul_eq_mul])
    (isOpen_sphericalShell 3 1 2).measurableSet

private lemma det_fderiv_annularRadial_mul_eq_one {R L : ℝ} (hR : 0 < R) (hL : 1 < L)
    {y : E3} (hy : y ∈ shellA R L) :
    (fderiv ℝ (annularRadialToUnit R L) y).det *
      (fderiv ℝ (annularRadialFromUnit R L) (annularRadialToUnit R L y)).det = 1 := by
  have hy_mem := mem_sphericalShell.mp hy
  have hy_pos : 0 < ‖y‖ := hR.trans hy_mem.1
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hnum_ne : (L - 1) * R + (‖y‖ - R) ≠ 0 := by
    have : 0 < (L - 1) * R := mul_pos hL1 hR
    have : 0 < ‖y‖ - R := sub_pos.mpr hy_mem.1
    linarith
  rw [det_fderiv_annularRadialToUnit hR hL hy,
    det_fderiv_annularRadialFromUnit (mapsTo_annularRadialToUnit hR hL hy),
    norm_annularRadialToUnit hR hL hy]
  field_simp [hR.ne', hL1.ne', hy_pos.ne', hnum_ne]; ring

private lemma cΦ_annular_pos {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) :
    0 < 1 / ((L - 1) * L_max ^ 2 * R ^ 3) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  positivity

private lemma B₀_annular_nonneg {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) :
    0 ≤ (2 * (L_max + 3)) / ((L - 1) * R ^ 2) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  positivity

private lemma B₁_annular_nonneg {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) :
    0 ≤ (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  positivity

private lemma hcΦ_annular_le {R L L_max : ℝ} (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max)
    (y : E3) (hy : y ∈ (shellOpens R (L * R) : Set E3)) :
    1 / ((L - 1) * L_max ^ 2 * R ^ 3) ≤ |(fderiv ℝ (annularRadialToUnit R L) y).det| := by
  rw [abs_of_pos (det_fderiv_annularRadialToUnit_pos hR hL hy)]
  exact det_fderiv_annularRadialToUnit_ge hR hL hL_max hy

private abbrev annularPiolaOp {q R L L_max : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) :
    (Fin 3 → W1p0 volume (shellOpens 1 2) (ENNReal.ofReal q)) →L[ℝ]
      (Fin 3 → W1p0 volume (shellOpens R (L * R)) (ENNReal.ofReal q)) :=
  piolaPushforward (q := q) (V := shellOpens R (L * R)) (U := shellOpens 1 2)
    (annularRadialToUnit R L) (annularRadialFromUnit R L)
    (contDiffOn_annularRadialToUnit hR hL) (injOn_annularRadialToUnit hR hL)
    (mapsTo_annularRadialToUnit hR hL) contDiffOn_annularRadialFromUnit
    (mapsTo_annularRadialFromUnit hR hL) (leftInvOn_annularRadialFromUnit hR hL)
    (fun _ hy ↦ norm_fderiv_annularRadialToUnit_le hR hL hL_max hy)
    (cΦ_annular_pos hR hL hL_max)
    (hcΦ_annular_le hR hL hL_max)
    (B₀_annular_nonneg hR hL hL_max)
    (B₁_annular_nonneg hR hL hL_max)
    (fun _ hy i j ↦ piolaMatrix_annularRadial_bounds hR hL hL_max hy i j)

private lemma annularPiolaOp_value_ae {q R L L_max : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max)
    (u : Fin 3 → W1p0 volume (shellOpens 1 2) (ENNReal.ofReal q)) (i : Fin 3) :
    ∀ᵐ y ∂volume.restrict (shellA R L),
      W1p.value (annularPiolaOp (q := q) hR hL hL_max u i :
        W1p volume (shellOpens R (L * R)) (ENNReal.ofReal q)) y =
        ∑ j : Fin 3,
          piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
            W1p.value (u j : W1p volume (shellOpens 1 2) (ENNReal.ofReal q))
              (annularRadialToUnit R L y) :=
  piolaPushforward_value_ae (annularRadialToUnit R L) (annularRadialFromUnit R L)
    _ _ _ _ _ _ _ _ _ _ _ _ u i

private lemma annularPiolaOp_div_ae {q R L L_max : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max)
    (u : Fin 3 → W1p0 volume (shellOpens 1 2) (ENNReal.ofReal q)) :
    ∀ᵐ y ∂volume.restrict (shellA R L),
      ∑ i : Fin 3, W1p.gradient (annularPiolaOp (q := q) hR hL hL_max u i :
        W1p volume (shellOpens R (L * R)) (ENNReal.ofReal q)) y i =
        (fderiv ℝ (annularRadialToUnit R L) y).det *
          ∑ j : Fin 3, W1p.gradient (u j : W1p volume (shellOpens 1 2) (ENNReal.ofReal q))
            (annularRadialToUnit R L y) j :=
  piolaPushforward_div_ae _ _ _ _ _ _ _ _ (leftInvOn_annularRadialToUnit hR hL) _ _ _
    (fun _ hy ↦ det_fderiv_annularRadialToUnit_pos hR hL hy) _ _ _ u

private lemma annularPiolaOp_grad_eLpNorm_le {q R L L_max : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max)
    (u : Fin 3 → W1p0 volume (shellOpens 1 2) (ENNReal.ofReal q)) :
    let LΦ : ℝ := (4 * L_max) / ((L - 1) * R)
    let CΨ : ℝ := (L - 1) * L_max ^ 2 * R ^ 3
    let B₀ : ℝ := (2 * (L_max + 3)) / ((L - 1) * R ^ 2)
    let B₁ : ℝ := (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3)
    (eLpNorm (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦
        W1p.gradient (annularPiolaOp (q := q) hR hL hL_max u i :
          W1p volume (shellOpens R (L * R)) (ENNReal.ofReal q)) y))
        (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal ≤
      9 * CΨ ^ (1 / q) *
        (B₀ * LΦ * (∑ j : Fin 3,
            ‖W1p.gradient (u j : W1p volume (shellOpens 1 2) (ENNReal.ofReal q))‖) +
         B₁ * (∑ j : Fin 3,
            ‖W1p.value (u j : W1p volume (shellOpens 1 2) (ENNReal.ofReal q))‖)) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := (zero_lt_one.trans hL).trans_le hL_max
  exact piolaPushforward_grad_eLpNorm_le hq.le _ _ _ _ _ _ _ _
    (by positivity) _ (by positivity) _
    (fun _ hy ↦ det_fderiv_annularRadialToUnit_pos hR hL hy) (by positivity)
    (fun _ hx ↦ det_fderiv_annularRadialFromUnit_le hR hL hL_max hx) _ _ _ u

end RadialMeasureHelpers

/-! ### $L^q$ coordinate bounds and Jacobian-weighted pullback operator -/

section LpNormAndPullbackHelpers

private lemma sum_row_re_sq_le_frob_sq (M : Mat3C) (i : Fin 3) :
    ∑ j : Fin 3, ‖(M (i, j)).re‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ j : Fin 3, ‖(M (i, j)).re‖ ^ 2
      ≤ ∑ j : Fin 3, ‖M (i, j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2
    _ = ∑ ij ∈ Finset.univ.image (fun j : Fin 3 ↦ (i, j)), ‖M ij‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    _ ≤ ∑ ij : Fin 3 × Fin 3, ‖M ij‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma eLpNorm_real_coord_le {μ : Measure E3} {p : ℝ≥0∞} {f : E3 → ℝ} {g : E3 → Vec3C}
    (hf : AEStronglyMeasurable f μ) (j : Fin 3) (hfg : f =ᵐ[μ] fun x ↦ (g x j).re) :
    eLpNorm f p μ ≤ eLpNorm g p μ := by
  refine eLpNorm_mono_ae hf ?_
  filter_upwards [hfg] with x hx
  rw [hx, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le _ j)

private lemma eLpNorm_grad_row_re_le {μ : Measure E3} {p : ℝ≥0∞} {g : E3 → E3} {DG : E3 → Mat3C}
    (hg : AEStronglyMeasurable g μ) (j : Fin 3)
    (hrow : g =ᵐ[μ] fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (DG x (j, k)).re) :
    eLpNorm g p μ ≤ eLpNorm DG p μ := by
  refine eLpNorm_mono_ae hg ?_
  filter_upwards [hrow] with x hx
  rw [hx]; refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2]; exact sum_row_re_sq_le_frob_sq (DG x) j

private lemma integral_norm_rpow_eq_eLpNorm_toReal_rpow {E : Type} [NormedAddCommGroup E]
    {μ : Measure E3} {q : ℝ} (hq0 : 0 < q) {f : E3 → E} (hf : MemLp f (ENNReal.ofReal q) μ) :
    ∫ x, ‖f x‖ ^ q ∂μ = (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q := by
  have he := hf.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq0.le] at he
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
    inv_mul_cancel₀ hq0.ne', Real.rpow_one]

private lemma integral_norm_rpow_eq_norm_rpow_ofReal {μ : Measure E3} {q : ℝ} (hq0 : 0 < q)
    (g : Lp ℝ (ENNReal.ofReal q) μ) :
    ∫ x, ‖(g : E3 → ℝ) x‖ ^ q ∂μ = ‖g‖ ^ q := by
  rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hq0 (Lp.memLp g), Lp.norm_def]

private def pullDetFromUnitFun (R L : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  (fderiv ℝ (annularRadialFromUnit R L) x).det * f (annularRadialFromUnit R L x)

private lemma memLp_pullDetFromUnitFun {q R L CΨ : ℝ}
    (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (shellA R L))) :
    MemLp (pullDetFromUnitFun R L f) (ENNReal.ofReal q) (volume.restrict shellU) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hU_open : IsOpen shellU := isOpen_sphericalShell 3 1 2
  let cΨ : ℝ := (L - 1) * R ^ 3 / 4
  have hcΨ_pos : 0 < cΨ := by dsimp only [cΨ]; positivity
  obtain ⟨hmΨ, hmapΨ, hacΨ⟩ := annularRadialFromUnit_map_props hR hL
  have hdet_meas : AEStronglyMeasurable
      (fun x ↦ (fderiv ℝ (annularRadialFromUnit R L) x).det) (volume.restrict shellU) := by
    have hcont : ContinuousOn (fun x ↦ ((L - 1) * R) *
        ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2) shellU := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.pow ?_ 2)
      refine ContinuousOn.div ?_ continuous_norm.continuousOn fun x hx ↦ ?_
      · fun_prop
      · exact (zero_lt_one.trans (mem_sphericalShell.mp hx).1).ne'
    exact (hcont.congr fun x hx ↦ det_fderiv_annularRadialFromUnit hx).aestronglyMeasurable
      hU_open.measurableSet
  have hfΨ_meas : AEStronglyMeasurable (fun x ↦ (f : E3 → ℝ) (annularRadialFromUnit R L x))
      (volume.restrict shellU) :=
    (Lp.aestronglyMeasurable f).comp_aemeasurable_of_map_absolutelyContinuous hmΨ hacΨ
  have hfΨ_mem : MemLp (fun x ↦ (f : E3 → ℝ) (annularRadialFromUnit R L x))
      (ENNReal.ofReal q) (volume.restrict shellU) :=
    (eLpNorm_comp_le_of_map_le_smul (g := (f : E3 → ℝ)) hmΨ hmapΨ (ENNReal.ofReal q)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hcΨ_pos).ne')) (Lp.eLpNorm_lt_top f))
  refine MemLp.of_le (hfΨ_mem.const_mul CΨ) (hdet_meas.mul hfΨ_meas) ?_
  filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hx
  dsimp only [pullDetFromUnitFun]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (det_fderiv_annularRadialFromUnit_pos hR hL hx), abs_of_pos hCΨ_pos]
  exact mul_le_mul_of_nonneg_right (hdetΨ_le x hx) (abs_nonneg _)

private lemma norm_toLp_pullDetFromUnitFun_le {q R L CΨ : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (shellA R L))) :
    ‖(memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).toLp (pullDetFromUnitFun R L f)‖ ≤
      CΨ ^ (1 - 1 / q) * ‖f‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hU_open : IsOpen shellU := isOpen_sphericalShell 3 1 2
  have hmem := memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f
  let fn : E3 → ℝ := (f : E3 → ℝ)
  have hcov : ∫ x in shellU,
      (fderiv ℝ (annularRadialFromUnit R L) x).det * |fn (annularRadialFromUnit R L x)| ^ q =
      ∫ y in shellA R L, |fn y| ^ q :=
    setIntegral_annularRadialFromUnit hR hL (fun y ↦ |fn y| ^ q)
  have hint_le : ∫ x in shellU, ‖(hmem.toLp (pullDetFromUnitFun R L f) : E3 → ℝ) x‖ ^ q ≤
      CΨ ^ (q - 1) * ∫ y in shellA R L, ‖fn y‖ ^ q := by
    have hrhs : ∫ y in shellA R L, ‖fn y‖ ^ q = ∫ y in shellA R L, |fn y| ^ q :=
      setIntegral_congr_fun (isOpen_sphericalShell 3 R (L * R)).measurableSet fun y _ ↦ by
        rw [Real.norm_eq_abs]
    have hintA : IntegrableOn (fun y ↦ |fn y| ^ q) (shellA R L) volume := by
      have h1 := (Lp.memLp f).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      exact h1.congr (ae_of_all _ fun y ↦ by simp [fn, Real.norm_eq_abs])
    have hintL : IntegrableOn (fun x ↦ ‖pullDetFromUnitFun R L f x‖ ^ q) shellU volume := by
      have h1 := hmem.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq0.le] at h1
    have hlhs : ∫ x in shellU, ‖(hmem.toLp (pullDetFromUnitFun R L f) : E3 → ℝ) x‖ ^ q =
        ∫ x in shellU, ‖pullDetFromUnitFun R L f x‖ ^ q :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hlhs, hrhs, ← hcov, ← integral_const_mul]
    refine setIntegral_mono_on hintL
      ((integrableOn_annularRadialFromUnit hR hL hintA).const_mul (CΨ ^ (q - 1)))
      hU_open.measurableSet fun x hx ↦ ?_
    have hdet_pos := det_fderiv_annularRadialFromUnit_pos hR hL hx
    dsimp only [pullDetFromUnitFun, fn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hdet_pos,
      Real.mul_rpow hdet_pos.le (abs_nonneg _)]
    have hpow_le : (fderiv ℝ (annularRadialFromUnit R L) x).det ^ q ≤
        CΨ ^ (q - 1) * (fderiv ℝ (annularRadialFromUnit R L) x).det := by
      calc (fderiv ℝ (annularRadialFromUnit R L) x).det ^ q
          = (fderiv ℝ (annularRadialFromUnit R L) x).det ^ (q - 1 + 1) := by ring_nf
        _ = (fderiv ℝ (annularRadialFromUnit R L) x).det ^ (q - 1) *
              (fderiv ℝ (annularRadialFromUnit R L) x).det :=
            Real.rpow_add_one hdet_pos.ne' _
        _ ≤ CΨ ^ (q - 1) * (fderiv ℝ (annularRadialFromUnit R L) x).det :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hdet_pos.le (hdetΨ_le x hx) (sub_nonneg.mpr hq.le))
              hdet_pos.le
    calc (fderiv ℝ (annularRadialFromUnit R L) x).det ^ q * |fn (annularRadialFromUnit R L x)| ^ q
        ≤ (CΨ ^ (q - 1) * (fderiv ℝ (annularRadialFromUnit R L) x).det) *
            |fn (annularRadialFromUnit R L x)| ^ q :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (abs_nonneg _) _)
      _ = CΨ ^ (q - 1) * ((fderiv ℝ (annularRadialFromUnit R L) x).det *
            |fn (annularRadialFromUnit R L x)| ^ q) := by ring
  let gLp : Lp ℝ (ENNReal.ofReal q) (volume.restrict shellU) :=
    hmem.toLp (pullDetFromUnitFun R L f)
  have hint_le' : ‖gLp‖ ^ q ≤ CΨ ^ (q - 1) * ‖f‖ ^ q := by
    rw [← integral_norm_rpow_eq_norm_rpow_ofReal hq0 gLp,
      ← integral_norm_rpow_eq_norm_rpow_ofReal hq0 f]
    exact hint_le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg gLp) q) hint_le'
    (one_div_nonneg.mpr hq0.le)
  rw [← Real.rpow_mul (norm_nonneg gLp), mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hCΨ_pos.le _) (Real.rpow_nonneg (norm_nonneg f) _),
    ← Real.rpow_mul hCΨ_pos.le, ← Real.rpow_mul (norm_nonneg f),
    mul_one_div_cancel hq0.ne', Real.rpow_one] at hrpow
  have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by field_simp [hq0.ne']
  rw [hexp] at hrpow
  exact hrpow

private def pullDetFromUnitLp {q R L CΨ : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ) :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (shellA R L)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict shellU) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).toLp (pullDetFromUnitFun R L f)
      map_add' := fun f g ↦ by
        obtain ⟨hmΨ, _, hacΨ⟩ := annularRadialFromUnit_map_props hR hL
        apply Lp.ext
        filter_upwards [(memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).toLp _)
            ((memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le g).toLp _),
          (memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).coeFn_toLp,
          (memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le g).coeFn_toLp,
          ae_comp_of_map_absolutelyContinuous hmΨ hacΨ (Lp.coeFn_add f g)]
          with x h1 h2 h3 h4 h5
        dsimp only [pullDetFromUnitFun] at h1 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        obtain ⟨hmΨ, _, hacΨ⟩ := annularRadialFromUnit_map_props hR hL
        apply Lp.ext
        filter_upwards [(memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).toLp _),
          (memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).coeFn_toLp,
          ae_comp_of_map_absolutelyContinuous hmΨ hacΨ (Lp.coeFn_smul c f)]
          with x h1 h2 h3 h4
        dsimp only [pullDetFromUnitFun] at h1 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    (CΨ ^ (1 - 1 / q)) (norm_toLp_pullDetFromUnitFun_le hq hR hL hCΨ_pos hdetΨ_le)

private lemma pullDetFromUnitLp_norm_le {q R L CΨ : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (shellA R L))) :
    ‖pullDetFromUnitLp hq hR hL hCΨ_pos hdetΨ_le f‖ ≤ CΨ ^ (1 - 1 / q) * ‖f‖ := by
  dsimp only [pullDetFromUnitLp]
  exact ((LinearMap.mkContinuous _ (CΨ ^ (1 - 1 / q)) _).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg f))

private lemma pullDetFromUnitLp_apply_ae {q R L CΨ : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (shellA R L))) :
    (pullDetFromUnitLp hq hR hL hCΨ_pos hdetΨ_le f : E3 → ℝ) =ᵐ[volume.restrict shellU]
      fun x ↦ (fderiv ℝ (annularRadialFromUnit R L) x).det *
        (f : E3 → ℝ) (annularRadialFromUnit R L x) :=
  (memLp_pullDetFromUnitFun hR hL hCΨ_pos hdetΨ_le f).coeFn_toLp

end LpNormAndPullbackHelpers

/-! ### Smooth Compactly Supported Annular Bogovskii Solver -/

section AnnularBogovskiiSmooth

private lemma contDiff_of_open_cover {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {U V : Set E3} (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x, x ∈ U ∨ x ∈ V)
    (hfU : ContDiffOn ℝ ∞ f U) (hfV : ContDiffOn ℝ ∞ f V) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (hUV x).elim
    (fun hx ↦ hfU.contDiffAt (hU.mem_nhds hx)) (fun hx ↦ hfV.contDiffAt (hV.mem_nhds hx))

private lemma hasCompactSupport_and_tsupport_subset {F : Type*} [Zero F]
    {f : E3 → F} {K : Set E3} (hK : IsCompact K) (hf_zero : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ K := by
  classical
  have hsub : tsupport f ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hf_zero x hxK)) hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport f).trans hsub), hsub⟩

private def smoothTestToW1p0 (Ω : Opens E3) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {g : E3 → ℝ} (hg : IsSmoothCompactSupportedOn (Ω : Set E3) g) :
    W1p0 volume Ω (ENNReal.ofReal q) :=
  ⟨W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal q) ⟨g, hg.2.1, hg.1, hg.2.2⟩,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩

private lemma w1p0_eq_of_value_ae (Ω : Opens E3) (p : ENNReal) [Fact (1 ≤ p)]
    {u v : W1p0 volume Ω p}
    (h : (W1p.value (u : W1p volume Ω p) : E3 → ℝ) =ᵐ[volume.restrict (Ω : Set E3)]
      (W1p.value (v : W1p volume Ω p) : E3 → ℝ)) :
    u = v :=
  Subtype.ext (W1p.ext_value (Lp.ext h))

private lemma value_smoothTestToW1p0_ae (Ω : Opens E3) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] {g : E3 → ℝ}
    (hg : IsSmoothCompactSupportedOn (Ω : Set E3) g) :
    (W1p.value (smoothTestToW1p0 Ω (q := q) hg : W1p volume Ω (ENNReal.ofReal q)) : E3 → ℝ)
      =ᵐ[volume.restrict (Ω : Set E3)] g := by
  rw [smoothTestToW1p0, W1p.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal q) ⟨g, hg.2.1, hg.1, hg.2.2⟩

private lemma gradient_smoothTestToW1p0_ae (Ω : Opens E3) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] {g : E3 → ℝ}
    (hg : IsSmoothCompactSupportedOn (Ω : Set E3) g) :
    (W1p.gradient (smoothTestToW1p0 Ω (q := q) hg :
        W1p volume Ω (ENNReal.ofReal q)) : E3 → E3)
      =ᵐ[volume.restrict (Ω : Set E3)] _root_.gradient g := by
  rw [smoothTestToW1p0, W1p.gradient_ofTestFunctionₗ]
  exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) (ENNReal.ofReal q)
    ⟨g, hg.2.1, hg.1, hg.2.2⟩

private def smoothAnnularPullRef (R L : ℝ) (f : E3 → ℝ) (x : E3) : ℂ := by
  classical
  exact if x ∈ shellU then
    (((fderiv ℝ (annularRadialFromUnit R L) x).det * f (annularRadialFromUnit R L x) : ℝ) : ℂ)
  else 0

private lemma smoothAnnularPullRef_props {R L : ℝ} (hR : 0 < R) (hL : 1 < L) {f : E3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) :
    ContDiff ℝ ∞ (smoothAnnularPullRef R L f) ∧
    HasCompactSupport (smoothAnnularPullRef R L f) ∧
    tsupport (smoothAnnularPullRef R L f) ⊆ shellU ∧
    IsSmoothCompactSupportedOn shellU (fun x ↦ (smoothAnnularPullRef R L f x).re) ∧
    IsSmoothCompactSupportedOn shellU (fun x ↦ (smoothAnnularPullRef R L f x).im) ∧
    IsZeroMeanOn shellU (smoothAnnularPullRef R L f) := by
  classical
  have hmem_iff : ∀ x, smoothAnnularPullRef R L f x =
      if x ∈ shellU then
        (((fderiv ℝ (annularRadialFromUnit R L) x).det * f (annularRadialFromUnit R L x) : ℝ) : ℂ)
      else 0 := fun x ↦ by dsimp only [smoothAnnularPullRef]
  let KU : Set E3 := annularRadialToUnit R L '' tsupport f
  have hKU_comp : IsCompact KU := hf_supp.isCompact.image_of_continuousOn
    ((contDiffOn_annularRadialToUnit hR hL).continuousOn.mono hf_tsupp)
  have hKU_sub : KU ⊆ shellU :=
    image_subset_iff.mpr fun y hy ↦ mapsTo_annularRadialToUnit hR hL (hf_tsupp hy)
  have hzero_out : ∀ x ∉ KU, smoothAnnularPullRef R L f x = 0 := by
    intro x hxKU; rw [hmem_iff]
    by_cases hxU : x ∈ shellU
    · have hy_not : annularRadialFromUnit R L x ∉ tsupport f := fun hy ↦
        hxKU ⟨annularRadialFromUnit R L x, hy, leftInvOn_annularRadialToUnit hR hL hxU⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxU h),
        image_eq_zero_of_notMem_tsupport hy_not, mul_zero, Complex.ofReal_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hxU
  have hcd_U : ContDiffOn ℝ ∞ (smoothAnnularPullRef R L f) shellU := by
    have hnorm_cd : ContDiffOn ℝ ∞ (fun x : E3 ↦ ‖x‖) shellU :=
      contDiffOn_id.norm ℝ fun x hx ↦
        norm_ne_zero_iff.mp (zero_lt_one.trans (mem_sphericalShell.mp hx).1).ne'
    have hcd_expr : ContDiffOn ℝ ∞ (fun x : E3 ↦
        (((((L - 1) * R) * ((R + (L - 1) * R * (‖x‖ - 1)) / ‖x‖) ^ 2) *
          f (annularRadialFromUnit R L x) : ℝ) : ℂ)) shellU := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.mul ?_
        (hf_cd.comp_contDiffOn contDiffOn_annularRadialFromUnit))
      refine ContDiffOn.mul contDiffOn_const (ContDiffOn.pow ?_ 2)
      refine ContDiffOn.div ?_ hnorm_cd fun x hx ↦
        (zero_lt_one.trans (mem_sphericalShell.mp hx).1).ne'
      exact contDiffOn_const.add (contDiffOn_const.mul (hnorm_cd.sub contDiffOn_const))
    refine hcd_expr.congr fun x hx ↦ ?_
    rw [hmem_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      det_fderiv_annularRadialFromUnit hx]
  have hcd : ContDiff ℝ ∞ (smoothAnnularPullRef R L f) :=
    contDiff_of_open_cover (isOpen_sphericalShell 3 1 2) hKU_comp.isClosed.isOpen_compl
      (fun x ↦ if hx : x ∈ KU then Or.inl (hKU_sub hx) else Or.inr hx)
      hcd_U (contDiffOn_const.congr fun x hx ↦ hzero_out x hx)
  obtain ⟨hsupp, htsupp_KU⟩ := hasCompactSupport_and_tsupport_subset hKU_comp hzero_out
  have htsupp : tsupport (smoothAnnularPullRef R L f) ⊆ shellU := htsupp_KU.trans hKU_sub
  have him_zero : (fun x ↦ (smoothAnnularPullRef R L f x).im) = fun _ ↦ (0 : ℝ) := by
    ext x; rw [hmem_iff]; split_ifs <;> simp
  have hmean : IsZeroMeanOn shellU (smoothAnnularPullRef R L f) := by
    rw [isZeroMeanOn_iff]
    refine ⟨(hcd.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 2)).mono_set
      ((sphericalShell_subset_ball 3 1 2).trans Metric.ball_subset_closedBall), ?_⟩
    have h1 : ∫ x in shellU, smoothAnnularPullRef R L f x =
        ∫ x in shellU,
          (((fderiv ℝ (annularRadialFromUnit R L) x).det *
            f (annularRadialFromUnit R L x) : ℝ) : ℂ) :=
      setIntegral_congr_fun (isOpen_sphericalShell 3 1 2).measurableSet fun x hx ↦ by
        rw [hmem_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    have h2 : ∫ x in shellU,
        (((fderiv ℝ (annularRadialFromUnit R L) x).det *
          f (annularRadialFromUnit R L x) : ℝ) : ℂ) =
        ((∫ x in shellU,
          (fderiv ℝ (annularRadialFromUnit R L) x).det *
            f (annularRadialFromUnit R L x) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [h1, h2, setIntegral_annularRadialFromUnit hR hL f, hf_mean, Complex.ofReal_zero]
  refine ⟨hcd, hsupp, htsupp, ⟨hsupp.comp_left Complex.reCLM.map_zero,
    Complex.reCLM.contDiff.comp hcd,
    (tsupport_comp_subset Complex.reCLM.map_zero _).trans htsupp⟩,
    ?_, hmean⟩
  rw [him_zero]; exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

private def smoothAnnularPushVec (dU : AnnularStarCover 1 2) (R L : ℝ)
    (f : E3 → ℝ) (y : E3) : E3 := by
  classical
  exact if y ∈ shellA R L then
    WithLp.toLp 2 fun i : Fin 3 ↦
      ∑ j : Fin 3,
        piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
          (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) (annularRadialToUnit R L y) j).re
  else 0

private lemma smoothAnnularPushVec_regularity (dU : AnnularStarCover 1 2) {R L : ℝ} (hR : 0 < R)
    (hL : 1 < L) {f : E3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) :
    ContDiff ℝ ∞ (smoothAnnularPushVec dU R L f) ∧
    HasCompactSupport (smoothAnnularPushVec dU R L f) ∧
    tsupport (smoothAnnularPushVec dU R L f) ⊆ shellA R L ∧
    (∀ i : Fin 3, IsSmoothCompactSupportedOn (shellA R L)
      (fun y ↦ smoothAnnularPushVec dU R L f y i)) := by
  classical
  have hmem_iff : ∀ y, smoothAnnularPushVec dU R L f y =
      if y ∈ shellA R L then
        WithLp.toLp 2 fun i : Fin 3 ↦
          ∑ j : Fin 3,
            piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
              (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) (annularRadialToUnit R L y) j).re
      else 0 := fun y ↦ by dsimp only [smoothAnnularPushVec]
  obtain ⟨_, _, _, hh_re, hh_im, _⟩ :=
    smoothAnnularPullRef_props hR hL hf_cd hf_supp hf_tsupp hf_mean
  let u_ref := dU.bogovskiiAnnCl (smoothAnnularPullRef R L f)
  have hu_test := isSmoothCompactVec3TestOn_iff.mp
    (dU.isSmoothCompactVec3TestOn_bogovskiiAnnCl hh_re hh_im)
  let Ku : Set E3 := ⋃ j : Fin 3, tsupport (fun x ↦ u_ref x j)
  have hKu_comp : IsCompact Ku := isCompact_iUnion fun j ↦
    (hasCompactSupport_of_isSmoothCompactComplexTestOn (hu_test j)).isCompact
  have hKu_sub : Ku ⊆ shellU := iUnion_subset fun j ↦
    PaperLib.Analysis.StokesOseenExterior.tsupport_subset_of_isSmoothCompactComplexTestOn
      (hu_test j)
  let KA : Set E3 := annularRadialFromUnit R L '' Ku
  have hKA_comp : IsCompact KA := hKu_comp.image_of_continuousOn
    (contDiffOn_annularRadialFromUnit.continuousOn.mono hKu_sub)
  have hKA_sub : KA ⊆ shellA R L :=
    image_subset_iff.mpr fun x hx ↦ mapsTo_annularRadialFromUnit hR hL (hKu_sub hx)
  have hzero_out : ∀ y ∉ KA, smoothAnnularPushVec dU R L f y = 0 := by
    intro y hyKA; rw [hmem_iff]
    by_cases hyA : y ∈ shellA R L
    · have hΦ_not : annularRadialToUnit R L y ∉ Ku := fun hx ↦
        hyKA ⟨annularRadialToUnit R L y, hx, leftInvOn_annularRadialFromUnit hR hL hyA⟩
      have hu0 : ∀ j : Fin 3, u_ref (annularRadialToUnit R L y) j = 0 := fun j ↦
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ u_ref x j) fun hj ↦
          hΦ_not (mem_iUnion.mpr ⟨j, hj⟩)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyA h)]; ext i
      simp only [u_ref, hu0, WithLp.ofLp_zero, Pi.zero_apply,
        Complex.zero_re, mul_zero, Finset.sum_const_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hyA
  have hcd_A : ContDiffOn ℝ ∞ (smoothAnnularPushVec dU R L f) (shellA R L) := by
    have htoLp_cd : ContDiff ℝ ∞ (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff
    have hcd_expr : ContDiffOn ℝ ∞ (fun y : E3 ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        ∑ j : Fin 3, piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
          (u_ref (annularRadialToUnit R L y) j).re) (shellA R L) := by
      refine htoLp_cd.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦
        ContDiffOn.sum fun j _ ↦ ContDiffOn.mul ?_ ?_)
      · exact contDiffOn_piolaMatrix (U := shellOpens 1 2) (V := shellOpens R (L * R))
          (contDiffOn_annularRadialToUnit hR hL)
          (mapsTo_annularRadialToUnit hR hL) contDiffOn_annularRadialFromUnit i j
      · exact ((isSmoothCompactComplexTestOn_iff.mp (hu_test j)).1.2.1).comp_contDiffOn
          (contDiffOn_annularRadialToUnit hR hL)
    exact hcd_expr.congr fun y hy ↦ by rw [hmem_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  have hw_cd : ContDiff ℝ ∞ (smoothAnnularPushVec dU R L f) :=
    contDiff_of_open_cover (isOpen_sphericalShell 3 R (L * R)) hKA_comp.isClosed.isOpen_compl
      (fun y ↦ if hy : y ∈ KA then Or.inl (hKA_sub hy) else Or.inr hy)
      hcd_A (contDiffOn_const.congr fun y hy ↦ hzero_out y hy)
  obtain ⟨hw_supp, hw_tsupp_KA⟩ := hasCompactSupport_and_tsupport_subset hKA_comp hzero_out
  have hw_tsupp : tsupport (smoothAnnularPushVec dU R L f) ⊆ shellA R L :=
    hw_tsupp_KA.trans hKA_sub
  refine ⟨hw_cd, hw_supp, hw_tsupp, fun i ↦ ?_⟩
  let prI : E3 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  have hcoord : (fun y ↦ smoothAnnularPushVec dU R L f y i) =
      prI ∘ smoothAnnularPushVec dU R L f := rfl
  rw [hcoord]
  exact ⟨hw_supp.comp_left prI.map_zero, prI.contDiff.comp hw_cd,
    (tsupport_comp_subset prI.map_zero _).trans hw_tsupp⟩

private lemma bogovskiiAnnCl_re_isSmoothCompactSupportedOn (dU : AnnularStarCover 1 2)
    {R L : ℝ} (hR : 0 < R) (hL : 1 < L) {f : E3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) (j : Fin 3) :
    IsSmoothCompactSupportedOn (shellOpens 1 2 : Set E3)
      (fun x ↦ (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) x j).re) := by
  obtain ⟨_, _, _, hh_re, hh_im, _⟩ :=
    smoothAnnularPullRef_props hR hL hf_cd hf_supp hf_tsupp hf_mean
  have hu_test := isSmoothCompactVec3TestOn_iff.mp
    (dU.isSmoothCompactVec3TestOn_bogovskiiAnnCl hh_re hh_im)
  exact (isSmoothCompactComplexTestOn_iff.mp (hu_test j)).1

private lemma smoothAnnularPushVec_coord_isSmoothCompactSupportedOn
    (dU : AnnularStarCover 1 2) {R L : ℝ} (hR : 0 < R) (hL : 1 < L) {f : E3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) (i : Fin 3) :
    IsSmoothCompactSupportedOn (shellOpens R (L * R) : Set E3)
      (fun y ↦ smoothAnnularPushVec dU R L f y i) :=
  (smoothAnnularPushVec_regularity dU hR hL hf_cd hf_supp hf_tsupp hf_mean).2.2.2 i

private lemma smoothAnnularPushVec_apply_of_mem (dU : AnnularStarCover 1 2) {R L : ℝ}
    (f : E3 → ℝ) {y : E3} (hy : y ∈ shellA R L) (i : Fin 3) :
    smoothAnnularPushVec dU R L f y i =
      ∑ j : Fin 3,
        piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
          (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) (annularRadialToUnit R L y) j).re := by
  classical
  dsimp only [smoothAnnularPushVec]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

private lemma piolaPushforward_eq_of_ae {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {U V : Opens E3}
    (Φ Ψ : E3 → E3)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V) (hΨΦ : LeftInvOn Ψ Φ V)
    {LΦ : ℝ} (hLΦ : ∀ y ∈ (V : Set E3), ‖fderiv ℝ Φ y‖ ≤ LΦ)
    {cΦ : ℝ} (hcΦ_pos : 0 < cΦ) (hcΦ : ∀ y ∈ (V : Set E3), cΦ ≤ |(fderiv ℝ Φ y).det|)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hM_bdd : ∀ y ∈ (V : Set E3), ∀ i j : Fin 3,
      |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q))
    (v : W1p0 volume V (ENNReal.ofReal q))
    (g : Fin 3 → E3 → ℝ) (h : E3 → ℝ) (i : Fin 3)
    (hmΦ : AEMeasurable Φ (volume.restrict (V : Set E3)))
    (hacΦ : (Measure.map Φ (volume.restrict (V : Set E3))).AbsolutelyContinuous
      (volume.restrict (U : Set E3)))
    (hu : ∀ j : Fin 3, (W1p.value (u j : W1p volume U (ENNReal.ofReal q)) : E3 → ℝ)
      =ᵐ[volume.restrict (U : Set E3)] g j)
    (hv : (W1p.value (v : W1p volume V (ENNReal.ofReal q)) : E3 → ℝ)
      =ᵐ[volume.restrict (V : Set E3)] h)
    (hpt : ∀ y ∈ (V : Set E3), h y = ∑ j : Fin 3, piolaMatrix Φ Ψ y i j * g j (Φ y)) :
    piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
      hB₀ hB₁ hM_bdd u i = v := by
  refine w1p0_eq_of_value_ae V (ENNReal.ofReal q) ?_
  have hu_ae : ∀ j : Fin 3, ∀ᵐ z ∂volume.restrict (V : Set E3),
      (W1p.value (u j : W1p volume U (ENNReal.ofReal q)) : E3 → ℝ) (Φ z) = g j (Φ z) :=
    fun j ↦ ae_comp_of_map_absolutelyContinuous hmΦ hacΦ (hu j)
  filter_upwards [piolaPushforward_value_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ
      hLΦ hcΦ_pos hcΦ hB₀ hB₁ hM_bdd u i,
    eventually_all.mpr hu_ae, hv, ae_restrict_mem V.isOpen.measurableSet] with z h1 h2 h3 hz
  calc (W1p.value (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
          hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q)) : E3 → ℝ) z
      = ∑ j : Fin 3, piolaMatrix Φ Ψ z i j *
          W1p.value (u j : W1p volume U (ENNReal.ofReal q)) (Φ z) := h1
    _ = ∑ j : Fin 3, piolaMatrix Φ Ψ z i j * g j (Φ z) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]
    _ = h z := (hpt z hz).symm
    _ = (W1p.value (v : W1p volume V (ENNReal.ofReal q)) : E3 → ℝ) z := h3.symm

private lemma annularRadialToUnit_aemeasurable {R L : ℝ} (hR : 0 < R) (hL : 1 < L) :
    AEMeasurable (annularRadialToUnit R L) (volume.restrict (shellA R L)) :=
  ((contDiffOn_annularRadialToUnit hR hL).differentiableOn
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).continuousOn.aemeasurable
    (isOpen_sphericalShell 3 R (L * R)).measurableSet

private lemma annularRadialToUnit_absolutelyContinuous {R L L_max : ℝ}
    (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) :
    (Measure.map (annularRadialToUnit R L) (volume.restrict (shellA R L))).AbsolutelyContinuous
      (volume.restrict shellU) :=
  Measure.absolutelyContinuous_of_le_smul
    (map_restrict_le_smul_restrict_of_differentiableOn (μ := volume)
      (isOpen_sphericalShell 3 R (L * R))
      ((contDiffOn_annularRadialToUnit hR hL).differentiableOn
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
      (injOn_annularRadialToUnit hR hL) (mapsTo_annularRadialToUnit hR hL)
      (cΦ_annular_pos hR hL hL_max) (hcΦ_annular_le hR hL hL_max))

private lemma annularPiolaOp_eq_of_ae {q R L L_max : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max)
    (u : Fin 3 → W1p0 volume (shellOpens 1 2) (ENNReal.ofReal q))
    (v : W1p0 volume (shellOpens R (L * R)) (ENNReal.ofReal q))
    (g : Fin 3 → E3 → ℝ) (h : E3 → ℝ) (i : Fin 3)
    (hu : ∀ j : Fin 3, (W1p.value (u j : W1p volume (shellOpens 1 2) (ENNReal.ofReal q)) :
      E3 → ℝ) =ᵐ[volume.restrict (shellOpens 1 2 : Set E3)] g j)
    (hv : (W1p.value (v : W1p volume (shellOpens R (L * R)) (ENNReal.ofReal q)) : E3 → ℝ)
      =ᵐ[volume.restrict (shellOpens R (L * R) : Set E3)] h)
    (hpt : ∀ y ∈ (shellOpens R (L * R) : Set E3), h y = ∑ j : Fin 3,
      piolaMatrix (annularRadialToUnit R L) (annularRadialFromUnit R L) y i j *
        g j (annularRadialToUnit R L y)) :
    annularPiolaOp (q := q) hR hL hL_max u i = v :=
  piolaPushforward_eq_of_ae (U := shellOpens 1 2) (V := shellOpens R (L * R))
    (annularRadialToUnit R L) (annularRadialFromUnit R L)
    _ _ _ _ _ _ _ _ _ _ _ _ u v g h i
    (annularRadialToUnit_aemeasurable hR hL)
    (annularRadialToUnit_absolutelyContinuous hR hL hL_max)
    hu hv hpt

private lemma smoothAnnularPushVec_piola_eq (dU : AnnularStarCover 1 2) {q R L L_max : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hR : 0 < R) (hL : 1 < L) (hL_max : L ≤ L_max) {f : E3 → ℝ}
    (hu_re : ∀ j : Fin 3, IsSmoothCompactSupportedOn (shellOpens 1 2 : Set E3)
      (fun x ↦ (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) x j).re))
    (hw_comp : ∀ i : Fin 3, IsSmoothCompactSupportedOn (shellOpens R (L * R) : Set E3)
      (fun y ↦ smoothAnnularPushVec dU R L f y i))
    (i : Fin 3) :
    annularPiolaOp (q := q) hR hL hL_max
      (fun j ↦ smoothTestToW1p0 (shellOpens 1 2) (q := q) (hu_re j)) i =
    smoothTestToW1p0 (shellOpens R (L * R)) (q := q) (hw_comp i) :=
  annularPiolaOp_eq_of_ae hR hL hL_max
    (fun j ↦ smoothTestToW1p0 (shellOpens 1 2) (q := q) (hu_re j))
    (smoothTestToW1p0 (shellOpens R (L * R)) (q := q) (hw_comp i))
    (fun j x ↦ (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) x j).re)
    (fun y ↦ smoothAnnularPushVec dU R L f y i) i
    (fun j ↦ value_smoothTestToW1p0_ae (shellOpens 1 2) (q := q) (hu_re j))
    (value_smoothTestToW1p0_ae (shellOpens R (L * R)) (q := q) (hw_comp i))
    (fun _ hy ↦ smoothAnnularPushVec_apply_of_mem dU f hy i)

private lemma smoothAnnularPushVec_div (dU : AnnularStarCover 1 2) {R L : ℝ} (hR : 0 < R)
    (hL : 1 < L) {f : E3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) (y : E3) :
    ∑ i : Fin 3, fderiv ℝ (fun z ↦ smoothAnnularPushVec dU R L f z i) y
      (EuclideanSpace.single i 1) = f y := by
  obtain ⟨hh_cd, _, hh_tsupp, _, _, hh_mean⟩ :=
    smoothAnnularPullRef_props hR hL hf_cd hf_supp hf_tsupp hf_mean
  obtain ⟨_, _, hw_tsupp, hw_comp⟩ :=
    smoothAnnularPushVec_regularity dU hR hL hf_cd hf_supp hf_tsupp hf_mean
  by_cases hyA : y ∈ shellA R L
  · have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
    have hL1 : 0 < L - 1 := sub_pos.mpr hL
    let U : Opens E3 := shellOpens 1 2
    let V : Opens E3 := shellOpens R (L * R)
    let hu_re :=
      bogovskiiAnnCl_re_isSmoothCompactSupportedOn dU hR hL hf_cd hf_supp hf_tsupp hf_mean
    let uW : Fin 3 → W1p0 volume U (ENNReal.ofReal 2) := fun j ↦
      smoothTestToW1p0 U (q := 2) (hu_re j)
    have hcΦ_pos : 0 < 1 / ((L - 1) * L ^ 2 * R ^ 3) := by positivity
    obtain ⟨hmΦ, _, hacΦ⟩ := annularRadialToUnit_map_props hR hL hcΦ_pos fun z hz ↦ by
      rw [abs_of_pos (det_fderiv_annularRadialToUnit_pos hR hL hz)]
      exact det_fderiv_annularRadialToUnit_ge hR hL le_rfl hz
    have hw_gr : ∀ i : Fin 3, ∀ᵐ z ∂volume.restrict (shellA R L),
        W1p.gradient (annularPiolaOp (q := 2) hR hL le_rfl uW i :
          W1p volume V (ENNReal.ofReal 2)) z i =
          fderiv ℝ (fun s ↦ smoothAnnularPushVec dU R L f s i) z (EuclideanSpace.single i 1) := by
      intro i
      rw [smoothAnnularPushVec_piola_eq dU (q := 2) hR hL le_rfl hu_re hw_comp i]
      filter_upwards [gradient_smoothTestToW1p0_ae V (q := 2) (hw_comp i)] with z hz
      rw [hz, gradient_apply_coord]
    have hu_gr : ∀ j : Fin 3, ∀ᵐ z ∂volume.restrict (shellA R L),
        W1p.gradient (uW j : W1p volume U (ENNReal.ofReal 2))
          (annularRadialToUnit R L z) j =
          fderiv ℝ (fun x ↦ (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) x j).re)
            (annularRadialToUnit R L z) (EuclideanSpace.single j 1) := by
      intro j
      filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hacΦ
        (gradient_smoothTestToW1p0_ae U (q := 2) (hu_re j))] with z hz
      rw [hz, gradient_apply_coord]
    have hdiv_ae : (fun z ↦ ∑ i : Fin 3, fderiv ℝ (fun s ↦ smoothAnnularPushVec dU R L f s i) z
          (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (shellA R L)] f := by
      filter_upwards [annularPiolaOp_div_ae (q := 2) hR hL le_rfl uW,
        eventually_all.mpr hw_gr, eventually_all.mpr hu_gr,
        ae_restrict_mem (isOpen_sphericalShell 3 R (L * R)).measurableSet] with z h1 h2 h3 hz
      have hdivU := congrArg Complex.re
        (dU.divOfGrad_classicalGrad_bogovskiiAnnCl hh_cd hh_tsupp hh_mean
          (annularRadialToUnit R L z))
      simp only [divOfGrad_def, Complex.add_re, Fin.sum_univ_three,
        classicalGradVec3C_apply, partialDerivReal, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        sub_zero, add_zero] at hdivU
      have hpull_z : smoothAnnularPullRef R L f (annularRadialToUnit R L z) =
          (((fderiv ℝ (annularRadialFromUnit R L) (annularRadialToUnit R L z)).det *
            f (annularRadialFromUnit R L (annularRadialToUnit R L z)) : ℝ) : ℂ) := by
        classical
        dsimp only [smoothAnnularPullRef]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mapsTo_annularRadialToUnit hR hL hz) h)]
      rw [hpull_z, Complex.ofReal_re] at hdivU
      calc ∑ i : Fin 3, fderiv ℝ (fun s ↦ smoothAnnularPushVec dU R L f s i) z
            (EuclideanSpace.single i 1)
          = ∑ i : Fin 3, W1p.gradient (annularPiolaOp (q := 2) hR hL le_rfl uW i :
              W1p volume V (ENNReal.ofReal 2)) z i :=
            Finset.sum_congr rfl fun i _ ↦ (h2 i).symm
        _ = (fderiv ℝ (annularRadialToUnit R L) z).det *
              (∑ j : Fin 3, fderiv ℝ (fun x ↦
                (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f) x j).re)
                (annularRadialToUnit R L z) (EuclideanSpace.single j 1)) := by
            rw [h1]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ h3 j
        _ = (fderiv ℝ (annularRadialToUnit R L) z).det *
              ((fderiv ℝ (annularRadialFromUnit R L) (annularRadialToUnit R L z)).det *
                f (annularRadialFromUnit R L (annularRadialToUnit R L z))) := by
            rw [Fin.sum_univ_three, hdivU]
        _ = f z := by
            rw [← mul_assoc, det_fderiv_annularRadial_mul_eq_one hR hL hz, one_mul,
              leftInvOn_annularRadialFromUnit hR hL hz]
    have hterm_cont : ∀ i : Fin 3, Continuous (fun z ↦
        fderiv ℝ (fun s ↦ smoothAnnularPushVec dU R L f s i) z (EuclideanSpace.single i 1)) :=
      fun i ↦ ((hw_comp i).2.1.continuous_fderiv
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).clm_apply continuous_const
    have hcont_div : Continuous (fun z ↦ ∑ i : Fin 3,
        fderiv ℝ (fun s ↦ smoothAnnularPushVec dU R L f s i) z (EuclideanSpace.single i 1)) := by
      simp only [Fin.sum_univ_three]; exact ((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)
    exact Measure.eqOn_open_of_ae_eq hdiv_ae (isOpen_sphericalShell 3 R (L * R))
      hcont_div.continuousOn hf_cd.continuous.continuousOn hyA
  · have hy_not_w : y ∉ tsupport (smoothAnnularPushVec dU R L f) := fun hy ↦ hyA (hw_tsupp hy)
    have hy_not_f : y ∉ tsupport f := fun hy ↦ hyA (hf_tsupp hy)
    rw [image_eq_zero_of_notMem_tsupport hy_not_f]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hev : (fun z ↦ smoothAnnularPushVec dU R L f z i) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [(isClosed_tsupport (f := smoothAnnularPushVec dU R L f)).isOpen_compl.mem_nhds
          hy_not_w] with z hz
      have hz0 := image_eq_zero_of_notMem_tsupport hz
      simp only [hz0, WithLp.ofLp_zero, Pi.zero_apply]
    simp [hev.fderiv_eq]

private lemma eLpNorm_smoothAnnularPullRef_le {q R L CΨ : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hR : 0 < R) (hL : 1 < L) (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ)
    {f : E3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hh_cd : ContDiff ℝ ∞ (smoothAnnularPullRef R L f)) :
    (eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume).toReal ≤
      CΨ ^ (1 - 1 / q) *
        ‖((hf_cd.continuous.memLp_of_hasCompactSupport
          (μ := volume) (p := ENNReal.ofReal q) hf_supp).restrict (shellA R L)).toLp f‖ := by
  let fMem := (hf_cd.continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := ENNReal.ofReal q) hf_supp).restrict (shellA R L)
  let pullOp := pullDetFromUnitLp hq hR hL hCΨ_pos hdetΨ_le
  have hind : smoothAnnularPullRef R L f = shellU.indicator (smoothAnnularPullRef R L f) := by
    ext x; by_cases hxU : x ∈ shellU
    · simp [Set.indicator_of_mem hxU]
    · simp [smoothAnnularPullRef, hxU]
  have href_eLp : eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ‖pullOp (fMem.toLp f)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (pullOp (fMem.toLp f))), hind,
      eLpNorm_indicator_eq_eLpNorm_restrict
        (isOpen_sphericalShell 3 1 2).measurableSet.nullMeasurableSet]
    obtain ⟨hmΨ, _, hacΨ⟩ := annularRadialFromUnit_map_props hR hL
    refine eLpNorm_mono_ae hh_cd.continuous.aestronglyMeasurable.restrict ?_
    filter_upwards [pullDetFromUnitLp_apply_ae hq hR hL hCΨ_pos hdetΨ_le (fMem.toLp f),
      ae_comp_of_map_absolutelyContinuous hmΨ hacΨ fMem.coeFn_toLp] with x h1 h2
    classical
    by_cases hxU : x ∈ shellU
    · rw [h1, h2]; simp [smoothAnnularPullRef, hxU]
    · simp [smoothAnnularPullRef, hxU]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top href_eLp).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))).trans
    (pullDetFromUnitLp_norm_le hq hR hL hCΨ_pos hdetΨ_le (fMem.toLp f))

private lemma smoothAnnularPushVec_grad_eLpNorm_le (dU : AnnularStarCover 1 2) {q L_max R L : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (hL_max : 1 < L_max) (hR : 0 < R) (hL : 1 < L)
    (hL_max' : L ≤ L_max) {C₁₀ : ℝ} (hC₁₀_pos : 0 < C₁₀)
    (hW1_ref : ∀ h : E3 → ℂ, ContDiff ℝ ∞ h →
      eLpNorm (dU.bogovskiiAnnCl h) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C₁₀ * eLpNorm h (ENNReal.ofReal q) volume ∧
      eLpNorm (classicalGradVec3C (dU.bogovskiiAnnCl h)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C₁₀ * eLpNorm h (ENNReal.ofReal q) volume)
    {f : E3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shellA R L) (hf_mean : ∫ y in shellA R L, f y = 0) :
    let C_scale : ℝ := L_max ^ 2 * (8 * L_max * (L_max + 3) + 24 * (L_max + 2) ^ 2)
    let C_lin : ℝ := 27 * C₁₀ * C_scale
    let fMem := (hf_cd.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal q) hf_supp).restrict (shellA R L)
    (eLpNorm (fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        _root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y)
      (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal ≤
      (C_lin / (L - 1)) * ‖fMem.toLp f‖ := by
  intro C_scale C_lin fMem
  let U : Opens E3 := shellOpens 1 2
  let V : Opens E3 := shellOpens R (L * R)
  obtain ⟨hh_cd, hh_supp, _, _, _, _⟩ :=
    smoothAnnularPullRef_props hR hL hf_cd hf_supp hf_tsupp hf_mean
  let hu_re :=
    bogovskiiAnnCl_re_isSmoothCompactSupportedOn dU hR hL hf_cd hf_supp hf_tsupp hf_mean
  let hw_comp :=
    smoothAnnularPushVec_coord_isSmoothCompactSupportedOn dU hR hL hf_cd hf_supp hf_tsupp hf_mean
  have hPq_eq :=
    smoothAnnularPushVec_piola_eq dU (q := q) hR hL hL_max' hu_re hw_comp
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hL_max_pos : 0 < L_max := zero_lt_one.trans hL_max
  let LΦ : ℝ := (4 * L_max) / ((L - 1) * R)
  let CΨ : ℝ := (L - 1) * L_max ^ 2 * R ^ 3
  let B₀ : ℝ := (2 * (L_max + 3)) / ((L - 1) * R ^ 2)
  let B₁ : ℝ := (24 * (L_max + 2) ^ 2) / ((L - 1) ^ 2 * R ^ 3)
  have hCΨ_pos : 0 < CΨ := by dsimp only [CΨ]; positivity
  have hdetΨ_le : ∀ x ∈ shellU, (fderiv ℝ (annularRadialFromUnit R L) x).det ≤ CΨ :=
    fun x hx ↦ det_fderiv_annularRadialFromUnit_le hR hL hL_max' hx
  let uW : Fin 3 → W1p0 volume U (ENNReal.ofReal q) := fun j ↦
    smoothTestToW1p0 U (q := q) (hu_re j)
  let fLp := fMem.toLp f
  have href_norm_le : (eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume).toReal ≤
      CΨ ^ (1 - 1 / q) * ‖fLp‖ :=
    eLpNorm_smoothAnnularPullRef_le hq hR hL hCΨ_pos hdetΨ_le hf_cd hf_supp hh_cd
  have href_fin : eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume ≠ ⊤ :=
    (hh_cd.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal q) hh_supp).eLpNorm_lt_top.ne
  have hu_bound : ∀ j : Fin 3,
      ‖W1p.value (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤ C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖) ∧
      ‖W1p.gradient (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤
        C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖) := by
    intro j
    obtain ⟨hW1_u, hW1_Du⟩ := hW1_ref (smoothAnnularPullRef R L f) hh_cd
    have hu_res : eLpNorm (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f))
        (ENNReal.ofReal q) (volume.restrict shellU) ≤
        ENNReal.ofReal C₁₀ * eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume :=
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := volume))).trans hW1_u
    have hDu_res : eLpNorm (classicalGradVec3C (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f)))
        (ENNReal.ofReal q) (volume.restrict shellU) ≤
        ENNReal.ofReal C₁₀ * eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume :=
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := volume))).trans hW1_Du
    have hfin_rhs : ENNReal.ofReal C₁₀ *
        eLpNorm (smoothAnnularPullRef R L f) (ENNReal.ofReal q) volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top href_fin
    have hval_le : ‖W1p.value (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤
        (eLpNorm (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f))
          (ENNReal.ofReal q) (volume.restrict shellU)).toReal := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (lt_of_le_of_lt hu_res (Ne.lt_top hfin_rhs)).ne
        (eLpNorm_real_coord_le (Lp.aestronglyMeasurable _) j
          (value_smoothTestToW1p0_ae U (q := q) (hu_re j)))
    have hrow : (W1p.gradient (uW j : W1p volume U (ENNReal.ofReal q)) : E3 → E3)
        =ᵐ[volume.restrict shellU] fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
          (classicalGradVec3C (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f)) x (j, k)).re := by
      filter_upwards [gradient_smoothTestToW1p0_ae U (q := q) (hu_re j)] with x hx
      rw [hx]; ext k
      simp only [gradient_apply_coord, classicalGradVec3C_apply, partialDerivReal,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero]
    have hgrad_le : ‖W1p.gradient (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤
        (eLpNorm (classicalGradVec3C (dU.bogovskiiAnnCl (smoothAnnularPullRef R L f)))
          (ENNReal.ofReal q) (volume.restrict shellU)).toReal := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (lt_of_le_of_lt hDu_res (Ne.lt_top hfin_rhs)).ne
        (eLpNorm_grad_row_re_le (Lp.aestronglyMeasurable _) j hrow)
    have h1 := ENNReal.toReal_mono hfin_rhs hu_res
    have h2 := ENNReal.toReal_mono hfin_rhs hDu_res
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁₀_pos.le] at h1 h2
    exact ⟨hval_le.trans (h1.trans (mul_le_mul_of_nonneg_left href_norm_le hC₁₀_pos.le)),
      hgrad_le.trans (h2.trans (mul_le_mul_of_nonneg_left href_norm_le hC₁₀_pos.le))⟩
  have hgr_ae : (fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        W1p.gradient (annularPiolaOp (q := q) hR hL hL_max' uW i :
          W1p volume V (ENNReal.ofReal q)) y)
      =ᵐ[volume.restrict (shellA R L)] fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        _root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y := by
    have hcomp : ∀ i : Fin 3, ∀ᵐ y ∂volume.restrict (shellA R L),
        W1p.gradient (annularPiolaOp (q := q) hR hL hL_max' uW i :
          W1p volume V (ENNReal.ofReal q)) y =
          _root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y := fun i ↦ by
      rw [hPq_eq i]
      exact gradient_smoothTestToW1p0_ae V (q := q) (hw_comp i)
    filter_upwards [eventually_all.mpr hcomp] with y hy; ext i : 1; exact hy i
  rw [← eLpNorm_congr_ae hgr_ae]
  have hgradP := annularPiolaOp_grad_eLpNorm_le (q := q) hq hR hL hL_max' uW
  have hsum_g : ∑ j : Fin 3, ‖W1p.gradient (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤
      3 * C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖) := by
    simp only [Fin.sum_univ_three]; linarith [(hu_bound 0).2, (hu_bound 1).2, (hu_bound 2).2]
  have hsum_v : ∑ j : Fin 3, ‖W1p.value (uW j : W1p volume U (ENNReal.ofReal q))‖ ≤
      3 * C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖) := by
    simp only [Fin.sum_univ_three]; linarith [(hu_bound 0).1, (hu_bound 1).1, (hu_bound 2).1]
  have hscale := piola_annularRadial_scaling_le (q := q) hR hL hL_max'
  calc (eLpNorm (fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦
          W1p.gradient (annularPiolaOp (q := q) hR hL hL_max' uW i :
            W1p volume V (ENNReal.ofReal q)) y)
          (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal
      ≤ 9 * CΨ ^ (1 / q) *
          (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (uW j : W1p volume U (ENNReal.ofReal q))‖) +
           B₁ * (∑ j : Fin 3, ‖W1p.value (uW j : W1p volume U (ENNReal.ofReal q))‖)) := hgradP
    _ ≤ 9 * CΨ ^ (1 / q) *
          (B₀ * LΦ * (3 * C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖)) +
           B₁ * (3 * C₁₀ * (CΨ ^ (1 - 1 / q) * ‖fLp‖))) := by gcongr
    _ = 27 * C₁₀ * ((CΨ ^ (1 / q) * (B₀ * LΦ + B₁) * CΨ ^ (1 - 1 / q)) * ‖fLp‖) := by ring
    _ ≤ 27 * C₁₀ * ((C_scale / (L - 1)) * ‖fLp‖) := by gcongr
    _ = (C_lin / (L - 1)) * ‖fLp‖ := by dsimp only [C_lin]; ring

private lemma smoothAnnularPushVec_grad_rpow_le (dU : AnnularStarCover 1 2) {q L_max : ℝ}
    (hq : 1 < q) (hL_max : 1 < L_max) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 0 < R → 1 < L → L ≤ L_max → ∀ {f : E3 → ℝ},
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ shellA R L →
      ∫ y in shellA R L, f y = 0 →
      (∫ y in shellA R L,
        (∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun z ↦ smoothAnnularPushVec dU R L f z i) y
            (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
        C * (L - 1) ^ (-q) * ∫ y in shellA R L, |f y| ^ q := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₁₀, hC₁₀_pos, hW1_ref⟩ := dU.exists_eLpNorm_bogovskiiAnnCl_W1_le hq
    (by norm_num : (0 : ℝ) < 2 + 1)
  let C_scale : ℝ := L_max ^ 2 * (8 * L_max * (L_max + 3) + 24 * (L_max + 2) ^ 2)
  let C_lin : ℝ := 27 * C₁₀ * C_scale
  have hL_max_pos : 0 < L_max := zero_lt_one.trans hL_max
  have hC_scale_pos : 0 < C_scale := by dsimp only [C_scale]; positivity
  have hC_lin_pos : 0 < C_lin := by dsimp only [C_lin]; positivity
  refine ⟨C_lin ^ q, Real.rpow_pos_of_pos hC_lin_pos q,
    fun {R L} hR hL hL_max' {f} hf_cd hf_supp hf_tsupp hf_mean ↦ ?_⟩
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  obtain ⟨_, hw_supp, _, hw_comp⟩ :=
    smoothAnnularPushVec_regularity dU hR hL hf_cd hf_supp hf_tsupp hf_mean
  let fMem := (hf_cd.continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := ENNReal.ofReal q) hf_supp).restrict (shellA R L)
  let fLp := fMem.toLp f
  let G_fn : E3 → WithLp 2 (Fin 3 → E3) := fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦
    _root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y
  have hlin_bound : (eLpNorm G_fn (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal ≤
      (C_lin / (L - 1)) * ‖fLp‖ :=
    smoothAnnularPushVec_grad_eLpNorm_le dU hq hL_max hR hL hL_max' hC₁₀_pos hW1_ref
      hf_cd hf_supp hf_tsupp hf_mean
  have hgi_cont : ∀ i : Fin 3,
      Continuous (_root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i)) := fun i ↦
    (hw_comp i).2.1.continuous_gradient (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hG_supp : HasCompactSupport G_fn :=
    HasCompactSupport.of_support_subset_isCompact hw_supp.isCompact fun y hy ↦ by
      by_contra hyK
      have hev : smoothAnnularPushVec dU R L f =ᶠ[𝓝 y] fun _ ↦ (0 : E3) := by
        filter_upwards [(isClosed_tsupport
          (f := smoothAnnularPushVec dU R L f)).isOpen_compl.mem_nhds hyK] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hg0 : ∀ i : Fin 3, _root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y = 0 :=
        fun i ↦ by
          have hevi : (fun z ↦ smoothAnnularPushVec dU R L f z i) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            hev.mono fun z hz ↦ by simp only [hz, WithLp.ofLp_zero, Pi.zero_apply]
          simp [gradient, hevi.fderiv_eq]
      exact hy (by ext i : 1; simp [G_fn, hg0 i])
  have hG_mem : MemLp G_fn (ENNReal.ofReal q) (volume.restrict (shellA R L)) :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ E3)).comp
      (continuous_pi hgi_cont)).memLp_of_hasCompactSupport
        (μ := volume) (p := ENNReal.ofReal q) hG_supp).restrict _
  have hG_int : ∫ y in shellA R L,
      (∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun z ↦ smoothAnnularPushVec dU R L f z i) y
          (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2) =
      (eLpNorm G_fn (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal ^ q := by
    rw [← integral_norm_rpow_eq_eLpNorm_toReal_rpow hq0 hG_mem]
    refine setIntegral_congr_fun (isOpen_sphericalShell 3 R (L * R)).measurableSet fun y _ ↦ ?_
    have hsq : ‖G_fn y‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun z ↦ smoothAnnularPushVec dU R L f z i) y
          (EuclideanSpace.single j 1)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖_root_.gradient (fun z ↦ smoothAnnularPushVec dU R L f z i) y‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [gradient_apply_coord, Real.norm_eq_abs, sq_abs]
    rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    congr 1; ring
  have hf_int : ∫ y in shellA R L, |f y| ^ q = ‖fLp‖ ^ q := by
    rw [← integral_norm_rpow_eq_norm_rpow_ofReal hq0 fLp]
    refine integral_congr_ae ?_
    filter_upwards [fMem.coeFn_toLp] with y hy; rw [hy, Real.norm_eq_abs]
  rw [hG_int, hf_int]
  calc (eLpNorm G_fn (ENNReal.ofReal q) (volume.restrict (shellA R L))).toReal ^ q
      ≤ ((C_lin / (L - 1)) * ‖fLp‖) ^ q :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hlin_bound hq0.le
    _ = (C_lin / (L - 1)) ^ q * ‖fLp‖ ^ q := Real.mul_rpow (by positivity) (norm_nonneg _)
    _ = (C_lin ^ q / (L - 1) ^ q) * ‖fLp‖ ^ q := by rw [Real.div_rpow hC_lin_pos.le hL1.le]
    _ = C_lin ^ q * (L - 1) ^ (-q) * ‖fLp‖ ^ q := by rw [Real.rpow_neg hL1.le, div_eq_mul_inv]

/-- **Smooth compactly supported annular Bogovskii solver with simultaneous $L^{q_1}, L^{q_2}$
gradient bounds.** For any $L_{\max} > 1$ and $q_1, q_2 > 1$, there exist constants
$C_1, C_2 > 0$ depending only on $(L_{\max}, q_1)$ and $(L_{\max}, q_2)$ respectively such that
for every $R > 0$, $1 < L \le L_{\max}$, and smooth zero-mean $f \in C_c^\infty(A_{R, L})$, there
exists $w \in C_c^\infty(A_{R, L}; \mathbb{R}^3)$ solving $\mathrm{div}\,w = f$ everywhere on
$\mathbb{R}^3$ and simultaneously satisfying
$\int_{A_{R, L}} |\nabla w|^{q_k}\,dy \le C_k (L - 1)^{-q_k} \int_{A_{R, L}} |f|^{q_k}\,dy$ for
$k \in \{1, 2\}$. -/
theorem exists_annularBogovskii_smooth_of_le {L_max q₁ q₂ : ℝ} (hL_max : 1 < L_max)
    (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {R L : ℝ}, 0 < R → 1 < L → L ≤ L_max →
      ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ sphericalShell 3 R (L * R) →
        (∫ x in sphericalShell 3 R (L * R), f x = 0) →
        ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContDiff ℝ ∞ w ∧
          HasCompactSupport w ∧
          tsupport w ⊆ sphericalShell 3 R (L * R) ∧
          (∀ y : EuclideanSpace ℝ (Fin 3),
            ∑ i : Fin 3, fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single i 1) = f y) ∧
          ((∫ y in sphericalShell 3 R (L * R),
              (∑ i : Fin 3, ∑ j : Fin 3,
                (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q₁ / 2)) ≤
            C₁ * (L - 1) ^ (-q₁) * ∫ y in sphericalShell 3 R (L * R), |f y| ^ q₁) ∧
          ((∫ y in sphericalShell 3 R (L * R),
              (∑ i : Fin 3, ∑ j : Fin 3,
                (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q₂ / 2)) ≤
            C₂ * (L - 1) ^ (-q₂) * ∫ y in sphericalShell 3 R (L * R), |f y| ^ q₂) := by
  obtain ⟨dU⟩ := exists_annularStarCover (R₁ := 1) (R₂ := 2) zero_lt_one one_lt_two
  obtain ⟨C₁, hC₁_pos, hbdd₁⟩ := smoothAnnularPushVec_grad_rpow_le dU hq₁ hL_max
  obtain ⟨C₂, hC₂_pos, hbdd₂⟩ := smoothAnnularPushVec_grad_rpow_le dU hq₂ hL_max
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun {R L} hR hL hL_max' f hf_cd hf_supp hf_tsupp hf_mean ↦ ?_⟩
  obtain ⟨hw_cd, hw_supp, hw_tsupp, _⟩ :=
    smoothAnnularPushVec_regularity dU hR hL hf_cd hf_supp hf_tsupp hf_mean
  exact ⟨smoothAnnularPushVec dU R L f, hw_cd, hw_supp, hw_tsupp,
    smoothAnnularPushVec_div dU hR hL hf_cd hf_supp hf_tsupp hf_mean,
    hbdd₁ hR hL hL_max' hf_cd hf_supp hf_tsupp hf_mean,
    hbdd₂ hR hL hL_max' hf_cd hf_supp hf_tsupp hf_mean⟩

end AnnularBogovskiiSmooth

end AnnularBogovskii
