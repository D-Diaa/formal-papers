/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Metaplectic.Operator
public import PaperLib.Analysis.Metaplectic.SymplecticDecomp

import PaperLib.Analysis.Metaplectic.Irreducibility
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Projective Group Laws, Dilations, Tensor Products, and Symmetries of Metaplectic Operators

This module establishes the core operator laws of the `L²` metaplectic representation
`Metaplectic.metaplecticLp` on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`:

1. **Unitary linear dilations and spatial reflection**: `Metaplectic.dilateLinearIsometryEquivLp`
   (`f ↦ |det L|^{-1/2} f(L⁻¹ ·)`) and `Metaplectic.reflectEuclideanLp` (`f ↦ f(-·)`), together
   with their exact intertwining laws with symmetric time-frequency shifts `tfShiftLp 2`.
2. **Projective group laws and generator identifications**: via distributional Schur uniqueness
   (`Metaplectic.existsUnique_eq_smul_of_intertwine_tfShiftLp`), `metaplecticLp` satisfies
   `Â_{A B} = c • (Â_A ∘ Â_B)` and `Â_{A⁻¹} = c • Â_A⁻¹` up to unimodular scalars, and recovers
   `chirpLp`, `upperChirpLp`, `Lp.fourierTransformₗᵢ`, its inverse,
   `dilateLinearIsometryEquivLp`, and `reflectEuclideanLp` on the corresponding elementary
   symplectic matrices.
3. **Block-diagonal tensor products and partial Fourier transform**:
   `Metaplectic.lpTensor_eq_zero_iff`, `Metaplectic.lpTensor_tfShiftLp`,
   `Metaplectic.blockDiagSymplectic`, the tensor product law
   `Metaplectic.metaplecticLp_blockDiagSymplectic_lpTensor_eq_smul`, and the unitary partial
   Fourier transform `Metaplectic.partialFourierLp` on `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`.
4. **Complex conjugation involution**: `Metaplectic.conjSymplectic` and
   `Metaplectic.star_metaplecticLp_eq_smul`.

## Main declarations

* Dilations and reflection (`Metaplectic`): `dilateLinearIsometryEquivLp`,
  `coeFn_dilateLinearIsometryEquivLp`, `dilateLinearIsometryEquivLp_symm`,
  `dilateLinearIsometryEquivLp_tfShiftLp_conj`, `reflectEuclideanLp`,
  `coeFn_reflectEuclideanLp`, `reflectEuclideanLp_tfShiftLp_conj`.
* Projective laws and generators (`Metaplectic`): `metaplecticLp_mul_eq_smul`,
  `metaplecticLp_inv_eq_smul`, `metaplecticLp_one_eq_smul`,
  `metaplecticLp_lowerSymplecticShear_eq_smul`, `metaplecticLp_upperSymplecticShear_eq_smul`,
  `metaplecticLp_stdSymplecticMatrix_eq_smul`, `metaplecticLp_J_eq_smul`,
  `metaplecticLp_symplecticDiag_eq_smul`, `metaplecticLp_neg_one_eq_smul`.
* Tensor products and partial Fourier (`Metaplectic`): `lpTensor_eq_zero_iff`,
  `lpTensor_tfShiftLp`, `blockDiagSymplectic`, `blockDiagSymplectic_mem_symplecticGroup`,
  `metaplecticLp_blockDiagSymplectic_lpTensor_eq_smul`, `partialFourierSymplectic`,
  `partialFourierSymplectic_mem_symplecticGroup`, `partialFourierLp`,
  `partialFourierLp_lpTensor`, `partialFourierLp_tfShiftLp_conj`.
* Complex conjugation (`Metaplectic`): `conjSymplectic`, `conjSymplectic_mem_symplecticGroup`,
  `conjSymplectic_symplecticUnitary`, `star_metaplecticLp_eq_smul`.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace Matrix

namespace Metaplectic

/-! ### 1. Unitary Linear Dilations and Spatial Reflection on `L²` -/

section LinearDilation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def euclideanMatrixCLE {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv :=
    { toFun := Matrix.toEuclideanLin L
      invFun := Matrix.toEuclideanLin L⁻¹
      left_inv := fun x ↦ by
        ext i
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
      map_add' := (Matrix.toEuclideanLin L).map_add
      map_smul' := (Matrix.toEuclideanLin L).map_smul }
  continuous_toFun := (Matrix.toEuclideanLin L).toContinuousLinearMap.continuous
  continuous_invFun := (Matrix.toEuclideanLin L⁻¹).toContinuousLinearMap.continuous

private lemma det_euclideanMatrixCLE {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    LinearMap.det ((euclideanMatrixCLE hL : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = L.det := by
  have hconj :
      ((euclideanMatrixCLE hL : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.conj (Matrix.toLin' L) := by
    ext x i
    rfl
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_toLin']

private lemma det_euclideanMatrixCLE_symm {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    LinearMap.det (((euclideanMatrixCLE hL).symm : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = L.det⁻¹ := by
  have hmul :
      LinearMap.det (((euclideanMatrixCLE hL).symm :
        EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) *
        LinearMap.det ((euclideanMatrixCLE hL :
          EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = 1 := by
    rw [← LinearMap.det_comp]
    have hid :
        (((euclideanMatrixCLE hL).symm : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).comp
        ((euclideanMatrixCLE hL : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = LinearMap.id :=
      LinearMap.ext fun x ↦ (euclideanMatrixCLE hL).symm_apply_apply x
    rw [hid, LinearMap.det_id]
  rw [det_euclideanMatrixCLE hL] at hmul
  exact (inv_eq_of_mul_eq_one_left hmul).symm

private lemma map_volume_euclideanMatrixCLE_symm {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    (volume : Measure (EuclideanSpace ℝ ι)).map (euclideanMatrixCLE hL).symm ≤
      ENNReal.ofReal |L.det| • volume := by
  have hdet_ne :
      LinearMap.det (((euclideanMatrixCLE hL).symm :
        EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by
    rw [det_euclideanMatrixCLE_symm hL]
    exact inv_ne_zero hL.ne_zero
  change (volume : Measure (EuclideanSpace ℝ ι)).map
      (((euclideanMatrixCLE hL).symm : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≤ _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    det_euclideanMatrixCLE_symm hL, inv_inv]

private lemma map_volume_euclideanMatrixCLE {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    (volume : Measure (EuclideanSpace ℝ ι)).map (euclideanMatrixCLE hL) ≤
      ENNReal.ofReal |L.det⁻¹| • volume := by
  have hdet_ne :
      LinearMap.det ((euclideanMatrixCLE hL :
        EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by
    rw [det_euclideanMatrixCLE hL]
    exact hL.ne_zero
  change (volume : Measure (EuclideanSpace ℝ ι)).map
      ((euclideanMatrixCLE hL : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≤ _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    det_euclideanMatrixCLE hL]

private noncomputable def precompMatrixCLE {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  Lp.compEquivOfMapLeSmul ℂ
    (euclideanMatrixCLE hL).symm.continuous.measurable ENNReal.ofReal_ne_top
    (map_volume_euclideanMatrixCLE_symm hL)
    (euclideanMatrixCLE hL).continuous.measurable ENNReal.ofReal_ne_top
    (map_volume_euclideanMatrixCLE hL)
    (fun x ↦ (euclideanMatrixCLE hL).apply_symm_apply x)
    (fun x ↦ (euclideanMatrixCLE hL).symm_apply_apply x)

private lemma coeFn_precompMatrixCLE {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    (precompMatrixCLE hL f : EuclideanSpace ℝ ι → ℂ) =ᵐ[volume]
      (f : EuclideanSpace ℝ ι → ℂ) ∘ (euclideanMatrixCLE hL).symm := by
  rw [precompMatrixCLE, Lp.compEquivOfMapLeSmul_apply]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (euclideanMatrixCLE hL).symm.continuous.measurable ENNReal.ofReal_ne_top
    (map_volume_euclideanMatrixCLE_symm hL) f

/-- Unitary `L²` dilation operator `f ↦ |det L|^{-1/2} f(L⁻¹ ·)` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))` for an invertible real matrix `L`. -/
noncomputable def dilateLinearIsometryEquivLp {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) where
  toLinearEquiv :=
    (precompMatrixCLE hL).toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℂ _ _
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne_zero) (-(1 / 2 : ℝ))).ne'))
  norm_map' f := by
    have hPf : ‖precompMatrixCLE hL f‖ = |L.det| ^ (1 / 2 : ℝ) * ‖f‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_precompMatrixCLE hL f),
        Measure.eLpNorm_comp_continuousLinearEquiv volume
          (f : EuclideanSpace ℝ ι → ℂ) (euclideanMatrixCLE hL).symm 2,
        det_euclideanMatrixCLE_symm hL, inv_inv,
        show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
        ENNReal.toReal_mul,
        ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hL.ne_zero),
        ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 < |L.det| := abs_pos.mpr hL.ne_zero
    simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearEquiv.smulOfNeZero_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), hPf, ← mul_assoc,
      ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Almost-everywhere evaluation formula for `Metaplectic.dilateLinearIsometryEquivLp`. -/
theorem coeFn_dilateLinearIsometryEquivLp {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⇑(dilateLinearIsometryEquivLp hL f) =ᵐ[volume]
      fun t ↦ ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (Matrix.toEuclideanLin L⁻¹ t) := by
  have h : dilateLinearIsometryEquivLp hL f =
      ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • precompMatrixCLE hL f := rfl
  rw [h]
  filter_upwards [Lp.coeFn_smul ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (precompMatrixCLE hL f),
    coeFn_precompMatrixCLE hL f] with t h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  rfl

/-- Inverse of `dilateLinearIsometryEquivLp hL` is `dilateLinearIsometryEquivLp` for `L⁻¹`. -/
theorem dilateLinearIsometryEquivLp_symm {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    (dilateLinearIsometryEquivLp hL).symm =
      dilateLinearIsometryEquivLp
        (Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv L hL)) := by
  have hLinv_det : IsUnit L⁻¹.det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv L hL)
  have hLinv_inv : L⁻¹⁻¹ = L := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv L hL)
  have hdet_mul : L.det * L⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv L hL, Matrix.det_one]
  refine LinearIsometryEquiv.ext fun f ↦ (dilateLinearIsometryEquivLp hL).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have hqmp :=
    (QuasiMeasurePreserving.of_map_le_smul (euclideanMatrixCLE hL).symm.continuous.measurable
      (map_volume_euclideanMatrixCLE_symm hL))
  have hcomp := hqmp.ae_eq_comp (coeFn_dilateLinearIsometryEquivLp hLinv_det f)
  change ∀ᵐ t ∂volume,
    (dilateLinearIsometryEquivLp hLinv_det f : EuclideanSpace ℝ ι → ℂ)
      (Matrix.toEuclideanLin L⁻¹ t) =
    ((|L⁻¹.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      f (Matrix.toEuclideanLin L⁻¹⁻¹ (Matrix.toEuclideanLin L⁻¹ t)) at hcomp
  filter_upwards [coeFn_dilateLinearIsometryEquivLp hL (dilateLinearIsometryEquivLp hLinv_det f),
    hcomp] with t h1 h2
  have harg : Matrix.toEuclideanLin L⁻¹⁻¹ (Matrix.toEuclideanLin L⁻¹ t) = t := by
    rw [hLinv_inv]
    exact (euclideanMatrixCLE hL).apply_symm_apply t
  have hpos1 : 0 < |L.det| := abs_pos.mpr hL.ne_zero
  have hpos2 : 0 < |L⁻¹.det| := abs_pos.mpr hLinv_det.ne_zero
  have hscale : |L.det| ^ (-(1 / 2 : ℝ)) * |L⁻¹.det| ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.mul_rpow hpos1.le hpos2.le, ← abs_mul, hdet_mul, abs_one, Real.one_rpow]
  rw [h1, h2, harg, ← mul_assoc, ← Complex.ofReal_mul, hscale, Complex.ofReal_one, one_mul]

private lemma toEuclideanLin_symplecticDiag (L : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (Matrix.symplecticDiag L) z =
      phaseSpaceMk (Matrix.toEuclideanLin L (phaseSpacePos z))
        (Matrix.toEuclideanLin L⁻¹ᵀ (phaseSpaceFreq z)) := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.symplecticDiag_def]
  cases k with
  | inl i =>
    simp [phaseSpaceMk_apply_inl, phaseSpacePos_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr i =>
    simp [phaseSpaceMk_apply_inr, phaseSpaceFreq_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma inner_toEuclideanLin_transpose (M : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin M v⟫ = ⟪Matrix.toEuclideanLin Mᵀ u, v⟫ := by
  have hadj : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← LinearMap.adjoint_inner_left, hadj]

/-- **Symplectic-dilation intertwining on `L²`**: `dilateLinearIsometryEquivLp hL` intertwines
`tfShiftLp 2 z` with `Matrix.symplecticDiag L`. -/
theorem dilateLinearIsometryEquivLp_tfShiftLp_conj {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    dilateLinearIsometryEquivLp hL
        (tfShiftLp 2 z ((dilateLinearIsometryEquivLp hL).symm f)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.symplecticDiag L) z) f := by
  have hLinv_det : IsUnit L⁻¹.det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv L hL)
  have hLinv_inv : L⁻¹⁻¹ = L := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv L hL)
  have hdet_mul : L.det * L⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv L hL, Matrix.det_one]
  have hpos1 : 0 < |L.det| := abs_pos.mpr hL.ne_zero
  have hpos2 : 0 < |L⁻¹.det| := abs_pos.mpr hLinv_det.ne_zero
  have hscale : |L.det| ^ (-(1 / 2 : ℝ)) * |L⁻¹.det| ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.mul_rpow hpos1.le hpos2.le, ← abs_mul, hdet_mul, abs_one, Real.one_rpow]
  have hdil_symm :
      ((dilateLinearIsometryEquivLp hL).symm f : EuclideanSpace ℝ ι → ℂ) =ᵐ[volume]
        fun t ↦ ((|L⁻¹.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (Matrix.toEuclideanLin L⁻¹⁻¹ t) := by
    rw [dilateLinearIsometryEquivLp_symm hL]
    exact coeFn_dilateLinearIsometryEquivLp hLinv_det f
  have hqmp_linv :=
    QuasiMeasurePreserving.of_map_le_smul (euclideanMatrixCLE hL).symm.continuous.measurable
      (map_volume_euclideanMatrixCLE_symm hL)
  have hqmp_sub :=
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ ι)) (phaseSpacePos z))
      |>.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [
    coeFn_dilateLinearIsometryEquivLp hL
      (tfShiftLp 2 z ((dilateLinearIsometryEquivLp hL).symm f)),
    hqmp_linv.ae_eq_comp
      (coeFn_tfShiftLp 2 z ((dilateLinearIsometryEquivLp hL).symm f)),
    hqmp_linv.ae_eq_comp (hqmp_sub.ae_eq_comp hdil_symm),
    coeFn_tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.symplecticDiag L) z) f]
    with t h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h3
  have hcle : (euclideanMatrixCLE hL).symm t = Matrix.toEuclideanLin L⁻¹ t := rfl
  rw [hcle] at h2 h3
  rw [h1, h2, h3, h4, toEuclideanLin_symplecticDiag,
    phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk]
  set x := phaseSpacePos z
  set ω := phaseSpaceFreq z
  have harg : Matrix.toEuclideanLin L⁻¹⁻¹ (Matrix.toEuclideanLin L⁻¹ t - x) =
      t - Matrix.toEuclideanLin L x := by
    rw [hLinv_inv, map_sub]
    congr 1
    exact (euclideanMatrixCLE hL).apply_symm_apply t
  have hinner1 : ⟪ω, Matrix.toEuclideanLin L⁻¹ t⟫ = ⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, t⟫ :=
    inner_toEuclideanLin_transpose L⁻¹ ω t
  have hinner2 : ⟪ω, x⟫ = ⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, Matrix.toEuclideanLin L x⟫ := by
    have hx_eq : Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin L x) = x :=
      (euclideanMatrixCLE hL).symm_apply_apply x
    conv_lhs => rw [← hx_eq]
    exact inner_toEuclideanLin_transpose L⁻¹ ω (Matrix.toEuclideanLin L x)
  rw [harg, modulateChar_def, modulateChar_def, hinner1, hinner2]
  calc ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Real.pi * Complex.I *
            (⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, Matrix.toEuclideanLin L x⟫ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, t⟫ : ℂ)) *
          (((|L⁻¹.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            f (t - Matrix.toEuclideanLin L x)))
      = (((|L.det| ^ (-(1 / 2 : ℝ)) * |L⁻¹.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          (Complex.exp (-Real.pi * Complex.I *
              (⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, Matrix.toEuclideanLin L x⟫ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (⟪Matrix.toEuclideanLin L⁻¹ᵀ ω, t⟫ : ℂ)) *
            f (t - Matrix.toEuclideanLin L x)) := by
          push_cast
          ring
    _ = _ := by rw [hscale, Complex.ofReal_one, one_mul]

end LinearDilation

section SpatialReflection

/-- Unitary spatial reflection `f ↦ f (-·)` on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`.
-/
noncomputable def reflectEuclideanLp {ι : Type*} [Fintype ι] :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι)))
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι)))
    (.of_eq (funext neg_neg))

/-- Almost-everywhere evaluation formula for `Metaplectic.reflectEuclideanLp`. -/
theorem coeFn_reflectEuclideanLp {ι : Type*} [Fintype ι]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⇑(reflectEuclideanLp f) =ᵐ[volume] fun t ↦ f (-t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι)))
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι)))
    (.of_eq (funext neg_neg)) f

/-- Spatial reflection intertwines `tfShiftLp 2 z` with `-z`. -/
theorem reflectEuclideanLp_tfShiftLp_conj {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    reflectEuclideanLp (tfShiftLp 2 z (reflectEuclideanLp.symm f)) =
      tfShiftLp 2 (-z) f := by
  have hqmp_neg :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι))).quasiMeasurePreserving
  have hsymm : (reflectEuclideanLp (ι := ι)).symm = reflectEuclideanLp := by
    refine LinearIsometryEquiv.ext fun g ↦ reflectEuclideanLp.injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [coeFn_reflectEuclideanLp (reflectEuclideanLp g),
      hqmp_neg.ae_eq_comp (coeFn_reflectEuclideanLp g)] with t h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2, neg_neg]
  have hrefl_symm :
      (reflectEuclideanLp.symm f : EuclideanSpace ℝ ι → ℂ) =ᵐ[volume] fun t ↦ f (-t) := by
    rw [hsymm]
    exact coeFn_reflectEuclideanLp f
  have hqmp_sub :=
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ ι)) (phaseSpacePos z))
      |>.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [
    coeFn_reflectEuclideanLp (tfShiftLp 2 z (reflectEuclideanLp.symm f)),
    hqmp_neg.ae_eq_comp (coeFn_tfShiftLp 2 z (reflectEuclideanLp.symm f)),
    hqmp_neg.ae_eq_comp (hqmp_sub.ae_eq_comp hrefl_symm),
    coeFn_tfShiftLp 2 (-z) f] with t h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h3
  rw [h1, h2, h3, h4, show -(-t - phaseSpacePos z) = t - phaseSpacePos (-z) by
    simp [map_neg, sub_eq_add_neg, add_comm]]
  simp [modulateChar_def, inner_neg_left, inner_neg_right]

end SpatialReflection

/-! ### 2. Projective Group Laws and Generator Identifications -/

section ProjectiveLaws

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply' (M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    Matrix.toEuclideanLin (M * N) z = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N z) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Projective composition law for `metaplecticLp`**: for `A, B : Matrix.symplecticGroup ι ℝ`,
there exists a unimodular scalar `c : ℂ` (`‖c‖ = 1`) such that
`metaplecticLp (A * B) f = c • metaplecticLp A (metaplecticLp B f)` for all `f`. -/
theorem metaplecticLp_mul_eq_smul (A B : Matrix.symplecticGroup ι ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp (A * B) f = c • metaplecticLp A (metaplecticLp B f) := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp (A * B)) ((metaplecticLp B).trans (metaplecticLp A)) fun z f ↦ by
      have hsymm :
          ((metaplecticLp B).trans (metaplecticLp A)).symm f =
            (metaplecticLp B).symm ((metaplecticLp A).symm f) := by
        apply ((metaplecticLp B).trans (metaplecticLp A)).injective
        simp
      rw [hsymm, LinearIsometryEquiv.trans_apply, metaplecticLp_tfShiftLp_conj,
        metaplecticLp_tfShiftLp_conj, metaplecticLp_tfShiftLp_conj,
        Submonoid.coe_mul, toEuclideanLin_mul_apply']
  exact ⟨c, hc⟩

/-- **Projective inverse law for `metaplecticLp`**: for `A : Matrix.symplecticGroup ι ℝ`, there
exists a unimodular scalar `c : ℂ` (`‖c‖ = 1`) such that
`metaplecticLp A⁻¹ f = c • (metaplecticLp A).symm f` for all `f`. -/
theorem metaplecticLp_inv_eq_smul (A : Matrix.symplecticGroup ι ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp A⁻¹ f = c • (metaplecticLp A).symm f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp A⁻¹) (metaplecticLp A).symm fun z f ↦ by
      rw [LinearIsometryEquiv.symm_symm, metaplecticLp_tfShiftLp_conj,
        metaplecticLp_symm_tfShiftLp_conj]
  exact ⟨c, hc⟩

/-- On the identity matrix `1 : Matrix.symplecticGroup ι ℝ`, `metaplecticLp 1` is a unimodular
scalar multiple of the identity operator. -/
theorem metaplecticLp_one_eq_smul :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp (1 : Matrix.symplecticGroup ι ℝ) f = c • f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_id_of_commute_tfShiftLp
    (metaplecticLp (1 : Matrix.symplecticGroup ι ℝ)) fun z f ↦ by
      rw [metaplecticLp_tfShiftLp, OneMemClass.coe_one]
      congr 1
      ext k
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.one_mulVec]
  exact ⟨c, hc⟩

/-- On a lower symplectic shear `Matrix.lowerSymplecticShear C` (`C.IsSymm`), `metaplecticLp`
coincides with `chirpLp C` up to a unimodular phase factor. -/
theorem metaplecticLp_lowerSymplecticShear_eq_smul {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp
          ⟨Matrix.lowerSymplecticShear C,
            Matrix.lowerSymplecticShear_mem_symplecticGroup_iff.mpr hC⟩ f =
          c • chirpLp C f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨Matrix.lowerSymplecticShear C,
      Matrix.lowerSymplecticShear_mem_symplecticGroup_iff.mpr hC⟩)
    (chirpLp C) fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj, chirpLp_tfShiftLp_conj hC]
  exact ⟨c, hc⟩

/-- On an upper symplectic shear `Matrix.upperSymplecticShear B` (`B.IsSymm`), `metaplecticLp`
coincides with `upperChirpLp B` up to a unimodular phase factor. -/
theorem metaplecticLp_upperSymplecticShear_eq_smul {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp
          ⟨Matrix.upperSymplecticShear B,
            Matrix.upperSymplecticShear_mem_symplecticGroup_iff.mpr hB⟩ f =
          c • upperChirpLp B f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨Matrix.upperSymplecticShear B,
      Matrix.upperSymplecticShear_mem_symplecticGroup_iff.mpr hB⟩)
    (upperChirpLp B) fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj, upperChirpLp_tfShiftLp_conj hB]
  exact ⟨c, hc⟩

/-- On `stdSymplecticMatrix ι`, `metaplecticLp` coincides with `MeasureTheory.Lp.fourierTransformₗᵢ`
up to a unimodular phase factor. -/
theorem metaplecticLp_stdSymplecticMatrix_eq_smul :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp ⟨stdSymplecticMatrix ι, stdSymplecticMatrix_mem_symplecticGroup ι⟩ f =
          c • MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨stdSymplecticMatrix ι, stdSymplecticMatrix_mem_symplecticGroup ι⟩)
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ) fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj]
      exact (fourier_tfShiftLp_conj z f).symm
  exact ⟨c, hc⟩

/-- On `Matrix.J ι ℝ`, `metaplecticLp` coincides with
`(MeasureTheory.Lp.fourierTransformₗᵢ _ ℂ).symm` up to a unimodular phase factor. -/
theorem metaplecticLp_J_eq_smul :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp ⟨Matrix.J ι ℝ, SymplecticGroup.J_mem ι ℝ⟩ f =
          c • (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ).symm f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨Matrix.J ι ℝ, SymplecticGroup.J_mem ι ℝ⟩)
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ).symm fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj, LinearIsometryEquiv.symm_symm]
      exact (fourierInv_tfShiftLp_conj z f).symm
  exact ⟨c, hc⟩

/-- On a symplectic dilation `Matrix.symplecticDiag L` (`IsUnit L.det`), `metaplecticLp` coincides
with `dilateLinearIsometryEquivLp hL` up to a unimodular phase factor. -/
theorem metaplecticLp_symplecticDiag_eq_smul {L : Matrix ι ι ℝ} (hL : IsUnit L.det) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp ⟨Matrix.symplecticDiag L, Matrix.symplecticDiag_mem_symplecticGroup hL⟩ f =
          c • dilateLinearIsometryEquivLp hL f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨Matrix.symplecticDiag L, Matrix.symplecticDiag_mem_symplecticGroup hL⟩)
    (dilateLinearIsometryEquivLp hL) fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj, dilateLinearIsometryEquivLp_tfShiftLp_conj]
  exact ⟨c, hc⟩

/-- On `-1`, `metaplecticLp` coincides with spatial reflection `reflectEuclideanLp` up to a
unimodular phase factor. -/
theorem metaplecticLp_neg_one_eq_smul :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        metaplecticLp
            ⟨(-1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ), SymplecticGroup.neg_mem (one_mem _)⟩ f =
          c • reflectEuclideanLp f := by
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨(-1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ), SymplecticGroup.neg_mem (one_mem _)⟩)
    reflectEuclideanLp fun z f ↦ by
      rw [metaplecticLp_tfShiftLp_conj, reflectEuclideanLp_tfShiftLp_conj]
      congr 1
      ext k
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.neg_mulVec, Matrix.one_mulVec]
      rfl
  exact ⟨c, hc⟩

end ProjectiveLaws

/-! ### 3. Block-Diagonal Symplectic Tensor Factorization and Partial Fourier Transform -/

section TensorAndPartialFourier

/-- An `L²` tensor product `lpTensor f g` vanishes if and only if `f = 0` or `g = 0`. -/
@[simp, grind =]
theorem lpTensor_eq_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor f g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← norm_eq_zero, norm_lpTensor, mul_eq_zero, norm_eq_zero, norm_eq_zero]

private lemma continuous_lpTensor_left {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    Continuous (fun f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)) ↦ lpTensor f g) := by
  let L : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) :=
    { toFun := fun f ↦ lpTensor f g
      map_add' := fun f₁ f₂ ↦ lpTensor_add_left f₁ f₂ g
      map_smul' := fun c f ↦ lpTensor_smul_left c f g }
  exact (L.mkContinuous ‖g‖ fun f ↦ by
    change ‖lpTensor f g‖ ≤ ‖g‖ * ‖f‖
    rw [norm_lpTensor, mul_comm]).continuous

private lemma continuous_lpTensor_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁))) :
    Continuous (fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂)) ↦ lpTensor f g) := by
  let L : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) :=
    { toFun := fun g ↦ lpTensor f g
      map_add' := fun g₁ g₂ ↦ lpTensor_add_right f g₁ g₂
      map_smul' := fun c g ↦ lpTensor_smul_right c f g }
  exact (L.mkContinuous ‖f‖ fun g ↦ by
    change ‖lpTensor f g‖ ≤ ‖f‖ * ‖g‖
    rw [norm_lpTensor]).continuous

/-- Tensor-product factorization of `L²` symmetric time-frequency shifts:
`ρ(τ(z₁, z₂)) (f ⊗ g) = (ρ(z₁) f) ⊗ (ρ(z₂) g)`. -/
theorem lpTensor_tfShiftLp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (z₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₁)) (z₂ : EuclideanSpace ℝ (ι₂ ⊕ ι₂))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    tfShiftLp 2 (phaseSpaceTensorPerm ι₁ ι₂ (EuclideanSpace.sumEquivProd.symm (z₁, z₂)))
        (lpTensor f g) =
      lpTensor (tfShiftLp 2 z₁ f) (tfShiftLp 2 z₂ g) := by
  let z := phaseSpaceTensorPerm ι₁ ι₂ (EuclideanSpace.sumEquivProd.symm (z₁, z₂))
  have hf_step : ∀ (φ : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
      (g' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))),
      tfShiftLp 2 z (lpTensor (φ.toLp 2) g') =
        lpTensor (tfShiftLp 2 z₁ (φ.toLp 2)) (tfShiftLp 2 z₂ g') := fun φ g' ↦ by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g'
      (isClosed_eq ((tfShiftLp 2 z).continuous.comp (continuous_lpTensor_right (φ.toLp 2)))
        ((continuous_lpTensor_right _).comp (tfShiftLp 2 z₂).continuous)) fun ψ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    rw [lpTensor_toLp, ← toLp_tfShiftSchwartz,
      tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor, ← lpTensor_toLp,
      toLp_tfShiftSchwartz, toLp_tfShiftSchwartz]
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((tfShiftLp 2 z).continuous.comp (continuous_lpTensor_left g))
      ((continuous_lpTensor_left _).comp (tfShiftLp 2 z₁).continuous)) fun φ ↦ hf_step φ g

/-- Direct sum of two phase-space matrices `A₁` on `ι₁ ⊕ ι₁` and `A₂` on `ι₂ ⊕ ι₂`, acting
independently on `(x₁, ω₁)` and `(x₂, ω₂)` in `(ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)`. -/
@[expose] def blockDiagSymplectic {ι₁ ι₂ : Type*}
    (A₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℝ) (A₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A₁.toBlocks₁₁ 0 0 A₂.toBlocks₁₁)
    (Matrix.fromBlocks A₁.toBlocks₁₂ 0 0 A₂.toBlocks₁₂)
    (Matrix.fromBlocks A₁.toBlocks₂₁ 0 0 A₂.toBlocks₂₁)
    (Matrix.fromBlocks A₁.toBlocks₂₂ 0 0 A₂.toBlocks₂₂)

theorem blockDiagSymplectic_def {ι₁ ι₂ : Type*}
    (A₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℝ) (A₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ) :
    blockDiagSymplectic A₁ A₂ =
      Matrix.fromBlocks
        (Matrix.fromBlocks A₁.toBlocks₁₁ 0 0 A₂.toBlocks₁₁)
        (Matrix.fromBlocks A₁.toBlocks₁₂ 0 0 A₂.toBlocks₁₂)
        (Matrix.fromBlocks A₁.toBlocks₂₁ 0 0 A₂.toBlocks₂₁)
        (Matrix.fromBlocks A₁.toBlocks₂₂ 0 0 A₂.toBlocks₂₂) := rfl

/-- `blockDiagSymplectic A₁ A₂` belongs to `Matrix.symplecticGroup (ι₁ ⊕ ι₂) ℝ` whenever `A₁` and
`A₂` are symplectic. -/
theorem blockDiagSymplectic_mem_symplecticGroup {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℝ} {A₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ}
    (h₁ : A₁ ∈ Matrix.symplecticGroup ι₁ ℝ) (h₂ : A₂ ∈ Matrix.symplecticGroup ι₂ ℝ) :
    blockDiagSymplectic A₁ A₂ ∈ Matrix.symplecticGroup (ι₁ ⊕ ι₂) ℝ := by
  rw [blockDiagSymplectic_def, SymplecticGroup.fromBlocks_mem_iff]
  rw [← A₁.fromBlocks_toBlocks, SymplecticGroup.fromBlocks_mem_iff] at h₁
  rw [← A₂.fromBlocks_toBlocks, SymplecticGroup.fromBlocks_mem_iff] at h₂
  rcases h₁ with ⟨h11, h12, h13⟩
  rcases h₂ with ⟨h21, h22, h23⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h11, h21]
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h12, h22]
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, neg_zero, add_zero,
      ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self, h13, h23,
      Matrix.fromBlocks_one]

private lemma blockDiag_isSymm {ι₁ ι₂ : Type*}
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) :
    (Matrix.fromBlocks M₁ 0 0 M₂).IsSymm := by
  simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, h₁.eq, h₂.eq]

private lemma chirpLp_blockDiag_lpTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C₁ : Matrix ι₁ ι₁ ℝ) (C₂ : Matrix ι₂ ι₂ ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    chirpLp (Matrix.fromBlocks C₁ 0 0 C₂) (lpTensor f g) =
      lpTensor (chirpLp C₁ f) (chirpLp C₂ g) := by
  have hqmp1 : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂) z).1) volume volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sumEquivProd ι₁ ι₂).quasiMeasurePreserving
  have hqmp2 : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂) z).2) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_sumEquivProd ι₁ ι₂).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [coeFn_chirpLp (Matrix.fromBlocks C₁ 0 0 C₂) (lpTensor f g),
    coeFn_lpTensor f g, coeFn_lpTensor (chirpLp C₁ f) (chirpLp C₂ g),
    hqmp1.ae_eq_comp (coeFn_chirpLp C₁ f), hqmp2.ae_eq_comp (coeFn_chirpLp C₂ g)]
    with z h1 h2 h3 hf hg
  simp only [Function.comp_apply] at hf hg
  have hq : quadraticChirpFun (Matrix.fromBlocks C₁ 0 0 C₂) z =
      quadraticChirpFun C₁ (EuclideanSpace.sumEquivProd z).1 *
        quadraticChirpFun C₂ (EuclideanSpace.sumEquivProd z).2 := by
    simp only [quadraticChirpFun_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, zero_mul, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [Finset.sum_const_zero, add_zero, zero_add]
    rw [mul_add]
    rfl
  rw [h1, h2, h3, hf, hg, hq]
  ring

private lemma fourier_sumTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (φ : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (ψ : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    𝓕 (sumTensor φ ψ) = sumTensor (𝓕 φ) (𝓕 ψ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, sumTensor_apply_sumEquivProd,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  rw [← integral_prod_mul, ← (measurePreserving_sumEquivProd ι₁ ι₂).integral_comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).toHomeomorph.measurableEmbedding
    (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      (Real.fourierChar (-⟪p.1, (EuclideanSpace.sumEquivProd ξ).1⟫) • φ p.1) *
        (Real.fourierChar (-⟪p.2, (EuclideanSpace.sumEquivProd ξ).2⟫) • ψ p.2))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sumTensor_apply_sumEquivProd]
  have hinner : ⟪z, ξ⟫ =
      ⟪(EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd ξ).1⟫ +
        ⟪(EuclideanSpace.sumEquivProd z).2, (EuclideanSpace.sumEquivProd ξ).2⟫ := by
    simp [PiLp.inner_apply, Fintype.sum_sum_type]
  rw [hinner, neg_add, AddChar.map_add_eq_mul]
  simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
  ring

private lemma fourier_lpTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ (lpTensor f g) =
      lpTensor (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ f)
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ g) := by
  have hf_step : ∀ (φ : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
      (g' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))),
      MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ
          (lpTensor (φ.toLp 2) g') =
        lpTensor (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ (φ.toLp 2))
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ g') := fun φ g' ↦ by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g'
      (isClosed_eq
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ).continuous.comp
          (continuous_lpTensor_right (φ.toLp 2)))
        ((continuous_lpTensor_right _).comp
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ).continuous))
      fun ψ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    change 𝓕 (lpTensor (φ.toLp 2) (ψ.toLp 2)) = lpTensor (𝓕 (φ.toLp 2)) (𝓕 (ψ.toLp 2))
    rw [lpTensor_toLp, SchwartzMap.toLp_fourier_eq, fourier_sumTensor, ← lpTensor_toLp,
      SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq
      ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ).continuous.comp
        (continuous_lpTensor_left g))
      ((continuous_lpTensor_left _).comp
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ).continuous))
    fun φ ↦ hf_step φ g

private lemma fourierInv_lpTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ).symm (lpTensor f g) =
      lpTensor ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ).symm f)
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ).symm g) := by
  apply (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, fourier_lpTensor,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma upperChirpLp_blockDiag_lpTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B₁ : Matrix ι₁ ι₁ ℝ) (B₂ : Matrix ι₂ ι₂ ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    upperChirpLp (Matrix.fromBlocks B₁ 0 0 B₂) (lpTensor f g) =
      lpTensor (upperChirpLp B₁ f) (upperChirpLp B₂ g) := by
  have hinv := fourierInv_lpTensor f g
  have hf := fourier_lpTensor
    (chirpLp (-B₁) ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ).symm f))
    (chirpLp (-B₂) ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ).symm g))
  rw [upperChirpLp_apply, upperChirpLp_apply, upperChirpLp_apply]
  change MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ
      (chirpLp (-Matrix.fromBlocks B₁ 0 0 B₂)
        ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ).symm
          (lpTensor f g))) =
    lpTensor
      (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ
        (chirpLp (-B₁) ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₁) ℂ).symm f)))
      (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ
        (chirpLp (-B₂) ((MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ).symm g)))
  rw [hinv, show -(Matrix.fromBlocks B₁ 0 0 B₂) = Matrix.fromBlocks (-B₁) 0 0 (-B₂) by
    simp [Matrix.fromBlocks_neg], chirpLp_blockDiag_lpTensor, hf]

/-- **Block-diagonal symplectic tensor factorization**: for `A₁ : Matrix.symplecticGroup ι₁ ℝ`
and `A₂ : Matrix.symplecticGroup ι₂ ℝ`, there exists a unimodular scalar `c : ℂ` (`‖c‖ = 1`) such
that
`metaplecticLp (A₁ ⊕ A₂) (lpTensor f g) = c • lpTensor (metaplecticLp A₁ f) (metaplecticLp A₂ g)`
for all `f` and `g`. -/
theorem metaplecticLp_blockDiagSymplectic_lpTensor_eq_smul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁ : Matrix.symplecticGroup ι₁ ℝ) (A₂ : Matrix.symplecticGroup ι₂ ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
        (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))),
        metaplecticLp
            ⟨blockDiagSymplectic A₁.1 A₂.1,
              blockDiagSymplectic_mem_symplecticGroup A₁.2 A₂.2⟩ (lpTensor f g) =
          c • lpTensor (metaplecticLp A₁ f) (metaplecticLp A₂ g) := by
  obtain ⟨hB₁1, hC₁1, hB₂1, hC₂1, hB₃1, hfac1⟩ := fiveShearTuple_spec A₁
  obtain ⟨hB₁2, hC₁2, hB₂2, hC₂2, hB₃2, hfac2⟩ := fiveShearTuple_spec A₂
  set t₁ := fiveShearTuple A₁
  set t₂ := fiveShearTuple A₂
  let U_diag : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) :=
    (upperChirpLp (Matrix.fromBlocks t₁.2.2.2.2 0 0 t₂.2.2.2.2)).trans
      ((chirpLp (Matrix.fromBlocks t₁.2.2.2.1 0 0 t₂.2.2.2.1)).trans
        ((upperChirpLp (Matrix.fromBlocks t₁.2.2.1 0 0 t₂.2.2.1)).trans
          ((chirpLp (Matrix.fromBlocks t₁.2.1 0 0 t₂.2.1)).trans
            (upperChirpLp (Matrix.fromBlocks t₁.1 0 0 t₂.1)))))
  have hfac_diag :
      blockDiagSymplectic A₁.1 A₂.1 =
        Matrix.upperSymplecticShear (Matrix.fromBlocks t₁.1 0 0 t₂.1) *
          Matrix.lowerSymplecticShear (Matrix.fromBlocks t₁.2.1 0 0 t₂.2.1) *
          Matrix.upperSymplecticShear (Matrix.fromBlocks t₁.2.2.1 0 0 t₂.2.2.1) *
          Matrix.lowerSymplecticShear (Matrix.fromBlocks t₁.2.2.2.1 0 0 t₂.2.2.2.1) *
          Matrix.upperSymplecticShear (Matrix.fromBlocks t₁.2.2.2.2 0 0 t₂.2.2.2.2) := by
    rw [blockDiagSymplectic_def, hfac1, hfac2]
    ext (i | j) (k | l) <;>
      simp [Matrix.upperSymplecticShear_def, Matrix.lowerSymplecticShear_def,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.add_mul, Matrix.mul_assoc]
  obtain ⟨c, ⟨hc, hU⟩, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp
    (metaplecticLp ⟨blockDiagSymplectic A₁.1 A₂.1,
      blockDiagSymplectic_mem_symplecticGroup A₁.2 A₂.2⟩)
    U_diag fun z h ↦ by
      have hsymm : U_diag.symm h =
          (upperChirpLp (Matrix.fromBlocks t₁.2.2.2.2 0 0 t₂.2.2.2.2)).symm
            ((chirpLp (Matrix.fromBlocks t₁.2.2.2.1 0 0 t₂.2.2.2.1)).symm
              ((upperChirpLp (Matrix.fromBlocks t₁.2.2.1 0 0 t₂.2.2.1)).symm
                ((chirpLp (Matrix.fromBlocks t₁.2.1 0 0 t₂.2.1)).symm
                  ((upperChirpLp (Matrix.fromBlocks t₁.1 0 0 t₂.1)).symm h)))) := by
        apply U_diag.injective
        simp [U_diag]
      rw [metaplecticLp_tfShiftLp_conj, hsymm]
      dsimp only [U_diag, LinearIsometryEquiv.trans_apply]
      rw [upperChirpLp_tfShiftLp_conj (blockDiag_isSymm hB₃1 hB₃2),
        chirpLp_tfShiftLp_conj (blockDiag_isSymm hC₂1 hC₂2),
        upperChirpLp_tfShiftLp_conj (blockDiag_isSymm hB₂1 hB₂2),
        chirpLp_tfShiftLp_conj (blockDiag_isSymm hC₁1 hC₁2),
        upperChirpLp_tfShiftLp_conj (blockDiag_isSymm hB₁1 hB₁2),
        ← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply',
        ← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply', ← hfac_diag]
  refine ⟨c, hc, fun f g ↦ ?_⟩
  rw [hU (lpTensor f g)]
  congr 1
  dsimp only [U_diag, LinearIsometryEquiv.trans_apply]
  rw [upperChirpLp_blockDiag_lpTensor, chirpLp_blockDiag_lpTensor,
    upperChirpLp_blockDiag_lpTensor, chirpLp_blockDiag_lpTensor,
    upperChirpLp_blockDiag_lpTensor, metaplecticLp_def A₁, metaplecticLp_def A₂]
  rfl

/-- Symplectic matrix `blockDiagSymplectic 1 (stdSymplecticMatrix ι₂)` implementing the partial
Fourier transform on the second factor `EuclideanSpace ℝ ι₂`. -/
@[expose] def partialFourierSymplectic (ι₁ ι₂ : Type*) [DecidableEq ι₁] [DecidableEq ι₂] :
    Matrix ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
  blockDiagSymplectic (1 : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℝ) (stdSymplecticMatrix ι₂)

theorem partialFourierSymplectic_def (ι₁ ι₂ : Type*) [DecidableEq ι₁] [DecidableEq ι₂] :
    partialFourierSymplectic ι₁ ι₂ =
      blockDiagSymplectic (1 : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℝ) (stdSymplecticMatrix ι₂) := rfl

theorem partialFourierSymplectic_mem_symplecticGroup (ι₁ ι₂ : Type*)
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] :
    partialFourierSymplectic ι₁ ι₂ ∈ Matrix.symplecticGroup (ι₁ ⊕ ι₂) ℝ :=
  blockDiagSymplectic_mem_symplecticGroup (one_mem _) (stdSymplecticMatrix_mem_symplecticGroup ι₂)

private lemma exists_partialFourier_phase (ι₁ ι₂ : Type*)
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
        (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))),
        metaplecticLp
            ⟨partialFourierSymplectic ι₁ ι₂,
              partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩ (lpTensor f g) =
          c • lpTensor f (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ g) := by
  obtain ⟨c₁₂, hc₁₂, h₁₂⟩ := metaplecticLp_blockDiagSymplectic_lpTensor_eq_smul
    (1 : Matrix.symplecticGroup ι₁ ℝ)
    ⟨stdSymplecticMatrix ι₂, stdSymplecticMatrix_mem_symplecticGroup ι₂⟩
  obtain ⟨c₁, hc₁, h₁⟩ := metaplecticLp_one_eq_smul (ι := ι₁)
  obtain ⟨c₂, hc₂, h₂⟩ := metaplecticLp_stdSymplecticMatrix_eq_smul (ι := ι₂)
  have hsub :
      (⟨partialFourierSymplectic ι₁ ι₂,
          partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩ :
        Matrix.symplecticGroup (ι₁ ⊕ ι₂) ℝ) =
      ⟨blockDiagSymplectic (1 : Matrix.symplecticGroup ι₁ ℝ).1
          (⟨stdSymplecticMatrix ι₂, stdSymplecticMatrix_mem_symplecticGroup ι₂⟩ :
            Matrix.symplecticGroup ι₂ ℝ).1,
        blockDiagSymplectic_mem_symplecticGroup (one_mem _)
          (stdSymplecticMatrix_mem_symplecticGroup ι₂)⟩ :=
    Subtype.ext rfl
  refine ⟨c₁₂ * c₁ * c₂, by simp [hc₁₂, hc₁, hc₂], fun f g ↦ ?_⟩
  rw [hsub, h₁₂ f g, h₁ f, h₂ g, lpTensor_smul_left, lpTensor_smul_right,
    smul_smul, smul_smul, mul_assoc]

/-- Unitary partial Fourier transform `I ⊗ 𝓕₂` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))`, normalized so that
`partialFourierLp (lpTensor f g) = lpTensor f (𝓕₂ g)` without extra phase factors. -/
noncomputable def partialFourierLp (ι₁ ι₂ : Type*)
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) :=
  let c := Classical.choose (exists_partialFourier_phase ι₁ ι₂)
  have hc : ‖c‖ = 1 := (Classical.choose_spec (exists_partialFourier_phase ι₁ ι₂)).1
  have hc_ne : c⁻¹ ≠ 0 := inv_ne_zero (by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero)
  { ((metaplecticLp ⟨partialFourierSymplectic ι₁ ι₂,
        partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩).toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℂ _ c⁻¹ hc_ne)) with
    norm_map' := fun h ↦ by
      simp only [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, norm_inv, hc, inv_one, one_mul,
        metaplecticLp_norm_eq] }

/-- On elementary tensors `lpTensor f g`, `partialFourierLp` acts as `I ⊗ 𝓕₂`. -/
@[simp, grind =]
theorem partialFourierLp_lpTensor {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    partialFourierLp ι₁ ι₂ (lpTensor f g) =
      lpTensor f (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι₂) ℂ g) := by
  let c := Classical.choose (exists_partialFourier_phase ι₁ ι₂)
  have hc : ‖c‖ = 1 := (Classical.choose_spec (exists_partialFourier_phase ι₁ ι₂)).1
  have hspec := (Classical.choose_spec (exists_partialFourier_phase ι₁ ι₂)).2 f g
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero
  change c⁻¹ • metaplecticLp ⟨partialFourierSymplectic ι₁ ι₂,
      partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩ (lpTensor f g) = _
  rw [hspec, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- `partialFourierLp` intertwines `tfShiftLp 2 z` with `partialFourierSymplectic ι₁ ι₂`. -/
theorem partialFourierLp_tfShiftLp_conj {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (z : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)))
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))) :
    partialFourierLp ι₁ ι₂ (tfShiftLp 2 z ((partialFourierLp ι₁ ι₂).symm h)) =
      tfShiftLp 2 (Matrix.toEuclideanLin (partialFourierSymplectic ι₁ ι₂) z) h := by
  let c := Classical.choose (exists_partialFourier_phase ι₁ ι₂)
  have hc : ‖c‖ = 1 := (Classical.choose_spec (exists_partialFourier_phase ι₁ ι₂)).1
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero
  have happly : ∀ u, partialFourierLp ι₁ ι₂ u =
      c⁻¹ • metaplecticLp ⟨partialFourierSymplectic ι₁ ι₂,
        partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩ u := fun _ ↦ rfl
  have hsymm : ∀ u, (partialFourierLp ι₁ ι₂).symm u =
      (metaplecticLp ⟨partialFourierSymplectic ι₁ ι₂,
        partialFourierSymplectic_mem_symplecticGroup ι₁ ι₂⟩).symm (c • u) := fun u ↦ by
    apply (partialFourierLp ι₁ ι₂).injective
    rw [LinearIsometryEquiv.apply_symm_apply, happly,
      LinearIsometryEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [happly, hsymm]
  simp only [map_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, metaplecticLp_tfShiftLp_conj]

end TensorAndPartialFourier

/-! ### 4. Complex Conjugation Involution on Symplectic Matrices and `metaplecticLp` -/

section ComplexConjugation

/-- Phase-space conjugation involution `fromBlocks A₁₁ (-A₁₂) (-A₂₁) A₂₂` induced by complex
conjugation `f ↦ star f`. -/
@[expose] def conjSymplectic {ι : Type*} (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A.toBlocks₁₁ (-A.toBlocks₁₂) (-A.toBlocks₂₁) A.toBlocks₂₂

theorem conjSymplectic_def {ι : Type*} (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    conjSymplectic A =
      Matrix.fromBlocks A.toBlocks₁₁ (-A.toBlocks₁₂) (-A.toBlocks₂₁) A.toBlocks₂₂ := rfl

/-- `conjSymplectic` preserves `Matrix.symplecticGroup ι ℝ`. -/
theorem conjSymplectic_mem_symplecticGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hA : A ∈ Matrix.symplecticGroup ι ℝ) :
    conjSymplectic A ∈ Matrix.symplecticGroup ι ℝ := by
  rw [conjSymplectic_def, SymplecticGroup.fromBlocks_mem_iff]
  rw [← A.fromBlocks_toBlocks, SymplecticGroup.fromBlocks_mem_iff] at hA
  rcases hA with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg Neg.neg h1
  · simpa using congrArg Neg.neg h2
  · simpa using h3

/-- Under `Matrix.symplecticUnitary`, complex conjugation of a unitary matrix corresponds to
`conjSymplectic`: `conjSymplectic (symplecticUnitary U) = symplecticUnitary (U.map star)`. -/
theorem conjSymplectic_symplecticUnitary {ι : Type*} (U : Matrix ι ι ℂ) :
    conjSymplectic (Matrix.symplecticUnitary U) = Matrix.symplecticUnitary (U.map star) := by
  ext (i | i) (j | j) <;> simp [conjSymplectic_def, Matrix.symplecticUnitary_def]

private lemma star_tfShiftLp {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    star (tfShiftLp 2 z f) =
      tfShiftLp 2 (phaseSpaceMk (phaseSpacePos z) (-phaseSpaceFreq z)) (star f) := by
  have hqmp :=
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ ι)) (phaseSpacePos z))
      |>.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (tfShiftLp 2 z f), coeFn_tfShiftLp 2 z f,
    coeFn_tfShiftLp 2 (phaseSpaceMk (phaseSpacePos z) (-phaseSpaceFreq z)) (star f),
    hqmp.ae_eq_comp (Lp.coeFn_star f)] with t h1 h2 h3 h4
  simp only [Pi.star_apply, Function.comp_apply] at h1 h4
  rw [h1, h2, h3, phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk, h4]
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, star_modulateChar]
  congr 2
  simp [Complex.conj_I, inner_neg_left]

private lemma conj_metaplecticLp_tfShiftLp_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.symplecticGroup ι ℝ) (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    star (metaplecticLp A
        (star (tfShiftLp 2 z (star ((metaplecticLp A).symm (star f)))))) =
      tfShiftLp 2 (Matrix.toEuclideanLin (conjSymplectic A.1) z) f := by
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hS_apply : ∀ w : EuclideanSpace ℝ (ι ⊕ ι),
      Matrix.toEuclideanLin S w = phaseSpaceMk (phaseSpacePos w) (-phaseSpaceFreq w) := fun w ↦ by
    ext k
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    cases k with
    | inl i =>
      simp [S, phaseSpaceMk_apply_inl, phaseSpacePos_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
    | inr i =>
      simp [S, phaseSpaceMk_apply_inr, phaseSpaceFreq_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
  have hSAS : S * A.1 * S = conjSymplectic A.1 := by
    conv_lhs => rw [← A.1.fromBlocks_toBlocks]
    simp [S, conjSymplectic_def, Matrix.fromBlocks_multiply]
  have hst1 := star_tfShiftLp z (star ((metaplecticLp A).symm (star f)))
  rw [star_star] at hst1
  rw [hst1, ← hS_apply, metaplecticLp_tfShiftLp_conj, star_tfShiftLp, star_star, ← hS_apply,
    ← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply', hSAS]

/-- **Complex conjugation symmetry of `metaplecticLp`**: for `A : Matrix.symplecticGroup ι ℝ`,
there exists a unimodular scalar `c : ℂ` (`‖c‖ = 1`) such that
`star (metaplecticLp A f) = c • metaplecticLp (conjSymplectic A) (star f)` for all `f`. -/
theorem star_metaplecticLp_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.symplecticGroup ι ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        star (metaplecticLp A f) =
          c • metaplecticLp
            ⟨conjSymplectic A.1, conjSymplectic_mem_symplecticGroup A.2⟩ (star f) := by
  let U₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
    { toLinearEquiv :=
        { toFun := fun f ↦ star (metaplecticLp A (star f))
          invFun := fun f ↦ star ((metaplecticLp A).symm (star f))
          left_inv := fun f ↦ by simp
          right_inv := fun f ↦ by simp
          map_add' := fun f g ↦ by simp [star_add]
          map_smul' := fun a f ↦ by simp [star_smul] }
      norm_map' := fun f ↦ by simp [norm_star] }
  have hU₁ : ∀ u, U₁ u = star (metaplecticLp A (star u)) := fun _ ↦ rfl
  have hU₁_symm : ∀ u, U₁.symm u = star ((metaplecticLp A).symm (star u)) := fun _ ↦ rfl
  obtain ⟨c, ⟨hc, hU⟩, -⟩ := existsUnique_eq_smul_of_intertwine_tfShiftLp U₁
    (metaplecticLp ⟨conjSymplectic A.1, conjSymplectic_mem_symplecticGroup A.2⟩)
    fun z f ↦ by
      rw [hU₁, hU₁_symm, metaplecticLp_tfShiftLp_conj]
      exact conj_metaplecticLp_tfShiftLp_conj A z f
  refine ⟨c, hc, fun f ↦ ?_⟩
  have h := hU (star f)
  simpa [hU₁] using h

end ComplexConjugation

/-! ### 5. Non-vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete non-vacuity and separation witness on `EuclideanSpace ℝ (Fin 1)`: scaling by `2`
is a unitary dilation operator on `L²(ℝ)` whose conjugation action on `tfShiftLp 2` dilates
position by `2` and frequency by `1 / 2`, differing from the identity operator. -/
theorem dilateLinearIsometryEquivLp_fin_one_witness :
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
    ∃ hL : IsUnit L.det,
      dilateLinearIsometryEquivLp hL ≠ LinearIsometryEquiv.refl ℂ _ ∧
      ∀ (x ω : EuclideanSpace ℝ (Fin 1))
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
        dilateLinearIsometryEquivLp hL
            (tfShiftLp 2 (phaseSpaceMk x ω) ((dilateLinearIsometryEquivLp hL).symm f)) =
          tfShiftLp 2 (Matrix.toEuclideanLin (Matrix.symplecticDiag L) (phaseSpaceMk x ω)) f := by
  let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  have hL : IsUnit L.det := by
    rw [Matrix.det_diagonal]
    norm_num
  refine ⟨hL, fun hrefl ↦ ?_, fun x ω f ↦ dilateLinearIsometryEquivLp_tfShiftLp_conj hL _ f⟩
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := φ.toLp 2
  have hval : dilateLinearIsometryEquivLp hL g = g := congrArg (fun e ↦ e g) hrefl
  have hae : (⇑(dilateLinearIsometryEquivLp hL g) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      (g : EuclideanSpace ℝ (Fin 1) → ℂ) := by
    rw [hval]
  have h4 :=
    (QuasiMeasurePreserving.of_map_le_smul (euclideanMatrixCLE hL).symm.continuous.measurable
      (map_volume_euclideanMatrixCLE_symm hL)).ae_eq_comp (φ.coeFn_toLp 2 volume)
  change ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
    (φ.toLp 2 volume : EuclideanSpace ℝ (Fin 1) → ℂ) (Matrix.toEuclideanLin L⁻¹ t) =
      φ (Matrix.toEuclideanLin L⁻¹ t) at h4
  have hdiff : ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * φ (Matrix.toEuclideanLin L⁻¹ t) = φ t := by
    filter_upwards [coeFn_dilateLinearIsometryEquivLp hL g, hae, φ.coeFn_toLp 2 volume, h4]
      with t h1 h2 h3 h4
    rw [← h4, ← h1, h2, h3]
  have hcont : Continuous fun t : EuclideanSpace ℝ (Fin 1) ↦
      ((|L.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * φ (Matrix.toEuclideanLin L⁻¹ t) := by
    have hlin : Continuous (Matrix.toEuclideanLin L⁻¹) :=
      (Matrix.toEuclideanLin L⁻¹).toContinuousLinearMap.continuous
    exact continuous_const.mul (φ.continuous.comp hlin)
  have heq0 := congrFun ((Continuous.ae_eq_iff_eq volume hcont φ.continuous).mp hdiff) 0
  simp [L, φ] at heq0
  have hlt : (2 : ℝ) ^ (-(2⁻¹ : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

end Witnesses

end Metaplectic

end
end
