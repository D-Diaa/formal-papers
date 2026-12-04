/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DiskUniformization.Defs

import PaperLib.Geometry.Riemannian.DiskUniformization.AmbientExtension
import PaperLib.Geometry.Riemannian.DiskUniformization.BoundaryRegularity

/-!
# Smooth Uniformization of the Closed Riemannian Disk up to the Boundary

Proves global smooth isothermal (conformal) coordinates up to the unit-circle boundary for an
arbitrary smooth (`C^∞`) Riemannian metric `g` on `Metric.closedBall (0 : ℂ) 1` (modeled as a
smooth manifold with boundary on `𝓡∂ 2`):

1. By `Manifold.exists_conformal_openEmbedding_of_closedDiskMetric`, `g` extends across the
   boundary circle to a globally positive-definite smooth Riemannian metric on `ℂ` whose isothermal
   Riemann surface embeds conformally via a smooth orientation-preserving open embedding `W : ℂ → ℂ`
   (`0 < LinearMap.det (fderiv ℝ W w).toLinearMap`) with smooth conformal factor `κ > 0` along
   `Metric.closedBall (0 : ℂ) 1`.
2. By `Manifold.exists_smooth_riemannMap_of_openEmbedding` (combining Carathéodory boundary
   extension, higher-order Kellogg–Warschawski interior regularity on `W '' Metric.ball (0 : ℂ) 1`,
   and Hestenes smooth boundary inversion), the Riemann map from `Metric.ball (0 : ℂ) 1` onto
   `W '' Metric.ball (0 : ℂ) 1` pulls back through `W` to a global smooth self-diffeomorphism
   `φ` of `Metric.closedBall (0 : ℂ) 1` satisfying `dW_{φ(z)} ∘ dι_{φ(z)} ∘ dφ_z = F₁(z) • dι_z`
   with smooth nowhere-vanishing boundary-regular derivative `F₁`.
3. Combining the conformal pullback identity for `W` with `|F₁(z)|² > 0` and `det_ℝ(dW_{φ(z)}) > 0`
   shows that `φ` is conformal from `flatComplexDiskMetric` to `g` with smooth conformal factor
   `c(z) = ‖F₁(z)‖² / κ(φ(z)) > 0` and globally preserves `flatComplexDiskOrientation`.

## Main declarations

* `Manifold.smooth_closedDisk_uniformization`: every smooth Riemannian metric `g` on
  `Metric.closedBall (0 : ℂ) 1` admits a global smooth orientation-preserving conformal
  self-diffeomorphism from `flatComplexDiskMetric` to `g`.
-/

public section

noncomputable section

open Bundle Manifold Metric TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

private lemma det_mulLeft_complex_pos {w : ℂ} (hw : w ≠ 0) :
    0 < LinearMap.det (LinearMap.mulLeft ℝ w) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    Complex.mul_I_re, Complex.mul_I_im]
  have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  linarith

/-- **Smooth Uniformization of the Closed Riemannian Disk up to the Boundary**
(Korn 1914; Lichtenstein 1916; Chern 1955; Kellogg 1912; Warschawski 1932, 1961; Pommerenke 1992,
Theorem 3.6; Taylor 2011, *Partial Differential Equations I*, 2nd ed., §5.10):

For every smooth (`C^∞`) Riemannian metric `g` on the closed unit disk
`Metric.closedBall (0 : ℂ) 1` (modeled as a smooth manifold with boundary on `𝓡∂ 2`), there exists
a smooth self-diffeomorphism `φ` of `Metric.closedBall (0 : ℂ) 1` up to the boundary that is
conformal from the standard flat Euclidean metric `flatComplexDiskMetric` to `g` and globally
orientation-preserving with respect to `flatComplexDiskOrientation`. -/
theorem smooth_closedDisk_uniformization
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) : Metric.closedBall (0 : ℂ) 1 → Type _)) :
    ∃ φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1,
      IsConformalDiffeomorph flatComplexDiskMetric g φ ∧
      φ.IsOrientationPreserving flatComplexDiskOrientation flatComplexDiskOrientation := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨W, κ, hW_cd, hW_open, hW_det, hκ_cd, hκ_pos, hW_conf⟩ :=
    exists_conformal_openEmbedding_of_closedDiskMetric g
  have hW_inj : ∀ w : ℂ, Function.Injective (fderiv ℝ W w) := fun w ↦
    LinearMap.ker_eq_bot.mp
      (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (hW_det w).ne'))
  obtain ⟨-, F₁, φ, hF₁_cd, hF₁_ne, -, hintertwine⟩ :=
    exists_smooth_riemannMap_of_openEmbedding hW_cd hW_open hW_inj
  refine ⟨φ, ?_, ?_⟩
  · let c (z : Metric.closedBall (0 : ℂ) 1) : ℝ := inner ℝ (F₁ z.val) (F₁ z.val) / κ (φ z)
    have hsq_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ inner ℝ w w) :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℂ)).contDiff.comp (contDiff_id.prodMk contDiff_id)
    have hnum_cd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z : Metric.closedBall (0 : ℂ) 1 ↦
        inner ℝ (F₁ z.val) (F₁ z.val)) := hsq_cd.contMDiff.comp hF₁_cd
    have hden_cd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z ↦ κ (φ z)) := hκ_cd.comp φ.contMDiff
    have hc_cd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c :=
      fun z ↦ (hnum_cd z).div₀ (hden_cd z) (hκ_pos (φ z)).ne'
    have hc_pos : ∀ z, 0 < c z := fun z ↦
      div_pos (real_inner_self_pos.mpr (hF₁_ne z)) (hκ_pos (φ z))
    refine ⟨c, hc_cd, hc_pos, fun z v₁ v₂ ↦ ?_⟩
    have hconf := hW_conf (φ z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ z v₁) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ z v₂)
    rw [hintertwine z v₁, hintertwine z v₂] at hconf
    have hmul_inner : inner ℝ (F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v₁)
          (F₁ z.val * subtypeValClosedBallTangentEquiv (n := 2) z v₂) =
        inner ℝ (F₁ z.val) (F₁ z.val) * flatComplexDiskMetric.inner z v₁ v₂ := by
      rw [flatComplexDiskMetric_inner_tangentEquiv]
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hmul_inner] at hconf
    have hκ0 : κ (φ z) ≠ 0 := (hκ_pos (φ z)).ne'
    dsimp only [c]
    field_simp [hκ0]
    linear_combination -hconf
  · intro z
    let ez := subtypeValClosedBallTangentEquiv (n := 2) z
    let epz := subtypeValClosedBallTangentEquiv (n := 2) (φ z)
    let L_W : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ W (φ z).val).toLinearMap
        ⟨hW_inj (φ z).val, LinearMap.injective_iff_surjective.mp (hW_inj (φ z).val)⟩
        ).toContinuousLinearEquiv
    let L_F : ℂ ≃L[ℝ] ℂ :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun u := F₁ z.val * u
          invFun u := (F₁ z.val)⁻¹ * u
          map_add' := mul_add (F₁ z.val)
          map_smul' r u := by simp [Complex.real_smul, mul_left_comm]
          left_inv := inv_mul_cancel_left₀ (hF₁_ne z)
          right_inv := mul_inv_cancel_left₀ (hF₁_ne z) }
    let T_z : ℂ ≃L[ℝ] ℂ := L_F.trans L_W.symm
    let df : TangentSpace (𝓡∂ 2) z ≃L[ℝ] TangentSpace (𝓡∂ 2) (φ z) :=
      ez.trans (T_z.trans epz.symm)
    have hdf_coe : (df : TangentSpace (𝓡∂ 2) z →L[ℝ] TangentSpace (𝓡∂ 2) (φ z)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) φ z := by
      ext v
      apply epz.injective
      apply L_W.injective
      have h1 : L_W (epz (df v)) = F₁ z.val * ez v := by
        simp [df, T_z, L_F, ez, epz]
      have h2 : L_W (epz (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ z v)) = F₁ z.val * ez v :=
        hintertwine z v
      exact h1.trans h2.symm
    refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
      flatComplexDiskOrientation flatComplexDiskOrientation φ z df hdf_coe).mpr ?_
    let bC : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
    have hbC_or : bC.orientation = Complex.orientation := rfl
    let bz : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) z) := bC.map ez.symm.toLinearEquiv
    let bpz : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (φ z)) := bC.map epz.symm.toLinearEquiv
    have hbz_or : bz.orientation = flatComplexDiskOrientation.orientationAt z := by
      have h := map_orientationAt_flatComplexDiskOrientation z
      have h1 : _root_.Orientation.map (Fin 2) ez.toLinearEquiv bz.orientation =
          Complex.orientation := by
        rw [← Module.Basis.orientation_map]
        have hbm : bz.map ez.toLinearEquiv = bC := by ext i; simp [bz, ez]
        rw [hbm, hbC_or]
      exact (_root_.Orientation.map (Fin 2) ez.toLinearEquiv).injective (h1.trans h.symm)
    have hbpz_or : bpz.orientation = flatComplexDiskOrientation.orientationAt (φ z) := by
      have h := map_orientationAt_flatComplexDiskOrientation (φ z)
      have h1 : _root_.Orientation.map (Fin 2) epz.toLinearEquiv bpz.orientation =
          Complex.orientation := by
        rw [← Module.Basis.orientation_map]
        have hbm : bpz.map epz.toLinearEquiv = bC := by ext i; simp [bpz, epz]
        rw [hbm, hbC_or]
      exact (_root_.Orientation.map (Fin 2) epz.toLinearEquiv).injective (h1.trans h.symm)
    rw [← hbz_or, ← hbpz_or, ← Module.Basis.orientation_map]
    have hmap_eq : bz.map df.toLinearEquiv =
        (bC.map T_z.toLinearEquiv).map epz.symm.toLinearEquiv := by
      ext i; simp [bz, df, ez, epz]
    have hTz_or : _root_.Orientation.map (Fin 2) T_z.toLinearEquiv Complex.orientation =
        Complex.orientation := by
      refine (_root_.Orientation.map_eq_iff_det_pos Complex.orientation T_z.toLinearEquiv
        (by simp [Complex.finrank_real_complex])).mpr ?_
      have hcomp_lin : L_W.toLinearMap.comp (T_z.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
          LinearMap.mulLeft ℝ (F₁ z.val) := by
        ext u; change L_W (L_W.symm (L_F u)) = F₁ z.val * u
        rw [L_W.apply_symm_apply]; rfl
      have hdet_mul := congrArg LinearMap.det hcomp_lin
      rw [LinearMap.det_comp] at hdet_mul
      have hLW_pos : 0 < LinearMap.det L_W.toLinearMap := hW_det (φ z).val
      have hmul_pos : 0 < LinearMap.det (LinearMap.mulLeft ℝ (F₁ z.val)) :=
        det_mulLeft_complex_pos (hF₁_ne z)
      change 0 < LinearMap.det (T_z.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      nlinarith
    have hbpz_map : bpz.orientation =
        _root_.Orientation.map (Fin 2) epz.symm.toLinearEquiv Complex.orientation := by
      change (bC.map epz.symm.toLinearEquiv).orientation = _
      rw [Module.Basis.orientation_map, hbC_or]
    rw [hmap_eq, Module.Basis.orientation_map, Module.Basis.orientation_map, hbC_or,
      hTz_or, hbpz_map]

end Manifold
