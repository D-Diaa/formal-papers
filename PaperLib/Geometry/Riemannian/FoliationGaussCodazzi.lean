/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FoliationConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gauss and Codazzi-Mainardi Equations for Level-Set Foliations

This module proves the Gauss and Codazzi-Mainardi equations for a smooth level-set foliation
metric `g = h(t) + f(x, t)² dt²` on `M × U` (`U ⊆ ℝ` open) under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.LevelSetFoliationMetric.riemannCurvature_horiz_vec`: pointwise Gauss
  equation relating the ambient Riemann curvature tensor on horizontal tangent vectors
  `(tangentSpaceProdEquiv p).symm (·, 0)` to the slice Riemann curvature tensor and `∂_t h`.
* `RiemannianGeometry.LevelSetFoliationMetric.riemannCurvature_horiz_horiz_horiz_horiz`:
  Gauss equation evaluated on horizontal lifts `horizVecField`.
* `RiemannianGeometry.LevelSetFoliationMetric.sliceMetricDerivCovDeriv`: slice covariant
  derivative `(∇^{h_t}_X ∂_t h)(Y, U)` of `∂_t h`, together with its symmetry
  (`sliceMetricDerivCovDeriv_symm`), operator form (`sliceMetricDerivCovDeriv_eq_inner_op`),
  and tensoriality (`sliceMetricDerivCovDeriv_congr`).
* `RiemannianGeometry.LevelSetFoliationMetric.riemannCurvature_horiz_horiz_horiz_unitNormal`:
  Codazzi-Mainardi equation for `Rm^g(X̄, Ȳ, Ū, ν)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

namespace LevelSetFoliationMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Opens ℝ} (F : LevelSetFoliationMetric I M U)

private abbrev prodBundle (F : LevelSetFoliationMetric I M U) :
    RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  ⟨F.metric.toRiemannianMetric⟩

private abbrev prodSmoothBundle (F : LevelSetFoliationMetric I M U) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) := F.prodBundle
    IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) := F.prodBundle
  IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)

private abbrev sliceBundle (F : LevelSetFoliationMetric I M U) (t : U) :
    RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
  ⟨(F.sliceMetric t).toRiemannianMetric⟩

private abbrev sliceSmoothBundle (F : LevelSetFoliationMetric I M U) (t : U) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := F.sliceBundle t
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := F.sliceBundle t
  IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem horizVecField_eq_symm (p : M × U) (Z : Π z : M, TangentSpace I z) :
    horizVecField (U := U) Z p =
      (tangentSpaceProdEquiv p).symm (Z p.1, (0 : TangentSpace 𝓘(ℝ) p.2)) := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, horizVecField_apply,
    tangentSpaceProdEquiv_prodVectorField]
  rfl

/-! ### 1. Second covariant derivative of horizontal lifts and Gauss equation -/

private theorem leviCivita_horiz_leviCivita_horiz (p : M × U)
    {U_vf V_vf X : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U_vf)) (hV : CMDiff ∞ (T% V_vf)) (hX : CMDiff ∞ (T% X)) :
    let _ := F.prodBundle
    let _ := F.prodSmoothBundle
    let _ := F.sliceBundle p.2
    let _ := F.sliceSmoothBundle p.2
    leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
        (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
          (horizVecField X) q (horizVecField V_vf q))
        p (horizVecField U_vf p) =
      (tangentSpaceProdEquiv p).symm
          (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M X y (V_vf y)) p.1 (U_vf p.1),
            0) +
        (-(1 / 2 : ℝ) * (F.lapse p)⁻¹ *
          F.sliceMetricDeriv p (U_vf p.1) (leviCivitaConnection I M X p.1 (V_vf p.1))) •
          F.unitNormal p +
        (mvfderiv (I.prod 𝓘(ℝ))
          (fun q ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹ * F.sliceMetricDeriv q (V_vf q.1) (X q.1))
          p (horizVecField U_vf p)) • F.unitNormal p +
        (-(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (V_vf p.1) (X p.1)) •
          (-F.weingarten p (horizVecField U_vf p)) := by
  dsimp only
  let _ := F.prodBundle; let _ := F.prodSmoothBundle
  let _ := F.sliceBundle p.2; let _ := F.sliceSmoothBundle p.2
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let W : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField X) q (horizVecField V_vf q)
  let c : M × U → ℝ :=
    fun q ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹ * F.sliceMetricDeriv q (V_vf q.1) (X q.1)
  let σ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q := W - c • F.unitNormal
  have hW : CMDiff ∞ (T% W) :=
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).contMDiff_apply
      (contMDiff_horizVecField hV) (contMDiff_horizVecField hX)
  have hc : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ c :=
    (contMDiff_const.mul (F.contMDiff_lapse.inv₀ F.lapse_ne_zero)).mul
      (F.contMDiff_sliceMetricDeriv_apply hV hX)
  have hσ : CMDiff ∞ (T% σ) := hW.sub_section (hc.smul_section F.contMDiff_unitNormal)
  have hS : CMDiff ∞ (T% (fun y : M ↦ leviCivitaConnection I M X y (V_vf y))) :=
    (leviCivitaConnection I M).contMDiff_apply hV hX
  have hσ_slice : ∀ y : M,
      σ (y, p.2) = horizVecField (fun z ↦ leviCivitaConnection I M X z (V_vf z)) (y, p.2) := by
    intro y
    change W (y, p.2) - c (y, p.2) • F.unitNormal (y, p.2) = _
    have hgauss := F.leviCivita_horiz_horiz_eq (p := (y, p.2))
      (hV.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
    dsimp only at hgauss
    rw [show W (y, p.2) = leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
      (horizVecField X) (y, p.2) (horizVecField V_vf (y, p.2)) from rfl, hgauss,
      ← horizVecField_eq_symm (y, p.2) (fun z ↦ leviCivitaConnection I M X z (V_vf z))]
    exact add_sub_cancel_right _ _
  have hcov := (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).isCovariantDerivativeOnUniv
  have hadd := DFunLike.congr_fun
    (hcov.add (hσ.mdifferentiableAt (by simp))
      ((hc.smul_section F.contMDiff_unitNormal).mdifferentiableAt (by simp)))
    (horizVecField U_vf p)
  have hleib := DFunLike.congr_fun
    (hcov.leibniz (F.mdifferentiableAt_unitNormal p) (hc.mdifferentiableAt (by simp)))
    (horizVecField U_vf p)
  have hcongr := leviCivitaConnection_horiz_congr_slice (I := I) (M := M) (U := U)
    (hσ.mdifferentiableAt (by simp))
    ((contMDiff_horizVecField hS).mdifferentiableAt (by simp)) hσ_slice U_vf
  have hgauss2 := F.leviCivita_horiz_horiz_eq (p := p)
    (hU.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
  dsimp only at hgauss2
  have hW_weing : leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (horizVecField U_vf p) =
      -F.weingarten p (horizVecField U_vf p) := by
    rw [F.weingarten_apply]; dsimp only; rw [neg_neg]
  change leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) W p (horizVecField U_vf p) = _
  rw [(sub_add_cancel W (c • F.unitNormal)).symm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hadd hleib
  rw [hadd, hcongr, hgauss2, hleib, hW_weing]
  abel

private theorem riemannCurvature_horiz_smooth [T2Space M] (p : M × U)
    {U_vf V_vf X Y : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U_vf)) (hV : CMDiff ∞ (T% V_vf)) (hX : CMDiff ∞ (T% X)) :
    let _ := F.prodBundle
    let _ := F.prodSmoothBundle
    let _ : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
    let _ := F.sliceBundle p.2
    let _ := F.sliceSmoothBundle p.2
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        (horizVecField U_vf p) (horizVecField V_vf p) (horizVecField X p) (horizVecField Y p) =
      (leviCivitaConnection I M).riemannCurvatureTensor p.1 (U_vf p.1) (V_vf p.1) (X p.1) (Y p.1) +
        (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          (F.sliceMetricDeriv p (U_vf p.1) (X p.1) * F.sliceMetricDeriv p (V_vf p.1) (Y p.1) -
           F.sliceMetricDeriv p (U_vf p.1) (Y p.1) * F.sliceMetricDeriv p (V_vf p.1) (X p.1)) := by
  dsimp only
  let _ := F.prodBundle; let _ := F.prodSmoothBundle
  let _ := F.sliceBundle p.2; let _ := F.sliceSmoothBundle p.2
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  have hInnerSlice (y : M) (u v : TangentSpace I y) :
      inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
  have hterm : ∀ {A B : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      inner ℝ
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
          (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
            (horizVecField X) q (horizVecField B q))
          p (horizVecField A p))
        (horizVecField Y p) =
      inner ℝ
        (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M X y (B y)) p.1 (A p.1))
        (Y p.1) -
      (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        (F.sliceMetricDeriv p (A p.1) (Y p.1) * F.sliceMetricDeriv p (B p.1) (X p.1)) := by
    intro A B hA hB
    have hd := F.leviCivita_horiz_leviCivita_horiz p hA hB hX
    dsimp only at hd
    rw [hd, inner_add_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_neg_left, hInnerProd, hInnerProd, hInnerProd, hInnerSlice,
      F.inner_unitNormal_horiz, F.weingarten_inner_horiz,
      F.inner_eq_of_snd_zero_right (horizVecField_snd Y p),
      ContinuousLinearEquiv.apply_symm_apply, horizVecField_fst]
    have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
    field_simp [hne]; ring
  have hbr : inner ℝ
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField X) p
        (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField U_vf) (horizVecField V_vf) p))
      (horizVecField Y p) =
      inner ℝ (leviCivitaConnection I M X p.1 (mlieBracket I U_vf V_vf p.1)) (Y p.1) := by
    rw [mlieBracket_horizVecField (hU.mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp))]
    have hg := F.leviCivita_horiz_horiz_eq (p := p)
      ((contMDiff_mlieBracket hU hV).mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
    dsimp only at hg
    rw [hg, inner_add_left, inner_smul_left, RCLike.conj_to_real, hInnerProd, hInnerProd,
      F.inner_unitNormal_horiz, F.inner_eq_of_snd_zero_right (horizVecField_snd Y p),
      ContinuousLinearEquiv.apply_symm_apply, horizVecField_fst, ← hInnerSlice]
    ring
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
    curvatureTensor_apply _ p (contMDiff_horizVecField hU) (contMDiff_horizVecField hV)
      (contMDiff_horizVecField hX),
    curvatureTensor_apply _ p.1 hU hV hX,
    curvatureOperator_apply, curvatureOperator_apply,
    inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    hterm hU hV, hterm hV hU, hbr]
  ring

/-- Pointwise Gauss equation on arbitrary horizontal tangent vectors:
`Rm^g((u, 0), (v, 0), (x, 0), (y, 0)) = Rm^{h_t}(u, v, x, y) +
  (1/4) f(p)⁻² (∂_t h(u, x) ∂_t h(v, y) - ∂_t h(u, y) ∂_t h(v, x))`. -/
theorem riemannCurvature_horiz_vec [T2Space M] (p : M × U)
    (u v x y : TangentSpace I p.1) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0))
        ((tangentSpaceProdEquiv p).symm (x, 0))
        ((tangentSpaceProdEquiv p).symm (y, 0)) =
      (leviCivitaConnection I M).riemannCurvatureTensor p.1 u v x y +
        (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          (F.sliceMetricDeriv p u x * F.sliceMetricDeriv p v y -
           F.sliceMetricDeriv p u y * F.sliceMetricDeriv p v x) := by
  dsimp only
  obtain ⟨U_vf, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V_vf, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ x
  obtain ⟨Y, _, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  rw [← horizVecField_eq_symm p U_vf, ← horizVecField_eq_symm p V_vf,
    ← horizVecField_eq_symm p X, ← horizVecField_eq_symm p Y]
  exact F.riemannCurvature_horiz_smooth p hU hV hX

/-- Gauss equation evaluated on horizontal lifts of arbitrary vector fields on `M`. -/
theorem riemannCurvature_horiz_horiz_horiz_horiz [T2Space M] (p : M × U)
    (U_vf V_vf X Y : Π x : M, TangentSpace I x) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        (horizVecField U_vf p) (horizVecField V_vf p) (horizVecField X p) (horizVecField Y p) =
      (leviCivitaConnection I M).riemannCurvatureTensor p.1 (U_vf p.1) (V_vf p.1) (X p.1) (Y p.1) +
        (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          (F.sliceMetricDeriv p (U_vf p.1) (X p.1) * F.sliceMetricDeriv p (V_vf p.1) (Y p.1) -
           F.sliceMetricDeriv p (U_vf p.1) (Y p.1) * F.sliceMetricDeriv p (V_vf p.1) (X p.1)) := by
  dsimp only
  rw [horizVecField_eq_symm p U_vf, horizVecField_eq_symm p V_vf,
    horizVecField_eq_symm p X, horizVecField_eq_symm p Y]
  exact F.riemannCurvature_horiz_vec p (U_vf p.1) (V_vf p.1) (X p.1) (Y p.1)

/-! ### 2. Slice covariant derivative of `∂_t h` and Codazzi-Mainardi equation -/

/-- The slice Levi-Civita covariant derivative `(∇^{h_t}_X ∂_t h)(Y, U)` at `p = (x, t)`. -/
def sliceMetricDerivCovDeriv (p : M × U) (X Y U_vf : Π x : M, TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 (X p.1) -
    F.sliceMetricDeriv p (leviCivitaConnection I M Y p.1 (X p.1)) (U_vf p.1) -
    F.sliceMetricDeriv p (Y p.1) (leviCivitaConnection I M U_vf p.1 (X p.1))

/-- Unapplied definitional formula for `sliceMetricDerivCovDeriv`. -/
theorem sliceMetricDerivCovDeriv_def (p : M × U) :
    F.sliceMetricDerivCovDeriv p = fun X Y U_vf ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 (X p.1) -
        F.sliceMetricDeriv p (leviCivitaConnection I M Y p.1 (X p.1)) (U_vf p.1) -
        F.sliceMetricDeriv p (Y p.1) (leviCivitaConnection I M U_vf p.1 (X p.1)) := by
  rfl

/-- Evaluation formula for `sliceMetricDerivCovDeriv`. -/
@[simp, grind =]
theorem sliceMetricDerivCovDeriv_apply (p : M × U) (X Y U_vf : Π x : M, TangentSpace I x) :
    F.sliceMetricDerivCovDeriv p X Y U_vf =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
       mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 (X p.1) -
         F.sliceMetricDeriv p (leviCivitaConnection I M Y p.1 (X p.1)) (U_vf p.1) -
         F.sliceMetricDeriv p (Y p.1) (leviCivitaConnection I M U_vf p.1 (X p.1))) := by
  rfl

/-- Symmetry of `sliceMetricDerivCovDeriv` in its last two vector-field arguments. -/
theorem sliceMetricDerivCovDeriv_symm (p : M × U) (X Y U_vf : Π x : M, TangentSpace I x) :
    F.sliceMetricDerivCovDeriv p X Y U_vf = F.sliceMetricDerivCovDeriv p X U_vf Y := by
  simp only [sliceMetricDerivCovDeriv_apply]
  have hfun : (fun y : M ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) =
      fun y : M ↦ F.sliceMetricDeriv (y, p.2) (U_vf y) (Y y) :=
    funext fun y ↦ F.sliceMetricDeriv_symm (y, p.2) (Y y) (U_vf y)
  rw [hfun, F.sliceMetricDeriv_symm p _ (U_vf p.1), F.sliceMetricDeriv_symm p (Y p.1) _]
  ring

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_fst_slice_section {V : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q}
    (hV : CMDiff ∞ (T% V)) (t : U) :
    CMDiff ∞ (T% (fun y : M ↦ (tangentSpaceProdEquiv (y, t) (V (y, t))).1)) := by
  have hcomp : ContMDiff I I.tangent ∞
      (tangentMap (I.prod 𝓘(ℝ)) I Prod.fst ∘
        (fun y : M ↦ TotalSpace.mk' (E × ℝ) (y, t) (V (y, t)))) :=
    (contMDiff_fst.contMDiff_tangentMap le_rfl).comp
      (hV.comp (contMDiff_id.prodMk contMDiff_const))
  refine hcomp.congr fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  change ((tangentSpaceProdEquiv (y, t)) (V (y, t))).1 =
    mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (y, t) (V (y, t))
  rw [mfderiv_fst, tangentSpaceProdEquiv_apply]
  rfl

/-- Applying `F.sliceMetricDerivOp (·, t)` to a smooth vector field on `M` yields a smooth vector
field on `M`. -/
theorem contMDiff_sliceMetricDerivOp_apply (t : U) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun y : M ↦ F.sliceMetricDerivOp (y, t) (Y y))) := by
  let _ := F.prodBundle
  let _ := F.prodSmoothBundle
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  let V : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    (fun q : M × U ↦ (2 : ℝ) * F.lapse q) •
      (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal q (horizVecField Y q))
  have hV : CMDiff ∞ (T% V) :=
    (contMDiff_const.mul F.contMDiff_lapse).smul_section
      ((leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).contMDiff_apply
        (contMDiff_horizVecField hY) F.contMDiff_unitNormal)
  refine (contMDiff_fst_slice_section hV t).congr fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  have hW : leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal (y, t)
      (horizVecField Y (y, t)) = -F.weingarten (y, t) (horizVecField Y (y, t)) := by
    rw [F.weingarten_apply]; dsimp only; rw [neg_neg]
  change F.sliceMetricDerivOp (y, t) (Y y) =
    (tangentSpaceProdEquiv (y, t)
      ((2 * F.lapse (y, t)) • leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal (y, t)
        (horizVecField Y (y, t)))).1
  rw [hW, map_smul, map_neg, Prod.smul_fst, Prod.fst_neg,
    (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz (y, t) Y)).1,
    ← neg_smul, smul_smul]
  have hne : F.lapse (y, t) ≠ 0 := F.lapse_ne_zero (y, t)
  have h1 : 2 * F.lapse (y, t) * -(-(1 / 2 : ℝ) * (F.lapse (y, t))⁻¹) = 1 := by field_simp [hne]
  rw [h1, one_smul]

/-- Operator characterization of `sliceMetricDerivCovDeriv`:
`(∇^{h_t}_X ∂_t h)(Y, U) = h_t(∇^{h_t}_X (∂_t h^{op}(Y)) - ∂_t h^{op}(∇^{h_t}_X Y), U)`. -/
theorem sliceMetricDerivCovDeriv_eq_inner_op (p : M × U)
    (X : Π x : M, TangentSpace I x) {Y U_vf : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hU : MDiffAt (T% U_vf) p.1) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    F.sliceMetricDerivCovDeriv p X Y U_vf =
      (F.sliceMetric p.2).inner p.1
        (leviCivitaConnection I M (fun y ↦ F.sliceMetricDerivOp (y, p.2) (Y y)) p.1 (X p.1) -
          F.sliceMetricDerivOp p (leviCivitaConnection I M Y p.1 (X p.1)))
        (U_vf p.1) := by
  dsimp only
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hInnerSlice (y : M) (u v : TangentSpace I y) :
      inner ℝ u v = (F.sliceMetric p.2).inner y u v := rfl
  let X₀ : Π z : M, TangentSpace I z := FiberBundle.extend E (X p.1)
  have hX₀p : X₀ p.1 = X p.1 := FiberBundle.extend_apply_self E (X p.1)
  have hOp : MDiffAt (T% (fun y : M ↦ F.sliceMetricDerivOp (y, p.2) (Y y))) p.1 :=
    (F.contMDiff_sliceMetricDerivOp_apply p.2 hY).mdifferentiableAt (by simp)
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)
  have hmet : mvfderiv I
      (fun y ↦ inner ℝ (F.sliceMetricDerivOp (y, p.2) (Y y)) (U_vf y)) p.1 (X₀ p.1) =
      inner ℝ (leviCivitaConnection I M (fun y ↦ F.sliceMetricDerivOp (y, p.2) (Y y)) p.1
        (X₀ p.1)) (U_vf p.1) +
      inner ℝ (F.sliceMetricDerivOp p (Y p.1))
        (leviCivitaConnection I M U_vf p.1 (X₀ p.1)) := by
    simpa only [innerSL_apply_apply ℝ] using
      ((isMetricCompatible_iff (V := fun z : M ↦ TangentSpace I z)
        (leviCivitaConnection I M)).mp hlc.1
        (FiberBundle.mdifferentiableAt_extend I E (X p.1)) hOp hU)
  have hfun : (fun y : M ↦ inner ℝ (F.sliceMetricDerivOp (y, p.2) (Y y)) (U_vf y)) =
      fun y : M ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y) := by
    funext y; rw [hInnerSlice]; exact F.sliceMetric_inner_sliceMetricDerivOp (y, p.2) (Y y) (U_vf y)
  rw [hfun, hX₀p, hInnerSlice, hInnerSlice, F.sliceMetric_inner_sliceMetricDerivOp] at hmet
  rw [sliceMetricDerivCovDeriv_apply]; dsimp only
  rw [hmet, map_sub, sub_apply, F.sliceMetric_inner_sliceMetricDerivOp]; ring

/-- Tensoriality of `sliceMetricDerivCovDeriv`: on smooth fields `Y, U_vf` (and arbitrary `X`),
`F.sliceMetricDerivCovDeriv p X Y U_vf` depends only on the pointwise values `X p.1`, `Y p.1`,
and `U_vf p.1`. -/
theorem sliceMetricDerivCovDeriv_congr (p : M × U)
    {X₁ X₂ Y₁ Y₂ U₁ U₂ : Π x : M, TangentSpace I x}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂))
    (hU₁ : CMDiff ∞ (T% U₁)) (hU₂ : CMDiff ∞ (T% U₂))
    (hX : X₁ p.1 = X₂ p.1) (hY : Y₁ p.1 = Y₂ p.1) (hU : U₁ p.1 = U₂ p.1) :
    F.sliceMetricDerivCovDeriv p X₁ Y₁ U₁ = F.sliceMetricDerivCovDeriv p X₂ Y₂ U₂ := by
  have h1 : F.sliceMetricDerivCovDeriv p X₁ Y₁ U₁ = F.sliceMetricDerivCovDeriv p X₂ Y₁ U₂ := by
    rw [F.sliceMetricDerivCovDeriv_eq_inner_op p X₁ hY₁ (hU₁.mdifferentiableAt (by simp)),
      F.sliceMetricDerivCovDeriv_eq_inner_op p X₂ hY₁ (hU₂.mdifferentiableAt (by simp)), hX, hU]
  have h2 : F.sliceMetricDerivCovDeriv p X₂ Y₁ U₂ = F.sliceMetricDerivCovDeriv p X₂ Y₂ U₂ := by
    rw [F.sliceMetricDerivCovDeriv_symm p X₂ Y₁ U₂, F.sliceMetricDerivCovDeriv_symm p X₂ Y₂ U₂,
      F.sliceMetricDerivCovDeriv_eq_inner_op p X₂ hU₂ (hY₁.mdifferentiableAt (by simp)),
      F.sliceMetricDerivCovDeriv_eq_inner_op p X₂ hU₂ (hY₂.mdifferentiableAt (by simp)), hY]
  exact h1.trans h2

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_horiz_normalCoeff (p : M × U)
    {X Y U_vf : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hU : CMDiff ∞ (T% U_vf)) :
    mvfderiv (I.prod 𝓘(ℝ))
        (fun q ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹ * F.sliceMetricDeriv q (Y q.1) (U_vf q.1))
        p (horizVecField X p) =
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) *
        F.sliceMetricDeriv p (Y p.1) (U_vf p.1) -
      (1 / 2 : ℝ) * (F.lapse p)⁻¹ *
        mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 (X p.1) := by
  have hc_mdiff : MDiffAt
      (fun q : M × U ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹ * F.sliceMetricDeriv q (Y q.1) (U_vf q.1)) p :=
    ((contMDiff_const.mul (F.contMDiff_lapse.inv₀ F.lapse_ne_zero)).mul
      (F.contMDiff_sliceMetricDeriv_apply hY hU)).mdifferentiableAt (by simp)
  rw [mvfderiv_horizVecField hc_mdiff]
  have hf_slice : MDiffAt (fun y : M ↦ F.lapse (y, p.2)) p.1 :=
    (F.contMDiff_lapse.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hfinv_slice : MDiffAt (fun y : M ↦ (F.lapse (y, p.2))⁻¹) p.1 :=
    ((F.contMDiff_lapse.inv₀ F.lapse_ne_zero).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hderiv_slice : MDiffAt (fun y : M ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 :=
    ((F.contMDiff_sliceMetricDeriv_apply hY hU).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hcf_slice : MDiffAt (fun y : M ↦ -(1 / 2 : ℝ) * (F.lapse (y, p.2))⁻¹) p.1 :=
    (mdifferentiableAt_const (c := -(1 / 2 : ℝ))).mul hfinv_slice
  have hmul := DFunLike.congr_fun (mvfderiv_fun_mul (I := I) hcf_slice hderiv_slice) (X p.1)
  have hconst_mul := DFunLike.congr_fun
    (mvfderiv_const_smul_field (I := I) (fun y : M ↦ (F.lapse (y, p.2))⁻¹) p.1 (-(1 / 2 : ℝ)))
    (X p.1)
  have hdinv : mvfderiv I (fun y : M ↦ (F.lapse (y, p.2))⁻¹) p.1 (X p.1) =
      -(F.lapse p ^ 2)⁻¹ * mvfderiv I (fun y : M ↦ F.lapse (y, p.2)) p.1 (X p.1) := by
    have hcomp := DFunLike.congr_fun
      (mvfderiv_comp p.1 (g := Inv.inv) (f := fun y : M ↦ F.lapse (y, p.2))
        (hasDerivAt_inv (F.lapse_ne_zero p)).differentiableAt.mdifferentiableAt hf_slice)
      (X p.1)
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      (hasDerivAt_inv (F.lapse_ne_zero p)).hasFDerivAt.fderiv,
      ← mvfderiv_apply_eq_mfderiv_apply] at hcomp
    rw [hcomp]
    change mvfderiv I (fun y : M ↦ F.lapse (y, p.2)) p.1 (X p.1) • -(F.lapse p ^ 2)⁻¹ = _
    rw [smul_eq_mul, mul_comm]
  simp only [add_apply, smul_apply, smul_eq_mul] at hmul hconst_mul
  rw [hmul]
  change (-(1 / 2 : ℝ) * (F.lapse p)⁻¹) *
        mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (Y y) (U_vf y)) p.1 (X p.1) +
      F.sliceMetricDeriv p (Y p.1) (U_vf p.1) *
        mvfderiv I ((-(1 / 2 : ℝ)) • fun y ↦ (F.lapse (y, p.2))⁻¹) p.1 (X p.1) = _
  rw [hconst_mul, hdinv]; ring

/-- Codazzi-Mainardi equation for a level-set foliation metric:
`Rm^g(X̄, Ȳ, Ū, ν) = -(1/2) f(p)⁻¹ ((∇^{h_t}_X ∂_t h)(Y, U) - (∇^{h_t}_Y ∂_t h)(X, U))
  + (1/2) f(p)⁻² (X(f) ∂_t h(Y, U) - Y(f) ∂_t h(X, U))`. -/
theorem riemannCurvature_horiz_horiz_horiz_unitNormal [T2Space M] (p : M × U)
    {X Y U_vf : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hU : CMDiff ∞ (T% U_vf)) :
    let _ : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
        (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        (horizVecField X p) (horizVecField Y p) (horizVecField U_vf p) (F.unitNormal p) =
      -(1 / 2 : ℝ) * (F.lapse p)⁻¹ *
        (F.sliceMetricDerivCovDeriv p X Y U_vf - F.sliceMetricDerivCovDeriv p Y X U_vf) +
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        (mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) *
            F.sliceMetricDeriv p (Y p.1) (U_vf p.1) -
         mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) *
            F.sliceMetricDeriv p (X p.1) (U_vf p.1)) := by
  dsimp only
  let _ := F.prodBundle; let _ := F.prodSmoothBundle
  let _ := F.sliceBundle p.2; let _ := F.sliceSmoothBundle p.2
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  have hhorth (v : TangentSpace I p.1) :
      F.metric.inner p ((tangentSpaceProdEquiv p).symm (v, 0)) (F.unitNormal p) = 0 := by
    rw [F.metric.symm, F.inner_eq_zero_of_fst_zero_of_snd_zero (F.unitNormal_fst p)
      (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _))]
  have hterm : ∀ {A B : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      inner ℝ
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
          (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
            (horizVecField U_vf) q (horizVecField B q))
          p (horizVecField A p))
        (F.unitNormal p) =
      -(1 / 2 : ℝ) * (F.lapse p)⁻¹ *
        F.sliceMetricDeriv p (A p.1) (leviCivitaConnection I M U_vf p.1 (B p.1)) +
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (A p.1) *
        F.sliceMetricDeriv p (B p.1) (U_vf p.1) -
      (1 / 2 : ℝ) * (F.lapse p)⁻¹ *
        mvfderiv I (fun y ↦ F.sliceMetricDeriv (y, p.2) (B y) (U_vf y)) p.1 (A p.1) := by
    intro A B hA hB
    have hd := F.leviCivita_horiz_leviCivita_horiz p hA hB hU
    dsimp only at hd
    have hworth : F.metric.inner p (F.weingarten p (horizVecField A p)) (F.unitNormal p) = 0 := by
      rw [F.metric.symm, F.inner_eq_zero_of_fst_zero_of_snd_zero (F.unitNormal_fst p)
        (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p A)).2]
    rw [hd, inner_add_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_neg_left, hInnerProd, hInnerProd, hInnerProd, F.inner_unitNormal_self,
      hhorth, hworth, F.mvfderiv_horiz_normalCoeff p hB hU]
    ring
  have hbr : inner ℝ
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) (horizVecField U_vf) p
        (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) (horizVecField Y) p))
      (F.unitNormal p) =
      -(1 / 2 : ℝ) * (F.lapse p)⁻¹ *
        (F.sliceMetricDeriv p (leviCivitaConnection I M Y p.1 (X p.1)) (U_vf p.1) -
         F.sliceMetricDeriv p (leviCivitaConnection I M X p.1 (Y p.1)) (U_vf p.1)) := by
    rw [mlieBracket_horizVecField (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp))]
    have hg := F.leviCivita_horiz_horiz_eq (p := p)
      ((contMDiff_mlieBracket hX hY).mdifferentiableAt (by simp)) (hU.mdifferentiableAt (by simp))
    dsimp only at hg
    rw [hg, inner_add_left, inner_smul_left, RCLike.conj_to_real, hInnerProd, hInnerProd,
      F.inner_unitNormal_self, hhorth, zero_add, mul_one]
    have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)
    have htors : leviCivitaConnection I M Y p.1 (X p.1) -
        leviCivitaConnection I M X p.1 (Y p.1) = mlieBracket I X Y p.1 :=
      (torsion_eq_zero_iff (leviCivitaConnection I M)).mp hlc.2
        (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    rw [← htors, map_sub, LinearMap.sub_apply]
  rw [riemannCurvatureTensor_apply,
    curvatureTensor_apply _ p (contMDiff_horizVecField hX) (contMDiff_horizVecField hY)
      (contMDiff_horizVecField hU),
    curvatureOperator_apply, inner_sub_left, inner_sub_left,
    hterm hX hY, hterm hY hX, hbr]
  simp only [sliceMetricDerivCovDeriv_apply]
  rw [F.sliceMetricDeriv_symm p (X p.1), F.sliceMetricDeriv_symm p (Y p.1)]
  ring

end LevelSetFoliationMetric

end RiemannianGeometry
