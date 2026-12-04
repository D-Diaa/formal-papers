/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FoliationConnection
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Generalized Riccati Radial Curvature Equation for Level-Set Foliations

This module establishes the radial curvature (generalized Riccati) equation for a smooth
level-set foliation metric `g = h(t) + f(x, t)² dt²` on `M × U` (`U ⊆ ℝ` open), together with
the Weingarten pairing on `[ν, X̄]` and a concrete quadratic-lapse witness, all under standard Lean
axioms.

## Main declarations

* `RiemannianGeometry.LevelSetFoliationMetric.weingarten_mlieBracket_unitNormal_horiz`:
  explicit evaluation `g(W_p([ν, X̄]), Ȳ) = f(p)⁻² X(f_t) Y(f_t)`.
* `RiemannianGeometry.LevelSetFoliationMetric.riemannCurvature_vec_unitNormal_unitNormal_vec`,
  `RiemannianGeometry.LevelSetFoliationMetric.riemannCurvature_horiz_unitNormal_unitNormal_horiz`:
  the generalized Riccati radial curvature identity
  `Rm(v̄, ν, ν, w̄) = (1/2) f⁻² (f⁻¹ ḟ ∂_t h(v, w) - ∂_t² h(v, w) + (1/2) ∂_t h(∂_t h^{op} v, w))
  - f⁻¹ Hess^{h_t}(f_t)(v, w)`.
* `RiemannianGeometry.levelSetFoliation_quadLapse_riccati_witness`: concrete 1D witness on
  `dx² + (x² + 1)² dt²` at `(2, 0)` verifying `Rm(∂_x, ν, ν, ∂_x) = -2 / 5` and
  `g(W([ν, ∂_x]), ∂_x) = 16 / 25`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

private theorem mvfderiv_comp_inv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
    {φ : N' → ℝ} {y : N'} (hφ : MDiffAt φ y) (hφ₀ : φ y ≠ 0) (v : TangentSpace I' y) :
    mvfderiv I' (fun z ↦ (φ z)⁻¹) y v = -(φ y ^ 2)⁻¹ * mvfderiv I' φ y v := by
  have hcomp := DFunLike.congr_fun
    (mvfderiv_comp y (g := Inv.inv) (f := φ)
      (hasDerivAt_inv hφ₀).differentiableAt.mdifferentiableAt hφ) v
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
    (hasDerivAt_inv hφ₀).hasFDerivAt.fderiv, ← mvfderiv_apply_eq_mfderiv_apply] at hcomp
  rw [hcomp]
  change mvfderiv I' φ y v • -(φ y ^ 2)⁻¹ = _
  rw [smul_eq_mul, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U : Opens ℝ}

namespace LevelSetFoliationMetric

variable [IsManifold I ∞ M] (F : LevelSetFoliationMetric I M U)

private abbrev prodBundle (F : LevelSetFoliationMetric I M U) :
    RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  ⟨F.metric.toRiemannianMetric⟩

private abbrev sliceBundle (F : LevelSetFoliationMetric I M U) (t : U) :
    RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
  ⟨(F.sliceMetric t).toRiemannianMetric⟩

private abbrev sliceSmooth1 (F : LevelSetFoliationMetric I M U) (t : U) :
    let _ := F.sliceBundle t
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  let _ := F.sliceBundle t
  IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)

/-! ### 1. Weingarten pairing on the normal-horizontal Lie bracket -/

/-- Weingarten pairing on the Lie bracket `[ν, X̄]` of the unit normal and a horizontal lift:
`g(W_p([ν, X̄]), Ȳ) = f(p)⁻² X(f_t) Y(f_t)`. -/
theorem weingarten_mlieBracket_unitNormal_horiz {p : M × U}
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) p.1) :
    F.metric.inner p
        (F.weingarten p (mlieBracket (I.prod 𝓘(ℝ)) F.unitNormal (horizVecField X) p))
        (horizVecField Y p) =
      (F.lapse p ^ 2)⁻¹ *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) := by
  rw [mlieBracket_swap_apply, F.mlieBracket_horizVecField_unitNormal hX, ← neg_smul, neg_mul,
    neg_neg, map_smul, map_smul, smul_apply, smul_eq_mul,
    F.inner_eq_of_snd_zero_right (horizVecField_snd Y p),
    F.tangentSpaceProdEquiv_weingarten_unitNormal, horizVecField_fst, map_smul, smul_apply,
    smul_eq_mul, F.sliceMetric_inner_sliceGradientLapse]
  have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
  field_simp [hne]

/-! ### 2. Generalized Riccati / radial curvature equation -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem horizVecField_eq_symm (p : M × U) (X : Π x : M, TangentSpace I x) :
    (tangentSpaceProdEquiv p).symm (X p.1, 0) = horizVecField (U := U) X p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (horizVecField_fst X p).symm (horizVecField_snd X p).symm

private theorem sliceGradientLapse_slice_contMDiff (t : U) :
    ContMDiff I I.tangent ∞ (T% (fun y : M ↦ F.sliceGradientLapse (y, t))) := by
  let _ := F.sliceBundle t
  let _ := Bundle.instIsContMDiffRiemannianBundle (F.sliceMetric t)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hf : ContMDiff I 𝓘(ℝ) (∞ + 1) (fun y : M ↦ F.lapse (y, t)) :=
    (F.contMDiff_lapse.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)
  exact (TauCeti.Manifold.contMDiff_mgradient (n := ∞) hf).congr fun y ↦
    TotalSpace.ext rfl (heq_of_eq (by dsimp only; exact F.sliceGradientLapse_def (y, t)))

private theorem inner_leviCivita_horiz_unitNormal_unitNormal {p : M × U}
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) p.1) :
    let _ := F.prodBundle
    let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
    inner ℝ
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
          (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal q (F.unitNormal q))
          p (horizVecField X p))
        (horizVecField Y p) =
      (F.lapse p ^ 2)⁻¹ *
          mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) *
          mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) -
        (F.lapse p)⁻¹ *
          (let _ := F.sliceBundle p.2; let _ := F.sliceSmooth1 p.2
           TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) (Y p.1)) := by
  dsimp only
  let _ := F.prodBundle; let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  let cov := leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
  let σ₁ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    fun q ↦ cov F.unitNormal q (F.unitNormal q)
  have hσ₁ : MDiffAt (T% σ₁) p :=
    (cov.contMDiff_apply F.contMDiff_unitNormal F.contMDiff_unitNormal).mdifferentiableAt
      (by simp)
  let G : Π y : M, TangentSpace I y := fun y ↦ F.sliceGradientLapse (y, p.2)
  have hG : ContMDiff I I.tangent ∞ (T% G) := F.sliceGradientLapse_slice_contMDiff p.2
  have hG_at : MDiffAt (T% G) p.1 := hG.mdifferentiableAt (by simp)
  let φ : M × U → ℝ := fun q ↦ -(F.lapse (q.1, p.2))⁻¹
  have hφ_smooth : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ φ :=
    ((F.contMDiff_lapse.comp (contMDiff_fst.prodMk contMDiff_const)).inv₀
      (fun q ↦ F.lapse_ne_zero (q.1, p.2))).neg
  have hφ : MDiffAt φ p := hφ_smooth.mdifferentiableAt (by simp)
  let σ₂ : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q := φ • horizVecField G
  have hσ₂ : MDiffAt (T% σ₂) p :=
    (hφ_smooth.smul_section (contMDiff_horizVecField hG)).mdifferentiableAt (by simp)
  have heq : ∀ y : M, σ₁ (y, p.2) = σ₂ (y, p.2) := by
    intro y
    apply (tangentSpaceProdEquiv (y, p.2)).injective
    have hs1 := F.leviCivita_unitNormal_unitNormal (y, p.2)
    change tangentSpaceProdEquiv (y, p.2) (σ₁ (y, p.2)) = _ at hs1
    rw [hs1]
    simp only [σ₂, Pi.smul_apply', map_smul, φ, G]
    exact Prod.ext (by rw [Prod.smul_fst, horizVecField_fst])
      (by rw [Prod.smul_snd, horizVecField_snd, smul_zero])
  rw [leviCivitaConnection_horiz_congr_slice hσ₁ hσ₂ heq X]
  have hleib := cov.covariantDerivative_smul_section_apply hφ
    (mdifferentiableAt_horizVecField hG_at) (horizVecField X p)
  change cov (φ • horizVecField G) p (horizVecField X p) = _ at hleib
  rw [hleib, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have hG_eq : cov (horizVecField G) p (horizVecField X p) =
      (tangentSpaceProdEquiv p).symm
        (let _ := F.sliceBundle p.2; let _ := F.sliceSmooth1 p.2
         leviCivitaConnection I M G p.1 (X p.1), 0) +
        (-(1 / 2 : ℝ) * (F.lapse p)⁻¹ * F.sliceMetricDeriv p (X p.1) (G p.1)) •
          F.unitNormal p :=
    F.leviCivita_horiz_horiz_eq hX hG_at
  have hin1 : inner ℝ (cov (horizVecField G) p (horizVecField X p)) (horizVecField Y p) =
      (let _ := F.sliceBundle p.2; let _ := F.sliceSmooth1 p.2
       TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) (Y p.1)) := by
    rw [hG_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      hInnerProd, hInnerProd, F.inner_unitNormal_horiz, mul_zero, add_zero,
      F.inner_eq_of_snd_zero_right (horizVecField_snd Y p),
      ContinuousLinearEquiv.apply_symm_apply, horizVecField_fst]
    let _ := F.sliceBundle p.2; let _ := F.sliceSmooth1 p.2
    rw [TauCeti.Manifold.hessian_def, ContMDiffRiemannianMetric.inner_riemannianBundle,
      show G = mgradient I (fun y ↦ F.lapse (y, p.2)) from
        funext fun y ↦ F.sliceGradientLapse_def (y, p.2)]
  have hdφ : mvfderiv (I.prod 𝓘(ℝ)) φ p (horizVecField X p) =
      (F.lapse p ^ 2)⁻¹ * mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) := by
    rw [mvfderiv_horizVecField hφ X]
    have hfslice : MDiffAt (fun y : M ↦ F.lapse (y, p.2)) p.1 :=
      (F.contMDiff_lapse.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    change mvfderiv I (fun y ↦ -(F.lapse (y, p.2))⁻¹) p.1 (X p.1) = _
    rw [mvfderiv_fun_neg, neg_apply,
      mvfderiv_comp_inv hfslice (F.lapse_ne_zero p) (X p.1)]
    ring
  have hin2 : inner ℝ (horizVecField G p) (horizVecField Y p) =
      mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) := by
    rw [hInnerProd, F.inner_horiz_horiz]
    exact F.sliceMetric_inner_sliceGradientLapse p (Y p.1)
  rw [hin1, hdφ, hin2]
  simp only [φ]
  ring

private theorem inner_leviCivita_mlieBracket_horiz_unitNormal {p : M × U}
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) p.1) :
    let _ := F.prodBundle
    let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
    inner ℝ
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p
          (mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) F.unitNormal p))
        (horizVecField Y p) =
      (F.lapse p ^ 2)⁻¹ *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) *
        mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) := by
  dsimp only
  let _ := F.prodBundle
  let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  rw [F.mlieBracket_horizVecField_unitNormal hX, map_smul, inner_smul_left, RCLike.conj_to_real]
  have hnn : inner ℝ
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal p (F.unitNormal p))
      (horizVecField Y p) =
      -(F.lapse p)⁻¹ * mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (Y p.1) := by
    rw [hInnerProd, F.inner_eq_of_snd_zero_right (horizVecField_snd Y p),
      F.leviCivita_unitNormal_unitNormal, horizVecField_fst, map_smul, smul_apply, smul_eq_mul,
      F.sliceMetric_inner_sliceGradientLapse]
  rw [hnn]
  have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
  field_simp [hne]

private theorem neg_inner_leviCivita_unitNormal_horiz_unitNormal {p : M × U}
    {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let _ := F.prodBundle
    let _ := Bundle.instIsContMDiffRiemannianBundle F.metric;
    -inner ℝ
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
          (fun q ↦ leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U) F.unitNormal q (horizVecField X q))
          p (F.unitNormal p))
        (horizVecField Y p) =
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p (X p.1) (Y p.1) -
         F.sliceMetricDeriv2 p (X p.1) (Y p.1) +
         (1 / 2 : ℝ) * F.sliceMetricDeriv p (F.sliceMetricDerivOp p (X p.1)) (Y p.1)) := by
  dsimp only
  let _ := F.prodBundle
  let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
  have hInnerProd (q : M × U) (u v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      inner ℝ u v = F.metric.inner q u v := rfl
  let cov := leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)
  let W_X : Π q : M × U, TangentSpace (I.prod 𝓘(ℝ)) q :=
    fun q ↦ F.weingarten q (horizVecField X q)
  have hcov_X : CMDiff ∞ (T% (fun q ↦ cov F.unitNormal q (horizVecField X q))) :=
    cov.contMDiff_apply (contMDiff_horizVecField hX) F.contMDiff_unitNormal
  have hW_X_eq : (fun q ↦ cov F.unitNormal q (horizVecField X q)) = -W_X := by
    funext q
    rw [Pi.neg_apply]
    dsimp only [W_X]
    rw [F.weingarten_apply, neg_neg]
  have hW_X_cmd : CMDiff ∞ (T% W_X) := by
    refine hcov_X.neg_section.congr fun q ↦ ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [W_X]
    rw [F.weingarten_apply]
    rfl
  have hW_X_at : MDiffAt (T% W_X) p := hW_X_cmd.mdifferentiableAt (by simp)
  have hY_at : MDiffAt (T% (horizVecField (U := U) Y)) p :=
    mdifferentiableAt_horizVecField (hY.mdifferentiableAt (by simp))
  have hneg : cov (fun q ↦ cov F.unitNormal q (horizVecField X q)) p (F.unitNormal p) =
      -cov W_X p (F.unitNormal p) := by
    rw [hW_X_eq]
    exact DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.neg hW_X_at) (F.unitNormal p)
  rw [hneg, inner_neg_left, neg_neg]
  have hmet := (isMetricCompatible_leviCivitaConnection (I.prod 𝓘(ℝ)) (M :=
    M × U)).mvfderiv_inner_eq
    F.unitNormal hW_X_at hY_at
  have hderiv_side :
      mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (W_X q) (horizVecField Y q)) p (F.unitNormal p) =
        (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p (X p.1) (Y p.1) -
           F.sliceMetricDeriv2 p (X p.1) (Y p.1)) := by
    have hfun : (fun q : M × U ↦ inner ℝ (W_X q) (horizVecField Y q)) =
        fun q ↦ (-(1 / 2 : ℝ) * (F.lapse q)⁻¹) * F.sliceMetricDeriv q (X q.1) (Y q.1) := by
      funext q
      rw [hInnerProd]
      exact F.weingarten_inner_horiz q X Y
    rw [hfun, F.mvfderiv_unitNormal]
    have hφ₁ : MDiffAt (fun q : M × U ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹) p :=
      (contMDiff_const.mul (F.contMDiff_lapse.inv₀ F.lapse_ne_zero)).mdifferentiableAt (by simp)
    have hφ₂ : MDiffAt (fun q : M × U ↦ F.sliceMetricDeriv q (X q.1) (Y q.1)) p :=
      (F.contMDiff_sliceMetricDeriv_apply hX hY).mdifferentiableAt (by simp)
    have hmul := DFunLike.congr_fun (mvfderiv_fun_mul (I := I.prod 𝓘(ℝ)) hφ₁ hφ₂) (timeVecField p)
    simp only [smul_apply, add_apply, smul_eq_mul] at hmul
    have hd1 : mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × U ↦ -(1 / 2 : ℝ) * (F.lapse q)⁻¹) p
        (timeVecField p) =
        (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ * F.lapseDeriv p := by
      have hf : MDiffAt F.lapse p := F.contMDiff_lapse.mdifferentiableAt (by simp)
      have hfinv : MDiffAt (fun q : M × U ↦ (F.lapse q)⁻¹) p :=
        ((hasDerivAt_inv (F.lapse_ne_zero p)).differentiableAt.mdifferentiableAt).comp p hf
      change mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × U ↦ (-(1 / 2 : ℝ)) • (F.lapse q)⁻¹) p
        (timeVecField p) = _
      rw [mvfderiv_const_smul (c := -(1 / 2 : ℝ)) hfinv, smul_apply,
        mvfderiv_comp_inv hf (F.lapse_ne_zero p) (timeVecField p),
        F.mvfderiv_timeVecField_lapse, smul_eq_mul]
      ring
    have hd2 := F.mvfderiv_timeVecField_sliceMetricDeriv hX hY p
    rw [hmul, hd1, hd2]
    have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
    field_simp [hne]
    ring
  have hWW : inner ℝ (W_X p) (cov (horizVecField Y) p (F.unitNormal p)) =
      -(1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        F.sliceMetricDeriv p (F.sliceMetricDerivOp p (X p.1)) (Y p.1) := by
    rw [F.leviCivita_unitNormal_horiz (hY.mdifferentiableAt (by simp)), inner_add_right,
      inner_neg_right, inner_smul_right]
    have horth : inner ℝ (W_X p) (F.unitNormal p) = 0 := by
      rw [hInnerProd, F.inner_unitNormal_eq_lapse_mul_snd,
        (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p X)).2, map_zero, mul_zero]
    rw [horth, mul_zero, add_zero, hInnerProd, F.inner_eq,
      (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p X)).2,
      (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p Y)).2,
      (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p X)).1,
      (Prod.ext_iff.mp (F.tangentSpaceProdEquiv_weingarten_horiz p Y)).1,
      map_zero, mul_zero, add_zero]
    dsimp only
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, (F.sliceMetric p.2).symm,
      F.sliceMetric_inner_sliceMetricDerivOp, F.sliceMetricDeriv_symm]
    have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
    field_simp [hne]
    ring
  have hsolve : inner ℝ (cov W_X p (F.unitNormal p)) (horizVecField Y p) =
      mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ inner ℝ (W_X q) (horizVecField Y q)) p (F.unitNormal p) -
        inner ℝ (W_X p) (cov (horizVecField Y) p (F.unitNormal p)) := by linarith
  rw [hsolve, hderiv_side, hWW]
  ring

/-- Generalized Riccati / radial curvature equation in pointwise tangent-vector form for a
level-set foliation metric `g = h(t) + f(x, t)² dt²`:
`Rm(v̄, ν, ν, w̄) = (1/2) f⁻² (f⁻¹ ḟ ∂_t h(v, w) - ∂_t² h(v, w) + (1/2) ∂_t h(∂_t h^{op} v, w))
- f⁻¹ Hess^{h_t}(f_t)(v, w)`. -/
theorem riemannCurvature_vec_unitNormal_unitNormal_vec [T2Space M]
    (p : M × U) (v w : TangentSpace I p.1) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        ((tangentSpaceProdEquiv p).symm (v, 0)) (F.unitNormal p) (F.unitNormal p)
        ((tangentSpaceProdEquiv p).symm (w, 0)) =
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p v w -
         F.sliceMetricDeriv2 p v w +
         (1 / 2 : ℝ) * F.sliceMetricDeriv p (F.sliceMetricDerivOp p v) w) -
      (F.lapse p)⁻¹ *
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
           IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
         TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 v w) := by
  dsimp only
  let _ := F.prodBundle; let _ := Bundle.instIsContMDiffRiemannianBundle F.metric
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  rw [horizVecField_eq_symm, horizVecField_eq_symm,
    CovariantDerivative.riemannCurvatureTensor_apply,
    CovariantDerivative.curvatureTensor_apply (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)) p
      (contMDiff_horizVecField hX) F.contMDiff_unitNormal F.contMDiff_unitNormal,
    CovariantDerivative.curvatureOperator_apply, inner_sub_left, inner_sub_left,
    F.inner_leviCivita_horiz_unitNormal_unitNormal (hX.mdifferentiableAt (by simp)),
    F.inner_leviCivita_mlieBracket_horiz_unitNormal (hX.mdifferentiableAt (by simp))]
  have h2 := F.neg_inner_leviCivita_unitNormal_horiz_unitNormal (p := p) hX hY
  linarith

/-- Generalized Riccati / radial curvature equation on horizontal lifts `X̄, Ȳ`:
`Rm(X̄, ν, ν, Ȳ) = (1/2) f⁻² (f⁻¹ ḟ ∂_t h(X, Y) - ∂_t² h(X, Y) + (1/2) ∂_t h(∂_t h^{op} X, Y))
- f⁻¹ Hess^{h_t}(f_t)(X, Y)`. -/
theorem riemannCurvature_horiz_unitNormal_unitNormal_horiz [T2Space M]
    (p : M × U) (X Y : Π x : M, TangentSpace I x) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        (horizVecField X p) (F.unitNormal p) (F.unitNormal p) (horizVecField Y p) =
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p (X p.1) (Y p.1) -
         F.sliceMetricDeriv2 p (X p.1) (Y p.1) +
         (1 / 2 : ℝ) * F.sliceMetricDeriv p (F.sliceMetricDerivOp p (X p.1)) (Y p.1)) -
      (F.lapse p)⁻¹ *
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
           IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
         TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1) (Y p.1)) := by
  dsimp only
  rw [← horizVecField_eq_symm p X, ← horizVecField_eq_symm p Y]
  exact F.riemannCurvature_vec_unitNormal_unitNormal_vec p (X p.1) (Y p.1)

end LevelSetFoliationMetric

/-! ### 3. Concrete 1D quadratic-lapse Riccati witness -/

/-- Concrete 1D non-vacuity and cancellation witness on `ℝ × (⊤ : Opens ℝ)` with constant Euclidean
slice metric `h(t) = dx²` and quadratic lapse `f(x, t) = x² + 1` at `(2, 0)`:
`Rm(∂_x, ν, ν, ∂_x) = -2 / 5` (distinct from `6 / 25`) and `g(W([ν, ∂_x]), ∂_x) = 16 / 25`. -/
theorem levelSetFoliation_quadLapse_riccati_witness :
    let F : LevelSetFoliationMetric 𝓘(ℝ) ℝ (⊤ : Opens ℝ) :=
      LevelSetFoliationMetric.timeConformalProd
        ((riemannianMetricVectorSpace ℝ).ofLE (by simp))
        (fun _ : (⊤ : Opens ℝ) ↦ (1 : ℝ)) contMDiff_const (fun _ ↦ one_pos)
        (fun p : ℝ × (⊤ : Opens ℝ) ↦ p.1 ^ 2 + 1)
        (((contDiff_id.pow 2).add contDiff_const).contMDiff.comp contMDiff_fst)
        (fun p ↦ by positivity)
    let p₀ : ℝ × (⊤ : Opens ℝ) := (2, ⟨0, trivial⟩)
    let X₀ : Π x : ℝ, TangentSpace 𝓘(ℝ) x :=
      fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1
    let _ : RiemannianBundle
        (fun q : ℝ × (⊤ : Opens ℝ) ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × (⊤ : Opens ℝ))).riemannCurvatureTensor p₀
        (horizVecField X₀ p₀) (F.unitNormal p₀) (F.unitNormal p₀) (horizVecField X₀ p₀) =
      (-2 / 5 : ℝ) ∧
    F.metric.inner p₀
        (F.weingarten p₀
          (mlieBracket (𝓘(ℝ).prod 𝓘(ℝ)) F.unitNormal (horizVecField X₀) p₀))
        (horizVecField X₀ p₀) =
      (16 / 25 : ℝ) := by
  intro F p₀ X₀
  have hlapse : F.lapse p₀ = 5 := by
    simp [F, p₀, LevelSetFoliationMetric.timeConformalProd_lapse]; norm_num
  have hX₀ : MDiffAt (T% X₀) p₀.1 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
      (differentiableAt_const (1 : ℝ))
  have hlapse_slice : (fun y : ℝ ↦ F.lapse (y, p₀.2)) = fun y : ℝ ↦ y ^ 2 + 1 := by
    funext y; simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
  have hmvf : mvfderiv 𝓘(ℝ) (fun y ↦ F.lapse (y, p₀.2)) p₀.1 (X₀ p₀.1) = 4 := by
    rw [hlapse_slice, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * p₀.1) p₀.1 := by
      simpa using (hasDerivAt_pow 2 p₀.1).add_const (1 : ℝ)
    rw [hd.hasFDerivAt.fderiv]; simp [X₀, p₀]; norm_num
  refine ⟨?_, ?_⟩
  · have hlapseDeriv : F.lapseDeriv p₀ = 0 := by
      rw [LevelSetFoliationMetric.lapseDeriv_apply]
      have hfun : openRealExtend (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ F.lapse (p₀.1, s)) =
          fun _ : ℝ ↦ p₀.1 ^ 2 + 1 := by
        funext s; rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
        simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
      rw [hfun, deriv_const]
    have hslice_ext (v w : TangentSpace 𝓘(ℝ) p₀.1) :
        openRealExtend (⊤ : Opens ℝ)
            (fun t : (⊤ : Opens ℝ) ↦ (F.sliceMetric t).inner p₀.1 v w) =
          fun _ : ℝ ↦ (riemannianMetricVectorSpace ℝ).inner p₀.1 v w := by
      funext s; rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
      simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner]
    have hslice1 (v w : TangentSpace 𝓘(ℝ) p₀.1) : F.sliceMetricDeriv p₀ v w = 0 := by
      rw [LevelSetFoliationMetric.sliceMetricDeriv_apply, hslice_ext, deriv_const]
    have hslice2 (v w : TangentSpace 𝓘(ℝ) p₀.1) : F.sliceMetricDeriv2 p₀ v w = 0 := by
      rw [LevelSetFoliationMetric.sliceMetricDeriv2_apply, hslice_ext, deriv_const']; simp
    have hhess :
        (let _ := LevelSetFoliationMetric.sliceBundle F p₀.2
         let _ := LevelSetFoliationMetric.sliceSmooth1 F p₀.2
         TauCeti.Manifold.hessian 𝓘(ℝ) (fun y ↦ F.lapse (y, p₀.2)) p₀.1 (X₀ p₀.1) (X₀ p₀.1)) =
        2 := by
      dsimp only; rw [hlapse_slice]
      let _ := LevelSetFoliationMetric.sliceBundle F p₀.2
      let _ := LevelSetFoliationMetric.sliceSmooth1 F p₀.2
      have hf2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun y : ℝ ↦ y ^ 2 + 1) p₀.1 :=
        ((contDiff_id.pow 2).add contDiff_const).contMDiff.contMDiffAt
      rw [TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub p₀.1 hf2 X₀ X₀ hX₀]
      have hder1 : mvfderiv 𝓘(ℝ) (fun y : ℝ ↦ mvfderiv 𝓘(ℝ) (fun z : ℝ ↦ z ^ 2 + 1) y (X₀ y))
          p₀.1 (X₀ p₀.1) = 2 := by
        have hfn : (fun y : ℝ ↦ mvfderiv 𝓘(ℝ) (fun z : ℝ ↦ z ^ 2 + 1) y (X₀ y)) =
            fun y : ℝ ↦ 2 * y := by
          funext y
          rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ((hasDerivAt_pow 2 y).add_const (1 : ℝ)).hasFDerivAt.fderiv]
          simp [X₀]
        have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 p₀.1 := by
          simpa using (hasDerivAt_id p₀.1).const_mul (2 : ℝ)
        rw [hfn, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          hd2.hasFDerivAt.fderiv]
        simp [X₀]
      have hlc0 : leviCivitaConnection 𝓘(ℝ) ℝ X₀ p₀.1 (X₀ p₀.1) = 0 := by
        apply ext_inner_right ℝ; intro z; rw [inner_zero_left]
        let c : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀.1 z
        let Z : Π x : ℝ, TangentSpace 𝓘(ℝ) x :=
          fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm c
        have hZ : MDiffAt (T% Z) p₀.1 :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
            (differentiableAt_const c)
        have hZp : Z p₀.1 = z := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀.1).symm_apply_apply z
        have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul hX₀ hX₀ hZ
        rw [hZp, TauCeti.Manifold.koszul_apply] at hk
        have hconst_in (c₁ c₂ : ℝ) (W : Π x : ℝ, TangentSpace 𝓘(ℝ) x) :
            mvfderiv 𝓘(ℝ) (fun y : ℝ ↦
              inner ℝ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm c₁)
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm c₂)) p₀.1 (W p₀.1) = 0 := by
          have hfn : (fun y : ℝ ↦
              inner ℝ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm c₁)
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm c₂)) = fun _ : ℝ ↦ c₁ * c₂ := by
            funext y; rw [ContMDiffRiemannianMetric.inner_riemannianBundle]
            simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric,
              constRescaleMetric_inner, riemannianMetricVectorSpace_real_inner]
          rw [hfn, mvfderiv_const, zero_apply]
        have hb1 : mlieBracket 𝓘(ℝ) X₀ X₀ p₀.1 = 0 := by rw [mlieBracket_self]; rfl
        have hb2 : mlieBracket 𝓘(ℝ) X₀ Z p₀.1 = 0 := by
          have hX_const : X₀ = fun _ : ℝ ↦ (1 : ℝ) := rfl
          have hZ_const : Z = fun _ : ℝ ↦ c := rfl
          rw [hX_const, hZ_const, VectorField.mlieBracket_const_model_space]
        rw [show mvfderiv 𝓘(ℝ) (fun y ↦ inner ℝ (X₀ y) (Z y)) p₀.1 (X₀ p₀.1) = 0 from
            hconst_in 1 c X₀,
          show mvfderiv 𝓘(ℝ) (fun y ↦ inner ℝ (Z y) (X₀ y)) p₀.1 (X₀ p₀.1) = 0 from
            hconst_in c 1 X₀,
          show mvfderiv 𝓘(ℝ) (fun y ↦ inner ℝ (X₀ y) (X₀ y)) p₀.1 (Z p₀.1) = 0 from
            hconst_in 1 1 Z,
          hb1, hb2, inner_zero_left, inner_zero_left] at hk
        linarith
      rw [hder1, hlc0, map_zero, sub_zero]
    rw [F.riemannCurvature_horiz_unitNormal_unitNormal_horiz p₀ X₀ X₀,
      hlapse, hlapseDeriv, hslice1, hslice2, hslice1, hhess]
    norm_num
  · rw [F.weingarten_mlieBracket_unitNormal_horiz hX₀, hlapse, hmvf]
    norm_num

end RiemannianGeometry
