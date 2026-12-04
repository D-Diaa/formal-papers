/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalFamily
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Joint Smoothness of Heat Transport Coefficients in Normal Coordinate Families

Given a smooth normal coordinate patch `P : NormalFramePatch hdim o`, this file expresses the
normal-coordinate Jacobian `jacobianCoord`, the normal-coordinate radial frame vector fields
`frameNormalVecCoord`, the radial parallel connection and curvature coefficients
`radialConnCoord` / `radialCurvCoord`, the conjugated Hodge Laplacian `normalConjLaplacianCoord`,
and the heat transport coefficients `transportCoeffCoord` as explicit functions on `P.paramDom`.
It proves that all of them are jointly `C^∞` in `(u, ξ) ∈ P.paramDom`, and identifies each
fiberwise with the corresponding basepoint-fixed object from `NormalLaplacian` and
`GetzlerRescaling`.

## Main declarations

- `PaperLib.NormalFramePatch.jacobianCoord`, `contDiffOn_jacobianCoord`, `jacobianCoord_eq`.
- `PaperLib.NormalFramePatch.frameNormalVecCoord`, `contDiffOn_frameNormalVecCoord`,
  `frameNormalVecCoord_eq`.
- `PaperLib.NormalFramePatch.radialConnCoord`, `PaperLib.NormalFramePatch.radialCurvCoord`.
- `PaperLib.NormalFramePatch.frameExtCovDerivCoord`,
  `PaperLib.NormalFramePatch.normalConjLaplacianCoord`.
- `PaperLib.NormalFramePatch.transportCoeffCoord`, `contDiffOn_transportCoeffCoord`,
  `transportCoeffCoord_eq`.
-/

public section

noncomputable section

open Bundle Finset Filter Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace PaperLib

/-! ### 1. Matrix calculus and Fréchet derivative helpers -/

section Helpers

private theorem contDiffOn_matrix_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {s : Set P} {A : P → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p).det) s := by
  have hexp : (fun p ↦ (A p).det) = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A p (σ i) i := by
    funext p; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

private theorem contDiffOn_matrix_inv_entry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {s : Set P} {A : P → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p)⁻¹ i j) s := by
  have hfn : (fun p ↦ (A p)⁻¹ i j) =
      fun p ↦ (A p).det⁻¹ * ((A p).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hfn]
  refine ((contDiffOn_matrix_det hA).inv hdet).mul (contDiffOn_matrix_det fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hr] using hA r c

private theorem fderiv_curry_snd_eq {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U B : Set V} (hU : IsOpen U) (hB : IsOpen B)
    {f : V × V → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ B)) {u ξ : V} (hu : u ∈ U)
    (hξ : ξ ∈ B) (w : V) :
    fderiv ℝ (fun ξ' ↦ f (u, ξ')) ξ w = fderiv ℝ f (u, ξ) (0, w) := by
  have h1 : HasFDerivAt (fun ξ' : V ↦ (u, ξ'))
      ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)) ξ :=
    (hasFDerivAt_const u ξ).prodMk (hasFDerivAt_id ξ)
  have hf_at : HasFDerivAt f (fderiv ℝ f (u, ξ)) (u, ξ) :=
    ((hf.contDiffAt ((hU.prod hB).mem_nhds ⟨hu, hξ⟩)).differentiableAt (by simp)).hasFDerivAt
  change (fderiv ℝ (f ∘ fun ξ' : V ↦ (u, ξ')) ξ) w = fderiv ℝ f (u, ξ) (0, w)
  rw [(hf_at.comp ξ h1).fderiv]
  simp

private theorem fderiv_comp_repr_eq {n : ℕ} {W F : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e_y : OrthonormalBasis (Fin n) ℝ W) {g : EuclideanSpace ℝ (Fin n) → F}
    {v : W} (hg : DifferentiableAt ℝ g (e_y.repr v)) (w : W) :
    fderiv ℝ (fun z ↦ g (e_y.repr z)) v w = fderiv ℝ g (e_y.repr v) (e_y.repr w) := by
  have hcomp := hg.hasFDerivAt.comp v e_y.repr.toContinuousLinearEquiv.hasFDerivAt
  change (fderiv ℝ (g ∘ e_y.repr) v) w = fderiv ℝ g (e_y.repr v) (e_y.repr w)
  rw [hcomp.fderiv]
  rfl

end Helpers

/-! ### 2. Smoothness and identification of normal-coordinate differential operators -/

section CoordinateOperators

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

namespace NormalFramePatch

variable {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))} (P : NormalFramePatch hdim o)

private theorem contDiffOn_radialMat_entry (b a : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (fun p ↦ P.radialMat p b a) P.paramDom := by
  change ContDiffOn ℝ ∞ (fun p ↦ P.radialMat p b a)
    ((P.toV '' (chartAt E P.center '' P.baseSet)) ×ˢ Metric.ball 0 P.radius)
  exact contDiffOn_pi.mp (contDiffOn_pi.mp P.contDiffOn_radialMat b) a

/-- Frame-component Jacobian matrix of `ξ ↦ exp_{y(u)} (∑ ξ_c e_c)` in the background frame
`P.frame`. -/
def expJacMat (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ :=
  Matrix.of fun d c ↦
    ⟪P.frame d (P.expMap p),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
        𝓘(ℝ, E) P.expMap p (0, EuclideanSpace.single c (1 : ℝ))⟫_ℝ

theorem expJacMat_apply (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
    (d c : Fin (4 * k)) :
    P.expJacMat p d c =
      ⟪P.frame d (P.expMap p),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
          𝓘(ℝ, E) P.expMap p (0, EuclideanSpace.single c (1 : ℝ))⟫_ℝ := by
  simp only [expJacMat, Matrix.of_apply]

/-- Identification of the partial differential of `P.expMap` in the `ξ`-slot with the
differential of `riemannianExp 𝓘(ℝ, E) M y`. -/
theorem mfderiv_expMap_single {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius)
    (c : Fin (4 * k)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
        𝓘(ℝ, E) P.expMap (P.chartToV y, ξ) (0, EuclideanSpace.single c (1 : ℝ)) =
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y)
        ((P.frameBasisAt (P.baseSet_subset_frameSet hy)).repr.symm ξ) (P.frame c y) := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
  let ψ : V → V × V := fun w ↦ (P.chartToV y, w)
  have hfun : P.expMap ∘ ψ = riemannianExp 𝓘(ℝ, E) M y ∘ e_y.repr.symm :=
    funext fun w ↦ P.expMap_eq_riemannianExp hy w
  have hψ_fd : HasFDerivAt ψ ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)) ξ :=
    (hasFDerivAt_const (P.chartToV y) ξ).prodMk (hasFDerivAt_id ξ)
  have hp : (P.chartToV y, ξ) ∈ P.paramDom := ⟨P.chartToV_mem_baseCoord hy, hξ⟩
  have hexp_md : MDifferentiableAt 𝓘(ℝ, V × V) 𝓘(ℝ, E) P.expMap (P.chartToV y, ξ) :=
    (P.contMDiffOn_expMap.contMDiffAt (P.isOpen_paramDom.mem_nhds hp)).mdifferentiableAt (by simp)
  have hv_mem : e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hexpy_md : MDifferentiableAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
      (riemannianExp 𝓘(ℝ, E) M y) (e_y.repr.symm ξ) :=
    (contMDiffAt_riemannianExp ((P.normalDomain y hy).subset_expDomain hv_mem)).mdifferentiableAt
      (by simp)
  have hL := mfderiv_comp_apply ξ hexp_md hψ_fd.differentiableAt.mdifferentiableAt
    (EuclideanSpace.single c (1 : ℝ))
  have hR := mfderiv_comp_apply ξ hexpy_md
    e_y.repr.symm.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    (EuclideanSpace.single c (1 : ℝ))
  have hψ_mf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V × V) ψ ξ (EuclideanSpace.single c (1 : ℝ)) =
      (0, EuclideanSpace.single c (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv, hψ_fd.fderiv]
    change ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V))
      (EuclideanSpace.single c (1 : ℝ)) = _
    simp
  have hrepr_mf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) e_y.repr.symm ξ
      (EuclideanSpace.single c (1 : ℝ)) = P.frame c y := by
    have hmf := (e_y.repr.symm.toContinuousLinearEquiv.hasMFDerivAt (x := ξ)).mfderiv
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y)
      (e_y.repr.symm.toContinuousLinearEquiv : V → TangentSpace 𝓘(ℝ, E) y) ξ)
      (EuclideanSpace.single c (1 : ℝ)) = P.frame c y
    rw [hmf]
    change e_y.repr.symm (EuclideanSpace.single c (1 : ℝ)) = P.frame c y
    rw [P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy)]
    simp [PiLp.single_apply]
  have hcomp_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (P.expMap ∘ ψ) ξ
      (EuclideanSpace.single c (1 : ℝ)) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y ∘ e_y.repr.symm) ξ
        (EuclideanSpace.single c (1 : ℝ)) := by
    rw [hfun]
  have hL' : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (P.expMap ∘ ψ) ξ
      (EuclideanSpace.single c (1 : ℝ)) =
      mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) P.expMap (P.chartToV y, ξ)
        (0, EuclideanSpace.single c (1 : ℝ)) := by
    rw [hL]
    exact congrArg (mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) P.expMap (P.chartToV y, ξ)) hψ_mf
  have hR' : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y ∘ e_y.repr.symm) ξ
      (EuclideanSpace.single c (1 : ℝ)) =
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y)
        (e_y.repr.symm ξ) (P.frame c y) := by
    rw [hR]
    exact congrArg (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
      (riemannianExp 𝓘(ℝ, E) M y) (e_y.repr.symm ξ)) hrepr_mf
  exact hL'.symm.trans (hcomp_eq.trans hR')

theorem contDiffOn_expJacMat (d c : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (fun p ↦ P.expJacMat p d c) P.paramDom := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (b := P.expMap)
    ((P.isLocalFrame.contMDiffOn d).comp P.contMDiffOn_expMap
      (fun _ hp ↦ P.expMap_mem_frameSet hp))
    (P.contMDiffOn_expMap.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp)
      P.isOpen_paramDom (0, EuclideanSpace.single c (1 : ℝ)))

theorem expJacMat_transpose_mul_self {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius) :
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    (P.expJacMat (P.chartToV y, ξ))ᵀ * P.expJacMat (P.chartToV y, ξ) =
      Matrix.gram ℝ (fun c : Fin (4 * k) ↦
        mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y)
          (e_y.repr.symm ξ) (e_y.toBasis c)) := by
  intro e_y
  have hp : (P.chartToV y, ξ) ∈ P.paramDom := ⟨P.chartToV_mem_baseCoord hy, hξ⟩
  have hx : P.expMap (P.chartToV y, ξ) ∈ P.frameSet := P.expMap_mem_frameSet hp
  let e_x := P.frameBasisAt hx
  have hxp : P.expMap (P.chartToV y, ξ) = riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) :=
    P.expMap_eq_riemannianExp hy ξ
  ext i j
  rw [Matrix.mul_apply, Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
    P.frameBasisAt_apply _ i, P.frameBasisAt_apply _ j]
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let v₁ := mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) P.expMap (P.chartToV y, ξ)
    (0, EuclideanSpace.single i (1 : ℝ))
  let v₂ := mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, E) P.expMap (P.chartToV y, ξ)
    (0, EuclideanSpace.single j (1 : ℝ))
  have hsum : ∑ d : Fin (4 * k), (P.expJacMat (P.chartToV y, ξ))ᵀ i d *
      P.expJacMat (P.chartToV y, ξ) d j = ⟪v₁, v₂⟫_ℝ := by
    refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans (e_x.sum_inner_mul_inner v₁ v₂)
    simp only [Matrix.transpose_apply, expJacMat, Matrix.of_apply, e_x, P.frameBasisAt_apply hx d]
    rw [real_inner_comm (P.frame d _) v₁]
  rw [hsum]
  have hinner : ∀ (z₁ z₂ : M) (_ : z₁ = z₂)
      (u₁ : TangentSpace 𝓘(ℝ, E) z₁) (u₂ : TangentSpace 𝓘(ℝ, E) z₂)
      (w₁ : TangentSpace 𝓘(ℝ, E) z₁) (w₂ : TangentSpace 𝓘(ℝ, E) z₂),
      (u₁ : E) = (u₂ : E) → (w₁ : E) = (w₂ : E) →
      @inner ℝ (TangentSpace 𝓘(ℝ, E) z₁) _ u₁ w₁ =
        @inner ℝ (TangentSpace 𝓘(ℝ, E) z₂) _ u₂ w₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  exact hinner _ _ hxp v₁ _ v₂ _
    (P.mfderiv_expMap_single hy hξ i) (P.mfderiv_expMap_single hy hξ j)

theorem expJacMat_det_ne_zero
    {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))}
    (hp : p ∈ P.paramDom) : (P.expJacMat p).det ≠ 0 := by
  obtain ⟨hp1, hp2⟩ := hp
  have hy : P.chartFromV p.1 ∈ P.baseSet := P.chartFromV_mem_baseSet hp1
  have hp_eq : p = (P.chartToV (P.chartFromV p.1), p.2) :=
    Prod.ext (P.chartToV_chartFromV hp1).symm rfl
  rw [hp_eq]
  have hgram := P.expJacMat_transpose_mul_self hy hp2
  dsimp only at hgram
  have hsq : ((P.expJacMat (P.chartToV (P.chartFromV p.1), p.2)).det) ^ 2 =
      ((P.expJacMat (P.chartToV (P.chartFromV p.1), p.2))ᵀ *
        P.expJacMat (P.chartToV (P.chartFromV p.1), p.2)).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
  have hv : e_y.repr.symm p.2 ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) (P.chartFromV p.1))
      P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hp2
  have hpos := riemannianJacobian_riemannianExp_pos (P.normalDomain _ hy) e_y hv
  rw [riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos, ← hgram, ← hsq] at hpos
  intro h0
  rw [h0, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Normal-coordinate Riemannian Jacobian `j_y(ξ)` as a function on `P.paramDom`. -/
def jacobianCoord
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) : ℝ :=
  Real.sqrt ((P.expJacMat p)ᵀ * P.expJacMat p).det

theorem jacobianCoord_eq {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius) :
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.jacobianCoord (P.chartToV y, ξ) =
      riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis (riemannianExp 𝓘(ℝ, E) M y)
        (e_y.repr.symm ξ) := by
  intro e_y
  rw [jacobianCoord, P.expJacMat_transpose_mul_self hy hξ, riemannianJacobian_eq_sqrt_det_gram]

theorem jacobianCoord_pos
    {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))}
    (hp : p ∈ P.paramDom) : 0 < P.jacobianCoord p := by
  rw [jacobianCoord, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact Real.sqrt_pos.mpr (sq_pos_of_ne_zero (P.expJacMat_det_ne_zero hp))

@[simp]
theorem jacobianCoord_zero {y : M} (hy : y ∈ P.baseSet) :
    P.jacobianCoord (P.chartToV y, 0) = 1 := by
  rw [P.jacobianCoord_eq hy (Metric.mem_ball_self P.radius_pos), map_zero,
    riemannianJacobian_riemannianExp_zero]

theorem contDiffOn_jacobianCoord : ContDiffOn ℝ ∞ P.jacobianCoord P.paramDom := by
  have hdet_eq : (fun p ↦ ((P.expJacMat p)ᵀ * P.expJacMat p).det) =
      fun p ↦ (P.expJacMat p).det ^ 2 := by
    funext p; rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hdet_cd : ContDiffOn ℝ ∞ (fun p ↦ ((P.expJacMat p)ᵀ * P.expJacMat p).det)
      P.paramDom := by
    rw [hdet_eq]
    exact (contDiffOn_matrix_det fun d c ↦ P.contDiffOn_expJacMat d c).pow 2
  intro p hp
  have hpos : 0 < ((P.expJacMat p)ᵀ * P.expJacMat p).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero (P.expJacMat_det_ne_zero hp)
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt p (hdet_cd p hp)

/-- Normal-coordinate representation of `radialParallelFrame _ _ a` in Euclidean coordinates. -/
def frameNormalVecCoord (a : Fin (4 * k))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    EuclideanSpace ℝ (Fin (4 * k)) :=
  WithLp.toLp 2 fun c ↦ ∑ d : Fin (4 * k), (P.expJacMat p)⁻¹ c d * P.radialMat p d a

theorem contDiffOn_frameNormalVecCoord (a : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (P.frameNormalVecCoord a) P.paramDom := by
  let eqv := (EuclideanSpace.equiv (Fin (4 * k)) ℝ).symm.toContinuousLinearEquiv
  have hcomp : P.frameNormalVecCoord a = fun p ↦ eqv (fun c ↦
      ∑ d : Fin (4 * k), (P.expJacMat p)⁻¹ c d * P.radialMat p d a) := rfl
  rw [hcomp]
  refine eqv.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun c ↦ ContDiffOn.sum fun d _ ↦ ?_)
  exact (contDiffOn_matrix_inv_entry (fun r s ↦ P.contDiffOn_expJacMat r s)
    (fun _ hp ↦ P.expJacMat_det_ne_zero hp) c d).mul (P.contDiffOn_radialMat_entry d a)

theorem frameNormalVecCoord_eq {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius)
    (a : Fin (4 * k)) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.frameNormalVecCoord a (P.chartToV y, ξ) =
      e_y.repr (frameNormalVec h e_y a (e_y.repr.symm ξ)) := by
  intro h e_y
  let p := (P.chartToV y, ξ)
  have hp : p ∈ P.paramDom := ⟨P.chartToV_mem_baseCoord hy, hξ⟩
  have hx : P.expMap p ∈ P.frameSet := P.expMap_mem_frameSet hp
  have hxp : P.expMap p = riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) :=
    P.expMap_eq_riemannianExp hy ξ
  let v := e_y.repr.symm ξ
  have hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  let w := P.frameNormalVecCoord a p
  let D :=
    mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y) v
  have hpush : D (e_y.repr.symm w) =
      radialParallelFrame h e_y a (riemannianExp 𝓘(ℝ, E) M y v) := by
    let Tv := TangentSpace 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) v
    let fc : Fin (4 * k) → Tv := fun c ↦ P.frame c y
    have hDsum : D (e_y.repr.symm w) = ∑ c : Fin (4 * k), D (w c • fc c) := by
      calc D (e_y.repr.symm w)
          = D (∑ c : Fin (4 * k), w c • fc c) :=
              congrArg D (P.repr_symm_eq_sum (P.baseSet_subset_frameSet hy) w)
        _ = ∑ c : Fin (4 * k), D (w c • fc c) :=
              map_sum D (fun c ↦ w c • fc c) Finset.univ
    rw [hDsum]
    have hterm : ∀ c : Fin (4 * k),
        D (w c • fc c) =
          w c • ∑ d : Fin (4 * k),
            P.expJacMat p d c • P.frame d (riemannianExp 𝓘(ℝ, E) M y v) := fun c ↦ by
      rw [map_smul D (w c) (fc c)]
      congr 1
      have hx' : riemannianExp 𝓘(ℝ, E) M y v ∈ P.frameSet := hxp ▸ hx
      let e_x := P.frameBasisAt hx'
      rw [← e_x.sum_repr' (D (fc c))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [P.frameBasisAt_apply hx' d]
      congr 1
      simp only [expJacMat, Matrix.of_apply, p]
      rw [P.mfderiv_expMap_single hy hξ c]
      have hinner : ∀ z₁ z₂ : M, z₁ = z₂ →
          @inner ℝ (TangentSpace 𝓘(ℝ, E) z₁) _ (P.frame d z₁) (D (fc c)) =
            @inner ℝ (TangentSpace 𝓘(ℝ, E) z₂) _ (P.frame d z₂) (D (fc c)) := by
        rintro _ _ rfl; rfl
      exact hinner _ _ hxp.symm
    simp_rw [hterm, Finset.smul_sum]
    rw [Finset.sum_comm, P.radialParallelFrame_eq_sum hy hξ a]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    have hmul := Matrix.mul_nonsing_inv (P.expJacMat p)
      (isUnit_iff_ne_zero.mpr (P.expJacMat_det_ne_zero hp))
    have hw_c : ∀ c : Fin (4 * k),
        w c = ∑ d' : Fin (4 * k), (P.expJacMat p)⁻¹ c d' * P.radialMat p d' a := fun _ ↦ rfl
    have hcalc : ∑ c : Fin (4 * k), w c * P.expJacMat p d c =
        ∑ d' : Fin (4 * k), ((P.expJacMat p * (P.expJacMat p)⁻¹) d d') *
          P.radialMat p d' a := by
      simp_rw [hw_c, Finset.sum_mul, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hcalc, hmul]
    simp [Matrix.one_apply, p]
  have hlog_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y)
      (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius))
      (riemannianExp 𝓘(ℝ, E) M y v) :=
    (h.contMDiffOn_riemannianLog.contMDiffAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem _ hv))).mdifferentiableAt (by simp)
  have hexp_md : MDifferentiableAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
      (riemannianExp 𝓘(ℝ, E) M y) v :=
    (contMDiffAt_riemannianExp (h.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hid : riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius) ∘
      riemannianExp 𝓘(ℝ, E) M y =ᶠ[𝓝 v] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
    exact h.riemannianLog_riemannianExp hz
  have hcomp := mfderiv_comp_apply v hlog_md hexp_md (e_y.repr.symm w)
  have hleft : mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y)
      (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius) ∘ riemannianExp 𝓘(ℝ, E) M y) v
      (e_y.repr.symm w) = e_y.repr.symm w := by
    rw [hid.mfderiv_eq, mfderiv_id]; rfl
  have hfnv : frameNormalVec h e_y a v = e_y.repr.symm w := by
    rw [frameNormalVec_def, ← hpush]
    exact (hcomp.symm.trans hleft)
  rw [hfnv, LinearIsometryEquiv.apply_symm_apply]

/-- Connection coefficients of `radialParallelFrame` in Euclidean normal coordinates. -/
def radialConnCoord (a b c : Fin (4 * k))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) : ℝ :=
  (∑ r : Fin (4 * k), P.radialMat p r b *
    fderiv ℝ (fun p' ↦ P.radialMat p' r c) p (0, P.frameNormalVecCoord a p)) +
  ∑ d : Fin (4 * k), ∑ r : Fin (4 * k), ∑ q : Fin (4 * k),
    P.radialMat p d a * P.radialMat p r c * P.radialMat p q b *
      frameConn P.frame d q r (P.expMap p)

theorem contDiffOn_radialConnCoord (a b c : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (P.radialConnCoord a b c) P.paramDom := by
  refine (ContDiffOn.sum fun r _ ↦ ?_).add
    (ContDiffOn.sum fun d _ ↦ ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun q _ ↦ ?_)
  · have hrm_rb := P.contDiffOn_radialMat_entry r b
    have hrm_rc := P.contDiffOn_radialMat_entry r c
    exact hrm_rb.mul ((hrm_rc.fderiv_of_isOpen P.isOpen_paramDom (by simp)).clm_apply
      (contDiffOn_const.prodMk (P.contDiffOn_frameNormalVecCoord a)))
  · have h1 := P.contDiffOn_radialMat_entry d a
    have h2 := P.contDiffOn_radialMat_entry r c
    have h3 := P.contDiffOn_radialMat_entry q b
    have hfc : ContDiffOn ℝ ∞ (fun p ↦ frameConn P.frame d q r (P.expMap p)) P.paramDom := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_frameConn P.isOpen_frameSet P.isLocalFrame d q r).comp
        P.contMDiffOn_expMap (fun _ hp ↦ P.expMap_mem_frameSet hp)
    exact ((h1.mul h2).mul h3).mul hfc

theorem radialConnCoord_eq {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius)
    (a b c : Fin (4 * k)) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.radialConnCoord a b c (P.chartToV y, ξ) =
      frameConn (radialParallelFrame h e_y) a b c
        (riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)) := by
  intro h e_y
  let u := P.chartToV y
  let v := e_y.repr.symm ξ
  let x := riemannianExp 𝓘(ℝ, E) M y v
  let F := radialParallelFrame h e_y
  let Vy := riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius
  have hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hxVy : x ∈ Vy := mem_image_of_mem _ hv
  have hVy_open : IsOpen Vy := h.isOpen_image
  have hVy_sub : Vy ⊆ P.frameSet := by
    rintro _ ⟨w, hw, rfl⟩; exact P.exp_mapsTo y hy w hw
  have hxW : x ∈ P.frameSet := hVy_sub hxVy
  have hxp : P.expMap (u, ξ) = x := P.expMap_eq_riemannianExp hy ξ
  let φ : Fin (4 * k) → M → ℝ := fun r z ↦ P.radialMat (u, P.logMap (y, z)) r c
  have hφ_md : ∀ r : Fin (4 * k),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (φ r) x := fun r ↦ by
    have hlog_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) ∞
        (fun z ↦ P.logMap (y, z)) Vy :=
      P.contMDiffOn_logMap.comp ((contMDiffOn_const (c := y)).prodMk contMDiffOn_id)
        (fun z hz ↦ (P.mem_dom_iff (y, z)).mpr ⟨hy, hz⟩)
    have hpair_cd := (contMDiffOn_const (c := u)).prodMk_space hlog_cd
    have hpair_maps : MapsTo (fun z ↦ (u, P.logMap (y, z))) Vy P.paramDom := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨P.chartToV_mem_baseCoord hy, ?_⟩
      dsimp only
      rw [P.logMap_eq y hy w hw, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hrm_cd := P.contDiffOn_radialMat_entry r c
    have hφ_cd := (contMDiffOn_iff_contDiffOn.mpr hrm_cd).comp hpair_cd hpair_maps
    exact (hφ_cd.contMDiffAt (hVy_open.mem_nhds hxVy)).mdifferentiableAt (by simp)
  have he_eq : frameOrthonormalBasis P.isLocalFrame P.orthonormal
      (P.baseSet_subset_frameSet hy) = e_y :=
    DFunLike.ext _ _ fun i ↦ by rw [frameOrthonormalBasis_apply, P.frameBasisAt_apply]
  have he_md : ∀ r : Fin (4 * k),
      MDiffAt (T% (fun z ↦ P.frame r z)) x := fun r ↦
    ((P.isLocalFrame.contMDiffOn r).contMDiffAt
      (P.isOpen_frameSet.mem_nhds hxW)).mdifferentiableAt (by simp)
  have hFc_md : MDiffAt (T% (F c)) x :=
    (((P.isLocalFrameOn_radialParallelFrame hy).contMDiffOn c).contMDiffAt
      (hVy_open.mem_nhds hxVy)).mdifferentiableAt (by simp)
  let σ : Fin (4 * k) → Π z : M, TangentSpace 𝓘(ℝ, E) z := fun r ↦ φ r • P.frame r
  have hσ_md : ∀ r : Fin (4 * k), MDiffAt (T% (σ r)) x := fun r ↦
    (hφ_md r).smul_section (he_md r)
  have hFc_eq : ∀ z ∈ Vy, F c z = (∑ r : Fin (4 * k), σ r) z := by
    rintro _ ⟨w, hw, rfl⟩
    have hwξ : e_y.repr w ∈ Metric.ball 0 P.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hsum := P.radialParallelFrame_eq_sum hy hwξ c
    dsimp only at hsum
    have heq_pt : riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm (e_y.repr w)) =
        riemannianExp 𝓘(ℝ, E) M y w := by rw [LinearIsometryEquiv.symm_apply_apply]
    have hsum' : ∀ q : M, q = riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm (e_y.repr w)) →
        F c q = ∑ r : Fin (4 * k), P.radialMat (u, e_y.repr w) r c • P.frame r q := by
      rintro _ rfl; exact hsum
    rw [hsum' _ heq_pt.symm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change P.radialMat (u, e_y.repr w) r c • P.frame r (riemannianExp 𝓘(ℝ, E) M y w) =
      P.radialMat (u, P.logMap (y, riemannianExp 𝓘(ℝ, E) M y w)) r c •
        P.frame r (riemannianExp 𝓘(ℝ, E) M y w)
    rw [P.logMap_eq y hy w hw, he_eq]
  have hsum_md : MDiffAt (T% (∑ r : Fin (4 * k), σ r)) x := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (t := fun r z ↦ σ r z) (s := Finset.univ)
        (fun r _ ↦ hσ_md r)
  let lc := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
  have hcongr := (lc.isCovariantDerivativeOnUniv.mono (subset_univ Vy)).congr_of_eqOn
    hFc_md hsum_md (hVy_open.mem_nhds hxVy) hFc_eq
  have hcov_sum := covariantDerivative_sum lc.isCovariantDerivativeOnUniv (mem_univ x)
    (s := Finset.univ) (fun r _ ↦ hσ_md r)
  have hderiv_φ : ∀ r : Fin (4 * k),
      mvfderiv 𝓘(ℝ, E) (φ r) x (F a x) =
        fderiv ℝ (fun p' ↦ P.radialMat p' r c) (u, ξ)
          (0, P.frameNormalVecCoord a (u, ξ)) := by
    intro r
    let g : EuclideanSpace ℝ (Fin (4 * k)) → ℝ := fun ξ' ↦ P.radialMat (u, ξ') r c
    let g' : TangentSpace 𝓘(ℝ, E) y → ℝ := fun w ↦ g (e_y.repr w)
    have hφ_ev : φ r =ᶠ[𝓝 x]
        (g' ∘ riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius)) := by
      filter_upwards [hVy_open.mem_nhds hxVy] with z hz
      obtain ⟨w, hw, rfl⟩ := hz
      change P.radialMat (u, P.logMap (y, riemannianExp 𝓘(ℝ, E) M y w)) r c =
        P.radialMat (u, e_y.repr (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius)
          (riemannianExp 𝓘(ℝ, E) M y w))) r c
      rw [P.logMap_eq y hy w hw, he_eq, h.riemannianLog_riemannianExp hw]
    have hrm_cd : ContDiffOn ℝ ∞ (fun p' ↦ P.radialMat p' r c)
        (P.baseCoord ×ˢ Metric.ball 0 P.radius) :=
      P.contDiffOn_radialMat_entry r c
    have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 P.radius) :=
      hrm_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨P.chartToV_mem_baseCoord hy, hz⟩)
    have hg_diff : DifferentiableAt ℝ g (e_y.repr v) := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
    have hg'_diff : DifferentiableAt ℝ g' v :=
      hg_diff.comp v e_y.repr.toContinuousLinearEquiv.differentiableAt
    have hlog_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y)
        (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 P.radius)) x :=
      (h.contMDiffOn_riemannianLog.contMDiffAt (hVy_open.mem_nhds hxVy)).mdifferentiableAt
        (by simp)
    rw [hφ_ev.mvfderiv_eq,
      mvfderiv_comp_apply_of_differentiableAt
        (by simpa [x, h.riemannianLog_riemannianExp hv] using hg'_diff) hlog_md (F a x),
      h.riemannianLog_riemannianExp hv, ← frameNormalVec_def h e_y a v,
      fderiv_comp_repr_eq e_y hg_diff, LinearIsometryEquiv.apply_symm_apply,
      ← P.frameNormalVecCoord_eq hy hξ a]
    exact fderiv_curry_snd_eq P.isOpen_baseCoord Metric.isOpen_ball hrm_cd
      (P.chartToV_mem_baseCoord hy) hξ (P.frameNormalVecCoord a (u, ξ))
  have hFa_sum : F a x = ∑ d : Fin (4 * k), P.radialMat (u, ξ) d a • P.frame d x :=
    P.radialParallelFrame_eq_sum hy hξ a
  have hFb_sum : F b x = ∑ q : Fin (4 * k), P.radialMat (u, ξ) q b • P.frame q x :=
    P.radialParallelFrame_eq_sum hy hξ b
  have hφ_x : ∀ r : Fin (4 * k), φ r x = P.radialMat (u, ξ) r c := fun r ↦ by
    change P.radialMat (u, P.logMap (y, riemannianExp 𝓘(ℝ, E) M y v)) r c = _
    rw [P.logMap_eq y hy v hv, he_eq, LinearIsometryEquiv.apply_symm_apply]
  rw [frameConn_def]
  change _ = ⟪lc (F c) x (F a x), F b x⟫_ℝ
  symm
  rw [hcongr, hcov_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner]
  have hterm : ∀ r : Fin (4 * k),
      ⟪lc (σ r) x (F a x), F b x⟫_ℝ =
        P.radialMat (u, ξ) r b *
          fderiv ℝ (fun p' ↦ P.radialMat p' r c) (u, ξ) (0, P.frameNormalVecCoord a (u, ξ)) +
        ∑ d : Fin (4 * k), ∑ q : Fin (4 * k),
          P.radialMat (u, ξ) d a * P.radialMat (u, ξ) r c * P.radialMat (u, ξ) q b *
            frameConn P.frame d q r x := fun r ↦ by
    rw [lc.covariantDerivative_smul_section_apply (hφ_md r) (he_md r) (F a x),
      inner_add_left, hφ_x r, real_inner_smul_left, real_inner_smul_left,
      hderiv_φ r, add_comm]
    congr 1
    · rw [hFb_sum, inner_sum]
      simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp (P.orthonormal x hxW) r]
      simp [mul_comm]
    · rw [hFa_sum, map_sum, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, real_inner_smul_left, hFb_sum, inner_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [real_inner_smul_right, ← frameConn_def]
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hxp]

/-- Curvature components of `radialParallelFrame` in Euclidean normal coordinates. -/
def radialCurvCoord (i j r s : Fin (4 * k))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) : ℝ :=
  ∑ a : Fin (4 * k), ∑ b : Fin (4 * k), ∑ c : Fin (4 * k), ∑ d : Fin (4 * k),
    P.radialMat p a i * P.radialMat p b j * P.radialMat p c r * P.radialMat p d s *
      frameCurv P.frame a b c d (P.expMap p)

theorem contDiffOn_radialCurvCoord (i j r s : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (P.radialCurvCoord i j r s) P.paramDom := by
  refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    ContDiffOn.sum fun c _ ↦ ContDiffOn.sum fun d _ ↦ ?_
  have h1 := P.contDiffOn_radialMat_entry a i
  have h2 := P.contDiffOn_radialMat_entry b j
  have h3 := P.contDiffOn_radialMat_entry c r
  have h4 := P.contDiffOn_radialMat_entry d s
  have hfc : ContDiffOn ℝ ∞ (fun p ↦ frameCurv P.frame a b c d (P.expMap p)) P.paramDom := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_frameCurv P.isLocalFrame a b c d).comp
      P.contMDiffOn_expMap (fun _ hp ↦ P.expMap_mem_frameSet hp)
  exact (((h1.mul h2).mul h3).mul h4).mul hfc

theorem radialCurvCoord_eq {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius)
    (i j r s : Fin (4 * k)) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.radialCurvCoord i j r s (P.chartToV y, ξ) =
      frameCurv (radialParallelFrame h e_y) i j r s
        (riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)) := by
  intro h e_y
  let u := P.chartToV y
  let x := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ)
  have hxp : P.expMap (u, ξ) = x := P.expMap_eq_riemannianExp hy ξ
  let R := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).riemannCurvatureTensor x
  rw [frameCurv_def, P.radialParallelFrame_eq_sum hy hξ i, P.radialParallelFrame_eq_sum hy hξ j,
    P.radialParallelFrame_eq_sum hy hξ s, P.radialParallelFrame_eq_sum hy hξ r]
  change P.radialCurvCoord i j r s (u, ξ) =
    R (∑ a, P.radialMat (u, ξ) a i • P.frame a x)
      (∑ b, P.radialMat (u, ξ) b j • P.frame b x)
      (∑ d, P.radialMat (u, ξ) d s • P.frame d x)
      (∑ c, P.radialMat (u, ξ) c r • P.frame c x)
  rw [radialCurvCoord]
  have h1 : R (∑ a, P.radialMat (u, ξ) a i • P.frame a x) =
      ∑ a, P.radialMat (u, ξ) a i • R (P.frame a x) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  rw [h1, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : R (P.frame a x) (∑ b, P.radialMat (u, ξ) b j • P.frame b x) =
      ∑ b, P.radialMat (u, ξ) b j • R (P.frame a x) (P.frame b x) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    h2, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h3 : R (P.frame a x) (P.frame b x) (∑ d, P.radialMat (u, ξ) d s • P.frame d x) =
      ∑ d, P.radialMat (u, ξ) d s • R (P.frame a x) (P.frame b x) (P.frame d x) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun d _ ↦ map_smul _ _ _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h3, LinearMap.sum_apply,
    Finset.smul_sum, Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [LinearMap.smul_apply, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hxp, frameCurv_def]
  ring

/-- Frame exterior covariant derivative on endomorphism-valued families on `P.paramDom`. -/
def frameExtCovDerivCoord (a : Fin (4 * k))
    (T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  fderiv ℝ T p (0, P.frameNormalVecCoord a p) +
    LinearMap.toContinuousLinearMap (soAction (fun r s ↦ P.radialConnCoord a r s p)) * T p

theorem contDiffOn_frameExtCovDerivCoord (a : Fin (4 * k))
    {T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hT : ContDiffOn ℝ ∞ T P.paramDom) :
    ContDiffOn ℝ ∞ (P.frameExtCovDerivCoord a T) P.paramDom := by
  refine ((hT.fderiv_of_isOpen P.isOpen_paramDom (by simp)).clm_apply
    (contDiffOn_const.prodMk (P.contDiffOn_frameNormalVecCoord a))).add ?_
  have hso : ContDiffOn ℝ ∞ (fun p ↦ LinearMap.toContinuousLinearMap
      (soAction (fun r s ↦ P.radialConnCoord a r s p))) P.paramDom := by
    have hfun : (fun p ↦ LinearMap.toContinuousLinearMap
          (soAction (fun r s ↦ P.radialConnCoord a r s p))) =
        fun p ↦ ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
          P.radialConnCoord a r s p •
            LinearMap.toContinuousLinearMap (extWedge r * extContract s) := by
      ext p w S; simp [soAction_def]
    rw [hfun]
    exact ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun s _ ↦
      (P.contDiffOn_radialConnCoord a r s).smul contDiffOn_const
  exact hso.mul hT

theorem frameExtCovDerivCoord_eq (a : Fin (4 * k))
    {T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hT : ContDiffOn ℝ ∞ T P.paramDom) {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.frameExtCovDerivCoord a T (P.chartToV y, ξ) =
      frameExtCovDerivEnd h e_y a (fun v ↦ T (P.chartToV y, e_y.repr v)) (e_y.repr.symm ξ) := by
  intro h e_y
  rw [frameExtCovDerivCoord, frameExtCovDerivEnd_def]
  congr 1
  · let g : EuclideanSpace ℝ (Fin (4 * k)) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun ξ' ↦ T (P.chartToV y, ξ')
    have hT' : ContDiffOn ℝ ∞ T (P.baseCoord ×ˢ Metric.ball 0 P.radius) := hT
    have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 P.radius) :=
      hT'.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨P.chartToV_mem_baseCoord hy, hz⟩)
    have hg_diff : DifferentiableAt ℝ g (e_y.repr (e_y.repr.symm ξ)) := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
    rw [fderiv_comp_repr_eq e_y hg_diff, LinearIsometryEquiv.apply_symm_apply,
      ← P.frameNormalVecCoord_eq hy hξ a]
    exact (fderiv_curry_snd_eq P.isOpen_baseCoord Metric.isOpen_ball hT'
      (P.chartToV_mem_baseCoord hy) hξ (P.frameNormalVecCoord a (P.chartToV y, ξ))).symm
  · congr 1
    · congr 2; funext r s
      exact P.radialConnCoord_eq hy hξ a r s
    · rw [LinearIsometryEquiv.apply_symm_apply]

/-- Conjugated Hodge Laplacian acting on endomorphism-valued families on `P.paramDom`. -/
def normalConjLaplacianCoord
    (T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  let ψ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) → ℝ :=
    fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹
  let S : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun z ↦ ψ z • T z
  Real.sqrt (P.jacobianCoord p) •
    (-(∑ a : Fin (4 * k),
          (P.frameExtCovDerivCoord a (P.frameExtCovDerivCoord a S) p -
            ∑ c : Fin (4 * k),
              P.radialConnCoord a c a p • P.frameExtCovDerivCoord c S p)) +
      ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        P.radialCurvCoord i j i j p) • S p +
      (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
        P.radialCurvCoord i j r s p •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * S p))

theorem contDiffOn_normalConjLaplacianCoord
    {T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hT : ContDiffOn ℝ ∞ T P.paramDom) :
    ContDiffOn ℝ ∞ (P.normalConjLaplacianCoord T) P.paramDom := by
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (P.jacobianCoord z)) P.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (P.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (P.contDiffOn_jacobianCoord z hz)
  have hψ : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹) P.paramDom :=
    hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos hz)).ne'
  have hS : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T z)
      P.paramDom :=
    hψ.smul hT
  have hterm1 : ContDiffOn ℝ ∞ (fun p ↦ -(∑ a : Fin (4 * k),
      (P.frameExtCovDerivCoord a (P.frameExtCovDerivCoord a
        (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T z)) p -
        ∑ c : Fin (4 * k), P.radialConnCoord a c a p •
          P.frameExtCovDerivCoord c (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T z) p)))
      P.paramDom :=
    (ContDiffOn.sum fun a _ ↦
      (P.contDiffOn_frameExtCovDerivCoord a
        (P.contDiffOn_frameExtCovDerivCoord a hS)).sub
      (ContDiffOn.sum fun c _ ↦ (P.contDiffOn_radialConnCoord a c a).smul
        (P.contDiffOn_frameExtCovDerivCoord c hS))).neg
  have hterm2 : ContDiffOn ℝ ∞ (fun p ↦
      ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k), P.radialCurvCoord i j i j p) •
        ((Real.sqrt (P.jacobianCoord p))⁻¹ • T p)) P.paramDom :=
    ((contDiffOn_const (c := (1 / 4 : ℝ))).mul
      (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
        P.contDiffOn_radialCurvCoord i j i j)).smul hS
  have hterm3 : ContDiffOn ℝ ∞ (fun p ↦
      (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
        P.radialCurvCoord i j r s p •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) *
            ((Real.sqrt (P.jacobianCoord p))⁻¹ • T p))) P.paramDom :=
    (contDiffOn_const (c := (1 / 8 : ℝ))).smul (ContDiffOn.sum fun i _ ↦
      ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun s _ ↦
        (P.contDiffOn_radialCurvCoord i j r s).smul ((contDiffOn_const (c :=
          LinearMap.toContinuousLinearMap (cliffL i) *
          LinearMap.toContinuousLinearMap (cliffL j) *
          LinearMap.toContinuousLinearMap (cliffR r) *
          LinearMap.toContinuousLinearMap (cliffR s))).mul hS))
  exact hjSqrt.smul ((hterm1.add hterm2).add hterm3)

theorem normalConjLaplacianCoord_eq
    {T : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hT : ContDiffOn ℝ ∞ T P.paramDom) {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.normalConjLaplacianCoord T (P.chartToV y, ξ) =
      normalConjLaplacianEnd h e_y (fun v ↦ T (P.chartToV y, e_y.repr v))
        (e_y.repr.symm ξ) := by
  intro h e_y
  let u := P.chartToV y
  let v := e_y.repr.symm ξ
  let ψ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) → ℝ :=
    fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹
  let S : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun z ↦ ψ z • T z
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (P.jacobianCoord z)) P.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (P.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (P.contDiffOn_jacobianCoord z hz)
  have hS_cd : ContDiffOn ℝ ∞ S P.paramDom :=
    (hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos hz)).ne').smul hT
  let ψ_y : TangentSpace 𝓘(ℝ, E) y → ℝ :=
    fun z ↦ (Real.sqrt (riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis
      (riemannianExp 𝓘(ℝ, E) M y) z))⁻¹
  let S_y : TangentSpace 𝓘(ℝ, E) y →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun z ↦ ψ_y z • T (u, e_y.repr z)
  have hS_ball : ∀ z ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius,
      S (u, e_y.repr z) = S_y z := fun z hz ↦ by
    have hzξ : e_y.repr z ∈ Metric.ball 0 P.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    change (Real.sqrt (P.jacobianCoord (P.chartToV y, e_y.repr z)))⁻¹ • T (u, e_y.repr z) =
      (Real.sqrt (riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis
        (riemannianExp 𝓘(ℝ, E) M y) z))⁻¹ • T (u, e_y.repr z)
    rw [P.jacobianCoord_eq hy hzξ, LinearIsometryEquiv.symm_apply_apply]
  have hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hS_ev : (fun z ↦ S (u, e_y.repr z)) =ᶠ[𝓝 v] S_y :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) hS_ball
  have hS_val : S (u, ξ) = S_y v := by
    have h0 := hS_ev.eq_of_nhds
    dsimp only [v] at h0
    rwa [LinearIsometryEquiv.apply_symm_apply] at h0
  have hcov1 : ∀ c : Fin (4 * k),
      P.frameExtCovDerivCoord c S (u, ξ) = frameExtCovDerivEnd h e_y c S_y v := fun c ↦ by
    rw [P.frameExtCovDerivCoord_eq c hS_cd hy hξ, frameExtCovDerivEnd_def, frameExtCovDerivEnd_def,
      hS_ev.fderiv_eq, hS_ev.eq_of_nhds]
  have hcov2 : ∀ a : Fin (4 * k),
      P.frameExtCovDerivCoord a (P.frameExtCovDerivCoord a S) (u, ξ) =
        frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S_y) v := fun a ↦ by
    have hD_ev : (fun z ↦ P.frameExtCovDerivCoord a S (u, e_y.repr z)) =ᶠ[𝓝 v]
        frameExtCovDerivEnd h e_y a S_y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
      have hzξ : e_y.repr z ∈ Metric.ball 0 P.radius := by
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hS_ev_z : (fun z' ↦ S (u, e_y.repr z')) =ᶠ[𝓝 z] S_y :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hS_ball
      rw [P.frameExtCovDerivCoord_eq a hS_cd hy hzξ, LinearIsometryEquiv.symm_apply_apply,
        frameExtCovDerivEnd_def, frameExtCovDerivEnd_def, hS_ev_z.fderiv_eq, hS_ev_z.eq_of_nhds]
    rw [P.frameExtCovDerivCoord_eq a (P.contDiffOn_frameExtCovDerivCoord a hS_cd) hy hξ,
      frameExtCovDerivEnd_def, frameExtCovDerivEnd_def, hD_ev.fderiv_eq, hD_ev.eq_of_nhds]
  have hpart1 : -(∑ a : Fin (4 * k),
        (P.frameExtCovDerivCoord a (P.frameExtCovDerivCoord a S) (u, ξ) -
          ∑ c : Fin (4 * k), P.radialConnCoord a c a (u, ξ) •
            P.frameExtCovDerivCoord c S (u, ξ))) =
      -(∑ a : Fin (4 * k),
        (frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S_y) v -
          ∑ c : Fin (4 * k), frameConn (radialParallelFrame h e_y) a c a
            (riemannianExp 𝓘(ℝ, E) M y v) • frameExtCovDerivEnd h e_y c S_y v)) := by
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hcov2 a]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [P.radialConnCoord_eq hy hξ a c a, hcov1 c]
  have hpart2 : ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        P.radialCurvCoord i j i j (u, ξ)) • S (u, ξ) =
      ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        frameCurv (radialParallelFrame h e_y) i j i j
          (riemannianExp 𝓘(ℝ, E) M y v)) • S_y v := by
    rw [hS_val]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      P.radialCurvCoord_eq hy hξ i j i j
  have hpart3 : (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
        P.radialCurvCoord i j r s (u, ξ) •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * S (u, ξ)) =
      (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
        frameCurv (radialParallelFrame h e_y) i j r s
          (riemannianExp 𝓘(ℝ, E) M y v) •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * S_y v) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [P.radialCurvCoord_eq hy hξ i j r s, hS_val]
  rw [normalConjLaplacianCoord, normalConjLaplacianEnd_def]
  change Real.sqrt (P.jacobianCoord (u, ξ)) • _ =
    Real.sqrt (riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis
      (riemannianExp 𝓘(ℝ, E) M y) v) • _
  rw [P.jacobianCoord_eq hy hξ, hpart1, hpart2, hpart3]

/-! ### 3. Jointly smooth heat transport coefficients -/

/-- Heat transport coefficients `Ψ_m(u, ξ)` as a smooth family on `P.paramDom`. -/
def transportCoeffCoord :
    ℕ → EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))
  | 0 => fun _ ↦ 1
  | m + 1 => fun p ↦
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • P.normalConjLaplacianCoord (transportCoeffCoord m) (p.1, s • p.2)

@[simp]
theorem transportCoeffCoord_zero
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    P.transportCoeffCoord 0 p = 1 := by rfl

theorem transportCoeffCoord_succ (m : ℕ)
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    P.transportCoeffCoord (m + 1) p =
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • P.normalConjLaplacianCoord (P.transportCoeffCoord m) (p.1, s • p.2) := by
  rfl

theorem contDiffOn_transportCoeffCoord (m : ℕ) :
    ContDiffOn ℝ ∞ (P.transportCoeffCoord m) P.paramDom := by
  induction m with
  | zero => exact contDiffOn_const
  | succ m ih =>
    have hL := P.contDiffOn_normalConjLaplacianCoord ih
    let V := EuclideanSpace ℝ (Fin (4 * k))
    let G : (V × V) → ℝ → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun p s ↦ (s ^ m) • P.normalConjLaplacianCoord (P.transportCoeffCoord m) (p.1, s • p.2)
    have hmap : ContDiff ℝ ∞ (fun q : (V × V) × ℝ ↦ (q.1.1, q.2 • q.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
    have hG : ContDiffOn ℝ ∞ G.uncurry (P.paramDom ×ˢ Set.uIcc (0 : ℝ) 1) := by
      refine (contDiffOn_snd.pow m).smul (hL.comp hmap.contDiffOn ?_)
      rintro ⟨⟨u, ξ⟩, s⟩ ⟨hp, hs⟩
      obtain ⟨hu, hξ⟩ := hp
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      refine ⟨hu, ?_⟩
      simp only [Metric.mem_ball, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hξ
    have hEq : P.transportCoeffCoord (m + 1) = fun p ↦ -∫ s in (0 : ℝ)..1, G p s :=
      funext fun p ↦ P.transportCoeffCoord_succ m p
    rw [hEq]
    exact (hG.parametric_intervalIntegral P.isOpen_paramDom).neg

theorem transportCoeffCoord_eq (m : ℕ) {y : M} (hy : y ∈ P.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * k))} (hξ : ξ ∈ Metric.ball 0 P.radius) :
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    P.transportCoeffCoord m (P.chartToV y, ξ) =
      transportCoeff h e_y m (e_y.repr.symm ξ) := by
  induction m generalizing ξ with
  | zero =>
    intro h e_y
    rw [transportCoeffCoord_zero, transportCoeff_zero]
  | succ m ih =>
    intro h e_y
    rw [transportCoeffCoord_succ, transportCoeff_succ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
    have hsξ : s • ξ ∈ Metric.ball 0 P.radius := by
      simp only [Metric.mem_ball, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hξ
    congr 1
    rw [P.normalConjLaplacianCoord_eq (P.contDiffOn_transportCoeffCoord m) hy hsξ]
    have hT_ev : (fun z ↦ P.transportCoeffCoord m (P.chartToV y, e_y.repr z)) =ᶠ[
        𝓝 (e_y.repr.symm (s • ξ))] transportCoeff h e_y m := by
      have hsv : e_y.repr.symm (s • ξ) ∈
          Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius := by
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hsξ
      filter_upwards [Metric.isOpen_ball.mem_nhds hsv] with z hz
      have hzξ : e_y.repr z ∈ Metric.ball 0 P.radius := by
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hih := ih hzξ
      dsimp only at hih
      rwa [LinearIsometryEquiv.symm_apply_apply] at hih
    have hL_congr : ∀ {T₁ T₂ : TangentSpace 𝓘(ℝ, E) y →
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
          {v₀ : TangentSpace 𝓘(ℝ, E) y},
        T₁ =ᶠ[𝓝 v₀] T₂ →
        normalConjLaplacianEnd h e_y T₁ v₀ = normalConjLaplacianEnd h e_y T₂ v₀ := by
      intro T₁ T₂ v₀ hEq
      let ψ_y : TangentSpace 𝓘(ℝ, E) y → ℝ :=
        fun z ↦ (Real.sqrt (riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis
          (riemannianExp 𝓘(ℝ, E) M y) z))⁻¹
      let S₁ : TangentSpace 𝓘(ℝ, E) y →
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        fun z ↦ ψ_y z • T₁ z
      let S₂ : TangentSpace 𝓘(ℝ, E) y →
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        fun z ↦ ψ_y z • T₂ z
      have hS_ev : S₁ =ᶠ[𝓝 v₀] S₂ := hEq.mono fun z hz ↦ by simp only [S₁, S₂, hz]
      have hD_ev : ∀ a : Fin (4 * k),
          frameExtCovDerivEnd h e_y a S₁ =ᶠ[𝓝 v₀]
            frameExtCovDerivEnd h e_y a S₂ := fun a ↦ by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hS_ev] with z hz
        rw [frameExtCovDerivEnd_def, frameExtCovDerivEnd_def, hz.fderiv_eq, hz.eq_of_nhds]
      have hDD : ∀ a : Fin (4 * k),
          frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S₁) v₀ =
            frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S₂) v₀ := fun a ↦ by
        rw [frameExtCovDerivEnd_def (T := frameExtCovDerivEnd h e_y a S₁),
          frameExtCovDerivEnd_def (T := frameExtCovDerivEnd h e_y a S₂),
          (hD_ev a).fderiv_eq, (hD_ev a).eq_of_nhds]
      have h1 : -(∑ a : Fin (4 * k),
            (frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S₁) v₀ -
              ∑ c : Fin (4 * k), frameConn (radialParallelFrame h e_y) a c a
                (riemannianExp 𝓘(ℝ, E) M y v₀) • frameExtCovDerivEnd h e_y c S₁ v₀)) =
          -(∑ a : Fin (4 * k),
            (frameExtCovDerivEnd h e_y a (frameExtCovDerivEnd h e_y a S₂) v₀ -
              ∑ c : Fin (4 * k), frameConn (radialParallelFrame h e_y) a c a
                (riemannianExp 𝓘(ℝ, E) M y v₀) •
                  frameExtCovDerivEnd h e_y c S₂ v₀)) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hDD a]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ by rw [(hD_ev c).eq_of_nhds]
      have h2 : ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
            frameCurv (radialParallelFrame h e_y) i j i j
              (riemannianExp 𝓘(ℝ, E) M y v₀)) • S₁ v₀ =
          ((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
            frameCurv (radialParallelFrame h e_y) i j i j
              (riemannianExp 𝓘(ℝ, E) M y v₀)) • S₂ v₀ := by
        rw [hS_ev.eq_of_nhds]
      have h3 : (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
            ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
            frameCurv (radialParallelFrame h e_y) i j r s (riemannianExp 𝓘(ℝ, E) M y v₀) •
              ((LinearMap.toContinuousLinearMap (cliffL i) *
                LinearMap.toContinuousLinearMap (cliffL j) *
                LinearMap.toContinuousLinearMap (cliffR r) *
                LinearMap.toContinuousLinearMap (cliffR s)) * S₁ v₀) =
          (1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
            ∑ r : Fin (4 * k), ∑ s : Fin (4 * k),
            frameCurv (radialParallelFrame h e_y) i j r s (riemannianExp 𝓘(ℝ, E) M y v₀) •
              ((LinearMap.toContinuousLinearMap (cliffL i) *
                LinearMap.toContinuousLinearMap (cliffL j) *
                LinearMap.toContinuousLinearMap (cliffR r) *
                LinearMap.toContinuousLinearMap (cliffR s)) * S₂ v₀) := by
        rw [hS_ev.eq_of_nhds]
      rw [normalConjLaplacianEnd_def, normalConjLaplacianEnd_def]
      change Real.sqrt _ • _ = Real.sqrt _ • _
      rw [h1, h2, h3]
    rw [hL_congr hT_ev, map_smul]

theorem contDiffOn_normalConjLaplacianCoord_transportCoeff (m : ℕ) :
    ContDiffOn ℝ ∞ (P.normalConjLaplacianCoord (P.transportCoeffCoord m)) P.paramDom :=
  P.contDiffOn_normalConjLaplacianCoord (P.contDiffOn_transportCoeffCoord m)

theorem frameExtCovDerivCoord_congr_of_eventuallyEq (a : Fin (4 * k))
    {T₁ T₂ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))}
    (h : T₁ =ᶠ[𝓝 p] T₂) :
    P.frameExtCovDerivCoord a T₁ p = P.frameExtCovDerivCoord a T₂ p := by
  unfold frameExtCovDerivCoord
  rw [h.fderiv_eq, h.eq_of_nhds]

theorem normalConjLaplacianCoord_congr_of_eventuallyEq
    {T₁ T₂ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))}
    (h : T₁ =ᶠ[𝓝 p] T₂) :
    P.normalConjLaplacianCoord T₁ p = P.normalConjLaplacianCoord T₂ p := by
  have hS : (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T₁ z) =ᶠ[𝓝 p]
      (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T₂ z) :=
    h.mono fun z hz ↦ by simp [hz]
  have hcov : ∀ a : Fin (4 * k),
      P.frameExtCovDerivCoord a (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T₁ z) =ᶠ[𝓝 p]
      P.frameExtCovDerivCoord a (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ • T₂ z) := fun a ↦ by
    filter_upwards [hS.eventually_nhds] with z hz
    exact P.frameExtCovDerivCoord_congr_of_eventuallyEq a hz
  unfold normalConjLaplacianCoord
  dsimp only
  rw [hS.eq_of_nhds]
  congr 1; congr 1; congr 1
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [P.frameExtCovDerivCoord_congr_of_eventuallyEq a (hcov a)]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [(hcov c).eq_of_nhds]

theorem frameExtCovDerivCoord_zero (a : Fin (4 * k))
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    P.frameExtCovDerivCoord a (fun _ ↦ 0) p = 0 := by
  unfold frameExtCovDerivCoord
  simp

theorem normalConjLaplacianCoord_zero
    (p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :
    P.normalConjLaplacianCoord (fun _ ↦ 0) p = 0 := by
  unfold normalConjLaplacianCoord
  dsimp only
  have hS0 : (fun z ↦ (Real.sqrt (P.jacobianCoord z))⁻¹ •
      (0 : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))) = fun _ ↦ 0 := by
    ext z x; simp
  have hcov0 : ∀ a, P.frameExtCovDerivCoord a (fun _ ↦ 0) = fun _ ↦ 0 := fun a ↦
    funext fun z ↦ P.frameExtCovDerivCoord_zero a z
  rw [hS0]
  ext v
  simp [hcov0]

end NormalFramePatch

end CoordinateOperators

end PaperLib

end
