/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixBounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Chart Volume Change of Variables and Smooth Local Log Inversion

Provides two geometric integration primitives on `NormalFramePatch`:
1. Smooth chart volume density `NormalFramePatch.chartVolDensity` and exact chart-coordinate
   change of variables `NormalFramePatch.setIntegral_chartFromV_eq`.
2. Smooth local inversion `LocalLogInv` of `v ↦ P.logMap (P.chartFromV v, Qx.chartFromV u)` with
   exact diagonal Jacobian cancellation `P.chartVolDensity (ψ (u, 0)) * jac (u, 0) = 1` and
   Bochner change of variables `LocalLogInv.integral_eq_ball`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat Matrix

namespace PaperLib

open TauCeti

/-! ### 1. Chart volume density and chart-coordinate integration -/

section ChartVolume

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

namespace NormalFramePatch

variable (P : NormalFramePatch hdim o)

/-- Frame-component Jacobian matrix of `P.chartFromV` in the orthonormal frame `P.frame`. -/
def chartJacMat (v : EuclideanSpace ℝ (Fin (4 * k))) :
    Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ :=
  Matrix.of fun d c ↦
    ⟪P.frame d (P.chartFromV v),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v
        (EuclideanSpace.single c (1 : ℝ))⟫_ℝ

/-- Smooth chart volume density `√det(Jᵀ J)` of `P.chartFromV` on `P.frameCoord`. -/
def chartVolDensity (v : EuclideanSpace ℝ (Fin (4 * k))) : ℝ :=
  Real.sqrt (((P.chartJacMat v)ᵀ * P.chartJacMat v).det)

theorem chartJacMat_def (v : EuclideanSpace ℝ (Fin (4 * k))) :
    P.chartJacMat v = Matrix.of fun d c ↦
      ⟪P.frame d (P.chartFromV v),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v
          (EuclideanSpace.single c (1 : ℝ))⟫_ℝ := by rfl

theorem chartVolDensity_def (v : EuclideanSpace ℝ (Fin (4 * k))) :
    P.chartVolDensity v = Real.sqrt (((P.chartJacMat v)ᵀ * P.chartJacMat v).det) := by rfl

theorem chartVolDensity_eq_abs_det (v : EuclideanSpace ℝ (Fin (4 * k))) :
    P.chartVolDensity v = |(P.chartJacMat v).det| := by
  rw [chartVolDensity, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

@[simp]
theorem chartVolDensity_nonneg (v : EuclideanSpace ℝ (Fin (4 * k))) :
    0 ≤ P.chartVolDensity v :=
  Real.sqrt_nonneg _

theorem chartJacMat_transpose_mul_self {v : EuclideanSpace ℝ (Fin (4 * k))}
    (hv : v ∈ P.frameCoord) :
    (P.chartJacMat v)ᵀ * P.chartJacMat v =
      Matrix.gram ℝ (fun c : Fin (4 * k) ↦
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v
          (EuclideanSpace.single c (1 : ℝ))) := by
  let e := P.frameBasisAt (P.chartFromV_mem_frameSet hv)
  ext i j
  rw [Matrix.mul_apply, Matrix.gram_apply]
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans (e.sum_inner_mul_inner _ _)
  simp only [Matrix.transpose_apply, chartJacMat, Matrix.of_apply, e,
    P.frameBasisAt_apply (P.chartFromV_mem_frameSet hv) d]
  rw [real_inner_comm (P.frame d _) _]

theorem chartVolDensity_eq_riemannianJacobian {v : EuclideanSpace ℝ (Fin (4 * k))}
    (hv : v ∈ P.frameCoord) :
    P.chartVolDensity v =
      riemannianJacobian (I := 𝓘(ℝ, E))
        (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).toBasis P.chartFromV v := by
  rw [chartVolDensity, P.chartJacMat_transpose_mul_self hv, riemannianJacobian_eq_sqrt_det_gram]
  congr 2; ext i j
  simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

theorem chartJacMat_det_ne_zero {v : EuclideanSpace ℝ (Fin (4 * k))}
    (hv : v ∈ P.frameCoord) : (P.chartJacMat v).det ≠ 0 := by
  let x := P.chartFromV v
  have hx : x ∈ P.frameSet := P.chartFromV_mem_frameSet hv
  have hmd_from :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v :=
    (P.contMDiffOn_chartFromV_frameCoord.contMDiffAt
      (P.isOpen_frameCoord.mem_nhds hv)).mdifferentiableAt (by simp)
  have hmd_to :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) P.chartToV x :=
    (P.contMDiffOn_chartToV.contMDiffAt
      (P.isOpen_frameSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp_ev : (P.chartToV ∘ P.chartFromV) =ᶠ[𝓝 v] id := by
    filter_upwards [P.isOpen_frameCoord.mem_nhds hv] with u hu
    exact P.chartToV_chartFromV_of_frameCoord hu
  have hcomp_id : fderiv ℝ (P.chartToV ∘ P.chartFromV) v =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k))) := by
    rw [hcomp_ev.fderiv_eq, fderiv_id]
  have hcomp_mf : ∀ w : EuclideanSpace ℝ (Fin (4 * k)),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) P.chartToV x
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v w) = w := by
    intro w
    have h1 := DFunLike.congr_fun (mfderiv_comp v hmd_to hmd_from) w
    have h2 := DFunLike.congr_fun
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := P.chartToV ∘ P.chartFromV) (x := v)) w
    rw [hcomp_id] at h2
    exact h1.symm.trans h2
  have hinj_from : Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v) := by
    intro w₁ w₂ h
    have h1 := hcomp_mf w₁
    have h2 := hcomp_mf w₂
    rw [← h1, ← h2, h]
  let e := P.frameBasisAt hx
  let L : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] EuclideanSpace ℝ (Fin (4 * k)) :=
    e.repr.toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v)
  have hinjL : Function.Injective L := e.repr.injective.comp hinj_from
  let b := (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b L.toLinearMap = P.chartJacMat v := by
    ext d c
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change e.repr (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v
      (EuclideanSpace.single c 1)) d = _
    rw [e.repr_apply_apply, P.frameBasisAt_apply hx d]
    rfl
  have hbijL : Function.Bijective L.toLinearMap :=
    (LinearMap.injective_iff_surjective.mp hinjL) |> fun hsurj ↦ ⟨hinjL, hsurj⟩
  have hne : LinearMap.det L.toLinearMap ≠ 0 := by
    let eqv := LinearEquiv.ofBijective L.toLinearMap hbijL
    have hmul : LinearMap.det L.toLinearMap * LinearMap.det eqv.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : L.toLinearMap.comp eqv.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun w ↦ eqv.apply_symm_apply w
      rw [hid, LinearMap.det_id]
    intro h0; rw [h0, zero_mul] at hmul; norm_num at hmul
  rwa [← LinearMap.det_toMatrix b, hmat] at hne

theorem chartVolDensity_pos {v : EuclideanSpace ℝ (Fin (4 * k))}
    (hv : v ∈ P.frameCoord) : 0 < P.chartVolDensity v := by
  rw [P.chartVolDensity_eq_abs_det]
  exact abs_pos.mpr (P.chartJacMat_det_ne_zero hv)

theorem contDiffOn_chartJacMat (d c : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (fun v ↦ P.chartJacMat v d c) P.frameCoord := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (b := P.chartFromV)
    ((P.isLocalFrame.contMDiffOn d).comp P.contMDiffOn_chartFromV_frameCoord
      (fun _ hv ↦ P.chartFromV_mem_frameSet hv))
    (P.contMDiffOn_chartFromV_frameCoord.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp)
      P.isOpen_frameCoord (EuclideanSpace.single c (1 : ℝ)))

theorem contDiffOn_chartVolDensity :
    ContDiffOn ℝ ∞ P.chartVolDensity P.frameCoord := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun v ↦ ((P.chartJacMat v)ᵀ * P.chartJacMat v).det)
      P.frameCoord := by
    have hent : ∀ i j : Fin (4 * k),
        ContDiffOn ℝ ∞ (fun v ↦ ((P.chartJacMat v)ᵀ * P.chartJacMat v) i j) P.frameCoord :=
      fun i j ↦ by
        have hEq : (fun v ↦ ((P.chartJacMat v)ᵀ * P.chartJacMat v) i j) =
            fun v ↦ ∑ d : Fin (4 * k), P.chartJacMat v d i * P.chartJacMat v d j :=
          funext fun v ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hEq]
        exact ContDiffOn.sum fun d _ ↦
          (P.contDiffOn_chartJacMat d i).mul (P.contDiffOn_chartJacMat d j)
    have hEq : (fun v ↦ ((P.chartJacMat v)ᵀ * P.chartJacMat v).det) =
        fun v ↦ ∑ σ : Equiv.Perm (Fin (4 * k)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin (4 * k), ((P.chartJacMat v)ᵀ * P.chartJacMat v) (σ i) i :=
      funext fun v ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    exact ContDiffOn.sum fun σ _ ↦
      contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hent (σ i) i)
  intro v hv
  have hpos : 0 < ((P.chartJacMat v)ᵀ * P.chartJacMat v).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero (P.chartJacMat_det_ne_zero hv)
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt v (hdet_cd v hv)

/-- Chart-coordinate Bochner change of variables over `P.frameSet`. -/
theorem setIntegral_chartFromV_eq [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} (hg : AEStronglyMeasurable g ((riemannianVolume 𝓘(ℝ, E) M).restrict P.frameSet)) :
    ∫ z in P.frameSet, g z ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ v in P.frameCoord, P.chartVolDensity v • g (P.chartFromV v) := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V M 1 :=
    { toFun := P.chartFromV
      invFun := P.chartToV
      source := P.frameCoord
      target := P.frameSet
      map_source' := fun _ hv ↦ P.chartFromV_mem_frameSet hv
      map_target' := fun _ hx ↦ P.chartToV_mem_frameCoord hx
      left_inv' := fun _ hv ↦ P.chartToV_chartFromV_of_frameCoord hv
      right_inv' := fun _ hx ↦ P.chartFromV_chartToV hx
      open_source := P.isOpen_frameCoord
      open_target := P.isOpen_frameSet
      contMDiffOn_toFun := P.contMDiffOn_chartFromV_frameCoord.of_le (by simp)
      contMDiffOn_invFun := P.contMDiffOn_chartToV.of_le (by simp) }
  let b := (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).toBasis
  have hb_haar : b.addHaar = (volume : Measure V) :=
    (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).addHaar_eq_volume
  let ρ : V → ENNReal := fun v ↦
    ENNReal.ofReal (riemannianJacobian (I := 𝓘(ℝ, E)) b P.chartFromV v)
  have hmeas : Measure.map P.chartFromV ((volume.restrict P.frameCoord).withDensity ρ) =
      (riemannianVolume 𝓘(ℝ, E) M).restrict P.frameSet := by
    have hm := Φ.map_withDensity_riemannianJacobian one_ne_zero b
    simpa only [hb_haar, Φ, ρ] using hm
  have hρ_aem : AEMeasurable ρ (volume.restrict P.frameCoord) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_riemannianJacobian b Φ.contMDiffOn_toFun P.isOpen_frameCoord)).aemeasurable
      P.isOpen_frameCoord.measurableSet
  have hΦ_aem : AEMeasurable P.chartFromV ((volume.restrict P.frameCoord).withDensity ρ) :=
    (Φ.contMDiffOn_toFun.continuousOn.aemeasurable P.isOpen_frameCoord.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg' : AEStronglyMeasurable g
      (Measure.map P.chartFromV ((volume.restrict P.frameCoord).withDensity ρ)) := by
    rwa [hmeas]
  rw [← hmeas, integral_map hΦ_aem hg',
    integral_withDensity_eq_integral_toReal_smul₀ hρ_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun P.isOpen_frameCoord.measurableSet fun v hv ↦ ?_
  dsimp only [ρ]
  rw [← P.chartVolDensity_eq_riemannianJacobian hv,
    ENNReal.toReal_ofReal (P.chartVolDensity_pos hv).le]

theorem integral_eq_setIntegral_chartFromV_of_support_subset [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} (hg : AEStronglyMeasurable g (riemannianVolume 𝓘(ℝ, E) M))
    (hsupp : Function.support g ⊆ P.frameSet) :
    ∫ z, g z ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ v in P.frameCoord, P.chartVolDensity v • g (P.chartFromV v) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      by_contra hne; exact hx (hsupp hne)),
    P.setIntegral_chartFromV_eq hg.restrict]

end NormalFramePatch

end ChartVolume

end PaperLib

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 2. Frame-coordinate composition and smooth local inversion of `logMap` -/

section FrameCompAndLocalLogInv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem frameKernelCoord_comp_apply (Qx P : NormalFramePatch hdim o)
    {x z : M} (hx : x ∈ Qx.frameSet) (hz : z ∈ P.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x z)
    (α : TangentSpace 𝓘(ℝ, E) z [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formToExt (Qx.frameBasisAt hx) (2 * k) (A α) =
      frameKernelCoord Qx P hx hz A (formToExt (P.frameBasisAt hz) (2 * k) α) := by
  simp only [frameKernelCoord_def, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

theorem frameKernelCoord_comp (Qx P Py : NormalFramePatch hdim o)
    {x z y : M} (hx : x ∈ Qx.frameSet) (hz : z ∈ P.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x z)
    (B : FormKernelFiber 𝓘(ℝ, E) (2 * k) z y) :
    frameKernelCoord Qx Py hx hy (A.comp B) =
      (frameKernelCoord Qx P hx hz A).comp (frameKernelCoord P Py hz hy B) := by
  ext v S
  simp only [frameKernelCoord_def, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

theorem formKernelHSNorm_sq_eq_sum_frameKernelCoord (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    (formKernelHSNorm A) ^ 2 =
      ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ‖frameKernelCoord Qx Py hx hy A (extBasis s.1)‖ ^ 2 := by
  rw [formKernelHSNorm_eq_sum_orthonormalBasis (Py.frameBasisAt hy) (Qx.frameBasisAt hx) A]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [frameKernelCoord_comp_apply Qx Py hx hy A, formToExt_basis (Py.frameBasisAt hy) (2 * k) s]

theorem formNorm_eq_norm_formToExt (P : NormalFramePatch hdim o) {x : M} (hx : x ∈ P.frameSet)
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) α =
      ‖formToExt (P.frameBasisAt hx) (2 * k) α‖ := by
  have hsq : (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) α) ^ 2 =
      ‖formToExt (P.frameBasisAt hx) (2 * k) α‖ ^ 2 := by
    rw [formNorm_sq, ← inner_formToExt (P.frameBasisAt hx) (2 * k) α α,
      real_inner_self_eq_norm_sq]
  nlinarith [formNorm_nonneg (2 * k) α,
    norm_nonneg (formToExt (P.frameBasisAt hx) (2 * k) α)]

end FrameCompAndLocalLogInv

end TauCeti

namespace PaperLib

open TauCeti

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem NormalFramePatch.logMap_eq_zero_iff (P : NormalFramePatch hdim o)
    {x y : M} (hdom : (y, x) ∈ P.dom) :
    P.logMap (y, x) = 0 ↔ x = y := by
  rcases (P.mem_dom_iff (y, x)).mp hdom with ⟨hy, v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  rw [← hxv, P.logMap_eq y hy v hv]
  constructor
  · intro h0
    have hv0 : v = 0 := (frameOrthonormalBasis P.isLocalFrame P.orthonormal
      (P.baseSet_subset_frameSet hy)).repr.injective (by simpa using h0)
    rw [hv0, riemannianExp_zero]
  · intro hxy
    have hv0 : v = 0 := (P.normalDomain y hy).injOn hv (Metric.mem_ball_self P.radius_pos)
      (hxy.trans (riemannianExp_zero y).symm)
    simp [hv0]

end

end PaperLib

namespace TauCeti

open PaperLib (NormalFramePatch)

section FrameCompAndLocalLogInv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

private theorem contDiff_clm_det (n : ℕ) :
    ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      LinearMap.det L.toLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hEq : (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      LinearMap.det L.toLinearMap) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) (σ i) := by
    funext L
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hEq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) (σ i)).contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

private theorem fderiv_logMap_snd_at_self (P : NormalFramePatch hdim o)
    {v₀ : EuclideanSpace ℝ (Fin (4 * k))} (hv₀ : v₀ ∈ P.baseCoord) :
    let y₀ := P.chartFromV v₀
    let e₀ := P.frameBasisAt (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv₀))
    fderiv ℝ (fun v ↦ P.logMap (y₀, P.chartFromV v)) v₀ =
      e₀.repr.toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v₀) := by
  intro y₀ e₀
  have hy₀ : y₀ ∈ P.baseSet := P.chartFromV_mem_baseSet hv₀
  let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y₀) P.radius
  have hnorm := P.normalDomain y₀ hy₀
  have hU_open : IsOpen (riemannianExp 𝓘(ℝ, E) M y₀ '' U) := hnorm.isOpen_image
  have hy₀_mem : y₀ ∈ riemannianExp 𝓘(ℝ, E) M y₀ '' U :=
    ⟨0, Metric.mem_ball_self P.radius_pos, riemannianExp_zero y₀⟩
  have hfrom_md :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v₀ :=
    (P.contMDiffOn_chartFromV_frameCoord.contMDiffAt
      (P.isOpen_frameCoord.mem_nhds (P.chartToV_chartFromV hv₀ ▸
        P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hy₀)))).mdifferentiableAt (by simp)
  have hlog_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y₀)
      (riemannianLog 𝓘(ℝ, E) M y₀ U) y₀ :=
    (hnorm.contMDiffOn_riemannianLog.contMDiffAt (hU_open.mem_nhds hy₀_mem)).mdifferentiableAt
      (by simp)
  have hlog_mf_apply : ∀ w : TangentSpace 𝓘(ℝ, E) y₀,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y₀) (riemannianLog 𝓘(ℝ, E) M y₀ U) y₀ w = w := by
    intro w
    have hcomp := hnorm.mfderiv_riemannianLog_comp_mfderiv_riemannianExp
      (Metric.mem_ball_self P.radius_pos)
    have hw := DFunLike.congr_fun hcomp w
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y₀) (riemannianLog 𝓘(ℝ, E) M y₀ U)
      (riemannianExp 𝓘(ℝ, E) M y₀ 0)
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y₀) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y₀) 0 w) = w at hw
    rwa [mfderiv_riemannianExp_apply_zero, riemannianExp_zero] at hw
  have hW_open : IsOpen {v ∈ P.frameCoord | P.chartFromV v ∈ riemannianExp 𝓘(ℝ, E) M y₀ '' U} :=
    P.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
      P.isOpen_frameCoord hU_open
  have hv₀_fr : v₀ ∈ P.frameCoord :=
    P.chartToV_chartFromV hv₀ ▸ P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hy₀)
  have hev : (fun v ↦ P.logMap (y₀, P.chartFromV v)) =ᶠ[𝓝 v₀]
      fun v ↦ e₀.repr (riemannianLog 𝓘(ℝ, E) M y₀ U (P.chartFromV v)) := by
    filter_upwards [hW_open.mem_nhds ⟨hv₀_fr, hy₀_mem⟩] with v hv
    rcases hv.2 with ⟨w, hw, hxw⟩
    change riemannianExp 𝓘(ℝ, E) M y₀ w = P.chartFromV v at hxw
    rw [← hxw, P.logMap_eq y₀ hy₀ w hw, hnorm.riemannianLog_riemannianExp hw,
      frameOrthonormalBasis_eq_frameBasisAt P]
  have h1 := (e₀.repr.toContinuousLinearMap.hasMFDerivAt
    (x := riemannianLog 𝓘(ℝ, E) M y₀ U y₀)).comp v₀
    (hlog_md.hasMFDerivAt.comp v₀ hfrom_md.hasMFDerivAt)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [hev.fderiv_eq]
  have h3 := DFunLike.congr_fun
    (mfderiv_eq_fderiv (𝕜 := ℝ)
      (f := ⇑e₀.repr.toContinuousLinearMap ∘ riemannianLog 𝓘(ℝ, E) M y₀ U ∘ P.chartFromV)
      (x := v₀)) w
  have h4 := DFunLike.congr_fun h1.mfderiv w
  have h5 : fderiv ℝ (fun v ↦ e₀.repr (riemannianLog 𝓘(ℝ, E) M y₀ U (P.chartFromV v))) v₀ w =
      e₀.repr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y₀)
        (riemannianLog 𝓘(ℝ, E) M y₀ U) y₀
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v₀ w)) :=
    h3.symm.trans h4
  exact h5.trans (congrArg e₀.repr (hlog_mf_apply _))

private theorem fderiv_logMap_fst_at_self (P : NormalFramePatch hdim o)
    {v₀ : EuclideanSpace ℝ (Fin (4 * k))} (hv₀ : v₀ ∈ P.baseCoord) :
    let y₀ := P.chartFromV v₀
    let e₀ := P.frameBasisAt (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv₀))
    fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, y₀)) v₀ =
      -(e₀.repr.toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) P.chartFromV v₀)) := by
  intro y₀ e₀
  have hy₀ : y₀ ∈ P.baseSet := P.chartFromV_mem_baseSet hv₀
  have hv₀_fr : v₀ ∈ P.frameCoord :=
    P.chartToV_chartFromV hv₀ ▸ P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hy₀)
  let h : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      EuclideanSpace ℝ (Fin (4 * k)) := fun p ↦ P.logMap (P.chartFromV p.1, P.chartFromV p.2)
  let U : Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    {p | p.1 ∈ P.baseCoord ∧ p.2 ∈ P.frameCoord ∧ (P.chartFromV p.1, P.chartFromV p.2) ∈ P.dom}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (P.baseCoord ×ˢ P.frameCoord) := P.isOpen_baseCoord.prod P.isOpen_frameCoord
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) ↦ (P.chartFromV p.1, P.chartFromV p.2))
        (P.baseCoord ×ˢ P.frameCoord) :=
      (P.contMDiffOn_chartFromV.continuousOn.comp continuousOn_fst
        (fun p (hp : p ∈ P.baseCoord ×ˢ P.frameCoord) ↦ hp.1)).prodMk
        (P.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_snd
          (fun p (hp : p ∈ P.baseCoord ×ˢ P.frameCoord) ↦ hp.2))
    have hEq : U = (P.baseCoord ×ˢ P.frameCoord) ∩
        (fun p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          (P.chartFromV p.1, P.chartFromV p.2)) ⁻¹' P.dom := by
      ext p; simp [U, Set.mem_prod, and_assoc]
    rw [hEq]
    exact hcont.isOpen_inter_preimage h1 P.isOpen_dom
  have hp₀ : (v₀, v₀) ∈ U := ⟨hv₀, hv₀_fr, (P.mem_dom_iff (y₀, y₀)).mpr
    ⟨hy₀, 0, Metric.mem_ball_self P.radius_pos, riemannianExp_zero y₀⟩⟩
  have hh_cd : ContDiffOn ℝ ∞ h U := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine P.contMDiffOn_logMap.comp ?_ (fun p (hp : p ∈ U) ↦ hp.2.2)
    exact (P.contMDiffOn_chartFromV.comp contDiff_fst.contMDiff.contMDiffOn
      (fun p (hp : p ∈ U) ↦ hp.1)).prodMk
      (P.contMDiffOn_chartFromV_frameCoord.comp contDiff_snd.contMDiff.contMDiffOn
        (fun p (hp : p ∈ U) ↦ hp.2.1))
  have hh_fd : HasFDerivAt h (fderiv ℝ h (v₀, v₀)) (v₀, v₀) :=
    ((hh_cd.contDiffAt (hU_open.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
  have hdiag : (fun v ↦ h (v, v)) =ᶠ[𝓝 v₀] fun _ ↦ (0 : EuclideanSpace ℝ (Fin (4 * k))) := by
    filter_upwards [P.isOpen_baseCoord.mem_nhds hv₀] with v hv
    exact P.logMap_self (P.chartFromV_mem_baseSet hv)
  have hd_diag : HasFDerivAt (fun v ↦ h (v, v))
      ((fderiv ℝ h (v₀, v₀)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k)))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k)))))) v₀ :=
    hh_fd.comp (f := fun v ↦ (v, v)) v₀ ((hasFDerivAt_id v₀).prodMk (hasFDerivAt_id v₀))
  have hd_fst : HasFDerivAt (fun v ↦ h (v, v₀))
      ((fderiv ℝ h (v₀, v₀)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (4 * k)))
          (EuclideanSpace ℝ (Fin (4 * k))))) v₀ :=
    hh_fd.comp (f := fun v ↦ (v, v₀)) v₀
      ((hasFDerivAt_id v₀).prodMk (hasFDerivAt_const v₀ v₀))
  have hd_snd : HasFDerivAt (fun v ↦ h (v₀, v))
      ((fderiv ℝ h (v₀, v₀)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (4 * k)))
          (EuclideanSpace ℝ (Fin (4 * k))))) v₀ :=
    hh_fd.comp (f := fun v ↦ (v₀, v)) v₀
      ((hasFDerivAt_const v₀ v₀).prodMk (hasFDerivAt_id v₀))
  have hsum0 : (fderiv ℝ h (v₀, v₀)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k)))).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k))))) = 0 := by
    rw [← hd_diag.fderiv, hdiag.fderiv_eq, fderiv_const_apply]
  rw [show (fun v ↦ P.logMap (P.chartFromV v, y₀)) = fun v ↦ h (v, v₀) from rfl, hd_fst.fderiv,
    ← fderiv_logMap_snd_at_self P hv₀,
    show (fun v ↦ P.logMap (y₀, P.chartFromV v)) = fun v ↦ h (v₀, v) from rfl, hd_snd.fderiv]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw0 := DFunLike.congr_fun hsum0 w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.inl_apply] at hw0 ⊢
  have hsplit : (w, w) = (w, (0 : EuclideanSpace ℝ (Fin (4 * k)))) +
      ((0 : EuclideanSpace ℝ (Fin (4 * k))), w) := Prod.ext (by simp) (by simp)
  rw [hsplit, map_add] at hw0
  exact eq_neg_of_add_eq_zero_left hw0

private theorem abs_det_fderiv_logMap_fst_eq_chartVolDensity (P : NormalFramePatch hdim o)
    {v₀ : EuclideanSpace ℝ (Fin (4 * k))} (hv₀ : v₀ ∈ P.baseCoord) :
    |LinearMap.det (fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, P.chartFromV v₀)) v₀).toLinearMap| =
      P.chartVolDensity v₀ := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let y₀ := P.chartFromV v₀
  have hy₀ : y₀ ∈ P.baseSet := P.chartFromV_mem_baseSet hv₀
  have hv₀_fr : v₀ ∈ P.frameCoord :=
    P.chartToV_chartFromV hv₀ ▸ P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hy₀)
  let e₀ := P.frameBasisAt (P.baseSet_subset_frameSet hy₀)
  let L : V →L[ℝ] V := e₀.repr.toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) P.chartFromV v₀)
  have hneg : fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, y₀)) v₀ = -L :=
    fderiv_logMap_fst_at_self P hv₀
  rw [hneg, ContinuousLinearMap.toLinearMap_neg,
    show -L.toLinearMap = (-1 : ℝ) • L.toLinearMap from LinearMap.ext fun w ↦ by simp,
    LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    P.chartVolDensity_eq_abs_det]
  congr 1
  let b := (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext d c
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  change e₀.repr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) P.chartFromV v₀ (EuclideanSpace.single c 1)) d = _
  rw [e₀.repr_apply_apply, P.frameBasisAt_apply _ d]
  rfl

/-- Smooth local inverse `ψ(u, ξ)` solving `P.logMap (P.chartFromV (ψ(u, ξ)), Qx.chartFromV u) = ξ`
around a diagonal point `P.chartFromV v₀ = Qx.chartFromV u₀ ∈ P.baseSet`, together with its smooth
Jacobian determinant `jac(u, ξ)` and compatible radial cutoff bump `bump` around `v₀`. -/
structure LocalLogInv (Qx P : NormalFramePatch hdim o)
    (u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))) where
  /-- Radius of the closed ball around `u₀` in `Qx.frameCoord`. -/
  uRad : ℝ
  uRad_pos : 0 < uRad
  /-- Radius of the ball around `v₀` in `P.baseCoord` containing the cutoff support. -/
  vRad : ℝ
  vRad_pos : 0 < vRad
  /-- Radius of the open ball around `0` in `ξ`-space on which `ψ` is `C^∞`. -/
  ξRad : ℝ
  ξRad_pos : 0 < ξRad
  /-- Smooth cutoff bump centered at `v₀`, equal to `1` on `closedBall v₀ (vRad / 2)` and `0`
  outside `ball v₀ vRad`. -/
  bump : ContDiffBump v₀
  bump_rIn : bump.rIn = vRad / 2
  bump_rOut : bump.rOut = vRad
  /-- Smooth local inverse `ψ(u, ξ)` of `v ↦ P.logMap (P.chartFromV v, Qx.chartFromV u)`. -/
  ψ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
    EuclideanSpace ℝ (Fin (4 * k))
  /-- Smooth positive Jacobian determinant `|(fderiv ℝ (fun ξ' ↦ ψ (u, ξ')) ξ).det|`. -/
  jac : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) → ℝ
  ball_u_subset : Metric.ball u₀ (2 * uRad) ⊆ Qx.frameCoord
  closedBall_v_subset : Metric.closedBall v₀ vRad ⊆ P.baseCoord
  ξRad_lt_radius : ξRad < P.radius / 3
  diag_mem_ball : ∀ u ∈ Metric.closedBall u₀ uRad,
    Qx.chartFromV u ∈ P.baseSet ∧ P.chartToV (Qx.chartFromV u) ∈ Metric.ball v₀ (vRad / 2)
  contDiffOn_ψ : ContDiffOn ℝ ∞ ψ (Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad)
  contDiffOn_jac : ContDiffOn ℝ ∞ jac (Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad)
  ψ_mem_baseCoord : ∀ p ∈ Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad, ψ p ∈ P.baseCoord
  pair_mem_dom : ∀ p ∈ Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad,
    (P.chartFromV (ψ p), Qx.chartFromV p.1) ∈ P.dom
  logMap_ψ : ∀ p ∈ Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad,
    P.logMap (P.chartFromV (ψ p), Qx.chartFromV p.1) = p.2
  ψ_zero : ∀ u ∈ Metric.closedBall u₀ uRad, ψ (u, 0) = P.chartToV (Qx.chartFromV u)
  jac_eq : ∀ p ∈ Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad,
    jac p = |LinearMap.det (fderiv ℝ (fun ξ' ↦ ψ (p.1, ξ')) p.2).toLinearMap|
  jac_pos : ∀ p ∈ Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad, 0 < jac p
  chartVolDensity_mul_jac_zero : ∀ u ∈ Metric.closedBall u₀ uRad,
    P.chartVolDensity (ψ (u, 0)) * jac (u, 0) = 1
  norm_le_half_ξRad_of_ψ_mem : ∀ u ∈ Metric.closedBall u₀ uRad, ∀ ξ ∈ Metric.ball 0 ξRad,
    ψ (u, ξ) ∈ Metric.closedBall v₀ vRad → ‖ξ‖ ≤ ξRad / 2
  injOn_ψ : ∀ u ∈ Metric.ball u₀ (2 * uRad),
    Set.InjOn (fun ξ ↦ ψ (u, ξ)) (Metric.ball 0 ξRad)
  ball_v_subset_image : ∀ u ∈ Metric.closedBall u₀ uRad,
    Metric.ball v₀ vRad ⊆ (fun ξ ↦ ψ (u, ξ)) '' Metric.ball 0 ξRad

namespace LocalLogInv

/-- Change-of-variables identity on `P.frameCoord` for integrands supported in `ball v₀ L.vRad`. -/
theorem integral_eq_ball {Qx P : NormalFramePatch hdim o}
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))} (L : LocalLogInv Qx P u₀ v₀)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Metric.closedBall u₀ L.uRad)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin (4 * k)) → F}
    (hsupp : Function.support g ⊆ Metric.ball v₀ L.vRad) :
    ∫ v in P.frameCoord, g v =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) L.ξRad,
        L.jac (u, ξ) • g (L.ψ (u, ξ)) := by
  have hu_open : u ∈ Metric.ball u₀ (2 * L.uRad) := by
    rw [Metric.mem_ball]
    have hle : dist u u₀ ≤ L.uRad := Metric.mem_closedBall.mp hu
    linarith [L.uRad_pos]
  let f : EuclideanSpace ℝ (Fin (4 * k)) → EuclideanSpace ℝ (Fin (4 * k)) := fun ξ ↦ L.ψ (u, ξ)
  have hf_img_sub : f '' Metric.ball 0 L.ξRad ⊆ P.frameCoord := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hv : f ξ ∈ P.baseCoord := L.ψ_mem_baseCoord (u, ξ) ⟨hu_open, hξ⟩
    exact P.chartToV_chartFromV hv ▸
      P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv))
  have hsub_v : Metric.ball v₀ L.vRad ⊆ f '' Metric.ball 0 L.ξRad := L.ball_v_subset_image u hu
  have hset_eq : ∫ v in P.frameCoord, g v = ∫ v in f '' Metric.ball 0 L.ξRad, g v := by
    have h1 : ∫ v in P.frameCoord, g v = ∫ v, g v :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
        by_contra hne; exact hv (hf_img_sub (hsub_v (hsupp hne)))
    have h2 : ∫ v in f '' Metric.ball 0 L.ξRad, g v = ∫ v, g v :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
        by_contra hne; exact hv (hsub_v (hsupp hne))
    exact h1.trans h2.symm
  rw [hset_eq]
  have hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 L.ξRad) :=
    L.contDiffOn_ψ.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hξ ↦ ⟨hu_open, hξ⟩
  have hfd : ∀ ξ ∈ Metric.ball 0 L.ξRad,
      HasFDerivWithinAt f (fderiv ℝ f ξ) (Metric.ball 0 L.ξRad) ξ := fun ξ hξ ↦
    ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    Metric.isOpen_ball.measurableSet hfd (L.injOn_ψ u hu_open) g]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
  rw [L.jac_eq (u, ξ) ⟨hu_open, hξ⟩]

/-- Global continuity of the chart-pulled bump
`Set.indicator P.frameSet (fun z ↦ L.bump (P.chartToV z))`. -/
theorem continuous_bump_chartToV {Qx P : NormalFramePatch hdim o}
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))} (L : LocalLogInv Qx P u₀ v₀) :
    Continuous (Set.indicator P.frameSet (fun z ↦ L.bump (P.chartToV z))) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ ∈ P.frameSet
  · refine ((L.bump.continuous.comp_continuousOn P.contMDiffOn_chartToV.continuousOn).continuousAt
      (P.isOpen_frameSet.mem_nhds hz₀)).congr ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hz₀] with z hz
    exact (Set.indicator_of_mem hz _).symm
  · have hcl : IsClosed (P.chartFromV '' Metric.closedBall v₀ L.vRad) :=
      ((isCompact_closedBall v₀ L.vRad).image_of_continuousOn
        (P.contMDiffOn_chartFromV.continuousOn.mono L.closedBall_v_subset)).isClosed
    have hz_not : z₀ ∉ P.chartFromV '' Metric.closedBall v₀ L.vRad := by
      rintro ⟨v, hv, rfl⟩
      exact hz₀ (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet (L.closedBall_v_subset hv)))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hz_not] with z hz
    by_cases hzf : z ∈ P.frameSet
    · rw [Set.indicator_of_mem hzf]
      symm
      refine L.bump.zero_of_le_dist ?_
      rw [L.bump_rOut]
      by_contra hlt
      push Not at hlt
      exact hz ⟨P.chartToV z, Metric.ball_subset_closedBall hlt, P.chartFromV_chartToV hzf⟩
    · exact (Set.indicator_of_notMem hzf _).symm

end LocalLogInv

private def logPhi (Qx P : NormalFramePatch hdim o) :
    EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) :=
  fun p ↦ (p.1, P.logMap (P.chartFromV p.2, Qx.chartFromV p.1))

private def logPhiDom (Qx P : NormalFramePatch hdim o) :
    Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
  {p | p.1 ∈ Qx.frameCoord ∧ p.2 ∈ P.baseCoord ∧ (P.chartFromV p.2, Qx.chartFromV p.1) ∈ P.dom}

private theorem exists_logPhi_homeomorph (Qx P : NormalFramePatch hdim o)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))}
    (hu₀ : u₀ ∈ Qx.frameCoord) (hv₀ : v₀ ∈ P.baseCoord)
    (heq : P.chartFromV v₀ = Qx.chartFromV u₀) :
    IsOpen (logPhiDom Qx P) ∧ (u₀, v₀) ∈ logPhiDom Qx P ∧
      ContDiffOn ℝ ∞ (logPhi Qx P) (logPhiDom Qx P) ∧
      ∃ H : OpenPartialHomeomorph
          (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
          (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))),
        (H : _ → _) = logPhi Qx P ∧ (u₀, v₀) ∈ H.source ∧
          (u₀, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈ H.target ∧
          {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) |
            ∃ e : (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) ≃L[ℝ]
              (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))),
            (e : _ →L[ℝ] _) = fderiv ℝ (logPhi Qx P) p} ∈ 𝓝 (u₀, v₀) := by
  have hU_open : IsOpen (logPhiDom Qx P) := by
    have h1 : IsOpen (Qx.frameCoord ×ˢ P.baseCoord) := Qx.isOpen_frameCoord.prod P.isOpen_baseCoord
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) ↦ (P.chartFromV p.2, Qx.chartFromV p.1))
        (Qx.frameCoord ×ˢ P.baseCoord) :=
      (P.contMDiffOn_chartFromV.continuousOn.comp continuousOn_snd
        (fun p (hp : p ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.2)).prodMk
        (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_fst
          (fun p (hp : p ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.1))
    have hEq : logPhiDom Qx P = (Qx.frameCoord ×ˢ P.baseCoord) ∩
        (fun p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          (P.chartFromV p.2, Qx.chartFromV p.1)) ⁻¹' P.dom := by
      ext p; simp [logPhiDom, Set.mem_prod, and_assoc]
    rw [hEq]
    exact hcont.isOpen_inter_preimage h1 P.isOpen_dom
  have hy₀ : P.chartFromV v₀ ∈ P.baseSet := P.chartFromV_mem_baseSet hv₀
  have hp₀ : (u₀, v₀) ∈ logPhiDom Qx P := ⟨hu₀, hv₀, by
    rw [← heq, P.mem_dom_iff]
    exact ⟨hy₀, 0, Metric.mem_ball_self P.radius_pos, riemannianExp_zero _⟩⟩
  have hΦ_cd : ContDiffOn ℝ ∞ (logPhi Qx P) (logPhiDom Qx P) := by
    refine contDiffOn_fst.prodMk ?_
    rw [← contMDiffOn_iff_contDiffOn]
    refine P.contMDiffOn_logMap.comp ?_ (fun p (hp : p ∈ logPhiDom Qx P) ↦ hp.2.2)
    exact (P.contMDiffOn_chartFromV.comp contDiff_snd.contMDiff.contMDiffOn
      (fun p (hp : p ∈ logPhiDom Qx P) ↦ hp.2.1)).prodMk
      (Qx.contMDiffOn_chartFromV_frameCoord.comp contDiff_fst.contMDiff.contMDiffOn
        (fun p (hp : p ∈ logPhiDom Qx P) ↦ hp.1))
  have hΦ_at : ContDiffAt ℝ ∞ (logPhi Qx P) (u₀, v₀) := hΦ_cd.contDiffAt (hU_open.mem_nhds hp₀)
  have hΦ_fd : HasFDerivAt (logPhi Qx P) (fderiv ℝ (logPhi Qx P) (u₀, v₀)) (u₀, v₀) :=
    (hΦ_at.differentiableAt (by simp)).hasFDerivAt
  let DΦ := fderiv ℝ (logPhi Qx P) (u₀, v₀)
  let A : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] EuclideanSpace ℝ (Fin (4 * k)) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (DΦ.comp (ContinuousLinearMap.inl ℝ _ _))
  let B : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] EuclideanSpace ℝ (Fin (4 * k)) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (DΦ.comp (ContinuousLinearMap.inr ℝ _ _))
  have hB_eq : B = fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, P.chartFromV v₀)) v₀ := by
    have hcomp := (hasFDerivAt_snd (p := logPhi Qx P (u₀, v₀))).comp (u₀, v₀) hΦ_fd
    have hslice := hcomp.comp (f := fun v ↦ (u₀, v)) v₀
      ((hasFDerivAt_const u₀ v₀).prodMk (hasFDerivAt_id v₀))
    have hfun : ((Prod.snd ∘ logPhi Qx P) ∘ fun v ↦ (u₀, v)) =
        fun v ↦ P.logMap (P.chartFromV v, P.chartFromV v₀) :=
      funext fun v ↦ by simp [logPhi, heq]
    rw [hfun] at hslice
    exact hslice.fderiv.symm
  have hB_det : LinearMap.det B.toLinearMap ≠ 0 := by
    rw [hB_eq]
    intro h0
    have habs := abs_det_fderiv_logMap_fst_eq_chartVolDensity P hv₀
    rw [h0, abs_zero] at habs
    have hpos := P.chartVolDensity_pos
      (P.chartToV_chartFromV hv₀ ▸ P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hy₀))
    linarith
  have hB_bij : Function.Bijective B.toLinearMap := by
    obtain ⟨uB, huB⟩ :=
      (LinearMap.isUnit_iff_isUnit_det B.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hB_det)
    refine ⟨fun w₁ w₂ h ↦ ?_, fun w ↦ ⟨uB.inv w, ?_⟩⟩
    · have h1 := congrArg uB.inv h
      have hmul : uB.inv.comp B.toLinearMap = LinearMap.id := by
        rw [← huB]; exact uB.inv_val
      simpa only [← LinearMap.comp_apply, hmul, LinearMap.id_apply] using h1
    · have hmul : B.toLinearMap.comp uB.inv = LinearMap.id := by
        rw [← huB]; exact uB.val_inv
      change (B.toLinearMap.comp uB.inv) w = w
      rw [hmul, LinearMap.id_apply]
  let B_eqv : EuclideanSpace ℝ (Fin (4 * k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (4 * k)) :=
    (LinearEquiv.ofBijective B.toLinearMap hB_bij).toContinuousLinearEquiv
  have hDΦ_apply : ∀ p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)),
      DΦ p = (p.1, A p.1 + B p.2) := fun p ↦ by
    have hfst_comp : HasFDerivAt (Prod.fst ∘ logPhi Qx P)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (4 * k)))
          (EuclideanSpace ℝ (Fin (4 * k)))).comp DΦ) (u₀, v₀) :=
      (hasFDerivAt_fst (p := logPhi Qx P (u₀, v₀))).comp (u₀, v₀) hΦ_fd
    have hfst : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (4 * k)))
        (EuclideanSpace ℝ (Fin (4 * k)))).comp DΦ =
        ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (4 * k)))
          (EuclideanSpace ℝ (Fin (4 * k))) :=
      hfst_comp.unique (hasFDerivAt_fst (p := (u₀, v₀)))
    have hp_split : p = (p.1, (0 : EuclideanSpace ℝ (Fin (4 * k)))) +
        ((0 : EuclideanSpace ℝ (Fin (4 * k))), p.2) := Prod.ext (by simp) (by simp)
    refine Prod.ext (DFunLike.congr_fun hfst p) ?_
    conv_lhs => rw [hp_split, map_add]
    simp [A, B]
  let e₀ : (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    { toFun := fun p ↦ (p.1, A p.1 + B p.2)
      invFun := fun q ↦ (q.1, B_eqv.symm (q.2 - A q.1))
      map_add' := fun p₁ p₂ ↦ Prod.ext rfl (by
        change A (p₁.1 + p₂.1) + B (p₁.2 + p₂.2) = (A p₁.1 + B p₁.2) + (A p₂.1 + B p₂.2)
        rw [map_add, map_add]; abel)
      map_smul' := fun c p ↦ Prod.ext rfl (by
        change A (c • p.1) + B (c • p.2) = c • (A p.1 + B p.2)
        rw [map_smul, map_smul, smul_add])
      left_inv := fun p ↦ Prod.ext rfl (by
        dsimp only
        rw [add_sub_cancel_left]
        exact B_eqv.symm_apply_apply p.2)
      right_inv := fun q ↦ Prod.ext rfl (by
        dsimp only
        change A q.1 + B_eqv (B_eqv.symm (q.2 - A q.1)) = q.2
        rw [B_eqv.apply_symm_apply, add_sub_cancel])
      continuous_toFun := continuous_fst.prodMk
        ((A.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (B_eqv.symm.continuous.comp (continuous_snd.sub (A.continuous.comp continuous_fst))) }
  have he₀_eq : (e₀ : _ →L[ℝ] _) = DΦ :=
    ContinuousLinearMap.ext fun p ↦ (hDΦ_apply p).symm
  have hΦ_fd' : HasFDerivAt (logPhi Qx P) (e₀ : _ →L[ℝ] _) (u₀, v₀) := he₀_eq.symm ▸ hΦ_fd
  have hΦ₀ : logPhi Qx P (u₀, v₀) = (u₀, 0) :=
    Prod.ext rfl (by simp only [logPhi, ← heq, P.logMap_self hy₀])
  have hinv_nhds : {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) |
      ∃ e : (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))),
      (e : _ →L[ℝ] _) = fderiv ℝ (logPhi Qx P) p} ∈ 𝓝 (u₀, v₀) := by
    have hcont_fd : ContinuousAt (fderiv ℝ (logPhi Qx P)) (u₀, v₀) :=
      ((hΦ_cd.fderiv_of_isOpen hU_open (m := ∞) (by simp)).continuousOn.continuousAt
        (hU_open.mem_nhds hp₀))
    have hmem : {L : (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) →L[ℝ]
          (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) |
        ∃ e : (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) ≃L[ℝ]
          (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))), ↑e = L} ∈
        𝓝 DΦ := by
      rw [← he₀_eq]; exact e₀.nhds
    exact hcont_fd.preimage_mem_nhds hmem
  exact ⟨hU_open, hp₀, hΦ_cd, hΦ_at.toOpenPartialHomeomorph (logPhi Qx P) hΦ_fd' (by simp),
    hΦ_at.toOpenPartialHomeomorph_coe hΦ_fd' (by simp),
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fd' (by simp),
    by rw [← hΦ₀]; exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_fd' (by simp),
    hinv_nhds⟩

/-- Existence of a smooth local inverse `LocalLogInv Qx P u₀ v₀` at any diagonal point
`P.chartFromV v₀ = Qx.chartFromV u₀ ∈ P.baseSet`. -/
theorem exists_localLogInv (Qx P : NormalFramePatch hdim o)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))}
    (hu₀ : u₀ ∈ Qx.frameCoord) (hv₀ : v₀ ∈ P.baseCoord)
    (heq : P.chartFromV v₀ = Qx.chartFromV u₀) :
    Nonempty (LocalLogInv Qx P u₀ v₀) := by
  have hy₀ : P.chartFromV v₀ ∈ P.baseSet := P.chartFromV_mem_baseSet hv₀
  obtain ⟨hU_open, hp₀, hΦ_cd, H, hH_coe, hp₀_src, hp₀_tgt, hinv_nhds⟩ :=
    exists_logPhi_homeomorph Qx P hu₀ hv₀ heq
  let Φ := logPhi Qx P
  let U_dom := logPhiDom Qx P
  have hΦ_at : ContDiffAt ℝ ∞ Φ (u₀, v₀) := hΦ_cd.contDiffAt (hU_open.mem_nhds hp₀)
  have hΦ₀ : Φ (u₀, v₀) = (u₀, 0) :=
    Prod.ext rfl (by simp only [Φ, logPhi, ← heq, P.logMap_self hy₀])
  -- Shrink to an open neighborhood `W₀ ⊆ H.source ∩ U_dom` where `fderiv Φ` is invertible.
  obtain ⟨W₀, hW₀_sub, hW₀_open, hp₀_W₀⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (H.open_source.mem_nhds hp₀_src)
      (Filter.inter_mem (hU_open.mem_nhds hp₀) hinv_nhds))
  -- Pick `r_u, r_v > 0` with `ball u₀ r_u ×ˢ ball v₀ r_v ⊆ W₀`.
  obtain ⟨r_u, hr_u, r_v, hr_v, hUV_sub⟩ : ∃ r_u > 0, ∃ r_v > 0,
      Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v ⊆ W₀ := by
    have hmem := hW₀_open.mem_nhds hp₀_W₀
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨s, hs, t, ht, hst⟩
    obtain ⟨r_u, hr_u, hs_sub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨r_v, hr_v, ht_sub⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨r_u, hr_u, r_v, hr_v, (Set.prod_mono hs_sub ht_sub).trans hst⟩
  -- `H '' (ball u₀ r_u ×ˢ ball v₀ r_v)` is open and contains `(u₀, 0)`.
  have hImg_open : IsOpen (H '' (Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v)) :=
    H.isOpen_image_of_subset_source (Metric.isOpen_ball.prod Metric.isOpen_ball)
      (hUV_sub.trans fun _ hp ↦ (hW₀_sub hp).1)
  have hImg_mem : (u₀, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈
      H '' (Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v) :=
    ⟨(u₀, v₀), ⟨Metric.mem_ball_self hr_u, Metric.mem_ball_self hr_v⟩, by rw [hH_coe]; exact hΦ₀⟩
  obtain ⟨r_u1, hr_u1, ξRad, hξRad, hξ_lt, hU1ξ_sub⟩ : ∃ r_u1 > 0, ∃ ξRad > 0,
      ξRad < P.radius / 3 ∧
      Metric.ball u₀ (2 * r_u1) ×ˢ Metric.ball 0 ξRad ⊆
        H '' (Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v) := by
    have hmem := hImg_open.mem_nhds hImg_mem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨s, hs, t, ht, hst⟩
    obtain ⟨a, ha, hs_sub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨b, hb, ht_sub⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨a / 2, by linarith, min (b / 2) (P.radius / 6),
      lt_min (by linarith) (by linarith [P.radius_pos]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [P.radius_pos]), ?_⟩
    refine (Set.prod_mono ?_ ?_).trans hst
    · rw [show 2 * (a / 2) = a by ring]; exact hs_sub
    · exact (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans ht_sub
  -- Pick `uRad1, vRad` so `Φ (closedBall u₀ uRad1 ×ˢ closedBall v₀ vRad)` has `‖ξ‖ ≤ ξRad / 2`.
  have hcont_log : ContinuousAt (fun p ↦ (Φ p).2) (u₀, v₀) :=
    (hΦ_at.continuousAt).snd
  have hlog_ball : {p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) |
      ‖(Φ p).2‖ < ξRad / 2} ∈ 𝓝 (u₀, v₀) := by
    have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) (ξRad / 2) ∈
        𝓝 (Φ (u₀, v₀)).2 := by
      rw [hΦ₀]; exact Metric.ball_mem_nhds 0 (by linarith)
    have hpre := hcont_log.preimage_mem_nhds hmem
    filter_upwards [hpre] with p hp
    exact by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hp
  obtain ⟨uRad1, huRad1, vRad, hvRad, hvRad_lt, hlog_half⟩ :
      ∃ uRad1 > 0, ∃ vRad > 0, vRad < r_v ∧
        ∀ p ∈ Metric.closedBall u₀ uRad1 ×ˢ Metric.closedBall v₀ vRad, ‖(Φ p).2‖ ≤ ξRad / 2 := by
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hlog_ball
    rcases hlog_ball with ⟨s, hs, t, ht, hst⟩
    obtain ⟨a, ha, hs_sub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨b, hb, ht_sub⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨a / 2, by linarith, min (b / 2) (r_v / 2),
      lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun p hp ↦ ?_⟩
    have hp1 : p.1 ∈ Metric.ball u₀ a :=
      Metric.closedBall_subset_ball (by linarith) hp.1
    have hp2 : p.2 ∈ Metric.ball v₀ b :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hp.2
    exact (hst ⟨hs_sub hp1, ht_sub hp2⟩).le
  -- Shrink `uRad ≤ min r_u1 uRad1` so `Qx.chartFromV u ∈ P.baseSet` and `P.chartToV ... ∈ ball`.
  have hdiag_nhds : {u : EuclideanSpace ℝ (Fin (4 * k)) | Qx.chartFromV u ∈ P.baseSet ∧
      P.chartToV (Qx.chartFromV u) ∈ Metric.ball v₀ (vRad / 2)} ∈ 𝓝 u₀ := by
    have h1 : {u ∈ Qx.frameCoord | Qx.chartFromV u ∈ P.baseSet} ∈ 𝓝 u₀ :=
      (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
        Qx.isOpen_frameCoord P.isOpen_baseSet).mem_nhds
        ⟨hu₀, show Qx.chartFromV u₀ ∈ P.baseSet by rwa [← heq]⟩
    have hcont_c : ContinuousAt (fun u ↦ P.chartToV (Qx.chartFromV u)) u₀ :=
      (P.contMDiffOn_chartToV.continuousOn.continuousAt
        (P.isOpen_frameSet.mem_nhds (P.baseSet_subset_frameSet (heq ▸ hy₀)))).comp
        (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.continuousAt
          (Qx.isOpen_frameCoord.mem_nhds hu₀))
    have h2 : {u : EuclideanSpace ℝ (Fin (4 * k)) |
        P.chartToV (Qx.chartFromV u) ∈ Metric.ball v₀ (vRad / 2)} ∈ 𝓝 u₀ := by
      refine hcont_c.preimage_mem_nhds ?_
      rw [← heq, P.chartToV_chartFromV hv₀]
      exact Metric.ball_mem_nhds v₀ (by linarith)
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1.2, hu2⟩
  obtain ⟨uRad2, huRad2, hdiag_sub⟩ := Metric.mem_nhds_iff.mp hdiag_nhds
  let uRad : ℝ := min (min r_u1 uRad1) (uRad2 / 2)
  have huRad_pos : 0 < uRad :=
    lt_min (lt_min hr_u1 huRad1) (by linarith)
  -- Helper facts about `H.symm` on `B_tgt := ball u₀ (2 * uRad) ×ˢ ball 0 ξRad`.
  let B_tgt : Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    Metric.ball u₀ (2 * uRad) ×ˢ Metric.ball 0 ξRad
  have hB_sub_Img : B_tgt ⊆ H '' (Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v) := by
    refine (Set.prod_mono (Metric.ball_subset_ball ?_) Subset.rfl).trans hU1ξ_sub
    have : uRad ≤ r_u1 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hB_tgt_sub : B_tgt ⊆ H.target :=
    hB_sub_Img.trans (Set.image_subset_iff.mpr fun p hp ↦ H.map_source (hW₀_sub (hUV_sub hp)).1)
  have hHsymm_maps : ∀ q ∈ B_tgt, H.symm q ∈ Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v := by
    intro q hq
    rcases hB_sub_Img hq with ⟨p, hp, rfl⟩
    rw [H.left_inv (hW₀_sub (hUV_sub hp)).1]
    exact hp
  have hHsymm_fst : ∀ q ∈ B_tgt, (H.symm q).1 = q.1 := fun q hq ↦ by
    have hright : logPhi Qx P (H.symm q) = q := by
      rw [← hH_coe]; exact H.right_inv (hB_tgt_sub hq)
    simpa only [logPhi] using congrArg Prod.fst hright
  have hHsymm_cd : ContDiffOn ℝ ∞ H.symm B_tgt := by
    intro q hq
    have hpW : H.symm q ∈ W₀ := hUV_sub (hHsymm_maps q hq)
    obtain ⟨e, he⟩ := (hW₀_sub hpW).2.2
    have hcd_p : ContDiffAt ℝ ∞ H (H.symm q) := by
      rw [hH_coe]; exact hΦ_cd.contDiffAt (hU_open.mem_nhds (hW₀_sub hpW).2.1)
    have hfd_p : HasFDerivAt H (e : _ →L[ℝ] _) (H.symm q) := by
      rw [hH_coe, he]
      exact ((hΦ_cd.contDiffAt (hU_open.mem_nhds (hW₀_sub hpW).2.1)).differentiableAt
        (by simp)).hasFDerivAt
    exact (H.contDiffAt_symm (hB_tgt_sub hq) hfd_p hcd_p).contDiffWithinAt
  let ψ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      EuclideanSpace ℝ (Fin (4 * k)) := fun q ↦ (H.symm q).2
  have hψ_cd : ContDiffOn ℝ ∞ ψ B_tgt := contDiff_snd.comp_contDiffOn hHsymm_cd
  have hψ_mem_base : ∀ q ∈ B_tgt, ψ q ∈ P.baseCoord := fun q hq ↦
    (hW₀_sub (hUV_sub (hHsymm_maps q hq))).2.1.2.1
  have hpair_dom : ∀ q ∈ B_tgt, (P.chartFromV (ψ q), Qx.chartFromV q.1) ∈ P.dom := fun q hq ↦ by
    have h := (hW₀_sub (hUV_sub (hHsymm_maps q hq))).2.1.2.2
    rwa [hHsymm_fst q hq] at h
  have hlog_ψ : ∀ q ∈ B_tgt, P.logMap (P.chartFromV (ψ q), Qx.chartFromV q.1) = q.2 :=
    fun q hq ↦ by
      have hright : logPhi Qx P (H.symm q) = q := by
        rw [← hH_coe]; exact H.right_inv (hB_tgt_sub hq)
      have hsnd := congrArg Prod.snd hright
      dsimp only [logPhi] at hsnd
      rwa [hHsymm_fst q hq] at hsnd
  -- Slice derivative `L₂ q = fderiv (fun ξ' ↦ ψ (q.1, ξ')) q.2` is smooth and invertible.
  let L₂ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] EuclideanSpace ℝ (Fin (4 * k))) := fun q ↦
    (fderiv ℝ ψ q).comp (ContinuousLinearMap.inr ℝ _ _)
  have hL₂_eq : ∀ q ∈ B_tgt, L₂ q = fderiv ℝ (fun ξ' ↦ ψ (q.1, ξ')) q.2 := fun q hq ↦ by
    have hfd_ψ : HasFDerivAt ψ (fderiv ℝ ψ q) q :=
      ((hψ_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        hq)).differentiableAt (by simp)).hasFDerivAt
    have hslice := hfd_ψ.comp (f := fun ξ' ↦ (q.1, ξ')) q.2
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
    exact hslice.fderiv.symm
  have hL₂_comp : ∀ q ∈ B_tgt,
      (fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, Qx.chartFromV q.1)) (ψ q)).comp (L₂ q) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (4 * k))) := fun q hq ↦ by
    have hpU : (q.1, ψ q) ∈ U_dom := by
      have hp := (hW₀_sub (hUV_sub (hHsymm_maps q hq))).2.1
      rwa [show H.symm q = (q.1, ψ q) from Prod.ext (hHsymm_fst q hq) rfl] at hp
    have hfd_Φ : HasFDerivAt Φ (fderiv ℝ Φ (q.1, ψ q)) (q.1, ψ q) :=
      ((hΦ_cd.contDiffAt (hU_open.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have hfd_log : HasFDerivAt (fun v ↦ P.logMap (P.chartFromV v, Qx.chartFromV q.1))
        (fderiv ℝ (fun v ↦ P.logMap (P.chartFromV v, Qx.chartFromV q.1)) (ψ q)) (ψ q) := by
      have h1 := ((hasFDerivAt_snd (p := Φ (q.1, ψ q))).comp (q.1, ψ q) hfd_Φ).comp
        (f := fun v ↦ (q.1, v)) (ψ q)
        ((hasFDerivAt_const q.1 (ψ q)).prodMk (hasFDerivAt_id (ψ q)))
      exact h1.differentiableAt.hasFDerivAt
    have hfd_ψs : HasFDerivAt (fun ξ' ↦ ψ (q.1, ξ')) (L₂ q) q.2 := by
      rw [hL₂_eq q hq]
      have h1 := ((hψ_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        hq)).differentiableAt (by simp)).hasFDerivAt.comp (f := fun ξ' ↦ (q.1, ξ')) q.2
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
      exact h1.differentiableAt.hasFDerivAt
    have hcomp := hfd_log.comp q.2 hfd_ψs
    have hev : ((fun v ↦ P.logMap (P.chartFromV v, Qx.chartFromV q.1)) ∘
        fun ξ' ↦ ψ (q.1, ξ')) =ᶠ[𝓝 q.2] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq.2] with ξ' hξ'
      exact hlog_ψ (q.1, ξ') ⟨hq.1, hξ'⟩
    rw [← hcomp.fderiv, hev.fderiv_eq, fderiv_id]
  have hL₂_det_ne : ∀ q ∈ B_tgt, LinearMap.det (L₂ q).toLinearMap ≠ 0 := fun q hq h0 ↦ by
    have h1 := congrArg (fun M : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ]
        EuclideanSpace ℝ (Fin (4 * k)) ↦ LinearMap.det M.toLinearMap) (hL₂_comp q hq)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0, mul_zero] at h1
    change (0 : ℝ) = LinearMap.det (LinearMap.id (R := ℝ)) at h1
    rw [LinearMap.det_id] at h1
    norm_num at h1
  let jac : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) → ℝ :=
    fun q ↦ Real.sqrt ((LinearMap.det (L₂ q).toLinearMap) ^ 2)
  have hjac_cd : ContDiffOn ℝ ∞ jac B_tgt := by
    have hL₂_cd : ContDiffOn ℝ ∞ L₂ B_tgt :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (4 * k)))
        (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)))
        (EuclideanSpace ℝ (Fin (4 * k)))).flip
        (ContinuousLinearMap.inr ℝ _ _)).contDiff.comp_contDiffOn
        (hψ_cd.fderiv_of_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball) (m := ∞) (by simp))
    have hdet2 : ContDiffOn ℝ ∞ (fun q ↦ (LinearMap.det (L₂ q).toLinearMap) ^ 2) B_tgt :=
      ((contDiff_clm_det (4 * k)).comp_contDiffOn hL₂_cd).pow 2
    intro q hq
    exact (Real.contDiffAt_sqrt (sq_pos_of_ne_zero (hL₂_det_ne q hq)).ne').comp_contDiffWithinAt
      q (hdet2 q hq)
  -- Assemble the `LocalLogInv` structure.
  let bump : ContDiffBump v₀ := ⟨vRad / 2, vRad, by linarith, by linarith⟩
  have hdiag_cb : ∀ u ∈ Metric.closedBall u₀ uRad,
      Qx.chartFromV u ∈ P.baseSet ∧ P.chartToV (Qx.chartFromV u) ∈ Metric.ball v₀ (vRad / 2) :=
    fun u hu ↦ hdiag_sub (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hu)
  have hψ_zero : ∀ u ∈ Metric.closedBall u₀ uRad, ψ (u, 0) = P.chartToV (Qx.chartFromV u) := by
    intro u hu
    have hu_open : u ∈ Metric.ball u₀ (2 * uRad) :=
      Metric.closedBall_subset_ball (by linarith) hu
    have hq_mem : (u, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈ B_tgt :=
      ⟨hu_open, Metric.mem_ball_self hξRad⟩
    have hv_mem : P.chartToV (Qx.chartFromV u) ∈ Metric.ball v₀ r_v :=
      Metric.ball_subset_ball (by linarith) (hdiag_cb u hu).2
    have hu_ru : u ∈ Metric.ball u₀ r_u := by
      have h1 : (H.symm (u, 0)).1 ∈ Metric.ball u₀ r_u := (hHsymm_maps (u, 0) hq_mem).1
      rwa [hHsymm_fst (u, 0) hq_mem] at h1
    have hp_mem : (u, P.chartToV (Qx.chartFromV u)) ∈ Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v :=
      ⟨hu_ru, hv_mem⟩
    have hp_src : (u, P.chartToV (Qx.chartFromV u)) ∈ H.source :=
      (hW₀_sub (hUV_sub hp_mem)).1
    have hH_val : H (u, P.chartToV (Qx.chartFromV u)) = (u, 0) := by
      rw [hH_coe]
      exact Prod.ext rfl (by
        dsimp only [logPhi]
        rw [P.chartFromV_chartToV (P.baseSet_subset_frameSet (hdiag_cb u hu).1),
          P.logMap_self (hdiag_cb u hu).1])
    have hsym : H.symm (u, 0) = (u, P.chartToV (Qx.chartFromV u)) := by
      rw [← hH_val, H.left_inv hp_src]
    exact congrArg Prod.snd hsym
  refine ⟨⟨uRad, huRad_pos, vRad, hvRad, ξRad, hξRad, bump, rfl, rfl, ψ, jac,
    ?_, ?_, hξ_lt, hdiag_cb, hψ_cd, hjac_cd, hψ_mem_base, hpair_dom, hlog_ψ,
    hψ_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    have hq : (u, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈ B_tgt := ⟨hu, Metric.mem_ball_self hξRad⟩
    have hp := (hW₀_sub (hUV_sub (hHsymm_maps (u, 0) hq))).2.1.1
    rwa [hHsymm_fst (u, 0) hq] at hp
  · intro v hv
    have hv_rv : v ∈ Metric.ball v₀ r_v := Metric.closedBall_subset_ball hvRad_lt hv
    have hp_mem : (u₀, v) ∈ Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v :=
      ⟨Metric.mem_ball_self hr_u, hv_rv⟩
    exact (hW₀_sub (hUV_sub hp_mem)).2.1.2.1
  · intro q hq
    rw [← hL₂_eq q hq]
    exact Real.sqrt_sq_eq_abs _
  · intro q hq
    exact Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hL₂_det_ne q hq))
  · intro u hu
    have hq : (u, (0 : EuclideanSpace ℝ (Fin (4 * k)))) ∈ B_tgt :=
      ⟨Metric.closedBall_subset_ball (by linarith) hu, Metric.mem_ball_self hξRad⟩
    have hv : ψ (u, 0) ∈ P.baseCoord := hψ_mem_base (u, 0) hq
    have hEq_pt : P.chartFromV (ψ (u, 0)) = Qx.chartFromV u := by
      rw [hψ_zero u hu, P.chartFromV_chartToV (P.baseSet_subset_frameSet (hdiag_cb u hu).1)]
    have hdet := congrArg (fun M : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ]
        EuclideanSpace ℝ (Fin (4 * k)) ↦ |LinearMap.det M.toLinearMap|) (hL₂_comp (u, 0) hq)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul] at hdet
    change |LinearMap.det _| * |LinearMap.det (L₂ (u, 0)).toLinearMap| =
      |LinearMap.det (LinearMap.id (R := ℝ))| at hdet
    rw [LinearMap.det_id, abs_one, ← hEq_pt, abs_det_fderiv_logMap_fst_eq_chartVolDensity P hv]
      at hdet
    simpa only [jac, Real.sqrt_sq_eq_abs] using hdet
  · intro u hu ξ hξ hψ_mem
    have hu1 : u ∈ Metric.closedBall u₀ uRad1 :=
      Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hu
    have hq : (u, ξ) ∈ B_tgt := ⟨Metric.closedBall_subset_ball (by linarith) hu, hξ⟩
    have hlog : P.logMap (P.chartFromV (ψ (u, ξ)), Qx.chartFromV u) = ξ := hlog_ψ (u, ξ) hq
    rw [← hlog]
    exact hlog_half (u, ψ (u, ξ)) ⟨hu1, hψ_mem⟩
  · intro u hu ξ₁ hξ₁ ξ₂ hξ₂ hEq
    have h1 : P.logMap (P.chartFromV (ψ (u, ξ₁)), Qx.chartFromV u) = ξ₁ := hlog_ψ (u, ξ₁) ⟨hu, hξ₁⟩
    have h2 : P.logMap (P.chartFromV (ψ (u, ξ₂)), Qx.chartFromV u) = ξ₂ := hlog_ψ (u, ξ₂) ⟨hu, hξ₂⟩
    rw [← h1, ← h2]
    dsimp only at hEq
    rw [hEq]
  · intro u hu v hv
    have hv_cb : v ∈ Metric.closedBall v₀ vRad := Metric.ball_subset_closedBall hv
    have hu1 : u ∈ Metric.closedBall u₀ uRad1 :=
      Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hu
    have hξ_norm : ‖(Φ (u, v)).2‖ ≤ ξRad / 2 := hlog_half (u, v) ⟨hu1, hv_cb⟩
    have hξ_mem : (Φ (u, v)).2 ∈ Metric.ball 0 ξRad := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    refine ⟨(Φ (u, v)).2, hξ_mem, ?_⟩
    have hu_open : u ∈ Metric.ball u₀ (2 * uRad) :=
      Metric.closedBall_subset_ball (by linarith) hu
    have hu_ru : u ∈ Metric.ball u₀ r_u := by
      have h1 : (H.symm (u, 0)).1 ∈ Metric.ball u₀ r_u :=
        (hHsymm_maps (u, 0) ⟨hu_open, Metric.mem_ball_self hξRad⟩).1
      rwa [hHsymm_fst (u, 0) ⟨hu_open, Metric.mem_ball_self hξRad⟩] at h1
    have hv_rv : v ∈ Metric.ball v₀ r_v := Metric.closedBall_subset_ball hvRad_lt hv_cb
    have hp_mem : (u, v) ∈ Metric.ball u₀ r_u ×ˢ Metric.ball v₀ r_v := ⟨hu_ru, hv_rv⟩
    have hp_src : (u, v) ∈ H.source := (hW₀_sub (hUV_sub hp_mem)).1
    have hH_uv : H (u, v) = (u, (Φ (u, v)).2) := by
      rw [hH_coe]; rfl
    have hsym : H.symm (u, (Φ (u, v)).2) = (u, v) := by
      rw [← hH_uv, H.left_inv hp_src]
    exact congrArg Prod.snd hsym

end FrameCompAndLocalLogInv

end TauCeti

end
