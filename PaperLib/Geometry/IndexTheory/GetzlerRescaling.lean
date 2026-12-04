module

public import PaperLib.Geometry.IndexTheory.GetzlerSymbol
public import PaperLib.Geometry.IndexTheory.ExteriorHodge
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

/-!
# Getzler Rescaling and Local Index Evaluation of Heat Transport Coefficients

This file applies the smooth Getzler symbol calculus from `GetzlerSymbol` to the conjugated Hodge
Laplacian `normalConjLaplacianEnd` in the radially parallel orthonormal frame, constructs the heat
transport coefficients `transportCoeff`, proves their radial transport PDE and Getzler symbol
identification with `mehlerCoeff`, and evaluates their supertrace at `0` to obtain
`hirzebruchLDensity`.

## Main definitions

- `TauCeti.curvatureEvenMatrix`, `TauCeti.frameNormalVec`, `TauCeti.frameExtCovDerivEnd`,
  `TauCeti.normalConjLaplacianEnd`.
- `TauCeti.transportCoeff`: heat transport coefficients `Ψ_0 = 1`,
  `Ψ_{m + 1}(v) = -∫_0^1 s^m (L Ψ_m)(s • v) ds`.

## Main results

- `TauCeti.hasGetzlerSymbol_normalConjLaplacianEnd`: `normalConjLaplacianEnd` raises Getzler
  weight by `2` and acts on polynomial symbols as `getzlerModelOp Ω`.
- `TauCeti.contDiffOn_transportCoeff`, `TauCeti.transportCoeff_preserves_degree`,
  `TauCeti.transportCoeff_pde`: smoothness, degree preservation, and transport PDE for `Ψ_m`.
- `TauCeti.hasGetzlerSymbol_transportCoeff`: `Ψ_m` has Getzler symbol `mehlerCoeff k Ω m`.
- `TauCeti.trace_signatureChirality_transportCoeff_zero_of_lt` and
  `TauCeti.trace_signatureChirality_transportCoeff_zero_top`: local Hirzebruch index theorem.
- `TauCeti.trace_formHodgeStar_transportCoeff_zero_of_lt` and
  `TauCeti.trace_formHodgeStar_transportCoeff_zero_top`: middle-degree `2k`-form supertraces.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Bundle Finset Filter Topology Set MeasureTheory TauCeti.Manifold

noncomputable section

public section

namespace TauCeti

open PaperLib

/-! ### 3. Conjugated Hodge Laplacian on endomorphism fields and its Getzler symbol -/

section CurvatureEven

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise curvature 2-form matrix valued in `EvenExterior n`. -/
def curvatureEvenMatrix {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    Matrix (Fin n) (Fin n) (EvenExterior n) :=
  Matrix.of fun p q ↦
    ⟨curvatureTwoFormMatrix I M x e p q, by
      rw [curvatureTwoFormMatrix_apply]
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun a _ ↦
        Subalgebra.sum_mem _ fun b _ ↦ Subalgebra.smul_mem _ ?_ _) _
      simpa only [extGen_def, Pi.basisFun_apply] using extGen_mul_mem_evenExterior n a b⟩

theorem curvatureEvenMatrix_val {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    (curvatureEvenMatrix x e).map (EvenExterior n).val = curvatureTwoFormMatrix I M x e := by
  ext p q; rfl

theorem curvatureEvenMatrix_skew {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    (curvatureEvenMatrix x e)ᵀ = -curvatureEvenMatrix x e := by
  ext p q
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  change curvatureTwoFormMatrix I M x e q p = -curvatureTwoFormMatrix I M x e p q
  simp only [curvatureTwoFormMatrix_apply, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hanti := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
    (cov := CovariantDerivative.leviCivitaConnection I M) hmc x (e a) (e b) (e p) (e q)
  simp only [CovariantDerivative.riemannCurvatureTensor_apply] at hanti
  rw [hanti, neg_smul, smul_neg]

theorem curvatureEvenMatrix_mem_two {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (p q : Fin n) :
    ((curvatureEvenMatrix x e p q : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈
      ⋀[ℝ]^2 (Fin n → ℝ) := by
  change curvatureTwoFormMatrix I M x e p q ∈ ⋀[ℝ]^2 (Fin n → ℝ)
  rw [curvatureTwoFormMatrix_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
    Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_)
  simpa only [extGen_def, Pi.basisFun_apply] using extGen_mul_mem_exteriorPower_two n a b

end CurvatureEven

section NormalOperatorRescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Coordinate representation of `radialParallelFrame h b a` in normal coordinates on `T_p M`. -/
def frameNormalVec {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (v : TangentSpace I p) : TangentSpace I p :=
  mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
    (radialParallelFrame h b a (riemannianExp I M p v))

theorem frameNormalVec_def {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (v : TangentSpace I p) :
    frameNormalVec h b a v =
      mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
        (radialParallelFrame h b a (riemannianExp I M p v)) := by rfl

theorem frameNormalVec_zero {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) : frameNormalVec h b a 0 = b a := by
  have hlog_md : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p :=
    (h.contMDiffOn_riemannianLog.contMDiffAt
      (h.isOpen_image.mem_nhds ⟨0, h.zero_mem, riemannianExp_zero p⟩)).mdifferentiableAt
      (by simp)
  have hexp_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 :=
    (contMDiffAt_riemannianExp (by simp)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p U ∘ riemannianExp I M p) 0 =
      (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p).comp
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) := by
    have hc := mfderiv_comp (I := 𝓘(ℝ, TangentSpace I p)) (I' := I)
      (I'' := 𝓘(ℝ, TangentSpace I p)) (0 : TangentSpace I p)
      (by simpa [riemannianExp_zero] using hlog_md) hexp_md
    rw [riemannianExp_zero] at hc
    exact hc
  have hid : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p U ∘ riemannianExp I M p) 0 = ContinuousLinearMap.id ℝ _ := by
    have hev : (riemannianLog I M p U ∘ riemannianExp I M p) =ᶠ[𝓝 (0 : TangentSpace I p)]
        id := by
      filter_upwards [h.isOpen.mem_nhds h.zero_mem] with z hz
      exact h.riemannianLog_riemannianExp hz
    exact ((hasMFDerivAt_id (I := 𝓘(ℝ, TangentSpace I p))
      (x := (0 : TangentSpace I p))).congr_of_eventuallyEq hev).mfderiv
  rw [frameNormalVec, riemannianExp_zero, radialParallelFrame_self h b a,
    mvfderiv_apply_eq_mfderiv_apply]
  have happ := congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p ↦ L (b a))
    (hid.symm.trans hcomp)
  change b a = (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p)
    ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) (b a)) at happ
  rw [mfderiv_riemannianExp_apply_zero] at happ
  exact happ.symm

theorem contDiffOn_frameNormalVec {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) (a : Fin n) :
    ContDiffOn ℝ ∞ (frameNormalVec h b a) (Metric.ball 0 r₁) := by
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hmv : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞
      (fun q ↦ mvfderiv I (riemannianLog I M p U) q (radialParallelFrame h b a q)) V :=
    (h.contMDiffOn_riemannianLog.mono (image_mono hsub)).contMDiffOn_mvfderiv_apply hVopen
      (hF.contMDiffOn a) (by simp)
  rw [← contMDiffOn_iff_contDiffOn]
  exact hmv.comp ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
    (fun v hv ↦ mem_image_of_mem _ hv)

omit [I.Boundaryless] in
/-- Smoothness of `frameCurv F i j p q` on `U` for any smooth local frame `F`. -/
theorem contMDiffOn_frameCurv {n : ℕ} {U : Set M}
    {F : Fin n → (x : M) → TangentSpace I x} (hF : IsLocalFrameOn I E ∞ F U)
    (i j r s : Fin n) : ContMDiffOn I 𝓘(ℝ) ∞ (frameCurv F i j r s) U := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hR :=
    (cov.contMDiff_curvatureTensorCLM (V := fun x : M ↦ TangentSpace I x)).contMDiffOn (s := U)
  have hRijq := ((hR.clm_bundle_apply (hF.contMDiffOn i)).clm_bundle_apply
    (hF.contMDiffOn j)).clm_bundle_apply (hF.contMDiffOn s)
  have hinn := ContMDiffOn.inner_bundle (IB := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) hRijq (hF.contMDiffOn r)
  convert hinn using 1
  ext x
  simp [frameCurv_def, CovariantDerivative.riemannCurvatureTensor_apply,
    CovariantDerivative.curvatureTensorCLM_apply, cov]

/-- Frame covariant derivative in normal coordinates acting on endomorphism fields. -/
def frameExtCovDerivEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (v : TangentSpace I p) : ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  fderiv ℝ T v (frameNormalVec h b a v) +
    LinearMap.toContinuousLinearMap (soAction (fun r s ↦
      frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v))) * T v

theorem frameExtCovDerivEnd_def {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (v : TangentSpace I p) :
    frameExtCovDerivEnd h b a T v =
      fderiv ℝ T v (frameNormalVec h b a v) +
        LinearMap.toContinuousLinearMap (soAction (fun r s ↦
          frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v))) * T v := by rfl

theorem frameExtCovDerivEnd_apply {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (a : Fin n) {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁))
    {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r₁) (w₀ : ExteriorSpace n) :
    frameExtCovDerivEnd h b a T v w₀ =
      frameExtCovDeriv (radialParallelFrame h b) a
        (fun q ↦ T (riemannianLog I M p U q) w₀) (riemannianExp I M p v) := by
  rw [frameExtCovDerivEnd_def, frameExtCovDeriv_def, add_apply,
    mul_apply_eq_comp, h.riemannianLog_riemannianExp (hsub hv)]
  congr 1
  let ev : (ExteriorSpace n →L[ℝ] ExteriorSpace n) →L[ℝ] ExteriorSpace n :=
    ContinuousLinearMap.apply ℝ (ExteriorSpace n) w₀
  have hT_diff : DifferentiableAt ℝ T v :=
    (hT.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  have hTw_diff : DifferentiableAt ℝ (fun z ↦ T z w₀) v :=
    (ev.hasFDerivAt.comp v hT_diff.hasFDerivAt).differentiableAt
  have hlog_md : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) :=
    (h.contMDiffOn_riemannianLog.contMDiffAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem _ (hsub hv)))).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply_of_differentiableAt
    (φ := fun z ↦ T z w₀) (g := riemannianLog I M p U)
    (by simpa [h.riemannianLog_riemannianExp (hsub hv)] using hTw_diff)
    hlog_md (radialParallelFrame h b a (riemannianExp I M p v))
  rw [h.riemannianLog_riemannianExp (hsub hv)] at hcomp
  have hev_fd : fderiv ℝ (fun z ↦ T z w₀) v = ev.comp (fderiv ℝ T v) :=
    (ev.hasFDerivAt.comp v hT_diff.hasFDerivAt).fderiv
  rw [hev_fd] at hcomp
  exact hcomp.symm

theorem contDiffOn_frameExtCovDerivEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    (a : Fin n) {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁)) :
    ContDiffOn ℝ ∞ (frameExtCovDerivEnd h b a T) (Metric.ball 0 r₁) := by
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  refine ((hT.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
    (contDiffOn_frameNormalVec h b hr₁ hsub hF a)).add ?_
  have hso : ContDiffOn ℝ ∞ (fun v ↦ LinearMap.toContinuousLinearMap (soAction (fun r s ↦
      frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v))))
      (Metric.ball 0 r₁) := by
    have hfun : (fun v ↦ LinearMap.toContinuousLinearMap (soAction (fun r s ↦
        frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v)))) =
        fun v ↦ ∑ r : Fin n, ∑ s : Fin n,
          frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v) •
            LinearMap.toContinuousLinearMap (extWedge r * extContract s) := by
      ext v w S; simp [soAction_def]
    rw [hfun]
    refine ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun s _ ↦ ?_
    have hconn : ContDiffOn ℝ ∞
        (fun v ↦ frameConn (radialParallelFrame h b) a r s (riemannianExp I M p v))
        (Metric.ball 0 r₁) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_frameConn hVopen hF a r s).comp
        ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
        (fun v hv ↦ mem_image_of_mem _ hv)
    exact hconn.smul contDiffOn_const
  exact hso.mul hT

/-- Conjugated Hodge Laplacian acting on endomorphism-valued functions in normal coordinates. -/
def normalConjLaplacianEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (v : TangentSpace I p) : ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  let F := radialParallelFrame h b
  let ψ : TangentSpace I p → ℝ := fun z ↦
    (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) z))⁻¹
  let S : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n) := fun z ↦ ψ z • T z
  Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) •
    (-(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v -
          ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
            frameExtCovDerivEnd h b c S v)) +
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        frameCurv F i j i j (riemannianExp I M p v)) • S v +
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        frameCurv F i j r s (riemannianExp I M p v) •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * S v))

theorem normalConjLaplacianEnd_def {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n))
    (v : TangentSpace I p) :
    let F := radialParallelFrame h b
    let ψ : TangentSpace I p → ℝ := fun z ↦
      (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) z))⁻¹
    let S : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n) := fun z ↦ ψ z • T z
    normalConjLaplacianEnd h b T v =
      Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) •
        (-(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v -
              ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
                frameExtCovDerivEnd h b c S v)) +
          ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            frameCurv F i j i j (riemannianExp I M p v)) • S v +
          (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            frameCurv F i j r s (riemannianExp I M p v) •
              ((LinearMap.toContinuousLinearMap (cliffL i) *
                LinearMap.toContinuousLinearMap (cliffL j) *
                LinearMap.toContinuousLinearMap (cliffR r) *
                LinearMap.toContinuousLinearMap (cliffR s)) * S v)) := by rfl

theorem normalConjLaplacianEnd_apply {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁))
    {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r₁) (w₀ : ExteriorSpace n) :
    normalConjLaplacianEnd h b T v w₀ =
      normalConjLaplacian h b (fun z ↦ T z w₀) v := by
  let F := radialParallelFrame h b
  let ψ : TangentSpace I p → ℝ := fun z ↦
    (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) z))⁻¹
  let S : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n) := fun z ↦ ψ z • T z
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r₁) := by
    intro z hz
    have hpos := riemannianJacobian_riemannianExp_pos h b (hsub hz)
    exact ((Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt z
      ((contDiffOn_riemannianJacobian_riemannianExp h b).mono hsub z hz)).inv
      (Real.sqrt_pos.mpr hpos).ne'
  have hS_cd : ContDiffOn ℝ ∞ S (Metric.ball 0 r₁) := hψ_cd.smul hT
  have hS_eq : ∀ q ∈ riemannianExp I M p '' Metric.ball 0 r₁,
      S (riemannianLog I M p U q) w₀ =
        normalVolInvSqrt p U b q • T (riemannianLog I M p U q) w₀ := by
    rintro _ ⟨z, hz, rfl⟩
    simp [S, ψ, normalVolInvSqrt_def, normalVolDensity_def,
      h.riemannianLog_riemannianExp (hsub hz)]
  have hVopen : IsOpen (riemannianExp I M p '' Metric.ball 0 r₁) :=
    (h.ball hsub hr₁).isOpen_image
  have hqv : riemannianExp I M p v ∈ riemannianExp I M p '' Metric.ball 0 r₁ :=
    mem_image_of_mem _ hv
  have hevS : (fun q ↦ S (riemannianLog I M p U q) w₀) =ᶠ[𝓝 (riemannianExp I M p v)]
      (fun q ↦ normalVolInvSqrt p U b q • T (riemannianLog I M p U q) w₀) :=
    Filter.eventually_of_mem (hVopen.mem_nhds hqv) hS_eq
  have hcov1 : ∀ c : Fin n, ∀ z ∈ Metric.ball 0 r₁,
      frameExtCovDerivEnd h b c S z w₀ =
        frameExtCovDeriv F c
          (fun q ↦ normalVolInvSqrt p U b q • T (riemannianLog I M p U q) w₀)
          (riemannianExp I M p z) := by
    intro c z hz
    rw [frameExtCovDerivEnd_apply h b hsub c hS_cd hz w₀]
    have hev_z : (fun q ↦ S (riemannianLog I M p U q) w₀) =ᶠ[𝓝 (riemannianExp I M p z)]
        (fun q ↦ normalVolInvSqrt p U b q • T (riemannianLog I M p U q) w₀) :=
      Filter.eventually_of_mem (hVopen.mem_nhds (mem_image_of_mem _ hz)) hS_eq
    exact frameExtCovDeriv_congr F c hev_z
  have hcov2 : ∀ a : Fin n,
      frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v w₀ =
        frameExtCovDeriv F a (frameExtCovDeriv F a
          (fun q ↦ normalVolInvSqrt p U b q • T (riemannianLog I M p U q) w₀))
          (riemannianExp I M p v) := by
    intro a
    rw [frameExtCovDerivEnd_apply h b hsub a
      (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF a hS_cd) hv w₀]
    refine frameExtCovDeriv_congr F a ?_
    filter_upwards [hVopen.mem_nhds hqv] with q hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [h.riemannianLog_riemannianExp (hsub hz)]
    exact hcov1 a z hz
  dsimp only [normalConjLaplacianEnd]
  rw [normalConjLaplacian_def, frameHodgeLaplacian_def, frameRoughLaplacian_def]
  simp only [smul_apply, add_apply, neg_apply, sum_apply, sub_apply, mul_apply_eq_comp,
    frameExtCovDeriv₂_def, h.riemannianLog_riemannianExp (hsub hv)]
  change Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) •
    (-(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v w₀ -
          ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
            frameExtCovDerivEnd h b c S v w₀)) +
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        frameCurv F i j i j (riemannianExp I M p v)) • S v w₀ +
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        frameCurv F i j r s (riemannianExp I M p v) •
          (cliffL i (cliffL j (cliffR r (cliffR s (S v w₀)))))) = _
  have hSv : S v w₀ = normalVolInvSqrt p U b (riemannianExp I M p v) • T v w₀ := by
    simpa [h.riemannianLog_riemannianExp (hsub hv)] using hS_eq _ hqv
  simp only [hcov2, hcov1 _ v hv, hSv]
  rfl

theorem contDiffOn_normalConjLaplacianEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁)) :
    ContDiffOn ℝ ∞ (normalConjLaplacianEnd h b T) (Metric.ball 0 r₁) := by
  let F := radialParallelFrame h b
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hjac_cd : ContDiffOn ℝ ∞
      (fun v ↦ Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v))
      (Metric.ball 0 r₁) := fun v hv ↦
    (Real.contDiffAt_sqrt
      (riemannianJacobian_riemannianExp_pos h b (hsub hv)).ne').comp_contDiffWithinAt
      v ((contDiffOn_riemannianJacobian_riemannianExp h b).mono hsub v hv)
  have hψ_cd : ContDiffOn ℝ ∞
      (fun v ↦ (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v))⁻¹)
      (Metric.ball 0 r₁) := fun v hv ↦
    (hjac_cd v hv).inv
      (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b (hsub hv))).ne'
  have hS_cd : ContDiffOn ℝ ∞ (fun v ↦
      (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v))⁻¹ • T v)
      (Metric.ball 0 r₁) := hψ_cd.smul hT
  have hconn : ∀ a c d : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ frameConn F a c d (riemannianExp I M p v)) (Metric.ball 0 r₁) := fun a c d ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_frameConn hVopen hF a c d).comp
      ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
      (fun v hv ↦ mem_image_of_mem _ hv)
  have hcurv : ∀ i j r s : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ frameCurv F i j r s (riemannianExp I M p v)) (Metric.ball 0 r₁) :=
    fun i j r s ↦ by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_frameCurv hF i j r s).comp
        ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
        (fun v hv ↦ mem_image_of_mem _ hv)
  have hterm1 : ContDiffOn ℝ ∞ (fun v ↦
      -(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a
          (fun z ↦ (Real.sqrt (riemannianJacobian (I := I) b.toBasis
            (riemannianExp I M p) z))⁻¹ • T z)) v -
        ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
          frameExtCovDerivEnd h b c
            (fun z ↦ (Real.sqrt (riemannianJacobian (I := I) b.toBasis
              (riemannianExp I M p) z))⁻¹ • T z) v))) (Metric.ball 0 r₁) :=
    (ContDiffOn.sum fun a _ ↦
      (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF a
        (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF a hS_cd)).sub
      (ContDiffOn.sum fun c _ ↦ (hconn a c a).smul
        (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF c hS_cd))).neg
  have hterm2 : ContDiffOn ℝ ∞ (fun v ↦
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        frameCurv F i j i j (riemannianExp I M p v)) •
        ((Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v))⁻¹ • T v))
      (Metric.ball 0 r₁) :=
    ((contDiffOn_const (c := (1 / 4 : ℝ))).mul (ContDiffOn.sum fun i _ ↦
      ContDiffOn.sum fun j _ ↦ hcurv i j i j)).smul hS_cd
  have hterm3 : ContDiffOn ℝ ∞ (fun v ↦
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        frameCurv F i j r s (riemannianExp I M p v) •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) *
            ((Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v))⁻¹ •
              T v))) (Metric.ball 0 r₁) :=
    (contDiffOn_const (c := (1 / 8 : ℝ))).smul
      (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
        ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun s _ ↦
          (hcurv i j r s).smul ((contDiffOn_const (c :=
            LinearMap.toContinuousLinearMap (cliffL i) *
              LinearMap.toContinuousLinearMap (cliffL j) *
              LinearMap.toContinuousLinearMap (cliffR r) *
              LinearMap.toContinuousLinearMap (cliffR s))).mul hS_cd))
  exact hjac_cd.smul ((hterm1.add hterm2).add hterm3)

/-- `normalConjLaplacianEnd` preserves exterior-degree-preserving endomorphism fields. -/
theorem normalConjLaplacianEnd_preserves_degree {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁))
    (hdeg : ∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin n),
      S₁.card ≠ S₂.card → ⟪extBasis S₂, T v (extBasis S₁)⟫ = 0) :
    ∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin n), S₁.card ≠ S₂.card →
      ⟪extBasis S₂, normalConjLaplacianEnd h b T v (extBasis S₁)⟫ = 0 := by
  let F := radialParallelFrame h b
  let ψ : TangentSpace I p → ℝ := fun z ↦
    (Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) z))⁻¹
  let S : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n) := fun z ↦ ψ z • T z
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r₁) := fun z hz ↦
    ((Real.contDiffAt_sqrt
      (riemannianJacobian_riemannianExp_pos h b (hsub hz)).ne').comp_contDiffWithinAt
      z ((contDiffOn_riemannianJacobian_riemannianExp h b).mono hsub z hz)).inv
      (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b (hsub hz))).ne'
  have hS_cd : ContDiffOn ℝ ∞ S (Metric.ball 0 r₁) := hψ_cd.smul hT
  have hS_deg : ∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin n),
      S₁.card ≠ S₂.card → ⟪extBasis S₂, S v (extBasis S₁)⟫ = 0 := fun v hv S₁ S₂ hne ↦ by
    simp [S, real_inner_smul_right, hdeg v hv S₁ S₂ hne]
  have hcov_deg : ∀ (a : Fin n)
      (Q : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)),
      ContDiffOn ℝ ∞ Q (Metric.ball 0 r₁) →
      (∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin n), S₁.card ≠ S₂.card →
        ⟪extBasis S₂, Q v (extBasis S₁)⟫ = 0) →
      ∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin n), S₁.card ≠ S₂.card →
        ⟪extBasis S₂, frameExtCovDerivEnd h b a Q v (extBasis S₁)⟫ = 0 := by
    intro a Q hQ hQ_deg v hv S₁ S₂ hne
    rw [frameExtCovDerivEnd_def, add_apply, inner_add_right]
    have h1 : ⟪extBasis S₂,
        fderiv ℝ Q v (frameNormalVec h b a v) (extBasis S₁)⟫ = 0 := by
      let L : (ExteriorSpace n →L[ℝ] ExteriorSpace n) →L[ℝ] ℝ :=
        (innerSL ℝ (extBasis S₂)).comp
          (ContinuousLinearMap.apply ℝ (ExteriorSpace n) (extBasis S₁))
      have hL := (L.hasFDerivAt.comp v
        ((hQ.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
      have hz : (fun z ↦ L (Q z)) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
        simpa [L] using hQ_deg z hz S₁ S₂ hne
      have h0 : fderiv ℝ (fun z ↦ L (Q z)) v = 0 := by
        rw [hz.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) v).fderiv
      have := congrArg (fun φ : TangentSpace I p →L[ℝ] ℝ ↦ φ (frameNormalVec h b a v))
        (h0.symm.trans hL)
      simpa [L] using this.symm
    have h2 : ⟪extBasis S₂, soAction (fun r s ↦
        frameConn F a r s (riemannianExp I M p v)) (Q v (extBasis S₁))⟫ = 0 := by
      rw [exteriorSpace_eq_sum_extBasis (Q v (extBasis S₁)), map_sum, inner_sum]
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
      by_cases hU : U.card = S₁.card
      · rw [soAction_preserves_degree _ U S₂ (by omega), mul_zero]
      · rw [← inner_extBasis_left, hQ_deg v hv S₁ U (Ne.symm hU), zero_mul]
    rw [h1, zero_add, mul_apply_eq_comp]
    exact h2
  intro v hv S₁ S₂ hne
  let q := riemannianExp I M p v
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)
    (M := M)).torsion
  have hR_skew1 : ∀ i j r s : Fin n, frameCurv F i j r s q = -frameCurv F j i r s q := by
    intro i j r s
    rw [frameCurv_def, frameCurv_def]
    exact cov.riemannCurvatureTensor_antisymm_first q (F i q) (F j q) (F s q) (F r q)
  have hR_skew2 : ∀ i j r s : Fin n, frameCurv F i j r s q = -frameCurv F i j s r q := by
    intro i j r s
    rw [frameCurv_def, frameCurv_def]
    exact CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := cov) hmc q (F i q) (F j q) (F s q) (F r q)
  have hR_pair : ∀ i j r s : Fin n, frameCurv F i j r s q = frameCurv F r s i j q := by
    intro i j r s
    have h1 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (cov := cov) hmc htor q (F i q) (F j q) (F s q) (F r q)
    have h2 := cov.riemannCurvatureTensor_antisymm_first q (F s q) (F r q) (F i q) (F j q)
    have h3 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := cov) hmc q (F r q) (F s q) (F i q) (F j q)
    simp only [frameCurv_def]; linarith
  have hR_bianchi : ∀ i j r s : Fin n,
      frameCurv F i j r s q + frameCurv F j r i s q + frameCurv F r i j s q = 0 := by
    intro i j r s
    have h1 := cov.riemannCurvatureTensor_cyclic_eq_zero htor q (F i q) (F j q) (F r q) (F s q)
    rw [frameCurv_def, frameCurv_def, frameCurv_def,
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc q (F i q) (F j q) (F s q) (F r q),
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc q (F j q) (F r q) (F s q) (F i q),
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc q (F r q) (F i q) (F s q) (F j q)]
    linarith
  rw [normalConjLaplacianEnd]
  simp only [smul_apply, real_inner_smul_right]
  refine mul_eq_zero_of_right _ ?_
  rw [add_assoc, add_apply, inner_add_right]
  have hrough : ⟪extBasis S₂,
      (-(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v -
        ∑ c : Fin n, frameConn F a c a q •
          frameExtCovDerivEnd h b c S v))) (extBasis S₁)⟫ = 0 := by
    simp only [neg_apply, sum_apply, sub_apply, smul_apply, inner_neg_right, inner_sum,
      inner_sub_right, real_inner_smul_right, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hcov_deg a _ (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF a hS_cd)
      (hcov_deg a S hS_cd hS_deg) v hv S₁ S₂ hne, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [hcov_deg c S hS_cd hS_deg v hv S₁ S₂ hne, mul_zero]
  have hcurv : ⟪extBasis S₂,
      (((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j q) • S v +
        (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          frameCurv F i j r s q •
            ((LinearMap.toContinuousLinearMap (cliffL i) *
              LinearMap.toContinuousLinearMap (cliffL j) *
              LinearMap.toContinuousLinearMap (cliffR r) *
              LinearMap.toContinuousLinearMap (cliffR s)) * S v))
        (extBasis S₁)⟫ = 0 := by
    let C : Module.End ℝ (ExteriorSpace n) :=
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j q) •
        (1 : Module.End ℝ (ExteriorSpace n)) +
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        frameCurv F i j r s q • (cliffL i * cliffL j * cliffR r * cliffR s)
    have hC : (((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j q) • S v +
        (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          frameCurv F i j r s q •
            ((LinearMap.toContinuousLinearMap (cliffL i) *
              LinearMap.toContinuousLinearMap (cliffL j) *
              LinearMap.toContinuousLinearMap (cliffR r) *
              LinearMap.toContinuousLinearMap (cliffR s)) * S v))
        (extBasis S₁) = C (S v (extBasis S₁)) := by
      simp only [C, add_apply, smul_apply, sum_apply, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self,
        LinearMap.coe_toContinuousLinearMap']
    rw [hC, exteriorSpace_eq_sum_extBasis (S v (extBasis S₁)), map_sum, inner_sum]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    by_cases hU : U.card = S₁.card
    · rw [curvClifford_preserves_degree (fun i j r s ↦ frameCurv F i j r s q)
        hR_skew1 hR_skew2 hR_pair hR_bianchi U S₂ (by omega), mul_zero]
    · rw [← inner_extBasis_left, hS_deg v hv S₁ U (Ne.symm hU), zero_mul]
  rw [hrough, hcurv, add_zero]

/-- **Getzler rescaling of `frameExtCovDerivEnd`**: raises weight by `1` and acts on polynomial
symbols as `covDerivOp Ω a`. -/
theorem hasGetzlerSymbol_frameExtCovDerivEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {w : ℕ} (a : Fin n)
    {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT_cd : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁))
    {P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n))}
    (hT : HasGetzlerSymbol b r₁ w T (polySymbol P)) :
    HasGetzlerSymbol b r₁ (w + 1) (frameExtCovDerivEnd h b a T)
      (polySymbol (P.map (covDerivOp (curvatureEvenMatrix p b) a))) := by
  let F := radialParallelFrame h b
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hconn_cd : ∀ r s : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ frameConn F a r s (riemannianExp I M p v)) (Metric.ball 0 r₁) := fun r s ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_frameConn hVopen hF a r s).comp
      ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
      (fun v hv ↦ mem_image_of_mem _ hv)
  have hconn_skew : ∀ v ∈ Metric.ball 0 r₁, ∀ r s : Fin n,
      frameConn F a r s (riemannianExp I M p v) =
        -frameConn F a s r (riemannianExp I M p v) := fun v hv r s ↦
    frameConn_skew hVopen hF (fun _ hy ↦ orthonormal_radialParallelFrame h b (image_mono hsub hy))
      (mem_image_of_mem _ hv) a r s
  have hconn_zero : ∀ r s : Fin n, frameConn F a r s (riemannianExp I M p 0) = 0 := fun r s ↦ by
    rw [riemannianExp_zero]
    exact frameConn_radialParallelFrame_self h b hr₁ hsub hF a r s
  have hderiv := hasGetzlerSymbol_fderiv_frame hr₁ a
    (contDiffOn_frameNormalVec h b hr₁ hsub hF a) (frameNormalVec_zero h b a) hT_cd hT
  have hR_part : HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ (1 / 4 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
        frameConn F a r s (riemannianExp I M p v) •
          ((LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * T v))
      (fun _ _ ↦ 0) := by
    have h0 := hasGetzlerSymbol_const_smul (1 / 4 : ℝ)
      (hasGetzlerSymbol_sum Finset.univ fun r _ ↦
        hasGetzlerSymbol_sum Finset.univ fun s _ ↦
          hasGetzlerSymbol_mul_scalar (hconn_cd r s)
            (hasGetzlerSymbol_cliffR_mul_cliffR_mul r s hT))
    exact hasGetzlerSymbol_bump (d := 1) le_rfl h0
  have hL_part : HasGetzlerSymbol b r₁ (w + 1)
      (fun v ↦ (1 / 4 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
        frameConn F a r s (riemannianExp I M p v) •
          ((LinearMap.toContinuousLinearMap (cliffL r) *
            LinearMap.toContinuousLinearMap (cliffL s)) * T v))
      (fun K x ↦ (1 / 4 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
        (fderiv ℝ (fun v ↦ frameConn F a r s (riemannianExp I M p v)) 0 (coordVec b x)) •
          extSymMul r (extSymMul s (polySymbol P)) K x) :=
    hasGetzlerSymbol_const_smul (1 / 4 : ℝ)
      (hasGetzlerSymbol_sum Finset.univ fun r _ ↦
        hasGetzlerSymbol_sum Finset.univ fun s _ ↦
          hasGetzlerSymbol_hadamard_cliffL_mul_cliffL (hconn_cd r s) (hconn_zero r s) r s hT)
  have htotal := hasGetzlerSymbol_add hderiv (hasGetzlerSymbol_sub hR_part hL_part)
  have hfun_eq : ∀ v ∈ Metric.ball 0 r₁,
      fderiv ℝ T v (frameNormalVec h b a v) +
        ((1 / 4 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
            frameConn F a r s (riemannianExp I M p v) •
              ((LinearMap.toContinuousLinearMap (cliffR r) *
                LinearMap.toContinuousLinearMap (cliffR s)) * T v) -
          (1 / 4 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
            frameConn F a r s (riemannianExp I M p v) •
              ((LinearMap.toContinuousLinearMap (cliffL r) *
                LinearMap.toContinuousLinearMap (cliffL s)) * T v)) =
      frameExtCovDerivEnd h b a T v := by
    intro v hv
    rw [frameExtCovDerivEnd_def]
    congr 1
    have hcl := soAction_eq_clifford (fun r s ↦ frameConn F a r s (riemannianExp I M p v))
      (hconn_skew v hv)
    ext w S
    have happ := congrArg (fun φ : Module.End ℝ (ExteriorSpace n) ↦ (φ (T v w)) S) hcl
    simp only [soAction_def, sub_apply, smul_apply, sum_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.coe_toContinuousLinearMap'] at happ ⊢
    rw [happ, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  refine hasGetzlerSymbol_congr_fun (hasGetzlerSymbol_congr_symbol htotal fun K x ↦ ?_) hfun_eq
  rw [zero_sub]
  let R : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j r s ↦ frameCurv F i j r s p
  have hΩ : ∀ c d : Fin n,
      ((curvatureEvenMatrix p b c d : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
        (1 / 2 : ℝ) • ∑ r : Fin n, ∑ s : Fin n,
          R r s c d • (extGen n r * extGen n s) := by
    intro c d
    change curvatureTwoFormMatrix I M p b c d = _
    rw [curvatureTwoFormMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [R, frameCurv_def, F, radialParallelFrame_self,
      CovariantDerivative.riemannCurvatureTensor_apply, extGen_def]
  rw [polySymbol_covDerivOp R (curvatureEvenMatrix p b) hΩ P a K x]
  congr 1
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)
    (M := M)).torsion
  have hR_rel : ∀ c r s : Fin n, -(R c a r s) = R r s a c := by
    intro c r s
    let cov := CovariantDerivative.leviCivitaConnection I M
    have h1 := cov.riemannCurvatureTensor_antisymm_first p (F c p) (F a p) (F s p) (F r p)
    have h2 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (cov := cov) hmc htor p (F a p) (F c p) (F s p) (F r p)
    have h3 := cov.riemannCurvatureTensor_antisymm_first p (F s p) (F r p) (F a p) (F c p)
    have h4 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := cov) hmc p (F r p) (F s p) (F a p) (F c p)
    simp only [R, frameCurv_def]; linarith
  have hfd_eval : ∀ r s : Fin n,
      fderiv ℝ (fun v ↦ frameConn F a r s (riemannianExp I M p v)) 0 (coordVec b x) =
        ∑ c : Fin n, x c * ((1 / 2 : ℝ) * R c a r s) := by
    intro r s
    rw [coordVec_def, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_frameConn_radialParallelFrame_zero h b hr₁ hsub hF c a r s]
  simp_rw [hfd_eval, Finset.sum_smul]
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib, ← neg_smul]
  congr 1
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, smul_smul, show -(x c * ((1 / 2 : ℝ) * R c a r s)) =
    x c * ((1 / 2 : ℝ) * -(R c a r s)) by ring, hR_rel c r s]
  congr 1; ring

/-- **Main Getzler rescaling theorem**: `normalConjLaplacianEnd` raises Getzler weight by `2` and
acts on polynomial symbols as `getzlerModelOp (curvatureEvenMatrix p b)`. -/
theorem hasGetzlerSymbol_normalConjLaplacianEnd {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {w : ℕ} {T : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n)}
    (hT_cd : ContDiffOn ℝ ∞ T (Metric.ball 0 r₁))
    {P : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) (EvenExterior n))}
    (hT : HasGetzlerSymbol b r₁ w T (polySymbol P)) :
    HasGetzlerSymbol b r₁ (w + 2) (normalConjLaplacianEnd h b T)
      (polySymbol (getzlerModelOp (curvatureEvenMatrix p b) P)) := by
  let F := radialParallelFrame h b
  let Ω := curvatureEvenMatrix p b
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  let jSqrt : TangentSpace I p → ℝ := fun v ↦
    Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)
  let ψ : TangentSpace I p → ℝ := fun v ↦ (jSqrt v)⁻¹
  let S : TangentSpace I p → (ExteriorSpace n →L[ℝ] ExteriorSpace n) := fun v ↦ ψ v • T v
  have hjSqrt_cd : ContDiffOn ℝ ∞ jSqrt (Metric.ball 0 r₁) := fun v hv ↦
    (Real.contDiffAt_sqrt
      (riemannianJacobian_riemannianExp_pos h b (hsub hv)).ne').comp_contDiffWithinAt
      v ((contDiffOn_riemannianJacobian_riemannianExp h b).mono hsub v hv)
  have hjSqrt0 : jSqrt 0 = 1 := by simp [jSqrt, riemannianJacobian_riemannianExp_zero]
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r₁) := fun v hv ↦
    (hjSqrt_cd v hv).inv
      (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b (hsub hv))).ne'
  have hψ0 : ψ 0 = 1 := by simp [ψ, hjSqrt0]
  have hS_cd : ContDiffOn ℝ ∞ S (Metric.ball 0 r₁) := hψ_cd.smul hT_cd
  have hS : HasGetzlerSymbol b r₁ w S (polySymbol P) :=
    hasGetzlerSymbol_congr_symbol (hasGetzlerSymbol_mul_scalar hψ_cd hT)
      fun I x ↦ by rw [hψ0, one_smul]
  have hconn_cd : ∀ a c d : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ frameConn F a c d (riemannianExp I M p v)) (Metric.ball 0 r₁) := fun a c d ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_frameConn hVopen hF a c d).comp
      ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
      (fun v hv ↦ mem_image_of_mem _ hv)
  have hcurv_cd : ∀ i j r s : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ frameCurv F i j r s (riemannianExp I M p v)) (Metric.ball 0 r₁) :=
    fun i j r s ↦ by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_frameCurv hF i j r s).comp
        ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
        (fun v hv ↦ mem_image_of_mem _ hv)
  -- 1. Leading second-order term `-∑_a ∇_{F_a} ∇_{F_a} S` -> `oscOp Ω P`.
  have hosc : HasGetzlerSymbol b r₁ (w + 2)
      (fun v ↦ -(∑ a : Fin n, (frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v -
        ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
          frameExtCovDerivEnd h b c S v)))
      (polySymbol (P.map (oscOp Ω))) := by
    have hterm : ∀ a : Fin n, HasGetzlerSymbol b r₁ (w + 2)
        (fun v ↦ frameExtCovDerivEnd h b a (frameExtCovDerivEnd h b a S) v -
          ∑ c : Fin n, frameConn F a c a (riemannianExp I M p v) •
            frameExtCovDerivEnd h b c S v)
        (polySymbol ((P.map (covDerivOp Ω a)).map (covDerivOp Ω a))) := fun a ↦ by
      have h1 := hasGetzlerSymbol_frameExtCovDerivEnd h b hr₁ hsub hF a
        (contDiffOn_frameExtCovDerivEnd h b hr₁ hsub hF a hS_cd)
        (hasGetzlerSymbol_frameExtCovDerivEnd h b hr₁ hsub hF a hS_cd hS)
      have h2 := hasGetzlerSymbol_bump (d := 1) le_rfl
        (hasGetzlerSymbol_sum Finset.univ fun c _ ↦
          hasGetzlerSymbol_mul_scalar (hconn_cd a c a)
            (hasGetzlerSymbol_frameExtCovDerivEnd h b hr₁ hsub hF c hS_cd hS))
      exact hasGetzlerSymbol_congr_symbol (hasGetzlerSymbol_sub h1 h2) fun I x ↦ sub_zero _
    have hneg := hasGetzlerSymbol_neg (hasGetzlerSymbol_sum Finset.univ fun a _ ↦ hterm a)
    refine hasGetzlerSymbol_congr_symbol hneg fun K x ↦ ?_
    have hmap : P.map (oscOp Ω) =
        -(∑ a : Fin n, (P.map (covDerivOp Ω a)).map (covDerivOp Ω a)) := by
      refine Matrix.ext fun S₁ S₂ ↦ ?_
      have hosc_def : ∀ f : MvPolynomial (Fin n) (EvenExterior n),
          oscOp Ω f = -∑ a : Fin n, covDerivOp Ω a (covDerivOp Ω a f) := fun _ ↦ rfl
      simp [hosc_def, Matrix.sum_apply, Matrix.map_map]
    rw [hmap, polySymbol_neg, polySymbol_sum]
  -- 2. Scalar curvature term has weight `w`, hence symbol `0` at weight `w + 2`.
  have hscal : HasGetzlerSymbol b r₁ (w + 2)
      (fun v ↦ ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        frameCurv F i j i j (riemannianExp I M p v)) • S v)
      (fun _ _ ↦ 0) :=
    hasGetzlerSymbol_bump (d := 2) (by omega)
      (hasGetzlerSymbol_mul_scalar
        (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
          ContDiffOn.sum fun j _ ↦ hcurv_cd i j i j)) hS)
  -- 3. Curvature quartic term has symbol `cliffQuadMat Ω * P`.
  have hcurv : HasGetzlerSymbol b r₁ (w + 2)
      (fun v ↦ (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        frameCurv F i j r s (riemannianExp I M p v) •
          ((LinearMap.toContinuousLinearMap (cliffL i) *
            LinearMap.toContinuousLinearMap (cliffL j) *
            LinearMap.toContinuousLinearMap (cliffR r) *
            LinearMap.toContinuousLinearMap (cliffR s)) * S v))
      (polySymbol ((cliffQuadMat Ω).map MvPolynomial.C * P)) := by
    have hraw := hasGetzlerSymbol_const_smul (1 / 8 : ℝ)
      (hasGetzlerSymbol_sum Finset.univ fun i _ ↦
        hasGetzlerSymbol_sum Finset.univ fun j _ ↦
          hasGetzlerSymbol_sum Finset.univ fun r _ ↦
            hasGetzlerSymbol_sum Finset.univ fun s _ ↦
              hasGetzlerSymbol_mul_scalar (hcurv_cd i j r s)
                (hasGetzlerSymbol_cliffL_mul i
                  (hasGetzlerSymbol_cliffL_mul j
                    (hasGetzlerSymbol_cliffR_mul_cliffR_mul r s hS))))
    have hΩ_eq : ∀ r s : Fin n,
        ((Ω r s : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
          (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
            frameCurv F i j r s p • (extGen n i * extGen n j) := by
      intro r s
      change curvatureTwoFormMatrix I M p b r s = _
      rw [curvatureTwoFormMatrix_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [frameCurv_def, F, radialParallelFrame_self,
        CovariantDerivative.riemannCurvatureTensor_apply, extGen_def]
    refine hasGetzlerSymbol_congr_fun
      (hasGetzlerSymbol_congr_symbol hraw fun I x ↦ ?_) fun v _ ↦ ?_
    · rw [polySymbol_cliffQuadMat_mul (fun i j r s ↦ frameCurv F i j r s p) Ω hΩ_eq P I x]
      simp only [riemannianExp_zero]
    · simp only [mul_assoc]
  have hsum := hasGetzlerSymbol_mul_scalar hjSqrt_cd
    (hasGetzlerSymbol_add (hasGetzlerSymbol_add hosc hscal) hcurv)
  refine hasGetzlerSymbol_congr_symbol hsum fun I x ↦ ?_
  have hmod_def : getzlerModelOp Ω P = P.map (oscOp Ω) + (cliffQuadMat Ω).map MvPolynomial.C * P :=
    rfl
  rw [hjSqrt0, one_smul, add_zero, hmod_def, polySymbol_add]

end NormalOperatorRescaling

/-! ### 4. Heat transport coefficients and local index evaluation -/

section TransportCoefficientsAndLocalIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Heat transport coefficients `Ψ_m : T_p M → End(ExteriorSpace (4k))` in normal coordinates
and the radially parallel orthonormal frame:
`Ψ_0(v) = 1`, `Ψ_{m+1}(v) = -∫_0^1 s^m (L Ψ_m)(s • v) ds`. -/
def transportCoeff {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p)) :
    ℕ → TangentSpace I p → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))
  | 0, _ => 1
  | m + 1, v =>
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m) (s • v)

@[simp]
theorem transportCoeff_zero {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    (v : TangentSpace I p) : transportCoeff h b 0 v = 1 := by rfl

theorem transportCoeff_succ {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    (m : ℕ) (v : TangentSpace I p) :
    transportCoeff h b (m + 1) v =
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m) (s • v) := by rfl

/-- Every transport coefficient `Ψ_m` is `C^∞` on the smooth normal ball `Metric.ball 0 r₁`. -/
theorem contDiffOn_transportCoeff {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) (m : ℕ) :
    ContDiffOn ℝ ∞ (transportCoeff h b m) (Metric.ball 0 r₁) := by
  induction m with
  | zero => exact contDiffOn_const
  | succ m ih =>
    have hL := contDiffOn_normalConjLaplacianEnd h b hr₁ hsub hF ih
    let G : TangentSpace I p → ℝ → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun v s ↦ (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m) (s • v)
    have hG : ContDiffOn ℝ ∞ G.uncurry ((Metric.ball (0 : TangentSpace I p) r₁) ×ˢ
        Set.uIcc (0 : ℝ) 1) := by
      refine (contDiffOn_snd.pow m).smul (hL.comp (contDiffOn_snd.smul contDiffOn_fst) ?_)
      rintro ⟨v, s⟩ ⟨hv, hs⟩
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hv
    exact (hG.parametric_intervalIntegral Metric.isOpen_ball).neg

/-- Every transport coefficient `Ψ_m` preserves exterior form degree on `Metric.ball 0 r₁`. -/
theorem transportCoeff_preserves_degree {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) (m : ℕ) :
    ∀ v ∈ Metric.ball 0 r₁, ∀ S₁ S₂ : Finset (Fin (4 * k)), S₁.card ≠ S₂.card →
      ⟪extBasis S₂, transportCoeff h b m v (extBasis S₁)⟫ = 0 := by
  induction m with
  | zero =>
    intro v _ S₁ S₂ hne
    have hne' : S₂ ≠ S₁ := fun hEq ↦ hne (congrArg Finset.card hEq).symm
    simp [inner_extBasis, hne']
  | succ m ih =>
    intro v hv S₁ S₂ hne
    have hL_cd := contDiffOn_normalConjLaplacianEnd h b hr₁ hsub hF
      (contDiffOn_transportCoeff h b hr₁ hsub hF m)
    have hL_deg := normalConjLaplacianEnd_preserves_degree h b hr₁ hsub hF
      (contDiffOn_transportCoeff h b hr₁ hsub hF m) ih
    let φ : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ] ℝ :=
      (innerSL ℝ (extBasis S₂)).comp
        (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) (extBasis S₁))
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m) (s • v))
        volume (0 : ℝ) 1 := by
      refine ((continuousOn_id.pow m).smul (hL_cd.continuousOn.comp
        (continuousOn_id.smul continuousOn_const) fun s hs ↦ ?_)).intervalIntegrable
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      change s • v ∈ Metric.ball (0 : TangentSpace I p) r₁
      simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hv
    have hcomm := φ.intervalIntegral_comp_comm hint
    rw [transportCoeff_succ]
    change φ (-∫ s in (0 : ℝ)..1,
      (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m) (s • v)) = 0
    rw [map_neg, ← hcomm, neg_eq_zero]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
    have hsv : s • v ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
      simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hv
    simp [φ, hL_deg (s • v) hsv S₁ S₂ hne]

/-- **Exact radial transport PDE**:
`(m + 1) • Ψ_{m + 1}(v) + fderiv ℝ Ψ_{m + 1} v v = -normalConjLaplacianEnd h b Ψ_m v`. -/
theorem transportCoeff_pde {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    (m : ℕ) {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r₁) :
    ((m + 1 : ℕ) : ℝ) • transportCoeff h b (m + 1) v +
        fderiv ℝ (transportCoeff h b (m + 1)) v v =
      -normalConjLaplacianEnd h b (transportCoeff h b m) v := by
  let F := normalConjLaplacianEnd h b (transportCoeff h b m)
  let G := transportCoeff h b (m + 1)
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r₁) :=
    contDiffOn_normalConjLaplacianEnd h b hr₁ hsub hF
      (contDiffOn_transportCoeff h b hr₁ hsub hF m)
  have hG_cd : ContDiffOn ℝ ∞ G (Metric.ball 0 r₁) :=
    contDiffOn_transportCoeff h b hr₁ hsub hF (m + 1)
  let φ : ℝ → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun r ↦ (r ^ (m + 1)) • G (r • v)
  -- Derivative of `φ` at `r = 1` via product and chain rules.
  have hder1 : HasDerivAt φ (((m + 1 : ℕ) : ℝ) • G v + fderiv ℝ G v v) 1 := by
    have hline : HasDerivAt (fun r : ℝ ↦ r • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hGd : HasFDerivAt G (fderiv ℝ G v) ((1 : ℝ) • v) := by
      simpa using ((hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
        (by simp)).hasFDerivAt
    have hprod := (hasDerivAt_pow (m + 1) (1 : ℝ)).smul (hGd.comp_hasDerivAt 1 hline)
    refine hprod.congr_deriv ?_
    simp [add_comm]
  -- For `r` near `1`, `φ r = -∫_0^r u^m • F (u • v) du`.
  have hopen : IsOpen {r : ℝ | 0 < r ∧ r • v ∈ Metric.ball (0 : TangentSpace I p) r₁} :=
    isOpen_Ioi.inter (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const))
  have h1mem : (1 : ℝ) ∈
      {r : ℝ | 0 < r ∧ r • v ∈ Metric.ball (0 : TangentSpace I p) r₁} :=
    ⟨zero_lt_one, by simpa using hv⟩
  have hφ_eq : φ =ᶠ[𝓝 (1 : ℝ)]
      fun r ↦ -∫ u in (0 : ℝ)..r, (u ^ m) • F (u • v) := by
    filter_upwards [hopen.mem_nhds h1mem] with r hr
    have hrpos : 0 < r := hr.1
    have hsub_int : ∫ s in (0 : ℝ)..1, ((s * r) ^ m) • F ((s * r) • v) =
        r⁻¹ • ∫ u in (0 : ℝ)..r, (u ^ m) • F (u • v) := by
      simpa [zero_mul, one_mul] using intervalIntegral.integral_comp_mul_right
        (fun u : ℝ ↦ (u ^ m) • F (u • v)) hrpos.ne' (a := (0 : ℝ)) (b := 1)
    dsimp only [φ, G]
    rw [transportCoeff_succ, smul_neg]
    congr 1
    rw [pow_succ, mul_comm (r ^ m), mul_smul, ← intervalIntegral.integral_smul]
    have hinside : (fun s : ℝ ↦ (r ^ m) • ((s ^ m) • F (s • (r • v)))) =
        fun s ↦ ((s * r) ^ m) • F ((s * r) • v) := by
      ext s; rw [smul_smul, smul_smul, mul_pow, mul_comm (r ^ m)]
    rw [hinside, hsub_int, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  -- Differentiate `-∫_0^r u^m • F (u • v) du` at `r = 1` via FTC.
  have hder2 : HasDerivAt (fun r ↦ -∫ u in (0 : ℝ)..r, (u ^ m) • F (u • v)) (-F v) 1 := by
    have hcont_on : ContinuousOn (fun u : ℝ ↦ (u ^ m) • F (u • v))
        {r : ℝ | 0 < r ∧ r • v ∈ Metric.ball (0 : TangentSpace I p) r₁} :=
      (continuousOn_id.pow m).smul (hF_cd.continuousOn.comp
        (continuousOn_id.smul continuousOn_const) fun _ hu ↦ hu.2)
    have hcont_at : ContinuousAt (fun u : ℝ ↦ (u ^ m) • F (u • v)) 1 :=
      hcont_on.continuousAt (hopen.mem_nhds h1mem)
    have hmeas : StronglyMeasurableAtFilter
        (fun u : ℝ ↦ (u ^ m) • F (u • v)) (𝓝 1) volume :=
      hcont_on.stronglyMeasurableAtFilter hopen 1 h1mem
    have hint_near : ∀ᶠ r in 𝓝 (1 : ℝ),
        IntervalIntegrable (fun u : ℝ ↦ (u ^ m) • F (u • v)) volume 0 r := by
      filter_upwards [hopen.mem_nhds h1mem] with r hr
      refine ((continuousOn_id.pow m).smul (hF_cd.continuousOn.comp
        (continuousOn_id.smul continuousOn_const) fun u hu ↦ ?_)).intervalIntegrable
      have hu0r : 0 ≤ u ∧ u ≤ r := by simpa [Set.uIcc_of_le hr.1.le] using hu
      have hrv : ‖r • v‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hr.2
      change u • v ∈ Metric.ball (0 : TangentSpace I p) r₁
      simp only [Metric.mem_ball, dist_zero_right]
      rw [norm_smul, Real.norm_of_nonneg hu0r.1]
      rw [norm_smul, Real.norm_of_nonneg hr.1.le] at hrv
      exact (mul_le_mul_of_nonneg_right hu0r.2 (norm_nonneg v)).trans_lt hrv
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hint_near.self_of_nhds) hmeas hcont_at
    simpa [one_pow, one_smul] using hftc.fun_neg
  exact hder1.unique (hder2.congr_of_eventuallyEq hφ_eq)

/-- **Getzler symbol of `transportCoeff`**: `Ψ_m` has Getzler symbol `mehlerCoeff k Ω m` at
weight `2 * m`. -/
theorem hasGetzlerSymbol_transportCoeff {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) (m : ℕ) :
    HasGetzlerSymbol b r₁ (2 * m) (transportCoeff h b m)
      (polySymbol (mehlerCoeff k (curvatureEvenMatrix p b) m)) := by
  let Ω := curvatureEvenMatrix p b
  have hskew : Ωᵀ = -Ω := curvatureEvenMatrix_skew p b
  have hdeg : ∀ r s,
      (Ω r s : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ) :=
    curvatureEvenMatrix_mem_two p b
  induction m with
  | zero =>
    rw [Nat.mul_zero, mehlerCoeff_zero k Ω hdeg]
    exact hasGetzlerSymbol_congr_symbol (hasGetzlerSymbol_one b r₁)
      fun K x ↦ (polySymbol_one K x).symm
  | succ m ih =>
    have hL := hasGetzlerSymbol_normalConjLaplacianEnd h b hr₁ hsub hF
      (contDiffOn_transportCoeff h b hr₁ hsub hF m) ih
    have hL_cd := contDiffOn_normalConjLaplacianEnd h b hr₁ hsub hF
      (contDiffOn_transportCoeff h b hr₁ hsub hF m)
    rw [hasGetzlerSymbol_iff] at hL ⊢
    intro K
    obtain ⟨H, hH_cd, hH_eq, hH_zero⟩ := hL K
    let g : ℝ × (Fin (4 * k) → ℝ) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun q ↦ -∫ s in (0 : ℝ)..1, (s ^ m) • H (q.1, s • q.2)
    have hg_cd : ContDiffOn ℝ ∞ g (getzlerDom b r₁) := by
      let G : (ℝ × (Fin (4 * k) → ℝ)) → ℝ →
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        fun q s ↦ (s ^ m) • H (q.1, s • q.2)
      have hG : ContDiffOn ℝ ∞ G.uncurry ((getzlerDom b r₁) ×ˢ Set.uIcc (0 : ℝ) 1) := by
        refine (contDiffOn_snd.pow m).smul (hH_cd.comp
          (((contDiff_fst.comp contDiff_fst).prodMk
            (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))).contDiffOn) ?_)
        rintro ⟨⟨u, x⟩, s⟩ ⟨hq, hs⟩
        exact mem_getzlerDom_smul_right b hq hs
      exact (hG.parametric_intervalIntegral (isOpen_getzlerDom b r₁)).neg
    refine ⟨g, hg_cd, fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · let Lclm : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        LinearMap.toContinuousLinearMap ((cliffordRightPart (4 * k) K).comp
          (ContinuousLinearMap.coeLM ℝ :
            (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →ₗ[ℝ]
              Module.End ℝ (ExteriorSpace (4 * k))))
      have hint : IntervalIntegrable (fun s : ℝ ↦ (s ^ m) •
          normalConjLaplacianEnd h b (transportCoeff h b m) (s • coordVec b (u • x)))
          volume (0 : ℝ) 1 := by
        refine ((continuousOn_id.pow m).smul (hL_cd.continuousOn.comp
          (continuousOn_id.smul continuousOn_const) fun s hs ↦ ?_)).intervalIntegrable
        have hmem := mem_getzlerDom_smul_right b hq hs
        rw [getzlerDom_def, Set.mem_ofPred_eq] at hmem
        change s • coordVec b (u • x) ∈ Metric.ball (0 : TangentSpace I p) r₁
        rw [← coordVec_smul, smul_comm]
        exact hmem
      rw [transportCoeff_succ]
      change (u ^ (2 * (m + 1))) • Lclm (-∫ s in (0 : ℝ)..1,
        (s ^ m) • normalConjLaplacianEnd h b (transportCoeff h b m)
          (s • coordVec b (u • x))) = _
      rw [map_neg, smul_neg, ← Lclm.intervalIntegral_comp_comm hint,
        ← intervalIntegral.integral_smul]
      dsimp only [g]
      rw [smul_neg, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hqs := mem_getzlerDom_smul_right b hq hs
      have harg : s • coordVec b (u • x) = coordVec b (u • (s • x)) := by
        rw [← coordVec_smul, smul_comm]
      simp only [map_smul, harg]
      rw [smul_comm (u ^ (2 * (m + 1))), show 2 * (m + 1) = 2 * m + 2 by omega]
      change (s ^ m) • ((u ^ (2 * m + 2)) •
        cliffordRightPart (4 * k) K
          (normalConjLaplacianEnd h b (transportCoeff h b m)
            (coordVec b (u • (s • x)))).toLinearMap) = _
      rw [hH_eq u (s • x) hqs, smul_comm]
    · dsimp only [g]
      simp_rw [hH_zero]
      have hrad := radial_integral_mehlerCoeff k Ω hskew hdeg (matExtReadout (4 * k) K) x
        (Nat.succ_pos m)
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
        polySymbol_eq_matExtReadout, Ω] using hrad.symm

/-- **Local vanishing below top order**: for `m < 2 * k`, `tr_{Λ•}(τ * Ψ_m(0)) = 0`. -/
theorem trace_signatureChirality_transportCoeff_zero_of_lt {k : ℕ} {p : M}
    {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {m : ℕ} (hm : m < 2 * k) :
    LinearMap.trace ℝ (ExteriorSpace (4 * k))
      (signatureChirality k * (transportCoeff h b m 0).toLinearMap) = 0 := by
  rw [trace_signatureChirality_eq_trace_cliffordRightPart,
    hasGetzlerSymbol_cliffordRightPart_univ_zero_of_lt hr₁ (by omega)
      (hasGetzlerSymbol_transportCoeff h b hr₁ hsub hF m)]
  simp

/-- **Local Hirzebruch index theorem (Clifford supertrace form)**:
`(4π)^{-2k} tr_{Λ•}(τ * Ψ_{2k}(0)) = hirzebruchLDensity I M k hdim o p`. -/
theorem trace_signatureChirality_transportCoeff_zero_top {k : ℕ} {p : M}
    {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    (hb : riemannianVolumeForm o p b = 1)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) :
    ((4 * Real.pi) ^ (2 * k))⁻¹ *
        LinearMap.trace ℝ (ExteriorSpace (4 * k))
          (signatureChirality k * (transportCoeff h b (2 * k) 0).toLinearMap) =
      hirzebruchLDensity I M k hdim o p := by
  let Ω := curvatureEvenMatrix p b
  have hskew : Ωᵀ = -Ω := curvatureEvenMatrix_skew p b
  have hdeg : ∀ r s,
      (Ω r s : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ) :=
    curvatureEvenMatrix_mem_two p b
  rw [trace_signatureChirality_eq_trace_cliffordRightPart,
    hasGetzlerSymbol_cliffordRightPart_univ_zero_of_eq hr₁
      (by simpa [show 2 * (2 * k) = 4 * k by omega] using
        hasGetzlerSymbol_transportCoeff h b hr₁ hsub hF (2 * k)),
    polySymbol_def, trace_matToCLM]
  have htop := mehlerCoeff_top_eval_zero k Ω hskew hdeg
  rw [curvatureEvenMatrix_val,
    ← chernWeilGenusDensity_eq_of_posOrthonormalBasis I M k hdim o (hirzebruchLSeries ℚ) p b hb,
    ← hirzebruchLDensity_def] at htop
  rw [← htop]
  have htr : topExteriorCoeff (4 * k)
      ((((2 : ℝ) ^ (-(4 * k : ℤ)) •
        Matrix.trace ((mehlerCoeff k Ω (2 * k)).map MvPolynomial.constantCoeff) :
        EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      ((2 : ℝ) ^ (4 * k))⁻¹ *
        Matrix.trace ((mehlerCoeff k Ω (2 * k)).map fun q ↦
          extCoord (4 * k) Finset.univ
            ((evalVec (0 : Fin (4 * k) → ℝ) q : EvenExterior (4 * k)) :
              ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) := by
    rw [SetLike.val_smul, map_smul, smul_eq_mul,
      show -(4 * (k : ℤ)) = -((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
      evenExterior_coe_sum, map_sum, evalVec_zero, extCoord_univ]
  rw [htr]
  have h4pi : (4 * Real.pi) ^ (2 * k) = (2 : ℝ) ^ (4 * k) * Real.pi ^ (2 * k) := by
    rw [mul_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
      show 2 * (2 * k) = 4 * k by omega]
  rw [h4pi, mul_inv]
  ring

/-- **Local vanishing for middle-degree `2k`-forms**:
for `m < 2 * k`, `tr_{Λ^{2k}}(⋆ ∘ Ψ_m^{(2k)}(0)) = 0`. -/
theorem trace_formHodgeStar_transportCoeff_zero_of_lt {k : ℕ} {p : M}
    {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    (hb : riemannianVolumeForm o p b = 1)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {m : ℕ} (hm : m < 2 * k) :
    let _ : Fact (Module.finrank ℝ (TangentSpace I p) = 4 * k) :=
      ⟨(TauCeti.finrank_tangentSpace (I := I) p).trans hdim⟩
    LinearMap.trace ℝ (TangentSpace I p [⋀^Fin (2 * k)]→L[ℝ] ℝ)
      (((o.orientationAt p).formHodgeStar
          (by rw [(TauCeti.finrank_tangentSpace (I := I) p).trans hdim]; omega)).toLinearMap ∘ₗ
        (extToForm b (2 * k) ∘ₗ (transportCoeff h b m 0).toLinearMap ∘ₗ
          formToExt b (2 * k))) =
      0 := by
  dsimp only
  let _ : Fact (Module.finrank ℝ (TangentSpace I p) = 4 * k) :=
    ⟨(TauCeti.finrank_tangentSpace (I := I) p).trans hdim⟩
  have hb' : (o.orientationAt p).volumeForm b = 1 := by
    simpa [riemannianVolumeForm_apply] using hb
  rw [trace_formHodgeStar_comp_eq_trace_signatureChirality (o.orientationAt p) b hb' _ _
    (transportCoeff_preserves_degree h b hr₁ hsub hF m 0 (Metric.mem_ball_self hr₁))]
  exact trace_signatureChirality_transportCoeff_zero_of_lt h b hr₁ hsub hF hm

/-- **Local Hirzebruch index theorem for middle-degree `2k`-forms**:
`(4π)^{-2k} tr_{Λ^{2k}}(⋆ ∘ Ψ_{2k}^{(2k)}(0)) = hirzebruchLDensity I M k hdim o p`. -/
theorem trace_formHodgeStar_transportCoeff_zero_top {k : ℕ} {p : M}
    {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    (hb : riemannianVolumeForm o p b = 1)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁)) :
    let _ : Fact (Module.finrank ℝ (TangentSpace I p) = 4 * k) :=
      ⟨(TauCeti.finrank_tangentSpace (I := I) p).trans hdim⟩
    ((4 * Real.pi) ^ (2 * k))⁻¹ *
      LinearMap.trace ℝ (TangentSpace I p [⋀^Fin (2 * k)]→L[ℝ] ℝ)
        (((o.orientationAt p).formHodgeStar
            (by rw [(TauCeti.finrank_tangentSpace (I := I) p).trans hdim]; omega)).toLinearMap
          ∘ₗ (extToForm b (2 * k) ∘ₗ (transportCoeff h b (2 * k) 0).toLinearMap ∘ₗ
            formToExt b (2 * k))) =
      hirzebruchLDensity I M k hdim o p := by
  dsimp only
  let _ : Fact (Module.finrank ℝ (TangentSpace I p) = 4 * k) :=
    ⟨(TauCeti.finrank_tangentSpace (I := I) p).trans hdim⟩
  have hb' : (o.orientationAt p).volumeForm b = 1 := by
    simpa [riemannianVolumeForm_apply] using hb
  rw [trace_formHodgeStar_comp_eq_trace_signatureChirality (o.orientationAt p) b hb' _ _
    (transportCoeff_preserves_degree h b hr₁ hsub hF (2 * k) 0 (Metric.mem_ball_self hr₁))]
  exact trace_signatureChirality_transportCoeff_zero_top h hdim o b hb hr₁ hsub hF

end TransportCoefficientsAndLocalIndex

end TauCeti

end
