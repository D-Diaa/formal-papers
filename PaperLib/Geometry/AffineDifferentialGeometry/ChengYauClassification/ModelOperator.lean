module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ChartPullback
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.WeightedSpaces
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.Regularity.Interior
import PaperLib.Analysis.PDE.Schauder.CoordinateSchauder

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Divergence-Form Model Elliptic Operator on Smooth Strictly Convex Domains

We construct the divergence-form model operator
`L₀ η = div(a₀ ∇η) - c η = tr(a₀ D²η) + ⟪div a₀, ∇η⟫ - c η`
where `a₀(x) = (D.blaschkeMetric x)⁻¹` on a smooth strictly convex domain `D`, establish its
chart pullback identities and uniform `C^{0,1/2}` chart bounds, solve its homogeneous Dirichlet
problem smoothly on compactly contained subdomains `U ⊂⊂ D.domain` with uniform `L^∞` bound
`c⁻¹ M`, and build chart-Hölder-preserving smooth bump mollifications of `WeightedC0Alpha D r₀`.

## Main results

- `TauCeti.modelOpA`, `TauCeti.modelOpB`, `TauCeti.modelOp`: the divergence-form model operator.
- `TauCeti.exists_modelOp_chart_bounds`: uniform ellipticity and `C^{0,1/2}` bounds on Blaschke
  charts for `modelOpA` and `modelOpB`.
- `TauCeti.exists_smooth_modelOp_solution_on_compact_sub`: smooth classical solution on any
  compactly contained open subdomain `U ⊂⊂ D.domain` with `|g| ≤ c⁻¹ M`.
- `TauCeti.mollifyWeighted`: smooth bump mollification preserving pointwise and chart `C^{0,1/2}`
  bounds.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Section 1: Model operator definition, smoothness, and divergence form -/

section ModelOperatorDef

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Principal symmetric positive-definite coefficient `a₀(x) = (D.blaschkeMetric x)⁻¹`. -/
def modelOpA (x : E) : E →L[ℝ] E :=
  Ring.inverse (D.blaschkeMetric x)

/-- Divergence drift vector field `b₀(x) = ∑ᵢ (D a₀(x)(eᵢ))(eᵢ)`. -/
def modelOpB (x : E) : E :=
  ∑ i : Fin n, fderiv ℝ (modelOpA D) x (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single i (1 : ℝ))

/-- Model divergence-form elliptic operator `L₀ η = tr(a₀ D²η) + ⟪b₀, ∇η⟫ - c η`. -/
def modelOp (c : ℝ) (η : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((modelOpA D x ∘L fderiv ℝ (∇ η) x).toLinearMap) +
    ⟪modelOpB D x, ∇ η x⟫_ℝ - c * η x

@[simp]
lemma modelOp_zero (c : ℝ) (x : E) : modelOp D c 0 x = 0 := by
  have h1 : ∇ (0 : E → ℝ) = 0 := by ext y; simp [gradient]
  simp [modelOp, h1]

private lemma self_comp_ringInverse {A : E →L[ℝ] E} (hA : IsUnit A) :
    A ∘L Ring.inverse A = ContinuousLinearMap.id ℝ E :=
  Ring.mul_inverse_cancel A hA

private lemma ringInverse_comp_self {A : E →L[ℝ] E} (hA : IsUnit A) :
    Ring.inverse A ∘L A = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel A hA

lemma isUnit_blaschkeMetric {x : E} (hx : x ∈ D.domain) : IsUnit (D.blaschkeMetric x) :=
  isUnit_of_forall_inner_pos (D.posDef_blaschkeMetric hx)

lemma isSymmetric_modelOpA {x : E} (hx : x ∈ D.domain) :
    (modelOpA D x).toLinearMap.IsSymmetric :=
  isSymmetric_ringInverse (D.isSymmetric_blaschkeMetric hx) (isUnit_blaschkeMetric D hx)

lemma posDef_modelOpA {x : E} (hx : x ∈ D.domain) :
    ∀ v : E, v ≠ 0 → 0 < ⟪modelOpA D x v, v⟫_ℝ := by
  intro v hv
  have hU := isUnit_blaschkeMetric D hx
  set w : E := modelOpA D x v
  have hgw : D.blaschkeMetric x w = v := by
    have hmul := Ring.mul_inverse_cancel (D.blaschkeMetric x) hU
    simpa [modelOpA, w, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hmul v
  have hwne : w ≠ 0 := fun h0 ↦ hv (by rw [← hgw, h0, map_zero])
  have hpos := D.posDef_blaschkeMetric hx w hwne
  rw [hgw, real_inner_comm] at hpos
  exact hpos

lemma contDiffOn_blaschkeMetric : ContDiffOn ℝ ∞ D.blaschkeMetric D.domain := by
  have hu : ContDiffOn ℝ ∞ D.u₀ D.domain := D.contDiffOn_u₀
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (-D.u₀ x)⁻¹) D.domain :=
    hu.neg.inv fun x hx ↦ (D.neg_u₀_pos_of_mem hx).ne'
  have hgrad : ContDiffOn ℝ ∞ (∇ D.u₀) D.domain :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen D.isOpen_domain (by simp))
  have hhess : ContDiffOn ℝ ∞ (fderiv ℝ (∇ D.u₀)) D.domain :=
    hgrad.fderiv_of_isOpen D.isOpen_domain (by simp)
  exact hinv.smul hhess

lemma contDiffOn_modelOpA : ContDiffOn ℝ ∞ (modelOpA D) D.domain := fun _ hx ↦
  ((contDiffOn_blaschkeMetric D).contDiffAt (D.isOpen_domain.mem_nhds hx)).inverse
    (isUnit_blaschkeMetric D hx) |>.contDiffWithinAt

lemma contDiffOn_modelOpB : ContDiffOn ℝ ∞ (modelOpB D) D.domain := by
  unfold modelOpB
  refine ContDiffOn.sum fun i _ ↦ ?_
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (modelOpA D)) D.domain :=
    (contDiffOn_modelOpA D).fderiv_of_isOpen D.isOpen_domain (by simp)
  exact (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const

private lemma isSymmetric_fderiv_of_isSymmetric {A : E → (E →L[ℝ] E)} {U : Set E}
    (hU : IsOpen U) (hA : ∀ x ∈ U, (A x).toLinearMap.IsSymmetric)
    {x : E} (hx : x ∈ U) (hAd : DifferentiableAt ℝ A x) (v : E) :
    (fderiv ℝ A x v).toLinearMap.IsSymmetric := by
  intro w₁ w₂
  change ⟪fderiv ℝ A x v w₁, w₂⟫_ℝ = ⟪w₁, fderiv ℝ A x v w₂⟫_ℝ
  have hd1 : HasFDerivAt (fun y ↦ ⟪w₂, A y w₁⟫_ℝ)
      ((innerSL ℝ w₂).comp ((ContinuousLinearMap.apply ℝ E w₁).comp (fderiv ℝ A x))) x :=
    (innerSL ℝ w₂).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ E w₁).hasFDerivAt.comp x hAd.hasFDerivAt)
  have hd2 : HasFDerivAt (fun y ↦ ⟪w₁, A y w₂⟫_ℝ)
      ((innerSL ℝ w₁).comp ((ContinuousLinearMap.apply ℝ E w₂).comp (fderiv ℝ A x))) x :=
    (innerSL ℝ w₁).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ E w₂).hasFDerivAt.comp x hAd.hasFDerivAt)
  have hev : (fun y ↦ ⟪w₂, A y w₁⟫_ℝ) =ᶠ[𝓝 x] fun y ↦ ⟪w₁, A y w₂⟫_ℝ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [real_inner_comm]
    exact hA y hy w₁ w₂
  have hfeq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hfeq
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply] at hv
  rw [real_inner_comm, hv]

private lemma basisFun_eq_single (i : Fin n) :
    EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.basisFun_apply, eq_comm]

lemma modelOp_eq_divMatrixGradient_sub {c : ℝ} {η : E → ℝ} {x : E}
    (hx : x ∈ D.domain) (hη : ContDiffAt ℝ 2 η x) :
    modelOp D c η x =
      PDE.divMatrixGradient (fun z ↦ coordMatrix (modelOpA D z)) η x - c * η x := by
  have hAd : DifferentiableAt ℝ (modelOpA D) x :=
    ((contDiffOn_modelOpA D).contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (∇ η) x := by
    have h1 : ContDiffAt ℝ 1 (∇ η) x :=
      (toDual ℝ E).symm.contDiff.contDiffAt.comp x (hη.fderiv_right (by norm_num))
    exact h1.differentiableAt one_ne_zero
  have hdiv : PDE.divMatrixGradient (fun z ↦ coordMatrix (modelOpA D z)) η x =
      LinearMap.trace ℝ E ((modelOpA D x ∘L fderiv ℝ (∇ η) x).toLinearMap) +
        ⟪modelOpB D x, ∇ η x⟫_ℝ := by
    rw [PDE.divMatrixGradient_def, trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace,
      modelOpB, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisFun_eq_single]
    set ei : E := EuclideanSpace.single i (1 : ℝ)
    have hflux : (fun y ↦ PDE.matrixBilinearForm (coordMatrix (modelOpA D y)) ei (∇ η y)) =
        fun y ↦ ⟪ei, modelOpA D y (∇ η y)⟫_ℝ := by
      funext y
      rw [PDE.matrixBilinearForm_apply, real_inner_comm]
      exact PaperLib.PDE.Schauder.operatorMatrix_mulVec_dotProduct (modelOpA D y) ei (∇ η y)
    rw [hflux]
    have hprod : DifferentiableAt ℝ (fun y ↦ modelOpA D y (∇ η y)) x := hAd.clm_apply hgd
    have hd_all : DifferentiableAt ℝ (fun y ↦ ⟪ei, modelOpA D y (∇ η y)⟫_ℝ) x :=
      (innerSL ℝ ei).differentiableAt.comp x hprod
    rw [hd_all.lineDeriv_eq_fderiv]
    have hf1 : fderiv ℝ (fun y ↦ ⟪ei, modelOpA D y (∇ η y)⟫_ℝ) x ei =
        ⟪fderiv ℝ (fun y ↦ modelOpA D y (∇ η y)) x ei, ei⟫_ℝ := by
      have hcomp := ((innerSL ℝ ei).hasFDerivAt.comp x hprod.hasFDerivAt).fderiv
      change fderiv ℝ (⇑(innerSL ℝ ei) ∘ fun y ↦ modelOpA D y (∇ η y)) x ei = _
      rw [hcomp, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [hf1, fderiv_clm_apply hAd hgd]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, inner_add_left, Matrix.diag_apply, coordMatrix_apply]
    have hsym := isSymmetric_fderiv_of_isSymmetric D.isOpen_domain
      (fun y hy ↦ isSymmetric_modelOpA D hy) hx hAd ei
    have hsym_eq : ⟪fderiv ℝ (modelOpA D) x ei (∇ η x), ei⟫_ℝ =
        ⟪fderiv ℝ (modelOpA D) x ei ei, ∇ η x⟫_ℝ := by
      have h := hsym ei (∇ η x)
      change ⟪fderiv ℝ (modelOpA D) x ei ei, ∇ η x⟫_ℝ =
        ⟪ei, fderiv ℝ (modelOpA D) x ei (∇ η x)⟫_ℝ at h
      rw [h, real_inner_comm]
    rw [hsym_eq, add_comm]
  rw [modelOp, hdiv]

end ModelOperatorDef

/-! ### Section 2: Chart pullback identities and uniform `C^{0,1/2}` bounds -/

section ModelChartBounds

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma chart_modelOpA_eq {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : D.chartMap x₀ y ∈ D.domain) :
    Ring.inverse (D.chartInvSqrt x₀) ∘L modelOpA D (D.chartMap x₀ y) ∘L
      Ring.inverse (D.chartInvSqrt x₀) = Ring.inverse (D.pulledBackMetric x₀ y) := by
  set S := D.chartInvSqrt x₀
  set Sinv := Ring.inverse S
  set G := D.blaschkeMetric (D.chartMap x₀ y)
  have hSU : IsUnit S := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  have hGU : IsUnit G := isUnit_blaschkeMetric D hy
  have hPU : IsUnit (D.pulledBackMetric x₀ y) := by
    change IsUnit (S ∘L G ∘L S)
    exact hSU.mul (hGU.mul hSU)
  have hprod : (S ∘L G ∘L S) ∘L (Sinv ∘L Ring.inverse G ∘L Sinv) =
      ContinuousLinearMap.id ℝ E := by
    calc (S ∘L G ∘L S) ∘L (Sinv ∘L Ring.inverse G ∘L Sinv)
        = S ∘L G ∘L (S ∘L Sinv) ∘L Ring.inverse G ∘L Sinv := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = S ∘L (G ∘L Ring.inverse G) ∘L Sinv := by
            rw [self_comp_ringInverse hSU, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = S ∘L Sinv := by
            rw [self_comp_ringInverse hGU, ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ E := self_comp_ringInverse hSU
  have hleft := ringInverse_comp_self hPU
  calc Sinv ∘L modelOpA D (D.chartMap x₀ y) ∘L Sinv
      = ContinuousLinearMap.id ℝ E ∘L (Sinv ∘L Ring.inverse G ∘L Sinv) := by
          rw [ContinuousLinearMap.id_comp]; rfl
    _ = (Ring.inverse (D.pulledBackMetric x₀ y) ∘L D.pulledBackMetric x₀ y) ∘L
          (Sinv ∘L Ring.inverse G ∘L Sinv) := by rw [hleft]
    _ = Ring.inverse (D.pulledBackMetric x₀ y) ∘L
          ((S ∘L G ∘L S) ∘L (Sinv ∘L Ring.inverse G ∘L Sinv)) := by
          simp only [ContinuousLinearMap.comp_assoc]; rfl
    _ = Ring.inverse (D.pulledBackMetric x₀ y) := by
          rw [hprod, ContinuousLinearMap.comp_id]

lemma chart_modelOpB_eq {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : D.chartMap x₀ y ∈ D.domain) :
    Ring.inverse (D.chartInvSqrt x₀) (modelOpB D (D.chartMap x₀ y)) =
      ∑ i : Fin n, fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
  set S := D.chartInvSqrt x₀
  set Sinv := Ring.inverse S
  set x := D.chartMap x₀ y
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hSU : IsUnit S := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  have hSinv_sym := isSymmetric_ringInverse hS hSU
  have hAd : DifferentiableAt ℝ (modelOpA D) x :=
    ((contDiffOn_modelOpA D).contDiffAt (D.isOpen_domain.mem_nhds hy)).differentiableAt (by simp)
  have hT_cont : ContinuousAt (D.chartMap x₀) y :=
    ((S.continuous.const_add x₀).continuousAt)
  have hev_Ac : (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) =ᶠ[𝓝 y]
      fun z ↦ Sinv ∘L modelOpA D (D.chartMap x₀ z) ∘L Sinv := by
    filter_upwards [hT_cont.preimage_mem_nhds (D.isOpen_domain.mem_nhds hy)] with z hz
    exact (chart_modelOpA_eq D hx₀ hz).symm
  have hAc_deriv : ∀ v : E,
      fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v =
        Sinv ∘L fderiv ℝ (modelOpA D) x (S v) ∘L Sinv := fun v ↦ by
    rw [hev_Ac.fderiv_eq]
    have hT_hd : HasFDerivAt (D.chartMap x₀) S y := by
      have h := (S.hasFDerivAt (x := y)).const_add x₀
      exact h
    have h1 : HasFDerivAt (modelOpA D ∘ D.chartMap x₀)
        (fderiv ℝ (modelOpA D) x ∘L S) y :=
      hAd.hasFDerivAt.comp y hT_hd
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E E E Sinv).comp
        ((ContinuousLinearMap.compL ℝ E E E).flip Sinv)
    have h2 : HasFDerivAt (L ∘ (modelOpA D ∘ D.chartMap x₀))
        (L.comp (fderiv ℝ (modelOpA D) x ∘L S)) y :=
      L.hasFDerivAt.comp y h1
    have h2' : (L ∘ (modelOpA D ∘ D.chartMap x₀)) =
        fun z ↦ Sinv ∘L modelOpA D (D.chartMap x₀ z) ∘L Sinv := rfl
    rw [← h2', h2.fderiv]
    rfl
  refine ext_inner_right ℝ fun w ↦ ?_
  have hsym_fderiv : ∀ u : E, (fderiv ℝ (modelOpA D) x u).toLinearMap.IsSymmetric :=
    isSymmetric_fderiv_of_isSymmetric D.isOpen_domain
      (fun z hz ↦ isSymmetric_modelOpA D hz) hy hAd
  -- Express both sides as traces of conjugate endomorphisms.
  let Ψ : E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E (Sinv w)).comp (fderiv ℝ (modelOpA D) x)
  have hΨ_apply : ∀ u : E, Ψ u = fderiv ℝ (modelOpA D) x u (Sinv w) := fun _ ↦ rfl
  have hlhs : ⟪Sinv (modelOpB D x), w⟫_ℝ = LinearMap.trace ℝ E Ψ.toLinearMap := by
    have hs1 : ⟪Sinv (modelOpB D x), w⟫_ℝ = ⟪modelOpB D x, Sinv w⟫_ℝ := hSinv_sym _ _
    rw [hs1, modelOpB, sum_inner, trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, coordMatrix_apply, hΨ_apply]
    have h := hsym_fderiv (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) (Sinv w)
    change ⟪fderiv ℝ (modelOpA D) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1),
        Sinv w⟫_ℝ =
      ⟪EuclideanSpace.single i 1,
        fderiv ℝ (modelOpA D) x (EuclideanSpace.single i 1) (Sinv w)⟫_ℝ at h
    rw [h, real_inner_comm]
  have hrhs : ⟪∑ i : Fin n, fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)), w⟫_ℝ =
      LinearMap.trace ℝ E ((Sinv ∘L Ψ ∘L S).toLinearMap) := by
    rw [sum_inner, trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, coordMatrix_apply, hAc_deriv, ContinuousLinearMap.comp_apply,
      hΨ_apply]
    have hsym_c : (Sinv ∘L fderiv ℝ (modelOpA D) x (S (EuclideanSpace.single i 1)) ∘L
        Sinv).toLinearMap.IsSymmetric :=
      isSymmetric_conj_symmetric hSinv_sym (hsym_fderiv _)
    have heq := hsym_c (EuclideanSpace.single i 1) w
    change ⟪Sinv (fderiv ℝ (modelOpA D) x _ (Sinv (EuclideanSpace.single i 1))), w⟫_ℝ =
      ⟪EuclideanSpace.single i 1, Sinv (fderiv ℝ (modelOpA D) x _ (Sinv w))⟫_ℝ at heq
    rw [heq, real_inner_comm]
  rw [hlhs, hrhs]
  exact (trace_conj_ringInverse hSU).symm

private lemma holderOnWith_half_of_lipschitzOnWith {F : Type*} [PseudoMetricSpace F]
    {g : E → F} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hg : LipschitzOnWith L.toNNReal g (closedBall (0 : E) r)) :
    HolderOnWith (L * (2 * r) ^ (1 / 2 : ℝ)).toNNReal weightedAlpha g (closedBall (0 : E) r) := by
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  have hdr : 0 ≤ (2 * r) ^ (1 / 2 : ℝ) := by positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  have h1 := hg.dist_le_mul y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hL] at h1
  have hd_le : dist y₁ y₂ ≤ 2 * r := calc
    dist y₁ y₂ ≤ dist y₁ 0 + dist 0 y₂ := dist_triangle _ _ _
    _ ≤ r + r := add_le_add (mem_closedBall.mp hy₁) (by rw [dist_comm]; exact mem_closedBall.mp hy₂)
    _ = 2 * r := by ring
  have hrpow : dist y₁ y₂ = dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' dist_nonneg (by norm_num)]; norm_num
  have hhalf : dist y₁ y₂ ^ (1 / 2 : ℝ) ≤ (2 * r) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hd_le (by norm_num)
  have hwa : (weightedAlpha : ℝ) = 1 / 2 := rfl
  calc dist (g y₁) (g y₂) ≤ L * dist y₁ y₂ := h1
    _ = L * (dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ)) := by rw [← hrpow]
    _ ≤ L * ((2 * r) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ)) := by gcongr
    _ = (L * (2 * r) ^ (1 / 2 : ℝ)) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by rw [hwa]; ring

private lemma norm_triple_comp_sub_le {A₁ A₂ D₁ D₂ : E →L[ℝ] E} {M_G L_A d : ℝ}
    (hMG : 0 ≤ M_G) (hLA : 0 ≤ L_A) (hd : 0 ≤ d)
    (hA1 : ‖A₁‖ ≤ 2) (hA2 : ‖A₂‖ ≤ 2) (hD1 : ‖D₁‖ ≤ M_G) (hD2 : ‖D₂‖ ≤ M_G)
    (hAd : ‖A₁ - A₂‖ ≤ L_A * d) (hDd : ‖D₁ - D₂‖ ≤ M_G * d) :
    ‖A₁ ∘L D₁ ∘L A₁ - A₂ ∘L D₂ ∘L A₂‖ ≤ (4 * M_G * L_A + 4 * M_G) * d := by
  have htel : A₁ ∘L D₁ ∘L A₁ - A₂ ∘L D₂ ∘L A₂ =
      (A₁ - A₂) ∘L (D₁ ∘L A₁) + A₂ ∘L (D₁ - D₂) ∘L A₁ + (A₂ ∘L D₂) ∘L (A₁ - A₂) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [htel]
  set X : E →L[ℝ] E := (A₁ - A₂) ∘L (D₁ ∘L A₁)
  set Y : E →L[ℝ] E := A₂ ∘L (D₁ - D₂) ∘L A₁
  set Z : E →L[ℝ] E := (A₂ ∘L D₂) ∘L (A₁ - A₂)
  have t1 : ‖X‖ ≤ (L_A * d) * (M_G * 2) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hAd ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hD1 hA1 (norm_nonneg _) hMG)) (norm_nonneg _) (mul_nonneg hLA hd))
  have t2 : ‖Y‖ ≤ 2 * ((M_G * d) * 2) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hDd hA1 (norm_nonneg _) (mul_nonneg hMG hd))) (norm_nonneg _) (by norm_num))
  have t3 : ‖Z‖ ≤ (2 * M_G) * (L_A * d) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hA2 hD2 (norm_nonneg _) (by norm_num))) hAd (norm_nonneg _)
        (mul_nonneg (by norm_num) hMG))
  have h123 : ‖X + Y + Z‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ :=
    (norm_add_le (X + Y) Z).trans (add_le_add (norm_add_le X Y) le_rfl)
  have hsum : ‖X‖ + ‖Y‖ + ‖Z‖ ≤ (4 * M_G * L_A + 4 * M_G) * d := by linarith
  exact h123.trans hsum

lemma exists_modelOp_chart_bounds {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) :
    ∃ (K_A M_b K_b : ℝ), 0 ≤ K_A ∧ 0 ≤ M_b ∧ 0 ≤ K_b ∧
      ∀ x₀ ∈ D.domain,
        let Sinv := Ring.inverse (D.chartInvSqrt x₀)
        let Ac : E → (E →L[ℝ] E) := fun y ↦ Sinv ∘L modelOpA D (D.chartMap x₀ y) ∘L Sinv
        let bc : E → E := fun y ↦ Sinv (modelOpB D (D.chartMap x₀ y))
        (∀ y ∈ closedBall (0 : E) r₀.val,
          (∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪Ac y w, w⟫_ℝ ∧ ⟪Ac y w, w⟫_ℝ ≤ 2 * ‖w‖ ^ 2) ∧
          ‖Ac y‖ ≤ 2 ∧ ‖bc y‖ ≤ M_b) ∧
        HolderOnWith K_A.toNNReal weightedAlpha Ac (closedBall (0 : E) r₀.val) ∧
        HolderOnWith K_b.toNNReal weightedAlpha bc (closedBall (0 : E) r₀.val) := by
  obtain ⟨M_G', hMG'⟩ := hr₀.metric_C2
  set M_G : ℝ := max M_G' 0
  have hMG_nn : 0 ≤ M_G := le_max_right _ _
  have hr₀_pos : 0 < r₀.val := r₀.pos
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  have hdr : 0 ≤ d_r := by positivity
  set L_A : ℝ := 4 * M_G
  set K_A : ℝ := L_A * d_r
  set M_b : ℝ := (n : ℝ) * (4 * M_G)
  set L_b : ℝ := (n : ℝ) * (16 * M_G ^ 2 + 4 * M_G)
  set K_b : ℝ := L_b * d_r
  refine ⟨K_A, M_b, K_b, by positivity, by positivity, by positivity, fun x₀ hx₀ ↦ ?_⟩
  dsimp only
  set Sinv := Ring.inverse (D.chartInvSqrt x₀)
  set Ac : E → (E →L[ℝ] E) := fun y ↦ Sinv ∘L modelOpA D (D.chartMap x₀ y) ∘L Sinv
  set bc : E → E := fun y ↦ Sinv (modelOpB D (D.chartMap x₀ y))
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hball_sub : ball (0 : E) (2 * r₀.val) ⊆ closedBall (0 : E) (2 * r₀.val) :=
    ball_subset_closedBall
  have h1_sub_ball : closedBall (0 : E) r₀.val ⊆ ball (0 : E) (2 * r₀.val) :=
    closedBall_subset_ball (by linarith [r₀.pos])
  have hP_cd : ContDiffOn ℝ ∞ (D.pulledBackMetric x₀) (ball (0 : E) (2 * r₀.val)) := by
    have hT : ContDiff ℝ ∞ (D.chartMap x₀) :=
      contDiff_const.add (D.chartInvSqrt x₀).contDiff
    have hcomp : ContDiffOn ℝ ∞ (fun y ↦ D.blaschkeMetric (D.chartMap x₀ y))
        (ball (0 : E) (2 * r₀.val)) :=
      (contDiffOn_blaschkeMetric D).comp hT.contDiffOn
        (fun y hy ↦ r₀.mapsTo x₀ hx₀ (hball_sub hy))
    let conjS : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E E E (D.chartInvSqrt x₀)).comp
        ((ContinuousLinearMap.compL ℝ E E E).flip (D.chartInvSqrt x₀))
    exact conjS.contDiff.comp_contDiffOn hcomp
  have hP_ell : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ ∧
        ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ ≤ 2 * ‖w‖ ^ 2 := hr₀.elliptic x₀ hx₀
  have hP_sym : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      (D.pulledBackMetric x₀ y).toLinearMap.IsSymmetric := fun y hy ↦
    isSymmetric_conj_symmetric
      (isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
        (D.posDef_blaschkeMetric hx₀))
      (D.isSymmetric_blaschkeMetric (r₀.mapsTo x₀ hx₀ hy))
  have hP_unit : ∀ y ∈ closedBall (0 : E) (2 * r₀.val), IsUnit (D.pulledBackMetric x₀ y) :=
    fun y hy ↦ isUnit_of_forall_inner_pos fun w hw ↦
      lt_of_lt_of_le (by positivity) ((hP_ell y hy w).1)
  have hAc_eq : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      Ac y = Ring.inverse (D.pulledBackMetric x₀ y) := fun y hy ↦
    chart_modelOpA_eq D hx₀ (r₀.mapsTo x₀ hx₀ hy)
  have hAc_ell : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪Ac y w, w⟫_ℝ ∧ ⟪Ac y w, w⟫_ℝ ≤ 2 * ‖w‖ ^ 2 := by
    intro y hy w
    rw [hAc_eq y hy]
    have hI_sym : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ ↦ rfl
    have hI_pos : ∀ v : E, v ≠ 0 → 0 < ⟪ContinuousLinearMap.id ℝ E v, v⟫_ℝ := fun v hv ↦ by
      simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hbd := (inner_ringInverse_bounds_of_equiv hI_sym hI_pos (hP_sym y hy)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2)
      (fun v ↦ by simpa [real_inner_self_eq_norm_sq] using hP_ell y hy v)).2 w
    have hIinv : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
      Ring.inverse_one (M₀ := E →L[ℝ] E)
    rw [hIinv, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hbd
    norm_num at hbd
    exact hbd
  have hAc_norm : ∀ y ∈ closedBall (0 : E) (2 * r₀.val), ‖Ac y‖ ≤ 2 := fun y hy ↦ by
    rw [hAc_eq y hy]
    have hsym_inv := isSymmetric_ringInverse (hP_sym y hy) (hP_unit y hy)
    exact norm_le_of_isSymmetric_of_inner_le hsym_inv (by norm_num) fun w ↦ by
      have h := hAc_ell y hy w
      rw [hAc_eq y hy] at h
      exact abs_le.mpr ⟨by linarith [sq_nonneg ‖w‖], h.2⟩
  have hG_bd : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      ‖fderiv ℝ (D.pulledBackMetric x₀) y‖ ≤ M_G ∧
        ‖iteratedFDeriv ℝ 2 (D.pulledBackMetric x₀) y‖ ≤ M_G := fun y hy ↦
    ⟨(hMG' x₀ hx₀ y hy).2.1.trans (le_max_left _ _),
      (hMG' x₀ hx₀ y hy).2.2.trans (le_max_left _ _)⟩
  -- Derivative formula `fderiv (fun z ↦ (P z)⁻¹) y v = -Ac y ∘L fderiv P y v ∘L Ac y`.
  have hPinv_cd : ContDiffOn ℝ ∞ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z))
      (ball (0 : E) (2 * r₀.val)) := fun y hy ↦
    ((hP_cd.contDiffAt (isOpen_ball.mem_nhds hy)).inverse
      (hP_unit y (hball_sub hy))).contDiffWithinAt
  have hPinv_fderiv : ∀ y ∈ ball (0 : E) (2 * r₀.val), ∀ v : E,
      fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v =
        -(Ac y ∘L fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ac y) := fun y hy v ↦ by
    have hPd : DifferentiableAt ℝ (D.pulledBackMetric x₀) y :=
      (hP_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have hId : DifferentiableAt ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y :=
      (hPinv_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have hprod_ev : (fun z ↦ D.pulledBackMetric x₀ z ∘L
        Ring.inverse (D.pulledBackMetric x₀ z)) =ᶠ[𝓝 y]
        fun _ ↦ ContinuousLinearMap.id ℝ E := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact self_comp_ringInverse (hP_unit z (hball_sub hz))
    have h0 := congrArg (fun L : E →L[ℝ] (E →L[ℝ] E) ↦ L v) hprod_ev.fderiv_eq
    have hcomp_deriv : fderiv ℝ (fun z ↦ D.pulledBackMetric x₀ z ∘L
        Ring.inverse (D.pulledBackMetric x₀ z)) y v =
        D.pulledBackMetric x₀ y ∘L
            fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v +
          fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ring.inverse (D.pulledBackMetric x₀ y) := by
      let B : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        ContinuousLinearMap.compL ℝ E E E
      have hB := (B.hasFDerivAt_of_bilinear hPd.hasFDerivAt hId.hasFDerivAt).fderiv
      have hv := congrArg (fun L : E →L[ℝ] (E →L[ℝ] E) ↦ L v) hB
      simpa [B] using hv
    rw [fderiv_const_apply] at h0
    have hadd : D.pulledBackMetric x₀ y ∘L
        fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v +
        fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ring.inverse (D.pulledBackMetric x₀ y) = 0 := by
      rw [hcomp_deriv] at h0
      exact h0
    have h1 : D.pulledBackMetric x₀ y ∘L
        fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v =
        -(fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ring.inverse (D.pulledBackMetric x₀ y)) :=
      eq_neg_of_add_eq_zero_left hadd
    calc fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v
        = (Ring.inverse (D.pulledBackMetric x₀ y) ∘L D.pulledBackMetric x₀ y) ∘L
            fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v := by
            rw [ringInverse_comp_self (hP_unit y (hball_sub hy)),
              ContinuousLinearMap.id_comp]
      _ = Ring.inverse (D.pulledBackMetric x₀ y) ∘L
            (D.pulledBackMetric x₀ y ∘L
              fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y v) := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = -(Ring.inverse (D.pulledBackMetric x₀ y) ∘L
            fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ring.inverse (D.pulledBackMetric x₀ y)) := by
            rw [h1, ContinuousLinearMap.comp_neg]
      _ = -(Ac y ∘L fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ac y) := by
            rw [hAc_eq y (hball_sub hy)]
  have hPinv_fderiv_norm : ∀ y ∈ ball (0 : E) (2 * r₀.val),
      ‖fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y‖ ≤ 4 * M_G := fun y hy ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hPinv_fderiv y hy v, norm_neg]
    calc ‖Ac y ∘L fderiv ℝ (D.pulledBackMetric x₀) y v ∘L Ac y‖
        ≤ ‖Ac y‖ * (‖fderiv ℝ (D.pulledBackMetric x₀) y v‖ * ‖Ac y‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * ((M_G * ‖v‖) * 2) := by
          gcongr
          · exact hAc_norm y (hball_sub hy)
          · exact (ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right (hG_bd y (hball_sub hy)).1 (norm_nonneg v))
          · exact hAc_norm y (hball_sub hy)
      _ = 4 * M_G * ‖v‖ := by ring
  -- Lipschitz bounds on `Ac` and `fderiv P` on `closedBall 0 r₀.val`.
  have hAc_lip : LipschitzOnWith L_A.toNNReal Ac (closedBall (0 : E) r₀.val) := by
    have hPinv_d : DifferentiableOn ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z))
        (ball (0 : E) (2 * r₀.val)) := hPinv_cd.differentiableOn (by simp)
    have hlip : LipschitzOnWith L_A.toNNReal (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z))
        (closedBall (0 : E) r₀.val) :=
      (convex_closedBall (0 : E) r₀.val).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (hPinv_d y (h1_sub_ball hy)).differentiableAt
          (isOpen_ball.mem_nhds (h1_sub_ball hy)))
        (fun y hy ↦ by
          change (‖fderiv ℝ (fun z ↦ Ring.inverse (D.pulledBackMetric x₀ z)) y‖₊ : ℝ≥0) ≤
            L_A.toNNReal
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
          exact hPinv_fderiv_norm y (h1_sub_ball hy))
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    rw [hAc_eq y₁ (hsub hy₁), hAc_eq y₂ (hsub hy₂)]
    exact hlip.dist_le_mul y₁ hy₁ y₂ hy₂
  have hAc_H : HolderOnWith K_A.toNNReal weightedAlpha Ac (closedBall (0 : E) r₀.val) :=
    holderOnWith_half_of_lipschitzOnWith hr₀_pos (by positivity) hAc_lip
  have hDP_lip : LipschitzOnWith M_G.toNNReal (fderiv ℝ (D.pulledBackMetric x₀))
      (closedBall (0 : E) r₀.val) := by
    have hDP_cd : ContDiffOn ℝ ∞ (fderiv ℝ (D.pulledBackMetric x₀))
        (ball (0 : E) (2 * r₀.val)) :=
      hP_cd.fderiv_of_isOpen isOpen_ball (by simp)
    have hDP_d : DifferentiableOn ℝ (fderiv ℝ (D.pulledBackMetric x₀))
        (ball (0 : E) (2 * r₀.val)) := hDP_cd.differentiableOn (by simp)
    exact (convex_closedBall (0 : E) r₀.val).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hDP_d y (h1_sub_ball hy)).differentiableAt
        (isOpen_ball.mem_nhds (h1_sub_ball hy)))
      (fun y hy ↦ by
        change (‖fderiv ℝ (fderiv ℝ (D.pulledBackMetric x₀)) y‖₊ : ℝ≥0) ≤ M_G.toNNReal
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMG_nn,
          ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hG_bd y (hsub hy)).2)
  -- Pointwise and Hölder bounds on `bc`.
  have hbc_eq : ∀ y ∈ closedBall (0 : E) r₀.val,
      bc y = ∑ i : Fin n, -(Ac y (fderiv ℝ (D.pulledBackMetric x₀) y
        (EuclideanSpace.single i (1 : ℝ)) (Ac y (EuclideanSpace.single i (1 : ℝ))))) := by
    intro y hy
    dsimp only [bc]
    rw [chart_modelOpB_eq D hx₀ (r₀.mapsTo x₀ hx₀ (hsub hy))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hPinv_fderiv y (h1_sub_ball hy)]; rfl
  have hbc_norm : ∀ y ∈ closedBall (0 : E) r₀.val, ‖bc y‖ ≤ M_b := fun y hy ↦ by
    rw [hbc_eq y hy]
    calc ‖∑ i : Fin n, -(Ac y (fderiv ℝ (D.pulledBackMetric x₀) y
            (EuclideanSpace.single i (1 : ℝ)) (Ac y (EuclideanSpace.single i (1 : ℝ)))))‖
        ≤ ∑ i : Fin n, ‖-(Ac y (fderiv ℝ (D.pulledBackMetric x₀) y
            (EuclideanSpace.single i (1 : ℝ)) (Ac y (EuclideanSpace.single i (1 : ℝ)))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (4 * M_G) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_neg]
          have hei : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by simp
          calc ‖Ac y (fderiv ℝ (D.pulledBackMetric x₀) y
                  (EuclideanSpace.single i (1 : ℝ)) (Ac y (EuclideanSpace.single i (1 : ℝ))))‖
              ≤ ‖Ac y‖ * ‖fderiv ℝ (D.pulledBackMetric x₀) y
                  (EuclideanSpace.single i (1 : ℝ)) (Ac y (EuclideanSpace.single i (1 : ℝ)))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖Ac y‖ * (‖fderiv ℝ (D.pulledBackMetric x₀) y
                  (EuclideanSpace.single i (1 : ℝ))‖ * ‖Ac y (EuclideanSpace.single i (1 : ℝ))‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ 2 * ((M_G * 1) * (2 * 1)) := by
                gcongr
                · exact hAc_norm y (hsub hy)
                · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                    rw [hei]; exact mul_le_mul_of_nonneg_right (hG_bd y (hsub hy)).1 zero_le_one)
                · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                    rw [hei]; exact mul_le_mul_of_nonneg_right (hAc_norm y (hsub hy)) zero_le_one)
            _ = 4 * M_G := by ring
      _ = M_b := by simp [M_b]
  have hbc_lip : LipschitzOnWith L_b.toNNReal bc (closedBall (0 : E) r₀.val) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, hbc_eq y₁ hy₁, hbc_eq y₂ hy₂,
      ← Finset.sum_sub_distrib]
    have hA_d : ‖Ac y₁ - Ac y₂‖ ≤ L_A * dist y₁ y₂ := by
      have h := hAc_lip.dist_le_mul y₁ hy₁ y₂ hy₂
      rwa [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at h
    have hG_d : ‖fderiv ℝ (D.pulledBackMetric x₀) y₁ - fderiv ℝ (D.pulledBackMetric x₀) y₂‖ ≤
        M_G * dist y₁ y₂ := by
      have h := hDP_lip.dist_le_mul y₁ hy₁ y₂ hy₂
      rwa [Real.coe_toNNReal _ hMG_nn, dist_eq_norm] at h
    calc ‖∑ i : Fin n, (-(Ac y₁ (fderiv ℝ (D.pulledBackMetric x₀) y₁
            (EuclideanSpace.single i 1) (Ac y₁ (EuclideanSpace.single i 1)))) -
            -(Ac y₂ (fderiv ℝ (D.pulledBackMetric x₀) y₂
              (EuclideanSpace.single i 1) (Ac y₂ (EuclideanSpace.single i 1)))))‖
        ≤ ∑ i : Fin n, ‖(Ac y₁ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₁
            (EuclideanSpace.single i 1) ∘L Ac y₁ -
            Ac y₂ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₂
            (EuclideanSpace.single i 1) ∘L Ac y₂) (EuclideanSpace.single i 1)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          simp only [sub_apply, ContinuousLinearMap.comp_apply]
          have hneg : ∀ u v : E, ‖-u - -v‖ = ‖u - v‖ := fun u v ↦ by
            rw [show -u - -v = -(u - v) by abel, norm_neg]
          exact (hneg _ _).le
      _ ≤ ∑ _i : Fin n, ((16 * M_G ^ 2 + 4 * M_G) * dist y₁ y₂) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set ei : E := EuclideanSpace.single i (1 : ℝ)
          have hei : ‖ei‖ = 1 := by simp [ei]
          have hD1 : ‖fderiv ℝ (D.pulledBackMetric x₀) y₁ ei‖ ≤ M_G := by
            have := ContinuousLinearMap.le_opNorm (fderiv ℝ (D.pulledBackMetric x₀) y₁) ei
            rw [hei, mul_one] at this; exact this.trans (hG_bd y₁ (hsub hy₁)).1
          have hD2 : ‖fderiv ℝ (D.pulledBackMetric x₀) y₂ ei‖ ≤ M_G := by
            have := ContinuousLinearMap.le_opNorm (fderiv ℝ (D.pulledBackMetric x₀) y₂) ei
            rw [hei, mul_one] at this; exact this.trans (hG_bd y₂ (hsub hy₂)).1
          have hD_d : ‖fderiv ℝ (D.pulledBackMetric x₀) y₁ ei -
              fderiv ℝ (D.pulledBackMetric x₀) y₂ ei‖ ≤ M_G * dist y₁ y₂ := by
            have h2 := ContinuousLinearMap.le_opNorm
              (fderiv ℝ (D.pulledBackMetric x₀) y₁ - fderiv ℝ (D.pulledBackMetric x₀) y₂) ei
            rw [hei, mul_one] at h2; exact h2.trans hG_d
          have hnorm_tel := norm_triple_comp_sub_le hMG_nn (by positivity : 0 ≤ L_A) dist_nonneg
            (hAc_norm y₁ (hsub hy₁)) (hAc_norm y₂ (hsub hy₂)) hD1 hD2 hA_d hD_d
          have hcoeff_eq : 4 * M_G * L_A + 4 * M_G = 16 * M_G ^ 2 + 4 * M_G := by
            dsimp only [L_A]; ring
          rw [hcoeff_eq] at hnorm_tel
          calc ‖(Ac y₁ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₁ ei ∘L Ac y₁ -
                  Ac y₂ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₂ ei ∘L Ac y₂) ei‖
              ≤ ‖Ac y₁ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₁ ei ∘L Ac y₁ -
                  Ac y₂ ∘L fderiv ℝ (D.pulledBackMetric x₀) y₂ ei ∘L Ac y₂‖ * ‖ei‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (16 * M_G ^ 2 + 4 * M_G) * dist y₁ y₂ := by rw [hei, mul_one]; exact hnorm_tel
      _ = L_b * dist y₁ y₂ := by simp [L_b, mul_assoc]
  have hbc_H : HolderOnWith K_b.toNNReal weightedAlpha bc (closedBall (0 : E) r₀.val) :=
    holderOnWith_half_of_lipschitzOnWith hr₀_pos (by positivity) hbc_lip
  exact ⟨fun y hy ↦ ⟨hAc_ell y (hsub hy), hAc_norm y (hsub hy), hbc_norm y hy⟩, hAc_H, hbc_H⟩

end ModelChartBounds

/-! ### Section 3: Smooth Dirichlet solution on compactly contained subdomains -/

section ModelDirichlet

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma aestronglyMeasurable_matrix_of_contDiffOn {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) :
    AEStronglyMeasurable a (volume.restrict (U : Set E)) :=
  (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (ha i j).continuousOn).aestronglyMeasurable (β := Fin n → Fin n → ℝ) U.isOpen.measurableSet

private lemma modelOpA_elliptic_on_compact (D : SmoothStrictlyConvexDomain n)
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (hK_sub : K ⊆ D.domain) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      PDE.UniformlyEllipticOn K (fun x ↦ coordMatrix (modelOpA D x)) lam Lam := by
  have hA_cont : ContinuousOn (modelOpA D) K := (contDiffOn_modelOpA D).continuousOn.mono hK_sub
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    exact PaperLib.PDE.Schauder.uniformlyEllipticOn_operatorMatrix zero_lt_one le_rfl
      fun x _ ↦ ⟨fun w ↦ by have h0 : w = 0 := Subsingleton.elim w 0; simp [h0],
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          have h0 : w = 0 := Subsingleton.elim w 0; simp [h0]⟩
  · have hS_ne : (sphere (0 : E) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ), ?_⟩
      simp
    have hq_cont : ContinuousOn (fun p : E × E ↦ ⟪modelOpA D p.1 p.2, p.2⟫_ℝ)
        (K ×ˢ sphere (0 : E) 1) :=
      ((hA_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply
        continuousOn_snd).inner continuousOn_snd
    obtain ⟨p_min, hp_min, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
      (hKne.prod hS_ne) hq_cont
    obtain ⟨p_max, hp_max, hmax⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMaxOn
      (hKne.prod hS_ne) hq_cont
    set lam : ℝ := ⟪modelOpA D p_min.1 p_min.2, p_min.2⟫_ℝ
    set Lam : ℝ := ⟪modelOpA D p_max.1 p_max.2, p_max.2⟫_ℝ
    have hlam : 0 < lam := posDef_modelOpA D (hK_sub hp_min.1) p_min.2 fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp hp_min.2; simp [h0] at this
    have hle : lam ≤ Lam := hmin hp_max
    have hquad : ∀ x ∈ K, ∀ w : E,
        lam * ‖w‖ ^ 2 ≤ ⟪modelOpA D x w, w⟫_ℝ ∧ ⟪modelOpA D x w, w⟫_ℝ ≤ Lam * ‖w‖ ^ 2 := by
      intro x hx w
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · set e := ‖w‖⁻¹ • w
        have he : e ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
        have hlo : lam ≤ ⟪modelOpA D x e, e⟫_ℝ := hmin (a := (x, e)) ⟨hx, he⟩
        have hhi : ⟪modelOpA D x e, e⟫_ℝ ≤ Lam := hmax (a := (x, e)) ⟨hx, he⟩
        have hsc : ⟪modelOpA D x e, e⟫_ℝ = ‖w‖⁻¹ ^ 2 * ⟪modelOpA D x w, w⟫_ℝ := by
          dsimp only [e]
          rw [map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hsc] at hlo hhi
        have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
        constructor
        · have h := mul_le_mul_of_nonneg_right hlo hsq.le; field_simp at h; linarith
        · have h := mul_le_mul_of_nonneg_right hhi hsq.le; field_simp at h; linarith
    refine ⟨lam, Lam, hlam, hle,
      PaperLib.PDE.Schauder.uniformlyEllipticOn_operatorMatrix hlam hle fun x hx ↦
        ⟨fun w ↦ (hquad x hx w).1,
          norm_le_of_isSymmetric_of_inner_le (isSymmetric_modelOpA D (hK_sub hx))
            (hlam.le.trans hle) fun w ↦
              abs_le.mpr ⟨by nlinarith [(hquad x hx w).1, sq_nonneg ‖w‖, hlam, hle],
                (hquad x hx w).2⟩⟩⟩

/-- One-sided weak maximum principle: `-div(a ∇z) + c z = g ≤ M` in `W^{1,2}_0(U)` implies
`z ≤ c⁻¹ M` a.e. -/
private lemma weak_upper_bound {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} {lam Lam c M : ℝ}
    (ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set E)))
    (hc : 0 < c) (hM : 0 ≤ M)
    {g : Lp ℝ 2 (volume.restrict (U : Set E))}
    (hg_le : ∀ᵐ x ∂volume.restrict (U : Set E), g x ≤ M)
    {z : W1p0 (volume : Measure E) U 2}
    (hz : PDE.IsWeakSolutionDirichlet a 0 (fun _ ↦ c) g z) :
    ∀ᵐ x ∂volume.restrict (U : Set E), W1p.value (z : W1p volume U 2) x ≤ c⁻¹ * M := by
  have hcoeff := PDE.memLp_energyIntegrand_of_bounds ha_ell.upper_nonneg ha_meas
    (b := 0) aestronglyMeasurable_const (c := fun _ ↦ c) aestronglyMeasurable_const
    (fun _x hx η ξ ↦ ha_ell.upper_bound hx η ξ) (beta := 0) (fun _ _ ↦ by simp)
    (gamma := c) (fun _ _ ↦ by rw [Real.norm_of_nonneg hc.le])
  obtain ⟨C_co, hC_co, hlower⟩ := ha_ell.isCoercive_energyFormH1L0_of_mass_lower_bound ha_meas
    (b := 0) aestronglyMeasurable_const (c := fun _ ↦ c) aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := c) (fun _ _ ↦ by rw [Real.norm_of_nonneg hc.le])
    (delta := c) (fun _ _ ↦ le_rfl)
    (by have := ha_ell.pos; nlinarith : (0 : ℝ) ^ 2 < 4 * lam * c) hcoeff
  have hlow' : ∀ w : W1p0 volume U 2,
      C_co * ‖w‖ ^ 2 ≤ PDE.energyFormH1 a 0 (fun _ ↦ c)
        (w : W1p volume U 2) (w : W1p volume U 2) := fun w ↦ by
    rw [sq, ← mul_assoc, ← PDE.energyFormH1L0_apply hcoeff]; exact hlower w
  let k : ℝ := c⁻¹ * M
  have hk : 0 ≤ k := by positivity
  have hck : c * k = M := mul_inv_cancel_left₀ hc.ne' M
  have h2_ne : (2 : ENNReal) ≠ ⊤ := by norm_num
  let w : W1p0 volume U 2 :=
    ⟨W1p.posPartAbove h2_ne hk (z : W1p volume U 2),
      W1p.posPartAbove_mem_w1p0Submodule h2_ne hk z.property⟩
  have hw_val := W1p.value_posPartAbove_ae h2_ne hk (z : W1p volume U 2)
  have hw_grad := W1p.gradient_posPartAbove_ae h2_ne hk (z : W1p volume U 2)
  have hint_ww := PDE.integrable_energyIntegrand_jetField hcoeff
    (w : W1p volume U 2) (w : W1p volume U 2)
  have hint_zw := PDE.integrable_energyIntegrand_jetField hcoeff
    (z : W1p volume U 2) (w : W1p volume U 2)
  have hint_gw : Integrable (fun x ↦ g x * W1p.value (w : W1p volume U 2) x)
      (volume.restrict (U : Set E)) :=
    (Lp.memLp g).integrable_mul (Lp.memLp (W1p.value (w : W1p volume U 2)))
  have hpt : ∀ᵐ x ∂volume.restrict (U : Set E),
      PDE.energyIntegrand (a x) ((0 : E → E) x) ((fun _ ↦ c) x)
        (PDE.jetField (w : W1p volume U 2) x) (PDE.jetField (w : W1p volume U 2) x) ≤
      PDE.energyIntegrand (a x) ((0 : E → E) x) ((fun _ ↦ c) x)
        (PDE.jetField (z : W1p volume U 2) x) (PDE.jetField (w : W1p volume U 2) x) -
        g x * W1p.value (w : W1p volume U 2) x := by
    filter_upwards [hw_val, hw_grad, hg_le] with x hv hg hgx
    dsimp only [w]
    by_cases hx : k < W1p.value (z : W1p volume U 2) x
    · rw [indicator_of_mem (s := {y | k < W1p.value (z : W1p volume U 2) y}) hx] at hg
      simp only [PDE.energyIntegrand_apply, PDE.jetField_apply, hv, hg,
        max_eq_left (sub_nonneg.mpr hx.le), PDE.massForm_apply, Pi.zero_apply,
        PDE.driftForm_apply, inner_zero_left]
      let t : ℝ := W1p.value (z : W1p volume U 2) x - k
      have ht : 0 ≤ t := sub_nonneg.mpr hx.le
      have hstep : c * t ≤ c * W1p.value (z : W1p volume U 2) x - g x := by
        dsimp only [t]; linarith
      have hquad : c * t * t ≤ c * W1p.value (z : W1p volume U 2) x * t - g x * t :=
        (mul_le_mul_of_nonneg_right hstep ht).trans_eq (sub_mul _ _ _)
      linarith [hquad]
    · rw [indicator_of_notMem (s := {y | k < W1p.value (z : W1p volume U 2) y}) hx] at hg
      simp only [PDE.energyIntegrand_apply, PDE.jetField_apply, hv, hg,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), PDE.matrixBilinearForm_apply,
        PDE.massForm_apply, PDE.driftForm_apply, Pi.zero_apply, inner_zero_left,
        WithLp.ofLp_zero, zero_dotProduct, mul_zero, add_zero, sub_zero, le_refl]
  have hdiff_le : PDE.energyFormH1 a 0 (fun _ ↦ c)
      (w : W1p volume U 2) (w : W1p volume U 2) ≤
      PDE.energyFormH1 a 0 (fun _ ↦ c) (z : W1p volume U 2) (w : W1p volume U 2) -
        ∫ x in (U : Set E), g x * W1p.value (w : W1p volume U 2) x := by
    rw [PDE.energyFormH1_def, PDE.energyFormH1_def]
    exact (integral_mono_ae hint_ww (hint_zw.sub hint_gw) hpt).trans_eq
      (integral_sub hint_zw hint_gw)
  have hzw_eq := (PDE.isWeakSolutionDirichlet_iff g z).mp hz w
  have hww_le : PDE.energyFormH1 a 0 (fun _ ↦ c)
      (w : W1p volume U 2) (w : W1p volume U 2) ≤ 0 := by
    rw [hzw_eq, sub_self] at hdiff_le; exact hdiff_le
  filter_upwards [hw_val, PDE.value_eq_zero_of_energyFormH1_self_nonpos hC_co hlow' hww_le]
    with x hx hz0
  rw [hz0] at hx; exact sub_nonpos.mp ((le_max_left _ _).trans hx.symm.le)

/-- Weak `L^∞` maximum principle for `-div(a ∇u) + c u = f` in `W^{1,2}_0(U)` when `|f| ≤ M`
and `c > 0`. -/
private lemma weak_linfty_bound {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} {lam Lam c M : ℝ}
    (ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set E)))
    (hc : 0 < c) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (volume.restrict (U : Set E))}
    (hf_bd : ∀ᵐ x ∂volume.restrict (U : Set E), |f x| ≤ M)
    {u : W1p0 (volume : Measure E) U 2}
    (hu : PDE.IsWeakSolutionDirichlet a 0 (fun _ ↦ c) f u) :
    ∀ᵐ x ∂volume.restrict (U : Set E), |W1p.value (u : W1p volume U 2) x| ≤ c⁻¹ * M := by
  have hu_le := weak_upper_bound ha_ell ha_meas hc hM
    (hf_bd.mono fun _ h ↦ (le_abs_self _).trans h) hu
  have hneg_sol : PDE.IsWeakSolutionDirichlet a 0 (fun _ ↦ c) (-f) (-u) := by
    rw [PDE.isWeakSolutionDirichlet_iff]
    intro v
    have hcoe : ((-u : W1p0 volume U 2) : W1p volume U 2) = -(u : W1p volume U 2) := rfl
    rw [hcoe, PDE.energyFormH1_neg_left, (PDE.isWeakSolutionDirichlet_iff f u).mp hu v,
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg f] with x hfx
    rw [hfx, Pi.neg_apply, neg_mul]
  have hneg_le := weak_upper_bound ha_ell ha_meas hc hM (by
    filter_upwards [hf_bd, Lp.coeFn_neg f] with x hfx hneg
    rw [hneg, Pi.neg_apply]; exact (neg_le_abs _).trans hfx) hneg_sol
  have hval_neg : ∀ᵐ x ∂volume.restrict (U : Set E),
      W1p.value ((-u : W1p0 volume U 2) : W1p volume U 2) x =
        -W1p.value (u : W1p volume U 2) x := by
    have hcoe : W1p.value ((-u : W1p0 volume U 2) : W1p volume U 2) =
        -W1p.value (u : W1p volume U 2) := by
      have hsub : ((-u : W1p0 volume U 2) : W1p volume U 2) = -(u : W1p volume U 2) := rfl
      rw [hsub, ← W1p.valueL_apply, ← W1p.valueL_apply, map_neg]
    rw [hcoe]; exact Lp.coeFn_neg _
  filter_upwards [hu_le, hneg_le, hval_neg] with x h1 h2 h3
  rw [h3] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

/-- Interior `C^∞` bootstrap for a weak solution `u ∈ H¹(U)` of `-div(a ∇u) + c u = -f` with
smooth uniformly elliptic matrix `a`, smooth `f`, and constant `c > 0`. -/
private lemma energyFormH1_add_mass {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} {lam Lam c : ℝ}
    (ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (u v : W1p volume U 2) :
    PDE.energyFormH1 a 0 (fun _ ↦ c) u v =
      PDE.energyFormH1 a 0 0 u v +
        ∫ x in (U : Set E), c * W1p.value u x * W1p.value v x := by
  have hcoeff0 : MemLp (fun x ↦ PDE.energyIntegrand (a x) (0 : E) (0 : ℝ)) ⊤
      (volume.restrict (U : Set E)) :=
    PDE.memLp_energyIntegrand_of_bounds ha_ell.upper_nonneg
      (aestronglyMeasurable_matrix_of_contDiffOn ha_smooth)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx η ξ ↦ ha_ell.upper_bound hx η ξ)
      (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
  have hi0 := PDE.integrable_energyIntegrand_jetField hcoeff0 u v
  have him : Integrable (fun x ↦ c * W1p.value u x * W1p.value v x)
      (volume.restrict (U : Set E)) := by
    simpa [mul_assoc] using
      ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))).const_mul c
  rw [PDE.energyFormH1_def, PDE.energyFormH1_def]
  simp only [Pi.zero_apply]
  rw [← integral_add hi0 him]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [PDE.energyIntegrand_apply, PDE.jetField_apply, PDE.massForm_apply,
    PDE.driftForm_apply, inner_zero_left]
  ring

private lemma exists_contDiffOn_ae_eq_of_weak_mass {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} {lam Lam c : ℝ}
    (ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {f : E → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {fL : Lp ℝ 2 (volume.restrict (U : Set E))}
    (hfL : (fL : E → ℝ) =ᵐ[volume.restrict (U : Set E)] fun x ↦ -f x)
    {u : W1p volume U 2}
    (hu : ∀ v : W1p0 volume U 2,
      PDE.energyFormH1 a 0 (fun _ ↦ c) u (v : W1p volume U 2) =
        ∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ W1p.value u =ᵐ[volume.restrict (U : Set E)] g := by
  -- Move the `c u` term to the right-hand side.
  have hu0 : ∀ v : W1p0 volume U 2,
      PDE.energyFormH1 a 0 0 u (v : W1p volume U 2) =
        ∫ x in (U : Set E), (-f x - c * W1p.value u x) * W1p.value (v : W1p volume U 2) x := by
    intro v
    have hsplit := energyFormH1_add_mass (c := c) ha_ell ha_smooth u (v : W1p volume U 2)
    have hfv : Integrable (fun x ↦ fL x * W1p.value (v : W1p volume U 2) x)
        (volume.restrict (U : Set E)) :=
      (Lp.memLp fL).integrable_mul (Lp.memLp (W1p.value (v : W1p volume U 2)))
    have hcv : Integrable (fun x ↦ c * W1p.value u x * W1p.value (v : W1p volume U 2) x)
        (volume.restrict (U : Set E)) := by
      simpa [mul_assoc] using
        ((Lp.memLp (W1p.value u)).integrable_mul
          (Lp.memLp (W1p.value (v : W1p volume U 2)))).const_mul c
    have hsub := hu v
    rw [hsplit] at hsub
    have h1 : PDE.energyFormH1 a 0 0 u (v : W1p volume U 2) =
        (∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x) -
          ∫ x in (U : Set E), c * W1p.value u x * W1p.value (v : W1p volume U 2) x := by
      linarith
    rw [h1, ← integral_sub hfv hcv]
    refine integral_congr_ae ?_
    filter_upwards [hfL] with x hfx
    rw [hfx]
    ring
  -- Local `C^∞` representative on a small ball around each `x₀ ∈ U`, then glue.
  refine exists_contDiffOn_ae_eq_of_locally fun x₀ hx₀ ↦ ?_
  obtain ⟨R', hR', hR'_sub⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  set R : ℝ := R' / 2
  have hR : 0 < R := half_pos hR'
  have hcb_sub : closedBall x₀ R ⊆ (U : Set E) :=
    (closedBall_subset_ball (half_lt_self hR')).trans hR'_sub
  let rad : ℕ → ℝ := fun m ↦ R * (1 / 2 + 1 / (2 * ((m : ℝ) + 1)))
  have hrad_pos : ∀ m, 0 < rad m := fun m ↦ by dsimp only [rad]; positivity
  have hrad_le : ∀ m, rad m ≤ R := fun m ↦ by
    dsimp only [rad]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  have hrad_lt : ∀ m, rad (m + 1) < rad m := fun m ↦ by
    dsimp only [rad]
    have h1 : 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1)) < 1 / (2 * ((m : ℝ) + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
    nlinarith
  let B : ℕ → Opens E := fun m ↦ ⟨ball x₀ (rad m), isOpen_ball⟩
  have hB_sub_cb : ∀ m, (B m : Set E) ⊆ closedBall x₀ R := fun m ↦
    (ball_subset_ball (hrad_le m)).trans ball_subset_closedBall
  have hB_le_U : ∀ m, B m ≤ U := fun m ↦
    SetLike.coe_subset_coe.mp ((hB_sub_cb m).trans hcb_sub)
  have hB_cl_sub : ∀ m, closure (B (m + 1) : Set E) ⊆ (B m : Set E) := fun m ↦
    (closure_ball_subset_closedBall).trans (closedBall_subset_ball (hrad_lt m))
  have hB_cl_cpt : ∀ m, IsCompact (closure (B m : Set E)) := fun m ↦
    (isCompact_closedBall x₀ (rad m)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  -- Inductively build `U_m ∈ W^{m,2}(B m)` agreeing with `W1p.value u`.
  have hwkp : ∀ m : ℕ, ∃ Um : Wkp volume (B m) 2 m,
      (Wkp.value m Um : E → ℝ) =ᵐ[volume.restrict (B m : Set E)] W1p.value u := by
    intro m
    induction m with
    | zero =>
      refine ⟨W1p.value (W1p.restrictL (hB_le_U 0) u), ?_⟩
      rw [Wkp.value_zero]
      exact W1p.value_restrictL_ae (hB_le_U 0) u
    | succ m ih =>
      obtain ⟨Um, hUm⟩ := ih
      obtain ⟨Fm, hFm⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
        (Omega := B m) m U.isOpen (hf_smooth.neg.of_le (by simp))
        (isCompact_closedBall x₀ R) (hB_sub_cb m) hcb_sub
      let Gm : Wkp volume (B m) 2 m := Fm + (-c) • Um
      have hGm : (Wkp.value m Gm : E → ℝ) =ᵐ[volume.restrict (B m : Set E)]
          fun x ↦ -f x - c * W1p.value u x := by
        have hval : Wkp.value m Gm = Wkp.value m Fm + (-c) • Wkp.value m Um := by
          dsimp only [Gm]
          rw [Wkp.value_add, Wkp.value_smul]
        rw [hval]
        filter_upwards [Lp.coeFn_add (Wkp.value m Fm) ((-c) • Wkp.value m Um),
          Lp.coeFn_smul (-c) (Wkp.value m Um), hFm, hUm] with x hadd hsm h1 h2
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
        ring
      have hBm_eq : ∀ v : W1p0 volume (B m) 2,
          PDE.energyFormH1 a 0 0 (W1p.restrictL (hB_le_U m) u) (v : W1p volume (B m) 2) =
            ∫ x in (B m : Set E), Wkp.value m Gm x * W1p.value (v : W1p volume (B m) 2) x := by
        intro v; rw [PDE.energyFormH1_restrictL_eq_setIntegral (hB_le_U m) hu0 v]
        refine integral_congr_ae ?_
        filter_upwards [hGm] with x hx; rw [hx]
      have ha_ell_m : PDE.UniformlyEllipticOn (B m : Set E) a lam Lam :=
        ha_ell.mono_set ((hB_sub_cb m).trans hcb_sub)
      have ha_sm_m : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (B m : Set E) := fun i j ↦
        (ha_smooth i j).mono ((hB_sub_cb m).trans hcb_sub)
      obtain ⟨V, hV⟩ := ha_ell_m.exists_value_eq_value_restrictL_of_contDiffOn ha_sm_m
        contDiffOn_const contDiffOn_const m hBm_eq (hB_cl_cpt (m + 1)) (hB_cl_sub m)
      refine ⟨Wkp.lowerOrder (m + 1) V, ?_⟩
      rw [← Wkp.value_succ, hV]
      have hstep : B (m + 1) ≤ B m :=
        SetLike.coe_subset_coe.mp (subset_closure.trans (hB_cl_sub m))
      exact (W1p.value_restrictL_ae hstep (W1p.restrictL (hB_le_U m) u)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hstep)
          (W1p.value_restrictL_ae (hB_le_U m) u))
  let Binf : Opens E := ⟨ball x₀ (R / 2), isOpen_ball⟩
  have hBinf_le : ∀ m, Binf ≤ B m := fun m ↦ by
    refine SetLike.coe_subset_coe.mp (ball_subset_ball ?_)
    dsimp only [rad]
    have hpos : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    nlinarith
  have hforall : ∀ m : ℕ, ∃ w : Wkp (volume : Measure E) Binf 2 m,
      (Wkp.value m w : E → ℝ) =ᵐ[volume.restrict (Binf : Set E)] W1p.value u := by
    intro m
    obtain ⟨Um, hUm⟩ := hwkp m
    refine ⟨Wkp.restrictL (hBinf_le m) m Um, ?_⟩
    exact (Wkp.value_restrictL_ae (hBinf_le m) m Um).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (hBinf_le m)) hUm)
  obtain ⟨g, hg_cd, hgu⟩ := exists_contDiffOn_ae_eq_of_forall_wkp hforall
  exact ⟨(Binf : Set E), isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg_cd, hgu⟩

private lemma contDiffOn_matrixBilinearForm_basis_grad {U : Opens E}
    {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U) (i : Fin n) :
    ContDiffOn ℝ 1
      (fun y ↦ PDE.matrixBilinearForm (a y) (EuclideanSpace.basisFun (Fin n) ℝ i) (∇ g y)) U := by
  have hg1 : ContDiffOn ℝ 1 (∇ g) U :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen U.isOpen (by norm_num))
  have heq : (fun y ↦ PDE.matrixBilinearForm (a y)
        (EuclideanSpace.basisFun (Fin n) ℝ i) (∇ g y)) =
      fun y ↦ ∑ k : Fin n, ∑ l : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ i).ofLp k * a y k l * (∇ g y).ofLp l := by
    funext y
    rw [PDE.matrixBilinearForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
  exact (contDiffOn_const.mul ((ha k l).of_le (by simp))).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn hg1)

/-- Variable-coefficient Green's identity for a `C^2` function against a compactly supported
smooth test function `φ ∈ 𝓓(U, ℝ)`. -/
private lemma integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient_var
    {U : Opens E} {a : E → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U) (φ : 𝓓(U, ℝ)) :
    ∫ x, PDE.matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (∇ g x) =
      -∫ x, φ x * PDE.divMatrixGradient a g x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let q : Fin n → E → ℝ := fun i y ↦ PDE.matrixBilinearForm (a y) (b i) (∇ g y)
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) U := contDiffOn_matrixBilinearForm_basis_grad ha hg
  have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (b i)) U volume := fun i ↦
    (((hq i).continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const).congr
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (U.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv)
      |>.locallyIntegrableOn U.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn volume U (q i)
      (fun x ↦ lineDeriv ℝ (q i) x (b i)) (b i) := fun i ↦
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn U.isOpen.measurableSet) (hqd i)
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (U.isOpen.mem_nhds hx)).lineDifferentiableAt.hasLineDerivAt)
  calc ∫ x, PDE.matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (∇ g x)
      = ∑ i, ∫ x, lineDeriv ℝ (φ : E → ℝ) x (b i) * q i x := by
        have hint : ∀ i, Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (b i) * q i x) volume :=
          fun i ↦ by
            simpa only [smul_eq_mul] using
              integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn
                φ (b i)
        rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hφd : ∀ v, lineDeriv ℝ (φ : E → ℝ) x v = fderiv ℝ (φ : E → ℝ) x v := fun v ↦
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        simpa only [hφd, ← inner_gradient_left] using
          (PDE.sum_inner_mul_matrixBilinearForm (A := a x)
            (∇ (φ : E → ℝ) x) (∇ g x)).symm
    _ = -∫ x, φ x * PDE.divMatrixGradient a g x := by
        simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
        rw [Finset.sum_neg_distrib,
          ← integral_finsetSum _ (fun i _ ↦ φ.integrable_smul (hqd i))]
        simp only [Finset.mul_sum, PDE.divMatrixGradient_def, b, q, smul_eq_mul]

/-- Pointwise PDE identification `-div(a ∇g) + c g = -f` (i.e. `div(a ∇g) - c g = f`) for a
`C²` representative `g` of a weak solution `u`. -/
private lemma divMatrixGradient_sub_eq_of_forall_energyFormH1
    {U : Opens E} {a : E → Matrix (Fin n) (Fin n) ℝ} {lam Lam c : ℝ}
    (ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    {f g : E → ℝ} (hf : ContinuousOn f U) (hg : ContDiffOn ℝ 2 g U)
    {fL : Lp ℝ 2 (volume.restrict (U : Set E))}
    (hfL : (fL : E → ℝ) =ᵐ[volume.restrict (U : Set E)] fun x ↦ -f x)
    {u : W1p volume U 2} (hug : W1p.value u =ᵐ[volume.restrict (U : Set E)] g)
    (hu : ∀ v : W1p0 volume U 2,
      PDE.energyFormH1 a 0 (fun _ ↦ c) u (v : W1p volume U 2) =
        ∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x) :
    ∀ x ∈ (U : Set E), PDE.divMatrixGradient a g x - c * g x = f x := by
  have hweak := (W1p.hasWeakFDerivOn u).congr_ae hug
  have hderiv := hweak.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (hg.of_le one_le_two))
  have hgrad : W1p.gradient u =ᵐ[volume.restrict (U : Set E)] ∇ g :=
    hderiv.mono fun _ hx ↦ innerSL_inj.mp hx
  have hD_cont : ContinuousOn (PDE.divMatrixGradient a g) U := by
    have hdiv_eq : PDE.divMatrixGradient a g = fun x ↦ ∑ i,
        lineDeriv ℝ (fun y ↦ PDE.matrixBilinearForm (a y)
          (EuclideanSpace.basisFun (Fin n) ℝ i) (∇ g y)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i) :=
      funext fun x ↦ PDE.divMatrixGradient_def a g x
    rw [hdiv_eq]
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hi := contDiffOn_matrixBilinearForm_basis_grad ha_smooth hg i
    exact ((hi.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const).congr
      fun x hx ↦ ((hi.differentiableOn one_ne_zero).differentiableAt
        (U.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv
  have hres_cont : ContinuousOn (fun x ↦ PDE.divMatrixGradient a g x - c * g x - f x) U :=
    (hD_cont.sub (continuousOn_const.mul hg.continuousOn)).sub hf
  have hDl : LocallyIntegrableOn (PDE.divMatrixGradient a g) U volume :=
    hD_cont.locallyIntegrableOn U.isOpen.measurableSet
  have hgl : LocallyIntegrableOn (fun x ↦ c * g x) U volume :=
    (continuousOn_const.mul hg.continuousOn).locallyIntegrableOn U.isOpen.measurableSet
  have hfl : LocallyIntegrableOn f U volume :=
    hf.locallyIntegrableOn U.isOpen.measurableSet
  have hzero : ∀ᵐ x ∂volume, x ∈ (U : Set E) →
      PDE.divMatrixGradient a g x - c * g x - f x = 0 := by
    refine U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hDl.sub hgl).sub hfl) fun φ hφ hφc hφs ↦ ?_
    let ψ : 𝓓(U, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    let v : W1p0 volume U 2 := ⟨W1p.ofTestFunctionₗ volume U 2 ψ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    have hv_eq := hu v
    have hsplit := energyFormH1_add_mass (c := c) ha_ell ha_smooth u (v : W1p volume U 2)
    -- Evaluate the principal term by variable-coefficient Green's identity.
    have hprinc : PDE.energyFormH1 a 0 0 u (v : W1p volume U 2) =
        -∫ x, ψ x * PDE.divMatrixGradient a g x := by
      rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
      calc ∫ x in (U : Set E), PDE.matrixBilinearForm (a x)
              (W1p.gradient (v : W1p volume U 2) x) (W1p.gradient u x)
          = ∫ x in (U : Set E), PDE.matrixBilinearForm (a x)
              (∇ (ψ : E → ℝ) x) (∇ g x) := by
              refine integral_congr_ae ?_
              filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ]
                with x hx hψx
              dsimp only [v]
              rw [W1p.gradient_ofTestFunctionₗ, hψx, hx]
        _ = ∫ x, PDE.matrixBilinearForm (a x) (∇ (ψ : E → ℝ) x) (∇ g x) :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                rw [gradient_of_notMem_tsupport (fun h ↦ hx (ψ.tsupport_subset h)),
                  map_zero, zero_apply]
        _ = -∫ x, ψ x * PDE.divMatrixGradient a g x :=
              integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient_var
                ha_smooth hg ψ
    -- Evaluate the mass and forcing integrals against `ψ`.
    have hmass : ∫ x in (U : Set E), c * W1p.value u x * W1p.value (v : W1p volume U 2) x =
        ∫ x, ψ x * (c * g x) := by
      calc ∫ x in (U : Set E), c * W1p.value u x * W1p.value (v : W1p volume U 2) x
          = ∫ x in (U : Set E), ψ x * (c * g x) := by
              refine integral_congr_ae ?_
              filter_upwards [hug, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ]
                with x hgx hψx
              dsimp only [v]
              rw [hψx, hgx]
              ring
        _ = ∫ x, ψ x * (c * g x) :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                simp [ψ.zero_on_compl hx]
    have hforce : ∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x =
        -(∫ x, ψ x * f x) := by
      calc ∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x
          = ∫ x in (U : Set E), -(ψ x * f x) := by
              refine integral_congr_ae ?_
              filter_upwards [hfL, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ]
                with x hfx hψx
              dsimp only [v]
              rw [hψx, hfx]
              ring
        _ = ∫ x, -(ψ x * f x) :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                simp [ψ.zero_on_compl hx]
        _ = -(∫ x, ψ x * f x) := integral_neg _
    rw [hsplit, hprinc, hmass, hforce] at hv_eq
    have hDi := ψ.integrable_smul hDl
    have hgi := ψ.integrable_smul hgl
    have hfi := ψ.integrable_smul hfl
    have hψcoe : (ψ : E → ℝ) = φ := TestFunction.coe_mk
    simp only [hψcoe, smul_eq_mul] at hDi hgi hfi hv_eq
    have hDgi : Integrable (fun x ↦ φ x * PDE.divMatrixGradient a g x - φ x * (c * g x)) volume :=
      hDi.sub hgi
    have hexp : (fun x ↦ φ x • (PDE.divMatrixGradient a g x - c * g x - f x)) =
        fun x ↦ (φ x * PDE.divMatrixGradient a g x - φ x * (c * g x)) - φ x * f x := by
      funext x; simp only [smul_eq_mul]; ring
    rw [hexp, integral_sub hDgi hfi, integral_sub hDi hgi]
    linarith
  have hae : (fun x ↦ PDE.divMatrixGradient a g x - c * g x - f x) =ᵐ[volume.restrict (U : Set E)]
      0 := (ae_restrict_iff' U.isOpen.measurableSet).mpr hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae U.isOpen hres_cont continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (hpoint hx)

/-- **Smooth Dirichlet solver on compactly contained subdomains.** For any open `U` with compact
closure inside `D.domain`, any `c > 0`, and any smooth `f` on `D.domain` bounded by `M ≥ 0` on
`U`, there is a smooth function `g` on `U` with `|g| ≤ c⁻¹ M` and `modelOp D c g = f` on `U`. -/
theorem exists_smooth_modelOp_solution_on_compact_sub
    (D : SmoothStrictlyConvexDomain n) (U : Opens E)
    (hU_cpt : IsCompact (closure (U : Set E))) (hU_sub : closure (U : Set E) ⊆ D.domain)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) {f : E → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f D.domain) (hf_bd : ∀ x ∈ (U : Set E), |f x| ≤ M) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ (∀ x ∈ (U : Set E), |g x| ≤ c⁻¹ * M) ∧
      ∀ x ∈ (U : Set E), modelOp D c g x = f x := by
  by_cases hU_emp : (U : Set E) = ∅
  · refine ⟨0, contDiffOn_const, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hU_emp] at hx; exact hx.elim
    · rw [hU_emp] at hx; exact hx.elim
  have hU_ne : (U : Set E).Nonempty := nonempty_iff_ne_empty.mpr hU_emp
  have hcl_ne : (closure (U : Set E)).Nonempty := hU_ne.mono subset_closure
  obtain ⟨lam, Lam, hlam, _, ha_ell_cl⟩ :=
    modelOpA_elliptic_on_compact D hU_cpt hcl_ne hU_sub
  set a : E → Matrix (Fin n) (Fin n) ℝ := fun x ↦ coordMatrix (modelOpA D x)
  have hU_dom : (U : Set E) ⊆ D.domain := subset_closure.trans hU_sub
  have ha_ell : PDE.UniformlyEllipticOn (U : Set E) a lam Lam := ha_ell_cl.mono_set subset_closure
  have ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U := fun i j ↦ by
    have heq : (fun x ↦ a x i j) = fun x ↦
        ⟪modelOpA D x (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      funext x
      simp [a, coordMatrix_apply]
    rw [heq]
    exact ContDiffOn.inner ℝ
      (((contDiffOn_modelOpA D).mono hU_dom).clm_apply contDiffOn_const) contDiffOn_const
  have ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set E)) :=
    aestronglyMeasurable_matrix_of_contDiffOn ha_smooth
  -- Package `-f` into `L²(U)` using compactness of `closure U`.
  have hf_memLp : MemLp (fun x ↦ -f x) 2 (volume.restrict (U : Set E)) :=
    (hf_smooth.neg.continuousOn.mono hU_sub).memLp_restrict_of_subset_isCompact
      hU_cpt U.isOpen.measurableSet subset_closure 2
  set fL : Lp ℝ 2 (volume.restrict (U : Set E)) := hf_memLp.toLp (fun x ↦ -f x)
  have hfL_ae : (fL : E → ℝ) =ᵐ[volume.restrict (U : Set E)] fun x ↦ -f x :=
    hf_memLp.coeFn_toLp
  have hfL_bd : ∀ᵐ x ∂volume.restrict (U : Set E), |fL x| ≤ M := by
    filter_upwards [hfL_ae, ae_restrict_mem U.isOpen.measurableSet] with x hfx hxU
    rw [hfx, abs_neg]
    exact hf_bd x hxU
  -- Solve the weak Dirichlet problem via Lax–Milgram.
  obtain ⟨u, hu, _⟩ := ha_ell.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
    (mu := volume) ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
    (b := 0) (beta := 0) (fun _ _ ↦ by simp)
    (c := fun _ ↦ c) (gamma := c) (fun _ _ ↦ by rw [Real.norm_of_nonneg hc.le])
    (delta := c) (fun _ _ ↦ le_rfl)
    (by nlinarith : (0 : ℝ) ^ 2 < 4 * lam * c) fL
  have hu_eq : ∀ v : W1p0 volume U 2,
      PDE.energyFormH1 a 0 (fun _ ↦ c) (u : W1p volume U 2) (v : W1p volume U 2) =
        ∫ x in (U : Set E), fL x * W1p.value (v : W1p volume U 2) x :=
    (PDE.isWeakSolutionDirichlet_iff fL u).mp hu
  have hu_bd := weak_linfty_bound ha_ell ha_meas hc hM hfL_bd hu
  obtain ⟨g, hg_cd, hug⟩ := exists_contDiffOn_ae_eq_of_weak_mass ha_ell ha_smooth
    (hf_smooth.mono hU_dom) hfL_ae hu_eq
  -- Upgrade a.e. `|g| ≤ c⁻¹ M` to everywhere on open `U` by continuity.
  have hg_bd : ∀ x ∈ (U : Set E), |g x| ≤ c⁻¹ * M := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hcont : ContinuousAt (fun y ↦ |g y|) x :=
      (hg_cd.continuousOn.continuousAt (U.isOpen.mem_nhds hx)).abs
    have hnhds : {y | c⁻¹ * M < |g y|} ∈ 𝓝 x :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (U.isOpen.mem_nhds hx) hnhds)
    have hae_g : ∀ᵐ y ∂volume.restrict (U : Set E), |g y| ≤ c⁻¹ * M := by
      filter_upwards [hu_bd, hug] with y h1 h2
      rwa [← h2]
    have hae_ball : ∀ᵐ y ∂volume.restrict (ball x r), |g y| ≤ c⁻¹ * M :=
      ae_restrict_of_ae_restrict_of_subset (hball.trans inter_subset_left) hae_g
    have hbad : ∀ᵐ y ∂volume.restrict (ball x r), c⁻¹ * M < |g y| :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ (hball hy).2
    have hfalse : ∀ᵐ _y ∂volume.restrict (ball x r), False := by
      filter_upwards [hae_ball, hbad] with y h1 h2
      linarith
    have hmeas0 : volume (ball x r) = 0 := by
      have h := ae_iff.mp hfalse
      simpa [Measure.restrict_apply_univ] using h
    exact (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne' hmeas0
  -- Identify pointwise PDE `modelOp D c g = f` on `U`.
  have hpde_div := divMatrixGradient_sub_eq_of_forall_energyFormH1 ha_ell ha_smooth
    (hf_smooth.continuousOn.mono hU_dom) (hg_cd.of_le (by simp)) hfL_ae hug hu_eq
  refine ⟨g, hg_cd, hg_bd, fun x hx ↦ ?_⟩
  rw [modelOp_eq_divMatrixGradient_sub D (hU_dom hx)
    ((hg_cd.of_le (by simp)).contDiffAt (U.isOpen.mem_nhds hx))]
  exact hpde_div x hx

end ModelDirichlet

/-! ### Section 4: Smooth bump mollification of `WeightedC0Alpha` -/

section WeightedMollification

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n) (r₀ : D.ChartRadius)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Standard bump mollification of `f : WeightedC0Alpha D r₀` at radius `ε > 0`. -/
def mollifyWeighted (f : WeightedC0Alpha D r₀) {ε : ℝ} (hε : 0 < ε) : E → ℝ :=
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℝ)

private lemma continuousAt_weightedC0Alpha (f : WeightedC0Alpha D r₀)
    {x : E} (hx : x ∈ D.domain) : ContinuousAt (f : E → ℝ) x := by
  set S := D.chartInvSqrt x
  set Sinv := Ring.inverse S
  have hSU : IsUnit S := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx))
  have hLS : ∀ v, Sinv (S v) = v := fun v ↦ by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (ringInverse_comp_self hSU) v
  have hRS : ∀ v, S (Sinv v) = v := fun v ↦ by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (self_comp_ringInverse hSU) v
  let e : E ≃L[ℝ] E :=
    { toFun := S, invFun := Sinv, map_add' := S.map_add, map_smul' := S.map_smul,
      left_inv := hLS, right_inv := hRS,
      continuous_toFun := S.continuous, continuous_invFun := Sinv.continuous }
  have hchart : ∀ y, D.chartMap x y = x + S y := fun _ ↦ rfl
  have hmem : D.chartMap x '' closedBall (0 : E) r₀.val ∈ 𝓝 x := by
    have hopen : IsOpen (D.chartMap x '' ball (0 : E) r₀.val) := by
      have himg : D.chartMap x '' ball (0 : E) r₀.val =
          (fun y ↦ x + y) '' (e '' ball (0 : E) r₀.val) := by
        ext z; simp only [mem_image, hchart]; exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨S y, ⟨y, hy, rfl⟩, hz⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, hz⟩⟩
      rw [himg]
      exact (isOpenMap_add_left x) _ (e.isOpenMap _ isOpen_ball)
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, mem_ball_self r₀.pos, D.chartMap_zero x⟩)
      (image_mono ball_subset_closedBall)
  let invChart : E → E := fun z ↦ Sinv (z - x)
  have hinv_left : ∀ y, invChart (D.chartMap x y) = y := fun y ↦ by
    simp only [invChart, hchart, add_sub_cancel_left, hLS]
  have hH : ContinuousOn (f ∘ D.chartMap x) (closedBall (0 : E) r₀.val) :=
    (f.holderOnWith_chart_norm hx).continuousOn weightedAlpha_pos
  have hcomp : ContinuousOn ((f ∘ D.chartMap x) ∘ invChart)
      (D.chartMap x '' closedBall (0 : E) r₀.val) :=
    hH.comp (Sinv.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (by rintro z ⟨y, hy, rfl⟩; rwa [hinv_left])
  have hEq : EqOn ((f ∘ D.chartMap x) ∘ invChart) (f : E → ℝ)
      (D.chartMap x '' closedBall (0 : E) r₀.val) := by
    rintro z ⟨y, _, rfl⟩
    simp only [Function.comp_apply, hinv_left]
  exact (hcomp.congr hEq.symm).continuousAt hmem

private lemma aestronglyMeasurable_weightedC0Alpha (f : WeightedC0Alpha D r₀) :
    AEStronglyMeasurable (f : E → ℝ) volume := by
  have hcont : ContinuousOn (f : E → ℝ) D.domain :=
    fun _ hx ↦ (continuousAt_weightedC0Alpha D r₀ f hx).continuousWithinAt
  have hind : (f : E → ℝ) = D.domain.indicator (f : E → ℝ) := by
    funext x
    by_cases hx : x ∈ D.domain
    · exact (indicator_of_mem hx _).symm
    · rw [indicator_of_notMem hx, f.zero_outside x hx]
  rw [hind, aestronglyMeasurable_indicator_iff D.isOpen_domain.measurableSet]
  exact hcont.aestronglyMeasurable D.isOpen_domain.measurableSet

private lemma locallyIntegrable_weightedC0Alpha (f : WeightedC0Alpha D r₀) :
    LocallyIntegrable (f : E → ℝ) volume := by
  have hmem : MemLp (f : E → ℝ) ⊤ volume :=
    memLp_top_of_bound (aestronglyMeasurable_weightedC0Alpha D r₀ f) ‖f‖
      (ae_of_all _ fun x ↦ f.abs_apply_le_norm x)
  exact hmem.locallyIntegrable le_top

lemma contDiff_mollifyWeighted (f : WeightedC0Alpha D r₀) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollifyWeighted D r₀ f hε) := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  unfold mollifyWeighted
  exact (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := (⊤ : ℕ∞)))
    (locallyIntegrable_weightedC0Alpha D r₀ f)

lemma abs_mollifyWeighted_le (f : WeightedC0Alpha D r₀) {ε : ℝ} (hε : 0 < ε) (x : E) :
    |mollifyWeighted D r₀ f hε x| ≤ ‖f‖ := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  unfold mollifyWeighted
  change |∫ t, φ.normed volume t * f (x - t)| ≤ ‖f‖
  have hint_norm : Integrable (fun t ↦ φ.normed volume t * ‖f‖) volume :=
    φ.integrable_normed.mul_const ‖f‖
  calc |∫ t, φ.normed volume t * f (x - t)|
      = ‖∫ t, φ.normed volume t * f (x - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, ‖φ.normed volume t * f (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, φ.normed volume t * ‖f‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_norm
          (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (f.abs_apply_le_norm (x - t)) (φ.nonneg_normed t)
    _ = (∫ t, φ.normed volume t) * ‖f‖ := integral_mul_const _ _
    _ = ‖f‖ := by rw [φ.integral_normed, one_mul]

lemma tendsto_mollifyWeighted (f : WeightedC0Alpha D r₀) {x : E} (hx : x ∈ D.domain)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ mollifyWeighted D r₀ f (hε k) x) atTop (𝓝 (f x)) := by
  have hcont : ContinuousAt (f : E → ℝ) x := continuousAt_weightedC0Alpha D r₀ f hx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim ρ hρ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hεk : ε k < ρ := by
    have h := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε k)] at h
    exact h
  let φ : ContDiffBump (0 : E) := ⟨ε k / 2, ε k, half_pos (hε k), half_lt_self (hε k)⟩
  have hdist : dist (mollifyWeighted D r₀ f (hε k) x) (f x) ≤ δ / 2 := by
    dsimp only [mollifyWeighted]
    exact φ.dist_normed_convolution_le (aestronglyMeasurable_weightedC0Alpha D r₀ f) fun y hy ↦
      (hball (lt_trans (mem_ball.mp hy) hεk)).le
  linarith

/-- On every Blaschke half-ball `closedBall 0 (r₀/2)`, the mollification `mollifyWeighted`
preserves the `C^{0,1/2}` seminorm bound `‖f‖` once `ε * ‖S₀⁻¹‖ ≤ r₀/2`. -/
lemma holderOnWith_mollifyWeighted_chart (f : WeightedC0Alpha D r₀)
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) {ε : ℝ} (hε : 0 < ε)
    (hε_small : ε * ‖Ring.inverse (D.chartInvSqrt x₀)‖ ≤ r₀.val / 2) :
    HolderOnWith ‖f‖.toNNReal weightedAlpha
      (fun y ↦ mollifyWeighted D r₀ f hε (D.chartMap x₀ y))
      (closedBall (0 : E) (r₀.val / 2)) := by
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ (norm_nonneg f), Real.dist_eq]
  set S := D.chartInvSqrt x₀
  set Sinv := Ring.inverse S
  have hSU : IsUnit S := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hint_prod : ∀ y : E, Integrable (fun z ↦ φ.normed volume z * f (D.chartMap x₀ y - z))
      volume := fun y ↦
    (φ.integrable_normed.mul_const ‖f‖).mono'
      ((φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.mul
        ((aestronglyMeasurable_weightedC0Alpha D r₀ f).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume (D.chartMap x₀ y)).quasiMeasurePreserving))
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed z)]
        exact mul_le_mul_of_nonneg_left (f.abs_apply_le_norm _) (φ.nonneg_normed z))
  have hsub_eq : mollifyWeighted D r₀ f hε (D.chartMap x₀ y₁) -
      mollifyWeighted D r₀ f hε (D.chartMap x₀ y₂) =
      ∫ z, φ.normed volume z *
        (f (D.chartMap x₀ y₁ - z) - f (D.chartMap x₀ y₂ - z)) := by
    unfold mollifyWeighted
    change (∫ z, φ.normed volume z * f (D.chartMap x₀ y₁ - z)) -
        (∫ z, φ.normed volume z * f (D.chartMap x₀ y₂ - z)) = _
    rw [← integral_sub (hint_prod y₁) (hint_prod y₂)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rw [hsub_eq]
  set C : ℝ := ‖f‖ * dist y₁ y₂ ^ (weightedAlpha : ℝ)
  have hint_rhs : Integrable (fun z ↦ φ.normed volume z * C) volume :=
    φ.integrable_normed.mul_const C
  have hchart : ∀ y, D.chartMap x₀ y = x₀ + S y := fun _ ↦ rfl
  calc |∫ z, φ.normed volume z * (f (D.chartMap x₀ y₁ - z) - f (D.chartMap x₀ y₂ - z))|
      = ‖∫ z, φ.normed volume z * (f (D.chartMap x₀ y₁ - z) - f (D.chartMap x₀ y₂ - z))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖φ.normed volume z * (f (D.chartMap x₀ y₁ - z) - f (D.chartMap x₀ y₂ - z))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, φ.normed volume z * C := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_rhs
          (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed z)]
        by_cases hz : z ∈ ball (0 : E) ε
        · have hz_norm : ‖z‖ < ε := by simpa [mem_ball, dist_zero_right] using hz
          have hSinv_z : ‖Sinv z‖ ≤ r₀.val / 2 := calc
            ‖Sinv z‖ ≤ ‖Sinv‖ * ‖z‖ := ContinuousLinearMap.le_opNorm Sinv z
            _ ≤ ‖Sinv‖ * ε := mul_le_mul_of_nonneg_left hz_norm.le (norm_nonneg Sinv)
            _ = ε * ‖Sinv‖ := mul_comm _ _
            _ ≤ r₀.val / 2 := hε_small
          set w₁ := y₁ - Sinv z; set w₂ := y₂ - Sinv z
          have hw₁ : w₁ ∈ closedBall (0 : E) r₀.val := by
            have h1 : ‖y₁‖ ≤ r₀.val / 2 := by simpa [mem_closedBall, dist_zero_right] using hy₁
            rw [mem_closedBall, dist_zero_right]; linarith [norm_sub_le y₁ (Sinv z)]
          have hw₂ : w₂ ∈ closedBall (0 : E) r₀.val := by
            have h2 : ‖y₂‖ ≤ r₀.val / 2 := by simpa [mem_closedBall, dist_zero_right] using hy₂
            rw [mem_closedBall, dist_zero_right]; linarith [norm_sub_le y₂ (Sinv z)]
          have hTw : ∀ y : E, D.chartMap x₀ (y - Sinv z) = D.chartMap x₀ y - z := fun y ↦ by
            have hmul : S (Sinv z) = z := by
              simpa [ContinuousLinearMap.comp_apply] using
                DFunLike.congr_fun (self_comp_ringInverse hSU) z
            simp only [hchart, map_sub, hmul]; abel
          have hH := (holderOnWith_iff_dist_le.mp (f.holderOnWith_chart_norm hx₀)) w₁ hw₁ w₂ hw₂
          dsimp only [Function.comp_apply, w₁, w₂] at hH
          rw [Real.coe_toNNReal _ (norm_nonneg f), Real.dist_eq, hTw y₁, hTw y₂,
            dist_sub_right] at hH
          exact mul_le_mul_of_nonneg_left hH (φ.nonneg_normed z)
        · have hφ0 : φ.normed volume z = 0 := by
            by_contra hne; have hmem : z ∈ Function.support (φ.normed volume) := hne
            rw [φ.support_normed_eq] at hmem; exact hz hmem
          simp [hφ0]
    _ = (∫ z, φ.normed volume z) * C := integral_mul_const _ _
    _ = C := by rw [φ.integral_normed, one_mul]
end WeightedMollification
end TauCeti
