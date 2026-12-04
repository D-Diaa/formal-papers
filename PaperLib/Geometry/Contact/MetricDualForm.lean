module

public import PaperLib.Geometry.Contact.CylindricalLift
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Metric-Dual One-Forms and Contact Equivalences for Euclidean and Cylindrical Fields

This module defines the metric-dual one-form $\alpha_m(x)(v) = \langle m(x), v \rangle$ associated
to a smooth vector field `m` on an open subset
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))` (`EuclideanSpace.metricDualOneFormOn`)
and globally on `EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.metricDualOneForm`), computes its
exterior derivative and volume wedge $\alpha_m \wedge d\alpha_m$ on the standard orthonormal
tangent frame, establishes the contact form equivalences for general and cylindrically lifted
vector fields, and proves the conformal pullback helicity determinant identity under standard Lean
axioms:

- `(metricDualOneFormOn U m hm).IsContactForm ↔ ∀ x ∈ U, ⟪m x, euclideanCurl m x⟫ ≠ 0`,
- `(metricDualOneForm m hm).IsContactForm ↔ ∀ x, ⟪m x, euclideanCurl m x⟫ ≠ 0`,
- `(metricDualOneFormOn U3 (cylindricalLift v) hlift).IsContactForm ↔`
  `∀ p ∈ U2, blochHelicity v p ≠ 0`,
- `⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap =`
  `lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫` under conformal pullback $\varphi^* \alpha_{m_1} =
  \lambda \alpha_{m_0}$.

## Main declarations

- `EuclideanSpace.metricDualOneFormOn`, `EuclideanSpace.metricDualOneForm`.
- `EuclideanSpace.standardTangentFrameOn`, `EuclideanSpace.standardTangentFrame`.
- `EuclideanSpace.mextDeriv_metricDualOneFormOn_apply`,
  `EuclideanSpace.wedge_mextDeriv_metricDualOneFormOn_apply`,
  `EuclideanSpace.wedge_mextDeriv_metricDualOneFormOn_standardTangentFrameOn`,
  `EuclideanSpace.mextDeriv_metricDualOneForm_apply`,
  `EuclideanSpace.wedge_mextDeriv_metricDualOneForm_apply`,
  `EuclideanSpace.wedge_mextDeriv_metricDualOneForm_standardTangentFrame`.
- `EuclideanSpace.isContactForm_metricDualOneFormOn_iff`,
  `EuclideanSpace.isContactForm_metricDualOneForm_iff`,
  `EuclideanSpace.isContactForm_metricDualOneFormOn_cylindricalLift_iff`.
- `EuclideanSpace.det_fderiv_mul_inner_curl_eq_of_conformal_pullback`,
  `EuclideanSpace.det_fderiv_mul_inner_curl_eq_of_smoothForm_pullback`.
-/

public section

noncomputable section

open Real Matrix WithLp TauCeti TauCeti.SmoothForm
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace EuclideanSpace

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_fin3_eq (u v : Euc3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private def dualOneFormCLM : Euc3 →L[ℝ] (Euc3 [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Euc3) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (innerSL ℝ)

private def flatMetricDualOneForm (m : Euc3 → Euc3) (x : Euc3) : Euc3 [⋀^Fin 1]→L[ℝ] ℝ :=
  dualOneFormCLM (m x)

@[simp]
private lemma flatMetricDualOneForm_apply (m : Euc3 → Euc3) (x v : Euc3) :
    flatMetricDualOneForm m x ![v] = ⟪m x, v⟫ := rfl

private lemma wedge_one_two_apply (α : Euc3 [⋀^Fin 1]→L[ℝ] ℝ) (β : Euc3 [⋀^Fin 2]→L[ℝ] ℝ)
    (v₀ v₁ v₂ : Euc3) :
    ContinuousAlternatingMap.wedge α β ![v₀, v₁, v₂] =
      α ![v₀] * β ![v₁, v₂] + α ![v₁] * β ![v₂, v₀] + α ![v₂] * β ![v₀, v₁] := by
  rw [ContinuousAlternatingMap.wedge_def]
  have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := 1)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    α β v₀ ![v₁, v₂]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
  rw [hcur, ContinuousAlternatingMap.pairedWedge_apply_zero_left,
    ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  have ha0 : (α.curryLeftTopological v₀) 0 = α ![v₀] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    congr 1
    ext i
    fin_cases i; rfl
  have hb12 : β ((![v₁, v₂] ∘ Fin.cast rfl) ∘ Fin.cast rfl) = β ![v₁, v₂] := rfl
  have hb02 : (β.curryLeftTopological v₀) ![v₂] = β ![v₀, v₂] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  have hb01 : (β.curryLeftTopological v₀) ![v₁] = β ![v₀, v₁] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  have halt : β ![v₀, v₂] = -β ![v₂, v₀] := by
    have hs := β.map_swap ![v₀, v₂] (by decide : (0 : Fin 2) ≠ 1)
    change β (![v₀, v₂] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2)) = -β ![v₀, v₂] at hs
    have hsw : ![v₀, v₂] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) = ![v₂, v₀] := by
      ext i
      fin_cases i <;> rfl
    rw [hsw] at hs
    linarith
  rw [ha0, hb12, hb02, hb01, halt]
  ring

private lemma wedgePow_one_eq_two
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (η : ContinuousAlternatingMap ℝ F ℝ (Fin 2)) :
    η.wedgePow 1 = η := by
  ext v
  rw [ContinuousAlternatingMap.wedgePow_succ,
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
    one_mul]
  rfl

private def tangentOpenToEuc3 {U : TopologicalSpace.Opens Euc3} (x : U) :
    TangentSpace 𝓘(ℝ, Euc3) x ≃L[ℝ] Euc3 :=
  (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3))

@[simp]
private lemma tangentOpenToEuc3_apply {U : TopologicalSpace.Opens Euc3} (x : U)
    (v : TangentSpace 𝓘(ℝ, Euc3) x) :
    tangentOpenToEuc3 x v = v := by
  rw [tangentOpenToEuc3, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
    Manifold.tangentSpaceOpenEquiv_apply]

private def metricDualRoughOneFormOn (U : TopologicalSpace.Opens Euc3) (m : Euc3 → Euc3) :
    RoughForm 𝓘(ℝ, Euc3) U ℝ 1 :=
  fun x ↦ (flatMetricDualOneForm m x).compContinuousLinearMap
    (tangentOpenToEuc3 x).toContinuousLinearMap

private lemma inChartAt_metricDualRoughOneFormOn (U : TopologicalSpace.Opens Euc3)
    (m : Euc3 → Euc3) (x : U) {z : Euc3}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Euc3) x).target) :
    (metricDualRoughOneFormOn U m).inChartAt x z = flatMetricDualOneForm m z := by
  have hval : ∀ y : U, extChartAt 𝓘(ℝ, Euc3) x y = (y : Euc3) := fun y ↦ by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
  have hsymm_val : ((extChartAt 𝓘(ℝ, Euc3) x).symm z : Euc3) = z := by
    rw [← hval ((extChartAt 𝓘(ℝ, Euc3) x).symm z), (extChartAt 𝓘(ℝ, Euc3) x).right_inv hz]
  have hopen : IsOpen (extChartAt 𝓘(ℝ, Euc3) x).target :=
    (chartAt Euc3 x).isOpen_extend_target
  have hev : (Subtype.val : U → Euc3) ∘ (extChartAt 𝓘(ℝ, Euc3) x).symm =ᶠ[𝓝 z] id := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    change ((extChartAt 𝓘(ℝ, Euc3) x).symm y : Euc3) = y
    rw [← hval ((extChartAt 𝓘(ℝ, Euc3) x).symm y), (extChartAt 𝓘(ℝ, Euc3) x).right_inv hy]
  have hmdiff : MDifferentiableWithinAt 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3)
      (extChartAt 𝓘(ℝ, Euc3) x).symm (Set.range 𝓘(ℝ, Euc3)) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have hcomp_deriv :
      mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3)
        ((Subtype.val : U → Euc3) ∘ (extChartAt 𝓘(ℝ, Euc3) x).symm)
        (Set.range 𝓘(ℝ, Euc3)) z =
        ContinuousLinearMap.id ℝ Euc3 :=
    ((hasMFDerivWithinAt_id (I := 𝓘(ℝ, Euc3)) (Set.range 𝓘(ℝ, Euc3)) z).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hsymm_val).mfderivWithin
      (𝓘(ℝ, Euc3).uniqueMDiffOn _ (Set.mem_range_self _))
  have hchain :
      mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3)
        ((Subtype.val : U → Euc3) ∘ (extChartAt 𝓘(ℝ, Euc3) x).symm)
        (Set.range 𝓘(ℝ, Euc3)) z =
        (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (Subtype.val : U → Euc3)
          ((extChartAt 𝓘(ℝ, Euc3) x).symm z)).comp
          (mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3)
            (extChartAt 𝓘(ℝ, Euc3) x).symm (Set.range 𝓘(ℝ, Euc3)) z) := by
    have hsub := ((contMDiff_subtype_val (I := 𝓘(ℝ, Euc3))).mdifferentiableAt one_ne_zero
      (x := (extChartAt 𝓘(ℝ, Euc3) x).symm z)).mdifferentiableWithinAt (s := Set.univ)
    have hc := mfderivWithin_comp z hsub hmdiff (fun _ _ ↦ Set.mem_univ _)
      (𝓘(ℝ, Euc3).uniqueMDiffOn _ (Set.mem_range_self _))
    rwa [mfderivWithin_univ] at hc
  ext v
  rw [RoughForm.inChartAt_apply]
  simp only [metricDualRoughOneFormOn, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hsymm_val]
  have hv0 : ∀ i : Fin 1, tangentOpenToEuc3 ((extChartAt 𝓘(ℝ, Euc3) x).symm z)
      (mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (extChartAt 𝓘(ℝ, Euc3) x).symm
        (Set.range 𝓘(ℝ, Euc3)) z (v i)) = v i := fun i ↦ by
    have h1 := DFunLike.congr_fun (hchain.symm.trans hcomp_deriv) (v i)
    have h2 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (((extChartAt 𝓘(ℝ, Euc3) x).symm z : U) : Euc3)) h1
    simp only [tangentOpenToEuc3, ContinuousLinearEquiv.trans_apply] at h2 ⊢
    rw [Manifold.mfderiv_subtype_val] at h2
    exact h2
  have hv_eq : (fun i ↦ tangentOpenToEuc3 ((extChartAt 𝓘(ℝ, Euc3) x).symm z)
      (mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (extChartAt 𝓘(ℝ, Euc3) x).symm
        (Set.range 𝓘(ℝ, Euc3)) z (v i))) = v := funext hv0
  change flatMetricDualOneForm m z
      (fun i ↦ tangentOpenToEuc3 ((extChartAt 𝓘(ℝ, Euc3) x).symm z)
        (mfderivWithin 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (extChartAt 𝓘(ℝ, Euc3) x).symm
          (Set.range 𝓘(ℝ, Euc3)) z (v i))) =
    flatMetricDualOneForm m z v
  rw [hv_eq]

private lemma isSmoothForm_metricDualRoughOneFormOn
    (U : TopologicalSpace.Opens Euc3) (m : Euc3 → Euc3) (hm : ContDiffOn ℝ ∞ m U) :
    IsSmoothForm 𝓘(ℝ, Euc3) ∞ (metricDualRoughOneFormOn U m) := by
  rw [isSmoothForm_def]
  intro x
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hflat : ContDiffAt ℝ ∞ (flatMetricDualOneForm m) (x : Euc3) :=
    dualOneFormCLM.contDiff.contDiffAt.comp (x : Euc3)
      (hm.contDiffAt (U.isOpen.mem_nhds x.2))
  have hx_eq : extChartAt 𝓘(ℝ, Euc3) x x = (x : Euc3) := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
  have hev : (metricDualRoughOneFormOn U m).inChartAt x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Euc3) x x)]
      flatMetricDualOneForm m := by
    have hopen : IsOpen (extChartAt 𝓘(ℝ, Euc3) x).target :=
      (chartAt Euc3 x).isOpen_extend_target
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target x)] with z hz
    exact inChartAt_metricDualRoughOneFormOn U m x hz
  rw [hx_eq] at hev ⊢
  exact (hflat.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The metric-dual one-form $\alpha_m(x)(v) = \langle m(x), v \rangle$ associated to a smooth
vector field `m` on an open subset `U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))`. -/
def metricDualOneFormOn (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U ℝ 1 :=
  ⟨metricDualRoughOneFormOn U m,
    (isSmoothForm_metricDualRoughOneFormOn U m hm).mem_smoothBundleForms⟩

/-- Evaluating `metricDualOneFormOn U m hm` on a tangent vector `v` at `x : U` gives
`⟪m x, v⟫`. -/
@[simp]
theorem metricDualOneFormOn_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (metricDualOneFormOn U m hm).1 x ![v] = ⟪m x, v⟫ := by
  change flatMetricDualOneForm m x (tangentOpenToEuc3 x ∘ ![v]) = ⟪m x, v⟫
  have hcomp : (tangentOpenToEuc3 x ∘ ![v]) = ![tangentOpenToEuc3 x v] := by
    ext i
    fin_cases i; rfl
  rw [hcomp, flatMetricDualOneForm_apply, tangentOpenToEuc3_apply]

/-- The standard orthonormal tangent frame at `x : U` on an open subset
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))`. -/
def standardTangentFrameOn (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (x : U) (i : Fin 3) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  (tangentOpenToEuc3 x).symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Definitional unfolding of `EuclideanSpace.standardTangentFrameOn` via the canonical open
tangent equivalence and `NormedSpace.fromTangentSpace`. -/
theorem standardTangentFrameOn_def
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (x : U) (i : Fin 3) :
    standardTangentFrameOn U x i =
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))).symm
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by rfl

/-- Coercing `standardTangentFrameOn U x i` to `EuclideanSpace ℝ (Fin 3)` recovers the `i`-th
standard orthonormal basis vector. -/
@[simp]
theorem standardTangentFrameOn_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (x : U) (i : Fin 3) :
    (standardTangentFrameOn U x i : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.basisFun (Fin 3) ℝ i := by
  have h := (tangentOpenToEuc3 x).apply_symm_apply (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [tangentOpenToEuc3_apply] at h
  exact h

private def standardTangentBasisOn (U : TopologicalSpace.Opens Euc3) (x : U) :
    Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Euc3) x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (tangentOpenToEuc3 x).symm.toLinearEquiv

private lemma coe_standardTangentBasisOn (U : TopologicalSpace.Opens Euc3) (x : U) :
    ⇑(standardTangentBasisOn U x) = standardTangentFrameOn U x := rfl

private lemma extDeriv_flatMetricDualOneForm
    {m : Euc3 → Euc3} {x : Euc3} (hm : DifferentiableAt ℝ m x) (v w : Euc3) :
    extDeriv (flatMetricDualOneForm m) x ![v, w] =
      ⟪EuclideanSpace.euclideanCurl m x, v.cross w⟫ := by
  have hflat : DifferentiableAt ℝ (flatMetricDualOneForm m) x :=
    dualOneFormCLM.differentiableAt.comp x hm
  have hdir : ∀ u a : Euc3,
      fderiv ℝ (fun y ↦ flatMetricDualOneForm m y (fun _ ↦ u)) x a =
        ⟪fderiv ℝ m x a, u⟫ := by
    intro u a
    have heq : (fun y ↦ flatMetricDualOneForm m y (fun _ ↦ u)) = ((innerSL ℝ).flip u) ∘ m := rfl
    rw [heq, (((innerSL ℝ).flip u).hasFDerivAt.comp x hm.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hflat v w, hdir, hdir,
    EuclideanSpace.inner_euclideanCurl_cross]

/-- Evaluating the exterior derivative of `metricDualOneFormOn U m hm` on two tangent vectors
`v, w` at `x : U` yields `⟪euclideanCurl m x, v.cross w⟫`. -/
@[simp]
theorem mextDeriv_metricDualOneFormOn_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) (x : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    mextDeriv (metricDualOneFormOn U m hm).1 x ![v, w] =
      ⟪EuclideanSpace.euclideanCurl m x,
        EuclideanSpace.cross
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x v))
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x w))⟫ := by
  have hsmooth : IsSmoothForm 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm).1 :=
    (metricDualOneFormOn U m hm).isSmoothForm.of_le (by simp)
  have hopen : IsOpen (extChartAt 𝓘(ℝ, Euc3) x).target :=
    (chartAt Euc3 x).isOpen_extend_target
  have hint : extChartAt 𝓘(ℝ, Euc3) x x ∈ interior (extChartAt 𝓘(ℝ, Euc3) x).target := by
    rw [hopen.interior_eq]
    exact mem_extChartAt_target x
  have hchart := hsmooth.inChartAt_mextDeriv_eq_extDeriv x hint
  have hself : (mextDeriv (metricDualOneFormOn U m hm).1).inChartAt x
      (extChartAt 𝓘(ℝ, Euc3) x x) =
      mextDeriv (metricDualOneFormOn U m hm).1 x := by
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
      RoughForm.inChartAt_extChartAt_self (mextDeriv (metricDualOneFormOn U m hm).1) x
  have hx_eq : extChartAt 𝓘(ℝ, Euc3) x x = (x : Euc3) := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
  have hev : RoughForm.inChartAt (metricDualOneFormOn U m hm).1 x =ᶠ[𝓝 (x : Euc3)]
      flatMetricDualOneForm m := by
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target x)] with z hz
    exact inChartAt_metricDualRoughOneFormOn U m x hz
  have hm_diff : DifferentiableAt ℝ m (x : Euc3) :=
    (hm.differentiableOn (by simp) (x : Euc3) x.2).differentiableAt (U.isOpen.mem_nhds x.2)
  rw [← hself, hchart, hx_eq, hev.extDeriv_eq]
  have hrhs :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3)
        (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x v)).cross
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3)
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x w)) =
        (v : Euc3).cross (w : Euc3) := by
    rw [← ContinuousLinearEquiv.trans_apply, ← ContinuousLinearEquiv.trans_apply]
    change (tangentOpenToEuc3 x v).cross (tangentOpenToEuc3 x w) = (v : Euc3).cross (w : Euc3)
    rw [tangentOpenToEuc3_apply, tangentOpenToEuc3_apply]
  rw [hrhs]
  exact extDeriv_flatMetricDualOneForm hm_diff v w

private lemma wedge_metricDual_helper (m c u₀ u₁ u₂ : Euc3)
    (α₀ : Euc3 [⋀^Fin 1]→L[ℝ] ℝ) (β₀ : Euc3 [⋀^Fin 2]→L[ℝ] ℝ)
    (hα : ∀ u : Euc3, α₀ ![u] = ⟪m, u⟫)
    (hβ : ∀ u w : Euc3, β₀ ![u, w] = ⟪c, u.cross w⟫) :
    ContinuousAlternatingMap.wedge α₀ β₀ ![u₀, u₁, u₂] =
      ⟪m, c⟫ * EuclideanSpace.tripleProd u₀ u₁ u₂ := by
  rw [wedge_one_two_apply, hα u₀, hα u₁, hα u₂, hβ u₁ u₂, hβ u₂ u₀, hβ u₀ u₁]
  simp only [EuclideanSpace.inner_fin3_eq, EuclideanSpace.tripleProd_def,
    EuclideanSpace.cross_apply_zero, EuclideanSpace.cross_apply_one,
    EuclideanSpace.cross_apply_two]
  ring

/-- Evaluating `(α ∧ dα).1 x` on three tangent vectors `v₀, v₁, v₂` at `x : U` equals
`⟪m x, euclideanCurl m x⟫ * tripleProd v₀ v₁ v₂`. -/
theorem wedge_mextDeriv_metricDualOneFormOn_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) (x : U)
    (v₀ v₁ v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (wedge (metricDualOneFormOn U m hm)
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
        (metricDualOneFormOn U m hm))).1 x ![v₀, v₁, v₂] =
      ⟪m x, EuclideanSpace.euclideanCurl m x⟫ *
        EuclideanSpace.tripleProd
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x v₀))
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x v₁))
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x v₂)) := by
  let αU : TangentSpace 𝓘(ℝ, Euc3) x [⋀^Fin 1]→L[ℝ] ℝ := (metricDualOneFormOn U m hm).1 x
  let βU : TangentSpace 𝓘(ℝ, Euc3) x [⋀^Fin 2]→L[ℝ] ℝ :=
    (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm)).1 x
  let α₀ : Euc3 [⋀^Fin 1]→L[ℝ] ℝ := αU.compContinuousLinearMap (tangentOpenToEuc3 x).symm
  let β₀ : Euc3 [⋀^Fin 2]→L[ℝ] ℝ := βU.compContinuousLinearMap (tangentOpenToEuc3 x).symm
  have hcomp :
      (wedge (metricDualOneFormOn U m hm)
        (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm))).1 x ![v₀, v₁, v₂] =
        ContinuousAlternatingMap.wedge α₀ β₀
          ![tangentOpenToEuc3 x v₀, tangentOpenToEuc3 x v₁, tangentOpenToEuc3 x v₂] := by
    rw [coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.wedge_def]
    change ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ αU βU ![v₀, v₁, v₂] =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (αU.compContinuousLinearMap (tangentOpenToEuc3 x).symm.toContinuousLinearMap)
        (βU.compContinuousLinearMap (tangentOpenToEuc3 x).symm.toContinuousLinearMap)
        ![tangentOpenToEuc3 x v₀, tangentOpenToEuc3 x v₁, tangentOpenToEuc3 x v₂]
    rw [← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> exact ((tangentOpenToEuc3 x).symm_apply_apply _).symm
  rw [hcomp]
  refine wedge_metricDual_helper (m x.1) (EuclideanSpace.euclideanCurl m x.1)
    (tangentOpenToEuc3 x v₀) (tangentOpenToEuc3 x v₁) (tangentOpenToEuc3 x v₂) α₀ β₀
    (fun u ↦ ?_) (fun u w ↦ ?_)
  · have hu : ((tangentOpenToEuc3 x).symm.toContinuousLinearMap ∘ ![u]) =
        ![(tangentOpenToEuc3 x).symm u] := by
      ext i
      fin_cases i; rfl
    change (αU.compContinuousLinearMap (tangentOpenToEuc3 x).symm) ![u] = ⟪m x.1, u⟫
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hu]
    change (metricDualOneFormOn U m hm).1 x ![(tangentOpenToEuc3 x).symm u] = ⟪m x.1, u⟫
    rw [metricDualOneFormOn_apply]
    have h0 := tangentOpenToEuc3_apply x ((tangentOpenToEuc3 x).symm u)
    rw [(tangentOpenToEuc3 x).apply_symm_apply] at h0
    rw [← h0]
  · have huw : ((tangentOpenToEuc3 x).symm.toContinuousLinearMap ∘ ![u, w]) =
        ![(tangentOpenToEuc3 x).symm u, (tangentOpenToEuc3 x).symm w] := by
      ext i
      fin_cases i <;> rfl
    change (βU.compContinuousLinearMap (tangentOpenToEuc3 x).symm) ![u, w] =
      ⟪EuclideanSpace.euclideanCurl m x.1, u.cross w⟫
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, huw]
    change (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm)).1 x
        ![(tangentOpenToEuc3 x).symm u, (tangentOpenToEuc3 x).symm w] =
      ⟪EuclideanSpace.euclideanCurl m x.1, u.cross w⟫
    rw [mextDerivₗ_apply, mextDeriv_metricDualOneFormOn_apply,
      ← ContinuousLinearEquiv.trans_apply, ← ContinuousLinearEquiv.trans_apply]
    change ⟪EuclideanSpace.euclideanCurl m x.1,
        (tangentOpenToEuc3 x ((tangentOpenToEuc3 x).symm u)).cross
          (tangentOpenToEuc3 x ((tangentOpenToEuc3 x).symm w))⟫ =
      ⟪EuclideanSpace.euclideanCurl m x.1, u.cross w⟫
    rw [(tangentOpenToEuc3 x).apply_symm_apply, (tangentOpenToEuc3 x).apply_symm_apply]

/-- Evaluating `(α ∧ dα).1 x` on the standard orthonormal tangent frame of `U` at `x : U` equals
`⟪m x.1, euclideanCurl m x.1⟫`. -/
theorem wedge_mextDeriv_metricDualOneFormOn_standardTangentFrameOn
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) (x : U) :
    (wedge (metricDualOneFormOn U m hm)
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
        (metricDualOneFormOn U m hm))).1 x (standardTangentFrameOn U x) =
      ⟪m x.1, EuclideanSpace.euclideanCurl m x.1⟫ := by
  have hframe : standardTangentFrameOn U x =
      ![standardTangentFrameOn U x 0, standardTangentFrameOn U x 1,
        standardTangentFrameOn U x 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hframe, wedge_mextDeriv_metricDualOneFormOn_apply]
  have htp : EuclideanSpace.tripleProd
      (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 := by
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    simp [EuclideanSpace.basisFun_apply]
  have h0 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3)
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x (standardTangentFrameOn U x 0)) =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [← ContinuousLinearEquiv.trans_apply]
    exact (tangentOpenToEuc3_apply x _).trans (standardTangentFrameOn_apply U x 0)
  have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3)
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x (standardTangentFrameOn U x 1)) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [← ContinuousLinearEquiv.trans_apply]
    exact (tangentOpenToEuc3_apply x _).trans (standardTangentFrameOn_apply U x 1)
  have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Euc3)
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) x (standardTangentFrameOn U x 2)) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    rw [← ContinuousLinearEquiv.trans_apply]
    exact (tangentOpenToEuc3_apply x _).trans (standardTangentFrameOn_apply U x 2)
  rw [h0, h1, h2, htp, mul_one]

/-- **Contact form equivalence on open subsets of `ℝ³`**: `metricDualOneFormOn U m hm` is a
contact form if and only if `⟪m x, euclideanCurl m x⟫ ≠ 0` for every `x ∈ U`. -/
theorem isContactForm_metricDualOneFormOn_iff
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiffOn ℝ ∞ m U) :
    (metricDualOneFormOn U m hm).IsContactForm ↔
      ∀ x ∈ U, ⟪m x, EuclideanSpace.euclideanCurl m x⟫ ≠ 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [isContactForm_iff_wedge_wedgePow_apply_ne_zero (I := 𝓘(ℝ, Euc3)) (M := U) hdim,
    Subtype.forall]
  refine forall₂_congr fun x hx ↦ ?_
  let b := standardTangentBasisOn U ⟨x, hx⟩
  rw [← (wedge (metricDualOneFormOn U m hm)
    ((mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm)).wedgePow 1)).1
      ⟨x, hx⟩ |>.map_basis_ne_zero_iff b]
  have hpow :
      (wedge (metricDualOneFormOn U m hm)
        ((mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm)).wedgePow 1)).1 ⟨x, hx⟩ b =
        (wedge (metricDualOneFormOn U m hm)
          (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneFormOn U m hm))).1 ⟨x, hx⟩
          (standardTangentFrameOn U ⟨x, hx⟩) := by
    rw [coe_wedge, coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply,
      wedgePow_one_eq_two]
    rfl
  rw [hpow, wedge_mextDeriv_metricDualOneFormOn_standardTangentFrameOn]

private def flatMetricDualRoughOneForm (m : Euc3 → Euc3) :
    RoughForm 𝓘(ℝ, Euc3) Euc3 ℝ 1 :=
  fun x ↦ flatMetricDualOneForm m x

private lemma isSmoothForm_flatMetricDualOneForm
    (m : Euc3 → Euc3) (hm : ContDiff ℝ ∞ m) :
    IsSmoothForm 𝓘(ℝ, Euc3) ∞ (flatMetricDualRoughOneForm m) := by
  rw [isSmoothForm_def]
  intro x
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [RoughForm.inChartAt_modelSpace]
  exact (dualOneFormCLM.contDiff.contDiffAt.comp x hm.contDiffAt).contDiffWithinAt

/-- The global metric-dual one-form $\alpha_m(x)(v) = \langle m(x), v \rangle$ associated to a
smooth vector field `m` on `EuclideanSpace ℝ (Fin 3)`. -/
def metricDualOneForm (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 1 :=
  ⟨flatMetricDualRoughOneForm m, (isSmoothForm_flatMetricDualOneForm m hm).mem_smoothBundleForms⟩

/-- Evaluating `metricDualOneForm m hm` on a tangent vector `v` at `x : EuclideanSpace ℝ (Fin 3)`
gives `⟪m x, v⟫`. -/
@[simp]
theorem metricDualOneForm_apply
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (metricDualOneForm m hm).1 x ![v] = ⟪m x, v⟫ := by
  change flatMetricDualOneForm m x ![v] = ⟪m x, v⟫
  exact flatMetricDualOneForm_apply m x v

/-- The standard orthonormal tangent frame at `x : EuclideanSpace ℝ (Fin 3)`. -/
def standardTangentFrame (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Definitional unfolding of `EuclideanSpace.standardTangentFrame`. -/
theorem standardTangentFrame_def (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    standardTangentFrame x i =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rfl

/-- Coercing `standardTangentFrame x i` to `EuclideanSpace ℝ (Fin 3)` recovers the `i`-th standard
orthonormal basis vector. -/
@[simp]
theorem standardTangentFrame_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (standardTangentFrame x i : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.basisFun (Fin 3) ℝ i :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply (EuclideanSpace.basisFun (Fin 3) ℝ i)

private def standardTangentBasis (x : Euc3) :
    Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Euc3) x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv

private lemma coe_standardTangentBasis (x : Euc3) :
    ⇑(standardTangentBasis x) = standardTangentFrame x := rfl

/-- Evaluating the exterior derivative of `metricDualOneForm m hm` on two tangent vectors `v, w`
at `x : EuclideanSpace ℝ (Fin 3)` yields `⟪euclideanCurl m x, v.cross w⟫`. -/
@[simp]
theorem mextDeriv_metricDualOneForm_apply
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) (x : EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    mextDeriv (metricDualOneForm m hm).1 x ![v, w] =
      ⟪EuclideanSpace.euclideanCurl m x,
        EuclideanSpace.cross
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w)⟫ := by
  have hsmooth : IsSmoothForm 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm).1 :=
    (metricDualOneForm m hm).isSmoothForm.of_le (by simp)
  have hint : extChartAt 𝓘(ℝ, Euc3) x x ∈ interior (extChartAt 𝓘(ℝ, Euc3) x).target := by
    simp [extChartAt]
  have hchart := hsmooth.inChartAt_mextDeriv_eq_extDeriv x hint
  have hself : (mextDeriv (metricDualOneForm m hm).1).inChartAt x
      (extChartAt 𝓘(ℝ, Euc3) x x) = mextDeriv (metricDualOneForm m hm).1 x := by
    simpa [extChartAt] using
      RoughForm.inChartAt_extChartAt_self (mextDeriv (metricDualOneForm m hm).1) x
  have hin : RoughForm.inChartAt (metricDualOneForm m hm).1 x = flatMetricDualRoughOneForm m :=
    RoughForm.inChartAt_modelSpace _ x
  rw [← hself, hchart, hin]
  simp only [extChartAt]
  exact extDeriv_flatMetricDualOneForm (hm.differentiable (by simp) x) _ _

/-- Evaluating `(α ∧ dα).1 x` for global `metricDualOneForm m hm` on `v₀, v₁, v₂` equals
`⟪m x, euclideanCurl m x⟫ * tripleProd v₀ v₁ v₂`. -/
theorem wedge_mextDeriv_metricDualOneForm_apply
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) (x : EuclideanSpace ℝ (Fin 3))
    (v₀ v₁ v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (wedge (metricDualOneForm m hm)
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
        (metricDualOneForm m hm))).1 x ![v₀, v₁, v₂] =
      ⟪m x, EuclideanSpace.euclideanCurl m x⟫ *
        EuclideanSpace.tripleProd
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₀)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₁)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₂) := by
  let αX : TangentSpace 𝓘(ℝ, Euc3) x [⋀^Fin 1]→L[ℝ] ℝ := (metricDualOneForm m hm).1 x
  let βX : TangentSpace 𝓘(ℝ, Euc3) x [⋀^Fin 2]→L[ℝ] ℝ :=
    (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm)).1 x
  let α₀ : Euc3 [⋀^Fin 1]→L[ℝ] ℝ :=
    αX.compContinuousLinearMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  let β₀ : Euc3 [⋀^Fin 2]→L[ℝ] ℝ :=
    βX.compContinuousLinearMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  have hcomp :
      (wedge (metricDualOneForm m hm)
        (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm))).1 x ![v₀, v₁, v₂] =
        ContinuousAlternatingMap.wedge α₀ β₀
          ![NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₀,
            NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₁,
            NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₂] := by
    rw [coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.wedge_def]
    change ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ αX βX ![v₀, v₁, v₂] =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (αX.compContinuousLinearMap
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
        (βX.compContinuousLinearMap
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
        ![NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₀,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₁,
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x v₂]
    rw [← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
  rw [hcomp]
  refine wedge_metricDual_helper (m x) (EuclideanSpace.euclideanCurl m x) _ _ _ α₀ β₀
    (fun u ↦ ?_) (fun u w ↦ ?_)
  · have hu : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap ∘ ![u]) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u] := by
      ext i
      fin_cases i; rfl
    change (αX.compContinuousLinearMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm) ![u] =
      ⟪m x, u⟫
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hu]
    change (metricDualOneForm m hm).1 x
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u] = ⟪m x, u⟫
    rw [metricDualOneForm_apply]
    exact congrArg (⟪m x, ·⟫) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply u)
  · have huw : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap ∘ ![u, w]) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w] := by
      ext i
      fin_cases i <;> rfl
    change (βX.compContinuousLinearMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm) ![u, w] =
      ⟪EuclideanSpace.euclideanCurl m x, u.cross w⟫
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, huw]
    change (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm)).1 x
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w] =
      ⟪EuclideanSpace.euclideanCurl m x, u.cross w⟫
    rw [mextDerivₗ_apply, mextDeriv_metricDualOneForm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply]

/-- Evaluating `(α ∧ dα).1 x` on the standard orthonormal tangent frame at
`x : EuclideanSpace ℝ (Fin 3)` equals `⟪m x, euclideanCurl m x⟫`. -/
theorem wedge_mextDeriv_metricDualOneForm_standardTangentFrame
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) (x : EuclideanSpace ℝ (Fin 3)) :
    (wedge (metricDualOneForm m hm)
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
        (metricDualOneForm m hm))).1 x (standardTangentFrame x) =
      ⟪m x, EuclideanSpace.euclideanCurl m x⟫ := by
  have hframe : standardTangentFrame x =
      ![standardTangentFrame x 0, standardTangentFrame x 1, standardTangentFrame x 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hframe, wedge_mextDeriv_metricDualOneForm_apply]
  have htp : EuclideanSpace.tripleProd
      (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 := by
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    simp [EuclideanSpace.basisFun_apply]
  have h0 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x (standardTangentFrame x 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
  have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x (standardTangentFrame x 1) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
  have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x (standardTangentFrame x 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
  rw [h0, h1, h2, htp, mul_one]

/-- **Global contact form equivalence on `ℝ³`**: `metricDualOneForm m hm` is a contact form if
and only if `⟪m x, euclideanCurl m x⟫ ≠ 0` for every `x : EuclideanSpace ℝ (Fin 3)`. -/
theorem isContactForm_metricDualOneForm_iff
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hm : ContDiff ℝ ∞ m) :
    (metricDualOneForm m hm).IsContactForm ↔
      ∀ x, ⟪m x, EuclideanSpace.euclideanCurl m x⟫ ≠ 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [isContactForm_iff_wedge_wedgePow_apply_ne_zero (I := 𝓘(ℝ, Euc3)) (M := Euc3) hdim]
  refine forall_congr' fun x ↦ ?_
  let b := standardTangentBasis x
  rw [← (wedge (metricDualOneForm m hm)
    ((mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm)).wedgePow 1)).1 x |>.map_basis_ne_zero_iff
      b]
  have hpow :
      (wedge (metricDualOneForm m hm)
        ((mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm)).wedgePow 1)).1 x b =
        (wedge (metricDualOneForm m hm)
          (mextDerivₗ 𝓘(ℝ, Euc3) 1 (metricDualOneForm m hm))).1 x
          (standardTangentFrame x) := by
    rw [coe_wedge, coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply,
      wedgePow_one_eq_two]
    rfl
  rw [hpow, wedge_mextDeriv_metricDualOneForm_standardTangentFrame]

/-- **Cylindrical-lift contact form equivalence**: on an open cylinder `U3 ⊆ ℝ³` over `U2 ⊆ ℝ²`,
the metric-dual one-form of `cylindricalLift v` is a contact form if and only if
`blochHelicity v p ≠ 0` for every `p ∈ U2`. -/
theorem isContactForm_metricDualOneFormOn_cylindricalLift_iff
    (U2 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (U3 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (hU : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ U3 ↔ toLp 2 ![x 0, x 1] ∈ U2)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) U3) :
    (metricDualOneFormOn U3 (EuclideanSpace.cylindricalLift v) hlift).IsContactForm ↔
      ∀ p ∈ U2, EuclideanSpace.blochHelicity v p ≠ 0 := by
  rw [isContactForm_metricDualOneFormOn_iff]
  constructor
  · intro h p hp
    let x : EuclideanSpace ℝ (Fin 3) := toLp 2 ![p 0, p 1, 0]
    have hx_proj : toLp 2 ![x 0, x 1] = p := by
      ext i
      fin_cases i <;> rfl
    have hxU3 : x ∈ U3 := (hU x).mpr (hx_proj ▸ hp)
    have hx_res := h x hxU3
    rw [EuclideanSpace.inner_cylindricalLift_curl, hx_proj] at hx_res
    exact hx_res
  · intro h x hxU3
    rw [EuclideanSpace.inner_cylindricalLift_curl]
    exact h (toLp 2 ![x 0, x 1]) ((hU x).mp hxU3)

private lemma euc3_eq_sum_basisFun (u : Euc3) :
    u = u 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      u 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      u 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext k
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply]

private lemma tripleProd_linearMap (L : Euc3 →ₗ[ℝ] Euc3) (u₀ u₁ u₂ : Euc3) :
    tripleProd (L u₀) (L u₁) (L u₂) = LinearMap.det L * tripleProd u₀ u₁ u₂ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat :
      Matrix.of ![ofLp (L u₀), ofLp (L u₁), ofLp (L u₂)] =
        Matrix.of ![ofLp u₀, ofLp u₁, ofLp u₂] * (LinearMap.toMatrix b b L).transpose := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · conv_lhs => rw [euc3_eq_sum_basisFun u₀]
      simp [Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, b,
        EuclideanSpace.basisFun_repr]
    · conv_lhs => rw [euc3_eq_sum_basisFun u₁]
      simp [Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, b,
        EuclideanSpace.basisFun_repr]
    · conv_lhs => rw [euc3_eq_sum_basisFun u₂]
      simp [Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, b,
        EuclideanSpace.basisFun_repr]
  rw [tripleProd_eq_det, tripleProd_eq_det, hmat, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix b, mul_comm]

private lemma tripleProd_basisFun_fin3 :
    tripleProd (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 := by
  rw [tripleProd_eq_det, Matrix.det_fin_three]
  simp [EuclideanSpace.basisFun_apply]

/-- **Conformal pullback helicity determinant identity**: if a map `φ : ℝ³ → ℝ³` of class `C²` at
`p` satisfies `⟪m₁ (φ q), fderiv ℝ φ q w⟫ = lam q * ⟪m₀ q, w⟫` for all `q` near `p` and all `w`,
where `m₀, m₁` are `C¹` at `p` and `φ p` and `lam` is differentiable at `p`, then
`⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap =
lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫`. -/
theorem det_fderiv_mul_inner_curl_eq_of_conformal_pullback
    {φ m₀ m₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hm₀ : DifferentiableAt ℝ m₀ p)
    (hm₁ : DifferentiableAt ℝ m₁ (φ p))
    (hlam : DifferentiableAt ℝ lam p)
    (hpull : ∀ᶠ q in 𝓝 p, ∀ w : EuclideanSpace ℝ (Fin 3),
      ⟪m₁ (φ q), fderiv ℝ φ q w⟫ = lam q * ⟪m₀ q, w⟫) :
    ⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap =
      lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫ := by
  let dualCLM : Euc3 →L[ℝ] (Euc3 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Euc3) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (innerSL ℝ)
  let α₀ : Euc3 → Euc3 [⋀^Fin 1]→L[ℝ] ℝ := fun q ↦ dualCLM (m₀ q)
  let α₁ : Euc3 → Euc3 [⋀^Fin 1]→L[ℝ] ℝ := fun q ↦ dualCLM (m₁ q)
  let ω₁ : Euc3 → Euc3 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q ↦ (α₁ (φ q)).compContinuousLinearMap (fderiv ℝ φ q)
  let ω₀ : Euc3 → Euc3 [⋀^Fin 1]→L[ℝ] ℝ := fun q ↦ lam q • α₀ q
  have hω_eq : ω₁ =ᶠ[𝓝 p] ω₀ := by
    filter_upwards [hpull] with q hq
    ext w
    simpa [ω₁, ω₀, α₁, α₀, dualCLM] using hq (w 0)
  have hd_eq : extDeriv ω₁ p = extDeriv ω₀ p := hω_eq.extDeriv_eq
  have hα₁_diff : DifferentiableAt ℝ α₁ (φ p) := dualCLM.differentiableAt.comp (φ p) hm₁
  have hα₀_diff : DifferentiableAt ℝ α₀ p := dualCLM.differentiableAt.comp p hm₀
  have hd_ω₁ : ∀ u w : Euc3,
      extDeriv ω₁ p ![u, w] =
        ⟪euclideanCurl m₁ (φ p), (fderiv ℝ φ p u).cross (fderiv ℝ φ p w)⟫ := by
    intro u w
    have hp1 := DFunLike.congr_fun (extDeriv_pullback hα₁_diff hφ (by norm_num)) ![u, w]
    have hvec : (fun i : Fin 2 ↦ fderiv ℝ φ p (![u, w] i)) =
        ![fderiv ℝ φ p u, fderiv ℝ φ p w] := by
      ext i
      fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hvec] at hp1
    have hdir₁ : ∀ b a : Euc3,
        fderiv ℝ (fun y ↦ α₁ y (fun _ ↦ b)) (φ p) a = ⟪fderiv ℝ m₁ (φ p) a, b⟫ := by
      intro b a
      have heq : (fun y ↦ α₁ y (fun _ ↦ b)) = ((innerSL ℝ).flip b) ∘ m₁ := rfl
      rw [heq, (((innerSL ℝ).flip b).hasFDerivAt.comp (φ p) hm₁.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
      rfl
    rw [hp1, TauCeti.extDeriv_apply_pair_of_differentiableAt hα₁_diff, hdir₁, hdir₁,
      EuclideanSpace.inner_euclideanCurl_cross]
  have hd_ω₀ : ∀ u w : Euc3,
      extDeriv ω₀ p ![u, w] =
        (fderiv ℝ lam p u * ⟪m₀ p, w⟫ - fderiv ℝ lam p w * ⟪m₀ p, u⟫) +
          lam p * ⟪euclideanCurl m₀ p, u.cross w⟫ := by
    intro u w
    have hω₀_diff : DifferentiableAt ℝ ω₀ p := hlam.smul hα₀_diff
    have hdir₀ : ∀ b a : Euc3,
        fderiv ℝ (fun y ↦ ω₀ y (fun _ ↦ b)) p a =
          fderiv ℝ lam p a * ⟪m₀ p, b⟫ + lam p * ⟪fderiv ℝ m₀ p a, b⟫ := by
      intro b a
      have hmul :=
        (hlam.hasFDerivAt.mul (((innerSL ℝ).flip b).hasFDerivAt.comp p hm₀.hasFDerivAt)).fderiv
      change fderiv ℝ (lam * ⇑((innerSL ℝ).flip b) ∘ m₀) p a = _
      rw [hmul]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Function.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul,
        add_comm]
      ring
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hω₀_diff, hdir₀, hdir₀,
      EuclideanSpace.inner_euclideanCurl_cross]
    ring
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hwedge := congrArg
    (fun β : Euc3 [⋀^Fin 2]→L[ℝ] ℝ ↦
      ContinuousAlternatingMap.wedge (ω₁ p) β ![e₀, e₁, e₂]) hd_eq
  have hlhs : ContinuousAlternatingMap.wedge (ω₁ p) (extDeriv ω₁ p) ![e₀, e₁, e₂] =
      ⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap := by
    have hw1 : ∀ u : Euc3, ω₁ p ![u] = ⟪m₁ (φ p), fderiv ℝ φ p u⟫ := fun u ↦ by
      simp [ω₁, α₁, dualCLM]
    rw [wedge_one_two_apply, hw1 e₀, hw1 e₁, hw1 e₂, hd_ω₁ e₁ e₂, hd_ω₁ e₂ e₀,
      hd_ω₁ e₀ e₁]
    have htriple :
        ⟪m₁ (φ p), fderiv ℝ φ p e₀⟫ *
            ⟪euclideanCurl m₁ (φ p), (fderiv ℝ φ p e₁).cross (fderiv ℝ φ p e₂)⟫ +
          ⟪m₁ (φ p), fderiv ℝ φ p e₁⟫ *
            ⟪euclideanCurl m₁ (φ p), (fderiv ℝ φ p e₂).cross (fderiv ℝ φ p e₀)⟫ +
          ⟪m₁ (φ p), fderiv ℝ φ p e₂⟫ *
            ⟪euclideanCurl m₁ (φ p), (fderiv ℝ φ p e₀).cross (fderiv ℝ φ p e₁)⟫ =
          ⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ *
            tripleProd ((fderiv ℝ φ p).toLinearMap e₀)
              ((fderiv ℝ φ p).toLinearMap e₁)
              ((fderiv ℝ φ p).toLinearMap e₂) := by
      simp only [inner_fin3_eq, tripleProd_def, cross_apply_zero, cross_apply_one,
        cross_apply_two, ContinuousLinearMap.coe_coe]
      ring
    rw [htriple, tripleProd_linearMap (fderiv ℝ φ p).toLinearMap, tripleProd_basisFun_fin3,
      mul_one]
  have hrhs : ContinuousAlternatingMap.wedge (ω₁ p) (extDeriv ω₀ p) ![e₀, e₁, e₂] =
      lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫ := by
    rw [hω_eq.self_of_nhds]
    have hw0 : ∀ u : Euc3, ω₀ p ![u] = lam p * ⟪m₀ p, u⟫ := fun u ↦ by
      simp [ω₀, α₀, dualCLM]
    rw [wedge_one_two_apply, hw0 e₀, hw0 e₁, hw0 e₂, hd_ω₀ e₁ e₂, hd_ω₀ e₂ e₀,
      hd_ω₀ e₀ e₁]
    have htriple :
        ⟪m₀ p, e₀⟫ * ⟪euclideanCurl m₀ p, e₁.cross e₂⟫ +
          ⟪m₀ p, e₁⟫ * ⟪euclideanCurl m₀ p, e₂.cross e₀⟫ +
          ⟪m₀ p, e₂⟫ * ⟪euclideanCurl m₀ p, e₀.cross e₁⟫ =
          ⟪m₀ p, euclideanCurl m₀ p⟫ * tripleProd e₀ e₁ e₂ := by
      simp only [inner_fin3_eq, tripleProd_def, cross_apply_zero, cross_apply_one,
        cross_apply_two]
      ring
    calc
      (lam p * ⟪m₀ p, e₀⟫) *
          (fderiv ℝ lam p e₁ * ⟪m₀ p, e₂⟫ - fderiv ℝ lam p e₂ * ⟪m₀ p, e₁⟫ +
            lam p * ⟪euclideanCurl m₀ p, e₁.cross e₂⟫) +
        (lam p * ⟪m₀ p, e₁⟫) *
          (fderiv ℝ lam p e₂ * ⟪m₀ p, e₀⟫ - fderiv ℝ lam p e₀ * ⟪m₀ p, e₂⟫ +
            lam p * ⟪euclideanCurl m₀ p, e₂.cross e₀⟫) +
        (lam p * ⟪m₀ p, e₂⟫) *
          (fderiv ℝ lam p e₀ * ⟪m₀ p, e₁⟫ - fderiv ℝ lam p e₁ * ⟪m₀ p, e₀⟫ +
            lam p * ⟪euclideanCurl m₀ p, e₀.cross e₁⟫)
      _ = lam p ^ 2 *
          (⟪m₀ p, e₀⟫ * ⟪euclideanCurl m₀ p, e₁.cross e₂⟫ +
            ⟪m₀ p, e₁⟫ * ⟪euclideanCurl m₀ p, e₂.cross e₀⟫ +
            ⟪m₀ p, e₂⟫ * ⟪euclideanCurl m₀ p, e₀.cross e₁⟫) := by ring
      _ = lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫ := by
          rw [htriple, tripleProd_basisFun_fin3, mul_one]
  exact hlhs.symm.trans (hwedge.trans hrhs)

/-- **Smooth-form conformal pullback helicity determinant identity**: if
`mpullback 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ (metricDualOneForm m₁ hm₁).1 q =`
`lam q • (metricDualOneForm m₀ hm₀).1 q`
for all `q` near `p` (with `lam` differentiable at `p`), then
`⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap =
lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫`. -/
theorem det_fderiv_mul_inner_curl_eq_of_smoothForm_pullback
    {φ m₀ m₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ)
    (hm₀ : ContDiff ℝ ∞ m₀) (hm₁ : ContDiff ℝ ∞ m₁)
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hlam : DifferentiableAt ℝ lam p)
    (hpull : ∀ᶠ q in 𝓝 p,
      TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ
        (metricDualOneForm m₁ hm₁).1 q =
        lam q • (metricDualOneForm m₀ hm₀).1 q) :
    ⟪m₁ (φ p), euclideanCurl m₁ (φ p)⟫ * LinearMap.det (fderiv ℝ φ p).toLinearMap =
      lam p ^ 2 * ⟪m₀ p, euclideanCurl m₀ p⟫ := by
  have hφ_c : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ
  refine det_fderiv_mul_inner_curl_eq_of_conformal_pullback
    (hφ_c.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    (hm₀.differentiable (by simp) p)
    (hm₁.differentiable (by simp) (φ p))
    hlam ?_
  filter_upwards [hpull] with q hq w
  let vw : TangentSpace 𝓘(ℝ, Euc3) q := (NormedSpace.fromTangentSpace q).symm w
  have hev := DFunLike.congr_fun hq ![vw]
  rw [TauCeti.mpullback_apply] at hev
  have hmf : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ q (![vw] i)) =
      ![(NormedSpace.fromTangentSpace (φ q)).symm (fderiv ℝ φ q w)] := by
    ext i
    fin_cases i
    exact DFunLike.congr_fun
      (hφ_c.differentiable (by simp) q).hasFDerivAt.hasMFDerivAt.mfderiv vw
  rw [hmf, metricDualOneForm_apply] at hev
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    metricDualOneForm_apply] at hev
  exact hev

end EuclideanSpace

end
