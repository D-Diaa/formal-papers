module

public import PaperLib.Geometry.Manifold.ChartForm
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cartan Moving Frames, Torsion, and Open-Domain Pseudo-Riemannian Calculus

Paper-independent manifold infrastructure for Cartan moving frames: open coordinate domains on
`U : Opens E` (`nondegenerateMetricOfContDiffOn`, `opensSmoothForm`, `opensVectorField`,
`opensFunction`, `opensLocalFrame`), algebraic wedge-interior and 3-form/2-form calculus,
Cartan's first structure equation (`torsionTwoForm_eq_mextDeriv_add_wedge`), the Benn--Tucker
formula (`two_mul_lowerConnectionForm_eq`), and a Lorentzian witness on `Opens (Fin 3 → ℝ)`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter Set VectorField
open scoped BigOperators ContDiff Manifold Topology

/-! ### 1. Open Coordinate Domains on `Opens E` -/

namespace PseudoRiemannian
section OpensBuilders
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : TopologicalSpace.Opens E)

private def openToModel (x : U) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv x).trans (NormedSpace.fromTangentSpace x.1)

private lemma openToModel_apply (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    openToModel U x v = v := by
  rw [openToModel, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

private lemma openToModel_symm_apply (x : U) (v : E) : (openToModel U x).symm v = v := by
  rw [openToModel, ContinuousLinearEquiv.symm_trans_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply x v

private def ambientBilin (B : E → (E →L[ℝ] E →L[ℝ] ℝ)) (y : E) :
    TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private lemma trivializationAt_ambientBilin (B : E → (E →L[ℝ] E →L[ℝ] ℝ)) (x₀ y : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ]
      TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x₀ ⟨y, ambientBilin B y⟩).2 = B y := by
  have hyb : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x₀).baseSet := by
    simp [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      Trivial.trivialization_baseSet]
  rw [hom_trivializationAt_apply]; ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L := ambientBilin B y ((NormedSpace.fromTangentSpace y).symm u)
  change ((trivializationAt (E →L[ℝ] ℝ) (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ)
    x₀).continuousLinearMapAt ℝ y L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hyb]
  dsimp only; rw [hom_trivializationAt_apply]; simp only [ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply]; rfl

private def restrictBilinSection (B : E → (E →L[ℝ] E →L[ℝ] ℝ)) (hB : ContDiffOn ℝ ∞ B U) :
    Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] E →L[ℝ] ℝ,
      fun x : U ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ⟯ :=
  ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin B) U, fun x ↦ by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff, show (fun y : E ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) (x : E)
        ⟨y, ambientBilin B y⟩).2) = B from funext fun y ↦ trivializationAt_ambientBilin B x.1 y]
    exact contMDiffAt_iff_contDiffAt.mpr (hB.contDiffAt (U.isOpen.mem_nhds x.2))⟩

private lemma restrictBilinSection_apply (B : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hB : ContDiffOn ℝ ∞ B U) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    restrictBilinSection U B hB x v w = B x.1 v w := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin B) U x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  change B x.1 (openToModel U x v) (openToModel U x w) = B x.1 v w
  rw [openToModel_apply, openToModel_apply]

/-- Smooth nondegenerate symmetric bilinear metric on `U` from a `C^∞` symmetric nondegenerate
family `B : E → E →L[ℝ] E →L[ℝ] ℝ` on `U`. -/
def nondegenerateMetricOfContDiffOn (B : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hB : ContDiffOn ℝ ∞ B U) (hBsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hBnondeg : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) where
  toContMDiffSection := restrictBilinSection U B hB
  symm x := ⟨fun v w ↦ by simp only [ContinuousLinearMap.toBilinForm_apply,
    restrictBilinSection_apply]; exact (hBsymm x.1 x.2).eq _ _⟩
  nondegenerate x := by
    let e := (openToModel U x).symm.toLinearEquiv
    have hcongr : (restrictBilinSection U B hB x).toBilinForm =
        LinearMap.BilinForm.congr e (B x.1).toBilinForm := by
      ext v w; simp only [ContinuousLinearMap.toBilinForm_apply, restrictBilinSection_apply,
        LinearMap.BilinForm.congr_apply]
      change B x.1 v w = B x.1 (openToModel U x v) (openToModel U x w)
      rw [openToModel_apply, openToModel_apply]
    rw [hcongr]; exact (hBnondeg x.1 x.2).congr e

/-- Pointwise evaluation of `nondegenerateMetricOfContDiffOn`. -/
@[simp]
theorem nondegenerateMetricOfContDiffOn_apply (B : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hB : ContDiffOn ℝ ∞ B U) (hBsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hBnondeg : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    nondegenerateMetricOfContDiffOn U B hB hBsymm hBnondeg x v w = B x.1 v w := by
  change (nondegenerateMetricOfContDiffOn U B hB hBsymm hBnondeg).toContMDiffSection x v w = _
  rw [nondegenerateMetricOfContDiffOn.eq_def]; exact restrictBilinSection_apply U B hB x v w

private lemma coe_extChartAt_opens (x y : U) : extChartAt 𝓘(ℝ, E) x y = (y : E) := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]

private lemma extChartAt_opens_symm_eq (x : U) {z : E} (hz : z ∈ (U : Set E)) :
    (extChartAt 𝓘(ℝ, E) x).symm z = ⟨z, hz⟩ := by
  apply Subtype.ext; rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply U x
    (by rwa [TopologicalSpace.Opens.extChartAt_opens_target]), extChartAt_model_space_eq_id]; rfl

private lemma mfderivWithin_extChartAt_opens_symm (x : U) {z : E} (hz : z ∈ (U : Set E)) (w : E) :
    (TauCeti.Manifold.tangentSpaceOpenEquiv ((extChartAt 𝓘(ℝ, E) x).symm z)
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z w)) =
      (NormedSpace.fromTangentSpace ((extChartAt 𝓘(ℝ, E) x).symm z : E)).symm w := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm
      (by rwa [TopologicalSpace.Opens.extChartAt_opens_target])).mdifferentiableAt
      (by rw [ModelWithCorners.range_eq_univ]; exact Filter.univ_mem)
  have hcomp : Subtype.val ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hz) fun ζ hζ ↦
      congrArg Subtype.val (extChartAt_opens_symm_eq U x hζ)
  have hmf := mfderiv_comp_apply z (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) hdiff w
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmf
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val ∘ (extChartAt 𝓘(ℝ, E) x).symm) z =
      ContinuousLinearMap.id ℝ E := ((hasMFDerivAt_id z).congr_of_eventuallyEq hcomp).mfderiv
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, ← hmf, hid]; rfl

private lemma opensRoughForm_inChartAt_eventuallyEq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (φ : E → (E [⋀^Fin k]→L[ℝ] F)) (x : U) :
    TauCeti.RoughForm.inChartAt (fun y : U ↦ (φ y.1).compContinuousLinearMap
      (openToModel U y).toContinuousLinearMap) x =ᶠ[𝓝 (x : E)] φ := by
  filter_upwards [U.isOpen.mem_nhds x.2] with z hz; ext v
  rw [TauCeti.RoughForm.inChartAt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hcoe : ((extChartAt 𝓘(ℝ, E) x).symm z : E) = z := by rw [extChartAt_opens_symm_eq U x hz]
  change φ ((extChartAt 𝓘(ℝ, E) x).symm z : E) (fun i ↦ openToModel U
    ((extChartAt 𝓘(ℝ, E) x).symm z) (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z (v i))) = φ z v
  simp_rw [openToModel, ContinuousLinearEquiv.trans_apply,
    mfderivWithin_extChartAt_opens_symm U x hz, ContinuousLinearEquiv.apply_symm_apply, hcoe]

/-- Construct a smooth `k`-form on `U` from a `C^∞` map `φ : E → (E [⋀^Fin k]→L[ℝ] F)` on `U`. -/
def opensSmoothForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : E → (E [⋀^Fin k]→L[ℝ] F)) (hφ : ContDiffOn ℝ ∞ φ U) :
    TauCeti.SmoothForm 𝓘(ℝ, E) U F k :=
  let φ' : TauCeti.RoughForm 𝓘(ℝ, E) U F k := fun x ↦
    (φ x.1).compContinuousLinearMap (openToModel U x).toContinuousLinearMap
  ⟨φ', (TauCeti.mem_smoothBundleForms (I := 𝓘(ℝ, E)) (M := U) (F := F)
      (V := Bundle.Trivial (↥U) F) (k := k) (φ := φ')).mpr ((TauCeti.isSmoothBundleForm_def
        (I := 𝓘(ℝ, E)) (F := F) (V := Bundle.Trivial (↥U) F) (k := k) ∞ φ').mpr fun x ↦ by
      refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
      rw [coe_extChartAt_opens, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
      exact (hφ.contDiffAt (U.isOpen.mem_nhds x.2)).congr_of_eventuallyEq
        (opensRoughForm_inChartAt_eventuallyEq U φ x))⟩

/-- Pointwise evaluation of `opensSmoothForm`. -/
@[simp]
theorem opensSmoothForm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : E → (E [⋀^Fin k]→L[ℝ] F)) (hφ : ContDiffOn ℝ ∞ φ U) (x : U)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (opensSmoothForm U φ hφ).1 x v = φ x.1 (fun i ↦ v i) := by
  rw [opensSmoothForm.eq_def]
  change ((φ x.1).compContinuousLinearMap (openToModel U x).toContinuousLinearMap) v = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; exact openToModel_apply U x (v i)

/-- The manifold exterior derivative of `opensSmoothForm` agrees pointwise with the flat
exterior derivative on `E`. -/
@[simp]
theorem opensSmoothForm_mextDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (φ : E → (E [⋀^Fin k]→L[ℝ] F)) (hφ : ContDiffOn ℝ ∞ φ U) (x : U)
    (v : Fin (k + 1) → TangentSpace 𝓘(ℝ, E) x) :
    TauCeti.mextDeriv (opensSmoothForm U φ hφ).1 x v =
      _root_.extDeriv φ (x : E) (fun i ↦ v i) := by
  have heq : TauCeti.RoughForm.inChartAt (opensSmoothForm U φ hφ).1 x =ᶠ[𝓝 (x : E)] φ := by
    rw [congrArg Subtype.val (opensSmoothForm.eq_def U φ hφ)]
    exact opensRoughForm_inChartAt_eventuallyEq U φ x
  rw [TauCeti.mextDeriv_def, coe_extChartAt_opens, ModelWithCorners.range_eq_univ,
    _root_.extDerivWithin_univ]
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
      (TauCeti.RoughForm.inChartAt (opensSmoothForm U φ hφ).1 x) (x : E)) (fun i ↦ v i) =
    ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ φ (x : E)) (fun i ↦ v i)
  rw [heq.fderiv_eq (𝕜 := ℝ)]

private lemma trivializationAt_opensVectorField_eventuallyEq (V : E → E) (x : U) :
    (fun y : U ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
        ⟨y, (openToModel U y).symm (V y.1)⟩).2) =ᶠ[𝓝 x] fun y : U ↦ V y.1 := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, E)) x] with y hy hsymm
  have hsymm' : e.symmL ℝ y (V y.1) = (openToModel U y).symm (V y.1) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv y).injective
    rw [hsymm (V y.1), TangentBundle.symmL_model_space]
    exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm
  rw [← hsymm', ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
  exact e.continuousLinearMapAt_symmL hy (V y.1)

/-- Construct a smooth tangent vector field on `U` from a `C^∞` map `V : E → E` on `U`. -/
def opensVectorField (V : E → E) (hV : ContDiffOn ℝ ∞ V U) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : U → Type _)⟯ :=
  ⟨fun x ↦ (openToModel U x).symm (V x.1), fun x ↦ by
    rw [contMDiffAt_section_iff]; exact ((contMDiffAt_iff_contDiffAt.mpr
      (hV.contDiffAt (U.isOpen.mem_nhds x.2))).comp x contMDiff_subtype_val.contMDiffAt
      ).congr_of_eventuallyEq (trivializationAt_opensVectorField_eventuallyEq U V x)⟩

/-- Pointwise evaluation of `opensVectorField`. -/
@[simp]
theorem opensVectorField_apply (V : E → E) (hV : ContDiffOn ℝ ∞ V U) (x : U) :
    opensVectorField U V hV x = V x.1 := by
  rw [opensVectorField.eq_def]; exact openToModel_symm_apply U x (V x.1)

private lemma mpullbackWithin_opensVectorField_eventuallyEq (V : E → E) (hV : ContDiffOn ℝ ∞ V U)
    (x : U) :
    (fun z : E ↦ NormedSpace.fromTangentSpace z (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) x).symm (opensVectorField U V hV) Set.univ z)) =ᶠ[𝓝 (x : E)] V := by
  have heq1 := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm
    (I := 𝓘(ℝ, E)) (opensVectorField U V hV) x
  rw [coe_extChartAt_opens, ModelWithCorners.range_eq_univ, nhdsWithin_univ] at heq1
  have ht : Filter.Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (x : E)) (𝓝 x) := by
    have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm (x : E) :=
      (coe_extChartAt_opens U x x).symm ▸ continuousAt_extChartAt_symm x
    rwa [ContinuousAt, extChartAt_opens_symm_eq U x x.2] at hcont
  filter_upwards [heq1, (trivializationAt_opensVectorField_eventuallyEq U V x).comp_tendsto ht,
    U.isOpen.mem_nhds x.2] with z h1 hz hzu
  dsimp only [Function.comp_apply] at h1 hz ⊢; rw [NormedSpace.fromTangentSpace_apply, ← h1]
  have hcoe : ((extChartAt 𝓘(ℝ, E) x).symm z : E) = z := extChartAt_opens_symm_eq U x hzu ▸ rfl
  have hval : (opensVectorField U V hV) ((extChartAt 𝓘(ℝ, E) x).symm z) =
      (openToModel U ((extChartAt 𝓘(ℝ, E) x).symm z)).symm
        (V (((extChartAt 𝓘(ℝ, E) x).symm z : U) : E)) := by
    rw [opensVectorField_apply, openToModel_symm_apply]
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
    ⟨(extChartAt 𝓘(ℝ, E) x).symm z, _⟩).2 = V z; rw [hval, hz, hcoe]

/-- Lie bracket formula for smooth vector fields constructed by `opensVectorField`. -/
@[simp]
theorem opensVectorField_mlieBracket_apply (V W : E → E)
    (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U) (x : U) :
    mlieBracket 𝓘(ℝ, E) (opensVectorField U V hV) (opensVectorField U W hW) x =
      fderiv ℝ W (x : E) (V x) - fderiv ℝ V (x : E) (W x) := by
  have hbr := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm
    (opensVectorField U V hV) (opensVectorField U W hW) Set.univ x
  rw [mlieBracketWithin_univ, coe_extChartAt_opens, Set.preimage_univ,
    ModelWithCorners.range_eq_univ, Set.univ_inter] at hbr
  let V1 : E → E := fun z ↦ NormedSpace.fromTangentSpace z (VectorField.mpullbackWithin
    𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (opensVectorField U V hV) Set.univ z)
  let W1 : E → E := fun z ↦ NormedSpace.fromTangentSpace z (VectorField.mpullbackWithin
    𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (opensVectorField U W hW) Set.univ z)
  have hV' := mpullbackWithin_opensVectorField_eventuallyEq U V hV x
  have hW' := mpullbackWithin_opensVectorField_eventuallyEq U W hW x
  have hV1 : V1 (x : E) = V x := hV'.eq_of_nhds
  have hW1 : W1 (x : E) = W x := hW'.eq_of_nhds
  change mlieBracket 𝓘(ℝ, E) (opensVectorField U V hV) (opensVectorField U W hW) x = _
  rw [← hbr]; change VectorField.lieBracketWithin ℝ V1 W1 Set.univ (x : E) = _
  rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  dsimp only; rw [hV'.fderiv_eq, hW'.fderiv_eq, hV1, hW1]

/-- Smooth real-valued function on `U` from a `C^∞` function `f : E → ℝ` on `U`. -/
def opensFunction (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
  ⟨fun x ↦ f x.1, fun x ↦ (contMDiffAt_iff_contDiffAt.mpr
    (hf.contDiffAt (U.isOpen.mem_nhds x.2))).comp x contMDiff_subtype_val.contMDiffAt⟩

/-- Pointwise evaluation of `opensFunction`. -/
@[simp]
theorem opensFunction_apply (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (x : U) :
    opensFunction U f hf x = f x.1 := by rw [opensFunction.eq_def]; rfl

/-- Manifold derivative formula for `opensFunction`. -/
theorem opensFunction_mvfderiv_apply (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (opensFunction U f hf) x v = fderiv ℝ f (x : E) v := by
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (x : E) := (contMDiffAt_iff_contDiffAt.mpr
    (hf.contDiffAt (U.isOpen.mem_nhds x.2))).mdifferentiableAt (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply, show (opensFunction U f hf : U → ℝ) = f ∘ Subtype.val from
      funext fun y ↦ opensFunction_apply U f hf y,
    mfderiv_comp x hf' (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

/-- Smooth local frame on `U` from `C^∞` vector fields `X i` and dual covectors `θ i`. -/
theorem opensLocalFrame {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → E → E)
    (hX : ∀ i, ContDiffOn ℝ ∞ (X i) U) (θ : ι → E → (E →L[ℝ] ℝ))
    (hdual : ∀ x ∈ U, ∀ i j, θ i x (X j x) = if i = j then 1 else 0)
    (hspan : ∀ x ∈ U, ∀ v : E, ∑ i, θ i x v • X i x = v) :
    IsLocalFrameOn 𝓘(ℝ, E) E ∞ (fun i ↦ opensVectorField U (X i) (hX i)) Set.univ where
  linearIndependent {x} _ := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun v ↦ θ i x.1 (openToModel U x v)) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    have hterm (j : ι) : θ i x.1 (openToModel U x (opensVectorField U (X j) (hX j) x)) =
        if i = j then 1 else 0 := by
      rw [openToModel_apply, opensVectorField_apply]; exact hdual x.1 x.2 i j
    simpa only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] using h0
  generating {x} _ := by
    rw [top_le_iff, Submodule.eq_top_iff']; intro v
    have hv := hspan x.1 x.2 (openToModel U x v); rw [openToModel_apply] at hv
    have hv' : v = ∑ i, θ i x.1 v • opensVectorField U (X i) (hX i) x := by
      apply (openToModel U x).injective; rw [openToModel_apply, map_sum]
      refine hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_smul, openToModel_apply, opensVectorField_apply]
    rw [hv']; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  contMDiffOn i := (opensVectorField U (X i) (hX i)).contMDiff.contMDiffOn

/-- The dual frame coefficients of `opensLocalFrame` agree pointwise with `θ i`. -/
theorem opensLocalFrame_coeff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → E → E)
    (hX : ∀ i, ContDiffOn ℝ ∞ (X i) U) (θ : ι → E → (E →L[ℝ] ℝ))
    (hdual : ∀ x ∈ U, ∀ i j, θ i x (X j x) = if i = j then 1 else 0)
    (hspan : ∀ x ∈ U, ∀ v : E, ∑ i, θ i x v • X i x = v)
    (i : ι) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    (opensLocalFrame U X hX θ hdual hspan).coeff i x v = θ i (x : E) v := by
  have hsum := (opensLocalFrame U X hX θ hdual hspan).coeff_sum_eq (fun _ ↦ v) (Set.mem_univ x)
  have hv := congrArg (fun w ↦ θ i x.1 (openToModel U x w)) hsum
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  have hterm (j : ι) : θ i x.1 (openToModel U x (opensVectorField U (X j) (hX j) x)) =
      if i = j then 1 else 0 := by
    rw [openToModel_apply, opensVectorField_apply]; exact hdual x.1 x.2 i j
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hv; rw [openToModel_apply] at hv; exact hv.symm

end OpensBuilders
end PseudoRiemannian

/-! ### 2. Algebraic Wedge-Interior and 3-Form / 2-Form Calculus -/

namespace ContinuousAlternatingMap
section WedgeInterior

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Left interior contraction of `wedgeCovector α β` when `β` is a `0`-form. -/
@[simp]
theorem curryLeft_wedgeCovector_zero (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin 0]→L[𝕜] F) (v : E) :
    (wedgeCovector α β).curryLeft v = α v • β := by
  ext w; rw [curryLeft_apply_apply, wedgeCovector_apply, Fin.sum_univ_one, Fin.val_zero,
    pow_zero, one_smul, Matrix.cons_val_zero, smul_apply]; congr 2

/-- Graded Leibniz rule: `(α ∧ β).curryLeft v = α v • β - α ∧ ι_v β`. -/
theorem curryLeft_wedgeCovector {k : ℕ} (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin (k + 1)]→L[𝕜] F) (v : E) :
    (wedgeCovector α β).curryLeft v = α v • β - wedgeCovector α (β.curryLeft v) := by
  have h := alternatizeUncurryFin_curryLeft_comp_add_curryLeft (α.smulRight β) v
  have hcomp : (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F)).toContinuousLinearMap.flip v ∘L
      α.smulRight β = α.smulRight (β.curryLeft v) := by
    ext w u; simp [ContinuousLinearMap.smulRight_apply]
  rw [hcomp, ← wedgeCovector_def, ← wedgeCovector_def, ContinuousLinearMap.smulRight_apply] at h
  exact eq_sub_of_add_eq' h

section BasisContractions
variable {ι : Type*} [Fintype ι] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- Finite-basis Euler contraction identity: `∑ a, e^a ∧ (ι_{e_a} φ) = (k + 1) • φ`. -/
theorem sum_wedgeCovector_curryLeft {k : ℕ} (b : Module.Basis ι 𝕜 E)
    (φ : E [⋀^Fin (k + 1)]→L[𝕜] F) :
    ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (φ.curryLeft (b a)) =
      ((k + 1 : ℕ) : 𝕜) • φ := by
  let f : E →L[𝕜] E [⋀^Fin k]→L[𝕜] F :=
    ∑ a : ι, (b.coord a).toContinuousLinearMap.smulRight (φ.curryLeft (b a))
  have hf : f = curryLeft φ := by
    ext x v
    simp only [f, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    have hsum := _root_.map_sum (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) φ)
      (fun a ↦ b.repr x a • b a) Finset.univ
    rw [← b.sum_repr x] at hsum; simpa [curryLeftLI_apply, sum_apply, _root_.map_smul,
      smul_apply] using congrArg (fun ψ ↦ ψ v) hsum.symm
  have hL : ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (φ.curryLeft (b a)) =
      alternatizeUncurryFin f := by
    simp only [wedgeCovector_def, ← alternatizeUncurryFinCLM_apply]
    rw [← _root_.map_sum (alternatizeUncurryFinCLM 𝕜 E F)]
  rw [hL, hf, alternatizeUncurryFin_curryLeft, Nat.cast_smul_eq_nsmul]

/-- Iterated finite-basis wedge-contraction identity for `(k + 2)`-forms. -/
theorem sum_wedgeCovector_curryLeft_curryLeft {k : ℕ} (b : Module.Basis ι 𝕜 E)
    (φ : E [⋀^Fin (k + 2)]→L[𝕜] F) (u : E) :
    ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap ((φ.curryLeft (b a)).curryLeft u) =
      φ.curryLeft u - (∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap
        (φ.curryLeft (b a))).curryLeft u := by
  have hterm (a : ι) : wedgeCovector (b.coord a).toContinuousLinearMap
      ((φ.curryLeft (b a)).curryLeft u) = b.coord a u • φ.curryLeft (b a) -
        (wedgeCovector (b.coord a).toContinuousLinearMap (φ.curryLeft (b a))).curryLeft u := by
    rw [curryLeft_wedgeCovector, LinearMap.coe_toContinuousLinearMap']; abel
  simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
  · ext v; have hsum := _root_.map_sum (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) φ)
      (fun a ↦ b.repr u a • b a) Finset.univ
    rw [← b.sum_repr u] at hsum; simpa [curryLeftLI_apply, Module.Basis.coord_apply,
      _root_.map_smul] using congrArg (fun ψ ↦ ψ v) hsum.symm
  · ext v; simp only [curryLeft_apply_apply, sum_apply]

/-- Simplified iterated contraction: `∑ a, e^a ∧ (ι_u (ι_{e_a} φ)) = -((k + 1) : 𝕜) • (ι_u φ)`. -/
theorem sum_wedgeCovector_curryLeft_curryLeft_eq_neg_smul {k : ℕ} (b : Module.Basis ι 𝕜 E)
    (φ : E [⋀^Fin (k + 2)]→L[𝕜] F) (u : E) :
    ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap ((φ.curryLeft (b a)).curryLeft u) =
      -((k + 1 : ℕ) : 𝕜) • φ.curryLeft u := by
  rw [sum_wedgeCovector_curryLeft_curryLeft, sum_wedgeCovector_curryLeft, curryLeft_smul]
  change φ.curryLeft u - ((k + 1 + 1 : ℕ) : 𝕜) • φ.curryLeft u = -((k + 1 : ℕ) : 𝕜) • _
  nth_rw 1 [← one_smul 𝕜 (φ.curryLeft u)]; rw [← sub_smul]; congr 1; push_cast; ring

/-- Euler contraction identity specialized to `3`-forms: `∑ a, e^a ∧ (ι_{e_a} Ψ) = 3 • Ψ`. -/
theorem sum_wedgeCovector_curryLeft_three (b : Module.Basis ι 𝕜 E) (Ψ : E [⋀^Fin 3]→L[𝕜] F) :
    ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (Ψ.curryLeft (b a)) = (3 : 𝕜) • Ψ :=
  by simpa using sum_wedgeCovector_curryLeft (k := 2) b Ψ

/-- Reconstruct a `3`-form `(1 / 3) • ∑ a, e^a ∧ ψ_a` from a family of `2`-forms `ψ`. -/
def threeFormOfTwoForms (b : Module.Basis ι 𝕜 E) (ψ : ι → E [⋀^Fin 2]→L[𝕜] F) :
    E [⋀^Fin 3]→L[𝕜] F :=
  (1 / 3 : 𝕜) • ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (ψ a)

/-- Definitional unfolding of `ContinuousAlternatingMap.threeFormOfTwoForms`. -/
theorem threeFormOfTwoForms_def (b : Module.Basis ι 𝕜 E) (ψ : ι → E [⋀^Fin 2]→L[𝕜] F) :
    threeFormOfTwoForms b ψ =
      (1 / 3 : 𝕜) • ∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (ψ a) :=
  threeFormOfTwoForms.eq_def b ψ

/-- If `∀ a c, (ψ c).curryLeft (b a) = -(ψ a).curryLeft (b c)`, then contracting
`threeFormOfTwoForms b ψ` with `b c` recovers `ψ c`. -/
theorem curryLeft_threeFormOfTwoForms [CharZero 𝕜] (b : Module.Basis ι 𝕜 E)
    (ψ : ι → E [⋀^Fin 2]→L[𝕜] F)
    (hψ : ∀ a c, (ψ c).curryLeft (b a) = -(ψ a).curryLeft (b c)) (c : ι) :
    (threeFormOfTwoForms b ψ).curryLeft (b c) = ψ c := by
  classical
  rw [threeFormOfTwoForms_def, curryLeft_smul]
  change (1 / 3 : 𝕜) •
      (∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (ψ a)).curryLeft (b c) = ψ c
  have hcur : (∑ a : ι, wedgeCovector (b.coord a).toContinuousLinearMap (ψ a)).curryLeft (b c) =
      ∑ a : ι, (wedgeCovector (b.coord a).toContinuousLinearMap (ψ a)).curryLeft (b c) := by
    ext v; simp [curryLeft_apply_apply]
  have hterm (a : ι) : (wedgeCovector (b.coord a).toContinuousLinearMap (ψ a)).curryLeft (b c) =
      (if a = c then (1 : 𝕜) else 0) • ψ a +
        wedgeCovector (b.coord a).toContinuousLinearMap ((ψ c).curryLeft (b a)) := by
    rw [curryLeft_wedgeCovector, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, hψ c a, wedgeCovector_neg_right, sub_neg_eq_add]
    congr 1; by_cases hac : a = c <;> simp [hac, Ne.symm]
  rw [hcur]; simp_rw [hterm, Finset.sum_add_distrib]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_wedgeCovector_curryLeft (k := 1) b (ψ c)]
  have h3 : ψ c + ((1 + 1 : ℕ) : 𝕜) • ψ c = (3 : 𝕜) • ψ c := by
    nth_rw 1 [← one_smul 𝕜 (ψ c)]; rw [← add_smul]; congr 1; push_cast; ring
  rw [h3, smul_smul, one_div_mul_cancel (by norm_num : (3 : 𝕜) ≠ 0), one_smul]

end BasisContractions
end WedgeInterior
end ContinuousAlternatingMap

/-! ### 3. Cartan's First Structure Equation and Connection Formula -/

namespace IsLocalFrameOn

/-- Lower the smoothness regularity of a local frame along `n ≤ m`. -/
theorem of_le {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    {s : ι → Π x, V x} {u : Set M} {m n : ℕ∞ω} (hs : IsLocalFrameOn I F m s u) (hmn : n ≤ m) :
    IsLocalFrameOn I F n s u :=
  ⟨hs.linearIndependent, hs.generating, fun i ↦ (hs.contMDiffOn i).of_le hmn⟩

section CoframeAndTorsion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} {s : ι → Π x : M, TangentSpace I x} {u : Set M}

/-- Dual coframe `1`-form `θ^j` associated to a local tangent frame `s` on `u`. -/
def dualCoframeForm (hs : IsLocalFrameOn I E 2 s u) (j : ι) : TauCeti.RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (hs.coeff j x).toContinuousLinearMap

/-- Definitional characterization of `IsLocalFrameOn.dualCoframeForm`. -/
theorem dualCoframeForm_def (hs : IsLocalFrameOn I E 2 s u) (j : ι) :
    hs.dualCoframeForm j = fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace I x) ℝ (0 : Fin 1) (hs.coeff j x).toContinuousLinearMap := by
  funext x; rw [dualCoframeForm.eq_def]

/-- Evaluation of the dual coframe `1`-form `θ^j`. -/
@[simp]
theorem dualCoframeForm_apply (hs : IsLocalFrameOn I E 2 s u) (j : ι) (x : M)
    (v : Fin 1 → TangentSpace I x) : hs.dualCoframeForm j x v = hs.coeff j x (v 0) := by
  rw [dualCoframeForm_def]; rfl

/-- Biorthogonality of the dual coframe `1`-forms on the frame vectors over `u`. -/
theorem dualCoframeForm_self (hs : IsLocalFrameOn I E 2 s u) [DecidableEq ι] {x : M}
    (hx : x ∈ u) (j l : ι) : hs.dualCoframeForm j x ![s l x] = if j = l then 1 else 0 := by
  rw [dualCoframeForm_apply, Matrix.cons_val_zero, hs.coeff_apply_of_mem hx (s l),
    ← hs.toBasisAt_coe hx l, Module.Basis.repr_self_apply]
  by_cases h : j = l <;> simp [h, Ne.symm]

/-- On an open frame domain `u` of a `C²` manifold, each dual coframe `1`-form `θ^j` is `C¹`. -/
theorem contMDiffAt_dualCoframeForm (hs : IsLocalFrameOn I E 2 s u) [IsManifold I 2 M]
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (j : ι) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (hs.dualCoframeForm j y)) x := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  let : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_continuousAlternatingMap_apply.2 fun v ↦ ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hdir : CMDiff[e.baseSet] 1 (T% (fun y ↦ e.symmL ℝ y (v 0))) := fun y hy ↦
    ((e.contMDiffAt_symmL hy).clm_bundle_apply
      (by rw [contMDiffAt_section_iff]; exact contMDiffAt_const)).contMDiffWithinAt
  have hc := (hs.mono inter_subset_left).contMDiffOn_coeff (hu.inter e.open_baseSet) one_le_two
    (hdir.mono inter_subset_right) j
  refine (hc.contMDiffAt ((hu.inter e.open_baseSet).mem_nhds ⟨hx, he⟩)).congr_of_eventuallyEq ?_
  filter_upwards [(hu.inter e.open_baseSet).mem_nhds ⟨hx, he⟩] with y hy
  have hy' : y ∈ u ∩ (chartAt H x).source := hy
  simp [ContinuousAlternatingMap.inCoordinates, dualCoframeForm, IsLocalFrameOn.coeff,
    hy.1, hy', e]; rfl

private def torsionAlt2 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] ℝ) (B : V →L[ℝ] V →L[ℝ] V) (hB : ∀ v, B v v = 0) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    { toFun := fun u ↦ L (B (u 0) (u 1))
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp
      map_eq_zero_of_eq' := fun _ i j h hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp_all }

/-- Torsion `2`-form `T^l(v, w) := θ^l(T(v, w))` of `cov` in a local frame `s`. -/
def torsionTwoForm (hs : IsLocalFrameOn I E 2 s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [IsManifold I 2 M] (l : ι) :
    TauCeti.RoughForm I M ℝ 2 :=
  fun x ↦ torsionAlt2 (hs.coeff l x) (cov.torsion x) cov.torsion_self

/-- Evaluation of the torsion `2`-form `T^l` on a pair of tangent vectors. -/
@[simp]
theorem torsionTwoForm_apply (hs : IsLocalFrameOn I E 2 s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [IsManifold I 2 M] (l : ι)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    hs.torsionTwoForm cov l x v = hs.coeff l x (cov.torsion x (v 0) (v 1)) := by
  rw [torsionTwoForm.eq_def, torsionAlt2.eq_def]; simp

private lemma fin2_alt_eq_of_basis {ι' : Type*} [Finite ι']
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : Module.Basis ι' ℝ V) {A B : V [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a c : ι', A ![b a, b c] = B ![b a, b c]) (v w : V) : A ![v, w] = B ![v, w] := by
  let : Fintype ι' := Fintype.ofFinite ι'
  have expand (C : V [⋀^Fin 2]→L[ℝ] ℝ) :
      C ![v, w] = ∑ a : ι', ∑ c : ι', b.repr v a * b.repr w c * C ![b a, b c] := by
    have h1 : C ![v, w] = ∑ a : ι', b.repr v a * C ![b a, w] := by
      conv_lhs => rw [← b.sum_repr v]
      simpa [ContinuousAlternatingMap.sum_apply, map_smul, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] using congrArg (fun φ : V [⋀^Fin 1]→L[ℝ] ℝ ↦ φ ![w])
          (map_sum C.curryLeftTopological (fun a ↦ b.repr v a • b a) Finset.univ)
    rw [h1]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    let L : V →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm
      (C.curryLeftTopological (b a))
    have hL (u : V) : L u = C ![b a, u] := by
      simp [L, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
        Matrix.vec_single_eq_const]
    rw [show C ![b a, w] = ∑ c : ι', b.repr w c * C ![b a, b c] from by
      conv_lhs => rw [← hL w, ← b.sum_repr w]
      rw [map_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, smul_eq_mul, hL],
      Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [expand A, expand B]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun c _ ↦ by rw [h a c]

/-- **Cartan's first structure equation**: `T^l = dθ^l + ∑ j, ω^l_j ∧ θ^j` on open `u`. -/
theorem torsionTwoForm_eq_mextDeriv_add_wedge (hs : IsLocalFrameOn I E 2 s u)
    [Fintype ι] [IsManifold I 2 M]
    (hu : IsOpen u) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {x : M} (hx : x ∈ u) (l : ι) (v w : TangentSpace I x) :
    hs.torsionTwoForm cov l x ![v, w] =
      (TauCeti.mextDeriv (hs.dualCoframeForm l) +
        ∑ j, (hs.connectionForm cov j l).wedge (hs.dualCoframeForm j)) x ![v, w] := by
  classical
  have hbasis (a b : ι) : hs.torsionTwoForm cov l x ![s a x, s b x] =
      (TauCeti.mextDeriv (hs.dualCoframeForm l) +
        ∑ j, (hs.connectionForm cov j l).wedge (hs.dualCoframeForm j)) x ![s a x, s b x] := by
    have ha := ((hs.contMDiffAt hu hx a).of_le one_le_two).mdifferentiableAt one_ne_zero
    have hb := ((hs.contMDiffAt hu hx b).of_le one_le_two).mdifferentiableAt one_ne_zero
    have hθl := (hs.contMDiffAt_dualCoframeForm hu hx l).mdifferentiableAt one_ne_zero
    have hconst (c : ι) : mvfderiv I (fun y ↦ hs.dualCoframeForm l y ![s c y]) x = 0 := by
      have hev : (fun y ↦ hs.dualCoframeForm l y ![s c y]) =ᶠ[𝓝 x]
          fun _ ↦ if l = c then (1 : ℝ) else 0 :=
        Filter.eventually_of_mem (hu.mem_nhds hx) fun y hy ↦ hs.dualCoframeForm_self hy l c
      rw [hev.mvfderiv_eq, mvfderiv_const]
    have hd := TauCeti.mextDeriv_apply_one hθl ha hb
    rw [hconst b, hconst a, zero_apply, zero_apply, sub_zero, zero_sub, dualCoframeForm_apply,
      Matrix.cons_val_zero] at hd
    have hwedge : (∑ j, (hs.connectionForm cov j l).wedge (hs.dualCoframeForm j)) x
        ![s a x, s b x] = hs.coeff l x (cov (s b) x (s a x)) -
          hs.coeff l x (cov (s a) x (s b x)) := by simp [hs.dualCoframeForm_self hx]
    rw [torsionTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      cov.torsion_apply ha hb, map_sub, map_sub, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, hd, hwedge]; ring
  refine fin2_alt_eq_of_basis (hs.toBasisAt hx) (fun a b ↦ ?_) v w
  simpa only [hs.toBasisAt_coe hx] using hbasis a b

end CoframeAndTorsion

section MetricConnectionForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {s : ι → Π x : M, TangentSpace I x} {u : Set M}

/-- The lowered connection `1`-form `ω_{ab}(v) := g(s_a, ∇_v s_b)`. -/
def lowerConnectionForm (_hs : IsLocalFrameOn I E 2 s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) :
    TauCeti.RoughForm I M ℝ 1 := fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
  (TangentSpace I x) ℝ (0 : Fin 1) ((g x (s a x)).comp (cov (s b) x))

/-- Pointwise evaluation of `IsLocalFrameOn.lowerConnectionForm`. -/
@[simp]
theorem lowerConnectionForm_apply (hs : IsLocalFrameOn I E 2 s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    hs.lowerConnectionForm cov g a b x v = g x (s a x) (cov (s b) x (v 0)) := by
  rw [lowerConnectionForm.eq_def]; rfl

/-- Expanding `ω_{ab}` in terms of `hs.connectionForm`: `ω_{ab} = ∑ c, g(s_a, s_c) • ω^c_b`. -/
theorem lowerConnectionForm_eq_sum (hs : IsLocalFrameOn I E 2 s u) [Fintype ι]
    [FiniteDimensional ℝ E] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} (hx : x ∈ u) (a b : ι) (v : TangentSpace I x) :
    hs.lowerConnectionForm cov g a b x ![v] =
      ∑ c, g x (s a x) (s c x) • hs.connectionForm cov b c x ![v] := by
  rw [lowerConnectionForm_apply]; change g x (s a x) (cov (s b) x v) = _
  conv_lhs => rw [hs.coeff_sum_eq (fun y ↦ cov (s b) y v) hx]
  simp only [map_sum, map_smul, smul_eq_mul, IsLocalFrameOn.connectionForm_apply,
    Matrix.cons_val_zero]; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- Under metric compatibility, `ω_{ab}(v) + ω_{ba}(v) = d(g(s_a, s_b))(v)`. -/
theorem lowerConnectionForm_add_swap (hs : IsLocalFrameOn I E 2 s u) (hu : IsOpen u)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsMetricCompatible cov) {x : M} (hx : x ∈ u) (a b : ι) (v : TangentSpace I x) :
    hs.lowerConnectionForm cov g a b x ![v] + hs.lowerConnectionForm cov g b a x ![v] =
      mvfderiv I (fun y ↦ g y (s a y) (s b y)) x v := by
  have ha := ((hs.contMDiffAt hu hx a).of_le one_le_two).mdifferentiableAt one_ne_zero
  have hb := ((hs.contMDiffAt hu hx b).of_le one_le_two).mdifferentiableAt one_ne_zero
  rw [hg.mvfderiv_eq ha hb v, g.apply_comm x (cov (s a) x v) (s b x), add_comm,
    lowerConnectionForm_apply, lowerConnectionForm_apply, Matrix.cons_val_zero]

/-- If `g(s_a, s_b)` is constant on `u` and `cov` is metric-compatible, `ω_{ab} = -ω_{ba}`. -/
theorem lowerConnectionForm_antisymm (hs : IsLocalFrameOn I E 2 s u) (hu : IsOpen u)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsMetricCompatible cov) {x : M} (hx : x ∈ u) (a b : ι) {c : ℝ}
    (hconst : ∀ y ∈ u, g y (s a y) (s b y) = c) :
    hs.lowerConnectionForm cov g a b x = -hs.lowerConnectionForm cov g b a x := by
  ext v; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hmv : mvfderiv I (fun y ↦ g y (s a y) (s b y)) x (v 0) = 0 := by
    rw [Filter.EventuallyEq.mvfderiv_eq (Filter.eventually_of_mem (hu.mem_nhds hx) fun y hy ↦
      hconst y hy), mvfderiv_const, zero_apply]
  rw [hv, ContinuousAlternatingMap.neg_apply]
  exact eq_neg_of_add_eq_zero_left
    (by simpa [hmv] using hs.lowerConnectionForm_add_swap hu hg hx a b (v 0))

omit [IsManifold I ∞ M] in
private lemma inChartAt_sum {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k : ℕ}
    {α : Type*} (t : Finset α) (φ : α → TauCeti.RoughForm I M F' k) (x₀ : M) :
    (∑ i ∈ t, φ i).inChartAt x₀ = ∑ i ∈ t, (φ i).inChartAt x₀ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      TauCeti.RoughForm.inChartAt_add, ih]

private lemma mextDeriv_sum_at {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k : ℕ}
    {α : Type*} (t : Finset α) (φ : α → TauCeti.RoughForm I M F' k) (x : M)
    (hφ : ∀ i ∈ t,
      DifferentiableWithinAt ℝ ((φ i).inChartAt x) (Set.range I) (extChartAt I x x)) :
    TauCeti.mextDeriv (∑ i ∈ t, φ i) x = ∑ i ∈ t, TauCeti.mextDeriv (φ i) x := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hrest : ∀ j ∈ t, DifferentiableWithinAt ℝ ((φ j).inChartAt x) (Set.range I)
        (extChartAt I x x) := fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hsum_diff : DifferentiableWithinAt ℝ ((∑ j ∈ t, φ j).inChartAt x) (Set.range I)
        (extChartAt I x x) := by
      rw [inChartAt_sum, Finset.sum_fn]
      exact DifferentiableWithinAt.fun_sum fun j hj ↦ hrest j hj
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      TauCeti.mextDeriv_add (hφ i (Finset.mem_insert_self i t)) hsum_diff, ih hrest]

/-- **Benn--Tucker Koszul-in-frame formula**: for metric-compatible `cov` and constant pairing
`g(s_a, s_b) = η a b` on `u`, `2 ω_{ab} = ι_{s_b}(de_a - T_a) - ι_{s_a}(de_b - T_b) +
∑ c, (ι_{s_a} ι_{s_b}(de_c - T_c)) θ^c`. -/
theorem two_mul_lowerConnectionForm_eq (hs : IsLocalFrameOn I E 2 s u)
    [Fintype ι] [FiniteDimensional ℝ E] (hu : IsOpen u)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsMetricCompatible cov) {x : M} (hx : x ∈ u)
    (η : ι → ι → ℝ) (hη : ∀ y ∈ u, ∀ a b, g y (s a y) (s b y) = η a b)
    (a b : ι) (v : TangentSpace I x) :
    let e_lower : ι → TauCeti.RoughForm I M ℝ 1 := fun c ↦ ∑ k, η c k • hs.dualCoframeForm k
    let T_lower : ι → TauCeti.RoughForm I M ℝ 2 := fun c ↦ ∑ k, η c k • hs.torsionTwoForm cov k
    2 * hs.lowerConnectionForm cov g a b x ![v] =
      ((TauCeti.mextDeriv (e_lower a) - T_lower a).interior (s b) -
        (TauCeti.mextDeriv (e_lower b) - T_lower b).interior (s a) +
        ∑ c, (((TauCeti.mextDeriv (e_lower c) - T_lower c).interior (s b)).interior (s a) x ![] •
          hs.dualCoframeForm c)) x ![v] := by
  classical
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp); dsimp only
  let e_lower : ι → TauCeti.RoughForm I M ℝ 1 := fun c ↦ ∑ k, η c k • hs.dualCoframeForm k
  let T_lower : ι → TauCeti.RoughForm I M ℝ 2 := fun c ↦ ∑ k, η c k • hs.torsionTwoForm cov k
  have hmext_e (c : ι) : TauCeti.mextDeriv (e_lower c) x =
      ∑ k, η c k • TauCeti.mextDeriv (hs.dualCoframeForm k) x := by
    rw [mextDeriv_sum_at Finset.univ _ x fun k _ ↦ by
      rw [TauCeti.RoughForm.inChartAt_smul]
      exact ((hs.dualCoframeForm k).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        ((hs.contMDiffAt_dualCoframeForm hu hx k).mdifferentiableAt one_ne_zero)).const_smul _]
    simp only [TauCeti.mextDeriv_smul, Pi.smul_apply]
  have hPhi (c : ι) (p q : TangentSpace I x) : (TauCeti.mextDeriv (e_lower c) - T_lower c) x
      ![p, q] = ∑ j, (hs.lowerConnectionForm cov g c j x ![q] * hs.dualCoframeForm j x ![p] -
        hs.lowerConnectionForm cov g c j x ![p] * hs.dualCoframeForm j x ![q]) := by
    have hT : T_lower c x ![p, q] = ∑ k, η c k • (TauCeti.mextDeriv (hs.dualCoframeForm k) x
        ![p, q] + ∑ j, ((hs.connectionForm cov j k).wedge (hs.dualCoframeForm j)) x ![p, q]) := by
      simp only [T_lower, Finset.sum_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (η c k * ·)
        (by simpa using hs.torsionTwoForm_eq_mextDeriv_add_wedge hu cov hx k p q)
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hmext_e c, hT,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.RoughForm.wedge_apply_one_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hj (j : ι) : ∑ k : ι, η c k * (hs.connectionForm cov j k x ![p] *
          hs.dualCoframeForm j x ![q] - hs.connectionForm cov j k x ![q] *
          hs.dualCoframeForm j x ![p]) = hs.lowerConnectionForm cov g c j x ![p] *
          hs.dualCoframeForm j x ![q] - hs.lowerConnectionForm cov g c j x ![q] *
          hs.dualCoframeForm j x ![p] := by
      have hsum_v (w : TangentSpace I x) : hs.lowerConnectionForm cov g c j x ![w] =
          ∑ k, η c k * hs.connectionForm cov j k x ![w] := by
        simp only [hs.lowerConnectionForm_eq_sum cov g hx c j w, hη x hx c, smul_eq_mul]
      rw [hsum_v p, hsum_v q, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hj, sub_add_cancel_left, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hPhi_basis (c d e : ι) : TauCeti.mextDeriv (e_lower c) x ![s d x, s e x] -
      T_lower c x ![s d x, s e x] = hs.lowerConnectionForm cov g c d x ![s e x] -
        hs.lowerConnectionForm cov g c e x ![s d x] := by
    simpa only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hs.dualCoframeForm_self hx,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using hPhi c (s d x) (s e x)
  have hanti (p q : ι) (w' : TangentSpace I x) :
      hs.lowerConnectionForm cov g p q x ![w'] = -hs.lowerConnectionForm cov g q p x ![w'] := by
    simpa [ContinuousAlternatingMap.neg_apply] using congrArg (fun φ ↦ φ ![w'])
      (hs.lowerConnectionForm_antisymm hu hg hx p q fun y hy ↦ hη y hy p q)
  let R : TauCeti.RoughForm I M ℝ 1 :=
    (TauCeti.mextDeriv (e_lower a) - T_lower a).interior (s b) -
      (TauCeti.mextDeriv (e_lower b) - T_lower b).interior (s a) + ∑ c, (((TauCeti.mextDeriv
        (e_lower c) - T_lower c).interior (s b)).interior (s a) x ![] • hs.dualCoframeForm c)
  have hbasis (d : ι) : 2 * hs.lowerConnectionForm cov g a b x ![s d x] = R x ![s d x] := by
    simp only [R, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.sum_apply, TauCeti.RoughForm.interior_apply, hPhi_basis,
      Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      hs.dualCoframeForm_self hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hanti b a (s d x), hanti d b (s a x), hanti d a (s b x)]; ring
  have heval (φ : TauCeti.RoughForm I M ℝ 1) : φ x ![v] = ∑ d, hs.coeff d x v * φ x ![s d x] := by
    rw [← TauCeti.RoughForm.eval_apply]; conv_lhs => rw [hs.coeff_sum_eq (fun _ ↦ v) hx]
    simp only [map_sum, map_smul, smul_eq_mul, TauCeti.RoughForm.eval_apply]
  rw [heval (hs.lowerConnectionForm cov g a b), heval R, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [← hbasis d, mul_left_comm]

end MetricConnectionForm
end IsLocalFrameOn

/-! ### 4. Non-Vacuity Witness on `Opens (Fin 3 → ℝ)` -/

namespace PseudoRiemannian

private def lorentzBilin3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -u 0 * v 0 + u 1 * v 1 + u 2 * v 2
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext _; simp; ring
      map_smul' := fun _ _ ↦ by ext _; simp; ring }

private def torsionSkew3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            ![-(y 1 * v 2 - y 2 * v 1), -(y 0 * v 2 - y 2 * v 0), y 0 * v 1 - y 1 * v 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun _ _ ↦ by ext _ i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext _ i; fin_cases i <;> simp <;> ring }

/-- Non-vacuity witness on `(⊤ : Opens (Fin 3 → ℝ))`: a Lorentzian metric `g`, coordinate frame
`s`, and metric-compatible connection `cov` satisfying Cartan's first structure equation,
connection antisymmetry, the Benn--Tucker formula, and a nonzero skew torsion `3`-form. -/
theorem exists_lorentz3_skewTorsion_cartanWitness :
    let U : TopologicalSpace.Opens (Fin 3 → ℝ) := ⊤
    let η : Fin 3 → Fin 3 → ℝ := fun a c ↦ if a = c then ![-1, 1, 1] a else 0
    ∃ (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := U))
      (cov : CovariantDerivative 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)))
      (s : Fin 3 → Π x : U, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
      (hs : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2 s Set.univ),
      g.IsMetricCompatible cov ∧
      (∀ (x : U) (l : Fin 3) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x),
        hs.torsionTwoForm cov l x ![v, w] =
          (TauCeti.mextDeriv (hs.dualCoframeForm l) +
            ∑ j, (hs.connectionForm cov j l).wedge (hs.dualCoframeForm j)) x ![v, w]) ∧
      (∀ (x : U) (a b : Fin 3),
        hs.lowerConnectionForm cov g a b x = -hs.lowerConnectionForm cov g b a x) ∧
      (∀ (x : U) (a b : Fin 3) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x),
        let e_lower := fun c ↦ ∑ k, η c k • hs.dualCoframeForm k
        let T_lower := fun c ↦ ∑ k, η c k • hs.torsionTwoForm cov k
        2 * hs.lowerConnectionForm cov g a b x ![v] =
          ((TauCeti.mextDeriv (e_lower a) - T_lower a).interior (s b) -
            (TauCeti.mextDeriv (e_lower b) - T_lower b).interior (s a) +
            ∑ c, (((TauCeti.mextDeriv (e_lower c) - T_lower c).interior (s b)).interior
              (s a) x ![] • hs.dualCoframeForm c)) x ![v]) ∧
      (∃ (x : U) (Ψ : (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ),
        Ψ ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] ≠ 0 ∧
        ∀ a : Fin 3,
          (Ψ.curryLeft (Pi.single a 1)) ![Pi.single (a + 1) 1, Pi.single (a + 2) 1] =
            ∑ c : Fin 3, η a c *
              hs.torsionTwoForm cov c x ![s (a + 1) x, s (a + 2) x]) := by
  let U : TopologicalSpace.Opens (Fin 3 → ℝ) := ⊤
  let η : Fin 3 → Fin 3 → ℝ := fun a c ↦ if a = c then ![-1, 1, 1] a else 0
  have hlor (u v : Fin 3 → ℝ) : lorentzBilin3 u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl
  have hsymm : ∀ x ∈ U, lorentzBilin3.toBilinForm.IsSymm := fun _ _ ↦ ⟨fun _ _ ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, hlor]; ring⟩
  have hsep : ∀ u : Fin 3 → ℝ, (∀ v, lorentzBilin3 u v = 0) → u = 0 := fun u hu ↦ by
    ext i; have hi := hu (Pi.single i 1); fin_cases i <;> simp [hlor] at hi <;> simpa using hi
  have hnd : ∀ x ∈ U, lorentzBilin3.toBilinForm.Nondegenerate := fun _ _ ↦ ⟨hsep, fun v hv ↦
    hsep v fun u ↦ by rw [← hv u]; simp only [ContinuousLinearMap.toBilinForm_apply, hlor]; ring⟩
  let g := nondegenerateMetricOfContDiffOn U (fun _ ↦ lorentzBilin3) contDiffOn_const hsymm hnd
  let b := Pi.basisFun ℝ (Fin 3); let X : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun i _ ↦ b i
  let θ : Fin 3 → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    fun i _ ↦ (b.coord i).toContinuousLinearMap
  have hdual : ∀ x ∈ U, ∀ i j : Fin 3, θ i x (X j x) = if i = j then 1 else 0 := fun _ _ i j ↦ by
    simp only [θ, X, b, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]; by_cases h : i = j <;> simp [h, Ne.symm]
  have hspan : ∀ x ∈ U, ∀ v : Fin 3 → ℝ, ∑ i : Fin 3, θ i x v • X i x = v :=
    fun _ _ v ↦ by simp [θ, X, b.sum_repr]
  let s_vec : Fin 3 → Π x : U, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
    fun i ↦ opensVectorField U (X i) contDiffOn_const
  let hsInf := opensLocalFrame U X (fun _ ↦ contDiffOn_const) θ hdual hspan
  let hs : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2 s_vec Set.univ := hsInf.of_le (by simp)
  let B : Π x : U, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x := fun x ↦ (openToModel U x).symm.arrowCongr
    ((openToModel U x).symm.arrowCongr (openToModel U x).symm) torsionSkew3
  let cov₀ := g.leviCivitaConnection
  let cov : CovariantDerivative 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) :=
    ⟨fun σ x ↦ cov₀ σ x + B x (σ x), cov₀.isCovariantDerivativeOnUniv.add_one_form B⟩
  have hlc : g.IsLeviCivitaConnection cov₀ := g.isLeviCivitaConnection_leviCivitaConnection
  have hcompat : g.IsMetricCompatible cov := g.isMetricCompatible_def.mpr fun x Y Z hY hZ v ↦ by
    rw [hlc.isMetricCompatible.mvfderiv_eq hY hZ v]
    change _ = g x (cov₀ Y x v + B x (Y x) v) (Z x) + g x (Y x) (cov₀ Z x v + B x (Z x) v)
    simp only [map_add, add_apply]
    have hzero : g x (B x (Y x) v) (Z x) + g x (Y x) (B x (Z x) v) = 0 := by
      have hB_open (u w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
          openToModel U x (B x u w) = torsionSkew3 (openToModel U x u) (openToModel U x w) :=
        (openToModel U x).apply_symm_apply _
      have h1 : g x (B x (Y x) v) (Z x) = lorentzBilin3
          (torsionSkew3 (openToModel U x (Y x)) (openToModel U x v)) (openToModel U x (Z x)) := by
        rw [nondegenerateMetricOfContDiffOn_apply]
        exact congrArg₂ (fun a b ↦ lorentzBilin3 a b)
          (by rw [← openToModel_apply U x (B x (Y x) v), hB_open])
          (openToModel_apply U x (Z x)).symm
      have h2 : g x (Y x) (B x (Z x) v) = lorentzBilin3 (openToModel U x (Y x))
          (torsionSkew3 (openToModel U x (Z x)) (openToModel U x v)) := by
        rw [nondegenerateMetricOfContDiffOn_apply]
        exact congrArg₂ (fun a b ↦ lorentzBilin3 a b) (openToModel_apply U x (Y x)).symm
          (by rw [← openToModel_apply U x (B x (Z x) v), hB_open])
      rw [h1, h2, hlor, hlor]; simp [torsionSkew3]; ring
    linarith
  have hconst_pair : ∀ y ∈ (Set.univ : Set U), ∀ i j : Fin 3,
      g y (s_vec i y) (s_vec j y) = η i j := fun y _ i j ↦ by
    rw [nondegenerateMetricOfContDiffOn_apply]; simp only [s_vec, opensVectorField_apply, X, b,
      Pi.basisFun_apply, hlor, Pi.single_apply, η]; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨g, cov, s_vec, hs, hcompat,
    fun x l v w ↦ hs.torsionTwoForm_eq_mextDeriv_add_wedge isOpen_univ cov (Set.mem_univ x) l v w,
    fun x i j ↦ hs.lowerConnectionForm_antisymm isOpen_univ hcompat (Set.mem_univ x) i j
      (fun y hy ↦ hconst_pair y hy i j),
    fun x a b v ↦ hs.two_mul_lowerConnectionForm_eq isOpen_univ hcompat (Set.mem_univ x)
      η hconst_pair a b v, ?_⟩
  let x₀ : U := ⟨0, trivial⟩
  let T_lower : Fin 3 → (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ := fun a ↦ ∑ c : Fin 3, η a c •
    ((hs.torsionTwoForm cov c x₀).compContinuousLinearMap
      (openToModel U x₀).symm.toContinuousLinearMap)
  have hcomp_b (k : Fin 3) : (openToModel U x₀).symm (b k) = s_vec k x₀ := by
    simp only [s_vec, opensVectorField_apply, openToModel_symm_apply]; rfl
  have htors_val (a c d : Fin 3) : hs.torsionTwoForm cov c x₀ ![s_vec a x₀, s_vec d x₀] =
      θ c x₀.1 (torsionSkew3 (b d) (b a) - torsionSkew3 (b a) (b d)) := by
    have hs_diff (k : Fin 3) := ((hs.contMDiffAt isOpen_univ (Set.mem_univ x₀) k).of_le
      one_le_two).mdifferentiableAt one_ne_zero
    rw [hs.torsionTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      cov.torsion_apply (hs_diff a) (hs_diff d)]
    have hdiff_eq : cov (s_vec d) x₀ (s_vec a x₀) - cov (s_vec a) x₀ (s_vec d x₀) -
          mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (s_vec a) (s_vec d) x₀ =
        cov₀.torsion x₀ (s_vec a x₀) (s_vec d x₀) +
          (B x₀ (s_vec d x₀) (s_vec a x₀) - B x₀ (s_vec a x₀) (s_vec d x₀)) := by
      rw [cov₀.torsion_apply (hs_diff a) (hs_diff d)]
      change (cov₀ _ x₀ _ + B x₀ _ _) - (cov₀ _ x₀ _ + B x₀ _ _) - _ = _; abel
    have hB_coeff (p q : Fin 3) : hsInf.coeff c x₀ (B x₀ (s_vec p x₀) (s_vec q x₀)) =
        θ c x₀.1 (torsionSkew3 (b p) (b q)) := by
      have hB_eq : B x₀ (s_vec p x₀) (s_vec q x₀) =
          (openToModel U x₀).symm (torsionSkew3 (b p) (b q)) := by
        change (openToModel U x₀).symm (torsionSkew3 (openToModel U x₀ (s_vec p x₀))
          (openToModel U x₀ (s_vec q x₀))) = _
        rw [openToModel_apply, openToModel_apply]; simp only [s_vec, opensVectorField_apply, X]
      rw [hB_eq]; simpa [hsInf, openToModel_symm_apply] using opensLocalFrame_coeff_apply U X
        (fun _ ↦ contDiffOn_const) θ hdual hspan c x₀
        ((openToModel U x₀).symm (torsionSkew3 (b p) (b q)))
    change hsInf.coeff c x₀ _ = _
    rw [hdiff_eq, hlc.torsion, Pi.zero_apply, zero_apply, zero_apply, zero_add, map_sub,
      hB_coeff d a, hB_coeff a d, ← map_sub]
  have hT_eval (p q d' : Fin 3) : T_lower p ![b q, b d'] =
      ∑ k : Fin 3, η p k * θ k x₀.1 (torsionSkew3 (b d') (b q) - torsionSkew3 (b q) (b d')) := by
    simp only [T_lower, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (η p k * ·) ?_
    change hs.torsionTwoForm cov k x₀ (fun i ↦ (openToModel U x₀).symm (![b q, b d'] i)) = _
    rw [show (fun i ↦ (openToModel U x₀).symm (![b q, b d'] i)) = ![s_vec q x₀, s_vec d' x₀] from
        funext fun i ↦ by fin_cases i <;> dsimp <;> exact hcomp_b _]; exact htors_val q k d'
  have hskew (a c : Fin 3) : (T_lower c).curryLeft (b a) = -(T_lower a).curryLeft (b c) := by
    ext v; have expand (p q : Fin 3) (w0 : Fin 3 → ℝ) :
        (T_lower p).curryLeft (b q) ![w0] = ∑ d : Fin 3, w0 d * T_lower p ![b q, b d] := by
      let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ
        (0 : Fin 1)).symm ((T_lower p).curryLeft (b q))
      have hL (u : Fin 3 → ℝ) : L u = T_lower p ![b q, u] := by
        simp [L, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
          Matrix.vec_single_eq_const, ContinuousAlternatingMap.curryLeft_apply_apply]
      conv_lhs => rw [show ((T_lower p).curryLeft (b q)) ![w0] = L w0 from by
          rw [hL, ContinuousAlternatingMap.curryLeft_apply_apply], show w0 = ∑ d : Fin 3,
          (w0 d) • b d from by simpa [b, Pi.basisFun_equivFun] using (b.sum_repr w0).symm,
        map_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, smul_eq_mul, hL]
    rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, expand c a (v 0),
      ContinuousAlternatingMap.neg_apply, expand a c (v 0), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [hT_eval c a d, hT_eval a c d]
    fin_cases a <;> fin_cases c <;> fin_cases d <;>
      simp [η, θ, b, torsionSkew3, LinearMap.coe_toContinuousLinearMap'] <;> ring
  let Ψ := ContinuousAlternatingMap.threeFormOfTwoForms b T_lower
  have hΨ (a' : Fin 3) : Ψ.curryLeft (Pi.single a' 1) = T_lower a' := by
    simpa [b, Pi.basisFun_apply] using
      ContinuousAlternatingMap.curryLeft_threeFormOfTwoForms b T_lower hskew a'
  refine ⟨x₀, Ψ, ?_, ?_⟩
  · have h012 : Ψ ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] =
        T_lower 0 ![Pi.single 1 1, Pi.single 2 1] := by
      simpa [ContinuousAlternatingMap.curryLeft_apply_apply] using congrArg
        (fun φ : (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ φ ![Pi.single 1 1, Pi.single 2 1]) (hΨ 0)
    rw [h012, show ![Pi.single 1 (1 : ℝ), Pi.single 2 1] = ![b 1, b 2] from by
      simp [b, Pi.basisFun_apply], hT_eval 0 1 2]
    norm_num [η, θ, b, torsionSkew3, LinearMap.coe_toContinuousLinearMap']
  · intro a; rw [hΨ a]
    simp only [T_lower, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ congrArg (η a c * ·) ?_
    change hs.torsionTwoForm cov c x₀ (fun i ↦ (openToModel U x₀).symm
      (![Pi.single (a + 1) 1, Pi.single (a + 2) 1] i)) = _
    congr 1; funext i; fin_cases i <;> dsimp <;> simpa [b, Pi.basisFun_apply] using hcomp_b _

end PseudoRiemannian
