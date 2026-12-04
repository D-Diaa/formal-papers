module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import PaperLib.Geometry.Manifold.StatisticalManifold.DifferenceTensor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate Frames, Coordinate Metrics, and Coordinate Connections on Euclidean Open Sets

Intrinsic coordinate-frame differential geometry on open subsets
`U : Opens (EuclideanSpace ℝ (Fin d))`: canonical tangent-space identification
`openEuclideanTangentEquiv`, coordinate frame `coordTangentBasis` and dual frame
`coordTangentDual`, smooth nondegenerate coordinate metrics `coordMetric` and diagonal Lorentzian
signature criteria, the flat coordinate connection `flatOpenCovariantDerivative`, Christoffel
perturbations `coordCovariantDerivative` with explicit torsion, curvature, metric-derivative,
Levi-Civita, Ricci, scalar-curvature, metric Lie-derivative, and divergence formulas, and a
curved 2D warped-exponential Lorentzian witness.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Matrix Topology

namespace PseudoRiemannian

/-! ### 1. Coordinate Frame on an Open Euclidean Submanifold -/

section CoordinateFrame

variable {d : ℕ}

/-- Canonical continuous linear equivalence identifying the tangent space at `x : U` on an open
subset `U : Opens (EuclideanSpace ℝ (Fin d))` with the ambient Euclidean space. -/
def openEuclideanTangentEquiv (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `openEuclideanTangentEquiv`. -/
theorem openEuclideanTangentEquiv_def (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) :
    openEuclideanTangentEquiv U x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin d))) := by rfl

/-- Evaluation of `openEuclideanTangentEquiv` preserves the underlying coordinate vector. -/
theorem openEuclideanTangentEquiv_apply (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    openEuclideanTangentEquiv U x v = v := by
  rw [openEuclideanTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply]

/-- Evaluation of `(openEuclideanTangentEquiv U x).symm` preserves the underlying coordinate
vector. -/
theorem openEuclideanTangentEquiv_symm_apply (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (v : EuclideanSpace ℝ (Fin d)) :
    (openEuclideanTangentEquiv U x).symm v = v := by
  change (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x).symm
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin d))).symm v) = v
  rw [tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]

/-- Standard coordinate basis `∂_0, …, ∂_{d-1}` of the tangent space at `x : U`. -/
def coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) :
    Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
    (openEuclideanTangentEquiv U x).symm.toLinearEquiv

/-- Definitional unfolding of `coordTangentBasis`. -/
theorem coordTangentBasis_def (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) :
    coordTangentBasis U x =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
        (openEuclideanTangentEquiv U x).symm.toLinearEquiv := by rfl

/-- Evaluation of `coordTangentBasis` on a basis index. -/
theorem coordTangentBasis_apply (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) (i : Fin d) :
    coordTangentBasis U x i =
      (openEuclideanTangentEquiv U x).symm (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- `openEuclideanTangentEquiv` maps `coordTangentBasis U x i` to the standard Euclidean basis
vector `EuclideanSpace.basisFun (Fin d) ℝ i`. -/
@[simp]
theorem openEuclideanTangentEquiv_coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x : U) (i : Fin d) :
    openEuclideanTangentEquiv U x (coordTangentBasis U x i) =
      EuclideanSpace.basisFun (Fin d) ℝ i := by
  rw [coordTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinates of a tangent vector in `coordTangentBasis U x` agree with its Euclidean
coordinates under `openEuclideanTangentEquiv`. -/
@[simp]
theorem coordTangentBasis_repr (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (i : Fin d) :
    (coordTangentBasis U x).repr v i = (openEuclideanTangentEquiv U x v) i := by
  simp only [coordTangentBasis_def, Module.Basis.map_repr]; rfl

/-- Expanding `(openEuclideanTangentEquiv U x).symm w` in `coordTangentBasis`. -/
theorem openEuclideanTangentEquiv_symm_eq_sum (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (w : EuclideanSpace ℝ (Fin d)) :
    (openEuclideanTangentEquiv U x).symm w = ∑ i, w i • coordTangentBasis U x i := by
  have h := ((coordTangentBasis U x).sum_repr ((openEuclideanTangentEquiv U x).symm w)).symm
  simpa only [coordTangentBasis_repr, ContinuousLinearEquiv.apply_symm_apply] using h

/-- Coordinate dual frame `∑ j, Ginv i j • ∂_j` determined by an inverse metric matrix `Ginv`. -/
def coordTangentDual (Ginv : Matrix (Fin d) (Fin d) ℝ)
    (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) (i : Fin d) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  ∑ j, Ginv i j • coordTangentBasis U x j

/-- Definitional unfolding of `coordTangentDual`. -/
theorem coordTangentDual_def (Ginv : Matrix (Fin d) (Fin d) ℝ)
    (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) (i : Fin d) :
    coordTangentDual Ginv U x i = ∑ j, Ginv i j • coordTangentBasis U x j := by rfl

private def extendOpenSection (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Function.extend Subtype.val (fun z : U ↦ openEuclideanTangentEquiv U z (σ z)) 0 y

private def extendOpenScalar (U : Opens (EuclideanSpace ℝ (Fin d))) (f : U → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hy : y ∈ U then f ⟨y, hy⟩ else 0

private lemma extendOpenSection_mem {U : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    extendOpenSection U σ y = openEuclideanTangentEquiv U ⟨y, hy⟩ (σ ⟨y, hy⟩) :=
  Subtype.val_injective.extend_apply (fun z : U ↦ openEuclideanTangentEquiv U z (σ z)) 0 ⟨y, hy⟩

private lemma extendOpenScalar_mem {U : Opens (EuclideanSpace ℝ (Fin d))} (f : U → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    extendOpenScalar U f y = f ⟨y, hy⟩ := by
  unfold extendOpenScalar; split_ifs; rfl

private lemma open_chart_eventuallyEq {F : Type*} {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : U → F} {F_ext : EuclideanSpace ℝ (Fin d) → F} (hfeq : ∀ y : U, f y = F_ext y.1)
    (x : U) :
    (f ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm) =ᶠ[𝓝 x.1] F_ext := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  have hyt : y ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).target := by
    rw [Opens.extChartAt_opens_target]; exact hy
  rw [Function.comp_apply, hfeq, Opens.coe_extChartAt_symm_apply U x hyt,
    extChartAt_model_space_eq_id]
  rfl

private lemma contMDiffAt_open_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ∞ω} {f : U → F}
    {F_ext : EuclideanSpace ℝ (Fin d) → F} (hfeq : ∀ y : U, f y = F_ext y.1) {x : U} :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) n f x ↔ ContDiffAt ℝ n F_ext x.1 := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  constructor
  · intro hf
    have hc := contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp hf)
    rw [I.range_eq_univ, contDiffWithinAt_univ] at hc
    have hxchart : extChartAt I x x = x.1 := by
      simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.extend, I]
    rw [hxchart] at hc
    exact hc.congr_of_eventuallyEq (open_chart_eventuallyEq hfeq x).symm
  · intro hf
    exact (hf.contMDiffAt.comp x (contMDiff_subtype_val (I := I) (U := U) x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfeq)

private lemma mdifferentiableAt_open_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : U → F}
    {F_ext : EuclideanSpace ℝ (Fin d) → F} (hfeq : ∀ y : U, f y = F_ext y.1) {x : U} :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) f x ↔
      DifferentiableAt ℝ F_ext x.1 := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  constructor
  · intro hf
    have hm := (mdifferentiableWithinAt_iff.mp (hf.mdifferentiableWithinAt (s := Set.univ))).2
    have hcomp : (extChartAt 𝓘(ℝ, F) (f x) ∘ f ∘ (extChartAt I x).symm) =
        f ∘ (extChartAt I x).symm := rfl
    have hset : (extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I = Set.univ := by
      rw [Set.preimage_univ, Set.univ_inter, I.range_eq_univ]
    have hxchart : extChartAt I x x = x.1 := by
      simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.extend, I]
    rw [hcomp, hset, differentiableWithinAt_univ, hxchart] at hm
    exact hm.congr_of_eventuallyEq (open_chart_eventuallyEq hfeq x).symm
  · intro hf
    exact (hf.mdifferentiableAt.comp x
      ((contMDiff_subtype_val (I := I) (U := U) x).mdifferentiableAt
        one_ne_zero)).congr_of_eventuallyEq (Filter.Eventually.of_forall hfeq)

private lemma mvfderiv_open_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : U → F}
    {F_ext : EuclideanSpace ℝ (Fin d) → F} {x : U}
    (hf : DifferentiableAt ℝ F_ext x.1) (heq : ∀ y : U, f y = F_ext y.1)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x v =
      fderiv ℝ F_ext x.1 (openEuclideanTangentEquiv U x v) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  have hfeq : f =ᶠ[𝓝 x] (F_ext ∘ (Subtype.val : U → _)) := Filter.Eventually.of_forall heq
  rw [hfeq.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp x hf.mdifferentiableAt
      ((contMDiff_subtype_val (I := I) (U := U) x).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    mfderiv_eq_fderiv]
  simp only [openEuclideanTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    tangentSpaceOpenEquiv_apply]
  rfl

private lemma mdifferentiableAt_scalar_iff {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : U → ℝ} {x : U} :
    MDiffAt f x ↔ DifferentiableAt ℝ (extendOpenScalar U f) x.1 :=
  mdifferentiableAt_open_iff (fun y ↦ (extendOpenScalar_mem f y.2).symm)

private lemma mvfderiv_scalar_eq_fderiv {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : U → ℝ} {x : U} (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x v =
      fderiv ℝ (extendOpenScalar U f) x.1 (openEuclideanTangentEquiv U x v) := by
  by_cases hf : MDiffAt f x
  · exact mvfderiv_open_eq_fderiv (mdifferentiableAt_scalar_iff.mp hf)
      (fun y ↦ (extendOpenScalar_mem f y.2).symm) v
  · have hfd : ¬ DifferentiableAt ℝ (extendOpenScalar U f) x.1 := fun h ↦
      hf (mdifferentiableAt_scalar_iff.mpr h)
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt hfd, zero_apply]
    rfl

private lemma trivializationAt_openEuclidean_apply_eq_eventuallyEq
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (x₀ : U) :
    (fun y : U ↦
      ((trivializationAt (EuclideanSpace ℝ (Fin d))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : U → Type _) x₀)
          ⟨y, σ y⟩).2) =ᶠ[𝓝 x₀]
      fun y : U ↦ extendOpenSection U σ y.1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let I := 𝓘(ℝ, E)
  let e := trivializationAt E (TangentSpace I : U → Type _) x₀
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hy hsymm
  have h1 : ∀ z : E, e.symmL ℝ y z = (openEuclideanTangentEquiv U y).symm z := fun z ↦ by
    apply (openEuclideanTangentEquiv U y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, openEuclideanTangentEquiv_def,
      ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply, hsymm z,
      TangentBundle.symmL_model_space]
    rfl
  have h2 : e.continuousLinearMapAt ℝ y (σ y) = openEuclideanTangentEquiv U y (σ y) := by
    have hσ := congrArg (e.continuousLinearMapAt ℝ y)
      ((openEuclideanTangentEquiv U y).symm_apply_apply (σ y))
    rw [← h1 (openEuclideanTangentEquiv U y (σ y)), e.continuousLinearMapAt_symmL hy] at hσ
    exact hσ.symm
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hy] at h2
  rw [h2, extendOpenSection_mem σ y.2]

private lemma contMDiffAt_section_iff_contDiffAt_extendOpenSection
    {U : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ∞ω}
    {σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x} {x : U} :
    CMDiffAt n (T% σ) x ↔ ContDiffAt ℝ n (extendOpenSection U σ) x.1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let I := 𝓘(ℝ, E)
  let e := trivializationAt E (TangentSpace I : U → Type _) x
  rw [e.contMDiffAt_section_iff (mem_baseSet_trivializationAt E _ x)]
  have hev := trivializationAt_openEuclidean_apply_eq_eventuallyEq U σ x
  have h1 : ContMDiffAt I 𝓘(ℝ, E) n (fun y : U ↦ (e ⟨y, σ y⟩).2) x ↔
      ContMDiffAt I 𝓘(ℝ, E) n (fun y : U ↦ extendOpenSection U σ y.1) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩
  exact h1.trans (contMDiffAt_open_iff fun _ ↦ rfl)

private lemma mdifferentiableAt_section_iff_differentiableAt_extendOpenSection
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x} {x : U} :
    MDiffAt (T% σ) x ↔ DifferentiableAt ℝ (extendOpenSection U σ) x.1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let I := 𝓘(ℝ, E)
  rw [mdifferentiableAt_section]
  have hev := trivializationAt_openEuclidean_apply_eq_eventuallyEq U σ x
  have h1 : MDifferentiableAt I 𝓘(ℝ, E)
        (fun y : U ↦ (trivializationAt E (TangentSpace I : U → Type _) x ⟨y, σ y⟩).2) x ↔
      MDifferentiableAt I 𝓘(ℝ, E) (fun y : U ↦ extendOpenSection U σ y.1) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩
  exact h1.trans (mdifferentiableAt_open_iff fun _ ↦ rfl)

/-- Smoothness on `U` of any coordinate vector field `(openEuclideanTangentEquiv U x).symm (V x.1)`
whose Euclidean coordinate map `V` is `C^∞` on `U`. -/
theorem contMDiff_coordVecField (U : Opens (EuclideanSpace ℝ (Fin d)))
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffOn ℝ ∞ V U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun x : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x
        ((openEuclideanTangentEquiv U x).symm (V x.1))) := by
  intro x
  rw [contMDiffAt_section_iff_contDiffAt_extendOpenSection]
  have hVx : ContDiffAt ℝ ∞ V x.1 := hV.contDiffAt (U.isOpen.mem_nhds x.2)
  refine hVx.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  rw [extendOpenSection_mem _ hy, ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of the `i`-th coordinate basis vector field on `U`. -/
theorem contMDiff_coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (fun x : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x (coordTangentBasis U x i)) := by
  simpa only [coordTangentBasis_apply] using
    contMDiff_coordVecField U (V := fun _ ↦ EuclideanSpace.basisFun (Fin d) ℝ i)
      contDiffOn_const

end CoordinateFrame

/-! ### 2. Smooth Coordinate Metrics and Lorentzian Signatures -/

section CoordinateMetric

variable {d : ℕ}

private def matrixToCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

@[simp]
private lemma matrixToCLM_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    matrixToCLM A u v = ∑ i : Fin d, ∑ j : Fin d, A i j * u i * v j := by
  simp only [matrixToCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change A i j * (u i * v j) = A i j * u i * v j; ring

private def coordMetricBilin (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ] ℝ :=
  let e := openEuclideanTangentEquiv U x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (matrixToCLM (G x.1))

@[simp]
private lemma coordMetricBilin_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordMetricBilin U G x u v =
      matrixToCLM (G x.1) (openEuclideanTangentEquiv U x u) (openEuclideanTangentEquiv U x v) :=
  rfl

private lemma contMDiff_coordMetricBilin (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x
        (coordMetricBilin U G x)) := by
  let E := EuclideanSpace ℝ (Fin d); let I := 𝓘(ℝ, E)
  have hM : ContDiffOn ℝ ∞ (fun y : E ↦ matrixToCLM (G y)) U :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hG i j).smul contDiffOn_const
  intro x₀
  rw [contMDiffAt_section_iff]
  simp only [hom_trivializationAt_apply, ← tangentBilinFormInCoordinates_def]
  have hev : (fun y : U ↦ tangentBilinFormInCoordinates x₀ y (coordMetricBilin U G y)) =ᶠ[𝓝 x₀]
      (fun y : U ↦ matrixToCLM (G y.1)) := by
    let e := trivializationAt E (TangentSpace I : U → Type _) x₀
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hy hsymm
    have heq : ∀ z : E, openEuclideanTangentEquiv U y (e.symm y z) = z := fun z ↦ by
      rw [← e.symmL_apply (R := ℝ) hy, openEuclideanTangentEquiv_def,
        ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply, hsymm z,
        TangentBundle.symmL_model_space]; rfl
    ext u v
    rw [tangentBilinFormInCoordinates_apply x₀ hy (coordMetricBilin U G y) u v,
      coordMetricBilin_apply, heq u, heq v]
  exact ((hM.contDiffAt (U.isOpen.mem_nhds x₀.2)).contMDiffAt.comp x₀
    (contMDiff_subtype_val (I := I) (U := U) x₀)).congr_of_eventuallyEq hev

private lemma coordMetricBilin_symm (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordMetricBilin U G x u v = coordMetricBilin U G x v u := by
  simp only [coordMetricBilin_apply, matrixToCLM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : G x.1 j i = G x.1 i j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) (hsymm x.1 x.2).eq
  rw [hij]; ring

/-- **Coordinate metric** on an open Euclidean subset `U : Opens (EuclideanSpace ℝ (Fin d))`
determined by a smooth field of symmetric invertible matrices `G(x)`. -/
def coordMetric (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (M := U) where
  toContMDiffSection := ⟨coordMetricBilin U G, contMDiff_coordMetricBilin U G hG⟩
  symm x := ⟨coordMetricBilin_symm U G hsymm x⟩
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x,
        (∀ v, coordMetricBilin U G x u v = 0) → u = 0 := fun u hu ↦ by
      have hmul : (G x.1)ᵀ *ᵥ (openEuclideanTangentEquiv U x u).ofLp = 0 := by
        ext j
        have hj := hu (coordTangentBasis U x j)
        simp only [coordMetricBilin_apply, matrixToCLM_apply,
          openEuclideanTangentEquiv_coordTangentBasis, EuclideanSpace.basisFun_apply,
          PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hj
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] using hj
      have hdetT : IsUnit (G x.1)ᵀ.det := by
        rw [Matrix.det_transpose]; exact (hdet x.1 x.2).isUnit
      have hu_lp : (openEuclideanTangentEquiv U x u).ofLp = 0 := by
        rw [← Matrix.one_mulVec (openEuclideanTangentEquiv U x u).ofLp,
          ← Matrix.nonsing_inv_mul _ hdetT, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
      exact (openEuclideanTangentEquiv U x).injective
        ((PiLp.ext fun i ↦ congrFun hu_lp i).trans (map_zero _).symm)
    exact ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ by
      rw [coordMetricBilin_symm U G hsymm x v u]; exact hv u⟩

/-- Propositional unfolding of `coordMetric`. -/
theorem coordMetric_def (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordMetric U G hG hsymm hdet x u v =
      ∑ i : Fin d, ∑ j : Fin d,
        G x.1 i j * (openEuclideanTangentEquiv U x u) i * (openEuclideanTangentEquiv U x v) j := by
  change coordMetricBilin U G x u v = _
  simp only [coordMetricBilin_apply, matrixToCLM_apply]

/-- Pointwise coordinate evaluation of `coordMetric`. -/
@[simp, grind =]
theorem coordMetric_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordMetric U G hG hsymm hdet x u v =
      ∑ i : Fin d, ∑ j : Fin d,
        G x.1 i j * (openEuclideanTangentEquiv U x u) i * (openEuclideanTangentEquiv U x v) j :=
  coordMetric_def U G hG hsymm hdet x u v

/-- Evaluation of `coordMetric` on the standard coordinate tangent basis returns the matrix entry
`G x.1 i j`. -/
theorem coordMetric_coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (i j : Fin d) :
    coordMetric U G hG hsymm hdet x (coordTangentBasis U x i) (coordTangentBasis U x j) =
      G x.1 i j := by
  rw [coordMetric_apply]
  simp only [openEuclideanTangentEquiv_coordTangentBasis, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- When `G x.1 * Ginv = 1`, the `coordMetric`-dual basis of `coordTangentBasis U x` equals
`coordTangentDual Ginv U x`. -/
theorem dualBasis_coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (Ginv : Matrix (Fin d) (Fin d) ℝ) (hinv : G x.1 * Ginv = 1) (i : Fin d) :
    (coordMetric U G hG hsymm hdet x).toBilinForm.dualBasis
        ((coordMetric U G hG hsymm hdet).nondegenerate x) (coordTangentBasis U x) i =
      coordTangentDual Ginv U x i := by
  have hleft : Ginv * G x.1 = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hinv
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff _ (coordTangentBasis U x)
      (coordTangentDual Ginv U x)).mpr fun a b ↦ ?_) i
  rw [ContinuousLinearMap.toBilinForm_apply, coordTangentDual_def, map_sum, sum_apply]
  have hterm : ∀ j, (((coordMetric U G hG hsymm hdet x)
      (Ginv a j • coordTangentBasis U x j)) (coordTangentBasis U x b)) =
      Ginv a j * G x.1 j b := fun j ↦ by
    rw [map_smul, smul_apply, smul_eq_mul, coordMetric_coordTangentBasis]
  simp_rw [hterm]
  simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hleft

/-- Signature of `coordMetric` at a point `x : U` where `G x.1 = Matrix.diagonal w` with nonzero
diagonal entries `w`. -/
theorem signature_coordMetric_of_diag (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    {x : U} {w : Fin d → ℝ} (hdiag : G x.1 = Matrix.diagonal w) (hw : ∀ i, w i ≠ 0) :
    (coordMetric U G hG hsymm hdet).signature x =
      (Finset.card (Finset.univ.filter fun i ↦ 0 < w i),
        Finset.card (Finset.univ.filter fun i ↦ w i < 0)) := by
  let g := coordMetric U G hG hsymm hdet
  let p : Fin d → Prop := fun i ↦ 0 < w i
  let _ : DecidablePred p := Classical.decPred p
  let Q₁ : QuadraticForm ℝ ({i : Fin d // p i} → ℝ) :=
    QuadraticMap.weightedSumSquares ℝ (fun i ↦ w i.1)
  let Q₂ : QuadraticForm ℝ ({i : Fin d // ¬ p i} → ℝ) :=
    QuadraticMap.weightedSumSquares ℝ (fun i ↦ w i.1)
  let e₁ := (coordTangentBasis U x).equivFun
  let e₂ : (Fin d → ℝ) ≃ₗ[ℝ] ({i : Fin d // p i} → ℝ) × ({i : Fin d // ¬ p i} → ℝ) :=
    { toEquiv := Equiv.piEquivPiSubtypeProd p (fun _ ↦ ℝ)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heq : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap (Q₁.prod Q₂) := by
    refine ⟨{ toLinearEquiv := e₁.trans e₂, map_app' := fun v ↦ ?_ }⟩
    change Q₁ (e₂ (e₁ v)).1 + Q₂ (e₂ (e₁ v)).2 = g x v v
    simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    have hgv : g x v v = ∑ i : Fin d, w i * (e₁ v i * e₁ v i) := by
      simp only [g, coordMetric_apply, hdiag, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [e₁, Module.Basis.equivFun_apply, coordTangentBasis_repr]; ring
    rw [hgv, ← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ w i * (e₁ v i * e₁ v i))]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by simp [e₂, Equiv.piEquivPiSubtypeProd])
      (Finset.sum_congr rfl fun i _ ↦ by simp [e₂, Equiv.piEquivPiSubtypeProd])
  have hpos_wss : ∀ {α : Type} [Fintype α] (c : α → ℝ), (∀ a, 0 < c a) →
      (QuadraticMap.weightedSumSquares ℝ c).PosDef := fun c hc v hv ↦ by
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, v a₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hc a).le (mul_self_nonneg (v a)))
      ⟨a₀, Finset.mem_univ _, mul_pos (hc a₀) (mul_self_pos.mpr ha₀)⟩
  have hpos1 := hpos_wss (fun i : {i : Fin d // p i} ↦ w i.1) fun i : {i : Fin d // p i} ↦ i.2
  have hneg2 : (-Q₂).PosDef := by
    have hq : -Q₂ = QuadraticMap.weightedSumSquares ℝ (fun i : {i : Fin d // ¬ p i} ↦ -w i.1) := by
      ext v; simp [Q₂, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib]
    rw [hq]
    exact hpos_wss _ fun i : {i : Fin d // ¬ p i} ↦
      neg_pos.mpr (lt_of_le_of_ne (not_lt.mp i.2) (hw i.1))
  have hpos1' := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpos1
  have hneg2' := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (-Q₂)).mp hneg2
  have hspos1 : sigPos Q₁ = Finset.card (Finset.univ.filter fun i ↦ 0 < w i) := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₁)
    rwa [hpos1'.1, hpos1'.2, finrank_bot, add_zero, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at hsum
  have hspos_neg2 : sigPos (-Q₂) = Finset.card (Finset.univ.filter fun i ↦ w i < 0) := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := -Q₂)
    rw [hneg2'.1, hneg2'.2, finrank_bot, add_zero, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at hsum
    rw [hsum]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hw i), fun h ↦ not_lt.mpr h.le⟩
  refine Prod.ext ?_ ?_
  · rw [g.signature_fst, heq.sigPos_eq, QuadraticForm.sigPos_prod, hspos1, ← sigNeg_neg, hneg2'.1,
      add_zero]
  · rw [g.signature_snd, heq.sigNeg_eq, QuadraticForm.sigNeg_prod, hpos1'.1, ← sigPos_neg,
      hspos_neg2, zero_add]

/-- Lorentzian signature `(d - 1, 1)` at a diagonal point with `w 0 < 0` and `0 < w i` for
`i ≠ 0`. -/
theorem signature_coordMetric_lorentz_of_diag [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    {x : U} {w : Fin d → ℝ} (hdiag : G x.1 = Matrix.diagonal w)
    (hw0 : w 0 < 0) (hwpos : ∀ i ≠ 0, 0 < w i) :
    (coordMetric U G hG hsymm hdet).signature x = (d - 1, 1) := by
  have hw : ∀ i, w i ≠ 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact hw0.ne
    · exact (hwpos i hi).ne'
  rw [signature_coordMetric_of_diag U G hG hsymm hdet hdiag hw]
  have hfp : Finset.univ.filter (fun i : Fin d ↦ 0 < w i) = Finset.univ.erase 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    exact ⟨fun h ↦ ⟨fun hi ↦ by subst hi; linarith, trivial⟩, fun h ↦ hwpos i h.1⟩
  have hfn : Finset.univ.filter (fun i : Fin d ↦ w i < 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by_contra fun hi ↦ by linarith [hwpos i hi], fun h ↦ by subst h; exact hw0⟩
  rw [hfp, hfn, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
    Finset.card_singleton]

/-- On a preconnected open Euclidean set `U`, a coordinate metric diagonalizing with signature
`(d - 1, 1)` at a single point `x₀ ∈ U` is globally Lorentzian (`IsLorentzianMetric (d - 1)`). -/
theorem isLorentzianMetric_coordMetric_of_diag [NeZero d]
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hconn : IsPreconnected (U : Set (EuclideanSpace ℝ (Fin d))))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hsymm : ∀ x ∈ U, (G x).IsSymm) (hdet : ∀ x ∈ U, (G x).det ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) {w : Fin d → ℝ}
    (hdiag : G x₀ = Matrix.diagonal w) (hw0 : w 0 < 0) (hwpos : ∀ i ≠ 0, 0 < w i) :
    IsLorentzianMetric (d - 1) (coordMetric U G hG hsymm hdet) := by
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  exact isLorentzianMetric_of_signature_eq (x₀ := (⟨x₀, hx₀⟩ : U))
    (signature_coordMetric_lorentz_of_diag U G hG hsymm hdet (x := ⟨x₀, hx₀⟩) hdiag hw0 hwpos)

end CoordinateMetric

/-! ### 3. Flat Coordinate Connection and Christoffel Perturbations -/

section CoordinateConnection

variable {d : ℕ}

private lemma coordTangentBasis_coord (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) (p q : Fin d) :
    openEuclideanTangentEquiv U x (coordTangentBasis U x p) q = if q = p then 1 else 0 := by
  rw [openEuclideanTangentEquiv_coordTangentBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma sum_mul_coordTangentBasis (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (f : Fin d → ℝ) (p : Fin d) :
    (∑ s : Fin d, f s * openEuclideanTangentEquiv U x (coordTangentBasis U x p) s) = f p := by
  rw [Finset.sum_eq_single p]
  · simp only [coordTangentBasis_coord, ↓reduceIte, mul_one]
  · intro s _ hs; simp only [coordTangentBasis_coord, hs, ↓reduceIte, mul_zero]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma sum_smul_basisFun_apply (c : Fin d → ℝ) (k : Fin d) :
    (∑ s : Fin d, c s • EuclideanSpace.basisFun (Fin d) ℝ s) k = c k := by
  change (EuclideanSpace.proj (𝕜 := ℝ) k)
    (∑ s : Fin d, c s • EuclideanSpace.basisFun (Fin d) ℝ s) = c k
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma eq_sum_smul_basisFun (w : EuclideanSpace ℝ (Fin d)) :
    w = ∑ r : Fin d, w r • EuclideanSpace.basisFun (Fin d) ℝ r :=
  PiLp.ext fun k ↦ (sum_smul_basisFun_apply (fun r ↦ w r) k).symm

private lemma sum_smul_coordTangentBasis_eq (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (c : Fin d → ℝ) (k : Fin d) :
    openEuclideanTangentEquiv U x (∑ s : Fin d, c s • coordTangentBasis U x s) k = c k := by
  simp only [map_sum, map_smul, openEuclideanTangentEquiv_coordTangentBasis,
    sum_smul_basisFun_apply]

private lemma contDiffAt_fun_sum {ι : Type*} {s : Finset ι} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {x : E} {f : ι → E → F} (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i ∈ s, f i y) x := by
  simpa only [Finset.sum_apply] using ContDiffAt.sum hf

private lemma mlieBracket_coord_eq {U : Opens (EuclideanSpace ℝ (Fin d))}
    {V W : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    openEuclideanTangentEquiv U x
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) V W x) =
      fderiv ℝ (extendOpenSection U W) x.1 (openEuclideanTangentEquiv U x (V x)) -
        fderiv ℝ (extendOpenSection U V) x.1 (openEuclideanTangentEquiv U x (W x)) := by
  let E := EuclideanSpace ℝ (Fin d); let I := 𝓘(ℝ, E)
  have hcomm := mvfderiv_mlieBracket (contMDiff_subtype_val (I := I) (U := U) (n := ∞) x)
    (by simp) hV hW
  have hL : mvfderiv I (Subtype.val : U → E) x (mlieBracket I V W x) =
      openEuclideanTangentEquiv U x (mlieBracket I V W x) := by
    rw [mvfderiv_subtype_val_apply, openEuclideanTangentEquiv_apply]
  have hW_diff := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hW
  have hV_diff := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hV
  have hR : ∀ (S : Π y : U, TangentSpace I y), DifferentiableAt ℝ (extendOpenSection U S) x.1 →
      ∀ v, mvfderiv I (fun y ↦ mvfderiv I (Subtype.val : U → E) y (S y)) x v =
        fderiv ℝ (extendOpenSection U S) x.1 (openEuclideanTangentEquiv U x v) := fun S hS v ↦
    mvfderiv_open_eq_fderiv hS (fun y ↦ by
      rw [mvfderiv_subtype_val_apply, extendOpenSection_mem S y.2,
        openEuclideanTangentEquiv_apply]) v
  rw [← hL, ← hR W hW_diff (V x), ← hR V hV_diff (W x)]
  exact hcomm

private lemma mlieBracket_coordTangentBasis {U : Opens (EuclideanSpace ℝ (Fin d))}
    (x : U) (a b : Fin d) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y ↦ coordTangentBasis U y a) (fun y ↦ coordTangentBasis U y b) x = 0 := by
  apply (openEuclideanTangentEquiv U x).injective
  rw [map_zero, mlieBracket_coord_eq
    ((contMDiff_coordTangentBasis U a x).mdifferentiableAt (by simp))
    ((contMDiff_coordTangentBasis U b x).mdifferentiableAt (by simp))]
  have hconst : ∀ k : Fin d,
      extendOpenSection U (fun y ↦ coordTangentBasis U y k) =ᶠ[𝓝 x.1]
        fun _ ↦ EuclideanSpace.basisFun (Fin d) ℝ k := fun k ↦ by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extendOpenSection_mem _ hy, openEuclideanTangentEquiv_coordTangentBasis]
  rw [(hconst b).fderiv_eq, (hconst a).fderiv_eq, fderiv_const_apply, fderiv_const_apply]
  simp

private def flatOpenDeriv (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  (openEuclideanTangentEquiv U x).symm.toContinuousLinearMap.comp
    ((fderiv ℝ (extendOpenSection U σ) x.1).comp
      (openEuclideanTangentEquiv U x).toContinuousLinearMap)

private lemma extendOpenSection_add (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ σ' : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    extendOpenSection U (σ + σ') = extendOpenSection U σ + extendOpenSection U σ' := by
  funext y
  by_cases hy : y ∈ U
  · simp only [Pi.add_apply, extendOpenSection_mem _ hy, map_add]
  · have hny : y ∉ Set.range (Subtype.val : U → EuclideanSpace ℝ (Fin d)) :=
      fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)
    simp only [extendOpenSection, Pi.add_apply, Function.extend_apply' _ _ _ hny,
      Pi.zero_apply, add_zero]

private lemma extendOpenSection_smul (U : Opens (EuclideanSpace ℝ (Fin d)))
    (g : U → ℝ) (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    extendOpenSection U (g • σ) = extendOpenScalar U g • extendOpenSection U σ := by
  funext y
  by_cases hy : y ∈ U
  · simp only [Pi.smul_apply', extendOpenSection_mem _ hy, extendOpenScalar_mem _ hy, map_smul]
  · have hny : y ∉ Set.range (Subtype.val : U → EuclideanSpace ℝ (Fin d)) :=
      fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)
    simp only [extendOpenSection, Pi.smul_apply', Function.extend_apply' _ _ _ hny,
      Pi.zero_apply, smul_zero]

private lemma isCovariantDerivativeOn_flatOpen (U : Opens (EuclideanSpace ℝ (Fin d))) :
    IsCovariantDerivativeOn (EuclideanSpace ℝ (Fin d)) (flatOpenDeriv U) Set.univ where
  add {σ σ' x} hσ hσ' _ := by
    have hd1 := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hσ
    have hd2 := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hσ'
    ext v
    simp only [flatOpenDeriv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, extendOpenSection_add, fderiv_add hd1 hd2, map_add]
  leibniz {σ g x} hσ hg _ := by
    have hσd := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hσ
    have hgd := mdifferentiableAt_scalar_iff.mp hg
    ext v
    simp only [flatOpenDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe]
    rw [extendOpenSection_smul, (hgd.hasFDerivAt.smul hσd.hasFDerivAt).fderiv,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul,
      extendOpenScalar_mem g x.2, extendOpenSection_mem σ x.2,
      ContinuousLinearEquiv.symm_apply_apply, mvfderiv_scalar_eq_fderiv]

/-- **Flat coordinate covariant derivative** on an open Euclidean subset
`U : Opens (EuclideanSpace ℝ (Fin d))`, differentiating components in the ambient Euclidean
frame. -/
def flatOpenCovariantDerivative (U : Opens (EuclideanSpace ℝ (Fin d))) :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) where
  toFun := flatOpenDeriv U
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_flatOpen U

/-- Definitional unfolding of `flatOpenCovariantDerivative`. -/
theorem flatOpenCovariantDerivative_def (U : Opens (EuclideanSpace ℝ (Fin d))) :
    (flatOpenCovariantDerivative U :
      (Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) →
        (Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)) =
      fun σ x ↦ (openEuclideanTangentEquiv U x).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (Function.extend Subtype.val
            (fun y : U ↦ openEuclideanTangentEquiv U y (σ y)) 0) x.1).comp
          (openEuclideanTangentEquiv U x).toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `flatOpenCovariantDerivative`. -/
@[simp, grind =]
theorem flatOpenCovariantDerivative_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    flatOpenCovariantDerivative U σ x v =
      (openEuclideanTangentEquiv U x).symm
        (fderiv ℝ (Function.extend Subtype.val
            (fun y : U ↦ openEuclideanTangentEquiv U y (σ y)) 0)
          x.1 (openEuclideanTangentEquiv U x v)) := by rfl

/-- Evaluating `flatOpenCovariantDerivative` on a section represented by an ambient Euclidean map
`F` on `U`. -/
theorem flatOpenCovariantDerivative_eq_fderiv_of_eqOn
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ∀ (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U),
      F y = openEuclideanTangentEquiv U ⟨y, hy⟩ (σ ⟨y, hy⟩))
    (x : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    flatOpenCovariantDerivative U σ x v =
      (openEuclideanTangentEquiv U x).symm
        (fderiv ℝ F x.1 (openEuclideanTangentEquiv U x v)) := by
  have heq : Function.extend Subtype.val
      (fun y : U ↦ openEuclideanTangentEquiv U y (σ y)) 0 =ᶠ[𝓝 x.1] F := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩).trans (hF y hy).symm
  rw [flatOpenCovariantDerivative_apply, heq.fderiv_eq]

/-- Constant coordinate basis vector fields are parallel for `flatOpenCovariantDerivative`. -/
theorem flatOpenCovariantDerivative_coordTangentBasis
    (U : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin d) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    flatOpenCovariantDerivative U (fun y ↦ coordTangentBasis U y i) x v = 0 := by
  rw [flatOpenCovariantDerivative_eq_fderiv_of_eqOn U _
    (fun _ ↦ EuclideanSpace.basisFun (Fin d) ℝ i)
    (fun y hy ↦ (openEuclideanTangentEquiv_coordTangentBasis U ⟨y, hy⟩ i).symm) x v,
    fderiv_const_apply, zero_apply, map_zero]

/-- Smoothness (`C^∞`) of `flatOpenCovariantDerivative`. -/
instance instContMDiffCovariantDerivativeFlatOpen (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ContMDiffCovariantDerivative (flatOpenCovariantDerivative U) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    let E := EuclideanSpace ℝ (Fin d); let I := 𝓘(ℝ, E)
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' : CMDiff ∞ (T% σ) := by simpa using hσ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : U ↦ flatOpenCovariantDerivative U σ y)).2
      fun X hX x ↦ ?_
    rw [contMDiffAt_section_iff_contDiffAt_extendOpenSection]
    have hσ_diff := contMDiffAt_section_iff_contDiffAt_extendOpenSection.mp (hσ' x)
    have hX_diff := contMDiffAt_section_iff_contDiffAt_extendOpenSection.mp (hX x)
    refine ((hσ_diff.fderiv_right (m := ∞) (by simp)).clm_apply
      hX_diff).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extendOpenSection_mem _ hy, flatOpenCovariantDerivative_apply,
      ContinuousLinearEquiv.apply_symm_apply, extendOpenSection_mem X hy]; rfl

/-- Smoothness theorem alias for `flatOpenCovariantDerivative`. -/
theorem contMDiffCovariantDerivative_flatOpenCovariantDerivative
    (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ContMDiffCovariantDerivative (flatOpenCovariantDerivative U) ∞ :=
  instContMDiffCovariantDerivativeFlatOpen U

/-- The flat coordinate connection on `U` is torsion-free. -/
@[simp]
theorem torsion_flatOpenCovariantDerivative (U : Opens (EuclideanSpace ℝ (Fin d))) :
    (flatOpenCovariantDerivative U).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY; apply (openEuclideanTangentEquiv U x).injective
  rw [map_sub, flatOpenCovariantDerivative_apply, flatOpenCovariantDerivative_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    mlieBracket_coord_eq hX hY]; rfl

/-- The flat coordinate connection on `U` has vanishing curvature tensor. -/
@[simp]
theorem curvatureTensor_flatOpenCovariantDerivative (U : Opens (EuclideanSpace ℝ (Fin d))) :
    (flatOpenCovariantDerivative U).curvatureTensor = 0 := by
  have hbasis : ∀ (x : U) (a b c : Fin d),
      (flatOpenCovariantDerivative U).curvatureTensor x (coordTangentBasis U x a)
        (coordTangentBasis U x b) (coordTangentBasis U x c) = 0 := fun x a b c ↦ by
    rw [(flatOpenCovariantDerivative U).curvatureTensor_apply x (contMDiff_coordTangentBasis U a)
      (contMDiff_coordTangentBasis U b) (contMDiff_coordTangentBasis U c),
      (flatOpenCovariantDerivative U).curvatureOperator_apply]
    have hz : ∀ k : Fin d, (fun y : U ↦ flatOpenCovariantDerivative U
        (fun z ↦ coordTangentBasis U z c) y (coordTangentBasis U y k)) = 0 := fun k ↦ by
      funext y; exact flatOpenCovariantDerivative_coordTangentBasis U c y _
    simp only [hz a, hz b, (flatOpenCovariantDerivative U).zero, mlieBracket_coordTangentBasis,
      map_zero, Pi.zero_apply, zero_apply, sub_self]
  funext x; rw [Pi.zero_apply]; ext u v w
  rw [((coordTangentBasis U x).sum_repr u).symm, ((coordTangentBasis U x).sum_repr v).symm,
    ((coordTangentBasis U x).sum_repr w).symm]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hbasis, smul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply]

/-- **Christoffel `(1, 2)` tensor field** `coordChristoffelOneForm U Γ` encoding Christoffel
coefficients `Γ x i j k` (with `i` the differentiation direction, `j` the differentiated vector
field, and `k` the output component). -/
def coordChristoffelOneForm (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  let e := openEuclideanTangentEquiv U x
  e.symm.arrowCongr (e.symm.arrowCongr e.symm)
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      Γ x.1 i j k • (EuclideanSpace.proj j).smulRight
        ((EuclideanSpace.proj i).smulRight (EuclideanSpace.basisFun (Fin d) ℝ k)))

/-- Definitional unfolding of `coordChristoffelOneForm`. -/
theorem coordChristoffelOneForm_def (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) (x : U) :
    coordChristoffelOneForm U Γ x =
      (openEuclideanTangentEquiv U x).symm.arrowCongr
        ((openEuclideanTangentEquiv U x).symm.arrowCongr (openEuclideanTangentEquiv U x).symm)
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          Γ x.1 i j k • (EuclideanSpace.proj j).smulRight
            ((EuclideanSpace.proj i).smulRight
              (EuclideanSpace.basisFun (Fin d) ℝ k))) := by rfl

/-- Pointwise coordinate expansion of `coordChristoffelOneForm`. -/
@[simp, grind =]
theorem coordChristoffelOneForm_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) (x : U)
    (w v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordChristoffelOneForm U Γ x w v =
      ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d,
          Γ x.1 i j k * openEuclideanTangentEquiv U x v i *
            openEuclideanTangentEquiv U x w j) •
        coordTangentBasis U x k := by
  simp only [coordChristoffelOneForm, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_symm, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.proj, PiLp.proj_apply, map_sum, map_smul, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul]; exact congrArg (· • coordTangentBasis U x k) (by ring)

/-- Euclidean components of `coordChristoffelOneForm U Γ x w v`. -/
theorem openEuclideanTangentEquiv_coordChristoffelOneForm
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) (x : U)
    (w v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (k : Fin d) :
    openEuclideanTangentEquiv U x (coordChristoffelOneForm U Γ x w v) k =
      ∑ i : Fin d, ∑ j : Fin d,
        Γ x.1 i j k * openEuclideanTangentEquiv U x v i * openEuclideanTangentEquiv U x w j := by
  rw [coordChristoffelOneForm_apply, sum_smul_coordTangentBasis_eq]

/-- **Coordinate covariant derivative** `coordCovariantDerivative U Γ` obtained by perturbing
`flatOpenCovariantDerivative U` by the Christoffel one-form `coordChristoffelOneForm U Γ`. -/
def coordCovariantDerivative (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
  (flatOpenCovariantDerivative U).addOneForm (coordChristoffelOneForm U Γ)

/-- Definitional unfolding of `coordCovariantDerivative`. -/
theorem coordCovariantDerivative_def (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) :
    coordCovariantDerivative U Γ =
      (flatOpenCovariantDerivative U).addOneForm (coordChristoffelOneForm U Γ) := by rfl

/-- Pointwise evaluation of `coordCovariantDerivative`. -/
@[simp, grind =]
theorem coordCovariantDerivative_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (σ : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    coordCovariantDerivative U Γ σ x v =
      flatOpenCovariantDerivative U σ x v + coordChristoffelOneForm U Γ x (σ x) v := by rfl

/-- For `Γ = 0`, `coordCovariantDerivative U 0` agrees with `flatOpenCovariantDerivative U`. -/
@[simp]
theorem coordCovariantDerivative_zero (U : Opens (EuclideanSpace ℝ (Fin d))) :
    coordCovariantDerivative U 0 = flatOpenCovariantDerivative U := by
  ext σ x v; simp only [coordCovariantDerivative_apply, coordChristoffelOneForm_apply,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul, add_zero]

/-- Coordinate basis covariant derivative `∇_{∂_i} ∂_j = ∑ k, Γ x.1 i j k • ∂_k`. -/
theorem coordCovariantDerivative_coordTangentBasis
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : U) (i j : Fin d) :
    coordCovariantDerivative U Γ (fun y ↦ coordTangentBasis U y j) x
        (coordTangentBasis U x i) =
      ∑ k : Fin d, Γ x.1 i j k • coordTangentBasis U x k := by
  rw [coordCovariantDerivative_apply, flatOpenCovariantDerivative_coordTangentBasis, zero_add,
    coordChristoffelOneForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • coordTangentBasis U x k) ?_
  simp_rw [sum_mul_coordTangentBasis]

/-- Smoothness (`C^∞`) of `coordCovariantDerivative U Γ` whenever all Christoffel components
`Γ · i j k` are `C^∞` on `U`. -/
theorem contMDiffCovariantDerivative_coordCovariantDerivative
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x ↦ Γ x i j k) U) :
    ContMDiffCovariantDerivative (coordCovariantDerivative U Γ) ∞ := by
  rw [coordCovariantDerivative_def]
  refine PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm
    (flatOpenCovariantDerivative U) fun X Y hX hY x ↦ ?_
  rw [contMDiffAt_section_iff_contDiffAt_extendOpenSection]
  have hX_diff := contMDiffAt_section_iff_contDiffAt_extendOpenSection.mp (hX x)
  have hY_diff := contMDiffAt_section_iff_contDiffAt_extendOpenSection.mp (hY x)
  have hsum : ∀ k : Fin d, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ∑ j : Fin d,
        Γ y i j k * extendOpenSection U Y y i * extendOpenSection U X y j) x.1 := fun k ↦
    contDiffAt_fun_sum fun i _ ↦ contDiffAt_fun_sum fun j _ ↦
      (((hΓ i j k).contDiffAt (U.isOpen.mem_nhds x.2)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x.1 hY_diff)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x.1 hX_diff)
  have hF : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d,
          Γ y i j k * extendOpenSection U Y y i * extendOpenSection U X y j) •
        EuclideanSpace.basisFun (Fin d) ℝ k) x.1 :=
    contDiffAt_fun_sum fun k _ ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.basisFun (Fin d) ℝ k)).contDiff.contDiffAt.comp x.1 (hsum k)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  rw [extendOpenSection_mem _ hy, coordChristoffelOneForm_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, openEuclideanTangentEquiv_coordTangentBasis,
    extendOpenSection_mem X hy, extendOpenSection_mem Y hy]

/-- Smoothness instance for the zero-Christoffel coordinate covariant derivative. -/
instance instContMDiffCovariantDerivativeCoordZero (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ContMDiffCovariantDerivative (coordCovariantDerivative U 0) ∞ :=
  contMDiffCovariantDerivative_coordCovariantDerivative U 0 fun _ _ _ ↦ contDiffOn_const

/-- Torsion vanishing characterization for `coordCovariantDerivative U Γ`:
`torsion = 0` iff `Γ x i j k = Γ x j i k` everywhere on `U`. -/
theorem torsion_coordCovariantDerivative_eq_zero_iff
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ) :
    (coordCovariantDerivative U Γ).torsion = 0 ↔
      ∀ x ∈ U, ∀ i j k, Γ x i j k = Γ x j i k := by
  rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero, coordCovariantDerivative_def,
    PaperLib.Manifold.isTorsionFree_addOneForm_iff
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
        (torsion_flatOpenCovariantDerivative U))]
  constructor
  · intro h x hx i j k
    have hk := congrArg (fun v ↦ openEuclideanTangentEquiv U ⟨x, hx⟩ v k)
      (h ⟨x, hx⟩ (coordTangentBasis U ⟨x, hx⟩ j) (coordTangentBasis U ⟨x, hx⟩ i))
    simpa only [openEuclideanTangentEquiv_coordChristoffelOneForm, sum_mul_coordTangentBasis] using
      hk
  · intro h x u v
    rw [coordChristoffelOneForm_apply, coordChristoffelOneForm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • coordTangentBasis U x k) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [h x.1 x.2 i j k]; ring

/-- **Coordinate curvature tensor formula** for `coordCovariantDerivative U Γ` on coordinate basis
vectors `∂_a, ∂_b, ∂_c`. -/
theorem curvatureTensor_coordCovariantDerivative_apply
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    [ContMDiffCovariantDerivative (coordCovariantDerivative U Γ) ∞]
    {x : U} (hΓ : ∀ i j k, DifferentiableAt ℝ (fun y ↦ Γ y i j k) x.1)
    (a b c : Fin d) :
    (coordCovariantDerivative U Γ).curvatureTensor x
        (coordTangentBasis U x a) (coordTangentBasis U x b)
        (coordTangentBasis U x c) =
      ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ Γ y b c k) x.1 (EuclideanSpace.basisFun (Fin d) ℝ a) -
          fderiv ℝ (fun y ↦ Γ y a c k) x.1 (EuclideanSpace.basisFun (Fin d) ℝ b) +
          ∑ s : Fin d, Γ x.1 a s k * Γ x.1 b c s -
          ∑ s : Fin d, Γ x.1 b s k * Γ x.1 a c s) • coordTangentBasis U x k := by
  let cov := coordCovariantDerivative U Γ
  let B : Fin d → Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun i y ↦ coordTangentBasis U y i
  have hB : ∀ i, CMDiff ∞ (T% (B i)) := fun i ↦ contMDiff_coordTangentBasis U i
  rw [cov.curvatureTensor_apply x (hB a) (hB b) (hB c), cov.curvatureOperator_apply]
  have hstep : ∀ p q : Fin d,
      cov (fun y ↦ cov (B c) y (B q y)) x (B p x) =
        ∑ k : Fin d,
          (fderiv ℝ (fun y ↦ Γ y q c k) x.1 (EuclideanSpace.basisFun (Fin d) ℝ p) +
            ∑ s : Fin d, Γ x.1 p s k * Γ x.1 q c s) • coordTangentBasis U x k := fun p q ↦ by
    have hinner : (fun y ↦ cov (B c) y (B q y)) = fun y ↦ ∑ s : Fin d, Γ y.1 q c s • B s y :=
      funext fun y ↦ coordCovariantDerivative_coordTangentBasis U Γ y q c
    rw [hinner, coordCovariantDerivative_apply]
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∑ s : Fin d, Γ y q c s • EuclideanSpace.basisFun (Fin d) ℝ s
    have hF_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U),
        F y = openEuclideanTangentEquiv U ⟨y, hy⟩ (∑ s : Fin d, Γ y q c s • B s ⟨y, hy⟩) :=
      fun y _ ↦ by simp only [F, map_sum, map_smul, B, openEuclideanTangentEquiv_coordTangentBasis]
    have hhas : HasFDerivAt F (∑ s : Fin d, (fderiv ℝ (fun y ↦ Γ y q c s) x.1).smulRight
        (EuclideanSpace.basisFun (Fin d) ℝ s)) x.1 :=
      HasFDerivAt.fun_sum fun s _ ↦ (hΓ q c s).hasFDerivAt.smul_const _
    have hflat : flatOpenCovariantDerivative U
        (fun y ↦ ∑ s : Fin d, Γ y.1 q c s • B s y) x (B p x) =
        ∑ k : Fin d, fderiv ℝ (fun y ↦ Γ y q c k) x.1 (EuclideanSpace.basisFun (Fin d) ℝ p) •
          coordTangentBasis U x k := by
      rw [flatOpenCovariantDerivative_eq_fderiv_of_eqOn U _ F hF_eq x (B p x),
        show openEuclideanTangentEquiv U x (B p x) = EuclideanSpace.basisFun (Fin d) ℝ p from
          openEuclideanTangentEquiv_coordTangentBasis U x p, hhas.fderiv, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ContinuousLinearMap.smulRight_apply, map_smul]; rfl
    have hchr : coordChristoffelOneForm U Γ x (∑ s : Fin d, Γ x.1 q c s • B s x) (B p x) =
        ∑ k : Fin d, (∑ s : Fin d, Γ x.1 p s k * Γ x.1 q c s) • coordTangentBasis U x k := by
      rw [coordChristoffelOneForm_apply]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • coordTangentBasis U x k) ?_
      dsimp only [B]; simp_rw [sum_smul_coordTangentBasis_eq]
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_mul_coordTangentBasis]
    rw [hflat, hchr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
  rw [hstep a b, hstep b a, mlieBracket_coordTangentBasis, map_zero, sub_zero,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← sub_smul]; exact congrArg (· • coordTangentBasis U x k) (by ring)

/-- Vanishing curvature tensor of `coordCovariantDerivative U 0`. -/
theorem curvatureTensor_coordCovariantDerivative_zero
    (U : Opens (EuclideanSpace ℝ (Fin d))) (x : U) :
    (coordCovariantDerivative U 0).curvatureTensor x = 0 := by
  have hcongr := CovariantDerivative.curvatureTensor_congr
    (cov := coordCovariantDerivative U 0) (cov' := flatOpenCovariantDerivative U)
    (fun σ _ y ↦ by rw [coordCovariantDerivative_zero]) x
  rw [hcongr, curvatureTensor_flatOpenCovariantDerivative, Pi.zero_apply]

/-- **Covariant derivative of `coordMetric`** under `coordCovariantDerivative U Γ`:
`cov.derivBilinearTensor g x (∂_m) (∂_n) (∂_l)` equals
`∂_l G_{mn} - ∑ s, (Γ^s_{lm} G_{sn} + Γ^s_{ln} G_{ms})`. -/
theorem derivBilinearTensor_coordMetric_coordCovariantDerivative
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : U) (m n l : Fin d) :
    (coordCovariantDerivative U Γ).derivBilinearTensor
        (coordMetric U G hG hsymm hdet) x
        (coordTangentBasis U x m) (coordTangentBasis U x n) (coordTangentBasis U x l) =
      fderiv ℝ (fun y ↦ G y m n) x.1 (EuclideanSpace.basisFun (Fin d) ℝ l) -
        ∑ s : Fin d, (Γ x.1 l m s * G x.1 s n + Γ x.1 l n s * G x.1 m s) := by
  let g := coordMetric U G hG hsymm hdet
  let B : Fin d → Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun i y ↦ coordTangentBasis U y i
  have hB : ∀ i, MDiffAt (T% (B i)) x := fun i ↦
    (contMDiff_coordTangentBasis U i x).mdifferentiableAt (by simp)
  rw [CovariantDerivative.derivBilinearTensor_apply _
    (fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply hσ hτ) (hB m) (hB n) (B l x)]
  have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y ↦ g y (B m y) (B n y)) x (B l x) =
      fderiv ℝ (fun y ↦ G y m n) x.1 (EuclideanSpace.basisFun (Fin d) ℝ l) := by
    rw [mvfderiv_open_eq_fderiv
      (((hG m n).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp))
      (fun y ↦ coordMetric_coordTangentBasis U G hG hsymm hdet y m n) (B l x),
      openEuclideanTangentEquiv_coordTangentBasis]
  have h2 : g x (coordCovariantDerivative U Γ (B m) x (B l x)) (B n x) =
      ∑ s : Fin d, Γ x.1 l m s * G x.1 s n := by
    rw [coordCovariantDerivative_coordTangentBasis, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, coordMetric_coordTangentBasis]
  have h3 : g x (B m x) (coordCovariantDerivative U Γ (B n) x (B l x)) =
      ∑ s : Fin d, Γ x.1 l n s * G x.1 m s := by
    rw [coordCovariantDerivative_coordTangentBasis, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_smul, smul_eq_mul, coordMetric_coordTangentBasis]
  rw [h1, h2, h3, Finset.sum_add_distrib]; ring

/-- **Levi-Civita coordinate criterion**: if `ΓLC` is symmetric in its two lower indices on `U`
and solves the Christoffel identity
`2 * ∑ s, G y s a * ΓLC y m n s = ∂_m G_{na} + ∂_n G_{ma} - ∂_a G_{mn}` on `U`, then
`coordCovariantDerivative U ΓLC` is the Levi-Civita connection of `coordMetric`. -/
theorem isLeviCivitaConnection_coordCovariantDerivative
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    (ΓLC : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (hΓsymm : ∀ y ∈ U, ∀ i j k, ΓLC y i j k = ΓLC y j i k)
    (hΓLC : ∀ y ∈ U, ∀ m n a : Fin d,
      2 * ∑ s : Fin d, G y s a * ΓLC y m n s =
        fderiv ℝ (fun z ↦ G z n a) y (EuclideanSpace.basisFun (Fin d) ℝ m) +
        fderiv ℝ (fun z ↦ G z m a) y (EuclideanSpace.basisFun (Fin d) ℝ n) -
        fderiv ℝ (fun z ↦ G z m n) y (EuclideanSpace.basisFun (Fin d) ℝ a)) :
    (coordMetric U G hG hsymm hdet).IsLeviCivitaConnection (coordCovariantDerivative U ΓLC) := by
  refine ⟨?_, (torsion_coordCovariantDerivative_eq_zero_iff U ΓLC).mpr hΓsymm⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
  intro x
  have hbasis : ∀ m n l : Fin d,
      (coordCovariantDerivative U ΓLC).derivBilinearTensor
        (coordMetric U G hG hsymm hdet) x (coordTangentBasis U x m)
        (coordTangentBasis U x n) (coordTangentBasis U x l) = 0 := fun m n l ↦ by
    rw [derivBilinearTensor_coordMetric_coordCovariantDerivative]
    have h1 := hΓLC x.1 x.2 l m n
    have h2 := hΓLC x.1 x.2 l n m
    have hGmn : (fun z ↦ G z n m) =ᶠ[𝓝 x.1] fun z ↦ G z m n := by
      filter_upwards [U.isOpen.mem_nhds x.2] with z hz
      exact (congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M n m) (hsymm z hz).eq).symm
    rw [hGmn.fderiv_eq] at h2
    have hsym_sum : (∑ s : Fin d, G x.1 s m * ΓLC x.1 l n s) =
        ∑ s : Fin d, ΓLC x.1 l n s * G x.1 m s :=
      Finset.sum_congr rfl fun s _ ↦ by
        have hsm : G x.1 s m = G x.1 m s :=
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M m s) (hsymm x.1 x.2).eq
        rw [hsm, mul_comm]
    have hcomm_sum : (∑ s : Fin d, G x.1 s n * ΓLC x.1 l m s) =
        ∑ s : Fin d, ΓLC x.1 l m s * G x.1 s n :=
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hcomm_sum] at h1; rw [hsym_sum] at h2; rw [Finset.sum_add_distrib]; linarith
  ext u v w
  rw [((coordTangentBasis U x).sum_repr u).symm, ((coordTangentBasis U x).sum_repr v).symm,
    ((coordTangentBasis U x).sum_repr w).symm]
  simp only [map_sum, sum_apply, map_smul, smul_apply, hbasis, smul_zero, Finset.sum_const_zero,
    zero_apply]

/-- Evaluation of the Levi-Civita connection of `coordMetric` on differentiable vector fields via
any symmetric Christoffel solution `ΓLC`. -/
theorem leviCivitaConnection_coordMetric_apply
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    (ΓLC : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (hΓsymm : ∀ y ∈ U, ∀ i j k, ΓLC y i j k = ΓLC y j i k)
    (hΓLC : ∀ y ∈ U, ∀ m n a : Fin d,
      2 * ∑ s : Fin d, G y s a * ΓLC y m n s =
        fderiv ℝ (fun z ↦ G z n a) y (EuclideanSpace.basisFun (Fin d) ℝ m) +
        fderiv ℝ (fun z ↦ G z m a) y (EuclideanSpace.basisFun (Fin d) ℝ n) -
        fderiv ℝ (fun z ↦ G z m n) y (EuclideanSpace.basisFun (Fin d) ℝ a))
    {σ : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (coordMetric U G hG hsymm hdet).leviCivitaConnection σ x v =
      coordCovariantDerivative U ΓLC σ x v :=
  (coordMetric U G hG hsymm hdet).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivitaConnection_coordCovariantDerivative U G hG hsymm hdet ΓLC hΓsymm hΓLC) hσ v

/-- **Coordinate Ricci tensor formula** for `coordCovariantDerivative U Γ` on coordinate basis
vectors `∂_b, ∂_c`. -/
theorem ricciTensor_coordCovariantDerivative_apply
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    [ContMDiffCovariantDerivative (coordCovariantDerivative U Γ) ∞]
    {x : U} (hΓ : ∀ i j k, DifferentiableAt ℝ (fun y ↦ Γ y i j k) x.1)
    (b c : Fin d) :
    (coordCovariantDerivative U Γ).ricciTensor x
        (coordTangentBasis U x b) (coordTangentBasis U x c) =
      ∑ a : Fin d,
        (fderiv ℝ (fun y ↦ Γ y b c a) x.1 (EuclideanSpace.basisFun (Fin d) ℝ a) -
          fderiv ℝ (fun y ↦ Γ y a c a) x.1 (EuclideanSpace.basisFun (Fin d) ℝ b) +
          ∑ s : Fin d, Γ x.1 a s a * Γ x.1 b c s -
          ∑ s : Fin d, Γ x.1 b s a * Γ x.1 a c s) := by
  rw [CovariantDerivative.ricciTensor_eq_sum _ x (coordTangentBasis U x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [curvatureTensor_coordCovariantDerivative_apply U Γ hΓ a b c, coordTangentBasis_repr,
    sum_smul_coordTangentBasis_eq]

/-- **Coordinate scalar curvature formula** with respect to an inverse metric matrix `Ginv`
satisfying `G x.1 * Ginv = 1`. -/
theorem scalarCurvature_coordMetric_of_inv
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
    [ContMDiffCovariantDerivative cov ∞]
    (x : U) (Ginv : Matrix (Fin d) (Fin d) ℝ) (hinv : G x.1 * Ginv = 1) :
    (coordMetric U G hG hsymm hdet).scalarCurvature cov x =
      ∑ b : Fin d, ∑ c : Fin d,
        Ginv b c * cov.ricciTensor x (coordTangentBasis U x c) (coordTangentBasis U x b) := by
  let g := coordMetric U G hG hsymm hdet
  rw [g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
    (g.nondegenerate x) _ (coordTangentBasis U x)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dualBasis_coordTangentBasis U G hG hsymm hdet x Ginv hinv b, coordTangentDual_def]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma mlieBracket_coordVec_basis {U : Opens (EuclideanSpace ℝ (Fin d))}
    {X : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hX : MDiffAt (T% X) x) (k : Fin d) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) X (fun y ↦ coordTangentBasis U y k) x =
      - ∑ r : Fin d, fderiv ℝ (extendOpenSection U X) x.1 (EuclideanSpace.basisFun (Fin d) ℝ k) r •
        coordTangentBasis U x r := by
  apply (openEuclideanTangentEquiv U x).injective
  rw [mlieBracket_coord_eq hX ((contMDiff_coordTangentBasis U k x).mdifferentiableAt (by simp))]
  have hconst : extendOpenSection U (fun y ↦ coordTangentBasis U y k) =ᶠ[𝓝 x.1]
      fun _ ↦ EuclideanSpace.basisFun (Fin d) ℝ k := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extendOpenSection_mem _ hy, openEuclideanTangentEquiv_coordTangentBasis]
  rw [hconst.fderiv_eq, fderiv_const_apply, zero_apply, zero_sub,
    openEuclideanTangentEquiv_coordTangentBasis, map_neg, map_sum]
  simp only [map_smul, openEuclideanTangentEquiv_coordTangentBasis]
  rw [← eq_sum_smul_basisFun]

private lemma fderiv_extendOpenSection_coord {U : Opens (EuclideanSpace ℝ (Fin d))}
    {X : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hX : DifferentiableAt ℝ (extendOpenSection U X) x.1) (k r : Fin d) :
    (fderiv ℝ (extendOpenSection U X) x.1 (EuclideanSpace.basisFun (Fin d) ℝ k)) r =
      fderiv ℝ (Function.extend Subtype.val
          (fun y : U ↦ openEuclideanTangentEquiv U y (X y) r) 0) x.1
        (EuclideanSpace.basisFun (Fin d) ℝ k) := by
  have heq : Function.extend Subtype.val
      (fun y : U ↦ openEuclideanTangentEquiv U y (X y) r) 0 =ᶠ[𝓝 x.1]
      fun y ↦ extendOpenSection U X y r := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩).trans
      (congrArg (fun v ↦ v r) (extendOpenSection_mem _ hy)).symm
  have hhas : HasFDerivAt (fun y ↦ extendOpenSection U X y r)
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp (fderiv ℝ (extendOpenSection U X) x.1)) x.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp x.1 hX.hasFDerivAt
  rw [heq.fderiv_eq, hhas.fderiv]; rfl

/-- **Coordinate Lie derivative of `coordMetric`** along a differentiable vector field `X`:
`(𝓛_X g)(∂_i, ∂_j) = ∑ r, (X^r ∂_r G_{ij} + G_{ir} ∂_j X^r + G_{rj} ∂_i X^r)`. -/
theorem lieDerivMetric_coordMetric_apply
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    {X : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hX : MDiffAt (T% X) x) (i j : Fin d) :
    (coordMetric U G hG hsymm hdet).lieDerivMetric
        (coordMetric U G hG hsymm hdet).leviCivitaConnection X x
        (coordTangentBasis U x i) (coordTangentBasis U x j) =
      ∑ r : Fin d,
        (openEuclideanTangentEquiv U x (X x) r *
            fderiv ℝ (fun y ↦ G y i j) x.1 (EuclideanSpace.basisFun (Fin d) ℝ r) +
          G x.1 i r *
            fderiv ℝ (Function.extend Subtype.val
                (fun y : U ↦ openEuclideanTangentEquiv U y (X y) r) 0)
              x.1 (EuclideanSpace.basisFun (Fin d) ℝ j) +
          G x.1 r j *
            fderiv ℝ (Function.extend Subtype.val
                (fun y : U ↦ openEuclideanTangentEquiv U y (X y) r) 0)
              x.1 (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
  let g := coordMetric U G hG hsymm hdet
  let B : Fin d → Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun k y ↦ coordTangentBasis U y k
  have hB : ∀ k, MDiffAt (T% (B k)) x := fun k ↦
    (contMDiff_coordTangentBasis U k x).mdifferentiableAt (by simp)
  rw [g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv hX (hB i) (hB j)]
  have hG_diff : DifferentiableAt ℝ (fun y ↦ G y i j) x.1 :=
    ((hG i j).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y ↦ g y (B i y) (B j y)) x (X x) =
      ∑ r : Fin d, openEuclideanTangentEquiv U x (X x) r *
        fderiv ℝ (fun y ↦ G y i j) x.1 (EuclideanSpace.basisFun (Fin d) ℝ r) := by
    rw [mvfderiv_open_eq_fderiv hG_diff
      (fun y ↦ coordMetric_coordTangentBasis U G hG hsymm hdet y i j) (X x)]
    conv_lhs => rw [eq_sum_smul_basisFun (openEuclideanTangentEquiv U x (X x))]
    simp [map_sum, map_smul, smul_eq_mul]
  have hX_diff := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hX
  have h2 : g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) X (B i) x) (B j x) =
      - ∑ r : Fin d, G x.1 r j *
        (fderiv ℝ (extendOpenSection U X) x.1 (EuclideanSpace.basisFun (Fin d) ℝ i)) r := by
    rw [mlieBracket_coordVec_basis hX i, map_neg, neg_apply, map_sum, sum_apply]
    exact congrArg (- ·) (Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, coordMetric_coordTangentBasis, mul_comm])
  have h3 : g x (B i x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) X (B j) x) =
      - ∑ r : Fin d, G x.1 i r *
        (fderiv ℝ (extendOpenSection U X) x.1 (EuclideanSpace.basisFun (Fin d) ℝ j)) r := by
    rw [mlieBracket_coordVec_basis hX j, map_neg, map_sum]
    exact congrArg (- ·) (Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, smul_eq_mul, coordMetric_coordTangentBasis, mul_comm])
  rw [h1, h2, h3]
  simp_rw [← fderiv_extendOpenSection_coord hX_diff]
  simp only [sub_neg_eq_add, Finset.sum_add_distrib]
  ring

/-- **Coordinate divergence formula** for a differentiable vector field `V` under
`coordCovariantDerivative U Γ`: `div V(x) = ∑ k, (∂_k V^k(x) + ∑ j, Γ x.1 k j k * V^j(x))`. -/
theorem divVec_coordCovariantDerivative_apply
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    {V : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hV : MDiffAt (T% V) x) :
    divVec (coordCovariantDerivative U Γ) V x =
      ∑ k : Fin d,
        (fderiv ℝ (Function.extend Subtype.val
              (fun y : U ↦ openEuclideanTangentEquiv U y (V y) k) 0)
            x.1 (EuclideanSpace.basisFun (Fin d) ℝ k) +
          ∑ j : Fin d, Γ x.1 k j k * openEuclideanTangentEquiv U x (V x) j) := by
  rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ (coordTangentBasis U x)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  have hV_diff := mdifferentiableAt_section_iff_differentiableAt_extendOpenSection.mp hV
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordTangentBasis_repr, coordCovariantDerivative_apply, map_add, PiLp.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [flatOpenCovariantDerivative_apply, ContinuousLinearEquiv.apply_symm_apply,
      openEuclideanTangentEquiv_coordTangentBasis, ← fderiv_extendOpenSection_coord hV_diff]
    rfl
  · rw [openEuclideanTangentEquiv_coordChristoffelOneForm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, sum_mul_coordTangentBasis]

end CoordinateConnection

/-! ### 4. Curved Warped-Exponential 2D Lorentzian Witness -/

section Witness

local instance instContMDiffCovariantDerivativeCoordLeviCivita
    {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (M := U)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Non-vacuity and curved Lorentzian coordinate witness: on `U = ⊤ ⊆ ℝ²` with the warped metric
`G(t, x) = diag(-1, e^{2t})`, `coordMetric` is Lorentzian of signature `(1, 1)`, its Levi-Civita
Christoffel symbols are `Γ^0_{11} = e^{2t}` and `Γ^1_{01} = Γ^1_{10} = 1`, its scalar curvature
is identically `2`, the zero connection has vanishing curvature tensor, and the flat covariant
derivative of the metric along `∂_0` in directions `(∂_1, ∂_1)` is `2 e^{2t}`. -/
theorem expWarped2DLorentzian_witness (x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) :
    let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p ↦ Matrix.diagonal ![(-1 : ℝ), Real.exp (2 * p 0)]
    let Γ : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun p i j k ↦
        if i = 1 ∧ j = 1 ∧ k = 0 then Real.exp (2 * p 0)
        else if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ k = 1 then 1
        else 0
    ∃ (hG : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ G p i j) (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (hsymm : ∀ p ∈ (⊤ : Opens _), (G p).IsSymm)
      (hdet : ∀ p ∈ (⊤ : Opens _), (G p).det ≠ 0),
      let g := coordMetric ⊤ G hG hsymm hdet
      IsLorentzianMetric 1 g ∧
      g.IsLeviCivitaConnection (coordCovariantDerivative ⊤ Γ) ∧
      g.scalarCurvature g.leviCivitaConnection x = 2 ∧
      (coordCovariantDerivative (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 0).curvatureTensor x = 0 ∧
      (coordCovariantDerivative (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 0).derivBilinearTensor
          g x (coordTangentBasis ⊤ x 1) (coordTangentBasis ⊤ x 1)
          (coordTangentBasis ⊤ x 0) = 2 * Real.exp (2 * x.1 0) := by
  let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p ↦ Matrix.diagonal ![(-1 : ℝ), Real.exp (2 * p 0)]
  let Γ : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun p i j k ↦
      if i = 1 ∧ j = 1 ∧ k = 0 then Real.exp (2 * p 0)
      else if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ k = 1 then 1
      else 0
  have hexp_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * p 0)) := by
    change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p))
    exact Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hG : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p ↦ G p i j)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> first | exact contDiffOn_const | exact hexp_cd.contDiffOn
  have hsymm : ∀ p ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))), (G p).IsSymm :=
    fun p _ ↦ Matrix.isSymm_diagonal _
  have hdet : ∀ p ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))), (G p).det ≠ 0 := fun p _ ↦ by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [Real.exp_ne_zero]
  have hexp_fderiv : ∀ (p : EuclideanSpace ℝ (Fin 2)) (c : Fin 2),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) p
        (EuclideanSpace.basisFun (Fin 2) ℝ c) =
        if c = 0 then 2 * Real.exp (2 * p 0) else 0 := fun p c ↦ by
    have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0))
        (Real.exp (2 * p 0) • ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p := by
      change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q)) _ p
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul 2).exp
    rw [hf.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.basisFun_apply]
    fin_cases c <;> simp [mul_comm]
  have hG_fderiv : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i j c : Fin 2),
      fderiv ℝ (fun q ↦ G q i j) p (EuclideanSpace.basisFun (Fin 2) ℝ c) =
        if i = 1 ∧ j = 1 ∧ c = 0 then 2 * Real.exp (2 * p 0) else 0 := fun p i j c ↦ by
    fin_cases i <;> fin_cases j <;> try (dsimp [G]; simp; done)
    change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) p _ = _
    rw [hexp_fderiv]; fin_cases c <;> simp
  have hΓ : ∀ i j k : Fin 2, ContDiffOn ℝ ∞ (fun p ↦ Γ p i j k)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := fun i j k ↦ by
    by_cases h1 : i = 1 ∧ j = 1 ∧ k = 0
    · simpa [Γ, h1] using hexp_cd.contDiffOn
    · simpa [Γ, h1] using contDiffOn_const
  have hΓsymm : ∀ y ∈ (⊤ : Opens _), ∀ i j k : Fin 2, Γ y i j k = Γ y j i k :=
    fun y _ i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Γ]
  have hΓLC : ∀ y ∈ (⊤ : Opens _), ∀ m n a : Fin 2,
      2 * ∑ s : Fin 2, G y s a * Γ y m n s =
        fderiv ℝ (fun z ↦ G z n a) y (EuclideanSpace.basisFun (Fin 2) ℝ m) +
        fderiv ℝ (fun z ↦ G z m a) y (EuclideanSpace.basisFun (Fin 2) ℝ n) -
        fderiv ℝ (fun z ↦ G z m n) y (EuclideanSpace.basisFun (Fin 2) ℝ a) := fun y _ m n a ↦ by
    fin_cases m <;> fin_cases n <;> fin_cases a <;>
      · simp only [hG_fderiv, Fin.sum_univ_two, Fin.isValue]; simp [G, Γ]
  refine ⟨hG, hsymm, hdet,
    isLorentzianMetric_coordMetric_of_diag ⊤ isPreconnected_univ G hG hsymm hdet (x₀ := 0)
      (Set.mem_univ 0) rfl (by norm_num)
      (fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | simp),
    isLeviCivitaConnection_coordCovariantDerivative ⊤ G hG hsymm hdet Γ hΓsymm hΓLC, ?_,
    curvatureTensor_coordCovariantDerivative_zero ⊤ x, ?_⟩
  · let g := coordMetric ⊤ G hG hsymm hdet
    have := contMDiffCovariantDerivative_coordCovariantDerivative ⊤ Γ hΓ
    have hcurv : g.leviCivitaConnection.curvatureTensor x =
        (coordCovariantDerivative ⊤ Γ).curvatureTensor x :=
      CovariantDerivative.curvatureTensor_congr (cov := g.leviCivitaConnection)
        (cov' := coordCovariantDerivative ⊤ Γ) (fun σ hσ y ↦ by
          ext v; exact leviCivitaConnection_coordMetric_apply ⊤ G hG hsymm hdet Γ hΓsymm hΓLC
            (hσ.mdifferentiable (by simp) y) v) x
    have hricci : g.leviCivitaConnection.ricciTensor x =
        (coordCovariantDerivative ⊤ Γ).ricciTensor x := by
      ext u v
      simp only [CovariantDerivative.ricciTensor_eq_sum _ x (coordTangentBasis ⊤ x), hcurv]
    let Ginv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), Real.exp (-(2 * x.1 0))]
    have hinv : G x.1 * Ginv = 1 := by
      ext a b; rw [Matrix.diagonal_mul_diagonal]
      fin_cases a <;> fin_cases b <;> simp [← Real.exp_add]
    have hΓ_fderiv : ∀ (p : EuclideanSpace ℝ (Fin 2)) (i j k c : Fin 2),
        fderiv ℝ (fun q ↦ Γ q i j k) p (EuclideanSpace.basisFun (Fin 2) ℝ c) =
          if i = 1 ∧ j = 1 ∧ k = 0 ∧ c = 0 then 2 * Real.exp (2 * p 0) else 0 := by
      intro p i j k c; fin_cases i <;> fin_cases j <;> fin_cases k <;> try (simp [Γ]; done)
      change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) p _ = _
      rw [hexp_fderiv]; fin_cases c <;> simp
    rw [g.scalarCurvature_def, hricci, ← g.scalarCurvature_def,
      scalarCurvature_coordMetric_of_inv ⊤ G hG hsymm hdet (coordCovariantDerivative ⊤ Γ) x
        Ginv hinv]
    simp_rw [ricciTensor_coordCovariantDerivative_apply ⊤ Γ fun i j k ↦
      ((hΓ i j k).contDiffAt Filter.univ_mem).differentiableAt (by simp), hΓ_fderiv]
    suffices hsc : 1 + Real.exp (-(2 * x.1 0)) *
        (2 * Real.exp (2 * x.1 0) - Real.exp (2 * x.1 0)) = 2 by
      simpa [Ginv, Fin.sum_univ_two, Γ] using hsc
    rw [show 2 * Real.exp (2 * x.1 0) - Real.exp (2 * x.1 0) = Real.exp (2 * x.1 0) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
  · rw [derivBilinearTensor_coordMetric_coordCovariantDerivative]
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * y 0)) x.1 _ - _ = _
    rw [hexp_fderiv x.1 0]; simp

end Witness

end PseudoRiemannian

end
