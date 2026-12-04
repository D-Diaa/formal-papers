/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HolomorphicSectionalCurvature
public import PaperLib.Geometry.Complex.ProjectiveSpaceCurvature
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization

/-!
# Kähler Submanifold Foundations and Complex Space Forms

Foundational real-manifold theory for pseudoholomorphic (holomorphic) isometric immersions into
Kähler manifolds and complex space forms `(N, h, J_N)` of constant holomorphic sectional
curvature `c`, together with Kähler immersions into flat `ℂ` / `ℂⁿ` and normalized Fubini–Study
complex projective space `(ℙ ℂ (Fin (d + 1) → ℂ), (2 / c) • g_FS)`:

1. **Kähler immersions and second fundamental form identities**:
   `PaperLib.KahlerSubmanifold.IsKahlerImmersion` (`IsIsometricImmersion I_M I_N ∞ φ` and
   `IsPseudoholomorphic J_M J_N φ`), tangential and normal `J_N`-invariance of `dφ_x(T_x M)`
   and `(dφ_x(T_x M))ᗮ`, complex bilinearity of the second fundamental form
   (`II(J u, v) = J(II(u, v))`, `II(u, J v) = J(II(u, v))`, `II(J u, J v) = -II(u, v)`),
   minimality (`tensionField = 0`, `meanCurvatureVector = 0`, `IsHarmonicMap`), and
   `J`-anticommutation of the shape operator (`A_ξ ∘ J_M = -J_M ∘ A_ξ` and `tr(A_ξ) = 0`).
2. **Complex space forms and curvature identities**:
   `PaperLib.KahlerSubmanifold.IsComplexSpaceForm` (`J_N.IsKahlerStructure` and
   `R^N(X, Y) Z = kahlerModelCurvatureTensor c (J_N.almostComplexStructureAt y) X Y Z`),
   algebraic Kähler polarization equivalence with constant holomorphic sectional curvature `c`,
   preservation under positive constant rescaling and pseudoholomorphic local Riemannian
   isometries, tangential closure of `R^N(dφ u, dφ v) dφ w` (so the Codazzi normal term
   vanishes), and the Kähler Gauss, Ricci–Gauss, and scalar-curvature identities:
   `Ric^M(u, v) = ((n + 1) / 2) * c * ⟪u, v⟫ - ∑_i ⟪II(u, e_i), II(v, e_i)⟫` and
   `Scal^M(x) = n * (n + 1) * c - ∑_{i, j} ‖II(e_i, e_j)‖²`.
3. **Canonical Kähler ambient space-form witnesses**:
   flat `ℂ` (`c = 0`), Fubini–Study complex projective space `ℙ ℂ (Fin (d + 1) → ℂ)` (`c = 2`),
   rescaled Fubini–Study projective space `(ℙ ℂ (Fin (d + 1) → ℂ), (2 / c) • g_FS)` (`c > 0`),
   and identity/non-vacuity Kähler immersion witnesses.

## Main declarations

- `PaperLib.KahlerSubmanifold.IsKahlerImmersion`,
  `PaperLib.KahlerSubmanifold.isKahlerImmersion_iff`,
  `PaperLib.KahlerSubmanifold.isKahlerImmersion_id`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.isKahlerStructure`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.manifoldSecondFundamentalForm_apply_left`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.manifoldSecondFundamentalForm_apply_right`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.manifoldSecondFundamentalForm_apply_apply`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.tensionField_eq_zero`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.meanCurvatureVector_eq_zero`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.isHarmonicMap`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.immersionShapeOperator_apply_J`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.immersionShapeOperator_J_left`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.trace_immersionShapeOperator_eq_zero`.
- `PaperLib.KahlerSubmanifold.kahler_curvature_eq_zero_of_holomorphic_eq_zero`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm`,
  `PaperLib.KahlerSubmanifold.isComplexSpaceForm_iff`,
  `PaperLib.KahlerSubmanifold.isComplexSpaceForm_iff_holomorphicSectionalCurvature`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm.curvatureTensor_eq`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm.holomorphicSectionalCurvature_eq`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm.ricciTensor_eq`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm.scalarCurvature_eq`,
  `PaperLib.KahlerSubmanifold.isComplexSpaceForm_rescale_const`,
  `PaperLib.KahlerSubmanifold.IsComplexSpaceForm.of_isLocalRiemannianIsometry`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.curvatureTensor_mfderiv_eq_of_isComplexSpaceForm`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.curvatureTensor_mem_range_of_isComplexSpaceForm`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.codazzi_eq_of_isComplexSpaceForm`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.inner_curvatureTensor_eq_kahlerModel_add_sff`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.
    inner_curvatureTensor_apply_J_eq_sub_two_norm_sq_sff`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.
    holomorphicSectionalCurvature_eq_sub_two_norm_sq_sff`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.ricciTensor_eq_sub_sum_inner_sff`,
  `PaperLib.KahlerSubmanifold.IsKahlerImmersion.scalarCurvature_eq_sub_sum_norm_sq_sff`.
- `PaperLib.KahlerSubmanifold.isComplexSpaceForm_complex_zero`,
  `PaperLib.KahlerSubmanifold.isComplexSpaceForm_fubiniStudy_two`,
  `PaperLib.KahlerSubmanifold.isComplexSpaceForm_fubiniStudy_rescale`,
  `PaperLib.KahlerSubmanifold.isKahlerImmersion_complex_id`,
  `PaperLib.KahlerSubmanifold.isKahlerImmersion_fubiniStudy_id`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open TauCeti hiding meanCurvatureVector meanCurvatureVector_def
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization Manifold
open scoped RealInnerProductSpace TauCeti TauCeti.ComplexManifold Topology

namespace PaperLib.KahlerSubmanifold

/-! ### 1. Kähler immersions and complex-bilinear second fundamental form -/

section KahlerImmersion

section BasicDefs

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- A smooth map `φ : M → N` between Riemannian manifolds equipped with smooth almost complex
structures `J_M` and `J_N` is a **Kähler immersion** if it is a `C^∞` isometric immersion and
`(J_M, J_N)`-pseudoholomorphic. -/
structure IsKahlerImmersion (J_M : SmoothAlmostComplexStructure I_M M)
    (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) : Prop where
  /-- `φ` is a `C^∞` isometric immersion. -/
  isIsometricImmersion : IsIsometricImmersion I_M I_N ∞ φ
  /-- `φ` is `(J_M, J_N)`-pseudoholomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic J_M J_N φ

@[simp, grind =]
theorem isKahlerImmersion_iff {J_M : SmoothAlmostComplexStructure I_M M}
    {J_N : SmoothAlmostComplexStructure I_N N} {φ : M → N} :
    IsKahlerImmersion J_M J_N φ ↔
      IsIsometricImmersion I_M I_N ∞ φ ∧ IsPseudoholomorphic J_M J_N φ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The identity map on any smooth Riemannian manifold with an almost complex structure is a
Kähler immersion. -/
theorem isKahlerImmersion_id (J_M : SmoothAlmostComplexStructure I_M M) :
    IsKahlerImmersion J_M J_M (id : M → M) :=
  ⟨IsIsometricImmersion.id I_M M ∞,
    isPseudoholomorphic_iff.mpr fun x ↦
      isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_id (I := I_M) x) fun _ ↦ rfl⟩

namespace IsKahlerImmersion

variable {J_M : SmoothAlmostComplexStructure I_M M}
  {J_N : SmoothAlmostComplexStructure I_N N} {φ : M → N}

/-- The differential of a Kähler immersion intertwines `J_M` and `J_N`. -/
theorem mfderiv_apply_commute (hφ : IsKahlerImmersion J_M J_N φ) (x : M)
    (v : TangentSpace I_M x) :
    mfderiv I_M I_N φ x (J_M x v) = J_N (φ x) (mfderiv I_M I_N φ x v) :=
  (isPseudoholomorphic_iff.mp hφ.isPseudoholomorphic x).mfderiv_apply_commute v

/-- If `J_N` is Riemannian-Hermitian, then `J_M` is automatically Riemannian-Hermitian along a
Kähler immersion `φ`. -/
theorem isRiemannianHermitian (hφ : IsKahlerImmersion J_M J_N φ)
    (hJN : J_N.IsRiemannianHermitian) : J_M.IsRiemannianHermitian := fun x u v ↦ by
  rw [← hφ.isIsometricImmersion.inner_mfderiv x (J_M x u) (J_M x v),
    hφ.mfderiv_apply_commute, hφ.mfderiv_apply_commute, hJN (φ x),
    hφ.isIsometricImmersion.inner_mfderiv]

/-- The tangent image `dφ_x(T_x M)` is `J_N`-invariant. -/
theorem apply_mem_range_mfderiv (hφ : IsKahlerImmersion J_M J_N φ) {x : M}
    {w : TangentSpace I_N (φ x)} (hw : w ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap) :
    J_N (φ x) w ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨J_M x v, hφ.mfderiv_apply_commute x v⟩

/-- If `J_N` is Riemannian-Hermitian, the normal space `(dφ_x(T_x M))ᗮ` is `J_N`-invariant. -/
theorem apply_mem_orthogonal_range_mfderiv (hφ : IsKahlerImmersion J_M J_N φ)
    (hJN : J_N.IsRiemannianHermitian) {x : M} {ξ : TangentSpace I_N (φ x)}
    (hξ : ξ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) :
    J_N (φ x) ξ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  change inner ℝ (mfderiv I_M I_N φ x v) (J_N (φ x) ξ) = 0
  rw [real_inner_comm, hJN.inner_apply_left (φ x) ξ (mfderiv I_M I_N φ x v),
    ← hφ.mfderiv_apply_commute x v, real_inner_comm]
  have hmem : mfderiv I_M I_N φ x (J_M x v) ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap :=
    ⟨J_M x v, rfl⟩
  rw [Submodule.mem_orthogonal] at hξ
  rw [hξ _ hmem, neg_zero]

/-- `J_N` commutes with the tangential orthogonal projection onto `dφ_x(T_x M)`. -/
theorem starProjection_range_apply_J [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsRiemannianHermitian) (x : M)
    (w : TangentSpace I_N (φ x)) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection (J_N (φ x) w) =
      J_N (φ x) ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection w) := by
  have : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have h1 : J_N (φ x) (K.starProjection w) ∈ K :=
    hφ.apply_mem_range_mfderiv (Submodule.starProjection_apply_mem K w)
  have h2 : J_N (φ x) w - J_N (φ x) (K.starProjection w) ∈ Kᗮ := by
    rw [← (J_N.toEndomorphism (φ x)).map_sub]
    exact hφ.apply_mem_orthogonal_range_mfderiv hJN (Submodule.sub_starProjection_mem_orthogonal w)
  exact Submodule.eq_starProjection_of_mem_orthogonal h1 h2

/-- `J_N` commutes with the normal orthogonal projection onto `(dφ_x(T_x M))ᗮ`. -/
theorem starProjection_orthogonal_apply_J [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsRiemannianHermitian) (x : M)
    (w : TangentSpace I_N (φ x)) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection (J_N (φ x) w) =
      J_N (φ x) ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection w) := by
  have : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have h1 : J_N (φ x) (Kᗮ.starProjection w) ∈ Kᗮ :=
    hφ.apply_mem_orthogonal_range_mfderiv hJN (Submodule.starProjection_apply_mem Kᗮ w)
  have h2 : J_N (φ x) w - J_N (φ x) (Kᗮ.starProjection w) ∈ (Kᗮ)ᗮ := by
    rw [← (J_N.toEndomorphism (φ x)).map_sub, Submodule.orthogonal_orthogonal]
    have hsub : w - Kᗮ.starProjection w = K.starProjection w := by
      have hsum := K.starProjection_add_starProjection_orthogonal w
      exact sub_eq_of_eq_add hsum.symm
    rw [hsub]
    exact hφ.apply_mem_range_mfderiv (Submodule.starProjection_apply_mem K w)
  exact Submodule.eq_starProjection_of_mem_orthogonal h1 h2

end IsKahlerImmersion

end BasicDefs

section SecondFundamentalFormAndKahler

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

namespace IsKahlerImmersion

variable {J_M : SmoothAlmostComplexStructure I_M M}
  {J_N : SmoothAlmostComplexStructure I_N N} {φ : M → N}

omit [FiniteDimensional ℝ E_M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
private lemma pullback_leviCivitaConnection_apply_J
    (hJN : J_N.IsKahlerStructure)
    (fc : C^∞⟮I_M, M; I_N, N⟯)
    {W : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y}
    {x : M} (hW : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (W y)) x)
    (u : TangentSpace I_M x) :
    (((leviCivitaConnection I_N N).pullback I_M fc)
        (fun y ↦ (J_N (fc y) (W y) : ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)) x u :
          TangentSpace I_N (fc x)) =
      J_N (fc x) (((leviCivitaConnection I_N N).pullback I_M fc) W x u) := by
  have : IsManifold I_M 1 M := inferInstance
  have : IsManifold I_N 1 N := inferInstance
  have : IsManifold I_N (1 + 1) N := by
    simpa only [one_add_one_eq_two] using (IsManifold.of_le (n := ∞) (by simp) : IsManifold I_N 2 N)
  have : IsManifold I_N (∞ + 1) N := by simpa using (inferInstance : IsManifold I_N ∞ N)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M fc
  have hφ_sm := fc.contMDiff
  let e_N := trivializationAt E_N (TangentSpace I_N : N → Type _) (fc x)
  let b_N := Module.finBasis ℝ E_N
  have hxN : fc x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _
  let Jpb : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y →L[ℝ]
      ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ J_N.toEndomorphism (fc y)
  have hJN_pb : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : M ↦ ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y →L[ℝ]
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y) y (Jpb y)) := by
    rw [Bundle.Pullback.contMDiff_hom_section_iff fc hφ_sm]
    exact J_N.toEndomorphism.contMDiff.comp hφ_sm
  have hJN_md := (hJN_pb x).mdifferentiableAt (by simp)
  let cov := (leviCivitaConnection I_N N).pullback I_M fc
  let cov_N := leviCivitaConnection I_N N
  have hhom_eq : cov.hom cov Jpb x u = 0 := by
    have hfr (j : Fin (Module.finrank ℝ E_N)) :
        MDiffAt (T% (e_N.localFrame b_N j)) (fc x) :=
      ((e_N.contMDiffOn_localFrame_baseSet 1 b_N j).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e_N.open_baseSet.mem_nhds hxN)
    let fr_pb (j : Fin (Module.finrank ℝ E_N)) :
        Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
      fun y ↦ e_N.localFrame b_N j (fc y)
    have hfr_pb (j : Fin (Module.finrank ℝ E_N)) :
        MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
          (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
            (fr_pb j y)) x := by
      rw [mdifferentiableAt_section (IB := I_M) (F := E_N) (s := fr_pb j)]
      exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
        (s := e_N.localFrame b_N j)).mp (hfr j)).comp x (hφ_sm.mdifferentiable (by simp) x)
    have hJfr (j : Fin (Module.finrank ℝ E_N)) :
        MDiffAt (T% (fun z ↦ J_N z (e_N.localFrame b_N j z))) (fc x) :=
      J_N.mdifferentiableAt_apply (hfr j)
    ext w
    have hw : w = ∑ j, b_N.repr (e_N.continuousLinearMapAt ℝ (fc x)
        (w : TangentSpace I_N (fc x))) j • fr_pb j x :=
      b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hxN
        (w : TangentSpace I_N (fc x))
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul]
    have hj_hom := hom_apply cov cov hJN_md (hfr_pb j) u
    have h1 : (cov (fun y ↦ Jpb y (fr_pb j y)) x u : TangentSpace I_N (fc x)) =
        cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) :=
      pullback_comp_apply cov_N fc (hφ_sm.mdifferentiable (by simp) x) (hJfr j) u
    have h2 : (cov (fr_pb j) x u : TangentSpace I_N (fc x)) =
        cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u) :=
      pullback_comp_apply cov_N fc (hφ_sm.mdifferentiable (by simp) x) (hfr j) u
    have hjN := hJN.leviCivita_hom_eq_zero (fc x) (mfderiv I_M I_N fc x u)
      (e_N.localFrame b_N j (fc x))
    rw [cov_N.hom_apply cov_N (J_N.toEndomorphism.contMDiff.mdifferentiableAt (x := fc x) (by simp))
      (hfr j) (mfderiv I_M I_N fc x u)] at hjN
    rw [hj_hom]
    have hsub' : cov (fun y ↦ Jpb y (fr_pb j y)) x u - Jpb x (cov (fr_pb j) x u) = 0 := by
      have hsub : cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) -
          J_N.toEndomorphism (fc x) (cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u)) =
          0 := hjN
      have h1' : cov (fun y ↦ Jpb y (fr_pb j y)) x u =
          (cov_N (fun z ↦ J_N z (e_N.localFrame b_N j z)) (fc x) (mfderiv I_M I_N fc x u) :
            ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x) := h1
      have h2' : cov (fr_pb j) x u =
          (cov_N (e_N.localFrame b_N j) (fc x) (mfderiv I_M I_N fc x u) :
            ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x) := h2
      rw [h1', h2']
      exact hsub
    rw [hsub', smul_zero]
  have hhomW := hom_apply cov cov hJN_md hW u
  rw [hhom_eq, zero_apply] at hhomW
  exact (sub_eq_zero.mp hhomW.symm)

omit [FiniteDimensional ℝ E_M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma mdifferentiableAt_pullback_mfderiv
    (fc : C^∞⟮I_M, M; I_N, N⟯) {V : Π y : M, TangentSpace I_M y}
    {x : M} (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        ((mfderiv I_M I_N fc y (V y) :
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y))) x := by
  have : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  have htan : MDifferentiableAt I_M I_N.tangent
      (fun y ↦ TotalSpace.mk' E_N (fc y) (mfderiv I_M I_N fc y (V y))) x :=
    ((fc.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt (by simp)).comp x hV
  let s : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N fc y (V y)
  change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N y (s y)) x
  rw [mdifferentiableAt_section (IB := I_M) (F := E_N) (s := s)]
  exact (mdifferentiableAt_totalSpace _ _ |>.mp htan).2

/-- **Kähler submanifold second fundamental form commutation** (`II(u, J_M v) = J_N(II(u, v))`)
and **intrinsic Kähler structure** (`∇^M J_M = 0`): for any Kähler immersion `φ : M → N` into a
Kähler manifold `(N, J_N)` (with `[I_M.Boundaryless] [T2Space M]`), `J_M` is a Kähler structure on
`M` and `II_φ(x)(u, J_M x v) = J_N (φ x) (II_φ(x)(u, v))`. -/
theorem isKahlerStructure_and_secondFundamentalForm_apply_right
    [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) :
    J_M.IsKahlerStructure ∧
      ∀ (x : M) (u v : TangentSpace I_M x),
        manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v) =
          J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) := by
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.isIsometricImmersion.of_le (by simp)
  have hHermM : J_M.IsRiemannianHermitian := hφ.isRiemannianHermitian hJN.1
  let fc : C^∞⟮I_M, M; I_N, N⟯ := ⟨φ, hφ.isIsometricImmersion.contMDiff⟩
  have hkey (x : M) (u v : TangentSpace I_M x) :
      mfderiv I_M I_N φ x (leviCivitaConnection I_M M (fun y ↦ J_M y (FiberBundle.extend E_M v y))
          x u) +
        manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v) =
      mfderiv I_M I_N φ x (J_M x (leviCivitaConnection I_M M (FiberBundle.extend E_M v) x u)) +
        J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) := by
    let V := FiberBundle.extend E_M v
    have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
    have hJV : MDiffAt (T% (fun y ↦ J_M y (V y))) x := J_M.mdifferentiableAt_apply hV
    have hVx : V x = v := FiberBundle.extend_apply_self E_M v
    let dφV : Π y : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
      fun y ↦ mfderiv I_M I_N fc y (V y)
    have hdφV : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
          (dφV y)) x :=
      mdifferentiableAt_pullback_mfderiv fc hV
    have hpbJ := pullback_leviCivitaConnection_apply_J hJN fc hdφV u
    have heq_fun : (fun y ↦ (J_N (fc y) (dφV y) :
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)) =
        fun y ↦ (mfderiv I_M I_N fc y (J_M y (V y)) :
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y) :=
      funext fun y ↦ (hφ.mfderiv_apply_commute y (V y)).symm
    rw [heq_fun] at hpbJ
    have hg1 : (((leviCivitaConnection I_N N).pullback I_M fc)
        (fun y ↦ (mfderiv I_M I_N fc y (J_M y (V y)) :
          ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)) x u :
          TangentSpace I_N (φ x)) =
        mfderiv I_M I_N φ x (leviCivitaConnection I_M M (fun y ↦ J_M y (V y)) x u) +
          manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v) := by
      have h := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
        (φ := fc) hφ2 hJV u
      rwa [pullbackCovDeriv_def, hVx] at h
    have hg2 : (((leviCivitaConnection I_N N).pullback I_M fc) dφV x u :
          TangentSpace I_N (φ x)) =
        mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u) +
          manifoldSecondFundamentalForm I_M I_N φ x u v := by
      have h := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
        (φ := fc) hφ2 hV u
      rwa [pullbackCovDeriv_def, hVx] at h
    rw [hg1, hg2] at hpbJ
    have hadd : J_N (φ x) (mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u) +
          manifoldSecondFundamentalForm I_M I_N φ x u v) =
        mfderiv I_M I_N φ x (J_M x (leviCivitaConnection I_M M V x u)) +
          J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) := by
      have hlin := (J_N.toEndomorphism (φ x)).map_add
        (mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u))
        (manifoldSecondFundamentalForm I_M I_N φ x u v)
      have hcomm := hφ.mfderiv_apply_commute x (leviCivitaConnection I_M M V x u)
      exact hlin.trans (congrArg (· + _) hcomm.symm)
    exact hpbJ.trans hadd
  refine ⟨⟨hHermM, fun x u v ↦ ?_⟩, fun x u v ↦ ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
      VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
    let V := FiberBundle.extend E_M v
    have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
    have hVx : V x = v := FiberBundle.extend_apply_self E_M v
    have hJm : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) y
        (J_M.toEndomorphism y)) x :=
      J_M.toEndomorphism.contMDiff.mdifferentiableAt (by simp)
    have hhom := (leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M) hJm hV u
    rw [hVx] at hhom
    rw [hhom]
    apply hφ.isIsometricImmersion.mfderiv_injective x
    rw [map_zero, map_sub, sub_eq_zero]
    let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
    have htang := congrArg K.starProjection (hkey x u v)
    have hII1 : K.starProjection (manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v)) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem K) <| by
        rw [sub_zero]; exact manifoldSecondFundamentalForm_mem_orthogonal φ x u (J_M x v)
    have hII2 : K.starProjection (J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v)) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem K) <| by
        rw [sub_zero]
        exact hφ.apply_mem_orthogonal_range_mfderiv hJN.1
          (manifoldSecondFundamentalForm_mem_orthogonal φ x u v)
    have hP1 : K.starProjection (mfderiv I_M I_N φ x
          (leviCivitaConnection I_M M (fun y ↦ J_M y (V y)) x u)) =
        mfderiv I_M I_N φ x (leviCivitaConnection I_M M (fun y ↦ J_M y (V y)) x u) :=
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
    have hP2 : K.starProjection (mfderiv I_M I_N φ x (J_M x (leviCivitaConnection I_M M V x u))) =
        mfderiv I_M I_N φ x (J_M x (leviCivitaConnection I_M M V x u)) :=
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
    rw [map_add, map_add, hII1, hII2, add_zero, add_zero, hP1, hP2] at htang
    exact htang
  · have : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
      VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
    let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
    have hnorm := congrArg Kᗮ.starProjection (hkey x u v)
    have hP1 : Kᗮ.starProjection (mfderiv I_M I_N φ x
          (leviCivitaConnection I_M M (fun y ↦ J_M y (FiberBundle.extend E_M v y)) x u)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
    have hP2 : Kᗮ.starProjection (mfderiv I_M I_N φ x
          (J_M x (leviCivitaConnection I_M M (FiberBundle.extend E_M v) x u))) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
    have hII1 : Kᗮ.starProjection (manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v)) =
        manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v) :=
      Submodule.starProjection_eq_self_iff.mpr
        (manifoldSecondFundamentalForm_mem_orthogonal φ x u (J_M x v))
    have hII2 : Kᗮ.starProjection (J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v)) =
        J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) :=
      Submodule.starProjection_eq_self_iff.mpr
        (hφ.apply_mem_orthogonal_range_mfderiv hJN.1
          (manifoldSecondFundamentalForm_mem_orthogonal φ x u v))
    rw [map_add, map_add, hP1, hP2, zero_add, zero_add, hII1, hII2] at hnorm
    exact hnorm

/-- **Intrinsic Kähler structure**: any Kähler immersion into a Kähler manifold induces a Kähler
structure `∇^M J_M = 0` on the domain. -/
theorem isKahlerStructure [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) : J_M.IsKahlerStructure :=
  (hφ.isKahlerStructure_and_secondFundamentalForm_apply_right hJN).1

/-- **Complex linearity of `II` in the second slot**: `II(u, J_M v) = J_N (II(u, v))`. -/
theorem manifoldSecondFundamentalForm_apply_right [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u (J_M x v) =
      J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) :=
  (hφ.isKahlerStructure_and_secondFundamentalForm_apply_right hJN).2 x u v

/-- **Complex linearity of `II` in the first slot**: `II(J_M u, v) = J_N (II(u, v))`. -/
theorem manifoldSecondFundamentalForm_apply_left [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x (J_M x u) v =
      J_N (φ x) (manifoldSecondFundamentalForm I_M I_N φ x u v) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.isIsometricImmersion.contMDiff x).of_le (by simp)
  rw [manifoldSecondFundamentalForm_symm hφ2,
    hφ.manifoldSecondFundamentalForm_apply_right hJN x v u,
    manifoldSecondFundamentalForm_symm hφ2]

/-- **Complex bilinearity of `II`**: `II(J_M u, J_M v) = -II(u, v)`. -/
theorem manifoldSecondFundamentalForm_apply_apply [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x (J_M x u) (J_M x v) =
      -manifoldSecondFundamentalForm I_M I_N φ x u v := by
  rw [hφ.manifoldSecondFundamentalForm_apply_left hJN,
    hφ.manifoldSecondFundamentalForm_apply_right hJN, J_N.apply_apply]

/-- **Shape operator anticommutation with `J_M`**: `A_ξ (J_M u) = -J_M (A_ξ u)` for every ambient
vector `ξ ∈ T_{φ(x)} N`. -/
theorem immersionShapeOperator_apply_J [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (ξ : TangentSpace I_N (φ x)) (u : TangentSpace I_M x) :
    immersionShapeOperator I_M I_N φ x ξ (J_M x u) =
      -J_M x (immersionShapeOperator I_M I_N φ x ξ u) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.isIsometricImmersion.contMDiff x).of_le (by simp)
  have hHermM : J_M.IsRiemannianHermitian := hφ.isRiemannianHermitian hJN.1
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_immersionShapeOperator_apply hφ2, inner_neg_left, hHermM.inner_apply_left,
    neg_neg, inner_immersionShapeOperator_apply hφ2,
    hφ.manifoldSecondFundamentalForm_apply_left hJN,
    hφ.manifoldSecondFundamentalForm_apply_right hJN]

/-- **Shape operator covariance under `J_N`**: `A_{J_N ξ} u = J_M (A_ξ u)`. -/
theorem immersionShapeOperator_J_left [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (ξ : TangentSpace I_N (φ x)) (u : TangentSpace I_M x) :
    immersionShapeOperator I_M I_N φ x (J_N (φ x) ξ) u =
      J_M x (immersionShapeOperator I_M I_N φ x ξ u) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.isIsometricImmersion.contMDiff x).of_le (by simp)
  have hHermM : J_M.IsRiemannianHermitian := hφ.isRiemannianHermitian hJN.1
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_immersionShapeOperator_apply hφ2, hHermM.inner_apply_left,
    inner_immersionShapeOperator_apply hφ2, hφ.manifoldSecondFundamentalForm_apply_right hJN,
    hJN.1.inner_apply_left, neg_neg]

/-- **Trace-freeness of shape operators**: `trace (A_ξ) = 0` for every `ξ ∈ T_{φ(x)} N`. -/
theorem trace_immersionShapeOperator_eq_zero [I_M.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M)
    (ξ : TangentSpace I_N (φ x)) :
    LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ξ) = 0 := by
  let Jx := (J_M.almostComplexStructureAt x).linearEquiv
  have hconj : Jx.symm.conj (immersionShapeOperator I_M I_N φ x ξ) =
      -immersionShapeOperator I_M I_N φ x ξ := by
    ext u
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearMap.neg_apply, Jx,
      AlmostComplexStructure.linearEquiv_apply, AlmostComplexStructure.linearEquiv_symm_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      hφ.immersionShapeOperator_apply_J hJN x ξ u, map_neg, J_M.apply_apply, neg_neg]
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace I_M x)) hconj
  rw [LinearMap.trace_conj', map_neg] at htr
  linarith

/-- **Minimality of Kähler submanifolds** (tension field form): `τ(φ)(x) = 0` everywhere. -/
theorem tensionField_eq_zero [I_M.Boundaryless] [I_N.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M) :
    tensionField I_M I_N φ x = 0 := by
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.isIsometricImmersion.of_le (by simp)
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := (hφ.isIsometricImmersion.contMDiff x).of_le (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [inner_zero_left, tensionField_eq_sum_secondFundamentalForm hφ2 x b, sum_inner]
  have htr : ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)) ξ =
      LinearMap.trace ℝ (TangentSpace I_M x) (immersionShapeOperator I_M I_N φ x ξ) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (inner_immersionShapeOperator_apply hφ2x ξ (b i) (b i)).symm.trans
      (real_inner_comm (b i) (immersionShapeOperator I_M I_N φ x ξ (b i)))
  rw [htr, hφ.trace_immersionShapeOperator_eq_zero hJN x ξ]

/-- **Mean curvature vanishes** for every Kähler immersion into a Kähler manifold. -/
theorem meanCurvatureVector_eq_zero [I_M.Boundaryless] [I_N.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) (x : M) :
    meanCurvatureVector I_M I_N φ x = 0 := by
  rw [meanCurvatureVector_def, hφ.tensionField_eq_zero hJN x, smul_zero]

/-- **Every Kähler immersion into a Kähler manifold is a harmonic map.** -/
theorem isHarmonicMap [I_M.Boundaryless] [I_N.Boundaryless] [T2Space M]
    (hφ : IsKahlerImmersion J_M J_N φ) (hJN : J_N.IsKahlerStructure) :
    IsHarmonicMap I_M I_N φ :=
  isHarmonicMap_iff.mpr
    ⟨hφ.isIsometricImmersion.contMDiff.of_le (by simp), hφ.tensionField_eq_zero hJN⟩

end IsKahlerImmersion

end SecondFundamentalFormAndKahler

end KahlerImmersion

/-! ### 2. Complex space forms and Kähler polarization -/

section ComplexSpaceForm

section PointwisePolarization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Kähler algebraic curvature polarization**: if `B : V →ₗ V →ₗ V →ₗ V →ₗ ℝ` satisfies the
Riemann curvature symmetries (antisymmetry in `(1,2)` and `(3,4)`, first Bianchi identity, and
`J`-invariance `B(u, v, J w, J z) = B(u, v, w, z)`) and vanishes on every holomorphic section
`B(u, J u, J u, u) = 0`, then `B = 0`. -/
theorem kahler_curvature_eq_zero_of_holomorphic_eq_zero
    {J : AlmostComplexStructure V}
    {B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h1 : ∀ u v w z, B u v w z = -B v u w z)
    (h2 : ∀ u v w z, B u v w z = -B u v z w)
    (h3 : ∀ u v w z, B u v w z + B v w u z + B w u v z = 0)
    (hJ2 : ∀ u v w z, B u v (J w) (J z) = B u v w z)
    (hH : ∀ u : V, B u (J u) (J u) u = 0) :
    B = 0 := by
  have hpair (u v w z : V) : B u v w z = B w z u v := by
    have e1 : B u v w z + B v w u z + B w u v z = 0 := h3 u v w z
    have e2 : B v w z u + B w z v u + B z v w u = 0 := h3 v w z u
    have e3 : B w z u v + B z u w v + B u w z v = 0 := h3 w z u v
    have e4 : B z u v w + B u v z w + B v z u w = 0 := h3 z u v w
    have s3 : B v w z u = -B v w u z := h2 v w z u
    have s6 : B u v z w = -B u v w z := h2 u v z w
    have s7 : B w u v z = -B u w v z := h1 w u v z
    have s8 : B u w v z = -B u w z v := h2 u w v z
    have f1 : B w z v u = -B w z u v := h2 w z v u
    have f2 : B z u w v = -B z u v w := h2 z u w v
    have f3 : B v z u w = -B z v u w := h1 v z u w
    have f4 : B z v u w = -B z v w u := h2 z v u w
    linarith [e1, e2, e3, e4, s3, s6, s7, s8, f1, f2, f3, f4]
  have hJ1 (u v w z : V) : B (J u) (J v) w z = B u v w z := by
    rw [hpair, hJ2, ← hpair]
  have expand (a b : V) :
      B (a + b) (J (a + b)) (J (a + b)) (a + b) +
        B (a - b) (J (a - b)) (J (a - b)) (a - b) =
      2 * B a (J a) (J a) a + 2 * B b (J b) (J b) b +
        4 * B a (J b) (J b) a + 4 * B a (J a) (J b) b + 4 * B a (J b) (J a) b := by
    have ha1 : B a (J b) (J a) b = B b (J a) (J b) a := by
      rw [hpair a (J b) (J a) b, h1 (J a) b a (J b), h2 b (J a) a (J b), neg_neg]
    have ha3 : B b (J a) (J a) b = B a (J b) (J b) a := by
      have step1 : B b (J a) (J a) b = B (J b) (J (J a)) (J (J a)) (J b) := by
        rw [hJ1, hJ2]
      rw [step1, J.apply_apply]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      rw [h1 (J b) a a (J b), h2 a (J b) a (J b), neg_neg]
    have ha6 : B b (J b) (J a) a = B a (J a) (J b) b := by
      rw [hpair b (J b) (J a) a, h1 (J a) a b (J b), h2 a (J a) b (J b), neg_neg]
    have hs1 : B (a + b) (J (a + b)) (J (a + b)) (a + b) =
        B a (J a) (J a) a + B a (J a) (J a) b + B a (J a) (J b) a + B a (J a) (J b) b +
        B a (J b) (J a) a + B a (J b) (J a) b + B a (J b) (J b) a + B a (J b) (J b) b +
        B b (J a) (J a) a + B b (J a) (J a) b + B b (J a) (J b) a + B b (J a) (J b) b +
        B b (J b) (J a) a + B b (J b) (J a) b + B b (J b) (J b) a + B b (J b) (J b) b := by
      simp only [J.apply_add, map_add, LinearMap.add_apply]; ring
    have hs2 : B (a - b) (J (a - b)) (J (a - b)) (a - b) =
        B a (J a) (J a) a - B a (J a) (J a) b - B a (J a) (J b) a + B a (J a) (J b) b -
        B a (J b) (J a) a + B a (J b) (J a) b + B a (J b) (J b) a - B a (J b) (J b) b -
        B b (J a) (J a) a + B b (J a) (J a) b + B b (J a) (J b) a - B b (J a) (J b) b +
        B b (J b) (J a) a - B b (J b) (J a) b - B b (J b) (J b) a + B b (J b) (J b) b := by
      have hneg1 (x y z w : V) : B ((-1 : ℝ) • x) y z w = -B x y z w := by
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          neg_one_smul]
      have hneg2 (x y z w : V) : B x ((-1 : ℝ) • y) z w = -B x y z w := by
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, neg_one_smul]
      have hneg3 (x y z w : V) : B x y ((-1 : ℝ) • z) w = -B x y z w := by
        rw [map_smul, LinearMap.smul_apply, neg_one_smul]
      have hneg4 (x y z w : V) : B x y z ((-1 : ℝ) • w) = -B x y z w := by
        rw [map_smul, neg_one_smul]
      have h1_sub (x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : V) :
          B (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) (w₁ - w₂) =
            B (x₁ + (-1 : ℝ) • x₂) (y₁ + (-1 : ℝ) • y₂)
              (z₁ + (-1 : ℝ) • z₂) (w₁ + (-1 : ℝ) • w₂) := by
        simp only [sub_eq_add_neg, neg_one_smul]
      rw [J.apply_sub, h1_sub]
      simp only [map_add, LinearMap.add_apply, hneg1, hneg2, hneg3, hneg4]
      ring
    linarith [hs1, hs2, ha1, ha3, ha6]
  have hE1 (a b : V) : B a (J b) (J b) a + B a (J a) (J b) b + B a (J b) (J a) b = 0 := by
    have h := expand a b
    rw [hH (a + b), hH (a - b), hH a, hH b] at h
    linarith
  have hE2 (a b : V) : B a (J a) (J b) b = -2 * B a b b a := by
    have h := hE1 a (J b)
    have ht1 : B a (J (J b)) (J (J b)) a = B a b b a := by simp [J.apply_apply]
    have ht2 : B a (J a) (J (J b)) (J b) = B a (J a) (J b) b := by
      rw [J.apply_apply, map_neg, LinearMap.neg_apply, h2, neg_neg]
    have ht3 : B a (J (J b)) (J a) (J b) = B a b b a := by
      rw [J.apply_apply, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hJ2, h2, neg_neg]
    rw [ht1, ht2, ht3] at h
    linarith
  have hsec (u v : V) : B u v v u = 0 := by
    have he1 := hE1 u v
    have he2 := hE2 u v
    have he2J := hE2 u (J v)
    have ht2 : B u (J u) (J (J v)) (J v) = B u (J u) (J v) v := by
      rw [J.apply_apply, map_neg, LinearMap.neg_apply, h2, neg_neg]
    rw [ht2] at he2J
    have hbi1 : B u (J u) (J v) v + B (J u) (J v) u v + B (J v) u (J u) v = 0 :=
      h3 u (J u) (J v) v
    have hk1 : B (J u) (J v) u v = -B u v v u := by rw [hJ1, h2]
    have hk2 : B (J v) u (J u) v = -B u (J v) (J u) v := h1 (J v) u (J u) v
    linarith [he1, he2, he2J, hbi1, hk1, hk2]
  exact LinearMap.eq_of_cyclic_eq_zero_of_linearIndependent (by norm_num) h1 h2 h3
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    fun u v _ ↦ by simp [hsec u v]

private def kahlerModelQuadForm (c : ℝ) (J : AlmostComplexStructure V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.mk₂ ℝ
      (fun w z ↦ ⟪kahlerModelCurvatureTensor c J u v w, z⟫)
      (fun w₁ w₂ z ↦ by
        simp only [kahlerModelCurvatureTensor_def, inner_add_right, add_smul, map_add,
          smul_add, inner_sub_left, inner_add_left, real_inner_smul_left]
        ring)
      (fun r w z ↦ by
        simp only [kahlerModelCurvatureTensor_def, real_inner_smul_right, smul_smul,
          J.apply_smul, real_inner_smul_left, inner_sub_left, inner_add_left]
        ring)
      (fun w z₁ z₂ ↦ inner_add_right _ z₁ z₂)
      (fun r w z ↦ real_inner_smul_right _ z r))
    (fun u₁ u₂ v ↦ by
      ext w z
      simp only [LinearMap.add_apply, LinearMap.mk₂_apply, kahlerModelCurvatureTensor_def,
        inner_add_left, add_smul, smul_add, J.apply_add, inner_sub_left, real_inner_smul_left]
      ring)
    (fun r u v ↦ by
      ext w z
      simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, kahlerModelCurvatureTensor_def,
        real_inner_smul_left, J.apply_smul, smul_eq_mul, inner_sub_left, inner_add_left]
      ring)
    (fun u v₁ v₂ ↦ by
      ext w z
      simp only [LinearMap.add_apply, LinearMap.mk₂_apply, kahlerModelCurvatureTensor_def,
        inner_add_left, inner_add_right, add_smul, smul_add, J.apply_add, inner_sub_left,
        real_inner_smul_left]
      ring)
    (fun r u v ↦ by
      ext w z
      simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, kahlerModelCurvatureTensor_def,
        real_inner_smul_left, real_inner_smul_right, J.apply_smul, smul_eq_mul, inner_sub_left,
        inner_add_left]
      ring)

private lemma kahlerModelQuadForm_apply (c : ℝ) (J : AlmostComplexStructure V) (u v w z : V) :
    kahlerModelQuadForm c J u v w z = ⟪kahlerModelCurvatureTensor c J u v w, z⟫ := rfl

private lemma kahlerModelQuadForm_symmetries (c : ℝ) {J : AlmostComplexStructure V}
    (hJ : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) :
    (∀ u v w z, kahlerModelQuadForm c J u v w z = -kahlerModelQuadForm c J v u w z) ∧
    (∀ u v w z, kahlerModelQuadForm c J u v w z = -kahlerModelQuadForm c J u v z w) ∧
    (∀ u v w z, kahlerModelQuadForm c J u v w z + kahlerModelQuadForm c J v w u z +
      kahlerModelQuadForm c J w u v z = 0) ∧
    (∀ u v w z, kahlerModelQuadForm c J u v (J w) (J z) = kahlerModelQuadForm c J u v w z) := by
  have hskew (a b : V) : ⟪J a, b⟫ = -⟪a, J b⟫ := by
    have h := hJ a (J b); rw [J.apply_apply, inner_neg_right] at h; linarith
  refine ⟨fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v w z ↦ ?_, fun u v w z ↦ ?_⟩
  · rw [kahlerModelQuadForm_apply, kahlerModelQuadForm_apply,
      kahlerModelCurvatureTensor_antisymm c hJ v u w, inner_neg_left]
  · have h1 : ⟪J z, w⟫ = -⟪J w, z⟫ := by rw [hskew z w, real_inner_comm z (J w)]
    have h2 : ⟪J v, w⟫ = -⟪J w, v⟫ := by rw [hskew v w, real_inner_comm v (J w)]
    have h3 : ⟪J u, w⟫ = -⟪J w, u⟫ := by rw [hskew u w, real_inner_comm u (J w)]
    have h4 : ⟪J u, z⟫ = -⟪J z, u⟫ := by rw [hskew u z, real_inner_comm u (J z)]
    have h5 : ⟪J v, z⟫ = -⟪J z, v⟫ := by rw [hskew v z, real_inner_comm v (J z)]
    simp only [kahlerModelQuadForm_apply, kahlerModelCurvatureTensor_def, real_inner_smul_left,
      inner_sub_left, inner_add_left, h1, h2, h3, h4, h5,
      real_inner_comm z u, real_inner_comm z v, real_inner_comm w u, real_inner_comm w v]
    ring
  · have h1 : ⟪J v, w⟫ = -⟪J w, v⟫ := by rw [hskew v w, real_inner_comm v (J w)]
    have h2 : ⟪J u, w⟫ = -⟪J w, u⟫ := by rw [hskew u w, real_inner_comm u (J w)]
    have h3 : ⟪J u, v⟫ = -⟪J v, u⟫ := by rw [hskew u v, real_inner_comm u (J v)]
    simp only [kahlerModelQuadForm_apply, kahlerModelCurvatureTensor_def, real_inner_smul_left,
      inner_sub_left, inner_add_left, h1, h2, h3,
      real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
    ring
  · simp only [kahlerModelQuadForm_apply, kahlerModelCurvatureTensor_def, real_inner_smul_left,
      inner_sub_left, inner_add_left, J.apply_apply, inner_neg_left,
      hJ v w, hJ u w, hJ u z, hJ v z, hskew v w, hskew u w, hskew u z, hskew v z]
    rw [hskew w z, real_inner_comm (J z) w, hskew z w]
    ring

end PointwisePolarization

section ManifoldSpaceForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Kähler manifold `(M, g, J)` is a **complex space form** of constant holomorphic
sectional curvature `c` if `J` is a Kähler structure (`∇ J = 0`) and its Riemann curvature tensor
has the constant-holomorphic-sectional-curvature model form
`R(u, v) w = kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) u v w` at every point. -/
structure IsComplexSpaceForm (J : SmoothAlmostComplexStructure I M) (c : ℝ) : Prop where
  /-- `J` is a Kähler structure (`∇ J = 0`). -/
  isKahlerStructure : J.IsKahlerStructure
  /-- The Riemann curvature tensor equals the Kähler model curvature tensor of curvature `c`. -/
  curvatureTensor_eq' : ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).curvatureTensor x u v w =
      kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) u v w

@[grind =]
theorem isComplexSpaceForm_iff {J : SmoothAlmostComplexStructure I M} {c : ℝ} :
    IsComplexSpaceForm J c ↔
      J.IsKahlerStructure ∧ ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w =
          kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) u v w :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma inner_almostComplexStructureAt_eq {J : SmoothAlmostComplexStructure I M}
    (hHerm : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := by
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hHerm x u v

/-- **Characterization of complex space forms by constant holomorphic sectional curvature**:
a smooth Kähler manifold `(M, g, J)` is a complex space form of curvature `c` if and only if
`J` is Kähler and `H_J(x, v) = c` for every `x : M` and `v ≠ 0`. -/
theorem isComplexSpaceForm_iff_holomorphicSectionalCurvature
    (J : SmoothAlmostComplexStructure I M) (c : ℝ) :
    IsComplexSpaceForm J c ↔
      J.IsKahlerStructure ∧ ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
        holomorphicSectionalCurvature J x v = c := by
  constructor
  · rintro ⟨hK, hR⟩
    refine ⟨hK, fun x v hv ↦ ?_⟩
    rw [holomorphicSectionalCurvature_def, hR x v (J x v) (J x v)]
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
      kahlerModelCurvatureTensor_holomorphicSectional c
        (inner_almostComplexStructureAt_eq hK.1 x) hv
  · rintro ⟨hK, hH⟩
    refine ⟨hK, fun x u v w ↦ ?_⟩
    let cov := leviCivitaConnection I M
    have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
    let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
        TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun a b ↦ cov.riemannCurvatureTensor x a b -
          kahlerModelQuadForm c (J.almostComplexStructureAt x) a b)
        (fun a₁ a₂ b ↦ by ext d e; simp; ring)
        (fun r a b ↦ by ext d e; simp; ring)
        (fun a b₁ b₂ ↦ by ext d e; simp; ring)
        (fun r a b ↦ by ext d e; simp; ring)
    have hT_apply (a b d e : TangentSpace I x) :
        T a b d e = cov.riemannCurvatureTensor x a b d e -
          kahlerModelQuadForm c (J.almostComplexStructureAt x) a b d e := rfl
    have hsym := kahlerModelQuadForm_symmetries c (inner_almostComplexStructureAt_eq hK.1 x)
    have hT0 : T = 0 := by
      refine kahler_curvature_eq_zero_of_holomorphic_eq_zero (J := J.almostComplexStructureAt x)
        (fun a b d e ↦ ?_) (fun a b d e ↦ ?_) (fun a b d e ↦ ?_) (fun a b d e ↦ ?_) (fun a ↦ ?_)
      · simp only [hT_apply, cov.riemannCurvatureTensor_antisymm_first x a b d e,
          hsym.1 a b d e]; ring
      · simp only [hT_apply,
          IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hLC.isMetricCompatible x
            a b d e, hsym.2.1 a b d e]; ring
      · simp only [hT_apply]
        have hc1 := cov.riemannCurvatureTensor_cyclic_eq_zero hLC.torsion x a b d e
        have hc2 := hsym.2.2.1 a b d e
        linarith
      · simp only [hT_apply, hsym.2.2.2 a b d e, cov.riemannCurvatureTensor_apply]
        congr 1
        simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          cov, hK.curvatureTensor_apply_right, hK.1.inner_apply]
      · simp only [hT_apply, cov.riemannCurvatureTensor_apply,
          kahlerModelQuadForm_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        by_cases ha : a = 0
        · subst ha; simp [kahlerModelCurvatureTensor_def]
        · have ha4 : ‖a‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr ha)
          have h1 := hH x a ha
          rw [holomorphicSectionalCurvature_def, div_eq_iff ha4] at h1
          have h2 := kahlerModelCurvatureTensor_holomorphicSectional c
            (inner_almostComplexStructureAt_eq hK.1 x) ha
          rw [div_eq_iff ha4] at h2
          simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h2
          linarith
    refine ext_inner_right ℝ fun z ↦ ?_
    have hz : T u v w z = 0 := by rw [hT0]; rfl
    rw [hT_apply, cov.riemannCurvatureTensor_apply, kahlerModelQuadForm_apply] at hz
    exact sub_eq_zero.mp hz

namespace IsComplexSpaceForm

variable {J : SmoothAlmostComplexStructure I M} {c : ℝ}

theorem curvatureTensor_eq (h : IsComplexSpaceForm J c) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) u v w :=
  h.curvatureTensor_eq' x u v w

theorem holomorphicSectionalCurvature_eq (h : IsComplexSpaceForm J c) (x : M)
    {v : TangentSpace I x} (hv : v ≠ 0) :
    holomorphicSectionalCurvature J x v = c :=
  ((isComplexSpaceForm_iff_holomorphicSectionalCurvature J c).mp h).2 x v hv

/-- **Kähler–Einstein Ricci curvature** of a `2m`-dimensional complex space form of curvature `c`:
`Ric(u, v) = ((m + 1) / 2) * c * ⟪u, v⟫`. -/
theorem ricciTensor_eq (h : IsComplexSpaceForm J c) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v = (((m : ℝ) + 1) / 2) * c * ⟪u, v⟫ := by
  have hdiag (w : TangentSpace I x) :
      (leviCivitaConnection I M).ricciTensor x w w = (((m : ℝ) + 1) / 2) * c * ‖w‖ ^ 2 := by
    have hdim_tx : Module.finrank ℝ (TangentSpace I x) = 2 * m :=
      (TauCeti.finrank_tangentSpace (I := I) x).trans hdim
    have hric : (leviCivitaConnection I M).ricciTensor x w w =
        LinearMap.trace ℝ (TangentSpace I x)
          (kahlerModelRicciEndo c (J.almostComplexStructureAt x) w) := by
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b w w,
        LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h.curvatureTensor_eq x (b i) w w,
        kahlerModelCurvatureTensor_eq_ricciEndo c (inner_almostComplexStructureAt_eq h.1.1 x) w
          (b i)]
    rw [hric, (kahlerModelCurvatureTensor_ricci_and_orthogonalRicci c
      (inner_almostComplexStructureAt_eq h.1.1 x) hdim_tx w).1]
    ring
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hsym : (leviCivitaConnection I M).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x v u :=
    IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion x u v
  have hadd := hdiag (u + v)
  have hsub := hdiag (u - v)
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hsym,
    norm_add_sq_real, norm_sub_sq_real] at hadd hsub
  linarith

/-- **Constant scalar curvature** of a `2m`-dimensional complex space form of curvature `c`:
`Scal(x) = m * (m + 1) * c`. -/
theorem scalarCurvature_eq (h : IsComplexSpaceForm J c) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = (m : ℝ) * ((m : ℝ) + 1) * c := by
  have hric : (leviCivitaConnection I M).ricciTensor x =
      ((((m : ℝ) + 1) / 2) * c) • innerₗ (TangentSpace I x) := by
    ext u v; exact h.ricciTensor_eq hdim x u v
  have hdim_tx : Module.finrank ℝ (TangentSpace I x) = 2 * m :=
    (TauCeti.finrank_tangentSpace (I := I) x).trans hdim
  rw [CovariantDerivative.scalarCurvature_eq_of_ricciTensor_eq_smul_inner _ x _ hric, hdim_tx]
  push_cast; ring

end IsComplexSpaceForm

end ManifoldSpaceForm

section RescaleAndIsometrySpaceForm

/-- **Constant metric rescaling of a complex space form**: rescaling `g` by `a > 0` turns a
complex space form of curvature `c` into a complex space form of curvature `a⁻¹ * c`. -/
theorem isComplexSpaceForm_rescale_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) {c a : ℝ} (ha : 0 < a)
    (h : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g
      IsComplexSpaceForm J c) :
    let ga := g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ga.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle ga
    IsComplexSpaceForm J (a⁻¹ * c) := by
  let ga := g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ga.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle ga
  have hK : J.IsKahlerStructure := by
    refine ⟨fun x u v ↦ ?_, fun x u v ↦ ?_⟩
    · change ga.inner x (J x u) (J x v) = ga.inner x u v
      rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.rescale_inner]
      have hJ_g : g.inner x (J x u) (J x v) = g.inner x u v := by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
          Bundle.instIsContMDiffRiemannianBundle g
        exact h.1.1 x u v
      exact congrArg (a * ·) hJ_g
    · let V := FiberBundle.extend E v
      have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
      have hJV : MDiffAt (T% (fun y ↦ J y (V y))) x := J.mdifferentiableAt_apply hV
      have hVx : V x = v := FiberBundle.extend_apply_self E v
      have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
      have hhom := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hV u
      rw [hVx] at hhom; rw [hhom]
      have hlc1 := g.leviCivitaConnection_rescale_const_apply (by simp) ha hJV
      have hlc2 := g.leviCivitaConnection_rescale_const_apply (by simp) ha hV
      have h1 : leviCivitaConnection I M (fun y ↦ J y (V y)) x u =
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
             Bundle.instIsContMDiffRiemannianBundle g
           leviCivitaConnection I M (fun y ↦ J y (V y)) x u) :=
        DFunLike.congr_fun hlc1 u
      have h2 : leviCivitaConnection I M V x u =
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
             Bundle.instIsContMDiffRiemannianBundle g
           leviCivitaConnection I M V x u) :=
        DFunLike.congr_fun hlc2 u
      rw [h1, h2]
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g
      have h0 := h.1.leviCivita_hom_eq_zero x u v
      have hhom0 := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hV u
      rw [hVx] at hhom0; rwa [hhom0] at h0
  rw [isComplexSpaceForm_iff_holomorphicSectionalCurvature]
  refine ⟨hK, fun x v hv ↦ ?_⟩
  have hsc := holomorphicSectionalCurvature_rescale g J ha x v
  have hval : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      holomorphicSectionalCurvature J x v) = c := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    exact h.holomorphicSectionalCurvature_eq x hv
  exact hsc.trans (congrArg (a⁻¹ * ·) hval)

/-- **Pseudoholomorphic local-isometry pullback of complex space forms**: if `f : M₁ → M₂` is a
pseudoholomorphic local Riemannian isometry into a complex space form `(M₂, J₂, c)` (with
boundaryless models), then `(M₁, J₁)` is also a complex space form of curvature `c`. -/
theorem IsComplexSpaceForm.of_isLocalRiemannianIsometry
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    {f : M₁ → M₂} {c : ℝ} (hM₂ : IsComplexSpaceForm J₂ c)
    (hf : IsLocalRiemannianIsometry I₁ I₂ f) (hhol : IsPseudoholomorphic J₁ J₂ f) :
    IsComplexSpaceForm J₁ c := by
  have hKimm : IsKahlerImmersion J₁ J₂ f :=
    ⟨IsLocalRiemannianIsometry.isIsometricImmersion hf, hhol⟩
  rw [isComplexSpaceForm_iff_holomorphicSectionalCurvature]
  refine ⟨hKimm.isKahlerStructure hM₂.1, fun x v hv ↦ ?_⟩
  rw [← holomorphicSectionalCurvature_isLocalRiemannianIsometry hf
    (isPseudoholomorphic_iff.mp hhol x) v]
  exact hM₂.holomorphicSectionalCurvature_eq (f x) fun h0 ↦
    hv (hf.mfderiv_injective x (h0.trans (map_zero _).symm))

end RescaleAndIsometrySpaceForm

end ComplexSpaceForm

/-! ### 3. Kähler submanifolds in complex space forms: Gauss, Codazzi, and Ricci -/

section SubmanifoldSpaceForm

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [I_M.Boundaryless]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

namespace IsKahlerImmersion

variable {J_M : SmoothAlmostComplexStructure I_M M}
  {J_N : SmoothAlmostComplexStructure I_N N} {φ : M → N} {c : ℝ}

omit [FiniteDimensional ℝ E_M] [T2Space M] [I_M.Boundaryless]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- In a complex space form `(N, J_N, c)`, the ambient curvature tensor applied to tangent vectors
`dφ u, dφ v, dφ w` equals the pushed-forward intrinsic Kähler model tensor:
`R^N(dφ u, dφ v) dφ w = dφ(kahlerModelCurvatureTensor c (J_M x) u v w)`. -/
theorem curvatureTensor_mfderiv_eq_of_isComplexSpaceForm
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) (u v w : TangentSpace I_M x) :
    (leviCivitaConnection I_N N).curvatureTensor (φ x)
        (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w) =
      mfderiv I_M I_N φ x
        (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x) u v w) := by
  rw [hN.curvatureTensor_eq (φ x), kahlerModelCurvatureTensor_def, kahlerModelCurvatureTensor_def]
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ← hφ.mfderiv_apply_commute, hφ.isIsometricImmersion.inner_mfderiv, map_smul, map_sub, map_add]

omit [FiniteDimensional ℝ E_M] [T2Space M] [I_M.Boundaryless]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- In a complex space form, `R^N(dφ u, dφ v) dφ w` is purely tangential to `M`. -/
theorem curvatureTensor_mem_range_of_isComplexSpaceForm
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) (u v w : TangentSpace I_M x) :
    (leviCivitaConnection I_N N).curvatureTensor (φ x)
        (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w) ∈
      LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := by
  rw [hφ.curvatureTensor_mfderiv_eq_of_isComplexSpaceForm hN x u v w]
  exact LinearMap.mem_range_self _ _

/-- **Codazzi symmetry in a complex space form**: for any Kähler immersion `φ : M → N` into a
complex space form `(N, J_N, c)`, the normal covariant derivative of the second fundamental form
is totally symmetric: `(∇^⊥_X II)(Y, Z) = (∇^⊥_Y II)(X, Z)`. -/
theorem codazzi_eq_of_isComplexSpaceForm
    {fc : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsKahlerImmersion J_M J_N fc)
    (hN : IsComplexSpaceForm J_N c) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y Z : Π y : M, TangentSpace I_M y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    covDerivSecondFundamentalForm I_M I_N fc X Y Z x =
      covDerivSecondFundamentalForm I_M I_N fc Y X Z x := by
  have hcod := codazzi_equation hφ.isIsometricImmersion hU hx hX hY hZ
  have hzero : (LinearMap.range (mfderiv I_M I_N fc x).toLinearMap)ᗮ.starProjection
      ((leviCivitaConnection I_N N).curvatureTensor (fc x)
        (mfderiv I_M I_N fc x (X x)) (mfderiv I_M I_N fc x (Y x)) (mfderiv I_M I_N fc x (Z x))) =
      0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (hφ.curvatureTensor_mem_range_of_isComplexSpaceForm hN x (X x) (Y x) (Z x))
  rw [hzero] at hcod
  exact sub_eq_zero.mp hcod.symm

/-- **Kähler Gauss curvature equation in a complex space form**:
`⟪R^M(u, v) w, z⟫ = ⟪R_c^{J_M}(u, v) w, z⟫ + ⟪II(v, w), II(u, z)⟫ - ⟪II(u, w), II(v, z)⟫`. -/
theorem inner_curvatureTensor_eq_kahlerModel_add_sff
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) (u v w z : TangentSpace I_M x) :
    inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x u v w) z =
      inner ℝ (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x) u v w) z +
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x v w)
          (manifoldSecondFundamentalForm I_M I_N φ x u z) -
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u w)
          (manifoldSecondFundamentalForm I_M I_N φ x v z) := by
  rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm
      (hφ.isIsometricImmersion.of_le (by simp)) x u v w z,
    hφ.curvatureTensor_mfderiv_eq_of_isComplexSpaceForm hN x u v w,
    hφ.isIsometricImmersion.inner_mfderiv]

/-- **Holomorphic sectional curvature Gauss identity**:
`H_M(x, v) = c - 2 * ‖II(v, v)‖² / ‖v‖⁴` (numerator form
`⟪R^M(v, J_M v)(J_M v), v⟫ = c * ‖v‖⁴ - 2 * ‖II(v, v)‖²`). -/
theorem inner_curvatureTensor_apply_J_eq_sub_two_norm_sq_sff
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) (v : TangentSpace I_M x) :
    inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x v (J_M x v) (J_M x v)) v =
      c * ‖v‖ ^ 4 - 2 * ‖manifoldSecondFundamentalForm I_M I_N φ x v v‖ ^ 2 := by
  have hHermM : J_M.IsRiemannianHermitian := hφ.isRiemannianHermitian hN.1.1
  rw [hφ.inner_curvatureTensor_eq_kahlerModel_add_sff hN x v (J_M x v) (J_M x v) v]
  have hmod : inner ℝ (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x)
      v (J_M x v) (J_M x v)) v = c * ‖v‖ ^ 4 := by
    by_cases hv : v = 0
    · subst hv; simp [kahlerModelCurvatureTensor_def]
    · have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
      have h := kahlerModelCurvatureTensor_holomorphicSectional c
        (inner_almostComplexStructureAt_eq hHermM x) hv
      simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
      exact (div_eq_iff hv4).mp h
  rw [hmod, hφ.manifoldSecondFundamentalForm_apply_apply hN.1 x v v,
    hφ.manifoldSecondFundamentalForm_apply_right hN.1 x v v,
    hφ.manifoldSecondFundamentalForm_apply_left hN.1 x v v,
    inner_neg_left, real_inner_self_eq_norm_sq, hN.1.1 (φ x), real_inner_self_eq_norm_sq]
  ring

/-- **Holomorphic sectional curvature Gauss inequality**: for a Kähler immersion into a complex
space form of curvature `c`, `H_M(x, v) ≤ c` for every `v ≠ 0`, with exact defect
`c - 2 * ‖II(v, v)‖² / ‖v‖⁴`. -/
theorem holomorphicSectionalCurvature_eq_sub_two_norm_sq_sff
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    (x : M) {v : TangentSpace I_M x} (hv : v ≠ 0) :
    holomorphicSectionalCurvature J_M x v =
      c - 2 * ‖manifoldSecondFundamentalForm I_M I_N φ x v v‖ ^ 2 / ‖v‖ ^ 4 := by
  have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
  rw [holomorphicSectionalCurvature_def,
    hφ.inner_curvatureTensor_apply_J_eq_sub_two_norm_sq_sff hN x v, sub_div,
    mul_div_cancel_right₀ c hv4]

/-- **Ricci–Gauss identity for Kähler submanifolds in complex space forms**:
if `finrank ℝ E_M = 2n`, then for every orthonormal basis `b` of `T_x M` and all `u, v ∈ T_x M`,
`Ric^M(u, v) = ((n + 1) / 2) * c * ⟪u, v⟫ - ∑_i ⟪II(u, b i), II(v, b i)⟫`. -/
theorem ricciTensor_eq_sub_sum_inner_sff [I_N.Boundaryless]
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    {n : ℕ} (hdim : Module.finrank ℝ E_M = 2 * n)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    (u v : TangentSpace I_M x) :
    (leviCivitaConnection I_M M).ricciTensor x u v =
      (((n : ℝ) + 1) / 2) * c * ⟪u, v⟫ -
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u (b i))
          (manifoldSecondFundamentalForm I_M I_N φ x v (b i)) := by
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.isIsometricImmersion.of_le (by simp)
  have hφ2x : ContMDiffAt I_M I_N 2 φ x := (hφ.isIsometricImmersion.contMDiff x).of_le (by simp)
  have hHermM : J_M.IsRiemannianHermitian := hφ.isRiemannianHermitian hN.1.1
  have hdim_tx : Module.finrank ℝ (TangentSpace I_M x) = 2 * n :=
    (TauCeti.finrank_tangentSpace (I := I_M) x).trans hdim
  have hsum_zero : ∑ i, manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i) = 0 := by
    rw [← tensionField_eq_sum_secondFundamentalForm hφ2 x b]
    exact hφ.tensionField_eq_zero hN.1 x
  have hmod_trace :
      ∑ i, inner ℝ (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x) (b i) u v)
          (b i) =
        (((n : ℝ) + 1) / 2) * c * ⟪u, v⟫ := by
    have hL (w : TangentSpace I_M x) :
        kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x) w u v =
          (c / 4) • (⟪u, v⟫ • w - ⟪w, v⟫ • u + ⟪J_M x u, v⟫ • J_M x w -
            ⟪J_M x w, v⟫ • J_M x u - (2 * ⟪J_M x w, u⟫) • J_M x v) := by
      simp only [kahlerModelCurvatureTensor_def,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    have htr_id : ∑ i, inner ℝ (b i) (b i) = (2 * n : ℝ) := by
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card ι = 2 * n := by
        rw [← hdim_tx]; exact (Module.finrank_eq_card_basis b.toBasis).symm
      rw [hcard]; push_cast; rfl
    have htr_J : ∑ i, inner ℝ (J_M x (b i)) (b i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hHermM.inner_apply_self x (b i)
    have htr_pair (a d : TangentSpace I_M x) :
        ∑ i, ⟪b i, a⟫ * ⟪d, b i⟫ = ⟪d, a⟫ := by
      have h := congrArg (inner ℝ d) (b.sum_repr' a)
      rw [inner_sum] at h
      calc ∑ i, ⟪b i, a⟫ * ⟪d, b i⟫
          = ∑ i, inner ℝ d (⟪b i, a⟫ • b i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [real_inner_smul_right]
        _ = ⟪d, a⟫ := h
    have h1 : ∑ i, inner ℝ (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x)
          (b i) u v) (b i) =
        (c / 4) * (⟪u, v⟫ * (∑ i, inner ℝ (b i) (b i)) -
          ∑ i, ⟪b i, v⟫ * ⟪u, b i⟫ +
          ⟪J_M x u, v⟫ * (∑ i, inner ℝ (J_M x (b i)) (b i)) -
          ∑ i, ⟪J_M x (b i), v⟫ * ⟪J_M x u, b i⟫ -
          2 * ∑ i, ⟪J_M x (b i), u⟫ * ⟪J_M x v, b i⟫) := by
      rw [Finset.mul_sum]
      simp only [hL, real_inner_smul_left, inner_sub_left, inner_add_left,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    have hJpair (a d : TangentSpace I_M x) :
        ∑ i, ⟪J_M x (b i), a⟫ * ⟪d, b i⟫ = -⟪d, J_M x a⟫ := by
      calc ∑ i, ⟪J_M x (b i), a⟫ * ⟪d, b i⟫
          = ∑ i, (-⟪b i, J_M x a⟫) * ⟪d, b i⟫ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hHermM.inner_apply_left]
        _ = -∑ i, ⟪b i, J_M x a⟫ * ⟪d, b i⟫ := by simp [Finset.sum_neg_distrib]
        _ = -⟪d, J_M x a⟫ := by rw [htr_pair]
    rw [h1, htr_id, htr_pair v u, htr_J, hJpair v (J_M x u), hJpair u (J_M x v),
      hHermM x u v, hHermM x v u, real_inner_comm v u]
    ring
  rw [(leviCivitaConnection I_M M).ricciTensor_eq_sum_inner x b u v]
  have hterm (i : ι) :
      inner ℝ (b i) ((leviCivitaConnection I_M M).curvatureTensor x (b i) u v) =
        inner ℝ (kahlerModelCurvatureTensor c (J_M.almostComplexStructureAt x) (b i) u v) (b i) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v)
            (manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)) -
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x (b i) v)
            (manifoldSecondFundamentalForm I_M I_N φ x u (b i)) := by
    exact (real_inner_comm _ (b i)).trans
      (hφ.inner_curvatureTensor_eq_kahlerModel_add_sff hN x (b i) u v (b i))
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmod_trace, ← inner_sum, hsum_zero,
    inner_zero_right, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [manifoldSecondFundamentalForm_symm hφ2x (b i) v, real_inner_comm]

/-- **Scalar-curvature Gauss identity for Kähler submanifolds in complex space forms**:
if `finrank ℝ E_M = 2n`, then for every orthonormal basis `b` of `T_x M`,
`Scal^M(x) = n * (n + 1) * c - ∑ i, ∑ j, ‖II(b i, b j)‖²`. -/
theorem scalarCurvature_eq_sub_sum_norm_sq_sff [I_N.Boundaryless]
    (hφ : IsKahlerImmersion J_M J_N φ) (hN : IsComplexSpaceForm J_N c)
    {n : ℕ} (hdim : Module.finrank ℝ E_M = 2 * n)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    (leviCivitaConnection I_M M).scalarCurvature x =
      (n : ℝ) * ((n : ℝ) + 1) * c -
        ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x (b i) (b j)‖ ^ 2 := by
  have hdim_tx : Module.finrank ℝ (TangentSpace I_M x) = 2 * n :=
    (TauCeti.finrank_tangentSpace (I := I_M) x).trans hdim
  have hcard : Fintype.card ι = 2 * n := by
    rw [← hdim_tx]; exact (Module.finrank_eq_card_basis b.toBasis).symm
  rw [(leviCivitaConnection I_M M).scalarCurvature_eq_sum x b]
  simp_rw [hφ.ricciTensor_eq_sub_sum_inner_sff hN hdim x b, real_inner_self_eq_norm_sq,
    b.orthonormal.1, one_pow, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast; ring

end IsKahlerImmersion

end SubmanifoldSpaceForm

/-! ### 4. Canonical complex space-form and Kähler immersion witnesses -/

section Witnesses

open SmoothAlmostComplexStructure

/-- Flat `ℂ` with its standard Euclidean metric and canonical complex structure `ofComplexManifold`
is a complex space form of constant holomorphic sectional curvature `0`. -/
theorem isComplexSpaceForm_complex_zero :
    IsComplexSpaceForm (ofComplexManifold ℂ ℂ) 0 := by
  have hHerm : (ofComplexManifold ℂ ℂ).IsRiemannianHermitian := fun z u v ↦ by
    change ⟪NormedSpace.fromTangentSpace z (ofComplexManifold ℂ ℂ z u),
      NormedSpace.fromTangentSpace z (ofComplexManifold ℂ ℂ z v)⟫ =
      ⟪NormedSpace.fromTangentSpace z u, NormedSpace.fromTangentSpace z v⟫
    rw [fromTangentSpace_ofComplexManifold, fromTangentSpace_ofComplexManifold]
    simp [Complex.inner, smul_eq_mul]
  have hK : (ofComplexManifold ℂ ℂ).IsKahlerStructure := by
    refine ⟨hHerm, fun z u v ↦ ?_⟩
    set cov := leviCivitaConnection 𝓘(ℝ, ℂ) ℂ
    let v₀ : ℂ := NormedSpace.fromTangentSpace z v
    let V : Π w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w := fun w ↦ (NormedSpace.fromTangentSpace w).symm v₀
    have hV : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent (T% V) z :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const v₀)
    have hJV : (fun w ↦ ofComplexManifold ℂ ℂ w (V w)) =
        fun w ↦ (NormedSpace.fromTangentSpace w).symm (Complex.I * v₀) := by
      funext w
      apply (NormedSpace.fromTangentSpace w).injective
      rw [fromTangentSpace_ofComplexManifold, ContinuousLinearEquiv.apply_symm_apply]
      change Complex.I * v₀ = _
      rfl
    have hVz : V z = v := ContinuousLinearEquiv.symm_apply_apply _ _
    have hhom := cov.hom_apply cov
      ((ofComplexManifold ℂ ℂ).toEndomorphism.contMDiff.mdifferentiableAt (x := z) (by simp))
      hV u
    rw [hVz] at hhom
    rw [hhom, hJV]
    have h0 (a : ℂ) : cov (fun w ↦ (NormedSpace.fromTangentSpace w).symm a) z u = 0 := by
      have h := congrArg (fun L ↦ L u) (leviCivitaConnection_const_model_space (F := ℂ) a z)
      exact h
    rw [h0 (Complex.I * v₀), h0 v₀, map_zero, sub_self]
  rw [isComplexSpaceForm_iff]
  refine ⟨hK, fun z u v w ↦ ?_⟩
  rw [curvatureTensor_leviCivitaConnection_model_space]
  simp [kahlerModelCurvatureTensor_def]

/-- Standard complex projective space `ℙ ℂ (Fin (d + 1) → ℂ)` equipped with `fubiniStudyMetric d`
and its canonical complex structure is a complex space form of constant holomorphic sectional
curvature `2`. -/
theorem isComplexSpaceForm_fubiniStudy_two (d : ℕ) :
    have _ : FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)
    IsComplexSpaceForm (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))) 2 := by
  have _ : FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)
  rw [isComplexSpaceForm_iff_holomorphicSectionalCurvature]
  refine ⟨isKahlerStructure_fubiniStudy d, fun x v hv ↦ ?_⟩
  rw [holomorphicSectionalCurvature_eq_sectionalCurvature (isKahlerStructure_fubiniStudy d).1]
  exact sectionalCurvature_fubiniStudy_J x hv

/-- Rescaled complex projective space `(ℙ ℂ (Fin (d + 1) → ℂ), (2 / c) • g_FS)` (`c > 0`) is a
complex space form of constant holomorphic sectional curvature `c`. -/
theorem isComplexSpaceForm_fubiniStudy_rescale (d : ℕ) {c : ℝ} (hc : 0 < c) :
    have _ : FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)
    let g := (fubiniStudyMetric d).rescale (fun _ ↦ 2 / c) contMDiff_const
      fun _ ↦ div_pos two_pos hc
    let _ : RiemannianBundle (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
        (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    IsComplexSpaceForm (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))) c := by
  have _ : FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)
  have hres := isComplexSpaceForm_rescale_const (fubiniStudyMetric d)
    (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))) (div_pos two_pos hc)
    (isComplexSpaceForm_fubiniStudy_two d)
  have hval : (2 / c)⁻¹ * 2 = c := by field_simp [hc.ne']
  rwa [hval] at hres

/-- Concrete `[Nontrivial]` witness: the identity map on flat `ℂ` is a Kähler immersion into a
complex space form of curvature `0`, with vanishing second fundamental form, tension field, and
scalar curvature. -/
theorem isKahlerImmersion_complex_id :
    Nontrivial ℂ ∧
      IsComplexSpaceForm (ofComplexManifold ℂ ℂ) 0 ∧
      IsKahlerImmersion (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ) (id : ℂ → ℂ) ∧
      (∀ z : ℂ, tensionField 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z = 0) :=
  ⟨inferInstance, isComplexSpaceForm_complex_zero,
    isKahlerImmersion_id (ofComplexManifold ℂ ℂ),
    fun z ↦ (isKahlerImmersion_id (ofComplexManifold ℂ ℂ)).tensionField_eq_zero
      isComplexSpaceForm_complex_zero.isKahlerStructure z⟩

/-- Concrete `[Nontrivial]` witness: the identity map on `ℙ ℂ (Fin (d + 2) → ℂ)` (`d + 1 ≥ 1`)
is a Kähler immersion into a complex space form of curvature `2` with constant Ricci curvature
`(d + 2) g_FS` and scalar curvature `2 (d + 1) (d + 2)`. -/
theorem isKahlerImmersion_fubiniStudy_id (d : ℕ) :
    have _ : FiniteDimensional ℝ (Fin (d + 1) → ℂ) :=
      FiniteDimensional.trans ℝ ℂ (Fin (d + 1) → ℂ)
    let J := ofComplexManifold (Fin (d + 1) → ℂ) (ℙ ℂ (Fin (d + 2) → ℂ))
    Nontrivial (ℙ ℂ (Fin (d + 2) → ℂ)) ∧
      IsComplexSpaceForm J 2 ∧
      IsKahlerImmersion J J (id : ℙ ℂ (Fin (d + 2) → ℂ) → ℙ ℂ (Fin (d + 2) → ℂ)) ∧
      (∀ x : ℙ ℂ (Fin (d + 2) → ℂ),
        tensionField 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (id : ℙ ℂ (Fin (d + 2) → ℂ) → ℙ ℂ (Fin (d + 2) → ℂ)) x = 0) := by
  have _ : FiniteDimensional ℝ (Fin (d + 1) → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin (d + 1) → ℂ)
  let J := ofComplexManifold (Fin (d + 1) → ℂ) (ℙ ℂ (Fin (d + 2) → ℂ))
  have hnt : Nontrivial (ℙ ℂ (Fin (d + 2) → ℂ)) :=
    ⟨Projectivization.mk ℂ (Pi.single 0 1) (by simp),
      Projectivization.mk ℂ (Pi.single 1 1) (by simp), fun h ↦ by
        rw [Projectivization.mk_eq_mk_iff'] at h
        obtain ⟨a, ha⟩ := h
        have h0 := congrFun ha 0
        have h1 := congrFun ha 1
        simp at h0 h1⟩
  exact ⟨hnt, isComplexSpaceForm_fubiniStudy_two (d + 1), isKahlerImmersion_id J,
    fun x ↦ (isKahlerImmersion_id J).tensionField_eq_zero (isKahlerStructure_fubiniStudy (d + 1)) x⟩

end Witnesses

end PaperLib.KahlerSubmanifold
