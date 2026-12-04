/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.Operators
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Proportional
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Godbillon–Vey Invariant, Foliated Tension Form, and Sullivan Foliated Currents

Differential-form and de Rham cohomology infrastructure for codimension-one foliations and
Sullivan foliated `p`-currents on Riemannian manifolds:

1. **Codimension-one foliation from a unit `1`-form**: for a smooth `1`-form
   `θ : SmoothForm I M ℝ 1` metric-dual to a unit normal field `η`
   (`∀ x, ‖η x‖ = 1` and `∀ x v, θ.1 x ![v] = ⟪η x, v⟫`), the kernel distribution
   `kerOneFormDist θ x = RoughForm.ker θ.1 x` has orthogonal complement `ℝ ∙ η x` and satisfies
   `foliatedTension I (kerOneFormDist θ) x = leviCivitaConnection I M η x (η x)`.
2. **Godbillon–Vey cohomology class**: for any smooth `1`-forms `θ, α` with `θ` admitting a
   unit transverse field `η` (`∀ x, θ.1 x ![η x] = 1`) and
   `mextDerivₗ I 1 θ = SmoothForm.wedge α θ`, we prove `SmoothForm.wedge α (mextDerivₗ I 1 α)`
   is closed (`godbillonVeyForm_mem_closedForms`), define `godbillonVeyClass I M α hclosed` in
   `deRhamCohomology I M 3`, and prove gauge invariance
   (`godbillonVeyClass_eq_of_mextDerivₗ_eq_wedge`) under replacing `α` by any other `α'`
   satisfying `mextDerivₗ I 1 θ = SmoothForm.wedge α' θ`.
3. **Tension-form representation (`gv(θ) = [κ♭ ∧ dκ♭]`)**: defining the smooth metric-dual
   `1`-form `vectorFieldFlatForm` and `tensionFlatForm` (`κ♭`), we verify
   `mextDerivₗ I 1 θ = (-κ♭) ∧ θ` under `TauCeti`'s exterior-derivative and wedge sign conventions
   and deduce `godbillonVeyClass I M α hα = deRhamCohomology.mk I 3 ⟨κ♭ ∧ dκ♭, ...⟩`.
4. **Sullivan foliated `p`-currents and frame-expansion theorem**: for a measure `μ` and a
   leafwise `p`-frame `υ`, we define `foliatedCurrent μ υ α := ∫ x, α.1 x (υ x) ∂μ`, the
   foliated-cycle predicate `IsFoliatedCycle I D μ υ`, transverse vanishing under `mlieDerivForm`,
   the leafwise divergence formula `(L_X (f • χ_E))(υ) = X f + f * div_D X`, the top-leafwise
   scaling identity `(L_{g • Y} α)(υ) = (L_Y (g • α))(υ)`, and the frame-expansion theorem
   reducing `IsFoliatedCycle` to testing along the extrinsic frame fields
   `foliatedFrameVec I D f i`.
5. **`[Nontrivial]` witnesses**: flat codimension-one foliation on `ℝ³` (`gv = 0`), nontrivial
   Dirac foliated current / non-cycle witness on `ℝ`, and positive rank-1 foliated cycle witness
   on `AddCircle p` (`p > 0`) under Haar measure via Cartan's magic formula.

## Main declarations
- `TauCeti.Manifold.kerOneFormDist`,
  `TauCeti.Manifold.foliatedTension_kerOneFormDist_eq_leviCivita`.
- `TauCeti.Manifold.godbillonVeyForm_mem_closedForms`, `TauCeti.Manifold.godbillonVeyClass`,
  `TauCeti.Manifold.godbillonVeyClass_eq_of_mextDerivₗ_eq_wedge`.
- `TauCeti.Manifold.vectorFieldFlatForm`, `TauCeti.Manifold.tensionFlatForm`,
  `TauCeti.Manifold.mextDerivₗ_eq_neg_tensionFlatForm_wedge`,
  `TauCeti.Manifold.godbillonVeyClass_eq_tensionFlatForm`.
- `TauCeti.Manifold.foliatedCurrent`, `TauCeti.Manifold.smoothLieDerivForm`,
  `TauCeti.Manifold.IsFoliatedCycle`,
  `TauCeti.Manifold.mlieDerivForm_apply_eq_zero_of_vanishes_on_distribution`,
  `TauCeti.Manifold.mlieDerivForm_funSMul_apply_orthonormal`,
  `TauCeti.Manifold.mlieDerivForm_smul_left_eq_mlieDerivForm_funSMul`,
  `TauCeti.Manifold.isFoliatedCycle_of_forall_foliatedFrameVec`,
  `TauCeti.Manifold.isFoliatedCycle_haarAddCircle`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Codimension-one foliation determined by a unit `1`-form -/

section CodimOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The hyperplane distribution `E_x = ker(θ_x)` cut out by a smooth `1`-form `θ`. -/
def kerOneFormDist (θ : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  RoughForm.ker θ.1 x

/-- Definitional unfolding of `kerOneFormDist`. -/
theorem kerOneFormDist_def (θ : SmoothForm I M ℝ 1) (x : M) :
    kerOneFormDist θ x = RoughForm.ker θ.1 x := (rfl)

@[simp, grind =]
theorem mem_kerOneFormDist_iff (θ : SmoothForm I M ℝ 1) {x : M} {v : TangentSpace I x} :
    v ∈ kerOneFormDist θ x ↔ θ.1 x ![v] = 0 := by
  rw [kerOneFormDist_def, RoughForm.mem_ker]

section RiemannianCodimOne

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- If `θ` is metric-dual to `η`, then `v ∈ kerOneFormDist θ x ↔ ⟪η x, v⟫ = 0`. -/
theorem mem_kerOneFormDist_iff_inner_eq_zero {θ : SmoothForm I M ℝ 1}
    {η : Π x : M, TangentSpace I x} (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    {x : M} {v : TangentSpace I x} :
    v ∈ kerOneFormDist θ x ↔ inner ℝ (η x) v = 0 := by
  rw [mem_kerOneFormDist_iff, hθη]

/-- Orthogonal complement of `kerOneFormDist θ x` equals `ℝ ∙ η x` when `θ` is dual to `η`. -/
theorem orthogonal_kerOneFormDist_eq_span {θ : SmoothForm I M ℝ 1}
    {η : Π x : M, TangentSpace I x} (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v) (x : M) :
    (kerOneFormDist θ x)ᗮ = Submodule.span ℝ {η x} := by
  have hker : kerOneFormDist θ x = (Submodule.span ℝ {η x})ᗮ := by
    ext v
    rw [mem_kerOneFormDist_iff_inner_eq_zero hθη,
      Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  rw [hker, Submodule.orthogonal_orthogonal]

section FiniteDimCodimOne

variable [FiniteDimensional ℝ E]

/-- Explicit orthogonal projection onto `kerOneFormDist θ x`: `P_x v = v - ⟪η x, v⟫ • η x`. -/
theorem starProjection_kerOneFormDist {θ : SmoothForm I M ℝ 1}
    {η : Π x : M, TangentSpace I x} (hη_norm : ∀ x, ‖η x‖ = 1)
    (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v) (x : M) (v : TangentSpace I x) :
    (kerOneFormDist θ x).starProjection v = v - inner ℝ (η x) v • η x := by
  have hηη : inner ℝ (η x) (η x) = 1 := by
    rw [real_inner_self_eq_norm_sq, hη_norm x, one_pow]
  have hmem : v - inner ℝ (η x) v • η x ∈ kerOneFormDist θ x := by
    rw [mem_kerOneFormDist_iff_inner_eq_zero hθη, inner_sub_right, real_inner_smul_right, hηη,
      mul_one, sub_self]
  have horth : v - (v - inner ℝ (η x) v • η x) ∈ (kerOneFormDist θ x)ᗮ := by
    rw [sub_sub_cancel, orthogonal_kerOneFormDist_eq_span hθη x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- For a unit normal `η` of `kerOneFormDist θ`, the ambient Levi-Civita covariant derivative
`∇_η η` is already tangent to `kerOneFormDist θ`. -/
theorem leviCivitaConnection_unit_normal_mem_kerOneFormDist [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {θ : SmoothForm I M ℝ 1} {η : Π x : M, TangentSpace I x}
    (hη_norm : ∀ x, ‖η x‖ = 1) (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    {x : M} (hη : MDiffAt (T% η) x) :
    leviCivitaConnection I M η x (η x) ∈ kerOneFormDist θ x := by
  rw [mem_kerOneFormDist_iff_inner_eq_zero hθη]
  have hconst : (fun y ↦ inner ℝ (η y) (η y)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
    rw [real_inner_self_eq_norm_sq, hη_norm y, one_pow]
  have hmetric := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
    η hη hη
  dsimp only at hmetric
  rw [hconst, mvfderiv_const, zero_apply, real_inner_comm (η x)] at hmetric
  linarith

/-- Differentiability of the orthogonal projector onto `kerOneFormDist θ` from differentiability of
its unit normal field `η`. -/
theorem mdifferentiableAt_starProjection_kerOneFormDist
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {θ : SmoothForm I M ℝ 1} {η : Π x : M, TangentSpace I x}
    (hη_norm : ∀ x, ‖η x‖ = 1) (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    {x : M} (hη : MDiffAt (T% η) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (kerOneFormDist θ y).starProjection) x := by
  have hdual : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (innerSL ℝ (η y))) x :=
    MDifferentiableAt.innerSL_bundle (I := I) (F := E) (V := fun z : M ↦ TangentSpace I z) hη
  have hrank1 : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        ((innerSL ℝ (η y)).smulRight (η y))) x := by
    rw [mdifferentiableAt_section] at hdual hη ⊢
    have hsm : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E)
        (fun y ↦ ((ContinuousLinearMap.smulRightL ℝ E E)
          ((trivializationAt (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x
            ⟨y, innerSL ℝ (η y)⟩).2))
          ((trivializationAt E (TangentSpace I) x ⟨y, η y⟩).2)) x :=
      ((ContinuousLinearMap.smulRightL ℝ E E).differentiableAt.mdifferentiableAt.comp x hdual)
        |>.clm_apply hη
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
    ext u
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRightL_apply_apply, innerSL_apply_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_def_of_mem _ hy,
      map_smul]
    have htriv : (trivializationAt ℝ (fun _ : M ↦ ℝ) x).linearMapAt ℝ y
        (inner ℝ (η y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)) =
        inner ℝ (η y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y u) := by
      simp [Trivialization.linearMapAt_def_of_mem]
    rw [htriv]
    rfl
  have hid : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y))) x := by
    rw [mdifferentiableAt_section]
    refine (mdifferentiableAt_const (c := ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
    ext u
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    exact (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL hy u
  have hsub := hid.sub_sectionAlong
    (V := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) hrank1
  have heq : (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (kerOneFormDist θ y).starProjection) =
      fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y) - (innerSL ℝ (η y)).smulRight (η y)) := by
    funext y
    congr 1
    ext v
    simpa only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] using
      starProjection_kerOneFormDist hη_norm hθη y v
  rw [heq]
  exact hsub

/-- **Codimension-one leafwise tension identity**: for a codimension-one foliation cut out by a unit
smooth `1`-form `θ` metric-dual to a differentiable unit normal field `η`, the leafwise tension
equals `∇_η η`. -/
theorem foliatedTension_kerOneFormDist_eq_leviCivita [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {θ : SmoothForm I M ℝ 1} {η : Π x : M, TangentSpace I x}
    (hη_norm : ∀ x, ‖η x‖ = 1) (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    {x : M} (hη : MDiffAt (T% η) x) :
    foliatedTension I (kerOneFormDist θ) x = leviCivitaConnection I M η x (η x) := by
  have horth : (kerOneFormDist θ x)ᗮ = Submodule.span ℝ {η x} :=
    orthogonal_kerOneFormDist_eq_span hθη x
  have hη_mem : η x ∈ (kerOneFormDist θ x)ᗮ := horth.symm ▸ Submodule.subset_span rfl
  let u : (kerOneFormDist θ x)ᗮ := ⟨η x, hη_mem⟩
  have hu_norm : ‖u‖ = 1 := by simpa [u] using hη_norm x
  have hspan : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ u)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : (w : TangentSpace I x) ∈ Submodule.span ℝ {η x} := horth ▸ w.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    have hwc : w = c • u := Subtype.ext hc.symm
    rw [hwc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  have hortho : Orthonormal ℝ (fun _ : Fin 1 ↦ u) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let bN : OrthonormalBasis (Fin 1) ℝ (kerOneFormDist θ x)ᗮ :=
    OrthonormalBasis.mkOfOrthogonalEqBot hortho
      (by rw [hspan]; exact Submodule.top_orthogonal_eq_bot)
  have hbN0 : (bN 0 : TangentSpace I x) = η x := by simp [bN, u]
  have hP := mdifferentiableAt_starProjection_kerOneFormDist hη_norm hθη hη
  have hN_orth : ∀ _ : Fin 1, ∀ᶠ y in 𝓝 x, η y ∈ (kerOneFormDist θ y)ᗮ := fun _ ↦
    Filter.Eventually.of_forall fun y ↦ by
      rw [orthogonal_kerOneFormDist_eq_span hθη y]
      exact Submodule.subset_span rfl
  rw [foliatedTension_eq_sum_normal_fields hP (fun _ : Fin 1 ↦ η) (fun _ ↦ hη) hN_orth bN
      (fun i ↦ by fin_cases i; exact hbN0), Fin.sum_univ_one,
    Submodule.starProjection_eq_self_iff.mpr
      (leviCivitaConnection_unit_normal_mem_kerOneFormDist hη_norm hθη hη)]

end FiniteDimCodimOne

end RiemannianCodimOne

end CodimOne

/-! ### 2. Godbillon–Vey cohomology class and gauge invariance -/

section GodbillonVeyClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Helper: `φ ∧ φ = 0` for any real smooth `1`-form `φ`. -/
theorem SmoothForm.wedge_self_one (φ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge φ φ = 0 := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_wedge_one_one, SmoothBundleForm.eval₂_apply]
  change φ.1 x ![v] * φ.1 x ![w] - φ.1 x ![w] * φ.1 x ![v] = 0
  ring

/-- If `dθ = α ∧ θ`, then `dα ∧ θ = 0` (by `d²θ = 0` and `α ∧ (α ∧ θ) = 0`). -/
theorem mextDerivₗ_wedge_eq_zero_of_integrable {θ α : SmoothForm I M ℝ 1}
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ) :
    SmoothForm.wedge (mextDerivₗ I 1 α) θ = 0 := by
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 θ) = 0 := by
    have hc := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 1) θ
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hc
  rw [hθ] at hd2
  have hleib := SmoothForm.mextDerivₗ_wedge (I := I) α θ
  rw [hd2] at hleib
  have hααθ : SmoothForm.wedge α (mextDerivₗ I 1 θ) = 0 := by
    rw [hθ]
    apply Subtype.ext; ext x v
    have ha := SmoothForm.wedge_assoc_apply α α θ x (v ∘ Fin.cast (by omega))
    rw [SmoothForm.wedge_self_one, map_zero, LinearMap.zero_apply] at ha
    simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Function.comp_def, Fin.cast_cast, Fin.cast_eq_self] using ha.symm
  rw [hααθ, map_zero, smul_zero, add_zero] at hleib
  exact (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
    (show 1 + 1 + 1 = 1 + 1 + 1 by omega)).injective (by simpa using hleib.symm)

/-- Pointwise factoring of a `2`-form `β` annihilated by wedging with a `1`-form `θ` admitting a
transverse vector field `η` (`∀ x, θ(η) = 1`): `β = -(ι_η β) ∧ θ`. -/
private theorem wedge_eq_neg_interior_wedge_of_wedge_eq_zero {θ : SmoothForm I M ℝ 1}
    {η : Π x : M, TangentSpace I x} (hθη : ∀ x, θ.1 x ![η x] = 1)
    {β : SmoothForm I M ℝ 2} (hβθ : SmoothForm.wedge β θ = 0) (x : M)
    (u v : TangentSpace I x) :
    β.1 x ![u, v] = -(RoughForm.wedge (RoughForm.interior η β.1) θ.1 x ![u, v]) := by
  have h0 : RoughForm.interior η (RoughForm.wedge β.1 θ.1) x ![u, v] = 0 := by
    have hbw : RoughForm.wedge β.1 θ.1 = 0 := by
      rw [← SmoothForm.coe_wedge, hβθ]; rfl
    rw [hbw, RoughForm.interior_zero]; rfl
  have hint := RoughForm.interior_wedge_apply (k := 1) (l := 0) η β.1 θ.1 x ![u, v]
  rw [h0] at hint
  have hcast : (![u, v] ∘ Fin.cast (show 1 + (0 + 1) = 1 + 1 + 0 by omega) :
      Fin 2 → TangentSpace I x) = ![u, v] := funext fun i ↦ by fin_cases i <;> rfl
  have hι : RoughForm.interior η θ.1 = RoughForm.ofFunction I (fun _ ↦ (1 : ℝ)) := by
    funext y; ext w
    rw [RoughForm.interior_apply, RoughForm.ofFunction_apply]
    have hw : Matrix.vecCons (η y) w = ![η y] := funext fun i ↦ by fin_cases i; rfl
    rw [hw, hθη y]
  rw [hcast, hι, pow_two, neg_one_mul, neg_neg, one_smul, RoughForm.wedge_apply_zero_right] at hint
  simp only [RoughForm.ofFunction_apply, mul_one] at hint
  linarith

/-- **Closedness of the Godbillon–Vey `3`-form**: if `θ` is a smooth `1`-form with a transverse
vector field `η` (`∀ x, θ.1 x ![η x] = 1`) and `dθ = α ∧ θ`, then `α ∧ dα` is a closed `3`-form. -/
theorem godbillonVeyForm_mem_closedForms {θ α : SmoothForm I M ℝ 1}
    {η : Π x : M, TangentSpace I x} (hθη : ∀ x, θ.1 x ![η x] = 1)
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ) :
    SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  have hleib := SmoothForm.mextDerivₗ_wedge (I := I) α (mextDerivₗ I 1 α)
  have hd2α : mextDerivₗ I 2 (mextDerivₗ I 1 α) = 0 := by
    have hc := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 1) α
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hc
  rw [hd2α, map_zero, map_zero, smul_zero, add_zero] at hleib
  rw [hleib]
  have hdα_θ : SmoothForm.wedge (mextDerivₗ I 1 α) θ = 0 :=
    mextDerivₗ_wedge_eq_zero_of_integrable hθ
  have hdα_eq : (mextDerivₗ I 1 α).1 =
      -(RoughForm.wedge (RoughForm.interior η (mextDerivₗ I 1 α).1) θ.1) := by
    funext x; ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv]
    exact wedge_eq_neg_interior_wedge_of_wedge_eq_zero hθη hdα_θ x (v 0) (v 1)
  apply Subtype.ext; ext x v
  simp only [SmoothForm.cast_apply, SmoothForm.coe_wedge, ZeroMemClass.coe_zero, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero]
  let w : Fin 4 → TangentSpace I x := v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)
  have h1 : RoughForm.wedge (mextDerivₗ I 1 α).1 (mextDerivₗ I 1 α).1 x w =
      RoughForm.wedge (-(RoughForm.wedge (RoughForm.interior η (mextDerivₗ I 1 α).1) θ.1))
        (mextDerivₗ I 1 α).1 x w :=
    congrArg (fun γ ↦ RoughForm.wedge γ (mextDerivₗ I 1 α).1 x w) hdα_eq
  rw [h1, show -(RoughForm.wedge (RoughForm.interior η (mextDerivₗ I 1 α).1) θ.1) =
      (-1 : ℝ) • RoughForm.wedge (RoughForm.interior η (mextDerivₗ I 1 α).1) θ.1 by simp,
    RoughForm.wedge_smul_left, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    RoughForm.wedge_assoc]
  have h2 : RoughForm.wedge θ.1 (mextDerivₗ I 1 α).1 = 0 := by
    funext y; ext u
    have hc := SmoothForm.wedge_comm θ (mextDerivₗ I 1 α) y u
    have h0 : (SmoothForm.wedge (mextDerivₗ I 1 α) θ).1 y
        (u ∘ Fin.cast (Nat.add_comm 2 1)) = 0 := by
      rw [hdα_θ]; rfl
    rw [SmoothForm.coe_wedge] at hc
    rw [hc, h0, smul_zero]; rfl
  rw [h2, RoughForm.wedge_zero_right]
  simp

variable (I M) in
/-- **The Godbillon–Vey cohomology class** `gv(θ) = [α ∧ dα] ∈ H³_dR(M)` of an integrable
codimension-one foliation `dθ = α ∧ θ`. -/
def godbillonVeyClass (α : SmoothForm I M ℝ 1)
    (hclosed : SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3) :
    deRhamCohomology I M 3 :=
  deRhamCohomology.mk I 3 ⟨SmoothForm.wedge α (mextDerivₗ I 1 α), hclosed⟩

/-- Definitional unfolding of `godbillonVeyClass`. -/
theorem godbillonVeyClass_def (α : SmoothForm I M ℝ 1)
    (hclosed : SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3) :
    godbillonVeyClass I M α hclosed =
      deRhamCohomology.mk I 3 ⟨SmoothForm.wedge α (mextDerivₗ I 1 α), hclosed⟩ := (rfl)

/-- Left `C^∞(M)`-linearity of `SmoothForm.wedge`. -/
private theorem SmoothForm.wedge_funSMul_left {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (γ : SmoothForm I M ℝ k) (δ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (SmoothForm.funSMulₗ f γ) δ =
      SmoothForm.funSMulₗ f (SmoothForm.wedge γ δ) := by
  apply Subtype.ext; ext x v
  simp only [SmoothForm.wedge_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]; ring

/-- Right `C^∞(M)`-linearity of `SmoothForm.wedge`. -/
private theorem SmoothForm.wedge_funSMul_right {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (γ : SmoothForm I M ℝ k) (δ : SmoothForm I M ℝ l) :
    SmoothForm.wedge γ (SmoothForm.funSMulₗ f δ) =
      SmoothForm.funSMulₗ f (SmoothForm.wedge γ δ) := by
  apply Subtype.ext; ext x v
  simp only [SmoothForm.wedge_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]; ring

/-- Helper: `θ ∧ (γ ∧ θ) = 0` for `1`-forms `γ, θ`. -/
private theorem SmoothForm.wedge_self_right_one (γ θ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge θ (SmoothForm.wedge γ θ) = 0 := by
  apply Subtype.ext; ext x v
  have h1 := SmoothForm.wedge_comm θ (SmoothForm.wedge γ θ) x v
  have h2 : (SmoothForm.wedge (SmoothForm.wedge γ θ) θ).1 x
      (v ∘ Fin.cast (Nat.add_comm 2 1)) = 0 := by
    have ha := SmoothForm.wedge_assoc_apply γ θ θ x (v ∘ Fin.cast (Nat.add_comm 2 1))
    rw [SmoothForm.wedge_self_one, map_zero] at ha
    simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] using ha
  rw [h1, h2, smul_zero]; rfl

/-- Helper: `α ∧ (df ∧ θ) = -(df ∧ (α ∧ θ))` for `1`-forms `α, df, θ`. -/
private theorem SmoothForm.wedge_swap_front_one (α df θ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge α (SmoothForm.wedge df θ) =
      -SmoothForm.wedge df (SmoothForm.wedge α θ) := by
  apply Subtype.ext; ext x v
  have hcast : ((v ∘ Fin.cast (show 1 + 1 + 1 = 1 + (1 + 1) by omega)) ∘
      Fin.cast (Nat.add_assoc 1 1 1).symm : Fin 3 → TangentSpace I x) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  have ha1 := SmoothForm.wedge_assoc_apply α df θ x (v ∘ Fin.cast (by omega))
  have ha2 := SmoothForm.wedge_assoc_apply df α θ x (v ∘ Fin.cast (by omega))
  rw [hcast] at ha1 ha2
  have hpt : SmoothForm.wedge α df = -SmoothForm.wedge df α := by
    apply SmoothBundleForm.ext_eval₂; intro y u w
    rw [SmoothForm.eval₂_wedge_one_one, SmoothBundleForm.eval₂_neg, SmoothForm.eval₂_wedge_one_one]
    ring
  rw [← ha1, hpt, map_neg, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, ha2]; rfl

/-- Helper: `d(f • θ) = df ∧ θ + f • dθ` for `f : C^∞(M)` and a `1`-form `θ`. -/
private theorem mextDerivₗ_funSMul_one (f : C^∞⟮I, M; ℝ⟯) (θ : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (SmoothForm.funSMulₗ f θ) =
      SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f)) θ +
        SmoothForm.funSMulₗ f (mextDerivₗ I 1 θ) := by
  apply Subtype.ext; ext x v
  have hleib := mextDeriv_fun_smul (f := f) (φ := θ.1)
    (f.contMDiff.mdifferentiable (by simp) x) (θ.mdifferentiableAt x) v
  have hcast : (v ∘ Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) : Fin 2 → TangentSpace I x) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ]
  simpa only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    hcast, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using hleib

/-- Helper: `d(f • (α ∧ θ)) = df ∧ (α ∧ θ)` when `dθ = α ∧ θ`. -/
private theorem mextDerivₗ_funSMul_wedge_exact {θ α : SmoothForm I M ℝ 1}
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ) (f : C^∞⟮I, M; ℝ⟯) :
    mextDerivₗ I 2 (SmoothForm.funSMulₗ f (SmoothForm.wedge α θ)) =
      SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f)) (SmoothForm.wedge α θ) := by
  apply Subtype.ext; ext x v
  have hleib := mextDeriv_fun_smul (f := f) (φ := (SmoothForm.wedge α θ).1)
    (f.contMDiff.mdifferentiable (by simp) x) ((SmoothForm.wedge α θ).mdifferentiableAt x) v
  have hd_αθ : mextDeriv (SmoothForm.wedge α θ).1 x v = 0 := by
    rw [← mextDerivₗ_apply, ← hθ]
    have hc : mextDerivₗ I 2 (mextDerivₗ I 1 θ) = 0 := by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 1) θ
    rw [hc]; rfl
  have hcast : (v ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega) : Fin 3 → TangentSpace I x) = v :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, hleib, hd_αθ, mul_zero, add_zero, hcast]
  simp only [SmoothForm.coe_wedge, mextDerivₗ_apply, SmoothForm.coe_ofFunction]

/-- Helper: `α' ∧ dα' - α ∧ dα = α ∧ (df ∧ θ)` when `dθ = α ∧ θ` and `α' = α + f • θ`. -/
private theorem godbillonVey_wedge_add_funSMul_sub {θ α α' : SmoothForm I M ℝ 1}
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ)
    (f : C^∞⟮I, M; ℝ⟯) (hα' : α' = α + SmoothForm.funSMulₗ f θ) :
    SmoothForm.wedge α' (mextDerivₗ I 1 α') - SmoothForm.wedge α (mextDerivₗ I 1 α) =
      SmoothForm.wedge α
        (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f)) θ) := by
  have hdα_θ : SmoothForm.wedge (mextDerivₗ I 1 α) θ = 0 :=
    mextDerivₗ_wedge_eq_zero_of_integrable hθ
  have hθ_dα : SmoothForm.wedge θ (mextDerivₗ I 1 α) = 0 := by
    apply Subtype.ext; ext x v
    have hc := SmoothForm.wedge_comm θ (mextDerivₗ I 1 α) x v
    have h0 : (SmoothForm.wedge (mextDerivₗ I 1 α) θ).1 x
        (v ∘ Fin.cast (Nat.add_comm 2 1)) = 0 := by
      rw [hdα_θ]; rfl
    rw [hc, h0, smul_zero]; rfl
  have hα_dθ : SmoothForm.wedge α (mextDerivₗ I 1 θ) = 0 := by
    rw [hθ]; apply Subtype.ext; ext x v
    have ha := SmoothForm.wedge_assoc_apply α α θ x (v ∘ Fin.cast (by omega))
    rw [SmoothForm.wedge_self_one, map_zero, LinearMap.zero_apply] at ha
    simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Function.comp_def, Fin.cast_cast, Fin.cast_eq_self] using ha.symm
  have hθ_dθ : SmoothForm.wedge θ (mextDerivₗ I 1 θ) = 0 := by
    rw [hθ]; exact SmoothForm.wedge_self_right_one α θ
  let df : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  have hθ_df_θ : SmoothForm.wedge θ (SmoothForm.wedge df θ) = 0 :=
    SmoothForm.wedge_self_right_one df θ
  have h1 : mextDerivₗ I 1 α' =
      mextDerivₗ I 1 α + (SmoothForm.wedge df θ + SmoothForm.funSMulₗ f (mextDerivₗ I 1 θ)) := by
    rw [hα', map_add, mextDerivₗ_funSMul_one f θ]
  have h2 : SmoothForm.wedge (SmoothForm.funSMulₗ f θ) (mextDerivₗ I 1 α') = 0 := by
    rw [h1, map_add, map_add, SmoothForm.wedge_funSMul_left, hθ_dα, map_zero, zero_add,
      SmoothForm.wedge_funSMul_left, hθ_df_θ, map_zero, zero_add,
      SmoothForm.wedge_funSMul_left, SmoothForm.wedge_funSMul_right, hθ_dθ, map_zero, map_zero]
  have h3 : SmoothForm.wedge α (mextDerivₗ I 1 α') =
      SmoothForm.wedge α (mextDerivₗ I 1 α) + SmoothForm.wedge α (SmoothForm.wedge df θ) := by
    rw [h1, map_add, map_add, SmoothForm.wedge_funSMul_right, hα_dθ, map_zero, add_zero]
  have hsplit : SmoothForm.wedge α' (mextDerivₗ I 1 α') =
      SmoothForm.wedge α (mextDerivₗ I 1 α') +
        SmoothForm.wedge (SmoothForm.funSMulₗ f θ) (mextDerivₗ I 1 α') := by
    subst hα'; rw [map_add, LinearMap.add_apply]
  rw [hsplit, h2, add_zero, h3, add_sub_cancel_left]

/-- **Gauge invariance of the Godbillon–Vey class** under `α' = α + f • θ` for a smooth function
`f : C^∞⟮I, M; ℝ⟯`. -/
theorem godbillonVeyClass_eq_of_add_funSMul {θ α α' : SmoothForm I M ℝ 1}
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ)
    (f : C^∞⟮I, M; ℝ⟯) (hα' : α' = α + SmoothForm.funSMulₗ f θ)
    (hclosed : SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3)
    (hclosed' : SmoothForm.wedge α' (mextDerivₗ I 1 α') ∈ closedForms I M 3) :
    godbillonVeyClass I M α' hclosed' = godbillonVeyClass I M α hclosed := by
  rw [godbillonVeyClass_def, godbillonVeyClass_def, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  refine ⟨-SmoothForm.funSMulₗ f (SmoothForm.wedge α θ), ?_⟩
  change mextDerivₗ I 2 (-SmoothForm.funSMulₗ f (SmoothForm.wedge α θ)) =
    SmoothForm.wedge α' (mextDerivₗ I 1 α') - SmoothForm.wedge α (mextDerivₗ I 1 α)
  rw [map_neg, mextDerivₗ_funSMul_wedge_exact hθ f,
    godbillonVey_wedge_add_funSMul_sub hθ f hα', SmoothForm.wedge_swap_front_one, neg_neg]

end GodbillonVeyClass

section GodbillonVeySmoothGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Full gauge invariance of the Godbillon–Vey class** on a `C^∞` manifold: if `θ` is nowhere
zero and both `α` and `α'` satisfy `dθ = α ∧ θ = α' ∧ θ`, then `[α' ∧ dα'] = [α ∧ dα]` in
`deRhamCohomology I M 3`. -/
theorem godbillonVeyClass_eq_of_mextDerivₗ_eq_wedge
    {θ α α' : SmoothForm I M ℝ 1} (hθ_ne : ∀ x, θ.1 x ≠ 0)
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ)
    (hθ' : mextDerivₗ I 1 θ = SmoothForm.wedge α' θ)
    (hclosed : SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3)
    (hclosed' : SmoothForm.wedge α' (mextDerivₗ I 1 α') ∈ closedForms I M 3) :
    godbillonVeyClass I M α' hclosed' = godbillonVeyClass I M α hclosed := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hker : ∀ x, RoughForm.ker θ.1 x ≤ RoughForm.ker (α' - α).1 x := by
    intro x v hv
    rw [RoughForm.mem_ker] at hv ⊢
    obtain ⟨w, hw⟩ := RoughForm.exists_apply_ne_zero (hθ_ne x)
    have h0 : (SmoothForm.wedge (α' - α) θ).1 x ![v, w] = 0 := by
      rw [map_sub, LinearMap.sub_apply, ← hθ', ← hθ, sub_self]; rfl
    rw [SmoothForm.wedge_apply_one_one, hv, mul_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hw
  obtain ⟨f, ⟨hf, hfeq⟩, _⟩ := SmoothForm.existsUnique_fun_smul_of_ker_le hθ_ne hker
  let fC : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  have hα' : α' = α + SmoothForm.funSMulₗ fC θ := by
    apply Subtype.ext; funext x
    have hsub : α'.1 x - α.1 x = fC x • θ.1 x := hfeq x
    rw [Submodule.coe_add, Pi.add_apply, SmoothForm.coe_funSMulₗ]
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hsub)
  exact godbillonVeyClass_eq_of_add_funSMul hθ fC hα' hclosed hclosed'

end GodbillonVeySmoothGauge

/-! ### 3. Metric-dual `1`-forms and tension-form representation (`gv(θ) = [κ♭ ∧ dκ♭]`) -/

section TensionFlatForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_innerSL_tangent (V : Π x : M, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (innerSL ℝ (V x))) := by
  intro x
  have h : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (innerSL ℝ (V y))) Set.univ x :=
    ContMDiffWithinAt.innerSL_bundle (I := I) (F := E) (V := fun y : M ↦ TangentSpace I y)
      (hV x).contMDiffWithinAt
  exact h.contMDiffAt Filter.univ_mem

/-- The smooth metric-dual `1`-form `V♭` associated to a smooth vector field `V`. -/
def vectorFieldFlatForm (V : Π x : M, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (T% V)) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨fun x ↦ innerSL ℝ (V x), contMDiff_innerSL_tangent V hV⟩

@[simp, grind =]
theorem vectorFieldFlatForm_apply (V : Π x : M, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (T% V)) (x : M) (v : TangentSpace I x) :
    (vectorFieldFlatForm V hV).1 x ![v] = inner ℝ (V x) v := by
  have h := SmoothForm.degreeOneEquiv_symm_apply_apply
    (⟨fun y ↦ innerSL ℝ (V y), contMDiff_innerSL_tangent V hV⟩ :
      ContMDiffSection I (E →L[ℝ] ℝ) ∞ (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x ![v]
  simpa only [vectorFieldFlatForm, ContMDiffSection.coeFn_mk, Matrix.cons_val_zero,
    innerSL_apply_apply] using h

section FiniteDimTensionForm

variable [FiniteDimensional ℝ E]

/-- The smooth metric-dual `1`-form `κ♭` of the leafwise tension `κ = ∇_η η` of a smooth
codimension-one foliation with smooth unit normal `η`. -/
def tensionFlatForm (η : Π x : M, TangentSpace I x)
    (hη : ContMDiff I I.tangent ∞ (T% η)) : SmoothForm I M ℝ 1 :=
  vectorFieldFlatForm (fun x ↦ leviCivitaConnection I M η x (η x))
    (CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) hη (by simpa using hη))

@[simp, grind =]
theorem tensionFlatForm_apply (η : Π x : M, TangentSpace I x)
    (hη : ContMDiff I I.tangent ∞ (T% η)) (x : M) (v : TangentSpace I x) :
    (tensionFlatForm η hη).1 x ![v] = inner ℝ (leviCivitaConnection I M η x (η x)) v :=
  vectorFieldFlatForm_apply _ _ x v

/-- **Structure equation for an integrable unit `1`-form** (under `TauCeti`'s exterior-derivative
and wedge conventions): if `θ` is metric-dual to a smooth unit normal `η` and `dθ = α ∧ θ` for
some smooth `1`-form `α`, then `dθ = (-κ♭) ∧ θ`. -/
theorem mextDerivₗ_eq_neg_tensionFlatForm_wedge
    {θ α : SmoothForm I M ℝ 1} {η : Π x : M, TangentSpace I x}
    (hη : ContMDiff I I.tangent ∞ (T% η)) (hη_norm : ∀ x, ‖η x‖ = 1)
    (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ) :
    mextDerivₗ I 1 θ = SmoothForm.wedge (-tensionFlatForm η hη) θ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hη_md (y : M) : MDiffAt (T% η) y := (hη y).mdifferentiableAt (by simp)
  have hηη (y : M) : inner ℝ (η y) (η y) = 1 := by
    rw [real_inner_self_eq_norm_sq, hη_norm y, one_pow]
  apply SmoothBundleForm.ext_eval₂
  intro x u v
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, SmoothForm.eval₂_wedge_one_one]
  have h_w_η : ∀ w : TangentSpace I x, w ∈ kerOneFormDist θ x →
      mextDeriv θ.1 x ![w, η x] = -inner ℝ (leviCivitaConnection I M η x (η x)) w := by
    intro w hw
    let W0 := FiberBundle.extend E w
    have hW0 : ContMDiffAt I I.tangent ∞ (T% W0) x := FiberBundle.contMDiffAt_extend (k := ∞) I E w
    let c : M → ℝ := fun y ↦ inner ℝ (η y) (W0 y)
    let W : Π y : M, TangentSpace I y := fun y ↦ W0 y - c y • η y
    have hc_md : MDiffAt c x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (hη_md x) (hW0.mdifferentiableAt (by simp))
    have hW_md : MDiffAt (T% W) x :=
      (hW0.mdifferentiableAt (by simp)).sub_sectionAlong (V := TangentSpace I)
        (hc_md.smul_section (hη_md x))
    have hW_ker (y : M) : θ.1 y ![W y] = 0 := by
      rw [hθη, inner_sub_right, real_inner_smul_right, hηη y, mul_one, sub_self]
    have hWx : W x = w := by
      have h0 : W0 x = w := FiberBundle.extend_apply_self E w
      have hc0 : c x = 0 := by
        simpa only [c, h0] using (mem_kerOneFormDist_iff_inner_eq_zero hθη).mp hw
      simp only [W, h0, hc0, zero_smul, sub_zero]
    rw [← hWx, mextDeriv_apply_one (θ.mdifferentiableAt x) hW_md (hη_md x)]
    have h1 : (fun y ↦ θ.1 y ![η y]) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by rw [hθη, hηη]
    have h2 : (fun y ↦ θ.1 y ![W y]) = fun _ ↦ (0 : ℝ) := funext hW_ker
    rw [h1, h2, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_self, zero_sub, hθη]
    have hbr : mlieBracket I W η x =
        leviCivitaConnection I M η x (W x) - leviCivitaConnection I M W x (η x) :=
      (((leviCivitaConnection I M).torsion_eq_zero_iff.mp
        (isLeviCivitaConnection_leviCivitaConnection I (M := M)).torsion)
        hW_md (hη_md x)).symm
    rw [hbr, inner_sub_right]
    have hη_orth : inner ℝ (η x) (leviCivitaConnection I M η x (W x)) = 0 := by
      have hconst : (fun y ↦ inner ℝ (η y) (η y)) = fun _ ↦ (1 : ℝ) := funext hηη
      have hm := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
        W (hη_md x) (hη_md x)
      dsimp only at hm
      rw [hconst, mvfderiv_const, zero_apply, real_inner_comm (η x)] at hm
      linarith
    have hηW : inner ℝ (η x) (leviCivitaConnection I M W x (η x)) =
        -inner ℝ (leviCivitaConnection I M η x (η x)) (W x) := by
      have hconst : (fun y ↦ inner ℝ (η y) (W y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
        rw [← hθη, hW_ker]
      have hm := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
        η (hη_md x) hW_md
      dsimp only at hm
      rw [hconst, mvfderiv_const, zero_apply] at hm
      linarith
    rw [hη_orth, zero_sub, hηW, neg_neg, hWx]
  let a : ℝ := inner ℝ (η x) u
  let b : ℝ := inner ℝ (η x) v
  let u₀ : TangentSpace I x := (kerOneFormDist θ x).starProjection u
  let v₀ : TangentSpace I x := (kerOneFormDist θ x).starProjection v
  have hu₀_mem : u₀ ∈ kerOneFormDist θ x := Submodule.starProjection_apply_mem _ _
  have hv₀_mem : v₀ ∈ kerOneFormDist θ x := Submodule.starProjection_apply_mem _ _
  have hu : u = u₀ + a • η x := by
    rw [show u₀ = u - a • η x from starProjection_kerOneFormDist hη_norm hθη x u, sub_add_cancel]
  have hv : v = v₀ + b • η x := by
    rw [show v₀ = v - b • η x from starProjection_kerOneFormDist hη_norm hθη x v, sub_add_cancel]
  have hdθ_ker : mextDeriv θ.1 x ![u₀, v₀] = 0 := by
    rw [← mextDerivₗ_apply, hθ, SmoothForm.wedge_apply_one_one,
      (mem_kerOneFormDist_iff θ).mp hu₀_mem, (mem_kerOneFormDist_iff θ).mp hv₀_mem]
    ring
  have hdθ_eval : mextDeriv θ.1 x ![u, v] =
      b * mextDeriv θ.1 x ![u₀, η x] - a * mextDeriv θ.1 x ![v₀, η x] := by
    let B := mextDerivₗ I 1 θ
    have hBeval (p q : TangentSpace I x) :
        mextDeriv θ.1 x ![p, q] = SmoothBundleForm.eval₂ B x p q := by
      rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    rw [hBeval, hBeval, hBeval, hu, hv, SmoothBundleForm.eval₂_add_left,
      SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_add_right,
      SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_self, SmoothBundleForm.eval₂_swap B x (η x) v₀, ← hBeval, hdθ_ker]
    ring
  rw [hdθ_eval, h_w_η u₀ hu₀_mem, h_w_η v₀ hv₀_mem]
  have hκ_orth : inner ℝ (leviCivitaConnection I M η x (η x)) (η x) = 0 := by
    rw [real_inner_comm]
    exact (mem_kerOneFormDist_iff_inner_eq_zero hθη).mp
      (leviCivitaConnection_unit_normal_mem_kerOneFormDist hη_norm hθη (hη_md x))
  have hκu : inner ℝ (leviCivitaConnection I M η x (η x)) u =
      inner ℝ (leviCivitaConnection I M η x (η x)) u₀ := by
    conv_lhs => rw [hu, inner_add_right, real_inner_smul_right, hκ_orth, mul_zero, add_zero]
  have hκv : inner ℝ (leviCivitaConnection I M η x (η x)) v =
      inner ℝ (leviCivitaConnection I M η x (η x)) v₀ := by
    conv_lhs => rw [hv, inner_add_right, real_inner_smul_right, hκ_orth, mul_zero, add_zero]
  simp only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    tensionFlatForm_apply, hθη, hκu, hκv]
  change b * -inner ℝ (leviCivitaConnection I M η x (η x)) u₀ -
      a * -inner ℝ (leviCivitaConnection I M η x (η x)) v₀ =
    -inner ℝ (leviCivitaConnection I M η x (η x)) u₀ * b -
      -inner ℝ (leviCivitaConnection I M η x (η x)) v₀ * a
  ring

/-- **Tension-form representation of the Godbillon–Vey class**: for a smooth codimension-one
foliation cut out by a unit smooth `1`-form `θ` metric-dual to a smooth unit normal `η` with
`dθ = α ∧ θ`, the Godbillon–Vey cohomology class equals `[κ♭ ∧ dκ♭]` in
`deRhamCohomology I M 3`. -/
theorem godbillonVeyClass_eq_tensionFlatForm
    {θ α : SmoothForm I M ℝ 1} {η : Π x : M, TangentSpace I x}
    (hη : ContMDiff I I.tangent ∞ (T% η)) (hη_norm : ∀ x, ‖η x‖ = 1)
    (hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v)
    (hθ : mextDerivₗ I 1 θ = SmoothForm.wedge α θ)
    (hclosed : SmoothForm.wedge α (mextDerivₗ I 1 α) ∈ closedForms I M 3) :
    ∃ hκ_closed : SmoothForm.wedge (tensionFlatForm η hη)
        (mextDerivₗ I 1 (tensionFlatForm η hη)) ∈ closedForms I M 3,
      godbillonVeyClass I M α hclosed =
        godbillonVeyClass I M (tensionFlatForm η hη) hκ_closed := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hθη1 (x : M) : θ.1 x ![η x] = 1 := by
    rw [hθη, real_inner_self_eq_norm_sq, hη_norm x, one_pow]
  have hθ_ne (x : M) : θ.1 x ≠ 0 := fun h0 ↦ by
    have h1 := hθη1 x
    rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h1
    norm_num at h1
  have hθ_negκ : mextDerivₗ I 1 θ = SmoothForm.wedge (-tensionFlatForm η hη) θ :=
    mextDerivₗ_eq_neg_tensionFlatForm_wedge hη hη_norm hθη hθ
  have hnegκ_closed : SmoothForm.wedge (-tensionFlatForm η hη)
      (mextDerivₗ I 1 (-tensionFlatForm η hη)) ∈ closedForms I M 3 :=
    godbillonVeyForm_mem_closedForms hθη1 hθ_negκ
  have heq_form : SmoothForm.wedge (-tensionFlatForm η hη)
      (mextDerivₗ I 1 (-tensionFlatForm η hη)) =
      SmoothForm.wedge (tensionFlatForm η hη) (mextDerivₗ I 1 (tensionFlatForm η hη)) := by
    rw [map_neg, map_neg, LinearMap.neg_apply, map_neg, neg_neg]
  have hκ_closed : SmoothForm.wedge (tensionFlatForm η hη)
      (mextDerivₗ I 1 (tensionFlatForm η hη)) ∈ closedForms I M 3 :=
    heq_form ▸ hnegκ_closed
  refine ⟨hκ_closed, ?_⟩
  have hgv := godbillonVeyClass_eq_of_mextDerivₗ_eq_wedge hθ_ne hθ_negκ hθ hnegκ_closed hclosed
  rw [hgv, godbillonVeyClass_def, godbillonVeyClass_def]
  congr 1
  exact Subtype.ext heq_form

end FiniteDimTensionForm

end TensionFlatForm

/-! ### 4. Sullivan foliated `p`-currents and frame-expansion theorem -/

section FoliatedCurrents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Sullivan foliated `p`-current** `C_μ(α) = ∫ x, α_x(υ_x) dμ(x)` evaluated on a smooth
`p`-form `α` using a leafwise `p`-frame `υ`. -/
def foliatedCurrent [MeasurableSpace M] [IsManifold I 1 M] {p : ℕ}
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) (α : SmoothForm I M ℝ p) : ℝ :=
  ∫ x, α.1 x (υ x) ∂μ

/-- Definitional unfolding of `foliatedCurrent`. -/
theorem foliatedCurrent_def [MeasurableSpace M] [IsManifold I 1 M] {p : ℕ}
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) (α : SmoothForm I M ℝ p) :
    foliatedCurrent μ υ α = ∫ x, α.1 x (υ x) ∂μ := (rfl)

@[simp]
theorem foliatedCurrent_zero [MeasurableSpace M] [IsManifold I 1 M] {p : ℕ}
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) :
    foliatedCurrent μ υ (0 : SmoothForm I M ℝ p) = 0 := by
  simp [foliatedCurrent_def]

theorem foliatedCurrent_add [MeasurableSpace M] [IsManifold I 1 M] {p : ℕ}
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x)
    {α β : SmoothForm I M ℝ p}
    (hα : Integrable (fun x ↦ α.1 x (υ x)) μ) (hβ : Integrable (fun x ↦ β.1 x (υ x)) μ) :
    foliatedCurrent μ υ (α + β) = foliatedCurrent μ υ α + foliatedCurrent μ υ β := by
  simpa only [foliatedCurrent_def, Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply] using integral_add hα hβ

theorem foliatedCurrent_smul [MeasurableSpace M] [IsManifold I 1 M] {p : ℕ}
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) (c : ℝ) (α : SmoothForm I M ℝ p) :
    foliatedCurrent μ υ (c • α) = c * foliatedCurrent μ υ α := by
  simpa only [foliatedCurrent_def, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
    integral_const_mul c (fun x ↦ α.1 x (υ x))

/-- Bundled smooth Lie derivative `L_X α : SmoothForm I M ℝ p` of a smooth `p`-form along a smooth
vector field `X`. -/
def smoothLieDerivForm [IsManifold I 2 M] {p : ℕ}
    (X : Π x : M, TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X))
    (α : SmoothForm I M ℝ p) : SmoothForm I M ℝ p :=
  ⟨mlieDerivForm X α.1, SmoothForm.mlieDerivForm_mem_smoothBundleForms α hX⟩

@[simp, grind =]
theorem coe_smoothLieDerivForm [IsManifold I 2 M] {p : ℕ}
    (X : Π x : M, TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X))
    (α : SmoothForm I M ℝ p) :
    (smoothLieDerivForm X hX α).1 = mlieDerivForm X α.1 := (rfl)

variable (I) in
/-- **Foliated cycle predicate** (Sullivan): `C_μ` is a foliated cycle along `D` if
`C_μ(L_X α) = 0` for every smooth vector field `X` tangent to `D` and every smooth `p`-form `α`. -/
def IsFoliatedCycle [MeasurableSpace M] [IsManifold I 2 M] {p : ℕ}
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) : Prop :=
  ∀ (X : Π x : M, TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X)),
    (∀ x, X x ∈ D x) → ∀ α : SmoothForm I M ℝ p,
      foliatedCurrent μ υ (smoothLieDerivForm X hX α) = 0

/-- Definitional unfolding of `IsFoliatedCycle`. -/
theorem isFoliatedCycle_def [MeasurableSpace M] [IsManifold I 2 M] {p : ℕ}
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) :
    IsFoliatedCycle I D μ υ =
      (∀ (X : Π x : M, TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X)),
        (∀ x, X x ∈ D x) → ∀ α : SmoothForm I M ℝ p,
          foliatedCurrent μ υ (smoothLieDerivForm X hX α) = 0) := (rfl)

/-- Equivalence characterization of `IsFoliatedCycle`. -/
@[simp, grind =]
theorem isFoliatedCycle_iff [MeasurableSpace M] [IsManifold I 2 M] {p : ℕ}
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (μ : Measure M) (υ : Π x : M, Fin p → TangentSpace I x) :
    IsFoliatedCycle I D μ υ ↔
      ∀ (X : Π x : M, TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X)),
        (∀ x, X x ∈ D x) → ∀ α : SmoothForm I M ℝ p,
          foliatedCurrent μ υ (smoothLieDerivForm X hX α) = 0 := Iff.rfl

/-- **Transverse vanishing under leafwise Lie derivative**: if a differentiable `p`-form `β`
vanishes on all `p`-tuples in an involutive distribution `D` near `x`, then `L_X β` also vanishes
on any `p`-tuple in `D x` for every leafwise vector field `X ∈ Γ(D)`. -/
theorem mlieDerivForm_apply_eq_zero_of_vanishes_on_distribution [IsManifold I 1 M] {p : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hinv : IsInvolutiveDistribution I D)
    {β : RoughForm I M ℝ p} {x : M}
    (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ) y (β y)) x)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hβ0 : ∀ y ∈ U, ∀ w : Fin p → TangentSpace I y, (∀ j, w j ∈ D y) → β y w = 0)
    {X : Π y : M, TangentSpace I y} (hX : MDiff[U] (T% X)) (hXD : ∀ y ∈ U, X y ∈ D y)
    {Y : Fin p → Π y : M, TangentSpace I y}
    (hY : ∀ j, MDiff[U] (T% (Y j))) (hYD : ∀ j, ∀ y ∈ U, Y j y ∈ D y) :
    mlieDerivForm X β x (fun j ↦ Y j x) = 0 := by
  rw [mlieDerivForm_apply_vectorField hβ
    (fun j ↦ (hY j x hxU).mdifferentiableAt (hU.mem_nhds hxU))]
  have hev : (fun y ↦ β y (fun j ↦ Y j y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hβ0 y hy _ fun j ↦ hYD j y hy
  rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ hβ0 x hxU _ fun i ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    exact hinv.mlieBracket_mem hU hX (hY i) hXD (hYD i) hxU
  · rw [Function.update_of_ne hij]
    exact hYD i x hxU

/-- Helper: multilinear expansion of a `ContinuousAlternatingMap` on a `Finset.sum` in slot `j`. -/
private theorem continuousAlternatingMap_map_update_sum {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] {p : ℕ} (A : V [⋀^Fin p]→L[ℝ] ℝ) (v : Fin p → V) (j : Fin p)
    {ι : Type*} (s : Finset ι) (u : ι → V) :
    A (Function.update v j (∑ k ∈ s, u k)) = ∑ k ∈ s, A (Function.update v j (u k)) :=
  A.toContinuousMultilinearMap.toMultilinearMap.map_update_sum s j u v

/-- **Leafwise divergence formula on a leafwise volume form**: if `e` is a differentiable local
orthonormal frame of an involutive distribution `D` near `x` and `χ` is a smooth `p`-form with
`χ(e) = 1` near `x`, then for any differentiable function `f` and differentiable leafwise vector
field `X ∈ Γ(D)`, `L_X (f • χ)(e x) = X(f)(x) + f(x) * foliatedDiv I D X x`. -/
theorem mlieDerivForm_funSMul_apply_orthonormal [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hinv : IsInvolutiveDistribution I D)
    {x : M} {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    {e : Fin p → Π y : M, TangentSpace I y}
    (he_md : ∀ j, MDiff[U] (T% (e j)))
    (he_mem : ∀ j, ∀ y ∈ U, e j y ∈ D y)
    (he_unit : ∀ j, ∀ y ∈ U, ‖e j y‖ = 1)
    (he_onb : Orthonormal ℝ (fun j : Fin p ↦ (⟨e j x, he_mem j x hxU⟩ : D x)))
    (he_span : Submodule.span ℝ (Set.range (fun j : Fin p ↦ (⟨e j x, he_mem j x hxU⟩ : D x))) = ⊤)
    {χ : SmoothForm I M ℝ p} (hχ1 : ∀ y ∈ U, χ.1 y (fun j ↦ e j y) = 1)
    {f : M → ℝ} (hf : MDiffAt f x)
    {X : Π y : M, TangentSpace I y} (hX : MDiff[U] (T% X)) (hXD : ∀ y ∈ U, X y ∈ D y) :
    mlieDerivForm X (fun y ↦ f y • χ.1 y) x (fun j ↦ e j x) =
      mvfderiv I f x (X x) + f x * foliatedDiv I D X x := by
  have he_at (j : Fin p) : MDiffAt (T% (e j)) x :=
    (he_md j x hxU).mdifferentiableAt (hU.mem_nhds hxU)
  have hX_at : MDiffAt (T% X) x := (hX x hxU).mdifferentiableAt (hU.mem_nhds hxU)
  have hfχ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ) y (f y • χ.1 y)) x :=
    hf.smul_section (χ.mdifferentiableAt x)
  rw [mlieDerivForm_apply_vectorField hfχ_md he_at]
  have hev : (fun y ↦ (f y • χ.1 y) (fun j ↦ e j y)) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ by
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hχ1 y hy, mul_one]
  rw [hev.mvfderiv_eq]
  let b : OrthonormalBasis (Fin p) ℝ (D x) :=
    OrthonormalBasis.mkOfOrthogonalEqBot he_onb
      (by rw [he_span]; exact Submodule.top_orthogonal_eq_bot)
  have hbj (j : Fin p) : (b j : TangentSpace I x) = e j x := by simp [b]
  have hsum : ∑ j, (f x • χ.1 x) (Function.update (fun i ↦ e i x) j (mlieBracket I X (e j) x)) =
      -(f x * foliatedDiv I D X x) := by
    rw [foliatedDiv_eq_sum_inner D X x b, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbr_mem : mlieBracket I X (e j) x ∈ D x :=
      hinv.mlieBracket_mem hU hX (he_md j) hXD (he_mem j) hxU
    have hbr_exp : mlieBracket I X (e j) x =
        ∑ k, inner ℝ (e k x) (mlieBracket I X (e j) x) • e k x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, hbj] using
        (congrArg Subtype.val (b.sum_repr' ⟨mlieBracket I X (e j) x, hbr_mem⟩)).symm
    have hχ_upd : χ.1 x (Function.update (fun i ↦ e i x) j (mlieBracket I X (e j) x)) =
        inner ℝ (e j x) (mlieBracket I X (e j) x) := by
      conv_lhs => rw [hbr_exp]
      rw [continuousAlternatingMap_map_update_sum, Finset.sum_eq_single j]
      · rw [ContinuousAlternatingMap.map_update_smul, Function.update_eq_self, hχ1 x hxU,
          smul_eq_mul, mul_one]
      · intro k _ hkj
        rw [ContinuousAlternatingMap.map_update_smul]
        have hdup : (Function.update (fun i ↦ e i x) j (e k x)) j =
            (Function.update (fun i ↦ e i x) j (e k x)) k := by
          rw [Function.update_self, Function.update_of_ne hkj]
        rw [(χ.1 x).map_eq_zero_of_eq _ hdup (Ne.symm hkj), smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hbr_inner : inner ℝ (e j x) (mlieBracket I X (e j) x) =
        -inner ℝ (leviCivitaConnection I M X x (b j)) (b j) := by
      have hbr : mlieBracket I X (e j) x =
          leviCivitaConnection I M (e j) x (X x) - leviCivitaConnection I M X x (e j x) :=
        (((leviCivitaConnection I M).torsion_eq_zero_iff.mp
          (isLeviCivitaConnection_leviCivitaConnection I (M := M)).torsion)
          hX_at (he_at j)).symm
      have he_orth : inner ℝ (e j x) (leviCivitaConnection I M (e j) x (X x)) = 0 := by
        have hev1 : (fun y ↦ inner ℝ (e j y) (e j y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ by
            dsimp only
            rw [real_inner_self_eq_norm_sq, he_unit j y hy, one_pow]
        have hm := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
          X (he_at j) (he_at j)
        dsimp only at hm
        rw [hev1.mvfderiv_eq, mvfderiv_const, zero_apply, real_inner_comm (e j x)] at hm
        linarith
      rw [hbr, inner_sub_right, he_orth, zero_sub, hbj, real_inner_comm]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hχ_upd, hbr_inner]
    ring
  linarith

/-- **Top leafwise scaling identity**: if `v : Fin p → TangentSpace I x` spans `D x` and
`Y x ∈ D x`, then for every smooth `p`-form `α` and differentiable scalar function `g`,
`(L_{g • Y} α)_x(v) = (L_Y (g • α))_x(v)`. -/
theorem mlieDerivForm_smul_left_eq_mlieDerivForm_funSMul [CompleteSpace E] [IsManifold I 2 M]
    {p : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    {v : Fin p → TangentSpace I x} (hv_mem : ∀ j, v j ∈ D x)
    (hv_span : Submodule.span ℝ (Set.range (fun j ↦ (⟨v j, hv_mem j⟩ : D x))) = ⊤)
    {g : M → ℝ} (hg : MDiffAt g x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hYx : Y x ∈ D x)
    (α : SmoothForm I M ℝ p) :
    mlieDerivForm (fun y ↦ g y • Y y) α.1 x v =
      mlieDerivForm Y (fun y ↦ g y • α.1 y) x v := by
  let V : Fin p → Π y : M, TangentSpace I y := fun j ↦ FiberBundle.extend E (v j)
  have hV_md (j : Fin p) : MDiffAt (T% (V j)) x :=
    (FiberBundle.contMDiffAt_extend (k := ∞) I E (v j)).mdifferentiableAt (by simp)
  have hVx : (fun j ↦ V j x) = v := funext fun j ↦ FiberBundle.extend_apply_self E (v j)
  have hgα_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ) y (g y • α.1 y)) x :=
    hg.smul_section (α.mdifferentiableAt x)
  rw [← hVx, mlieDerivForm_apply_vectorField (α.mdifferentiableAt x) hV_md,
    mlieDerivForm_apply_vectorField hgα_md hV_md]
  have hαV_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ (α.1 y (fun j ↦ V j y) : ℝ)) x :=
    α.mdifferentiableAt_apply_vectorField hV_md
  have hdg : mvfderiv I (fun y ↦ (g y • α.1 y) (fun j ↦ V j y)) x (Y x) =
      mvfderiv I g x (Y x) * α.1 x v +
        g x * mvfderiv I (fun y ↦ α.1 y (fun j ↦ V j y)) x (Y x) := by
    have hfun : (fun y ↦ (g y • α.1 y) (fun j ↦ V j y)) =
        fun y ↦ g y * (α.1 y (fun j ↦ V j y) : ℝ) := funext fun y ↦ rfl
    rw [hfun, mvfderiv_fun_mul hg hαV_md, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, hVx]
    ring
  rw [hdg, map_smul, smul_eq_mul]
  have hbr_sum : ∑ j, α.1 x (Function.update (fun i ↦ V i x) j
        (mlieBracket I (fun y ↦ g y • Y y) (V j) x)) =
      g x * ∑ j, α.1 x (Function.update (fun i ↦ V i x) j (mlieBracket I Y (V j) x)) -
        ∑ j, mvfderiv I g x (v j) * α.1 x (Function.update v j (Y x)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbr := VectorField.mlieBracket_smul_left (I := I) (V := Y) (W := V j) hg hY
    have hfun : (g • Y) = fun y ↦ g y • Y y := rfl
    rw [← hfun, hbr, ContinuousAlternatingMap.map_update_add,
      ContinuousAlternatingMap.map_update_smul, ContinuousAlternatingMap.map_update_smul,
      smul_eq_mul, smul_eq_mul, hVx]
    have hVj : V j x = v j := FiberBundle.extend_apply_self E (v j)
    rw [hVj]; ring
  have hY_mem : (⟨Y x, hYx⟩ : D x) ∈
      Submodule.span ℝ (Set.range (fun j ↦ (⟨v j, hv_mem j⟩ : D x))) := by
    rw [hv_span]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY_mem
  have hY_exp : Y x = ∑ k, a k • v k := by
    have := congrArg Subtype.val ha
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this.symm
  have htop : ∑ j, mvfderiv I g x (v j) * α.1 x (Function.update v j (Y x)) =
      mvfderiv I g x (Y x) * α.1 x v := by
    calc ∑ j, mvfderiv I g x (v j) * α.1 x (Function.update v j (Y x))
        = ∑ j, mvfderiv I g x (v j) * (a j * α.1 x v) := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
          rw [hY_exp,
            continuousAlternatingMap_map_update_sum (α.1 x) v j Finset.univ (fun k ↦ a k • v k),
            Finset.sum_eq_single j]
          · rw [ContinuousAlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
          · intro k _ hkj
            rw [ContinuousAlternatingMap.map_update_smul]
            have hdup : Function.update v j (v k) j = Function.update v j (v k) k := by
              rw [Function.update_self, Function.update_of_ne hkj]
            rw [(α.1 x).map_eq_zero_of_eq _ hdup (Ne.symm hkj), smul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
      _ = (∑ j, a j * mvfderiv I g x (v j)) * α.1 x v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = mvfderiv I g x (Y x) * α.1 x v := by
          rw [hY_exp, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hbr_sum, htop]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Frame-expansion theorem**: on a smooth Riemannian manifold isometrically immersed by
`f : M → ℝ^N`, if `υ` spans `D` at every point and the foliated current `C_μ` annihilates
`L_{X_i} α` for every extrinsic frame field `X_i = foliatedFrameVec I D f i` and every smooth
`p`-form `α`, then `C_μ` is a foliated cycle (`IsFoliatedCycle I D μ υ`). -/
theorem isFoliatedCycle_of_forall_foliatedFrameVec [FiniteDimensional ℝ E]
    [MeasurableSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {N p k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I ∞ k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    {μ : Measure M} {υ : Π x : M, Fin p → TangentSpace I x}
    (hυ_mem : ∀ x j, υ x j ∈ D x)
    (hυ_span : ∀ x, Submodule.span ℝ (Set.range (fun j ↦ (⟨υ x j, hυ_mem x j⟩ : D x))) = ⊤)
    (hint : ∀ (X : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      (∀ x, X x ∈ D x) → ∀ α : SmoothForm I M ℝ p,
      Integrable (fun x ↦ mlieDerivForm X α.1 x (υ x)) μ)
    (hframe : ∀ (i : Fin N) (α : SmoothForm I M ℝ p),
      foliatedCurrent μ υ
        (smoothLieDerivForm (foliatedFrameVec I D f i)
          (have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
             simpa using (inferInstance : IsManifold I ∞ M)
           contMDiff_foliatedFrameVec hD (by simpa using hf.contMDiff) i) α) = 0) :
    IsFoliatedCycle I D μ υ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hXi_cmd (i : Fin N) : ContMDiff I I.tangent ∞ (T% (foliatedFrameVec I D f i)) :=
    contMDiff_foliatedFrameVec hD (by simpa using hf.contMDiff) i
  intro X hX hXD α
  let c : Fin N → C^∞⟮I, M; ℝ⟯ := fun i ↦
    ⟨fun x ↦ inner ℝ (X x) (foliatedFrameVec I D f i x),
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
        hX (hXi_cmd i)⟩
  have hX_eq : X = fun x ↦ ∑ i, c i x • foliatedFrameVec I D f i x := funext fun x ↦ by
    have h := sum_inner_foliatedFrameVec_smul D hf x (X x)
    rw [Submodule.starProjection_eq_self_iff.mpr (hXD x)] at h
    exact h.symm
  have hpt (x : M) : mlieDerivForm X α.1 x (υ x) =
      ∑ i, mlieDerivForm (foliatedFrameVec I D f i) (SmoothForm.funSMulₗ (c i) α).1 x (υ x) := by
    have hsum : ∀ (s : Finset (Fin N)),
        mlieDerivForm (fun y ↦ ∑ i ∈ s, c i y • foliatedFrameVec I D f i y) α.1 x (υ x) =
          ∑ i ∈ s, mlieDerivForm (fun y ↦ c i y • foliatedFrameVec I D f i y) α.1 x (υ x) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        let Z : Π y : M, TangentSpace I y := fun _ ↦ 0
        have h0_md : MDiffAt (T% Z) x :=
          (contMDiff_tangentBundle_mk_zero (I := I) (n := ∞) contMDiff_id x).mdifferentiableAt
            (by simp)
        have h0 : mlieDerivForm Z α.1 x (υ x) = 0 := by
          have hadd := mlieDerivForm_add_left (I := I) (V := Z) (W := Z) α.1 h0_md h0_md
          have h00 : Z + Z = Z := funext fun _ ↦ add_zero 0
          rw [h00] at hadd
          have hval := congrArg (fun L : TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ ↦ L (υ x)) hadd
          simp only [ContinuousAlternatingMap.add_apply] at hval
          linarith
        simpa only [Finset.sum_empty] using h0
      | @insert a s ha ih =>
        have ha_md : MDiffAt (T% (fun y ↦ c a y • foliatedFrameVec I D f a y)) x :=
          ((c a).contMDiff.mdifferentiable (by simp) x).smul_section
            ((hXi_cmd a x).mdifferentiableAt (by simp))
        have hs_md : MDiffAt (T% (fun y ↦ ∑ i ∈ s, c i y • foliatedFrameVec I D f i y)) x :=
          MDifferentiableAt.sum_section fun i _ ↦
            ((c i).contMDiff.mdifferentiable (by simp) x).smul_section
              ((hXi_cmd i x).mdifferentiableAt (by simp))
        have hfun : (fun y ↦ ∑ i ∈ insert a s, c i y • foliatedFrameVec I D f i y) =
            (fun y ↦ c a y • foliatedFrameVec I D f a y) +
              (fun y ↦ ∑ i ∈ s, c i y • foliatedFrameVec I D f i y) :=
          funext fun y ↦ Finset.sum_insert ha
        rw [hfun, mlieDerivForm_add_left α.1 ha_md hs_md, ContinuousAlternatingMap.add_apply, ih,
          Finset.sum_insert ha]
    rw [hX_eq, hsum Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.coe_funSMulₗ]
    exact mlieDerivForm_smul_left_eq_mlieDerivForm_funSMul (hυ_mem x) (hυ_span x)
      ((c i).contMDiff.mdifferentiable (by simp) x)
      ((hXi_cmd i x).mdifferentiableAt (by simp)) (foliatedFrameVec_mem D f i x) α
  rw [foliatedCurrent_def]
  simp_rw [coe_smoothLieDerivForm, hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    hint (foliatedFrameVec I D f i) (hXi_cmd i) (foliatedFrameVec_mem D f i)
      (SmoothForm.funSMulₗ (c i) α)]
  exact Finset.sum_eq_zero fun i _ ↦ hframe i (SmoothForm.funSMulₗ (c i) α)

end FoliatedCurrents

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- **Flat codimension-one witness on `ℝ³`**: the constant unit `1`-form `θ = dx₂` dual to `η = e₂`
has `dθ = 0 = 0 ∧ θ` and vanishing Godbillon–Vey class `gv(θ) = 0 ∈ H³_dR(ℝ³)`. -/
theorem exists_flat_codimOne_godbillonVey_zero :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let η : Π x : E3, TangentSpace 𝓘(ℝ, E3) x := fun _ ↦ EuclideanSpace.single (2 : Fin 3) 1
    let θ : SmoothForm 𝓘(ℝ, E3) E3 ℝ 1 :=
      SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ 0
        (innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))
    (∀ x, ‖η x‖ = 1) ∧
    (∀ x v, θ.1 x ![v] = inner ℝ (η x) v) ∧
    (mextDerivₗ 𝓘(ℝ, E3) 1 θ = SmoothForm.wedge 0 θ) ∧
    (∃ hclosed : SmoothForm.wedge (0 : SmoothForm 𝓘(ℝ, E3) E3 ℝ 1)
        (mextDerivₗ 𝓘(ℝ, E3) 1 0) ∈ closedForms 𝓘(ℝ, E3) E3 3,
      godbillonVeyClass 𝓘(ℝ, E3) E3 0 hclosed = 0) := by
  intro E3 η θ
  have hnorm : ∀ x, ‖η x‖ = 1 := fun _ ↦ by
    rw [norm_eq_sqrt_real_inner]
    change √(inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 1
    simp
  have hθη : ∀ x v, θ.1 x ![v] = inner ℝ (η x) v := fun x v ↦ by
    change (SmoothForm.const _).1 x ![v] = _
    rw [SmoothForm.const_apply]
    rfl
  have hdθ : mextDerivₗ 𝓘(ℝ, E3) 1 θ = SmoothForm.wedge 0 θ := by
    have hcl : θ.IsClosed := SmoothForm.isClosed_const _
    rw [(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ).mp hcl, map_zero, LinearMap.zero_apply]
  have hθη1 (x : E3) : θ.1 x ![η x] = 1 := by
    rw [hθη, real_inner_self_eq_norm_sq, hnorm x, one_pow]
  have hclosed := godbillonVeyForm_mem_closedForms hθη1 hdθ
  refine ⟨hnorm, hθη, hdθ, hclosed, ?_⟩
  rw [godbillonVeyClass_def, deRhamCohomology.mk_eq_zero_iff]
  change SmoothForm.wedge (0 : SmoothForm 𝓘(ℝ, E3) E3 ℝ 1) (mextDerivₗ 𝓘(ℝ, E3) 1 0) ∈
    exactForms 𝓘(ℝ, E3) E3 3
  simp only [map_zero]
  exact Submodule.zero_mem _

/-- **Nontrivial foliated current and non-cycle witness on `ℝ`**: the Dirac measure `δ_0` with the
constant unit vector field `υ = 1` defines a nonzero `1`-current
(`foliatedCurrent (Measure.dirac 0) υ dz = 1 ≠ 0`) which is not a foliated cycle along `⊤`
(since `L_{id}(dz) = dz` gives `C_{δ_0}(L_{id}(dz)) = 1 ≠ 0`). -/
theorem exists_nontrivial_foliatedCurrent_and_not_cycle :
    let υ : Π x : ℝ, Fin 1 → TangentSpace 𝓘(ℝ) x := fun _ _ ↦ (1 : ℝ)
    foliatedCurrent (Measure.dirac (0 : ℝ)) υ SmoothForm.realLineCoordForm = 1 ∧
    ¬ IsFoliatedCycle 𝓘(ℝ) (fun _ : ℝ ↦ ⊤) (Measure.dirac (0 : ℝ)) υ := by
  intro υ
  have heval : foliatedCurrent (Measure.dirac (0 : ℝ)) υ SmoothForm.realLineCoordForm = 1 := by
    rw [foliatedCurrent_def, integral_dirac, SmoothForm.realLineCoordForm_apply]
  refine ⟨heval, fun hcyc ↦ ?_⟩
  let X : Π x : ℝ, TangentSpace 𝓘(ℝ) x := fun x ↦ x
  have hX : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% X) := by
    have hpair : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (fun x : ℝ ↦ (x, x)) :=
      contMDiff_id.prodMk contMDiff_id
    rw [chartedSpaceSelf_prod] at hpair
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair
  have h0 := hcyc X hX (fun _ ↦ trivial) SmoothForm.realLineCoordForm
  have hL : mlieDerivForm X SmoothForm.realLineCoordForm.1 (0 : ℝ) (υ 0) = 1 := by
    let W : Π x : ℝ, TangentSpace 𝓘(ℝ) x := fun _ ↦ (1 : ℝ)
    have hW : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% W) :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ) (1 : ℝ) ∞
    have h1 := mlieDerivForm_apply_one (V := X) (φ := SmoothForm.realLineCoordForm.1)
      (W := W) (SmoothForm.realLineCoordForm.mdifferentiableAt 0) (hW.mdifferentiable (by simp) 0)
    have hυ0 : υ 0 = ![W 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hυ0, h1]
    have hconst : (fun y : ℝ ↦ SmoothForm.realLineCoordForm.1 y ![W y]) = fun _ ↦ (1 : ℝ) :=
      funext fun y ↦ by rw [SmoothForm.realLineCoordForm_apply]; rfl
    rw [hconst, mvfderiv_const, zero_apply, zero_sub]
    have hbr : mlieBracket 𝓘(ℝ) X W (0 : ℝ) = -1 := by
      rw [VectorField.mlieBracket_eq_lieBracket]
      simp [VectorField.lieBracket, X, W]
      rfl
    rw [hbr, SmoothForm.realLineCoordForm_apply]
    change -((-1 : ℝ)) = 1
    norm_num
  rw [foliatedCurrent_def, integral_dirac, coe_smoothLieDerivForm, hL] at h0
  norm_num at h0

/-- **Positive rank-1 foliated cycle witness on `AddCircle p`** (`p > 0`): for the full tangent
foliation `D = ⊤` (`p_rank = 1`) on the circle `AddCircle p`, the unit positive tangent frame
`υ _ _ = 1`, and normalized Haar measure `μ = AddCircle.haarAddCircle`, we have
`foliatedCurrent μ υ (AddCircle.timeForm p) = 1` and `IsFoliatedCycle 𝓘(ℝ) (fun _ ↦ ⊤) μ υ`
(proved genuinely via Cartan's magic formula `L_X α = d(ι_X α)` and the fundamental theorem of
calculus on `[0, p]`). -/
theorem isFoliatedCycle_haarAddCircle (p : ℝ) [Fact (0 < p)] :
    let υ : Π x : AddCircle p, Fin 1 → TangentSpace 𝓘(ℝ) x := fun _ _ ↦ (1 : ℝ)
    foliatedCurrent (AddCircle.haarAddCircle : Measure (AddCircle p)) υ
        (AddCircle.timeForm p) = 1 ∧
      IsFoliatedCycle 𝓘(ℝ) (fun _ : AddCircle p ↦ ⊤)
        (AddCircle.haarAddCircle : Measure (AddCircle p)) υ := by
  intro υ
  have hcur : foliatedCurrent (AddCircle.haarAddCircle : Measure (AddCircle p)) υ
      (AddCircle.timeForm p) = 1 := by
    rw [foliatedCurrent_def]
    have h1 : (fun x : AddCircle p ↦ (AddCircle.timeForm p).1 x (υ x)) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ AddCircle.timeForm_apply p x (υ x)
    rw [h1]
    simp [measureReal_def]
  refine ⟨hcur, fun X hX _ α ↦ ?_⟩
  rw [foliatedCurrent_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage p 0, zero_add]
  have hclosed : α.IsClosed := SmoothForm.isClosed_of_finrank_le (by simp) α
  have hXmd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ).tangent (T% X) := hX.mdifferentiable (by simp)
  have hcartan : mlieDerivForm X α.1 = mextDeriv (RoughForm.interior X α.1) :=
    SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXmd hclosed
  have hsmooth_int : IsSmoothForm 𝓘(ℝ) ∞ (RoughForm.interior X α.1) :=
    α.isSmoothForm.interior hX
  have hcont_int : IsSmoothForm 𝓘(ℝ) 1 (RoughForm.interior X α.1) :=
    hsmooth_int.of_le (by exact_mod_cast le_top)
  have hpt (t : ℝ) : (smoothLieDerivForm X hX α).1 (t : AddCircle p) (υ t) =
      mextDeriv (RoughForm.interior X α.1) (t : AddCircle p)
        (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t) := by
    rw [coe_smoothLieDerivForm, hcartan]
    congr 1; funext i
    rw [Manifold.curveVelocity_apply, AddCircle.mfderiv_coe]
    rfl
  simp_rw [hpt]
  have hint0 :
      pathIntegral (mextDeriv (RoughForm.interior X α.1)) ((↑) : ℝ → AddCircle p) 0 p = 0 := by
    rw [pathIntegral_mextDeriv hcont_int (AddCircle.contMDiff_coe p 1) 0 p,
      show (p : AddCircle p) = ((0 : ℝ) : AddCircle p) by
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero], sub_self]
  rw [← pathIntegral_def, hint0, smul_zero]

end Witnesses

end TauCeti.Manifold
