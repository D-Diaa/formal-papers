module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular Level Hypersurfaces, Shape Operators, Local Graphs, and Normal Flows

Differential geometry of regular level hypersurfaces `M = F ⁻¹' {0}` in `EuclideanSpace ℝ (Fin N)`:

1. Tangent space `levelTangentSpace F ξ := (ℝ ∙ gradient F ξ)ᗮ`, unit normal `levelUnitNormal`,
   ambient Hessian `levelHessian`, shape operator `levelShapeOperator`, and nonzero principal
   curvature count `principalCurvatureCount`, with symmetry, eigenvalue counting, and exact
   rank-one perturbation formulas.
2. Local parametric graph coordinates (`exists_local_parametric_graph`) around regular points
   (`2 ≤ N`) via the implicit function theorem, with uniform vertical-derivative bounds and
   exact identification of the graph Hessian with `-levelShapeOperator F ξ₀`.
3. Compact tubular normal-flow parametrizations (`exists_compact_normal_flow`) for compact regular
   level hypersurfaces `M = F ⁻¹' {0}` with uniform positivity and `C¹` bounds.
4. Nontrivial curvature witnesses on `EuclideanSpace ℝ (Fin N)` (`2 ≤ N`): unit sphere
   (`N - 1` nonzero principal curvatures) and coordinate hyperplane (`0` nonzero curvatures).
-/

@[expose] public section

open Filter Metric Set Submodule
open scoped RealInnerProductSpace Topology ContDiff

namespace EuclideanSpace

/-! ### Section 1: Tangent Space, Hessian, Shape Operator, and Principal Curvatures -/

section BasicDefs

variable {N : ℕ}

/-- The tangent hyperplane `(ℝ ∙ gradient F ξ)ᗮ` to the level set of `F` at `ξ`. -/
noncomputable def levelTangentSpace (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (ℝ ∙ gradient F ξ)ᗮ

theorem levelTangentSpace_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : levelTangentSpace F ξ = (ℝ ∙ gradient F ξ)ᗮ := rfl

@[simp, grind =]
theorem mem_levelTangentSpace_iff (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ v : EuclideanSpace ℝ (Fin N)) : v ∈ levelTangentSpace F ξ ↔ ⟪gradient F ξ, v⟫ = 0 := by
  rw [levelTangentSpace, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The unit normal vector `‖gradient F ξ‖⁻¹ • gradient F ξ` to the level set of `F` at `ξ`
(equal to `0` when `gradient F ξ = 0`). -/
noncomputable def levelUnitNormal (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (‖gradient F ξ‖)⁻¹ • gradient F ξ

theorem levelUnitNormal_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    levelUnitNormal F ξ = (‖gradient F ξ‖)⁻¹ • gradient F ξ := rfl

@[simp]
theorem norm_levelUnitNormal {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hgrad : gradient F ξ ≠ 0) : ‖levelUnitNormal F ξ‖ = 1 := by
  rw [levelUnitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

theorem inner_levelUnitNormal_self {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hgrad : gradient F ξ ≠ 0) :
    ⟪levelUnitNormal F ξ, levelUnitNormal F ξ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_levelUnitNormal hgrad, one_pow]

theorem inner_gradient_levelUnitNormal {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} : ⟪gradient F ξ, levelUnitNormal F ξ⟫ = ‖gradient F ξ‖ := by
  by_cases h : gradient F ξ = 0
  · simp [levelUnitNormal, h]
  · rw [levelUnitNormal, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

@[simp]
theorem inner_levelUnitNormal_of_mem_levelTangentSpace {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ levelTangentSpace F ξ) :
    ⟪levelUnitNormal F ξ, v⟫ = 0 := by
  rw [levelUnitNormal, inner_smul_left, RCLike.conj_to_real,
    (mem_levelTangentSpace_iff F ξ v).mp hv, mul_zero]

/-- The ambient Hessian `fderiv ℝ (gradient F) ξ` of `F` at `ξ` as a continuous linear
endomorphism of `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def levelHessian (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ (gradient F) ξ

theorem levelHessian_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : levelHessian F ξ = fderiv ℝ (gradient F) ξ := rfl

/-- The shape operator `S_ξ : T_ξ M →ₗ[ℝ] T_ξ M` of the level hypersurface of `F` at `ξ`,
defined by projecting the normalized Hessian onto `levelTangentSpace F ξ`. -/
noncomputable def levelShapeOperator (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    levelTangentSpace F ξ →ₗ[ℝ] levelTangentSpace F ξ where
  toFun v :=
    ⟨(‖gradient F ξ‖)⁻¹ • Submodule.starProjection (levelTangentSpace F ξ) (levelHessian F ξ v.1),
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)⟩
  map_add' u v := Subtype.ext <| by simp only [Submodule.coe_add, map_add, smul_add]
  map_smul' c v := Subtype.ext <| by
    change (‖gradient F ξ‖)⁻¹ • Submodule.starProjection (levelTangentSpace F ξ)
        (levelHessian F ξ (c • v.1)) =
      c • ((‖gradient F ξ‖)⁻¹ •
        Submodule.starProjection (levelTangentSpace F ξ) (levelHessian F ξ v.1))
    rw [map_smul, map_smul, smul_comm]

theorem levelShapeOperator_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (v : levelTangentSpace F ξ) :
    (levelShapeOperator F ξ v : EuclideanSpace ℝ (Fin N)) =
      (‖gradient F ξ‖)⁻¹ •
        Submodule.starProjection (levelTangentSpace F ξ) (levelHessian F ξ v.1) := rfl

@[simp, grind =]
theorem coe_levelShapeOperator_apply (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (v : levelTangentSpace F ξ) :
    (levelShapeOperator F ξ v : EuclideanSpace ℝ (Fin N)) =
      (‖gradient F ξ‖)⁻¹ •
        Submodule.starProjection (levelTangentSpace F ξ) (levelHessian F ξ v.1) := rfl

/-- The number of nonzero principal curvatures of the level hypersurface of `F` at `ξ`,
defined as the rank of `levelShapeOperator F ξ`. -/
noncomputable def principalCurvatureCount (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℕ :=
  Module.finrank ℝ (LinearMap.range (levelShapeOperator F ξ))

theorem principalCurvatureCount_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    principalCurvatureCount F ξ = Module.finrank ℝ (LinearMap.range (levelShapeOperator F ξ)) := rfl

/-- Predicate stating that every point `ξ ∈ s` has at least `k` nonzero principal curvatures
for the level hypersurface of `F`. -/
def HasNonzeroPrincipalCurvatures (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (k : ℕ) : Prop :=
  ∀ ξ ∈ s, k ≤ principalCurvatureCount F ξ

@[simp, grind =]
theorem hasNonzeroPrincipalCurvatures_iff (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (k : ℕ) :
    HasNonzeroPrincipalCurvatures F s k ↔ ∀ ξ ∈ s, k ≤ principalCurvatureCount F ξ := Iff.rfl

/-- At a regular point (`gradient F ξ ≠ 0`), `levelTangentSpace F ξ` has dimension `N - 1`. -/
theorem finrank_levelTangentSpace {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hgrad : gradient F ξ ≠ 0) :
    Module.finrank ℝ (levelTangentSpace F ξ) = N - 1 := by
  have hsum := (ℝ ∙ gradient F ξ).finrank_add_finrank_orthogonal
  have hspan : Module.finrank ℝ (ℝ ∙ gradient F ξ) = 1 := finrank_span_singleton hgrad
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp [finrank_euclideanSpace]
  rw [levelTangentSpace_def]; omega

/-- Hessian bilinear form characterization: `⟪S_ξ u, v⟫ = ‖∇F(ξ)‖⁻¹ * ⟪∇²F(ξ) u, v⟫`. -/
theorem inner_levelShapeOperator_left (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (u v : levelTangentSpace F ξ) :
    ⟪levelShapeOperator F ξ u, v⟫ = (‖gradient F ξ‖)⁻¹ * ⟪levelHessian F ξ u.1, v.1⟫ := by
  change ⟪(levelShapeOperator F ξ u : EuclideanSpace ℝ (Fin N)), v.1⟫ = _
  rw [coe_levelShapeOperator_apply, inner_smul_left, RCLike.conj_to_real]
  congr 1
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr v.2]

/-- Relation between `⟪levelHessian F ξ u, v⟫` and `fderiv ℝ (fderiv ℝ F) ξ u v`. -/
theorem inner_levelHessian_eq_fderiv_fderiv {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hF : ContDiffAt ℝ 2 F ξ) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪levelHessian F ξ u, v⟫ = fderiv ℝ (fderiv ℝ F) ξ u v := by
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ F) ξ :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd : HasFDerivAt (gradient F)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ F) ξ)) ξ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap).hasFDerivAt
      |>.comp ξ hdiff_df.hasFDerivAt
  rw [levelHessian_def, hfd.fderiv, ContinuousLinearMap.comp_apply]
  simp [← InnerProductSpace.toDual_apply_apply]

/-- For a `C²` function `F`, `levelHessian F ξ` is symmetric on `EuclideanSpace ℝ (Fin N)`. -/
theorem isSymmetric_levelHessian {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hF : ContDiffAt ℝ 2 F ξ) :
    (levelHessian F ξ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric := by
  intro u v
  rw [ContinuousLinearMap.coe_coe, inner_levelHessian_eq_fderiv_fderiv hF u v,
    real_inner_comm, inner_levelHessian_eq_fderiv_fderiv hF v u]
  exact hF.isSymmSndFDerivAt (by simp) u v

/-- For a `C²` function `F`, `levelShapeOperator F ξ` is symmetric on `levelTangentSpace F ξ`. -/
theorem isSymmetric_levelShapeOperator {F : EuclideanSpace ℝ (Fin N) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} (hF : ContDiffAt ℝ 2 F ξ) :
    (levelShapeOperator F ξ).IsSymmetric := by
  intro u v
  rw [inner_levelShapeOperator_left, real_inner_comm ((levelShapeOperator F ξ) v) u,
    inner_levelShapeOperator_left]
  congr 1; simpa [real_inner_comm] using isSymmetric_levelHessian hF u.1 v.1

/-- For any symmetric endomorphism `T` on a finite-dimensional real inner product space `V`
of dimension `m`, its rank equals the number of nonzero eigenvalues. -/
private theorem finrank_range_eq_card_eigenvalues_ne_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) {m : ℕ} (hm : Module.finrank ℝ V = m) :
    Module.finrank ℝ (LinearMap.range T) =
      (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues hm i ≠ 0).card := by
  have hker_card : (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues hm i = 0).card =
      Module.finrank ℝ (LinearMap.ker T) := by
    have h0 := hT.card_filter_eigenvalues_eq hm 0
    rwa [show Module.End.eigenspace T 0 = LinearMap.ker T by ext; simp] at h0
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker T
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ hT.eigenvalues hm i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hcomp : (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues hm i ≠ 0).card +
      (Finset.univ.filter fun i : Fin m ↦ hT.eigenvalues hm i = 0).card = m := by
    change (Finset.univ.filter fun i : Fin m ↦ ¬ hT.eigenvalues hm i = 0).card + _ = m; omega
  omega

/-- The number of nonzero principal curvatures `principalCurvatureCount F ξ` equals the
number of nonzero eigenvalues of the symmetric operator `levelShapeOperator F ξ`. -/
theorem principalCurvatureCount_eq_card_eigenvalues_ne_zero
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ : EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffAt ℝ 2 F ξ) {m : ℕ}
    (hm : Module.finrank ℝ (levelTangentSpace F ξ) = m) :
    principalCurvatureCount F ξ =
      (Finset.univ.filter fun i : Fin m ↦
        (isSymmetric_levelShapeOperator hF).eigenvalues hm i ≠ 0).card :=
  finrank_range_eq_card_eigenvalues_ne_zero (isSymmetric_levelShapeOperator hF) hm

/-! ### Rank-one Perturbation Formula for the Shape Operator -/

/-- If `levelHessian F ξ` has the rank-one perturbation form
`v ↦ a • v + (b * ⟪w, v⟫) • w` and `w` lies in the normal line `ℝ ∙ gradient F ξ`, then
`levelShapeOperator F ξ = (a / ‖gradient F ξ‖) • id`. -/
theorem levelShapeOperator_eq_smul_id_of_rankOne_mem
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w)
    (hw : w ∈ ℝ ∙ gradient F ξ) :
    levelShapeOperator F ξ = (a / ‖gradient F ξ‖) • LinearMap.id := by
  ext1 v; apply Subtype.ext
  rw [coe_levelShapeOperator_apply, hH v.1, LinearMap.smul_apply, LinearMap.id_apply,
    v.2 w hw, mul_zero, zero_smul, add_zero, map_smul,
    Submodule.starProjection_eq_self_iff.mpr v.2, SetLike.val_smul, smul_smul, div_eq_inv_mul]

/-- Exact nonzero principal curvature count when `levelHessian F ξ` is a rank-one perturbation
along `w ∈ ℝ ∙ gradient F ξ` at a regular point `gradient F ξ ≠ 0`. -/
theorem principalCurvatureCount_of_rankOne_mem
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hgrad : gradient F ξ ≠ 0)
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w)
    (hw : w ∈ ℝ ∙ gradient F ξ) :
    principalCurvatureCount F ξ = if a = 0 then 0 else N - 1 := by
  rw [principalCurvatureCount_def, levelShapeOperator_eq_smul_id_of_rankOne_mem hH hw]
  split_ifs with ha
  · subst ha; simp
  · have hdiv : a / ‖gradient F ξ‖ ≠ 0 := div_ne_zero ha (norm_ne_zero_iff.mpr hgrad)
    have hrange : LinearMap.range ((a / ‖gradient F ξ‖) •
        (LinearMap.id : levelTangentSpace F ξ →ₗ[ℝ] levelTangentSpace F ξ)) = ⊤ :=
      eq_top_iff.mpr fun u _ ↦ ⟨(a / ‖gradient F ξ‖)⁻¹ • u, by
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ hdiv, one_smul]⟩
    rw [hrange, finrank_top, finrank_levelTangentSpace hgrad]

/-- Tangential projection action of a rank-one perturbed Hessian: for `w_T = P_{T_ξ M} w`,
`levelShapeOperator F ξ` maps `v ∈ T_ξ M` to
`(a / ‖∇F(ξ)‖) • v + (b / ‖∇F(ξ)‖ * ⟪w_T, v⟫) • w_T`. -/
theorem levelShapeOperator_apply_of_rankOne
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w)
    (v : levelTangentSpace F ξ) :
    levelShapeOperator F ξ v =
      (a / ‖gradient F ξ‖) • v +
        ((b / ‖gradient F ξ‖) *
          ⟪Submodule.orthogonalProjectionOnto (levelTangentSpace F ξ) w, v⟫) •
          Submodule.orthogonalProjectionOnto (levelTangentSpace F ξ) w := by
  apply Subtype.ext
  rw [coe_levelShapeOperator_apply, hH v.1, map_add, map_smul, map_smul,
    Submodule.starProjection_eq_self_iff.mpr v.2, smul_add, smul_smul, smul_smul]
  have hinner : ⟪w, v.1⟫ = ⟪Submodule.orthogonalProjectionOnto (levelTangentSpace F ξ) w, v⟫ := by
    change ⟪w, v.1⟫ = ⟪Submodule.starProjection (levelTangentSpace F ξ) w, v.1⟫
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr v.2]
  rw [hinner]
  simp only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_orthogonalProjectionOnto_apply,
    div_eq_inv_mul, mul_assoc]

/-- Eigenvalue action of a rank-one perturbed shape operator on `w_T = P_{T_ξ M} w`:
`S_ξ w_T = ((a + b * ‖w_T‖^2) / ‖∇F(ξ)‖) • w_T`. -/
theorem levelShapeOperator_apply_proj_of_rankOne
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w) :
    let wT := Submodule.orthogonalProjectionOnto (levelTangentSpace F ξ) w
    levelShapeOperator F ξ wT =
      ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • wT := by
  intro wT
  rw [levelShapeOperator_apply_of_rankOne hH wT, real_inner_self_eq_norm_sq, ← add_smul]
  congr 1; ring

/-- Eigenvalue action of a rank-one perturbed shape operator on any tangent vector
orthogonal to `w`: `S_ξ v = (a / ‖∇F(ξ)‖) • v`. -/
theorem levelShapeOperator_apply_of_rankOne_of_inner_eq_zero
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w)
    {v : levelTangentSpace F ξ} (hv : ⟪w, v.1⟫ = 0) :
    levelShapeOperator F ξ v = (a / ‖gradient F ξ‖) • v := by
  rw [levelShapeOperator_apply_of_rankOne hH v]
  have hinner : ⟪Submodule.orthogonalProjectionOnto (levelTangentSpace F ξ) w, v⟫ = 0 := by
    change ⟪Submodule.starProjection (levelTangentSpace F ξ) w, v.1⟫ = 0
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr v.2,
      hv]
  rw [hinner, mul_zero, zero_smul, add_zero]

/-- Exact nonzero principal curvature count when `levelHessian F ξ` is a rank-one perturbation
along `w ∉ ℝ ∙ gradient F ξ` at a regular point `gradient F ξ ≠ 0`. Letting
`wT = P_{T_ξ M} w` (which is nonzero), the eigenvalues on `T_ξ M` are `a / ‖∇F(ξ)‖`
(multiplicity `N - 2`) and `(a + b * ‖wT‖^2) / ‖∇F(ξ)‖` (multiplicity `1`). -/
theorem principalCurvatureCount_of_rankOne_not_mem
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ w : EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hgrad : gradient F ξ ≠ 0)
    (hH : ∀ v, levelHessian F ξ v = a • v + (b * ⟪w, v⟫) • w)
    (hw : w ∉ ℝ ∙ gradient F ξ) :
    let wT := Submodule.starProjection (levelTangentSpace F ξ) w
    principalCurvatureCount F ξ =
      (if a = 0 then 0 else N - 2) + (if a + b * ‖wT‖ ^ 2 = 0 then 0 else 1) := by
  intro wT
  set T := levelTangentSpace F ξ
  set S := levelShapeOperator F ξ
  set wT' : T := Submodule.orthogonalProjectionOnto T w
  have hwT'_ne : wT' ≠ 0 := by
    intro hzero; apply hw
    have hproj0 : T.starProjection w = 0 := by
      simpa [wT', Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val hzero
    have hmem_orth : w ∈ Tᗮ := by rw [← Submodule.ker_starProjection T]; exact hproj0
    simpa [T, levelTangentSpace_def] using hmem_orth
  have hdimT : Module.finrank ℝ T = N - 1 := finrank_levelTangentSpace hgrad
  have hdim_span : Module.finrank ℝ (ℝ ∙ wT') = 1 := finrank_span_singleton hwT'_ne
  have hN_ge : 2 ≤ N := by
    have hle : Module.finrank ℝ (ℝ ∙ wT') ≤ Module.finrank ℝ T := Submodule.finrank_le (ℝ ∙ wT')
    omega
  set K : Submodule ℝ T := (ℝ ∙ wT')ᗮ
  have hdimK : Module.finrank ℝ K = N - 2 := by
    have hsum : Module.finrank ℝ (ℝ ∙ wT') + Module.finrank ℝ K = Module.finrank ℝ T :=
      (ℝ ∙ wT').finrank_add_finrank_orthogonal
    omega
  have hnorm_ne : ‖gradient F ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hS_wT : S wT' = ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • wT' := by
    simpa [S, wT'] using levelShapeOperator_apply_proj_of_rankOne hH
  have hS_K : ∀ v : T, v ∈ K → S v = (a / ‖gradient F ξ‖) • v := fun v hv ↦ by
    have hv_orth : ⟪wT', v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    have hw_orth : ⟪w, v.1⟫ = 0 := by
      change ⟪T.starProjection w, v.1⟫ = 0 at hv_orth
      rwa [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr v.2] at hv_orth
    exact levelShapeOperator_apply_of_rankOne_of_inner_eq_zero hH hw_orth
  have hker_decomp : ∀ v : T, v ∈ LinearMap.ker S ↔
      (a / ‖gradient F ξ‖) • K.starProjection v = 0 ∧
        ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • (ℝ ∙ wT').starProjection v = 0 := by
    intro v
    have hsplit : K.starProjection v = v - (ℝ ∙ wT').starProjection v :=
      Submodule.starProjection_orthogonal_val (K := ℝ ∙ wT') v
    have hSv : S v = (a / ‖gradient F ξ‖) • K.starProjection v +
        ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • (ℝ ∙ wT').starProjection v := by
      conv_lhs => rw [show v = K.starProjection v + (ℝ ∙ wT').starProjection v by
        rw [hsplit, sub_add_cancel]]
      rw [map_add, hS_K _ (Submodule.starProjection_apply_mem K v)]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (Submodule.starProjection_apply_mem (ℝ ∙ wT') v)
      rw [← hc, map_smul, hS_wT, smul_comm]
    rw [LinearMap.mem_ker, hSv]
    refine ⟨fun hsum0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
    set u1 := (a / ‖gradient F ξ‖) • K.starProjection v
    set u2 := ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • (ℝ ∙ wT').starProjection v
    have horth : ⟪u1, u2⟫ = 0 := by
      have hk_orth : ⟪K.starProjection v, (ℝ ∙ wT').starProjection v⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.starProjection_apply_mem K v _
          (Submodule.starProjection_apply_mem (ℝ ∙ wT') v)
      rw [real_inner_smul_left, real_inner_smul_right, hk_orth, mul_zero, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u1 u2 horth
    rw [hsum0, norm_zero] at hsq
    exact ⟨norm_eq_zero.mp (by nlinarith [norm_nonneg u1, norm_nonneg u2]),
      norm_eq_zero.mp (by nlinarith [norm_nonneg u1, norm_nonneg u2])⟩
  have hker_finrank : Module.finrank ℝ (LinearMap.ker S) =
      (if a = 0 then N - 2 else 0) + (if a + b * ‖wT‖ ^ 2 = 0 then 1 else 0) := by
    by_cases ha : a = 0 <;> by_cases hab : a + b * ‖wT‖ ^ 2 = 0
    · have htop : LinearMap.ker S = ⊤ := eq_top_iff.mpr fun v _ ↦ by
        rw [hker_decomp, hab, ha]; simp
      rw [htop, finrank_top, hdimT]; split_ifs; omega
    · have heq : LinearMap.ker S = K := by
        ext v; rw [hker_decomp]
        have h1 : (a / ‖gradient F ξ‖) • K.starProjection v = 0 := by simp [ha]
        simp only [h1, true_and, smul_eq_zero, div_ne_zero hab hnorm_ne, false_or]
        change v ∈ LinearMap.ker (ℝ ∙ wT').starProjection.toLinearMap ↔ v ∈ K
        rw [Submodule.ker_starProjection]
      rw [heq, hdimK]; split_ifs; omega
    · have heq : LinearMap.ker S = ℝ ∙ wT' := by
        ext v; rw [hker_decomp]
        have h2 : ((a + b * ‖wT‖ ^ 2) / ‖gradient F ξ‖) • (ℝ ∙ wT').starProjection v = 0 := by
          simp [hab]
        simp only [h2, and_true, smul_eq_zero, div_ne_zero ha hnorm_ne, false_or]
        change v ∈ LinearMap.ker K.starProjection.toLinearMap ↔ v ∈ ℝ ∙ wT'
        rw [Submodule.ker_starProjection]; simp [K]
      rw [heq, hdim_span]; split_ifs; omega
    · have hbot : LinearMap.ker S = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
        rw [hker_decomp] at hv
        have h1 := (smul_eq_zero.mp hv.1).resolve_left (div_ne_zero ha hnorm_ne)
        have h2 := (smul_eq_zero.mp hv.2).resolve_left (div_ne_zero hab hnorm_ne)
        have hsplit := Submodule.starProjection_orthogonal_val (K := ℝ ∙ wT') v
        rw [h1, h2, sub_zero] at hsplit; exact (Submodule.mem_bot ℝ).mpr hsplit.symm
      rw [hbot, finrank_bot]; split_ifs; omega
  have hrank_nullity : Module.finrank ℝ (LinearMap.range S) + Module.finrank ℝ (LinearMap.ker S) =
      Module.finrank ℝ T := LinearMap.finrank_range_add_finrank_ker S
  rw [principalCurvatureCount_def]
  change Module.finrank ℝ (LinearMap.range S) = _
  split_ifs at hker_finrank ⊢ <;> omega

end BasicDefs

/-! ### Section 2: Local Parametric Graph Coordinates and Hessian–Shape-Operator Bridge -/

section LocalGraph

/-- Append a final scalar coordinate `s` to `y : EuclideanSpace ℝ (Fin (N - 1))` to obtain a
vector in `EuclideanSpace ℝ (Fin N)` (when `1 ≤ N`, index `N - 1` receives `s`). -/
noncomputable def appendCoord {N : ℕ}
    (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if h : i.val < N - 1 then y ⟨i.val, h⟩ else s

theorem appendCoord_def {N : ℕ} (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) :
    appendCoord (N := N) y s =
      WithLp.toLp 2 fun i : Fin N ↦ if h : i.val < N - 1 then y ⟨i.val, h⟩ else s := rfl

@[simp, grind =]
theorem appendCoord_apply_of_lt {N : ℕ} (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ)
    (i : Fin N) (hi : i.val < N - 1) : appendCoord (N := N) y s i = y ⟨i.val, hi⟩ := by
  simp [appendCoord, hi]

@[simp, grind =]
theorem appendCoord_apply_last {N : ℕ} (hN : 1 ≤ N) (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) :
    appendCoord (N := N) y s ⟨N - 1, by omega⟩ = s := by simp [appendCoord]

/-- Drop the last coordinate of `x : EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dropLastCoord {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (N - 1)) :=
  WithLp.toLp 2 fun j : Fin (N - 1) ↦ x ⟨j.val, by omega⟩

theorem dropLastCoord_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    dropLastCoord x = WithLp.toLp 2 fun j : Fin (N - 1) ↦ x ⟨j.val, by omega⟩ := rfl

@[simp, grind =]
theorem dropLastCoord_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (j : Fin (N - 1)) :
    dropLastCoord x j = x ⟨j.val, by omega⟩ := rfl

@[simp]
theorem dropLastCoord_zero {N : ℕ} : dropLastCoord (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext j; rfl

@[simp]
theorem dropLastCoord_appendCoord {N : ℕ} (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) :
    dropLastCoord (appendCoord (N := N) y s) = y := by ext j; simp [dropLastCoord, appendCoord]

@[simp]
theorem appendCoord_dropLastCoord {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    appendCoord (N := N) (dropLastCoord x) (x ⟨N - 1, by omega⟩) = x := by
  ext i
  by_cases hi : i.val < N - 1
  · simp [appendCoord, dropLastCoord, hi]
  · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (show i.val = N - 1 by omega)]; simp [appendCoord]

@[simp]
theorem appendCoord_zero_zero {N : ℕ} : appendCoord (N := N) 0 0 = 0 := by
  ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord]

@[simp]
theorem appendCoord_zero_one {N : ℕ} (hN : 1 ≤ N) :
    appendCoord (N := N) 0 1 = EuclideanSpace.single ⟨N - 1, by omega⟩ 1 := by
  ext i
  by_cases hi : i.val < N - 1
  · have hne : i ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
      have hv : i.val = N - 1 := congrArg Fin.val h; omega
    simp [appendCoord, hi, hne]
  · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (show i.val = N - 1 by omega)]; simp [appendCoord]

/-- Splitting `appendCoord y s` into its horizontal and vertical parts. -/
theorem appendCoord_eq_add_smul_single {N : ℕ} (hN : 1 ≤ N)
    (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) :
    appendCoord (N := N) y s =
      appendCoord (N := N) y 0 + s • EuclideanSpace.single ⟨N - 1, by omega⟩ 1 := by
  ext i
  by_cases hi : i.val < N - 1
  · have hne : i ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
      have hv : i.val = N - 1 := congrArg Fin.val h; omega
    simp [appendCoord, hi, hne]
  · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (show i.val = N - 1 by omega)]; simp [appendCoord]

/-- Bundled continuous linear equivalence `(y, s) ↦ appendCoord y s`. -/
noncomputable def appendCoordEquiv {N : ℕ} (hN : 1 ≤ N) :
    (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ appendCoord (N := N) p.1 p.2
      invFun := fun x ↦ (dropLastCoord x, x ⟨N - 1, by omega⟩)
      left_inv := fun ⟨y, s⟩ ↦ Prod.ext (dropLastCoord_appendCoord y s)
        (appendCoord_apply_last hN y s)
      right_inv := fun x ↦ appendCoord_dropLastCoord hN x
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord, hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord, hi] }

@[simp]
theorem appendCoordEquiv_apply {N : ℕ} (hN : 1 ≤ N) (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) :
    appendCoordEquiv hN p = appendCoord (N := N) p.1 p.2 := rfl

@[simp]
theorem appendCoordEquiv_symm_apply {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (appendCoordEquiv hN).symm x = (dropLastCoord x, x ⟨N - 1, by omega⟩) := rfl

/-- `appendCoord y 0` preserves inner products in `y`. -/
theorem inner_appendCoord_zero {N : ℕ} (hN : 1 ≤ N) (y₁ y₂ : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪appendCoord (N := N) y₁ 0, appendCoord (N := N) y₂ 0⟫ = ⟪y₁, y₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Fin.sum_univ_castSucc]
  have h1 : appendCoord (N := m + 1) y₁ 0 (Fin.last m) = 0 := by simp [appendCoord]
  rw [h1, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [appendCoord]

/-- `appendCoord y 0` is orthogonal to `EuclideanSpace.single ⟨N - 1, _⟩ 1`. -/
theorem inner_single_last_appendCoord_zero {N : ℕ} (hN : 1 ≤ N)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ), appendCoord (N := N) y 0⟫ = 0 := by
  rw [EuclideanSpace.inner_single_left]; simp [appendCoord]

/-- Given a unit vector `ν` in `EuclideanSpace ℝ (Fin N)` (`1 ≤ N`), there exists an orthogonal
linear isometry equivalence `Q` sending `e_{N-1}` to `ν`. -/
private theorem exists_linearIsometryEquiv_single_last {N : ℕ} (hN : 1 ≤ N)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) = ν := by
  have hν_ne : ν ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hν; exact zero_ne_one hν
  have hdim_orth : Module.finrank ℝ ((ℝ ∙ ν)ᗮ) = N - 1 := by
    have hsum := (ℝ ∙ ν).finrank_add_finrank_orthogonal
    have hspan : Module.finrank ℝ (ℝ ∙ ν) = 1 := finrank_span_singleton hν_ne
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp [finrank_euclideanSpace]
    omega
  let bT : OrthonormalBasis (Fin (N - 1)) ℝ ((ℝ ∙ ν)ᗮ) :=
    (stdOrthonormalBasis ℝ ((ℝ ∙ ν)ᗮ)).reindex (finCongr hdim_orth)
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦
    if h : i.val < N - 1 then (bT ⟨i.val, h⟩ : EuclideanSpace ℝ (Fin N)) else ν
  have hv_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < N - 1 <;> by_cases hj : j.val < N - 1
    · simp only [v, hi, hj, ↓reduceDIte]
      change ⟪bT ⟨i.val, hi⟩, bT ⟨j.val, hj⟩⟫ = _
      rw [orthonormal_iff_ite.mp bT.orthonormal]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin (N - 1)) ≠ ⟨j.val, hj⟩ := fun h ↦
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hij, hne]
    · simp only [v, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      rw [real_inner_comm]; exact (bT ⟨i.val, hi⟩).2 ν (Submodule.mem_span_singleton_self ν)
    · simp only [v, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte]
      exact (bT ⟨j.val, hj⟩).2 ν (Submodule.mem_span_singleton_self ν)
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [v, hi, ↓reduceDIte, ↓reduceIte, real_inner_self_eq_norm_sq, hν, one_pow]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_on (by
      rw [hv_on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])]
      exact Submodule.top_orthogonal_eq_bot)
  refine ⟨b.repr.symm, ?_⟩
  have hb : (b : Fin N → EuclideanSpace ℝ (Fin N)) = v := by
    simp [b, OrthonormalBasis.mkOfOrthogonalEqBot]
  rw [OrthonormalBasis.repr_symm_single, hb]; simp [v]

/-- Triangular block equivalence `(v₁, v₂) ↦ (v₁, D (v₁, v₂))` on `V × ℝ` when `D (0, 1) ≠ 0`. -/
private noncomputable def blockProdEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : (V × ℝ) →L[ℝ] ℝ) (hD : D (0, 1) ≠ 0) :
    (V × ℝ) ≃L[ℝ] (V × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v.1, D v)
      invFun := fun z ↦ (z.1, (D (0, 1))⁻¹ * (z.2 - D (z.1, 0)))
      left_inv := fun ⟨v1, v2⟩ ↦ Prod.ext rfl <| by
        dsimp only
        rw [show (v1, v2) = (v1, 0) + v2 • ((0 : V), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul, add_sub_cancel_left]; field_simp [hD]
      right_inv := fun ⟨z1, z2⟩ ↦ Prod.ext rfl <| by
        dsimp only
        rw [show (z1, (D (0, 1))⁻¹ * (z2 - D (z1, 0))) =
            (z1, 0) + ((D (0, 1))⁻¹ * (z2 - D (z1, 0))) • ((0 : V), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]; field_simp [hD]; ring
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }

/-- Auxiliary smooth coordinate equivalence `Φ (y, s) = (y, F (ξ₀ + Q (appendCoord y s)))`
for the local parametric graph theorem, packaged with its derivative and inverse-function
neighborhood properties. -/
private theorem exists_local_graph_homeomorph {N : ℕ} (hN1 : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hF0 : F ξ₀ = 0) (hgrad : gradient F ξ₀ ≠ 0)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hQ : Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) = levelUnitNormal F ξ₀) :
    let E' := EuclideanSpace ℝ (Fin (N - 1))
    let G : E' × ℝ → ℝ := fun p ↦ F (ξ₀ + Q (appendCoord (N := N) p.1 p.2))
    let Φ : E' × ℝ → E' × ℝ := fun p ↦ (p.1, G p)
    ∃ (e : OpenPartialHomeomorph (E' × ℝ) (E' × ℝ)),
      (e : E' × ℝ → E' × ℝ) = Φ ∧
      (0, 0) ∈ e.source ∧ (0, 0) ∈ e.target ∧ e.symm (0, 0) = (0, 0) ∧
      (∀ᶠ q in 𝓝 ((0 : E'), (0 : ℝ)), q ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm q) ∧
      HasFDerivAt (fun q : E' × ℝ ↦ (e.symm q).2)
        (‖gradient F ξ₀‖⁻¹ • ContinuousLinearMap.snd ℝ E' ℝ) (0, 0) := by
  intro E' G Φ
  have hG_smooth : ContDiff ℝ ∞ G :=
    hF.comp (contDiff_const.add
      (Q.toContinuousLinearEquiv.contDiff.comp (appendCoordEquiv hN1).contDiff))
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hG_smooth
  have hΦ0 : Φ (0, 0) = (0, 0) := Prod.ext rfl (by simp [Φ, G, appendCoord_zero_zero, hF0])
  have hnorm_pos : 0 < ‖gradient F ξ₀‖ := norm_pos_iff.mpr hgrad
  have hG_hasFDeriv : ∀ p : E' × ℝ,
      HasFDerivAt G
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient F (ξ₀ + Q (appendCoord (N := N) p.1 p.2)))).comp
          (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (appendCoordEquiv hN1).toContinuousLinearMap)) p := fun p ↦ by
    have h1 := ((hF.differentiable (by simp)).differentiableAt
      (x := ξ₀ + Q (appendCoord (N := N) p.1 p.2))).hasGradientAt.hasFDerivAt
    have hlin := (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (appendCoordEquiv hN1).toContinuousLinearMap).hasFDerivAt (x := p)
    have h2 := (hasFDerivAt_const ξ₀ p).add hlin
    rw [zero_add] at h2; exact h1.comp p h2
  have hG_fderiv0 : ∀ v : E' × ℝ, fderiv ℝ G (0, 0) v = ‖gradient F ξ₀‖ * v.2 := fun v ↦ by
    rw [(hG_hasFDeriv (0, 0)).fderiv]
    simp only [appendCoord_zero_zero, map_zero, add_zero, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      InnerProductSpace.toDual_apply_apply]
    change ⟪gradient F ξ₀, Q (appendCoord (N := N) v.1 v.2)⟫ = ‖gradient F ξ₀‖ * v.2
    rw [appendCoord_eq_add_smul_single hN1 v.1 v.2, map_add, map_smul, hQ, inner_add_right,
      real_inner_smul_right, inner_gradient_levelUnitNormal]
    have h1 : gradient F ξ₀ = ‖gradient F ξ₀‖ • levelUnitNormal F ξ₀ := by
      rw [levelUnitNormal_def, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [h1, real_inner_smul_left, ← hQ, Q.inner_map_map, inner_single_last_appendCoord_zero hN1,
      mul_zero, zero_add, mul_comm]
  let L0 : (E' × ℝ) ≃L[ℝ] (E' × ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1, ‖gradient F ξ₀‖ * p.2)
      invFun := fun q ↦ (q.1, ‖gradient F ξ₀‖⁻¹ * q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by field_simp [hnorm_pos.ne'])
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by field_simp [hnorm_pos.ne'])
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp [mul_add])
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp; ring) }
  have hΦ_hasFDeriv0 : HasFDerivAt Φ (L0 : (E' × ℝ) →L[ℝ] (E' × ℝ)) (0, 0) := by
    have hG0' : HasFDerivAt G (‖gradient F ξ₀‖ • ContinuousLinearMap.snd ℝ E' ℝ) (0, 0) := by
      have hfd := ((hG_smooth.differentiable (by simp)).differentiableAt (x := (0, 0))).hasFDerivAt
      rwa [show ‖gradient F ξ₀‖ • ContinuousLinearMap.snd ℝ E' ℝ = fderiv ℝ G (0, 0) from
        ContinuousLinearMap.ext fun v ↦ by simp [hG_fderiv0 v]]
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : E'), (0 : ℝ)))).prodMk hG0'
    rwa [show (L0 : (E' × ℝ) →L[ℝ] (E' × ℝ)) = (ContinuousLinearMap.fst ℝ E' ℝ).prod
        (‖gradient F ξ₀‖ • ContinuousLinearMap.snd ℝ E' ℝ) from
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [L0]) (by simp [L0])]
  let e := hΦ_smooth.contDiffAt.toOpenPartialHomeomorph Φ hΦ_hasFDeriv0 (by simp)
  have he_coe : (e : E' × ℝ → E' × ℝ) = Φ :=
    hΦ_smooth.contDiffAt.toOpenPartialHomeomorph_coe hΦ_hasFDeriv0 (by simp)
  have he_src : (0, 0) ∈ e.source :=
    hΦ_smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ_hasFDeriv0 (by simp)
  have he_tgt : (0, 0) ∈ e.target := by
    simpa [hΦ0] using
      hΦ_smooth.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_hasFDeriv0 (by simp)
  have he_symm0 : e.symm (0, 0) = (0, 0) := by
    have h := e.left_inv he_src; rwa [he_coe, hΦ0] at h
  have hΦ_inv_nhds : ∀ᶠ p in 𝓝 ((0 : E'), (0 : ℝ)),
      ∃ L : (E' × ℝ) ≃L[ℝ] (E' × ℝ), HasFDerivAt Φ (L : (E' × ℝ) →L[ℝ] (E' × ℝ)) p := by
    have hgrad_cont : Continuous (gradient F) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hF.fderiv_right (m := 1) (by simp)).continuous
    have hcont : Continuous (fun p : E' × ℝ ↦
        ⟪gradient F (ξ₀ + Q (appendCoord (N := N) p.1 p.2)), levelUnitNormal F ξ₀⟫) :=
      (hgrad_cont.comp (continuous_const.add
        (Q.continuous.comp (appendCoordEquiv hN1).continuous))).inner continuous_const
    have hval0 :
        0 < ⟪gradient F (ξ₀ + Q (appendCoord (N := N) 0 0)), levelUnitNormal F ξ₀⟫ := by
      rw [appendCoord_zero_zero, map_zero, add_zero, inner_gradient_levelUnitNormal]
      exact hnorm_pos
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hval0] with p hp
    let Dp := fderiv ℝ G p
    have hd1_ne : Dp (0, 1) ≠ 0 := by
      rw [show Dp = _ from (hG_hasFDeriv p).fderiv]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_apply_apply]
      change ⟪gradient F (ξ₀ + Q (appendCoord (N := N) p.1 p.2)),
        Q (appendCoord (N := N) 0 1)⟫ ≠ 0
      rw [appendCoord_zero_one hN1, hQ]; exact hp.ne'
    refine ⟨blockProdEquiv Dp hd1_ne, ?_⟩
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((hG_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt)
    rwa [show (blockProdEquiv Dp hd1_ne : (E' × ℝ) →L[ℝ] (E' × ℝ)) =
        (ContinuousLinearMap.fst ℝ E' ℝ).prod Dp from ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl]
  have he_symm_nhds : ∀ᶠ q in 𝓝 ((0 : E'), (0 : ℝ)), q ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm q := by
    have htend : Tendsto e.symm (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa [he_symm0] using
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds he_tgt)).tendsto
    filter_upwards [e.open_target.mem_nhds he_tgt, htend.eventually hΦ_inv_nhds] with q hq ⟨L, hL⟩
    exact ⟨hq, e.contDiffAt_symm (f₀' := L) hq (by simpa [he_coe] using hL)
      (by simpa [he_coe] using hΦ_smooth.contDiffAt)⟩
  have hϕ_fd0 : HasFDerivAt (fun q : E' × ℝ ↦ (e.symm q).2)
      (‖gradient F ξ₀‖⁻¹ • ContinuousLinearMap.snd ℝ E' ℝ) (0, 0) := by
    have hinv0 : HasFDerivAt e.symm (L0.symm : (E' × ℝ) →L[ℝ] (E' × ℝ)) (0, 0) := by
      have hstrict :=
        (hΦ_smooth.contDiffAt.hasStrictFDerivAt hΦ_hasFDeriv0 (by simp)).to_localInverse
      simpa [e, ContDiffAt.toOpenPartialHomeomorph, HasStrictFDerivAt.localInverse, hΦ0] using
        hstrict.hasFDerivAt
    have hcomp := (hasFDerivAt_snd (𝕜 := ℝ) (p := e.symm (0, 0))).comp (0, 0) hinv0
    rwa [show ‖gradient F ξ₀‖⁻¹ • ContinuousLinearMap.snd ℝ E' ℝ =
        (ContinuousLinearMap.snd ℝ E' ℝ).comp (L0.symm : (E' × ℝ) →L[ℝ] (E' × ℝ)) from
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [L0]]
  exact ⟨e, he_coe, he_src, he_tgt, he_symm0, he_symm_nhds, hϕ_fd0⟩

/-- Second-derivative bridge for a local graph `F (ξ₀ + Q (appendCoord y (ϕ₀ y))) = 0`:
the Hessian bilinear form of `ϕ₀` at `0` equals `-‖∇F(ξ₀)‖⁻¹` times the pullback of
`levelHessian F ξ₀` along `y ↦ Q (appendCoord y 0)`. -/
private theorem localGraph_hessian_eq {N : ℕ} (hN1 : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hgrad : gradient F ξ₀ ≠ 0)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hQ : Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) = levelUnitNormal F ξ₀)
    {ϕ₀ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hϕ0_smooth : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (N - 1))), ContDiffAt ℝ ∞ ϕ₀ y)
    (hϕ0_zero : ϕ₀ 0 = 0)
    (hϕ0_fd0 : HasFDerivAt ϕ₀ (0 : EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ) 0)
    (hF_zero : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (N - 1))),
      F (ξ₀ + Q (appendCoord (N := N) y (ϕ₀ y))) = 0)
    (u v : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪fderiv ℝ (gradient ϕ₀) 0 u, v⟫ =
      -(‖gradient F ξ₀‖)⁻¹ *
        ⟪levelHessian F ξ₀ (Q (appendCoord (N := N) u 0)),
          Q (appendCoord (N := N) v 0)⟫ := by
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  let γ : E' → EuclideanSpace ℝ (Fin N) := fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ₀ y))
  have hγ0 : γ 0 = ξ₀ := by simp [γ, hϕ0_zero, appendCoord_zero_zero]
  let jL : E' →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((appendCoordEquiv hN1).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E' ℝ))
  have hjL_apply : ∀ w : E', jL w = Q (appendCoord (N := N) w 0) := fun _ ↦ rfl
  have hγ_hasFDeriv : ∀ᶠ y in 𝓝 (0 : E'),
      HasFDerivAt γ (jL + ContinuousLinearMap.smulRight (fderiv ℝ ϕ₀ y) (levelUnitNormal F ξ₀))
        y := by
    filter_upwards [hϕ0_smooth] with y hcdy
    have hpair : HasFDerivAt (fun z : E' ↦ (z, ϕ₀ z))
        ((ContinuousLinearMap.inl ℝ E' ℝ) +
          (ContinuousLinearMap.inr ℝ E' ℝ).comp (fderiv ℝ ϕ₀ y)) y := by
      have h := (hasFDerivAt_id y).prodMk (hcdy.differentiableAt (by simp)).hasFDerivAt
      rwa [show (ContinuousLinearMap.inl ℝ E' ℝ) +
          (ContinuousLinearMap.inr ℝ E' ℝ).comp (fderiv ℝ ϕ₀ y) =
          (ContinuousLinearMap.id ℝ E').prod (fderiv ℝ ϕ₀ y) from
        ContinuousLinearMap.ext fun w ↦ Prod.ext (by simp) (by simp)]
    have hlin := (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (appendCoordEquiv hN1).toContinuousLinearMap).hasFDerivAt (x := (y, ϕ₀ y))
    have hcomp := (hasFDerivAt_const ξ₀ y).add (hlin.comp y hpair)
    have heq_deriv :
        jL + ContinuousLinearMap.smulRight (fderiv ℝ ϕ₀ y) (levelUnitNormal F ξ₀) =
          0 + (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (appendCoordEquiv hN1).toContinuousLinearMap).comp
            ((ContinuousLinearMap.inl ℝ E' ℝ) +
              (ContinuousLinearMap.inr ℝ E' ℝ).comp (fderiv ℝ ϕ₀ y)) := by
      apply ContinuousLinearMap.ext; intro w
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_add,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, hjL_apply]
      change Q (appendCoord (N := N) w 0) + (fderiv ℝ ϕ₀ y w) • levelUnitNormal F ξ₀ =
        Q (appendCoord (N := N) (w + 0) (0 + fderiv ℝ ϕ₀ y w))
      rw [add_zero, zero_add, appendCoord_eq_add_smul_single hN1 w (fderiv ℝ ϕ₀ y w),
        map_add, map_smul, hQ]
    rwa [heq_deriv]
  let gv : E' → ℝ := fun y ↦
    ⟪gradient F (γ y), jL v⟫ + fderiv ℝ ϕ₀ y v * ⟪gradient F (γ y), levelUnitNormal F ξ₀⟫
  have hgv_zero : gv =ᶠ[𝓝 (0 : E')] 0 := by
    filter_upwards [hF_zero.eventually_nhds, hγ_hasFDeriv] with y hFγy hγy
    have hcomp :=
      (((hF.differentiable (by simp)).differentiableAt).hasGradientAt.hasFDerivAt).comp y hγy
    have hzero_fd : HasFDerivAt (fun z : E' ↦ F (γ z)) (0 : E' →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hFγy
    simpa [gv, InnerProductSpace.toDual_apply_apply, inner_add_right, real_inner_smul_right] using
      congrArg (fun L : E' →L[ℝ] ℝ ↦ L v) (hcomp.unique hzero_fd)
  have hγ_fd0 : HasFDerivAt γ jL 0 := by simpa [hϕ0_fd0.fderiv] using hγ_hasFDeriv.self_of_nhds
  have hgrad_γ_fd0 : HasFDerivAt (fun y ↦ gradient F (γ y)) ((levelHessian F ξ₀).comp jL) 0 := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) ξ₀ :=
      ((hF.contDiffAt (x := ξ₀)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hgrad_diff : DifferentiableAt ℝ (gradient F) ξ₀ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
        |>.differentiableAt.comp ξ₀ hfd_diff
    exact (show HasFDerivAt (gradient F) (levelHessian F ξ₀) (γ 0) by
      rw [hγ0, levelHessian_def]; exact hgrad_diff.hasFDerivAt).comp 0 hγ_fd0
  have hterm1 : HasFDerivAt (fun y ↦ ⟪gradient F (γ y), jL v⟫)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (jL v)).comp
        ((levelHessian F ξ₀).comp jL)) 0 := by
    have hlin := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (jL v)).hasFDerivAt
      (x := gradient F (γ 0))
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hlin.comp 0 hgrad_γ_fd0
  have hterm2 : HasFDerivAt (fun y ↦ fderiv ℝ ϕ₀ y v * ⟪gradient F (γ y), levelUnitNormal F ξ₀⟫)
      (‖gradient F ξ₀‖ • ((InnerProductSpace.toDual ℝ E' v).comp (fderiv ℝ (gradient ϕ₀) 0)))
      0 := by
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ ϕ₀ y v)
        ((InnerProductSpace.toDual ℝ E' v).comp (fderiv ℝ (gradient ϕ₀) 0)) 0 := by
      have hfd_diff :=
        (hϕ0_smooth.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hgrad_diff : DifferentiableAt ℝ (gradient ϕ₀) 0 :=
        ((InnerProductSpace.toDual ℝ E').symm.toContinuousLinearMap).differentiableAt.comp
          0 hfd_diff
      have heq_fn : (fun y ↦ fderiv ℝ ϕ₀ y v) =
          (fun y ↦ (InnerProductSpace.toDual ℝ E' v) (gradient ϕ₀ y)) := by
        ext y; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        have htd := congrArg (fun L : E' →L[ℝ] ℝ ↦ L v) (toDual_gradient (f := ϕ₀) (x := y))
        rw [InnerProductSpace.toDual_apply_apply] at htd; exact htd.symm
      rw [heq_fn]; exact (InnerProductSpace.toDual ℝ E' v).hasFDerivAt.comp 0 hgrad_diff.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ⟪gradient F (γ y), levelUnitNormal F ξ₀⟫)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (levelUnitNormal F ξ₀)).comp
          ((levelHessian F ξ₀).comp jL)) 0 := by
      have hlin := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (levelUnitNormal F ξ₀)).hasFDerivAt (x := gradient F (γ 0))
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
        hlin.comp 0 hgrad_γ_fd0
    have hmul := h1.mul h2
    have hfd0 : fderiv ℝ ϕ₀ 0 v = 0 := by rw [hϕ0_fd0.fderiv]; rfl
    have hval0 : ⟪gradient F (γ 0), levelUnitNormal F ξ₀⟫ = ‖gradient F ξ₀‖ := by
      rw [hγ0, inner_gradient_levelUnitNormal]
    rw [hfd0, hval0, zero_smul, zero_add] at hmul; exact hmul
  have hgv_zero_fd0 : HasFDerivAt gv (0 : E' →L[ℝ] ℝ) (0 : E') :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : E')).congr_of_eventuallyEq hgv_zero
  have heq := congrArg (fun L : E' →L[ℝ] ℝ ↦ L u) ((hterm1.add hterm2).unique hgv_zero_fd0)
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, zero_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, hjL_apply] at heq
  rw [real_inner_comm ((levelHessian F ξ₀) (Q (appendCoord (N := N) u 0))),
    real_inner_comm ((fderiv ℝ (gradient ϕ₀) 0) u)] at heq
  have hnorm_ne : ‖gradient F ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hmul_eq : ‖gradient F ξ₀‖ * ⟪fderiv ℝ (gradient ϕ₀) 0 u, v⟫ =
      -⟪levelHessian F ξ₀ (Q (appendCoord (N := N) u 0)), Q (appendCoord (N := N) v 0)⟫ := by
    linarith
  exact mul_left_cancel₀ hnorm_ne (by rw [hmul_eq]; field_simp [hnorm_ne])

/-- Rank equality between a local graph's Hessian at `0` and `levelShapeOperator F ξ₀`. -/
private theorem localGraph_rank_eq {N : ℕ} (hN1 : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ξ₀ : EuclideanSpace ℝ (Fin N)} (hgrad : gradient F ξ₀ ≠ 0)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hQ : Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) = levelUnitNormal F ξ₀)
    {ϕ₀ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hhess : ∀ u v : EuclideanSpace ℝ (Fin (N - 1)),
      ⟪fderiv ℝ (gradient ϕ₀) 0 u, v⟫ =
        -(‖gradient F ξ₀‖)⁻¹ *
          ⟪levelHessian F ξ₀ (Q (appendCoord (N := N) u 0)),
            Q (appendCoord (N := N) v 0)⟫) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (gradient ϕ₀) 0).toLinearMap) =
      principalCurvatureCount F ξ₀ := by
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  have hnorm_ne : ‖gradient F ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  let ι : E' →ₗᵢ[ℝ] levelTangentSpace F ξ₀ :=
    { toFun := fun u ↦ ⟨Q (appendCoord (N := N) u 0), by
        rw [mem_levelTangentSpace_iff]
        have h1 : gradient F ξ₀ = ‖gradient F ξ₀‖ • levelUnitNormal F ξ₀ := by
          rw [levelUnitNormal_def, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
        rw [h1, real_inner_smul_left, ← hQ, Q.inner_map_map,
          inner_single_last_appendCoord_zero hN1, mul_zero]⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
        have hadd : appendCoord (N := N) (u₁ + u₂) 0 =
            appendCoord (N := N) u₁ 0 + appendCoord (N := N) u₂ 0 := by
          ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord, hi]; rfl
        simp [hadd, map_add]
      map_smul' := fun c u ↦ Subtype.ext <| by
        have hsmul : appendCoord (N := N) (c • u) 0 = c • appendCoord (N := N) u 0 := by
          ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord, hi]; rfl
        simp [hsmul, map_smul]
      norm_map' := fun u ↦ by
        change ‖Q (appendCoord (N := N) u 0)‖ = ‖u‖
        have hsq : ‖Q (appendCoord (N := N) u 0)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [Q.norm_map, ← real_inner_self_eq_norm_sq, inner_appendCoord_zero hN1,
            real_inner_self_eq_norm_sq]
        nlinarith [norm_nonneg u, norm_nonneg (Q (appendCoord (N := N) u 0))] }
  have hdim_eq : Module.finrank ℝ E' = Module.finrank ℝ (levelTangentSpace F ξ₀) := by
    rw [finrank_levelTangentSpace hgrad]; simp [E', finrank_euclideanSpace]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp ι.injective
  let ιe : E' ≃ₗ[ℝ] levelTangentSpace F ξ₀ :=
    LinearEquiv.ofBijective ι.toLinearMap ⟨ι.injective, hsurj⟩
  have hconj : ∀ u : E', ιe (fderiv ℝ (gradient ϕ₀) 0 u) = -(levelShapeOperator F ξ₀ (ιe u)) := by
    intro u; apply ext_inner_right ℝ; intro w; obtain ⟨v, rfl⟩ := ιe.surjective w
    have h1 : ⟪ιe (fderiv ℝ (gradient ϕ₀) 0 u), ιe v⟫ = ⟪fderiv ℝ (gradient ϕ₀) 0 u, v⟫ :=
      ι.inner_map_map _ _
    rw [h1, hhess u v, inner_neg_left, inner_levelShapeOperator_left]
    exact neg_mul (‖gradient F ξ₀‖⁻¹) _
  have hrange_eq :
      (LinearMap.range (fderiv ℝ (gradient ϕ₀) 0).toLinearMap).map ιe.toLinearMap =
        LinearMap.range (levelShapeOperator F ξ₀) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨-(ιe u), by rw [map_neg, ← hconj u]⟩
    · rintro ⟨z, rfl⟩; obtain ⟨u, rfl⟩ := ιe.surjective z
      exact ⟨-(fderiv ℝ (gradient ϕ₀) 0 u), ⟨-u, by simp⟩, by rw [map_neg, hconj u, neg_neg]⟩
  rw [principalCurvatureCount_def, ← hrange_eq, LinearEquiv.finrank_map_eq]

/-- Local parametric graph theorem around a regular point `ξ₀ ∈ F ⁻¹' {0}` (`2 ≤ N`).
Produces an orthogonal frame `Q` aligning the last coordinate with `levelUnitNormal F ξ₀`,
radii `r > 0`, `δ > 0`, uniform derivative bounds `0 < c₀ ≤ C₀`, and a smooth graph function
`ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℝ` solving `F (ξ₀ + Q (appendCoord y (ϕ y τ))) = τ`
locally uniquely, whose Hessian at `y = 0, τ = 0` matches `-levelShapeOperator F ξ₀` under
the canonical isometry `y ↦ Q (appendCoord y 0)`. -/
theorem exists_local_parametric_graph {N : ℕ} (hN : 2 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hF0 : F ξ₀ = 0) (hgrad : gradient F ξ₀ ≠ 0) :
    ∃ (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
      (r δ c₀ C₀ : ℝ) (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℝ),
      0 < r ∧ 0 < δ ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧
      Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) = levelUnitNormal F ξ₀ ∧
      ContDiffOn ℝ ∞ ϕ.uncurry (ball 0 r ×ˢ Ioo (-δ) δ) ∧
      ϕ 0 0 = 0 ∧
      gradient (fun y ↦ ϕ y 0) 0 = 0 ∧
      (∀ y ∈ ball 0 r, ∀ τ ∈ Ioo (-δ) δ,
        F (ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) = τ) ∧
      (∃ ε > 0, ∀ ξ ∈ ball ξ₀ ε, ∀ τ ∈ Ioo (-δ) δ,
        F ξ = τ →
          let y := dropLastCoord (Q.symm (ξ - ξ₀))
          y ∈ ball 0 r ∧ ξ = ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) ∧
      (∀ y ∈ ball 0 r, ∀ τ ∈ Ioo (-δ) δ,
        c₀ ≤ deriv (ϕ y) τ ∧ deriv (ϕ y) τ ≤ C₀) ∧
      (∀ u v : EuclideanSpace ℝ (Fin (N - 1)),
        ⟪fderiv ℝ (gradient (fun y ↦ ϕ y 0)) 0 u, v⟫ =
          -(‖gradient F ξ₀‖)⁻¹ *
            ⟪levelHessian F ξ₀ (Q (appendCoord (N := N) u 0)),
              Q (appendCoord (N := N) v 0)⟫) ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (gradient (fun y ↦ ϕ y 0)) 0).toLinearMap) =
        principalCurvatureCount F ξ₀ := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_single_last hN1 (norm_levelUnitNormal hgrad)
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  let G : E' × ℝ → ℝ := fun p ↦ F (ξ₀ + Q (appendCoord (N := N) p.1 p.2))
  let Φ : E' × ℝ → E' × ℝ := fun p ↦ (p.1, G p)
  obtain ⟨e, he_coe, he_src, _, he_symm0, he_symm_nhds, hϕ_hasFDeriv0⟩ :=
    exists_local_graph_homeomorph hN1 hF hF0 hgrad Q hQ
  let ϕ : E' → ℝ → ℝ := fun y τ ↦ (e.symm (y, τ)).2
  have hϕ_zero : ϕ 0 0 = 0 := by simp [ϕ, he_symm0]
  have hϕ_smooth_nhds : ∀ᶠ q in 𝓝 ((0 : E'), (0 : ℝ)),
      q ∈ e.target ∧ ContDiffAt ℝ ∞ ϕ.uncurry q :=
    he_symm_nhds.mono fun q ⟨hq, hcd⟩ ↦ ⟨hq, contDiffAt_snd.comp q hcd⟩
  have hderiv_ϕ_cont : ContinuousAt (fun q : E' × ℝ ↦ deriv (ϕ q.1) q.2) (0, 0) := by
    have hfd_cont : ContinuousAt (fderiv ℝ ϕ.uncurry) (0, 0) :=
      ((hϕ_smooth_nhds.self_of_nhds).2.fderiv_right (m := 1) (by simp)).continuousAt
    refine (hfd_cont.clm_apply (continuousAt_const (y := ((0 : E'), (1 : ℝ))))).congr ?_
    filter_upwards [hϕ_smooth_nhds] with q ⟨_, hcdq⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ (q.1, t)) ((0 : E'), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hcdq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2 h1).deriv.symm
  have hderiv_ϕ_zero : deriv (ϕ 0) 0 = ‖gradient F ξ₀‖⁻¹ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((0 : E'), t)) ((0 : E'), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) (0 : E')).prodMk (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (ϕ 0) ((‖gradient F ξ₀‖⁻¹ • ContinuousLinearMap.snd ℝ E' ℝ) (0, 1)) 0 :=
      hϕ_hasFDeriv0.comp_hasDerivAt (0 : ℝ) h1
    simpa using h2.deriv
  have hnorm_pos : 0 < ‖gradient F ξ₀‖ := norm_pos_iff.mpr hgrad
  let c₀ : ℝ := (2 * ‖gradient F ξ₀‖)⁻¹
  let C₀ : ℝ := 2 * ‖gradient F ξ₀‖⁻¹
  have hc₀_lt : c₀ < ‖gradient F ξ₀‖⁻¹ := inv_strictAnti₀ hnorm_pos (by linarith)
  have hlt_C₀ : ‖gradient F ξ₀‖⁻¹ < C₀ := by
    have : 0 < ‖gradient F ξ₀‖⁻¹ := inv_pos.mpr hnorm_pos; linarith
  have hall_nhds : ∀ᶠ q : E' × ℝ in 𝓝 (0, 0),
      q ∈ e.target ∧ ContDiffAt ℝ ∞ ϕ.uncurry q ∧
        (c₀ ≤ deriv (ϕ q.1) q.2 ∧ deriv (ϕ q.1) q.2 ≤ C₀) := by
    have hlo := hderiv_ϕ_cont.eventually
      (Ioi_mem_nhds (show c₀ < deriv (ϕ 0) 0 by rwa [hderiv_ϕ_zero]))
    have hhi := hderiv_ϕ_cont.eventually
      (Iio_mem_nhds (show deriv (ϕ 0) 0 < C₀ by rwa [hderiv_ϕ_zero]))
    filter_upwards [hϕ_smooth_nhds, hlo, hhi] with q ⟨h1, h2⟩ h3 h4
    exact ⟨h1, h2, h3.le, h4.le⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall_nhds
  obtain ⟨P, hP, P', hP', hPP'⟩ := hall_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP'
  have hbox_prop : ∀ y ∈ ball (0 : E') r, ∀ τ ∈ Ioo (-δ) δ,
      (y, τ) ∈ e.target ∧ ContDiffAt ℝ ∞ ϕ.uncurry (y, τ) ∧
        (c₀ ≤ deriv (ϕ y) τ ∧ deriv (ϕ y) τ ≤ C₀) := fun y hy τ hτ ↦
    hPP' (hr_sub hy) (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hτ))
  have hsol : ∀ y ∈ ball (0 : E') r, ∀ τ ∈ Ioo (-δ) δ,
      F (ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) = τ := fun y hy τ hτ ↦ by
    have hright : Φ (e.symm (y, τ)) = (y, τ) := by
      have h := e.right_inv (hbox_prop y hy τ hτ).1; rwa [he_coe] at h
    have hfst : (e.symm (y, τ)).1 = y := congrArg Prod.fst hright
    have hpair : e.symm (y, τ) = (y, ϕ y τ) := Prod.ext hfst rfl
    have h2 : G (e.symm (y, τ)) = τ := congrArg Prod.snd hright
    rwa [hpair] at h2
  have huniq : ∃ ε > 0, ∀ ξ ∈ ball ξ₀ ε, ∀ τ ∈ Ioo (-δ) δ, F ξ = τ →
      let y := dropLastCoord (Q.symm (ξ - ξ₀))
      y ∈ ball 0 r ∧ ξ = ξ₀ + Q (appendCoord (N := N) y (ϕ y τ)) := by
    let ψ : EuclideanSpace ℝ (Fin N) → E' × ℝ := fun ξ ↦
      (appendCoordEquiv hN1).symm (Q.symm (ξ - ξ₀))
    have hopen : IsOpen (ψ ⁻¹' (e.source ∩ (ball 0 r ×ˢ univ))) :=
      (e.open_source.inter (isOpen_ball.prod isOpen_univ)).preimage
        ((appendCoordEquiv hN1).symm.continuous.comp
          (Q.symm.continuous.comp (continuous_id.sub continuous_const)))
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen ξ₀ (by simp [ψ, he_src, hr_pos])
    refine ⟨ε, hε_pos, fun ξ hξ τ _ hFξ ↦ ?_⟩
    have hψξ := hε_sub hξ
    have hξ_eq : ξ = ξ₀ + Q (appendCoord (N := N) (ψ ξ).1 (ψ ξ).2) := by
      have h1 : appendCoord (N := N) (ψ ξ).1 (ψ ξ).2 = Q.symm (ξ - ξ₀) :=
        (appendCoordEquiv hN1).apply_symm_apply _
      rw [h1, Q.apply_symm_apply, add_sub_cancel]
    have hleft : e.symm (Φ (ψ ξ)) = ψ ξ := by have h := e.left_inv hψξ.1; rwa [he_coe] at h
    rw [show Φ (ψ ξ) = ((ψ ξ).1, τ) from Prod.ext rfl (by simp [Φ, G, ← hξ_eq, hFξ])] at hleft
    refine ⟨hψξ.2.1, ?_⟩
    change ξ = ξ₀ + Q (appendCoord (N := N) (ψ ξ).1 (ϕ (ψ ξ).1 τ))
    rwa [show ϕ (ψ ξ).1 τ = (ψ ξ).2 from congrArg Prod.snd hleft]
  have hϕ0_fd0 : HasFDerivAt (fun y : E' ↦ ϕ y 0) (0 : E' →L[ℝ] ℝ) (0 : E') := by
    have h2 := hϕ_hasFDeriv0.comp (0 : E') ((hasFDerivAt_id (𝕜 := ℝ) (0 : E')).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : E')))
    rwa [show (0 : E' →L[ℝ] ℝ) = (‖gradient F ξ₀‖⁻¹ • ContinuousLinearMap.snd ℝ E' ℝ).comp
        (ContinuousLinearMap.inl ℝ E' ℝ) from ContinuousLinearMap.ext fun _ ↦ by simp]
  have hgrad_ϕ0 : gradient (fun y ↦ ϕ y 0) 0 = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by rwa [map_zero])).gradient
  have hϕ0_smooth_nhds : ∀ᶠ y in 𝓝 (0 : E'), ContDiffAt ℝ ∞ (fun z ↦ ϕ z 0) y := by
    filter_upwards [ball_mem_nhds (0 : E') hr_pos] with y hy
    exact ContDiffAt.comp (g := ϕ.uncurry) (f := fun z : E' ↦ (z, (0 : ℝ))) y
      (hbox_prop y hy 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).2.1
      (contDiffAt_id.prodMk contDiffAt_const)
  have hF_zero_nhds : ∀ᶠ y in 𝓝 (0 : E'), F (ξ₀ + Q (appendCoord (N := N) y (ϕ y 0))) = 0 := by
    filter_upwards [ball_mem_nhds (0 : E') hr_pos] with y hy
    exact hsol y hy 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hhess_bridge := localGraph_hessian_eq hN1 hF hgrad Q hQ hϕ0_smooth_nhds hϕ_zero hϕ0_fd0
    hF_zero_nhds
  exact ⟨Q, r, δ, c₀, C₀, ϕ, hr_pos, hδ_pos, by positivity, (hc₀_lt.trans hlt_C₀).le, hQ,
    fun q hq ↦ (hbox_prop q.1 hq.1 q.2 hq.2).2.1.contDiffWithinAt, hϕ_zero, hgrad_ϕ0,
    hsol, huniq, fun y hy τ hτ ↦ (hbox_prop y hy τ hτ).2.2, hhess_bridge,
    localGraph_rank_eq hN1 hgrad Q hQ hhess_bridge⟩

end LocalGraph

/-! ### Section 3: Compact Tubular Normal-Flow Diffeomorphism -/

section NormalFlow

/-- Helper: directional derivative of `t ↦ F (w + t • levelUnitNormal F w)` is
`⟪gradient F (w + t • levelUnitNormal F w), levelUnitNormal F w⟫`. -/
private theorem hasDerivAt_normalRay {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) (w : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (w + s • levelUnitNormal F w))
      ⟪gradient F (w + t • levelUnitNormal F w), levelUnitNormal F w⟫ t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • levelUnitNormal F w) (levelUnitNormal F w) t := by
    simpa [one_smul] using (hasDerivAt_id t).smul_const (levelUnitNormal F w)
  have hF_fd := ((hF.differentiable (by simp)).differentiableAt
    (x := w + t • levelUnitNormal F w)).hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (w + s • levelUnitNormal F w))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (gradient F (w + t • levelUnitNormal F w))) (levelUnitNormal F w)) t :=
    hF_fd.comp_hasDerivAt t (h1.const_add w)
  rwa [InnerProductSpace.toDual_apply_apply] at hcomp

/-- Helper: smoothness of the implicitly defined normal-flow time `T(w, τ)` on `U × (-2ρ, 2ρ)`. -/
private theorem contDiffOn_normal_flow_time {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {U U0 : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hU0_open : IsOpen U0)
    (hν_cd : ContDiffOn ℝ ∞ (levelUnitNormal F) U0)
    {ρ r_t : ℝ} {T : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hT_spec : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ),
      w ∈ U0 ∧ T w τ ∈ Ioo (-r_t) r_t ∧
      F (w + T w τ • levelUnitNormal F w) = τ ∧
      0 < ⟪gradient F (w + T w τ • levelUnitNormal F w), levelUnitNormal F w⟫)
    (hT_uniq : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ), ∀ t ∈ Ioo (-r_t) r_t,
      F (w + t • levelUnitNormal F w) = τ → t = T w τ) :
    ContDiffOn ℝ ∞ T.uncurry (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let g : E × ℝ → ℝ := fun p ↦ F (p.1 + p.2 • levelUnitNormal F p.1)
  have hg_cd : ContDiffOn ℝ ∞ g (U0 ×ˢ univ) :=
    hF.contDiffOn.comp (contDiffOn_fst.add
      (contDiffOn_snd.smul (hν_cd.comp contDiffOn_fst fun _ h ↦ h.1))) (mapsTo_univ _ _)
  rw [(hU_open.prod isOpen_Ioo).contDiffOn_iff]
  rintro ⟨w, τ⟩ ⟨hw, hτ⟩
  set t₀ := T w τ
  obtain ⟨hwU0, ht₀, hgt₀, hdg_pos⟩ := hT_spec w hw τ hτ
  have hg_at : ContDiffAt ℝ ∞ g (w, t₀) :=
    hg_cd.contDiffAt ((hU0_open.prod isOpen_univ).mem_nhds ⟨hwU0, trivial⟩)
  let Ψ : E × ℝ → E × ℝ := fun p ↦ (p.1, g p)
  have hΨ_at : ContDiffAt ℝ ∞ Ψ (w, t₀) := contDiffAt_fst.prodMk hg_at
  let Dp := fderiv ℝ g (w, t₀)
  have hd1_ne : Dp (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (w, t)) ((0 : E), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ w).prodMk (hasDerivAt_id t₀)
    have h2 := (hg_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ h1
    rw [h2.unique (hasDerivAt_normalRay hF w t₀)]; exact hdg_pos.ne'
  let Lp := blockProdEquiv Dp hd1_ne
  have hΨ_fd : HasFDerivAt Ψ (Lp : (E × ℝ) →L[ℝ] (E × ℝ)) (w, t₀) := by
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := (w, t₀))).prodMk
      (hg_at.differentiableAt (by simp)).hasFDerivAt
    rwa [show (Lp : (E × ℝ) →L[ℝ] (E × ℝ)) = (ContinuousLinearMap.fst ℝ E ℝ).prod Dp from
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl]
  let e := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_fd (by simp)
  have he_coe : (e : E × ℝ → E × ℝ) = Ψ := hΨ_at.toOpenPartialHomeomorph_coe hΨ_fd (by simp)
  have hΨ_val : Ψ (w, t₀) = (w, τ) := Prod.ext rfl hgt₀
  have he_tgt : (w, τ) ∈ e.target := by
    have h := hΨ_at.image_mem_toOpenPartialHomeomorph_target hΨ_fd (by simp); rwa [hΨ_val] at h
  have he_symm_eq : e.symm (w, τ) = (w, t₀) := by
    have h := e.left_inv (hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_fd (by simp))
    rwa [he_coe, hΨ_val] at h
  have he_symm_cd : ContDiffAt ℝ ∞ e.symm (w, τ) :=
    e.contDiffAt_symm (f₀' := Lp) he_tgt (by simpa [he_coe, he_symm_eq] using hΨ_fd)
      (by simpa [he_coe, he_symm_eq] using hΨ_at)
  have heq_nhds : T.uncurry =ᶠ[𝓝 (w, τ)] fun q : E × ℝ ↦ (e.symm q).2 := by
    filter_upwards [(hU_open.prod isOpen_Ioo).mem_nhds ⟨hw, hτ⟩, e.open_target.mem_nhds he_tgt,
      (continuousAt_snd.comp he_symm_cd.continuousAt).eventually
        (isOpen_Ioo.mem_nhds (by simpa [he_symm_eq] using ht₀))] with q ⟨hqU, hqτ⟩ hqtgt hqioo
    have hright : Ψ (e.symm q) = q := by have h := e.right_inv hqtgt; rwa [he_coe] at h
    have hpair : e.symm q = (q.1, (e.symm q).2) :=
      Prod.ext (by simpa [Ψ] using congrArg Prod.fst hright) rfl
    have hsnd : g (q.1, (e.symm q).2) = q.2 := by rw [← hpair]; exact congrArg Prod.snd hright
    exact (hT_uniq q.1 hqU q.2 hqτ (e.symm q).2 hqioo hsnd).symm
  exact (contDiffAt_snd.comp (w, τ) he_symm_cd).congr_of_eventuallyEq heq_nhds

/-- Helper: finds a uniform radius `r_t > 0` and gradient lower bound `c_grad > 0` such that on
`thickening r_t M × [-r_t, r_t]`, both `‖∇F(w)‖ > c_grad` and `∂_t F(w + t ν(w)) > c_grad`. -/
private theorem exists_normal_flow_tube {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hM_ne : (F ⁻¹' {0}).Nonempty)
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0) :
    let U0 : Set (EuclideanSpace ℝ (Fin N)) := {w | gradient F w ≠ 0}
    ∃ (c_grad r_t : ℝ), 0 < c_grad ∧ 0 < r_t ∧ IsOpen U0 ∧
      ContDiffOn ℝ ∞ (levelUnitNormal F) U0 ∧
      ∀ w ∈ thickening r_t (F ⁻¹' {0}), ∀ t ∈ Icc (-r_t) r_t,
        w ∈ U0 ∧ c_grad < ‖gradient F w‖ ∧
        c_grad < ⟪gradient F (w + t • levelUnitNormal F w), levelUnitNormal F w⟫ := by
  intro U0
  let E := EuclideanSpace ℝ (Fin N)
  let M : Set E := F ⁻¹' {0}
  have hgrad_cd : ContDiff ℝ ∞ (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hF.fderiv_right (m := ∞) (by simp))
  have hU0_open : IsOpen U0 := isOpen_ne.preimage hgrad_cd.continuous
  have hnorm_cd : ContDiffOn ℝ ∞ (fun w : E ↦ ‖gradient F w‖) U0 :=
    fun w hw ↦ (hgrad_cd.contDiffAt.norm ℝ hw).contDiffWithinAt
  have hν_cd : ContDiffOn ℝ ∞ (levelUnitNormal F) U0 :=
    (hnorm_cd.inv fun _ hw ↦ norm_ne_zero_iff.mpr hw).smul hgrad_cd.contDiffOn
  obtain ⟨w_min, hw_min_M, hw_min_le⟩ :=
    hM_cpt.exists_isMinOn hM_ne hgrad_cd.continuous.norm.continuousOn
  let c_grad : ℝ := ‖gradient F w_min‖ / 2
  have hc_grad_pos : 0 < c_grad := half_pos (norm_pos_iff.mpr (hreg w_min hw_min_M))
  let dg : E × ℝ → ℝ := fun p ↦
    ⟪gradient F (p.1 + p.2 • levelUnitNormal F p.1), levelUnitNormal F p.1⟫
  have hν_fst : ContinuousOn (fun p : E × ℝ ↦ levelUnitNormal F p.1) (U0 ×ˢ univ) :=
    hν_cd.continuousOn.comp continuousOn_fst fun _ h ↦ h.1
  have hdg_cont : ContinuousOn dg (U0 ×ˢ univ) :=
    (hgrad_cd.continuous.comp_continuousOn
      (continuousOn_fst.add (continuousOn_snd.smul hν_fst))).inner hν_fst
  let W0 : Set (E × ℝ) := (U0 ×ˢ univ) ∩ {p | c_grad < ‖gradient F p.1‖ ∧ c_grad < dg p}
  have hW0_open : IsOpen W0 := by
    have h1 := hU0_open.prod (isOpen_univ (X := ℝ))
    have h2 : IsOpen ((U0 ×ˢ (univ : Set ℝ)) ∩ {p : E × ℝ | c_grad < ‖gradient F p.1‖}) :=
      h1.inter (isOpen_lt continuous_const (hgrad_cd.continuous.norm.comp continuous_fst))
    have h3 : IsOpen ((U0 ×ˢ (univ : Set ℝ)) ∩ {p : E × ℝ | c_grad < dg p}) :=
      hdg_cont.isOpen_inter_preimage h1 (isOpen_Ioi (a := c_grad))
    convert h2.inter h3 using 1; ext p; simp [W0, and_assoc, and_left_comm]
  have hM0_sub : M ×ˢ {(0 : ℝ)} ⊆ W0 := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩; rw [mem_singleton_iff] at ht; subst ht
    have hgt : c_grad < ‖gradient F w‖ := by
      have hle : ‖gradient F w_min‖ ≤ ‖gradient F w‖ := hw_min_le hw
      have hpos := norm_pos_iff.mpr (hreg w_min hw_min_M); dsimp [c_grad]; linarith
    refine ⟨⟨hreg w hw, trivial⟩, hgt, ?_⟩
    change c_grad < ⟪gradient F (w + (0 : ℝ) • levelUnitNormal F w), levelUnitNormal F w⟫
    rwa [zero_smul, add_zero, inner_gradient_levelUnitNormal]
  obtain ⟨δ_tube, hδ_pos, hδ_sub⟩ :=
    (hM_cpt.prod isCompact_singleton).exists_thickening_subset_open hW0_open hM0_sub
  refine ⟨c_grad, δ_tube / 2, hc_grad_pos, half_pos hδ_pos, hU0_open, hν_cd, fun w hw t ht ↦ ?_⟩
  have hmem : (w, t) ∈ W0 := hδ_sub <| by
    rw [Metric.mem_thickening_iff] at hw ⊢
    obtain ⟨w₀, hw₀, hd⟩ := hw
    refine ⟨(w₀, 0), ⟨hw₀, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hd.trans (by linarith), (abs_le.mpr ht).trans_lt (by linarith)⟩
  exact ⟨hmem.1.1, hmem.2.1, hmem.2.2⟩

/-- Existence of the smooth normal-flow time `T(w, τ)` on `U × (-2ρ, 2ρ)` for a nonempty compact
regular level hypersurface `M = F ⁻¹' {0}`. -/
private theorem exists_compact_normal_flow_time {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hM_ne : (F ⁻¹' {0}).Nonempty)
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (ρ c_grad : ℝ)
      (T : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ 0 < ρ ∧ 0 < c_grad ∧
      (∀ ξ ∈ U, c_grad ≤ ‖gradient F ξ‖) ∧
      ContDiffOn ℝ ∞ T.uncurry (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) ∧
      (∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ),
        F (w + T w τ • levelUnitNormal F w) = τ ∧
        c_grad < ⟪gradient F (w + T w τ • levelUnitNormal F w), levelUnitNormal F w⟫) ∧
      (∀ w ∈ F ⁻¹' {0}, T w 0 = 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  let M : Set E := F ⁻¹' {0}
  obtain ⟨c_grad, r_t, hc_grad_pos, hr_pos, hU0_open, hν_cd, htube⟩ :=
    exists_normal_flow_tube hF hM_cpt hM_ne hreg
  let g : E × ℝ → ℝ := fun p ↦ F (p.1 + p.2 • levelUnitNormal F p.1)
  let ρ : ℝ := c_grad * r_t / 8
  have hρ_pos : 0 < ρ := by positivity
  let U : Set E := thickening r_t M ∩ {w : E | |F w| < 2 * ρ}
  have hU_open : IsOpen U :=
    isOpen_thickening.inter (isOpen_lt hF.continuous.abs continuous_const)
  have hM_sub_U : M ⊆ U := fun w hw ↦
    ⟨self_subset_thickening hr_pos M hw, by simp [show F w = 0 from hw, hρ_pos]⟩
  have hU_grad : ∀ ξ ∈ U, c_grad ≤ ‖gradient F ξ‖ := fun ξ hξ ↦
    (htube ξ hξ.1 0 ⟨neg_nonpos.mpr hr_pos.le, hr_pos.le⟩).2.1.le
  have hg_mono : ∀ w ∈ U, StrictMonoOn (fun t : ℝ ↦ g (w, t)) (Icc (-r_t) r_t) := fun w hw ↦
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ ↦ (hasDerivAt_normalRay hF w t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hasDerivAt_normalRay hF w t).deriv]
        exact hc_grad_pos.trans (htube w hw.1 t (Ioo_subset_Icc_self ht)).2.2)
  have hT_exists : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ), ∃! t ∈ Ioo (-r_t) r_t, g (w, t) = τ := by
    intro w hw τ hτ
    have hg0 : g (w, 0) = F w := by simp [g]
    have hmv_pos : c_grad * r_t ≤ g (w, r_t) - F w := by
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ g (w, t)) hr_pos
        (fun t _ ↦ (hasDerivAt_normalRay hF w t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hasDerivAt_normalRay hF w t).differentiableAt.differentiableWithinAt)
      have hlt : c_grad < deriv (fun t : ℝ ↦ g (w, t)) c := by
        rw [(hasDerivAt_normalRay hF w c).deriv]
        exact (htube w hw.1 c ⟨by linarith [hc.1], hc.2.le⟩).2.2
      rw [hd, hg0, sub_zero, lt_div_iff₀ hr_pos] at hlt; linarith
    have hmv_neg : c_grad * r_t ≤ F w - g (w, -r_t) := by
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ g (w, t)) (by linarith : -r_t < 0)
        (fun t _ ↦ (hasDerivAt_normalRay hF w t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hasDerivAt_normalRay hF w t).differentiableAt.differentiableWithinAt)
      have hlt : c_grad < deriv (fun t : ℝ ↦ g (w, t)) c := by
        rw [(hasDerivAt_normalRay hF w c).deriv]
        exact (htube w hw.1 c ⟨hc.1.le, by linarith [hc.2]⟩).2.2
      rw [hd, hg0, sub_neg_eq_add, zero_add, lt_div_iff₀ hr_pos] at hlt; linarith
    have hFw : |F w| < 2 * ρ := hw.2
    have hcr_pos : 0 < c_grad * r_t := mul_pos hc_grad_pos hr_pos
    have hlo : g (w, -r_t) < τ := by
      have h1 := (abs_lt.mp hFw).2; have h2 := hτ.1; dsimp [ρ] at *; linarith
    have hhi : τ < g (w, r_t) := by
      have h1 := (abs_lt.mp hFw).1; have h2 := hτ.2; dsimp [ρ] at *; linarith
    obtain ⟨t, ht_icc, hgt⟩ := intermediate_value_Icc (by linarith : -r_t ≤ r_t)
      (fun t _ ↦ (hasDerivAt_normalRay hF w t).continuousAt.continuousWithinAt) ⟨hlo.le, hhi.le⟩
    have ht_ioo : t ∈ Ioo (-r_t) r_t :=
      ⟨lt_of_le_of_ne ht_icc.1 (by rintro rfl; linarith),
       lt_of_le_of_ne ht_icc.2 (by rintro rfl; linarith)⟩
    exact ⟨t, ⟨ht_ioo, hgt⟩, fun t' ⟨ht', hgt'⟩ ↦ (hg_mono w hw).injOn
      (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self ht_ioo) (hgt'.trans hgt.symm)⟩
  classical
  let T : E → ℝ → ℝ := fun w τ ↦
    if h : w ∈ U ∧ τ ∈ Ioo (-2 * ρ) (2 * ρ) then (hT_exists w h.1 τ h.2).choose else 0
  have hT_eq : ∀ w (hw : w ∈ U), ∀ τ (hτ : τ ∈ Ioo (-2 * ρ) (2 * ρ)),
      T w τ = (hT_exists w hw τ hτ).choose := fun w hw τ hτ ↦ by
    dsimp only [T]; split_ifs with h
    · rfl
    · exact absurd ⟨hw, hτ⟩ h
  have hT_spec : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ), T w τ ∈ Ioo (-r_t) r_t ∧ g (w, T w τ) = τ :=
    fun w hw τ hτ ↦ by rw [hT_eq w hw τ hτ]; exact (hT_exists w hw τ hτ).choose_spec.1
  have hT_uniq : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ), ∀ t ∈ Ioo (-r_t) r_t,
      g (w, t) = τ → t = T w τ := fun w hw τ hτ t ht hgt ↦ by
    rw [hT_eq w hw τ hτ]; exact (hT_exists w hw τ hτ).choose_spec.2 t ⟨ht, hgt⟩
  have hT_cd : ContDiffOn ℝ ∞ T.uncurry (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) :=
    contDiffOn_normal_flow_time hF hU_open hU0_open hν_cd (fun w hw τ hτ ↦
      have hp := htube w hw.1 (T w τ) (Ioo_subset_Icc_self (hT_spec w hw τ hτ).1)
      ⟨hp.1, (hT_spec w hw τ hτ).1, (hT_spec w hw τ hτ).2, hc_grad_pos.trans hp.2.2⟩) hT_uniq
  exact ⟨U, ρ, c_grad, T, hU_open, hM_sub_U, hρ_pos, hc_grad_pos, hU_grad, hT_cd, fun w hw τ hτ ↦
      ⟨(hT_spec w hw τ hτ).2,
        (htube w hw.1 (T w τ) (Ioo_subset_Icc_self (hT_spec w hw τ hτ).1)).2.2⟩,
    fun w hw ↦ (hT_uniq w (hM_sub_U hw) 0 ⟨by linarith, by linarith⟩ 0
      ⟨by linarith, hr_pos⟩ (by simpa [g] using hw)).symm⟩

/-- For a compact regular level hypersurface `M = F ⁻¹' {0}` of a smooth function `F`, there exist
an open neighborhood `U` of `M`, a uniform gradient lower bound `c_grad > 0` on `U`, a threshold
`ρ > 0`, uniform positive bounds `0 < c ≤ C`, and a smooth normal displacement `m : E → ℝ → ℝ`
on `U × (-2ρ, 2ρ)` such that `w + (τ * m w τ) • levelUnitNormal F w ∈ F ⁻¹' {τ}` with
`m w 0 = ‖gradient F w‖⁻¹`, `c ≤ m w τ ≤ C`, and `|deriv (m w) τ| ≤ C` on `M × [-ρ, ρ]`. -/
theorem exists_compact_normal_flow {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0}))
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (ρ c_grad c C : ℝ)
      (m : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ 0 < ρ ∧ 0 < c_grad ∧ 0 < c ∧ c ≤ C ∧
      (∀ ξ ∈ U, c_grad ≤ ‖gradient F ξ‖) ∧
      ContDiffOn ℝ ∞ m.uncurry (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) ∧
      (∀ w ∈ F ⁻¹' {0}, m w 0 = ‖gradient F w‖⁻¹) ∧
      (∀ w ∈ F ⁻¹' {0}, ∀ τ ∈ Icc (-ρ) ρ,
        F (w + (τ * m w τ) • levelUnitNormal F w) = τ ∧
        c ≤ m w τ ∧ m w τ ≤ C ∧ |deriv (m w) τ| ≤ C) := by
  let E := EuclideanSpace ℝ (Fin N)
  let M : Set E := F ⁻¹' {0}
  by_cases hM_empty : M = ∅
  · refine ⟨∅, 1, 1, 1, 1, fun _ _ ↦ 1, isOpen_empty, by simp [M, hM_empty],
      zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, fun _ h ↦ False.elim h,
      contDiffOn_const, fun w hw ↦ False.elim (by simp [M, hM_empty] at hw),
      fun w hw _ _ ↦ False.elim (by simp [M, hM_empty] at hw)⟩
  have hM_ne : M.Nonempty := Set.nonempty_iff_ne_empty.mpr hM_empty
  obtain ⟨U, ρ, c_grad, T, hU_open, hM_sub_U, hρ_pos, hc_grad_pos, hU_grad, hT_cd, hT_spec, hT0⟩ :=
    exists_compact_normal_flow_time hF hM_cpt hM_ne hreg
  let dT : E × ℝ → ℝ := fun q ↦ fderiv ℝ T.uncurry q (0, 1)
  have hdT_cd : ContDiffOn ℝ ∞ dT (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T.uncurry) (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
      rw [(hU_open.prod isOpen_Ioo).contDiffOn_iff]
      exact fun q hq ↦ (hT_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hq)).fderiv_right
        (m := ∞) (by simp)
    exact hfd_cd.clm_apply contDiffOn_const
  have hdT_inv : ∀ w ∈ U, ∀ τ ∈ Ioo (-2 * ρ) (2 * ρ),
      dT (w, τ) = (⟪gradient F (w + T w τ • levelUnitNormal F w), levelUnitNormal F w⟫)⁻¹ := by
    intro w hw τ hτ
    have hmem : (w, τ) ∈ U ×ˢ Ioo (-2 * ρ) (2 * ρ) := ⟨hw, hτ⟩
    have hcd := hT_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hmem)
    have hTw : HasDerivAt (T w) (dT (w, τ)) τ :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_const τ w).prodMk (hasDerivAt_id τ))
    have hcomp := (hasDerivAt_normalRay hF w (T w τ)).comp τ hTw
    have heq_id : (fun s : ℝ ↦ F (w + T w s • levelUnitNormal F w)) =ᶠ[𝓝 τ] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs; exact (hT_spec w hw s hs).1
    exact eq_inv_of_mul_eq_one_right (hcomp.unique ((hasDerivAt_id τ).congr_of_eventuallyEq heq_id))
  let m : E → ℝ → ℝ := fun w τ ↦ ∫ s in (0 : ℝ)..1, dT (w, s * τ)
  have hm_cd : ContDiffOn ℝ ∞ m.uncurry (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
    let Φ : (E × ℝ) → ℝ → ℝ := fun q s ↦ dT (q.1, s * q.2)
    have hΦ_cd : ContDiffOn ℝ ∞ Φ.uncurry ((U ×ˢ Ioo (-2 * ρ) (2 * ρ)) ×ˢ uIcc (0 : ℝ) 1) := by
      refine hdT_cd.comp ((contDiff_fst.contDiffOn.comp contDiffOn_fst (mapsTo_univ _ _)).prodMk
        (contDiffOn_snd.mul (contDiff_snd.contDiffOn.comp contDiffOn_fst (mapsTo_univ _ _)))) ?_
      rintro ⟨⟨w, τ⟩, s⟩ ⟨⟨hw, hτ⟩, hs⟩; rw [uIcc_of_le zero_le_one] at hs
      exact ⟨hw, by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos],
        by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos]⟩
    exact hΦ_cd.parametric_intervalIntegral (hU_open.prod isOpen_Ioo)
  have hm_zero : ∀ w ∈ M, m w 0 = ‖gradient F w‖⁻¹ := fun w hw ↦ by
    have hdT0 : dT (w, 0) = ‖gradient F w‖⁻¹ := by
      rw [hdT_inv w (hM_sub_U hw) 0 ⟨by linarith, by linarith⟩, hT0 w hw, zero_smul, add_zero,
        inner_gradient_levelUnitNormal]
    simp [m, hdT0]
  have hm_flow : ∀ w ∈ M, ∀ τ ∈ Icc (-ρ) ρ, F (w + (τ * m w τ) • levelUnitNormal F w) = τ := by
    intro w hw τ hτ
    have hτ_ioo : τ ∈ Ioo (-2 * ρ) (2 * ρ) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ T w (u * τ)) (τ * dT (w, s * τ)) s := by
      intro s hs; rw [uIcc_of_le zero_le_one] at hs
      have hsτ : s * τ ∈ Ioo (-2 * ρ) (2 * ρ) :=
        ⟨by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos],
         by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos]⟩
      have hmem : (w, s * τ) ∈ U ×ˢ Ioo (-2 * ρ) (2 * ρ) := ⟨hM_sub_U hw, hsτ⟩
      have hcd := hT_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hmem)
      have hmul_d : HasDerivAt (fun u : ℝ ↦ u * τ) τ s := by
        simpa using (hasDerivAt_id s).mul_const τ
      have h1 : HasDerivAt (fun u : ℝ ↦ (w, u * τ)) ((0 : E), τ) s :=
        (hasDerivAt_const s w).prodMk hmul_d
      have h2 := (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1
      have heval : fderiv ℝ T.uncurry (w, s * τ) ((0 : E), τ) = τ * dT (w, s * τ) := by
        rw [show ((0 : E), τ) = τ • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
      rwa [heval] at h2
    have hcont : ContinuousOn (fun s : ℝ ↦ τ * dT (w, s * τ)) (uIcc 0 1) :=
      continuousOn_const.mul (hdT_cd.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          exact ⟨hM_sub_U hw, by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos],
            by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos]⟩)
    have hftc : τ * m w τ = T w τ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hcont.intervalIntegrable
      rw [one_mul, zero_mul, hT0 w hw, sub_zero, intervalIntegral.integral_const_mul] at h; exact h
    rw [hftc]; exact (hT_spec w (hM_sub_U hw) τ hτ_ioo).1
  have hK_cpt : IsCompact (M ×ˢ Icc (-ρ) ρ) := hM_cpt.prod isCompact_Icc
  have hK_ne : (M ×ˢ Icc (-ρ) ρ).Nonempty := hM_ne.prod ⟨0, ⟨neg_nonpos.mpr hρ_pos.le, hρ_pos.le⟩⟩
  have hK_sub : M ×ˢ Icc (-ρ) ρ ⊆ U ×ˢ Ioo (-2 * ρ) (2 * ρ) := fun ⟨w, τ⟩ ⟨hw, hτ⟩ ↦
    ⟨hM_sub_U hw, by linarith [hτ.1], by linarith [hτ.2]⟩
  have hm_pos : ∀ p ∈ M ×ˢ Icc (-ρ) ρ, 0 < m.uncurry p := by
    rintro ⟨w, τ⟩ ⟨hw, hτ⟩
    have hcont_s : ContinuousOn (fun s : ℝ ↦ dT (w, s * τ)) (Icc 0 1) :=
      hdT_cd.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        fun s hs ↦ ⟨hM_sub_U hw, by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos],
          by nlinarith [hτ.1, hτ.2, hs.1, hs.2, hρ_pos]⟩
    obtain ⟨s0, hs0, hs0_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont_s
    have hs0τ : s0 * τ ∈ Ioo (-2 * ρ) (2 * ρ) :=
      ⟨by nlinarith [hτ.1, hτ.2, hs0.1, hs0.2, hρ_pos],
       by nlinarith [hτ.1, hτ.2, hs0.1, hs0.2, hρ_pos]⟩
    have hpos0 : 0 < dT (w, s0 * τ) := by
      rw [hdT_inv w (hM_sub_U hw) (s0 * τ) hs0τ]
      exact inv_pos.mpr (hc_grad_pos.trans (hT_spec w (hM_sub_U hw) (s0 * τ) hs0τ).2)
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      intervalIntegrable_const (hcont_s.intervalIntegrable_of_Icc zero_le_one) fun s hs ↦ hs0_min hs
    simpa [m] using hpos0.trans_le (by simpa using hint_le)
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hK_cpt.exists_isMinOn hK_ne (hm_cd.continuousOn.mono hK_sub)
  obtain ⟨p_max, _, hp_max_ge⟩ := hK_cpt.exists_isMaxOn hK_ne (hm_cd.continuousOn.mono hK_sub)
  let dm : E × ℝ → ℝ := fun q ↦ fderiv ℝ m.uncurry q (0, 1)
  have hdm_cont : ContinuousOn dm (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ m.uncurry) (U ×ˢ Ioo (-2 * ρ) (2 * ρ)) := by
      rw [(hU_open.prod isOpen_Ioo).contDiffOn_iff]
      exact fun q hq ↦ (hm_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hq)).fderiv_right
        (m := ∞) (by simp)
    exact (hfd_cd.clm_apply contDiffOn_const).continuousOn
  obtain ⟨p_dmax, _, hp_dmax_ge⟩ := hK_cpt.exists_isMaxOn hK_ne (hdm_cont.abs.mono hK_sub)
  refine ⟨U, ρ, c_grad, m.uncurry p_min, max (m.uncurry p_max) |dm p_dmax|, m,
    hU_open, hM_sub_U, hρ_pos, hc_grad_pos, hm_pos p_min hp_min,
    (hp_max_ge hp_min).trans (le_max_left _ _), hU_grad, hm_cd, hm_zero, fun w hw τ hτ ↦ ?_⟩
  have hmemK : (w, τ) ∈ M ×ˢ Icc (-ρ) ρ := ⟨hw, hτ⟩
  have hderiv_eq : deriv (m w) τ = dm (w, τ) := by
    have hcd := hm_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds (hK_sub hmemK))
    have hline : HasDerivAt (fun s : ℝ ↦ (w, s)) ((0 : E), (1 : ℝ)) τ :=
      (hasDerivAt_const τ w).prodMk (hasDerivAt_id τ)
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hline).deriv
  exact ⟨hm_flow w hw τ hτ, hp_min_le hmemK, (hp_max_ge hmemK).trans (le_max_left _ _),
    hderiv_eq ▸ (hp_dmax_ge hmemK).trans (le_max_right _ _)⟩

end NormalFlow

/-! ### Section 4: Nontrivial Curvature Witnesses (Unit Sphere and Coordinate Hyperplane) -/

section Witnesses

/-- Gradient of `F(ξ) = ‖ξ‖ ^ 2 - 1` on `EuclideanSpace ℝ (Fin N)` is `2 • ξ`. -/
theorem gradient_norm_sq_sub_one {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    gradient (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) ξ = (2 : ℝ) • ξ := by
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) ((2 : ℝ) • ξ)) ξ := by
    have hsub := ((hasFDerivAt_id (𝕜 := ℝ) ξ).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) ξ)).sub
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ξ)
    have hfn : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) =
        ((fun t : EuclideanSpace ℝ (Fin N) ↦ ⟪id t, id t⟫) - fun _ ↦ (1 : ℝ)) :=
      funext fun x ↦ congrArg (· - 1) (real_inner_self_eq_norm_sq x).symm
    rw [hfn]
    have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) ((2 : ℝ) • ξ) =
        fderivInnerCLM ℝ (ξ, ξ) ∘L (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) - 0 :=
      ContinuousLinearMap.ext fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]; ring
    rwa [hL]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Hessian of `F(ξ) = ‖ξ‖ ^ 2 - 1` is `2 • id`. -/
theorem levelHessian_norm_sq_sub_one {N : ℕ} (ξ v : EuclideanSpace ℝ (Fin N)) :
    levelHessian (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) ξ v = (2 : ℝ) • v := by
  have hgrad_eq : gradient (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) =
      (2 : ℝ) • (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
    funext gradient_norm_sq_sub_one
  rw [levelHessian_def, hgrad_eq, ((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul (2 : ℝ)).fderiv]; rfl

/-- Positive non-vacuity witness: on the unit sphere `M = {ξ | ‖ξ‖ ^ 2 - 1 = 0}`, every point has
`N - 1` nonzero principal curvatures, so `HasNonzeroPrincipalCurvatures F M (N - 1)` holds. -/
theorem unitSphere_hasNonzeroPrincipalCurvatures {N : ℕ} :
    HasNonzeroPrincipalCurvatures (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ‖ξ‖ ^ 2 - 1)
      ((fun ξ : EuclideanSpace ℝ (Fin N) ↦ ‖ξ‖ ^ 2 - 1) ⁻¹' {0}) (N - 1) := by
  intro ξ hξ
  have hnorm_sq : ‖ξ‖ ^ 2 = 1 := sub_eq_zero.mp hξ
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; exact zero_ne_one hnorm_sq
  have hgrad_ne : gradient (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) ξ ≠ 0 := by
    rw [gradient_norm_sq_sub_one]; exact smul_ne_zero two_ne_zero hξ_ne
  have hH : ∀ v, levelHessian (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 - 1) ξ v =
      (2 : ℝ) • v + (0 * ⟪(0 : EuclideanSpace ℝ (Fin N)), v⟫) • 0 := fun v ↦ by
    simp [levelHessian_norm_sq_sub_one]
  simp [principalCurvatureCount_of_rankOne_mem hgrad_ne hH (Submodule.zero_mem _)]

/-- Negative witness: on the coordinate hyperplane `{ξ | ξ ⟨0, _⟩ = 0}` (`2 ≤ N`), every point has
`0` nonzero principal curvatures. -/
theorem hyperplane_principalCurvatureCount_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    principalCurvatureCount (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩) ξ = 0 := by
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ x ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hgrad : ∀ x, gradient F x = e0 := fun x ↦ by
    have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) e0) x := by
      have hlin := (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)).hasFDerivAt (x := x)
      rwa [show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) e0 =
          EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N) from ContinuousLinearMap.ext fun v ↦
        by simp [InnerProductSpace.toDual_apply_apply, e0, EuclideanSpace.inner_single_left]]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hhess : levelHessian F ξ = 0 := by
    rw [levelHessian_def, show gradient F = fun _ ↦ e0 from funext hgrad]
    exact (hasFDerivAt_const (𝕜 := ℝ) e0 ξ).fderiv
  have hS : levelShapeOperator F ξ = 0 := by
    ext1 v; apply Subtype.ext; simp [coe_levelShapeOperator_apply, hhess]
  rw [principalCurvatureCount_def, hS]; simp

/-- Negative witness: the coordinate hyperplane (`2 ≤ N`) fails
`HasNonzeroPrincipalCurvatures F M 1`. -/
theorem hyperplane_not_hasNonzeroPrincipalCurvatures {N : ℕ} (hN : 2 ≤ N) :
    ¬ HasNonzeroPrincipalCurvatures (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩)
        ((fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩) ⁻¹' {0}) 1 := fun h ↦ by
  have h1 := h 0 rfl; rw [hyperplane_principalCurvatureCount_eq_zero hN 0] at h1; omega

end Witnesses

end EuclideanSpace
