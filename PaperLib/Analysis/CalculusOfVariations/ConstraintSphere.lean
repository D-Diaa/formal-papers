/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.GhoussoubMinimax
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Smooth Gnomonic Atlas and `C^1`-Finsler Structure on Hilbert Constraint Spheres

This module equips operator constraint spheres `{ u : H | ‖L u‖ = c }` in a real Hilbert space `H`
(for a bounded linear operator `L : H →L[ℝ] V` into a real inner product space `V` and `c > 0`)
with their induced complete metric structure, smooth (`C^∞`) gnomonic charts modeled on the
hyperplane `ConstraintModel L c`, canonical Palais `C^1`-Finsler manifold structure, and explicit
formulas for constrained dual Fréchet derivative norms on `ConstraintSphere L c` and
`ℝ × ConstraintSphere L c`.

## Main declarations

* `PaperLib.CalculusOfVariations.ConstraintTangent`,
  `PaperLib.CalculusOfVariations.ConstraintModel`,
  `PaperLib.CalculusOfVariations.ConstraintSphere`: tangent hyperplanes `ker (v ↦ ⟪L u₀, L v⟫)`,
  canonical model space, and Hilbert operator constraint spheres `{ u : H | ‖L u‖ = c }` with
  complete metric structure.
* `PaperLib.CalculusOfVariations.gnomonicChart`,
  `PaperLib.CalculusOfVariations.instChartedSpaceConstraintSphere`,
  `PaperLib.CalculusOfVariations.instIsManifoldConstraintSphere`: smooth gnomonic atlas and `C^∞`
  manifold structure on `ConstraintSphere L c`.
* `PaperLib.CalculusOfVariations.ConstraintSphere.val_contMDiff`,
  `PaperLib.CalculusOfVariations.ConstraintSphere.mdifferentiable_val`,
  `PaperLib.CalculusOfVariations.instC1FinslerManifoldConstraintSphere`: smooth ambient inclusion
  and canonical Palais `C^1`-Finsler manifold structure on `ConstraintSphere L c`.
* `PaperLib.CalculusOfVariations.contMDiff_comp_constraintSphere_val`,
  `PaperLib.CalculusOfVariations.contMDiff_real_prod_constraintSphere_val`,
  `PaperLib.CalculusOfVariations.dualDerivNorm_constraintSphere`,
  `PaperLib.CalculusOfVariations.dualDerivNorm_real_prod_constraintSphere`: `C^1` regularity and
  exact operator-norm formulas for constrained derivatives on `ConstraintSphere L c` and
  `ℝ × ConstraintSphere L c`.
* `PaperLib.CalculusOfVariations.exists_euclidean_circle_constraintSphere`: non-vacuity and
  constrained derivative sanity witness on the unit circle in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* R. S. Palais, *Lusternik–Schnirelmann theory on Banach manifolds*, Topology **5** (1966),
  115–132, §2.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts in
  Mathematics **107**, Cambridge University Press, 1993, Chapter 3 and Chapter 5.

## References

* R. S. Palais, *Lusternik–Schnirelmann theory on Banach manifolds*, Topology **5** (1966),
  115–132.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts in
  Mathematics **107**, Cambridge University Press, 1993, Chapter 3 and Chapter 5.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

universe w u'

public section

namespace PaperLib.CalculusOfVariations

/-! ### Tangent hyperplanes, model space, and complete metric structure -/

section ConstraintSphereBasic

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type u'} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Tangent hyperplane `ker (v ↦ ⟪L u₀, L v⟫)` to `{ u : H | ‖L u‖ = c }` at `u₀`. -/
@[expose]
noncomputable def ConstraintTangent (L : H →L[ℝ] V) (u₀ : H) : Submodule ℝ H :=
  ((innerSL ℝ (L u₀)).comp L).ker

theorem constraintTangent_def (L : H →L[ℝ] V) (u₀ : H) :
    ConstraintTangent L u₀ = ((innerSL ℝ (L u₀)).comp L).ker := rfl

@[simp, grind =]
theorem mem_constraintTangent_iff (L : H →L[ℝ] V) (u₀ v : H) :
    v ∈ ConstraintTangent L u₀ ↔ ⟪L u₀, L v⟫ = 0 := by
  simp [ConstraintTangent]

/-- Canonical model tangent space for `ConstraintSphere L c`. -/
noncomputable abbrev ConstraintModel (L : H →L[ℝ] V) (c : ℝ) : Type w :=
  ↥(ConstraintTangent L (@dite H (∃ e : H, ‖L e‖ = c) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)))

/-- Hilbert constraint sphere `{ u : H | ‖L u‖ = c }`, equipped with the induced metric from `H`,
smooth gnomonic atlas, and canonical `C^1`-Finsler structure. -/
@[ext]
structure ConstraintSphere (L : H →L[ℝ] V) (c : ℝ) where
  /-- Underlying vector in `H`. -/
  val : H
  /-- Constraint `‖L val‖ = c`. -/
  norm_eq : ‖L val‖ = c

/-- Induced metric space structure on `ConstraintSphere L c` inherited from `H`. -/
noncomputable instance instMetricSpaceConstraintSphere (L : H →L[ℝ] V) (c : ℝ) :
    MetricSpace (ConstraintSphere L c) :=
  MetricSpace.induced ConstraintSphere.val (fun _ _ h ↦ ConstraintSphere.ext h) inferInstance

@[simp, grind =]
theorem ConstraintSphere.dist_eq {L : H →L[ℝ] V} {c : ℝ} (x y : ConstraintSphere L c) :
    dist x y = ‖x.val - y.val‖ :=
  dist_eq_norm x.val y.val

/-- Completeness of `ConstraintSphere L c` when `H` is complete. -/
instance instCompleteSpaceConstraintSphere [CompleteSpace H] (L : H →L[ℝ] V) (c : ℝ) :
    CompleteSpace (ConstraintSphere L c) := by
  let S : Set H := {u : H | ‖L u‖ = c}
  have : CompleteSpace S := (isClosed_eq L.continuous.norm continuous_const).completeSpace_coe
  let e : ConstraintSphere L c ≃ᵢ S :=
    { toFun := fun x ↦ ⟨x.val, x.norm_eq⟩, invFun := fun y ↦ ⟨y.1, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by
        simp [ConstraintSphere.dist_eq, Subtype.dist_eq, dist_eq_norm] }
  exact e.symm.completeSpace_iff.mp this

end ConstraintSphereBasic

end PaperLib.CalculusOfVariations

end

public section

namespace PaperLib.CalculusOfVariations

/-! ### Smooth gnomonic atlas on `ConstraintSphere L c` -/

section GnomonicAtlas

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type u'} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def constraintBase (L : H →L[ℝ] V) (c : ℝ) : H :=
  @dite H (∃ e : H, ‖L e‖ = c) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma constraintBase_norm_eq {L : H →L[ℝ] V} {c : ℝ} (h : ∃ e : H, ‖L e‖ = c) :
    ‖L (constraintBase L c)‖ = c := by
  have he : ∃ e : H, ‖L e‖ = c := h
  change ‖L (@dite H (∃ e : H, ‖L e‖ = c) (Classical.propDecidable _)
    (fun h' ↦ h'.choose) (fun _ ↦ 0))‖ = c
  split
  next h' => exact h'.choose_spec
  next h' => exact (h' he).elim

private lemma constraintModel_hasOrthogonalProjection [CompleteSpace H] (L : H →L[ℝ] V) (c : ℝ) :
    (ConstraintTangent L (constraintBase L c)).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H _ _ _
    (ConstraintTangent L (constraintBase L c)) (ContinuousLinearMap.completeSpace_ker _)

private lemma isometry_constraintSphere_val (L : H →L[ℝ] V) (c : ℝ) :
    Isometry (ConstraintSphere.val (L := L) (c := c)) :=
  Isometry.of_dist_eq fun x y ↦ (ConstraintSphere.dist_eq x y).trans (dist_eq_norm x.val y.val).symm

private noncomputable def gnomonicInvRaw (L : H →L[ℝ] V) (c : ℝ) (u₀ w : H) : H :=
  (c / √⟪L (u₀ + w), L (u₀ + w)⟫) • (u₀ + w)

private lemma gnomonicInvRaw_eq (L : H →L[ℝ] V) (c : ℝ) (u₀ w : H) :
    gnomonicInvRaw L c u₀ w = (c / ‖L (u₀ + w)‖) • (u₀ + w) := by
  rw [gnomonicInvRaw, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def gnomonicToFunRaw (L : H →L[ℝ] V) (c : ℝ) (u₀ x : H) : H :=
  (c ^ 2 / ⟪L u₀, L x⟫) • x - u₀

private lemma gnomonic_norm_pos {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) {v : H} (hv : v ∈ ConstraintTangent L u₀) : 0 < ‖L (u₀ + v)‖ := by
  have h1 : c ^ 2 ≤ c * ‖L (u₀ + v)‖ := calc
    c ^ 2 = ⟪L u₀, L u₀⟫ + ⟪L u₀, L v⟫ := by
      rw [real_inner_self_eq_norm_sq, hu₀, (mem_constraintTangent_iff L u₀ v).mp hv, add_zero]
    _ = ⟪L u₀, L (u₀ + v)⟫ := by rw [L.map_add, inner_add_right]
    _ ≤ ‖L u₀‖ * ‖L (u₀ + v)‖ := real_inner_le_norm _ _
    _ = c * ‖L (u₀ + v)‖ := by rw [hu₀]
  nlinarith

private lemma gnomonicToFunRaw_mem {L : H →L[ℝ] V} {c : ℝ} {u₀ x : H}
    (hu₀ : ‖L u₀‖ = c) (hx : 0 < ⟪L u₀, L x⟫) :
    gnomonicToFunRaw L c u₀ x ∈ ConstraintTangent L u₀ := by
  rw [mem_constraintTangent_iff, gnomonicToFunRaw, L.map_sub, L.map_smul, inner_sub_right,
    inner_smul_right, div_mul_cancel₀ _ hx.ne', real_inner_self_eq_norm_sq, hu₀, sub_self]

private lemma gnomonicInvRaw_norm_eq {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) {v : H} (hv : v ∈ ConstraintTangent L u₀) :
    ‖L (gnomonicInvRaw L c u₀ v)‖ = c := by
  rw [gnomonicInvRaw_eq, L.map_smul, norm_smul, Real.norm_eq_abs]
  have hp := gnomonic_norm_pos hc hu₀ hv
  rw [abs_of_nonneg (div_nonneg hc.le hp.le), div_mul_cancel₀ _ hp.ne']

private lemma gnomonicInvRaw_inner_pos {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) {v : H} (hv : v ∈ ConstraintTangent L u₀) :
    0 < ⟪L u₀, L (gnomonicInvRaw L c u₀ v)⟫ := by
  rw [gnomonicInvRaw_eq, L.map_smul, inner_smul_right, L.map_add, inner_add_right,
    (mem_constraintTangent_iff L u₀ v).mp hv, add_zero, real_inner_self_eq_norm_sq, hu₀,
    ← L.map_add]
  exact mul_pos (div_pos hc (gnomonic_norm_pos hc hu₀ hv)) (sq_pos_of_pos hc)

private lemma contDiffOn_gnomonicInvRaw (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) :
    ContDiffOn ℝ ∞ (gnomonicInvRaw L c u₀) {w : H | ⟪L (u₀ + w), L (u₀ + w)⟫ ≠ 0} := by
  have haff : ContDiff ℝ ∞ (fun w : H ↦ u₀ + w) := contDiff_const.add contDiff_id
  have hinner : ContDiff ℝ ∞ (fun w : H ↦ ⟪L (u₀ + w), L (u₀ + w)⟫) :=
    (L.contDiff.comp haff).inner ℝ (L.contDiff.comp haff)
  exact (contDiff_const.contDiffOn.div (hinner.contDiffOn.sqrt fun _ hw ↦ hw) fun _ hw ↦
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hw))).smul
    haff.contDiffOn

private lemma contDiffOn_gnomonicToFunRaw (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) :
    ContDiffOn ℝ ∞ (gnomonicToFunRaw L c u₀) {x : H | ⟪L u₀, L x⟫ ≠ 0} :=
  ((contDiff_const.contDiffOn.div ((innerSL ℝ (L u₀)).comp L).contDiff.contDiffOn
    fun _ hx ↦ hx).smul contDiff_id.contDiffOn).sub contDiff_const.contDiffOn

section CompleteGnomonic

variable [CompleteSpace H]

private noncomputable def normalVec (L : H →L[ℝ] V) (u₀ : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ (L u₀)).comp L)

private lemma inner_normalVec (L : H →L[ℝ] V) (u₀ v : H) : ⟪normalVec L u₀, v⟫ = ⟪L u₀, L v⟫ :=
  InnerProductSpace.toDual_symm_apply

private lemma normalVec_ne_zero {L : H →L[ℝ] V} {u₀ : H} {c : ℝ} (hc : 0 < c)
    (hu₀ : ‖L u₀‖ = c) : normalVec L u₀ ≠ 0 := by
  intro h0; have hsq : ⟪L u₀, L u₀⟫ = 0 := by simpa [h0] using (inner_normalVec L u₀ u₀).symm
  rw [real_inner_self_eq_norm_sq, hu₀] at hsq; exact hc.ne' (sq_eq_zero_iff.mp hsq)

private noncomputable def gnomonicReflect (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) : H ≃ₗᵢ[ℝ] H :=
  Submodule.reflection (ℝ ∙ (‖normalVec L u₀‖⁻¹ • normalVec L u₀ -
    ‖normalVec L (constraintBase L c)‖⁻¹ • normalVec L (constraintBase L c)))ᗮ

private lemma gnomonicReflect_normal {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) (hb : ∃ e : H, ‖L e‖ = c) :
    gnomonicReflect L c u₀ (‖normalVec L u₀‖⁻¹ • normalVec L u₀) =
      ‖normalVec L (constraintBase L c)‖⁻¹ • normalVec L (constraintBase L c) :=
  Submodule.reflection_sub (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_norm,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalVec_ne_zero hc hu₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalVec_ne_zero hc (constraintBase_norm_eq hb)))])

private lemma gnomonicReflect_mem_iff {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) (hb : ∃ e : H, ‖L e‖ = c) (v : H) :
    gnomonicReflect L c u₀ v ∈ ConstraintTangent L (constraintBase L c) ↔
      v ∈ ConstraintTangent L u₀ := by
  rw [mem_constraintTangent_iff, mem_constraintTangent_iff, ← inner_normalVec, ← inner_normalVec]
  set ν₀ := ‖normalVec L u₀‖⁻¹ • normalVec L u₀
  set νb := ‖normalVec L (constraintBase L c)‖⁻¹ • normalVec L (constraintBase L c)
  have h1 : ⟪νb, gnomonicReflect L c u₀ v⟫ = ⟪ν₀, v⟫ := by
    change ⟪‖normalVec L (constraintBase L c)‖⁻¹ • normalVec L (constraintBase L c),
      gnomonicReflect L c u₀ v⟫ = _
    rw [← gnomonicReflect_normal hc hu₀ hb]; exact (gnomonicReflect L c u₀).inner_map_map _ _
  have h0 : ‖normalVec L u₀‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (normalVec_ne_zero hc hu₀))
  have hb0 : ‖normalVec L (constraintBase L c)‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (normalVec_ne_zero hc (constraintBase_norm_eq hb)))
  simp only [ν₀, νb, inner_smul_left] at h1
  constructor <;> intro h <;> simp_all

private lemma gnomonicReflect_symm_mem {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) (w : ConstraintModel L c) :
    (gnomonicReflect L c u₀).symm w.1 ∈ ConstraintTangent L u₀ := by
  have hm := gnomonicReflect_mem_iff hc hu₀ ⟨u₀, hu₀⟩ ((gnomonicReflect L c u₀).symm w.1)
  rw [LinearIsometryEquiv.apply_symm_apply] at hm; exact hm.mp w.2

private noncomputable def gnomonicProj (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) :
    H →L[ℝ] ConstraintModel L c :=
  have := constraintModel_hasOrthogonalProjection L c
  ((ConstraintTangent L (constraintBase L c)).orthogonalProjectionOnto).comp
    (gnomonicReflect L c u₀).toLinearIsometry.toContinuousLinearMap

private lemma coe_gnomonicProj_eq_self {L : H →L[ℝ] V} {c : ℝ} {u₀ z : H}
    (hz : gnomonicReflect L c u₀ z ∈ ConstraintTangent L (constraintBase L c)) :
    (gnomonicProj L c u₀ z : H) = gnomonicReflect L c u₀ z := by
  have := constraintModel_hasOrthogonalProjection L c
  change ((ConstraintTangent L (constraintBase L c)).starProjection
    (gnomonicReflect L c u₀ z) : H) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hz]

private noncomputable def tangentToConstraint (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) :
    ConstraintModel L c →L[ℝ] H :=
  (gnomonicReflect L c u₀).symm.toLinearIsometry.toContinuousLinearMap.comp (Submodule.subtypeL _)

private lemma tangentToConstraint_apply (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) (w : ConstraintModel L c) :
    tangentToConstraint L c u₀ w = (gnomonicReflect L c u₀).symm w.1 := rfl

private lemma norm_tangentToConstraint (L : H →L[ℝ] V) (c : ℝ) (u₀ : H) (w : ConstraintModel L c) :
    ‖tangentToConstraint L c u₀ w‖ = ‖w‖ := by
  rw [tangentToConstraint_apply, LinearIsometryEquiv.norm_map]; rfl

private lemma tangentToConstraint_mem {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) (w : ConstraintModel L c) :
    tangentToConstraint L c u₀ w ∈ ConstraintTangent L u₀ :=
  gnomonicReflect_symm_mem hc hu₀ w

omit [CompleteSpace H] in
private lemma gnomonicInv_domain_open (L : H →L[ℝ] V) (u₀ : H) :
    IsOpen {z : H | ⟪L (u₀ + z), L (u₀ + z)⟫ ≠ 0} :=
  isOpen_ne.preimage <| continuous_inner.comp
    ((L.continuous.comp (continuous_const.add continuous_id)).prodMk
      (L.continuous.comp (continuous_const.add continuous_id)))

private lemma gnomonicInv_domain_mem {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) (w : ConstraintModel L c) :
    ⟪L (u₀ + tangentToConstraint L c u₀ w), L (u₀ + tangentToConstraint L c u₀ w)⟫ ≠ 0 := by
  rw [real_inner_self_eq_norm_sq]
  exact pow_ne_zero 2 (gnomonic_norm_pos hc hu₀ (tangentToConstraint_mem hc hu₀ w)).ne'

private noncomputable def gnomonicInvVal (L : H →L[ℝ] V) (c : ℝ) (u₀ : H)
    (w : ConstraintModel L c) : H :=
  gnomonicInvRaw L c u₀ (tangentToConstraint L c u₀ w)

private lemma contDiff_gnomonicInvVal {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) : ContDiff ℝ ∞ (gnomonicInvVal L c u₀) :=
  contDiff_iff_contDiffAt.mpr fun w ↦
    ((contDiffOn_gnomonicInvRaw L c u₀).contDiffAt
      ((gnomonicInv_domain_open L u₀).mem_nhds
        (gnomonicInv_domain_mem hc hu₀ w))).comp w
      (tangentToConstraint L c u₀).contDiff.contDiffAt

/-- Smooth gnomonic chart on `ConstraintSphere L c` centered at `u₀`. -/
noncomputable def gnomonicChart {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    (u₀ : ConstraintSphere L c) :
    OpenPartialHomeomorph (ConstraintSphere L c) (ConstraintModel L c) :=
  let hc : 0 < c := Fact.out
  let toF : ConstraintSphere L c → ConstraintModel L c :=
    fun x ↦ gnomonicProj L c u₀.val (gnomonicToFunRaw L c u₀.val x.val)
  let invF : ConstraintModel L c → ConstraintSphere L c := fun w ↦
    ⟨gnomonicInvVal L c u₀.val w,
      gnomonicInvRaw_norm_eq hc u₀.norm_eq (tangentToConstraint_mem hc u₀.norm_eq w)⟩
  let hval : Continuous (ConstraintSphere.val (L := L) (c := c)) :=
    (isometry_constraintSphere_val L c).continuous
  { toFun := toF
    invFun := invF
    source := {x | 0 < ⟪L u₀.val, L x.val⟫}
    target := univ
    map_source' := fun _ _ ↦ trivial
    map_target' := fun w _ ↦ gnomonicInvRaw_inner_pos hc u₀.norm_eq
      (tangentToConstraint_mem hc u₀.norm_eq w)
    left_inv' := fun x hx ↦ by
      have hx' : 0 < ⟪L u₀.val, L x.val⟫ := hx
      have hm := (gnomonicReflect_mem_iff hc u₀.norm_eq ⟨u₀.val, u₀.norm_eq⟩
        (gnomonicToFunRaw L c u₀.val x.val)).mpr (gnomonicToFunRaw_mem u₀.norm_eq hx')
      have hproj : (toF x : H) =
          gnomonicReflect L c u₀.val (gnomonicToFunRaw L c u₀.val x.val) :=
        coe_gnomonicProj_eq_self hm
      ext1; change gnomonicInvRaw L c u₀.val ((gnomonicReflect L c u₀.val).symm (toF x : H)) = _
      rw [hproj, LinearIsometryEquiv.symm_apply_apply]
      have hsum : u₀.val + gnomonicToFunRaw L c u₀.val x.val =
          (c ^ 2 / ⟪L u₀.val, L x.val⟫) • x.val := by simp [gnomonicToFunRaw]
      rw [gnomonicInvRaw_eq, hsum, L.map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (sq_pos_of_pos hc) hx'), x.norm_eq, smul_smul,
        show c / (c ^ 2 / ⟪L u₀.val, L x.val⟫ * c) * (c ^ 2 / ⟪L u₀.val, L x.val⟫) = 1 by
          field_simp [hc.ne', hx'.ne'], one_smul]
    right_inv' := fun w _ ↦ by
      have hw := tangentToConstraint_mem hc u₀.norm_eq w
      have hp := gnomonic_norm_pos hc u₀.norm_eq hw
      have hraw : gnomonicToFunRaw L c u₀.val (gnomonicInvVal L c u₀.val w) =
          tangentToConstraint L c u₀.val w := by
        rw [gnomonicInvVal, gnomonicToFunRaw, gnomonicInvRaw_eq, L.map_smul, inner_smul_right,
          L.map_add, inner_add_right, (mem_constraintTangent_iff L u₀.val _).mp hw, add_zero,
          real_inner_self_eq_norm_sq, u₀.norm_eq, ← L.map_add, smul_smul,
          show c ^ 2 / (c / ‖L (u₀.val + tangentToConstraint L c u₀.val w)‖ * c ^ 2) *
            (c / ‖L (u₀.val + tangentToConstraint L c u₀.val w)‖) = 1 by
            field_simp [hc.ne', hp.ne'], one_smul, add_sub_cancel_left]
      apply Subtype.ext
      change (gnomonicProj L c u₀.val (gnomonicToFunRaw L c u₀.val (gnomonicInvVal L c u₀.val w)) :
        H) = w.1
      have hw2 : gnomonicReflect L c u₀.val (tangentToConstraint L c u₀.val w) ∈
          ConstraintTangent L (constraintBase L c) := by
        rw [tangentToConstraint_apply, LinearIsometryEquiv.apply_symm_apply]
        exact w.2
      rw [hraw, coe_gnomonicProj_eq_self hw2, tangentToConstraint_apply,
        LinearIsometryEquiv.apply_symm_apply]
    open_source := isOpen_lt continuous_const (((innerSL ℝ (L u₀.val)).comp L).continuous.comp hval)
    open_target := isOpen_univ
    continuousOn_toFun := (gnomonicProj L c u₀.val).continuous.comp_continuousOn <|
      (contDiffOn_gnomonicToFunRaw L c u₀.val).continuousOn.comp hval.continuousOn
        fun _ hx ↦ (hx.ne' : ⟪L u₀.val, L _⟫ ≠ 0)
    continuousOn_invFun := by
      have hc_val : Continuous (fun w : ConstraintModel L c ↦ (invF w).val) :=
        (contDiff_gnomonicInvVal hc u₀.norm_eq).continuous
      exact ((isometry_constraintSphere_val L c).isEmbedding.continuous_iff.mpr
        hc_val).continuousOn }

/-- Smooth `ChartedSpace` instance on `ConstraintSphere L c` using gnomonic charts. -/
noncomputable instance instChartedSpaceConstraintSphere {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)] :
    ChartedSpace (ConstraintModel L c) (ConstraintSphere L c) where
  atlas := range (gnomonicChart (L := L) (c := c))
  chartAt u₀ := gnomonicChart u₀
  mem_chart_source u₀ := by
    change 0 < ⟪L u₀.val, L u₀.val⟫; rw [real_inner_self_eq_norm_sq, u₀.norm_eq]
    exact sq_pos_of_pos Fact.out
  chart_mem_atlas u₀ := mem_range_self u₀

/-- The chart at `u₀` on `ConstraintSphere L c` equals `gnomonicChart u₀`. -/
theorem gnomonicChart_eq {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)] (u₀ : ConstraintSphere L c) :
    gnomonicChart u₀ = chartAt (ConstraintModel L c) u₀ := by rfl

/-- `ConstraintSphere L c` is a smooth (`∞`) manifold modeled on `ConstraintModel L c`. -/
noncomputable instance instIsManifoldConstraintSphere {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)] :
    IsManifold 𝓘(ℝ, ConstraintModel L c) ∞ (ConstraintSphere L c) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨u₀, rfl⟩ ⟨u₁, rfl⟩ w ⟨hw_src, _⟩
  let hc : 0 < c := Fact.out
  have hw_pos : 0 < ⟪L u₁.val, L (gnomonicInvVal L c u₀.val w)⟫ := hw_src.2
  have hopen₁ : IsOpen {x : H | ⟪L u₁.val, L x⟫ ≠ 0} :=
    isOpen_ne.preimage ((innerSL ℝ (L u₁.val)).comp L).continuous
  have hfwd : ContDiffAt ℝ ∞
      (gnomonicProj L c u₁.val ∘ gnomonicToFunRaw L c u₁.val) (gnomonicInvVal L c u₀.val w) :=
    (gnomonicProj L c u₁.val).contDiff.contDiffAt.comp _
      ((contDiffOn_gnomonicToFunRaw L c u₁.val).contDiffAt (hopen₁.mem_nhds hw_pos.ne'))
  exact (hfwd.comp w (contDiff_gnomonicInvVal hc u₀.norm_eq).contDiffAt).contDiffWithinAt

/-! ### Smooth ambient inclusion, `C^1`-Finsler structure, and constrained derivative norms -/

private lemma gnomonicChart_self {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    (u₀ : ConstraintSphere L c) : gnomonicChart u₀ u₀ = 0 := by
  have hc : 0 < c := Fact.out
  change gnomonicProj L c u₀.val ((c ^ 2 / ⟪L u₀.val, L u₀.val⟫) • u₀.val - u₀.val) = 0
  rw [real_inner_self_eq_norm_sq, u₀.norm_eq, div_self (sq_pos_of_pos hc).ne', one_smul, sub_self,
    map_zero]

private lemma extChartAt_constraintSphere_self {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    (u₀ : ConstraintSphere L c) : extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ u₀ = 0 :=
  gnomonicChart_self u₀

private lemma val_eq_gnomonicInvVal_extChartAt {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {u₀ x : ConstraintSphere L c} (hx : x ∈ (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀).source) :
    x.val = gnomonicInvVal L c u₀.val (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ x) := by
  have hx' : x ∈ (gnomonicChart u₀).source := by rwa [extChartAt_source] at hx
  have hleft : (gnomonicChart u₀).symm (gnomonicChart u₀ x) = x := (gnomonicChart u₀).left_inv hx'
  exact (congrArg ConstraintSphere.val hleft).symm

/-- Smoothness (`C^∞`) of the ambient inclusion
`ConstraintSphere.val : ConstraintSphere L c → H`. -/
theorem ConstraintSphere.val_contMDiff {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)] :
    ContMDiff 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, H) ∞ (ConstraintSphere.val (L := L) (c := c)) := by
  intro u₀
  have hc : 0 < c := Fact.out
  have hev : ConstraintSphere.val =ᶠ[𝓝 u₀]
      gnomonicInvVal L c u₀.val ∘ extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ConstraintModel L c)) u₀] with x hx
    exact val_eq_gnomonicInvVal_extChartAt hx
  exact ((contDiff_gnomonicInvVal hc u₀.norm_eq).contMDiff.contMDiffAt.comp u₀
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, ConstraintModel L c)))).congr_of_eventuallyEq hev

/-- Manifold differentiability of `ConstraintSphere.val : ConstraintSphere L c → H`. -/
theorem ConstraintSphere.mdifferentiable_val {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)] :
    MDifferentiable 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, H) (ConstraintSphere.val (L := L) (c := c)) :=
  ConstraintSphere.val_contMDiff.mdifferentiable (by simp)

private lemma hasFDerivAt_gnomonicInvVal_zero {L : H →L[ℝ] V} {c : ℝ} (hc : 0 < c) {u₀ : H}
    (hu₀ : ‖L u₀‖ = c) :
    HasFDerivAt (gnomonicInvVal L c u₀) (tangentToConstraint L c u₀) 0 := by
  have hraw : HasFDerivWithinAt (gnomonicInvRaw L c u₀) (ContinuousLinearMap.id ℝ H)
      (ConstraintTangent L u₀ : Set H) 0 := by
    have hid : HasFDerivAt (fun v : H ↦ u₀ + v) (ContinuousLinearMap.id ℝ H) 0 := by
      have h0 : HasFDerivAt (fun _ : H ↦ u₀) (0 : H →L[ℝ] H) 0 :=
        hasFDerivAt_const (𝕜 := ℝ) u₀ (0 : H)
      have h1 : HasFDerivAt (fun v : H ↦ v) (ContinuousLinearMap.id ℝ H) 0 := hasFDerivAt_id (0 : H)
      have hadd : HasFDerivAt (fun v : H ↦ u₀ + v)
          ((0 : H →L[ℝ] H) + ContinuousLinearMap.id ℝ H) 0 := h0.add h1
      simpa only [zero_add] using hadd
    have hg : HasFDerivAt (fun v : H ↦ L (u₀ + v)) L 0 := by
      have hcL : HasFDerivAt (fun v : H ↦ L (u₀ + v))
          (L.comp (ContinuousLinearMap.id ℝ H)) 0 := L.hasFDerivAt.comp (0 : H) hid
      simpa only [ContinuousLinearMap.comp_id] using hcL
    have hg0 : L (u₀ + (0 : H)) = L u₀ := by simp
    have hq : HasFDerivAt (fun v : H ↦ ⟪L (u₀ + v), L (u₀ + v)⟫)
        ((2 : ℝ) • (innerSL ℝ (L u₀)).comp L) 0 := by
      refine (hg.inner ℝ hg).congr_fderiv ?_
      ext v
      simp [fderivInnerCLM, real_inner_comm (L u₀) (L v), two_smul]
    have hq0 : ⟪L (u₀ + (0 : H)), L (u₀ + (0 : H))⟫ = c ^ 2 := by
      rw [hg0, real_inner_self_eq_norm_sq, hu₀]
    have hsqrt : HasFDerivAt (fun v : H ↦ √⟪L (u₀ + v), L (u₀ + v)⟫)
        ((1 / (2 * c)) • ((2 : ℝ) • (innerSL ℝ (L u₀)).comp L)) 0 := by
      simpa only [hq0, Real.sqrt_sq hc.le] using hq.sqrt (by rw [hq0]; exact pow_ne_zero 2 hc.ne')
    have hsqrt0 : √⟪L (u₀ + (0 : H)), L (u₀ + (0 : H))⟫ = c := by rw [hq0, Real.sqrt_sq hc.le]
    have hinv : HasFDerivAt (fun v : H ↦ (√⟪L (u₀ + v), L (u₀ + v)⟫)⁻¹)
        (-(c ^ 2)⁻¹ • ((1 / (2 * c)) • ((2 : ℝ) • (innerSL ℝ (L u₀)).comp L))) 0 := by
      have h1 := (hasDerivAt_inv (by rw [hsqrt0]; exact hc.ne')).comp_hasFDerivAt (0 : H) hsqrt
      change HasFDerivAt (fun v : H ↦ (√⟪L (u₀ + v), L (u₀ + v)⟫)⁻¹)
        ((-(√⟪L (u₀ + (0 : H)), L (u₀ + (0 : H))⟫ ^ 2)⁻¹) •
          ((1 / (2 * c)) • ((2 : ℝ) • (innerSL ℝ (L u₀)).comp L))) 0 at h1
      simpa only [hsqrt0] using h1
    have hscale : HasFDerivAt (fun v : H ↦ c / √⟪L (u₀ + v), L (u₀ + v)⟫)
        (c • (-(c ^ 2)⁻¹ • ((1 / (2 * c)) • ((2 : ℝ) • (innerSL ℝ (L u₀)).comp L)))) 0 := by
      simpa only [div_eq_mul_inv] using hinv.const_mul c
    have hsmul := (hscale.smul hid).hasFDerivWithinAt (s := (ConstraintTangent L u₀ : Set H))
    rw [hasFDerivWithinAt_iff_isLittleO] at hsmul ⊢
    refine hsmul.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv0 : ⟪L u₀, L v⟫ = 0 := (mem_constraintTangent_iff L u₀ v).mp hv
      simp [gnomonicInvRaw, hu₀, Real.sqrt_sq hc.le, div_self hc.ne', hv0]
    · exact Eventually.of_forall fun _ ↦ rfl
  have hJ : HasFDerivWithinAt (tangentToConstraint L c u₀) (tangentToConstraint L c u₀) univ 0 :=
    (tangentToConstraint L c u₀).hasFDerivAt.hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (gnomonicInvRaw L c u₀ ∘ tangentToConstraint L c u₀)
      ((ContinuousLinearMap.id ℝ H).comp (tangentToConstraint L c u₀)) univ 0 := by
    have hraw0 : HasFDerivWithinAt (gnomonicInvRaw L c u₀) (ContinuousLinearMap.id ℝ H)
        (ConstraintTangent L u₀ : Set H) ((tangentToConstraint L c u₀) 0) := by
      simpa only [map_zero] using hraw
    exact hraw0.comp 0 hJ (fun w _ ↦ tangentToConstraint_mem hc hu₀ w)
  rw [ContinuousLinearMap.id_comp] at hcomp
  exact hcomp.hasFDerivAt univ_mem

private lemma mvfderiv_comp_normed {M : Type*} [TopologicalSpace M] {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ChartedSpace E₀ M]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {f : M → E₁} {x : M}
    (hg : DifferentiableAt ℝ g (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) f x) :
    mvfderiv 𝓘(ℝ, E₀) (g ∘ f) x = (fderiv ℝ g (f x)).comp (mvfderiv 𝓘(ℝ, E₀) f x) := by
  rw [mvfderiv_comp x hg.mdifferentiableAt hf, mvfderiv_eq_fderiv]; rfl

private lemma mvfderiv_val_eq_comp_extChartAt {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {u₀ x : ConstraintSphere L c} (hx : x ∈ (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀).source) :
    mvfderiv 𝓘(ℝ, ConstraintModel L c) ConstraintSphere.val x =
      (fderiv ℝ (gnomonicInvVal L c u₀.val) (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ x)).comp
        (mvfderiv 𝓘(ℝ, ConstraintModel L c) (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) x) := by
  have hc : 0 < c := Fact.out
  have hev : ConstraintSphere.val =ᶠ[𝓝 x]
      gnomonicInvVal L c u₀.val ∘ extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ConstraintModel L c)) u₀).mem_nhds hx]
      with z hz
    exact val_eq_gnomonicInvVal_extChartAt hz
  have hdiffΨ : DifferentiableAt ℝ (gnomonicInvVal L c u₀.val)
      (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀ x) :=
    (contDiff_gnomonicInvVal hc u₀.norm_eq).differentiable (by simp) _
  have hdiffe : MDifferentiableAt 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, ConstraintModel L c)
      (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) x :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  have hcomp_md := hdiffΨ.mdifferentiableAt.hasMFDerivAt.comp x hdiffe.hasMFDerivAt
  have hval_md := hcomp_md.congr_of_eventuallyEq_abuse hev
  rw [← mvfderiv_comp_normed hdiffΨ hdiffe]
  ext v
  change (NormedSpace.fromTangentSpace x.val)
      ((mfderiv 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, H) ConstraintSphere.val x) v) =
    (NormedSpace.fromTangentSpace
        ((gnomonicInvVal L c u₀.val ∘ extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) x))
      ((mfderiv 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, H)
        (gnomonicInvVal L c u₀.val ∘ extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) x) v)
  rw [hval_md.mfderiv, hcomp_md.mfderiv]
  have hval : x.val = (gnomonicInvVal L c u₀.val ∘ extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) x :=
    val_eq_gnomonicInvVal_extChartAt hx
  have h1 : ∀ (a b : H), a = b → ∀ (w : TangentSpace 𝓘(ℝ, H) a),
      NormedSpace.fromTangentSpace a w =
        NormedSpace.fromTangentSpace b (tangentSpaceCast 𝓘(ℝ, H) a b w) := by
    rintro a _ rfl w; rfl
  exact h1 _ _ hval.symm _

private lemma mvfderiv_val_self {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    (u₀ : ConstraintSphere L c) :
    mvfderiv 𝓘(ℝ, ConstraintModel L c) ConstraintSphere.val u₀ =
      (tangentToConstraint L c u₀.val).comp
        (tangentSpaceCastModel 𝓘(ℝ, ConstraintModel L c) u₀).toContinuousLinearMap := by
  have hc : 0 < c := Fact.out
  rw [mvfderiv_val_eq_comp_extChartAt (mem_extChartAt_source u₀),
    extChartAt_constraintSphere_self u₀, (hasFDerivAt_gnomonicInvVal_zero hc u₀.norm_eq).fderiv]
  ext v; change tangentToConstraint L c u₀.val ((NormedSpace.fromTangentSpace _)
    (mfderiv 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, ConstraintModel L c)
      (extChartAt 𝓘(ℝ, ConstraintModel L c) u₀) u₀ v)) = _
  rw [mfderiv_extChartAt_self]; rfl

/-- Canonical Palais `C^1`-Finsler manifold structure on `ConstraintSphere L c`, with tangent norm
induced by the ambient Hilbert norm via `ConstraintSphere.val`. -/
noncomputable instance instC1FinslerManifoldConstraintSphere {L : H →L[ℝ] V} {c : ℝ}
    [Fact (0 < c)] : C1FinslerManifold 𝓘(ℝ, ConstraintModel L c) (ConstraintSphere L c) where
  tangentNorm x v := ‖mvfderiv 𝓘(ℝ, ConstraintModel L c) ConstraintSphere.val x v‖
  tangentNorm_nonneg _ _ := norm_nonneg _
  tangentNorm_smul _ a v := by rw [map_smul, norm_smul, Real.norm_eq_abs]
  tangentNorm_add_le _ v w := by rw [map_add]; exact norm_add_le _ _
  eq_zero_of_tangentNorm_eq_zero x v hv := by
    rw [mvfderiv_val_self x, ContinuousLinearMap.comp_apply, norm_tangentToConstraint] at hv
    exact (tangentSpaceCastModel 𝓘(ℝ, ConstraintModel L c) x).injective (norm_eq_zero.mp hv)
  eventually_extChartAt_compat u₀ {k} hk := by
    have hc : 0 < c := Fact.out
    have hkinv_lt : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
    set ε : ℝ := min (1 / 2) (min (k - 1) (1 - k⁻¹))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (sub_pos.mpr hk) (sub_pos.mpr hkinv_lt))
    have hε_k1 : 1 + ε ≤ k := by
      linarith [min_le_right (1 / 2) (min (k - 1) (1 - k⁻¹)),
        min_le_left (k - 1) (1 - k⁻¹)]
    have hε_k2 : k⁻¹ ≤ 1 - ε := by
      linarith [min_le_right (1 / 2) (min (k - 1) (1 - k⁻¹)),
        min_le_right (k - 1) (1 - k⁻¹)]
    set Ψ := gnomonicInvVal L c u₀.val
    set J₀ := tangentToConstraint L c u₀.val
    have hΨ_smooth : ContDiff ℝ ∞ Ψ := contDiff_gnomonicInvVal hc u₀.norm_eq
    have hR_smooth : ContDiff ℝ ∞ (fun w ↦ Ψ w - J₀ w) := hΨ_smooth.sub J₀.contDiff
    have hR_fderiv (w : ConstraintModel L c) :
        fderiv ℝ (fun z ↦ Ψ z - J₀ z) w = fderiv ℝ Ψ w - J₀ :=
      ((hΨ_smooth.differentiable (by simp) w).hasFDerivAt.sub J₀.hasFDerivAt).fderiv
    have hR_zero : fderiv ℝ (fun z ↦ Ψ z - J₀ z) 0 = 0 := by
      rw [hR_fderiv 0, (hasFDerivAt_gnomonicInvVal_zero hc u₀.norm_eq).fderiv, sub_self]
    have hcont_fd : Continuous (fun w ↦ ‖fderiv ℝ (fun z ↦ Ψ z - J₀ z) w‖) :=
      (hR_smooth.continuous_fderiv (by simp)).norm
    have hmem0 : (0 : ConstraintModel L c) ∈ {b | ‖fderiv ℝ (fun z ↦ Ψ z - J₀ z) b‖ < ε} := by
      change ‖fderiv ℝ (fun z ↦ Ψ z - J₀ z) 0‖ < ε
      rw [hR_zero, ContinuousLinearMap.opNorm_zero]
      exact hε_pos
    obtain ⟨ρ, hρ_pos, hball_ρ⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hcont_fd continuous_const) 0 hmem0
    have hfd_le (w : ConstraintModel L c) (hw : w ∈ Metric.ball (0 : ConstraintModel L c) ρ) :
        ‖fderiv ℝ Ψ w - J₀‖ ≤ ε := by
      rw [← hR_fderiv w]; exact (hball_ρ hw).le
    set e := extChartAt 𝓘(ℝ, ConstraintModel L c) u₀
    have he_nhds : e.source ∩ e ⁻¹' Metric.ball (0 : ConstraintModel L c) ρ ∈ 𝓝 u₀ :=
      Filter.inter_mem (extChartAt_source_mem_nhds u₀)
        ((continuousAt_extChartAt u₀).preimage_mem_nhds
          (by rw [extChartAt_constraintSphere_self u₀]; exact Metric.ball_mem_nhds 0 hρ_pos))
    obtain ⟨r, hr_pos, hball_r⟩ := Metric.mem_nhds_iff.mp he_nhds
    refine ⟨r, hr_pos, fun x hx ↦ (hball_r hx).1, fun x hx v ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨hx_src, hx_ρ⟩ := hball_r hx
      set u := mvfderiv 𝓘(ℝ, ConstraintModel L c) e x v
      have hmv : mvfderiv 𝓘(ℝ, ConstraintModel L c) ConstraintSphere.val x v =
          (fderiv ℝ Ψ (e x)) u := by
        rw [mvfderiv_val_eq_comp_extChartAt hx_src]; rfl
      have hdiff_le : ‖(fderiv ℝ Ψ (e x)) u - J₀ u‖ ≤ ε * ‖u‖ := by
        simpa only [sub_apply] using
          ((fderiv ℝ Ψ (e x) - J₀).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (hfd_le (e x) hx_ρ) (norm_nonneg u))
      have hJ₀_norm : ‖J₀ u‖ = ‖u‖ := norm_tangentToConstraint L c u₀.val u
      have hub : ‖(fderiv ℝ Ψ (e x)) u‖ ≤ (1 + ε) * ‖u‖ := by
        have htri : ‖(fderiv ℝ Ψ (e x)) u‖ ≤ ‖J₀ u‖ + ‖(fderiv ℝ Ψ (e x)) u - J₀ u‖ := by
          simpa using norm_add_le (J₀ u) ((fderiv ℝ Ψ (e x)) u - J₀ u)
        linarith
      have hlb : (1 - ε) * ‖u‖ ≤ ‖(fderiv ℝ Ψ (e x)) u‖ := by
        have htri : ‖J₀ u‖ ≤ ‖(fderiv ℝ Ψ (e x)) u‖ + ‖J₀ u - (fderiv ℝ Ψ (e x)) u‖ := by
          simpa using norm_add_le ((fderiv ℝ Ψ (e x)) u) (J₀ u - (fderiv ℝ Ψ (e x)) u)
        rw [norm_sub_rev] at htri; linarith
      rw [hmv]
      exact ⟨(mul_le_mul_of_nonneg_right hε_k2 (norm_nonneg u)).trans hlb,
        hub.trans (mul_le_mul_of_nonneg_right hε_k1 (norm_nonneg u))⟩
    · obtain ⟨hx_src, hx_ρ⟩ := hball_r hx
      obtain ⟨hy_src, hy_ρ⟩ := hball_r hy
      have hmvt : ‖(Ψ (e x) - J₀ (e x)) - (Ψ (e y) - J₀ (e y))‖ ≤ ε * ‖e x - e y‖ :=
        (convex_ball (0 : ConstraintModel L c) ρ).norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ hR_smooth.differentiable (by simp) w)
          (fun w hw ↦ by rw [hR_fderiv w]; exact hfd_le w hw) hy_ρ hx_ρ
      have hJ_diff : ‖J₀ (e x) - J₀ (e y)‖ = ‖e x - e y‖ := by
        rw [← map_sub, norm_tangentToConstraint]
      have hdist_xy : dist x y = ‖Ψ (e x) - Ψ (e y)‖ := by
        rw [ConstraintSphere.dist_eq, val_eq_gnomonicInvVal_extChartAt hx_src,
          val_eq_gnomonicInvVal_extChartAt hy_src]
      have hub : ‖Ψ (e x) - Ψ (e y)‖ ≤ (1 + ε) * ‖e x - e y‖ := by
        have htri : ‖Ψ (e x) - Ψ (e y)‖ ≤
            ‖J₀ (e x) - J₀ (e y)‖ + ‖(Ψ (e x) - J₀ (e x)) - (Ψ (e y) - J₀ (e y))‖ := by
          have := norm_add_le (J₀ (e x) - J₀ (e y)) ((Ψ (e x) - J₀ (e x)) - (Ψ (e y) - J₀ (e y)))
          simpa [sub_add_sub_comm, add_sub_cancel] using this
        linarith
      have hlb : (1 - ε) * ‖e x - e y‖ ≤ ‖Ψ (e x) - Ψ (e y)‖ := by
        have htri : ‖J₀ (e x) - J₀ (e y)‖ ≤
            ‖Ψ (e x) - Ψ (e y)‖ + ‖(J₀ (e x) - Ψ (e x)) - (J₀ (e y) - Ψ (e y))‖ := by
          have := norm_add_le (Ψ (e x) - Ψ (e y)) ((J₀ (e x) - Ψ (e x)) - (J₀ (e y) - Ψ (e y)))
          simpa [sub_add_sub_comm, add_sub_cancel] using this
        have hrev : ‖(J₀ (e x) - Ψ (e x)) - (J₀ (e y) - Ψ (e y))‖ =
            ‖(Ψ (e x) - J₀ (e x)) - (Ψ (e y) - J₀ (e y))‖ := by
          rw [← norm_neg]; congr 1; abel
        linarith
      rw [hdist_xy]
      exact ⟨(mul_le_mul_of_nonneg_right hε_k2 (norm_nonneg _)).trans hlb,
        hub.trans (mul_le_mul_of_nonneg_right hε_k1 (norm_nonneg _))⟩

/-- `C^1` smoothness of `u ↦ φ u.val` on `ConstraintSphere L c` for `C^1` ambient `φ : H → ℝ`. -/
theorem contMDiff_comp_constraintSphere_val {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContMDiff 𝓘(ℝ, ConstraintModel L c) 𝓘(ℝ, ℝ) 1 (fun u : ConstraintSphere L c ↦ φ u.val) :=
  hφ.contMDiff.comp (ConstraintSphere.val_contMDiff.of_le (by simp))

/-- `C^1` smoothness of `p ↦ ψ (p.1, p.2.val)` on `ℝ × ConstraintSphere L c` for `C^1` ambient
`ψ : ℝ × H → ℝ`. -/
theorem contMDiff_real_prod_constraintSphere_val {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {ψ : ℝ × H → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConstraintModel L c)) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × ConstraintSphere L c ↦ ψ (p.1, p.2.val)) := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConstraintModel L c)) 𝓘(ℝ, ℝ × H) 1
      (fun p : ℝ × ConstraintSphere L c ↦ (p.1, p.2.val)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk
      ((ConstraintSphere.val_contMDiff.of_le (by simp)).comp contMDiff_snd)
  exact hψ.contMDiff.comp hpair

/-- Exact operator-norm formula for `dualDerivNorm` on `ConstraintSphere L c`: the manifold
cotangent norm of `u ↦ φ u.val` at `u₀` equals the operator norm of `fderiv ℝ φ u₀.val` restricted
to the tangent hyperplane `ConstraintTangent L u₀.val`. -/
theorem dualDerivNorm_constraintSphere {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {φ : H → ℝ} {u₀ : ConstraintSphere L c} (hφ : DifferentiableAt ℝ φ u₀.val) :
    dualDerivNorm 𝓘(ℝ, ConstraintModel L c) (fun u : ConstraintSphere L c ↦ φ u.val) u₀ =
      ‖(fderiv ℝ φ u₀.val).comp (ConstraintTangent L u₀.val).subtypeL‖ := by
  have hc : 0 < c := Fact.out
  rw [dualDerivNorm_def, cotangentNorm_eq_opNorm_comp_cast]
  have hmv : mvfderiv 𝓘(ℝ, ConstraintModel L c) (φ ∘ ConstraintSphere.val) u₀ =
      (fderiv ℝ φ u₀.val).comp (mvfderiv 𝓘(ℝ, ConstraintModel L c) ConstraintSphere.val u₀) :=
    mvfderiv_comp_normed hφ ConstraintSphere.mdifferentiable_val.mdifferentiableAt
  change ‖(mvfderiv 𝓘(ℝ, ConstraintModel L c) (φ ∘ ConstraintSphere.val) u₀).comp _‖ = _
  rw [hmv, mvfderiv_val_self u₀]
  have hassoc : ((fderiv ℝ φ u₀.val).comp ((tangentToConstraint L c u₀.val).comp
      (tangentSpaceCastModel 𝓘(ℝ, ConstraintModel L c) u₀).toContinuousLinearMap)).comp
      (tangentSpaceCastModel 𝓘(ℝ, ConstraintModel L c) u₀).symm.toContinuousLinearMap =
      (fderiv ℝ φ u₀.val).comp (tangentToConstraint L c u₀.val) := by
    ext w; simp
  rw [hassoc]
  set α : H →L[ℝ] ℝ := fderiv ℝ φ u₀.val
  set γ : ↥(ConstraintTangent L u₀.val) →L[ℝ] ℝ := α.comp (ConstraintTangent L u₀.val).subtypeL
  refine le_antisymm
    ((α.comp (tangentToConstraint L c u₀.val)).opNorm_le_bound (norm_nonneg γ) fun w ↦ ?_)
    (γ.opNorm_le_bound (norm_nonneg _) fun z ↦ ?_)
  · let z : ↥(ConstraintTangent L u₀.val) :=
      ⟨tangentToConstraint L c u₀.val w, tangentToConstraint_mem hc u₀.norm_eq w⟩
    have hz_norm : ‖z‖ = ‖w‖ := norm_tangentToConstraint L c u₀.val w
    simpa [z, γ, hz_norm] using γ.le_opNorm z
  · let w : ConstraintModel L c :=
      ⟨gnomonicReflect L c u₀.val z.1,
        (gnomonicReflect_mem_iff hc u₀.norm_eq ⟨u₀.val, u₀.norm_eq⟩ z.1).mpr z.2⟩
    have hw_eq : tangentToConstraint L c u₀.val w = z.1 := by
      simp [w, tangentToConstraint_apply]
    have hw_norm : ‖w‖ = ‖z‖ := LinearIsometryEquiv.norm_map (gnomonicReflect L c u₀.val) z.1
    have hle := (α.comp (tangentToConstraint L c u₀.val)).le_opNorm w
    simpa [γ, hw_eq, hw_norm] using hle

/-- Exact formula for `dualDerivNorm` on `ℝ × ConstraintSphere L c`. -/
theorem dualDerivNorm_real_prod_constraintSphere {L : H →L[ℝ] V} {c : ℝ} [Fact (0 < c)]
    {ψ : ℝ × H → ℝ} {s : ℝ} {u₀ : ConstraintSphere L c} (hψ : DifferentiableAt ℝ ψ (s, u₀.val)) :
    dualDerivNorm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConstraintModel L c))
        (fun p : ℝ × ConstraintSphere L c ↦ ψ (p.1, p.2.val)) (s, u₀) =
      |deriv (fun t ↦ ψ (t, u₀.val)) s| +
        ‖(fderiv ℝ (fun v ↦ ψ (s, v)) u₀.val).comp (ConstraintTangent L u₀.val).subtypeL‖ := by
  have hpair : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConstraintModel L c)) 𝓘(ℝ, ℝ × H)
      (fun p : ℝ × ConstraintSphere L c ↦ (p.1, p.2.val)) (s, u₀) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mdifferentiableAt_fst.prodMk
      (ConstraintSphere.mdifferentiable_val.mdifferentiableAt.comp (s, u₀) mdifferentiableAt_snd)
  have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConstraintModel L c)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × ConstraintSphere L c ↦ ψ (p.1, p.2.val)) (s, u₀) :=
    (MDifferentiableAt.comp (s, u₀) hψ.mdifferentiableAt hpair)
  have hslice : DifferentiableAt ℝ (fun v : H ↦ ψ (s, v)) u₀.val :=
    hψ.comp u₀.val ((differentiableAt_const s).prodMk differentiableAt_id)
  rw [dualDerivNorm_real_prod_eq 𝓘(ℝ, ConstraintModel L c) hg,
    dualDerivNorm_constraintSphere hslice]

end CompleteGnomonic

end GnomonicAtlas

/-! ### Non-vacuity and constrained-derivative witness on the Euclidean unit circle -/

section Witness

/-- Sanity and non-vacuity witness on the unit circle `ConstraintSphere id 1` in
`EuclideanSpace ℝ (Fin 2)`: for `φ(x) = ⟪e₀, x⟫^2 + 4⟪e₁, x⟫` at `u₀ = e₀`, the ambient derivative
has normal component `(fderiv ℝ φ e₀) e₀ = 2 ≠ 0`, while `dualDerivNorm` on `ConstraintSphere`
projects out the normal direction and evaluates to `4`. -/
theorem exists_euclidean_circle_constraintSphere :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let L := ContinuousLinearMap.id ℝ E₂
    have : Fact ((0 : ℝ) < 1) := ⟨ zero_lt_one ⟩
    ∃ (u₀ : ConstraintSphere L 1) (φ : E₂ → ℝ),
      ContDiff ℝ 1 φ ∧
      ContMDiff 𝓘(ℝ, ConstraintModel L 1) 𝓘(ℝ, ℝ) 1 (fun u : ConstraintSphere L 1 ↦ φ u.val) ∧
      (fderiv ℝ φ u₀.val) u₀.val = 2 ∧
      dualDerivNorm 𝓘(ℝ, ConstraintModel L 1) (fun u : ConstraintSphere L 1 ↦ φ u.val) u₀ = 4 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let L : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let e₀ : E₂ := EuclideanSpace.single 0 1
  let e₁ : E₂ := EuclideanSpace.single 1 1
  have he₀_norm : ‖L e₀‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 1 (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₀, e₁, EuclideanSpace.single, PiLp.single_apply]
  let u₀ : ConstraintSphere L 1 := ⟨e₀, he₀_norm⟩
  let φ : E₂ → ℝ := fun x ↦ ⟪e₀, x⟫ ^ 2 + 4 * ⟪e₁, x⟫
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (((innerSL ℝ e₀).contDiff.pow 2).add (contDiff_const.mul (innerSL ℝ e₁).contDiff))
  have hφ_fderiv : HasFDerivAt φ ((2 : ℝ) • innerSL ℝ e₀ + (4 : ℝ) • innerSL ℝ e₁) e₀ := by
    have h₁ : HasFDerivAt (fun x : E₂ ↦ (innerSL ℝ e₀ x) ^ 2)
        ((2 * ⟪e₀, e₀⟫) • innerSL ℝ e₀) e₀ := by
      have hp := (innerSL ℝ e₀).hasFDerivAt (x := e₀).pow 2
      simpa only [show ((2 : ℕ) - 1) = 1 by rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply] using hp
    have he₀₀ : ⟪e₀, e₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖L e₀‖ ^ 2 = 1
      rw [he₀_norm, one_pow]
    rw [he₀₀, mul_one] at h₁
    exact h₁.add (((innerSL ℝ e₁).hasFDerivAt.const_mul 4).congr_fderiv (by ext; simp))
  refine ⟨u₀, φ, hφ_c1, contMDiff_comp_constraintSphere_val hφ_c1, ?_, ?_⟩
  · rw [hφ_fderiv.fderiv]
    have he₀₀ : ⟪e₀, e₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖L e₀‖ ^ 2 = 1
      rw [he₀_norm, one_pow]
    change 2 * ⟪e₀, u₀.val⟫ + 4 * ⟪e₁, u₀.val⟫ = 2
    change 2 * ⟪e₀, e₀⟫ + 4 * ⟪e₁, e₀⟫ = 2
    rw [he₀₀, real_inner_comm, show ⟪e₀, e₁⟫ = 0 from he₀₁]
    norm_num
  · rw [dualDerivNorm_constraintSphere hφ_fderiv.differentiableAt, hφ_fderiv.fderiv]
    set γ := ((2 : ℝ) • innerSL ℝ e₀ + (4 : ℝ) • innerSL ℝ e₁).comp
      (ConstraintTangent L u₀.val).subtypeL
    have hγ_apply (v : ↥(ConstraintTangent L u₀.val)) : γ v = 4 * ⟪e₁, v.1⟫ := by
      have hv0 : ⟪e₀, v.1⟫ = 0 := (mem_constraintTangent_iff L u₀.val v.1).mp v.2
      simp [γ, hv0]
    refine le_antisymm (γ.opNorm_le_bound (by norm_num) fun v ↦ ?_) ?_
    · rw [hγ_apply v, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm e₁ v.1).trans (by rw [he₁_norm, one_mul]; rfl)) (by norm_num)
    · let v₁ : ↥(ConstraintTangent L u₀.val) := ⟨e₁, by simp [L, u₀, he₀₁]⟩
      have hv₁_norm : ‖v₁‖ = 1 := he₁_norm
      have he₁₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
      have hle := γ.le_opNorm v₁
      rw [hγ_apply v₁, hv₁_norm, mul_one, Real.norm_eq_abs] at hle
      change |4 * ⟪e₁, e₁⟫| ≤ ‖γ‖ at hle
      rw [he₁₁, mul_one, abs_of_nonneg (by norm_num)] at hle
      exact hle

end Witness

end PaperLib.CalculusOfVariations

end
