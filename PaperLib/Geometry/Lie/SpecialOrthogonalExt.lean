/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import PaperLib.Geometry.Lie.BiInvariantClassification
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Algebra.OrthogonalGroup

import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Geometry.Lie.ContinuousFunctor
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two

/-!
# Special Orthogonal and Special Unitary Lie Groups

This module equips `TauCeti.GLSpecialUnitary n 𝕜` and `Matrix.specialUnitaryGroup n 𝕜` (and hence
`Matrix.specialOrthogonalGroup n ℝ` for `𝕜 = ℝ` and `SU(n)` for `𝕜 = ℂ`) with their canonical
smooth real Lie-group structures under standard Lean axioms, identifies the Lie algebra of `SO(n)`
with the skew-symmetric matrix Lie algebra `LieAlgebra.Orthogonal.so n ℝ`, and establishes the
exponential, differential-of-left-translation, adjoint-action, dimension, and Killing-form APIs:

1. **Smooth embedded Lie-group structures**: `Matrix.glSpecialUnitaryEmbeddedLieSubgroupData`
   promotes the closed subgroup `TauCeti.GLSpecialUnitary n 𝕜 ≤ GL n 𝕜` to an embedded smooth real
   Lie group modelled on `Matrix.glSpecialUnitaryLieModel n 𝕜`, and pulls back the smooth atlas and
   Lie-group structure along `Matrix.specialUnitaryGroupContinuousMulEquivGL n 𝕜` to
   `Matrix.specialUnitaryGroup n 𝕜` (`Matrix.instChartedSpaceSpecialUnitaryGroup`,
   `Matrix.instIsManifoldSpecialUnitaryGroup`, `Matrix.instLieGroupSpecialUnitaryGroup`, and
   `Matrix.specialUnitaryLieGroupEquivGL`), together with smoothness of ambient matrix coercion
   `Matrix.contMDiff_subtypeVal_specialUnitaryGroup`.
2. **Lie algebra of `SO(n)`, exponential map, left-translation differential, and adjoint action**:
   `Matrix.specialOrthogonalLieEquivSo` and `Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo`
   identify `LeftInvariantDerivation` and `GroupLieAlgebra` of `Matrix.specialOrthogonalGroup n ℝ`
   with `LieAlgebra.Orthogonal.so n ℝ`, intertwining `lieExp` and `mulInvariantExp` with the matrix
   exponential `NormedSpace.exp`, evaluating the manifold differential of ambient matrix coercion
   along left-invariant vector fields as left matrix multiplication `(g : Matrix n n ℝ) * A`
   (`Matrix.coe_mfderiv_subtypeVal_specialOrthogonal`,
   `Matrix.coe_mfderiv_mul_left_one_specialOrthogonal`,
   `Matrix.mfderiv_comp_subtypeVal_specialOrthogonal`), and intertwining `Ad`, `tangentAd`, and
   `adjointContinuousLinearMap` with orthogonal conjugation `g * A * gᵀ`.
3. **Dimension, Killing form, semisimplicity, and low-rank witnesses**: the real Lie-algebra
   dimension of `SO(n)` equals `(Fintype.card n).choose 2`, and its Killing form equals
   `((Fintype.card n : ℝ) - 2) * trace (A * B)`, which is strictly negative-definite for
   `3 ≤ Fintype.card n` (`Matrix.killingForm_specialOrthogonal_self_neg`), yielding nondegeneracy
   (`IsKilling`), trivial solvable radical, semisimplicity, trivial Lie-algebra center, and finite
   group center. Concrete base-case and sharpness witnesses contrast `n = Fin 2` (`finrank = 1`,
   commutative `SO(2)` with identically zero Killing form and `-1` central) against `n = Fin 3`
   (`finrank = 3` and Killing value `-2 < 0` on the elementary generator `skewSingle 0 1`).

## Main declarations

* `Matrix.specialUnitaryGroupContinuousMulEquivGL`, `Matrix.glSpecialUnitaryLieModel`,
  `Matrix.glSpecialUnitaryModelWithCorners`, `Matrix.glSpecialUnitaryEmbeddedLieSubgroupData`,
  `Matrix.instChartedSpaceGLSpecialUnitary`, `Matrix.instLieGroupGLSpecialUnitary`,
  `Matrix.instCompactSpaceGLSpecialUnitary`, `Matrix.instFiniteDimensionalGlSpecialUnitaryLieModel`,
  `Matrix.instChartedSpaceSpecialUnitaryGroup`, `Matrix.instIsManifoldSpecialUnitaryGroup`,
  `Matrix.instLieGroupSpecialUnitaryGroup`, `Matrix.specialUnitaryLieGroupEquivGL`,
  `Matrix.contMDiff_subtypeVal_specialUnitaryGroup`,
  `Matrix.mdifferentiable_subtypeVal_specialUnitaryGroup`.
* `Matrix.lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo`, `Matrix.specialOrthogonalLieEquivSo`,
  `Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo`, `Matrix.coe_lieExp_specialOrthogonal_smul`,
  `Matrix.coe_lieExp_specialOrthogonal`, `Matrix.coe_lieExp_specialOrthogonalLieEquivSo_symm`,
  `Matrix.coe_mulInvariantExp_specialOrthogonal_smul`,
  `Matrix.coe_mulInvariantExp_specialOrthogonal`,
  `Matrix.coe_mulInvariantExp_specialOrthogonalGroupLieAlgebraLieEquivSo_symm`.
* `Matrix.coe_mfderiv_subtypeVal_specialOrthogonal`,
  `Matrix.coe_mfderiv_subtypeVal_one_specialOrthogonal`,
  `Matrix.coe_mfderiv_mul_left_one_specialOrthogonal`,
  `Matrix.mfderiv_comp_subtypeVal_specialOrthogonal`,
  `Matrix.mfderiv_comp_subtypeVal_symm_specialOrthogonal`,
  `Matrix.coe_specialOrthogonalLieEquivSo_Ad`,
  `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd`,
  `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_adjointContinuousLinearMap`.
* `Matrix.finrank_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup`,
  `Matrix.killingForm_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.killingForm_groupLieAlgebra_specialOrthogonalGroup`,
  `Matrix.killingForm_specialOrthogonal_self_neg`,
  `Matrix.killingForm_groupLieAlgebra_specialOrthogonal_self_neg`,
  `Matrix.isKilling_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.hasTrivialRadical_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.isSemisimple_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot`,
  `Matrix.finite_center_specialOrthogonalGroup`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup_fin_two`,
  `Matrix.isMulCommutative_specialOrthogonalGroup_fin_two`,
  `Matrix.killingForm_specialOrthogonal_fin_two_eq_zero`,
  `Matrix.neg_one_mem_center_specialOrthogonal_fin_two`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three`,
  `Matrix.killingForm_specialOrthogonal_fin_three_skewSingle`.
-/

public noncomputable section

open Manifold NormedSpace TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Matrix

/-! ### Section 1: Smooth Real Lie Group Structures on `GLSpecialUnitary` and `SU(n)` / `SO(n)` -/

section ContinuousMulEquivGL

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n]
  [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜] [IsTopologicalSemiring 𝕜]

/-- Topological group isomorphism identifying `Matrix.specialUnitaryGroup n 𝕜` with the closed
subgroup `TauCeti.GLSpecialUnitary n 𝕜` of `GL n 𝕜`. -/
def specialUnitaryGroupContinuousMulEquivGL :
    Matrix.specialUnitaryGroup n 𝕜 ≃ₜ* GLSpecialUnitary n 𝕜 where
  toFun g :=
    ⟨Unitary.toUnits ⟨g.1, g.2.1⟩, GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr g.2⟩
  invFun u :=
    ⟨((u : GL n 𝕜) : Matrix n n 𝕜), GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp u.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.star⟩
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalSemiring 𝕜] in
@[simp]
theorem coe_specialUnitaryGroupContinuousMulEquivGL_apply
    (g : Matrix.specialUnitaryGroup n 𝕜) :
    ((specialUnitaryGroupContinuousMulEquivGL n 𝕜 g : GL n 𝕜) : Matrix n n 𝕜) = g := by
  rw [specialUnitaryGroupContinuousMulEquivGL]
  rfl

omit [IsTopologicalSemiring 𝕜] in
@[simp]
theorem coe_specialUnitaryGroupContinuousMulEquivGL_symm_apply
    (u : GLSpecialUnitary n 𝕜) :
    ((specialUnitaryGroupContinuousMulEquivGL n 𝕜).symm u : Matrix n n 𝕜) =
      (u : GL n 𝕜) := by
  rw [specialUnitaryGroupContinuousMulEquivGL]
  rfl

end ContinuousMulEquivGL

section GLSpecialUnitaryModel

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Model normed vector space of `GLSpecialUnitary n 𝕜` and `Matrix.specialUnitaryGroup n 𝕜`,
defined as the ambient Lie subalgebra of one-parameter generators inside `GL n 𝕜`. -/
abbrev glSpecialUnitaryLieModel : Type _ :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (GLSpecialUnitary n 𝕜)).toSubmodule

/-- Bundled `ModelWithCorners` for `glSpecialUnitaryLieModel n 𝕜` storing its normed structure. -/
def glSpecialUnitaryModelWithCorners :
    ModelWithCorners ℝ (glSpecialUnitaryLieModel n 𝕜) (glSpecialUnitaryLieModel n 𝕜) :=
  𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜)

/-- Unfolding identity for `glSpecialUnitaryModelWithCorners`. -/
theorem glSpecialUnitaryModelWithCorners_def :
    glSpecialUnitaryModelWithCorners n 𝕜 = 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) := by
  simp [glSpecialUnitaryModelWithCorners]

/-- Embedded-Lie-subgroup data on `GLSpecialUnitary n 𝕜 ≤ GL n 𝕜` obtained from closedness. -/
def glSpecialUnitaryEmbeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) (GLSpecialUnitary n 𝕜)
      (glSpecialUnitaryLieModel n 𝕜) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix n n 𝕜)) (isClosed_GLSpecialUnitary n 𝕜)

end GLSpecialUnitaryModel

section GLSpecialUnitaryInstances

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Native charted-space structure on `GLSpecialUnitary n 𝕜`, scoped to `Matrix`. -/
scoped instance instChartedSpaceGLSpecialUnitary :
    ChartedSpace (glSpecialUnitaryLieModel n 𝕜) (GLSpecialUnitary n 𝕜) :=
  (glSpecialUnitaryEmbeddedLieSubgroupData n 𝕜).chartedSpace

/-- Native smooth real Lie-group structure on `GLSpecialUnitary n 𝕜`, scoped to `Matrix`. -/
scoped instance instLieGroupGLSpecialUnitary :
    LieGroup 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) ∞ (GLSpecialUnitary n 𝕜) :=
  (glSpecialUnitaryEmbeddedLieSubgroupData n 𝕜).lieGroup

/-- Compactness of `GLSpecialUnitary n 𝕜` over `ℝ` or `ℂ`, scoped to `Matrix`. -/
scoped instance instCompactSpaceGLSpecialUnitary : CompactSpace (GLSpecialUnitary n 𝕜) := by
  have _ : CompactSpace (Matrix.specialUnitaryGroup n 𝕜) :=
    isCompact_iff_compactSpace.mp
      (Matrix.linftyOpTopologicalSpace_eq n n 𝕜 ▸ TauCeti.Matrix.isCompact_specialUnitaryGroup)
  exact (specialUnitaryGroupContinuousMulEquivGL n 𝕜).toHomeomorph.compactSpace

/-- Finite-dimensionality of `glSpecialUnitaryLieModel n 𝕜` over `ℝ`, scoped to `Matrix`. -/
scoped instance instFiniteDimensionalGlSpecialUnitaryLieModel :
    FiniteDimensional ℝ (glSpecialUnitaryLieModel n 𝕜) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix n n 𝕜) (GL n 𝕜)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact inferInstance

end GLSpecialUnitaryInstances

end Matrix

open scoped Matrix

namespace Matrix

section Instances

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Canonical charted-space atlas on `Matrix.specialUnitaryGroup n 𝕜` (covering
`Matrix.specialOrthogonalGroup n ℝ` for `𝕜 = ℝ`), pulled back from `GLSpecialUnitary n 𝕜`. -/
scoped instance instChartedSpaceSpecialUnitaryGroup :
    ChartedSpace (glSpecialUnitaryLieModel n 𝕜) (Matrix.specialUnitaryGroup n 𝕜) :=
  let e : Matrix.specialUnitaryGroup n 𝕜 ≃ₜ GLSpecialUnitary n 𝕜 :=
    { toEquiv := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).toEquiv
      continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_toFun
      continuous_invFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_invFun }
  e.pullbackChartedSpace

/-- `Matrix.specialUnitaryGroup n 𝕜` is a smooth real manifold, scoped to `Matrix`. -/
scoped instance instIsManifoldSpecialUnitaryGroup :
    IsManifold 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) ∞ (Matrix.specialUnitaryGroup n 𝕜) :=
  let e : Matrix.specialUnitaryGroup n 𝕜 ≃ₜ GLSpecialUnitary n 𝕜 :=
    { toEquiv := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).toEquiv
      continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_toFun
      continuous_invFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_invFun }
  e.pullback_isManifold 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) ∞

/-- Canonical smooth real Lie-group structure on `Matrix.specialUnitaryGroup n 𝕜` (covering
`Matrix.specialOrthogonalGroup n ℝ` for `𝕜 = ℝ`), scoped to `Matrix`. -/
scoped instance instLieGroupSpecialUnitaryGroup :
    LieGroup 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) ∞ (Matrix.specialUnitaryGroup n 𝕜) :=
  let e : Matrix.specialUnitaryGroup n 𝕜 ≃ₜ* GLSpecialUnitary n 𝕜 :=
    { toEquiv := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).toEquiv
      map_mul' := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).map_mul'
      continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_toFun
      continuous_invFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_invFun }
  e.lieGroup_pullbackChartedSpace (I := 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜)) (n := ∞)

end Instances

end Matrix

open scoped Matrix

namespace Matrix

section InstancesAPI

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

variable (n 𝕜) in
/-- Smooth Lie-group isomorphism `Matrix.specialUnitaryGroup n 𝕜 ≃ GLSpecialUnitary n 𝕜`. -/
def specialUnitaryLieGroupEquivGL :
    TauCeti.LieGroupEquiv
      𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜)
      𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜)
      (Matrix.specialUnitaryGroup n 𝕜) (GLSpecialUnitary n 𝕜) :=
  let e : Matrix.specialUnitaryGroup n 𝕜 ≃ₜ* GLSpecialUnitary n 𝕜 :=
    { toEquiv := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).toEquiv
      map_mul' := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).map_mul'
      continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_toFun
      continuous_invFun := (specialUnitaryGroupContinuousMulEquivGL n 𝕜).continuous_invFun }
  TauCeti.LieGroupEquiv.ofContinuousMulEquiv e

@[simp]
theorem specialUnitaryLieGroupEquivGL_apply (g : Matrix.specialUnitaryGroup n 𝕜) :
    specialUnitaryLieGroupEquivGL n 𝕜 g = specialUnitaryGroupContinuousMulEquivGL n 𝕜 g := by
  rw [specialUnitaryLieGroupEquivGL]
  rfl

@[simp]
theorem specialUnitaryLieGroupEquivGL_symm_apply (u : GLSpecialUnitary n 𝕜) :
    (specialUnitaryLieGroupEquivGL n 𝕜).symm u =
      (specialUnitaryGroupContinuousMulEquivGL n 𝕜).symm u := by
  rw [specialUnitaryLieGroupEquivGL]
  rfl

variable (n 𝕜) in
/-- Ambient matrix coercion `Matrix.specialUnitaryGroup n 𝕜 → Matrix n n 𝕜` is smooth (`C^∞`). -/
theorem contMDiff_subtypeVal_specialUnitaryGroup :
    ContMDiff 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) ∞
      (Subtype.val : Matrix.specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) := by
  have hcomp := (Units.contMDiff_val.comp
    (glSpecialUnitaryEmbeddedLieSubgroupData n 𝕜).contMDiff_subtypeVal).comp
    (specialUnitaryLieGroupEquivGL n 𝕜).contMDiff_toFun
  convert hcomp using 1
  funext g
  change g.1 = (((specialUnitaryLieGroupEquivGL n 𝕜 g : GLSpecialUnitary n 𝕜) : GL n 𝕜) :
    Matrix n n 𝕜)
  simp

variable (n 𝕜) in
/-- Ambient matrix coercion `Matrix.specialUnitaryGroup n 𝕜 → Matrix n n 𝕜` is manifold
differentiable everywhere. -/
theorem mdifferentiable_subtypeVal_specialUnitaryGroup :
    MDifferentiable 𝓘(ℝ, glSpecialUnitaryLieModel n 𝕜) 𝓘(ℝ, Matrix n n 𝕜)
      (Subtype.val : Matrix.specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) :=
  (contMDiff_subtypeVal_specialUnitaryGroup n 𝕜).mdifferentiable (by simp)

end InstancesAPI

/-! ### Section 2: Lie Algebra of `SO(n)`, Exponential, Left Translation, Adjoint, Killing Form -/

private lemma trace_transpose_mul_self_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A ≠ 0) :
    0 < (Aᵀ * A).trace := by
  have hsum : (Aᵀ * A).trace = ∑ j : n, ∑ i : n, (A j i) ^ 2 := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [hsum]
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)) ?_
  refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg (A i₀ j)) ?_⟩
  exact ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij⟩

section SpecialOrthogonalLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- Lie-algebra isomorphism identifying the ambient subgroup Lie subalgebra of
`GLSpecialUnitary n ℝ` with `LieAlgebra.Orthogonal.so n ℝ`. -/
def lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (GLSpecialUnitary n ℝ) ≃ₗ⁅ℝ⁆
      _root_.LieAlgebra.Orthogonal.so n ℝ where
  toFun X :=
    ⟨unitsLieAlgebraLieEquiv (R := Matrix n n ℝ) X.1, by
      rw [← unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff_mem_so,
        LieEquiv.symm_apply_apply]
      exact X.2⟩
  invFun A :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A.1,
      (unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff_mem_so A.1).mpr A.2⟩
  left_inv X := Subtype.ext ((unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm_apply_apply X.1)
  right_inv A := Subtype.ext ((unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).apply_symm_apply A.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' {X Y} := Subtype.ext ((unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).map_lie X.1 Y.1)

@[simp]
theorem coe_lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo_apply
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (GLSpecialUnitary n ℝ)) :
    (lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo n X : Matrix n n ℝ) =
      unitsLieAlgebraLieEquiv (R := Matrix n n ℝ) X.1 := by
  simp only [lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo]
  rfl

@[simp]
theorem coe_lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo_symm_apply
    (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    ((lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo n).symm A :
        LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) =
      (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A.1 := by
  simp only [lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo]
  rfl

private def specialOrthogonalToGLContHom :
    Matrix.specialOrthogonalGroup n ℝ →ₜ* GLSpecialUnitary n ℝ where
  toMonoidHom := (specialUnitaryGroupContinuousMulEquivGL n ℝ).toMonoidHom
  continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n ℝ).continuous_toFun

private def glToSpecialOrthogonalContHom :
    GLSpecialUnitary n ℝ →ₜ* Matrix.specialOrthogonalGroup n ℝ where
  toMonoidHom := (specialUnitaryGroupContinuousMulEquivGL n ℝ).symm.toMonoidHom
  continuous_toFun := (specialUnitaryGroupContinuousMulEquivGL n ℝ).symm.continuous_toFun

private def specialOrthogonalToGLSmooth :
    ContMDiffMonoidMorphism
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) ∞
      (Matrix.specialOrthogonalGroup n ℝ) (GLSpecialUnitary n ℝ) :=
  (specialOrthogonalToGLContHom n).toContMDiffMonoidMorphism _ _

private def glToSpecialOrthogonalSmooth :
    ContMDiffMonoidMorphism
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) ∞
      (GLSpecialUnitary n ℝ) (Matrix.specialOrthogonalGroup n ℝ) :=
  (glToSpecialOrthogonalContHom n).toContMDiffMonoidMorphism _ _

private theorem specialOrthogonalToGLSmooth_comp_symm :
    (glToSpecialOrthogonalSmooth n).comp (specialOrthogonalToGLSmooth n) =
      ContMDiffMonoidMorphism.id := by
  apply DFunLike.coe_injective
  ext g : 1
  simp [specialOrthogonalToGLSmooth, glToSpecialOrthogonalSmooth,
    specialOrthogonalToGLContHom, glToSpecialOrthogonalContHom]

private theorem symm_comp_specialOrthogonalToGLSmooth :
    (specialOrthogonalToGLSmooth n).comp (glToSpecialOrthogonalSmooth n) =
      ContMDiffMonoidMorphism.id := by
  apply DFunLike.coe_injective
  ext u : 1
  simp [specialOrthogonalToGLSmooth, glToSpecialOrthogonalSmooth,
    specialOrthogonalToGLContHom, glToSpecialOrthogonalContHom]

private def specialOrthogonalLieEquivGLSubgroup :
    LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) (GLSpecialUnitary n ℝ) :=
  LieEquiv.ofBijective (lieMap (specialOrthogonalToGLSmooth n))
    ⟨Function.HasLeftInverse.injective ⟨lieMap (glToSpecialOrthogonalSmooth n), fun X ↦ by
      rw [← LieHom.comp_apply, ← lieMap_comp, specialOrthogonalToGLSmooth_comp_symm, lieMap_id]
      rfl⟩,
     Function.HasRightInverse.surjective ⟨lieMap (glToSpecialOrthogonalSmooth n), fun Y ↦ by
      rw [← LieHom.comp_apply, ← lieMap_comp, symm_comp_specialOrthogonalToGLSmooth, lieMap_id]
      rfl⟩⟩

/-- Canonical Lie-algebra isomorphism identifying left-invariant derivations on
`Matrix.specialOrthogonalGroup n ℝ` with `LieAlgebra.Orthogonal.so n ℝ`. -/
def specialOrthogonalLieEquivSo :
    LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      _root_.LieAlgebra.Orthogonal.so n ℝ :=
  ((specialOrthogonalLieEquivGLSubgroup n).trans
    (glSpecialUnitaryEmbeddedLieSubgroupData n ℝ).lieEquivLieSubalgebraOfSubgroup).trans
    (lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo n)

private theorem coe_specialOrthogonalLieEquivSo_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) =
      unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
        ((glSpecialUnitaryEmbeddedLieSubgroupData n ℝ).lieMapSubtypeVal
          (lieMap (specialOrthogonalToGLSmooth n) X)) := by
  simp only [specialOrthogonalLieEquivSo, specialOrthogonalLieEquivGLSubgroup, LieEquiv.trans_apply,
    coe_lieSubalgebraOfGLSpecialUnitaryRealLieEquivSo_apply,
    EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply]
  rfl

/-- Canonical Lie-algebra isomorphism identifying the tangent Lie algebra `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` with `LieAlgebra.Orthogonal.so n ℝ`. -/
def specialOrthogonalGroupLieAlgebraLieEquivSo :
    GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      _root_.LieAlgebra.Orthogonal.so n ℝ :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint).symm.trans (specialOrthogonalLieEquivSo n)

@[simp]
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) =
      (specialOrthogonalLieEquivSo n
        ((leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
          BoundarylessManifold.isInteriorPoint).symm v) : Matrix n n ℝ) := by
  simp only [specialOrthogonalGroupLieAlgebraLieEquivSo, LieEquiv.trans_apply]

/-- Coercing the Lie-group exponential `lieExp (t • X)` of `Matrix.specialOrthogonalGroup n ℝ`
recovers the matrix exponential `NormedSpace.exp (t • A)` of its `so n ℝ` coordinate `A`. -/
theorem coe_lieExp_specialOrthogonal_smul
    (X : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (t : ℝ) :
    ((lieExp (t • X) : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (t • (specialOrthogonalLieEquivSo n X : Matrix n n ℝ)) := by
  let Y := lieMap (specialOrthogonalToGLSmooth n) X
  have h1 : specialOrthogonalToGLSmooth n (lieExp (t • X)) = lieExp (t • Y) := by
    rw [map_lieExp (specialOrthogonalToGLSmooth n) (t • X), map_smul]
  have h2 := congrArg
    (fun u : GLSpecialUnitary n ℝ ↦ ((u : GL n ℝ) : Matrix n n ℝ)) h1
  have hL : ((specialOrthogonalToGLSmooth n (lieExp (t • X)) : GL n ℝ) : Matrix n n ℝ) =
      ((lieExp (t • X) : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) := by
    simp only [specialOrthogonalToGLSmooth, specialOrthogonalToGLContHom,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    exact coe_specialUnitaryGroupContinuousMulEquivGL_apply n ℝ (lieExp (t • X))
  rw [hL] at h2
  have hR := (glSpecialUnitaryEmbeddedLieSubgroupData n ℝ).coe_lieExp_smul Y t
  simp only [EmbeddedLieSubgroupData.subtypeVal_apply] at hR
  rw [h2, hR, coe_specialOrthogonalLieEquivSo_apply, unitsLieAlgebraLieEquiv_apply]

/-- Coercing `lieExp X` in `Matrix.specialOrthogonalGroup n ℝ` gives `NormedSpace.exp` of its
`so n ℝ` coordinate. -/
theorem coe_lieExp_specialOrthogonal
    (X : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((lieExp X : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) := by
  simpa only [one_smul] using coe_lieExp_specialOrthogonal_smul n X 1

/-- Evaluating `lieExp` on `(specialOrthogonalLieEquivSo n).symm A` yields the matrix exponential
`NormedSpace.exp A`. -/
theorem coe_lieExp_specialOrthogonalLieEquivSo_symm (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    ((lieExp ((specialOrthogonalLieEquivSo n).symm A) : Matrix.specialOrthogonalGroup n ℝ) :
        Matrix n n ℝ) =
      NormedSpace.exp (A : Matrix n n ℝ) := by
  rw [coe_lieExp_specialOrthogonal, LieEquiv.apply_symm_apply]

private theorem lieExp_symm_eq_mulInvariantExp
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    lieExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ))
        ((leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
          BoundarylessManifold.isInteriorPoint).symm v) =
      mulInvariantExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) v := by
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint
  rw [lieExp_eq_mulInvariantExp,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint,
    eLie.apply_symm_apply]

/-- Coercing `mulInvariantExp (t • v)` on `Matrix.specialOrthogonalGroup n ℝ` gives
`NormedSpace.exp` of its scaled `so n ℝ` coordinate. -/
theorem coe_mulInvariantExp_specialOrthogonal_smul
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (t : ℝ) :
    ((mulInvariantExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (t • v) :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (t • (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)) := by
  rw [← lieExp_symm_eq_mulInvariantExp n (t • v), map_smul, coe_lieExp_specialOrthogonal_smul,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply]

/-- Coercing `mulInvariantExp v` on `Matrix.specialOrthogonalGroup n ℝ` gives `NormedSpace.exp` of
its `so n ℝ` coordinate. -/
theorem coe_mulInvariantExp_specialOrthogonal
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((mulInvariantExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) v :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  simpa only [one_smul] using coe_mulInvariantExp_specialOrthogonal_smul n v 1

/-- Evaluating `mulInvariantExp` on `(specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A` yields
the matrix exponential `NormedSpace.exp A`. -/
theorem coe_mulInvariantExp_specialOrthogonalGroupLieAlgebraLieEquivSo_symm
    (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    ((mulInvariantExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ))
        ((specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A) :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (A : Matrix n n ℝ) := by
  rw [coe_mulInvariantExp_specialOrthogonal, LieEquiv.apply_symm_apply]

/-- Manifold differential of ambient matrix coercion `Subtype.val : SO(n) → Matrix n n ℝ` along a
left-invariant vector field `mulInvariantVectorField v g` equals left matrix multiplication
`(g : Matrix n n ℝ) * A` by the skew-symmetric coordinate `A` of `v`. -/
theorem coe_mfderiv_subtypeVal_specialOrthogonal
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val g
        (mulInvariantVectorField v g) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  let γ : ℝ → Matrix.specialOrthogonalGroup n ℝ :=
    mulInvariantIntegralCurve (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) v g
  have hγ0 : γ 0 = g := mulInvariantIntegralCurve_zero v g
  have hγ_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v g)) := by
    have h0 := ((isMIntegralCurve_mulInvariantIntegralCurve
      (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) v g).isMIntegralCurveAt 0).hasMFDerivAt
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v (γ 0))) at h0
    rwa [hγ0] at h0
  have hval_mfd : HasMFDerivAt 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) (γ 0)
      (mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val g) := by
    rw [hγ0]
    exact (mdifferentiable_subtypeVal_specialUnitaryGroup n ℝ g).hasMFDerivAt
  have hcomp : HasFDerivAt (Subtype.val ∘ γ)
      ((mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val g).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v g))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hval_mfd.comp 0 hγ_mfd)
  set A : Matrix n n ℝ := (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)
  have hcurve_eq : (Subtype.val ∘ γ) =
      fun t : ℝ ↦ (g : Matrix n n ℝ) * NormedSpace.exp (t • A) := by
    funext t
    have hγt : γ t = g * mulInvariantExp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (t • v) := by
      change mulInvariantIntegralCurve v g t = _
      rw [mulInvariantIntegralCurve_eq_const_mul]
      dsimp only
      rw [← mulInvariantExp_smul]
    change ((γ t : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) = _
    rw [hγt, Submonoid.coe_mul, coe_mulInvariantExp_specialOrthogonal_smul]
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
    simpa only [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] using
      TauCeti.hasDerivAt_expUnitHom_val_zero A
  have hmul_fderiv : HasFDerivAt (fun t : ℝ ↦ (g : Matrix n n ℝ) * NormedSpace.exp (t • A))
      ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (g : Matrix n n ℝ)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight A)) 0 :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (g : Matrix n n ℝ)).hasFDerivAt.comp 0
      hexp_deriv.hasFDerivAt
  rw [hcurve_eq] at hcomp
  refine Matrix.ext fun i j ↦ ?_
  let proj : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        rw [Matrix.linftyOpTopologicalSpace_eq]
        exact (continuous_apply j).comp (continuous_apply i) }
  have hp1 := proj.hasFDerivAt.comp 0 hcomp
  have hp2 := proj.hasFDerivAt.comp 0 hmul_fderiv
  have hfeq := DFunLike.congr_fun (hp1.unique hp2) (1 : ℝ)
  change proj ((mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val g)
      ((1 : ℝ →L[ℝ] ℝ) 1 • mulInvariantVectorField v g)) =
    proj ((g : Matrix n n ℝ) * ((1 : ℝ →L[ℝ] ℝ) 1 • A)) at hfeq
  simp only [proj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    one_apply_eq_self, one_smul] at hfeq
  exact hfeq

/-- At the identity `1 ∈ SO(n)`, the manifold differential of `Subtype.val : SO(n) → Matrix n n ℝ`
identifies each tangent vector `v` with its skew-symmetric matrix `so n ℝ` coordinate. -/
theorem coe_mfderiv_subtypeVal_one_specialOrthogonal
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val
        (1 : Matrix.specialOrthogonalGroup n ℝ) v =
      (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  simpa [mulInvariantVectorField_one] using
    coe_mfderiv_subtypeVal_specialOrthogonal n (1 : Matrix.specialOrthogonalGroup n ℝ) v

/-- Manifold differential at `1 ∈ SO(n)` of coerced left translation `h ↦ (g * h : Matrix n n ℝ)`
equals left matrix multiplication `(g : Matrix n n ℝ) * A`. -/
theorem coe_mfderiv_mul_left_one_specialOrthogonal
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
        (fun h : Matrix.specialOrthogonalGroup n ℝ ↦ ((g * h : Matrix.specialOrthogonalGroup n ℝ) :
          Matrix n n ℝ)) 1 v =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  have hmul : MDifferentiableAt 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) (fun h : Matrix.specialOrthogonalGroup n ℝ ↦ g * h) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ))
      (G := Matrix.specialOrthogonalGroup n ℝ) (n := ∞)).mdifferentiable (by simp) 1
  have hval : MDifferentiableAt 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) (g * 1) :=
    mdifferentiable_subtypeVal_specialUnitaryGroup n ℝ (g * 1)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ))
    (I' := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (I'' := 𝓘(ℝ, Matrix n n ℝ)) (1 : _) hval hmul
  have hv := DFunLike.congr_fun hcomp v
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ← GroupLieAlgebra.mulInvariantVectorField_apply] at hv
  have hg1 : g * 1 = g := mul_one g
  rw [hg1] at hv
  exact hv.trans (coe_mfderiv_subtypeVal_specialOrthogonal n g v)

/-- Directional derivative along a left-invariant vector field `mulInvariantVectorField v g` of the
restriction `R ↦ Φ R.1` of a differentiable ambient map `Φ : Matrix n n ℝ → E` to `SO(n)`. -/
theorem mfderiv_comp_subtypeVal_specialOrthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Matrix n n ℝ → E} (g : Matrix.specialOrthogonalGroup n ℝ)
    (hΦ : DifferentiableAt ℝ Φ (g : Matrix n n ℝ))
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, E)
        (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ Φ R.1) g (mulInvariantVectorField v g) =
      fderiv ℝ Φ (g : Matrix n n ℝ)
        ((g : Matrix n n ℝ) *
          (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)) := by
  have hΦ_mfd : HasMFDerivAt 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, E) Φ (g : Matrix n n ℝ)
      (fderiv ℝ Φ (g : Matrix n n ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hΦ.hasFDerivAt
  have hval_mfd : HasMFDerivAt 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) g
      (mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val g) :=
    (mdifferentiable_subtypeVal_specialUnitaryGroup n ℝ g).hasMFDerivAt
  have hcomp := (hΦ_mfd.comp g hval_mfd).mfderiv
  have hv := DFunLike.congr_fun hcomp (mulInvariantVectorField v g)
  rw [ContinuousLinearMap.comp_apply, coe_mfderiv_subtypeVal_specialOrthogonal] at hv
  exact hv

/-- Directional derivative along the left-invariant vector field generated by `A : so n ℝ` of the
restriction `R ↦ Φ R.1` of a differentiable ambient map `Φ : Matrix n n ℝ → E` to `SO(n)`. -/
theorem mfderiv_comp_subtypeVal_symm_specialOrthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Matrix n n ℝ → E} (g : Matrix.specialOrthogonalGroup n ℝ)
    (hΦ : DifferentiableAt ℝ Φ (g : Matrix n n ℝ))
    (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, E)
        (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ Φ R.1) g
        (mulInvariantVectorField ((specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A) g) =
      fderiv ℝ Φ (g : Matrix n n ℝ) ((g : Matrix n n ℝ) * (A : Matrix n n ℝ)) := by
  rw [mfderiv_comp_subtypeVal_specialOrthogonal n g hΦ, LieEquiv.apply_symm_apply]

/-- The tangent adjoint action `tangentAd g v` on `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` corresponds in `so n ℝ` to orthogonal matrix conjugation
`g * A * gᵀ`. -/
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n (tangentAd g v) : Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip (g : Matrix n n ℝ)ᵀ).comp
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (g : Matrix n n ℝ))
  have hL_apply (M : Matrix n n ℝ) : L M = (g : Matrix n n ℝ) * M * (g : Matrix n n ℝ)ᵀ := rfl
  have hconj_eq :
      (Subtype.val ∘ (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g :
        Matrix.specialOrthogonalGroup n ℝ → Matrix.specialOrthogonalGroup n ℝ)) =
        fun R : Matrix.specialOrthogonalGroup n ℝ ↦ L R.1 := by
    funext h
    simp only [Function.comp_apply, conjDiffeomorph_apply, Submonoid.coe_mul, hL_apply]
    rfl
  have hconj_diff : MDifferentiableAt 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g) 1 :=
    (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g).mdifferentiable
      one_ne_zero 1
  have hLHS :
      mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
          (Subtype.val ∘ (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g :
            Matrix.specialOrthogonalGroup n ℝ → Matrix.specialOrthogonalGroup n ℝ)) 1 v =
        (specialOrthogonalGroupLieAlgebraLieEquivSo n (tangentAd g v) : Matrix n n ℝ) := by
    have hc := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ))
      (I' := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (I'' := 𝓘(ℝ, Matrix n n ℝ))
      (1 : _) (mdifferentiable_subtypeVal_specialUnitaryGroup n ℝ 1) hconj_diff
      (by simp : conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g 1 = 1) v
    have htan : mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g) 1 v =
        tangentAd g v := by
      rw [tangentAd_apply, adjointContinuousLinearMap_apply]
    change mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
        (Subtype.val ∘ (conjDiffeomorph (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (n := 1) g :
          Matrix.specialOrthogonalGroup n ℝ → Matrix.specialOrthogonalGroup n ℝ)) 1 v = _
    rw [hc, htan, coe_mfderiv_subtypeVal_one_specialOrthogonal]
  have hRHS :
      mfderiv 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ) 𝓘(ℝ, Matrix n n ℝ)
          (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ L R.1) 1 v =
        (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) *
          (g : Matrix n n ℝ)ᵀ := by
    have hm := mfderiv_comp_subtypeVal_specialOrthogonal n
      (1 : Matrix.specialOrthogonalGroup n ℝ) L.differentiableAt v
    rw [mulInvariantVectorField_one] at hm
    rw [hm, L.hasFDerivAt.fderiv, Submonoid.coe_one, one_mul]
    exact hL_apply _
  rw [← hLHS, hconj_eq, hRHS]

/-- The group adjoint action `Ad g X` on `Matrix.specialOrthogonalGroup n ℝ` corresponds in
`so n ℝ` to orthogonal matrix conjugation `g * A * gᵀ`. -/
theorem coe_specialOrthogonalLieEquivSo_Ad
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (X : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieEquivSo n (Ad g X) : Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  let eSO := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint
  have hlink (Y : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
      specialOrthogonalLieEquivSo n Y =
        specialOrthogonalGroupLieAlgebraLieEquivSo n (eSO Y) :=
    (congrArg (specialOrthogonalLieEquivSo n) (eSO.symm_apply_apply Y)).symm
  rw [hlink (Ad g X), leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd, ← hlink X]

/-- The continuous-linear adjoint operator `adjointContinuousLinearMap g v` on `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` corresponds in `so n ℝ` to `g * A * gᵀ`. -/
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_adjointContinuousLinearMap
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n
        (adjointContinuousLinearMap (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) g v) :
        Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  rw [← tangentAd_apply, coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd]

/-- Dimension of the Lie algebra `LeftInvariantDerivation` of
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem finrank_leftInvariantDerivation_specialOrthogonalGroup :
    Module.finrank ℝ
        (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) =
      (Fintype.card n).choose 2 := by
  rw [(specialOrthogonalLieEquivSo n).toLinearEquiv.finrank_eq]
  exact PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (IsUnit.mk0 (2 : ℝ) two_ne_zero)

/-- Dimension of the tangent Lie algebra `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup :
    Module.finrank ℝ
        (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) =
      (Fintype.card n).choose 2 := by
  rw [(specialOrthogonalGroupLieAlgebraLieEquivSo n).toLinearEquiv.finrank_eq]
  exact PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (IsUnit.mk0 (2 : ℝ) two_ne_zero)

/-- Explicit formula for the Killing form on `LeftInvariantDerivation` of `SO(n)`. -/
theorem killingForm_leftInvariantDerivation_specialOrthogonalGroup
    (X Y : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    killingForm ℝ
        (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) X Y =
      ((Fintype.card n : ℝ) - 2) *
        ((specialOrthogonalLieEquivSo n X : Matrix n n ℝ) *
          (specialOrthogonalLieEquivSo n Y : Matrix n n ℝ)).trace := by
  have htr : killingForm ℝ (_root_.LieAlgebra.Orthogonal.so n ℝ)
      (specialOrthogonalLieEquivSo n X) (specialOrthogonalLieEquivSo n Y) =
      killingForm ℝ (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X Y :=
    _root_.LieAlgebra.killingForm_of_equiv_apply (specialOrthogonalLieEquivSo n) X Y
  rw [← htr]
  exact PaperLib.LieAlgebra.Orthogonal.killingForm_apply_of_isUnit_two
    (IsUnit.mk0 (2 : ℝ) two_ne_zero)
    (specialOrthogonalLieEquivSo n X) (specialOrthogonalLieEquivSo n Y)

/-- Explicit formula for the Killing form on `GroupLieAlgebra` of `SO(n)`. -/
theorem killingForm_groupLieAlgebra_specialOrthogonalGroup
    (u v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    killingForm ℝ
        (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) u v =
      ((Fintype.card n : ℝ) - 2) *
        ((specialOrthogonalGroupLieAlgebraLieEquivSo n u : Matrix n n ℝ) *
          (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)).trace := by
  have htr : killingForm ℝ (_root_.LieAlgebra.Orthogonal.so n ℝ)
      (specialOrthogonalGroupLieAlgebraLieEquivSo n u)
      (specialOrthogonalGroupLieAlgebraLieEquivSo n v) =
      killingForm ℝ (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) u v :=
    _root_.LieAlgebra.killingForm_of_equiv_apply (specialOrthogonalGroupLieAlgebraLieEquivSo n) u v
  rw [← htr]
  exact PaperLib.LieAlgebra.Orthogonal.killingForm_apply_of_isUnit_two
    (IsUnit.mk0 (2 : ℝ) two_ne_zero)
    (specialOrthogonalGroupLieAlgebraLieEquivSo n u)
    (specialOrthogonalGroupLieAlgebraLieEquivSo n v)

/-- For `3 ≤ Fintype.card n`, the Killing form on `LeftInvariantDerivation` of `SO(n)` is strictly
negative-definite. -/
theorem killingForm_specialOrthogonal_self_neg (hn : 3 ≤ Fintype.card n)
    (X : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (hX : X ≠ 0) :
    killingForm ℝ
        (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) X X < 0 := by
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup]
  set A := specialOrthogonalLieEquivSo n X
  have hA_ne : (A : Matrix n n ℝ) ≠ 0 := by
    intro h0
    apply hX
    apply (specialOrthogonalLieEquivSo n).injective
    rw [map_zero]
    exact Subtype.ext h0
  have hskew : (A : Matrix n n ℝ)ᵀ = -(A : Matrix n n ℝ) :=
    (_root_.LieAlgebra.Orthogonal.mem_so n ℝ _).mp A.2
  have htr : ((A : Matrix n n ℝ) * (A : Matrix n n ℝ)).trace =
      -((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace := by
    calc
      ((A : Matrix n n ℝ) * (A : Matrix n n ℝ)).trace
          = (-((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ))).trace := by
            rw [hskew, neg_mul, neg_neg]
      _ = -((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace := trace_neg _
  rw [htr]
  have hpos1 : 0 < (Fintype.card n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    linarith
  have hpos2 : 0 < ((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace :=
    trace_transpose_mul_self_pos hA_ne
  nlinarith

/-- For `3 ≤ Fintype.card n`, the Killing form on `GroupLieAlgebra` of `SO(n)` is strictly
negative-definite. -/
theorem killingForm_groupLieAlgebra_specialOrthogonal_self_neg (hn : 3 ≤ Fintype.card n)
    (v : GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (hv : v ≠ 0) :
    killingForm ℝ
        (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) v v < 0 := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint
  have htr : killingForm ℝ (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (e (e.symm v)) (e (e.symm v)) =
      killingForm ℝ (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) (e.symm v) (e.symm v) :=
    _root_.LieAlgebra.killingForm_of_equiv_apply e (e.symm v) (e.symm v)
  rw [e.apply_symm_apply] at htr
  rw [htr]
  exact killingForm_specialOrthogonal_self_neg n hn (e.symm v)
    ((map_ne_zero_iff e.symm e.symm.injective).mpr hv)

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has
nondegenerate Killing form (`IsKilling`). -/
theorem isKilling_leftInvariantDerivation_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.IsKilling ℝ
      (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  apply TauCeti.isKilling_of_ker_killingForm_eq_bot
  rw [Submodule.eq_bot_iff]
  intro X hX
  by_contra hne
  have hneg := killingForm_specialOrthogonal_self_neg n hn X hne
  rw [LinearMap.mem_ker] at hX
  have h0 : killingForm ℝ _ X X = 0 := by rw [hX]; rfl
  linarith

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has trivial
solvable radical. -/
theorem hasTrivialRadical_leftInvariantDerivation_specialOrthogonalGroup
    (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.HasTrivialRadical ℝ
      (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  have _ : Module.Finite ℝ (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ := isKilling_leftInvariantDerivation_specialOrthogonalGroup n hn
  infer_instance

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` is
semisimple. -/
theorem isSemisimple_leftInvariantDerivation_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.IsSemisimple ℝ
      (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  have _ : Module.Finite ℝ (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ := isKilling_leftInvariantDerivation_specialOrthogonalGroup n hn
  infer_instance

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has trivial
center. -/
theorem center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.center ℝ
        (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  by_contra hne
  have hneg := killingForm_specialOrthogonal_self_neg n hn X hne
  have had0 : (_root_.LieAlgebra.ad ℝ
      (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X :
      Module.End ℝ (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ))) = 0 := by
    ext Y
    simp only [_root_.LieAlgebra.ad_apply, LinearMap.zero_apply]
    rw [← lie_skew, hX Y, neg_zero]
  have h0 : killingForm ℝ
      (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X X = 0 := by
    rw [killingForm_apply_apply, had0, LinearMap.zero_comp, map_zero]
  linarith

/-- For `3 ≤ Fintype.card n`, `Matrix.specialOrthogonalGroup n ℝ` has finite center. -/
theorem finite_center_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    Finite (Subgroup.center (Matrix.specialOrthogonalGroup n ℝ)) := by
  have _ : CompactSpace (Matrix.specialOrthogonalGroup n ℝ) :=
    isCompact_iff_compactSpace.mp
      (Matrix.linftyOpTopologicalSpace_eq n n ℝ ▸ TauCeti.Matrix.isCompact_specialUnitaryGroup)
  exact finite_center_of_center_eq_bot
    (center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot n hn)

/-- Concrete base case `n = Fin 2`: the Lie algebra of `SO(2)` has dimension `1`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup_fin_two :
    Module.finrank ℝ
        (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel (Fin 2) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) = 1 := by
  rw [finrank_groupLieAlgebra_specialOrthogonalGroup, Fintype.card_fin]
  decide

/-- Sharpness at `n = Fin 2`: `SO(2)` is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_specialOrthogonalGroup_fin_two :
    IsMulCommutative (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  let e : Matrix.specialOrthogonalGroup (Fin 2) ℝ ≃ₜ* Circle :=
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 2).trans
      _root_.CliffordAlgebra.realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle
  exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Sharpness at `n = Fin 2`: the Killing form on `Lie(SO(2))` vanishes identically despite
`finrank = 1`, showing that `3 ≤ Fintype.card n` in `killingForm_specialOrthogonal_self_neg`
cannot be relaxed to `2 ≤ Fintype.card n`. -/
theorem killingForm_specialOrthogonal_fin_two_eq_zero
    (X Y : LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel (Fin 2) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    killingForm ℝ
        (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel (Fin 2) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) X Y = 0 := by
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup, Fintype.card_fin]
  norm_num

/-- Sharpness at `n = Fin 2`: `-1` is a non-identity central element of `SO(2)`. -/
theorem neg_one_mem_center_specialOrthogonal_fin_two :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      g ∈ Subgroup.center (Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧ g ≠ 1 := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    simp [Matrix.det_neg]
  let g : Matrix.specialOrthogonalGroup (Fin 2) ℝ := ⟨-1, hmem⟩
  refine ⟨g, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro h
    exact Subtype.ext (by simp [g])
  · intro h
    have h00 := congrArg (fun x : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
      (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp [g] at h00
    linarith

/-- Concrete non-abelian case `n = Fin 3`: the Lie algebra of `SO(3)` has dimension `3`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three :
    Module.finrank ℝ
        (GroupLieAlgebra 𝓘(ℝ, glSpecialUnitaryLieModel (Fin 3) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = 3 := by
  rw [finrank_groupLieAlgebra_specialOrthogonalGroup, Fintype.card_fin]
  decide

/-- Concrete `SO(3)` evaluation witness: on the nonzero generator corresponding to
`PaperLib.LieAlgebra.Orthogonal.skewSingle 0 1 ∈ so (Fin 3) ℝ`, the Killing form evaluates to
`-2 < 0`. -/
theorem killingForm_specialOrthogonal_fin_three_skewSingle :
    let X := (specialOrthogonalLieEquivSo (Fin 3)).symm
      (PaperLib.LieAlgebra.Orthogonal.skewSingle (0 : Fin 3) 1)
    X ≠ 0 ∧
      killingForm ℝ
          (LeftInvariantDerivation 𝓘(ℝ, glSpecialUnitaryLieModel (Fin 3) ℝ)
            (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) X X = -2 := by
  intro X
  have hskew_ne : PaperLib.LieAlgebra.Orthogonal.skewSingle (R := ℝ) (0 : Fin 3) 1 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ ↦
      (M : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h0
    simp [PaperLib.LieAlgebra.Orthogonal.skewSingle_apply] at h01
  have hX_ne : X ≠ 0 :=
    (map_ne_zero_iff (specialOrthogonalLieEquivSo (Fin 3)).symm
      (specialOrthogonalLieEquivSo (Fin 3)).symm.injective).mpr hskew_ne
  refine ⟨hX_ne, ?_⟩
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup, Fintype.card_fin]
  dsimp [X]
  rw [LieEquiv.apply_symm_apply, PaperLib.LieAlgebra.Orthogonal.val_skewSingle]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
  norm_num

end SpecialOrthogonalLieAlgebra

end Matrix
