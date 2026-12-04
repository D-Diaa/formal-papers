/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.HomogeneousSpace.NormalMetric
public import Mathlib.Analysis.Quaternion
public import TauCeti.Geometry.Manifold.Instances.Unitary

import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The Quaternionic Hopf Homogeneous Sphere `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`

This module constructs an explicit, non-Haar-averaged, compact non-abelian normal homogeneous
Riemannian space of positive dimension: the quotient of the 3-dimensional Lie group `unitary ℍ[ℝ]`
(`≅ SU(2)`) of unit Hamilton quaternions by the centralizer circle subgroup
`LieGroup.su2TorusSubgroup` (`≅ U(1)`) of `LieGroup.unitaryI`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Non-abelian ambient group and proper nontrivial closed subgroup**:
   `unitaryI * unitaryJ = unitaryK ≠ unitaryJ * unitaryI` (`LieGroup.unitaryI_mul_unitaryJ_ne`), and
   `LieGroup.su2TorusSubgroup` is closed (`LieGroup.isClosed_su2TorusSubgroup`), nontrivial
   (`LieGroup.su2TorusSubgroup_ne_bot`), and proper (`LieGroup.su2TorusSubgroup_ne_top`).
2. **Explicit `Ad`-invariant form without Haar integration**:
   Pulling back the Euclidean inner product on `ℍ[ℝ]` along the injective inclusion differential
   into `ℍ[ℝ]ˣ` defines `LieGroup.su2BilinForm`, which is symmetric, positive-definite, and
   `Ad(unitary ℍ[ℝ])`-invariant, inducing `LieGroup.su2QuotientChartedSpace`,
   `LieGroup.su2QuotientMetric`, and the Riemannian submersion
   `LieGroup.isRiemannianSubmersion_su2QuotientMk`.
3. **Exact real dimension**:
   `unitary ℍ[ℝ] ⧸ su2TorusSubgroup` is compact and its normal reductive complement has real
   dimension `2` (`LieGroup.finrank_su2NormalDerivComplement`).

## Main definitions

* `LieGroup.unitaryI`, `LieGroup.unitaryJ`, `LieGroup.unitaryK`: the standard imaginary unit
  quaternions `i`, `j`, `k` in `unitary ℍ[ℝ]`.
* `LieGroup.su2TorusSubgroup`: the circle subgroup `Subgroup.centralizer {unitaryI}` (`≅ U(1)`).
* `LieGroup.su2BilinForm`: explicit `Ad(unitary ℍ[ℝ])`-invariant positive-definite symmetric
  bilinear form on `GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])`.
* `LieGroup.su2QuotientChartedSpace`, `LieGroup.su2QuotientMetric`,
  `LieGroup.su2RiemannianBundle`, `LieGroup.su2QuotientRiemannianBundle`: normal homogeneous
  manifold and Riemannian bundle data on `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`.

## Main results

* `LieGroup.unitaryI_mul_unitaryJ_eq_unitaryK`, `LieGroup.unitaryI_mul_unitaryJ_ne`:
  non-commutativity of `unitary ℍ[ℝ]` (`i * j = k ≠ j * i`).
* `LieGroup.isClosed_su2TorusSubgroup`, `LieGroup.su2TorusSubgroup_ne_bot`,
  `LieGroup.su2TorusSubgroup_ne_top`: topological closedness, nontriviality, and properness of
  `su2TorusSubgroup`.
* `LieGroup.su2BilinForm_symm`, `LieGroup.su2BilinForm_pos`,
  `LieGroup.su2BilinForm_adjoint_invariant`: symmetry, positive definiteness, and `Ad`-invariance
  of `su2BilinForm`.
* `LieGroup.isManifold_su2Quotient`, `LieGroup.isRiemannianSubmersion_su2QuotientMk`: smooth
  manifold and Riemannian submersion properties of `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`.
* `LieGroup.finrank_su2NormalDerivComplement`: compactness of `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`
  and exact real dimension `2` of `normalDerivComplement su2BilinForm su2TorusSubgroup`.

## References

* A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3),
  Vol. 10, Springer-Verlag, Berlin, 1987, `doi:10.1007/978-3-540-74311-8`.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics **34**, American Mathematical Society, Providence, RI, 2001,
  `doi:10.1090/gsm/034`.
* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. **13** (1966),
  459–469, `doi:10.1307/mmj/1028999604`.
* J. Milnor, *Curvatures of left invariant metrics on Lie groups*, Adv. Math. **21** (1976),
  293–329, `doi:10.1016/s0001-8708(76)80002-3`.

## Tags

quaternion, unit quaternions, SU(2), Hopf fibration, normal homogeneous space, Riemannian submersion
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology TauCeti TauCeti.Lie
open scoped ContDiff InnerProductSpace Manifold Quaternion Topology

namespace LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private local instance instStarModuleRealQuaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r x ↦ by ext <;> simp⟩

/-! ### 1. Unit quaternions `i, j, k` and the circle centralizer subgroup `su2TorusSubgroup` -/

/-- The unit quaternion `i = ⟨0, 1, 0, 0⟩` in `unitary ℍ[ℝ]`. -/
@[expose]
def unitaryI : unitary ℍ[ℝ] :=
  ⟨⟨0, 1, 0, 0⟩, by rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩

/-- Underlying quaternion value of `unitaryI`. -/
@[simp]
theorem coe_unitaryI : (unitaryI : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ := rfl

/-- The unit quaternion `j = ⟨0, 0, 1, 0⟩` in `unitary ℍ[ℝ]`. -/
@[expose]
def unitaryJ : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 1, 0⟩, by rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩

/-- Underlying quaternion value of `unitaryJ`. -/
@[simp]
theorem coe_unitaryJ : (unitaryJ : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ := rfl

/-- The unit quaternion `k = ⟨0, 0, 0, 1⟩` in `unitary ℍ[ℝ]`. -/
@[expose]
def unitaryK : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 0, 1⟩, by rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩

/-- Underlying quaternion value of `unitaryK`. -/
@[simp]
theorem coe_unitaryK : (unitaryK : ℍ[ℝ]) = ⟨0, 0, 0, 1⟩ := rfl

/-- In `unitary ℍ[ℝ]`, `unitaryI * unitaryJ = unitaryK`. -/
theorem unitaryI_mul_unitaryJ_eq_unitaryK : unitaryI * unitaryJ = unitaryK := by
  ext <;> simp

/-- `unitary ℍ[ℝ]` (`≅ SU(2)`) is non-abelian: `unitaryI * unitaryJ ≠ unitaryJ * unitaryI`. -/
theorem unitaryI_mul_unitaryJ_ne : unitaryI * unitaryJ ≠ unitaryJ * unitaryI := by
  intro h
  have hk := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).imK) h
  norm_num [coe_unitaryI, coe_unitaryJ] at hk

/-- The 1-dimensional circle subgroup `U(1) ⊆ unitary ℍ[ℝ]`, realized as the centralizer of
`{unitaryI}`. -/
@[expose]
def su2TorusSubgroup : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.centralizer ({unitaryI} : Set (unitary ℍ[ℝ]))

/-- Defining equation for `su2TorusSubgroup`. -/
theorem su2TorusSubgroup_def :
    su2TorusSubgroup = Subgroup.centralizer ({unitaryI} : Set (unitary ℍ[ℝ])) :=
  rfl

/-- `su2TorusSubgroup` is a closed subgroup of `unitary ℍ[ℝ]`. -/
theorem isClosed_su2TorusSubgroup : IsClosed (su2TorusSubgroup : Set (unitary ℍ[ℝ])) := by
  rw [su2TorusSubgroup_def]
  exact Set.isClosed_centralizer ({unitaryI} : Set (unitary ℍ[ℝ]))

/-- `su2TorusSubgroup` is nontrivial (`≠ ⊥`). -/
theorem su2TorusSubgroup_ne_bot : su2TorusSubgroup ≠ ⊥ := by
  intro hbot
  have hi_mem : unitaryI ∈ su2TorusSubgroup := by
    rw [su2TorusSubgroup_def, Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = unitaryI)
    rfl
  rw [hbot, Subgroup.mem_bot] at hi_mem
  have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hi_mem
  norm_num [coe_unitaryI] at hre

/-- `su2TorusSubgroup` is a proper subgroup (`≠ ⊤`). -/
theorem su2TorusSubgroup_ne_top : su2TorusSubgroup ≠ ⊤ := by
  intro htop
  have hj_mem : unitaryJ ∈ su2TorusSubgroup := by
    rw [htop]
    exact Subgroup.mem_top _
  rw [su2TorusSubgroup_def, Subgroup.mem_centralizer_iff] at hj_mem
  exact unitaryI_mul_unitaryJ_ne (hj_mem unitaryI rfl)

/-! ### 2. Explicit `Ad`-invariant form and normal homogeneous metric on `S³ / S¹` -/

private lemma coe_inv_toUnits (u : unitary ℍ[ℝ]) :
    (((Unitary.toUnits u)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = star (u : ℍ[ℝ]) := by
  rw [← map_inv, ← Unitary.star_eq_inv, Unitary.val_toUnits_apply, Unitary.coe_star]

private def su2EmbedCLM :
    GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  let _ : NormedAddCommGroup (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :=
    inferInstanceAs (NormedAddCommGroup ℍ[ℝ])
  let _ : NormedSpace ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :=
    inferInstanceAs (NormedSpace ℝ ℍ[ℝ])
  let _ : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :=
    (groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)).symm.finiteDimensional
  (groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)).toLinearMap
    |>.toContinuousLinearMap.comp
    ((Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ).groupLieAlgebraMap
      (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]))

private lemma su2EmbedCLM_apply (v : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :
    su2EmbedCLM v = groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)
      ((Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ).groupLieAlgebraMap
        (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) v) :=
  rfl

private lemma su2EmbedCLM_injective : Injective su2EmbedCLM := by
  intro u v huv
  apply ((Unitary.isImmersion_toUnits (R := ℍ[ℝ])).isImmersionAt 1).mfderiv_injective (by simp)
  rw [← MonoidHom.groupLieAlgebraMap_apply, ← MonoidHom.groupLieAlgebraMap_apply]
  exact (groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)).injective huv

private lemma su2EmbedCLM_adjoint (u : unitary ℍ[ℝ])
    (z : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :
    su2EmbedCLM (adjointContinuousLinearMap u z) =
      (u : ℍ[ℝ]) * su2EmbedCLM z * (((Unitary.toUnits u)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
  let φ : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ := Unitary.toUnits
  have had := φ.groupLieAlgebraMap_adjointContinuousLinearMap
    (I := 𝓘(ℝ, ℍ[ℝ])) (J := Unitary.model ℍ[ℝ]) u z
  rw [su2EmbedCLM_apply]
  have h1 : groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)
        (φ.groupLieAlgebraMap (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (adjointContinuousLinearMap u z)) =
      groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)
        (tangentAd (I := 𝓘(ℝ, ℍ[ℝ])) (φ u)
          (φ.groupLieAlgebraMap (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) z)) := by
    simpa only [tangentAd_apply] using
      congrArg (groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ)) had
  exact h1.trans (tangentAd_units (R := ℍ[ℝ]) (φ u) (su2EmbedCLM z))

/-- Explicit `Ad(unitary ℍ[ℝ])`-invariant symmetric positive-definite bilinear form on
`GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])`, constructed without Haar integration by
pulling back the Euclidean inner product on `ℍ[ℝ]` along the inclusion differential into `ℍ[ℝ]ˣ`. -/
def su2BilinForm :
    GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ]) →L[ℝ]
      GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ]) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ su2EmbedCLM).comp ((innerSL ℝ).comp su2EmbedCLM)

/-- Symmetry of `su2BilinForm`. -/
theorem su2BilinForm_symm (v w : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :
    su2BilinForm v w = su2BilinForm w v := by
  change inner ℝ (su2EmbedCLM v) (su2EmbedCLM w) = inner ℝ (su2EmbedCLM w) (su2EmbedCLM v)
  exact real_inner_comm _ _

/-- Positive definiteness of `su2BilinForm`. -/
theorem su2BilinForm_pos {v : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])} (hv : v ≠ 0) :
    0 < su2BilinForm v v := by
  change 0 < inner ℝ (su2EmbedCLM v) (su2EmbedCLM v)
  exact real_inner_self_pos.mpr fun h0 ↦ hv (su2EmbedCLM_injective (h0.trans (map_zero _).symm))

/-- `Ad(unitary ℍ[ℝ])`-invariance of `su2BilinForm`. -/
theorem su2BilinForm_adjoint_invariant (u : unitary ℍ[ℝ])
    (v w : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :
    su2BilinForm (adjointContinuousLinearMap u v) (adjointContinuousLinearMap u w) =
      su2BilinForm v w := by
  -- Step 1: Conjugation by `u` on `ℍ[ℝ]` is a linear isometry since `‖u‖ = ‖(toUnits u)⁻¹‖ = 1`.
  have hu_norm : ‖(u : ℍ[ℝ])‖ = 1 := by
    have hsp := (Quaternion.mem_unitary_iff_mem_sphere_zero_one (u : ℍ[ℝ])).mp u.property
    rwa [Metric.mem_sphere, dist_zero_right] at hsp
  have hinv_norm : ‖(((Unitary.toUnits u)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])‖ = 1 := by
    rw [coe_inv_toUnits, norm_star, hu_norm]
  let conjL : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    { toLinearMap :=
        { toFun := fun x ↦ (u : ℍ[ℝ]) * x * (((Unitary.toUnits u)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
          map_add' := fun x y ↦ by rw [mul_add, add_mul]
          map_smul' := fun r x ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      norm_map' := fun x ↦ by
        change ‖(u : ℍ[ℝ]) * x * (((Unitary.toUnits u)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])‖ = ‖x‖
        rw [norm_mul, norm_mul, hu_norm, hinv_norm, one_mul, mul_one] }
  -- Step 2: Intertwine `adjointContinuousLinearMap u` with `conjL` via `su2EmbedCLM_adjoint`.
  change inner ℝ (su2EmbedCLM (adjointContinuousLinearMap u v))
      (su2EmbedCLM (adjointContinuousLinearMap u w)) =
    inner ℝ (su2EmbedCLM v) (su2EmbedCLM w)
  rw [su2EmbedCLM_adjoint u v, su2EmbedCLM_adjoint u w]
  exact conjL.inner_map_map (su2EmbedCLM v) (su2EmbedCLM w)

private local instance instFiniteDimensionalUnitaryModel :
    FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, ℍ[ℝ])) (unitarySubgroup ℍ[ℝ]ˣ)).toSubmodule :=
  inferInstance

/-- Concrete charted-space structure on the compact non-abelian homogeneous space
`unitary ℍ[ℝ] ⧸ su2TorusSubgroup` (`≅ SU(2) / U(1) ≅ S²`). -/
@[instance_reducible]
def su2QuotientChartedSpace :
    ChartedSpace (normalDerivComplement su2BilinForm su2TorusSubgroup)
      (unitary ℍ[ℝ] ⧸ su2TorusSubgroup) :=
  homogeneousChartedSpace isClosed_su2TorusSubgroup
    (normalDerivComplement su2BilinForm su2TorusSubgroup)
    (isCompl_lieSubalgebraOfSubgroup_normalDerivComplement
      su2BilinForm su2BilinForm_symm (fun _ ↦ su2BilinForm_pos) su2TorusSubgroup)

attribute [local instance] su2QuotientChartedSpace

/-- `unitary ℍ[ℝ] ⧸ su2TorusSubgroup` is a smooth manifold under `su2QuotientChartedSpace`. -/
theorem isManifold_su2Quotient :
    IsManifold 𝓘(ℝ, normalDerivComplement su2BilinForm su2TorusSubgroup) ∞
      (unitary ℍ[ℝ] ⧸ su2TorusSubgroup) :=
  isManifold_homogeneousSpace isClosed_su2TorusSubgroup
    (normalDerivComplement su2BilinForm su2TorusSubgroup)
    (isCompl_lieSubalgebraOfSubgroup_normalDerivComplement
      su2BilinForm su2BilinForm_symm (fun _ ↦ su2BilinForm_pos) su2TorusSubgroup)

attribute [local instance] isManifold_su2Quotient

/-- Concrete normal homogeneous smooth Riemannian metric on `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`. -/
def su2QuotientMetric :
    ContMDiffRiemannianMetric
      𝓘(ℝ, normalDerivComplement su2BilinForm su2TorusSubgroup) ∞
      (normalDerivComplement su2BilinForm su2TorusSubgroup)
      (fun y : unitary ℍ[ℝ] ⧸ su2TorusSubgroup ↦
        TangentSpace 𝓘(ℝ, normalDerivComplement su2BilinForm su2TorusSubgroup) y) :=
  normalHomogeneousMetric su2BilinForm su2BilinForm_symm (fun _ ↦ su2BilinForm_pos)
    su2BilinForm_adjoint_invariant isClosed_su2TorusSubgroup

/-- Left-invariant (hence bi-invariant) Riemannian bundle on `unitary ℍ[ℝ]` from `su2BilinForm`. -/
@[instance_reducible]
def su2RiemannianBundle :
    RiemannianBundle (fun x : unitary ℍ[ℝ] ↦ TangentSpace (Unitary.model ℍ[ℝ]) x) :=
  ⟨(leftInvariantMetric (I := Unitary.model ℍ[ℝ]) (m := ∞) (n := ∞) (by simp)
    su2BilinForm su2BilinForm_symm (fun _ ↦ su2BilinForm_pos)).toRiemannianMetric⟩

attribute [local instance] su2RiemannianBundle

/-- Normal homogeneous Riemannian bundle on `unitary ℍ[ℝ] ⧸ su2TorusSubgroup`. -/
@[expose, instance_reducible]
def su2QuotientRiemannianBundle :
    RiemannianBundle (fun y : unitary ℍ[ℝ] ⧸ su2TorusSubgroup ↦
      TangentSpace 𝓘(ℝ, normalDerivComplement su2BilinForm su2TorusSubgroup) y) :=
  ⟨su2QuotientMetric.toRiemannianMetric⟩

attribute [local instance] su2QuotientRiemannianBundle

/-- The Hopf quotient projection `unitary ℍ[ℝ] → unitary ℍ[ℝ] ⧸ su2TorusSubgroup` is a Riemannian
submersion onto `su2QuotientMetric`. -/
theorem isRiemannianSubmersion_su2QuotientMk :
    IsRiemannianSubmersion (Unitary.model ℍ[ℝ])
      𝓘(ℝ, normalDerivComplement su2BilinForm su2TorusSubgroup)
      (QuotientGroup.mk : unitary ℍ[ℝ] → unitary ℍ[ℝ] ⧸ su2TorusSubgroup) :=
  isRiemannianSubmersion_quotientMk su2BilinForm su2BilinForm_symm
    (fun _ ↦ su2BilinForm_pos) su2BilinForm_adjoint_invariant isClosed_su2TorusSubgroup

/-! ### 3. Real dimensions of `su(2)`, `u(1)`, and the normal complement -/

private lemma adjoint_eq_self_of_mem_centralizer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {K : Subgroup G} {g : G} (hg : g ∈ Subgroup.centralizer (K : Set G))
    {w : GroupLieAlgebra I G} (hw : w ∈ tangentSubalgebra (I := I) K) :
    adjointContinuousLinearMap (I := I) g w = w := by
  let h₁ : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let eL := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have heqD : (leftInvariantDerivationEquivGroupLieAlgebra h₁).symm w = eL.symm w :=
    (leftInvariantDerivationEquivGroupLieAlgebra h₁).injective (by simp [eL])
  have hD : eL.symm w ∈ lieSubalgebraOfSubgroup (I := I) K := by
    rwa [← heqD, ← mem_tangentSubalgebra_iff]
  have hAdD := Ad_apply_eq_self_of_mem_centralizer hg hD
  have htw := leftInvariantDerivationLieEquivGroupLieAlgebra_Ad (I := I) g (eL.symm w)
  have hw_eq : leftInvariantDerivationLieEquivGroupLieAlgebra
      BoundarylessManifold.isInteriorPoint (eL.symm w) = w := eL.apply_symm_apply w
  rw [hAdD, hw_eq, tangentAd_apply] at htw
  exact htw.symm

private lemma quaternion_eq_zero_of_conj_unitaryI {q : ℍ[ℝ]} (hre : q.re = 0) (himI : q.imI = 0)
    (hconj : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * q * ⟨0, -1, 0, 0⟩ = q) : q = 0 := by
  have hJ := congrArg QuaternionAlgebra.imJ hconj
  have hK := congrArg QuaternionAlgebra.imK hconj
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul] at hJ hK
  ext
  · exact hre
  · exact himI
  · change q.imJ = 0; norm_num at hJ; linarith
  · change q.imK = 0; norm_num at hK; linarith

private lemma finrank_groupLieAlgebra_su2 :
    Module.finrank ℝ (GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) = 3 := by
  let _ : LieRing ℍ[ℝ] := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ ℍ[ℝ] := LieAlgebra.ofAssociativeAlgebra
  let e_skew : skewAdjoint ℍ[ℝ] ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x.1.imI, x.1.imJ, x.1.imK]
      invFun := fun v ↦ ⟨⟨0, v 0, v 1, v 2⟩, by
        rw [skewAdjoint.mem_iff, QuaternionAlgebra.star_mk]
        ext <;> simp⟩
      left_inv := fun x ↦ by
        have hre : x.1.re = 0 := by
          have h := congrArg QuaternionAlgebra.re (skewAdjoint.mem_iff.mp x.2)
          rw [Quaternion.re_star, Quaternion.re_neg] at h
          linarith
        ext <;> simp [hre]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  let e_u := unitsLieAlgebraLieEquiv (R := ℍ[ℝ])
  let 𝔩 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, ℍ[ℝ])) (unitarySubgroup ℍ[ℝ]ˣ)).toSubmodule
  let e_𝔩 : skewAdjoint ℍ[ℝ] ≃ₗ[ℝ] 𝔩 :=
    { toFun := fun x ↦ ⟨e_u.symm x.1,
        (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint x.1).mpr x.2⟩
      invFun := fun z ↦ ⟨e_u z.1,
        (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint _).mp (by
          have hz : z.1 ∈ lieSubalgebraOfSubgroup (unitarySubgroup ℍ[ℝ]ˣ) := z.2
          rwa [e_u.symm_apply_apply])⟩
      left_inv := fun x ↦ Subtype.ext (e_u.apply_symm_apply x.1)
      right_inv := fun z ↦ Subtype.ext (e_u.symm_apply_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e_u.symm x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e_u.symm r x.1) }
  rw [(groupLieAlgebraEquivModelVectorSpace
      (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ])).finrank_eq,
    ← e_𝔩.finrank_eq, e_skew.finrank_eq, Module.finrank_fin_fun]

private lemma unitsLieAlgebraLieEquiv_eq_eval
    (h₁_R : 𝓘(ℝ, ℍ[ℝ]).IsInteriorPoint (1 : ℍ[ℝ]ˣ))
    (D : LeftInvariantDerivation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    let _ : LieRing ℍ[ℝ] := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℝ ℍ[ℝ] := LieAlgebra.ofAssociativeAlgebra
    (show ℍ[ℝ] from leftInvariantDerivationLieEquivGroupLieAlgebra h₁_R D) =
      unitsLieAlgebraLieEquiv (R := ℍ[ℝ]) D := by
  dsimp only
  let _ : LieRing ℍ[ℝ] := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ ℍ[ℝ] := LieAlgebra.ofAssociativeAlgebra
  have heq_pt : h₁_R = BoundarylessManifold.isInteriorPoint := Subsingleton.elim _ _
  subst heq_pt
  rw [unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply]

private lemma su2EmbedCLM_re_eq_zero (v : GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :
    (su2EmbedCLM v).re = 0 := by
  let _ : LieRing ℍ[ℝ] := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ ℍ[ℝ] := LieAlgebra.ofAssociativeAlgebra
  let φ : ContMDiffMonoidMorphism (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ (unitary ℍ[ℝ]) ℍ[ℝ]ˣ :=
    ⟨Unitary.toUnits, Unitary.contMDiff_toUnits⟩
  let h₁_u := ContMDiffMul.isInteriorPoint
    (I := Unitary.model ℍ[ℝ]) (n := ∞) (by simp) (1 : unitary ℍ[ℝ])
  let h₁_R := ContMDiffMul.isInteriorPoint
    (I := 𝓘(ℝ, ℍ[ℝ])) (n := ∞) (by simp) (1 : ℍ[ℝ]ˣ)
  let e_u := leftInvariantDerivationLieEquivGroupLieAlgebra h₁_u
  -- Step 1: Map `v` into `lieSubalgebraOfSubgroup (unitarySubgroup ℍ[ℝ]ˣ)` and hence `skewAdjoint`.
  have hmem_u : lieMap φ (e_u.symm v) ∈
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, ℍ[ℝ])) (unitarySubgroup ℍ[ℝ]ˣ) := by
    apply range_lieMap_le_lieSubalgebraOfSubgroup φ
    · rintro _ ⟨u, rfl⟩
      exact mem_unitary_units_iff.mpr u.2
    · exact ⟨e_u.symm v, rfl⟩
  let z : ℍ[ℝ] := unitsLieAlgebraLieEquiv (R := ℍ[ℝ]) (lieMap φ (e_u.symm v))
  have hskew : z ∈ skewAdjoint ℍ[ℝ] := by
    rw [← unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint]
    simpa only [z, LieEquiv.symm_apply_apply] using hmem_u
  -- Step 2: Identify `su2EmbedCLM v` with `z` and conclude `(su2EmbedCLM v).re = 0`.
  have hlieMap : (show ℍ[ℝ] from leftInvariantDerivationLieEquivGroupLieAlgebra h₁_R
      (lieMap φ (e_u.symm v))) = su2EmbedCLM v := by
    have hl := (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ (e_u.symm v)).trans
      (congrArg (mfderiv (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) φ 1) (e_u.apply_symm_apply v))
    rw [su2EmbedCLM_apply]
    have hmap : φ.toMonoidHom.groupLieAlgebraMap (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) v =
        mfderiv (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) φ 1 v :=
      φ.toMonoidHom.groupLieAlgebraMap_apply (Unitary.model ℍ[ℝ]) v
    exact hl.trans hmap.symm
  have heq_z : su2EmbedCLM v = z :=
    hlieMap.symm.trans (unitsLieAlgebraLieEquiv_eq_eval h₁_R (lieMap φ (e_u.symm v)))
  rw [heq_z]
  have hre := congrArg QuaternionAlgebra.re (skewAdjoint.mem_iff.mp hskew)
  rw [Quaternion.re_star, Quaternion.re_neg] at hre
  linarith

private lemma finrank_tangentSubalgebra_su2TorusSubgroup_le_one :
    Module.finrank ℝ (tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) ≤ 1 := by
  let _ : FiniteDimensional ℝ (GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :=
    (groupLieAlgebraEquivModelVectorSpace
      (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ])).symm.finiteDimensional
  -- Step 1: `unitaryI` centralizes `su2TorusSubgroup`, so `Ad unitaryI` fixes `tangentSubalgebra`.
  have hi_cent : unitaryI ∈ Subgroup.centralizer (su2TorusSubgroup : Set (unitary ℍ[ℝ])) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    rw [su2TorusSubgroup_def] at hk
    exact ((Subgroup.mem_centralizer_iff.mp hk) unitaryI rfl).symm
  -- Step 2: Project `tangentSubalgebra` onto the `imI` coordinate and prove injectivity.
  let projImI : (tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (su2EmbedCLM v.1).imI
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun r u ↦ by simp [map_smul] }
  have hproj_inj : Injective projImI := by
    intro u v huv
    have hsub : (su2EmbedCLM (u - v).1).imI = 0 := by
      simpa [projImI, map_sub] using sub_eq_zero.mpr huv
    let w := (u - v).1
    have hAd_fix : adjointContinuousLinearMap unitaryI w = w :=
      adjoint_eq_self_of_mem_centralizer hi_cent (u - v).2
    have hconj_w : (unitaryI : ℍ[ℝ]) * su2EmbedCLM w *
        (((Unitary.toUnits unitaryI)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = su2EmbedCLM w := by
      rw [← su2EmbedCLM_adjoint unitaryI w, hAd_fix]
    have hinvI : (((Unitary.toUnits unitaryI)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = ⟨0, -1, 0, 0⟩ := by
      rw [coe_inv_toUnits]
      ext <;> simp [coe_unitaryI]
    rw [coe_unitaryI, hinvI] at hconj_w
    have hιw0 : su2EmbedCLM w = 0 :=
      quaternion_eq_zero_of_conj_unitaryI (su2EmbedCLM_re_eq_zero w) hsub hconj_w
    exact sub_eq_zero.mp (Subtype.ext (su2EmbedCLM_injective (hιw0.trans (map_zero _).symm)))
  exact (LinearMap.finrank_le_finrank_of_injective hproj_inj).trans (by simp)

private lemma one_le_finrank_tangentSubalgebra_su2TorusSubgroup :
    1 ≤ Module.finrank ℝ (tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) := by
  -- Step 1: Construct the 1-parameter subgroup `t ↦ cos t + i sin t` landing in `su2TorusSubgroup`.
  let γ : ContinuousMonoidHom (Multiplicative ℝ) (unitary ℍ[ℝ]) :=
    { toFun := fun t ↦
        ⟨⟨Real.cos (Multiplicative.toAdd t), Real.sin (Multiplicative.toAdd t), 0, 0⟩, by
          rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
          simp [Real.cos_sq_add_sin_sq]⟩
      map_one' := by ext <;> simp
      map_mul' := fun s t ↦ by
        ext <;> simp [toAdd_mul, Real.cos_add, Real.sin_add] <;> ring
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlin : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0, 0⟩ : ℍ[ℝ])) := by
          have heq : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0, 0⟩ : ℍ[ℝ])) =
              fun p ↦ p.1 • (1 : ℍ[ℝ]) + p.2 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
            funext p; ext <;> simp
          rw [heq]
          exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
        exact hlin.comp ((Real.continuous_cos.comp continuous_toAdd).prodMk
          (Real.continuous_sin.comp continuous_toAdd)) }
  -- Step 2: Differentiate `γ` to obtain a nonzero element of `tangentSubalgebra su2TorusSubgroup`.
  obtain ⟨X₀, hX₀⟩ := oneParameterSubgroup_surjective
    (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ]) γ
  have hX₀_mem : X₀ ∈ lieSubalgebraOfSubgroup (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup := by
    apply mem_lieSubalgebraOfSubgroup_of_forall
    intro t
    have ht : lieExp (t • X₀) = γ (Multiplicative.ofAdd t) := by
      simpa [oneParameterSubgroup_apply] using DFunLike.congr_fun hX₀ (Multiplicative.ofAdd t)
    rw [ht, su2TorusSubgroup_def, Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = unitaryI)
    ext <;> simp [γ, coe_unitaryI]
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have ht := DFunLike.congr_fun hX₀ (Multiplicative.ofAdd (Real.pi / 2))
    rw [h0, oneParameterSubgroup_apply, smul_zero, lieExp_zero] at ht
    have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) ht
    simp [γ, Real.cos_pi_div_two] at hre
  let e_u := leftInvariantDerivationEquivGroupLieAlgebra
    (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ]) BoundarylessManifold.isInteriorPoint
  have heX₀_mem : e_u X₀ ∈ tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup := by
    rw [mem_tangentSubalgebra_iff, e_u.symm_apply_apply]; exact hX₀_mem
  have heX₀_ne : (⟨e_u X₀, heX₀_mem⟩ :
      tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) ≠ 0 :=
    fun h0 ↦ hX₀_ne (e_u.injective ((congrArg Subtype.val h0).trans (map_zero e_u).symm))
  have hnt : Nontrivial (tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) :=
    ⟨⟨⟨e_u X₀, heX₀_mem⟩, 0, heX₀_ne⟩⟩
  exact Module.finrank_pos

private lemma finrank_tangentSubalgebra_su2TorusSubgroup :
    Module.finrank ℝ (tangentSubalgebra (I := Unitary.model ℍ[ℝ]) su2TorusSubgroup) = 1 :=
  le_antisymm finrank_tangentSubalgebra_su2TorusSubgroup_le_one
    one_le_finrank_tangentSubalgebra_su2TorusSubgroup

/-- The model space `normalDerivComplement su2BilinForm su2TorusSubgroup` of the compact
non-abelian normal homogeneous space `unitary ℍ[ℝ] ⧸ su2TorusSubgroup` has real dimension `2`. -/
theorem finrank_su2NormalDerivComplement :
    CompactSpace (unitary ℍ[ℝ] ⧸ su2TorusSubgroup) ∧
      Module.finrank ℝ (normalDerivComplement su2BilinForm su2TorusSubgroup) = 2 := by
  let _ : CompactSpace (unitary ℍ[ℝ]) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  refine ⟨inferInstance, ?_⟩
  let _ : FiniteDimensional ℝ (GroupLieAlgebra (Unitary.model ℍ[ℝ]) (unitary ℍ[ℝ])) :=
    (groupLieAlgebraEquivModelVectorSpace
      (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ])).symm.finiteDimensional
  have hcompl := isCompl_tangentSubalgebra_normalComplement
    su2BilinForm su2BilinForm_symm (fun _ ↦ su2BilinForm_pos) su2TorusSubgroup
  have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_tangentSubalgebra_su2TorusSubgroup, finrank_groupLieAlgebra_su2] at hadd
  let e_u := leftInvariantDerivationEquivGroupLieAlgebra
    (I := Unitary.model ℍ[ℝ]) (G := unitary ℍ[ℝ]) BoundarylessManifold.isInteriorPoint
  have heq_q : Module.finrank ℝ (normalDerivComplement su2BilinForm su2TorusSubgroup) =
      Module.finrank ℝ (normalComplement su2BilinForm su2TorusSubgroup) := by
    let equiv_q : normalDerivComplement su2BilinForm su2TorusSubgroup ≃ₗ[ℝ]
        normalComplement su2BilinForm su2TorusSubgroup :=
      LinearEquiv.ofBijective
        ((e_u.toLinearMap.comp (normalDerivComplement _ _).subtype).codRestrict _ fun x ↦
          mem_normalDerivComplement_iff.mp x.2)
        ⟨fun x y hxy ↦ Subtype.ext (e_u.injective (congrArg Subtype.val hxy)),
          fun y ↦ ⟨⟨e_u.symm y.1, by
              rw [mem_normalDerivComplement_iff, e_u.apply_symm_apply]; exact y.2⟩,
            Subtype.ext (e_u.apply_symm_apply y.1)⟩⟩
    exact equiv_q.finrank_eq
  omega

end LieGroup

end
