/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Series
import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Universal
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Quotient Maps, Completions, and Projective Tensor Products

This module develops topological quotient map characterizations for continuous linear maps,
permanence of open and quotient maps under locally convex projective tensor products and separated
uniform completions, and surjectivity of completed quotient maps on first-countable (in particular
pseudometrizable) polynormable spaces.

## Main declarations

- **Topological quotient maps for continuous linear maps**:
  `ContinuousLinearMap.isOpenMap_of_isQuotientMap`,
  `ContinuousLinearMap.isQuotientMap_iff_isOpenMap_and_surjective`,
  `ContinuousLinearMap.isOpenMap_iff_forall_nhds_zero`,
  `ContinuousLinearMap.isQuotientMap_rangeFactorization_iff_isOpenMap`,
  `ContinuousLinearMap.isQuotientMap_rangeFactorization_iff_forall_nhds_zero`,
  `ContinuousLinearMap.firstCountableTopology_of_isQuotientMap`.
- **Algebraic projective tensor products preserve open and quotient maps**:
  `LocallyConvex.ProjectiveTensor.surjective_map`,
  `LocallyConvex.ProjectiveTensor.isOpenMap_map`,
  `LocallyConvex.ProjectiveTensor.isQuotientMap_map`.
- **Completions of open and quotient continuous linear maps**:
  `ContinuousLinearMap.denseRange_completion`,
  `ContinuousLinearMap.isOpenMap_rangeFactorization_completion`,
  `ContinuousLinearMap.isQuotientMap_rangeFactorization_completion`,
  `ContinuousLinearMap.surjective_completion_of_isQuotientMap_of_firstCountable`,
  `ContinuousLinearMap.isQuotientMap_completion_of_firstCountable`.
- **Completed projective tensor products of quotient maps**:
  `LocallyConvex.CompletedProjectiveTensor.denseRange_map`,
  `LocallyConvex.CompletedProjectiveTensor.isOpenMap_rangeFactorization_map`,
  `LocallyConvex.CompletedProjectiveTensor.isQuotientMap_rangeFactorization_map`,
  `LocallyConvex.CompletedProjectiveTensor.surjective_map_of_isQuotientMap_of_firstCountable`,
  `LocallyConvex.CompletedProjectiveTensor.isQuotientMap_map_of_firstCountable`,
  `LocallyConvex.CompletedProjectiveTensor.isQuotientMap_map_of_pseudoMetrizableSpace`.

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels*, Ch. 43, Prop. 43.9 (and
  Prop. C.2.3.7 / C.2.3.15): preservation of topological homomorphisms and quotient maps by the
  projective tensor product and its completion, with surjectivity in the metrizable case.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Topological quotient maps for continuous linear maps -/

namespace ContinuousLinearMap

section QuotientMapDomainGroup

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every continuous linear quotient map out of a topological additive group is an open map. -/
theorem isOpenMap_of_isQuotientMap (T : E →L[𝕜] F) (hT : Topology.IsQuotientMap T) :
    IsOpenMap T :=
  (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := T) hT).isOpenMap

/-- A continuous linear map out of a topological additive group is a topological quotient map if and
only if it is both open and surjective. -/
theorem isQuotientMap_iff_isOpenMap_and_surjective (T : E →L[𝕜] F) :
    Topology.IsQuotientMap T ↔ IsOpenMap T ∧ Function.Surjective T :=
  ⟨fun hT ↦ ⟨T.isOpenMap_of_isQuotientMap hT, hT.surjective⟩,
    fun ⟨hopen, hsurj⟩ ↦ IsOpenQuotientMap.isQuotientMap ⟨hsurj, T.continuous, hopen⟩⟩

/-- The target of a continuous linear quotient map from a first-countable topological additive group
is again first-countable. -/
theorem firstCountableTopology_of_isQuotientMap [FirstCountableTopology E]
    (T : E →L[𝕜] F) (hT : Topology.IsQuotientMap T) :
    FirstCountableTopology F := by
  have hopen : IsOpenQuotientMap T :=
    AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := T) hT
  exact ⟨hT.surjective.forall.mpr fun x ↦ hopen.map_nhds_eq x ▸ inferInstance⟩

/-- For a continuous linear map out of a topological additive group, the range factorization
`Set.rangeFactorization T` is a topological quotient map if and only if it is an open map. -/
theorem isQuotientMap_rangeFactorization_iff_isOpenMap (T : E →L[𝕜] F) :
    Topology.IsQuotientMap (Set.rangeFactorization T) ↔ IsOpenMap (Set.rangeFactorization T) := by
  let R : AddSubgroup F := T.toAddMonoidHom.range
  let TR : E →+ R := T.toAddMonoidHom.rangeRestrict
  let e : Set.range T ≃ₜ R := Homeomorph.setCongr (AddMonoidHom.coe_range T.toAddMonoidHom).symm
  have hcomp : (TR : E → R) = e ∘ Set.rangeFactorization T := rfl
  have hcomp' : Set.rangeFactorization T = e.symm ∘ TR := by ext x; rfl
  have hTR_cont : Continuous TR := T.continuous.subtype_mk _
  have hTR_surj : Function.Surjective TR := T.toAddMonoidHom.rangeRestrict_surjective
  constructor
  · intro hq
    have hTR_q : Topology.IsQuotientMap TR := hcomp ▸ e.isQuotientMap.comp hq
    have hTR_o : IsOpenMap TR := (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hTR_q).isOpenMap
    exact hcomp' ▸ e.symm.isOpenMap.comp hTR_o
  · intro ho
    have hTR_o : IsOpenMap TR := hcomp ▸ e.isOpenMap.comp ho
    have hTR_q : Topology.IsQuotientMap TR :=
      IsOpenQuotientMap.isQuotientMap ⟨hTR_surj, hTR_cont, hTR_o⟩
    exact hcomp' ▸ e.symm.isQuotientMap.comp hTR_q

end QuotientMapDomainGroup

section QuotientMapBothGroups

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- A continuous linear map between topological additive groups is an open map if and only if it
maps every neighborhood of `0` in the domain to a neighborhood of `0` in the codomain. -/
theorem isOpenMap_iff_forall_nhds_zero (T : E →L[𝕜] F) :
    IsOpenMap T ↔ ∀ U ∈ 𝓝 (0 : E), T '' U ∈ 𝓝 (0 : F) := by
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := T)]
  refine ⟨fun h U hU ↦ h (Filter.mem_map.mpr (Filter.mem_of_superset hU
    (Set.subset_preimage_image T U))), fun h s hs ↦ ?_⟩
  exact Filter.mem_of_superset (h (T ⁻¹' s) (Filter.mem_map.mp hs)) (Set.image_preimage_subset T s)

/-- For a continuous linear map between topological additive groups, `Set.rangeFactorization T` is a
topological quotient map if and only if the image of every neighborhood of `0` in `E` is a
neighborhood of `0` in `Set.range T`. -/
theorem isQuotientMap_rangeFactorization_iff_forall_nhds_zero (T : E →L[𝕜] F) :
    Topology.IsQuotientMap (Set.rangeFactorization T) ↔
      ∀ U ∈ 𝓝 (0 : E),
        ((↑) : Set.range T → F) ⁻¹' (T '' U) ∈
          𝓝 (⟨0, Set.mem_range.mpr ⟨0, map_zero T⟩⟩ : Set.range T) := by
  let R : AddSubgroup F := T.toAddMonoidHom.range
  let TR : E →+ R := T.toAddMonoidHom.rangeRestrict
  let e : Set.range T ≃ₜ R := Homeomorph.setCongr (AddMonoidHom.coe_range T.toAddMonoidHom).symm
  have hcomp : (TR : E → R) = e ∘ Set.rangeFactorization T := rfl
  have hcomp' : Set.rangeFactorization T = e.symm ∘ TR := by ext x; rfl
  have hiff : Topology.IsQuotientMap (Set.rangeFactorization T) ↔ IsOpenMap TR := by
    rw [T.isQuotientMap_rangeFactorization_iff_isOpenMap]
    exact ⟨fun h ↦ hcomp ▸ e.isOpenMap.comp h, fun h ↦ hcomp' ▸ e.symm.isOpenMap.comp h⟩
  have hTR_open : IsOpenMap TR ↔ ∀ U ∈ 𝓝 (0 : E), TR '' U ∈ 𝓝 (0 : R) := by
    rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := TR)]
    refine ⟨fun h U hU ↦ h (Filter.mem_map.mpr (Filter.mem_of_superset hU
      (Set.subset_preimage_image TR U))), fun h s hs ↦ ?_⟩
    exact Filter.mem_of_superset (h (TR ⁻¹' s) (Filter.mem_map.mp hs))
      (Set.image_preimage_subset TR s)
  rw [hiff, hTR_open]
  refine forall₂_congr fun U _ ↦ ?_
  have he0 : (0 : R) = e ⟨0, Set.mem_range.mpr ⟨0, map_zero T⟩⟩ := Subtype.ext rfl
  rw [he0, ← e.map_nhds_eq, Filter.mem_map]
  have hpre : e ⁻¹' (TR '' U) = ((↑) : Set.range T → F) ⁻¹' (T '' U) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, congr_arg Subtype.val hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext hxy⟩
  rw [hpre]

end QuotientMapBothGroups

end ContinuousLinearMap

/-! ### Projective tensor products preserve open and quotient maps -/

namespace LocallyConvex.ProjectiveTensor

section SurjectiveMap

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

/-- The projective tensor product of two surjective continuous linear maps is surjective. -/
theorem surjective_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Function.Surjective T₁) (hT₂ : Function.Surjective T₂) :
    Function.Surjective (map T₁ T₂) := fun v ↦ by
  obtain ⟨z, hz⟩ := TensorProduct.map_surjective (R := 𝕜) hT₁ hT₂ v.toTensorProduct
  exact ⟨⟨z⟩, ext hz⟩

end SurjectiveMap

section QuotientMap

private lemma linearMap_image_absConvexHull {𝕜 A B : Type*} [RCLike 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
    (f : A →ₗ[𝕜] B) (s : Set A) :
    f '' absConvexHull 𝕜 s = absConvexHull 𝕜 (f '' s) := by
  refine subset_antisymm ?_ ?_
  · rw [Set.image_subset_iff]
    refine absConvexHull_min (fun z hz ↦ subset_absConvexHull ⟨z, hz, rfl⟩)
      ⟨balanced_iff_smul_mem.mpr fun c hc z hz ↦ by
        change f (c • z) ∈ absConvexHull 𝕜 (f '' s)
        rw [map_smul]
        exact (balanced_absConvexHull (𝕜 := 𝕜)).smul_mem hc hz,
        (convex_absConvexHull (𝕜 := 𝕜)).linear_preimage f⟩
  · refine absConvexHull_min (Set.image_mono subset_absConvexHull)
      ⟨balanced_iff_smul_mem.mpr fun c hc u hu ↦ by
        rcases hu with ⟨z, hz, rfl⟩
        exact ⟨c • z, (balanced_absConvexHull (𝕜 := 𝕜)).smul_mem hc hz, map_smul f c z⟩,
        (convex_absConvexHull (𝕜 := 𝕜)).linear_image f⟩

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [PolynormableSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [PolynormableSpace 𝕜 F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]

/-- Over `[RCLike 𝕜]`, the projective tensor product of two open continuous linear maps between
polynormable spaces is an open map. -/
theorem isOpenMap_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : IsOpenMap T₁) (hT₂ : IsOpenMap T₂) :
    IsOpenMap (map T₁ T₂) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₁
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₂
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F₁
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F₂
  rw [ContinuousLinearMap.isOpenMap_iff_forall_nhds_zero]
  intro W hW
  have hbasisE := hasBasis_nhds_zero_absConvexHull (𝕜 := 𝕜)
    (𝓝 (0 : E₁)).basis_sets (𝓝 (0 : E₂)).basis_sets
  have hbasisF := hasBasis_nhds_zero_absConvexHull (𝕜 := 𝕜)
    (𝓝 (0 : F₁)).basis_sets (𝓝 (0 : F₂)).basis_sets
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hUV⟩ := hbasisE.mem_iff.mp hW
  have hT₁U : T₁ '' U ∈ 𝓝 (0 : F₁) := (T₁.isOpenMap_iff_forall_nhds_zero.mp hT₁) U hU
  have hT₂V : T₂ '' V ∈ 𝓝 (0 : F₂) := (T₂.isOpenMap_iff_forall_nhds_zero.mp hT₂) V hV
  have himg_tmul : (map T₁ T₂) '' Set.image2 (fun x y ↦ tmul 𝕜 E₁ E₂ x y) U V =
      Set.image2 (fun x y ↦ tmul 𝕜 F₁ F₂ x y) (T₁ '' U) (T₂ '' V) := by
    ext z
    simp only [Set.mem_image, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨T₁ x, ⟨x, hx, rfl⟩, T₂ y, ⟨y, hy, rfl⟩, (map_tmul T₁ T₂ x y).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨tmul 𝕜 E₁ E₂ x y, ⟨x, hx, y, hy, rfl⟩, map_tmul T₁ T₂ x y⟩
  have hmem : absConvexHull 𝕜
      (Set.image2 (fun x y ↦ tmul 𝕜 F₁ F₂ x y) (T₁ '' U) (T₂ '' V)) ∈
      𝓝 (0 : ProjectiveTensor 𝕜 F₁ F₂) :=
    hbasisF.mem_of_mem (i := (T₁ '' U, T₂ '' V)) ⟨hT₁U, hT₂V⟩
  have himg_abs : (map T₁ T₂) ''
      absConvexHull 𝕜 (Set.image2 (fun x y ↦ tmul 𝕜 E₁ E₂ x y) U V) =
      absConvexHull 𝕜
        ((map T₁ T₂) '' Set.image2 (fun x y ↦ tmul 𝕜 E₁ E₂ x y) U V) :=
    linearMap_image_absConvexHull (map T₁ T₂).toLinearMap _
  refine Filter.mem_of_superset hmem ?_
  rw [← himg_tmul, ← himg_abs]
  exact Set.image_mono hUV

/-- Over `[RCLike 𝕜]`, the projective tensor product of two topological quotient continuous linear
maps between polynormable spaces is a topological quotient map. -/
theorem isQuotientMap_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Topology.IsQuotientMap T₁) (hT₂ : Topology.IsQuotientMap T₂) :
    Topology.IsQuotientMap (map T₁ T₂) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₁
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₂
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F₁
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F₂
  exact (map T₁ T₂).isQuotientMap_iff_isOpenMap_and_surjective.mpr
    ⟨isOpenMap_map (T₁.isOpenMap_of_isQuotientMap hT₁) (T₂.isOpenMap_of_isQuotientMap hT₂),
      surjective_map hT₁.surjective hT₂.surjective⟩

end QuotientMap

end LocallyConvex.ProjectiveTensor

/-! ### Completions of open and quotient continuous linear maps -/

namespace ContinuousLinearMap

section CompletionDense

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X]
  [UniformContinuousConstSMul 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [UniformContinuousConstSMul 𝕜 Y]

/-- The separated completion of a surjective continuous linear map has dense range. -/
theorem denseRange_completion (T : X →L[𝕜] Y) (hT : Function.Surjective T) :
    DenseRange T.completion := by
  refine (UniformSpace.Completion.denseRange_coe (α := Y)).mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hT y
  exact ⟨(x : UniformSpace.Completion X), T.completion_apply_coe x⟩

end CompletionDense

section CompletionOpenQuotient

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X]
  [UniformContinuousConstSMul 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [UniformContinuousConstSMul 𝕜 Y] [PolynormableSpace 𝕜 Y]

/-- If `T : X →L[𝕜] Y` is an open continuous linear map into a polynormable uniform additive group,
then the range factorization of its separated completion `T.completion` is an open map. -/
theorem isOpenMap_rangeFactorization_completion (T : X →L[𝕜] Y) (hT : IsOpenMap T) :
    IsOpenMap (Set.rangeFactorization T.completion) := by
  rw [← T.completion.isQuotientMap_rangeFactorization_iff_isOpenMap,
    T.completion.isQuotientMap_rangeFactorization_iff_forall_nhds_zero]
  intro U hU
  obtain ⟨U₁, hU₁, hU₁_add⟩ := exists_nhds_zero_half hU
  have hW : ((↑) : X → UniformSpace.Completion X) ⁻¹' U₁ ∈ 𝓝 (0 : X) :=
    (UniformSpace.Completion.continuous_coe X).continuousAt (by simpa using hU₁)
  have hTW : T '' (((↑) : X → UniformSpace.Completion X) ⁻¹' U₁) ∈ 𝓝 (0 : Y) :=
    (T.isOpenMap_iff_forall_nhds_zero.mp hT) _ hW
  obtain ⟨s, hs, hs_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 Y).mem_iff.mp hTW
  let sHat : Seminorm 𝕜 (UniformSpace.Completion Y) := s.completion hs
  have hsHat_cont : Continuous sHat := s.continuous_completion hs
  have hsHat_ball : ((↑) : Set.range T.completion → UniformSpace.Completion Y) ⁻¹'
      (sHat.ball 0 1) ∈
      𝓝 (⟨0, Set.mem_range.mpr ⟨0, map_zero T.completion⟩⟩ : Set.range T.completion) :=
    continuous_subtype_val.continuousAt (sHat.ball_mem_nhds hsHat_cont one_pos)
  refine Filter.mem_of_superset hsHat_ball ?_
  rintro ⟨yHat, xHat, hxHat⟩ hyHat
  rw [Set.mem_preimage, Seminorm.mem_ball_zero] at hyHat
  change yHat ∈ T.completion '' U
  set δ : ℝ := 1 - sHat yHat
  have hδ : 0 < δ := sub_pos.mpr hyHat
  have hN₁ : (fun z : UniformSpace.Completion X ↦ xHat - z) ⁻¹' U₁ ∈ 𝓝 xHat :=
    (continuous_const.sub continuous_id).continuousAt (by simpa using hU₁)
  have hN₂ : (fun z : UniformSpace.Completion X ↦ sHat (T.completion (xHat - z))) ⁻¹'
      Set.Iio δ ∈ 𝓝 xHat :=
    (hsHat_cont.comp
      (T.completion.continuous.comp (continuous_const.sub continuous_id))).continuousAt
      (by simpa [sub_self, map_zero] using Iio_mem_nhds hδ)
  obtain ⟨x, hx₁, hx₂⟩ := (UniformSpace.Completion.denseRange_coe (α := X)).mem_nhds
    (Filter.inter_mem hN₁ hN₂)
  have hsTx : s (T x) < 1 := by
    have hsplit : ((T x : Y) : UniformSpace.Completion Y) =
        yHat - T.completion (xHat - (x : UniformSpace.Completion X)) := by
      rw [← T.completion_apply_coe x, ← hxHat, ← map_sub, sub_sub_cancel]
    have hx₂' : sHat (T.completion (xHat - (x : UniformSpace.Completion X))) < δ := hx₂
    calc s (T x) = sHat ((T x : Y) : UniformSpace.Completion Y) := (s.completion_coe hs (T x)).symm
      _ = sHat (yHat - T.completion (xHat - (x : UniformSpace.Completion X))) := by rw [hsplit]
      _ ≤ sHat yHat + sHat (T.completion (xHat - (x : UniformSpace.Completion X))) :=
          map_sub_le_add sHat _ _
      _ < sHat yHat + δ := by linarith
      _ = 1 := add_sub_cancel _ _
  obtain ⟨w, hw, hTw⟩ := hs_sub (s.mem_ball_zero.mpr hsTx)
  refine ⟨(xHat - (x : UniformSpace.Completion X)) + (w : UniformSpace.Completion X),
    hU₁_add _ hx₁ _ hw, ?_⟩
  rw [map_add, map_sub, hxHat, T.completion_apply_coe x, T.completion_apply_coe w, hTw,
    sub_add_cancel]

/-- If `T : X →L[𝕜] Y` is an open continuous linear map into a polynormable uniform additive group,
then the range factorization of its separated completion `T.completion` is a topological quotient
map. -/
theorem isQuotientMap_rangeFactorization_completion (T : X →L[𝕜] Y) (hT : IsOpenMap T) :
    Topology.IsQuotientMap (Set.rangeFactorization T.completion) :=
  T.completion.isQuotientMap_rangeFactorization_iff_isOpenMap.mpr
    (T.isOpenMap_rangeFactorization_completion hT)

/-- If `T : X →L[𝕜] Y` is a topological quotient continuous linear map from a first-countable
polynormable uniform additive group into a polynormable uniform additive group, then its separated
completion `T.completion` is surjective. -/
theorem surjective_completion_of_isQuotientMap_of_firstCountable
    [PolynormableSpace 𝕜 X] [FirstCountableTopology X]
    (T : X →L[𝕜] Y) (hT : Topology.IsQuotientMap T) :
    Function.Surjective T.completion := by
  obtain ⟨p, -, hp⟩ := WithSeminorms.exists_monotone_nat 𝕜 X
  have hX_frechet : IsFrechetSpace 𝕜 (UniformSpace.Completion X) := IsFrechetSpace.completion hp
  let K : Submodule 𝕜 (UniformSpace.Completion X) := LinearMap.ker T.completion.toLinearMap
  have hK : IsClosed (K : Set (UniformSpace.Completion X)) := by
    have hpre : (K : Set (UniformSpace.Completion X)) = T.completion ⁻¹' {0} := by
      ext z; simp [K, LinearMap.mem_ker]
    rw [hpre]
    exact isClosed_singleton.preimage T.completion.continuous
  let _ : UniformSpace (UniformSpace.Completion X ⧸ K) :=
    IsTopologicalAddGroup.rightUniformSpace (UniformSpace.Completion X ⧸ K)
  have hQ_frechet : IsFrechetSpace 𝕜 (UniformSpace.Completion X ⧸ K) :=
    IsFrechetSpace.quotient K hK
  have : IsUniformAddGroup (UniformSpace.Completion X ⧸ K) := hQ_frechet.isUniformAddGroup
  have : CompleteSpace (UniformSpace.Completion X ⧸ K) := hQ_frechet.completeSpace
  let ψ : (UniformSpace.Completion X ⧸ K) →L[𝕜] UniformSpace.Completion Y :=
    K.liftQL T.completion le_rfl
  have hopen_rf : IsOpenMap (Set.rangeFactorization T.completion) :=
    T.isOpenMap_rangeFactorization_completion (T.isOpenMap_of_isQuotientMap hT)
  have hψ_ind : Topology.IsInducing ψ := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ hVU ▸ hV.preimage ψ.continuous⟩
    have hpre_open : IsOpen (K.mkQ ⁻¹' U) := hU.preimage K.continuous_mkQ
    obtain ⟨V, hV, hV_eq⟩ := isOpen_induced_iff.mp (hopen_rf _ hpre_open)
    refine ⟨V, hV, ?_⟩
    ext q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    have hmemV : ψ (K.mkQ x) ∈ V ↔
        Set.rangeFactorization T.completion x ∈
          Set.rangeFactorization T.completion '' (K.mkQ ⁻¹' U) := by
      have h1 : ψ (K.mkQ x) = (Set.rangeFactorization T.completion x : UniformSpace.Completion Y) :=
        rfl
      rw [h1, ← Set.mem_preimage (f := Subtype.val), hV_eq]
    rw [Set.mem_preimage, hmemV]
    constructor
    · rintro ⟨x', hx', hx'x⟩
      have hsub : x' - x ∈ K := by
        have hEq : T.completion x' = T.completion x := congr_arg Subtype.val hx'x
        change T.completion (x' - x) = 0
        rw [map_sub, hEq, sub_self]
      have hmk : K.mkQ x' = K.mkQ x := by
        apply eq_of_sub_eq_zero
        rw [← map_sub]
        exact (Submodule.Quotient.mk_eq_zero K).mpr hsub
      exact hmk ▸ hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hψ_uni : IsUniformInducing ψ :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := ψ.toAddMonoidHom) hψ_ind
  have hψ_closed : IsClosed (Set.range ψ) := hψ_uni.isComplete_range.isClosed
  have hrange : Set.range ψ = Set.range T.completion := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨K.mkQ x, rfl⟩
  have hclosed : IsClosed (Set.range T.completion) := hrange ▸ hψ_closed
  have hdense : Dense (Set.range T.completion) := T.denseRange_completion hT.surjective
  exact Set.range_eq_univ.mp (hclosed.closure_eq ▸ hdense.closure_eq)

/-- If `T : X →L[𝕜] Y` is a topological quotient continuous linear map from a first-countable
polynormable uniform additive group into a polynormable uniform additive group, then its separated
completion `T.completion` is a topological quotient map. -/
theorem isQuotientMap_completion_of_firstCountable
    [PolynormableSpace 𝕜 X] [FirstCountableTopology X]
    (T : X →L[𝕜] Y) (hT : Topology.IsQuotientMap T) :
    Topology.IsQuotientMap T.completion := by
  have hsurj : Function.Surjective T.completion :=
    T.surjective_completion_of_isQuotientMap_of_firstCountable hT
  have hopen_rf : IsOpenMap (Set.rangeFactorization T.completion) :=
    T.isOpenMap_rangeFactorization_completion (T.isOpenMap_of_isQuotientMap hT)
  have hopen : IsOpenMap T.completion := by
    intro U hU
    obtain ⟨V, hV, hV_eq⟩ := isOpen_induced_iff.mp (hopen_rf U hU)
    have hUV : T.completion '' U = V := by
      ext y
      obtain ⟨x₀, hx₀⟩ := hsurj y
      have hmem : (⟨y, ⟨x₀, hx₀⟩⟩ : Set.range T.completion) ∈
          ((↑) : Set.range T.completion → UniformSpace.Completion Y) ⁻¹' V ↔
          (⟨y, ⟨x₀, hx₀⟩⟩ : Set.range T.completion) ∈ Set.rangeFactorization T.completion '' U := by
        rw [hV_eq]
      simp only [Set.mem_preimage, Set.mem_image] at hmem
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hmem.mpr ⟨x, hx, Subtype.ext hxy⟩, fun hy ↦ ?_⟩
      obtain ⟨x, hx, hxy⟩ := hmem.mp hy
      exact ⟨x, hx, congr_arg Subtype.val hxy⟩
    exact hUV ▸ hV
  exact T.completion.isQuotientMap_iff_isOpenMap_and_surjective.mpr ⟨hopen, hsurj⟩

end CompletionOpenQuotient

end ContinuousLinearMap

/-! ### Completed projective tensor products of quotient maps -/

namespace LocallyConvex.CompletedProjectiveTensor

section DenseRange

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

/-- The completed projective tensor product of two surjective continuous linear maps has dense
range. -/
theorem denseRange_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Function.Surjective T₁) (hT₂ : Function.Surjective T₂) :
    DenseRange (map T₁ T₂) :=
  (ProjectiveTensor.map T₁ T₂).denseRange_completion (ProjectiveTensor.surjective_map hT₁ hT₂)

end DenseRange

section QuotientMap

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [PolynormableSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [PolynormableSpace 𝕜 F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]

/-- Over `[RCLike 𝕜]`, if `T₁` and `T₂` are open continuous linear maps between polynormable spaces,
then the range factorization of `CompletedProjectiveTensor.map T₁ T₂` is an open map. -/
theorem isOpenMap_rangeFactorization_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : IsOpenMap T₁) (hT₂ : IsOpenMap T₂) :
    IsOpenMap (Set.rangeFactorization (map T₁ T₂)) :=
  (ProjectiveTensor.map T₁ T₂).isOpenMap_rangeFactorization_completion
    (ProjectiveTensor.isOpenMap_map hT₁ hT₂)

/-- Over `[RCLike 𝕜]`, if `T₁` and `T₂` are topological quotient continuous linear maps between
polynormable spaces, then the range factorization of `CompletedProjectiveTensor.map T₁ T₂` is a
topological quotient map. -/
theorem isQuotientMap_rangeFactorization_map {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Topology.IsQuotientMap T₁) (hT₂ : Topology.IsQuotientMap T₂) :
    Topology.IsQuotientMap (Set.rangeFactorization (map T₁ T₂)) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₁
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₂
  exact (ProjectiveTensor.map T₁ T₂).isQuotientMap_rangeFactorization_completion
    (ProjectiveTensor.isOpenMap_map (T₁.isOpenMap_of_isQuotientMap hT₁)
      (T₂.isOpenMap_of_isQuotientMap hT₂))

/-- Over `[RCLike 𝕜]`, if `T₁ : E₁ →L[𝕜] F₁` and `T₂ : E₂ →L[𝕜] F₂` are topological quotient
continuous linear maps between polynormable spaces with `E₁` and `E₂` first-countable, then
`CompletedProjectiveTensor.map T₁ T₂` is surjective. -/
theorem surjective_map_of_isQuotientMap_of_firstCountable
    [FirstCountableTopology E₁] [FirstCountableTopology E₂]
    {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Topology.IsQuotientMap T₁) (hT₂ : Topology.IsQuotientMap T₂) :
    Function.Surjective (map T₁ T₂) := by
  have : FirstCountableTopology (ProjectiveTensor 𝕜 E₁ E₂) :=
    ProjectiveTensor.firstCountableTopology
  exact (ProjectiveTensor.map T₁ T₂).surjective_completion_of_isQuotientMap_of_firstCountable
    (ProjectiveTensor.isQuotientMap_map hT₁ hT₂)

/-- Over `[RCLike 𝕜]`, if `T₁ : E₁ →L[𝕜] F₁` and `T₂ : E₂ →L[𝕜] F₂` are topological quotient
continuous linear maps between polynormable spaces with `E₁` and `E₂` first-countable, then
`CompletedProjectiveTensor.map T₁ T₂` is a topological quotient map. -/
theorem isQuotientMap_map_of_firstCountable
    [FirstCountableTopology E₁] [FirstCountableTopology E₂]
    {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Topology.IsQuotientMap T₁) (hT₂ : Topology.IsQuotientMap T₂) :
    Topology.IsQuotientMap (map T₁ T₂) := by
  have : FirstCountableTopology (ProjectiveTensor 𝕜 E₁ E₂) :=
    ProjectiveTensor.firstCountableTopology
  exact (ProjectiveTensor.map T₁ T₂).isQuotientMap_completion_of_firstCountable
    (ProjectiveTensor.isQuotientMap_map hT₁ hT₂)

/-- Over `[RCLike 𝕜]`, if `T₁ : E₁ →L[𝕜] F₁` and `T₂ : E₂ →L[𝕜] F₂` are topological quotient
continuous linear maps between polynormable spaces with `E₁` and `E₂` pseudometrizable, then
`CompletedProjectiveTensor.map T₁ T₂` is a topological quotient map. -/
theorem isQuotientMap_map_of_pseudoMetrizableSpace
    [TopologicalSpace.PseudoMetrizableSpace E₁] [TopologicalSpace.PseudoMetrizableSpace E₂]
    {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : Topology.IsQuotientMap T₁) (hT₂ : Topology.IsQuotientMap T₂) :
    Topology.IsQuotientMap (map T₁ T₂) :=
  isQuotientMap_map_of_firstCountable hT₁ hT₂

end QuotientMap

end LocallyConvex.CompletedProjectiveTensor
