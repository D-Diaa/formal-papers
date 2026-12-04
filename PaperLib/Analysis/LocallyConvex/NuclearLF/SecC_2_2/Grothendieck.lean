/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_2.PolarTopology
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Topology.Algebra.UniformMulAction

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Grothendieck's Completeness Theorem and the Dual Completion

This module proves **Grothendieck's Completeness Theorem** for locally convex topological vector
spaces over `𝕜` (`[RCLike 𝕜]`) via the equicontinuous disk compactology on `StrongDual 𝕜 E`.

## Main declarations

- `GrothendieckCompletion`: the `𝕜`-vector space of algebraic linear functionals
  `u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜` whose restriction to every
  `K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E` is `σ(E', E)`-continuous, endowed with the
  uniformity and topology of uniform convergence on the equicontinuous disk compactology.
- `GrothendieckCompletion.continuousOn_equicontinuousDisk_iff_polar`: equivalence between weak-$*$
  continuity on every equicontinuous disk and weak-$*$ continuity on `WeakDual.polar 𝕜 U` for every
  `0`-neighborhood `U ∈ 𝓝 (0 : E)`.
- `GrothendieckCompletion.seminormFamily`, `GrothendieckCompletion.withSeminorms`,
  `GrothendieckCompletion.instLocallyConvexSpace`, `GrothendieckCompletion.instT2Space`,
  `GrothendieckCompletion.instCompleteSpace`: complete Hausdorff locally convex structure on
  `GrothendieckCompletion 𝕜 E`.
- `GrothendieckCompletion.evalCLM`, `GrothendieckCompletion.isInducing_evalCLM`,
  `GrothendieckCompletion.isUniformInducing_evalCLM`,
  `GrothendieckCompletion.isUniformEmbedding_evalCLM`,
  `GrothendieckCompletion.denseRange_evalCLM`: canonical evaluation map
  `E →L[𝕜] GrothendieckCompletion 𝕜 E` is a dense uniform embedding (for Hausdorff `E`).
- `grothendieck_completeness_iff`, `grothendieck_completeness_polar_iff`: **Grothendieck's
  Completeness Theorem** — a locally convex uniform space `E` is complete if and only if
  every linear functional `u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜` that is `σ(E', E)`-continuous on every
  equicontinuous disk (equivalently on every polar `WeakDual.polar 𝕜 U` of a `0`-neighborhood `U`)
  is given by evaluation at some `x : E`.
- `GrothendieckCompletion.completionCLE`: canonical topological linear isomorphism
  `UniformSpace.Completion E ≃L[𝕜] GrothendieckCompletion 𝕜 E` for any locally convex uniform space
  `E` with `[UniformContinuousConstSMul 𝕜 E]`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped NNReal Pointwise Uniformity

/-! ### Section 1: The Grothendieck completion carrier and algebraic structure -/

section GrothendieckCarrier

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The **Grothendieck completion** of a locally convex space `E`: algebraic linear functionals
`u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜` whose restriction to every closed absolutely convex equicontinuous
set `K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E` is weak-$*$ continuous.

Defined as a dedicated structure wrapper around the subtype so that its topology of uniform
convergence on equicontinuous disks does not clash with any induced topology on `Submodule`. -/
structure GrothendieckCompletion where
  /-- The underlying algebraic linear functional on `StrongDual 𝕜 E`. -/
  toLinearMap : StrongDual 𝕜 E →ₗ[𝕜] 𝕜
  /-- Weak-$*$ continuity on every member of the equicontinuous disk compactology. -/
  continuousOn_equicontinuousDisk :
    ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
      ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ toLinearMap (StrongDual.toWeakDual.symm ψ))
        (StrongDual.toWeakDual '' K)

end GrothendieckCarrier

namespace GrothendieckCompletion

section BasicAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

instance instFunLike : FunLike (GrothendieckCompletion 𝕜 E) (StrongDual 𝕜 E) 𝕜 where
  coe u := u.toLinearMap
  coe_injective u v h := by
    cases u
    cases v
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {u v : GrothendieckCompletion 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, u φ = v φ) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem toLinearMap_apply (u : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    u.toLinearMap φ = u φ := rfl

instance instZero : Zero (GrothendieckCompletion 𝕜 E) where
  zero :=
    { toLinearMap := 0
      continuousOn_equicontinuousDisk := fun _ _ ↦ continuousOn_const }

instance instAdd : Add (GrothendieckCompletion 𝕜 E) where
  add u v :=
    { toLinearMap := u.toLinearMap + v.toLinearMap
      continuousOn_equicontinuousDisk := fun K hK ↦
        (u.continuousOn_equicontinuousDisk K hK).add (v.continuousOn_equicontinuousDisk K hK) }

instance instNeg : Neg (GrothendieckCompletion 𝕜 E) where
  neg u :=
    { toLinearMap := -u.toLinearMap
      continuousOn_equicontinuousDisk := fun K hK ↦
        (u.continuousOn_equicontinuousDisk K hK).neg }

instance instSub : Sub (GrothendieckCompletion 𝕜 E) where
  sub u v :=
    { toLinearMap := u.toLinearMap - v.toLinearMap
      continuousOn_equicontinuousDisk := fun K hK ↦
        (u.continuousOn_equicontinuousDisk K hK).sub (v.continuousOn_equicontinuousDisk K hK) }

instance instSMul {𝕝 : Type*} [CommSemiring 𝕝] [Algebra 𝕝 𝕜] :
    SMul 𝕝 (GrothendieckCompletion 𝕜 E) where
  smul c u :=
    { toLinearMap := algebraMap 𝕝 𝕜 c • u.toLinearMap
      continuousOn_equicontinuousDisk := fun K hK ↦
        continuousOn_const.mul (u.continuousOn_equicontinuousDisk K hK) }

@[simp, grind =]
theorem zero_apply (φ : StrongDual 𝕜 E) : (0 : GrothendieckCompletion 𝕜 E) φ = 0 := rfl

@[simp, grind =]
theorem add_apply (u v : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    (u + v) φ = u φ + v φ := rfl

@[simp, grind =]
theorem neg_apply (u : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    (-u) φ = -(u φ) := rfl

@[simp, grind =]
theorem sub_apply (u v : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    (u - v) φ = u φ - v φ := rfl

@[simp, grind =]
theorem smul_apply {𝕝 : Type*} [CommSemiring 𝕝] [Algebra 𝕝 𝕜]
    (c : 𝕝) (u : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    (c • u) φ = algebraMap 𝕝 𝕜 c * u φ := rfl

instance instAddCommGroup : AddCommGroup (GrothendieckCompletion 𝕜 E) where
  add_assoc u v w := by ext φ; simp [add_assoc]
  zero_add u := by ext φ; simp
  add_zero u := by ext φ; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext φ; simp
  add_comm u v := by ext φ; simp [add_comm]
  sub_eq_add_neg u v := by ext φ; simp [sub_eq_add_neg]

instance instModule {𝕝 : Type*} [CommSemiring 𝕝] [Algebra 𝕝 𝕜] :
    Module 𝕝 (GrothendieckCompletion 𝕜 E) where
  one_smul u := by ext φ; simp
  mul_smul a b u := by ext φ; simp [mul_assoc]
  smul_zero a := by ext φ; simp
  smul_add a u v := by ext φ; simp [mul_add]
  add_smul a b u := by ext φ; simp [add_mul]
  zero_smul u := by ext φ; simp

instance instIsScalarTower : IsScalarTower ℝ 𝕜 (GrothendieckCompletion 𝕜 E) where
  smul_assoc r c u := by
    ext φ
    simp only [smul_apply, Algebra.algebraMap_self, RingHom.id_apply,
      RCLike.algebraMap_eq_ofReal, Algebra.smul_def, mul_assoc]

@[simp, grind =]
theorem map_add (u : GrothendieckCompletion 𝕜 E) (φ ψ : StrongDual 𝕜 E) :
    u (φ + ψ) = u φ + u ψ := u.toLinearMap.map_add φ ψ

@[simp, grind =]
theorem map_zero (u : GrothendieckCompletion 𝕜 E) : u 0 = 0 := u.toLinearMap.map_zero

@[simp, grind =]
theorem map_neg (u : GrothendieckCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    u (-φ) = -(u φ) := u.toLinearMap.map_neg φ

@[simp, grind =]
theorem map_sub (u : GrothendieckCompletion 𝕜 E) (φ ψ : StrongDual 𝕜 E) :
    u (φ - ψ) = u φ - u ψ := u.toLinearMap.map_sub φ ψ

@[simp, grind =]
theorem map_smul (u : GrothendieckCompletion 𝕜 E) (c : 𝕜) (φ : StrongDual 𝕜 E) :
    u (c • φ) = c * u φ := u.toLinearMap.map_smul c φ

/-- Weak-$*$ continuity on every equicontinuous disk is equivalent to weak-$*$ continuity on the
polar `WeakDual.polar 𝕜 U` of every `0`-neighborhood `U ∈ 𝓝 (0 : E)`. -/
theorem continuousOn_equicontinuousDisk_iff_polar [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) :
    (∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
      ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ))
        (StrongDual.toWeakDual '' K)) ↔
    ∀ U ∈ 𝓝 (0 : E),
      ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ))
        (WeakDual.polar 𝕜 U) := by
  constructor
  · intro h U hU
    have hK := StrongDual.polar_mem_equicontinuousDiskCompactology 𝕜 E hU
    have heq : StrongDual.toWeakDual '' StrongDual.polar 𝕜 U = WeakDual.polar 𝕜 U := by
      ext ψ
      constructor
      · rintro ⟨φ, hφ, rfl⟩ x hx
        exact hφ x hx
      · intro hψ
        exact ⟨StrongDual.toWeakDual.symm ψ, fun x hx ↦ hψ x hx, rfl⟩
    rw [← heq]
    exact h (StrongDual.polar 𝕜 U) hK
  · intro h K hK
    obtain ⟨U, hU, hKU⟩ := StrongDual.isEquicontinuous_iff_exists_mem_nhds_polar.mp hK.1
    have hsub : StrongDual.toWeakDual '' K ⊆ WeakDual.polar 𝕜 U := by
      rintro _ ⟨φ, hφ, rfl⟩ x hx
      exact hKU hφ x hx
    exact (h U hU).mono hsub

end BasicAPI

/-! ### Section 2: Polar seminorms, uniform structure, and completeness -/

section UniformAndComplete

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Every `u : GrothendieckCompletion 𝕜 E` is bounded in norm on each equicontinuous disk `K`. -/
theorem bddAbove_norm_image (u : GrothendieckCompletion 𝕜 E)
    {K : Set (StrongDual 𝕜 E)} (hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E) :
    BddAbove (insert (0 : ℝ) ((fun φ ↦ ‖u φ‖) '' K)) := by
  have hcomp : IsCompact (StrongDual.toWeakDual '' K) :=
    StrongDual.isCompact_of_mem_equicontinuousDiskCompactology 𝕜 E hK
  have hcont : ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ ‖u (StrongDual.toWeakDual.symm ψ)‖)
      (StrongDual.toWeakDual '' K) :=
    (u.continuousOn_equicontinuousDisk K hK).norm
  have himg_comp : IsCompact ((fun ψ : WeakDual 𝕜 E ↦ ‖u (StrongDual.toWeakDual.symm ψ)‖) ''
      (StrongDual.toWeakDual '' K)) := hcomp.image_of_continuousOn hcont
  have himg_eq : (fun ψ : WeakDual 𝕜 E ↦ ‖u (StrongDual.toWeakDual.symm ψ)‖) ''
      (StrongDual.toWeakDual '' K) = (fun φ ↦ ‖u φ‖) '' K := by
    ext r
    simp only [mem_image, exists_exists_and_eq_and]
    rfl
  rw [← himg_eq]
  exact himg_comp.bddAbove.insert 0

/-- The seminorm of uniform convergence on an equicontinuous disk `K` for
`GrothendieckCompletion 𝕜 E`. -/
noncomputable def diskSeminorm (K : Set (StrongDual 𝕜 E))
    (hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E) :
    Seminorm 𝕜 (GrothendieckCompletion 𝕜 E) where
  toFun u := sSup (insert (0 : ℝ) ((fun φ ↦ ‖u φ‖) '' K))
  map_zero' := by
    have hsub : insert (0 : ℝ) ((fun _ : StrongDual 𝕜 E ↦ ‖(0 : 𝕜)‖) '' K) ⊆ {0} := by
      rintro r (rfl | ⟨_, _, rfl⟩) <;> simp
    have hmem : (0 : ℝ) ∈ insert (0 : ℝ) ((fun _ : StrongDual 𝕜 E ↦ ‖(0 : 𝕜)‖) '' K) :=
      mem_insert 0 _
    have heq : insert (0 : ℝ) ((fun _ : StrongDual 𝕜 E ↦ ‖(0 : 𝕜)‖) '' K) = {0} :=
      Subset.antisymm hsub (singleton_subset_iff.mpr hmem)
    simp only [zero_apply, heq, csSup_singleton]
  add_le' u v := by
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨φ, hφ, rfl⟩)
    · exact add_nonneg (le_csSup (u.bddAbove_norm_image hK) (mem_insert 0 _))
        (le_csSup (v.bddAbove_norm_image hK) (mem_insert 0 _))
    · calc ‖(u + v) φ‖
          = ‖u φ + v φ‖ := rfl
        _ ≤ ‖u φ‖ + ‖v φ‖ := norm_add_le _ _
        _ ≤ sSup (insert 0 ((fun ψ ↦ ‖u ψ‖) '' K)) +
              sSup (insert 0 ((fun ψ ↦ ‖v ψ‖) '' K)) :=
            add_le_add
              (le_csSup (u.bddAbove_norm_image hK) (mem_insert_of_mem 0 (mem_image_of_mem _ hφ)))
              (le_csSup (v.bddAbove_norm_image hK) (mem_insert_of_mem 0 (mem_image_of_mem _ hφ)))
  neg' u := by
    have heq : (fun φ ↦ ‖(-u) φ‖) '' K = (fun φ ↦ ‖u φ‖) '' K := by
      ext r
      simp only [mem_image, neg_apply, norm_neg]
    simp only [heq]
  smul' c u := by
    have hbd_u := u.bddAbove_norm_image hK
    have hbd_cu := (c • u).bddAbove_norm_image hK
    refine le_antisymm ?_ ?_
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro r (rfl | ⟨φ, hφ, rfl⟩)
      · exact mul_nonneg (norm_nonneg c) (le_csSup hbd_u (mem_insert 0 _))
      · change ‖c * u φ‖ ≤ ‖c‖ * sSup (insert 0 ((fun ψ ↦ ‖u ψ‖) '' K))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hbd_u (mem_insert_of_mem 0 (mem_image_of_mem _ hφ))) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        exact le_csSup hbd_cu (mem_insert 0 _)
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc_pos]
        refine csSup_le (insert_nonempty 0 _) ?_
        rintro r (rfl | ⟨φ, hφ, rfl⟩)
        · exact div_nonneg (le_csSup hbd_cu (mem_insert 0 _)) hc_pos.le
        · rw [le_div_iff₀' hc_pos, ← norm_mul]
          exact le_csSup hbd_cu (mem_insert_of_mem 0 ⟨φ, hφ, rfl⟩)

theorem norm_apply_le_diskSeminorm {K : Set (StrongDual 𝕜 E)}
    (hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E)
    {φ : StrongDual 𝕜 E} (hφ : φ ∈ K) (u : GrothendieckCompletion 𝕜 E) :
    ‖u φ‖ ≤ diskSeminorm K hK u :=
  le_csSup (u.bddAbove_norm_image hK) (mem_insert_of_mem 0 (mem_image_of_mem _ hφ))

theorem diskSeminorm_le_iff {K : Set (StrongDual 𝕜 E)}
    (hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E)
    {u : GrothendieckCompletion 𝕜 E} {r : ℝ} (hr : 0 ≤ r) :
    diskSeminorm K hK u ≤ r ↔ ∀ φ ∈ K, ‖u φ‖ ≤ r := by
  constructor
  · intro h φ hφ
    exact (norm_apply_le_diskSeminorm hK hφ u).trans h
  · intro h
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro s (rfl | ⟨φ, hφ, rfl⟩)
    · exact hr
    · exact h φ hφ

variable (𝕜 E) in
/-- The generating family of seminorms on `GrothendieckCompletion 𝕜 E` indexed by the
equicontinuous disk compactology. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (GrothendieckCompletion 𝕜 E)
      {K : Set (StrongDual 𝕜 E) // K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E} :=
  fun K ↦ diskSeminorm K.1 K.2

/-- The uniformity of uniform convergence on the equicontinuous disk compactology on
`GrothendieckCompletion 𝕜 E`. -/
noncomputable instance instUniformSpace : UniformSpace (GrothendieckCompletion 𝕜 E) :=
  ⨅ K, ((seminormFamily 𝕜 E) K).toSeminormedAddCommGroup.toUniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (GrothendieckCompletion 𝕜 E) :=
  isUniformAddGroup_iInf fun _ ↦ inferInstance

/-- The topology on `GrothendieckCompletion 𝕜 E` is generated by
`GrothendieckCompletion.seminormFamily`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E) :=
  (seminormFamily 𝕜 E).withSeminorms_iff_uniformSpace_eq_iInf.mpr rfl

instance instContinuousSMul : ContinuousSMul 𝕜 (GrothendieckCompletion 𝕜 E) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (GrothendieckCompletion 𝕜 E) :=
  IsScalarTower.continuousSMul 𝕜

instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (GrothendieckCompletion 𝕜 E) where
  uniformContinuous_const_smul c :=
    uniformContinuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom _ c)
      (continuous_const_smul c).continuousAt

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (GrothendieckCompletion 𝕜 E) :=
  withSeminorms.toLocallyConvexSpace

instance instT2Space : T2Space (GrothendieckCompletion 𝕜 E) := by
  have hT1 : T1Space (GrothendieckCompletion 𝕜 E) :=
    withSeminorms.separating_iff_T1.mp fun u hu0 ↦ by
      by_contra hall
      push Not at hall
      apply hu0
      ext φ
      obtain ⟨K, hK, hφK⟩ :=
        StrongDual.exists_mem_equicontinuousDiskCompactology_superset 𝕜 E
          (StrongDual.isEquicontinuous_singleton φ)
      have hle := norm_apply_le_diskSeminorm hK (hφK (mem_singleton φ)) u
      have hzero : diskSeminorm K hK u = 0 := hall ⟨K, hK⟩
      rw [hzero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  infer_instance

/-- Pointwise evaluation at `φ : StrongDual 𝕜 E` is continuous on `GrothendieckCompletion 𝕜 E`. -/
theorem continuous_eval (φ : StrongDual 𝕜 E) :
    Continuous (fun u : GrothendieckCompletion 𝕜 E ↦ u φ) := by
  obtain ⟨K, hK, hφK⟩ :=
    StrongDual.exists_mem_equicontinuousDiskCompactology_superset 𝕜 E
      (StrongDual.isEquicontinuous_singleton φ)
  let ev : GrothendieckCompletion 𝕜 E →ₗ[𝕜] 𝕜 :=
    { toFun := fun u ↦ u φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact withSeminorms.continuous_normedSpace_rng 𝕜 ev
    ⟨{⟨K, hK⟩}, 1, fun u ↦ by
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ev]
      exact norm_apply_le_diskSeminorm hK (hφK (mem_singleton φ)) u⟩

/-- Uniform convergence characterization of filter convergence in `GrothendieckCompletion 𝕜 E`. -/
theorem tendsto_iff_uniform {ι : Type*} {l : Filter ι}
    {f : ι → GrothendieckCompletion 𝕜 E} {u₀ : GrothendieckCompletion 𝕜 E} :
    Tendsto f l (𝓝 u₀) ↔
      ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
        ∀ ε > 0, ∀ᶠ i in l, ∀ φ ∈ K, ‖f i φ - u₀ φ‖ ≤ ε := by
  rw [withSeminorms.tendsto_nhds _ _]
  constructor
  · intro h K hK ε hε
    filter_upwards [h ⟨K, hK⟩ ε hε] with i hi φ hφ
    exact (norm_apply_le_diskSeminorm hK hφ (f i - u₀)).trans hi.le
  · intro h ⟨K, hK⟩ ε hε
    filter_upwards [h K hK (ε / 2) (half_pos hε)] with i hi
    have hle : diskSeminorm K hK (f i - u₀) ≤ ε / 2 :=
      (diskSeminorm_le_iff hK (half_pos hε).le).mpr hi
    exact hle.trans_lt (half_lt_self hε)

/-- **Completeness of `GrothendieckCompletion 𝕜 E`**: uniform convergence on the equicontinuous
disk compactology preserves linearity and weak-$*$ continuity on each disk, making
`GrothendieckCompletion 𝕜 E` a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (GrothendieckCompletion 𝕜 E) := by
  rw [completeSpace_iff_isComplete_univ]
  intro F hF _
  have hNeBot : NeBot F := hF.1
  -- Step 1: Extract Cauchyness for every individual disk seminorm `K`.
  have hF_disk : ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
      ∀ ε > 0, ∃ S ∈ F, ∀ u ∈ S, ∀ v ∈ S, ∀ φ ∈ K, ‖u φ - v φ‖ < ε := by
    intro K hK ε hε
    have hK_ent : {p : GrothendieckCompletion 𝕜 E × GrothendieckCompletion 𝕜 E |
        diskSeminorm K hK (p.1 - p.2) < ε} ∈ 𝓤 (GrothendieckCompletion 𝕜 E) := by
      have hu : (seminormFamily 𝕜 E ⟨K, hK⟩).ball 0 ε ∈ 𝓝 (0 : GrothendieckCompletion 𝕜 E) := by
        have h := withSeminorms.hasBasis_zero_ball.mem_of_mem (i := ({⟨K, hK⟩}, ε)) hε
        simpa only [Finset.sup_singleton] using h
      rw [uniformity_eq_comap_nhds_zero (GrothendieckCompletion 𝕜 E)]
      refine Filter.mem_of_superset (Filter.preimage_mem_comap hu) ?_
      rintro ⟨u, v⟩ huv
      change diskSeminorm K hK (u - v) < ε
      have hneg : diskSeminorm K hK (v - u) < ε := (Seminorm.mem_ball_zero _).mp huv
      have heq : u - v = -(v - u) := by abel
      rw [heq, map_neg_eq_map]
      exact hneg
    obtain ⟨S, hSF, hS⟩ := cauchy_iff.mp hF |>.2 _ hK_ent
    refine ⟨S, hSF, fun u hu v hv φ hφ ↦ ?_⟩
    exact (norm_apply_le_diskSeminorm hK hφ (u - v)).trans_lt (hS (mk_mem_prod hu hv))
  -- Step 2: Pointwise Cauchyness in `𝕜` yields a pointwise limit `g : StrongDual 𝕜 E → 𝕜`.
  have hpoint_cauchy : ∀ φ : StrongDual 𝕜 E,
      Cauchy (F.map (fun u : GrothendieckCompletion 𝕜 E ↦ u φ)) := by
    intro φ
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK, hφK⟩ :=
      StrongDual.exists_mem_equicontinuousDiskCompactology_superset 𝕜 E
        (StrongDual.isEquicontinuous_singleton φ)
    obtain ⟨S, hSF, hS⟩ := hF_disk K hK ε hε
    refine ⟨(fun u ↦ u φ) '' S, Filter.image_mem_map hSF, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm]
    exact hS u hu v hv φ (hφK (mem_singleton φ))
  have hpoint_lim : ∀ φ : StrongDual 𝕜 E,
      ∃ z : 𝕜, Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u φ) F (𝓝 z) :=
    fun φ ↦ CompleteSpace.complete (hpoint_cauchy φ)
  choose g hg using hpoint_lim
  -- Step 3: Pointwise limit `g` is `𝕜`-linear.
  have hg_add : ∀ φ ψ, g (φ + ψ) = g φ + g ψ := fun φ ψ ↦ by
    have h1 : Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u (φ + ψ)) F (𝓝 (g (φ + ψ))) :=
      hg (φ + ψ)
    have h2 : Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u (φ + ψ)) F (𝓝 (g φ + g ψ)) := by
      simpa only [GrothendieckCompletion.map_add] using (hg φ).add (hg ψ)
    exact tendsto_nhds_unique h1 h2
  have hg_smul : ∀ (c : 𝕜) (φ : StrongDual 𝕜 E), g (c • φ) = c * g φ := fun c φ ↦ by
    have h1 : Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u (c • φ)) F (𝓝 (g (c • φ))) :=
      hg (c • φ)
    have h2 : Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u (c • φ)) F (𝓝 (c * g φ)) := by
      simpa only [GrothendieckCompletion.map_smul] using tendsto_const_nhds.mul (hg φ)
    exact tendsto_nhds_unique h1 h2
  let gLM : StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
    { toFun := g
      map_add' := hg_add
      map_smul' := hg_smul }
  -- Step 4: Uniform convergence of `F` to `g` on every equicontinuous disk `K`.
  have hunif : ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
      ∀ ε > 0, ∀ᶠ u in F, ∀ φ ∈ K, ‖u φ - g φ‖ ≤ ε := by
    intro K hK ε hε
    obtain ⟨S, hSF, hS⟩ := hF_disk K hK ε hε
    refine Filter.mem_of_superset hSF fun u hu φ hφ ↦ ?_
    have hlim : Tendsto (fun v : GrothendieckCompletion 𝕜 E ↦ ‖u φ - v φ‖) F (𝓝 ‖u φ - g φ‖) :=
      (tendsto_const_nhds.sub (hg φ)).norm
    have hev : ∀ᶠ v in F, ‖u φ - v φ‖ ≤ ε :=
      Filter.mem_of_superset hSF fun v hv ↦ (hS u hu v hv φ hφ).le
    exact le_of_tendsto hlim hev
  -- Step 5: `gLM` is weak-* continuous on every equicontinuous disk `K` (uniform limit).
  have hg_cont : ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
      ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ gLM (StrongDual.toWeakDual.symm ψ))
        (StrongDual.toWeakDual '' K) := by
    intro K hK ψ₀ hψ₀
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨u, hu⟩ := (hunif K hK (ε / 3) (by positivity)).exists
    have hu_cont := Metric.continuousWithinAt_iff'.mp
      (u.continuousOn_equicontinuousDisk K hK ψ₀ hψ₀) (ε / 3) (by positivity)
    filter_upwards [hu_cont, self_mem_nhdsWithin] with ψ hψ hψK
    obtain ⟨φ₀, hφ₀, rfl⟩ := hψ₀
    obtain ⟨φ, hφ, rfl⟩ := hψK
    have h1 : ‖u φ - g φ‖ ≤ ε / 3 := hu φ hφ
    have h2 : ‖u φ₀ - g φ₀‖ ≤ ε / 3 := hu φ₀ hφ₀
    have h3 : ‖u φ - u φ₀‖ < ε / 3 := by
      rw [dist_eq_norm] at hψ
      have heq1 : u.toLinearMap (StrongDual.toWeakDual.symm (StrongDual.toWeakDual φ)) = u φ := rfl
      have heq2 : u.toLinearMap (StrongDual.toWeakDual.symm (StrongDual.toWeakDual φ₀)) = u φ₀ :=
        rfl
      rw [heq1, heq2] at hψ
      exact hψ
    change dist (g φ) (g φ₀) < ε
    rw [dist_eq_norm]
    have hdecomp : g φ - g φ₀ = -(u φ - g φ) + (u φ - u φ₀) + (u φ₀ - g φ₀) := by ring
    rw [hdecomp]
    calc ‖-(u φ - g φ) + (u φ - u φ₀) + (u φ₀ - g φ₀)‖
        ≤ ‖-(u φ - g φ) + (u φ - u φ₀)‖ + ‖u φ₀ - g φ₀‖ := norm_add_le _ _
      _ ≤ ‖-(u φ - g φ)‖ + ‖u φ - u φ₀‖ + ‖u φ₀ - g φ₀‖ := by gcongr; exact norm_add_le _ _
      _ = ‖u φ - g φ‖ + ‖u φ - u φ₀‖ + ‖u φ₀ - g φ₀‖ := by rw [norm_neg]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let u₀ : GrothendieckCompletion 𝕜 E :=
    { toLinearMap := gLM
      continuousOn_equicontinuousDisk := hg_cont }
  refine ⟨u₀, trivial, ?_⟩
  change Tendsto (fun u : GrothendieckCompletion 𝕜 E ↦ u) F (𝓝 u₀)
  exact tendsto_iff_uniform.mpr hunif

end UniformAndComplete

/-! ### Section 3: Canonical embedding `E →L[𝕜] GrothendieckCompletion 𝕜 E` and density -/

section EvalDef

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Evaluation at `x : E` defines an element of `GrothendieckCompletion 𝕜 E`. -/
def eval (x : E) : GrothendieckCompletion 𝕜 E where
  toLinearMap :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuousOn_equicontinuousDisk := fun _ _ ↦
    (WeakDual.eval_continuous (𝕜 := 𝕜) (E := E) x).continuousOn

@[simp, grind =]
theorem eval_apply (x : E) (φ : StrongDual 𝕜 E) : eval (𝕜 := 𝕜) x φ = φ x := rfl

end EvalDef

section CanonicalEmbedding

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

variable (𝕜 E) in
/-- The canonical evaluation map `E →L[𝕜] GrothendieckCompletion 𝕜 E`. -/
def evalCLM : E →L[𝕜] GrothendieckCompletion 𝕜 E where
  toFun := eval
  map_add' x y := by ext φ; simp
  map_smul' c x := by ext φ; simp
  cont := by
    let f : E →ₗ[𝕜] GrothendieckCompletion 𝕜 E :=
      { toFun := eval
        map_add' := fun x y ↦ by ext φ; simp
        map_smul' := fun c x ↦ by ext φ; simp }
    exact withSeminorms.continuous_of_continuous_comp f fun ⟨K, hK⟩ ↦ by
      obtain ⟨p, hp_cont, hpK⟩ :=
        StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hK.1
      have hdom : (seminormFamily 𝕜 E ⟨K, hK⟩).comp f ≤ p := fun x ↦
        (diskSeminorm_le_iff hK (apply_nonneg p x)).mpr fun φ hφ ↦ hpK φ hφ x
      exact Seminorm.continuous_of_le hp_cont hdom

@[simp, grind =]
theorem evalCLM_apply (x : E) (φ : StrongDual 𝕜 E) : evalCLM 𝕜 E x φ = φ x := rfl

/-- Pulling back `diskSeminorm K` along `evalCLM 𝕜 E` recovers `polarSeminorm K`. -/
theorem diskSeminorm_evalCLM (K : Set (StrongDual 𝕜 E))
    (hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E) (x : E) :
    diskSeminorm K hK (evalCLM 𝕜 E x) =
      (topDualPairing 𝕜 E).polarSeminorm K
        ((StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E).isVonNBounded hK) x :=
  rfl

/-- The canonical evaluation map `evalCLM 𝕜 E : E →L[𝕜] GrothendieckCompletion 𝕜 E` is a
topological inducing map. -/
theorem isInducing_evalCLM : IsInducing (evalCLM 𝕜 E) := by
  have htop := LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology
    (𝕜 := 𝕜) (E := E)
  have hcomp_ws : WithSeminorms ((seminormFamily 𝕜 E).comp (evalCLM 𝕜 E).toLinearMap) := by
    have hfam : (seminormFamily 𝕜 E).comp (evalCLM 𝕜 E).toLinearMap =
        (topDualPairing 𝕜 E).polarSeminormFamily (StrongDual.equicontinuousDiskCompactology 𝕜 E)
          (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E) := by
      funext K
      ext x
      exact diskSeminorm_evalCLM K.1 K.2 x
    rw [hfam]
    exact ⟨htop⟩
  rw [isInducing_iff]
  apply TopologicalSpace.ext_nhds
  intro x
  rw [nhds_induced]
  have h0 : 𝓝 (0 : E) = Filter.comap (evalCLM 𝕜 E) (𝓝 (0 : GrothendieckCompletion 𝕜 E)) := by
    rw [((seminormFamily 𝕜 E).comp (evalCLM 𝕜 E).toLinearMap).withSeminorms_iff_nhds_eq_iInf.mp
        hcomp_ws,
      (seminormFamily 𝕜 E).withSeminorms_iff_nhds_eq_iInf.mp withSeminorms,
      Filter.comap_iInf]
    congr 1
    funext K
    rw [Filter.comap_comap]
    rfl
  have htrans_E : 𝓝 x = Filter.map (x + ·) (𝓝 (0 : E)) := by
    simp
  have htrans_G : 𝓝 (evalCLM 𝕜 E x) =
      Filter.map (evalCLM 𝕜 E x + ·) (𝓝 (0 : GrothendieckCompletion 𝕜 E)) := by
    simp
  rw [htrans_E, h0, htrans_G]
  ext s
  constructor
  · intro hs
    rw [Filter.mem_map, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [Filter.mem_comap]
    refine ⟨(evalCLM 𝕜 E x + ·) '' t, ?_, ?_⟩
    · rw [Filter.mem_map]
      refine Filter.mem_of_superset ht fun v hv ↦ ⟨v, hv, rfl⟩
    · intro y hy
      rcases hy with ⟨v, hv, hv_eq⟩
      change evalCLM 𝕜 E x + v = evalCLM 𝕜 E y at hv_eq
      have hsub : evalCLM 𝕜 E (y - x) = v := by
        rw [ContinuousLinearMap.map_sub, ← hv_eq]
        exact add_sub_cancel_left (evalCLM 𝕜 E x) v
      have hyx : y - x ∈ (evalCLM 𝕜 E) ⁻¹' t := by
        change evalCLM 𝕜 E (y - x) ∈ t
        rw [hsub]; exact hv
      have := hts hyx
      simpa [add_sub_cancel] using this
  · intro hs
    rw [Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [Filter.mem_map] at ht
    rw [Filter.mem_map, Filter.mem_comap]
    refine ⟨(evalCLM 𝕜 E x + ·) ⁻¹' t, ht, fun y hy ↦ ?_⟩
    apply hts
    change evalCLM 𝕜 E (x + y) ∈ t
    rw [ContinuousLinearMap.map_add]
    exact hy

/-- On a Hausdorff locally convex space, `evalCLM 𝕜 E` is injective (by Hahn–Banach). -/
theorem injective_evalCLM [T2Space E] : Injective (evalCLM 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : PolynormableSpace 𝕜 E := by
    have hwsE : WithSeminorms ((topDualPairing 𝕜 E).polarSeminormFamily
        (StrongDual.equicontinuousDiskCompactology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E)) :=
      ⟨LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology⟩
    exact hwsE.toPolynormableSpace
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hsep : SeparatingDual ℝ E := inferInstance
  obtain ⟨f, hf⟩ := hsep.exists_ne_zero hsub
  have hf_le : ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ z, ‖f z‖ ≤ p z := by
    have hcont : Continuous (fun z : E ↦ ‖f z‖) := f.continuous.norm
    have hball : (fun z : E ↦ ‖f z‖) ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : E) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [ContinuousLinearMap.map_zero, norm_zero]
      exact Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
    obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hball
    refine ⟨p, hp_cont, fun z ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hfz_pos : 0 < ‖f z‖ := (apply_nonneg p z).trans_lt hlt
    set t : ℝ := (‖f z‖)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hfz_pos
    have hp_tz : p ((t : 𝕜) • z) < 1 := by
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht_pos]
      exact (inv_mul_lt_one₀ hfz_pos).mpr hlt
    have hmem : ‖f ((t : 𝕜) • z)‖ < 1 := by
      have h1 := hp_sub ((Seminorm.mem_ball_zero p).mpr hp_tz)
      rw [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_norm] at h1
      exact h1
    have hsmul_r : (t : 𝕜) • z = t • z := (RCLike.real_smul_eq_coe_smul (K := 𝕜) t z).symm
    rw [hsmul_r, ContinuousLinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      inv_mul_cancel₀ hfz_pos.ne'] at hmem
    exact lt_irrefl 1 hmem
  obtain ⟨p, hp_cont, hfp⟩ := hf_le
  let S : Submodule 𝕜 E := Submodule.span 𝕜 {x - y}
  let φ₀ : Module.Dual 𝕜 S :=
    { toFun := fun z ↦
        let c : 𝕜 := (Submodule.mem_span_singleton.mp z.2).choose
        c * (f (x - y) : 𝕜)
      map_add' := fun z₁ z₂ ↦ by
        have hc₁ := (Submodule.mem_span_singleton.mp z₁.2).choose_spec
        have hc₂ := (Submodule.mem_span_singleton.mp z₂.2).choose_spec
        have hc₁₂ := (Submodule.mem_span_singleton.mp (z₁ + z₂).2).choose_spec
        have heq : (Submodule.mem_span_singleton.mp (z₁ + z₂).2).choose =
            (Submodule.mem_span_singleton.mp z₁.2).choose +
            (Submodule.mem_span_singleton.mp z₂.2).choose := by
          apply smul_left_injective 𝕜 hsub
          change (Submodule.mem_span_singleton.mp (z₁ + z₂).2).choose • (x - y) =
            ((Submodule.mem_span_singleton.mp z₁.2).choose +
              (Submodule.mem_span_singleton.mp z₂.2).choose) • (x - y)
          rw [add_smul, hc₁, hc₂, hc₁₂]; rfl
        rw [heq, add_mul]
      map_smul' := fun a z ↦ by
        have hc := (Submodule.mem_span_singleton.mp z.2).choose_spec
        have hca := (Submodule.mem_span_singleton.mp (a • z).2).choose_spec
        have heq : (Submodule.mem_span_singleton.mp (a • z).2).choose =
            a * (Submodule.mem_span_singleton.mp z.2).choose := by
          apply smul_left_injective 𝕜 hsub
          change (Submodule.mem_span_singleton.mp (a • z).2).choose • (x - y) =
            (a * (Submodule.mem_span_singleton.mp z.2).choose) • (x - y)
          rw [mul_smul, hc, hca]; rfl
        simp only [RingHom.id_apply, smul_eq_mul, heq, mul_assoc] }
  have hφ₀_le : ∀ z : S, ‖φ₀ z‖ ≤ p z.1 := fun z ↦ by
    have hc := (Submodule.mem_span_singleton.mp z.2).choose_spec
    set c : 𝕜 := (Submodule.mem_span_singleton.mp z.2).choose
    change ‖c * (f (x - y) : 𝕜)‖ ≤ p z.1
    rw [norm_mul, RCLike.norm_ofReal, ← hc, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hfp (x - y)) (norm_nonneg c)
  obtain ⟨φ, hφ_ext, _⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm S φ₀ hp_cont hφ₀_le
  have hφ_sub : φ (x - y) ≠ 0 := by
    have hmem : x - y ∈ S := Submodule.subset_span (mem_singleton _)
    have h1 := hφ_ext ⟨x - y, hmem⟩
    have hc := (Submodule.mem_span_singleton.mp hmem).choose_spec
    have hc1 : (Submodule.mem_span_singleton.mp hmem).choose = 1 :=
      smul_left_injective 𝕜 hsub (by
        change (Submodule.mem_span_singleton.mp hmem).choose • (x - y) = (1 : 𝕜) • (x - y)
        rw [hc, one_smul])
    change φ (x - y) = (Submodule.mem_span_singleton.mp hmem).choose * (f (x - y) : 𝕜) at h1
    rw [hc1, one_mul] at h1
    rw [h1]
    exact (RCLike.ofReal_ne_zero).mpr hf
  have h0 : φ (x - y) = 0 := by
    rw [ContinuousLinearMap.map_sub, sub_eq_zero]
    exact congr_arg (fun u : GrothendieckCompletion 𝕜 E ↦ u φ) hxy
  exact hφ_sub h0

/-- **Density of `E` in `GrothendieckCompletion 𝕜 E`**: every linear functional on `StrongDual 𝕜 E`
that is weak-$*$ continuous on every equicontinuous disk is a limit (uniformly on equicontinuous
disks) of point evaluations from `E`.

Proof via the Minkowski gauge of the equicontinuous disk and analytic Hahn–Banach extension on the
graph of the finite-rank evaluation operator. -/
theorem denseRange_evalCLM : DenseRange (evalCLM 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  intro u
  rw [mem_closure_iff_nhds]
  intro U hU
  -- Obtain a single equicontinuous disk `K` and radius `ε > 0` contained in `U` around `u`.
  have hU0 : (fun v : GrothendieckCompletion 𝕜 E ↦ u + v) ⁻¹' U ∈
      𝓝 (0 : GrothendieckCompletion 𝕜 E) := by
    have hc : ContinuousAt (fun v : GrothendieckCompletion 𝕜 E ↦ u + v) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact hc.preimage_mem_nhds (by simpa [add_zero] using hU)
  obtain ⟨⟨s, r⟩, hr_pos, hsr⟩ := withSeminorms.hasBasis_zero_ball.mem_iff.mp hU0
  -- Cover the finite family `s` of equicontinuous disks by a single equicontinuous disk `K₀`.
  have hcover : ∀ t : Finset {K : Set (StrongDual 𝕜 E) //
      K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E},
      ∃ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E, ∀ a ∈ t, a.1 ⊆ K := by
    intro t
    induction t using Finset.induction with
    | empty =>
      exact ⟨StrongDual.polar 𝕜 univ,
        StrongDual.polar_mem_equicontinuousDiskCompactology 𝕜 E Filter.univ_mem,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a t' _ ih =>
      obtain ⟨K₁, hK₁, hsub₁⟩ := ih
      obtain ⟨K₂, hK₂, haK₂, hK₁K₂⟩ :=
        StrongDual.directedOn_equicontinuousDiskCompactology 𝕜 E a.1 a.2 K₁ hK₁
      refine ⟨K₂, hK₂, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact haK₂
      · exact (hsub₁ b hbt).trans hK₁K₂
  obtain ⟨K₀, hK₀, hsK₀⟩ := hcover s
  -- Rescale `K₀` by `c` with `‖c‖ > 2 / r` so error `≤ 1` on `K := c • K₀` gives `< r` on `K₀`.
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (2 / r)
  have hc_pos : 0 < ‖c‖ := (by positivity : (0 : ℝ) < 2 / r).trans hc
  set K : Set (StrongDual 𝕜 E) := c • K₀
  have hK : K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E :=
    StrongDual.smul_mem_equicontinuousDiskCompactology 𝕜 E hK₀ c
  have h0K : (0 : StrongDual 𝕜 E) ∈ K := hK.2.2.2
  have hK_bal : Balanced 𝕜 K := hK.2.2.1.1
  have hK_conv : Convex ℝ K := convex_RCLike_iff_convex_real.mp hK.2.2.1.2
  -- Use weak-* continuity of `u` at `0 ∈ K` to find a finite set `A : Finset E` and `δ > 0`.
  have hu_cont : ContinuousWithinAt
      (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ))
      (StrongDual.toWeakDual '' K) 0 :=
    u.continuousOn_equicontinuousDisk K hK 0 ⟨0, h0K, rfl⟩
  have hpre : (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ)) ⁻¹'
      Metric.ball 0 1 ∈ 𝓝[StrongDual.toWeakDual '' K] (0 : WeakDual 𝕜 E) := by
    refine hu_cont ?_
    change Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (u (StrongDual.toWeakDual.symm (0 : WeakDual 𝕜 E)))
    have h0val : u (StrongDual.toWeakDual.symm (0 : WeakDual 𝕜 E)) = 0 := u.map_zero
    rw [h0val]
    exact Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
  obtain ⟨V, hV_nhds, hV_sub⟩ := hpre
  obtain ⟨⟨A, δ⟩, hδ_pos, hAδ⟩ :=
    ((topDualPairing 𝕜 E).weakBilin_withSeminorms.hasBasis_zero_ball).mem_iff.mp hV_nhds
  have hu_small : ∀ φ ∈ K, (∀ y ∈ A, ‖φ y‖ < δ) → ‖u φ‖ ≤ 1 := by
    intro φ hφ hφA
    have hball : φ ∈ (A.sup (topDualPairing 𝕜 E).toSeminormFamily).ball 0 δ := by
      rw [Seminorm.mem_ball_zero, Seminorm.finset_sup_apply]
      exact (Finset.sup_lt_iff (α := ℝ≥0) (a := ⟨δ, hδ_pos.le⟩) hδ_pos).mpr fun y hy ↦ hφA y hy
    have hball' : StrongDual.toWeakDual φ ∈ V := hAδ hball
    have hmem : u φ ∈ Metric.ball (0 : 𝕜) 1 :=
      hV_sub ⟨hball', mem_image_of_mem _ hφ⟩
    exact (mem_ball_zero_iff.mp hmem).le
  -- Construct the Minkowski gauge seminorm of `K` on `W := Submodule.span 𝕜 K`.
  let W : Submodule 𝕜 (StrongDual 𝕜 E) := Submodule.span 𝕜 K
  let KW : Set W := ((↑) : W → StrongDual 𝕜 E) ⁻¹' K
  have hKW_bal : Balanced 𝕜 KW := by
    intro a ha φ hφ
    rcases hφ with ⟨ψ, hψ, rfl⟩
    exact hK_bal.smul_mem ha hψ
  have hKW_conv : Convex ℝ KW := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦
    hK_conv hφ₁ hφ₂ ha hb hab
  have hKW_abs : Absorbent ℝ KW := by
    have hspan_abs : ∀ φ ∈ W, ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, r ≤ |a| → φ ∈ a • K := by
      intro φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · intro ψ hψ
        refine ⟨1, one_pos, fun a ha ↦ ?_⟩
        have ha_ne : a ≠ 0 := by
          intro h0; rw [h0, abs_zero] at ha; linarith
        refine ⟨a⁻¹ • ψ, ?_, smul_inv_smul₀ ha_ne ψ⟩
        have hnorm : ‖((a⁻¹ : ℝ) : 𝕜)‖ ≤ 1 := by
          rw [RCLike.norm_ofReal, abs_inv]
          exact inv_le_one_of_one_le₀ ha
        have hsmul : ((a⁻¹ : ℝ) : 𝕜) • ψ = a⁻¹ • ψ :=
          (RCLike.real_smul_eq_coe_smul (K := 𝕜) a⁻¹ ψ).symm
        rw [← hsmul]
        exact hK_bal.smul_mem hnorm hψ
      · refine ⟨1, one_pos, fun a _ ↦ ⟨0, h0K, smul_zero a⟩⟩
      · intro ψ₁ ψ₂ _ _ ih₁ ih₂
        obtain ⟨r₁, hr₁, h₁⟩ := ih₁
        obtain ⟨r₂, hr₂, h₂⟩ := ih₂
        refine ⟨r₁ + r₂, add_pos hr₁ hr₂, fun a ha ↦ ?_⟩
        set t₁ : ℝ := r₁ / (r₁ + r₂)
        set t₂ : ℝ := r₂ / (r₁ + r₂)
        have ht₁_pos : 0 < t₁ := div_pos hr₁ (add_pos hr₁ hr₂)
        have ht₂_pos : 0 < t₂ := div_pos hr₂ (add_pos hr₁ hr₂)
        have hsum : t₁ + t₂ = 1 := by
          dsimp [t₁, t₂]; field_simp
        have ha1 : r₁ ≤ |t₁ * a| := by
          rw [abs_mul, abs_of_pos ht₁_pos]
          calc r₁ = t₁ * (r₁ + r₂) := by dsimp [t₁]; field_simp
            _ ≤ t₁ * |a| := mul_le_mul_of_nonneg_left ha ht₁_pos.le
        have ha2 : r₂ ≤ |t₂ * a| := by
          rw [abs_mul, abs_of_pos ht₂_pos]
          calc r₂ = t₂ * (r₁ + r₂) := by dsimp [t₂]; field_simp
            _ ≤ t₂ * |a| := mul_le_mul_of_nonneg_left ha ht₂_pos.le
        obtain ⟨k₁, hk₁, hk₁_eq⟩ := h₁ (t₁ * a) ha1
        obtain ⟨k₂, hk₂, hk₂_eq⟩ := h₂ (t₂ * a) ha2
        refine ⟨t₁ • k₁ + t₂ • k₂, hK_conv hk₁ hk₂ ht₁_pos.le ht₂_pos.le hsum, ?_⟩
        change a • (t₁ • k₁ + t₂ • k₂) = ψ₁ + ψ₂
        change (t₁ * a) • k₁ = ψ₁ at hk₁_eq
        change (t₂ * a) • k₂ = ψ₂ at hk₂_eq
        rw [smul_add, smul_smul, smul_smul, mul_comm a t₁, mul_comm a t₂, hk₁_eq, hk₂_eq]
      · intro b ψ _ ih
        obtain ⟨r, hr, hψ⟩ := ih
        by_cases hb : b = 0
        · subst hb
          rw [zero_smul]
          exact ⟨1, one_pos, fun a _ ↦ ⟨0, h0K, smul_zero a⟩⟩
        · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
          refine ⟨‖b‖ * r, mul_pos hb_pos hr, fun a ha ↦ ?_⟩
          have hdiv : r ≤ |a / ‖b‖| := by
            rw [abs_div, abs_of_pos hb_pos, le_div_iff₀ hb_pos, mul_comm]
            exact ha
          obtain ⟨k, hk, hk_eq⟩ := hψ (a / ‖b‖) hdiv
          set θ : 𝕜 := b / (‖b‖ : 𝕜)
          have hθ_norm : ‖θ‖ ≤ 1 := by
            dsimp [θ]
            rw [norm_div, RCLike.norm_ofReal, abs_of_pos hb_pos, div_self hb_pos.ne']
          refine ⟨θ • k, hK_bal.smul_mem hθ_norm hk, ?_⟩
          change a • (θ • k) = b • ψ
          change (a / ‖b‖) • k = ψ at hk_eq
          have heq1 : a • (θ • k) = ((a : 𝕜) * θ) • k := by
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
          have heq2 : (a : 𝕜) * θ = b * ((a / ‖b‖ : ℝ) : 𝕜) := by
            dsimp [θ]
            push_cast
            ring
          rw [heq1, heq2, mul_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), hk_eq]
    rw [absorbent_iff_forall_absorbs_singleton]
    intro φ
    rw [absorbs_iff_norm]
    obtain ⟨r, _, hφ⟩ := hspan_abs φ.1 φ.2
    refine ⟨r, fun a ha ↦ singleton_subset_iff.mpr ?_⟩
    obtain ⟨k, hk, hk_eq⟩ := hφ a (by simpa only [Real.norm_eq_abs] using ha)
    have hkW : k ∈ W := Submodule.subset_span hk
    exact ⟨⟨k, hkW⟩, hk, Subtype.ext hk_eq⟩
  let pK : Seminorm 𝕜 W := gaugeSeminorm hKW_bal hKW_conv hKW_abs
  -- Define the finite-rank evaluation operator `T : W →ₗ[𝕜] (A → 𝕜)` scaled by `2 / δ`.
  let T : W →ₗ[𝕜] (A → 𝕜) :=
    { toFun := fun φ y ↦ ((2 / δ : ℝ) : 𝕜) * φ.1 y.1
      map_add' := fun φ₁ φ₂ ↦ by ext y; simp [mul_add]
      map_smul' := fun a φ ↦ by ext y; simp [mul_left_comm] }
  -- Prove the domination bound `‖u φ.1‖ ≤ max (pK φ) ‖T φ‖` for every `φ : W`.
  have hdom : ∀ φ : W, ‖u φ.1‖ ≤ max (pK φ) ‖T φ‖ := by
    intro φ
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set R : ℝ := max (pK φ) ‖T φ‖ + η
    have hR_pos : 0 < R := by
      have : 0 ≤ max (pK φ) ‖T φ‖ := le_max_of_le_left (apply_nonneg pK φ)
      linarith
    have hpK_lt : pK (((R⁻¹ : ℝ) : 𝕜) • φ) < 1 := by
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)]
      rw [inv_mul_lt_one₀ hR_pos]
      have : pK φ ≤ max (pK φ) ‖T φ‖ := le_max_left _ _
      linarith
    have hmem_KW : ((R⁻¹ : ℝ) : 𝕜) • φ ∈ KW :=
      setOfPred_gauge_lt_one_subset_self hKW_conv h0K hKW_abs hpK_lt
    have hsmall_A : ∀ y ∈ A, ‖(((R⁻¹ : ℝ) : 𝕜) • φ).1 y‖ < δ := by
      intro y hy
      have hTy : ‖T φ ⟨y, hy⟩‖ ≤ ‖T φ‖ := norm_le_pi_norm (T φ) ⟨y, hy⟩
      have hT_lt : ‖T φ‖ < R := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      have h2δ : 0 < 2 / δ := by positivity
      have hTy_eq : ‖T φ ⟨y, hy⟩‖ = (2 / δ) * ‖φ.1 y‖ := by
        change ‖((2 / δ : ℝ) : 𝕜) * φ.1 y‖ = (2 / δ) * ‖φ.1 y‖
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos h2δ]
      have hφy : ‖φ.1 y‖ < R * (δ / 2) := by
        have hlt : (2 / δ) * ‖φ.1 y‖ < R := by linarith
        calc ‖φ.1 y‖ = (δ / 2) * ((2 / δ) * ‖φ.1 y‖) := by field_simp
          _ < (δ / 2) * R := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = R * (δ / 2) := mul_comm _ _
      have hval : ‖(((R⁻¹ : ℝ) : 𝕜) • φ).1 y‖ = R⁻¹ * ‖φ.1 y‖ := by
        change ‖((R⁻¹ : ℝ) : 𝕜) * φ.1 y‖ = R⁻¹ * ‖φ.1 y‖
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)]
      rw [hval]
      calc R⁻¹ * ‖φ.1 y‖ < R⁻¹ * (R * (δ / 2)) :=
            mul_lt_mul_of_pos_left hφy (inv_pos.mpr hR_pos)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have hu_scaled : ‖u (((R⁻¹ : ℝ) : 𝕜) • φ).1‖ ≤ 1 := hu_small _ hmem_KW hsmall_A
    have hu_eq : ‖u (((R⁻¹ : ℝ) : 𝕜) • φ).1‖ = R⁻¹ * ‖u φ.1‖ := by
      change ‖u (((R⁻¹ : ℝ) : 𝕜) • φ.1)‖ = R⁻¹ * ‖u φ.1‖
      rw [GrothendieckCompletion.map_smul, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hR_pos)]
    rw [hu_eq] at hu_scaled
    exact (inv_mul_le_one₀ hR_pos).mp hu_scaled
  -- Apply Hahn–Banach on `W × (A → 𝕜)` with seminorm `pK ∘ fst ⊔ normSeminorm ∘ snd`.
  let N : Seminorm 𝕜 (W × (A → 𝕜)) :=
    pK.comp (LinearMap.fst 𝕜 W (A → 𝕜)) ⊔
      (normSeminorm 𝕜 (A → 𝕜)).comp (LinearMap.snd 𝕜 W (A → 𝕜))
  let S : Submodule 𝕜 (W × (A → 𝕜)) := T.graph
  let f : Module.Dual 𝕜 S :=
    { toFun := fun z ↦ u z.1.1.1
      map_add' := fun z₁ z₂ ↦ u.map_add z₁.1.1.1 z₂.1.1.1
      map_smul' := fun a z ↦ u.map_smul a z.1.1.1 }
  have hf_le : ∀ z : S, ‖f z‖ ≤ N z.1 := by
    intro z
    have hgraph : z.1.2 = T z.1.1 := z.2
    have hN_eq : N z.1 = max (pK z.1.1) ‖z.1.2‖ := rfl
    rw [hN_eq, hgraph]
    exact hdom z.1.1
  obtain ⟨G, hG_ext, hG_le⟩ := Module.Dual.exists_extension_of_le_seminorm S f hf_le
  -- Extract the approximating vector `x ∈ E` from the second-coordinate component of `G`.
  classical
  let x : E := ∑ y : A, (((2 / δ : ℝ) : 𝕜) * G (0, Pi.single y 1)) • y.1
  -- Verify `φ x = G (0, T φ)` for every `φ : W`.
  have hφx_eq : ∀ φ : W, φ.1 x = G (0, T φ) := by
    intro φ
    have h1 : φ.1 x = ∑ y : A, (((2 / δ : ℝ) : 𝕜) * G (0, Pi.single y 1)) * φ.1 y.1 := by
      dsimp [x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    have hT_decomp : (0, T φ) = ∑ y : A, (T φ y) • ((0 : W), Pi.single y (1 : 𝕜)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp
      · ext y
        rw [Prod.snd_sum, Finset.sum_apply]
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ y]
        simp
    have h2 : G (0, T φ) = ∑ y : A, (T φ y) * G (0, Pi.single y 1) := by
      conv_lhs => rw [hT_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (((2 / δ : ℝ) : 𝕜) * G (0, Pi.single y 1)) * φ.1 y.1 =
      (((2 / δ : ℝ) : 𝕜) * φ.1 y.1) * G (0, Pi.single y 1)
    ring
  -- Conclude `‖u φ - φ x‖ ≤ 1` for every `φ ∈ K`.
  have herr_K : ∀ φ ∈ K, ‖u φ - φ x‖ ≤ 1 := by
    intro φ hφ
    let φW : W := ⟨φ, Submodule.subset_span hφ⟩
    have hgraph_mem : (φW, T φW) ∈ S := rfl
    have hG_graph : G (φW, T φW) = u φ := hG_ext ⟨(φW, T φW), hgraph_mem⟩
    have hdiff : u φ - φ x = G (φW, 0) := by
      rw [← hG_graph, hφx_eq φW, ← LinearMap.map_sub]
      congr 1
      ext <;> simp
    rw [hdiff]
    have hle := hG_le (φW, 0)
    have hN0 : N (φW, 0) = max (pK φW) 0 := by
      change max (pK φW) ‖(0 : A → 𝕜)‖ = max (pK φW) 0
      rw [norm_zero]
    rw [hN0] at hle
    have hpK_le : pK φW ≤ 1 := gauge_le_one_of_mem hφ
    exact hle.trans (max_le hpK_le zero_le_one)
  -- Translate error `≤ 1` on `K = c • K₀` into `evalCLM 𝕜 E x ∈ U`.
  refine ⟨evalCLM 𝕜 E x, ?_, mem_range_self x⟩
  have hdiff_in : evalCLM 𝕜 E x - u ∈ (s.sup (seminormFamily 𝕜 E)).ball 0 r := by
    rw [Seminorm.mem_ball_zero, Seminorm.finset_sup_apply]
    refine (Finset.sup_lt_iff (α := ℝ≥0) (a := ⟨r, hr_pos.le⟩) hr_pos).mpr fun a ha ↦ ?_
    have haK₀ : a.1 ⊆ K₀ := hsK₀ a ha
    have hbound : diskSeminorm a.1 a.2 (evalCLM 𝕜 E x - u) ≤ 1 / ‖c‖ := by
      refine (diskSeminorm_le_iff a.2 (by positivity)).mpr fun φ hφ ↦ ?_
      have hcφ : c • φ ∈ K := ⟨φ, haK₀ hφ, rfl⟩
      have h1 := herr_K (c • φ) hcφ
      have h2 : ‖u (c • φ) - (c • φ) x‖ = ‖c‖ * ‖φ x - u φ‖ := by
        have hsub_eq : u (c • φ) - (c • φ) x = -(c * (φ x - u φ)) := by
          rw [GrothendieckCompletion.map_smul, _root_.smul_apply, smul_eq_mul]
          ring
        rw [hsub_eq, norm_neg, norm_mul]
      rw [h2] at h1
      change ‖φ x - u φ‖ ≤ 1 / ‖c‖
      rw [le_div_iff₀' hc_pos]
      exact h1
    have h1 : 1 / ‖c‖ < r / 2 := by
      rw [div_lt_div_iff₀ hc_pos two_pos]
      have := (div_lt_iff₀ hr_pos).mp hc
      linarith
    have h2 : r / 2 < r := by linarith
    exact hbound.trans_lt (h1.trans h2)
  have hmemU : u + (evalCLM 𝕜 E x - u) ∈ U := hsr hdiff_in
  simpa only [add_sub_cancel] using hmemU

end CanonicalEmbedding

/-! ### Section 4: Uniform embedding, Grothendieck's Completeness Theorem, and completion iso -/

section CompletenessTheorem

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- On a locally convex uniform space `E`, `evalCLM 𝕜 E` is uniformly inducing. -/
theorem isUniformInducing_evalCLM : IsUniformInducing (evalCLM 𝕜 E) :=
  AddMonoidHom.isUniformInducing_of_isInducing (f := (evalCLM 𝕜 E).toAddMonoidHom)
    isInducing_evalCLM

/-- On a Hausdorff locally convex uniform space `E`, `evalCLM 𝕜 E` is a dense uniform embedding. -/
theorem isUniformEmbedding_evalCLM [T2Space E] : IsUniformEmbedding (evalCLM 𝕜 E) :=
  ⟨isUniformInducing_evalCLM, injective_evalCLM⟩

/-- **Grothendieck's Completeness Theorem**: a locally convex uniform space `E` over
`[RCLike 𝕜]` is complete if and only if every algebraic linear functional
`u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜` whose restriction to every closed absolutely convex equicontinuous
set `K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E` is weak-$*$ continuous is given by
evaluation at some `x : E`. -/
theorem _root_.grothendieck_completeness_iff :
    CompleteSpace E ↔
      ∀ u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜,
        (∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
          ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ))
            (StrongDual.toWeakDual '' K)) →
        ∃ x : E, ∀ φ : StrongDual 𝕜 E, u φ = φ x := by
  constructor
  · intro _ u hu
    let uG : GrothendieckCompletion 𝕜 E :=
      { toLinearMap := u
        continuousOn_equicontinuousDisk := hu }
    have hclosed : IsClosed (range (evalCLM 𝕜 E)) :=
      (isUniformInducing_evalCLM.isComplete_range).isClosed
    have hrange : range (evalCLM 𝕜 E) = univ := by
      rw [← hclosed.closure_eq]
      exact denseRange_evalCLM.closure_eq
    have hmem : uG ∈ range (evalCLM 𝕜 E) := by rw [hrange]; trivial
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, fun φ ↦ (congr_arg (fun v : GrothendieckCompletion 𝕜 E ↦ v φ) hx).symm⟩
  · intro hsurj
    have hsurj_eval : Surjective (evalCLM 𝕜 E) := fun u ↦ by
      obtain ⟨x, hx⟩ := hsurj u.toLinearMap u.continuousOn_equicontinuousDisk
      exact ⟨x, by ext φ; exact (hx φ).symm⟩
    have hcompl : IsComplete (range (evalCLM 𝕜 E)) := by
      rw [hsurj_eval.range_eq]
      exact completeSpace_iff_isComplete_univ.mp inferInstance
    exact (completeSpace_iff_isComplete_range isUniformInducing_evalCLM).mpr hcompl

/-- **Grothendieck's Completeness Theorem (Polar Form)**: a locally convex uniform space
`E` is complete if and only if every algebraic linear functional `u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜`
that is weak-$*$ continuous on `WeakDual.polar 𝕜 U` for every `0`-neighborhood `U ∈ 𝓝 (0 : E)`
is given by evaluation at some `x : E`. -/
theorem _root_.grothendieck_completeness_polar_iff :
    CompleteSpace E ↔
      ∀ u : StrongDual 𝕜 E →ₗ[𝕜] 𝕜,
        (∀ U ∈ 𝓝 (0 : E),
          ContinuousOn (fun ψ : WeakDual 𝕜 E ↦ u (StrongDual.toWeakDual.symm ψ))
            (WeakDual.polar 𝕜 U)) →
        ∃ x : E, ∀ φ : StrongDual 𝕜 E, u φ = φ x := by
  rw [grothendieck_completeness_iff (𝕜 := 𝕜) (E := E)]
  constructor
  · intro h u hu
    exact h u ((continuousOn_equicontinuousDisk_iff_polar u).mpr hu)
  · intro h u hu
    exact h u ((continuousOn_equicontinuousDisk_iff_polar u).mp hu)

variable (𝕜 E) in
/-- **Canonical Identification of the Completion**: for any locally convex uniform space
`E` with `[UniformContinuousConstSMul 𝕜 E]`, the separated uniform completion
`UniformSpace.Completion E` is topologically linearly isomorphic to `GrothendieckCompletion 𝕜 E`
via the unique continuous linear extension of `evalCLM 𝕜 E`. -/
noncomputable def completionCLE [UniformContinuousConstSMul 𝕜 E] :
    UniformSpace.Completion E ≃L[𝕜] GrothendieckCompletion 𝕜 E :=
  let toFun : UniformSpace.Completion E →L[𝕜] GrothendieckCompletion 𝕜 E :=
    (evalCLM 𝕜 E).fromCompletion
  let invFun : GrothendieckCompletion 𝕜 E →L[𝕜] UniformSpace.Completion E :=
    (UniformSpace.Completion.toComplL : E →L[𝕜] UniformSpace.Completion E).extend (evalCLM 𝕜 E)
  { toLinearMap := toFun.toLinearMap
    invFun := invFun
    left_inv := fun z ↦ by
      have hcomp : invFun.comp toFun = ContinuousLinearMap.id 𝕜 (UniformSpace.Completion E) := by
        let iL : E →L[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplL
        have h1 : iL.fromCompletion = invFun.comp toFun :=
          ContinuousLinearMap.fromCompletion_unique iL (invFun.comp toFun) fun x ↦ by
            simp only [ContinuousLinearMap.comp_apply, toFun, invFun, iL,
              ContinuousLinearMap.fromCompletion_apply_coe,
              ContinuousLinearMap.extend_eq _ denseRange_evalCLM isUniformInducing_evalCLM]
        have h2 : iL.fromCompletion = ContinuousLinearMap.id 𝕜 (UniformSpace.Completion E) :=
          ContinuousLinearMap.fromCompletion_unique iL _ fun _ ↦ rfl
        exact h1.symm.trans h2
      exact congr_arg
        (fun f : UniformSpace.Completion E →L[𝕜] UniformSpace.Completion E ↦ f z) hcomp
    right_inv := fun u ↦ by
      have hcomp : toFun.comp invFun = ContinuousLinearMap.id 𝕜 (GrothendieckCompletion 𝕜 E) := by
        have h1 : (toFun.comp invFun).comp (evalCLM 𝕜 E) = evalCLM 𝕜 E := by
          ext x φ
          simp only [ContinuousLinearMap.comp_apply, toFun, invFun,
            ContinuousLinearMap.extend_eq _ denseRange_evalCLM isUniformInducing_evalCLM,
            UniformSpace.Completion.coe_toComplL, ContinuousLinearMap.fromCompletion_apply_coe]
        have h2 := ContinuousLinearMap.extend_unique (evalCLM 𝕜 E) denseRange_evalCLM
          isUniformInducing_evalCLM (toFun.comp invFun) h1
        have h3 := ContinuousLinearMap.extend_unique (evalCLM 𝕜 E) denseRange_evalCLM
          isUniformInducing_evalCLM (ContinuousLinearMap.id 𝕜 (GrothendieckCompletion 𝕜 E)) rfl
        exact h2.symm.trans h3
      exact congr_arg (fun f : GrothendieckCompletion 𝕜 E →L[𝕜] GrothendieckCompletion 𝕜 E ↦ f u)
        hcomp
    continuous_toFun := toFun.continuous
    continuous_invFun := invFun.continuous }

@[simp, grind =]
theorem completionCLE_coe [UniformContinuousConstSMul 𝕜 E] (x : E) :
    completionCLE 𝕜 E (x : UniformSpace.Completion E) = evalCLM 𝕜 E x :=
  ContinuousLinearMap.fromCompletion_apply_coe (evalCLM 𝕜 E) x

@[simp, grind =]
theorem completionCLE_symm_evalCLM [UniformContinuousConstSMul 𝕜 E] (x : E) :
    (completionCLE 𝕜 E).symm (evalCLM 𝕜 E x) = (x : UniformSpace.Completion E) :=
  ContinuousLinearMap.extend_eq _ denseRange_evalCLM isUniformInducing_evalCLM x

end CompletenessTheorem

end GrothendieckCompletion
