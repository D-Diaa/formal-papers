/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Equicontinuous Dual Sets, Banach–Alaoglu Compactness, and the Equicontinuous Compactology

This module develops the theory of equicontinuous subsets of the continuous dual `StrongDual 𝕜 E`
of a topological vector space `E` over `𝕜` (`[RCLike 𝕜]`):

1. **Equicontinuous sets and seminorm/polar characterizations**: `StrongDual.IsEquicontinuous`,
   characterization via polars of `0`-neighborhoods and continuous seminorms, and permanence under
   subsets, finite unions, scalar multiples, Minkowski sums, weak-$*$ closures, and weak-$*$ closed
   absolutely convex hulls.
2. **Banach–Alaoglu–Bourbaki for equicontinuous sets**: every equicontinuous set in `E'` is
   relatively `σ(E', E)`-compact, a weak-$*$ closed equicontinuous set is `σ(E', E)`-compact, and
   the weak-$*$ closed absolutely convex hull of `insert 0 H` is a Mackey disk.
3. **Boundedness hierarchy and barrelled equivalence**: equicontinuous sets are strongly bounded
   (`β(E', E)`) and weakly bounded (`σ(E', E)`); on a barrelled space, equicontinuity, relative
   `σ(E', E)`-compactness, `β(E', E)`-boundedness, and `σ(E', E)`-boundedness are equivalent
   (`BarrelledSpace.isEquicontinuous_tfae`).
4. **Coincidence of topologies on equicontinuous sets**: on an equicontinuous set `H ⊆ E'`,
   pointwise convergence on any dense subset of `E` implies `σ(E', E)`-convergence, and
   `σ(E', E)`-convergence implies uniform convergence on every compact (and every totally bounded)
   subset of `E`.
5. **The equicontinuous compactology**: `StrongDual.equicontinuousCompactology` and its cofinal
   basis `StrongDual.equicontinuousDiskCompactology` of closed absolutely convex equicontinuous
   sets, with all compactology closure and covering axioms.

## Main declarations

- `StrongDual.IsEquicontinuous`, `StrongDual.isEquicontinuous_def`,
  `StrongDual.isEquicontinuous_iff`, `StrongDual.isEquicontinuous_iff_exists_mem_nhds_polar`,
  `StrongDual.isEquicontinuous_polar_nhds`,
  `StrongDual.isEquicontinuous_iff_exists_continuous_seminorm`,
  `StrongDual.isEquicontinuous_empty`, `StrongDual.isEquicontinuous_singleton`,
  `StrongDual.isEquicontinuous_finite`, `StrongDual.IsEquicontinuous.subset`,
  `StrongDual.IsEquicontinuous.union`, `StrongDual.IsEquicontinuous.smul`,
  `StrongDual.IsEquicontinuous.add`, `StrongDual.IsEquicontinuous.closure_weakDual`,
  `StrongDual.IsEquicontinuous.closedAbsConvexHull_weakDual`
- `StrongDual.IsEquicontinuous.isCompact_closure_weakDual`,
  `StrongDual.IsEquicontinuous.isCompact_weakDual_iff_isClosed`,
  `StrongDual.isMackeyDisk_polar_nhds`,
  `StrongDual.IsEquicontinuous.isMackeyDisk_closedAbsConvexHull_insert_zero`
- `StrongDual.IsEquicontinuous.isVonNBounded_strongDual`,
  `StrongDual.IsEquicontinuous.isVonNBounded_weakDual`,
  `BarrelledSpace.isEquicontinuous_tfae`
- `StrongDual.IsEquicontinuous.tendsto_weakDual_of_dense`,
  `StrongDual.IsEquicontinuous.tendsto_uniform_of_isCompact`,
  `StrongDual.IsEquicontinuous.tendsto_uniform_of_totallyBounded`
- `StrongDual.equicontinuousCompactology`, `StrongDual.equicontinuousCompactology_def`,
  `StrongDual.mem_equicontinuousCompactology_iff`,
  `StrongDual.mem_equicontinuousCompactology_iff_isClosed`,
  `StrongDual.singleton_mem_equicontinuousCompactology`,
  `StrongDual.sUnion_equicontinuousCompactology_eq_univ`,
  `StrongDual.mem_equicontinuousCompactology_of_subset_isClosed`,
  `StrongDual.union_mem_equicontinuousCompactology`,
  `StrongDual.directedOn_equicontinuousCompactology`,
  `StrongDual.add_mem_equicontinuousCompactology`,
  `StrongDual.smul_mem_equicontinuousCompactology`,
  `StrongDual.polar_mem_equicontinuousCompactology`
- `StrongDual.equicontinuousDiskCompactology`, `StrongDual.equicontinuousDiskCompactology_def`,
  `StrongDual.mem_equicontinuousDiskCompactology_iff`,
  `StrongDual.equicontinuousDiskCompactology_subset`,
  `StrongDual.isCompact_of_mem_equicontinuousDiskCompactology`,
  `StrongDual.polar_mem_equicontinuousDiskCompactology`,
  `StrongDual.exists_mem_equicontinuousDiskCompactology_superset`,
  `StrongDual.directedOn_equicontinuousDiskCompactology`,
  `StrongDual.smul_mem_equicontinuousDiskCompactology`,
  `StrongDual.sUnion_equicontinuousDiskCompactology_eq_univ`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder Pointwise Uniformity

/-! ### Section 1: Equicontinuous sets in the continuous dual -/

namespace StrongDual

section BasicDef

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset `H ⊆ StrongDual 𝕜 E` is **equicontinuous** if the family of continuous linear
functionals indexed by `H` is equicontinuous on `E`. -/
def IsEquicontinuous (H : Set (StrongDual 𝕜 E)) : Prop :=
  Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x)

/-- Definitional unfolding of `StrongDual.IsEquicontinuous`. -/
theorem isEquicontinuous_def (H : Set (StrongDual 𝕜 E)) :
    IsEquicontinuous H = Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) := rfl

/-- Equivalence characterization of `StrongDual.IsEquicontinuous`. -/
@[simp, grind =]
theorem isEquicontinuous_iff {H : Set (StrongDual 𝕜 E)} :
    IsEquicontinuous H ↔ Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) := Iff.rfl

end BasicDef

section PolarAndPermanence

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- A subset `H ⊆ StrongDual 𝕜 E` is equicontinuous if and only if it is contained in the polar
`StrongDual.polar 𝕜 U` of some `0`-neighborhood `U ⊆ E`. -/
theorem isEquicontinuous_iff_exists_mem_nhds_polar {H : Set (StrongDual 𝕜 E)} :
    IsEquicontinuous H ↔ ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U :=
  StrongDual.equicontinuous_iff_exists_mem_nhds_polar

/-- The polar of any `0`-neighborhood in `E` is equicontinuous in `StrongDual 𝕜 E`. -/
theorem isEquicontinuous_polar_nhds {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    IsEquicontinuous (StrongDual.polar 𝕜 U) :=
  isEquicontinuous_iff_exists_mem_nhds_polar.mpr ⟨U, hU, Subset.rfl⟩

/-- The empty subset of `StrongDual 𝕜 E` is equicontinuous. -/
theorem isEquicontinuous_empty : IsEquicontinuous (∅ : Set (StrongDual 𝕜 E)) :=
  isEquicontinuous_iff_exists_mem_nhds_polar.mpr ⟨univ, univ_mem, empty_subset _⟩

/-- Every singleton in `StrongDual 𝕜 E` is equicontinuous. -/
theorem isEquicontinuous_singleton (φ : StrongDual 𝕜 E) :
    IsEquicontinuous ({φ} : Set (StrongDual 𝕜 E)) := by
  refine isEquicontinuous_iff_exists_mem_nhds_polar.mpr
    ⟨φ ⁻¹' Metric.closedBall (0 : 𝕜) 1, ?_, ?_⟩
  · have h0 : φ 0 = 0 := φ.map_zero
    exact φ.continuous.continuousAt.preimage_mem_nhds
      (h0.symm ▸ Metric.closedBall_mem_nhds 0 one_pos)
  · rintro ψ rfl x hx
    simpa using hx

/-- Every subset of an equicontinuous set is equicontinuous. -/
theorem IsEquicontinuous.subset {H₁ H₂ : Set (StrongDual 𝕜 E)} (hH₂ : IsEquicontinuous H₂)
    (hsub : H₁ ⊆ H₂) : IsEquicontinuous H₁ := by
  obtain ⟨U, hU, hH₂U⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH₂
  exact isEquicontinuous_iff_exists_mem_nhds_polar.mpr ⟨U, hU, hsub.trans hH₂U⟩

/-- The union of two equicontinuous sets is equicontinuous. -/
theorem IsEquicontinuous.union {H₁ H₂ : Set (StrongDual 𝕜 E)} (h₁ : IsEquicontinuous H₁)
    (h₂ : IsEquicontinuous H₂) : IsEquicontinuous (H₁ ∪ H₂) := by
  obtain ⟨U₁, hU₁, hH₁U⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp h₁
  obtain ⟨U₂, hU₂, hH₂U⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp h₂
  refine isEquicontinuous_iff_exists_mem_nhds_polar.mpr ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, ?_⟩
  rintro φ (hφ | hφ) x ⟨hx₁, hx₂⟩
  · exact hH₁U hφ x hx₁
  · exact hH₂U hφ x hx₂

/-- Every finite subset of `StrongDual 𝕜 E` is equicontinuous. -/
theorem isEquicontinuous_finite {H : Set (StrongDual 𝕜 E)} (hH : H.Finite) :
    IsEquicontinuous H := by
  refine isEquicontinuous_iff_exists_mem_nhds_polar.mpr
    ⟨⋂ φ ∈ H, φ ⁻¹' Metric.closedBall (0 : 𝕜) 1, ?_, ?_⟩
  · refine (Filter.biInter_mem hH).mpr fun φ _ ↦ ?_
    have h0 : φ 0 = 0 := φ.map_zero
    exact φ.continuous.continuousAt.preimage_mem_nhds
      (h0.symm ▸ Metric.closedBall_mem_nhds 0 one_pos)
  · intro φ hφ x hx
    have hmem : x ∈ φ ⁻¹' Metric.closedBall (0 : 𝕜) 1 := mem_iInter₂.mp hx φ hφ
    simpa using hmem

/-- Scalar multiples of an equicontinuous set are equicontinuous. -/
theorem IsEquicontinuous.smul {H : Set (StrongDual 𝕜 E)} (hH : IsEquicontinuous H) (c : 𝕜) :
    IsEquicontinuous (c • H) := by
  by_cases hc : c = 0
  · subst hc
    refine (isEquicontinuous_singleton (0 : StrongDual 𝕜 E)).subset ?_
    rintro _ ⟨φ, -, rfl⟩
    simp
  · obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
    refine isEquicontinuous_iff_exists_mem_nhds_polar.mpr
      ⟨c⁻¹ • U, (set_smul_mem_nhds_zero_iff (inv_ne_zero hc)).mpr hU, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨u, hu, rfl⟩
    change ‖(c • φ) (c⁻¹ • u)‖ ≤ 1
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]
    exact hHU hφ u hu

/-- The Minkowski sum of two equicontinuous sets is equicontinuous. -/
theorem IsEquicontinuous.add {H₁ H₂ : Set (StrongDual 𝕜 E)} (h₁ : IsEquicontinuous H₁)
    (h₂ : IsEquicontinuous H₂) : IsEquicontinuous (H₁ + H₂) := by
  obtain ⟨U₁, hU₁, hH₁U⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp h₁
  obtain ⟨U₂, hU₂, hH₂U⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp h₂
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hV : (2 : 𝕜)⁻¹ • (U₁ ∩ U₂) ∈ 𝓝 (0 : E) :=
    (set_smul_mem_nhds_zero_iff (inv_ne_zero htwo)).mpr (inter_mem hU₁ hU₂)
  refine isEquicontinuous_iff_exists_mem_nhds_polar.mpr ⟨(2 : 𝕜)⁻¹ • (U₁ ∩ U₂), hV, ?_⟩
  rintro _ ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩ _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
  change ‖(φ₁ + φ₂) ((2 : 𝕜)⁻¹ • u)‖ ≤ 1
  rw [add_apply, map_smul, map_smul, ← smul_add, norm_smul, norm_inv,
    RCLike.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖φ₁ u + φ₂ u‖
      ≤ (2 : ℝ)⁻¹ * (‖φ₁ u‖ + ‖φ₂ u‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by gcongr; exacts [hH₁U hφ₁ u hu₁, hH₂U hφ₂ u hu₂]
    _ = 1 := by norm_num

/-- The weak-$*$ closure of an equicontinuous subset of `StrongDual 𝕜 E` is equicontinuous. -/
theorem IsEquicontinuous.closure_weakDual {H : Set (StrongDual 𝕜 E)} (hH : IsEquicontinuous H) :
    IsEquicontinuous
      ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹'
        closure (StrongDual.toWeakDual '' H)) := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  refine (isEquicontinuous_polar_nhds hU).subset fun φ hφ ↦ ?_
  have hsub : StrongDual.toWeakDual '' H ⊆ WeakDual.polar 𝕜 U := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hHU hψ
  exact closure_minimal hsub (WeakDual.isClosed_polar 𝕜 U) hφ

/-- The weak-$*$ closed absolutely convex hull of an equicontinuous subset of `StrongDual 𝕜 E` is
equicontinuous. -/
theorem IsEquicontinuous.closedAbsConvexHull_weakDual {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) :
    IsEquicontinuous
      ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹'
        closedAbsConvexHull 𝕜 (StrongDual.toWeakDual '' H)) := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  refine (isEquicontinuous_polar_nhds hU).subset fun φ hφ ↦ ?_
  have hsub : StrongDual.toWeakDual '' H ⊆ WeakDual.polar 𝕜 U := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hHU hψ
  have heq : WeakDual.polar 𝕜 U = StrongDual.toWeakDual '' StrongDual.polar 𝕜 U := by
    ext ψ
    exact ⟨fun hψ ↦ ⟨StrongDual.toWeakDual.symm ψ, hψ, rfl⟩, by rintro ⟨φ, hφ, rfl⟩; exact hφ⟩
  have habs : AbsConvex 𝕜 (WeakDual.polar 𝕜 U) := by
    have hp := (topDualPairing 𝕜 E).flip.polar_AbsConvex U
    rw [heq]
    refine ⟨fun a ha ↦ ?_, hp.2.linear_image StrongDual.toWeakDual.toLinearMap⟩
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨a • φ, hp.1 a ha (smul_mem_smul_set hφ), map_smul _ _ _⟩
  exact closedAbsConvexHull_min hsub habs (WeakDual.isClosed_polar 𝕜 U) hφ

/-- In a locally convex space `E` over `[RCLike 𝕜]`, a subset `H ⊆ StrongDual 𝕜 E` is
equicontinuous if and only if it is uniformly dominated by a single continuous seminorm on `E`. -/
theorem isEquicontinuous_iff_exists_continuous_seminorm [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [LocallyConvexSpace ℝ E] {H : Set (StrongDual 𝕜 E)} :
    IsEquicontinuous H ↔ ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ φ ∈ H, ∀ x : E, ‖φ x‖ ≤ p x := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  rw [isEquicontinuous_iff_exists_mem_nhds_polar]
  constructor
  · rintro ⟨U, hU, hHU⟩
    obtain ⟨V, ⟨hV0, hVopen, hVabs⟩, hVU⟩ := (nhds_hasBasis_absConvex_open 𝕜 E).mem_iff.mp hU
    let S : AbsConvexOpenSets 𝕜 E := ⟨V, hV0, hVopen, hVabs⟩
    let p : Seminorm 𝕜 E := gaugeSeminormFamily 𝕜 E S
    have hp_cont : Continuous p :=
      (with_gaugeSeminormFamily (𝕜 := 𝕜) (E := E)).continuous_seminorm S
    refine ⟨p, hp_cont, fun φ hφ x ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := p x + ε
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (apply_nonneg p x) hε
    have hmem_ball : (r : 𝕜)⁻¹ • x ∈ p.ball 0 1 := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hr_pos, ← div_eq_inv_mul, div_lt_one hr_pos]
      exact lt_add_of_pos_right (p x) hε
    have hmem_V : (r : 𝕜)⁻¹ • x ∈ V := by
      have hball : p.ball 0 1 = V := gaugeSeminormFamily_ball S
      rwa [hball] at hmem_ball
    have hbd : ‖φ ((r : 𝕜)⁻¹ • x)‖ ≤ 1 := hHU hφ _ (hVU hmem_V)
    rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos,
      ← div_eq_inv_mul, div_le_one hr_pos] at hbd
    exact hbd
  · rintro ⟨p, hp_cont, hpH⟩
    refine ⟨p.ball 0 1, p.ball_mem_nhds hp_cont one_pos, fun φ hφ x hx ↦ ?_⟩
    exact (hpH φ hφ x).trans ((Seminorm.mem_ball_zero p).mp hx).le

end PolarAndPermanence

/-! ### Section 2: Banach–Alaoglu compactness and Mackey disks for equicontinuous sets -/

section BanachAlaoglu

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- **Banach–Alaoglu–Bourbaki for equicontinuous sets**: every equicontinuous subset of
`StrongDual 𝕜 E` is relatively compact in `WeakDual 𝕜 E`. -/
theorem IsEquicontinuous.isCompact_closure_weakDual {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) : IsCompact (closure (StrongDual.toWeakDual '' H)) := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  have hsub : closure (StrongDual.toWeakDual '' H) ⊆ WeakDual.polar 𝕜 U :=
    closure_minimal (by rintro _ ⟨φ, hφ, rfl⟩; exact hHU hφ) (WeakDual.isClosed_polar 𝕜 U)
  exact (WeakDual.isCompact_polar_of_mem_nhds hU).of_isClosed_subset isClosed_closure hsub

/-- An equicontinuous subset of `StrongDual 𝕜 E` is weak-$*$ compact if and only if it is
weak-$*$ closed. -/
theorem IsEquicontinuous.isCompact_weakDual_iff_isClosed {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) :
    IsCompact (StrongDual.toWeakDual '' H) ↔ IsClosed (StrongDual.toWeakDual '' H) := by
  have : T2Space (WeakDual 𝕜 E) :=
    (WeakBilin.isEmbedding ContinuousLinearMap.coe_injective).t2Space
  refine ⟨IsCompact.isClosed, fun hcl ↦ ?_⟩
  rw [← hcl.closure_eq]
  exact hH.isCompact_closure_weakDual

/-- The polar of any `0`-neighborhood in `E` is a Mackey disk for `(topDualPairing 𝕜 E).flip`. -/
theorem isMackeyDisk_polar_nhds {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    (topDualPairing 𝕜 E).flip.IsMackeyDisk (StrongDual.polar 𝕜 U) := by
  refine ⟨StrongDual.zero_mem_polar 𝕜 U, ((topDualPairing 𝕜 E).flip.polar_AbsConvex U).1,
    ((topDualPairing 𝕜 E).flip.polar_AbsConvex U).2.lift ℝ, ?_⟩
  have heq : toWeakBilin (topDualPairing 𝕜 E).flip.flip '' StrongDual.polar 𝕜 U =
      WeakDual.polar 𝕜 U := by
    ext φ
    exact ⟨by rintro ⟨ψ, hψ, rfl⟩; exact hψ,
      fun hφ ↦ ⟨StrongDual.toWeakDual.symm φ, hφ, rfl⟩⟩
  rw [heq]
  exact WeakDual.isCompact_polar_of_mem_nhds hU

/-- The weak-$*$ closed absolutely convex hull of `insert 0 H` for any equicontinuous set
`H ⊆ StrongDual 𝕜 E` is a Mackey disk for `(topDualPairing 𝕜 E).flip`. -/
theorem IsEquicontinuous.isMackeyDisk_closedAbsConvexHull_insert_zero {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) :
    (topDualPairing 𝕜 E).flip.IsMackeyDisk
      ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹'
        closedAbsConvexHull 𝕜 (insert 0 (StrongDual.toWeakDual '' H))) := by
  let S : Set (WeakDual 𝕜 E) := closedAbsConvexHull 𝕜 (insert 0 (StrongDual.toWeakDual '' H))
  have hH0 : IsEquicontinuous (insert (0 : StrongDual 𝕜 E) H) := by
    rw [insert_eq]
    exact (isEquicontinuous_singleton 0).union hH
  have hEq_ins : insert (0 : WeakDual 𝕜 E) (StrongDual.toWeakDual '' H) =
      StrongDual.toWeakDual '' insert (0 : StrongDual 𝕜 E) H := by
    rw [image_insert_eq]; rfl
  have hK_eq : IsEquicontinuous
      ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹' S) := by
    change IsEquicontinuous ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹'
      closedAbsConvexHull 𝕜 (insert 0 (StrongDual.toWeakDual '' H)))
    rw [hEq_ins]
    exact hH0.closedAbsConvexHull_weakDual
  have himg : StrongDual.toWeakDual ''
      ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹' S) = S :=
    image_preimage_eq S StrongDual.toWeakDual.surjective
  have habs_w : AbsConvex 𝕜 S := absConvex_convexClosedHull
  have h0_mem : (0 : WeakDual 𝕜 E) ∈ S := subset_closedAbsConvexHull (mem_insert 0 _)
  refine ⟨h0_mem, fun a ha ↦ ?_,
    (habs_w.2.linear_preimage StrongDual.toWeakDual.toLinearMap).lift ℝ, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact habs_w.1 a ha ⟨StrongDual.toWeakDual φ, hφ, rfl⟩
  · have hcomp : IsCompact (StrongDual.toWeakDual ''
        ((StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) ⁻¹' S)) :=
      hK_eq.isCompact_weakDual_iff_isClosed.mpr (by rw [himg]; exact isClosed_closedAbsConvexHull)
    exact hcomp

end BanachAlaoglu

/-! ### Section 3: Boundedness hierarchy and barrelled equivalence -/

section BoundednessAndBarrelled

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Every equicontinuous subset of `StrongDual 𝕜 E` is von Neumann bounded in the strong dual
topology `β(E', E)`. -/
theorem IsEquicontinuous.isVonNBounded_strongDual {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) : IsVonNBounded 𝕜 H := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  rw [ContinuousLinearMap.isVonNBounded_iff]
  intro s hs
  obtain ⟨r, hr_pos, hr⟩ := (hs hU).exists_pos
  obtain ⟨c, hc_gt⟩ := NormedField.exists_lt_norm 𝕜 r
  have hc_pos : 0 < ‖c‖ := hr_pos.trans hc_gt
  have hsc : s ⊆ c • U := hr c hc_gt.le
  refine (NormedSpace.isVonNBounded_iff 𝕜).mpr (isBounded_iff_forall_norm_le.mpr ⟨‖c‖, ?_⟩)
  rintro _ ⟨φ, hφ, x, hx, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hsc hx
  change ‖φ (c • u)‖ ≤ ‖c‖
  rw [map_smul, norm_smul]
  exact mul_le_of_le_one_right hc_pos.le (hHU hφ u hu)

/-- Every equicontinuous subset of `StrongDual 𝕜 E` is von Neumann bounded in `WeakDual 𝕜 E`. -/
theorem IsEquicontinuous.isVonNBounded_weakDual {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) : IsVonNBounded 𝕜 (StrongDual.toWeakDual '' H) := by
  rw [StrongDual.isVonNBounded_toWeakDual_image_iff]
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  intro x
  obtain ⟨r, hr_pos, hr⟩ := (absorbent_nhds_zero (𝕜 := 𝕜) hU x).exists_pos
  obtain ⟨c, hc_gt⟩ := NormedField.exists_lt_norm 𝕜 r
  have hc_pos : 0 < ‖c‖ := hr_pos.trans hc_gt
  obtain ⟨u, hu, hxu⟩ := hr c hc_gt.le (mem_singleton x)
  refine ⟨‖c‖, forall_mem_image.mpr fun φ hφ ↦ ?_⟩
  rw [← hxu, map_smul, norm_smul]
  exact mul_le_of_le_one_right hc_pos.le (hHU hφ u hu)

end BoundednessAndBarrelled

end StrongDual

section BarrelledTFAE

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [BarrelledSpace 𝕜 E]

/-- **Banach–Steinhaus / Alaoglu 4-way Equivalence on Barrelled Spaces**: for any subset `H` of the
continuous dual of a barrelled locally convex space `E`, equicontinuity, relative weak-$*$
compactness, strong (`β(E', E)`) boundedness, and weak-$*$ (`σ(E', E)`) boundedness are
equivalent. -/
theorem BarrelledSpace.isEquicontinuous_tfae (H : Set (StrongDual 𝕜 E)) :
    List.TFAE
      [ StrongDual.IsEquicontinuous H,
        IsCompact (closure (StrongDual.toWeakDual '' H)),
        IsVonNBounded 𝕜 H,
        IsVonNBounded 𝕜 (StrongDual.toWeakDual '' H) ] := by
  tfae_have 1 → 2 := fun h ↦ h.isCompact_closure_weakDual
  tfae_have 2 → 4 := fun h ↦ (h.isVonNBounded 𝕜).subset subset_closure
  tfae_have 1 → 3 := fun h ↦ h.isVonNBounded_strongDual
  tfae_have 3 → 4 := fun h ↦ by
    rw [StrongDual.isVonNBounded_toWeakDual_image_iff]
    intro x
    have hb : IsVonNBounded 𝕜 (Set.image2 (fun (φ : StrongDual 𝕜 E) (y : E) ↦ φ y) H {x}) :=
      ContinuousLinearMap.isVonNBounded_image2_apply h (isVonNBounded_singleton x)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hb)
    exact ⟨C, forall_mem_image.mpr fun φ hφ ↦ hC (φ x) ⟨φ, hφ, x, mem_singleton x, rfl⟩⟩
  tfae_have 4 → 1 := fun h ↦
    StrongDual.isEquicontinuous_iff_exists_mem_nhds_polar.mpr
      ((barrelledSpace_iff_polar_of_weakDual_isVonNBounded (𝕜 := 𝕜) (E := E)).mp inferInstance H h)
  tfae_finish

end BarrelledTFAE

/-! ### Section 4: Coincidence of topologies on equicontinuous sets -/

namespace StrongDual

section TopologyCoincidence

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- On an equicontinuous subset `H ⊆ StrongDual 𝕜 E`, pointwise convergence on a dense subset
`D ⊆ E` implies weak-$*$ (`σ(E', E)`) convergence. -/
theorem IsEquicontinuous.tendsto_weakDual_of_dense {ι : Type*} {l : Filter ι}
    {H : Set (StrongDual 𝕜 E)} (hH : IsEquicontinuous H) {D : Set E} (hD : Dense D)
    {f : ι → StrongDual 𝕜 E} {φ₀ : StrongDual 𝕜 E} (hf_mem : ∀ᶠ i in l, f i ∈ H)
    (hφ₀ : φ₀ ∈ H) (hconv : ∀ x ∈ D, Tendsto (fun i ↦ f i x) l (𝓝 (φ₀ x))) :
    Tendsto (fun i ↦ StrongDual.toWeakDual (f i)) l (𝓝 (StrongDual.toWeakDual φ₀)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing 𝕜 E)
    ContinuousLinearMap.coe_injective).mpr fun x ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : {y : E | ∀ φ : H, dist (φ.1 y) (φ.1 0) < ε / 3} ∈ 𝓝 (0 : E) := by
    have h := Metric.equicontinuousAt_iff_right.mp (hH 0) (ε / 3) (by positivity)
    filter_upwards [h] with y hy φ
    simpa [dist_comm] using hy φ
  have hnhds : (fun y : E ↦ x - y) ⁻¹' {y : E | ∀ φ : H, dist (φ.1 y) (φ.1 0) < ε / 3} ∈ 𝓝 x := by
    have hcont : ContinuousAt (fun y : E ↦ x - y) x :=
      (continuous_const.sub continuous_id).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [sub_self] using h0)
  obtain ⟨d, hdx, hdD⟩ := hD.inter_open_nonempty _ isOpen_interior
    ⟨x, mem_interior_iff_mem_nhds.mpr hnhds⟩
  have hdx' : ∀ φ : H, ‖φ.1 (x - d)‖ < ε / 3 := fun φ ↦ by
    have hm : d ∈ (fun y : E ↦ x - y) ⁻¹' {y : E | ∀ ψ : H, dist (ψ.1 y) (ψ.1 0) < ε / 3} :=
      interior_subset hdx
    simpa [dist_zero_right] using hm φ
  have hd_ev : ∀ᶠ i in l, dist (f i d) (φ₀ d) < ε / 3 :=
    Metric.tendsto_nhds.mp (hconv d hdD) (ε / 3) (by positivity)
  filter_upwards [hf_mem, hd_ev] with i hi hid
  rw [dist_eq_norm] at hid ⊢
  have hsplit : f i x - φ₀ x = f i (x - d) + (f i d - φ₀ d) - φ₀ (x - d) := by
    rw [map_sub, map_sub]; abel
  calc ‖f i x - φ₀ x‖
      = ‖f i (x - d) + (f i d - φ₀ d) - φ₀ (x - d)‖ := by rw [hsplit]
    _ ≤ ‖f i (x - d) + (f i d - φ₀ d)‖ + ‖φ₀ (x - d)‖ := norm_sub_le _ _
    _ ≤ ‖f i (x - d)‖ + ‖f i d - φ₀ d‖ + ‖φ₀ (x - d)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 := hdx' ⟨f i, hi⟩
        have h2 := hdx' ⟨φ₀, hφ₀⟩
        linarith
    _ = ε := by ring

/-- On an equicontinuous subset `H ⊆ StrongDual 𝕜 E`, weak-$*$ convergence implies uniform
convergence on every compact subset `K ⊆ E`. -/
theorem IsEquicontinuous.tendsto_uniform_of_isCompact {ι : Type*} {l : Filter ι}
    {H : Set (StrongDual 𝕜 E)} (hH : IsEquicontinuous H) {K : Set E} (hK : IsCompact K)
    {f : ι → StrongDual 𝕜 E} {φ₀ : StrongDual 𝕜 E} (hf_mem : ∀ᶠ i in l, f i ∈ H)
    (hφ₀ : φ₀ ∈ H)
    (hconv : Tendsto (fun i ↦ StrongDual.toWeakDual (f i)) l (𝓝 (StrongDual.toWeakDual φ₀))) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, ‖f i x - φ₀ x‖ < ε := by
  intro ε hε
  have h0 : {y : E | ∀ φ : H, dist (φ.1 y) (φ.1 0) < ε / 3} ∈ 𝓝 (0 : E) := by
    have h := Metric.equicontinuousAt_iff_right.mp (hH 0) (ε / 3) (by positivity)
    filter_upwards [h] with y hy φ
    simpa [dist_comm] using hy φ
  let W : Set E := interior {y : E | ∀ φ : H, dist (φ.1 y) (φ.1 0) < ε / 3}
  have hW_open : IsOpen W := isOpen_interior
  have hW0 : (0 : E) ∈ W := mem_interior_iff_mem_nhds.mpr h0
  have hcov : K ⊆ ⋃ a ∈ K, (fun y : E ↦ y - a) ⁻¹' W := fun x hx ↦
    mem_biUnion hx (by simpa [sub_self] using hW0)
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun a _ ↦ hW_open.preimage (continuous_id.sub continuous_const)) hcov
  have hpt : ∀ a ∈ s, ∀ᶠ i in l, ‖f i a - φ₀ a‖ < ε / 3 := fun a _ ↦ by
    have hta : Tendsto (fun i ↦ f i a) l (𝓝 (φ₀ a)) :=
      ((WeakDual.eval_continuous a).tendsto (StrongDual.toWeakDual φ₀)).comp hconv
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hta (ε / 3) (by positivity)
  have hs_ev : ∀ᶠ i in l, ∀ a ∈ s, ‖f i a - φ₀ a‖ < ε / 3 :=
    (Set.Finite.eventually_all hs_fin).mpr hpt
  filter_upwards [hf_mem, hs_ev] with i hi hsa x hxK
  obtain ⟨a, ha_s, hxa⟩ := mem_iUnion₂.mp (hs_cov hxK)
  have hxa' : ∀ φ : H, ‖φ.1 (x - a)‖ < ε / 3 := fun φ ↦ by
    have hm : x - a ∈ {y : E | ∀ ψ : H, dist (ψ.1 y) (ψ.1 0) < ε / 3} :=
      interior_subset hxa
    simpa [dist_zero_right] using hm φ
  have hsplit : f i x - φ₀ x = f i (x - a) + (f i a - φ₀ a) - φ₀ (x - a) := by
    rw [map_sub, map_sub]; abel
  calc ‖f i x - φ₀ x‖
      = ‖f i (x - a) + (f i a - φ₀ a) - φ₀ (x - a)‖ := by rw [hsplit]
    _ ≤ ‖f i (x - a) + (f i a - φ₀ a)‖ + ‖φ₀ (x - a)‖ := norm_sub_le _ _
    _ ≤ ‖f i (x - a)‖ + ‖f i a - φ₀ a‖ + ‖φ₀ (x - a)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 := hxa' ⟨f i, hi⟩
        have h2 := hxa' ⟨φ₀, hφ₀⟩
        have h3 := hsa a ha_s
        linarith
    _ = ε := by ring

end TopologyCoincidence

section TotallyBoundedCoincidence

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E]

/-- On an equicontinuous subset `H ⊆ StrongDual 𝕜 E`, weak-$*$ convergence implies uniform
convergence on every totally bounded (precompact) subset `K ⊆ E`. -/
theorem IsEquicontinuous.tendsto_uniform_of_totallyBounded {ι : Type*} {l : Filter ι}
    {H : Set (StrongDual 𝕜 E)} (hH : IsEquicontinuous H) {K : Set E} (hK : TotallyBounded K)
    {f : ι → StrongDual 𝕜 E} {φ₀ : StrongDual 𝕜 E} (hf_mem : ∀ᶠ i in l, f i ∈ H)
    (hφ₀ : φ₀ ∈ H)
    (hconv : Tendsto (fun i ↦ StrongDual.toWeakDual (f i)) l (𝓝 (StrongDual.toWeakDual φ₀))) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, ‖f i x - φ₀ x‖ < ε := by
  intro ε hε
  let V : Set E := {y : E | ∀ φ : H, dist (φ.1 y) (φ.1 0) < ε / 3}
  have h0 : V ∈ 𝓝 (0 : E) := by
    have h := Metric.equicontinuousAt_iff_right.mp (hH 0) (ε / 3) (by positivity)
    filter_upwards [h] with y hy φ
    simpa [dist_comm] using hy φ
  obtain ⟨t, ht_fin, ht_cov⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hK V h0
  have hpt : ∀ a ∈ t, ∀ᶠ i in l, ‖f i a - φ₀ a‖ < ε / 3 := fun a _ ↦ by
    have hta : Tendsto (fun i ↦ f i a) l (𝓝 (φ₀ a)) :=
      ((WeakDual.eval_continuous a).tendsto (StrongDual.toWeakDual φ₀)).comp hconv
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hta (ε / 3) (by positivity)
  have ht_ev : ∀ᶠ i in l, ∀ a ∈ t, ‖f i a - φ₀ a‖ < ε / 3 :=
    (Set.Finite.eventually_all ht_fin).mpr hpt
  filter_upwards [hf_mem, ht_ev] with i hi hta x hxK
  obtain ⟨a, ha_t, hxa⟩ := mem_iUnion₂.mp (ht_cov hxK)
  obtain ⟨v, hvV, hax⟩ := hxa
  have hxa' : ∀ φ : H, ‖φ.1 (x - a)‖ < ε / 3 := fun φ ↦ by
    have hsub : x - a = v := by simp [← hax]
    rw [hsub]
    simpa [dist_zero_right] using hvV φ
  have hsplit : f i x - φ₀ x = f i (x - a) + (f i a - φ₀ a) - φ₀ (x - a) := by
    rw [map_sub, map_sub]; abel
  calc ‖f i x - φ₀ x‖
      = ‖f i (x - a) + (f i a - φ₀ a) - φ₀ (x - a)‖ := by rw [hsplit]
    _ ≤ ‖f i (x - a) + (f i a - φ₀ a)‖ + ‖φ₀ (x - a)‖ := norm_sub_le _ _
    _ ≤ ‖f i (x - a)‖ + ‖f i a - φ₀ a‖ + ‖φ₀ (x - a)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 := hxa' ⟨f i, hi⟩
        have h2 := hxa' ⟨φ₀, hφ₀⟩
        have h3 := hta a ha_t
        linarith
    _ = ε := by ring

end TotallyBoundedCoincidence

/-! ### Section 5: The Equicontinuous Compactology -/

section EquicontinuousCompactologyDef

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The **equicontinuous compactology** on `StrongDual 𝕜 E`: the family of all equicontinuous
subsets of `StrongDual 𝕜 E` that are compact in `WeakDual 𝕜 E`. -/
def equicontinuousCompactology : Set (Set (StrongDual 𝕜 E)) :=
  {K : Set (StrongDual 𝕜 E) | IsEquicontinuous K ∧ IsCompact (StrongDual.toWeakDual '' K)}

/-- Definitional unfolding of `StrongDual.equicontinuousCompactology`. -/
theorem equicontinuousCompactology_def :
    equicontinuousCompactology 𝕜 E =
      {K : Set (StrongDual 𝕜 E) | IsEquicontinuous K ∧ IsCompact (StrongDual.toWeakDual '' K)} :=
  rfl

/-- Membership characterization for `StrongDual.equicontinuousCompactology`. -/
@[simp, grind =]
theorem mem_equicontinuousCompactology_iff {K : Set (StrongDual 𝕜 E)} :
    K ∈ equicontinuousCompactology 𝕜 E ↔
      IsEquicontinuous K ∧ IsCompact (StrongDual.toWeakDual '' K) := Iff.rfl

/-- The **equicontinuous disk compactology** on `StrongDual 𝕜 E`: the cofinal family of all
weak-$*$ closed, absolutely convex, equicontinuous subsets of `StrongDual 𝕜 E` containing `0`. -/
def equicontinuousDiskCompactology : Set (Set (StrongDual 𝕜 E)) :=
  {K : Set (StrongDual 𝕜 E) |
    IsEquicontinuous K ∧ IsClosed (StrongDual.toWeakDual '' K) ∧
      AbsConvex 𝕜 K ∧ (0 : StrongDual 𝕜 E) ∈ K}

/-- Definitional unfolding of `StrongDual.equicontinuousDiskCompactology`. -/
theorem equicontinuousDiskCompactology_def :
    equicontinuousDiskCompactology 𝕜 E =
      {K : Set (StrongDual 𝕜 E) |
        IsEquicontinuous K ∧ IsClosed (StrongDual.toWeakDual '' K) ∧
          AbsConvex 𝕜 K ∧ (0 : StrongDual 𝕜 E) ∈ K} := rfl

/-- Membership characterization for `StrongDual.equicontinuousDiskCompactology`. -/
@[simp, grind =]
theorem mem_equicontinuousDiskCompactology_iff {K : Set (StrongDual 𝕜 E)} :
    K ∈ equicontinuousDiskCompactology 𝕜 E ↔
      IsEquicontinuous K ∧ IsClosed (StrongDual.toWeakDual '' K) ∧
        AbsConvex 𝕜 K ∧ (0 : StrongDual 𝕜 E) ∈ K := Iff.rfl

end EquicontinuousCompactologyDef

section EquicontinuousCompactology

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- By Banach–Alaoglu–Bourbaki, a subset belongs to the equicontinuous compactology if and only if
it is equicontinuous and weak-$*$ closed. -/
theorem mem_equicontinuousCompactology_iff_isClosed {K : Set (StrongDual 𝕜 E)} :
    K ∈ equicontinuousCompactology 𝕜 E ↔
      IsEquicontinuous K ∧ IsClosed (StrongDual.toWeakDual '' K) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.isCompact_weakDual_iff_isClosed.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h1.isCompact_weakDual_iff_isClosed.mpr h2⟩⟩

/-- Every singleton belongs to the equicontinuous compactology. -/
theorem singleton_mem_equicontinuousCompactology (φ : StrongDual 𝕜 E) :
    ({φ} : Set (StrongDual 𝕜 E)) ∈ equicontinuousCompactology 𝕜 E :=
  ⟨isEquicontinuous_singleton φ, by rw [image_singleton]; exact isCompact_singleton⟩

/-- The equicontinuous compactology covers all of `StrongDual 𝕜 E`. -/
theorem sUnion_equicontinuousCompactology_eq_univ :
    ⋃₀ equicontinuousCompactology 𝕜 E = Set.univ :=
  eq_univ_of_forall fun φ ↦ ⟨{φ}, singleton_mem_equicontinuousCompactology 𝕜 E φ, mem_singleton φ⟩

/-- Every weak-$*$ closed subset of a member of the equicontinuous compactology belongs to the
equicontinuous compactology. -/
theorem mem_equicontinuousCompactology_of_subset_isClosed {K L : Set (StrongDual 𝕜 E)}
    (hK : K ∈ equicontinuousCompactology 𝕜 E) (hLK : L ⊆ K)
    (hL : IsClosed (StrongDual.toWeakDual '' L)) : L ∈ equicontinuousCompactology 𝕜 E :=
  (mem_equicontinuousCompactology_iff_isClosed 𝕜 E).mpr ⟨hK.1.subset hLK, hL⟩

/-- Finite unions preserve membership in the equicontinuous compactology. -/
theorem union_mem_equicontinuousCompactology {K₁ K₂ : Set (StrongDual 𝕜 E)}
    (h₁ : K₁ ∈ equicontinuousCompactology 𝕜 E) (h₂ : K₂ ∈ equicontinuousCompactology 𝕜 E) :
    K₁ ∪ K₂ ∈ equicontinuousCompactology 𝕜 E :=
  ⟨h₁.1.union h₂.1, by rw [image_union]; exact h₁.2.union h₂.2⟩

/-- The equicontinuous compactology is upward-directed under inclusion. -/
theorem directedOn_equicontinuousCompactology :
    DirectedOn (· ⊆ ·) (equicontinuousCompactology 𝕜 E) :=
  fun _ h₁ _ h₂ ↦ ⟨_ ∪ _, union_mem_equicontinuousCompactology 𝕜 E h₁ h₂,
    subset_union_left, subset_union_right⟩

/-- Minkowski sums preserve membership in the equicontinuous compactology. -/
theorem add_mem_equicontinuousCompactology {K₁ K₂ : Set (StrongDual 𝕜 E)}
    (h₁ : K₁ ∈ equicontinuousCompactology 𝕜 E) (h₂ : K₂ ∈ equicontinuousCompactology 𝕜 E) :
    K₁ + K₂ ∈ equicontinuousCompactology 𝕜 E := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have heq : StrongDual.toWeakDual '' (K₁ + K₂) =
      (fun p : WeakDual 𝕜 E × WeakDual 𝕜 E ↦ p.1 + p.2) ''
        ((StrongDual.toWeakDual '' K₁) ×ˢ (StrongDual.toWeakDual '' K₂)) := by
    ext ψ
    constructor
    · rintro ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩
      exact ⟨(StrongDual.toWeakDual φ₁, StrongDual.toWeakDual φ₂),
        ⟨mem_image_of_mem _ hφ₁, mem_image_of_mem _ hφ₂⟩, rfl⟩
    · rintro ⟨⟨ψ₁, ψ₂⟩, ⟨⟨φ₁, hφ₁, rfl⟩, ⟨φ₂, hφ₂, rfl⟩⟩, rfl⟩
      exact ⟨φ₁ + φ₂, add_mem_add hφ₁ hφ₂, rfl⟩
  rw [heq]
  exact (h₁.2.prod h₂.2).image continuous_add

/-- Scalar multiples preserve membership in the equicontinuous compactology. -/
theorem smul_mem_equicontinuousCompactology {K : Set (StrongDual 𝕜 E)}
    (hK : K ∈ equicontinuousCompactology 𝕜 E) (c : 𝕜) :
    c • K ∈ equicontinuousCompactology 𝕜 E := by
  refine ⟨hK.1.smul c, ?_⟩
  have heq : StrongDual.toWeakDual '' (c • K) =
      (fun ψ : WeakDual 𝕜 E ↦ c • ψ) '' (StrongDual.toWeakDual '' K) := by
    ext ψ
    constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨StrongDual.toWeakDual φ, mem_image_of_mem _ hφ, rfl⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨c • φ, smul_mem_smul_set hφ, rfl⟩
  rw [heq]
  exact hK.2.image (continuous_const_smul c)

/-- The polar of any `0`-neighborhood in `E` belongs to the equicontinuous compactology. -/
theorem polar_mem_equicontinuousCompactology {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    StrongDual.polar 𝕜 U ∈ equicontinuousCompactology 𝕜 E := by
  refine (mem_equicontinuousCompactology_iff_isClosed 𝕜 E).mpr
    ⟨isEquicontinuous_polar_nhds hU, ?_⟩
  have heq : StrongDual.toWeakDual '' StrongDual.polar 𝕜 U = WeakDual.polar 𝕜 U := by
    ext φ
    exact ⟨by rintro ⟨ψ, hψ, rfl⟩; exact hψ,
      fun hφ ↦ ⟨StrongDual.toWeakDual.symm φ, hφ, rfl⟩⟩
  rw [heq]
  exact WeakDual.isClosed_polar 𝕜 U

/-- Every closed absolutely convex equicontinuous set belongs to the equicontinuous compactology. -/
theorem equicontinuousDiskCompactology_subset :
    equicontinuousDiskCompactology 𝕜 E ⊆ equicontinuousCompactology 𝕜 E := fun _ hK ↦
  (mem_equicontinuousCompactology_iff_isClosed 𝕜 E).mpr ⟨hK.1, hK.2.1⟩

/-- Every member of `equicontinuousDiskCompactology 𝕜 E` is weak-$*$ compact. -/
theorem isCompact_of_mem_equicontinuousDiskCompactology {K : Set (StrongDual 𝕜 E)}
    (hK : K ∈ equicontinuousDiskCompactology 𝕜 E) : IsCompact (StrongDual.toWeakDual '' K) :=
  (equicontinuousDiskCompactology_subset 𝕜 E hK).2

/-- The polar of any `0`-neighborhood in `E` belongs to `equicontinuousDiskCompactology 𝕜 E`. -/
theorem polar_mem_equicontinuousDiskCompactology {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    StrongDual.polar 𝕜 U ∈ equicontinuousDiskCompactology 𝕜 E := by
  have h1 := (mem_equicontinuousCompactology_iff_isClosed 𝕜 E).mp
    (polar_mem_equicontinuousCompactology 𝕜 E hU)
  exact ⟨h1.1, h1.2, (topDualPairing 𝕜 E).flip.polar_AbsConvex U, StrongDual.zero_mem_polar 𝕜 U⟩

/-- Every equicontinuous set is contained in a member of `equicontinuousDiskCompactology 𝕜 E`. -/
theorem exists_mem_equicontinuousDiskCompactology_superset {H : Set (StrongDual 𝕜 E)}
    (hH : IsEquicontinuous H) :
    ∃ K ∈ equicontinuousDiskCompactology 𝕜 E, H ⊆ K := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_exists_mem_nhds_polar.mp hH
  exact ⟨StrongDual.polar 𝕜 U, polar_mem_equicontinuousDiskCompactology 𝕜 E hU, hHU⟩

/-- The equicontinuous disk compactology is upward-directed under inclusion. -/
theorem directedOn_equicontinuousDiskCompactology :
    DirectedOn (· ⊆ ·) (equicontinuousDiskCompactology 𝕜 E) := fun K₁ h₁ K₂ h₂ ↦ by
  obtain ⟨K, hK, hsub⟩ :=
    exists_mem_equicontinuousDiskCompactology_superset 𝕜 E (h₁.1.union h₂.1)
  exact ⟨K, hK, subset_union_left.trans hsub, subset_union_right.trans hsub⟩

/-- Nonzero scalar multiples preserve `equicontinuousDiskCompactology 𝕜 E`. -/
theorem smul_mem_equicontinuousDiskCompactology {K : Set (StrongDual 𝕜 E)}
    (hK : K ∈ equicontinuousDiskCompactology 𝕜 E) (c : 𝕜) :
    c • K ∈ equicontinuousDiskCompactology 𝕜 E := by
  have hcm := (mem_equicontinuousCompactology_iff_isClosed 𝕜 E).mp
    (smul_mem_equicontinuousCompactology 𝕜 E (equicontinuousDiskCompactology_subset 𝕜 E hK) c)
  refine ⟨hcm.1, hcm.2, ⟨hK.2.2.1.1.smul c, hK.2.2.1.2.smul c⟩, ?_⟩
  exact ⟨0, hK.2.2.2, smul_zero c⟩

/-- The equicontinuous disk compactology covers all of `StrongDual 𝕜 E`. -/
theorem sUnion_equicontinuousDiskCompactology_eq_univ :
    ⋃₀ equicontinuousDiskCompactology 𝕜 E = Set.univ :=
  eq_univ_of_forall fun φ ↦ by
    obtain ⟨K, hK, hsub⟩ :=
      exists_mem_equicontinuousDiskCompactology_superset 𝕜 E (isEquicontinuous_singleton φ)
    exact ⟨K, hK, hsub (mem_singleton φ)⟩

end EquicontinuousCompactology

end StrongDual
