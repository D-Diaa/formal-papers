/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.SubspaceIntersection.Defs
public import PaperLib.Topology.Metrizable.CardinalInvariants

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani

/-!
# Countable Subspace Intersection for Metrizable and Separable Spaces

This module proves the general density/weight theorem for
`PaperLib.Submodule.HasSubspaceIntersectionCard` in pseudometrizable and metrizable topological
vector spaces and derives the `(C₀)` property
(`PaperLib.Submodule.HasCountableSubspaceIntersection`) for separable F-spaces, separable Fréchet
spaces, and separable Banach spaces.

## Main results

- `PaperLib.Submodule.HasSubspaceIntersectionCard.of_isTopologicalBasis_card_le`: any topological
  module admitting a topological basis of cardinality at most `Cardinal.lift κ` satisfies `(C_κ)`.
- `PaperLib.Submodule.HasSubspaceIntersectionCard.of_pseudoMetrizableSpace_dense`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.of_firstCountable_topologicalAddGroup_dense`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.of_metrizable_dense`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.of_metrizable_topologicalDensity_le`: for
  `ℵ₀ ≤ κ`, any first-countable Hausdorff (or pseudometrizable) topological vector space containing
  a dense subset of cardinality at most `Cardinal.lift κ` (equivalently
  `topologicalDensity E ≤ Cardinal.lift κ`) satisfies `HasSubspaceIntersectionCard 𝕜 E κ`.
- `PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_pseudoMetrizable`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_isFSpace`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_isFrechetSpace`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_seminormed`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_banach`: every separable
  F-space, Fréchet space, or Banach space satisfies `(C₀)`.

## References

- N. L. Carothers, *A Short Course on Banach Space Theory*, Cambridge University Press, 2004,
  DOI:10.1017/cbo9780511614057, ISBN:9780521603720.
- K. Yosida, *Functional Analysis*, Springer, 1965, DOI:10.1007/978-3-642-52814-9,
  ISBN:9783642528163.
- N. J. Kalton, "Basic sequences in F-spaces and their applications", *Proceedings of the Edinburgh
  Mathematical Society* 19 (1974), no. 2, 151–167, DOI:10.1017/s0013091500010282.
- J. A. Marti, "On some types of completeness in topological vector spaces", *Pacific Journal of
  Mathematics* 35 (1970), no. 3, 707–715, DOI:10.2140/pjm.1970.35.707.
- W. Robertson, "Completions of Topological Vector Spaces", *Proceedings of the London Mathematical
  Society* (3) 8 (1958), no. 2, 242–257, DOI:10.1112/plms/s3-8.2.242.
-/

public section

open Cardinal Filter Set Topology

universe w u k

namespace PaperLib.Submodule

section Basis

variable {𝕜 : Type w} {E : Type u} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Any topological `𝕜`-module admitting a topological basis `ℬ` of cardinality at most `κ` (up to
universe lifting) satisfies `HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem HasSubspaceIntersectionCard.of_isTopologicalBasis_card_le {κ : Cardinal.{k}}
    {ℬ : Set (Set E)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (hcard : Cardinal.lift.{k} #ℬ ≤ Cardinal.lift.{u} κ) : HasSubspaceIntersectionCard 𝕜 E κ := by
  classical
  intro S hS_cl
  let ℬ₀ : Set (Set E) := { B ∈ ℬ | ∃ M ∈ S, B ⊆ (M : Set E)ᶜ }
  have hpick : ∀ B : ℬ₀, ∃ M ∈ S, B.1 ⊆ (M : Set E)ᶜ := fun B ↦ B.2.2
  choose M_of hM_mem hM_sub using hpick
  let S₀ : Set (Submodule 𝕜 E) := Set.range M_of
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨B, rfl⟩
    exact hM_mem B
  have hS₀_card : Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ := by
    have h1 : #S₀ ≤ #ℬ₀ := Cardinal.mk_range_le
    have h2 : #ℬ₀ ≤ #ℬ := Cardinal.mk_le_mk_of_subset fun _ hB ↦ hB.1
    exact (Cardinal.lift_le.mpr (h1.trans h2)).trans hcard
  refine ⟨S₀, hS₀_sub, hS₀_card, le_antisymm (fun x hx ↦ ?_) (sInf_le_sInf hS₀_sub)⟩
  rw [Submodule.mem_sInf]
  intro M hM
  by_contra hxM
  have hopen : IsOpen ((M : Set E)ᶜ) := (hS_cl M hM).isOpen_compl
  obtain ⟨B, hBℬ, hxB, hBM⟩ := hℬ.exists_subset_of_mem_open hxM hopen
  have hB₀ : B ∈ ℬ₀ := ⟨hBℬ, M, hM, hBM⟩
  have hx_Mof : x ∈ M_of ⟨B, hB₀⟩ := Submodule.mem_sInf.mp hx _ ⟨⟨B, hB₀⟩, rfl⟩
  exact hM_sub ⟨B, hB₀⟩ hxB hx_Mof

end Basis

section Metrizable

/-- **Metrizable density criterion (`PseudoMetrizableSpace`)**: if `E` is a pseudometrizable
topological `𝕜`-module, `ℵ₀ ≤ κ`, and `D : Set E` is dense with
`Cardinal.lift.{k} #D ≤ Cardinal.lift.{u} κ`, then `HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem HasSubspaceIntersectionCard.of_pseudoMetrizableSpace_dense {𝕜 : Type w} {E : Type u}
    [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {κ : Cardinal.{k}} (hκ : Cardinal.aleph0 ≤ κ)
    {D : Set E} (hD_dense : Dense D) (hD_card : Cardinal.lift.{k} #D ≤ Cardinal.lift.{u} κ) :
    HasSubspaceIntersectionCard 𝕜 E κ := by
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  let ℬ : Set (Set E) := Set.range fun p : D × ℕ ↦ Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1))
  have hℬ : TopologicalSpace.IsTopologicalBasis ℬ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact Metric.isOpen_ball
    · intro x U hxU hU_open
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      have hr_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨d, hd_ball, hdD⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball
          ⟨x, Metric.mem_ball_self hr_pos⟩
      refine ⟨Metric.ball d (1 / ((n : ℝ) + 1)), ⟨(⟨d, hdD⟩, n), rfl⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_comm]
        exact Metric.mem_ball.mp hd_ball
      · intro y hy
        apply hball
        rw [Metric.mem_ball] at hy hd_ball ⊢
        have htri := (dist_triangle y d x).trans_lt (add_lt_add hy hd_ball)
        have h1 : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) < ε := by linarith
        exact htri.trans h1
  have hcard : Cardinal.lift.{k} #ℬ ≤ Cardinal.lift.{u} κ := by
    have h1 : #ℬ ≤ #(D × ℕ) := Cardinal.mk_range_le
    have h2 : #(D × ℕ) = #D * Cardinal.aleph0 := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    have hinf : Cardinal.aleph0 ≤ Cardinal.lift.{u} κ := by
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hκ
    have h3 : Cardinal.lift.{k} (#D * Cardinal.aleph0) ≤
        Cardinal.lift.{u} κ * Cardinal.lift.{u} κ := by
      rw [Cardinal.lift_mul, Cardinal.lift_aleph0]
      exact mul_le_mul' hD_card hinf
    rw [Cardinal.mul_eq_self hinf] at h3
    exact (Cardinal.lift_le.mpr (h2 ▸ h1)).trans h3
  exact HasSubspaceIntersectionCard.of_isTopologicalBasis_card_le hℬ hcard

/-- First-countable topological additive group density criterion for
`PaperLib.Submodule.HasSubspaceIntersectionCard`. -/
theorem HasSubspaceIntersectionCard.of_firstCountable_topologicalAddGroup_dense {𝕜 : Type w}
    {E : Type u} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [FirstCountableTopology E] {κ : Cardinal.{k}}
    (hκ : Cardinal.aleph0 ≤ κ) {D : Set E} (hD_dense : Dense D)
    (hD_card : Cardinal.lift.{k} #D ≤ Cardinal.lift.{u} κ) : HasSubspaceIntersectionCard 𝕜 E κ := by
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    TopologicalAddGroup.pseudoMetrizableSpace_of_firstCountableTopology
  exact of_pseudoMetrizableSpace_dense hκ hD_dense hD_card

/-- **Main metrizable density theorem (`(C_κ)` from dense subset bound)**: every first-countable
topological additive group `𝕜`-module `E` admitting a dense subset `D` of cardinality at most `κ`
(with `ℵ₀ ≤ κ`) satisfies `PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem HasSubspaceIntersectionCard.of_metrizable_dense {𝕜 : Type w} {E : Type u}
    [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [FirstCountableTopology E]
    {κ : Cardinal.{k}} (hκ : Cardinal.aleph0 ≤ κ)
    (hD : ∃ D : Set E, Dense D ∧ Cardinal.lift.{k} #D ≤ Cardinal.lift.{u} κ) :
    HasSubspaceIntersectionCard 𝕜 E κ := by
  obtain ⟨D, hD_dense, hD_card⟩ := hD
  exact of_firstCountable_topologicalAddGroup_dense hκ hD_dense hD_card

/-- **Main metrizable density theorem (`topologicalDensity` form)**: every first-countable
topological additive group `𝕜`-module `E` satisfying
`Cardinal.lift.{k} (topologicalDensity E) ≤ Cardinal.lift.{u} κ` (with `ℵ₀ ≤ κ`) satisfies
`PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem HasSubspaceIntersectionCard.of_metrizable_topologicalDensity_le {𝕜 : Type w} {E : Type u}
    [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [FirstCountableTopology E]
    {κ : Cardinal.{k}} (hκ : Cardinal.aleph0 ≤ κ)
    (hd : Cardinal.lift.{k} (TopologicalSpace.topologicalDensity E) ≤ Cardinal.lift.{u} κ) :
    HasSubspaceIntersectionCard 𝕜 E κ := by
  obtain ⟨D, hD_dense, hD_card⟩ := TopologicalSpace.exists_dense_card_eq_topologicalDensity E
  exact of_metrizable_dense hκ ⟨D, hD_dense, (Cardinal.lift_le.mpr hD_card.le).trans hd⟩

end Metrizable

section SeparableSpecializations

variable {𝕜 : Type w} {E : Type u}

/-- Every separable pseudometrizable topological `𝕜`-module satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_separable_pseudoMetrizable [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace.SeparableSpace E] : HasCountableSubspaceIntersection 𝕜 E := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}]
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hD_card : Cardinal.lift.{0} #D ≤ Cardinal.lift.{u, 0} Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_le.{0}.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt)
  exact HasSubspaceIntersectionCard.of_pseudoMetrizableSpace_dense le_rfl hD_dense hD_card

/-- Every separable F-space over a nontrivially normed field `𝕜` satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_separable_isFSpace [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] (hF : PaperLib.TVS.IsFSpace 𝕜 E)
    [TopologicalSpace.SeparableSpace E] : HasCountableSubspaceIntersection 𝕜 E := by
  have := hF.isUniformAddGroup
  have := hF.firstCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    TopologicalAddGroup.pseudoMetrizableSpace_of_firstCountableTopology
  exact of_separable_pseudoMetrizable

/-- Every separable Fréchet space over a nontrivially normed field `𝕜` satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_separable_isFrechetSpace [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] (hF : _root_.IsFrechetSpace 𝕜 E)
    [TopologicalSpace.SeparableSpace E] : HasCountableSubspaceIntersection 𝕜 E :=
  of_separable_isFSpace (PaperLib.IsFrechetSpace.isFSpace hF)

/-- Every separable seminormed space over a nontrivially normed field `𝕜` satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_separable_seminormed [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] :
    HasCountableSubspaceIntersection 𝕜 E :=
  of_separable_pseudoMetrizable

/-- Every separable Banach space over a nontrivially normed field `𝕜` satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_separable_banach [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : HasCountableSubspaceIntersection 𝕜 E :=
  of_separable_isFSpace PaperLib.TVS.IsFSpace.of_normed

end SeparableSpecializations

end PaperLib.Submodule

end
