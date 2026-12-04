/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Translation-Invariant Uniformities and Cauchy Nets

Translation-invariant uniform structures on additive commutative groups, their uniqueness for a
given topological additive group topology, their equivalence with `IsUniformAddGroup`,
characterizations of Cauchy nets via neighborhoods of zero and generating families of seminorms,
and concrete separation witnesses on `ℝ`.

## Main declarations

- `UniformSpace.IsTranslationInvariant`, `UniformSpace.isTranslationInvariant_def`,
  `UniformSpace.isTranslationInvariant_iff`, `UniformSpace.isTranslationInvariant_iff_forall_mem`:
  translation-invariant uniform structures on an additive commutative group and their basis
  characterization.
- `UniformSpace.isTranslationInvariant_rightUniformSpace`,
  `UniformSpace.eq_rightUniformSpace_of_isTranslationInvariant`,
  `UniformSpace.isTranslationInvariant_iff_isUniformAddGroup`,
  `UniformSpace.existsUnique_translationInvariant_of_isTopologicalAddGroup`,
  `UniformSpace.existsUnique_isUniformAddGroup_of_isTopologicalAddGroup`: existence and uniqueness
  of the compatible translation-invariant (equivalently, uniform additive group) uniformity on a
  topological additive commutative group.
- `IsUniformAddGroup.cauchy_map_atTop_iff_nhds_zero`,
  `WithSeminorms.cauchy_map_atTop_iff_seminorm`: neighborhood-of-zero and seminorm
  characterizations of Cauchy nets in uniform additive groups and locally convex spaces.
- `UniformSpace.isTranslationInvariant_real`, `UniformSpace.arctanUniformSpace`,
  `UniformSpace.arctanUniformSpace_def`, `UniformSpace.arctanUniformSpace_toTopologicalSpace`,
  `UniformSpace.not_isTranslationInvariant_arctanUniformSpace`: positive witness showing that the
  standard uniformity on `ℝ` is translation-invariant and sharpness witness showing that the
  `Real.arctan` pullback uniformity induces the standard topology on `ℝ` without being
  translation-invariant.
-/

@[expose] public section

open Filter Topology

/-! ### Translation-invariant uniformities -/

namespace UniformSpace

section TranslationInvariant

variable {E : Type*} [AddCommGroup E]

/-- A uniform structure `u` on an additive commutative group `E` is *translation-invariant* if its
uniformity filter admits a basis of entourages invariant under simultaneous translation
`(x, y) ↦ (x + z, y + z)`. -/
def IsTranslationInvariant (u : UniformSpace E) : Prop :=
  u.uniformity.HasBasis
    (fun U : Set (E × E) ↦ U ∈ u.uniformity ∧ ∀ x y z : E, (x + z, y + z) ∈ U ↔ (x, y) ∈ U) id

/-- Definitional unfolding of `UniformSpace.IsTranslationInvariant`. -/
theorem isTranslationInvariant_def (u : UniformSpace E) :
    u.IsTranslationInvariant =
      u.uniformity.HasBasis
        (fun U : Set (E × E) ↦
          U ∈ u.uniformity ∧ ∀ x y z : E, (x + z, y + z) ∈ U ↔ (x, y) ∈ U) id :=
  rfl

/-- Characterization of `UniformSpace.IsTranslationInvariant`. -/
@[simp, grind =]
theorem isTranslationInvariant_iff {u : UniformSpace E} :
    u.IsTranslationInvariant ↔
      u.uniformity.HasBasis
        (fun U : Set (E × E) ↦
          U ∈ u.uniformity ∧ ∀ x y z : E, (x + z, y + z) ∈ U ↔ (x, y) ∈ U) id :=
  Iff.rfl

/-- A uniformity is translation-invariant if and only if every entourage contains a
translation-invariant entourage. -/
theorem isTranslationInvariant_iff_forall_mem {u : UniformSpace E} :
    u.IsTranslationInvariant ↔
      ∀ V ∈ u.uniformity, ∃ U ∈ u.uniformity,
        (∀ x y z : E, (x + z, y + z) ∈ U ↔ (x, y) ∈ U) ∧ U ⊆ V := by
  rw [isTranslationInvariant_iff, Filter.hasBasis_self]

/-- The right uniformity on a topological additive commutative group is translation-invariant. -/
theorem isTranslationInvariant_rightUniformSpace [TopologicalSpace E] [IsTopologicalAddGroup E] :
    (IsTopologicalAddGroup.rightUniformSpace E).IsTranslationInvariant := by
  rw [isTranslationInvariant_iff_forall_mem]
  intro V hV
  rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
  refine ⟨(fun p : E × E ↦ p.2 + -p.1) ⁻¹' W, Filter.preimage_mem_comap hW, ?_, hWV⟩
  intro x y z
  simp

/-- Any translation-invariant uniformity inducing the topology of a topological additive
commutative group coincides with its canonical right uniformity. -/
theorem eq_rightUniformSpace_of_isTranslationInvariant
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] {u : UniformSpace E}
    (hτ : u.toTopologicalSpace = τ) (hu : u.IsTranslationInvariant) :
    u = IsTopologicalAddGroup.rightUniformSpace E := by
  subst hτ
  refine UniformSpace.ext (Filter.ext fun V ↦ ⟨fun hV ↦ ?_, fun hV ↦ ?_⟩)
  · rcases isTranslationInvariant_iff_forall_mem.mp hu V hV with ⟨U, hU, hU_inv, hUV⟩
    have hW : Prod.mk (0 : E) ⁻¹' U ∈ @nhds E u.toTopologicalSpace 0 := by
      rw [u.nhds_eq_comap_uniformity 0]
      exact Filter.preimage_mem_comap hU
    refine Filter.mem_comap.mpr ⟨Prod.mk (0 : E) ⁻¹' U, hW, fun p hp ↦ hUV ?_⟩
    have hshift : (p.1 + -p.1, p.2 + -p.1) ∈ U := by
      simpa only [add_neg_cancel, Set.mem_preimage] using hp
    exact (hU_inv p.1 p.2 (-p.1)).mp hshift
  · rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
    rw [u.nhds_eq_comap_uniformity 0] at hW
    rcases Filter.mem_comap.mp hW with ⟨U₀, hU₀, hU₀W⟩
    rcases isTranslationInvariant_iff_forall_mem.mp hu U₀ hU₀ with ⟨U, hU, hU_inv, hUU₀⟩
    refine Filter.mem_of_superset hU fun p hp ↦ hWV ?_
    have hshift : (0, p.2 + -p.1) ∈ U := by
      simpa only [add_neg_cancel] using (hU_inv p.1 p.2 (-p.1)).mpr hp
    exact hU₀W (hUU₀ hshift)

/-- A uniform structure on an additive commutative group is translation-invariant if and only if
it is a uniform additive group structure. -/
theorem isTranslationInvariant_iff_isUniformAddGroup (u : UniformSpace E) :
    u.IsTranslationInvariant ↔ @IsUniformAddGroup E u _ := by
  constructor
  · intro hu
    refine @IsUniformAddGroup.mk E u _ ?_
    rw [UniformContinuous, Filter.tendsto_def]
    intro V hV
    rcases @comp_mem_uniformity_sets E u V hV with ⟨W, hW, hWW⟩
    rcases isTranslationInvariant_iff_forall_mem.mp hu _ (@symmetrize_mem_uniformity E u W hW) with
      ⟨U, hU, hU_inv, hUW⟩
    have hUU : (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) ⁻¹' U ∩
        (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) ⁻¹' U ∈
          @uniformity (E × E) (@instUniformSpaceProd E E u u) := by
      rw [@uniformity_prod E E u u]
      exact Filter.inter_mem
        (Filter.mem_inf_of_left (Filter.preimage_mem_comap hU))
        (Filter.mem_inf_of_right (Filter.preimage_mem_comap hU))
    refine Filter.mem_of_superset hUU fun p ⟨hp1, hp2⟩ ↦ hWW ⟨p.2.1 - p.1.2, ?_, ?_⟩
    · have h1 : (p.1.1 - p.1.2, p.2.1 - p.1.2) ∈ U := by
        simpa only [sub_eq_add_neg] using (hU_inv p.1.1 p.2.1 (-p.1.2)).mpr hp1
      exact (hUW h1).1
    · have h2 : (p.2.1 - p.2.2, p.2.1 - p.1.2) ∈ U := by
        have hshift := (hU_inv p.1.2 p.2.2 (p.2.1 - p.1.2 - p.2.2)).mpr hp2
        have heq1 : p.1.2 + (p.2.1 - p.1.2 - p.2.2) = p.2.1 - p.2.2 := by abel
        have heq2 : p.2.2 + (p.2.1 - p.1.2 - p.2.2) = p.2.1 - p.1.2 := by abel
        rwa [heq1, heq2] at hshift
      exact (hUW h2).2
  · intro hu
    have htop : @IsTopologicalAddGroup E u.toTopologicalSpace _ :=
      @IsUniformAddGroup.isTopologicalAddGroup E u _ hu
    have heq : @IsTopologicalAddGroup.rightUniformSpace E _ u.toTopologicalSpace htop = u :=
      @IsUniformAddGroup.rightUniformSpace_eq E u _ hu
    rw [← heq]
    exact @isTranslationInvariant_rightUniformSpace E _ u.toTopologicalSpace htop

/-- Every topological additive commutative group admits a unique translation-invariant uniform
structure inducing its topology. -/
theorem existsUnique_translationInvariant_of_isTopologicalAddGroup
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] :
    ∃! u : UniformSpace E, u.toTopologicalSpace = τ ∧ u.IsTranslationInvariant :=
  ⟨IsTopologicalAddGroup.rightUniformSpace E,
    ⟨rfl, isTranslationInvariant_rightUniformSpace⟩,
    fun _ ⟨hτ, hu⟩ ↦ eq_rightUniformSpace_of_isTranslationInvariant hτ hu⟩

/-- Every topological additive commutative group admits a unique uniform additive group structure
inducing its topology. -/
theorem existsUnique_isUniformAddGroup_of_isTopologicalAddGroup
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] :
    ∃! u : UniformSpace E, u.toTopologicalSpace = τ ∧ @IsUniformAddGroup E u _ := by
  refine ⟨IsTopologicalAddGroup.rightUniformSpace E, ⟨rfl, isUniformAddGroup_of_addCommGroup⟩,
    fun u ⟨hτ, hu⟩ ↦ ?_⟩
  subst hτ
  exact (@IsUniformAddGroup.rightUniformSpace_eq E u _ hu).symm

end TranslationInvariant

end UniformSpace

/-! ### Cauchy nets in uniform additive groups and locally convex spaces -/

namespace IsUniformAddGroup

/-- A net indexed by a nonempty directed preorder in a uniform additive commutative group is Cauchy
if and only if differences of sufficiently large terms eventually lie in every neighborhood of
zero. -/
theorem cauchy_map_atTop_iff_nhds_zero {E ι : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x : ι → E) :
    Cauchy (Filter.map x Filter.atTop) ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ i₀ : ι, ∀ i j : ι, i₀ ≤ i → i₀ ≤ j → x i - x j ∈ U := by
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto, and_iff_right Filter.atTop_neBot,
    Filter.prod_atTop_atTop_eq, Filter.tendsto_def]
  exact forall₂_congr fun _ _ ↦ Filter.eventually_atTop_prod_self

end IsUniformAddGroup

namespace WithSeminorms

/-- In a uniform additive group whose topology is generated by a family of seminorms `p`, a net
indexed by a nonempty directed preorder is Cauchy if and only if each seminorm `p k` vanishes
eventually on differences `x i - x j`. -/
theorem cauchy_map_atTop_iff_seminorm {𝕜 E κ ι : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] {p : SeminormFamily 𝕜 E κ}
    (hp : WithSeminorms p) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x : ι → E) :
    Cauchy (Filter.map x Filter.atTop) ↔
      ∀ k, ∀ ε > 0, ∃ i₀ : ι, ∀ i j : ι, i₀ ≤ i → i₀ ≤ j → p k (x i - x j) < ε := by
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto, and_iff_right Filter.atTop_neBot,
    Filter.prod_atTop_atTop_eq, hp.tendsto_nhds]
  simp only [sub_zero, Filter.eventually_atTop_prod_self]

end WithSeminorms

/-! ### Positive and sharpness witnesses on `ℝ` -/

namespace UniformSpace

/-- The standard uniform structure on `ℝ` is translation-invariant. -/
theorem isTranslationInvariant_real :
    (inferInstance : UniformSpace ℝ).IsTranslationInvariant :=
  (isTranslationInvariant_iff_isUniformAddGroup (inferInstance : UniformSpace ℝ)).mpr inferInstance

/-- The uniform structure on `ℝ` pulled back from `ℝ` along `Real.arctan`. -/
@[instance_reducible]
noncomputable def arctanUniformSpace : UniformSpace ℝ :=
  UniformSpace.comap Real.arctan inferInstance

/-- Definitional unfolding of `UniformSpace.arctanUniformSpace`. -/
theorem arctanUniformSpace_def :
    arctanUniformSpace = UniformSpace.comap Real.arctan inferInstance :=
  rfl

/-- The `Real.arctan` pullback uniformity on `ℝ` induces the standard topology on `ℝ`. -/
theorem arctanUniformSpace_toTopologicalSpace :
    arctanUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) := by
  have hind : Topology.IsInducing Real.arctan :=
    Topology.IsInducing.subtypeVal.comp Real.tanOrderIso.toHomeomorph.symm.isInducing
  exact hind.eq_induced.symm

/-- The `Real.arctan` pullback uniformity on `ℝ` is not translation-invariant, showing that the
translation-invariance hypothesis in `eq_rightUniformSpace_of_isTranslationInvariant` is sharp. -/
theorem not_isTranslationInvariant_arctanUniformSpace :
    ¬ arctanUniformSpace.IsTranslationInvariant := by
  intro hti
  have heq : arctanUniformSpace = (inferInstance : UniformSpace ℝ) := by
    rw [eq_rightUniformSpace_of_isTranslationInvariant arctanUniformSpace_toTopologicalSpace hti,
      IsUniformAddGroup.rightUniformSpace_eq]
  have htendsto : Tendsto (fun n : ℕ ↦ Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
  have hcauchy :
      @Cauchy ℝ arctanUniformSpace (Filter.map (Nat.cast : ℕ → ℝ) atTop) := by
    rw [arctanUniformSpace_def, cauchy_comap_uniformSpace, Filter.map_map]
    exact htendsto.cauchy_map
  rw [heq] at hcauchy
  obtain ⟨N, hN⟩ :=
    (IsUniformAddGroup.cauchy_map_atTop_iff_nhds_zero (Nat.cast : ℕ → ℝ)).mp
      hcauchy (Metric.ball 0 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  have h1 : ((N + 1 : ℕ) : ℝ) - (N : ℝ) ∈ Metric.ball (0 : ℝ) 1 :=
    hN (N + 1) N (Nat.le_succ N) le_rfl
  simp [Metric.mem_ball] at h1

end UniformSpace
