module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proper Efficiency, Weighted-Sum Scalarization, and Convex Alternatives

This module develops Geoffrion and Benson proper efficiency for real-valued multiobjective
optimization over a decision space `U`, feasible set `S : Set U`, criterion index type `ι`, and
objective map `J : U → ι → ℝ`, together with the closed convex cone supporting-hyperplane lemma
and the Fan–Glicksberg–Hoffman / Rockafellar theorem of the alternative for convex systems:

- **Upper images and projected cones**: `upperImage S J`, `projectedCone K`, closedness, positive
  homogeneity, and convexity under convex feasible sets and componentwise convex objectives.
- **Geoffrion and Benson proper efficiency**: `IsGeoffrionProperlyEfficient`,
  `IsBensonProperlyEfficient`, division-form equivalence, monotonicity under feasible restriction,
  single-objective collapse, and the general (nonconvex) finite-dimensional equivalence
  `isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient`.
- **Weighted-sum scalarization and cone separation**: strictly positive supporting vectors for
  closed convex cones disjoint from the nonpositive orthant (`{0}` intersection), unconditional
  sufficiency of positive weighted-sum minimizers for Geoffrion proper efficiency, and full
  necessity-and-sufficiency characterization in the convex regime.
- **Convex theorem of the alternative and weak-efficiency scalarization**: the
  Fan–Glicksberg–Hoffman / Rockafellar alternative `not_exists_lt_iff_exists_nonneg_sum_one_nonneg`
  and its immediate corollary characterizing convex weak Pareto efficiency via nonnegative
  normalized weighted sums.
- **Separation and sharpness witnesses**: explicit witnesses on the unit disk in `ℝ²` separating
  Pareto efficiency from Geoffrion/Benson proper efficiency, together with a nonconvex witness
  showing sharpness of convexity in Geoffrion's weighted-sum necessity theorem.

## Main declarations

- `Multiobjective.upperImage`, `Multiobjective.convex_upperImage`,
  `Multiobjective.projectedCone`, `Multiobjective.isClosed_projectedCone`,
  `Multiobjective.smul_mem_projectedCone`, `Multiobjective.convex_projectedCone`.
- `Multiobjective.IsGeoffrionProperlyEfficient`, `Multiobjective.IsBensonProperlyEfficient`,
  `Multiobjective.isGeoffrionProperlyEfficient_iff_div`,
  `Multiobjective.IsBensonProperlyEfficient.isEfficient`,
  `Multiobjective.isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient`.
- `Multiobjective.exists_pos_weights_forall_sum_nonneg_of_closed_convex_cone`,
  `Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj`,
  `Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isBensonProperlyEfficient`,
  `Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient`,
  `Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_isMinOn`,
  `Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_sum_one_isMinOn`.
- `Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt`,
  `Multiobjective.not_exists_lt_iff_exists_nonneg_sum_one_nonneg`,
  `Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn`.
- `Multiobjective.exists_isEfficient_not_isGeoffrionProperlyEfficient`,
  `Multiobjective.exists_isGeoffrionProperlyEfficient_not_isMinOn_weightedObj`,
  `Multiobjective.exists_nontrivial_isGeoffrionProperlyEfficient`,
  `Multiobjective.exists_nontrivial_isBensonProperlyEfficient`.
-/

@[expose] public section

namespace Multiobjective

open Filter Topology

/-! ### Upper image and projected cone -/

section UpperImageAndCone

/-- The upper image `J '' S + ℝ≥0^ι` of `J : U → ι → ℝ` on `S : Set U`. -/
def upperImage {U ι : Type*} (S : Set U) (J : U → ι → ℝ) : Set (ι → ℝ) :=
  {y | ∃ u ∈ S, ∀ i, J u i ≤ y i}

/-- Definitional equality for `Multiobjective.upperImage`. -/
theorem upperImage_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    upperImage S J = {y | ∃ u ∈ S, ∀ i, J u i ≤ y i} := rfl

/-- Membership characterization for `Multiobjective.upperImage`. -/
@[simp, grind =]
theorem mem_upperImage_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {y : ι → ℝ} :
    y ∈ upperImage S J ↔ ∃ u ∈ S, ∀ i, J u i ≤ y i := Iff.rfl

/-- The objective image `J '' S` is contained in `upperImage S J`. -/
theorem image_subset_upperImage {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    J '' S ⊆ upperImage S J := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, fun _ ↦ le_rfl⟩

/-- For every feasible `u ∈ S`, `J u` belongs to `upperImage S J`. -/
theorem mem_upperImage_of_mem {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {u : U} (hu : u ∈ S) :
    J u ∈ upperImage S J := ⟨u, hu, fun _ ↦ le_rfl⟩

/-- Monotonicity of `upperImage` in the feasible set. -/
theorem upperImage_mono {U ι : Type*} {S T : Set U} (hST : S ⊆ T) (J : U → ι → ℝ) :
    upperImage S J ⊆ upperImage T J := fun _ ⟨u, hu, hle⟩ ↦ ⟨u, hST hu, hle⟩

/-- `upperImage S J` is nonempty if and only if `S` is nonempty. -/
@[simp]
theorem upperImage_nonempty_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} :
    (upperImage S J).Nonempty ↔ S.Nonempty :=
  ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨J u, mem_upperImage_of_mem hu⟩⟩

/-- When `S` is convex and every coordinate `J · i` is convex on `S`, `upperImage S J` is convex. -/
theorem convex_upperImage {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {J : E → ι → ℝ} (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    Convex ℝ (upperImage S J) := by
  rintro y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, fun i ↦ ?_⟩
  calc J (a • x₁ + b • x₂) i ≤ a * J x₁ i + b * J x₂ i := (hJ i).2 hx₁ hx₂ ha hb hab
    _ ≤ a * y₁ i + b * y₂ i :=
      add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha) (mul_le_mul_of_nonneg_left (hy₂ i) hb)

/-- The projected cone `cl(cone(K)) = closure {t • v | t ≥ 0, v ∈ K}` of a set `K : Set E`. -/
def projectedCone {E : Type*} [SMul ℝ E] [TopologicalSpace E] (K : Set E) : Set E :=
  closure {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, z = t • v}

/-- Definitional equality for `Multiobjective.projectedCone`. -/
theorem projectedCone_def {E : Type*} [SMul ℝ E] [TopologicalSpace E] (K : Set E) :
    projectedCone K = closure {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, z = t • v} := rfl

/-- The projected cone `projectedCone K` is closed. -/
theorem isClosed_projectedCone {E : Type*} [SMul ℝ E] [TopologicalSpace E] (K : Set E) :
    IsClosed (projectedCone K) := isClosed_closure

/-- Monotonicity of `projectedCone` under set inclusion. -/
theorem projectedCone_mono {E : Type*} [SMul ℝ E] [TopologicalSpace E] {K₁ K₂ : Set E}
    (h : K₁ ⊆ K₂) : projectedCone K₁ ⊆ projectedCone K₂ :=
  closure_mono fun _ ⟨t, ht, v, hv, hz⟩ ↦ ⟨t, ht, v, h hv, hz⟩

/-- Every set `K` is contained in its projected cone `projectedCone K`. -/
theorem subset_projectedCone {E : Type*} [MulAction ℝ E] [TopologicalSpace E] (K : Set E) :
    K ⊆ projectedCone K := fun v hv ↦
  subset_closure ⟨1, zero_le_one, v, hv, (one_smul ℝ v).symm⟩

/-- The projected cone of any nonempty set contains `0`. -/
theorem zero_mem_projectedCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} (hK : K.Nonempty) : (0 : E) ∈ projectedCone K := by
  obtain ⟨v, hv⟩ := hK
  exact subset_closure ⟨0, le_rfl, v, hv, (zero_smul ℝ v).symm⟩

/-- `projectedCone K` is invariant under nonnegative scalar multiplication. -/
theorem smul_mem_projectedCone {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {K : Set E} {z : E} {c : ℝ} (hc : 0 ≤ c) (hz : z ∈ projectedCone K) :
    c • z ∈ projectedCone K := by
  have hsub : (fun x : E ↦ c • x) '' {w : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, w = t • v} ⊆
      {w : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, w = t • v} := by
    rintro _ ⟨w, ⟨t, ht, v, hv, rfl⟩, rfl⟩
    exact ⟨c * t, mul_nonneg hc ht, v, hv, (mul_smul c t v).symm⟩
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_const.smul continuous_id) ⟨z, hz, rfl⟩)

/-- The projected cone of a convex set is convex. -/
theorem convex_projectedCone {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (projectedCone K) := by
  have hconv : Convex ℝ {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, z = t • v} := by
    rintro _ ⟨t₁, ht₁, v₁, hv₁, rfl⟩ _ ⟨t₂, ht₂, v₂, hv₂, rfl⟩ a b ha hb _
    set s := a * t₁ + b * t₂
    have hs : 0 ≤ s := by positivity
    rcases eq_or_lt_of_le hs with hs0 | hspos
    · have hat₁ : a * t₁ = 0 := by nlinarith
      have hbt₂ : b * t₂ = 0 := by nlinarith
      refine ⟨0, le_rfl, v₁, hv₁, ?_⟩
      rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero]
    · refine ⟨s, hs, (a * t₁ / s) • v₁ + (b * t₂ / s) • v₂,
        hK hv₁ hv₂ (by positivity) (by positivity) (by rw [← add_div, div_self hspos.ne']), ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hspos.ne', mul_div_cancel₀ _ hspos.ne']
  exact hconv.closure

end UpperImageAndCone

/-! ### Geoffrion and Benson proper efficiency -/

section ProperEfficiencyDefs

variable {U ι : Type*}

/-- `uStar` is Geoffrion properly efficient on `S` for `J` if it is Pareto efficient and admits a
uniform bound `M > 0` on the trade-off ratio between improvement in any criterion and deterioration
in some other criterion. -/
def IsGeoffrionProperlyEfficient (S : Set U) (J : U → ι → ℝ) (uStar : U) : Prop :=
  IsEfficient S J uStar ∧
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J u i < J uStar i →
      ∃ j, J uStar j < J u j ∧ J uStar i - J u i ≤ M * (J u j - J uStar j)

/-- Definitional equality for `Multiobjective.IsGeoffrionProperlyEfficient`. -/
theorem isGeoffrionProperlyEfficient_def (S : Set U) (J : U → ι → ℝ) (uStar : U) :
    IsGeoffrionProperlyEfficient S J uStar =
      (IsEfficient S J uStar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J u i < J uStar i →
          ∃ j, J uStar j < J u j ∧ J uStar i - J u i ≤ M * (J u j - J uStar j)) := rfl

/-- Logical characterization of `Multiobjective.IsGeoffrionProperlyEfficient`. -/
@[simp, grind =]
theorem isGeoffrionProperlyEfficient_iff {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsGeoffrionProperlyEfficient S J uStar ↔
      IsEfficient S J uStar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J u i < J uStar i →
          ∃ j, J uStar j < J u j ∧ J uStar i - J u i ≤ M * (J u j - J uStar j) := Iff.rfl

/-- Quotient characterization of Geoffrion proper efficiency matching the trade-off ratio form
`(J uStar i - J u i) / (J u j - J uStar j) ≤ M`. -/
theorem isGeoffrionProperlyEfficient_iff_div {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsGeoffrionProperlyEfficient S J uStar ↔
      IsEfficient S J uStar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J u i < J uStar i →
          ∃ j, J uStar j < J u j ∧ (J uStar i - J u i) / (J u j - J uStar j) ≤ M := by
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun i _ ↦ exists_congr fun j ↦
      and_congr_right fun hj ↦ ?_
  rw [div_le_iff₀ (sub_pos.mpr hj)]

/-- Every Geoffrion properly efficient decision is Pareto efficient. -/
theorem IsGeoffrionProperlyEfficient.isEfficient {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsGeoffrionProperlyEfficient S J uStar) : IsEfficient S J uStar := h.1

/-- Every Geoffrion properly efficient decision belongs to the feasible set `S`. -/
theorem IsGeoffrionProperlyEfficient.mem {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsGeoffrionProperlyEfficient S J uStar) : uStar ∈ S := h.1.mem

/-- On `[Nonempty ι]`, Geoffrion proper efficiency implies weak Pareto efficiency. -/
theorem IsGeoffrionProperlyEfficient.isWeaklyEfficient [Nonempty ι] {S : Set U} {J : U → ι → ℝ}
    {uStar : U} (h : IsGeoffrionProperlyEfficient S J uStar) : IsWeaklyEfficient S J uStar :=
  h.isEfficient.isWeaklyEfficient

/-- Restriction of `IsGeoffrionProperlyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsGeoffrionProperlyEfficient.of_subset {S T : Set U} {J : U → ι → ℝ} {uStar : U}
    (hT : IsGeoffrionProperlyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsGeoffrionProperlyEfficient S J uStar := by
  obtain ⟨heff, M, hM, hbound⟩ := hT
  exact ⟨heff.of_subset hST huStar, M, hM, fun u hu i hi ↦ hbound u (hST hu) i hi⟩

/-- Every point `uStar` is Geoffrion properly efficient on the singleton feasible set `{uStar}`. -/
theorem isGeoffrionProperlyEfficient_singleton (J : U → ι → ℝ) (uStar : U) :
    IsGeoffrionProperlyEfficient {uStar} J uStar :=
  ⟨isEfficient_singleton J uStar, 1, zero_lt_one,
    fun _ hu _ hi ↦ absurd (hu ▸ hi) (lt_irrefl _)⟩

/-- On `[Subsingleton ι]`, Geoffrion proper efficiency coincides with Pareto efficiency. -/
theorem isGeoffrionProperlyEfficient_iff_isEfficient_of_subsingleton [Subsingleton ι]
    {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsGeoffrionProperlyEfficient S J uStar ↔ IsEfficient S J uStar := by
  refine ⟨fun h ↦ h.isEfficient, fun h ↦ ⟨h, 1, zero_lt_one, fun u hu i hi ↦ ?_⟩⟩
  have hmin := (isEfficient_iff_mem_and_isMinOn_of_subsingleton i).mp h
  exact absurd hi (not_lt_of_ge (hmin.2 hu))

/-- `uStar` is Benson properly efficient on `S` for `J` if `uStar ∈ S` and the projected cone of
the shifted upper image `(upperImage S J) - {J uStar}` meets the nonpositive orthant only at `0`. -/
def IsBensonProperlyEfficient (S : Set U) (J : U → ι → ℝ) (uStar : U) : Prop :=
  uStar ∈ S ∧
    projectedCone ((fun y ↦ y - J uStar) '' upperImage S J) ∩ {z : ι → ℝ | ∀ i, z i ≤ 0} = {0}

/-- Definitional equality for `Multiobjective.IsBensonProperlyEfficient`. -/
theorem isBensonProperlyEfficient_def (S : Set U) (J : U → ι → ℝ) (uStar : U) :
    IsBensonProperlyEfficient S J uStar =
      (uStar ∈ S ∧
        projectedCone ((fun y ↦ y - J uStar) '' upperImage S J) ∩
          {z : ι → ℝ | ∀ i, z i ≤ 0} = {0}) := rfl

/-- Logical characterization of `Multiobjective.IsBensonProperlyEfficient`. -/
@[simp, grind =]
theorem isBensonProperlyEfficient_iff {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsBensonProperlyEfficient S J uStar ↔
      uStar ∈ S ∧
        projectedCone ((fun y ↦ y - J uStar) '' upperImage S J) ∩
          {z : ι → ℝ | ∀ i, z i ≤ 0} = {0} := Iff.rfl

/-- Explicit closure form of the projected shifted upper image cone in Benson's definition. -/
theorem projectedCone_upperImage_sub_eq (S : Set U) (J : U → ι → ℝ) (uStar : U) :
    projectedCone ((fun y ↦ y - J uStar) '' upperImage S J) =
      closure {z : ι → ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ upperImage S J, z = t • (y - J uStar)} := by
  rw [projectedCone_def]
  congr 1; ext z
  constructor
  · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨t, ht, y, hy, rfl⟩
  · rintro ⟨t, ht, y, hy, rfl⟩; exact ⟨t, ht, y - J uStar, ⟨y, hy, rfl⟩, rfl⟩

/-- Feasibility projection for `IsBensonProperlyEfficient`. -/
theorem IsBensonProperlyEfficient.mem {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsBensonProperlyEfficient S J uStar) : uStar ∈ S := h.1

/-- Every Benson properly efficient decision is Pareto efficient. -/
theorem IsBensonProperlyEfficient.isEfficient {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsBensonProperlyEfficient S J uStar) : IsEfficient S J uStar := by
  refine ⟨h.mem, fun u hu hlt ↦ ?_⟩
  have hmem_cone : J u - J uStar ∈ projectedCone ((fun y ↦ y - J uStar) '' upperImage S J) :=
    subset_projectedCone _ ⟨J u, mem_upperImage_of_mem hu, rfl⟩
  have hmem_nonpos : J u - J uStar ∈ {z : ι → ℝ | ∀ i, z i ≤ 0} := fun i ↦
    sub_nonpos.mpr (hlt.le i)
  have h0 : J u - J uStar = 0 := by
    have hmem : J u - J uStar ∈ ({0} : Set (ι → ℝ)) := h.2 ▸ ⟨hmem_cone, hmem_nonpos⟩
    exact hmem
  exact hlt.ne (sub_eq_zero.mp h0)

end ProperEfficiencyDefs

/-! ### Equivalence of Geoffrion and Benson proper efficiency -/

section GeoffrionBensonEquivalence

/-- **Benson–Geoffrion equivalence**: for any finite index type `ι` and arbitrary (not necessarily
convex) feasible set `S` and objective map `J : U → ι → ℝ`, Geoffrion proper efficiency is
equivalent to Benson proper efficiency. -/
theorem isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient {U ι : Type*} [Finite ι]
    {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsGeoffrionProperlyEfficient S J uStar ↔ IsBensonProperlyEfficient S J uStar := by
  let _ := Fintype.ofFinite ι
  let K₀ : Set (ι → ℝ) := (fun y ↦ y - J uStar) '' upperImage S J
  constructor
  · rintro ⟨heff, M, hM, hbound⟩
    refine ⟨heff.mem, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun z ⟨hz_cone, hz_le⟩ ↦ ?_⟩⟩
    · refine ⟨zero_mem_projectedCone ⟨J uStar - J uStar, J uStar, mem_upperImage_of_mem heff.mem,
        rfl⟩, fun _ ↦ le_rfl⟩
    · by_contra hz0
      have hex : ∃ i, z i < 0 := by
        by_contra hall; push Not at hall
        exact hz0 (funext fun i ↦ le_antisymm (hz_le i) (hall i))
      obtain ⟨i, hi⟩ := hex
      let ε : ℝ := (-z i) / (1 + M)
      have hε : 0 < ε := div_pos (neg_pos.mpr hi) (by linarith)
      have hε_eq : (1 + M) * ε = -z i := mul_div_cancel₀ (-z i) (by linarith)
      have hε_lt : ε < -z i := by nlinarith
      obtain ⟨w, hwC, hdist⟩ := Metric.mem_closure_iff.mp hz_cone ε hε
      have hw_lt : ∀ k, w k < z k + ε := fun k ↦ by
        have hnorm : |z k - w k| < ε :=
          (norm_le_pi_norm (z - w) k).trans_lt (by simpa [dist_eq_norm] using hdist)
        linarith [(abs_lt.mp hnorm).1]
      obtain ⟨t, ht, _, ⟨y, ⟨u, hu, huy⟩, rfl⟩, rfl⟩ := hwC
      have hwi : t * (y i - J uStar i) < 0 := by
        have h1 := hw_lt i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1; linarith
      have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ by simp [← ht0] at hwi
      have hyi : y i < J uStar i := by nlinarith
      obtain ⟨j, hju, hratio⟩ := hbound u hu i ((huy i).trans_lt hyi)
      have hwj : t * (y j - J uStar j) < ε := by
        have h1 := hw_lt j; have h2 := hz_le j
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1; linarith
      have h1 : t * (J uStar i - y i) ≤ t * (J uStar i - J u i) :=
        mul_le_mul_of_nonneg_left (by linarith [huy i]) ht
      have h2 : t * (J uStar i - J u i) ≤ M * (t * (J u j - J uStar j)) := by
        calc t * (J uStar i - J u i) ≤ t * (M * (J u j - J uStar j)) :=
              mul_le_mul_of_nonneg_left hratio ht
          _ = M * (t * (J u j - J uStar j)) := by ring
      have h3 : t * (J u j - J uStar j) ≤ t * (y j - J uStar j) :=
        mul_le_mul_of_nonneg_left (by linarith [huy j]) ht
      have hwi_bound : -(z i + ε) < t * (J uStar i - y i) := by
        have h := hw_lt i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h; linarith
      nlinarith
  · intro hB
    refine ⟨hB.isEfficient, ?_⟩
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ u ∈ S, ∃ i : ι, J u i < J uStar i ∧
        ∀ j : ι, J uStar j < J u j → ((n : ℝ) + 1) * (J u j - J uStar j) < J uStar i - J u i := by
      intro n
      obtain ⟨u, hu, i, hi, hfor⟩ := hnot ((n : ℝ) + 1) (by positivity)
      exact ⟨u, hu, i, hi, hfor⟩
    choose u hu i hi hfor using hex
    let v : ℕ → ι → ℝ := fun n ↦ J (u n) - J uStar
    have hv_norm_ge : ∀ n, J uStar (i n) - J (u n) (i n) ≤ ‖v n‖ := fun n ↦ by
      have habs : J uStar (i n) - J (u n) (i n) = |v n (i n)| := by
        simp only [v, Pi.sub_apply]
        rw [abs_of_neg (sub_neg.mpr (hi n))]; ring
      exact habs ▸ norm_le_pi_norm (v n) (i n)
    have hv_pos : ∀ n, 0 < ‖v n‖ := fun n ↦ (sub_pos.mpr (hi n)).trans_le (hv_norm_ge n)
    let w : ℕ → ι → ℝ := fun n ↦ ‖v n‖⁻¹ • v n
    have hw_sphere : ∀ n, w n ∈ Metric.sphere (0 : ι → ℝ) 1 := fun n ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv_pos n).le),
        inv_mul_cancel₀ (hv_pos n).ne']
    have hw_cone : ∀ n, w n ∈ projectedCone K₀ := fun n ↦
      subset_closure ⟨‖v n‖⁻¹, inv_nonneg.mpr (hv_pos n).le, v n,
        ⟨J (u n), mem_upperImage_of_mem (hu n), rfl⟩, rfl⟩
    have hw_le : ∀ n j, w n j ≤ 1 / ((n : ℝ) + 1) := fun n j ↦ by
      simp only [w, Pi.smul_apply, smul_eq_mul]
      rcases le_or_gt (J (u n) j) (J uStar j) with hj | hj
      · have hvj : v n j ≤ 0 := sub_nonpos.mpr hj
        exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hv_pos n).le) hvj).trans
          (by positivity)
      · have hprod : ((n : ℝ) + 1) * v n j ≤ ‖v n‖ := (hfor n j hj).le.trans (hv_norm_ge n)
        rw [inv_mul_le_iff₀ (hv_pos n), mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        linarith
    obtain ⟨z, hz_sphere, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq
      hw_sphere
    have hz_cone : z ∈ projectedCone K₀ :=
      (isClosed_projectedCone K₀).mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hw_cone (φ k))
    have hz_le : ∀ j, z j ≤ 0 := fun j ↦ by
      have hlim_j : Tendsto (fun k ↦ w (φ k) j) atTop (𝓝 (z j)) :=
        ((continuous_apply j).continuousAt.tendsto).comp hφ_lim
      have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_of_tendsto_of_tendsto hlim_j hzero (Eventually.of_forall fun k ↦ ?_)
      have hle_nat : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le k)
      exact (hw_le (φ k) j).trans (one_div_le_one_div_of_le (by positivity) hle_nat)
    have hz0 : z = 0 := by
      have hmem : z ∈ ({0} : Set (ι → ℝ)) := hB.2 ▸ ⟨hz_cone, hz_le⟩
      exact hmem
    simp [hz0] at hz_sphere

end GeoffrionBensonEquivalence

/-! ### Positive supporting vectors and weighted-sum scalarization -/

section WeightedSumCharacterization

/-- **Positive supporting vector lemma**: if `K ⊆ ι → ℝ` (`[Fintype ι]`) is a closed convex cone
meeting the nonpositive orthant only at `0`, then there exist strictly positive weights
`w : ι → ℝ` (`∀ i, 0 < w i`) such that `0 ≤ ∑ i, w i * z i` for all `z ∈ K`. -/
theorem exists_pos_weights_forall_sum_nonneg_of_closed_convex_cone {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ K, c • z ∈ K)
    (hK_inter : K ∩ {z : ι → ℝ | ∀ i, z i ≤ 0} = {0}) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ z ∈ K, 0 ≤ ∑ i, w i * z i := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨fun i ↦ (hEmpty.false i).elim, fun i ↦ (hEmpty.false i).elim, fun _ _ ↦ by simp⟩
  let Δ : Set (ι → ℝ) := {y : ι → ℝ | (∀ i, y i ≤ 0) ∧ ∑ i, y i = -1}
  have hΔ_conv : Convex ℝ Δ := by
    rintro y₁ ⟨hy₁, hs₁⟩ y₂ ⟨hy₂, hs₂⟩ a b ha hb hab
    refine ⟨fun i ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy₂ i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs₁, hs₂]
    linarith
  have hΔ_closed : IsClosed Δ := by
    rw [show Δ = (⋂ i : ι, {y : ι → ℝ | y i ≤ 0}) ∩ {y : ι → ℝ | ∑ i, y i = -1} by
      ext y; simp [Δ]]
    exact (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun y ⟨hy, hsum⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonpos (hy i)]
    have hle : -y i ≤ ∑ j : ι, -y j :=
      Finset.single_le_sum (f := fun j ↦ -y j) (fun j _ ↦ neg_nonneg.mpr (hy j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at hle
    linarith
  have hΔ_comp : IsCompact Δ := (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset hΔ_closed
    hΔ_sub
  have hdisj : Disjoint Δ K := Set.disjoint_left.mpr fun y hyΔ hyK ↦ by
    have hy0 : y = 0 := by
      have hmem : y ∈ ({0} : Set (ι → ℝ)) := hK_inter ▸ ⟨hyK, hyΔ.1⟩
      exact hmem
    have hsum := hyΔ.2
    simp [hy0] at hsum
  obtain ⟨L, u, v, hLΔ, huv, hLK⟩ :=
    geometric_hahn_banach_compact_closed hΔ_conv hΔ_comp hK_conv hK_closed hdisj
  have h0K : (0 : ι → ℝ) ∈ K := (hK_inter.symm.subset rfl).1
  have hv_neg : v < 0 := by simpa using hLK 0 h0K
  have hLΔ_neg : ∀ y ∈ Δ, L y < 0 := fun y hy ↦ (hLΔ y hy).trans (huv.trans hv_neg)
  let w : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ z : ι → ℝ, L z = ∑ i, w i * z i := fun z ↦ by
    conv_lhs => rw [show z = ∑ i : ι, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  refine ⟨w, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : -Pi.single i (1 : ℝ) ∈ Δ := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      · simp [Pi.single_apply]
    have hlt := hLΔ_neg (-Pi.single i 1) hmem
    simpa [w] using hlt
  · rw [← hL_eq]
    by_contra hlt; push Not at hlt
    let t : ℝ := (|v| + 1) / (-L z)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
    have hvt := hLK (t • z) (hK_cone t ht.le z hz)
    rw [map_smul, smul_eq_mul,
      show t * L z = -(|v| + 1) by dsimp [t]; field_simp [hlt.ne]] at hvt
    linarith [neg_abs_le v]

/-- Normalized version of `exists_pos_weights_forall_sum_nonneg_of_closed_convex_cone` with
`∑ i, w i = 1` when `[Nonempty ι]`. -/
theorem exists_pos_weights_sum_one_forall_sum_nonneg_of_closed_convex_cone {ι : Type*}
    [Fintype ι] [Nonempty ι] {K : Set (ι → ℝ)} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ K, c • z ∈ K)
    (hK_inter : K ∩ {z : ι → ℝ | ∀ i, z i ≤ 0} = {0}) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∀ z ∈ K, 0 ≤ ∑ i, w i * z i := by
  obtain ⟨w, hw, hnonneg⟩ :=
    exists_pos_weights_forall_sum_nonneg_of_closed_convex_cone hK_closed hK_conv hK_cone hK_inter
  set S : ℝ := ∑ i, w i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  refine ⟨fun i ↦ w i / S, fun i ↦ div_pos (hw i) hS, ?_, fun z hz ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hS.ne']
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg (hnonneg z hz) hS.le

/-- **Geoffrion sufficiency**: any feasible minimizer of `weightedObj w J` with strictly positive
weights (`∀ i, 0 < w i`) is Geoffrion properly efficient (with no convexity hypothesis). -/
theorem isGeoffrionProperlyEfficient_of_isMinOn_weightedObj {U ι : Type*} [Fintype ι]
    {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {uStar : U}
    (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hmin : IsMinOn (weightedObj w J) S uStar) :
    IsGeoffrionProperlyEfficient S J uStar := by
  classical
  refine ⟨isEfficient_of_isMinOn_weightedObj huStar hw hmin, ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨1, zero_lt_one, fun _ _ i _ ↦ (hEmpty.false i).elim⟩
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hwMin_le : ∀ i, wMin ≤ w i := fun i ↦ Finset.inf'_le w (Finset.mem_univ i)
  have hW_pos : 0 < ∑ r, w r := Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
  refine ⟨(∑ r, w r) / wMin, div_pos hW_pos hwMin_pos, fun u hu i hi ↦ ?_⟩
  let P : Finset ι := Finset.univ.filter fun r ↦ J uStar r < J u r
  have hsum_nonneg : 0 ≤ ∑ r, w r * (J u r - J uStar r) := by
    have hle : weightedObj w J uStar ≤ weightedObj w J u := hmin hu
    simp only [weightedObj_apply] at hle
    have : ∑ r, w r * (J u r - J uStar r) = ∑ r, w r * J u r - ∑ r, w r * J uStar r := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hi_notP : i ∉ P := by simp [P, hi.le]
  have hPc_le : ∑ r ∈ Pᶜ, w r * (J u r - J uStar r) ≤ w i * (J u i - J uStar i) := by
    have hneg : -(w i * (J u i - J uStar i)) ≤ ∑ r ∈ Pᶜ, -(w r * (J u r - J uStar r)) := by
      refine Finset.single_le_sum (f := fun r ↦ -(w r * (J u r - J uStar r))) (fun r hr ↦ ?_)
        (Finset.mem_compl.mpr hi_notP)
      have hr_le : J u r ≤ J uStar r := not_lt.mp (by simpa [P] using Finset.mem_compl.mp hr)
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw r).le (sub_nonpos.mpr hr_le))
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  have hsplit : ∑ r ∈ P, w r * (J u r - J uStar r) + ∑ r ∈ Pᶜ, w r * (J u r - J uStar r) =
      ∑ r, w r * (J u r - J uStar r) := Finset.sum_add_sum_compl P _
  have hP_ge : w i * (J uStar i - J u i) ≤ ∑ r ∈ P, w r * (J u r - J uStar r) := by linarith
  have hP_pos : 0 < ∑ r ∈ P, w r * (J u r - J uStar r) :=
    (mul_pos (hw i) (sub_pos.mpr hi)).trans_le hP_ge
  have hP_ne : P.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne] at hP_pos
  obtain ⟨j, hjP, hjmax⟩ := Finset.exists_max_image P (fun r ↦ J u r - J uStar r) hP_ne
  have hj_lt : J uStar j < J u j := (Finset.mem_filter.mp hjP).2
  refine ⟨j, hj_lt, ?_⟩
  have hP_le : ∑ r ∈ P, w r * (J u r - J uStar r) ≤ (∑ r, w r) * (J u j - J uStar j) := by
    calc ∑ r ∈ P, w r * (J u r - J uStar r)
        ≤ ∑ r ∈ P, w r * (J u j - J uStar j) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hjmax r hr) (hw r).le
      _ = (∑ r ∈ P, w r) * (J u j - J uStar j) := (Finset.sum_mul ..).symm
      _ ≤ (∑ r, w r) * (J u j - J uStar j) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hw r).le) (sub_pos.mpr hj_lt).le
  have hmin_bound : wMin * (J uStar i - J u i) ≤ (∑ r, w r) * (J u j - J uStar j) :=
    (mul_le_mul_of_nonneg_right (hwMin_le i) (sub_pos.mpr hi).le).trans (hP_ge.trans hP_le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hwMin_pos]
  linarith

/-- **Convex Benson scalarization**: when `S` is convex and each `J · i` is convex on `S`, every
Benson properly efficient solution minimizes `weightedObj w J` on `S` for some strictly positive
weight vector `w` (`∀ i, 0 < w i`). -/
theorem exists_pos_weights_isMinOn_weightedObj_of_isBensonProperlyEfficient
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i))
    (hB : IsBensonProperlyEfficient S J uStar) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (weightedObj w J) S uStar := by
  let K₀ : Set (ι → ℝ) := (fun y ↦ y - J uStar) '' upperImage S J
  have hK₀_conv : Convex ℝ K₀ := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, convex_upperImage hS hJ hy₁ hy₂ ha hb hab, ?_⟩
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * y₁ i + b * y₂ i - J uStar i = a * y₁ i + b * y₂ i - (a + b) * J uStar i := by
          rw [hab, one_mul]
      _ = a * (y₁ i - J uStar i) + b * (y₂ i - J uStar i) := by ring
  obtain ⟨w, hw, hnonneg⟩ := exists_pos_weights_forall_sum_nonneg_of_closed_convex_cone
    (isClosed_projectedCone K₀) (convex_projectedCone hK₀_conv)
    (fun c hc _ hz ↦ smul_mem_projectedCone hc hz) hB.2
  refine ⟨w, hw, fun u hu ↦ ?_⟩
  have hmem : J u - J uStar ∈ projectedCone K₀ :=
    subset_projectedCone K₀ ⟨J u, mem_upperImage_of_mem hu, rfl⟩
  have h0 := hnonneg (J u - J uStar) hmem
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h0
  change ∑ i, w i * J uStar i ≤ ∑ i, w i * J u i
  linarith

/-- **Geoffrion necessity (convex case)**: when `S` is convex and each `J · i` is convex on `S`,
every Geoffrion properly efficient solution minimizes `weightedObj w J` on `S` for some strictly
positive weight vector `w` (`∀ i, 0 < w i`). -/
theorem exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i))
    (hG : IsGeoffrionProperlyEfficient S J uStar) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (weightedObj w J) S uStar :=
  exists_pos_weights_isMinOn_weightedObj_of_isBensonProperlyEfficient hS hJ
    (isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mp hG)

/-- **Geoffrion's weighted-sum theorem (convex case)**: for convex `S` and componentwise convex
`J`, `uStar` is Geoffrion properly efficient if and only if `uStar ∈ S` and `uStar` minimizes
`weightedObj w J` on `S` for some strictly positive weight vector `w`. -/
theorem isGeoffrionProperlyEfficient_iff_exists_pos_weights_isMinOn
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    IsGeoffrionProperlyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (weightedObj w J) S uStar :=
  ⟨fun hG ↦ ⟨hG.mem, exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient
      hS hJ hG⟩,
    fun ⟨huStar, _, hw, hmin⟩ ↦ isGeoffrionProperlyEfficient_of_isMinOn_weightedObj huStar hw hmin⟩

/-- Normalized form of Geoffrion's weighted-sum characterization (`∑ i, w i = 1`) on
`[Nonempty ι]`. -/
theorem isGeoffrionProperlyEfficient_iff_exists_pos_weights_sum_one_isMinOn
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    IsGeoffrionProperlyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        IsMinOn (weightedObj w J) S uStar := by
  rw [isGeoffrionProperlyEfficient_iff_exists_pos_weights_isMinOn hS hJ]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw, hmin⟩ ↦ ?_, fun ⟨w, hw, _, hmin⟩ ↦ ⟨w, hw, hmin⟩⟩
  set c : ℝ := ∑ i, w i
  have hc : 0 < c := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  refine ⟨fun i ↦ c⁻¹ * w i, fun i ↦ mul_pos (inv_pos.mpr hc) (hw i), ?_,
    (isMinOn_weightedObj_smul_iff (inv_pos.mpr hc)).mpr hmin⟩
  rw [← Finset.mul_sum, inv_mul_cancel₀ hc.ne']

end WeightedSumCharacterization

/-! ### Fan–Glicksberg–Hoffman / Rockafellar theorem of the alternative -/

section ConvexAlternative

/-- **Fan–Glicksberg–Hoffman / Rockafellar theorem of the alternative for convex systems**:
if `S` is convex and each `h i` is convex on `S`, and the strict inequality system
`∀ i, h i x < 0` has no solution in `S`, then there exist nonnegative weights `μ : ι → ℝ` with
`∑ i, μ i = 1` such that `0 ≤ ∑ i, μ i * h i x` for all `x ∈ S`. -/
theorem exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {h : ι → E → ℝ} (hS : Convex ℝ S) (hh : ∀ i, ConvexOn ℝ S (h i))
    (hinfeas : ¬ ∃ x ∈ S, ∀ i, h i x < 0) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ x ∈ S, 0 ≤ ∑ i, μ i * h i x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, fun _ ↦ inv_nonneg.mpr hcard.le, ?_,
      fun _ hx ↦ False.elim hx⟩
    simp [Finset.sum_const, nsmul_eq_mul]
  let K : Set (ι → ℝ) := {z | ∃ x ∈ S, ∀ i, h i x < z i}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨x₁, hx₁, hz₁⟩ z₂ ⟨x₂, hx₂, hz₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, fun i ↦ ?_⟩
    have hle : h i (a • x₁ + b • x₂) ≤ a * h i x₁ + b * h i x₂ := (hh i).2 hx₁ hx₂ ha hb hab
    have hlt : a * h i x₁ + b * h i x₂ < a * z₁ i + b * z₂ i := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; simpa using hz₂ i
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz₁ i) ha')
          (mul_le_mul_of_nonneg_left (hz₂ i).le hb)
    exact hle.trans_lt hlt
  have hK_open : IsOpen K := by
    rw [show K = ⋃ x ∈ S, ⋂ i : ι, {z : ι → ℝ | h i x < z i} by ext z; simp [K]]
    exact isOpen_biUnion fun x _ ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_apply i)
  have h0_notMem : (0 : ι → ℝ) ∉ K := fun ⟨x, hx, hlt⟩ ↦ hinfeas ⟨x, hx, hlt⟩
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_notMem
  have hL_pos : ∀ z ∈ K, 0 < L z := fun z hz ↦ by simpa using hL z hz
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ z : ι → ℝ, L z = ∑ i, c i * z i := fun z ↦ by
    conv_lhs => rw [show z = ∑ i : ι, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  let b : ι → ℝ := fun j ↦ h j x₀ + 1
  have hbK : b ∈ K := ⟨x₀, hx₀, fun j ↦ by simp [b]⟩
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
    by_contra hlt; push Not at hlt
    let t : ℝ := (|L b| + 1) / (-c i)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
    have hmem : b + t • Pi.single i 1 ∈ K := ⟨x₀, hx₀, fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [b]; linarith
      · simp [b, Pi.single_eq_of_ne hj]⟩
    have hpos := hL_pos _ hmem
    rw [map_add, map_smul, smul_eq_mul,
      show t * c i = -(|L b| + 1) by dsimp [t]; field_simp [hlt.ne]] at hpos
    linarith [le_abs_self (L b)]
  set C : ℝ := ∑ i, c i
  have hC_pos : 0 < C := by
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hc_nn i
    refine lt_of_le_of_ne hC_nn fun hC0 ↦ ?_
    have hc0 : ∀ i, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc_nn j).mp hC0.symm i (Finset.mem_univ i)
    have hLb := hL_pos b hbK
    simp [hL_eq, hc0] at hLb
  refine ⟨fun i ↦ c i / C, fun i ↦ div_nonneg (hc_nn i) hC_pos.le,
    by rw [← Finset.sum_div, div_self hC_pos.ne'], fun x hx ↦ ?_⟩
  by_contra hneg; push Not at hneg
  let ε : ℝ := -(∑ i, (c i / C) * h i x) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hpos := hL_pos (fun i ↦ h i x + ε) ⟨x, hx, fun _ ↦ by linarith⟩
  rw [hL_eq] at hpos
  have heq : ∑ i, c i * (h i x + ε) = C * (∑ i, (c i / C) * h i x + ε) := by
    rw [mul_add, Finset.mul_sum, show C * ε = ∑ i, c i * ε from Finset.sum_mul Finset.univ c ε,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
  rw [heq] at hpos
  have hsum_pos : 0 < ∑ i, (c i / C) * h i x + ε := (mul_pos_iff_of_pos_left hC_pos).mp hpos
  dsimp only [ε] at hsum_pos
  linarith

/-- Equivalence form of the Fan–Glicksberg–Hoffman / Rockafellar theorem of the alternative for
convex inequality systems. -/
theorem not_exists_lt_iff_exists_nonneg_sum_one_nonneg
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {h : ι → E → ℝ} (hS : Convex ℝ S) (hh : ∀ i, ConvexOn ℝ S (h i)) :
    (¬ ∃ x ∈ S, ∀ i, h i x < 0) ↔
      ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ x ∈ S, 0 ≤ ∑ i, μ i * h i x := by
  refine ⟨exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt hS hh, ?_⟩
  rintro ⟨μ, hμ_nn, hμ_sum, hnonneg⟩ ⟨x, hx, hlt⟩
  have hex_pos : ∃ i₀, 0 < μ i₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hμ_nn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hsum_neg : ∑ i, μ i * h i x < 0 := by
    have : ∑ i, μ i * h i x < ∑ _i : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hlt i).le)
        ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg hi₀ (hlt i₀)⟩
    simpa using this
  linarith [hnonneg x hx]

/-- **Convex weak-efficiency scalarization**: for convex `S` and componentwise convex `J` over
`[Fintype ι] [Nonempty ι]`, `uStar` is weakly Pareto efficient if and only if `uStar ∈ S` and
`uStar` minimizes `weightedObj w J` on `S` for some nonnegative weights `w` summing to `1`. -/
theorem isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn
    {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    IsWeaklyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        IsMinOn (weightedObj w J) S uStar := by
  have hconv_sub : ∀ i, ConvexOn ℝ S (fun x ↦ J x i - J uStar i) := fun i ↦
    (hJ i).sub (concaveOn_const (J uStar i) hS)
  have hweak : (∀ u ∈ S, ¬ StronglyDominates (J u) (J uStar)) ↔
      ¬ ∃ u ∈ S, ∀ i, J u i - J uStar i < 0 := by
    simp only [stronglyDominates_iff, sub_neg, not_exists, not_and]
  rw [isWeaklyEfficient_iff, hweak,
    not_exists_lt_iff_exists_nonneg_sum_one_nonneg hS hconv_sub]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [isMinOn_iff]
  refine forall₂_congr fun u _ ↦ ?_
  simp only [weightedObj_apply, mul_sub, Finset.sum_sub_distrib, sub_nonneg]

end ConvexAlternative

/-! ### Separation and sharpness witnesses -/

section ProperEfficiencyWitnesses

/-- On the closed unit disk `{v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}`, `(-1, 0)` is Pareto
efficient for `id`. -/
theorem isEfficient_unitDisk_negOne_zero :
    IsEfficient {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1} id ![-1, 0] := by
  refine ⟨by norm_num, fun v hv hlt ↦ ?_⟩
  have hle0 : v 0 ≤ -1 := hlt.le 0
  have hle1 : v 1 ≤ 0 := hlt.le 1
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
  have hv0 : v 0 = -1 := by nlinarith
  have hv1 : v 1 = 0 := by nlinarith
  have heq : v = ![-1, 0] := by ext i; fin_cases i <;> simp [hv0, hv1]
  exact hlt.ne heq

/-- On the closed unit disk `{v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}`, the Pareto-efficient
point `(-1, 0)` fails Geoffrion proper efficiency (vertical tangent yields unbounded trade-offs). -/
theorem not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero :
    ¬ IsGeoffrionProperlyEfficient {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1} id ![-1, 0] := by
  rintro ⟨_, M, hM, hbound⟩
  let k : ℝ := 1 / (M + 1)
  have hk : 0 < k := by positivity
  have hden : 0 < 1 + k ^ 2 := by positivity
  let v : Fin 2 → ℝ := ![-(1 - k ^ 2) / (1 + k ^ 2), -2 * k / (1 + k ^ 2)]
  have hv_mem : v ∈ {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1} := by
    change (v 0) ^ 2 + (v 1) ^ 2 ≤ 1
    have h1 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hden.ne']; ring
    linarith
  have hv1_lt : v 1 < (![-1, 0] : Fin 2 → ℝ) 1 := by
    simp only [v, Matrix.cons_val_one]
    exact div_neg_of_neg_of_pos (by linarith) hden
  obtain ⟨j, hj_lt, hratio⟩ := hbound v hv_mem 1 hv1_lt
  fin_cases j
  · change (![-1, 0] : Fin 2 → ℝ) 1 - v 1 ≤ M * (v 0 - (![-1, 0] : Fin 2 → ℝ) 0) at hratio
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hratio
    have hdiff0 : -(1 - k ^ 2) / (1 + k ^ 2) - -1 = 2 * k ^ 2 / (1 + k ^ 2) := by
      field_simp [hden.ne']; ring
    have hdiff1 : 0 - -2 * k / (1 + k ^ 2) = 2 * k / (1 + k ^ 2) := by
      field_simp [hden.ne']; ring
    rw [hdiff0, hdiff1, ← mul_div_assoc M, div_le_div_iff_of_pos_right hden] at hratio
    have hle : 1 ≤ M * k := by nlinarith
    have hMk : M * k = M / (M + 1) := by dsimp [k]; ring
    rw [hMk, le_div_iff₀ (by linarith : 0 < M + 1)] at hle
    linarith
  · change (![-1, 0] : Fin 2 → ℝ) 1 < v 1 at hj_lt
    linarith

/-- On the closed unit disk `{v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}`, `(-3/5, -4/5)` is
Geoffrion properly efficient for `id` (minimizing the strictly positive weighted sum
`(3/5) v₀ + (4/5) v₁`). -/
theorem isGeoffrionProperlyEfficient_unitDisk_negThreeFifths :
    IsGeoffrionProperlyEfficient {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1} id
      ![-(3 / 5), -(4 / 5)] := by
  refine isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![3 / 5, 4 / 5])
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) fun v hv ↦ ?_
  change weightedObj (![3 / 5, 4 / 5] : Fin 2 → ℝ) id ![-(3 / 5), -(4 / 5)] ≤
    weightedObj (![3 / 5, 4 / 5] : Fin 2 → ℝ) id v
  simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
  nlinarith [sq_nonneg (v 0 + 3 / 5), sq_nonneg (v 1 + 4 / 5)]

/-- On the nonconvex three-point set `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`, `(4, 4)` is Geoffrion
properly efficient (with trade-off bound `M = 3`), showing sharpness of convexity in Geoffrion's
weighted-sum necessity theorem. -/
theorem isGeoffrionProperlyEfficient_nonscalarizable_fin_two :
    IsGeoffrionProperlyEfficient ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id ![4, 4] := by
  refine ⟨isEfficient_nonscalarizable_fin_two, 3, by norm_num, ?_⟩
  rintro v (rfl | rfl | rfl) i hi
  · fin_cases i
    · exact ⟨1, by norm_num, by norm_num⟩
    · norm_num at hi
  · fin_cases i
    · norm_num at hi
    · exact ⟨0, by norm_num, by norm_num⟩
  · exact absurd hi (lt_irrefl _)

/-- Strict separation witness showing `IsEfficient` does not imply `IsGeoffrionProperlyEfficient`.
-/
theorem exists_isEfficient_not_isGeoffrionProperlyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsEfficient S J uStar ∧ ¬ IsGeoffrionProperlyEfficient S J uStar :=
  ⟨{v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}, id, ![-1, 0],
    isEfficient_unitDisk_negOne_zero, not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero⟩

/-- Sharpness witness for convexity in Geoffrion's necessity theorem: on a nonconvex finite set,
a Geoffrion properly efficient point need not minimize any nonnegative nonzero weighted sum. -/
theorem exists_isGeoffrionProperlyEfficient_not_isMinOn_weightedObj :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsGeoffrionProperlyEfficient S J uStar ∧
        ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → (∃ i₀, 0 < w i₀) → ¬ IsMinOn (weightedObj w J) S uStar :=
  ⟨{![1, 5], ![5, 1], ![4, 4]}, id, ![4, 4], isGeoffrionProperlyEfficient_nonscalarizable_fin_two,
    fun _ hw hw_pos ↦ not_isMinOn_weightedObj_nonscalarizable_fin_two hw hw_pos⟩

/-- Nontrivial positive witness for `IsGeoffrionProperlyEfficient`. -/
theorem exists_nontrivial_isGeoffrionProperlyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), IsGeoffrionProperlyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}, id, ![-(3 / 5), -(4 / 5)],
    isGeoffrionProperlyEfficient_unitDisk_negThreeFifths⟩

/-- Nontrivial negative witness for `IsGeoffrionProperlyEfficient` on a feasible efficient point. -/
theorem exists_nontrivial_not_isGeoffrionProperlyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), uStar ∈ S ∧ ¬ IsGeoffrionProperlyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}, id, ![-1, 0],
    by norm_num, not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero⟩

/-- Nontrivial positive witness for `IsBensonProperlyEfficient`. -/
theorem exists_nontrivial_isBensonProperlyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), IsBensonProperlyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}, id, ![-(3 / 5), -(4 / 5)],
    isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mp
      isGeoffrionProperlyEfficient_unitDisk_negThreeFifths⟩

/-- Nontrivial negative witness for `IsBensonProperlyEfficient` on a feasible efficient point. -/
theorem exists_nontrivial_not_isBensonProperlyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), uStar ∈ S ∧ ¬ IsBensonProperlyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}, id, ![-1, 0],
    by norm_num, fun hB ↦ not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero
      (isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mpr hB)⟩

end ProperEfficiencyWitnesses

end Multiobjective
