module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.FilterBasis

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Balanced Filter Bases Generating Topological Vector Space Topologies

This module formalizes Schaefer's filter-basis criterion for topological vector space topologies
(Schaefer, *Topological Vector Spaces*, Ch. I, §1.2) over a real or complex base field `𝕜`
(`[RCLike 𝕜]`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a filter basis `B : FilterBasis E` on a `𝕜`-vector space `E`, `B.IsBalancedTVSBasis 𝕜`
asserts that every `U ∈ B.sets` is balanced and absorbent, and admits a `V ∈ B.sets` satisfying
`V + V ⊆ U`. Every such filter basis promotes to an `AddGroupFilterBasis E` and a
`ModuleFilterBasis 𝕜 E`, generating the unique vector space topology `hB.topology` whose
neighborhood filter at `0` equals `B.filter`. Conversely, on any topological vector space over
`𝕜`, the balanced neighborhoods of `0` form an `IsBalancedTVSBasis 𝕜` recovering the ambient
topology. We also provide positive and hypothesis-sharpness witnesses on `ℝ`.

## Main declarations

- `FilterBasis.IsBalancedTVSBasis`, `FilterBasis.isBalancedTVSBasis_def`,
  `FilterBasis.isBalancedTVSBasis_iff`: predicate and unfolding characterization for balanced,
  absorbent, half-sum-closed filter bases.
- `FilterBasis.IsBalancedTVSBasis.balanced`, `FilterBasis.IsBalancedTVSBasis.absorbent`,
  `FilterBasis.IsBalancedTVSBasis.exists_add_subset`,
  `FilterBasis.IsBalancedTVSBasis.zero_mem`, `FilterBasis.IsBalancedTVSBasis.neg_eq`,
  `FilterBasis.IsBalancedTVSBasis.exists_pow_two_smul_subset`: projection and iterated-scaling
  API lemmas.
- `FilterBasis.IsBalancedTVSBasis.toAddGroupFilterBasis`,
  `FilterBasis.IsBalancedTVSBasis.toAddGroupFilterBasis_sets`,
  `FilterBasis.IsBalancedTVSBasis.mem_toAddGroupFilterBasis_iff`,
  `FilterBasis.IsBalancedTVSBasis.toModuleFilterBasis`,
  `FilterBasis.IsBalancedTVSBasis.toModuleFilterBasis_toAddGroupFilterBasis`,
  `FilterBasis.IsBalancedTVSBasis.toModuleFilterBasis_sets`,
  `FilterBasis.IsBalancedTVSBasis.mem_toModuleFilterBasis_iff`,
  `FilterBasis.IsBalancedTVSBasis.topology`, `FilterBasis.IsBalancedTVSBasis.topology_def`,
  `FilterBasis.IsBalancedTVSBasis.nhds_zero_eq`,
  `FilterBasis.IsBalancedTVSBasis.nhds_zero_hasBasis`,
  `FilterBasis.IsBalancedTVSBasis.mem_nhds_zero`,
  `FilterBasis.IsBalancedTVSBasis.nhds_hasBasis`,
  `FilterBasis.IsBalancedTVSBasis.isTopologicalAddGroup`,
  `FilterBasis.IsBalancedTVSBasis.continuousSMul`,
  `FilterBasis.IsBalancedTVSBasis.t2Space_iff`,
  `FilterBasis.IsBalancedTVSBasis.topology_eq_of_nhds_zero`,
  `FilterBasis.IsBalancedTVSBasis.topology_eq_of_hasBasis`: induced TVS topology and uniqueness.
- `FilterBasis.IsBalancedTVSBasis.of_tvs`: converse reconstruction from balanced
  `0`-neighborhoods.
- `FilterBasis.exists_real_balancedTVSBasis`,
  `FilterBasis.exists_not_balanced_absorbent_basis`,
  `FilterBasis.exists_not_balanced_sorgenfrey_basis`,
  `FilterBasis.exists_not_absorbent_discrete_basis`,
  `FilterBasis.exists_not_add_subset_unitBall_basis`: positive and hypothesis-sharpness witnesses
  on `ℝ`.
-/

public section

open Filter Set Topology
open scoped Pointwise Topology

namespace FilterBasis

section Defs

/-- A filter basis `B` on a `𝕜`-module `E` is a balanced TVS filter basis if every set in
`B.sets` is balanced and absorbent, and every `U ∈ B.sets` contains `V + V` for some
`V ∈ B.sets`. -/
def IsBalancedTVSBasis (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] (B : FilterBasis E) : Prop :=
  (∀ U ∈ B.sets, Balanced 𝕜 U) ∧
    (∀ U ∈ B.sets, Absorbent 𝕜 U) ∧
    (∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U)

/-- Definitional unfolding of `FilterBasis.IsBalancedTVSBasis`. -/
theorem isBalancedTVSBasis_def (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] (B : FilterBasis E) :
    B.IsBalancedTVSBasis 𝕜 =
      ((∀ U ∈ B.sets, Balanced 𝕜 U) ∧
        (∀ U ∈ B.sets, Absorbent 𝕜 U) ∧
        (∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U)) := by
  rfl

/-- Characterization of `FilterBasis.IsBalancedTVSBasis` in terms of balanced, absorbent, and
half-sum-closed basis sets. -/
theorem isBalancedTVSBasis_iff (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] (B : FilterBasis E) :
    B.IsBalancedTVSBasis 𝕜 ↔
      (∀ U ∈ B, Balanced 𝕜 U) ∧
        (∀ U ∈ B, Absorbent 𝕜 U) ∧
        (∀ U ∈ B, ∃ V ∈ B, V + V ⊆ U) := by
  exact Iff.rfl

section Projections

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {B : FilterBasis E}

/-- Every set in a balanced TVS filter basis is balanced. -/
theorem IsBalancedTVSBasis.balanced (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : Balanced 𝕜 U :=
  (isBalancedTVSBasis_iff 𝕜 B).mp hB |>.1 U hU

/-- Every set in a balanced TVS filter basis is absorbent. -/
theorem IsBalancedTVSBasis.absorbent (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : Absorbent 𝕜 U :=
  (isBalancedTVSBasis_iff 𝕜 B).mp hB |>.2.1 U hU

/-- Every set `U` in a balanced TVS filter basis contains `V + V` for some `V` in the basis. -/
theorem IsBalancedTVSBasis.exists_add_subset (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : ∃ V ∈ B.sets, V + V ⊆ U :=
  (isBalancedTVSBasis_iff 𝕜 B).mp hB |>.2.2 U hU

end Projections

section RCLikeProps

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {B : FilterBasis E}

/-- Every set in a balanced TVS filter basis over `ℝ` or `ℂ` contains the origin `0`. -/
theorem IsBalancedTVSBasis.zero_mem (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : (0 : E) ∈ U := by
  have h0 : Absorbs 𝕜 U (0 : Set E) := by
    simpa only [← Set.singleton_zero] using hB.absorbent hU 0
  exact absorbs_zero_iff.mp h0

/-- Every set in a balanced TVS filter basis over `ℝ` or `ℂ` is symmetric (`-U = U`). -/
theorem IsBalancedTVSBasis.neg_eq (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : -U = U :=
  (hB.balanced hU).neg_eq

/-- Iterating the half-sum property `k` times yields a basis set `V` absorbed into `U` by every
scalar of norm at most `2 ^ k`. -/
theorem IsBalancedTVSBasis.exists_pow_two_smul_subset (hB : B.IsBalancedTVSBasis 𝕜) (k : ℕ)
    {U : Set E} (hU : U ∈ B.sets) :
    ∃ V ∈ B.sets, ∀ c : 𝕜, ‖c‖ ≤ (2 : ℝ) ^ k → c • V ⊆ U := by
  induction k generalizing U with
  | zero =>
    refine ⟨U, hU, fun c hc ↦ ?_⟩
    rw [pow_zero] at hc
    exact hB.balanced hU c hc
  | succ k ih =>
    obtain ⟨W, hW, hWU⟩ := hB.exists_add_subset hU
    obtain ⟨V, hV, hVW⟩ := ih hW
    refine ⟨V, hV, fun c hc ↦ ?_⟩
    have hc2 : ‖c / (2 : 𝕜)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ (by positivity)]
      simpa [pow_succ, mul_comm] using hc
    have hhalf : (c / (2 : 𝕜)) • V ⊆ W := hVW (c / 2) hc2
    rintro _ ⟨x, hx, rfl⟩
    have hx2 : c • x = (c / (2 : 𝕜)) • x + (c / (2 : 𝕜)) • x := by
      rw [← add_smul, add_halves]
    change c • x ∈ U
    rw [hx2]
    exact hWU (Set.add_mem_add (hhalf (Set.smul_mem_smul_set hx))
      (hhalf (Set.smul_mem_smul_set hx)))

end RCLikeProps

end Defs

section Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {B : FilterBasis E}

/-- Promote a balanced TVS filter basis over `𝕜` to an `AddGroupFilterBasis`. -/
@[instance_reducible]
def IsBalancedTVSBasis.toAddGroupFilterBasis (hB : B.IsBalancedTVSBasis 𝕜) :
    AddGroupFilterBasis E :=
  addGroupFilterBasisOfComm B.sets B.nonempty (fun _ _ hx hy ↦ B.inter_sets hx hy)
    (fun _ hU ↦ hB.zero_mem hU) (fun _ hU ↦ hB.exists_add_subset hU)
    fun U hU ↦ ⟨U, hU, fun x hx ↦ by
      change -x ∈ U
      rw [← hB.neg_eq hU]
      exact Set.neg_mem_neg.mpr hx⟩

/-- Underlying set family of `IsBalancedTVSBasis.toAddGroupFilterBasis`. -/
theorem IsBalancedTVSBasis.toAddGroupFilterBasis_sets (hB : B.IsBalancedTVSBasis 𝕜) :
    hB.toAddGroupFilterBasis.sets = B.sets := by
  rfl

/-- Membership characterization for `IsBalancedTVSBasis.toAddGroupFilterBasis`. -/
@[simp]
theorem IsBalancedTVSBasis.mem_toAddGroupFilterBasis_iff (hB : B.IsBalancedTVSBasis 𝕜)
    {U : Set E} : U ∈ hB.toAddGroupFilterBasis ↔ U ∈ B := by
  exact Iff.rfl

/-- Promote a balanced TVS filter basis over `𝕜` to a `ModuleFilterBasis 𝕜 E`. -/
def IsBalancedTVSBasis.toModuleFilterBasis (hB : B.IsBalancedTVSBasis 𝕜) :
    ModuleFilterBasis 𝕜 E where
  __ := hB.toAddGroupFilterBasis
  smul' {U} hU := by
    have hU' : U ∈ B.sets := by
      simpa only [← FilterBasis.mem_sets, hB.toAddGroupFilterBasis_sets] using hU
    refine ⟨Metric.closedBall (0 : 𝕜) 1, Metric.closedBall_mem_nhds 0 one_pos, U, hU, ?_⟩
    rintro _ ⟨a, ha, x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at ha
    exact (hB.balanced hU').smul_mem ha hx
  smul_left' x₀ {U} hU := by
    have hU' : U ∈ B.sets := by
      simpa only [← FilterBasis.mem_sets, hB.toAddGroupFilterBasis_sets] using hU
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x₀‖
    have hpow : ‖x₀‖ ≤ (2 : ℝ) ^ n := by
      refine hn.trans ?_
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    obtain ⟨V, hV, hVU⟩ := hB.exists_pow_two_smul_subset n hU'
    have hV' : V ∈ hB.toAddGroupFilterBasis := by
      simpa only [hB.mem_toAddGroupFilterBasis_iff, FilterBasis.mem_sets] using hV
    exact ⟨V, hV', fun x hx ↦ hVU x₀ hpow (Set.smul_mem_smul_set hx)⟩
  smul_right' m₀ {U} hU := by
    have hU' : U ∈ B.sets := by
      simpa only [← FilterBasis.mem_sets, hB.toAddGroupFilterBasis_sets] using hU
    simpa [Set.MapsTo] using (hB.absorbent hU' m₀).eventually_nhds_zero (hB.zero_mem hU')

/-- Underlying `AddGroupFilterBasis` of `IsBalancedTVSBasis.toModuleFilterBasis`. -/
theorem IsBalancedTVSBasis.toModuleFilterBasis_toAddGroupFilterBasis
    (hB : B.IsBalancedTVSBasis 𝕜) :
    hB.toModuleFilterBasis.toAddGroupFilterBasis = hB.toAddGroupFilterBasis := by
  rfl

/-- Underlying set family of `IsBalancedTVSBasis.toModuleFilterBasis`. -/
theorem IsBalancedTVSBasis.toModuleFilterBasis_sets (hB : B.IsBalancedTVSBasis 𝕜) :
    hB.toModuleFilterBasis.sets = B.sets := by
  rfl

/-- Membership characterization for `IsBalancedTVSBasis.toModuleFilterBasis`. -/
@[simp]
theorem IsBalancedTVSBasis.mem_toModuleFilterBasis_iff (hB : B.IsBalancedTVSBasis 𝕜)
    {U : Set E} : U ∈ hB.toModuleFilterBasis ↔ U ∈ B := by
  exact Iff.rfl

/-- The topological vector space topology on `E` induced by a balanced TVS filter basis. -/
@[instance_reducible]
def IsBalancedTVSBasis.topology (hB : B.IsBalancedTVSBasis 𝕜) : TopologicalSpace E :=
  hB.toModuleFilterBasis.topology

/-- Definitional unfolding of `IsBalancedTVSBasis.topology`. -/
theorem IsBalancedTVSBasis.topology_def (hB : B.IsBalancedTVSBasis 𝕜) :
    hB.topology = hB.toModuleFilterBasis.topology := by
  rfl

/-- The neighborhood filter of `0` in `hB.topology` equals `B.filter`. -/
theorem IsBalancedTVSBasis.nhds_zero_eq (hB : B.IsBalancedTVSBasis 𝕜) :
    @nhds E hB.topology 0 = B.filter := by
  rw [hB.topology_def]
  change @nhds E hB.toModuleFilterBasis.toAddGroupFilterBasis.topology 0 = B.filter
  rw [hB.toModuleFilterBasis.toAddGroupFilterBasis.nhds_zero_eq,
    hB.toModuleFilterBasis_toAddGroupFilterBasis]
  ext U
  simp only [FilterBasis.mem_filter_iff, ← FilterBasis.mem_sets, hB.toAddGroupFilterBasis_sets]

/-- The basis `B.sets` is a filter basis for the neighborhood filter of `0` in `hB.topology`. -/
theorem IsBalancedTVSBasis.nhds_zero_hasBasis (hB : B.IsBalancedTVSBasis 𝕜) :
    (@nhds E hB.topology 0).HasBasis (· ∈ B.sets) id := by
  rw [hB.nhds_zero_eq]
  exact B.hasBasis

/-- Every basis set belongs to the neighborhood filter of `0` in `hB.topology`. -/
theorem IsBalancedTVSBasis.mem_nhds_zero (hB : B.IsBalancedTVSBasis 𝕜) {U : Set E}
    (hU : U ∈ B.sets) : U ∈ @nhds E hB.topology 0 :=
  hB.nhds_zero_hasBasis.mem_of_mem hU

/-- The translates `x₀ + V` (`V ∈ B.sets`) form a neighborhood basis at `x₀` in `hB.topology`. -/
theorem IsBalancedTVSBasis.nhds_hasBasis (hB : B.IsBalancedTVSBasis 𝕜) (x₀ : E) :
    (@nhds E hB.topology x₀).HasBasis (· ∈ B.sets) fun V ↦ (fun y ↦ x₀ + y) '' V := by
  rw [hB.topology_def]
  change (@nhds E hB.toModuleFilterBasis.toAddGroupFilterBasis.topology x₀).HasBasis
    (· ∈ B.sets) fun V ↦ (fun y ↦ x₀ + y) '' V
  have hbas := hB.toModuleFilterBasis.toAddGroupFilterBasis.nhds_hasBasis x₀
  simpa only [hB.toModuleFilterBasis_toAddGroupFilterBasis,
    hB.mem_toAddGroupFilterBasis_iff, ← FilterBasis.mem_sets] using hbas

/-- Addition and negation are continuous with respect to `hB.topology`. -/
theorem IsBalancedTVSBasis.isTopologicalAddGroup (hB : B.IsBalancedTVSBasis 𝕜) :
    @IsTopologicalAddGroup E hB.topology _ := by
  rw [hB.topology_def]
  exact hB.toModuleFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup

/-- Scalar multiplication by `𝕜` is jointly continuous with respect to `hB.topology`. -/
theorem IsBalancedTVSBasis.continuousSMul (hB : B.IsBalancedTVSBasis 𝕜) :
    @ContinuousSMul 𝕜 E _ _ hB.topology := by
  rw [hB.topology_def]
  exact hB.toModuleFilterBasis.continuousSMul

/-- The topology `hB.topology` is Hausdorff if and only if `⋂₀ B.sets = {0}`. -/
theorem IsBalancedTVSBasis.t2Space_iff (hB : B.IsBalancedTVSBasis 𝕜) :
    @T2Space E hB.topology ↔ ⋂₀ B.sets = {(0 : E)} := by
  have h := AddGroupFilterBasis.t2Space_iff (t := hB.topology)
    hB.toModuleFilterBasis.toAddGroupFilterBasis hB.topology_def.symm
  simpa only [hB.toModuleFilterBasis_sets] using h

/-- Any additive topological group topology on `E` whose neighborhood filter at `0` equals
`B.filter` coincides with `hB.topology`. -/
theorem IsBalancedTVSBasis.topology_eq_of_nhds_zero (hB : B.IsBalancedTVSBasis 𝕜)
    [t : TopologicalSpace E] [@IsTopologicalAddGroup E t _]
    (ht : @nhds E t 0 = B.filter) : t = hB.topology :=
  IsTopologicalAddGroup.ext inferInstance hB.isTopologicalAddGroup
    (ht.trans hB.nhds_zero_eq.symm)

/-- Any additive topological group topology on `E` admitting `B.sets` as a neighborhood basis at
`0` coincides with `hB.topology`. -/
theorem IsBalancedTVSBasis.topology_eq_of_hasBasis (hB : B.IsBalancedTVSBasis 𝕜)
    [t : TopologicalSpace E] [@IsTopologicalAddGroup E t _]
    (ht : (@nhds E t 0).HasBasis (· ∈ B.sets) id) : t = hB.topology :=
  hB.topology_eq_of_nhds_zero (ht.eq_of_same_basis B.hasBasis)

end Topology

section Converse

/-- Converse characterization: in any topological vector space `E` over `𝕜`, the balanced
neighborhoods of `0` form a balanced TVS filter basis whose induced topology equals the ambient
topology on `E`. -/
theorem IsBalancedTVSBasis.of_tvs (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [t : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    ∃ B : FilterBasis E,
      B.sets = {U : Set E | U ∈ 𝓝 (0 : E) ∧ Balanced 𝕜 U} ∧
        ∃ hB : B.IsBalancedTVSBasis 𝕜, hB.topology = t := by
  let B : FilterBasis E :=
    { sets := {U : Set E | U ∈ 𝓝 (0 : E) ∧ Balanced 𝕜 U}
      nonempty := ⟨Set.univ, Filter.univ_mem, balanced_univ⟩
      inter_sets := fun hx hy ↦
        ⟨_ ∩ _, ⟨Filter.inter_mem hx.1 hy.1, hx.2.inter hy.2⟩, Subset.rfl⟩ }
  have hB : B.IsBalancedTVSBasis 𝕜 := by
    refine ⟨fun U hU ↦ hU.2, fun U hU ↦ absorbent_nhds_zero hU.1, fun U hU ↦ ?_⟩
    obtain ⟨W, hW_open, hW0, hWU⟩ := exists_open_nhds_zero_add_subset hU.1
    have hW : W ∈ 𝓝 (0 : E) := hW_open.mem_nhds hW0
    refine ⟨balancedCore 𝕜 W, ⟨balancedCore_mem_nhds_zero hW, balancedCore.balanced W⟩, ?_⟩
    exact (Set.add_subset_add (balancedCore_subset W) (balancedCore_subset W)).trans hWU
  exact ⟨B, rfl, hB, (hB.topology_eq_of_hasBasis (nhds_basis_balanced 𝕜 E)).symm⟩

end Converse

section Witnesses

/-- Positive witness on `ℝ`: the symmetric open intervals `(-r, r)` (`r > 0`) form a balanced
TVS filter basis inducing the standard topology on `ℝ`. -/
theorem exists_real_balancedTVSBasis :
    ∃ B : FilterBasis ℝ,
      B.sets = {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ioo (-r) r} ∧
        ∃ hB : B.IsBalancedTVSBasis ℝ, hB.topology = (inferInstance : TopologicalSpace ℝ) := by
  let B : FilterBasis ℝ :=
    { sets := {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ioo (-r) r}
      nonempty := ⟨Set.Ioo (-1) 1, 1, one_pos, rfl⟩
      inter_sets := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        refine ⟨Set.Ioo (-(min r₁ r₂)) (min r₁ r₂), ⟨min r₁ r₂, lt_min hr₁ hr₂, rfl⟩, ?_⟩
        intro x hx
        exact ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left r₁ r₂)) hx.1,
          lt_of_lt_of_le hx.2 (min_le_left r₁ r₂)⟩,
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_right r₁ r₂)) hx.1,
          lt_of_lt_of_le hx.2 (min_le_right r₁ r₂)⟩⟩ }
  have hB : B.IsBalancedTVSBasis ℝ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩ a ha x hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Real.norm_eq_abs] at ha
      rw [Set.mem_Ioo, ← abs_lt] at hy ⊢
      calc
        |a • y| = |a| * |y| := by simp [smul_eq_mul, abs_mul]
        _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
        _ < r := by simpa using hy
    · rintro _ ⟨r, hr, rfl⟩
      exact absorbent_nhds_zero (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨Set.Ioo (-(r / 2)) (r / 2), ⟨r / 2, half_pos hr, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hbas : (𝓝 (0 : ℝ)).HasBasis (· ∈ B.sets) id := by
    refine (Metric.nhds_basis_ball (x := (0 : ℝ))).to_hasBasis ?_ ?_
    · intro r hr
      refine ⟨Set.Ioo (-r) r, ⟨r, hr, rfl⟩, fun x hx ↦ ?_⟩
      change x ∈ Set.Ioo (-r) r at hx
      rw [Set.mem_Ioo, ← abs_lt] at hx
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨r, hr, fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
      exact hx
  exact ⟨B, rfl, hB, (hB.topology_eq_of_hasBasis hbas).symm⟩

/-- Sharpness witness for the `Balanced` axiom on `ℝ`: the lower-bounded open rays `(-r, ∞)`
(`r > 0`) form a `FilterBasis ℝ` of absorbent sets closed under half-sums, yet fail `Balanced ℝ`
and induce a filter for which negation is not continuous at `0`. -/
theorem exists_not_balanced_absorbent_basis :
    ∃ B : FilterBasis ℝ,
      B.sets = {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ioi (-r)} ∧
        (∀ U ∈ B.sets, Absorbent ℝ U) ∧
        (∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U) ∧
        (∀ U ∈ B.sets, ¬ Balanced ℝ U) ∧
        ¬ B.IsBalancedTVSBasis ℝ ∧
        ¬ Filter.Tendsto Neg.neg B.filter B.filter ∧
        ¬ ∃ (t : TopologicalSpace ℝ) (_ : @IsTopologicalAddGroup ℝ t _),
          @nhds ℝ t 0 = B.filter := by
  let B : FilterBasis ℝ :=
    { sets := {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ioi (-r)}
      nonempty := ⟨Set.Ioi (-1), 1, one_pos, rfl⟩
      inter_sets := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        refine ⟨Set.Ioi (-(min r₁ r₂)), ⟨min r₁ r₂, lt_min hr₁ hr₂, rfl⟩, ?_⟩
        intro x hx
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left r₁ r₂)) hx,
          lt_of_le_of_lt (neg_le_neg (min_le_right r₁ r₂)) hx⟩ }
  have habs : ∀ U ∈ B.sets, Absorbent ℝ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact absorbent_nhds_zero (Ioi_mem_nhds (neg_lt_zero.mpr hr))
  have hadd : ∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨Set.Ioi (-(r / 2)), ⟨r / 2, half_pos hr, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact show -r < x + y by linarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hnotBal : ∀ U ∈ B.sets, ¬ Balanced ℝ U := by
    rintro _ ⟨r, hr, rfl⟩ hbal
    have hmem : (2 * r : ℝ) ∈ Set.Ioi (-r) := by
      rw [Set.mem_Ioi]
      linarith
    have hneg : (-1 : ℝ) • (2 * r) ∈ Set.Ioi (-r) :=
      hbal.smul_mem (a := (-1 : ℝ)) (by simp) hmem
    rw [Set.mem_Ioi, neg_one_smul] at hneg
    linarith
  have hnotTVS : ¬ B.IsBalancedTVSBasis ℝ :=
    fun hB ↦ hnotBal _ ⟨1, one_pos, rfl⟩ (hB.balanced ⟨1, one_pos, rfl⟩)
  have hnotNeg : ¬ Filter.Tendsto Neg.neg B.filter B.filter := by
    intro hT
    have hmem : Neg.neg ⁻¹' Set.Ioi (-1 : ℝ) ∈ B.filter :=
      hT (B.mem_filter_of_mem ⟨1, one_pos, rfl⟩)
    obtain ⟨_, ⟨r, hr, rfl⟩, hsub⟩ := B.mem_filter_iff.mp hmem
    have h2 : (-2 : ℝ) ∈ Set.Ioi (-1 : ℝ) :=
      hsub (show (2 : ℝ) ∈ Set.Ioi (-r) from by rw [Set.mem_Ioi]; linarith)
    rw [Set.mem_Ioi] at h2
    linarith
  have hnotGrp : ¬ ∃ (t : TopologicalSpace ℝ) (_ : @IsTopologicalAddGroup ℝ t _),
      @nhds ℝ t 0 = B.filter := by
    rintro ⟨t, ht, hnhds⟩
    apply hnotNeg
    rw [← hnhds]
    exact (@continuous_neg ℝ t _ ht.toContinuousNeg).continuousAt.tendsto.trans (by simp)
  exact ⟨B, rfl, habs, hadd, hnotBal, hnotTVS, hnotNeg, hnotGrp⟩

/-- Sorgenfrey half-open interval witness on `ℝ`: `{Set.Ico 0 r | 0 < r}` is a `FilterBasis ℝ`
containing `0` and closed under half-sums, yet fails both `Balanced ℝ` and `Absorbent ℝ`, and
induces a filter for which negation is not continuous at `0`. -/
theorem exists_not_balanced_sorgenfrey_basis :
    ∃ B : FilterBasis ℝ,
      B.sets = {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ico 0 r} ∧
        (∀ U ∈ B.sets, (0 : ℝ) ∈ U) ∧
        (∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U) ∧
        (∀ U ∈ B.sets, ¬ Balanced ℝ U) ∧
        (∀ U ∈ B.sets, ¬ Absorbent ℝ U) ∧
        ¬ B.IsBalancedTVSBasis ℝ ∧
        ¬ Filter.Tendsto Neg.neg B.filter B.filter := by
  let B : FilterBasis ℝ :=
    { sets := {U : Set ℝ | ∃ r : ℝ, 0 < r ∧ U = Set.Ico 0 r}
      nonempty := ⟨Set.Ico 0 1, 1, one_pos, rfl⟩
      inter_sets := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        refine ⟨Set.Ico 0 (min r₁ r₂), ⟨min r₁ r₂, lt_min hr₁ hr₂, rfl⟩, ?_⟩
        intro x hx
        exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left r₁ r₂)⟩,
          ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right r₁ r₂)⟩⟩ }
  have hzero : ∀ U ∈ B.sets, (0 : ℝ) ∈ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨le_rfl, hr⟩
  have hadd : ∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨Set.Ico 0 (r / 2), ⟨r / 2, half_pos hr, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_nonneg hx.1 hy.1, by linarith [hx.2, hy.2]⟩
  have hnotBal : ∀ U ∈ B.sets, ¬ Balanced ℝ U := by
    rintro _ ⟨r, hr, rfl⟩ hbal
    have hmem : r / 2 ∈ Set.Ico 0 r := ⟨(half_pos hr).le, half_lt_self hr⟩
    have hneg : (-1 : ℝ) • (r / 2) ∈ Set.Ico 0 r :=
      hbal.smul_mem (a := (-1 : ℝ)) (by simp) hmem
    rw [neg_one_smul] at hneg
    linarith [hneg.1]
  have hnotAbs : ∀ U ∈ B.sets, ¬ Absorbent ℝ U := by
    rintro _ ⟨r, hr, rfl⟩ habs
    obtain ⟨R, hR⟩ := absorbs_iff_norm.mp (habs (-1))
    let c : ℝ := max R 1
    have hc : R ≤ ‖c‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_right R 1))]
      exact le_max_left R 1
    obtain ⟨u, hu, hcu⟩ := hR c hc rfl
    have hcu_nonneg : 0 ≤ c • u :=
      mul_nonneg (le_trans zero_le_one (le_max_right R 1)) hu.1
    linarith
  have hnotTVS : ¬ B.IsBalancedTVSBasis ℝ :=
    fun hB ↦ hnotBal _ ⟨1, one_pos, rfl⟩ (hB.balanced ⟨1, one_pos, rfl⟩)
  have hnotNeg : ¬ Filter.Tendsto Neg.neg B.filter B.filter := by
    intro hT
    have hmem : Neg.neg ⁻¹' Set.Ico (0 : ℝ) 1 ∈ B.filter :=
      hT (B.mem_filter_of_mem ⟨1, one_pos, rfl⟩)
    obtain ⟨_, ⟨r, hr, rfl⟩, hsub⟩ := B.mem_filter_iff.mp hmem
    have hpos : -(r / 2) ∈ Set.Ico (0 : ℝ) 1 :=
      hsub ⟨(half_pos hr).le, half_lt_self hr⟩
    linarith [hpos.1]
  exact ⟨B, rfl, hzero, hadd, hnotBal, hnotAbs, hnotTVS, hnotNeg⟩

/-- Sharpness witness for the `Absorbent` axiom on `ℝ`: the singleton basis `{{(0 : ℝ)}}` is a
`FilterBasis ℝ` of balanced sets closed under half-sums, yet fails `Absorbent ℝ` and its
associated `AddGroupFilterBasis` discrete topology fails `ContinuousSMul ℝ ℝ`. -/
theorem exists_not_absorbent_discrete_basis :
    ∃ B : FilterBasis ℝ,
      B.sets = {{(0 : ℝ)}} ∧
        (∀ U ∈ B.sets, Balanced ℝ U) ∧
        (∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U) ∧
        (∀ U ∈ B.sets, ¬ Absorbent ℝ U) ∧
        ¬ B.IsBalancedTVSBasis ℝ ∧
        ∃ G : AddGroupFilterBasis ℝ,
          G.sets = B.sets ∧
            @DiscreteTopology ℝ G.topology ∧
            ¬ @ContinuousSMul ℝ ℝ _ _ G.topology := by
  let B : FilterBasis ℝ :=
    { sets := {{(0 : ℝ)}}
      nonempty := ⟨{0}, rfl⟩
      inter_sets := by
        rintro _ _ rfl rfl
        exact ⟨{0}, rfl, Set.subset_inter Subset.rfl Subset.rfl⟩ }
  have hbal : ∀ U ∈ B.sets, Balanced ℝ U := by
    rintro _ rfl
    exact balanced_zero
  have hadd : ∀ U ∈ B.sets, ∃ V ∈ B.sets, V + V ⊆ U := by
    rintro _ rfl
    refine ⟨{0}, rfl, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_singleton_iff] at hx hy ⊢
    simp [hx, hy]
  have hnotAbs : ∀ U ∈ B.sets, ¬ Absorbent ℝ U := by
    rintro _ rfl habs
    obtain ⟨R, hR⟩ := absorbs_iff_norm.mp (habs 1)
    let c : ℝ := max R 1
    have hc : R ≤ ‖c‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_right R 1))]
      exact le_max_left R 1
    obtain ⟨u, hu, hcu⟩ := hR c hc rfl
    simp only [Set.mem_singleton_iff] at hu
    simp [hu] at hcu
  have hnotTVS : ¬ B.IsBalancedTVSBasis ℝ :=
    fun hB ↦ hnotAbs _ rfl (hB.absorbent rfl)
  let G : AddGroupFilterBasis ℝ := default
  have hGsets : G.sets = B.sets := rfl
  have hdisc : @DiscreteTopology ℝ G.topology := by
    let _ := G.topology
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [isOpen_iff_mem_nhds]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact G.mem_nhds_zero (show ({(0 : ℝ)} : Set ℝ) ∈ G from rfl)
  have hnotSMul : ¬ @ContinuousSMul ℝ ℝ _ _ G.topology := by
    intro hsmul
    let _ := G.topology
    have hmem : ({(0 : ℝ)} : Set ℝ) ∈ 𝓝 (0 : ℝ) :=
      G.mem_nhds_zero (show ({(0 : ℝ)} : Set ℝ) ∈ G from rfl)
    exact hnotAbs _ rfl (absorbent_nhds_zero hmem)
  exact ⟨B, rfl, hbal, hadd, hnotAbs, hnotTVS, G, hGsets, hdisc, hnotSMul⟩

/-- Sharpness witness for the half-sum axiom on `ℝ`: the singleton basis `{Set.Ioo (-1 : ℝ) 1}`
is a `FilterBasis ℝ` of balanced, absorbent sets, yet fails `∃ V ∈ B.sets, V + V ⊆ U` and
cannot be a `0`-neighborhood basis of any additive topological group topology on `ℝ`. -/
theorem exists_not_add_subset_unitBall_basis :
    ∃ B : FilterBasis ℝ,
      B.sets = {Set.Ioo (-1 : ℝ) 1} ∧
        (∀ U ∈ B.sets, Balanced ℝ U) ∧
        (∀ U ∈ B.sets, Absorbent ℝ U) ∧
        (∃ U ∈ B.sets, ¬ ∃ V ∈ B.sets, V + V ⊆ U) ∧
        ¬ B.IsBalancedTVSBasis ℝ ∧
        ¬ ∃ (t : TopologicalSpace ℝ) (_ : @IsTopologicalAddGroup ℝ t _),
          (@nhds ℝ t 0).HasBasis (· ∈ B.sets) id := by
  let B : FilterBasis ℝ :=
    { sets := {Set.Ioo (-1 : ℝ) 1}
      nonempty := ⟨Set.Ioo (-1 : ℝ) 1, rfl⟩
      inter_sets := by
        rintro _ _ rfl rfl
        exact ⟨Set.Ioo (-1 : ℝ) 1, rfl, Set.subset_inter Subset.rfl Subset.rfl⟩ }
  have hbal : ∀ U ∈ B.sets, Balanced ℝ U := by
    rintro _ rfl a ha x hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [Real.norm_eq_abs] at ha
    rw [Set.mem_Ioo, ← abs_lt] at hy ⊢
    calc
      |a • y| = |a| * |y| := by simp [smul_eq_mul, abs_mul]
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
      _ < 1 := by simpa using hy
  have habs : ∀ U ∈ B.sets, Absorbent ℝ U := by
    rintro _ rfl
    exact absorbent_nhds_zero (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hnotAdd : ¬ ∃ V ∈ B.sets, V + V ⊆ Set.Ioo (-1 : ℝ) 1 := by
    rintro ⟨V, rfl, hsub⟩
    have hmem : (3 / 4 : ℝ) + (3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
      hsub (Set.add_mem_add ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    norm_num at hmem
  have hnotTVS : ¬ B.IsBalancedTVSBasis ℝ :=
    fun hB ↦ hnotAdd (hB.exists_add_subset rfl)
  have hnotGrp : ¬ ∃ (t : TopologicalSpace ℝ) (_ : @IsTopologicalAddGroup ℝ t _),
      (@nhds ℝ t 0).HasBasis (· ∈ B.sets) id := by
    rintro ⟨t, ht, hbas⟩
    let _ := t
    have _ := ht.toContinuousAdd
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := hbas.mem_of_mem rfl
    obtain ⟨W, hW_open, hW0, hWsub⟩ := exists_open_nhds_zero_add_subset hmem
    obtain ⟨V, hV, hVW⟩ := hbas.mem_iff.mp (hW_open.mem_nhds hW0)
    exact hnotAdd ⟨V, hV, (Set.add_subset_add hVW hVW).trans hWsub⟩
  exact ⟨B, rfl, hbal, habs, ⟨Set.Ioo (-1 : ℝ) 1, rfl, hnotAdd⟩, hnotTVS, hnotGrp⟩

end Witnesses

end FilterBasis
