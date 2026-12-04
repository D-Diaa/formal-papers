/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.CoveringUniformity.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.PartitionOfUnity

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Topology.ShrinkingLemma

/-!
# Paracompact Shrinking, Partitions of Unity, Convex Gluing, and Michael Star Refinements

This module develops foundational results in general topology connecting paracompactness,
Urysohn bump separation, Lefschetz-type locally finite and double shrinking theorems, subordinate
partitions of unity, gluing of local sections of convex-valued bundles over real semimodules, and
Michael's barycentric and star refinement theorems.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and are universe-polymorphic over arbitrary topological spaces, index types, and real semimodules.

## Main definitions

* `PaperLib.Topology.Paracompact.glueLocalSections`: pointwise gluing $\sum_i \rho_i(x) s_i(x)$
  of local sections into a real semimodule along a partition of unity.
* `PaperLib.Topology.Paracompact.starOfSet`, `PaperLib.Topology.Paracompact.starOfPoint`:
  set stars and point stars with respect to an indexed family of subsets, defined via
  `PaperLib.CoveringUniformity.coverSetStar` and `PaperLib.CoveringUniformity.coverPointStar`.
* `PaperLib.Topology.Paracompact.IsBarycentricRefinement`,
  `PaperLib.Topology.Paracompact.IsStarRefinement`: barycentric and star refinement predicates
  for indexed families of sets.
* `PaperLib.Topology.Paracompact.twoIntervalCover`,
  `PaperLib.Topology.Paracompact.threeIntervalCover`,
  `PaperLib.Topology.Paracompact.fourIntervalCover`,
  `PaperLib.Topology.Paracompact.unitIntervalLinearPOU`: explicit real-interval covers and the
  linear two-element partition of unity on `[0, 1]`.

## Main results

* `PaperLib.Topology.Paracompact.exists_continuous_one_tsupport_subset_normal`,
  `PaperLib.Topology.Paracompact.exists_continuous_one_tsupport_subset_paracompact`: Urysohn
  `[0, 1]`-valued bump functions with closed support inside an open neighborhood in normal and
  paracompact Hausdorff spaces.
* `PaperLib.Topology.Paracompact.exists_locallyFinite_closedShrinking`,
  `PaperLib.Topology.Paracompact.exists_locallyFinite_isClosed_shrinking`,
  `PaperLib.Topology.Paracompact.exists_doubleShrinking_of_pointFinite`,
  `PaperLib.Topology.Paracompact.exists_locallyFinite_closedShrinking_paracompact`: locally
  finite, closed-set, double, and paracompact shrinking theorems.
* `PaperLib.Topology.Paracompact.exists_partitionOfUnity_of_locallyFinite_set`,
  `PaperLib.Topology.Paracompact.exists_partitionOfUnity_of_locallyFinite`,
  `PaperLib.Topology.Paracompact.exists_partitionOfUnity_of_paracompact`: subordinate
  `[0, 1]`-valued partitions of unity with locally finite closed supports.
* `PaperLib.Topology.Paracompact.continuous_glueLocalSections`,
  `PaperLib.Topology.Paracompact.glueLocalSections_mem_fiber`,
  `PaperLib.Topology.Paracompact.exists_globalSection_of_local_convex_of_locallyFinite`,
  `PaperLib.Topology.Paracompact.exists_globalSection_of_local_convex_of_cover`,
  `PaperLib.Topology.Paracompact.exists_globalSection_of_local_convex`: algebraic, continuity,
  convexity-preservation, and global continuous section theorems for convex-valued bundles.
* `PaperLib.Topology.Paracompact.IsStarRefinement.isBarycentricRefinement`,
  `PaperLib.Topology.Paracompact.IsBarycentricRefinement.comp_isStarRefinement`,
  `PaperLib.Topology.Paracompact.exists_barycentricRefinement_of_locallyFinite`,
  `PaperLib.Topology.Paracompact.exists_barycentricRefinement_of_paracompact`,
  `PaperLib.Topology.Paracompact.michael_barycentricStarRefinement`,
  `PaperLib.Topology.Paracompact.michael_barycentricStarRefinement_coveringUniformity`:
  indexed star/barycentric refinement calculus and Michael's barycentric and star refinement
  theorems.
* `PaperLib.Topology.Paracompact.isBarycentricRefinement_threeIntervalCover`,
  `PaperLib.Topology.Paracompact.not_isStarRefinement_threeIntervalCover`,
  `PaperLib.Topology.Paracompact.isStarRefinement_fourIntervalCover`,
  `PaperLib.Topology.Paracompact.michael_barycentricStarRefinement_empty`,
  `PaperLib.Topology.Paracompact.glueLocalSections_unitInterval_linear`: separating real-line
  witnesses, empty-space edge case, and linear gluing verification.

## References

* [R. Engelking, *General topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 5 (§5.1), ISBN 3-88538-006-4, MR1039321.
* [S. Willard, *General topology*][zbMATH02107988] (2004, reprint of 1970 ed.), Dover
  Publications, §§20, 35–36, ISBN 0-486-43479-6, Zbl 1052.54001.
* E. Michael, *A note on paracompact spaces*, Proc. Amer. Math. Soc. 4 (1953), 831–838;
  *Continuous selections. I*, Ann. of Math. 63(2) (1956), 361–382.
* S. Lefschetz, *Algebraic Topology*, Amer. Math. Soc. Colloq. Publ. 27, 1942 (point-finite
  shrinking theorem).

## Tags

paracompact space, shrinking lemma, partition of unity, convex bundle, barycentric refinement,
star refinement, Michael theorem
-/

public section

open Set Topology

namespace PaperLib.Topology.Paracompact

/-! ### Section 1: Urysohn Bump Separation in Normal and Paracompact Spaces -/

section BumpSeparation

variable {X : Type*} [TopologicalSpace X]

/-- In a normal space, for any closed subset `F` of an open set `U`, there exists a continuous
`[0, 1]`-valued bump function equal to `1` on `F` whose closed support lies inside `U`. -/
theorem exists_continuous_one_tsupport_subset_normal [NormalSpace X]
    {F U : Set X} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ f : C(X, ℝ), EqOn f 1 F ∧ tsupport f ⊆ U ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨V, hV_open, hFV, hV_cl⟩ := normal_exists_closure_subset hF hU hFU
  obtain ⟨f, hf0, hf1, hfcc⟩ := exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl hF
    (disjoint_compl_left_iff_subset.mpr hFV)
  exact ⟨f, hf1, (closure_mono (Function.support_subset_iff'.mpr hf0)).trans hV_cl, hfcc⟩

/-- In a paracompact Hausdorff space, for any closed subset `F` of an open set `U`, there
exists a continuous `[0, 1]`-valued bump function equal to `1` on `F` whose closed support
lies inside `U`. -/
theorem exists_continuous_one_tsupport_subset_paracompact [ParacompactSpace X] [T2Space X]
    {F U : Set X} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ f : C(X, ℝ), EqOn f 1 F ∧ tsupport f ⊆ U ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_one_tsupport_subset_normal hF hU hFU

end BumpSeparation

/-! ### Section 2: Locally Finite and Double Shrinking Theorems -/

section Shrinking

variable {X ι : Type*} [TopologicalSpace X]

/-- Locally finite shrinking theorem: shrinking a locally finite open cover in a normal space
yields a locally finite open cover whose closures are also locally finite and refine `U`. -/
theorem exists_locallyFinite_closedShrinking [NormalSpace X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      LocallyFinite V ∧ LocallyFinite (fun i ↦ closure (V i)) ∧
      ∀ i, closure (V i) ⊆ U i := by
  obtain ⟨V, hV_cov, hV_open, hV_cl⟩ :=
    exists_iUnion_eq_closure_subset hU_open hU_lf.point_finite hU_cov
  have hV_lf : LocallyFinite V := hU_lf.subset fun i ↦ subset_closure.trans (hV_cl i)
  exact ⟨V, hV_open, hV_cov, hV_lf, hV_lf.closure, hV_cl⟩

/-- Locally finite closed-set shrinking: every locally finite open cover in a normal space
admits a locally finite closed cover `F` with `F i ⊆ U i` for all `i`. -/
theorem exists_locallyFinite_isClosed_shrinking [NormalSpace X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : ⋃ i, U i = univ) :
    ∃ F : ι → Set X, (∀ i, IsClosed (F i)) ∧ (⋃ i, F i = univ) ∧
      LocallyFinite F ∧ ∀ i, F i ⊆ U i := by
  obtain ⟨V, _, hV_cov, _, hV_clf, hV_cl⟩ :=
    exists_locallyFinite_closedShrinking U hU_open hU_lf hU_cov
  exact ⟨fun i ↦ closure (V i), fun _ ↦ isClosed_closure,
    eq_univ_of_subset (iUnion_mono fun _ ↦ subset_closure) hV_cov, hV_clf, hV_cl⟩

/-- Double shrinking theorem: in a normal space, any point-finite open cover `U` admits two
nested open shrinkings `W` and `V` satisfying `closure (W i) ⊆ V i` and
`closure (V i) ⊆ U i` for every `i`. -/
theorem exists_doubleShrinking_of_pointFinite [NormalSpace X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_fin : ∀ x, {i | x ∈ U i}.Finite) (hU_cov : ⋃ i, U i = univ) :
    ∃ W V : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, IsOpen (V i)) ∧
      (⋃ i, W i = univ) ∧ (∀ i, closure (W i) ⊆ V i) ∧ (∀ i, closure (V i) ⊆ U i) := by
  obtain ⟨V, hV_cov, hV_open, hV_cl⟩ :=
    exists_iUnion_eq_closure_subset hU_open hU_fin hU_cov
  have hV_fin : ∀ x, {i | x ∈ V i}.Finite := fun x ↦
    (hU_fin x).subset fun i hi ↦ hV_cl i (subset_closure hi)
  obtain ⟨W, hW_cov, hW_open, hW_cl⟩ :=
    exists_iUnion_eq_closure_subset hV_open hV_fin hV_cov
  exact ⟨W, V, hW_open, hV_open, hW_cov, hW_cl, hV_cl⟩

/-- In a paracompact Hausdorff space, every open cover admits a locally finite open shrinking
whose closures refine the original cover. -/
theorem exists_locallyFinite_closedShrinking_paracompact [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧
      LocallyFinite V ∧ LocallyFinite (fun i ↦ closure (V i)) ∧
      ∀ i, closure (V i) ⊆ U i := by
  obtain ⟨U', hU'_open, hU'_cov, hU'_lf, hU'_sub⟩ := precise_refinement U hU_open hU_cov
  obtain ⟨V, hV_open, hV_cov, hV_lf, hV_clf, hV_cl⟩ :=
    exists_locallyFinite_closedShrinking U' hU'_open hU'_lf hU'_cov
  exact ⟨V, hV_open, hV_cov, hV_lf, hV_clf, fun i ↦ (hV_cl i).trans (hU'_sub i)⟩

end Shrinking

/-! ### Section 3: Partitions of Unity and Gluing of Convex-Valued Bundle Sections -/

section PartitionOfUnityAndGluing

variable {X ι E : Type*} [TopologicalSpace X]

/-- Existence of a subordinate partition of unity for a locally finite open cover of a closed
subset `s` in a normal space, with `[0, 1]`-valued functions and locally finite closed
supports. -/
theorem exists_partitionOfUnity_of_locallyFinite_set [NormalSpace X]
    {s : Set X} (hs : IsClosed s) (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : s ⊆ ⋃ i, U i) :
    ∃ ρ : PartitionOfUnity ι X s, ρ.IsSubordinate U ∧
      (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧ LocallyFinite (fun i ↦ tsupport (ρ i)) := by
  obtain ⟨ρ, hsub⟩ :=
    PartitionOfUnity.exists_isSubordinate_of_locallyFinite hs U hU_open hU_lf hU_cov
  exact ⟨ρ, hsub, fun i x ↦ ⟨ρ.nonneg i x, ρ.le_one i x⟩, ρ.locallyFinite_tsupport⟩

/-- Existence of a strictly subordinate partition of unity for a locally finite open cover
in a normal space, with `[0, 1]`-valued functions and locally finite closed supports. -/
theorem exists_partitionOfUnity_of_locallyFinite [NormalSpace X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : ⋃ i, U i = univ) :
    ∃ ρ : PartitionOfUnity ι X univ, ρ.IsSubordinate U ∧
      (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧ LocallyFinite (fun i ↦ tsupport (ρ i)) :=
  exists_partitionOfUnity_of_locallyFinite_set isClosed_univ U hU_open hU_lf hU_cov.ge

/-- Existence of a strictly subordinate partition of unity for an arbitrary open cover in a
paracompact Hausdorff space, with `[0, 1]`-valued functions and locally finite closed
supports. -/
theorem exists_partitionOfUnity_of_paracompact [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ) :
    ∃ ρ : PartitionOfUnity ι X univ, ρ.IsSubordinate U ∧
      (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧ LocallyFinite (fun i ↦ tsupport (ρ i)) := by
  obtain ⟨ρ, hsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cov.ge
  exact ⟨ρ, hsub, fun i x ↦ ⟨ρ.nonneg i x, ρ.le_one i x⟩, ρ.locallyFinite_tsupport⟩

/-- Glue a family of local sections `s : ι → X → E` using a partition of unity `ρ`. -/
noncomputable def glueLocalSections [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (s : ι → X → E) (x : X) : E :=
  ∑ᶠ i, ρ i x • s i x

/-- Definitional expansion of `PaperLib.Topology.Paracompact.glueLocalSections`. -/
theorem glueLocalSections_def [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (s : ι → X → E) (x : X) :
    glueLocalSections ρ s x = ∑ᶠ i, ρ i x • s i x := by
  rfl

/-- At each point `x`, `glueLocalSections ρ s x` equals the finite sum over the finite
support `ρ.finsupport x`. -/
theorem glueLocalSections_eq_sum_finsupport [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (s : ι → X → E) (x : X) :
    glueLocalSections ρ s x = ∑ i ∈ ρ.finsupport x, ρ i x • s i x :=
  (ρ.sum_finsupport_smul_eq_finsum s).symm

/-- At each point `x`, `glueLocalSections ρ s x` equals the finite sum over any `Finset`
containing `ρ.finsupport x`. -/
theorem glueLocalSections_eq_sum_of_finsupport_subset [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (s : ι → X → E) (x : X) {J : Finset ι}
    (hJ : ρ.finsupport x ⊆ J) :
    glueLocalSections ρ s x = ∑ i ∈ J, ρ i x • s i x := by
  rw [glueLocalSections_eq_sum_finsupport]
  refine Finset.sum_subset hJ fun i _ hi ↦ ?_
  have h0 : ρ i x = 0 := Classical.not_not.mp fun hne ↦ hi ((ρ.mem_finsupport x).mpr hne)
  simp [h0]

/-- Gluing the zero local sections yields zero. -/
@[simp]
theorem glueLocalSections_zero [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (x : X) :
    glueLocalSections ρ (fun _ _ ↦ (0 : E)) x = 0 := by
  simp [glueLocalSections_def]

/-- Gluing a constant family of sections equal to `c` reproduces `c`. -/
@[simp]
theorem glueLocalSections_const [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (c : E) (x : X) :
    glueLocalSections ρ (fun _ _ ↦ c) x = c := by
  rw [glueLocalSections_eq_sum_finsupport, ← Finset.sum_smul, ρ.sum_finsupport (mem_univ x),
    one_smul]

/-- Gluing distributes over pointwise addition of local sections. -/
@[simp]
theorem glueLocalSections_add [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (s₁ s₂ : ι → X → E) (x : X) :
    glueLocalSections ρ (fun i y ↦ s₁ i y + s₂ i y) x =
      glueLocalSections ρ s₁ x + glueLocalSections ρ s₂ x := by
  rw [glueLocalSections_eq_sum_finsupport, glueLocalSections_eq_sum_finsupport,
    glueLocalSections_eq_sum_finsupport, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_add]

/-- Gluing commutes with scalar multiplication by a real scalar. -/
@[simp]
theorem glueLocalSections_smul [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (a : ℝ) (s : ι → X → E) (x : X) :
    glueLocalSections ρ (fun i y ↦ a • s i y) x = a • glueLocalSections ρ s x := by
  rw [glueLocalSections_eq_sum_finsupport, glueLocalSections_eq_sum_finsupport, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm]

/-- Pointwise congruence for `glueLocalSections`: only indices with `ρ i x ≠ 0` contribute. -/
theorem glueLocalSections_congr [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) {s₁ s₂ : ι → X → E} {x : X}
    (h : ∀ i, ρ i x ≠ 0 → s₁ i x = s₂ i x) :
    glueLocalSections ρ s₁ x = glueLocalSections ρ s₂ x := by
  rw [glueLocalSections_eq_sum_finsupport, glueLocalSections_eq_sum_finsupport]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i ((ρ.mem_finsupport x).mp hi)]

/-- Continuity of the glued section when `ρ` is subordinate to an open cover `U` and each
local section `s i` is continuous on `U i`. -/
@[fun_prop]
theorem continuous_glueLocalSections [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (ρ : PartitionOfUnity ι X univ) {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hsub : ρ.IsSubordinate U) {s : ι → X → E} (hs : ∀ i, ContinuousOn (s i) (U i)) :
    Continuous (glueLocalSections ρ s) :=
  hsub.continuous_finsum_smul hU_open hs

-- Unlike Mathlib's `Convex.sum_mem`, this works over `[AddCommMonoid E]` without `AddCommGroup`.
private theorem convex_finset_sum_mem [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {w : ι → ℝ} {z : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty => simp at hw₁
  | @insert a t' ha ih =>
    rw [Finset.sum_insert ha] at hw₁ ⊢
    have hwa : 0 ≤ w a := hw₀ a (Finset.mem_insert_self a t')
    have hwt' : ∀ i ∈ t', 0 ≤ w i := fun i hi ↦ hw₀ i (Finset.mem_insert_of_mem hi)
    have hW_nonneg : 0 ≤ ∑ i ∈ t', w i := Finset.sum_nonneg hwt'
    by_cases hW : ∑ i ∈ t', w i = 0
    · have hwa1 : w a = 1 := by linarith
      have hzero : ∀ i ∈ t', w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hwt').mp hW
      have hsum0 : ∑ i ∈ t', w i • z i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
      rw [hwa1, one_smul, hsum0, add_zero]
      exact hz a (Finset.mem_insert_self a t')
    · set W : ℝ := ∑ i ∈ t', w i
      have hsub_mem : ∑ i ∈ t', (w i / W) • z i ∈ s := by
        refine ih (fun i hi ↦ div_nonneg (hwt' i hi) hW_nonneg) ?_
          (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hW]
      have hscale : W • ∑ i ∈ t', (w i / W) • z i = ∑ i ∈ t', w i • z i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hW]
      rw [← hscale]
      exact hs (hz a (Finset.mem_insert_self a t')) hsub_mem hwa hW_nonneg hw₁

/-- Convexity preservation: if `F x` is convex and every local section active at `x`
(`ρ i x ≠ 0`) takes its value in `F x`, then the glued section lies in `F x`. -/
theorem glueLocalSections_mem_fiber [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) (F : X → Set E) (s : ι → X → E) (x : X)
    (hconv : Convex ℝ (F x)) (hmem : ∀ i, ρ i x ≠ 0 → s i x ∈ F x) :
    glueLocalSections ρ s x ∈ F x := by
  rw [glueLocalSections_eq_sum_finsupport]
  exact convex_finset_sum_mem hconv (fun i _ ↦ ρ.nonneg i x) (ρ.sum_finsupport (mem_univ x))
    fun i hi ↦ hmem i ((ρ.mem_finsupport x).mp hi)

/-- Subordinate variant of convexity preservation: if `ρ` is subordinate to `U` and each
local section `s i` maps `U i` into the convex fibers `F`, then the glued section lands in
`F x` for every `x`. -/
theorem glueLocalSections_mem_fiber_of_isSubordinate [AddCommMonoid E] [Module ℝ E]
    (ρ : PartitionOfUnity ι X univ) {U : ι → Set X} (hsub : ρ.IsSubordinate U)
    (F : X → Set E) (s : ι → X → E) (x : X)
    (hconv : Convex ℝ (F x)) (hmem : ∀ i, ∀ y ∈ U i, s i y ∈ F y) :
    glueLocalSections ρ s x ∈ F x := by
  refine glueLocalSections_mem_fiber ρ F s x hconv fun i hi ↦ ?_
  exact hmem i x (hsub i (subset_tsupport (ρ i) hi))

/-- Global continuous section theorem for convex-valued bundles over a normal space with a
locally finite open cover supporting local continuous sections. -/
theorem exists_globalSection_of_local_convex_of_locallyFinite [NormalSpace X]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (F : X → Set E) (hconv : ∀ x, Convex ℝ (F x))
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : ⋃ i, U i = univ)
    (s : ι → X → E) (hs_cont : ∀ i, ContinuousOn (s i) (U i))
    (hs_mem : ∀ i, ∀ x ∈ U i, s i x ∈ F x) :
    ∃ g : X → E, Continuous g ∧ ∀ x, g x ∈ F x := by
  obtain ⟨ρ, hsub, _, _⟩ :=
    exists_partitionOfUnity_of_locallyFinite U hU_open hU_lf hU_cov
  exact ⟨glueLocalSections ρ s,
    continuous_glueLocalSections ρ hU_open hsub hs_cont,
    fun x ↦ glueLocalSections_mem_fiber_of_isSubordinate ρ hsub F s x (hconv x) hs_mem⟩

/-- Global continuous section theorem for convex-valued bundles over a paracompact Hausdorff
space given an open cover supporting local continuous sections. -/
theorem exists_globalSection_of_local_convex_of_cover [ParacompactSpace X] [T2Space X]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (F : X → Set E) (hconv : ∀ x, Convex ℝ (F x))
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ)
    (s : ι → X → E) (hs_cont : ∀ i, ContinuousOn (s i) (U i))
    (hs_mem : ∀ i, ∀ x ∈ U i, s i x ∈ F x) :
    ∃ g : X → E, Continuous g ∧ ∀ x, g x ∈ F x := by
  obtain ⟨ρ, hsub, _, _⟩ := exists_partitionOfUnity_of_paracompact U hU_open hU_cov
  exact ⟨glueLocalSections ρ s,
    continuous_glueLocalSections ρ hU_open hsub hs_cont,
    fun x ↦ glueLocalSections_mem_fiber_of_isSubordinate ρ hsub F s x (hconv x) hs_mem⟩

/-- Global continuous section theorem for convex-valued bundles over a paracompact Hausdorff
space: if every point admits an open neighborhood supporting a continuous local section into
the convex fibers `F`, then a global continuous section exists. -/
theorem exists_globalSection_of_local_convex [ParacompactSpace X] [T2Space X]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (F : X → Set E) (hconv : ∀ x, Convex ℝ (F x))
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ s : X → E, ContinuousOn s U ∧ ∀ y ∈ U, s y ∈ F y) :
    ∃ g : X → E, Continuous g ∧ ∀ x, g x ∈ F x := by
  choose U hU_open hU_mem s hs_cont hs_mem using hloc
  have hU_cov : ⋃ x, U x = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hU_mem x⟩
  exact exists_globalSection_of_local_convex_of_cover F hconv U hU_open hU_cov s hs_cont hs_mem

end PartitionOfUnityAndGluing

/-! ### Section 4: Michael's Barycentric and Star Refinement Theorem -/

section BarycentricAndStarRefinement

variable {X ι κ μ : Type*}

/-- The star of a subset `A` with respect to an indexed family of sets `𝒰`, defined via
`PaperLib.CoveringUniformity.coverSetStar` on `Set.range 𝒰`. -/
@[expose] def starOfSet (𝒰 : ι → Set X) (A : Set X) : Set X :=
  PaperLib.CoveringUniformity.coverSetStar (Set.range 𝒰) A

/-- The star of a point `x` with respect to an indexed family of sets `𝒰`, defined via
`PaperLib.CoveringUniformity.coverPointStar` on `Set.range 𝒰`. -/
@[expose] def starOfPoint (𝒰 : ι → Set X) (x : X) : Set X :=
  PaperLib.CoveringUniformity.coverPointStar (Set.range 𝒰) x

/-- Exact identification of `starOfSet 𝒰 A` with
`PaperLib.CoveringUniformity.coverSetStar (Set.range 𝒰) A`. -/
theorem starOfSet_eq_coverSetStar (𝒰 : ι → Set X) (A : Set X) :
    starOfSet 𝒰 A = PaperLib.CoveringUniformity.coverSetStar (Set.range 𝒰) A :=
  rfl

/-- Exact identification of `starOfPoint 𝒰 x` with
`PaperLib.CoveringUniformity.coverPointStar (Set.range 𝒰) x`. -/
theorem starOfPoint_eq_coverPointStar (𝒰 : ι → Set X) (x : X) :
    starOfPoint 𝒰 x = PaperLib.CoveringUniformity.coverPointStar (Set.range 𝒰) x :=
  rfl

/-- Definitional expansion of `starOfSet` as an indexed union. -/
theorem starOfSet_def (𝒰 : ι → Set X) (A : Set X) :
    starOfSet 𝒰 A = ⋃ (i : ι) (_ : (𝒰 i ∩ A).Nonempty), 𝒰 i := by
  ext x
  simp only [starOfSet_eq_coverSetStar, PaperLib.CoveringUniformity.mem_coverSetStar_iff,
    Set.mem_range, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨U, ⟨i, rfl⟩, hAU, hxU⟩
    exact ⟨i, by simpa [Set.inter_comm] using hAU, hxU⟩
  · rintro ⟨i, hUA, hxU⟩
    exact ⟨𝒰 i, ⟨i, rfl⟩, by simpa [Set.inter_comm] using hUA, hxU⟩

/-- Definitional expansion of `starOfPoint` as an indexed union. -/
theorem starOfPoint_def (𝒰 : ι → Set X) (x : X) :
    starOfPoint 𝒰 x = ⋃ (i : ι) (_ : x ∈ 𝒰 i), 𝒰 i := by
  ext y
  simp only [starOfPoint_eq_coverPointStar, PaperLib.CoveringUniformity.mem_coverPointStar_iff,
    Set.mem_range, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hxU, hyU⟩ ↦ ⟨i, hxU, hyU⟩,
    fun ⟨i, hxi, hyi⟩ ↦ ⟨𝒰 i, ⟨i, rfl⟩, hxi, hyi⟩⟩

/-- Membership characterization for `PaperLib.Topology.Paracompact.starOfSet`. -/
theorem mem_starOfSet_iff (𝒰 : ι → Set X) (A : Set X) (x : X) :
    x ∈ starOfSet 𝒰 A ↔ ∃ i : ι, (𝒰 i ∩ A).Nonempty ∧ x ∈ 𝒰 i := by
  simp [starOfSet_def]

/-- Membership characterization for `PaperLib.Topology.Paracompact.starOfPoint`. -/
theorem mem_starOfPoint_iff (𝒰 : ι → Set X) (x y : X) :
    y ∈ starOfPoint 𝒰 x ↔ ∃ i : ι, x ∈ 𝒰 i ∧ y ∈ 𝒰 i := by
  simp [starOfPoint_def]

/-- The point star `starOfPoint 𝒰 x` coincides with `starOfSet 𝒰 {x}`. -/
theorem starOfPoint_eq_starOfSet_singleton (𝒰 : ι → Set X) (x : X) :
    starOfPoint 𝒰 x = starOfSet 𝒰 {x} :=
  PaperLib.CoveringUniformity.coverPointStar_eq_coverSetStar_singleton (Set.range 𝒰) x

/-- The star of the empty set is empty. -/
@[simp]
theorem starOfSet_empty (𝒰 : ι → Set X) : starOfSet 𝒰 ∅ = ∅ :=
  PaperLib.CoveringUniformity.coverSetStar_empty_right (Set.range 𝒰)

/-- Monotonicity of `starOfSet` in the target set `A`. -/
@[gcongr]
theorem starOfSet_mono (𝒰 : ι → Set X) {A B : Set X} (hAB : A ⊆ B) :
    starOfSet 𝒰 A ⊆ starOfSet 𝒰 B :=
  PaperLib.CoveringUniformity.coverSetStar_mono_right (Set.range 𝒰) hAB

/-- `starOfSet` distributes over binary unions. -/
theorem starOfSet_union (𝒰 : ι → Set X) (A B : Set X) :
    starOfSet 𝒰 (A ∪ B) = starOfSet 𝒰 A ∪ starOfSet 𝒰 B :=
  PaperLib.CoveringUniformity.coverSetStar_union (Set.range 𝒰) A B

/-- If `A` is covered by `𝒰`, then `A ⊆ starOfSet 𝒰 A`. -/
theorem subset_starOfSet {𝒰 : ι → Set X} {A : Set X} (hcov : A ⊆ ⋃ i, 𝒰 i) :
    A ⊆ starOfSet 𝒰 A := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact (mem_starOfSet_iff 𝒰 A x).mpr ⟨i, ⟨x, hi, hx⟩, hi⟩

/-- The star of a point `x` is symmetric: `y ∈ starOfPoint 𝒰 x ↔ x ∈ starOfPoint 𝒰 y`. -/
theorem mem_starOfPoint_comm (𝒰 : ι → Set X) (x y : X) :
    y ∈ starOfPoint 𝒰 x ↔ x ∈ starOfPoint 𝒰 y :=
  PaperLib.CoveringUniformity.mem_coverPointStar_comm

/-- If `x` lies in some member of `𝒰`, then `x ∈ starOfPoint 𝒰 x`. -/
theorem mem_starOfPoint_self {𝒰 : ι → Set X} {x : X} (hx : x ∈ ⋃ i, 𝒰 i) :
    x ∈ starOfPoint 𝒰 x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (mem_starOfPoint_iff 𝒰 x x).mpr ⟨i, hi, hi⟩

/-- If `x ∈ A`, then `starOfPoint 𝒰 x ⊆ starOfSet 𝒰 A`. -/
theorem starOfPoint_subset_starOfSet (𝒰 : ι → Set X) {x : X} {A : Set X} (hx : x ∈ A) :
    starOfPoint 𝒰 x ⊆ starOfSet 𝒰 A :=
  PaperLib.CoveringUniformity.coverPointStar_subset_coverSetStar_of_mem hx

/-- The star of any set with respect to an open family is open. -/
theorem starOfSet_isOpen [TopologicalSpace X] {𝒰 : ι → Set X} (h𝒰 : ∀ i, IsOpen (𝒰 i))
    (A : Set X) : IsOpen (starOfSet 𝒰 A) := by
  rw [starOfSet_def]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ h𝒰 i

/-- The star of any point with respect to an open family is open. -/
theorem starOfPoint_isOpen [TopologicalSpace X] {𝒰 : ι → Set X} (h𝒰 : ∀ i, IsOpen (𝒰 i))
    (x : X) : IsOpen (starOfPoint 𝒰 x) := by
  rw [starOfPoint_eq_starOfSet_singleton]
  exact starOfSet_isOpen h𝒰 {x}

/-- A family `𝒱` is a *barycentric refinement* (or *point-star refinement*) of `𝒰` if
`Set.range 𝒱` is a `PaperLib.CoveringUniformity.IsBarycentricRefinement` of `Set.range 𝒰`. -/
@[expose] def IsBarycentricRefinement (𝒱 : κ → Set X) (𝒰 : ι → Set X) : Prop :=
  PaperLib.CoveringUniformity.IsBarycentricRefinement (Set.range 𝒱) (Set.range 𝒰)

/-- A family `𝒱` is a *star refinement* of `𝒰` if `Set.range 𝒱` is a
`PaperLib.CoveringUniformity.IsStarRefinement` of `Set.range 𝒰`. -/
@[expose] def IsStarRefinement (𝒱 : κ → Set X) (𝒰 : ι → Set X) : Prop :=
  PaperLib.CoveringUniformity.IsStarRefinement (Set.range 𝒱) (Set.range 𝒰)

/-- Exact identification of indexed `IsBarycentricRefinement` with
`PaperLib.CoveringUniformity.IsBarycentricRefinement`. -/
theorem isBarycentricRefinement_iff_coveringUniformity (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsBarycentricRefinement 𝒱 𝒰 ↔
      PaperLib.CoveringUniformity.IsBarycentricRefinement (Set.range 𝒱) (Set.range 𝒰) :=
  Iff.rfl

/-- Exact identification of indexed `IsStarRefinement` with
`PaperLib.CoveringUniformity.IsStarRefinement`. -/
theorem isStarRefinement_iff_coveringUniformity (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsStarRefinement 𝒱 𝒰 ↔
      PaperLib.CoveringUniformity.IsStarRefinement (Set.range 𝒱) (Set.range 𝒰) :=
  Iff.rfl

/-- Characterization of `IsBarycentricRefinement` in terms of indexed point stars. -/
theorem isBarycentricRefinement_iff (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsBarycentricRefinement 𝒱 𝒰 ↔ ∀ x : X, ∃ i : ι, starOfPoint 𝒱 x ⊆ 𝒰 i := by
  simp only [isBarycentricRefinement_iff_coveringUniformity,
    PaperLib.CoveringUniformity.isBarycentricRefinement_iff, Set.mem_range, exists_exists_eq_and,
    starOfPoint_eq_coverPointStar]

/-- Propositional equality characterization of `IsBarycentricRefinement`. -/
theorem isBarycentricRefinement_def (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsBarycentricRefinement 𝒱 𝒰 = (∀ x : X, ∃ i : ι, starOfPoint 𝒱 x ⊆ 𝒰 i) :=
  propext (isBarycentricRefinement_iff 𝒱 𝒰)

/-- Characterization of `IsStarRefinement` in terms of indexed set stars. -/
theorem isStarRefinement_iff (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsStarRefinement 𝒱 𝒰 ↔ ∀ k : κ, ∃ i : ι, starOfSet 𝒱 (𝒱 k) ⊆ 𝒰 i := by
  simp only [isStarRefinement_iff_coveringUniformity,
    PaperLib.CoveringUniformity.isStarRefinement_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, exists_exists_eq_and, starOfSet_eq_coverSetStar]

/-- Propositional equality characterization of `IsStarRefinement`. -/
theorem isStarRefinement_def (𝒱 : κ → Set X) (𝒰 : ι → Set X) :
    IsStarRefinement 𝒱 𝒰 = (∀ k : κ, ∃ i : ι, starOfSet 𝒱 (𝒱 k) ⊆ 𝒰 i) :=
  propext (isStarRefinement_iff 𝒱 𝒰)

/-- Barycentric refinement is monotone in the coarsening direction: if `𝒱` barycentrically
refines `𝒰` and `𝒰` refines `𝒲`, then `𝒱` barycentrically refines `𝒲`. -/
theorem IsBarycentricRefinement.mono {𝒱 : κ → Set X} {𝒰 : ι → Set X} {𝒲 : μ → Set X}
    (h : IsBarycentricRefinement 𝒱 𝒰) (hUW : ∀ i, ∃ m, 𝒰 i ⊆ 𝒲 m) :
    IsBarycentricRefinement 𝒱 𝒲 := by
  have href : _root_.Topology.IsRefinement (Set.range 𝒰) (Set.range 𝒲) := by
    rw [_root_.Topology.isRefinement_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hUW i
    exact ⟨𝒲 m, ⟨m, rfl⟩, hm⟩
  exact PaperLib.CoveringUniformity.IsBarycentricRefinement.trans_isRefinement h href

/-- Star refinement is monotone in the coarsening direction: if `𝒱` star-refines `𝒰` and `𝒰`
refines `𝒲`, then `𝒱` star-refines `𝒲`. -/
theorem IsStarRefinement.mono {𝒱 : κ → Set X} {𝒰 : ι → Set X} {𝒲 : μ → Set X}
    (h : IsStarRefinement 𝒱 𝒰) (hUW : ∀ i, ∃ m, 𝒰 i ⊆ 𝒲 m) :
    IsStarRefinement 𝒱 𝒲 := by
  have href : _root_.Topology.IsRefinement (Set.range 𝒰) (Set.range 𝒲) := by
    rw [_root_.Topology.isRefinement_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hUW i
    exact ⟨𝒲 m, ⟨m, rfl⟩, hm⟩
  exact PaperLib.CoveringUniformity.IsStarRefinement.trans_isRefinement h href

/-- If `𝒱` is a barycentric refinement of `𝒰`, then every nonempty member `𝒱 k` is contained
in some member of `𝒰`. -/
theorem IsBarycentricRefinement.exists_subset {𝒱 : κ → Set X} {𝒰 : ι → Set X}
    (h : IsBarycentricRefinement 𝒱 𝒰) {k : κ} (hk : (𝒱 k).Nonempty) :
    ∃ i : ι, 𝒱 k ⊆ 𝒰 i := by
  obtain ⟨U, ⟨i, rfl⟩, hsub⟩ :=
    PaperLib.CoveringUniformity.IsBarycentricRefinement.exists_subset_of_nonempty h ⟨k, rfl⟩ hk
  exact ⟨i, hsub⟩

/-- Every star refinement is a refinement: each `𝒱 k` is contained in some `𝒰 i`. -/
theorem IsStarRefinement.exists_subset {𝒱 : κ → Set X} {𝒰 : ι → Set X}
    (h : IsStarRefinement 𝒱 𝒰) (k : κ) :
    ∃ i : ι, 𝒱 k ⊆ 𝒰 i := by
  obtain ⟨U, ⟨i, rfl⟩, hsub⟩ :=
    (_root_.Topology.isRefinement_iff.mp
      (PaperLib.CoveringUniformity.IsStarRefinement.isRefinement h)) (𝒱 k) ⟨k, rfl⟩
  exact ⟨i, hsub⟩

/-- Transitivity of barycentric refinements when the finest family covers `X`. -/
theorem IsBarycentricRefinement.trans {𝒲 : μ → Set X} {𝒱 : κ → Set X} {𝒰 : ι → Set X}
    (hWV : IsBarycentricRefinement 𝒲 𝒱) (hVU : IsBarycentricRefinement 𝒱 𝒰)
    (hcov : ⋃ m, 𝒲 m = univ) :
    IsBarycentricRefinement 𝒲 𝒰 := by
  rw [isBarycentricRefinement_iff] at hWV hVU ⊢
  intro x
  obtain ⟨k, hk⟩ := hWV x
  obtain ⟨i, hi⟩ := hVU x
  have hxW : x ∈ starOfPoint 𝒲 x := mem_starOfPoint_self (by rw [hcov]; exact mem_univ x)
  have hxV : x ∈ 𝒱 k := hk hxW
  refine ⟨i, fun y hy ↦ hi ?_⟩
  exact (mem_starOfPoint_iff 𝒱 x y).mpr ⟨k, hxV, hk hy⟩

/-- Transitivity of star refinements. -/
theorem IsStarRefinement.trans {𝒲 : μ → Set X} {𝒱 : κ → Set X} {𝒰 : ι → Set X}
    (hWV : IsStarRefinement 𝒲 𝒱) (hVU : IsStarRefinement 𝒱 𝒰) :
    IsStarRefinement 𝒲 𝒰 :=
  PaperLib.CoveringUniformity.IsStarRefinement.trans_isRefinement hWV
    (PaperLib.CoveringUniformity.IsStarRefinement.isRefinement hVU)

/-- Every covering star refinement is in particular a barycentric refinement. -/
theorem IsStarRefinement.isBarycentricRefinement {𝒱 : κ → Set X} {𝒰 : ι → Set X}
    (h : IsStarRefinement 𝒱 𝒰) (hcov : ⋃ k, 𝒱 k = univ) :
    IsBarycentricRefinement 𝒱 𝒰 :=
  PaperLib.CoveringUniformity.IsStarRefinement.isBarycentricRefinement h
    (_root_.Topology.isUnrestrictedCover_iff.mpr (by rw [Set.sUnion_range, hcov]))

/-- Composition of two barycentric refinements yields a star refinement whenever every member
of the finest family is nonempty. -/
theorem IsBarycentricRefinement.comp_isStarRefinement {𝒲 : μ → Set X} {𝒱 : κ → Set X}
    {𝒰 : ι → Set X} (hWV : IsBarycentricRefinement 𝒲 𝒱) (hVU : IsBarycentricRefinement 𝒱 𝒰)
    (hne : ∀ m, (𝒲 m).Nonempty) :
    IsStarRefinement 𝒲 𝒰 :=
  PaperLib.CoveringUniformity.IsBarycentricRefinement.isStarRefinement_of_forall_nonempty hWV hVU
    (by rintro _ ⟨m, rfl⟩; exact hne m)

/-- Composition of two barycentric refinements yields a star refinement without nonemptiness
assumptions on `𝒲`, provided the target index type `ι` is nonempty. -/
theorem IsBarycentricRefinement.comp_isStarRefinement_of_nonempty {𝒲 : μ → Set X}
    {𝒱 : κ → Set X} {𝒰 : ι → Set X} [Nonempty ι]
    (hWV : IsBarycentricRefinement 𝒲 𝒱) (hVU : IsBarycentricRefinement 𝒱 𝒰) :
    IsStarRefinement 𝒲 𝒰 :=
  PaperLib.CoveringUniformity.IsBarycentricRefinement.isStarRefinement_of_right_nonempty hWV hVU
    ⟨𝒰 (Classical.arbitrary ι), Set.mem_range_self _⟩

/-- In a normal space, every locally finite open cover `U` admits an open barycentric
refinement `W` indexed by `X` with `x ∈ W x` for every `x : X`. -/
theorem exists_barycentricRefinement_of_locallyFinite [TopologicalSpace X] [NormalSpace X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U) (hU_cov : ⋃ i, U i = univ) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (⋃ x, W x = univ) ∧ IsBarycentricRefinement W U := by
  obtain ⟨F, hF_closed, hF_cov, hF_lf, hF_sub⟩ :=
    exists_locallyFinite_isClosed_shrinking U hU_open hU_lf hU_cov
  let W : X → Set X := fun x ↦
    (⋂ (i : ι) (_ : x ∈ F i), U i) ∩ (⋃ (j : ι) (_ : x ∉ F j), F j)ᶜ
  have hW_open : ∀ x, IsOpen (W x) := fun x ↦ by
    have hopen1 : IsOpen (⋂ (i : ι) (_ : x ∈ F i), U i) :=
      (hF_lf.point_finite x).isOpen_biInter fun i _ ↦ hU_open i
    have hclosed_union : IsClosed (⋃ (j : ι) (_ : x ∉ F j), F j) := by
      have heq : (⋃ (j : ι) (_ : x ∉ F j), F j) = ⋃ j : {j : ι // x ∉ F j}, F j.1 := by
        ext z; simp
      rw [heq]
      exact (hF_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hF_closed j.1
    exact hopen1.inter hclosed_union.isOpen_compl
  have hW_mem : ∀ x, x ∈ W x := fun x ↦ by
    refine ⟨mem_iInter₂.mpr fun i hi ↦ hF_sub i hi, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj hxj ↦ hj hxj
  refine ⟨W, hW_open, hW_mem, eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hW_mem x⟩, ?_⟩
  rw [isBarycentricRefinement_iff]
  intro y
  have hy : y ∈ ⋃ i, F i := hF_cov ▸ mem_univ y
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
  refine ⟨i, fun z hz ↦ ?_⟩
  rcases (mem_starOfPoint_iff W y z).mp hz with ⟨x, hyWx, hzWx⟩
  have hxi : x ∈ F i := by
    by_contra hxi
    exact hyWx.2 (mem_iUnion₂.mpr ⟨i, hxi, hyi⟩)
  exact (mem_iInter₂.mp hzWx.1) i hxi

/-- In a paracompact Hausdorff space, every open cover `U` admits an open barycentric
refinement `W` indexed by `X` with `x ∈ W x` for every `x : X`. -/
theorem exists_barycentricRefinement_of_paracompact [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (⋃ x, W x = univ) ∧ IsBarycentricRefinement W U := by
  obtain ⟨U', hU'_open, hU'_cov, hU'_lf, hU'_sub⟩ := precise_refinement U hU_open hU_cov
  obtain ⟨W, hW_open, hW_mem, hW_cov, hW_bary⟩ :=
    exists_barycentricRefinement_of_locallyFinite U' hU'_open hU'_lf hU'_cov
  exact ⟨W, hW_open, hW_mem, hW_cov, hW_bary.mono fun i ↦ ⟨i, hU'_sub i⟩⟩

/-- Michael's barycentric and star refinement theorem: in a paracompact Hausdorff space,
every open cover admits an open refinement indexed by `X` that is simultaneously a
barycentric refinement and a star refinement (holding uniformly even when `X` is empty). -/
theorem michael_barycentricStarRefinement [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (⋃ x, W x = univ) ∧ (∀ x, ∃ i, W x ⊆ U i) ∧
      IsBarycentricRefinement W U ∧ IsStarRefinement W U := by
  obtain ⟨V, hV_open, _, hV_cov, hV_bary⟩ :=
    exists_barycentricRefinement_of_paracompact U hU_open hU_cov
  obtain ⟨W, hW_open, hW_mem, hW_cov, hW_bary⟩ :=
    exists_barycentricRefinement_of_paracompact V hV_open hV_cov
  have hW_star : IsStarRefinement W U :=
    hW_bary.comp_isStarRefinement hV_bary fun x ↦ ⟨x, hW_mem x⟩
  have hW_baryU : IsBarycentricRefinement W U :=
    hW_star.isBarycentricRefinement hW_cov
  exact ⟨W, hW_open, hW_mem, hW_cov, fun x ↦ hW_star.exists_subset x, hW_baryU, hW_star⟩

/-- Canonical `PaperLib.CoveringUniformity` formulation of Michael's barycentric and star
refinement theorem: in a paracompact Hausdorff space, every open cover `U` admits a point-centered
open cover `W : X → Set X` whose range is simultaneously a
`PaperLib.CoveringUniformity.IsBarycentricRefinement` and a
`PaperLib.CoveringUniformity.IsStarRefinement` of `Set.range U`. -/
theorem michael_barycentricStarRefinement_coveringUniformity [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X]
    (U : ι → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ⋃ i, U i = univ) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (⋃ x, W x = univ) ∧ _root_.Topology.IsRefinement (Set.range W) (Set.range U) ∧
      PaperLib.CoveringUniformity.IsBarycentricRefinement (Set.range W) (Set.range U) ∧
      PaperLib.CoveringUniformity.IsStarRefinement (Set.range W) (Set.range U) := by
  obtain ⟨W, hW_open, hW_mem, hW_cov, _, hW_bary, hW_star⟩ :=
    michael_barycentricStarRefinement U hU_open hU_cov
  exact ⟨W, hW_open, hW_mem, hW_cov,
    PaperLib.CoveringUniformity.IsStarRefinement.isRefinement hW_star,
    (isBarycentricRefinement_iff_coveringUniformity W U).mp hW_bary,
    (isStarRefinement_iff_coveringUniformity W U).mp hW_star⟩

end BarycentricAndStarRefinement

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Two-interval open cover `{(-∞, 2), (0, ∞)}` of `ℝ`. -/
@[expose] def twoIntervalCover : Fin 2 → Set ℝ :=
  fun i ↦ if i = 0 then Iio (2 : ℝ) else Ioi (0 : ℝ)

/-- Three-interval open cover `{(-∞, 1), (0, 2), (1, ∞)}` of `ℝ`, which is a barycentric
refinement but not a star refinement of `twoIntervalCover`. -/
@[expose] def threeIntervalCover : Fin 3 → Set ℝ :=
  fun i ↦ if i = 0 then Iio (1 : ℝ) else if i = 1 then Ioo (0 : ℝ) 2 else Ioi (1 : ℝ)

/-- Four-interval open cover `{(-∞, 1/2), (0, 1), (1/2, 2), (3/2, ∞)}` of `ℝ`, which is a
star refinement of `twoIntervalCover`. -/
@[expose] noncomputable def fourIntervalCover : Fin 4 → Set ℝ :=
  fun i ↦
    if i = 0 then Iio (1 / 2 : ℝ)
    else if i = 1 then Ioo (0 : ℝ) 1
    else if i = 2 then Ioo (1 / 2 : ℝ) 2
    else Ioi (3 / 2 : ℝ)

/-- `twoIntervalCover` is an open cover of `ℝ`. -/
theorem twoIntervalCover_isOpen_cover :
    (∀ i, IsOpen (twoIntervalCover i)) ∧ ⋃ i, twoIntervalCover i = univ := by
  refine ⟨fun i ↦ ?_, eq_univ_of_forall fun x ↦ ?_⟩
  · fin_cases i <;> simp [twoIntervalCover, isOpen_Iio, isOpen_Ioi]
  · by_cases hx : x < 2
    · exact mem_iUnion.mpr ⟨0, by simp [twoIntervalCover, hx]⟩
    · exact mem_iUnion.mpr ⟨1, by simp only [twoIntervalCover, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte, mem_Ioi]; linarith⟩

/-- Concrete evaluation of `starOfPoint` at an overlap point: the star of `1` with respect
to `twoIntervalCover` is all of `ℝ`. -/
theorem starOfPoint_twoIntervalCover_one :
    starOfPoint twoIntervalCover (1 : ℝ) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [mem_starOfPoint_iff]
  by_cases hx : x < 2
  · exact ⟨0, by simp [twoIntervalCover], by simp [twoIntervalCover, hx]⟩
  · refine ⟨1, by simp [twoIntervalCover], ?_⟩
    change (0 : ℝ) < x
    linarith

/-- Concrete evaluation of `starOfPoint` at a non-overlap point: the star of `3` with respect
to `twoIntervalCover` is `(0, ∞)`. -/
theorem starOfPoint_twoIntervalCover_three :
    starOfPoint twoIntervalCover (3 : ℝ) = Ioi (0 : ℝ) := by
  ext x
  rw [mem_starOfPoint_iff]
  constructor
  · rintro ⟨i, h3, hx⟩
    fin_cases i
    · change (3 : ℝ) < 2 at h3
      linarith
    · exact hx
  · exact fun hx ↦ ⟨1, by simp [twoIntervalCover], hx⟩

/-- Concrete evaluation of `starOfSet`: the star of `[0, 2]` with respect to
`twoIntervalCover` is all of `ℝ`. -/
theorem starOfSet_twoIntervalCover_Icc :
    starOfSet twoIntervalCover (Icc (0 : ℝ) 2) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [mem_starOfSet_iff]
  by_cases hx : x < 2
  · exact ⟨0, ⟨1, by simp [twoIntervalCover], by norm_num⟩, by simp [twoIntervalCover, hx]⟩
  · refine ⟨1, ⟨1, by simp [twoIntervalCover], by norm_num⟩, ?_⟩
    change (0 : ℝ) < x
    linarith

/-- Negative sharpness witness: `twoIntervalCover` is not a barycentric refinement of itself. -/
theorem not_isBarycentricRefinement_twoIntervalCover_self :
    ¬ IsBarycentricRefinement twoIntervalCover twoIntervalCover := by
  intro h
  rw [isBarycentricRefinement_iff] at h
  obtain ⟨i, hi⟩ := h 1
  rw [starOfPoint_twoIntervalCover_one] at hi
  fin_cases i
  · have h3 : (3 : ℝ) < 2 := hi (mem_univ 3)
    linarith
  · have h0 : (0 : ℝ) < 0 := hi (mem_univ 0)
    linarith

/-- Negative sharpness witness: `twoIntervalCover` is not a star refinement of itself. -/
theorem not_isStarRefinement_twoIntervalCover_self :
    ¬ IsStarRefinement twoIntervalCover twoIntervalCover := fun h ↦
  not_isBarycentricRefinement_twoIntervalCover_self
    (h.isBarycentricRefinement twoIntervalCover_isOpen_cover.2)

/-- Positive witness: `threeIntervalCover` is an open barycentric refinement of
`twoIntervalCover`. -/
theorem isBarycentricRefinement_threeIntervalCover :
    (∀ i, IsOpen (threeIntervalCover i)) ∧ (⋃ i, threeIntervalCover i = univ) ∧
      IsBarycentricRefinement threeIntervalCover twoIntervalCover := by
  refine ⟨fun i ↦ ?_, eq_univ_of_forall fun x ↦ ?_, ?_⟩
  · fin_cases i <;> simp [threeIntervalCover, isOpen_Iio, isOpen_Ioo, isOpen_Ioi]
  · by_cases h1 : x < 1
    · exact mem_iUnion.mpr ⟨0, h1⟩
    · by_cases h2 : x < 2
      · exact mem_iUnion.mpr ⟨1, ⟨by linarith, h2⟩⟩
      · exact mem_iUnion.mpr ⟨2, by change (1 : ℝ) < x; linarith⟩
  · rw [isBarycentricRefinement_iff]
    intro x
    by_cases hx : x ≤ 1
    · refine ⟨0, fun y hy ↦ ?_⟩
      rcases (mem_starOfPoint_iff threeIntervalCover x y).mp hy with ⟨j, hxj, hyj⟩
      fin_cases j
      · change y < 1 at hyj; change y < 2; linarith
      · exact hyj.2
      · change 1 < x at hxj; linarith
    · refine ⟨1, fun y hy ↦ ?_⟩
      rcases (mem_starOfPoint_iff threeIntervalCover x y).mp hy with ⟨j, hxj, hyj⟩
      fin_cases j
      · change x < 1 at hxj; linarith
      · exact hyj.1
      · change 1 < y at hyj; change 0 < y; linarith

/-- Negative sharpness witness separating barycentric refinement from star refinement:
`threeIntervalCover` is a barycentric refinement of `twoIntervalCover`, yet not a star
refinement of `twoIntervalCover`. -/
theorem not_isStarRefinement_threeIntervalCover :
    ¬ IsStarRefinement threeIntervalCover twoIntervalCover := by
  intro h
  rw [isStarRefinement_iff] at h
  obtain ⟨i, hi⟩ := h 1
  have hneg : (-1 : ℝ) ∈ starOfSet threeIntervalCover (threeIntervalCover 1) := by
    rw [mem_starOfSet_iff]
    refine ⟨0, ⟨1 / 2, ?_, ?_⟩, ?_⟩
    · change (1 / 2 : ℝ) < 1; norm_num
    · change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2; norm_num
    · change (-1 : ℝ) < 1; norm_num
  have hpos : (3 : ℝ) ∈ starOfSet threeIntervalCover (threeIntervalCover 1) := by
    rw [mem_starOfSet_iff]
    refine ⟨2, ⟨3 / 2, ?_, ?_⟩, ?_⟩
    · change (1 : ℝ) < 3 / 2; norm_num
    · change (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2; norm_num
    · change (1 : ℝ) < 3; norm_num
  fin_cases i
  · have h3 : (3 : ℝ) < 2 := hi hpos
    linarith
  · have h1 : (0 : ℝ) < -1 := hi hneg
    linarith

/-- Positive witness: `fourIntervalCover` is an open star refinement (and hence also a
barycentric refinement) of `twoIntervalCover`. -/
theorem isStarRefinement_fourIntervalCover :
    (∀ i, IsOpen (fourIntervalCover i)) ∧ (⋃ i, fourIntervalCover i = univ) ∧
      IsStarRefinement fourIntervalCover twoIntervalCover ∧
      IsBarycentricRefinement fourIntervalCover twoIntervalCover := by
  have hopen : ∀ i, IsOpen (fourIntervalCover i) := fun i ↦ by
    fin_cases i <;> simp [fourIntervalCover, isOpen_Iio, isOpen_Ioo, isOpen_Ioi]
  have hcov : ⋃ i, fourIntervalCover i = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases h1 : x < 1 / 2
    · exact mem_iUnion.mpr ⟨0, h1⟩
    · by_cases h2 : x < 1
      · exact mem_iUnion.mpr ⟨1, ⟨by linarith, h2⟩⟩
      · by_cases h3 : x < 2
        · exact mem_iUnion.mpr ⟨2, ⟨by linarith, h3⟩⟩
        · exact mem_iUnion.mpr ⟨3, by change (3 / 2 : ℝ) < x; linarith⟩
  have hstar : IsStarRefinement fourIntervalCover twoIntervalCover := by
    rw [isStarRefinement_iff]
    intro k
    fin_cases k
    · refine ⟨0, fun z hz ↦ ?_⟩
      rcases (mem_starOfSet_iff fourIntervalCover (fourIntervalCover 0) z).mp hz with
        ⟨j, ⟨y, hyj, hy0⟩, hzj⟩
      fin_cases j <;>
        simp [fourIntervalCover, twoIntervalCover, mem_Iio, mem_Ioo, mem_Ioi] at hy0 hyj hzj ⊢ <;>
        linarith
    · refine ⟨0, fun z hz ↦ ?_⟩
      rcases (mem_starOfSet_iff fourIntervalCover (fourIntervalCover 1) z).mp hz with
        ⟨j, ⟨y, hyj, hy1⟩, hzj⟩
      fin_cases j <;>
        simp [fourIntervalCover, twoIntervalCover, mem_Iio, mem_Ioo, mem_Ioi] at hy1 hyj hzj ⊢ <;>
        linarith
    · refine ⟨1, fun z hz ↦ ?_⟩
      rcases (mem_starOfSet_iff fourIntervalCover (fourIntervalCover 2) z).mp hz with
        ⟨j, ⟨y, hyj, hy2⟩, hzj⟩
      fin_cases j <;>
        simp [fourIntervalCover, twoIntervalCover, mem_Iio, mem_Ioo, mem_Ioi] at hy2 hyj hzj ⊢ <;>
        linarith
    · refine ⟨1, fun z hz ↦ ?_⟩
      rcases (mem_starOfSet_iff fourIntervalCover (fourIntervalCover 3) z).mp hz with
        ⟨j, ⟨y, hyj, hy3⟩, hzj⟩
      fin_cases j <;>
        simp [fourIntervalCover, twoIntervalCover, mem_Iio, mem_Ioo, mem_Ioi] at hy3 hyj hzj ⊢ <;>
        linarith
  exact ⟨hopen, hcov, hstar, hstar.isBarycentricRefinement hcov⟩

/-- Empty-space edge-case witness for `michael_barycentricStarRefinement` with an empty
cover index type. -/
theorem michael_barycentricStarRefinement_empty :
    ∃ W : Empty → Set Empty, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (⋃ x, W x = univ) ∧ (∀ x, ∃ i : Empty, W x ⊆ Empty.elim i) ∧
      IsBarycentricRefinement W (Empty.elim : Empty → Set Empty) ∧
      IsStarRefinement W (Empty.elim : Empty → Set Empty) :=
  michael_barycentricStarRefinement (Empty.elim : Empty → Set Empty)
    (fun i ↦ i.elim) (eq_univ_of_forall fun x ↦ x.elim)

/-- Explicit two-element partition of unity on `[0, 1]`, sending `t` to `1 - t` at index `0`
and to `t` at index `1`. -/
@[expose] noncomputable def unitIntervalLinearPOU :
    PartitionOfUnity (Fin 2) (Icc (0 : ℝ) 1) univ where
  toFun := fun i ↦
    if i = 0 then
      ⟨fun t : Icc (0 : ℝ) 1 ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtype_val⟩
    else
      ⟨fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ), continuous_subtype_val⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := fun i t ↦ by
    fin_cases i
    · change 0 ≤ 1 - (t : ℝ)
      linarith [t.2.2]
    · change 0 ≤ (t : ℝ)
      exact t.2.1
  sum_eq_one' := fun t _ ↦ by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    change (1 - (t : ℝ)) + (t : ℝ) = 1
    ring
  sum_le_one' := fun t ↦ by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    change (1 - (t : ℝ)) + (t : ℝ) ≤ 1
    linarith

/-- Non-vacuity witness for `glueLocalSections` and `glueLocalSections_mem_fiber`: gluing two
constant sections `a` and `b` over `[0, 1]` via `unitIntervalLinearPOU` produces the convex
combination `(1 - t) * a + t * b`, which lies in the convex interval `[a, b]` whenever
`a ≤ b`. -/
theorem glueLocalSections_unitInterval_linear (a b : ℝ) (hab : a ≤ b) (t : Icc (0 : ℝ) 1) :
    glueLocalSections unitIntervalLinearPOU (fun i _ ↦ if i = 0 then a else b) t =
      (1 - (t : ℝ)) * a + (t : ℝ) * b ∧
    glueLocalSections unitIntervalLinearPOU (fun i _ ↦ if i = 0 then a else b) t ∈ Icc a b := by
  have heq :
      glueLocalSections unitIntervalLinearPOU (fun i _ ↦ if i = 0 then a else b) t =
        (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    rw [glueLocalSections_def, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    rfl
  refine ⟨heq, ?_⟩
  refine glueLocalSections_mem_fiber unitIntervalLinearPOU (fun _ ↦ Icc a b)
    (fun i _ ↦ if i = 0 then a else b) t (convex_Icc a b) fun i _ ↦ ?_
  fin_cases i
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩

end Witnesses

end PaperLib.Topology.Paracompact

end
