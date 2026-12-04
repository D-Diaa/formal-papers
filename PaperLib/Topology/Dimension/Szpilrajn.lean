/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Dimension.TotallyNormal

import Mathlib.Topology.MetricSpace.Snowflaking
import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.ZeroDimensional
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Addition Theorem, Inductive-to-Covering Inequality, and the Szpilrajn–Marczewski Theorem

Dimension theory for second-countable totally normal spaces and metric spaces with vanishing
Hausdorff measure, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. **Addition theorem**: if a second-countable totally normal space `X = Z ∪ B` decomposes into a
   zero-dimensional set `Z` and a set `B` with `HasCoveringDimLT B n`, then
   `HasCoveringDimLT X (n + 1)`.
2. **Inductive-to-covering dimension inequality**: `coveringDim X ≤ smallInductiveDimension X` on
   every second-countable totally normal space `X`.
3. **Szpilrajn–Marczewski theorem**: on any metric space `X`, `μH[(m : ℝ)] (Set.univ : Set X) = 0`
   implies `HasSmallInductiveDimensionLT X m` and `HasCoveringDimLT X m`, yielding the integer
   comparison bounds between `coveringDim E` and `dimH E` for every metric subset `E ⊆ X`.
4. **Sharpness and separation witnesses**: `dimH (Set.univ : Set ℤ) = 0`,
   `¬ HasSmallInductiveDimensionLT ℝ 1`, `μH[(1 : ℝ)] (Set.univ : Set ℝ) ≠ 0`, exact coincidence
   on `ℝ` and `EuclideanSpace ℝ (Fin k)`, and a strict-gap snowflaked metric space with
   `coveringDim S = 1` and `dimH (Set.univ : Set S) = 2`.

## Main results

* `TopologicalSpace.hasCoveringDimLT_of_union_zeroDimensionalSpace`,
  `TopologicalSpace.hasCoveringDimLE_of_union_zeroDimensionalSpace`,
  `TopologicalSpace.coveringDim_le_add_one_of_union_zeroDimensionalSpace`: addition theorems for
  unions with a zero-dimensional subset in second-countable totally normal spaces.
* `TopologicalSpace.hasCoveringDimLT_of_hasSmallInductiveDimensionLT`,
  `TopologicalSpace.hasCoveringDimLE_of_hasSmallInductiveDimensionLE`,
  `TopologicalSpace.coveringDim_le_smallInductiveDimension`: inductive-to-covering dimension
  inequality `dim X ≤ ind X` on second-countable totally normal spaces.
* `TopologicalSpace.hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero`,
  `TopologicalSpace.hasCoveringDimLT_of_hausdorffMeasure_eq_zero`,
  `TopologicalSpace.hasCoveringDimLE_of_hausdorffMeasure_eq_zero`,
  `TopologicalSpace.hasSmallInductiveDimensionLE_of_dimH_lt`,
  `TopologicalSpace.smallInductiveDimension_le_natCast_of_dimH_lt`,
  `TopologicalSpace.hasCoveringDimLE_of_dimH_lt`,
  `TopologicalSpace.coveringDim_le_natCast_of_dimH_lt`,
  `TopologicalSpace.coveringDim_univ_le_natCast_of_dimH_le`,
  `TopologicalSpace.natCast_le_dimH_univ_of_le_coveringDim`,
  `TopologicalSpace.dimH_subtype_univ`,
  `TopologicalSpace.hasCoveringDimLE_subtype_of_dimH_lt`,
  `TopologicalSpace.coveringDim_subtype_le_natCast_of_dimH_lt`,
  `TopologicalSpace.coveringDim_le_natCast_of_dimH_le`,
  `TopologicalSpace.natCast_le_dimH_of_le_coveringDim`,
  `TopologicalSpace.hasFiniteCoveringDim_subtype_of_dimH_lt_top`,
  `TopologicalSpace.dimH_eq_top_of_coveringDim_eq_top`,
  `TopologicalSpace.hasFiniteCoveringDim_of_dimH_lt_top`,
  `TopologicalSpace.dimH_univ_eq_top_of_coveringDim_eq_top`: the Szpilrajn–Marczewski theorem and
  Hausdorff-dimension comparison bounds for metric spaces and subsets.
* `TopologicalSpace.dimH_univ_int`, `TopologicalSpace.hausdorffMeasure_one_univ_int`,
  `TopologicalSpace.not_hasSmallInductiveDimensionLT_real_one`,
  `TopologicalSpace.hausdorffMeasure_one_univ_real_ne_zero`,
  `TopologicalSpace.dimH_univ_euclideanSpace`,
  `TopologicalSpace.not_hasSmallInductiveDimensionLT_euclideanSpace`,
  `TopologicalSpace.hausdorffMeasure_univ_euclideanSpace_ne_zero`,
  `TopologicalSpace.coveringDim_and_dimH_univ_real`,
  `TopologicalSpace.coveringDim_and_dimH_univ_euclideanSpace_one`,
  `TopologicalSpace.exists_metricSpace_coveringDim_lt_dimH`: realization, sharpness, and strict-gap
  witnesses.

## References

* E. Szpilrajn, *La dimension et la mesure*, Fundamenta Mathematicae **28** (1937), 81–89,
  `doi:10.4064/fm-28-1-81-89`.
* W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series, vol. 4,
  Princeton University Press, Princeton, NJ, 1941, `doi:10.1515/9781400875665`.
* R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics,
  vol. 10, Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2, Zbl 0872.54002.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-62010-2`.

## Tags

covering dimension, small inductive dimension, totally normal space, addition theorem,
Hausdorff measure, Hausdorff dimension, Szpilrajn-Marczewski theorem
-/

public section

open Function Set Topology
open scoped MeasureTheory ENNReal NNReal
open MeasureTheory Measure Metric

namespace TopologicalSpace

/-! ### 1. Addition theorem for second-countable totally normal spaces -/

section TotallyNormalAddition

private lemma pairwise_disjoint_of_ncard_mem_le_one {α ι : Type*} [Finite ι] {F : ι → Set α}
    (hcard : ∀ x : α, {i : ι | x ∈ F i}.ncard ≤ 1) : Pairwise (Disjoint on F) :=
  fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
    have hle := hcard z
    have h2 : 2 ≤ {a : ι | z ∈ F a}.ncard := (Set.ncard_pair hij).symm.trans_le <|
      Set.ncard_le_ncard (fun a ha ↦ (mem_insert_iff.mp ha).elim (· ▸ hzi) fun hj' ↦
        (mem_singleton_iff.mp hj') ▸ hzj) (Set.toFinite _)
    omega

private lemma ncard_mem_le_one_of_pairwise_disjoint {α ι : Type*} {F : ι → Set α}
    (hdisj : Pairwise (Disjoint on F)) (x : α) : {i : ι | x ∈ F i}.ncard ≤ 1 := by
  by_cases hex : ∃ i, x ∈ F i
  · obtain ⟨i, hi⟩ := hex
    refine (Set.ncard_le_ncard (t := {i}) fun j hj ↦ mem_singleton_iff.mpr ?_).trans_eq
      (Set.ncard_singleton i)
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hj hi
  · rw [show {j : ι | x ∈ F j} = ∅ from eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hex ⟨j, hj⟩, Set.ncard_empty]
    exact Nat.zero_le 1

/-- **Addition theorem** for totally normal second-countable spaces (`HasCoveringDimLT` form):
if $X = Z \cup B$ with $Z$ zero-dimensional and `HasCoveringDimLT B n`, then
`HasCoveringDimLT X (n + 1)`. -/
theorem hasCoveringDimLT_of_union_zeroDimensionalSpace {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TotallyNormalSpace X] {Z B : Set X} (hcov : Z ∪ B = univ)
    (hZ : ZeroDimensionalSpace Z) {n : ℕ} (hB : HasCoveringDimLT B n) :
    HasCoveringDimLT X (n + 1) := by
  rw [hasCoveringDimLT_iff]
  intro k U hUo hUc
  -- Step 1: Shrink `(U i ∩ Z)` on Lindelöf zero-dimensional `Z` to disjoint clopen sets,
  -- then swell them in completely normal `X` to pairwise disjoint open sets `W i ⊆ U i`.
  have hZ_dim : HasCoveringDimLE Z 0 :=
    let _ := hZ
    hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace Z
  obtain ⟨C, hCo, hCU, hCcov, hCcard⟩ := hZ_dim k (fun i ↦ (Subtype.val : Z → X) ⁻¹' U i)
    (fun i ↦ (hUo i).preimage continuous_subtype_val)
    (by rw [← preimage_iUnion, hUc, preimage_univ])
  have hCdisj : Pairwise (Disjoint on C) := pairwise_disjoint_of_ncard_mem_le_one hCcard
  have hCcl (i : Fin k) : IsClosed (C i) := isOpen_compl_iff.mp <|
    (Set.ext fun z ↦ ⟨fun hnot ↦ let ⟨j, hzj⟩ := mem_iUnion.mp (hCcov ▸ mem_univ z)
      mem_iUnion₂.mpr ⟨j, fun hji ↦ hnot (hji ▸ hzj), hzj⟩, fun hz hzi ↦
        let ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz; Set.disjoint_left.mp (hCdisj hj) hzj hzi⟩ :
      (C i)ᶜ = ⋃ (j : Fin k) (_ : j ≠ i), C j) ▸
        isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hCo j
  let A : Fin k → Set X := fun i ↦ (Subtype.val : Z → X) '' C i
  have hsep (i j : Fin k) (hij : i ≠ j) : Disjoint (closure (A i)) (A j) := by
    obtain ⟨F, hFc, hFeq⟩ := isClosed_induced_iff.mp (hCcl i)
    have hAF : A i ⊆ F := by rintro _ ⟨z, hz, rfl⟩; rw [← hFeq] at hz; exact hz
    refine Set.disjoint_left.mpr ?_; rintro _ hxcl ⟨z, hzj, rfl⟩
    exact Set.disjoint_left.mp (hCdisj hij) (hFeq ▸ closure_minimal hAF hFc hxcl) hzj
  obtain ⟨W, hWo, hWsub, hWdisj⟩ := exists_pairwiseDisjoint_isOpen_of_disjoint_closure_left
    (A := A) (U := U) (by rintro i _ ⟨z, hz, rfl⟩; exact hCU i hz) hUo hsep
  have hZW : Z ⊆ ⋃ i, W i := fun x hxZ ↦
    let ⟨i, hxi⟩ := mem_iUnion.mp (hCcov ▸ mem_univ (⟨x, hxZ⟩ : Z))
    mem_iUnion.mpr ⟨i, (hWsub i).1 ⟨⟨x, hxZ⟩, hxi, rfl⟩⟩
  -- Step 2: Set `K := (⋃ i, W i)ᶜ ⊆ B`, apply closure shrinking on `K`, and swell the
  -- resulting closed family `F i ⊆ U i` in normal `X` to open sets `V i` of order `≤ n`.
  let K : Set X := (⋃ i, W i)ᶜ
  have hKc : IsClosed K := (isOpen_iUnion hWo).isClosed_compl
  have hKB : K ⊆ B := fun x hxK ↦ by
    have hxZ : x ∉ Z := fun hxZ ↦ hxK (hZW hxZ)
    exact (mem_union x Z B).mp (hcov ▸ mem_univ x) |>.resolve_left hxZ
  have hK_dim : HasCoveringDimLT K n := (IsEmbedding.inclusion hKB).hasCoveringDimLT hB
  obtain ⟨CK, _, hCKc, hCKcl, hCKcard⟩ := hasCoveringDimLT_iff_exists_closure_shrinking.mp
    hK_dim k (fun i ↦ (Subtype.val : K → X) ⁻¹' U i)
    (fun i ↦ (hUo i).preimage continuous_subtype_val)
    (by rw [← preimage_iUnion, hUc, preimage_univ])
  let F : Fin k → Set X := fun i ↦ (Subtype.val : K → X) '' closure (CK i)
  have hFc (i : Fin k) : IsClosed (F i) :=
    hKc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hFU (i : Fin k) : F i ⊆ U i := by rintro _ ⟨y, hy, rfl⟩; exact hCKcl i hy
  have hFcard (x : X) : {i : Fin k | x ∈ F i}.ncard ≤ n := by
    by_cases hxK : x ∈ K
    · refine (Set.ncard_le_ncard (t := {i : Fin k | (⟨x, hxK⟩ : K) ∈ closure (CK i)}) ?_).trans
        (hCKcard ⟨x, hxK⟩)
      rintro i ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = ⟨x, hxK⟩) ▸ hy
    · rw [show {i : Fin k | x ∈ F i} = ∅ from eq_empty_iff_forall_notMem.mpr
        fun _ ⟨y, _, hyx⟩ ↦ hxK (hyx ▸ y.2), Set.ncard_empty]
      exact Nat.zero_le n
  obtain ⟨V, hVo, hFV, hVcl, -, hVcard⟩ := exists_open_swelling_of_isClosed hFc hUo hFU hFcard
  -- Step 3: Combine `W i ∪ V i` into an open refinement covering `X` of multiplicity `≤ n + 1`.
  refine ⟨fun i ↦ W i ∪ V i, fun i ↦ (hWo i).union (hVo i),
    fun i ↦ union_subset (hWsub i).2 (subset_closure.trans (hVcl i)),
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxW : x ∈ ⋃ i, W i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxW
      exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hCKc ▸ mem_univ (⟨x, hxW⟩ : K))
      exact mem_iUnion.mpr ⟨i, Or.inr (hFV i ⟨⟨x, hxW⟩, subset_closure hi, rfl⟩)⟩
  · have hWle : {i : Fin k | x ∈ W i}.ncard ≤ 1 :=
      ncard_mem_le_one_of_pairwise_disjoint hWdisj x
    have hVle := hVcard x
    exact (Set.ncard_union_le {i : Fin k | x ∈ W i} {i : Fin k | x ∈ V i}).trans (by omega)

/-- **Addition theorem** for totally normal second-countable spaces (`HasCoveringDimLE` form):
if $X = Z \cup B$ with $Z$ zero-dimensional and `HasCoveringDimLE B n`, then
`HasCoveringDimLE X (n + 1)`. -/
theorem hasCoveringDimLE_of_union_zeroDimensionalSpace {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TotallyNormalSpace X] {Z B : Set X} (hcov : Z ∪ B = univ)
    (hZ : ZeroDimensionalSpace Z) {n : ℕ} (hB : HasCoveringDimLE B n) :
    HasCoveringDimLE X (n + 1) :=
  hasCoveringDimLT_of_union_zeroDimensionalSpace hcov hZ hB

/-- **Addition theorem** in `coveringDim` form for totally normal second-countable spaces:
if $X = Z \cup B$ with $Z$ zero-dimensional and $B \neq \emptyset$, then
$\dim X \le \dim B + 1$. -/
theorem coveringDim_le_add_one_of_union_zeroDimensionalSpace {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TotallyNormalSpace X] {Z B : Set X} (hcov : Z ∪ B = univ)
    (hZ : ZeroDimensionalSpace Z) (hBne : B.Nonempty) :
    coveringDim X ≤ coveringDim B + 1 := by
  have hB_nonempty : Nonempty B := hBne.to_subtype
  rcases hd : coveringDim B with _ | _ | n
  · exact absurd (coveringDim_eq_bot_iff.mp hd) (not_isEmpty_of_nonempty B)
  · exact le_top
  · have hBle : HasCoveringDimLE B n := coveringDim_le_iff.mp hd.le
    have hXle : HasCoveringDimLE X (n + 1) :=
      hasCoveringDimLE_of_union_zeroDimensionalSpace hcov hZ hBle
    exact_mod_cast coveringDim_le_iff.mpr hXle

end TotallyNormalAddition

/-! ### 2. Inductive-to-covering dimension inequality -/

section InductiveToCovering

/-- On a second-countable totally normal space $X$, `HasSmallInductiveDimensionLT X m` implies
`HasCoveringDimLT X m`. -/
theorem hasCoveringDimLT_of_hasSmallInductiveDimensionLT {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TotallyNormalSpace X] {m : ℕ}
    (h : HasSmallInductiveDimensionLT X m) : HasCoveringDimLT X m := by
  induction m generalizing X with
  | zero => exact hasCoveringDimLT_zero_iff.mpr (hasSmallInductiveDimensionLT_zero_iff.mp h)
  | succ n ih =>
    -- Step 1: Refine a countable basis of `X` to a countable basis `𝒞` whose members have
    -- frontier of small inductive dimension `< n`.
    let b := countableBasis X
    have hb_cnt : b.Countable := countable_countableBasis X
    have hb_basis : IsTopologicalBasis b := isBasis_countableBasis X
    let S : Set (Set X) := {V : Set X | IsOpen V ∧ HasSmallInductiveDimensionLT (frontier V) n}
    have hT (U : b) : ∃ T : Set {V : Set X // V ∈ S ∧ V ⊆ U.1},
        T.Countable ∧ (⋃ V ∈ T, V.1) = U.1 := by
      have hU_open : IsOpen U.1 := hb_basis.isOpen U.2
      have hunion : (⋃ V : {V : Set X // V ∈ S ∧ V ⊆ U.1}, V.1) = U.1 := by
        refine Subset.antisymm (iUnion_subset fun V ↦ V.2.2) fun x hxU ↦ ?_
        obtain ⟨V, hVo, hxV, hVU, hfV⟩ :=
          hasSmallInductiveDimensionLT_succ_iff.mp h x U.1 hU_open hxU
        exact mem_iUnion.mpr ⟨⟨V, ⟨hVo, hfV⟩, hVU⟩, hxV⟩
      obtain ⟨T, hTc, hTeq⟩ := isOpen_iUnion_countable
        (fun V : {V : Set X // V ∈ S ∧ V ⊆ U.1} ↦ V.1) fun V ↦ V.2.1.1
      exact ⟨T, hTc, hTeq.trans hunion⟩
    choose T hTc hTeq using hT
    let 𝒞 : Set (Set X) := ⋃ U : b, Subtype.val '' T U
    let _ := hb_cnt.to_subtype
    have h𝒞_cnt : 𝒞.Countable := countable_iUnion fun U ↦ (hTc U).image Subtype.val
    have h𝒞_prop : ∀ V ∈ 𝒞, IsOpen V ∧ HasSmallInductiveDimensionLT (frontier V) n := by
      rintro V hV
      rcases mem_iUnion.mp hV with ⟨U, W, _, rfl⟩
      exact W.2.1
    have h𝒞_basis : IsTopologicalBasis 𝒞 := by
      refine isTopologicalBasis_of_isOpen_of_nhds (fun V hV ↦ (h𝒞_prop V hV).1) ?_
      intro x W hxW hW
      obtain ⟨U, hUb, hxU, hUW⟩ := hb_basis.exists_subset_of_mem_open hxW hW
      have hxT : x ∈ ⋃ V ∈ T ⟨U, hUb⟩, V.1 := (hTeq ⟨U, hUb⟩).symm ▸ hxU
      rcases mem_iUnion₂.mp hxT with ⟨V, hVT, hxV⟩
      exact ⟨V.1, mem_iUnion.mpr ⟨⟨U, hUb⟩, V, hVT, rfl⟩, hxV, V.2.2.trans hUW⟩
    -- Step 2: Decompose `X` into `B := ⋃ V ∈ 𝒞, frontier V` and `Z := Bᶜ`; show `Z` is
    -- zero-dimensional since `V ∩ Z = closure V ∩ Z` is clopen for each `V ∈ 𝒞`.
    let ι := ↥𝒞
    have hι_cnt : Countable ι := h𝒞_cnt.to_subtype
    let B : Set X := ⋃ V : ι, frontier V.1
    let Z : Set X := Bᶜ
    have hZ : ZeroDimensionalSpace Z := by
      rw [zeroDimensionalSpace_iff_forall_isOpen]
      intro z U' hU'o hzU'
      obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hU'o
      obtain ⟨V, hV𝒞, hzV, hVU⟩ := h𝒞_basis.exists_subset_of_mem_open hzU' hUo
      let W : Set Z := (Subtype.val : Z → X) ⁻¹' V
      have hWo : IsOpen W := (h𝒞_prop V hV𝒞).1.preimage continuous_subtype_val
      have hWeq : W = (Subtype.val : Z → X) ⁻¹' closure V := Set.ext fun y ↦
        ⟨fun hy ↦ subset_closure hy, fun hy ↦ by
          by_contra hyV
          exact y.2 (mem_iUnion.mpr ⟨⟨V, hV𝒞⟩, (h𝒞_prop V hV𝒞).1.frontier_eq.symm ▸ ⟨hy, hyV⟩⟩)⟩
      have hWc : IsClosed W := hWeq ▸ isClosed_closure.preimage continuous_subtype_val
      exact ⟨W, ⟨hWc, hWo⟩, hzV, preimage_mono hVU⟩
    -- Step 3: Bound `B` via the induction hypothesis and countable closed sum theorem, then
    -- apply the addition theorem to `Z ∪ B = univ`.
    have hB : HasCoveringDimLT B n := by
      refine hasCoveringDimLT_of_countable_isClosed_cover
        (F := fun V : ι ↦ (Subtype.val : B → X) ⁻¹' frontier V.1)
        (fun _ ↦ isClosed_frontier.preimage continuous_subtype_val)
        (eq_univ_of_forall fun ⟨_, hx⟩ ↦ let ⟨V, hV⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨V, hV⟩)
        fun V ↦ ?_
      exact ((Set.subtypePreimageHomeomorph
        (subset_iUnion (fun W : ι ↦ frontier W.1) V)).hasCoveringDimLT n).mpr
          (ih (h𝒞_prop V.1 V.2).2)
    exact hasCoveringDimLT_of_union_zeroDimensionalSpace (compl_union_self B) hZ hB

/-- On a second-countable totally normal space $X$, `HasSmallInductiveDimensionLE X n` implies
`HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_hasSmallInductiveDimensionLE {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TotallyNormalSpace X] {n : ℕ}
    (h : HasSmallInductiveDimensionLE X n) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_hasSmallInductiveDimensionLT h

variable (X : Type*) in
/-- On any second-countable totally normal space $X$, $\dim X \le \mathrm{ind}(X)$. -/
theorem coveringDim_le_smallInductiveDimension [TopologicalSpace X] [SecondCountableTopology X]
    [TotallyNormalSpace X] : coveringDim X ≤ smallInductiveDimension X :=
  coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ smallInductiveDimension_eq_bot.mp hb)
    fun _ hn ↦ hasCoveringDimLE_of_hasSmallInductiveDimensionLE
      (smallInductiveDimension_le_iff.mp hn.le)

end InductiveToCovering

/-! ### 3. The Szpilrajn–Marczewski theorem -/

section SzpilrajnMarczewski

private lemma hausdorffMeasure_succ_univ_eq_zero_of_dimH_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (h : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞)) :
    μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0 := by
  have hlt : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0) := by
    simpa only [ENNReal.coe_natCast] using h
  simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt hlt

/-- **Szpilrajn–Marczewski theorem** (inductive dimension form): if a metric space $X$ has
$\mu_{\mathrm{H}}^m(X) = 0$ for $m \in \mathbb{N}$, then `HasSmallInductiveDimensionLT X m`. -/
theorem hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} (h : μH[(m : ℝ)] (Set.univ : Set X) = 0) :
    HasSmallInductiveDimensionLT X m := by
  induction m generalizing X with
  | zero =>
    rw [hasSmallInductiveDimensionLT_zero_iff]
    refine ⟨fun x ↦ ?_⟩
    have h0 : μH[(0 : ℝ)] (univ : Set X) = 0 := by simpa only [Nat.cast_zero] using h
    have h1 : (1 : ℝ≥0∞) ≤ 0 := calc
      (1 : ℝ≥0∞) = μH[(0 : ℝ)] ({x} : Set X) := (hausdorffMeasure_zero_singleton x).symm
      _ ≤ μH[(0 : ℝ)] (univ : Set X) := measure_mono (subset_univ _)
      _ = 0 := h0
    exact one_ne_zero (le_antisymm h1 bot_le)
  | succ n ih =>
    rw [hasSmallInductiveDimensionLT_succ_iff]
    intro x U hUo hxU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo x hxU
    -- Step 1: Apply Eilenberg's coarea inequality to `y ↦ dist y x` to find a radius
    -- `s ∈ (0, r)` whose sphere has vanishing `n`-dimensional Hausdorff measure.
    have hae : ∀ᵐ s ∂(volume : Measure ℝ),
        μH[(n : ℝ)] (univ ∩ (fun y : X ↦ dist y x) ⁻¹' {s}) = 0 :=
      (LipschitzWith.dist_left x).lipschitzOnWith.ae_hausdorffMeasure_inter_preimage_eq_zero volume
        (t := (n : ℝ))
        (by simpa only [Module.finrank_self, Nat.cast_add, Nat.cast_one, add_comm] using h)
    have heq (s : ℝ) : univ ∩ (fun y : X ↦ dist y x) ⁻¹' {s} = sphere x s := by
      ext y
      simp only [mem_inter_iff, mem_univ, mem_preimage, mem_singleton_iff, true_and, mem_sphere]
    simp_rw [heq] at hae
    have hIoo_ne : (volume : Measure ℝ) (Ioo 0 r) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_ne_zero_iff]
      exact hr_pos
    have hex : ∃ s ∈ Ioo 0 r, μH[(n : ℝ)] (sphere x s) = 0 := by
      by_contra! hne
      exact hIoo_ne (measure_mono_null (fun s hs ↦ hne s hs) (ae_iff.mp hae))
    -- Step 2: Transfer measure zero from `sphere x s` to `frontier (ball x s)` and apply `ih`.
    obtain ⟨s, ⟨hs_pos, hs_lt⟩, hs_null⟩ := hex
    have hfr_null : μH[(n : ℝ)] (frontier (ball x s)) = 0 :=
      measure_mono_null frontier_ball_subset_sphere hs_null
    have hsub_null : μH[(n : ℝ)] (univ : Set (frontier (ball x s))) = 0 := by
      rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
        Subtype.coe_image_univ]
      exact hfr_null
    exact ⟨ball x s, isOpen_ball, mem_ball_self hs_pos, (ball_subset_ball hs_lt.le).trans hr_ball,
      ih hsub_null⟩

/-- **Szpilrajn–Marczewski theorem** (`HasCoveringDimLT` form): if a metric space $X$ has
$\mu_{\mathrm{H}}^m(X) = 0$, then `HasCoveringDimLT X m` (in particular $X$ is separable). -/
theorem hasCoveringDimLT_of_hausdorffMeasure_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} (h : μH[(m : ℝ)] (Set.univ : Set X) = 0) :
    HasCoveringDimLT X m := by
  have hsep : SeparableSpace X := isSeparable_univ_iff.mp
    (isSeparable_of_hausdorffMeasure_ne_top (h.trans_ne ENNReal.zero_ne_top))
  have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact hasCoveringDimLT_of_hasSmallInductiveDimensionLT
    (hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero h)

/-- **Szpilrajn–Marczewski theorem** (`HasCoveringDimLE` form): if a metric space $X$ has
$\mu_{\mathrm{H}}^{n+1}(X) = 0$, then `HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_hausdorffMeasure_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (h : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_hausdorffMeasure_eq_zero h

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) < n + 1$, then
`HasSmallInductiveDimensionLE X n`. -/
theorem hasSmallInductiveDimensionLE_of_dimH_lt {X : Type*} [MetricSpace X] {n : ℕ}
    (h : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞)) : HasSmallInductiveDimensionLE X n := by
  borelize X
  exact hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero
    (hausdorffMeasure_succ_univ_eq_zero_of_dimH_lt h)

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) < n + 1$, then $\mathrm{ind}(X) \le n$. -/
theorem smallInductiveDimension_le_natCast_of_dimH_lt {X : Type*} [MetricSpace X] {n : ℕ}
    (h : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞)) : smallInductiveDimension X ≤ n :=
  smallInductiveDimension_le_iff.mpr (hasSmallInductiveDimensionLE_of_dimH_lt h)

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) < n + 1$, then `HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_dimH_lt {X : Type*} [MetricSpace X] {n : ℕ}
    (h : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞)) : HasCoveringDimLE X n := by
  borelize X
  exact hasCoveringDimLE_of_hausdorffMeasure_eq_zero
    (hausdorffMeasure_succ_univ_eq_zero_of_dimH_lt h)

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) < n + 1$, then $\dim X \le n$. -/
theorem coveringDim_le_natCast_of_dimH_lt {X : Type*} [MetricSpace X] {n : ℕ}
    (h : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞)) : coveringDim X ≤ n :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_of_dimH_lt h)

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) \le k$, then $\dim X \le k$. -/
theorem coveringDim_univ_le_natCast_of_dimH_le {X : Type*} [MetricSpace X] {k : ℕ}
    (h : dimH (Set.univ : Set X) ≤ (k : ℝ≥0∞)) : coveringDim X ≤ k :=
  coveringDim_le_natCast_of_dimH_lt (h.trans_lt (by exact_mod_cast k.lt_add_one))

/-- Contrapositive integer lower bound: if $n \le \dim X$, then $n \le \dim_{\mathrm{H}}(X)$. -/
theorem natCast_le_dimH_univ_of_le_coveringDim {X : Type*} [MetricSpace X] {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ coveringDim X) : (n : ℝ≥0∞) ≤ dimH (Set.univ : Set X) := by
  cases n with
  | zero => simp only [Nat.cast_zero, zero_le]
  | succ k =>
    by_contra! hlt
    have hnat : k + 1 ≤ k := by exact_mod_cast h.trans (coveringDim_le_natCast_of_dimH_lt hlt)
    omega

/-- The Hausdorff dimension of the whole subspace `Set.univ : Set E` equals `dimH E`. -/
theorem dimH_subtype_univ {X : Type*} [EMetricSpace X] (E : Set X) :
    dimH (Set.univ : Set E) = dimH E := by
  rw [← isometry_subtype_coe.dimH_image (Set.univ : Set E), Subtype.coe_image_univ]

/-- Subset Szpilrajn–Marczewski bound: if $\dim_{\mathrm{H}}(E) < n + 1$, then
`HasCoveringDimLE E n`. -/
theorem hasCoveringDimLE_subtype_of_dimH_lt {X : Type*} [MetricSpace X] {E : Set X} {n : ℕ}
    (h : dimH E < ((n + 1 : ℕ) : ℝ≥0∞)) : HasCoveringDimLE E n :=
  hasCoveringDimLE_of_dimH_lt (by rwa [dimH_subtype_univ])

/-- Subset Szpilrajn–Marczewski bound: if $\dim_{\mathrm{H}}(E) < n + 1$, then $\dim E \le n$. -/
theorem coveringDim_subtype_le_natCast_of_dimH_lt {X : Type*} [MetricSpace X] {E : Set X} {n : ℕ}
    (h : dimH E < ((n + 1 : ℕ) : ℝ≥0∞)) : coveringDim E ≤ n :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_subtype_of_dimH_lt h)

/-- Subset Szpilrajn–Marczewski bound: if $\dim_{\mathrm{H}}(E) \le k$, then $\dim E \le k$. -/
theorem coveringDim_le_natCast_of_dimH_le {X : Type*} [MetricSpace X] {E : Set X} {k : ℕ}
    (h : dimH E ≤ (k : ℝ≥0∞)) : coveringDim E ≤ k :=
  coveringDim_subtype_le_natCast_of_dimH_lt (h.trans_lt (by exact_mod_cast k.lt_add_one))

/-- Subset integer lower bound: if $n \le \dim E$, then $n \le \dim_{\mathrm{H}}(E)$. -/
theorem natCast_le_dimH_of_le_coveringDim {X : Type*} [MetricSpace X] {E : Set X} {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ coveringDim E) : (n : ℝ≥0∞) ≤ dimH E :=
  dimH_subtype_univ E ▸ natCast_le_dimH_univ_of_le_coveringDim h

/-- Any metric subset of finite Hausdorff dimension has finite Lebesgue covering dimension. -/
theorem hasFiniteCoveringDim_subtype_of_dimH_lt_top {X : Type*} [MetricSpace X] {E : Set X}
    (h : dimH E < ⊤) : HasFiniteCoveringDim E := by
  obtain ⟨d, hEd, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨k, hk⟩ := exists_nat_gt (d : ℝ)
  have hdk : (d : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.mpr (show d ≤ (k : ℝ≥0) from hk.le)
  exact ⟨k, coveringDim_le_iff.mp (coveringDim_le_natCast_of_dimH_le (hEd.le.trans hdk))⟩

/-- Any metric subset of infinite covering dimension has infinite Hausdorff dimension. -/
theorem dimH_eq_top_of_coveringDim_eq_top {X : Type*} [MetricSpace X] {E : Set X}
    (h : coveringDim E = ⊤) : dimH E = ⊤ := by
  by_contra hne
  exact coveringDim_eq_top_iff.mp h
    (hasFiniteCoveringDim_subtype_of_dimH_lt_top (lt_top_iff_ne_top.mpr hne))

/-- Any metric space of finite Hausdorff dimension has finite Lebesgue covering dimension. -/
theorem hasFiniteCoveringDim_of_dimH_lt_top {X : Type*} [MetricSpace X]
    (h : dimH (Set.univ : Set X) < ⊤) : HasFiniteCoveringDim X :=
  (Homeomorph.Set.univ X).hasFiniteCoveringDim.mp (hasFiniteCoveringDim_subtype_of_dimH_lt_top h)

/-- Any metric space of infinite covering dimension has infinite Hausdorff dimension. -/
theorem dimH_univ_eq_top_of_coveringDim_eq_top {X : Type*} [MetricSpace X]
    (h : coveringDim X = ⊤) : dimH (Set.univ : Set X) = ⊤ :=
  dimH_eq_top_of_coveringDim_eq_top ((Homeomorph.Set.univ X).coveringDim_congr.trans h)

end SzpilrajnMarczewski

/-! ### 4. Realization, sharpness, and strict-gap witnesses -/

section SzpilrajnWitnesses

/-- The Hausdorff dimension of $\mathbb{Z}$ equals $0$. -/
theorem dimH_univ_int : dimH (Set.univ : Set ℤ) = 0 :=
  Set.countable_univ.dimH_zero

/-- The $1$-dimensional Hausdorff measure of $\mathbb{Z}$ vanishes. -/
theorem hausdorffMeasure_one_univ_int : μH[(1 : ℝ)] (Set.univ : Set ℤ) = 0 := by
  have hlt : dimH (Set.univ : Set ℤ) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [dimH_univ_int]
    exact ENNReal.coe_pos.mpr zero_lt_one
  simpa only [NNReal.coe_one] using hausdorffMeasure_of_dimH_lt hlt

/-- Negative witness on $\mathbb{R}$: $\mathbb{R}$ fails `HasSmallInductiveDimensionLT ℝ 1`. -/
theorem not_hasSmallInductiveDimensionLT_real_one : ¬ HasSmallInductiveDimensionLT ℝ 1 :=
  not_zeroDimensionalSpace_real

/-- Negative witness on $\mathbb{R}$: $\mu_{\mathrm{H}}^1(\mathbb{R}) \neq 0$. -/
theorem hausdorffMeasure_one_univ_real_ne_zero : μH[(1 : ℝ)] (Set.univ : Set ℝ) ≠ 0 := fun h ↦
  not_hasSmallInductiveDimensionLT_real_one
    (hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero (m := 1) (by
      simpa only [Nat.cast_one] using h))

/-- Exact Hausdorff dimension of `EuclideanSpace ℝ (Fin k)`:
$\dim_{\mathrm{H}}(\mathbb{R}^k) = k$. -/
theorem dimH_univ_euclideanSpace (k : ℕ) :
    dimH (Set.univ : Set (EuclideanSpace ℝ (Fin k))) = k := by
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

/-- Sharpness witness: `EuclideanSpace ℝ (Fin k)` fails `HasSmallInductiveDimensionLT` at $k$. -/
theorem not_hasSmallInductiveDimensionLT_euclideanSpace (k : ℕ) :
    ¬ HasSmallInductiveDimensionLT (EuclideanSpace ℝ (Fin k)) k := fun h ↦
  not_hasCoveringDimLT_euclideanSpace k (hasCoveringDimLT_of_hasSmallInductiveDimensionLT h)

/-- Sharpness witness: $\mu_{\mathrm{H}}^k(\mathbb{R}^k) \neq 0$ for every $k \in \mathbb{N}$. -/
theorem hausdorffMeasure_univ_euclideanSpace_ne_zero (k : ℕ) :
    μH[(k : ℝ)] (Set.univ : Set (EuclideanSpace ℝ (Fin k))) ≠ 0 := fun h ↦
  not_hasSmallInductiveDimensionLT_euclideanSpace k
    (hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero h)

/-- Exact coincidence witness on $\mathbb{R}$: $\dim \mathbb{R} = 1$ and
$\dim_{\mathrm{H}}(\mathbb{R}) = 1$. -/
theorem coveringDim_and_dimH_univ_real : coveringDim ℝ = 1 ∧ dimH (Set.univ : Set ℝ) = 1 :=
  ⟨by simpa only [Nat.cast_one] using
      (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr.trans (coveringDim_pi_real 1),
    Real.dimH_univ⟩

/-- Exact coincidence witness on `EuclideanSpace ℝ (Fin 1)`: $\dim = 1$ and
$\dim_{\mathrm{H}} = 1$. -/
theorem coveringDim_and_dimH_univ_euclideanSpace_one :
    coveringDim (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = 1 :=
  ⟨coveringDim_euclideanSpace 1, (dimH_univ_euclideanSpace 1).trans Nat.cast_one⟩

/-- Strict-gap witness showing Szpilrajn–Marczewski's inequality can be strict: the
$(1/2)$-snowflaking of $\mathbb{R}$ has $\dim S = 1 < 2 = \dim_{\mathrm{H}}(S)$. -/
theorem exists_metricSpace_coveringDim_lt_dimH :
    ∃ (S : Type) (_ : MetricSpace S),
      Nonempty S ∧ coveringDim S = 1 ∧ dimH (Set.univ : Set S) = 2 := by
  let α : ℝ := 1 / 2
  have hα₀ : (0 : ℝ) < α := by norm_num
  have hα₁ : α ≤ 1 := by norm_num
  let S := Metric.Snowflaking ℝ α hα₀ hα₁
  have hdim_cov : coveringDim S = 1 :=
    (Metric.Snowflaking.homeomorph (X := ℝ) (α := α)
      (hα₀ := hα₀) (hα₁ := hα₁)).coveringDim_congr.trans coveringDim_and_dimH_univ_real.1
  have hto : HolderWith 1 (1 / 2 : ℝ≥0)
      (Metric.Snowflaking.toSnowflaking : ℝ → S) := by
    intro x y
    simp [α]
  have hof : HolderWith 1 (2 : ℝ≥0)
      (Metric.Snowflaking.ofSnowflaking : S → ℝ) := by
    intro x y
    have hinv : α⁻¹ = (2 : ℝ) := by norm_num [α]
    simp [hinv]
  have hle : dimH (Set.univ : Set S) ≤ 2 := by
    calc dimH (Set.univ : Set S)
        = dimH (range (Metric.Snowflaking.toSnowflaking : ℝ → S)) := by
            rw [Metric.Snowflaking.toSnowflaking.surjective.range_eq]
      _ ≤ dimH (Set.univ : Set ℝ) / ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hto.dimH_range_le (by norm_num)
      _ = 2 := by
          rw [Real.dimH_univ]
          norm_num
  have hge : 2 ≤ dimH (Set.univ : Set S) := by
    have h1 : (1 : ℝ≥0∞) ≤ dimH (Set.univ : Set S) / ((2 : ℝ≥0) : ℝ≥0∞) := by
      calc (1 : ℝ≥0∞) = dimH (Set.univ : Set ℝ) := Real.dimH_univ.symm
        _ = dimH (range (Metric.Snowflaking.ofSnowflaking : S → ℝ)) := by
            rw [Metric.Snowflaking.ofSnowflaking.surjective.range_eq]
        _ ≤ dimH (Set.univ : Set S) / ((2 : ℝ≥0) : ℝ≥0∞) := hof.dimH_range_le (by norm_num)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.coe_ne_top)] at h1
    simpa using h1
  exact ⟨S, inferInstance, ⟨Metric.Snowflaking.toSnowflaking 0⟩, hdim_cov, le_antisymm hle hge⟩

end SzpilrajnWitnesses

end TopologicalSpace
