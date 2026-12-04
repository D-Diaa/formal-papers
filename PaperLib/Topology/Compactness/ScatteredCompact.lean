/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Topology.CantorBendixson

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Compactness.Eberlein.Namioka
import PaperLib.Topology.Metrizable.DenseMetrizable
import Mathlib.Topology.Separation.GDelta

/-!
# Scattered Compact Spaces and Eberlein Compacta with the Suslin Property

This module develops the Cantor–Bendixson transfinite derivative characterization of scattered
spaces, preservation of scatteredness under continuous maps from compact spaces into Hausdorff
spaces, countability of first-countable scattered compact Hausdorff spaces, and separability of
Eberlein compacta satisfying the Suslin property (countable chain condition), all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `TopologicalSpace.IsScatteredSpace.exists_iteratedDerivedSet_eq_empty`,
  `TopologicalSpace.IsScatteredSpace.of_iteratedDerivedSet_eq_empty`: Cantor–Bendixson
  transfinite derivative characterization of `TopologicalSpace.IsScatteredSpace`.
- `TopologicalSpace.IsScatteredSpace.of_continuous_surjective_of_compactSpace`,
  `TopologicalSpace.IsScatteredSpace.range_of_compactSpace`: continuous images of scattered
  compact spaces in Hausdorff spaces are scattered.
- `TopologicalSpace.IsScatteredSpace.countable_of_firstCountableTopology_of_compactSpace`: every
  first-countable scattered compact Hausdorff space is countable.
- `TopologicalSpace.HasSuslinProperty.separableSpace_of_isCompact_pointwiseContinuousMap`: every
  compact subset of `PointwiseContinuousMap Y ℝ` (for compact `Y`) with the Suslin property is
  separable.
- `TopologicalSpace.isScatteredSpace_onePoint_nat`,
  `TopologicalSpace.not_isScatteredSpace_Icc_zero_one`: concrete positive and negative witnesses on
  `OnePoint ℕ` and `[0, 1]`.

## References

* W. Rudin, *Continuous functions on compact spaces without perfect subsets*, Proc. Amer. Math.
  Soc. **8** (1957), no. 1, 39–42, doi:10.1090/S0002-9939-1957-0085475-7.
* I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. **51** (1974),
  515–531, doi:10.2140/pjm.1974.51.515.
* R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, ISBN 978-3-88538-006-1.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory: The Basis
  for Linear and Nonlinear Analysis*, CMS Books in Mathematics, Springer, New York, 2011,
  doi:10.1007/978-1-4419-7515-7.

## Tags

scattered space, Cantor–Bendixson derivative, compact Hausdorff space, Eberlein compactum,
Suslin property
-/

public section

open Filter Function Set Topology
open scoped CantorBendixson

namespace TopologicalSpace

section CantorBendixsonCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- If `X` is scattered, then some transfinite Cantor–Bendixson iterated derived set of
`Set.univ` is empty. -/
theorem IsScatteredSpace.exists_iteratedDerivedSet_eq_empty (hX : IsScatteredSpace X) :
    ∃ α : Ordinal, (Set.univ : Set X)ᵈ[α] = ∅ := by
  obtain ⟨α, hα⟩ := iteratedDerivedSet_mem_fixedPoints (Set.univ : Set X)
  refine ⟨α, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, U, hUo, hUx⟩ := hX ((Set.univ : Set X)ᵈ[α]) hne
  have hx_rel : x ∈ relDerivedSet ((Set.univ : Set X)ᵈ[α]) := by
    rw [Function.mem_fixedPoints_iff.mp hα]
    exact hx
  rw [relDerivedSet_apply, mem_inter_iff, mem_derivedSet,
    accPt_iff_frequently_nhdsNE] at hx_rel
  have hxU : x ∈ U := (hUx ▸ mem_singleton x : x ∈ U ∩ (Set.univ : Set X)ᵈ[α]).1
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∉ (Set.univ : Set X)ᵈ[α] := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hUo.mem_nhds hxU] with y hyU hyne hyα
    have hy_mem : y ∈ U ∩ (Set.univ : Set X)ᵈ[α] := ⟨hyU, hyα⟩
    rw [hUx, mem_singleton_iff] at hy_mem
    exact hyne hy_mem
  exact hx_rel.1 hev

/-- If some transfinite Cantor–Bendixson iterated derived set of `Set.univ` is empty, then `X` is
scattered. -/
theorem IsScatteredSpace.of_iteratedDerivedSet_eq_empty
    (h : ∃ α : Ordinal, (Set.univ : Set X)ᵈ[α] = ∅) :
    IsScatteredSpace X := by
  obtain ⟨α, hα⟩ := h
  intro s hs
  by_contra hnone
  push Not at hnone
  have hpre : Preperfect s := by
    intro x hxs
    rw [accPt_iff_frequently_nhdsNE]
    intro hev
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
    obtain ⟨U, hU_sub, hUo, hxU⟩ := hev
    refine hnone x hxs U hUo ?_
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hyU, hys⟩ ↦ ?_, fun hyx ↦ hyx ▸ ⟨hxU, hxs⟩⟩
    by_contra hyne
    exact hU_sub y hyU hyne hys
  have hs_eq : sᵈ[α] = s := iteratedDerivedSet_constant_iff_preperfect.mp hpre α
  have hs_sub : sᵈ[α] ⊆ (Set.univ : Set X)ᵈ[α] :=
    iteratedDerivedSet_mono (subset_univ s) α
  rw [hs_eq, hα, subset_empty_iff] at hs_sub
  exact hs.ne_empty hs_sub

end CantorBendixsonCharacterization

section ScatteredCompactContinuousImage

private lemma exists_minimal_closed_image_eq
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : Set Y} (hAc : IsClosed A) (hAne : A.Nonempty) :
    ∃ F : Set X, IsClosed F ∧ F.Nonempty ∧ f '' F = A ∧
      ∀ F' : Set X, IsClosed F' → F'.Nonempty → f '' F' = A → F' ⊆ F → F' = F := by
  let ℱ : Set (Set X) := {F : Set X | IsClosed F ∧ F.Nonempty ∧ f '' F = A}
  have hpre_mem : f ⁻¹' A ∈ ℱ :=
    ⟨hAc.preimage hf, hAne.preimage hsurj, image_preimage_eq A hsurj⟩
  obtain ⟨F, hFmin⟩ := zorn_superset ℱ fun 𝒞 h𝒞 hchain ↦ by
    by_cases h𝒞e : 𝒞.Nonempty
    · let F₀ : Set X := ⋂ F ∈ 𝒞, F
      have hF₀c : IsClosed F₀ := isClosed_biInter fun F hF ↦ (h𝒞 hF).1
      have : Nonempty 𝒞 := h𝒞e.to_subtype
      have hdir : Directed (· ⊇ ·) (fun F : 𝒞 ↦ F.1) := by
        rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
        rcases hchain.total hF₁ hF₂ with hsub | hsub
        · exact ⟨⟨F₁, hF₁⟩, Subset.rfl, hsub⟩
        · exact ⟨⟨F₂, hF₂⟩, hsub, Subset.rfl⟩
      have hF₀ne : F₀.Nonempty := by
        have hne_sub : (⋂ F : 𝒞, F.1).Nonempty :=
          IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
            (fun F : 𝒞 ↦ F.1) hdir
            (fun F ↦ (h𝒞 F.2).2.1) (fun F ↦ (h𝒞 F.2).1.isCompact)
            (fun F ↦ (h𝒞 F.2).1)
        simpa [F₀] using hne_sub
      have hF₀img : f '' F₀ = A := by
        refine Subset.antisymm ?_ ?_
        · obtain ⟨F₁, hF₁⟩ := h𝒞e
          exact (image_mono (biInter_subset_of_mem hF₁)).trans (h𝒞 hF₁).2.2.subset
        · intro a ha
          have hne_fib : ∀ F : 𝒞, (F.1 ∩ f ⁻¹' {a}).Nonempty := by
            intro F
            obtain ⟨x, hxF, hxa⟩ := (h𝒞 F.2).2.2.symm ▸ ha
            exact ⟨x, hxF, hxa⟩
          have hfib_inter : (⋂ F : 𝒞, (F.1 ∩ f ⁻¹' {a})).Nonempty :=
            IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
              (fun F : 𝒞 ↦ F.1 ∩ f ⁻¹' {a})
              (fun F₁ F₂ ↦ by
                obtain ⟨F₃, h1, h2⟩ := hdir F₁ F₂
                exact ⟨F₃, inter_subset_inter_left _ h1, inter_subset_inter_left _ h2⟩)
              hne_fib (fun F ↦ ((h𝒞 F.2).1.inter (isClosed_singleton.preimage hf)).isCompact)
              (fun F ↦ (h𝒞 F.2).1.inter (isClosed_singleton.preimage hf))
          obtain ⟨x, hx⟩ := hfib_inter
          rw [mem_iInter] at hx
          obtain ⟨F₁, hF₁⟩ := h𝒞e
          exact ⟨x, mem_iInter₂.mpr fun F hF ↦ (hx ⟨F, hF⟩).1, (hx ⟨F₁, hF₁⟩).2⟩
      exact ⟨F₀, ⟨hF₀c, hF₀ne, hF₀img⟩, fun F hF ↦ biInter_subset_of_mem hF⟩
    · rw [not_nonempty_iff_eq_empty] at h𝒞e
      subst h𝒞e
      exact ⟨f ⁻¹' A, hpre_mem, fun _ hF ↦ False.elim hF⟩
  obtain ⟨hFc, hFne, hFimg⟩ := hFmin.prop
  exact ⟨F, hFc, hFne, hFimg, fun F' hF'c hF'ne hF'img hsub ↦
    (hFmin.eq_of_ge ⟨hF'c, hF'ne, hF'img⟩ hsub).symm⟩

private lemma exists_isolated_mem_of_isClosed
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (hX : IsScatteredSpace X) {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : Set Y} (hAc : IsClosed A) (hAne : A.Nonempty) :
    ∃ y ∈ A, ∃ V : Set Y, IsOpen V ∧ V ∩ A = {y} := by
  -- Step 1: Choose a minimal nonempty closed set `F ⊆ X` mapping onto `A`, and an isolated point
  -- `x₀ ∈ F`.
  obtain ⟨F, hFc, hFne, hFimg, hFmin⟩ :=
    exists_minimal_closed_image_eq hf hsurj hAc hAne
  obtain ⟨x₀, hx₀F, U, hUo, hUx₀⟩ := hX F hFne
  -- Step 2: Set `F' := F \ U` and show `f x₀ ∉ f '' F'`, isolating `f x₀` in `A`.
  let F' : Set X := F \ U
  have hF'c : IsClosed F' := hFc.sdiff hUo
  have hx₀U : x₀ ∈ U := (hUx₀ ▸ mem_singleton x₀ : x₀ ∈ U ∩ F).1
  have hF'ne_F : F' ≠ F := fun h ↦ (h ▸ hx₀F).2 hx₀U
  have hF_sub_insert : f '' F ⊆ insert (f x₀) (f '' F') := by
    rintro _ ⟨x, hxF, rfl⟩
    by_cases hxU : x ∈ U
    · have hx_eq : x = x₀ := by
        have hx_mem : x ∈ U ∩ F := ⟨hxU, hxF⟩
        rwa [hUx₀, mem_singleton_iff] at hx_mem
      subst hx_eq
      exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨x, ⟨hxF, hxU⟩, rfl⟩
  have hfx₀_not_img : f x₀ ∉ f '' F' := by
    intro hmem
    have hF'img_eq : f '' F' = A := by
      refine Subset.antisymm ((image_mono sdiff_subset).trans hFimg.subset) ?_
      rw [← hFimg]
      exact hF_sub_insert.trans (insert_subset hmem Subset.rfl)
    have hF'ne : F'.Nonempty := by
      rw [← image_nonempty, hF'img_eq]
      exact hAne
    exact hF'ne_F (hFmin F' hF'c hF'ne hF'img_eq sdiff_subset)
  have hF'img_closed : IsClosed (f '' F') := (hF'c.isCompact.image hf).isClosed
  refine ⟨f x₀, hFimg ▸ mem_image_of_mem f hx₀F, (f '' F')ᶜ, hF'img_closed.isOpen_compl, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun ⟨hy_not, hyA⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨hfx₀_not_img, hFimg ▸ mem_image_of_mem f hx₀F⟩⟩
  rw [← hFimg] at hyA
  rcases mem_insert_iff.mp (hF_sub_insert hyA) with rfl | hmem
  · rfl
  · exact absurd hmem hy_not

/-- Every continuous surjective image of a scattered compact space in a Hausdorff space
is scattered. -/
theorem IsScatteredSpace.of_continuous_surjective_of_compactSpace
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (hX : IsScatteredSpace X) {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    IsScatteredSpace Y := by
  intro s hs
  obtain ⟨y, hy_clos, V, hVo, hVclos⟩ :=
    exists_isolated_mem_of_isClosed hX hf hsurj isClosed_closure hs.closure
  have hyV : y ∈ V := (hVclos ▸ mem_singleton y : y ∈ V ∩ closure s).1
  obtain ⟨z, hzV, hzs⟩ := mem_closure_iff.mp hy_clos V hVo hyV
  have hzy : z = y := by
    have hz_mem : z ∈ V ∩ closure s := ⟨hzV, subset_closure hzs⟩
    rwa [hVclos, mem_singleton_iff] at hz_mem
  subst hzy
  refine ⟨z, hzs, V, hVo, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hyV, hzs⟩)⟩
  exact (inter_subset_inter_right V subset_closure).trans hVclos.subset

/-- The range of a continuous map from a scattered compact space into a Hausdorff space
is scattered. -/
theorem IsScatteredSpace.range_of_compactSpace
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (hX : IsScatteredSpace X) {f : X → Y} (hf : Continuous f) :
    IsScatteredSpace (range f) :=
  IsScatteredSpace.of_continuous_surjective_of_compactSpace hX (hf.codRestrict mem_range_self)
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)

end ScatteredCompactContinuousImage

section FirstCountableScatteredCompact

variable {X : Type*} [TopologicalSpace X]

private lemma discreteTopology_of_relDerivedSet_eq_empty
    {F : Set X} (hFrel : relDerivedSet F = ∅) :
    DiscreteTopology F := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hxF⟩
  have hx_not_acc : ¬ AccPt x (𝓟 F) := fun hacc ↦ by
    have hmem : x ∈ relDerivedSet F := ⟨hacc, hxF⟩
    rw [hFrel] at hmem
    exact hmem
  rw [accPt_iff_frequently_nhdsNE, not_frequently, eventually_nhdsWithin_iff,
    eventually_nhds_iff] at hx_not_acc
  obtain ⟨U, hUsub, hUo, hxU⟩ := hx_not_acc
  rw [isOpen_induced_iff]
  refine ⟨U, hUo, ?_⟩
  ext ⟨y, hyF⟩
  simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
  exact ⟨fun hyU ↦ by_contra fun hyne ↦ hUsub y hyU hyne hyF, fun hyx ↦ hyx ▸ hxU⟩

private lemma finite_of_isCompact_of_relDerivedSet_eq_empty
    {F : Set X} (hFcomp : IsCompact F) (hFrel : relDerivedSet F = ∅) :
    F.Finite := by
  have hFdisc : DiscreteTopology F := discreteTopology_of_relDerivedSet_eq_empty hFrel
  have hex : ∀ x : F, ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = ({x} : Set F) :=
    fun x ↦ isOpen_induced_iff.mp (isOpen_discrete _)
  choose V hVo hVx using hex
  obtain ⟨t, ht⟩ := hFcomp.elim_finite_subcover V hVo fun x hxF ↦ by
    refine mem_iUnion.mpr ⟨⟨x, hxF⟩, ?_⟩
    have hxmem : (⟨x, hxF⟩ : F) ∈ Subtype.val ⁻¹' V ⟨x, hxF⟩ := by
      rw [hVx]; exact mem_singleton _
    exact hxmem
  exact (t.finite_toSet.image Subtype.val).subset fun x hxF ↦ by
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hxF)
    have hymem : (⟨x, hxF⟩ : F) ∈ Subtype.val ⁻¹' V y := hxy
    rw [hVx y, mem_singleton_iff, Subtype.ext_iff] at hymem
    exact ⟨y, hyt, hymem.symm⟩

private lemma exists_lt_iteratedDerivedSet_eq_empty_of_limit
    {α : Ordinal} (hlim : Order.IsSuccLimit α)
    {K : Set X} (hKc : IsClosed K) (hKcomp : IsCompact K)
    (hKlim : Kᵈ[α] = ∅) :
    ∃ ξ₀ < α, Kᵈ[ξ₀] = ∅ := by
  rw [iteratedDerivedSet_limit hlim] at hKlim
  obtain ⟨s, hs⟩ := hKcomp.elim_finite_subfamily_closed
    (fun ξ : Iio α ↦ Kᵈ[ξ.1])
    (fun ξ ↦ isClosed_iteratedDerivedSet hKc ξ.1)
    (Set.disjoint_left.mpr fun x _ hx ↦ by
      have hx' : x ∈ ⋂ b < α, Kᵈ[b] := mem_iInter₂.mpr fun b hb ↦ mem_iInter.mp hx ⟨b, hb⟩
      rw [hKlim] at hx'
      exact hx')
  refine ⟨s.sup Subtype.val, (Finset.sup_lt_iff hlim.bot_lt).mpr fun ξ _ ↦ ξ.2, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxK : x ∈ K := by
    simpa [iteratedDerivedSet_zero] using iteratedDerivedSet_antitone K bot_le hx
  have hx_inter : x ∈ ⋂ ξ ∈ s, Kᵈ[ξ.1] := mem_iInter₂.mpr fun ξ hξ ↦
    iteratedDerivedSet_antitone K (Finset.le_sup hξ) hx
  exact Set.disjoint_left.mp hs hxK hx_inter

private lemma countable_of_closed_of_iteratedDerivedSet_eq_empty
    [FirstCountableTopology X] [CompactSpace X] [T2Space X] :
    ∀ (α : Ordinal) (K : Set X), IsClosed K → Kᵈ[α] = ∅ → K.Countable := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro K _ hK0
    rw [iteratedDerivedSet_zero] at hK0
    simp [hK0]
  | add_one β ih =>
    intro K hKc hKsucc
    let F : Set X := Kᵈ[β]
    have hFrel : relDerivedSet F = ∅ := by
      simpa [F, iteratedDerivedSet_succ] using hKsucc
    have hFfin : F.Finite :=
      finite_of_isCompact_of_relDerivedSet_eq_empty (isClosed_iteratedDerivedSet hKc β).isCompact
        hFrel
    obtain ⟨G, hGo, hGF⟩ := isGδ_iff_eq_iInter_nat.mp hFfin.isGδ
    let Fn : ℕ → Set X := fun n ↦ K \ G n
    have hFn_count : ∀ n, (Fn n).Countable := fun n ↦ by
      have hFn_sub : (Fn n)ᵈ[β] ⊆ Fn n ∩ F :=
        subset_inter
          (by simpa [iteratedDerivedSet_zero] using iteratedDerivedSet_antitone (Fn n) bot_le)
          (iteratedDerivedSet_mono sdiff_subset β)
      have hFn_empty : (Fn n)ᵈ[β] = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hmem := hFn_sub hx
        have hxF : x ∈ ⋂ m, G m := hGF ▸ hmem.2
        exact hmem.1.2 (mem_iInter.mp hxF n)
      exact ih (Fn n) (hKc.sdiff (hGo n)) hFn_empty
    have hK_cov : K ⊆ F ∪ ⋃ n : ℕ, Fn n := fun x hxK ↦ by
      by_cases hxF : x ∈ F
      · exact mem_union_left _ hxF
      · rw [hGF, mem_iInter, not_forall] at hxF
        obtain ⟨n, hxn⟩ := hxF
        exact mem_union_right _ (mem_iUnion.mpr ⟨n, hxK, hxn⟩)
    exact (hFfin.countable.union (countable_iUnion hFn_count)).mono hK_cov
  | limit α hlim ih =>
    intro K hKc hKlim
    obtain ⟨ξ₀, hξ₀_lt, hKξ₀⟩ :=
      exists_lt_iteratedDerivedSet_eq_empty_of_limit hlim hKc hKc.isCompact hKlim
    exact ih ξ₀ hξ₀_lt K hKc hKξ₀

/-- Every first-countable scattered compact Hausdorff space is countable. -/
theorem IsScatteredSpace.countable_of_firstCountableTopology_of_compactSpace
    [FirstCountableTopology X] [CompactSpace X] [T2Space X] (hX : IsScatteredSpace X) :
    Countable X := by
  obtain ⟨α, hα⟩ := IsScatteredSpace.exists_iteratedDerivedSet_eq_empty hX
  rw [← countable_univ_iff]
  exact countable_of_closed_of_iteratedDerivedSet_eq_empty α Set.univ isClosed_univ hα

end FirstCountableScatteredCompact

section EberleinCCC

/-- Every compact subset `K` of `PointwiseContinuousMap Y ℝ` (with `Y` compact) satisfying the
Suslin property (countable chain condition) is separable. -/
theorem HasSuslinProperty.separableSpace_of_isCompact_pointwiseContinuousMap
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {K : Set (PointwiseContinuousMap Y ℝ)} (hK : IsCompact K) (hccc : HasSuslinProperty K) :
    SeparableSpace K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hd : HasDenseMetrizableSubspace K :=
    PaperLib.Topology.hasDenseMetrizableSubspace_of_compactSpace_t2Space_pointwise hK
  exact hccc.separableSpace_of_hasSigmaDisjointPiBase hd.hasSigmaDisjointPiBase

/-- Concrete positive witness: `OnePoint ℕ` is a scattered compact Hausdorff space and is
countable. -/
theorem isScatteredSpace_onePoint_nat : IsScatteredSpace (OnePoint ℕ) :=
  isScatteredSpace_onePoint_of_discreteTopology

/-- Concrete negative witness: `[0, 1]` is compact Hausdorff and not scattered. -/
theorem not_isScatteredSpace_Icc_zero_one : ¬ IsScatteredSpace (Icc (0 : ℝ) 1) :=
  not_isScatteredSpace_unitInterval

end EberleinCCC

end TopologicalSpace
