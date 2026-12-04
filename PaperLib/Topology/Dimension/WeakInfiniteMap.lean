module

public import PaperLib.Topology.Dimension.InfiniteDimension

import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Hyperspace.ExactFiniteSubset
import Mathlib.Data.Nat.Pairing

/-!
# Sum Theorems and Closed Bounded-Fiber Preimage Theorem for Weak Infinite-Dimensionality

This module develops permanence and sum theorems for Alexandrov–Smirnov weakly
infinite-dimensional spaces (`IsWeaklyInfiniteDim`):
1. **Countable closed sum theorem** (`isWeaklyInfiniteDim_of_countable_isClosed_cover`, Engelking
   Theorem 6.1.6): every completely normal space covered by a countable family of closed weakly
   infinite-dimensional subspaces is weakly infinite-dimensional.
2. **Locally finite and $\sigma$-locally finite closed sum theorems**
   (`LocallyFinite.isWeaklyInfiniteDim_of_isClosed_cover`,
   `isWeaklyInfiniteDim_of_sigmaLocallyFinite_isClosed_cover`): every metrizable space covered by
   a locally finite or $\sigma$-locally finite family of closed weakly infinite-dimensional
   subspaces is weakly infinite-dimensional.
3. **Closed bounded-fiber preimage theorem** (`IsWeaklyInfiniteDim.of_isClosedMap_finite_fibers`,
   Engelking Theorem 6.1.12): if $f : X \to Y$ is a continuous closed map between metrizable
   spaces with uniformly bounded finite fibers $|f^{-1}(y)| \le k$ and $Y$ is weakly
   infinite-dimensional, then $X$ is weakly infinite-dimensional.

## Main declarations

- `isWeaklyInfiniteDim_of_countable_isClosed_cover`: countable closed sum theorem in completely
  normal spaces.
- `LocallyFinite.isWeaklyInfiniteDim_of_isClosed_cover`: locally finite closed sum theorem in
  metrizable spaces.
- `isWeaklyInfiniteDim_of_sigmaLocallyFinite_isClosed_cover`: $\sigma$-locally finite closed sum
  theorem in metrizable spaces.
- `IsWeaklyInfiniteDim.of_isClosedMap_finite_fibers`: invariance of `IsWeaklyInfiniteDim` under
  continuous closed maps with uniformly bounded finite fibers between metrizable spaces.
-/

public section

open Function Order Set Filter Topology TopologicalSpace

noncomputable section

section CountableClosedSum

variable {X : Type*} [TopologicalSpace X]

private lemma exists_isOpen_disjoint_closure_pair [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨U, hUo, hAU, hclU⟩ :=
    normal_exists_closure_subset hA hB.isOpen_compl hAB.subset_compl_right
  have hBcl : B ⊆ (closure U)ᶜ := fun x hxB hxU ↦ hclU hxU hxB
  obtain ⟨V, hVo, hBV, hclV⟩ :=
    normal_exists_closure_subset hB isClosed_closure.isOpen_compl hBcl
  exact ⟨U, V, hUo, hVo, hAU, hBV, Set.disjoint_left.mpr fun x hxU hxV ↦ hclV hxV hxU⟩

private lemma exists_isOpen_sep_of_isClosed_subset [CompletelyNormalSpace X]
    {F A B : Set X} (hF : IsClosed F) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    {U' V' : Set F} (hU'o : IsOpen U') (hV'o : IsOpen V')
    (hAU' : (Subtype.val : F → X) ⁻¹' A ⊆ U') (hBV' : (Subtype.val : F → X) ⁻¹' B ⊆ V')
    (hUV' : Disjoint U' V') :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧
      (Subtype.val : F → X) '' U' ⊆ U ∧ (Subtype.val : F → X) '' V' ⊆ V := by
  let U₀ : Set X := (Subtype.val : F → X) '' U'
  let V₀ : Set X := (Subtype.val : F → X) '' V'
  have hclU₀_sub : closure U₀ ⊆ F := hF.closure_subset_iff.mpr (Subtype.coe_image_subset F U')
  have hclV₀_sub : closure V₀ ⊆ F := hF.closure_subset_iff.mpr (Subtype.coe_image_subset F V')
  have hclU₀V₀ : Disjoint (closure U₀) V₀ := Set.disjoint_left.mpr fun _ hxcl hxV ↦ by
    rcases hxV with ⟨y, hyV, rfl⟩
    have hycl : y ∈ closure U' :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image U' ▸ hxcl
    exact ((hV'o.isClosed_compl.closure_subset_iff.mpr hUV'.subset_compl_right) hycl) hyV
  have hU₀clV₀ : Disjoint U₀ (closure V₀) := Set.disjoint_left.mpr fun _ hxU hxcl ↦ by
    rcases hxU with ⟨y, hyU, rfl⟩
    have hycl : y ∈ closure V' :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image V' ▸ hxcl
    exact ((hU'o.isClosed_compl.closure_subset_iff.mpr hUV'.symm.subset_compl_right) hycl) hyU
  have hsep1 : Disjoint (closure (A ∪ U₀)) (B ∪ V₀) := by
    rw [closure_union, hA.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨hAB, Set.disjoint_left.mpr fun _ hxA hxV ↦ by
      rcases hxV with ⟨y, hyV, rfl⟩
      exact hUV'.le_bot ⟨hAU' hxA, hyV⟩⟩, ⟨Set.disjoint_left.mpr fun x hxcl hxB ↦ by
        have hxF : x ∈ F := hclU₀_sub hxcl
        exact hclU₀V₀.le_bot ⟨hxcl, ⟨⟨x, hxF⟩, hBV' hxB, rfl⟩⟩, hclU₀V₀⟩⟩
  have hsep2 : Disjoint (A ∪ U₀) (closure (B ∪ V₀)) := by
    rw [closure_union, hB.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨hAB, Set.disjoint_left.mpr fun x hxA hxcl ↦ by
      have hxF : x ∈ F := hclV₀_sub hxcl
      exact hU₀clV₀.le_bot ⟨⟨⟨x, hxF⟩, hAU' hxA, rfl⟩, hxcl⟩⟩,
      ⟨Set.disjoint_left.mpr fun _ hxU hxB ↦ by
        rcases hxU with ⟨y, hyU, rfl⟩
        exact hUV'.le_bot ⟨hyU, hBV' hxB⟩, hU₀clV₀⟩⟩
  obtain ⟨P₀, hP₀_nhds, Q₀, hQ₀_nhds, hP₀Q₀_disj⟩ :=
    Filter.disjoint_iff.mp (completely_normal hsep1 hsep2)
  obtain ⟨U, hUo, hAU₀, hUP₀⟩ := mem_nhdsSet_iff_exists.mp hP₀_nhds
  obtain ⟨V, hVo, hBV₀, hVQ₀⟩ := mem_nhdsSet_iff_exists.mp hQ₀_nhds
  exact ⟨U, V, hUo, hVo, subset_union_left.trans hAU₀, subset_union_left.trans hBV₀,
    hP₀Q₀_disj.mono hUP₀ hVQ₀, subset_union_right.trans hAU₀, subset_union_right.trans hBV₀⟩

/-- **Countable closed sum theorem** for `IsWeaklyInfiniteDim` (Engelking Theorem 6.1.6): if $X$
is completely normal and covered by a countable family of closed weakly infinite-dimensional
subspaces, then $X$ is weakly infinite-dimensional. -/
theorem isWeaklyInfiniteDim_of_countable_isClosed_cover [CompletelyNormalSpace X]
    {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_wid : ∀ i, IsWeaklyInfiniteDim (F i)) : IsWeaklyInfiniteDim X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty X := ⟨fun x ↦ by
      rcases mem_iUnion.mp (hF_cov ▸ mem_univ x) with ⟨i, _⟩; exact IsEmpty.false i⟩
    exact isWeaklyInfiniteDim_of_isEmpty
  · have : Infinite (ι × ℕ) := inferInstance
    let _ := Encodable.ofCountable (ι × ℕ)
    let e : ℕ ≃ ι × ℕ := (Denumerable.ofEncodableOfInfinite (ι × ℕ)).eqv.symm
    intro A B hAB
    have hsub : ∀ i : ι, ∃ U' V' W' : ℕ → Set (F i),
        (∀ m, IsOpen (U' m) ∧ IsOpen (V' m) ∧ IsClosed (W' m) ∧
          (Subtype.val : F i → X) ⁻¹' A (e.symm (i, m)) ⊆ U' m ∧
          (Subtype.val : F i → X) ⁻¹' B (e.symm (i, m)) ⊆ V' m ∧
          Disjoint (U' m) (V' m) ∧ Disjoint (U' m) (W' m) ∧ Disjoint (V' m) (W' m) ∧
          U' m ∪ V' m ∪ W' m = univ) ∧
        (⋂ m, W' m) = ∅ := fun i ↦
      hF_wid i (fun m ↦ (Subtype.val : F i → X) ⁻¹' A (e.symm (i, m)))
        (fun m ↦ (Subtype.val : F i → X) ⁻¹' B (e.symm (i, m))) fun m ↦
        ⟨(hAB _).1.preimage continuous_subtype_val,
          (hAB _).2.1.preimage continuous_subtype_val,
          (hAB _).2.2.preimage Subtype.val⟩
    choose U' V' W' hpart' hinter' using hsub
    have hext : ∀ n : ℕ, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A n ⊆ U ∧ B n ⊆ V ∧ Disjoint U V ∧
        (Subtype.val : F (e n).1 → X) '' U' (e n).1 (e n).2 ⊆ U ∧
        (Subtype.val : F (e n).1 → X) '' V' (e n).1 (e n).2 ⊆ V := by
      intro n
      have hsymm : e.symm ((e n).1, (e n).2) = n := e.symm_apply_apply n
      refine exists_isOpen_sep_of_isClosed_subset (hF_closed (e n).1) (hAB n).1 (hAB n).2.1
        (hAB n).2.2 (hpart' (e n).1 (e n).2).1 (hpart' (e n).1 (e n).2).2.1
        ?_ ?_ (hpart' (e n).1 (e n).2).2.2.2.2.2.1
      · simpa only [hsymm] using (hpart' (e n).1 (e n).2).2.2.2.1
      · simpa only [hsymm] using (hpart' (e n).1 (e n).2).2.2.2.2.1
    choose U V hUo hVo hAU hBV hUV hU'U hV'V using hext
    refine ⟨U, V, fun n ↦ (U n ∪ V n)ᶜ, fun n ↦
      ⟨hUo n, hVo n, (hUo n |>.union (hVo n)).isClosed_compl, hAU n, hBV n, hUV n,
        disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_left),
        disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_right),
        union_compl_self _⟩,
      eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp (hF_cov ▸ mem_univ x) with ⟨i, hxi⟩
    have hxW' : (⟨x, hxi⟩ : F i) ∈ ⋂ m, W' i m := mem_iInter.mpr fun m ↦ by
      let n := e.symm (i, m)
      have hn : e n = (i, m) := e.apply_symm_apply (i, m)
      have hxn : x ∉ U n ∪ V n := mem_iInter.mp hx n
      have hxi' : x ∈ F (e n).1 := by rw [hn]; exact hxi
      rcases (hpart' i m).2.2.2.2.2.2.2.2 ▸ mem_univ (⟨x, hxi⟩ : F i) with
        (hyU | hyV) | hyW
      · exfalso; apply hxn; left
        have hmem : (⟨x, hxi'⟩ : F (e n).1) ∈ U' (e n).1 (e n).2 := by
          revert hxi'
          rw [hn]
          exact fun _ ↦ hyU
        exact hU'U n ⟨⟨x, hxi'⟩, hmem, rfl⟩
      · exfalso; apply hxn; right
        have hmem : (⟨x, hxi'⟩ : F (e n).1) ∈ V' (e n).1 (e n).2 := by
          revert hxi'
          rw [hn]
          exact fun _ ↦ hyV
        exact hV'V n ⟨⟨x, hxi'⟩, hmem, rfl⟩
      · exact hyW
    rw [hinter' i] at hxW'
    exact hxW'

end CountableClosedSum

section LocallyFiniteAndSigmaLocallyFiniteSum

variable {X : Type*} [TopologicalSpace X]

private lemma isClosedEmbedding_codRestrict_of_isClosed {F M : Set X} (hF : IsClosed F)
    (hFM : F ⊆ M) :
    IsClosedEmbedding (Set.codRestrict (Subtype.val : F → X) M fun x ↦ hFM x.2) :=
  ⟨IsEmbedding.subtypeVal.codRestrict M fun x ↦ hFM x.2,
    (show range (Set.codRestrict (Subtype.val : F → X) M fun x ↦ hFM x.2) =
        (Subtype.val : M → X) ⁻¹' F by
      ext ⟨x, _⟩
      simp).symm ▸
      hF.preimage continuous_subtype_val⟩

private lemma isWeaklyInfiniteDim_iUnion_of_locallyFinite_pairwiseDisjoint_isClosed
    {ι : Type*} {E : ι → Set X} (hE_lf : LocallyFinite E)
    (hE_disj : Pairwise (Disjoint on E)) (hE_closed : ∀ i, IsClosed (E i))
    (hE_wid : ∀ i, IsWeaklyInfiniteDim (E i)) : IsWeaklyInfiniteDim (⋃ i, E i) := by
  let Z := (⋃ i, E i : Set X)
  let E' : ι → Set Z := fun i ↦ (Subtype.val : Z → X) ⁻¹' E i
  have hE'_closed : ∀ i, IsClosed (E' i) := fun i ↦ (hE_closed i).preimage continuous_subtype_val
  have hE'_lf : LocallyFinite E' := hE_lf.preimage_continuous continuous_subtype_val
  have hE'_disj : Pairwise (Disjoint on E') := fun i j hij ↦ (hE_disj hij).preimage Subtype.val
  have hE'_cov : (⋃ i, E' i) = univ := by
    rw [← preimage_iUnion, Subtype.coe_preimage_self]
  have hE'_open : ∀ i, IsOpen (E' i) := by
    intro i
    have hcompl : (E' i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), E' j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hzi ↦ ?_, ?_⟩
      · rcases mem_iUnion.mp (hE'_cov ▸ mem_univ z) with ⟨j, hzj⟩
        exact ⟨j, fun hji ↦ hzi (hji ▸ hzj), hzj⟩
      · rintro ⟨j, hji, hzj⟩ hzi
        exact (hE'_disj hji).le_bot ⟨hzj, hzi⟩
    rw [← isClosed_compl_iff, hcompl]
    exact (hE'_lf.subset fun _ ↦ iUnion_subset fun _ ↦ Subset.rfl).isClosed_iUnion fun j ↦
      isClosed_iUnion_of_finite fun _ ↦ hE'_closed j
  have hE'_wid : ∀ i, IsWeaklyInfiniteDim (E' i) := fun i ↦
    (Set.subtypePreimageHomeomorph (subset_iUnion E i)).isWeaklyInfiniteDim_iff.mpr (hE_wid i)
  intro A B hAB
  have hsub : ∀ i : ι, ∃ U' V' W' : ℕ → Set (E' i),
      (∀ n, IsOpen (U' n) ∧ IsOpen (V' n) ∧ IsClosed (W' n) ∧
        (Subtype.val : E' i → Z) ⁻¹' A n ⊆ U' n ∧
        (Subtype.val : E' i → Z) ⁻¹' B n ⊆ V' n ∧
        Disjoint (U' n) (V' n) ∧ Disjoint (U' n) (W' n) ∧ Disjoint (V' n) (W' n) ∧
        U' n ∪ V' n ∪ W' n = univ) ∧
      (⋂ n, W' n) = ∅ := fun i ↦
    hE'_wid i (fun n ↦ (Subtype.val : E' i → Z) ⁻¹' A n)
      (fun n ↦ (Subtype.val : E' i → Z) ⁻¹' B n) fun n ↦
      ⟨(hAB n).1.preimage continuous_subtype_val,
        (hAB n).2.1.preimage continuous_subtype_val,
        (hAB n).2.2.preimage Subtype.val⟩
  choose Ui Vi Wi hpart' hinter' using hsub
  let U : ℕ → Set Z := fun n ↦ ⋃ i, (Subtype.val : E' i → Z) '' Ui i n
  let V : ℕ → Set Z := fun n ↦ ⋃ i, (Subtype.val : E' i → Z) '' Vi i n
  let W : ℕ → Set Z := fun n ↦ ⋃ i, (Subtype.val : E' i → Z) '' Wi i n
  refine ⟨U, V, W, fun n ↦ ?_, eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
  · have hUo : IsOpen (U n) := isOpen_iUnion fun i ↦
      (hE'_open i).isOpenEmbedding_subtypeVal.isOpenMap _ (hpart' i n).1
    have hVo : IsOpen (V n) := isOpen_iUnion fun i ↦
      (hE'_open i).isOpenEmbedding_subtypeVal.isOpenMap _ (hpart' i n).2.1
    have hWc : IsClosed (W n) :=
      (hE'_lf.subset fun i ↦ Subtype.coe_image_subset (E' i) (Wi i n)).isClosed_iUnion fun i ↦
        (hE'_closed i).isClosedEmbedding_subtypeVal.isClosedMap _ (hpart' i n).2.2.1
    have hAU : A n ⊆ U n := fun z hzA ↦ by
      rcases mem_iUnion.mp (hE'_cov ▸ mem_univ z) with ⟨i, hzi⟩
      exact mem_iUnion.mpr ⟨i, ⟨⟨z, hzi⟩, (hpart' i n).2.2.2.1 hzA, rfl⟩⟩
    have hBV : B n ⊆ V n := fun z hzB ↦ by
      rcases mem_iUnion.mp (hE'_cov ▸ mem_univ z) with ⟨i, hzi⟩
      exact mem_iUnion.mpr ⟨i, ⟨⟨z, hzi⟩, (hpart' i n).2.2.2.2.1 hzB, rfl⟩⟩
    have hUV : Disjoint (U n) (V n) := Set.disjoint_left.mpr fun z hzU hzV ↦ by
      rcases mem_iUnion.mp hzU with ⟨i, y₁, hy₁, rfl⟩
      rcases mem_iUnion.mp hzV with ⟨j, y₂, hy₂, heq⟩
      have hij : i = j := by
        by_contra hne
        exact (hE'_disj hne).le_bot ⟨y₁.2, heq ▸ y₂.2⟩
      subst hij
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      exact (hpart' i n).2.2.2.2.2.1.le_bot ⟨hy₁, hy₂⟩
    have hUW : Disjoint (U n) (W n) := Set.disjoint_left.mpr fun z hzU hzW ↦ by
      rcases mem_iUnion.mp hzU with ⟨i, y₁, hy₁, rfl⟩
      rcases mem_iUnion.mp hzW with ⟨j, y₂, hy₂, heq⟩
      have hij : i = j := by
        by_contra hne
        exact (hE'_disj hne).le_bot ⟨y₁.2, heq ▸ y₂.2⟩
      subst hij
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      exact (hpart' i n).2.2.2.2.2.2.1.le_bot ⟨hy₁, hy₂⟩
    have hVW : Disjoint (V n) (W n) := Set.disjoint_left.mpr fun z hzV hzW ↦ by
      rcases mem_iUnion.mp hzV with ⟨i, y₁, hy₁, rfl⟩
      rcases mem_iUnion.mp hzW with ⟨j, y₂, hy₂, heq⟩
      have hij : i = j := by
        by_contra hne
        exact (hE'_disj hne).le_bot ⟨y₁.2, heq ▸ y₂.2⟩
      subst hij
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      exact (hpart' i n).2.2.2.2.2.2.2.1.le_bot ⟨hy₁, hy₂⟩
    have hcov : U n ∪ V n ∪ W n = univ := eq_univ_of_forall fun z ↦ by
      rcases mem_iUnion.mp (hE'_cov ▸ mem_univ z) with ⟨i, hzi⟩
      rcases (hpart' i n).2.2.2.2.2.2.2.2 ▸ mem_univ (⟨z, hzi⟩ : E' i) with
        (hyU | hyV) | hyW
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i, ⟨⟨z, hzi⟩, hyU, rfl⟩⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ⟨⟨z, hzi⟩, hyV, rfl⟩⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i, ⟨⟨z, hzi⟩, hyW, rfl⟩⟩)
    exact ⟨hUo, hVo, hWc, hAU, hBV, hUV, hUW, hVW, hcov⟩
  · rcases mem_iUnion.mp (hE'_cov ▸ mem_univ z) with ⟨i, hzi⟩
    have hzW' : (⟨z, hzi⟩ : E' i) ∈ ⋂ n, Wi i n := mem_iInter.mpr fun n ↦ by
      rcases mem_iUnion.mp (mem_iInter.mp hz n) with ⟨j, y, hyW, heq⟩
      have hij : i = j := by
        by_contra hne
        exact (hE'_disj hne).le_bot ⟨hzi, heq ▸ y.2⟩
      subst hij
      have hy : y = ⟨z, hzi⟩ := Subtype.ext heq
      rwa [← hy]
    rw [hinter' i] at hzW'
    exact hzW'

universe u in
private lemma exists_sigmaLocallyFinite_pairwiseDisjoint_isClosed_refinement
    [MetrizableSpace X] {ι : Type u} {F : ι → Set X}
    (hF_lf : LocallyFinite F) (hF_closed : ∀ i, IsClosed (F i)) :
    ∃ (α : ℕ → Type u) (D : ∀ n, α n → Set X),
      (∀ n, LocallyFinite (D n)) ∧
      (∀ n, Pairwise (Disjoint on D n)) ∧
      (∀ n a, IsClosed (D n a) ∧ ∃ i, D n a ⊆ F i) ∧
      (⋃ n, ⋃ a, D n a) = (⋃ i, F i) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let S (k : ℕ) := {s : Finset ι // s.card = k + 1}
  let I (k : ℕ) (s : S k) : Set X := ⋂ i ∈ s.1, F i
  have hI_closed (k : ℕ) (s : S k) : IsClosed (I k s) :=
    isClosed_biInter fun i _ ↦ hF_closed i
  have hI_lf (k : ℕ) : LocallyFinite (I k) := by
    intro x
    obtain ⟨t, ht_nhds, hfin⟩ := hF_lf x
    refine ⟨t, ht_nhds, ?_⟩
    have hsub : {s : S k | (I k s ∩ t).Nonempty} ⊆
        (Subtype.val : S k → Finset ι) ⁻¹'
          (hfin.toFinset.powersetCard (k + 1) : Set (Finset ι)) := by
      rintro s ⟨y, hyI, hyt⟩
      simp only [mem_preimage, Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun i his ↦ hfin.mem_toFinset.mpr ⟨y, mem_iInter₂.mp hyI i his, hyt⟩, s.2⟩
    exact ((hfin.toFinset.powersetCard (k + 1)).finite_toSet.preimage
      Subtype.val_injective.injOn).subset hsub
  let G (k : ℕ) : Set X := ⋃ s : S k, I k s
  have hG_closed (k : ℕ) : IsClosed (G k) := (hI_lf k).isClosed_iUnion (hI_closed k)
  have hG_anti : Antitone G := antitone_nat_of_succ_le fun k x hxG ↦ by
    rcases mem_iUnion.mp hxG with ⟨s, hxs⟩
    have hs_pos : 0 < s.1.card := by have := s.2; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hs_pos
    let s' : S k := ⟨s.1.erase i₀, by rw [Finset.card_erase_of_mem hi₀, s.2]; omega⟩
    exact mem_iUnion.mpr ⟨s', mem_iInter₂.mpr fun i hi ↦
      mem_iInter₂.mp hxs i (Finset.mem_of_mem_erase hi)⟩
  have hG_zero : G 0 = ⋃ i, F i := by
    ext x
    simp only [G, I, mem_iUnion]
    constructor
    · rintro ⟨s, hxs⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
      exact ⟨i, mem_iInter₂.mp hxs i (hi ▸ Finset.mem_singleton_self i)⟩
    · rintro ⟨i, hxi⟩
      refine ⟨⟨{i}, Finset.card_singleton i⟩, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      rwa [Finset.mem_singleton.mp hj]
  have hG_iInter : (⋂ k, G k) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    let T := (hF_lf.point_finite x).toFinset
    rcases mem_iUnion.mp (mem_iInter.mp hx T.card) with ⟨s, hxs⟩
    have hsub : s.1 ⊆ T := fun i hi ↦
      (hF_lf.point_finite x).mem_toFinset.mpr (mem_iInter₂.mp hxs i hi)
    have hle := Finset.card_le_card hsub
    have := s.2
    omega
  let H (k m : ℕ) : Set X :=
    if (G (k + 1)).Nonempty then {x : X | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x (G (k + 1))}
    else univ
  have hH_closed (k m : ℕ) : IsClosed (H k m) := by
    dsimp only [H]
    split_ifs
    · exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)
    · exact isClosed_univ
  have hH_sub (k m : ℕ) : H k m ⊆ (G (k + 1))ᶜ := by
    intro x hxH hxG
    have hne : (G (k + 1)).Nonempty := ⟨x, hxG⟩
    dsimp only [H] at hxH
    split_ifs at hxH
    change 1 / ((m : ℝ) + 1) ≤ Metric.infDist x (G (k + 1)) at hxH
    have hzero : Metric.infDist x (G (k + 1)) = 0 := Metric.infDist_zero_of_mem hxG
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hH_cov (k : ℕ) : (⋃ m, H k m) = (G (k + 1))ᶜ := by
    ext x
    simp only [mem_iUnion, mem_compl_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ hH_sub k m hm, fun hx ↦ ?_⟩
    by_cases hne : (G (k + 1)).Nonempty
    · have hpos : 0 < Metric.infDist x (G (k + 1)) :=
        ((hG_closed (k + 1)).notMem_iff_infDist_pos hne).mp hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨m, ?_⟩
      dsimp only [H]
      split_ifs
      exact hm.le
    · refine ⟨0, ?_⟩
      dsimp only [H]
      split_ifs
      exact mem_univ x
  let α (n : ℕ) := S (Nat.unpair n).1
  let D (n : ℕ) (s : α n) : Set X :=
    G (Nat.unpair n).1 ∩ H (Nat.unpair n).1 (Nat.unpair n).2 ∩ I (Nat.unpair n).1 s
  refine ⟨α, D, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hI_lf (Nat.unpair n).1).subset fun (_ : α n) ↦ inter_subset_right
  · intro n s₁ s₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    let k := (Nat.unpair n).1
    have hsub_union : s₁.1 ⊆ s₁.1 ∪ s₂.1 := Finset.subset_union_left
    have hne_union : s₁.1 ≠ s₁.1 ∪ s₂.1 := by
      intro heq
      have hs₂₁ : s₂.1 ⊆ s₁.1 := heq ▸ Finset.subset_union_right
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hs₂₁ (by rw [s₁.2, s₂.2])).symm)
    have hlt : k + 1 < (s₁.1 ∪ s₂.1).card := by
      have hcard := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub_union, hne_union⟩)
      have := s₁.2
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    have hxG : x ∈ G (k + 1) := by
      refine mem_iUnion.mpr ⟨⟨t, ht_card⟩, mem_iInter₂.mpr fun i hi ↦ ?_⟩
      rcases Finset.mem_union.mp (ht_sub hi) with hi₁ | hi₂
      · exact mem_iInter₂.mp hx₁.2 i hi₁
      · exact mem_iInter₂.mp hx₂.2 i hi₂
    exact hH_sub k (Nat.unpair n).2 hx₁.1.2 hxG
  · intro n s
    refine ⟨((hG_closed _).inter (hH_closed _ _)).inter (hI_closed _ s), ?_⟩
    have hs_pos : 0 < s.1.card := by have := s.2; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hs_pos
    exact ⟨i₀, fun x hx ↦ mem_iInter₂.mp hx.2 i₀ hi₀⟩
  · ext x
    constructor
    · intro hxD
      rcases mem_iUnion.mp hxD with ⟨n, hxDn⟩
      rcases mem_iUnion.mp hxDn with ⟨_, hx⟩
      rw [← hG_zero]
      exact hG_anti (Nat.zero_le _) hx.1.1
    · intro hxF
      have hxG0 : x ∈ G 0 := hG_zero ▸ hxF
      have hex : ∃ k : ℕ, x ∉ G (k + 1) := by
        by_contra hall
        push Not at hall
        have hmem : x ∈ ⋂ k, G k := mem_iInter.mpr fun k ↦ by
          cases k with
          | zero => exact hxG0
          | succ k => exact hall k
        rw [hG_iInter] at hmem
        exact hmem
      let k := Nat.find hex
      have hxk1 : x ∉ G (k + 1) := Nat.find_spec hex
      have hxk : x ∈ G k := by
        dsimp only [k]
        rcases hk : Nat.find hex with _ | k'
        · exact hxG0
        · have hnot := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k')
          push Not at hnot
          exact hnot
      have hxH : x ∈ ⋃ m, H k m := by rw [hH_cov k]; exact hxk1
      rcases mem_iUnion.mp hxH with ⟨m, hxm⟩
      rcases mem_iUnion.mp hxk with ⟨s, hxs⟩
      refine mem_iUnion.mpr ⟨Nat.pair k m, mem_iUnion.mpr ?_⟩
      have hunp : Nat.unpair (Nat.pair k m) = (k, m) := Nat.unpair_pair k m
      refine ⟨⟨s.1, by rw [hunp]; exact s.2⟩, ?_⟩
      dsimp only [D]
      simp only [hunp]
      exact ⟨⟨hxk, hxm⟩, hxs⟩

/-- **Locally finite closed sum theorem** for `IsWeaklyInfiniteDim`: if $X$ is metrizable and
covered by a locally finite family of closed weakly infinite-dimensional subspaces, then $X$ is
weakly infinite-dimensional. -/
theorem LocallyFinite.isWeaklyInfiniteDim_of_isClosed_cover [MetrizableSpace X]
    {ι : Type*} {F : ι → Set X} (hF_lf : LocallyFinite F)
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_wid : ∀ i, IsWeaklyInfiniteDim (F i)) : IsWeaklyInfiniteDim X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨α, D, hD_lf, hD_disj, hD_prop, hD_cov⟩ :=
    exists_sigmaLocallyFinite_pairwiseDisjoint_isClosed_refinement hF_lf hF_closed
  let K (n : ℕ) : Set X := ⋃ a, D n a
  have hK_closed (n : ℕ) : IsClosed (K n) := (hD_lf n).isClosed_iUnion fun a ↦ (hD_prop n a).1
  have hK_wid (n : ℕ) : IsWeaklyInfiniteDim (K n) := by
    refine isWeaklyInfiniteDim_iUnion_of_locallyFinite_pairwiseDisjoint_isClosed
      (hD_lf n) (hD_disj n) (fun a ↦ (hD_prop n a).1) fun a ↦ ?_
    obtain ⟨i, hsub⟩ := (hD_prop n a).2
    exact (isClosedEmbedding_codRestrict_of_isClosed (hD_prop n a).1 hsub).isWeaklyInfiniteDim
      (hF_wid i)
  exact isWeaklyInfiniteDim_of_countable_isClosed_cover hK_closed (hD_cov.trans hF_cov) hK_wid

/-- **$\sigma$-Locally finite closed sum theorem** for `IsWeaklyInfiniteDim`: if $X$ is
metrizable and covered by a countable union of locally finite families of closed weakly
infinite-dimensional subspaces, then $X$ is weakly infinite-dimensional. -/
theorem isWeaklyInfiniteDim_of_sigmaLocallyFinite_isClosed_cover [MetrizableSpace X]
    {ι : Type*} {F : ℕ → ι → Set X} (hF_lf : ∀ n, LocallyFinite (F n))
    (hF_prop : ∀ n i, IsClosed (F n i) ∧ IsWeaklyInfiniteDim (F n i))
    (hF_cov : (⋃ n, ⋃ i, F n i) = univ) : IsWeaklyInfiniteDim X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let G (n : ℕ) : Set X := ⋃ i, F n i
  have hG_closed (n : ℕ) : IsClosed (G n) := (hF_lf n).isClosed_iUnion fun i ↦ (hF_prop n i).1
  have hG_wid (n : ℕ) : IsWeaklyInfiniteDim (G n) := by
    let F' : ι → Set (G n) := fun i ↦ (Subtype.val : G n → X) ⁻¹' F n i
    have hF'_lf : LocallyFinite F' := (hF_lf n).preimage_continuous continuous_subtype_val
    have hF'_closed : ∀ i, IsClosed (F' i) := fun i ↦
      (hF_prop n i).1.preimage continuous_subtype_val
    have hF'_cov : (⋃ i, F' i) = univ := by
      rw [← preimage_iUnion, Subtype.coe_preimage_self]
    have hF'_wid : ∀ i, IsWeaklyInfiniteDim (F' i) := fun i ↦
      (Set.subtypePreimageHomeomorph (subset_iUnion (F n) i)).isWeaklyInfiniteDim_iff.mpr
        (hF_prop n i).2
    exact hF'_lf.isWeaklyInfiniteDim_of_isClosed_cover hF'_closed hF'_cov hF'_wid
  exact isWeaklyInfiniteDim_of_countable_isClosed_cover hG_closed hF_cov hG_wid

end LocallyFiniteAndSigmaLocallyFiniteSum

section ClosedBoundedFiberPreimage

private lemma exists_infinite_fiber_of_finite_range
    {α : Type*} {s : Set ℕ} {t : Set α} (ht : t.Finite)
    (hs : s.Infinite) (g : ℕ → α) (hg : ∀ n ∈ s, g n ∈ t) :
    ∃ a ∈ t, {n ∈ s | g n = a}.Infinite := by
  by_contra hno
  push Not at hno
  have hfin_s : s.Finite := by
    have hsub : s ⊆ ⋃ a ∈ ht.toFinset, {n ∈ s | g n = a} := fun n hns ↦
      mem_iUnion₂.mpr ⟨g n, ht.mem_toFinset.mpr (hg n hns), hns, rfl⟩
    exact (ht.toFinset.finite_toSet.biUnion fun a ha ↦
      hno a (ht.mem_toFinset.mp ha)).subset hsub
  exact hs hfin_s

private lemma exists_subseq_tendsto_of_tendsto_map
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite)
    {x : ℕ → X} {y : Y} (hlim : Tendsto (f ∘ x) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) ∧ f x₀ = y := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  by_cases hinf : {n : ℕ | x n ∈ f ⁻¹' {y}}.Infinite
  · obtain ⟨x₀, hx₀_fib, hx₀_inf⟩ :=
      exists_infinite_fiber_of_finite_range (hf_fin y) hinf x fun _ hn ↦ hn
    have hfreq : ∃ᶠ n in atTop, x n = x₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (hx₀_inf.mono fun _ hn ↦ (Set.mem_sep_iff.mp hn).2)
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hfreq
    refine ⟨φ, x₀, hφ_mono, ?_, hx₀_fib⟩
    have hconst : x ∘ φ = fun _ ↦ x₀ := funext hφ_eq
    rw [hconst]
    exact tendsto_const_nhds
  · rw [Set.not_infinite] at hinf
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, x n ∉ f ⁻¹' {y} := by
      rcases ({n : ℕ | x n ∈ f ⁻¹' {y}}).eq_empty_or_nonempty with hemp | hne
      · refine ⟨0, fun n _ hn ↦ ?_⟩
        have : n ∈ ({n : ℕ | x n ∈ f ⁻¹' {y}} : Set ℕ) := hn
        rw [hemp] at this
        exact this
      · refine ⟨hinf.toFinset.max' (hinf.toFinset_nonempty.mpr hne) + 1,
          fun n hn hmem ↦ ?_⟩
        have hmem' : n ∈ hinf.toFinset := hinf.mem_toFinset.mpr hmem
        have hle := Finset.le_max' hinf.toFinset n hmem'
        omega
    by_contra hno
    push Not at hno
    let S : Set X := range (fun k : ℕ ↦ x (k + N))
    have hflim : Tendsto (fun k : ℕ ↦ f (x (k + N))) atTop (𝓝 y) :=
      hlim.comp (tendsto_add_atTop_nat N)
    have hS_closed : IsClosed S := by
      refine IsSeqClosed.isClosed fun u z huS huz ↦ ?_
      choose m hm using huS
      by_cases hm_inf : (range m).Infinite
      · have hstep : ∀ k₀ : ℕ, ∃ k : ℕ, k₀ < k ∧ m k₀ < m k := by
          intro k₀
          let B : Set ℕ := {k : ℕ | m k ≤ m k₀}
          have hB_img_fin : (m '' B).Finite :=
            (Set.finite_Iic (m k₀)).subset (by rintro _ ⟨k, hkB, rfl⟩; exact hkB)
          have hB_compl_inf : Bᶜ.Infinite := by
            intro hBc_fin
            have htot : (range m).Finite := by
              have hsub : range m ⊆ m '' B ∪ m '' Bᶜ := by
                intro y' hy'
                rcases mem_range.mp hy' with ⟨k, hk⟩
                by_cases hkB : k ∈ B
                · exact Or.inl ⟨k, hkB, hk⟩
                · exact Or.inr ⟨k, hkB, hk⟩
              exact (hB_img_fin.union (hBc_fin.image m)).subset hsub
            exact hm_inf htot
          have hnot_sub : ¬ Bᶜ ⊆ Set.Iic k₀ := fun hsub ↦
            hB_compl_inf ((Set.finite_Iic k₀).subset hsub)
          rw [Set.not_subset] at hnot_sub
          rcases hnot_sub with ⟨k, hkBc, hk_not_le⟩
          have hmk : m k₀ < m k := Nat.lt_of_not_le hkBc
          have hkk : k₀ < k := Nat.lt_of_not_le hk_not_le
          exact ⟨k, hkk, hmk⟩
        let ψ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
        have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦
          (hstep (ψ r)).choose_spec.1
        have hmψ_mono : StrictMono (m ∘ ψ) := strictMono_nat_of_lt_succ fun r ↦
          (hstep (ψ r)).choose_spec.2
        let φ : ℕ → ℕ := fun k ↦ m (ψ k) + N
        have hφ_mono : StrictMono φ := fun a b hab ↦
          Nat.add_lt_add_right (hmψ_mono hab) N
        have hxφ_eq : x ∘ φ = u ∘ ψ := funext fun k ↦ by
          have hmk : x (m (ψ k) + N) = u (ψ k) := hm (ψ k)
          exact hmk
        have hlim' : Tendsto (x ∘ φ) atTop (𝓝 z) := by
          rw [hxφ_eq]
          exact huz.comp hψ_mono.tendsto_atTop
        have hfz_eq : f z = y := tendsto_nhds_unique
          (hf_cont.continuousAt.tendsto.comp hlim')
          (hflim.comp hmψ_mono.tendsto_atTop)
        exact absurd hfz_eq (hno φ z hφ_mono hlim')
      · rw [Set.not_infinite] at hm_inf
        obtain ⟨m₀, _, hm₀_inf⟩ :=
          exists_infinite_fiber_of_finite_range hm_inf Set.infinite_univ m fun k _ ↦
            mem_range_self k
        have hfreq : ∃ᶠ k in atTop, m k = m₀ :=
          Nat.frequently_atTop_iff_infinite.mpr (hm₀_inf.mono fun _ hn ↦ (Set.mem_sep_iff.mp hn).2)
        obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hfreq
        have huψ_eq : u ∘ ψ = fun _ ↦ x (m₀ + N) := funext fun k ↦ by
          dsimp only [Function.comp]
          rw [← hm (ψ k), hψ_eq k]
        have hlim_const : Tendsto (u ∘ ψ) atTop (𝓝 z) := huz.comp hψ_mono.tendsto_atTop
        rw [huψ_eq] at hlim_const
        have hzeq : x (m₀ + N) = z :=
          tendsto_nhds_unique (tendsto_const_nhds (x := x (m₀ + N))) hlim_const
        exact ⟨m₀, hzeq⟩
    have hfS_closed : IsClosed (f '' S) := hf_closed S hS_closed
    have hy_mem : y ∈ f '' S := hfS_closed.mem_of_tendsto hflim
      (Filter.Eventually.of_forall fun k ↦ ⟨x (k + N), ⟨k, rfl⟩, rfl⟩)
    rcases hy_mem with ⟨_, ⟨k, rfl⟩, hfk⟩
    exact hN (k + N) (Nat.le_add_left N k) hfk

private lemma isClosed_sep_fiber_ge_pow
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (n : ℕ) :
    IsClosed {x : X | ∃ x' ∈ f ⁻¹' {f x}, (1 / 2 : ℝ) ^ n ≤ dist x x'} := by
  refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
  choose v hfv hdist using hu
  have hflim : Tendsto (f ∘ v) atTop (𝓝 (f x)) := by
    have heq : f ∘ v = f ∘ u := funext hfv
    rw [heq]
    exact hf_cont.continuousAt.tendsto.comp hux
  obtain ⟨φ, x', hφ_mono, hvx', hfx'⟩ :=
    exists_subseq_tendsto_of_tendsto_map hf_cont hf_closed hf_fin hflim
  have hux' : Tendsto (u ∘ φ) atTop (𝓝 x) := hux.comp hφ_mono.tendsto_atTop
  have hdlim : Tendsto (fun m ↦ dist (u (φ m)) (v (φ m))) atTop (𝓝 (dist x x')) :=
    hux'.dist hvx'
  exact ⟨x', hfx', ge_of_tendsto' hdlim fun m ↦ hdist (φ m)⟩

private lemma exists_locallyFinite_isClosed_cover_closedBall
    {X : Type*} [MetricSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ F : X → Set X, LocallyFinite F ∧ (∀ x, IsClosed (F x)) ∧
      (⋃ x, F x) = univ ∧ ∀ x, F x ⊆ Metric.closedBall x r := by
  obtain ⟨U, hUo, hU_cov, hU_lf, hU_sub⟩ := _root_.precise_refinement
    (fun x : X ↦ Metric.ball x r) (fun _ ↦ Metric.isOpen_ball)
    (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨fun x ↦ closure (U x), hU_lf.closure, fun _ ↦ isClosed_closure, ?_, fun x ↦ ?_⟩
  · refine eq_univ_of_forall fun y ↦ ?_
    rcases mem_iUnion.mp (hU_cov ▸ mem_univ y) with ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨x, subset_closure hx⟩
  · exact Metric.isClosed_closedBall.closure_subset_iff.mpr
      ((hU_sub x).trans Metric.ball_subset_closedBall)

/-- **Closed bounded-fiber preimage theorem** for `IsWeaklyInfiniteDim` (Engelking Theorem
6.1.12): if $f : X \to Y$ is a continuous closed map between metrizable spaces whose fibers
$f^{-1}(y)$ are finite of uniformly bounded cardinality $|f^{-1}(y)| \le k$, and $Y$ is weakly
infinite-dimensional, then $X$ is weakly infinite-dimensional. -/
theorem IsWeaklyInfiniteDim.of_isClosedMap_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fib : ∃ k : ℕ, ∀ y : Y, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ k)
    (hY : IsWeaklyInfiniteDim Y) : IsWeaklyInfiniteDim X := by
  rcases hf_fib with ⟨k, hk⟩
  induction k generalizing X Y with
  | zero =>
    have : IsEmpty X := ⟨fun x ↦ by
      have h1 : 1 ≤ (f ⁻¹' {f x}).ncard := (Set.ncard_pos (hk (f x)).1).mpr ⟨x, rfl⟩
      have h0 := (hk (f x)).2
      omega⟩
    exact isWeaklyInfiniteDim_of_isEmpty
  | succ k ih =>
    cases k with
    | zero =>
      have hf_inj : Function.Injective f := fun x₁ x₂ hfx ↦ by
        have hsub : ({x₁, x₂} : Set X) ⊆ f ⁻¹' {f x₁} := by
          rintro z (rfl | rfl)
          · rfl
          · exact hfx.symm
        have hle := (Set.ncard_le_ncard hsub (hk (f x₁)).1).trans (hk (f x₁)).2
        by_contra hne
        rw [Set.ncard_pair hne] at hle
        omega
      have hf_emb : IsClosedEmbedding f :=
        IsClosedEmbedding.of_continuous_injective_isClosedMap hf_cont hf_inj hf_closed
      exact hf_emb.isWeaklyInfiniteDim hY
    | succ k =>
      let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
      let E (n : ℕ) : Set X :=
        {x : X | ∃ x' ∈ f ⁻¹' {f x}, (1 / 2 : ℝ) ^ n ≤ dist x x'}
      have hE_closed (n : ℕ) : IsClosed (E n) :=
        isClosed_sep_fiber_ge_pow hf_cont hf_closed (fun y ↦ (hk y).1) n
      have hE_wid (n : ℕ) : IsWeaklyInfiniteDim (E n) := by
        obtain ⟨F, hF_lf, hF_closed, hF_cov, hF_ball⟩ :=
          exists_locallyFinite_isClosed_cover_closedBall (X := X)
            (r := (1 / 2 : ℝ) ^ n / 3) (by positivity)
        let G : X → Set (E n) := fun x ↦ (Subtype.val : E n → X) ⁻¹' F x
        have hG_lf : LocallyFinite G := hF_lf.preimage_continuous continuous_subtype_val
        have hG_closed : ∀ x, IsClosed (G x) := fun x ↦
          (hF_closed x).preimage continuous_subtype_val
        have hG_cov : (⋃ x, G x) = univ := by
          rw [← preimage_iUnion, hF_cov, preimage_univ]
        have hG_wid : ∀ x, IsWeaklyInfiniteDim (G x) := by
          intro x
          let g : G x → Y := fun z ↦ f z.1.1
          have hg_cont : Continuous g :=
            hf_cont.comp (continuous_subtype_val.comp continuous_subtype_val)
          have hGx_emb : IsClosedEmbedding (fun z : G x ↦ (z.1.1 : X)) :=
            (hE_closed n).isClosedEmbedding_subtypeVal.comp
              (hG_closed x).isClosedEmbedding_subtypeVal
          have hg_closed : IsClosedMap g := hf_closed.comp hGx_emb.isClosedMap
          have hg_fib : ∀ y : Y, (g ⁻¹' {y}).Finite ∧ (g ⁻¹' {y}).ncard ≤ k + 1 := by
            intro y
            let valG : G x → X := fun z ↦ z.1.1
            have hvalG_inj : Function.Injective valG := fun z₁ z₂ h ↦
              Subtype.ext (Subtype.ext h)
            have himg : valG '' (g ⁻¹' {y}) = f ⁻¹' {y} ∩ (E n ∩ F x) := by
              ext z
              simp only [valG, g, mem_image, mem_preimage, mem_singleton_iff, mem_inter_iff]
              constructor
              · rintro ⟨⟨⟨z', hzE⟩, hzF⟩, hfz, rfl⟩
                exact ⟨hfz, hzE, hzF⟩
              · rintro ⟨hfz, hzE, hzF⟩
                exact ⟨⟨⟨z, hzE⟩, hzF⟩, hfz, rfl⟩
            have hfin : (g ⁻¹' {y}).Finite :=
              Set.Finite.of_finite_image (by rw [himg]; exact (hk y).1.inter_of_left _)
                hvalG_inj.injOn
            refine ⟨hfin, ?_⟩
            rw [← Set.ncard_image_of_injective _ hvalG_inj, himg]
            rcases (f ⁻¹' {y} ∩ (E n ∩ F x)).eq_empty_or_nonempty with
              hemp | ⟨z₀, hz₀_fib, hz₀E, hz₀F⟩
            · rw [hemp, Set.ncard_empty]
              exact Nat.zero_le _
            · obtain ⟨z', hz'_fib, hdist_ge⟩ := hz₀E
              have hz'_fib_y : z' ∈ f ⁻¹' {y} := by
                rw [mem_preimage, mem_singleton_iff] at hz₀_fib hz'_fib ⊢
                exact hz'_fib.trans hz₀_fib
              have hz'_notF : z' ∉ F x := by
                intro hz'F
                have hd1 : dist z₀ x ≤ (1 / 2 : ℝ) ^ n / 3 :=
                  Metric.mem_closedBall.mp (hF_ball x hz₀F)
                have hd2 : dist z' x ≤ (1 / 2 : ℝ) ^ n / 3 :=
                  Metric.mem_closedBall.mp (hF_ball x hz'F)
                have htri : dist z₀ z' ≤ dist z₀ x + dist z' x := dist_triangle_right z₀ z' x
                have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
                linarith
              have hsub : f ⁻¹' {y} ∩ (E n ∩ F x) ⊆ (f ⁻¹' {y}) \ {z'} := by
                rintro z ⟨hfz, _, hzF⟩
                refine ⟨hfz, fun heq ↦ hz'_notF ?_⟩
                rw [mem_singleton_iff] at heq
                rwa [← heq]
              have hcard_diff : ((f ⁻¹' {y}) \ {z'}).ncard ≤ k + 1 := by
                rw [Set.ncard_sdiff_singleton_of_mem hz'_fib_y]
                have := (hk y).2
                omega
              exact (Set.ncard_le_ncard hsub ((hk y).1.sdiff)).trans hcard_diff
          exact ih hg_cont hg_closed hY hg_fib
        exact hG_lf.isWeaklyInfiniteDim_of_isClosed_cover hG_closed hG_cov hG_wid
      have hZ_wid : ∀ {F : Set X}, IsClosed F → F ⊆ (⋃ n, E n)ᶜ → IsWeaklyInfiniteDim F := by
        intro F hF_closed hF_sub
        let g : F → Y := fun z ↦ f z.1
        have hg_cont : Continuous g := hf_cont.comp continuous_subtype_val
        have hg_closed : IsClosedMap g :=
          hf_closed.comp hF_closed.isClosedEmbedding_subtypeVal.isClosedMap
        have hg_inj : Function.Injective g := by
          intro z₁ z₂ hfg
          by_contra hne
          have hval_ne : z₁.1 ≠ z₂.1 := fun heq ↦ hne (Subtype.ext heq)
          have hd_pos : 0 < dist z₁.1 z₂.1 := dist_pos.mpr hval_ne
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : (1 / 2 : ℝ) < 1)
          have hz₁E : z₁.1 ∈ E n := ⟨z₂.1, hfg.symm, hn.le⟩
          exact hF_sub z₁.2 (mem_iUnion.mpr ⟨n, hz₁E⟩)
        have hg_emb : IsClosedEmbedding g :=
          IsClosedEmbedding.of_continuous_injective_isClosedMap hg_cont hg_inj hg_closed
        exact hg_emb.isWeaklyInfiniteDim hY
      intro A B hAB
      have hE_part : ∀ n : ℕ, ∃ (UE VE WE : ℕ → Set (E n)),
          (∀ r, IsOpen (UE r) ∧ IsOpen (VE r) ∧ IsClosed (WE r) ∧
            (Subtype.val : E n → X) ⁻¹' A (2 * Nat.pair n r) ⊆ UE r ∧
            (Subtype.val : E n → X) ⁻¹' B (2 * Nat.pair n r) ⊆ VE r ∧
            Disjoint (UE r) (VE r) ∧ Disjoint (UE r) (WE r) ∧ Disjoint (VE r) (WE r) ∧
            UE r ∪ VE r ∪ WE r = univ) ∧
          (⋂ r, WE r) = ∅ := fun n ↦
        hE_wid n
          (fun r ↦ (Subtype.val : E n → X) ⁻¹' A (2 * Nat.pair n r))
          (fun r ↦ (Subtype.val : E n → X) ⁻¹' B (2 * Nat.pair n r))
          fun r ↦ ⟨(hAB (2 * Nat.pair n r)).1.preimage continuous_subtype_val,
            (hAB (2 * Nat.pair n r)).2.1.preimage continuous_subtype_val,
            (hAB (2 * Nat.pair n r)).2.2.preimage Subtype.val⟩
      choose UE VE WE hpartE hinterE using hE_part
      have hextE : ∀ p : ℕ, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
          A (2 * p) ⊆ U ∧ B (2 * p) ⊆ V ∧ Disjoint U V ∧
          (Subtype.val : E (Nat.unpair p).1 → X) '' UE (Nat.unpair p).1 (Nat.unpair p).2 ⊆ U ∧
          (Subtype.val : E (Nat.unpair p).1 → X) '' VE (Nat.unpair p).1 (Nat.unpair p).2 ⊆ V := by
        intro p
        let n := (Nat.unpair p).1
        let r := (Nat.unpair p).2
        have hp_eq : 2 * Nat.pair n r = 2 * p := by
          dsimp only [n, r]
          rw [Nat.pair_unpair]
        refine exists_isOpen_sep_of_isClosed_subset (hE_closed n) (hAB (2 * p)).1
          (hAB (2 * p)).2.1 (hAB (2 * p)).2.2
          (hpartE n r).1 (hpartE n r).2.1 ?_ ?_ (hpartE n r).2.2.2.2.2.1
        · rw [← hp_eq]; exact (hpartE n r).2.2.2.1
        · rw [← hp_eq]; exact (hpartE n r).2.2.2.2.1
      choose U₀ V₀ hU₀o hV₀o hAU₀ hBV₀ hU₀V₀ hUE_U₀ hVE_V₀ using hextE
      let F : Set X := ⋂ p : ℕ, (U₀ p ∪ V₀ p)ᶜ
      have hF_closed : IsClosed F :=
        isClosed_iInter fun p ↦ ((hU₀o p).union (hV₀o p)).isClosed_compl
      have hF_sub : F ⊆ (⋃ n, E n)ᶜ := by
        intro x hxF hxE
        rcases mem_iUnion.mp hxE with ⟨n, hxEn⟩
        have hxW : (⟨x, hxEn⟩ : E n) ∈ ⋂ r, WE n r := mem_iInter.mpr fun r ↦ by
          let p := Nat.pair n r
          have hxp : x ∉ U₀ p ∪ V₀ p := mem_iInter.mp hxF p
          have hunp : Nat.unpair p = (n, r) := Nat.unpair_pair n r
          rcases (hpartE n r).2.2.2.2.2.2.2.2 ▸ mem_univ (⟨x, hxEn⟩ : E n) with
            (hyU | hyV) | hyW
          · refine False.elim (hxp (Or.inl (hUE_U₀ p ?_)))
            dsimp only [p] at hunp ⊢
            rw [hunp]
            exact ⟨⟨x, hxEn⟩, hyU, rfl⟩
          · refine False.elim (hxp (Or.inr (hVE_V₀ p ?_)))
            dsimp only [p] at hunp ⊢
            rw [hunp]
            exact ⟨⟨x, hxEn⟩, hyV, rfl⟩
          · exact hyW
        rw [hinterE n] at hxW
        exact hxW
      obtain ⟨UF, VF, WF, hpartF, hinterF⟩ := hZ_wid hF_closed hF_sub
        (fun r ↦ (Subtype.val : F → X) ⁻¹' A (2 * r + 1))
        (fun r ↦ (Subtype.val : F → X) ⁻¹' B (2 * r + 1))
        fun r ↦ ⟨(hAB (2 * r + 1)).1.preimage continuous_subtype_val,
          (hAB (2 * r + 1)).2.1.preimage continuous_subtype_val,
          (hAB (2 * r + 1)).2.2.preimage Subtype.val⟩
      have hextF : ∀ r : ℕ, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
          A (2 * r + 1) ⊆ U ∧ B (2 * r + 1) ⊆ V ∧ Disjoint U V ∧
          (Subtype.val : F → X) '' UF r ⊆ U ∧ (Subtype.val : F → X) '' VF r ⊆ V := fun r ↦
        exists_isOpen_sep_of_isClosed_subset hF_closed (hAB (2 * r + 1)).1 (hAB (2 * r + 1)).2.1
          (hAB (2 * r + 1)).2.2 (hpartF r).1 (hpartF r).2.1 (hpartF r).2.2.2.1
          (hpartF r).2.2.2.2.1 (hpartF r).2.2.2.2.2.1
      choose U₁ V₁ hU₁o hV₁o hAU₁ hBV₁ hU₁V₁ hUF_U₁ hVF_V₁ using hextF
      let U : ℕ → Set X := fun m ↦ if m % 2 = 0 then U₀ (m / 2) else U₁ (m / 2)
      let V : ℕ → Set X := fun m ↦ if m % 2 = 0 then V₀ (m / 2) else V₁ (m / 2)
      refine ⟨U, V, fun m ↦ (U m ∪ V m)ᶜ, fun m ↦ ?_, eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
      · dsimp only [U, V]
        split_ifs with hmod
        · have hm2 : 2 * (m / 2) = m := by omega
          refine ⟨hU₀o (m / 2), hV₀o (m / 2), ((hU₀o (m / 2)).union (hV₀o (m / 2))).isClosed_compl,
            ?_, ?_, hU₀V₀ (m / 2),
            disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_left),
            disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_right),
            union_compl_self _⟩
          · conv_lhs => rw [← hm2]
            exact hAU₀ (m / 2)
          · conv_lhs => rw [← hm2]
            exact hBV₀ (m / 2)
        · have hm2 : 2 * (m / 2) + 1 = m := by omega
          refine ⟨hU₁o (m / 2), hV₁o (m / 2), ((hU₁o (m / 2)).union (hV₁o (m / 2))).isClosed_compl,
            ?_, ?_, hU₁V₁ (m / 2),
            disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_left),
            disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_right),
            union_compl_self _⟩
          · conv_lhs => rw [← hm2]
            exact hAU₁ (m / 2)
          · conv_lhs => rw [← hm2]
            exact hBV₁ (m / 2)
      · have hxF : x ∈ F := mem_iInter.mpr fun p ↦ by
          have h2p := mem_iInter.mp hx (2 * p)
          have hmod : (2 * p) % 2 = 0 := by omega
          have hdiv : (2 * p) / 2 = p := by omega
          dsimp only [U, V] at h2p
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
            ite_eq_left_iff.mpr fun h ↦ absurd hmod h, hdiv] at h2p
          exact h2p
        have hxWF : (⟨x, hxF⟩ : F) ∈ ⋂ r, WF r := mem_iInter.mpr fun r ↦ by
          have h2r := mem_iInter.mp hx (2 * r + 1)
          have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * r + 1) / 2 = r := by omega
          dsimp only [U, V] at h2r
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmod, hdiv] at h2r
          rcases (hpartF r).2.2.2.2.2.2.2.2 ▸ mem_univ (⟨x, hxF⟩ : F) with
            (hyU | hyV) | hyW
          · exact False.elim (h2r (Or.inl (hUF_U₁ r ⟨⟨x, hxF⟩, hyU, rfl⟩)))
          · exact False.elim (h2r (Or.inr (hVF_V₁ r ⟨⟨x, hxF⟩, hyV, rfl⟩)))
          · exact hyW
        rw [hinterF] at hxWF
        exact hxWF

end ClosedBoundedFiberPreimage
