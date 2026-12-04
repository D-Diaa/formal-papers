module

public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.BasisExchange

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Topology.Compactness.Compact

/-!
# Edmonds–Nash-Williams Indexed Matroid Union and Matroid Intersection

This module develops the general finite-indexed matroid union for arbitrary families of finitary
matroids on a common ground universe, proves the exact Edmonds–Nash-Williams extended-rank formula
on arbitrary (possibly infinite) subsets, establishes the disjoint-bases criterion, and deduces
Edmonds' two-matroid intersection min-max theorem from matroid union and Whitney duality.

## Main declarations

- **Indexed matroid union**:
  `Matroid.indexedUnion`, `Matroid.indexedUnion_ground`, `Matroid.indexedUnion_indep_iff`,
  `Matroid.indexedUnion_indep_iff_pairwiseDisjoint`, `Matroid.instFinitaryIndexedUnion`,
  `Matroid.instFiniteIndexedUnion`, `Matroid.instRankFiniteIndexedUnion`,
  `Matroid.indexedUnion_eq_finUnion`, `Matroid.indexedUnion_empty`,
  `Matroid.indexedUnion_unique`, `Matroid.indexedUnion_comp_equiv`,
  `Matroid.indexedUnion_fin_two`, `Matroid.indexedUnion_bool`, `Matroid.indexedUnion_restrict`.
- **Edmonds–Nash-Williams rank formula**:
  `Matroid.indexedUnion_eRk_le`, `Matroid.exists_indexedUnion_eRk_eq`,
  `Matroid.indexedUnion_eRk_eq`, `Matroid.indexedUnion_eRank_eq`,
  `Matroid.indexedUnion_rk_eq_of_finite`, `Matroid.indexedUnion_rk_eq`.
- **Disjoint-bases criterion**:
  `Matroid.indexedUnion_eRank_le_sum`, `Matroid.indexedUnion_isBase_of_pairwiseDisjoint_isBase`,
  `Matroid.indexedUnion_rank_eq_sum_iff`.
- **Edmonds matroid intersection via matroid union**:
  `Matroid.exists_common_indep_add_dual_rank_eq_indexedUnion_rank`,
  `Matroid.edmonds_matroid_intersection_minMax`,
  `Matroid.edmonds_matroid_intersection_eRk_minMax`.
- **Non-vacuity and sharpness witnesses**:
  `Matroid.exists_indexedUnion_strict_subadd_fin_four`,
  `Matroid.exists_edmonds_intersection_strict_lt_rank_fin_four`,
  `Matroid.exists_indexedUnion_infinite_ground_nat`.
-/

public section

namespace Matroid

open Set Function

local instance (priority := low) instEdmondsUnionFinitaryComp {ι κ α : Type*} (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (e : κ → ι) : ∀ k, ((M ∘ e) k).Finitary :=
  fun k ↦ inferInstanceAs ((M (e k)).Finitary)

local instance instEdmondsUnionFinitaryVecEmpty {α : Type*} :
    ∀ i : Fin 0, ((Matrix.vecEmpty : Fin 0 → Matroid α) i).Finitary :=
  fun i ↦ Fin.elim0 i

local instance instEdmondsUnionFinitaryVecCons {α : Type*} {n : ℕ} (M₀ : Matroid α)
    (Ms : Fin n → Matroid α) [M₀.Finitary] [∀ i, (Ms i).Finitary] :
    ∀ i : Fin (n + 1), (Matrix.vecCons M₀ Ms i).Finitary :=
  Fin.cases ‹_› ‹_›

local instance (priority := low) instEdmondsUnionFinitaryBoolRec {α : Type*} (M₂ M₁ : Matroid α)
    [M₂.Finitary] [M₁.Finitary] :
    ∀ b : Bool, ((Bool.rec M₂ M₁ : Bool → Matroid α) b).Finitary :=
  fun b ↦ match b with | false => ‹_› | true => ‹_›

private lemma encard_iUnion_eq_sum_of_pairwiseDisjoint {ι α : Type*} [Fintype ι]
    {s : ι → Set α} (hdisj : Pairwise (Disjoint on s)) :
    (⋃ i, s i).encard = ∑ i, (s i).encard := by
  classical
  have haux : ∀ t : Finset ι, (⋃ i ∈ t, s i).encard = ∑ i ∈ t, (s i).encard := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, encard_union_eq, ih]
      exact disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj (fun h ↦ ha (h ▸ hb))
  simpa using haux Finset.univ

private lemma encard_iUnion_le_sum {ι α : Type*} [Fintype ι] (s : ι → Set α) :
    (⋃ i, s i).encard ≤ ∑ i, (s i).encard := by
  classical
  have haux : ∀ t : Finset ι, (⋃ i ∈ t, s i).encard ≤ ∑ i ∈ t, (s i).encard := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (encard_union_le _ _).trans (add_le_add le_rfl ih)
  simpa using haux Finset.univ

/-! ### Section 1: General Indexed Matroid Union -/

section IndexedUnion

private def IndexedUnionIndep {ι α : Type*} (M : ι → Matroid α) (I : Set α) : Prop :=
  ∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ I = ⋃ i, Is i

private lemma indexedUnionIndep_empty {ι α : Type*} (M : ι → Matroid α) :
    IndexedUnionIndep M ∅ :=
  ⟨fun _ ↦ ∅, fun i ↦ (M i).empty_indep, by simp⟩

private lemma indexedUnionIndep_subset {ι α : Type*} {M : ι → Matroid α} {I J : Set α}
    (hJ : IndexedUnionIndep M J) (hIJ : I ⊆ J) : IndexedUnionIndep M I := by
  obtain ⟨Js, hJs, rfl⟩ := hJ
  refine ⟨fun i ↦ I ∩ Js i, fun i ↦ (hJs i).subset inter_subset_right, ?_⟩
  rw [← inter_iUnion, inter_eq_left.mpr hIJ]

private lemma indexedUnionIndep_subset_ground {ι α : Type*} {M : ι → Matroid α} {I : Set α}
    (hI : IndexedUnionIndep M I) : I ⊆ ⋃ i, (M i).E := by
  obtain ⟨Is, hIs, rfl⟩ := hI
  exact iUnion_mono fun i ↦ (hIs i).subset_ground

private lemma indexedUnionIndep_aug {ι α : Type*} [Finite ι] {M : ι → Matroid α}
    {I J : Set α} (hI : IndexedUnionIndep M I) (hIfin : I.Finite)
    (hJ : IndexedUnionIndep M J) (hJfin : J.Finite) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ IndexedUnionIndep M (insert e I) := by
  let _ := Fintype.ofFinite ι
  let S : Set α := I ∪ J
  have hSfin : S.Finite := hIfin.union hJfin
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N : Fin (Fintype.card ι) → Matroid α := fun k ↦ (M (e k)) ↾ S
  have _ : ∀ k, (N k).Finite := fun k ↦ ⟨by simpa [N] using hSfin⟩
  have hNI : (finUnion N).Indep I := by
    obtain ⟨Is, hIs, rfl⟩ := hI
    rw [finUnion_indep_iff]
    refine ⟨fun k ↦ Is (e k), fun k ↦ ?_, ?_⟩
    · rw [restrict_indep_iff]
      exact ⟨hIs (e k), (subset_iUnion Is (e k)).trans subset_union_left⟩
    · ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  have hNJ : (finUnion N).Indep J := by
    obtain ⟨Js, hJs, rfl⟩ := hJ
    rw [finUnion_indep_iff]
    refine ⟨fun k ↦ Js (e k), fun k ↦ ?_, ?_⟩
    · rw [restrict_indep_iff]
      exact ⟨hJs (e k), (subset_iUnion Js (e k)).trans subset_union_right⟩
    · ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  have hlt' : I.encard < J.encard := by
    rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq]
    exact Nat.cast_lt.mpr hlt
  obtain ⟨x, hxJI, hxind⟩ := hNI.exists_insert_of_encard_lt hNJ hlt'
  refine ⟨x, hxJI.1, hxJI.2, ?_⟩
  rw [finUnion_indep_iff] at hxind
  obtain ⟨Ks, hKs, hKeq⟩ := hxind
  refine ⟨fun i ↦ Ks (e.symm i), fun i ↦ ?_, ?_⟩
  · have h := (restrict_indep_iff.mp (hKs (e.symm i))).1
    simpa using h
  · rw [hKeq]
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩⟩

private lemma indexedUnionIndep_compact {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (I : Set α)
    (hI : ∀ J, J ⊆ I → J.Finite → IndexedUnionIndep M J) :
    IndexedUnionIndep M I := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hIempty : I = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨Is, -, hxeq⟩ := hI {x} (singleton_subset_iff.mpr hx) (finite_singleton x)
      have hx' : x ∈ (⋃ i : ι, Is i) := hxeq ▸ mem_singleton x
      simp at hx'
    rw [hIempty]
    exact indexedUnionIndep_empty M
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  have _ : CompactSpace ι := Finite.compactSpace
  let K : Finset I → Set (I → ι) := fun F ↦
    {f : I → ι | ∀ i : ι, (M i).Indep ((↑) '' {x : I | x ∈ F ∧ f x = i})}
  have hK_closed : ∀ F : Finset I, IsClosed (K F) := by
    intro F
    let π : (I → ι) → (F → ι) := fun f x ↦ f x.1
    let S : Set (F → ι) :=
      {g : F → ι | ∀ i : ι, (M i).Indep ((↑) '' {x : I | ∃ hx : x ∈ F, g ⟨x, hx⟩ = i})}
    have hcont : Continuous π := continuous_pi fun x ↦ continuous_apply x.1
    have hKeq : K F = π ⁻¹' S := by
      ext f
      simp [K, S, π]
    rw [hKeq]
    exact (isClosed_discrete S).preimage hcont
  have hK_compact : ∀ F : Finset I, IsCompact (K F) := fun F ↦ (hK_closed F).isCompact
  have hK_nonempty : ∀ F : Finset I, (K F).Nonempty := by
    intro F
    have hFsub : ((↑) '' (F : Set I) : Set α) ⊆ I := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hFfin : ((↑) '' (F : Set I) : Set α).Finite := F.finite_toSet.image _
    obtain ⟨Is, hIs, hFeq⟩ := hI _ hFsub hFfin
    let i₀ : ι := Classical.arbitrary ι
    let f : I → ι := fun x ↦
      if hx : x ∈ F then
        have hmem : (x : α) ∈ ⋃ i, Is i := hFeq ▸ mem_image_of_mem _ hx
        (mem_iUnion.mp hmem).choose
      else i₀
    refine ⟨f, fun i ↦ (hIs i).subset ?_⟩
    rintro a ⟨x, ⟨hxF, hfx⟩, rfl⟩
    have hmem : (x : α) ∈ ⋃ j, Is j := hFeq ▸ mem_image_of_mem _ hxF
    have hspec : (x : α) ∈ Is (mem_iUnion.mp hmem).choose := (mem_iUnion.mp hmem).choose_spec
    have hfx' : (mem_iUnion.mp hmem).choose = i := by
      simpa [f, hxF] using hfx
    rwa [hfx'] at hspec
  have hK_dir : Directed (· ⊇ ·) K := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro f hf i
      exact (hf i).subset (image_mono fun x ⟨hxF, hfx⟩ ↦ ⟨Finset.mem_union_left F₂ hxF, hfx⟩)
    · intro f hf i
      exact (hf i).subset (image_mono fun x ⟨hxF, hfx⟩ ↦ ⟨Finset.mem_union_right F₁ hxF, hfx⟩)
  obtain ⟨f, hf⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K hK_dir hK_nonempty hK_compact hK_closed
  refine ⟨fun i ↦ (↑) '' {x : I | f x = i}, fun i ↦ ?_, ?_⟩
  · rw [indep_iff_forall_finite_subset_indep]
    intro J hJ hJfin
    let F : Finset I := (hJfin.preimage Subtype.val_injective.injOn).toFinset
    have hfF := mem_iInter.mp hf F i
    refine hfF.subset ?_
    intro a haJ
    obtain ⟨x, hfx, rfl⟩ := hJ haJ
    refine ⟨x, ⟨?_, hfx⟩, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact haJ
  · ext a
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    exact ⟨fun ha ↦ ⟨f ⟨a, ha⟩, ⟨a, ha⟩, rfl, rfl⟩, fun ⟨_, x, _, hxa⟩ ↦ hxa ▸ x.2⟩

/-- The indexed matroid union of a finite family `M : ι → Matroid α` of finitary matroids on a
common ambient universe `α`. Its ground set is `⋃ i, (M i).E`, and a subset `I` is independent if
and only if `I = ⋃ i, Is i` for some family of sets `Is i` with `(M i).Indep (Is i)`. -/
noncomputable def indexedUnion {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := ⋃ i, (M i).E)
    (Indep := IndexedUnionIndep M)
    (indep_empty := indexedUnionIndep_empty M)
    (indep_subset := fun _ _ hJ hIJ ↦ indexedUnionIndep_subset hJ hIJ)
    (indep_aug := fun _ _ hI hIfin hJ hJfin hlt ↦ indexedUnionIndep_aug hI hIfin hJ hJfin hlt)
    (indep_compact := indexedUnionIndep_compact M)
    (subset_ground := fun _ hI ↦ indexedUnionIndep_subset_ground hI)).matroid

/-- The ground set of `indexedUnion M` is the union of the ground sets of `M i`. -/
@[simp] theorem indexedUnion_ground {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    (indexedUnion M).E = ⋃ i, (M i).E := by
  rfl

/-- A set is independent in `indexedUnion M` if and only if it is the union of an indexed family
of independent sets `Is i` in `M i`. -/
theorem indexedUnion_indep_iff {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] {I : Set α} :
    (indexedUnion M).Indep I ↔ ∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ I = ⋃ i, Is i := by
  rfl

/-- A set is independent in `indexedUnion M` if and only if it is a pairwise disjoint union of
independent sets `Is i` in `M i`. -/
theorem indexedUnion_indep_iff_pairwiseDisjoint {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] {I : Set α} :
    (indexedUnion M).Indep I ↔
      ∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ I = ⋃ i, Is i := by
  rw [indexedUnion_indep_iff]
  constructor
  · rintro ⟨Is, hIs, rfl⟩
    let f : ↥(⋃ i, Is i) → ι := fun x ↦ (mem_iUnion.mp x.2).choose
    refine ⟨fun i ↦ (↑) '' {x : ↥(⋃ j, Is j) | f x = i}, fun i ↦ ?_, ?_, ?_⟩
    · refine (hIs i).subset ?_
      rintro _ ⟨x, hfx, rfl⟩
      have hspec := (mem_iUnion.mp x.2).choose_spec
      rwa [show (mem_iUnion.mp x.2).choose = i from hfx] at hspec
    · intro i j hij
      change Disjoint (Subtype.val '' {x : ↥(⋃ k, Is k) | f x = i})
        (Subtype.val '' {x : ↥(⋃ k, Is k) | f x = j})
      rw [disjoint_left]
      rintro _ ⟨x, hfx, rfl⟩ ⟨y, hfy, hxy⟩
      have hxy' : x = y := Subtype.ext hxy.symm
      exact hij (hfx.symm.trans (hxy' ▸ hfy))
    · ext a
      simp only [mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨fun ha ↦ ⟨f ⟨a, mem_iUnion.mpr ha⟩, ⟨a, mem_iUnion.mpr ha⟩, rfl, rfl⟩,
        fun ⟨_, x, _, hxa⟩ ↦ mem_iUnion.mp (hxa ▸ x.2)⟩
  · rintro ⟨Is, hIs, -, rfl⟩
    exact ⟨Is, hIs, rfl⟩

/-- The indexed matroid union of a finite family of finitary matroids is finitary. -/
instance instFinitaryIndexedUnion {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    (indexedUnion M).Finitary :=
  IndepMatroid.ofFinitaryCardAugment_finitary ..

/-- The indexed matroid union of a finite family of finite matroids is finite. -/
instance instFiniteIndexedUnion {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] :
    (indexedUnion M).Finite :=
  ⟨by rw [indexedUnion_ground]; exact finite_iUnion fun i ↦ (M i).ground_finite⟩

/-- The indexed matroid union of a `Fin m`-indexed family of finite matroids agrees with
`Matroid.finUnion`. -/
theorem indexedUnion_eq_finUnion {α : Type*} {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] :
    indexedUnion M = finUnion M := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [indexedUnion_ground, finUnion_ground]
  · rw [indexedUnion_indep_iff, finUnion_indep_iff]

/-- The indexed matroid union over an empty index type is `loopyOn ∅`. -/
theorem indexedUnion_empty {ι α : Type*} [IsEmpty ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    indexedUnion M = loopyOn ∅ := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · simp
  · rw [indexedUnion_indep_iff, loopyOn_indep_iff]
    constructor
    · rintro ⟨Is, -, rfl⟩
      simp
    · rintro rfl
      exact ⟨fun _ ↦ ∅, fun i ↦ isEmptyElim i, by simp⟩

/-- The indexed matroid union over a `Unique` index type equals its sole component matroid. -/
theorem indexedUnion_unique {ι α : Type*} [Unique ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    indexedUnion M = M default := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [indexedUnion_ground]
    ext x
    simp [Unique.exists_iff]
  · rw [indexedUnion_indep_iff]
    constructor
    · rintro ⟨Is, hIs, rfl⟩
      have hEq : (⋃ i, Is i) = Is default := by ext x; simp [Unique.exists_iff]
      rw [hEq]
      exact hIs default
    · intro hI
      refine ⟨fun _ ↦ I, fun i ↦ by rwa [Unique.eq_default i], ?_⟩
      ext x
      simp [Unique.exists_iff]

/-- Reindexing an indexed matroid union along an equivalence of index types leaves the union
unchanged. -/
theorem indexedUnion_comp_equiv {ι κ α : Type*} [Finite ι] [Finite κ] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (e : κ ≃ ι) :
    indexedUnion (M ∘ e) = indexedUnion M := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · simp only [indexedUnion_ground]
    ext x
    simp only [mem_iUnion, comp_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  · simp only [indexedUnion_indep_iff]
    constructor
    · rintro ⟨Is, hIs, rfl⟩
      refine ⟨fun i ↦ Is (e.symm i), fun i ↦ ?_, ?_⟩
      · simpa using hIs (e.symm i)
      · ext x
        simp only [mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩⟩
    · rintro ⟨Is, hIs, rfl⟩
      refine ⟨fun k ↦ Is (e k), fun k ↦ hIs (e k), ?_⟩
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩

/-- On two finite matroids indexed by `Fin 2`, `indexedUnion ![M₁, M₂]` equals
`M₁.matroidUnion M₂`. -/
theorem indexedUnion_fin_two {α : Type*} (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    indexedUnion ![M₁, M₂] = M₁.matroidUnion M₂ := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [indexedUnion_ground, matroidUnion_ground]
    ext x
    simp [Fin.exists_fin_two]
  · rw [indexedUnion_indep_iff, matroidUnion_indep_iff]
    constructor
    · rintro ⟨Is, hIs, rfl⟩
      refine ⟨Is 0, Is 1, hIs 0, hIs 1, ?_⟩
      ext x
      simp [Fin.exists_fin_two]
    · rintro ⟨I₁, I₂, hI₁, hI₂, rfl⟩
      refine ⟨![I₁, I₂], Fin.forall_fin_two.mpr ⟨hI₁, hI₂⟩, ?_⟩
      ext x
      simp [Fin.exists_fin_two]

/-- On two finite matroids indexed by `Bool`, `indexedUnion (Bool.rec M₂ M₁)` equals
`M₁.matroidUnion M₂`. -/
theorem indexedUnion_bool {α : Type*} (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    indexedUnion (Bool.rec M₂ M₁) = M₁.matroidUnion M₂ := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [indexedUnion_ground, matroidUnion_ground]
    ext x
    simp [Bool.exists_bool, or_comm]
  · rw [indexedUnion_indep_iff, matroidUnion_indep_iff]
    constructor
    · rintro ⟨Is, hIs, rfl⟩
      refine ⟨Is true, Is false, hIs true, hIs false, ?_⟩
      ext x
      simp [Bool.exists_bool, or_comm]
    · rintro ⟨I₁, I₂, hI₁, hI₂, rfl⟩
      refine ⟨Bool.rec I₂ I₁, fun b ↦ ?_, ?_⟩
      · cases b <;> assumption
      · ext x
        simp [Bool.exists_bool, or_comm]

/-- Restriction commutes with nonempty finite indexed matroid unions. -/
theorem indexedUnion_restrict {ι α : Type*} [Finite ι] [Nonempty ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (R : Set α) :
    (indexedUnion M) ↾ R = indexedUnion (fun i ↦ (M i) ↾ R) := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [restrict_ground_eq, indexedUnion_ground]
    simp [iUnion_const]
  · rw [restrict_indep_iff, indexedUnion_indep_iff, indexedUnion_indep_iff]
    constructor
    · rintro ⟨⟨Is, hIs, rfl⟩, hIR⟩
      refine ⟨Is, fun i ↦ restrict_indep_iff.mpr ⟨hIs i, (subset_iUnion Is i).trans hIR⟩, rfl⟩
    · rintro ⟨Is, hIs, rfl⟩
      exact ⟨⟨Is, fun i ↦ (restrict_indep_iff.mp (hIs i)).1, rfl⟩,
        iUnion_subset fun i ↦ (restrict_indep_iff.mp (hIs i)).2⟩

end IndexedUnion

/-! ### Section 2: Exact Edmonds–Nash-Williams Rank Formula -/

section RankFormula

/-- Upper bound in the Edmonds–Nash-Williams rank formula for arbitrary finitary matroids and
arbitrary subsets `X` and `A`. -/
theorem indexedUnion_eRk_le {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (X A : Set α) :
    (indexedUnion M).eRk X ≤ (∑ i, (M i).eRk A) + (X \ A).encard := by
  obtain ⟨B, hB⟩ := (indexedUnion M).exists_isBasis' X
  rw [hB.eRk_eq_encard]
  obtain ⟨Is, hIs, hBeq⟩ := (indexedUnion_indep_iff M).mp hB.indep
  have hsplit : B = (B ∩ A) ∪ (B \ A) := (inter_union_sdiff B A).symm
  have hdisj : Disjoint (B ∩ A) (B \ A) := disjoint_sdiff_self_right.mono_left inter_subset_right
  calc
    B.encard = (B ∩ A).encard + (B \ A).encard := by
      conv_lhs => rw [hsplit]
      exact encard_union_eq hdisj
    _ ≤ (∑ i, (M i).eRk A) + (X \ A).encard := by
      gcongr
      · have hBA : B ∩ A = ⋃ i, (Is i ∩ A) := by
          rw [hBeq, iUnion_inter]
        rw [hBA]
        calc
          (⋃ i, (Is i ∩ A)).encard ≤ ∑ i, (Is i ∩ A).encard := encard_iUnion_le_sum _
          _ ≤ ∑ i, (M i).eRk A := Finset.sum_le_sum fun i _ ↦ by
            have hind : (M i).Indep (Is i ∩ A) := (hIs i).subset inter_subset_left
            rw [← hind.eRk_eq_encard]
            exact (M i).eRk_mono inter_subset_right
      · exact hB.subset

/-- The extended rank of `indexedUnion M` is bounded above by the sum of the extended ranks of
its components. -/
theorem indexedUnion_eRank_le_sum {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    (indexedUnion M).eRank ≤ ∑ i, (M i).eRank := by
  have h := indexedUnion_eRk_le M (⋃ i, (M i).E) (⋃ i, (M i).E)
  rw [sdiff_self, encard_empty, add_zero] at h
  calc
    (indexedUnion M).eRank = (indexedUnion M).eRk (⋃ i, (M i).E) := by
      rw [← indexedUnion_ground M, eRk_ground]
    _ ≤ ∑ i, (M i).eRk (⋃ j, (M j).E) := h
    _ ≤ ∑ i, (M i).eRank := Finset.sum_le_sum fun i _ ↦ (M i).eRk_le_eRank _

/-- The indexed matroid union of a finite family of rank-finite matroids is rank-finite. -/
instance instRankFiniteIndexedUnion {ι α : Type*} [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).RankFinite] :
    (indexedUnion M).RankFinite := by
  let _ := Fintype.ofFinite ι
  rw [← eRank_ne_top_iff]
  have hle : (indexedUnion M).eRank ≤ ∑ i, (M i).eRank := indexedUnion_eRank_le_sum M
  have hsum : (∑ i, (M i).eRank) ≠ ⊤ := by
    have haux : ∀ t : Finset ι, (∑ i ∈ t, (M i).eRank) ≠ ⊤ := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact WithTop.add_ne_top.mpr ⟨(eRank_ne_top_iff (M a)).mpr inferInstance, ih⟩
    exact haux Finset.univ
  exact ne_top_of_le_ne_top hsum hle

private lemma exists_indexedUnion_eRk_eq_of_finite {ι α : Type*} [Fintype ι]
    (M : ι → Matroid α) [∀ i, (M i).Finitary] {X : Set α} (hX : X.Finite) :
    ∃ A ⊆ X, (indexedUnion M).eRk X = (∑ i, (M i).eRk A) + (X \ A).encard := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨X, Subset.rfl, ?_⟩
    rw [indexedUnion_empty, eRk_loopyOn, sdiff_self, encard_empty, Finset.sum_eq_zero, add_zero]
    intro i
    exact isEmptyElim i
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N : Fin (Fintype.card ι) → Matroid α := fun k ↦ (M (e k)) ↾ X
  have _ : ∀ k, (N k).Finite := fun k ↦ ⟨by simpa [N] using hX⟩
  have hN_eq : indexedUnion N = (indexedUnion M) ↾ X := by
    have h1 : indexedUnion N = indexedUnion ((fun i ↦ (M i) ↾ X) ∘ e) := rfl
    rw [h1, indexedUnion_comp_equiv (fun i ↦ (M i) ↾ X) e, ← indexedUnion_restrict M X]
  have hU_eq : finUnion N = (indexedUnion M) ↾ X := by
    rw [← indexedUnion_eq_finUnion N, hN_eq]
  have hNE : (⋃ k, (N k).E) = X := by
    have _ : Nonempty (Fin (Fintype.card ι)) := ⟨e.symm (Classical.arbitrary ι)⟩
    simp [N, iUnion_const]
  obtain ⟨A, hAX', hArk⟩ := exists_finUnion_rk_eq N X
  rw [hNE, inter_self] at hAX' hArk
  refine ⟨A, hAX', ?_⟩
  have hAfin : A.Finite := hX.subset hAX'
  have hXAfin : (X \ A).Finite := hX.sdiff
  have hUX : (indexedUnion M).eRk X = ((finUnion N).rk X : ℕ∞) := by
    rw [hU_eq, cast_rk_eq (((indexedUnion M) ↾ X).isRkFinite_of_finite hX),
      restrict_eRk_eq _ Subset.rfl]
  rw [hUX, hArk, Nat.cast_add, Nat.cast_sum, hXAfin.cast_ncard_eq]
  congr 1
  calc
    ∑ k : Fin (Fintype.card ι), ((N k).rk A : ℕ∞)
      = ∑ k : Fin (Fintype.card ι), (M (e k)).eRk A := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [cast_rk_eq ((N k).isRkFinite_of_finite hAfin), restrict_eRk_eq _ hAX']
    _ = ∑ i : ι, (M i).eRk A := Equiv.sum_comp e fun i ↦ (M i).eRk A

private lemma sdiff_ncard_uncross {α : Type*} {F₁ F₂ A₁ A₂ : Set α}
    (hF₂ : F₂.Finite) (hF : F₁ ⊆ F₂) (hA₁ : A₁ ⊆ F₁) :
    (F₁ \ (A₁ ∩ A₂)).ncard + (F₂ \ (A₁ ∪ A₂)).ncard =
      (F₁ \ A₁).ncard + (F₂ \ A₂).ncard := by
  have hF₁ : F₁.Finite := hF₂.subset hF
  have hsplit₁ : F₂ \ A₂ = (F₁ \ A₂) ∪ ((F₂ \ F₁) \ A₂) := by
    ext x; simp only [mem_sdiff, mem_union]; tauto
  have hdisj₁ : Disjoint (F₁ \ A₂) ((F₂ \ F₁) \ A₂) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.2 hx₁.1
  have hsplit₂ : F₂ \ (A₁ ∪ A₂) = (F₁ \ (A₁ ∪ A₂)) ∪ ((F₂ \ F₁) \ A₂) := by
    ext x
    simp only [mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hxF₂, hxA₁, hxA₂⟩
      by_cases hxF₁ : x ∈ F₁
      · exact Or.inl ⟨hxF₁, hxA₁, hxA₂⟩
      · exact Or.inr ⟨⟨hxF₂, hxF₁⟩, hxA₂⟩
    · rintro (⟨hxF₁, hxA₁, hxA₂⟩ | ⟨⟨hxF₂, hxF₁⟩, hxA₂⟩)
      · exact ⟨hF hxF₁, hxA₁, hxA₂⟩
      · exact ⟨hxF₂, fun hxA₁ ↦ hxF₁ (hA₁ hxA₁), hxA₂⟩
  have hdisj₂ : Disjoint (F₁ \ (A₁ ∪ A₂)) ((F₂ \ F₁) \ A₂) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.2 hx₁.1
  rw [hsplit₁, hsplit₂,
    ncard_union_eq hdisj₁ hF₁.sdiff hF₂.sdiff.sdiff,
    ncard_union_eq hdisj₂ hF₁.sdiff hF₂.sdiff.sdiff]
  have hcap : F₁ \ (A₁ ∩ A₂) = (F₁ \ A₁) ∪ (F₁ \ A₂) := sdiff_inter
  have hcup : F₁ \ (A₁ ∪ A₂) = (F₁ \ A₁) ∩ (F₁ \ A₂) := by
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
  have hmod := ncard_union_add_ncard_inter (F₁ \ A₁) (F₁ \ A₂) hF₁.sdiff hF₁.sdiff
  rw [← hcap, ← hcup] at hmod
  omega

private lemma indexedUnion_obj_uncross {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    {F₁ F₂ A₁ A₂ : Set α} (hF₂ : F₂.Finite) (hF : F₁ ⊆ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    ((∑ i, (M i).rk (A₁ ∩ A₂)) + (F₁ \ (A₁ ∩ A₂)).ncard) +
      ((∑ i, (M i).rk (A₁ ∪ A₂)) + (F₂ \ (A₁ ∪ A₂)).ncard) ≤
    ((∑ i, (M i).rk A₁) + (F₁ \ A₁).ncard) +
      ((∑ i, (M i).rk A₂) + (F₂ \ A₂).ncard) := by
  have hA₁fin : A₁.Finite := hF₂.subset (hA₁.trans hF)
  have hA₂fin : A₂.Finite := hF₂.subset hA₂
  have hsubmod :
      (∑ i, (M i).rk (A₁ ∩ A₂)) + (∑ i, (M i).rk (A₁ ∪ A₂)) ≤
        (∑ i, (M i).rk A₁) + (∑ i, (M i).rk A₂) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      rk_inter_add_rk_union_le ((M i).isRkFinite_of_finite hA₁fin)
        ((M i).isRkFinite_of_finite hA₂fin)
  have hcard := sdiff_ncard_uncross (A₂ := A₂) hF₂ hF hA₁
  omega

/-- For every subset `X` of a finite-indexed union of finitary matroids, the Edmonds–Nash-Williams
infimum is attained at some subset `A ⊆ X`. -/
theorem exists_indexedUnion_eRk_eq {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (X : Set α) :
    ∃ A ⊆ X, (indexedUnion M).eRk X = (∑ i, (M i).eRk A) + (X \ A).encard := by
  classical
  by_cases htop : (indexedUnion M).eRk X = ⊤
  · refine ⟨∅, empty_subset X, ?_⟩
    have hle := indexedUnion_eRk_le M X ∅
    rw [htop] at hle ⊢
    exact (top_le_iff.mp hle).symm
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (indexedUnion M).eRk X = r :=
    ⟨((indexedUnion M).eRk X).toNat, (ENat.natCast_toNat htop).symm⟩
  obtain ⟨B, hB⟩ := (indexedUnion M).exists_isBasis' X
  have hBfin : B.Finite := by
    rw [← encard_ne_top_iff, ← hB.eRk_eq_encard]
    exact htop
  let obj : Set α → Set α → ℕ := fun F A ↦ (∑ i, (M i).rk A) + (F \ A).ncard
  let FinSup := {F : Set α // B ⊆ F ∧ F ⊆ X ∧ F.Finite}
  have hFeRk : ∀ F : FinSup, (indexedUnion M).eRk F.1 = r := by
    intro F
    have hBF : (indexedUnion M).IsBasis' B F.1 :=
      ⟨⟨hB.indep, F.2.1⟩, fun A ⟨hAind, hAF⟩ hBA ↦ hB.2 ⟨hAind, hAF.trans F.2.2.1⟩ hBA⟩
    rw [hBF.eRk_eq_encard, ← hB.eRk_eq_encard, hr]
  have hobj_ge : ∀ (F : FinSup) (A : Set α), A ⊆ F.1 → r ≤ obj F.1 A := by
    intro F A hAF
    have hAfin : A.Finite := F.2.2.2.subset hAF
    have hle := indexedUnion_eRk_le M F.1 A
    rw [hFeRk F] at hle
    have hcast : ((obj F.1 A : ℕ) : ℕ∞) = (∑ i, (M i).eRk A) + (F.1 \ A).encard := by
      simp only [obj, Nat.cast_add, Nat.cast_sum, F.2.2.2.sdiff.cast_ncard_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact cast_rk_eq ((M i).isRkFinite_of_finite hAfin)
    rw [← hcast] at hle
    exact Nat.cast_le.mp hle
  have hMin_nonempty : ∀ F : FinSup, ∃ A ⊆ F.1, obj F.1 A = r := by
    intro F
    obtain ⟨A, hAF, hAeq⟩ := exists_indexedUnion_eRk_eq_of_finite M F.2.2.2
    refine ⟨A, hAF, ?_⟩
    have hAfin : A.Finite := F.2.2.2.subset hAF
    have hcast : ((obj F.1 A : ℕ) : ℕ∞) = (∑ i, (M i).eRk A) + (F.1 \ A).encard := by
      simp only [obj, Nat.cast_add, Nat.cast_sum, F.2.2.2.sdiff.cast_ncard_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact cast_rk_eq ((M i).isRkFinite_of_finite hAfin)
    rw [hFeRk F, ← hcast] at hAeq
    exact (Nat.cast_inj.mp hAeq).symm
  have hmax : ∀ F : FinSup, ∃ A₀ ⊆ F.1, obj F.1 A₀ = r ∧
      ∀ A ⊆ F.1, obj F.1 A = r → A ⊆ A₀ := by
    intro F
    let S : Set (Set α) := {A | A ⊆ F.1 ∧ obj F.1 A = r}
    have hSfin : S.Finite := F.2.2.2.finite_subsets.subset fun _ h ↦ h.1
    have hSne : S.Nonempty := by
      obtain ⟨A, hAF, hAr⟩ := hMin_nonempty F
      exact ⟨A, hAF, hAr⟩
    obtain ⟨A₀, hA₀S, hA₀max⟩ := hSfin.exists_maximal hSne
    refine ⟨A₀, hA₀S.1, hA₀S.2, fun A hAF hAr ↦ ?_⟩
    have hunc := indexedUnion_obj_uncross M F.2.2.2 Subset.rfl hA₀S.1 hAF
    have hge₁ := hobj_ge F (A₀ ∩ A) (inter_subset_left.trans hA₀S.1)
    have hge₂ := hobj_ge F (A₀ ∪ A) (union_subset hA₀S.1 hAF)
    have hunion_r : obj F.1 (A₀ ∪ A) = r := by
      change obj F.1 (A₀ ∩ A) + obj F.1 (A₀ ∪ A) ≤ obj F.1 A₀ + obj F.1 A at hunc
      rw [hA₀S.2, hAr] at hunc
      omega
    have hunionS : A₀ ∪ A ∈ S := ⟨union_subset hA₀S.1 hAF, hunion_r⟩
    have hsub : A₀ ∪ A ⊆ A₀ := hA₀max hunionS subset_union_left
    exact subset_union_right.trans hsub
  choose Amax hAmax_sub hAmax_eq hAmax_max using hmax
  have hAmax_mono : ∀ {F₁ F₂ : FinSup}, F₁.1 ⊆ F₂.1 → Amax F₁ ⊆ Amax F₂ := by
    intro F₁ F₂ hF
    have hunc := indexedUnion_obj_uncross M F₂.2.2.2 hF (hAmax_sub F₁) (hAmax_sub F₂)
    have hge₁ := hobj_ge F₁ (Amax F₁ ∩ Amax F₂) (inter_subset_left.trans (hAmax_sub F₁))
    have hge₂ := hobj_ge F₂ (Amax F₁ ∪ Amax F₂)
      (union_subset ((hAmax_sub F₁).trans hF) (hAmax_sub F₂))
    have hunion_r : obj F₂.1 (Amax F₁ ∪ Amax F₂) = r := by
      change obj F₁.1 (Amax F₁ ∩ Amax F₂) + obj F₂.1 (Amax F₁ ∪ Amax F₂) ≤
        obj F₁.1 (Amax F₁) + obj F₂.1 (Amax F₂) at hunc
      rw [hAmax_eq F₁, hAmax_eq F₂] at hunc
      omega
    have hsub : Amax F₁ ∪ Amax F₂ ⊆ Amax F₂ :=
      hAmax_max F₂ _ (union_subset ((hAmax_sub F₁).trans hF) (hAmax_sub F₂)) hunion_r
    exact subset_union_left.trans hsub
  let A_inf : Set α := ⋃ F : FinSup, Amax F
  have hA_inf_sub : A_inf ⊆ X := iUnion_subset fun F ↦ (hAmax_sub F).trans F.2.2.1
  have hfin_bound : ∀ {S K : Set α}, S ⊆ A_inf → S.Finite → K ⊆ X \ A_inf → K.Finite →
      (∑ i, (M i).eRk S) + K.encard ≤ (r : ℕ∞) := by
    intro S K hS hSfin hK hKfin
    have hchoose : ∀ x : S, ∃ F : FinSup, (x : α) ∈ Amax F := fun x ↦
      mem_iUnion.mp (hS x.2)
    choose Fx hFx using hchoose
    have _ : Finite S := hSfin.to_subtype
    let Fset : Set α := B ∪ K ∪ ⋃ x : S, (Fx x).1
    have hFsub : Fset ⊆ X :=
      union_subset (union_subset hB.subset (hK.trans sdiff_subset))
        (iUnion_subset fun x ↦ (Fx x).2.2.1)
    have hFfin : Fset.Finite :=
      (hBfin.union hKfin).union (finite_iUnion fun x ↦ (Fx x).2.2.2)
    let F : FinSup := ⟨Fset, subset_union_left.trans subset_union_left, hFsub, hFfin⟩
    have hSA : S ⊆ Amax F := by
      intro a haS
      have hFxF : (Fx ⟨a, haS⟩).1 ⊆ F.1 :=
        (subset_iUnion (fun x : S ↦ (Fx x).1) ⟨a, haS⟩).trans subset_union_right
      exact hAmax_mono hFxF (hFx ⟨a, haS⟩)
    have hKFA : K ⊆ F.1 \ Amax F := by
      intro a haK
      refine ⟨subset_union_left (subset_union_right haK), fun haA ↦ (hK haK).2 ?_⟩
      exact mem_iUnion.mpr ⟨F, haA⟩
    have hAfin : (Amax F).Finite := F.2.2.2.subset (hAmax_sub F)
    calc
      (∑ i, (M i).eRk S) + K.encard
        ≤ (∑ i, (M i).eRk (Amax F)) + (F.1 \ Amax F).encard :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ (M i).eRk_mono hSA) (encard_le_encard hKFA)
      _ = ((obj F.1 (Amax F) : ℕ) : ℕ∞) := by
          simp only [obj, Nat.cast_add, Nat.cast_sum, F.2.2.2.sdiff.cast_ncard_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (cast_rk_eq ((M i).isRkFinite_of_finite hAfin)).symm
      _ = (r : ℕ∞) := by rw [hAmax_eq F]
  have hXA_fin : (X \ A_inf).Finite := by
    by_contra hinf
    obtain ⟨K, hKsub, hKcard⟩ := Set.Infinite.exists_subset_card_eq hinf (r + 1)
    have hle := hfin_bound (empty_subset A_inf) finite_empty hKsub K.finite_toSet
    simp only [eRk_empty, Finset.sum_const_zero, zero_add, encard_coe_eq_coe_finsetCard,
      hKcard] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hBi_exists : ∀ i : ι, ∃ Bi, (M i).IsBasis' Bi A_inf ∧ Bi.Finite := by
    intro i
    obtain ⟨Bi, hBi⟩ := (M i).exists_isBasis' A_inf
    refine ⟨Bi, hBi, ?_⟩
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (r + 1)
    have hle := hfin_bound (hSsub.trans hBi.subset) S.finite_toSet (empty_subset _) finite_empty
    simp only [encard_empty, add_zero] at hle
    have hSi : (M i).eRk (S : Set α) ≤ ∑ j, (M j).eRk (S : Set α) :=
      Finset.single_le_sum (f := fun j ↦ (M j).eRk (S : Set α))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have hSeRk : (M i).eRk (S : Set α) = ((r + 1 : ℕ) : ℕ∞) := by
      rw [(hBi.indep.subset hSsub).eRk_eq_encard, encard_coe_eq_coe_finsetCard, hScard]
    rw [hSeRk] at hSi
    exact absurd (Nat.cast_le.mp (hSi.trans hle)) (by omega)
  choose Bi hBi hBifin using hBi_exists
  let S : Set α := ⋃ i, Bi i
  have hSsub : S ⊆ A_inf := iUnion_subset fun i ↦ (hBi i).subset
  have hSfin : S.Finite := finite_iUnion hBifin
  have hupper : (∑ i, (M i).eRk A_inf) + (X \ A_inf).encard ≤ (r : ℕ∞) := by
    calc
      (∑ i, (M i).eRk A_inf) + (X \ A_inf).encard
        ≤ (∑ i, (M i).eRk S) + (X \ A_inf).encard := by
          refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
          rw [(hBi i).eRk_eq_encard, ← (hBi i).indep.eRk_eq_encard]
          exact (M i).eRk_mono (subset_iUnion Bi i)
      _ ≤ (r : ℕ∞) := hfin_bound hSsub hSfin Subset.rfl hXA_fin
  refine ⟨A_inf, hA_inf_sub, ?_⟩
  rw [hr]
  exact le_antisymm (hr ▸ indexedUnion_eRk_le M X A_inf) hupper

/-- Exact Edmonds–Nash-Williams extended-rank formula for finite-indexed unions of finitary
matroids on arbitrary subsets `X`. -/
theorem indexedUnion_eRk_eq {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (X : Set α) :
    (indexedUnion M).eRk X =
      ⨅ (A : Set α) (_ : A ⊆ X), (∑ i, (M i).eRk A) + (X \ A).encard := by
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun A _ ↦ indexedUnion_eRk_le M X A
  · obtain ⟨A, hA, hEq⟩ := exists_indexedUnion_eRk_eq M X
    rw [hEq]
    exact iInf₂_le A hA

/-- Exact Edmonds–Nash-Williams ambient extended-rank formula for finite-indexed unions of finitary
matroids. -/
theorem indexedUnion_eRank_eq {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] :
    (indexedUnion M).eRank =
      ⨅ (A : Set α) (_ : A ⊆ ⋃ i, (M i).E),
        (∑ i, (M i).eRk A) + ((⋃ i, (M i).E) \ A).encard := by
  rw [← eRk_ground, indexedUnion_ground]
  exact indexedUnion_eRk_eq M (⋃ i, (M i).E)

/-- Natural-number Edmonds–Nash-Williams subset-rank formula whenever `X ∩ ⋃ i, (M i).E` is
finite. -/
theorem indexedUnion_rk_eq_of_finite {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finitary] {X : Set α} (hX : (X ∩ ⋃ i, (M i).E).Finite) :
    (indexedUnion M).rk X =
      sInf ((fun A ↦ (∑ i, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard) ''
        {A | A ⊆ X ∩ ⋃ i, (M i).E}) := by
  let Y : Set α := X ∩ ⋃ i, (M i).E
  have hYfin : Y.Finite := hX
  have hU_rk : (indexedUnion M).rk X = (indexedUnion M).rk Y := by
    rw [← rk_inter_ground, indexedUnion_ground]
  have hU_fin : (indexedUnion M).IsRkFinite Y := (indexedUnion M).isRkFinite_of_finite hYfin
  have hcast_eq : ∀ A ⊆ Y,
      (((∑ i, (M i).rk A) + (Y \ A).ncard : ℕ) : ℕ∞) =
        (∑ i, (M i).eRk A) + (Y \ A).encard := by
    intro A hA
    have hAfin : A.Finite := hYfin.subset hA
    rw [Nat.cast_add, Nat.cast_sum, hYfin.sdiff.cast_ncard_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ cast_rk_eq ((M i).isRkFinite_of_finite hAfin)
  obtain ⟨A₀, hA₀, hA₀eq⟩ := exists_indexedUnion_eRk_eq M Y
  have hleast : IsLeast
      ((fun A ↦ (∑ i, (M i).rk A) + (Y \ A).ncard) '' {A | A ⊆ Y}) ((indexedUnion M).rk Y) := by
    refine ⟨⟨A₀, hA₀, ?_⟩, ?_⟩
    · apply Nat.cast_injective (R := ℕ∞)
      rw [hcast_eq A₀ hA₀, ← hA₀eq, cast_rk_eq hU_fin]
    · rintro _ ⟨A, hA, rfl⟩
      apply Nat.cast_le (α := ℕ∞).mp
      rw [hcast_eq A hA, cast_rk_eq hU_fin]
      exact indexedUnion_eRk_le M Y A
  rw [hU_rk]
  exact hleast.csInf_eq.symm

/-- Natural-number Edmonds–Nash-Williams subset-rank formula for a finite family of finite
matroids. -/
theorem indexedUnion_rk_eq {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] (X : Set α) :
    (indexedUnion M).rk X =
      sInf ((fun A ↦ (∑ i, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard) ''
        {A | A ⊆ X ∩ ⋃ i, (M i).E}) :=
  indexedUnion_rk_eq_of_finite M ((finite_iUnion fun i ↦ (M i).ground_finite).inter_of_right X)

end RankFormula

/-! ### Section 3: Disjoint-Bases Criterion -/

section DisjointBases

/-- The union of pairwise disjoint bases of a finite family of rank-finite matroids is a base of
their indexed union. -/
theorem indexedUnion_isBase_of_pairwiseDisjoint_isBase {ι α : Type*} [Finite ι]
    (M : ι → Matroid α) [∀ i, (M i).RankFinite] {Bs : ι → Set α}
    (hBs : ∀ i, (M i).IsBase (Bs i)) (hdisj : Pairwise (Disjoint on Bs)) :
    (indexedUnion M).IsBase (⋃ i, Bs i) := by
  let _ := Fintype.ofFinite ι
  have hind : (indexedUnion M).Indep (⋃ i, Bs i) :=
    (indexedUnion_indep_iff M).mpr ⟨Bs, fun i ↦ (hBs i).indep, rfl⟩
  obtain ⟨B', hB', hsub⟩ := hind.exists_isBase_superset
  have hBfin : (⋃ i, Bs i).Finite := finite_iUnion fun i ↦ (hBs i).finite
  have hcard_eq : (⋃ i, Bs i).encard = ∑ i, (M i).eRank := by
    rw [encard_iUnion_eq_sum_of_pairwiseDisjoint hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ (hBs i).encard_eq_eRank
  have hle : B'.encard ≤ (⋃ i, Bs i).encard := by
    rw [hB'.encard_eq_eRank, hcard_eq]
    exact indexedUnion_eRank_le_sum M
  have heq : (⋃ i, Bs i) = B' := hBfin.eq_of_subset_of_encard_le hsub hle
  rwa [heq]

/-- For a finite family of rank-finite matroids, the rank of `indexedUnion M` equals the sum of
the component ranks if and only if the components admit pairwise disjoint bases. -/
theorem indexedUnion_rank_eq_sum_iff {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).RankFinite] :
    (indexedUnion M).rank = ∑ i, (M i).rank ↔
      ∃ Bs : ι → Set α, (∀ i, (M i).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
  constructor
  · intro hrank
    obtain ⟨B, hB⟩ := (indexedUnion M).exists_isBase
    obtain ⟨Is, hIs, hdisj, hBeq⟩ :=
      (indexedUnion_indep_iff_pairwiseDisjoint M).mp hB.indep
    have hBfin : B.Finite := hB.finite
    have hIsfin : ∀ i, (Is i).Finite := fun i ↦ hBfin.subset (hBeq ▸ subset_iUnion Is i)
    have hsum_eq : ∑ i, (Is i).ncard = ∑ i, (M i).rank := by
      have hcard : B.encard = ∑ i, (Is i).encard := by
        rw [hBeq]
        exact encard_iUnion_eq_sum_of_pairwiseDisjoint hdisj
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.cast_sum, Nat.cast_sum]
      calc
        ∑ i, ((Is i).ncard : ℕ∞) = ∑ i, (Is i).encard :=
          Finset.sum_congr rfl fun i _ ↦ (hIsfin i).cast_ncard_eq
        _ = B.encard := hcard.symm
        _ = (indexedUnion M).eRank := hB.encard_eq_eRank
        _ = ((indexedUnion M).rank : ℕ∞) := (cast_rank_eq (indexedUnion M)).symm
        _ = ((∑ i, (M i).rank : ℕ) : ℕ∞) := by rw [hrank]
        _ = ∑ i, ((M i).rank : ℕ∞) := Nat.cast_sum _ _
    have hle : ∀ i ∈ (Finset.univ : Finset ι), (Is i).ncard ≤ (M i).rank := fun i _ ↦ by
      rw [← (hIs i).rk_eq_ncard]
      exact (M i).rk_le_rank (Is i)
    have heq_each : ∀ i ∈ (Finset.univ : Finset ι), (Is i).ncard = (M i).rank :=
      (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    refine ⟨Is, fun i ↦ ?_, hdisj⟩
    obtain ⟨Bi, hBi, hsub⟩ := (hIs i).exists_isBase_superset
    have hle_i : Bi.encard ≤ (Is i).encard := by
      rw [hBi.encard_eq_eRank, ← (hIsfin i).cast_ncard_eq, heq_each i (Finset.mem_univ i),
        cast_rank_eq (M i)]
    rwa [(hIsfin i).eq_of_subset_of_encard_le hsub hle_i]
  · rintro ⟨Bs, hBs, hdisj⟩
    have hB := indexedUnion_isBase_of_pairwiseDisjoint_isBase M hBs hdisj
    apply Nat.cast_injective (R := ℕ∞)
    rw [cast_rank_eq (indexedUnion M), ← hB.encard_eq_eRank,
      encard_iUnion_eq_sum_of_pairwiseDisjoint hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hBs i).encard_eq_eRank, cast_rank_eq (M i)]

end DisjointBases

/-! ### Section 4: Edmonds Two-Matroid Intersection via Matroid Union -/

section MatroidIntersection

private lemma common_indep_ncard_add_dual_rank_le_indexedUnion_rank {α : Type*}
    (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] {I : Set α}
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) :
    I.ncard + M₂✶.rank ≤ (indexedUnion ![M₁, M₂✶]).rank := by
  have _ : M₂✶.Finite := M₂.dual_finite
  have _ : ∀ i : Fin 2, (![M₁, M₂✶] i).Finite := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  obtain ⟨B₂, hB₂, hIB₂⟩ := hI₂.exists_isBase_superset
  have hB₂d : M₂✶.IsBase (M₂.E \ B₂) := hB₂.compl_isBase_dual
  have hdisj : Disjoint I (M₂.E \ B₂) :=
    disjoint_sdiff_self_right.mono_left hIB₂
  have hUind : (indexedUnion ![M₁, M₂✶]).Indep (I ∪ (M₂.E \ B₂)) := by
    rw [indexedUnion_indep_iff]
    refine ⟨![I, M₂.E \ B₂], Fin.forall_fin_two.mpr ⟨hI₁, hB₂d.indep⟩, ?_⟩
    ext x
    simp [Fin.exists_fin_two]
  have hIfin : I.Finite := hI₁.finite
  have hB₂dfin : (M₂.E \ B₂).Finite := hB₂d.finite
  calc
    I.ncard + M₂✶.rank = I.ncard + (M₂.E \ B₂).ncard := by rw [hB₂d.ncard_eq_rank]
    _ = (I ∪ (M₂.E \ B₂)).ncard := (ncard_union_eq hdisj hIfin hB₂dfin).symm
    _ = (indexedUnion ![M₁, M₂✶]).rk (I ∪ (M₂.E \ B₂)) := hUind.rk_eq_ncard.symm
    _ ≤ (indexedUnion ![M₁, M₂✶]).rank := (indexedUnion ![M₁, M₂✶]).rk_le_rank _

/-- Bridge theorem relating maximum common independent sets of two finite matroids `M₁, M₂` on the
same ground set to the rank of the matroid union `indexedUnion ![M₁, M₂✶]`. -/
theorem exists_common_indep_add_dual_rank_eq_indexedUnion_rank {α : Type*}
    (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E) :
    ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard + M₂✶.rank = (indexedUnion ![M₁, M₂✶]).rank := by
  have _ : M₂✶.Finite := M₂.dual_finite
  have _ : ∀ i : Fin 2, (![M₁, M₂✶] i).Finite := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  obtain ⟨B, hB⟩ := (indexedUnion ![M₁, M₂✶]).exists_isBase
  obtain ⟨Is, hIs, -, hBeq⟩ := (indexedUnion_indep_iff_pairwiseDisjoint ![M₁, M₂✶]).mp hB.indep
  have hI₁ : M₁.Indep (Is 0) := hIs 0
  have hI₂d : M₂✶.Indep (Is 1) := hIs 1
  obtain ⟨B₂d, hB₂d, hI₂B₂d⟩ := hI₂d.exists_isBase_superset
  let I : Set α := Is 0 \ B₂d
  have hMI₁ : M₁.Indep I := hI₁.subset sdiff_subset
  have hMI₂ : M₂.Indep I := by
    have hB₂ : M₂.IsBase (M₂.E \ B₂d) := by
      simpa using hB₂d.compl_isBase_dual
    refine hB₂.indep.subset ?_
    intro x hx
    exact ⟨hE ▸ hI₁.subset_ground hx.1, hx.2⟩
  refine ⟨I, hMI₁, hMI₂, ?_⟩
  have hUind : (indexedUnion ![M₁, M₂✶]).Indep (I ∪ B₂d) := by
    rw [indexedUnion_indep_iff]
    refine ⟨![I, B₂d], Fin.forall_fin_two.mpr ⟨hMI₁, hB₂d.indep⟩, ?_⟩
    ext x
    simp [Fin.exists_fin_two]
  have hBsub : B ⊆ I ∪ B₂d := by
    rw [hBeq]
    intro x hx
    rcases Fin.exists_fin_two.mp (mem_iUnion.mp hx) with hx0 | hx1
    · by_cases hxB : x ∈ B₂d
      · exact Or.inr hxB
      · exact Or.inl ⟨hx0, hxB⟩
    · exact Or.inr (hI₂B₂d hx1)
  have hBeq' : B = I ∪ B₂d := hB.eq_of_subset_indep hUind hBsub
  have hdisj : Disjoint I B₂d := disjoint_sdiff_left
  calc
    I.ncard + M₂✶.rank = I.ncard + B₂d.ncard := by rw [hB₂d.ncard_eq_rank]
    _ = (I ∪ B₂d).ncard := (ncard_union_eq hdisj hMI₁.finite hB₂d.finite).symm
    _ = B.ncard := by rw [hBeq']
    _ = (indexedUnion ![M₁, M₂✶]).rank := hB.ncard_eq_rank

private lemma dual_rk_add_compl_ncard {α : Type*} (M : Matroid α) [M.Finite]
    {A : Set α} (hA : A ⊆ M.E) :
    M✶.rk A + (M.E \ A).ncard = M.rk (M.E \ A) + M✶.rank := by
  have h1 := M.dual_rk_add_rank hA
  have h2 := M.rank_add_dual_rank
  have h3 : (M.E \ A).ncard + A.ncard = M.E.ncard := by
    have h := ncard_sdiff_add_ncard M.E A M.ground_finite (M.ground_finite.subset hA)
    rwa [union_eq_left.mpr hA] at h
  omega

/-- Edmonds' two-matroid intersection min-max theorem deduced from `indexedUnion ![M₁, M₂✶]`,
the Edmonds–Nash-Williams rank formula (`exists_indexedUnion_eRk_eq`), and Whitney's dual rank
identity (`Matroid.dual_rk_add_rank`). -/
theorem edmonds_matroid_intersection_minMax {α : Type*}
    (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E) :
    sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) =
      sInf ((fun A ↦ M₁.rk A + M₂.rk (M₁.E \ A)) '' {A | A ⊆ M₁.E}) := by
  have _ : M₂✶.Finite := M₂.dual_finite
  have _ : ∀ i : Fin 2, (![M₁, M₂✶] i).Finite := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  let U := indexedUnion ![M₁, M₂✶]
  have hUE : U.E = M₁.E := by
    rw [indexedUnion_ground]
    ext x
    simp [Fin.exists_fin_two, hE]
  have hobj_shift : ∀ A ⊆ M₁.E,
      M₁.rk A + M₂✶.rk A + (M₁.E \ A).ncard = M₁.rk A + M₂.rk (M₁.E \ A) + M₂✶.rank := by
    intro A hA
    have h := dual_rk_add_compl_ncard M₂ (hE ▸ hA)
    rw [← hE] at h
    omega
  have hweak : ∀ J, M₁.Indep J → M₂.Indep J → ∀ A ⊆ M₁.E,
      J.ncard ≤ M₁.rk A + M₂.rk (M₁.E \ A) := by
    intro J hJ₁ hJ₂ A hA
    have h1 : J.ncard + M₂✶.rank ≤ U.rank :=
      common_indep_ncard_add_dual_rank_le_indexedUnion_rank M₁ M₂ hJ₁ hJ₂
    have h2 : U.rank ≤ M₁.rk A + M₂✶.rk A + (M₁.E \ A).ncard := by
      have hle := indexedUnion_eRk_le ![M₁, M₂✶] M₁.E A
      have hAfin : A.Finite := M₁.ground_finite.subset hA
      have hEAfin : (M₁.E \ A).Finite := M₁.ground_finite.sdiff
      have hUrk : U.eRk M₁.E = (U.rank : ℕ∞) := by
        rw [← hUE, eRk_ground, cast_rank_eq U]
      change U.eRk M₁.E ≤ _ at hle
      rw [hUrk, Fin.sum_univ_two] at hle
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      rw [← cast_rk_eq (M₁.isRkFinite_of_finite hAfin),
        ← cast_rk_eq (M₂✶.isRkFinite_of_finite hAfin),
        ← hEAfin.cast_ncard_eq, ← Nat.cast_add, ← Nat.cast_add] at hle
      exact Nat.cast_le.mp hle
    have h3 := hobj_shift A hA
    omega
  obtain ⟨I, hI₁, hI₂, hIeq⟩ :=
    exists_common_indep_add_dual_rank_eq_indexedUnion_rank M₁ M₂ hE
  obtain ⟨A, hA, hAeq⟩ := exists_indexedUnion_eRk_eq ![M₁, M₂✶] M₁.E
  have hAeq_nat : U.rank = M₁.rk A + M₂✶.rk A + (M₁.E \ A).ncard := by
    have hAfin : A.Finite := M₁.ground_finite.subset hA
    have hEAfin : (M₁.E \ A).Finite := M₁.ground_finite.sdiff
    have hUrk : U.eRk M₁.E = (U.rank : ℕ∞) := by
      rw [← hUE, eRk_ground, cast_rank_eq U]
    change U.eRk M₁.E = _ at hAeq
    rw [hUrk, Fin.sum_univ_two] at hAeq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hAeq
    rw [← cast_rk_eq (M₁.isRkFinite_of_finite hAfin),
      ← cast_rk_eq (M₂✶.isRkFinite_of_finite hAfin),
      ← hEAfin.cast_ncard_eq, ← Nat.cast_add, ← Nat.cast_add] at hAeq
    exact Nat.cast_injective hAeq
  have hstrong : I.ncard = M₁.rk A + M₂.rk (M₁.E \ A) := by
    change I.ncard + M₂✶.rank = U.rank at hIeq
    have h3 := hobj_shift A hA
    omega
  have hmax : IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) I.ncard := by
    refine ⟨⟨I, ⟨hI₁, hI₂⟩, rfl⟩, ?_⟩
    rintro _ ⟨J, ⟨hJ₁, hJ₂⟩, rfl⟩
    rw [hstrong]
    exact hweak J hJ₁ hJ₂ A hA
  have hmin : IsLeast ((fun C ↦ M₁.rk C + M₂.rk (M₁.E \ C)) '' {C | C ⊆ M₁.E}) I.ncard := by
    refine ⟨⟨A, hA, hstrong.symm⟩, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    exact hweak I hI₁ hI₂ C hC
  rw [hmax.csSup_eq, hmin.csInf_eq]

/-- Extended-natural (`ℕ∞`) formulation of Edmonds' two-matroid intersection min-max theorem. -/
theorem edmonds_matroid_intersection_eRk_minMax {α : Type*}
    (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E) :
    (⨆ (I : Set α) (_ : M₁.Indep I ∧ M₂.Indep I), I.encard) =
      ⨅ (A : Set α) (_ : A ⊆ M₁.E), M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  have h_eq := edmonds_matroid_intersection_minMax M₁ M₂ hE
  set k : ℕ := sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I})
  have hbdd : BddAbove (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) := by
    refine ⟨M₁.rank, ?_⟩
    rintro _ ⟨I, ⟨hI₁, -⟩, rfl⟩
    rw [← hI₁.rk_eq_ncard]
    exact M₁.rk_le_rank I
  have hne : (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}).Nonempty :=
    ⟨0, ⟨∅, ⟨M₁.empty_indep, M₂.empty_indep⟩, ncard_empty α⟩⟩
  have hk_mem : k ∈ Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I} :=
    Nat.sSup_mem hne hbdd
  have hne' : ((fun A ↦ M₁.rk A + M₂.rk (M₁.E \ A)) '' {A | A ⊆ M₁.E}).Nonempty :=
    ⟨M₁.rk ∅ + M₂.rk (M₁.E \ ∅), ⟨∅, empty_subset _, rfl⟩⟩
  have hk_mem' : k ∈ (fun A ↦ M₁.rk A + M₂.rk (M₁.E \ A)) '' {A | A ⊆ M₁.E} := by
    rw [h_eq]
    exact Nat.sInf_mem hne'
  have hlhs : (⨆ (I : Set α) (_ : M₁.Indep I ∧ M₂.Indep I), I.encard) = (k : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun I hI ↦ ?_
      rw [← hI.1.finite.cast_ncard_eq]
      exact Nat.cast_le.mpr (le_csSup hbdd ⟨I, hI, rfl⟩)
    · obtain ⟨I, hI, hIk⟩ := hk_mem
      rw [← hIk, hI.1.finite.cast_ncard_eq]
      exact le_iSup₂ (f := fun (I : Set α) (_ : M₁.Indep I ∧ M₂.Indep I) ↦ I.encard) I hI
  have hrhs : (⨅ (A : Set α) (_ : A ⊆ M₁.E), M₁.eRk A + M₂.eRk (M₁.E \ A)) = (k : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨A, hA, hAk⟩ := hk_mem'
      rw [← hAk, Nat.cast_add, cast_rk_eq (M₁.isRkFinite_of_finite (M₁.ground_finite.subset hA)),
        cast_rk_eq (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff)]
      exact iInf₂_le (f := fun (A : Set α) (_ : A ⊆ M₁.E) ↦ M₁.eRk A + M₂.eRk (M₁.E \ A)) A hA
    · refine le_iInf₂ fun A hA ↦ ?_
      rw [← cast_rk_eq (M₁.isRkFinite_of_finite (M₁.ground_finite.subset hA)),
        ← cast_rk_eq (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff), ← Nat.cast_add]
      exact Nat.cast_le.mpr (h_eq ▸ Nat.sInf_le ⟨A, hA, rfl⟩)
  rw [hlhs, hrhs]

end MatroidIntersection

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 3`-indexed finite witness on `Fin 4` demonstrating `indexedUnion`, the
Edmonds–Nash-Williams rank formula, and strict rank subadditivity
`(indexedUnion M).rank < ∑ i, (M i).rank`. -/
theorem exists_indexedUnion_strict_subadd_fin_four :
    ∃ (M : Fin 3 → Matroid (Fin 4)) (_ : ∀ i, (M i).Finite),
      (indexedUnion M).E = Set.univ ∧
      (indexedUnion M).rank = 4 ∧
      (∑ i, (M i).rank) = 5 ∧
      (indexedUnion M).rank < ∑ i, (M i).rank := by
  let E₁ : Set (Fin 4) := {0, 1, 2}
  let E₂ : Set (Fin 4) := {2, 3}
  let M : Fin 3 → Matroid (Fin 4) := ![unifOn E₁ 2, unifOn E₁ 2, unifOn E₂ 1]
  have hfin : ∀ i : Fin 3, (M i).Finite := fun i ↦ ⟨Set.toFinite _⟩
  have hEuniv : (indexedUnion M).E = Set.univ := by
    rw [indexedUnion_ground]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp [M, E₁]⟩
    · exact ⟨0, by simp [M, E₁]⟩
    · exact ⟨0, by simp [M, E₁]⟩
    · exact ⟨2, by simp [M, E₂]⟩
  have hrank : (indexedUnion M).rank = 4 := by
    have hUind : (indexedUnion M).Indep Set.univ := by
      rw [indexedUnion_indep_iff]
      let Is : Fin 3 → Set (Fin 4) := ![{0, 1}, {2}, {3}]
      refine ⟨Is, ?_, ?_⟩
      · intro i
        fin_cases i
        · change (unifOn E₁ 2).Indep ({0, 1} : Set (Fin 4))
          rw [unifOn_indep_iff]
          refine ⟨?_, by rw [encard_pair (by decide : (0 : Fin 4) ≠ 1)]; rfl⟩
          intro x hx
          rcases hx with rfl | rfl <;> simp [E₁]
        · change (unifOn E₁ 2).Indep ({2} : Set (Fin 4))
          rw [unifOn_indep_iff]
          exact ⟨by simp [E₁], by simp⟩
        · change (unifOn E₂ 1).Indep ({3} : Set (Fin 4))
          rw [unifOn_indep_iff]
          exact ⟨by simp [E₂], by simp⟩
      · ext x
        simp only [mem_univ, mem_iUnion, true_iff]
        fin_cases x
        · exact ⟨0, by simp [Is]⟩
        · exact ⟨0, by simp [Is]⟩
        · exact ⟨1, by simp [Is]⟩
        · exact ⟨2, by simp [Is]⟩
    have hbase : (indexedUnion M).IsBase Set.univ :=
      hUind.isBase_of_ground_subset_closure (by rw [hEuniv]; exact subset_closure _ _)
    rw [← hbase.ncard_eq_rank, ncard_univ, Nat.card_fin]
  have hsum : (∑ i, (M i).rank) = 5 := by
    have hE₁card : E₁.encard = 3 := by
      have h : E₁ = ({0, 1, 2} : Finset (Fin 4)) := by ext x; simp [E₁]
      rw [h, encard_coe_eq_coe_finsetCard]
      decide
    have hE₂card : E₂.encard = 2 := encard_pair (by decide : (2 : Fin 4) ≠ 3)
    have hr0 : (M 0).rank = 2 := by
      rw [rank_def, show M 0 = unifOn E₁ 2 from rfl, unifOn_eRank_eq, hE₁card]
      decide
    have hr1 : (M 1).rank = 2 := hr0
    have hr2 : (M 2).rank = 1 := by
      rw [rank_def, show M 2 = unifOn E₂ 1 from rfl, unifOn_eRank_eq, hE₂card]
      decide
    rw [Fin.sum_univ_three, hr0, hr1, hr2]
  exact ⟨M, hfin, hEuniv, hrank, hsum, by omega⟩

/-- Concrete witness on `Fin 4` demonstrating `edmonds_matroid_intersection_minMax` with strict
inequality below both individual matroid ranks. -/
theorem exists_edmonds_intersection_strict_lt_rank_fin_four :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (_ : M₁.Finite) (_ : M₂.Finite),
      M₁.E = M₂.E ∧
      M₁.rank = 2 ∧
      M₂.rank = 2 ∧
      sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) = 1 ∧
      sInf ((fun A ↦ M₁.rk A + M₂.rk (M₁.E \ A)) '' {A | A ⊆ M₁.E}) = 1 := by
  let A : Set (Fin 4) := {0, 1}
  let B : Set (Fin 4) := {2, 3}
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    rcases hxA with rfl | rfl <;> rcases hxB with h | h <;> exact absurd h (by decide)
  have hAB : A ∪ B = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    fin_cases x
    · exact Or.inl (by simp [A])
    · exact Or.inl (by simp [A])
    · exact Or.inr (by simp [B])
    · exact Or.inr (by simp [B])
  have hdisj₁ : Disjoint (unifOn A 1).E (unifOn B 1).E := by simpa using hdisj
  have hdisj₂ : Disjoint (unifOn A 2).E (loopyOn B).E := by simpa using hdisj
  let M₁ : Matroid (Fin 4) := (unifOn A 1).disjointSum (unifOn B 1) hdisj₁
  let M₂ : Matroid (Fin 4) := (unifOn A 2).disjointSum (loopyOn B) hdisj₂
  have hfin₁ : M₁.Finite := ⟨Set.toFinite _⟩
  have hfin₂ : M₂.Finite := ⟨Set.toFinite _⟩
  have hAcard : A.encard = 2 := encard_pair (by decide : (0 : Fin 4) ≠ 1)
  have hBcard : B.encard = 2 := encard_pair (by decide : (2 : Fin 4) ≠ 3)
  have hE₁ : M₁.E = Set.univ := by
    change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, hAB]
  have hE₂ : M₂.E = Set.univ := by
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, loopyOn_ground, hAB]
  have hE : M₁.E = M₂.E := hE₁.trans hE₂.symm
  have hr₁ : M₁.rank = 2 := by
    change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hAcard]; decide
    have h2 : (unifOn B 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hBcard]; decide
    rw [h1, h2]
  have hr₂ : M₂.rank = 2 := by
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A 2).rank = 2 := by rw [rank_def, unifOn_eRank_eq, hAcard]; decide
    have h2 : (loopyOn B).rank = 0 := by rw [rank_def, eRank_loopyOn]; rfl
    rw [h1, h2]
  have hsup : sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) = 1 := by
    have h0B : ({0} : Set (Fin 4)) ∩ B = ∅ := by
      ext x; simp [B]
    have h0ind₁ : M₁.Indep {0} := by
      change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).Indep {0}
      rw [disjointSum_indep_iff]
      refine ⟨?_, ?_, by simp [hAB]⟩
      · rw [unifOn_ground, unifOn_indep_iff]
        exact ⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩
      · rw [unifOn_ground, h0B, unifOn_indep_iff]
        exact ⟨empty_subset _, by simp⟩
    have h0ind₂ : M₂.Indep {0} := by
      change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).Indep {0}
      rw [disjointSum_indep_iff]
      refine ⟨?_, ?_, by simp [hAB]⟩
      · rw [unifOn_ground, unifOn_indep_iff]
        exact ⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩
      · rw [loopyOn_ground, h0B, loopyOn_indep_iff]
    have hmax : IsGreatest (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) 1 := by
      refine ⟨⟨{0}, ⟨h0ind₁, h0ind₂⟩, ncard_singleton 0⟩, ?_⟩
      rintro _ ⟨I, ⟨hI₁, hI₂⟩, rfl⟩
      change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).Indep I at hI₁
      change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).Indep I at hI₂
      rw [disjointSum_indep_iff] at hI₁ hI₂
      have hIB : I ∩ B = ∅ := by simpa [loopyOn_ground, loopyOn_indep_iff] using hI₂.2.1
      have hIA : I ⊆ A := by
        intro x hx
        have hmem : x ∈ A ∪ B := by rw [hAB]; trivial
        rcases hmem with hxA | hxB
        · exact hxA
        · exact absurd (show x ∈ I ∩ B from ⟨hx, hxB⟩) (by rw [hIB]; simp)
      have hle := (unifOn_indep_iff.mp hI₁.1).2
      rw [unifOn_ground, inter_eq_left.mpr hIA, ← (Set.toFinite I).cast_ncard_eq] at hle
      exact Nat.cast_le.mp hle
    exact hmax.csSup_eq
  refine ⟨M₁, M₂, hfin₁, hfin₂, hE, hr₁, hr₂, hsup, ?_⟩
  rw [← edmonds_matroid_intersection_minMax M₁ M₂ hE, hsup]

/-- Infinite-ground finitary witness on `ℕ` demonstrating `indexedUnion` beyond finite matroids. -/
theorem exists_indexedUnion_infinite_ground_nat :
    ∃ (M : Bool → Matroid ℕ) (_ : ∀ b, (M b).Finitary),
      (indexedUnion M).E = Set.univ ∧
      ¬ (indexedUnion M).Finite ∧
      (indexedUnion M).eRank = 5 := by
  let M : Bool → Matroid ℕ := fun b ↦ if b then unifOn Set.univ 3 else unifOn Set.univ 2
  have hM : ∀ b : Bool, (M b).Finitary := fun b ↦ by cases b <;> dsimp [M] <;> infer_instance
  refine ⟨M, hM, ?_, ?_, ?_⟩
  · rw [indexedUnion_ground]
    ext x
    simp [M, Bool.exists_bool]
  · intro hfin
    have hEuniv : (indexedUnion M).E = Set.univ := by
      rw [indexedUnion_ground]
      ext x
      simp [M, Bool.exists_bool]
    exact Set.infinite_univ (hEuniv ▸ hfin.ground_finite)
  · refine le_antisymm ?_ ?_
    · calc
        (indexedUnion M).eRank ≤ ∑ b : Bool, (M b).eRank := indexedUnion_eRank_le_sum M
        _ = (M false).eRank + (M true).eRank := by simp [add_comm]
        _ ≤ 2 + 3 := by
          gcongr
          · simp [M, unifOn_eRank_eq]
          · simp [M, unifOn_eRank_eq]
        _ = 5 := by norm_num
    · let S : Set ℕ := {0, 1, 2, 3, 4}
      have hSind : (indexedUnion M).Indep S := by
        rw [indexedUnion_indep_iff]
        let Is : Bool → Set ℕ := fun b ↦ if b then {2, 3, 4} else {0, 1}
        refine ⟨Is, ?_, ?_⟩
        · intro b
          cases b
          · change (unifOn Set.univ 2).Indep ({0, 1} : Set ℕ)
            rw [unifOn_indep_iff]
            exact ⟨subset_univ _, by rw [encard_pair (by decide : (0 : ℕ) ≠ 1)]; rfl⟩
          · change (unifOn Set.univ 3).Indep ({2, 3, 4} : Set ℕ)
            rw [unifOn_indep_iff]
            refine ⟨subset_univ _, ?_⟩
            have h : ({2, 3, 4} : Set ℕ) = ({2, 3, 4} : Finset ℕ) := by ext x; simp
            rw [h, encard_coe_eq_coe_finsetCard]
            decide
        · ext x
          simp only [S, Is, mem_iUnion, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte,
            mem_insert_iff, mem_singleton_iff]
          tauto
      have hScard : S.encard = 5 := by
        have h : S = ({0, 1, 2, 3, 4} : Finset ℕ) := by ext x; simp [S]
        rw [h, encard_coe_eq_coe_finsetCard]
        decide
      rw [← hScard, ← hSind.eRk_eq_encard]
      exact (indexedUnion M).eRk_le_eRank S

end Witnesses

end Matroid
