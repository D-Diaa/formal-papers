/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Hierarchical.Basic

/-!
# Threshold-Cut Complete-Linkage Clustering, Merge Monotonicity, and Partition Recovery

Agglomerative threshold-cut complete-linkage clustering on finite observation sets equipped with a
real-valued dissimilarity `d : ι → ι → ℝ`, built atop `ProbabilityTheory.completeLinkageDist` and
`ProbabilityTheory.exists_min_completeLinkageDist` from `PaperLib.Statistics.Hierarchical.Basic`.
This module develops localized `completeLinkageDist` extensions (`lt_completeLinkageDist_iff`,
monotonicity, and the Lance–Williams linear-absolute parameterization), closest-pair merge
operators and dendrogram merge-height monotonicity, canonical threshold-cut clustering
(`completeLinkThresholdPartition`), and tie-breaking-independent exact partition recovery under
separated within/between-cluster dissimilarities.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `ProbabilityTheory.IsClosestCompleteLinkPair`: predicate asserting that an ordered pair of
  distinct clusters attains the minimum complete-linkage dissimilarity in a cluster family.
- `ProbabilityTheory.mergeClusterPair`: agglomerative merge operator replacing two clusters by
  their union.
- `ProbabilityTheory.singletonPartition`: initial discrete singleton partition of a finite set.
- `ProbabilityTheory.completeLinkStep`: single thresholded complete-linkage agglomerative merge
  step at cutoff `α`.
- `ProbabilityTheory.completeLinkThresholdPartition`: canonical threshold-cut complete-linkage
  partition obtained by iterating `completeLinkStep` to termination.
- `ProbabilityTheory.CompleteLinkThresholdReachable`: nondeterministic reachability along valid
  thresholded complete-linkage merge steps across arbitrary tie-breaking choices.

## Main results

- `ProbabilityTheory.lt_completeLinkageDist_iff`,
  `ProbabilityTheory.completeLinkageDist_nonneg_of_mem`,
  `ProbabilityTheory.completeLinkageDist_symm_of_mem`,
  `ProbabilityTheory.completeLinkageDist_mono`,
  `ProbabilityTheory.completeLinkageDist_eq_lanceWilliams`: strict threshold, localized
  nonnegativity and symmetry, inclusion monotonicity, and Lance–Williams linear-absolute
  parameterization for `ProbabilityTheory.completeLinkageDist`.
- `ProbabilityTheory.isClusterPartition_mergeClusterPair`,
  `ProbabilityTheory.card_mergeClusterPair`,
  `ProbabilityTheory.completeLinkageDist_le_of_mem_mergeClusterPair`,
  `ProbabilityTheory.completeLinkageDist_le_of_mergeClusterPair_closest`: partition preservation,
  cardinality decrement, and dendrogram merge-height monotonicity (absence of inversions).
- `ProbabilityTheory.isClusterPartition_completeLinkThresholdPartition`,
  `ProbabilityTheory.nonempty_of_mem_completeLinkThresholdPartition`,
  `ProbabilityTheory.lt_completeLinkageDist_of_mem_completeLinkThresholdPartition`,
  `ProbabilityTheory.le_of_mem_completeLinkThresholdPartition`: partition, cut-termination, and
  within-cluster diameter compactness guarantees for `completeLinkThresholdPartition`.
- `ProbabilityTheory.eq_of_separated_of_refines`,
  `ProbabilityTheory.eq_of_completeLinkThresholdReachable_of_separated`,
  `ProbabilityTheory.completeLinkThresholdPartition_eq_of_separated`,
  `ProbabilityTheory.completeLinkThresholdPartition_eq_singletonPartition`,
  `ProbabilityTheory.completeLinkThresholdPartition_eq_singleton_self`: tie-breaking-independent
  exact partition recovery and discrete/merged boundary regimes.

## References

- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York (2009), Section 14.3.12, `doi:10.1007/978-0-387-84858-7`.
- N. Jardine and R. Sibson, *Mathematical Taxonomy*, Wiley (1971).
- L. Kaufman and P. J. Rousseeuw, *Finding Groups in Data*, Wiley (1990),
  `doi:10.1002/9780470316801`.
- G. N. Lance and W. T. Williams, "A general theory of classificatory sorting strategies:
  1. Hierarchical systems", *The Computer Journal* **9**(4) (1967), 373–380,
  `doi:10.1093/comjnl/9.4.373`.
-/

public section

namespace ProbabilityTheory

/-! ### Section 1: Localized and Lance–Williams Extensions for `completeLinkageDist` -/

section CompleteLinkageDistExtensions
variable {ι : Type*}

/-- Strict lower-bound characterization of `completeLinkageDist` on nonempty clusters. -/
theorem lt_completeLinkageDist_iff {d : ι → ι → ℝ} {I J : Finset ι} {α : ℝ}
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    α < completeLinkageDist d I J ↔ ∃ a ∈ I, ∃ b ∈ J, α < d a b := by
  rw [completeLinkageDist_eq_sup' d hI hJ, Finset.lt_sup'_iff]
  simp only [Prod.exists, Finset.mem_product]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hlt⟩ ↦ ⟨a, ha, b, hb, hlt⟩,
    fun ⟨a, ha, b, hb, hlt⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hlt⟩⟩

/-- Localized nonnegativity of `completeLinkageDist` whenever `d` is nonnegative on $I \times J$. -/
lemma completeLinkageDist_nonneg_of_mem {d : ι → ι → ℝ} {I J : Finset ι}
    (hnn : ∀ a ∈ I, ∀ b ∈ J, 0 ≤ d a b) : 0 ≤ completeLinkageDist d I J := by
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · obtain ⟨a, ha⟩ := hI
      obtain ⟨b, hb⟩ := hJ
      exact (hnn a ha b hb).trans (le_completeLinkageDist d ha hb)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, completeLinkageDist_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, completeLinkageDist_empty_left]

/-- Localized symmetry of `completeLinkageDist` whenever `d` is symmetric across $I \times J$. -/
theorem completeLinkageDist_symm_of_mem {d : ι → ι → ℝ} {I J : Finset ι}
    (hsym : ∀ a ∈ I, ∀ b ∈ J, d a b = d b a) :
    completeLinkageDist d I J = completeLinkageDist d J I := by
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · refine le_antisymm ?_ ?_
      · exact (completeLinkageDist_le_iff d hI hJ _).mpr fun a ha b hb ↦ by
          rw [hsym a ha b hb]; exact le_completeLinkageDist d hb ha
      · exact (completeLinkageDist_le_iff d hJ hI _).mpr fun b hb a ha ↦ by
          rw [← hsym a ha b hb]; exact le_completeLinkageDist d ha hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, completeLinkageDist_empty_right,
        completeLinkageDist_empty_left]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, completeLinkageDist_empty_left,
      completeLinkageDist_empty_right]

/-- Set-inclusion monotonicity of `completeLinkageDist` on nonempty clusters. -/
theorem completeLinkageDist_mono {d : ι → ι → ℝ} {I₁ I₂ J₁ J₂ : Finset ι}
    (hI₁ : I₁.Nonempty) (hJ₁ : J₁.Nonempty) (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂) :
    completeLinkageDist d I₁ J₁ ≤ completeLinkageDist d I₂ J₂ := by
  rw [completeLinkageDist_le_iff d hI₁ hJ₁]
  exact fun a ha b hb ↦ le_completeLinkageDist d (hI ha) (hJ hb)

/-- **Lance–Williams linear-absolute parameterization** ($\alpha_I = \alpha_J = 1/2$, $\beta = 0$,
$\gamma = 1/2$) for `completeLinkageDist` on nonempty clusters $I, J, K$. -/
theorem completeLinkageDist_eq_lanceWilliams [DecidableEq ι] (d : ι → ι → ℝ) {I J K : Finset ι}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hK : K.Nonempty) :
    completeLinkageDist d (I ∪ J) K =
      (1 / 2 : ℝ) * completeLinkageDist d I K + (1 / 2 : ℝ) * completeLinkageDist d J K +
        (1 / 2 : ℝ) * |completeLinkageDist d I K - completeLinkageDist d J K| := by
  rw [completeLinkageDist_union_left d hI hJ hK]
  rcases le_total (completeLinkageDist d I K) (completeLinkageDist d J K) with hle | hge
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · rw [max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring

end CompleteLinkageDistExtensions

/-! ### Section 2: Agglomerative Complete-Linkage Step and Merge-Height Monotonicity -/

section MergeMonotonicity
variable {ι : Type*}

/-- Predicate asserting that $(I, J)$ is a distinct pair of clusters in $P$ attaining the minimum
complete-linkage dissimilarity across all ordered distinct pairs in $P$. -/
def IsClosestCompleteLinkPair (d : ι → ι → ℝ) (P : Finset (Finset ι)) (I J : Finset ι) : Prop :=
  I ∈ P ∧ J ∈ P ∧ I ≠ J ∧
    ∀ K ∈ P, ∀ L ∈ P, K ≠ L → completeLinkageDist d I J ≤ completeLinkageDist d K L

/-- Definitional unfolding of `IsClosestCompleteLinkPair`. -/
lemma isClosestCompleteLinkPair_def (d : ι → ι → ℝ) (P : Finset (Finset ι)) (I J : Finset ι) :
    IsClosestCompleteLinkPair d P I J =
      (I ∈ P ∧ J ∈ P ∧ I ≠ J ∧
        ∀ K ∈ P, ∀ L ∈ P, K ≠ L → completeLinkageDist d I J ≤ completeLinkageDist d K L) := by rfl

/-- Characterization of `IsClosestCompleteLinkPair`. -/
@[simp, grind =]
lemma isClosestCompleteLinkPair_iff (d : ι → ι → ℝ) (P : Finset (Finset ι)) (I J : Finset ι) :
    IsClosestCompleteLinkPair d P I J ↔
      I ∈ P ∧ J ∈ P ∧ I ≠ J ∧
        ∀ K ∈ P, ∀ L ∈ P, K ≠ L → completeLinkageDist d I J ≤ completeLinkageDist d K L := Iff.rfl

/-- Left membership projection of `IsClosestCompleteLinkPair`. -/
lemma IsClosestCompleteLinkPair.mem_left {d : ι → ι → ℝ} {P : Finset (Finset ι)} {I J : Finset ι}
    (h : IsClosestCompleteLinkPair d P I J) : I ∈ P := h.1

/-- Right membership projection of `IsClosestCompleteLinkPair`. -/
lemma IsClosestCompleteLinkPair.mem_right {d : ι → ι → ℝ} {P : Finset (Finset ι)} {I J : Finset ι}
    (h : IsClosestCompleteLinkPair d P I J) : J ∈ P := h.2.1

/-- Distinctness projection of `IsClosestCompleteLinkPair`. -/
lemma IsClosestCompleteLinkPair.ne {d : ι → ι → ℝ} {P : Finset (Finset ι)} {I J : Finset ι}
    (h : IsClosestCompleteLinkPair d P I J) : I ≠ J := h.2.2.1

/-- Minimality projection of `IsClosestCompleteLinkPair`. -/
lemma IsClosestCompleteLinkPair.le {d : ι → ι → ℝ} {P : Finset (Finset ι)} {I J : Finset ι}
    (h : IsClosestCompleteLinkPair d P I J) {K L : Finset ι} (hK : K ∈ P) (hL : L ∈ P)
    (hne : K ≠ L) : completeLinkageDist d I J ≤ completeLinkageDist d K L :=
  h.2.2.2 K hK L hL hne

/-- Agglomerative merge operator replacing two clusters $I, J \in P$ by their union $I \cup J$. -/
def mergeClusterPair [DecidableEq ι] (P : Finset (Finset ι)) (I J : Finset ι) :
    Finset (Finset ι) :=
  (P.erase I |>.erase J) ∪ {I ∪ J}

/-- Definitional unfolding of `mergeClusterPair`. -/
lemma mergeClusterPair_def [DecidableEq ι] (P : Finset (Finset ι)) (I J : Finset ι) :
    mergeClusterPair P I J = (P.erase I |>.erase J) ∪ {I ∪ J} := by rfl

/-- Membership characterization for `mergeClusterPair`. -/
@[simp, grind =]
lemma mem_mergeClusterPair [DecidableEq ι] (P : Finset (Finset ι)) (I J C : Finset ι) :
    C ∈ mergeClusterPair P I J ↔ (C ≠ J ∧ C ≠ I ∧ C ∈ P) ∨ C = I ∪ J := by
  rw [mergeClusterPair_def, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
    Finset.mem_singleton]

/-- Symmetry of `mergeClusterPair` in the merged pair $(I, J)$. -/
lemma mergeClusterPair_comm [DecidableEq ι] (P : Finset (Finset ι)) (I J : Finset ι) :
    mergeClusterPair P I J = mergeClusterPair P J I := by
  ext C
  simp only [mem_mergeClusterPair, Finset.union_comm I J]
  tauto

/-- The merged cluster $I \cup J$ belongs to `mergeClusterPair P I J`. -/
lemma union_mem_mergeClusterPair [DecidableEq ι] (P : Finset (Finset ι)) (I J : Finset ι) :
    I ∪ J ∈ mergeClusterPair P I J :=
  (mem_mergeClusterPair P I J (I ∪ J)).mpr (Or.inr rfl)

/-- Every cluster in `P` distinct from `I` and `J` persists in `mergeClusterPair P I J`. -/
lemma mem_mergeClusterPair_of_mem [DecidableEq ι] {P : Finset (Finset ι)} {I J K : Finset ι}
    (hK : K ∈ P) (hKI : K ≠ I) (hKJ : K ≠ J) : K ∈ mergeClusterPair P I J :=
  (mem_mergeClusterPair P I J K).mpr (Or.inl ⟨hKJ, hKI, hK⟩)

/-- Merging any two clusters in a valid partition of `S` preserves `IsClusterPartition S · id`. -/
theorem isClusterPartition_mergeClusterPair [DecidableEq ι] {S : Finset ι}
    {P : Finset (Finset ι)} {I J : Finset ι} (hP : IsClusterPartition S P id)
    (hI : I ∈ P) (hJ : J ∈ P) : IsClusterPartition S (mergeClusterPair P I J) id := by
  rw [isClusterPartition_iff]
  refine ⟨Finset.ext fun x ↦ ?_, ?_⟩
  · simp only [Finset.mem_biUnion, id_eq, mem_mergeClusterPair]
    constructor
    · rintro ⟨C, (⟨-, -, hCP⟩ | rfl), hx⟩
      · exact hP.subset hCP hx
      · rcases Finset.mem_union.mp hx with hxI | hxJ
        · exact hP.subset hI hxI
        · exact hP.subset hJ hxJ
    · intro hx
      obtain ⟨C, hCP, hxC⟩ := hP.exists_mem_of_mem hx
      by_cases hCI : C = I
      · exact ⟨I ∪ J, Or.inr rfl, Finset.mem_union_left J (hCI ▸ hxC)⟩
      · by_cases hCJ : C = J
        · exact ⟨I ∪ J, Or.inr rfl, Finset.mem_union_right I (hCJ ▸ hxC)⟩
        · exact ⟨C, Or.inl ⟨hCJ, hCI, hCP⟩, hxC⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun, id_eq]
    rcases (mem_mergeClusterPair P I J C₁).mp hC₁ with ⟨hC₁J, hC₁I, hC₁P⟩ | rfl
    · rcases (mem_mergeClusterPair P I J C₂).mp hC₂ with ⟨-, -, hC₂P⟩ | rfl
      · exact hP.disjoint hC₁P hC₂P hne
      · exact Finset.disjoint_union_right.mpr
          ⟨hP.disjoint hC₁P hI hC₁I, hP.disjoint hC₁P hJ hC₁J⟩
    · rcases (mem_mergeClusterPair P I J C₂).mp hC₂ with ⟨hC₂J, hC₂I, hC₂P⟩ | rfl
      · exact Finset.disjoint_union_left.mpr
          ⟨hP.disjoint hI hC₂P hC₂I.symm, hP.disjoint hJ hC₂P hC₂J.symm⟩
      · exact absurd rfl hne

/-- Merging clusters in a family of nonempty clusters preserves cluster nonemptiness. -/
theorem nonempty_of_mem_mergeClusterPair [DecidableEq ι] {P : Finset (Finset ι)} {I J C : Finset ι}
    (hneP : ∀ K ∈ P, K.Nonempty) (hI : I ∈ P) (hC : C ∈ mergeClusterPair P I J) :
    C.Nonempty := by
  rcases (mem_mergeClusterPair P I J C).mp hC with ⟨-, -, hCP⟩ | rfl
  · exact hneP C hCP
  · exact (hneP I hI).mono Finset.subset_union_left

/-- Merging two distinct clusters in a nonempty-cluster partition of `S` decreases the cluster
count by exactly `1`. -/
theorem card_mergeClusterPair [DecidableEq ι] {S : Finset ι} {P : Finset (Finset ι)}
    {I J : Finset ι} (hP : IsClusterPartition S P id) (hneP : ∀ C ∈ P, C.Nonempty)
    (hI : I ∈ P) (hJ : J ∈ P) (hne : I ≠ J) :
    (mergeClusterPair P I J).card + 1 = P.card := by
  have hnotMem : I ∪ J ∉ (P.erase I).erase J := by
    intro hmem
    have hmem1 := Finset.mem_erase.mp hmem
    have hmem2 := Finset.mem_erase.mp hmem1.2
    obtain ⟨x, hxI⟩ := hneP I hI
    exact Finset.disjoint_left.mp (hP.disjoint hI hmem2.2 hmem2.1.symm)
      hxI (Finset.mem_union_left J hxI)
  have hJ_mem : J ∈ P.erase I := Finset.mem_erase.mpr ⟨hne.symm, hJ⟩
  rw [mergeClusterPair_def,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotMem),
    Finset.card_singleton, Finset.card_erase_add_one hJ_mem, Finset.card_erase_add_one hI]

/-- **Dendrogram merge-height monotonicity**: when a closest complete-linkage pair $(I, J)$ in a
family $P$ of nonempty clusters is merged, every distinct pair $(K, L)$ in `mergeClusterPair P I J`
has complete-linkage dissimilarity at least $D_{\mathrm{CL}}(I, J)$. -/
theorem completeLinkageDist_le_of_mem_mergeClusterPair [DecidableEq ι] {d : ι → ι → ℝ}
    {P : Finset (Finset ι)} {I J K L : Finset ι} (hneP : ∀ C ∈ P, C.Nonempty)
    (hmin : IsClosestCompleteLinkPair d P I J) (hK : K ∈ mergeClusterPair P I J)
    (hL : L ∈ mergeClusterPair P I J) (hKL : K ≠ L) :
    completeLinkageDist d I J ≤ completeLinkageDist d K L := by
  rcases (mem_mergeClusterPair P I J K).mp hK with ⟨-, hKI, hKP⟩ | rfl
  · rcases (mem_mergeClusterPair P I J L).mp hL with ⟨-, -, hLP⟩ | rfl
    · exact hmin.le hKP hLP hKL
    · rw [completeLinkageDist_union_right d (hneP K hKP) (hneP I hmin.mem_left)
        (hneP J hmin.mem_right)]
      exact (hmin.le hKP hmin.mem_left hKI).trans (le_max_left _ _)
  · rcases (mem_mergeClusterPair P I J L).mp hL with ⟨-, hLI, hLP⟩ | rfl
    · rw [completeLinkageDist_union_left d (hneP I hmin.mem_left) (hneP J hmin.mem_right)
        (hneP L hLP)]
      exact (hmin.le hmin.mem_left hLP hLI.symm).trans (le_max_left _ _)
    · exact absurd rfl hKL

/-- **Absence of dendrogram inversions**: consecutive closest-pair merge heights along
complete-linkage agglomerative steps are nondecreasing. -/
theorem completeLinkageDist_le_of_mergeClusterPair_closest [DecidableEq ι] {d : ι → ι → ℝ}
    {P : Finset (Finset ι)} {I₁ J₁ I₂ J₂ : Finset ι} (hneP : ∀ C ∈ P, C.Nonempty)
    (hmin₁ : IsClosestCompleteLinkPair d P I₁ J₁)
    (hmin₂ : IsClosestCompleteLinkPair d (mergeClusterPair P I₁ J₁) I₂ J₂) :
    completeLinkageDist d I₁ J₁ ≤ completeLinkageDist d I₂ J₂ :=
  completeLinkageDist_le_of_mem_mergeClusterPair hneP hmin₁ hmin₂.mem_left hmin₂.mem_right hmin₂.ne

end MergeMonotonicity

/-! ### Section 3: Threshold-Cut Complete-Linkage Clustering and Compactness -/

section ThresholdClustering
variable {ι : Type*} [DecidableEq ι]

/-- Initial discrete singleton partition $\{\{x\} : x \in S\}$ of a finite sample set $S$. -/
def singletonPartition (S : Finset ι) : Finset (Finset ι) :=
  S.image ({·})

/-- Definitional unfolding of `singletonPartition`. -/
lemma singletonPartition_def (S : Finset ι) :
    singletonPartition S = S.image ({·}) := by rfl

/-- Membership characterization for `singletonPartition`. -/
@[simp, grind =]
lemma mem_singletonPartition (S : Finset ι) (C : Finset ι) :
    C ∈ singletonPartition S ↔ ∃ x ∈ S, {x} = C := by
  rw [singletonPartition_def, Finset.mem_image]

/-- The singleton partition of the empty set is empty. -/
@[simp, grind =]
lemma singletonPartition_empty : singletonPartition (∅ : Finset ι) = ∅ := by
  rw [singletonPartition_def, Finset.image_empty]

/-- For every $x \in S$, $\{x\}$ belongs to `singletonPartition S`. -/
lemma singleton_mem_singletonPartition {S : Finset ι} {x : ι} (hx : x ∈ S) :
    {x} ∈ singletonPartition S :=
  (mem_singletonPartition S {x}).mpr ⟨x, hx, rfl⟩

/-- Cardinality of `singletonPartition S` equals `S.card`. -/
@[simp, grind =]
lemma card_singletonPartition (S : Finset ι) : (singletonPartition S).card = S.card := by
  rw [singletonPartition_def]
  exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ Finset.singleton_injective h

/-- `singletonPartition S` is a valid cluster partition of `S`. -/
theorem isClusterPartition_singletonPartition (S : Finset ι) :
    IsClusterPartition S (singletonPartition S) id := by
  rw [isClusterPartition_iff]
  refine ⟨Finset.ext fun x ↦ ?_, ?_⟩
  · simp only [Finset.mem_biUnion, mem_singletonPartition, id_eq]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hx⟩ ↦ (Finset.mem_singleton.mp hx) ▸ hy,
      fun hx ↦ ⟨{x}, ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨x₁, -, rfl⟩ := (mem_singletonPartition S C₁).mp hC₁
    obtain ⟨x₂, -, rfl⟩ := (mem_singletonPartition S C₂).mp hC₂
    dsimp only [Function.onFun, id_eq]
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg ({·}) h)

/-- Every cluster in `singletonPartition S` is nonempty. -/
lemma nonempty_of_mem_singletonPartition {S : Finset ι} {C : Finset ι}
    (hC : C ∈ singletonPartition S) : C.Nonempty := by
  obtain ⟨x, -, rfl⟩ := (mem_singletonPartition S C).mp hC
  exact Finset.singleton_nonempty x

/-- Single thresholded complete-linkage step: merges a closest distinct cluster pair $(I, J)$ when
$D_{\mathrm{CL}}(I, J) \le \alpha$, and otherwise leaves $P$ unchanged. -/
noncomputable def completeLinkStep (d : ι → ι → ℝ) (α : ℝ)
    (P : Finset (Finset ι)) : Finset (Finset ι) :=
  @dite (Finset (Finset ι))
    (∃ p : Finset ι × Finset ι,
      IsClosestCompleteLinkPair d P p.1 p.2 ∧ completeLinkageDist d p.1 p.2 ≤ α)
    (Classical.propDecidable _)
    (fun h ↦ mergeClusterPair P h.choose.1 h.choose.2)
    (fun _ ↦ P)

/-- Definitional unfolding of `completeLinkStep`. -/
lemma completeLinkStep_def (d : ι → ι → ℝ) (α : ℝ) (P : Finset (Finset ι)) :
    completeLinkStep d α P =
      @dite (Finset (Finset ι))
        (∃ p : Finset ι × Finset ι,
          IsClosestCompleteLinkPair d P p.1 p.2 ∧ completeLinkageDist d p.1 p.2 ≤ α)
        (Classical.propDecidable _)
        (fun h ↦ mergeClusterPair P h.choose.1 h.choose.2)
        (fun _ ↦ P) := by rfl

/-- When all distinct cluster pairs in `P` exceed threshold $\alpha$, `completeLinkStep d α` fixes
`P`. -/
theorem completeLinkStep_eq_self_of_forall_lt {d : ι → ι → ℝ} {α : ℝ} {P : Finset (Finset ι)}
    (hgt : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → α < completeLinkageDist d I J) :
    completeLinkStep d α P = P := by
  rw [completeLinkStep_def]; split
  · next h =>
    obtain ⟨p, hp, hle⟩ := h
    exact absurd hle (not_le_of_gt (hgt p.1 hp.mem_left p.2 hp.mem_right hp.ne))
  · rfl

/-- Whenever some distinct cluster pair in `P` has complete-linkage dissimilarity at most $\alpha$,
`completeLinkStep d α P` merges a closest pair $(I, J)$ satisfying
$D_{\mathrm{CL}}(I, J) \le \alpha$. -/
theorem exists_closest_merge_of_exists_le {d : ι → ι → ℝ} {α : ℝ} {P : Finset (Finset ι)}
    (hex : ∃ I ∈ P, ∃ J ∈ P, I ≠ J ∧ completeLinkageDist d I J ≤ α) :
    ∃ I J, IsClosestCompleteLinkPair d P I J ∧ completeLinkageDist d I J ≤ α ∧
      completeLinkStep d α P = mergeClusterPair P I J := by
  obtain ⟨I₀, hI₀, J₀, hJ₀, hne₀, hle₀⟩ := hex
  have hcard : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨I₀, hI₀, J₀, hJ₀, hne₀⟩
  obtain ⟨I₁, hI₁, J₁, hJ₁, hne₁, hmin₁⟩ := exists_min_completeLinkageDist d hcard
  have hcl₁ : IsClosestCompleteLinkPair d P I₁ J₁ := ⟨hI₁, hJ₁, hne₁, hmin₁⟩
  have hex_min : ∃ p : Finset ι × Finset ι,
      IsClosestCompleteLinkPair d P p.1 p.2 ∧ completeLinkageDist d p.1 p.2 ≤ α :=
    ⟨(I₁, J₁), hcl₁, (hcl₁.le hI₀ hJ₀ hne₀).trans hle₀⟩
  rw [completeLinkStep_def]; split
  · next h => exact ⟨h.choose.1, h.choose.2, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · next h => exact absurd hex_min h

/-- Deterministic step formula when $(I, J)$ is the unique unordered closest pair in $P$ with
$D_{\mathrm{CL}}(I, J) \le \alpha$. -/
theorem completeLinkStep_eq_mergeClusterPair_of_strict_min {d : ι → ι → ℝ} {α : ℝ}
    {P : Finset (Finset ι)} {I J : Finset ι} (hI : I ∈ P) (hJ : J ∈ P) (hne : I ≠ J)
    (hle : completeLinkageDist d I J ≤ α)
    (hsymIJ : completeLinkageDist d J I = completeLinkageDist d I J)
    (hstrict : ∀ K ∈ P, ∀ L ∈ P, K ≠ L → ¬ ((K = I ∧ L = J) ∨ (K = J ∧ L = I)) →
      completeLinkageDist d I J < completeLinkageDist d K L) :
    completeLinkStep d α P = mergeClusterPair P I J := by
  have hminIJ : IsClosestCompleteLinkPair d P I J := by
    refine ⟨hI, hJ, hne, fun K hK L hL hKL ↦ ?_⟩
    by_cases hpair : (K = I ∧ L = J) ∨ (K = J ∧ L = I)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · exact hsymIJ.symm.le
    · exact (hstrict K hK L hL hKL hpair).le
  obtain ⟨I', J', hmin', -, hstep⟩ :=
    exists_closest_merge_of_exists_le ⟨I, hI, J, hJ, hne, hle⟩
  rw [hstep]
  by_cases hpair : (I' = I ∧ J' = J) ∨ (I' = J ∧ J' = I)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mergeClusterPair_comm P I' J'
  · have hdist_eq : completeLinkageDist d I' J' = completeLinkageDist d I J :=
      le_antisymm (hmin'.le hI hJ hne) (hminIJ.le hmin'.mem_left hmin'.mem_right hmin'.ne)
    exact absurd hdist_eq.symm
      (ne_of_lt (hstrict I' hmin'.mem_left J' hmin'.mem_right hmin'.ne hpair))

/-- Threshold-cut complete-linkage hierarchical clustering partition on $S$ at cutoff $\alpha$,
starting from `singletonPartition S` and iterating `completeLinkStep d α` to termination. -/
noncomputable def completeLinkThresholdPartition (S : Finset ι) (d : ι → ι → ℝ) (α : ℝ) :
    Finset (Finset ι) :=
  (completeLinkStep d α)^[S.card] (singletonPartition S)

/-- Definitional unfolding of `completeLinkThresholdPartition`. -/
lemma completeLinkThresholdPartition_def (S : Finset ι) (d : ι → ι → ℝ) (α : ℝ) :
    completeLinkThresholdPartition S d α =
      (completeLinkStep d α)^[S.card] (singletonPartition S) := by rfl

/-- On the empty sample set, `completeLinkThresholdPartition` returns the empty partition. -/
@[simp, grind =]
theorem completeLinkThresholdPartition_empty (d : ι → ι → ℝ) (α : ℝ) :
    completeLinkThresholdPartition (∅ : Finset ι) d α = ∅ := by
  rw [completeLinkThresholdPartition_def, Finset.card_empty, Function.iterate_zero_apply,
    singletonPartition_empty]

private lemma iterate_completeLinkStep_props {S : Finset ι} (d : ι → ι → ℝ) (α : ℝ) :
    ∀ (k : ℕ) {P : Finset (Finset ι)},
      IsClusterPartition S P id → (∀ C ∈ P, C.Nonempty) → P.card ≤ k →
      IsClusterPartition S ((completeLinkStep d α)^[k] P) id ∧
        (∀ C ∈ (completeLinkStep d α)^[k] P, C.Nonempty) ∧
        (∀ I ∈ (completeLinkStep d α)^[k] P, ∀ J ∈ (completeLinkStep d α)^[k] P,
          I ≠ J → α < completeLinkageDist d I J)
  | 0, P, hP, hneP, hcard => by
    have hPempty : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hPempty
    have hSempty : S = ∅ := by
      simpa using hP.biUnion_eq.symm
    subst hSempty
    simp [isClusterPartition_iff]
  | k + 1, P, hP, hneP, hcard => by
    by_cases hex : ∃ I ∈ P, ∃ J ∈ P, I ≠ J ∧ completeLinkageDist d I J ≤ α
    · obtain ⟨I, J, hmin, -, hstep⟩ := exists_closest_merge_of_exists_le hex
      rw [Function.iterate_succ_apply, hstep]
      have hcard' : (mergeClusterPair P I J).card ≤ k := by
        have hadd := card_mergeClusterPair hP hneP hmin.mem_left hmin.mem_right hmin.ne
        omega
      exact iterate_completeLinkStep_props d α k
        (isClusterPartition_mergeClusterPair hP hmin.mem_left hmin.mem_right)
        (fun C hC ↦ nonempty_of_mem_mergeClusterPair hneP hmin.mem_left hC) hcard'
    · push Not at hex
      have hfix : completeLinkStep d α P = P := completeLinkStep_eq_self_of_forall_lt hex
      rw [Function.iterate_fixed hfix (k + 1)]
      exact ⟨hP, hneP, hex⟩

/-- `completeLinkThresholdPartition S d α` forms a valid `IsClusterPartition` of `S`. -/
theorem isClusterPartition_completeLinkThresholdPartition (S : Finset ι) (d : ι → ι → ℝ)
    (α : ℝ) : IsClusterPartition S (completeLinkThresholdPartition S d α) id :=
  (iterate_completeLinkStep_props d α S.card (isClusterPartition_singletonPartition S)
    (fun _ hC ↦ nonempty_of_mem_singletonPartition hC)
    (card_singletonPartition S).le).1

/-- Every cluster in `completeLinkThresholdPartition S d α` is nonempty. -/
theorem nonempty_of_mem_completeLinkThresholdPartition {S : Finset ι} {d : ι → ι → ℝ} {α : ℝ}
    {C : Finset ι} (hC : C ∈ completeLinkThresholdPartition S d α) : C.Nonempty :=
  (iterate_completeLinkStep_props d α S.card (isClusterPartition_singletonPartition S)
    (fun _ hK ↦ nonempty_of_mem_singletonPartition hK)
    (card_singletonPartition S).le).2.1 C hC

/-- **Threshold termination cut guarantee**: any two distinct clusters in
`completeLinkThresholdPartition S d α` have complete-linkage dissimilarity strictly greater than
$\alpha$. -/
theorem lt_completeLinkageDist_of_mem_completeLinkThresholdPartition {S : Finset ι}
    {d : ι → ι → ℝ} {α : ℝ} {I J : Finset ι} (hI : I ∈ completeLinkThresholdPartition S d α)
    (hJ : J ∈ completeLinkThresholdPartition S d α) (hne : I ≠ J) :
    α < completeLinkageDist d I J :=
  (iterate_completeLinkStep_props d α S.card (isClusterPartition_singletonPartition S)
    (fun _ hK ↦ nonempty_of_mem_singletonPartition hK)
    (card_singletonPartition S).le).2.2 I hI J hJ hne

private lemma iterate_completeLinkStep_diam_le {S : Finset ι} {d : ι → ι → ℝ} {α : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) :
    ∀ (k : ℕ) {P : Finset (Finset ι)},
      IsClusterPartition S P id →
      (∀ C ∈ P, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d a b ≤ α) →
      ∀ C ∈ (completeLinkStep d α)^[k] P, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d a b ≤ α
  | 0, _, _, hdiam => hdiam
  | k + 1, P, hP, hdiam => by
    by_cases hex : ∃ I ∈ P, ∃ J ∈ P, I ≠ J ∧ completeLinkageDist d I J ≤ α
    · obtain ⟨I, J, hmin, hle, hstep⟩ := exists_closest_merge_of_exists_le hex
      rw [Function.iterate_succ_apply, hstep]
      refine iterate_completeLinkStep_diam_le hsym k
        (isClusterPartition_mergeClusterPair hP hmin.mem_left hmin.mem_right) ?_
      intro C hC a ha b hb hab
      rcases (mem_mergeClusterPair P I J C).mp hC with ⟨-, -, hCP⟩ | rfl
      · exact hdiam C hCP a ha b hb hab
      · rcases Finset.mem_union.mp ha with haI | haJ <;>
          rcases Finset.mem_union.mp hb with hbI | hbJ
        · exact hdiam I hmin.mem_left a haI b hbI hab
        · exact (le_completeLinkageDist d haI hbJ).trans hle
        · rw [hsym a (hP.subset hmin.mem_right haJ) b (hP.subset hmin.mem_left hbI)]
          exact (le_completeLinkageDist d hbI haJ).trans hle
        · exact hdiam J hmin.mem_right a haJ b hbJ hab
    · push Not at hex
      rw [Function.iterate_fixed (completeLinkStep_eq_self_of_forall_lt hex) (k + 1)]
      exact hdiam

/-- **Complete-linkage cluster compactness**: under symmetry of `d` on `S`, every cluster produced
by `completeLinkThresholdPartition S d α` has all off-diagonal pairwise dissimilarities bounded
above by $\alpha$. -/
theorem le_of_mem_completeLinkThresholdPartition {S : Finset ι} {d : ι → ι → ℝ} {α : ℝ}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x) {C : Finset ι}
    (hC : C ∈ completeLinkThresholdPartition S d α) {a b : ι}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : d a b ≤ α := by
  refine iterate_completeLinkStep_diam_le hsym S.card (isClusterPartition_singletonPartition S)
    (fun K hK x hx y hy hxy ↦ ?_) C hC a ha b hb hab
  obtain ⟨z, -, rfl⟩ := (mem_singletonPartition S K).mp hK
  exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy

end ThresholdClustering

/-! ### Section 4: Tie-Breaking-Independent Exact Partition Recovery and Boundary Regimes -/

section ExactRecovery
variable {ι : Type*} [DecidableEq ι]

/-- Nondeterministic reachability along valid thresholded complete-linkage merges (capturing every
tie-breaking choice of closest cluster pairs with $D_{\mathrm{CL}}(I, J) \le \alpha$). -/
inductive CompleteLinkThresholdReachable (d : ι → ι → ℝ) (α : ℝ) :
    Finset (Finset ι) → Finset (Finset ι) → Prop
  | refl (P : Finset (Finset ι)) : CompleteLinkThresholdReachable d α P P
  | step {P Q : Finset (Finset ι)} {I J : Finset ι} :
      IsClosestCompleteLinkPair d P I J → completeLinkageDist d I J ≤ α →
      CompleteLinkThresholdReachable d α (mergeClusterPair P I J) Q →
      CompleteLinkThresholdReachable d α P Q

private lemma mergeClusterPair_refines_of_sep {G P : Finset (Finset ι)} {d : ι → ι → ℝ} {α : ℝ}
    {I J : Finset ι} (hneP : ∀ C ∈ P, C.Nonempty)
    (hsep : ∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ b ∈ B₂, α < d a b)
    (href : ∀ C ∈ P, ∃ B ∈ G, C ⊆ B) (hI : I ∈ P) (hJ : J ∈ P)
    (hle : completeLinkageDist d I J ≤ α) :
    ∀ C ∈ mergeClusterPair P I J, ∃ B ∈ G, C ⊆ B := by
  intro C hC
  rcases (mem_mergeClusterPair P I J C).mp hC with ⟨-, -, hCP⟩ | rfl
  · exact href C hCP
  · obtain ⟨B₁, hB₁, hIB₁⟩ := href I hI
    obtain ⟨B₂, hB₂, hJB₂⟩ := href J hJ
    have hB_eq : B₁ = B₂ := by
      by_contra hneB
      obtain ⟨a, ha⟩ := hneP I hI
      obtain ⟨b, hb⟩ := hneP J hJ
      exact not_lt_of_ge hle
        ((hsep B₁ hB₁ B₂ hB₂ hneB a (hIB₁ ha) b (hJB₂ hb)).trans_le
          (le_completeLinkageDist d ha hb))
    subst hB_eq
    exact ⟨B₁, hB₁, Finset.union_subset hIB₁ hJB₂⟩

/-- Any nonempty-cluster partition `P` of `S` that refines a nonempty-cluster partition `G` of `S`
with within-cluster dissimilarities at most $\alpha$ and all inter-cluster `completeLinkageDist`
values strictly above $\alpha$ coincides with `G`. -/
theorem eq_of_separated_of_refines {S : Finset ι} {P G : Finset (Finset ι)} {d : ι → ι → ℝ}
    {α : ℝ} (hP : IsClusterPartition S P id) (hneP : ∀ C ∈ P, C.Nonempty)
    (hG : IsClusterPartition S G id) (hneG : ∀ B ∈ G, B.Nonempty)
    (href : ∀ C ∈ P, ∃ B ∈ G, C ⊆ B)
    (hwithin : ∀ B ∈ G, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → d a b ≤ α)
    (hstop : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → α < completeLinkageDist d I J) : P = G := by
  have hsubset_of_mem : ∀ {B C : Finset ι} {x : ι},
      B ∈ G → C ∈ P → x ∈ B → x ∈ C → C ⊆ B := by
    intro B C x hB hC hxB hxC
    obtain ⟨B', hB', hCB'⟩ := href C hC
    have hBB' : B = B' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hG.disjoint hB hB' hne) hxB (hCB' hxC)
    exact hBB' ▸ hCB'
  -- Step 1: Every cluster `B ∈ G` is realized as a single cluster in `P`.
  have hGP : G ⊆ P := by
    intro B hB
    obtain ⟨x₀, hx₀B⟩ := hneG B hB
    obtain ⟨I, hIP, hx₀I⟩ := hP.exists_mem_of_mem (hG.subset hB hx₀B)
    have hIB' : I ⊆ B := hsubset_of_mem hB hIP hx₀B hx₀I
    have hIB : I = B := by
      refine Finset.Subset.antisymm hIB' fun y hyB ↦ ?_
      by_contra hyI
      obtain ⟨J, hJP, hyJ⟩ := hP.exists_mem_of_mem (hG.subset hB hyB)
      have hIJ : I ≠ J := fun h ↦ hyI (h ▸ hyJ)
      have hJB : J ⊆ B := hsubset_of_mem hB hJP hyB hyJ
      have hle : completeLinkageDist d I J ≤ α := by
        rw [completeLinkageDist_le_iff d (hneP I hIP) (hneP J hJP)]
        intro a ha b hb
        have hab : a ≠ b := fun h ↦
          Finset.disjoint_left.mp (hP.disjoint hIP hJP hIJ) ha (h ▸ hb)
        exact hwithin B hB a (hIB' ha) b (hJB hb) hab
      exact not_lt_of_ge hle (hstop I hIP J hJP hIJ)
    exact hIB ▸ hIP
  -- Step 2: Conversely, every nonempty cluster `C ∈ P` coincides with its containing block in `G`.
  refine Finset.Subset.antisymm (fun C hC ↦ ?_) hGP
  obtain ⟨B, hBG, hCB⟩ := href C hC
  obtain ⟨x, hxC⟩ := hneP C hC
  have hCB_eq : C = B := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP.disjoint hC (hGP hBG) hne) hxC (hCB hxC)
  exact hCB_eq ▸ hBG

/-- **Tie-breaking-independent exact partition recovery**: any valid thresholded complete-linkage
merge trace starting at `singletonPartition S` and stopping when all distinct pairs satisfy
$D_{\mathrm{CL}}(I, J) > \alpha$ recovers `G` whenever within-cluster dissimilarities are at most
$\alpha$ and between-cluster dissimilarities strictly exceed $\alpha$. -/
theorem eq_of_completeLinkThresholdReachable_of_separated {S : Finset ι}
    {P G : Finset (Finset ι)} {d : ι → ι → ℝ} {α : ℝ}
    (hG : IsClusterPartition S G id) (hneG : ∀ B ∈ G, B.Nonempty)
    (hwithin : ∀ B ∈ G, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → d a b ≤ α)
    (hsep : ∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ b ∈ B₂, α < d a b)
    (htrace : CompleteLinkThresholdReachable d α (singletonPartition S) P)
    (hstop : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → α < completeLinkageDist d I J) : P = G := by
  have hinit_ref : ∀ C ∈ singletonPartition S, ∃ B ∈ G, C ⊆ B := by
    intro C hC
    obtain ⟨x, hxS, rfl⟩ := (mem_singletonPartition S C).mp hC
    obtain ⟨B, hBG, hxB⟩ := hG.exists_mem_of_mem hxS
    exact ⟨B, hBG, Finset.singleton_subset_iff.mpr hxB⟩
  have hinv : ∀ {P₀ P₁ : Finset (Finset ι)},
      CompleteLinkThresholdReachable d α P₀ P₁ →
      IsClusterPartition S P₀ id → (∀ C ∈ P₀, C.Nonempty) →
      (∀ C ∈ P₀, ∃ B ∈ G, C ⊆ B) →
      IsClusterPartition S P₁ id ∧ (∀ C ∈ P₁, C.Nonempty) ∧ (∀ C ∈ P₁, ∃ B ∈ G, C ⊆ B) := by
    intro P₀ P₁ htr
    induction htr with
    | refl Q => exact fun hQ hneQ hrefQ ↦ ⟨hQ, hneQ, hrefQ⟩
    | step hmin hle _ ih =>
      intro hQ hneQ hrefQ
      exact ih (isClusterPartition_mergeClusterPair hQ hmin.mem_left hmin.mem_right)
        (fun C hC ↦ nonempty_of_mem_mergeClusterPair hneQ hmin.mem_left hC)
        (mergeClusterPair_refines_of_sep hneQ hsep hrefQ hmin.mem_left hmin.mem_right hle)
  obtain ⟨hP, hneP, hrefP⟩ := hinv htrace (isClusterPartition_singletonPartition S)
    (fun _ hC ↦ nonempty_of_mem_singletonPartition hC) hinit_ref
  exact eq_of_separated_of_refines hP hneP hG hneG hrefP hwithin hstop

private lemma completeLinkThresholdReachable_iterate (d : ι → ι → ℝ) (α : ℝ) :
    ∀ (k : ℕ) (P : Finset (Finset ι)),
      CompleteLinkThresholdReachable d α P ((completeLinkStep d α)^[k] P)
  | 0, P => CompleteLinkThresholdReachable.refl P
  | k + 1, P => by
    by_cases hex : ∃ I ∈ P, ∃ J ∈ P, I ≠ J ∧ completeLinkageDist d I J ≤ α
    · obtain ⟨I, J, hmin, hle, hstep⟩ := exists_closest_merge_of_exists_le hex
      rw [Function.iterate_succ_apply, hstep]
      exact CompleteLinkThresholdReachable.step hmin hle
        (completeLinkThresholdReachable_iterate d α k (mergeClusterPair P I J))
    · push Not at hex
      rw [Function.iterate_fixed (completeLinkStep_eq_self_of_forall_lt hex) (k + 1)]
      exact CompleteLinkThresholdReachable.refl P

/-- **Exact Partition Recovery Theorem**: if `G` is a nonempty-cluster partition of `S` such that
all distinct elements within any $B \in G$ satisfy $d(a, b) \le \alpha$ and all pairs across
distinct clusters $B_1 \ne B_2$ in `G` satisfy $d(a, b) > \alpha$, then
`completeLinkThresholdPartition S d α = G`. -/
theorem completeLinkThresholdPartition_eq_of_separated {S : Finset ι} {G : Finset (Finset ι)}
    {d : ι → ι → ℝ} {α : ℝ} (hG : IsClusterPartition S G id) (hneG : ∀ B ∈ G, B.Nonempty)
    (hwithin : ∀ B ∈ G, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → d a b ≤ α)
    (hsep : ∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ b ∈ B₂, α < d a b) :
    completeLinkThresholdPartition S d α = G :=
  eq_of_completeLinkThresholdReachable_of_separated hG hneG hwithin hsep
    (completeLinkThresholdReachable_iterate d α S.card (singletonPartition S))
    (fun _ hI _ hJ hIJ ↦ lt_completeLinkageDist_of_mem_completeLinkThresholdPartition hI hJ hIJ)

/-- **Discrete bottom regime**: when $\alpha < d(x, y)$ for all distinct $x, y \in S$,
`completeLinkThresholdPartition S d α` equals `singletonPartition S`. -/
theorem completeLinkThresholdPartition_eq_singletonPartition {S : Finset ι} {d : ι → ι → ℝ}
    {α : ℝ} (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → α < d x y) :
    completeLinkThresholdPartition S d α = singletonPartition S := by
  refine completeLinkThresholdPartition_eq_of_separated
    (isClusterPartition_singletonPartition S)
    (fun _ hB ↦ nonempty_of_mem_singletonPartition hB)
    (fun B hB a ha b hb hab ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hne a ha b hb ↦ ?_)
  · obtain ⟨x, -, rfl⟩ := (mem_singletonPartition S B).mp hB
    exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab
  · obtain ⟨x₁, hx₁, rfl⟩ := (mem_singletonPartition S B₁).mp hB₁
    obtain ⟨x₂, hx₂, rfl⟩ := (mem_singletonPartition S B₂).mp hB₂
    rw [Finset.mem_singleton] at ha hb; subst ha; subst hb
    exact hsep a hx₁ b hx₂ fun h ↦ hne (congrArg ({·}) h)

/-- **Merged top regime**: on any nonempty finite set `S`, when $d(x, y) \le \alpha$ for all
distinct $x, y \in S$, `completeLinkThresholdPartition S d α` merges `S` into `{S}`. -/
theorem completeLinkThresholdPartition_eq_singleton_self {S : Finset ι} (hS : S.Nonempty)
    {d : ι → ι → ℝ} {α : ℝ} (htop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y ≤ α) :
    completeLinkThresholdPartition S d α = {S} := by
  have hpart : IsClusterPartition S ({S} : Finset (Finset ι)) id := by
    rw [isClusterPartition_iff]
    exact ⟨by simp, by simp [Set.pairwiseDisjoint_singleton]⟩
  exact completeLinkThresholdPartition_eq_of_separated hpart
    (fun B hB ↦ (Finset.mem_singleton.mp hB) ▸ hS)
    (fun B hB a ha b hb hab ↦ by
      rw [Finset.mem_singleton] at hB; subst hB; exact htop a ha b hb hab)
    (fun B₁ hB₁ B₂ hB₂ hne ↦ absurd
      ((Finset.mem_singleton.mp hB₁).trans (Finset.mem_singleton.mp hB₂).symm) hne)

end ExactRecovery

end ProbabilityTheory
