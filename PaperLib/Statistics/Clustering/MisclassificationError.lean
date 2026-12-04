/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import PaperLib.Statistics.Clustering.KMeans

/-!
# Permutation-Invariant Clustering Misclassification Error

Permutation-aligned misclassification sets, minimum misclassified counts, and misclassification
error rates over finite cluster relabelings (`Equiv.Perm C`), together with permutation
invariance, zero-error characterization, symmetry and triangle inequalities, equivalence with
optimal relabeled `classificationErrorRate` from `PaperLib.Statistics.Clustering.KMeans`, and
partial-to-complete clustering completion bounds.

## Main definitions

- `ProbabilityTheory.clusterMisclassifiedSet`: permutation-aligned misclassified state set.
- `ProbabilityTheory.minClusterMisclassifiedCard`: minimum misclassified cardinality over
  `Equiv.Perm C`.
- `ProbabilityTheory.clusterMisclassificationRate`: normalized misclassification error rate in
  `[0, 1]`.
- `ProbabilityTheory.completePartialClusters`: completion of a partial cluster family into a
  full covering of `Finset.univ`.

## Main results

- `ProbabilityTheory.minClusterMisclassifiedCard_comp_right`,
  `ProbabilityTheory.minClusterMisclassifiedCard_comp_left`,
  `ProbabilityTheory.clusterMisclassificationRate_comp_right`,
  `ProbabilityTheory.clusterMisclassificationRate_comp_left`: invariance under relabeling either
  cluster family.
- `ProbabilityTheory.clusterMisclassifiedSet_eq_empty_iff_of_isClusterPartition`,
  `ProbabilityTheory.minClusterMisclassifiedCard_eq_zero_iff_of_isClusterPartition`,
  `ProbabilityTheory.clusterMisclassifiedSet_symm_of_isClusterPartition`,
  `ProbabilityTheory.minClusterMisclassifiedCard_symm_of_isClusterPartition`,
  `ProbabilityTheory.clusterMisclassificationRate_symm_of_isClusterPartition`: exact-recovery
  characterization and symmetry on cluster partitions of `Finset.univ`.
- `ProbabilityTheory.clusterMisclassifiedSet_triangle_subset`,
  `ProbabilityTheory.minClusterMisclassifiedCard_triangle`,
  `ProbabilityTheory.clusterMisclassificationRate_triangle`: triangle inequalities for arbitrary
  finite cluster families.
- `ProbabilityTheory.clusterMisclassifiedSet_fiber_eq_filter`,
  `ProbabilityTheory.clusterMisclassificationRate_fiber_eq_inf_classificationErrorRate`:
  equivalence between fiber-partition misclassification error and optimal relabeled
  `classificationErrorRate`.
- `ProbabilityTheory.isClusterPartition_completePartialClusters`,
  `ProbabilityTheory.clusterMisclassifiedSet_completePartialClusters_subset`,
  `ProbabilityTheory.minClusterMisclassifiedCard_completePartialClusters_le`: completion of
  disjoint partial clusters into a full cluster partition and its misclassification error bound.

## References

- Marina Meilă, *Comparing clusterings—an information based distance*, J. Multivariate Anal. 98
  (2007), no. 5, 873–895, `doi:10.1016/j.jmva.2006.11.013`.
- Leonard Kaufman and Peter J. Rousseeuw, *Finding Groups in Data: An Introduction to Cluster
  Analysis*, Wiley, 1990, `doi:10.1002/9780470316801`.
- Brian S. Everitt, Sabine Landau, and Morven Leese, *Cluster Analysis*, Arnold / Wiley.
-/

public section

namespace ProbabilityTheory

section Definitions

variable {S C : Type*}

/-- Set of elements misclassified by cluster family `Vhat` relative to `Vtrue` under the label
alignment `γ : Equiv.Perm C`, defined as $\bigcup_{k \in C} (\widehat{V}_{\gamma(k)} \setminus
V_k)$. -/
def clusterMisclassifiedSet [DecidableEq S] [Fintype C]
    (Vtrue Vhat : C → Finset S) (γ : Equiv.Perm C) : Finset S :=
  Finset.univ.biUnion fun k : C ↦ Vhat (γ k) \ Vtrue k

/-- Unfolding lemma for `ProbabilityTheory.clusterMisclassifiedSet`. -/
lemma clusterMisclassifiedSet_def [DecidableEq S] [Fintype C] (Vtrue Vhat : C → Finset S) :
    clusterMisclassifiedSet Vtrue Vhat =
      fun γ ↦ Finset.univ.biUnion fun k : C ↦ Vhat (γ k) \ Vtrue k := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.clusterMisclassifiedSet`. -/
lemma clusterMisclassifiedSet_apply [DecidableEq S] [Fintype C]
    (Vtrue Vhat : C → Finset S) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue Vhat γ =
      Finset.univ.biUnion fun k : C ↦ Vhat (γ k) \ Vtrue k := by rfl

/-- Membership characterization for `ProbabilityTheory.clusterMisclassifiedSet`. -/
@[simp, grind =]
lemma mem_clusterMisclassifiedSet_iff [DecidableEq S] [Fintype C]
    (Vtrue Vhat : C → Finset S) (γ : Equiv.Perm C) (x : S) :
    x ∈ clusterMisclassifiedSet Vtrue Vhat γ ↔ ∃ k : C, x ∈ Vhat (γ k) ∧ x ∉ Vtrue k := by
  simp [clusterMisclassifiedSet_apply]

/-- Minimum number of misclassified elements between cluster families `Vtrue` and `Vhat` over all
label permutations `γ : Equiv.Perm C`. -/
def minClusterMisclassifiedCard [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) : ℕ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun γ : Equiv.Perm C ↦
    (clusterMisclassifiedSet Vtrue Vhat γ).card

/-- Unfolding lemma for `ProbabilityTheory.minClusterMisclassifiedCard`. -/
lemma minClusterMisclassifiedCard_def [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) :
    minClusterMisclassifiedCard Vtrue Vhat =
      Finset.inf' Finset.univ Finset.univ_nonempty fun γ : Equiv.Perm C ↦
        (clusterMisclassifiedSet Vtrue Vhat γ).card := by rfl

/-- Every permutation `γ : Equiv.Perm C` gives an upper bound on `minClusterMisclassifiedCard`. -/
theorem minClusterMisclassifiedCard_le [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) (γ : Equiv.Perm C) :
    minClusterMisclassifiedCard Vtrue Vhat ≤ (clusterMisclassifiedSet Vtrue Vhat γ).card := by
  rw [minClusterMisclassifiedCard_def]
  exact Finset.inf'_le _ (Finset.mem_univ γ)

/-- There exists a cluster relabeling `γ : Equiv.Perm C` attaining
`minClusterMisclassifiedCard`. -/
theorem exists_perm_minClusterMisclassifiedCard [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) :
    ∃ γ : Equiv.Perm C,
      (clusterMisclassifiedSet Vtrue Vhat γ).card = minClusterMisclassifiedCard Vtrue Vhat := by
  rw [minClusterMisclassifiedCard_def]
  obtain ⟨γ, -, hγ⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Equiv.Perm C)))
    Finset.univ_nonempty (fun γ : Equiv.Perm C ↦ (clusterMisclassifiedSet Vtrue Vhat γ).card)
  exact ⟨γ, hγ.symm⟩

/-- The minimum misclassified count is bounded above by the cardinality of the ambient finite
type `S`. -/
theorem minClusterMisclassifiedCard_le_card [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) :
    minClusterMisclassifiedCard Vtrue Vhat ≤ Fintype.card S :=
  (minClusterMisclassifiedCard_le Vtrue Vhat 1).trans (Finset.card_le_univ _)

/-- Permutation-invariant misclassification error rate
$\min_{\gamma \in S_C} |\mathrm{Mis}(V, \widehat{V}, \gamma)| / |S|$, returning $0$ when $S$ is
empty by totalized division. -/
noncomputable def clusterMisclassificationRate [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) : ℝ :=
  (minClusterMisclassifiedCard Vtrue Vhat : ℝ) / (Fintype.card S : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.clusterMisclassificationRate`. -/
lemma clusterMisclassificationRate_def [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) :
    clusterMisclassificationRate Vtrue Vhat =
      (minClusterMisclassifiedCard Vtrue Vhat : ℝ) / (Fintype.card S : ℝ) := by rfl

/-- Nonnegativity of `ProbabilityTheory.clusterMisclassificationRate`. -/
theorem clusterMisclassificationRate_nonneg [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) :
    0 ≤ clusterMisclassificationRate Vtrue Vhat := by
  rw [clusterMisclassificationRate_def]; positivity

/-- Upper bound `clusterMisclassificationRate Vtrue Vhat ≤ 1`. -/
theorem clusterMisclassificationRate_le_one [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) :
    clusterMisclassificationRate Vtrue Vhat ≤ 1 := by
  rw [clusterMisclassificationRate_def]
  by_cases hS : Fintype.card S = 0
  · simp [hS]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))]
    exact Nat.cast_le.mpr (minClusterMisclassifiedCard_le_card Vtrue Vhat)

end Definitions

section InvarianceAndMetric

variable {S C : Type*}

/-- Comparing a cluster family with itself under the identity permutation yields no
misclassifications. -/
@[simp]
theorem clusterMisclassifiedSet_self [DecidableEq S] [Fintype C] (V : C → Finset S) :
    clusterMisclassifiedSet V V 1 = ∅ := by ext x; simp

/-- The minimum misclassified cardinality between a cluster family and itself is zero. -/
@[simp]
theorem minClusterMisclassifiedCard_self [DecidableEq S] [Fintype C] [DecidableEq C]
    (V : C → Finset S) : minClusterMisclassifiedCard V V = 0 :=
  Nat.eq_zero_of_le_zero <| (minClusterMisclassifiedCard_le V V 1).trans_eq (by simp)

/-- The misclassification error rate between a cluster family and itself is zero. -/
@[simp]
theorem clusterMisclassificationRate_self [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (V : C → Finset S) : clusterMisclassificationRate V V = 0 := by
  rw [clusterMisclassificationRate_def, minClusterMisclassifiedCard_self]; simp

/-- Relabeling the estimated cluster family on the right shifts the alignment permutation by left
multiplication. -/
theorem clusterMisclassifiedSet_comp_right [DecidableEq S] [Fintype C]
    (Vtrue Vhat : C → Finset S) (τ γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue (Vhat ∘ τ) γ = clusterMisclassifiedSet Vtrue Vhat (τ * γ) := by
  ext x; simp [Equiv.Perm.mul_apply]

/-- Relabeling the true cluster family on the left shifts the alignment permutation by right
multiplication with `τ⁻¹`. -/
theorem clusterMisclassifiedSet_comp_left [DecidableEq S] [Fintype C]
    (Vtrue Vhat : C → Finset S) (τ γ : Equiv.Perm C) :
    clusterMisclassifiedSet (Vtrue ∘ τ) Vhat γ =
      clusterMisclassifiedSet Vtrue Vhat (γ * τ⁻¹) := by
  ext x
  simp only [mem_clusterMisclassifiedSet_iff, Function.comp_apply, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨τ k, by simpa using h1, h2⟩,
    fun ⟨j, h1, h2⟩ ↦ ⟨τ⁻¹ j, h1, by simpa using h2⟩⟩

/-- Right permutation invariance of `minClusterMisclassifiedCard`. -/
theorem minClusterMisclassifiedCard_comp_right [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) (τ : Equiv.Perm C) :
    minClusterMisclassifiedCard Vtrue (Vhat ∘ τ) = minClusterMisclassifiedCard Vtrue Vhat := by
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue Vhat
    exact (minClusterMisclassifiedCard_le _ _ (τ⁻¹ * γ)).trans_eq <| by
      rw [clusterMisclassifiedSet_comp_right, mul_inv_cancel_left, hγ]
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue (Vhat ∘ τ)
    exact (minClusterMisclassifiedCard_le _ _ (τ * γ)).trans_eq <| by
      rw [← clusterMisclassifiedSet_comp_right, hγ]

/-- Left permutation invariance of `minClusterMisclassifiedCard`. -/
theorem minClusterMisclassifiedCard_comp_left [DecidableEq S] [Fintype C] [DecidableEq C]
    (Vtrue Vhat : C → Finset S) (τ : Equiv.Perm C) :
    minClusterMisclassifiedCard (Vtrue ∘ τ) Vhat = minClusterMisclassifiedCard Vtrue Vhat := by
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue Vhat
    exact (minClusterMisclassifiedCard_le _ _ (γ * τ)).trans_eq <| by
      rw [clusterMisclassifiedSet_comp_left, mul_inv_cancel_right, hγ]
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard (Vtrue ∘ τ) Vhat
    exact (minClusterMisclassifiedCard_le _ _ (γ * τ⁻¹)).trans_eq <| by
      rw [← clusterMisclassifiedSet_comp_left, hγ]

/-- Right permutation invariance of `clusterMisclassificationRate`. -/
theorem clusterMisclassificationRate_comp_right [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) (τ : Equiv.Perm C) :
    clusterMisclassificationRate Vtrue (Vhat ∘ τ) = clusterMisclassificationRate Vtrue Vhat := by
  rw [clusterMisclassificationRate_def, clusterMisclassificationRate_def,
    minClusterMisclassifiedCard_comp_right]

/-- Left permutation invariance of `clusterMisclassificationRate`. -/
theorem clusterMisclassificationRate_comp_left [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (Vtrue Vhat : C → Finset S) (τ : Equiv.Perm C) :
    clusterMisclassificationRate (Vtrue ∘ τ) Vhat = clusterMisclassificationRate Vtrue Vhat := by
  rw [clusterMisclassificationRate_def, clusterMisclassificationRate_def,
    minClusterMisclassifiedCard_comp_left]

/-- For two full cluster partitions of `Finset.univ`, the misclassified set under `γ` is empty if
and only if `Vhat (γ k) = Vtrue k` for every cluster label `k`. -/
theorem clusterMisclassifiedSet_eq_empty_iff_of_isClusterPartition [Fintype S] [DecidableEq S]
    [Fintype C] {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue Vhat γ = ∅ ↔ ∀ k : C, Vhat (γ k) = Vtrue k := by
  constructor
  · intro hempty k
    have hsub : ∀ j : C, Vhat (γ j) ⊆ Vtrue j := fun j x hx ↦ by
      by_contra hnot
      have hmem : x ∈ clusterMisclassifiedSet Vtrue Vhat γ :=
        (mem_clusterMisclassifiedSet_iff Vtrue Vhat γ x).mpr ⟨j, hx, hnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    refine Finset.Subset.antisymm (hsub k) fun x hx ↦ ?_
    obtain ⟨j, -, hxj⟩ := hHat.exists_mem_of_mem (Finset.mem_univ x)
    have hxm : x ∈ Vtrue (γ⁻¹ j) := hsub (γ⁻¹ j) (by simpa using hxj)
    have heq : γ⁻¹ j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hTrue.disjoint (Finset.mem_univ (γ⁻¹ j)) (Finset.mem_univ k) hne) hxm hx
    have hj : γ k = j := by rw [← heq]; simp
    rwa [hj]
  · intro heq; ext x; simp [heq]

/-- Two full cluster partitions of `Finset.univ` have zero minimum misclassified count if and only
if they coincide up to a cluster label permutation. -/
theorem minClusterMisclassifiedCard_eq_zero_iff_of_isClusterPartition [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) :
    minClusterMisclassifiedCard Vtrue Vhat = 0 ↔
      ∃ γ : Equiv.Perm C, ∀ k : C, Vhat (γ k) = Vtrue k := by
  constructor
  · intro hzero
    obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue Vhat
    rw [hzero, Finset.card_eq_zero] at hγ
    exact ⟨γ, (clusterMisclassifiedSet_eq_empty_iff_of_isClusterPartition hTrue hHat γ).mp hγ⟩
  · rintro ⟨γ, hγ⟩
    have hempty := (clusterMisclassifiedSet_eq_empty_iff_of_isClusterPartition hTrue hHat γ).mpr hγ
    exact Nat.eq_zero_of_le_zero <|
      (minClusterMisclassifiedCard_le Vtrue Vhat γ).trans_eq (by rw [hempty, Finset.card_empty])

private lemma clusterMisclassifiedSet_subset_symm [Fintype S] [DecidableEq S] [Fintype C]
    {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue Vhat γ ⊆ clusterMisclassifiedSet Vhat Vtrue γ⁻¹ := by
  intro x hx
  rw [mem_clusterMisclassifiedSet_iff] at hx ⊢
  obtain ⟨k, hxk, hnotk⟩ := hx
  obtain ⟨m, -, hxm⟩ := hTrue.exists_mem_of_mem (Finset.mem_univ x)
  have hγne : γ m ≠ γ k := fun h ↦ hnotk ((γ.injective h) ▸ hxm)
  have hnotm : x ∉ Vhat (γ m) :=
    Finset.disjoint_left.mp
      (hHat.disjoint (Finset.mem_univ (γ k)) (Finset.mem_univ (γ m)) hγne.symm) hxk
  exact ⟨γ m, by simpa using hxm, hnotm⟩

/-- Exact set-level symmetry of `clusterMisclassifiedSet` on full cluster partitions of
`Finset.univ`. -/
theorem clusterMisclassifiedSet_symm_of_isClusterPartition [Fintype S] [DecidableEq S] [Fintype C]
    {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue Vhat γ = clusterMisclassifiedSet Vhat Vtrue γ⁻¹ :=
  Finset.Subset.antisymm
    (clusterMisclassifiedSet_subset_symm hTrue hHat γ)
    (by simpa using clusterMisclassifiedSet_subset_symm hHat hTrue γ⁻¹)

/-- Symmetry of `minClusterMisclassifiedCard` on full cluster partitions of `Finset.univ`. -/
theorem minClusterMisclassifiedCard_symm_of_isClusterPartition [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) :
    minClusterMisclassifiedCard Vtrue Vhat = minClusterMisclassifiedCard Vhat Vtrue := by
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vhat Vtrue
    exact (minClusterMisclassifiedCard_le _ _ γ⁻¹).trans_eq <| by
      rw [clusterMisclassifiedSet_symm_of_isClusterPartition hTrue hHat γ⁻¹, inv_inv, hγ]
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue Vhat
    exact (minClusterMisclassifiedCard_le _ _ γ⁻¹).trans_eq <| by
      rw [← clusterMisclassifiedSet_symm_of_isClusterPartition hTrue hHat γ, hγ]

/-- Symmetry of `clusterMisclassificationRate` on full cluster partitions of `Finset.univ`. -/
theorem clusterMisclassificationRate_symm_of_isClusterPartition [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {Vtrue Vhat : C → Finset S}
    (hTrue : IsClusterPartition Finset.univ Finset.univ Vtrue)
    (hHat : IsClusterPartition Finset.univ Finset.univ Vhat) :
    clusterMisclassificationRate Vtrue Vhat = clusterMisclassificationRate Vhat Vtrue := by
  rw [clusterMisclassificationRate_def, clusterMisclassificationRate_def,
    minClusterMisclassifiedCard_symm_of_isClusterPartition hTrue hHat]

/-- Set-level triangle inclusion for `clusterMisclassifiedSet` across three arbitrary cluster
families and composed label permutations `γ₂ * γ₁`. -/
theorem clusterMisclassifiedSet_triangle_subset [DecidableEq S] [Fintype C]
    (V₁ V₂ V₃ : C → Finset S) (γ₁ γ₂ : Equiv.Perm C) :
    clusterMisclassifiedSet V₁ V₃ (γ₂ * γ₁) ⊆
      clusterMisclassifiedSet V₁ V₂ γ₁ ∪ clusterMisclassifiedSet V₂ V₃ γ₂ := by
  intro x hx
  obtain ⟨k, hx3, hnot1⟩ := (mem_clusterMisclassifiedSet_iff V₁ V₃ (γ₂ * γ₁) x).mp hx
  rw [Finset.mem_union, mem_clusterMisclassifiedSet_iff, mem_clusterMisclassifiedSet_iff]
  by_cases hx2 : x ∈ V₂ (γ₁ k)
  · exact Or.inl ⟨k, hx2, hnot1⟩
  · exact Or.inr ⟨γ₁ k, by simpa [Equiv.Perm.mul_apply] using hx3, hx2⟩

/-- Triangle inequality for `minClusterMisclassifiedCard` on arbitrary cluster families. -/
theorem minClusterMisclassifiedCard_triangle [DecidableEq S] [Fintype C] [DecidableEq C]
    (V₁ V₂ V₃ : C → Finset S) :
    minClusterMisclassifiedCard V₁ V₃ ≤
      minClusterMisclassifiedCard V₁ V₂ + minClusterMisclassifiedCard V₂ V₃ := by
  obtain ⟨γ₁, hγ₁⟩ := exists_perm_minClusterMisclassifiedCard V₁ V₂
  obtain ⟨γ₂, hγ₂⟩ := exists_perm_minClusterMisclassifiedCard V₂ V₃
  exact ((minClusterMisclassifiedCard_le _ _ (γ₂ * γ₁)).trans <|
    (Finset.card_le_card (clusterMisclassifiedSet_triangle_subset V₁ V₂ V₃ γ₁ γ₂)).trans <|
      Finset.card_union_le _ _).trans_eq (by rw [hγ₁, hγ₂])

/-- Triangle inequality for `clusterMisclassificationRate` on arbitrary cluster families. -/
theorem clusterMisclassificationRate_triangle [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (V₁ V₂ V₃ : C → Finset S) :
    clusterMisclassificationRate V₁ V₃ ≤
      clusterMisclassificationRate V₁ V₂ + clusterMisclassificationRate V₂ V₃ := by
  rw [clusterMisclassificationRate_def, clusterMisclassificationRate_def,
    clusterMisclassificationRate_def, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (minClusterMisclassifiedCard_triangle V₁ V₂ V₃)) (Nat.cast_nonneg _)

end InvarianceAndMetric

section ClassificationErrorBridge

variable {S C : Type*}

/-- For label assignments `σ` and `σhat`, the permutation-aligned misclassified set of their fiber
partitions coincides with the disagreement filter `{x | σhat x ≠ γ (σ x)}`. -/
theorem clusterMisclassifiedSet_fiber_eq_filter [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (σ σhat : S → C) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet
        (fun k ↦ Finset.univ.filter fun x ↦ σ x = k)
        (fun k ↦ Finset.univ.filter fun x ↦ σhat x = k) γ =
      Finset.univ.filter fun x ↦ σhat x ≠ γ (σ x) := by
  ext x
  simp only [mem_clusterMisclassifiedSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hhat, htrue⟩ hEq ↦ htrue (γ.injective (hEq.symm.trans hhat)),
    fun hne ↦ ⟨γ⁻¹ (σhat x), by simp, fun hEq ↦ hne (by rw [hEq]; simp)⟩⟩

/-- The permutation-invariant misclassification error rate of fiber partitions equals the minimum
of `classificationErrorRate` over all relabelings `γ ∘ σ`. -/
theorem clusterMisclassificationRate_fiber_eq_inf_classificationErrorRate
    [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] (σ σhat : S → C) :
    clusterMisclassificationRate
        (fun k ↦ Finset.univ.filter fun x ↦ σ x = k)
        (fun k ↦ Finset.univ.filter fun x ↦ σhat x = k) =
      Finset.inf' Finset.univ Finset.univ_nonempty fun γ : Equiv.Perm C ↦
        classificationErrorRate Finset.univ σhat (γ ∘ σ) := by
  let Vtrue : C → Finset S := fun k ↦ Finset.univ.filter fun x ↦ σ x = k
  let Vhat : C → Finset S := fun k ↦ Finset.univ.filter fun x ↦ σhat x = k
  have hterm : ∀ γ : Equiv.Perm C,
      ((clusterMisclassifiedSet Vtrue Vhat γ).card : ℝ) / (Fintype.card S : ℝ) =
        classificationErrorRate Finset.univ σhat (γ ∘ σ) := fun γ ↦ by
    rw [clusterMisclassifiedSet_fiber_eq_filter, classificationErrorRate_apply, Finset.card_univ]
    rfl
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun γ _ ↦ ?_
    rw [← hterm γ, clusterMisclassificationRate_def]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (minClusterMisclassifiedCard_le Vtrue Vhat γ)) (Nat.cast_nonneg _)
  · obtain ⟨γ, hγ⟩ := exists_perm_minClusterMisclassifiedCard Vtrue Vhat
    exact (Finset.inf'_le (fun γ : Equiv.Perm C ↦
      classificationErrorRate Finset.univ σhat (γ ∘ σ)) (Finset.mem_univ γ)).trans_eq <| by
      rw [← hterm γ, hγ, clusterMisclassificationRate_def]

end ClassificationErrorBridge

section PartialCompletion

variable {S C : Type*}

/-- Completes a partial cluster family `P : C → Finset S` into a full covering of `Finset.univ`
by assigning every uncovered element `x ∉ ⋃ j, P j` to cluster `assign x`. -/
def completePartialClusters [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (P : C → Finset S) (assign : S → C) : C → Finset S :=
  fun k ↦ P k ∪ (Finset.univ \ Finset.univ.biUnion P).filter fun x ↦ assign x = k

/-- Unfolding lemma for `ProbabilityTheory.completePartialClusters`. -/
lemma completePartialClusters_def [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (P : C → Finset S) (assign : S → C) :
    completePartialClusters P assign =
      fun k ↦ P k ∪ (Finset.univ \ Finset.univ.biUnion P).filter fun x ↦ assign x = k := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.completePartialClusters`. -/
lemma completePartialClusters_apply [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (P : C → Finset S) (assign : S → C) (k : C) :
    completePartialClusters P assign k =
      P k ∪ (Finset.univ \ Finset.univ.biUnion P).filter fun x ↦ assign x = k := by rfl

/-- Membership characterization for `ProbabilityTheory.completePartialClusters`. -/
@[simp, grind =]
lemma mem_completePartialClusters_iff [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (P : C → Finset S) (assign : S → C) (k : C) (x : S) :
    x ∈ completePartialClusters P assign k ↔ x ∈ P k ∨ (∀ j : C, x ∉ P j) ∧ assign x = k := by
  simp [completePartialClusters_apply]

/-- Completing any pairwise disjoint partial cluster family yields a full `IsClusterPartition` of
`Finset.univ`. -/
theorem isClusterPartition_completePartialClusters [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] {P : C → Finset S}
    (hP : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint P) (assign : S → C) :
    IsClusterPartition Finset.univ Finset.univ (completePartialClusters P assign) := by
  refine (isClusterPartition_iff Finset.univ Finset.univ _).mpr ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_completePartialClusters_iff,
      iff_true]
    by_cases hx : ∃ j : C, x ∈ P j
    · obtain ⟨j, hxj⟩ := hx; exact ⟨j, Or.inl hxj⟩
    · push Not at hx; exact ⟨assign x, Or.inr ⟨hx, rfl⟩⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_completePartialClusters_iff] at hx1 hx2
    rcases hx1 with h1 | ⟨hnot1, ha1⟩
    · rcases hx2 with h2 | ⟨hnot2, -⟩
      · exact Finset.disjoint_left.mp (hP (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne) h1 h2
      · exact hnot2 k₁ h1
    · rcases hx2 with h2 | ⟨-, ha2⟩
      · exact hnot1 k₂ h2
      · exact hne (ha1.symm.trans ha2)

/-- Every element misclassified by the completed clustering `completePartialClusters P assign`
under `γ` is either already misclassified by the partial family `P` or lies in the uncovered
remainder and is assigned to a cluster not matching its true label under `γ⁻¹`. -/
theorem clusterMisclassifiedSet_completePartialClusters_subset [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] (Vtrue P : C → Finset S) (assign : S → C) (γ : Equiv.Perm C) :
    clusterMisclassifiedSet Vtrue (completePartialClusters P assign) γ ⊆
      clusterMisclassifiedSet Vtrue P γ ∪
        ((Finset.univ \ Finset.univ.biUnion P).filter fun x ↦ x ∉ Vtrue (γ⁻¹ (assign x))) := by
  intro x hx
  obtain ⟨k, hxk, hnotk⟩ := (mem_clusterMisclassifiedSet_iff _ _ _ _).mp hx
  rw [mem_completePartialClusters_iff] at hxk
  rw [Finset.mem_union]
  rcases hxk with hP | ⟨hnotP, hassign⟩
  · exact Or.inl ((mem_clusterMisclassifiedSet_iff Vtrue P γ x).mpr ⟨k, hP, hnotk⟩)
  · right
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨⟨Finset.mem_univ x, fun ⟨j, _, hxj⟩ ↦ hnotP j hxj⟩, by simpa [hassign] using hnotk⟩

/-- Cardinality completion bound: the minimum misclassified count of a completed partial clustering
is bounded by the misclassified count of `P` under any permutation `γ` plus the count of
incorrectly assigned uncovered elements. -/
theorem minClusterMisclassifiedCard_completePartialClusters_le [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] (Vtrue P : C → Finset S) (assign : S → C) (γ : Equiv.Perm C) :
    minClusterMisclassifiedCard Vtrue (completePartialClusters P assign) ≤
      (clusterMisclassifiedSet Vtrue P γ).card +
        ((Finset.univ \ Finset.univ.biUnion P).filter fun x ↦
          x ∉ Vtrue (γ⁻¹ (assign x))).card :=
  (minClusterMisclassifiedCard_le _ _ γ).trans <|
    (Finset.card_le_card
      (clusterMisclassifiedSet_completePartialClusters_subset Vtrue P assign γ)).trans <|
      Finset.card_union_le _ _

end PartialCompletion

end ProbabilityTheory
