/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.DilworthTruncation
public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg

/-!
# Hypergraph `(k, ℓ)`-Sparsity Count Matroids, Forest Unions, and Laman Sparsity

This module develops the general hypergraph `(k, ℓ)`-sparsity count matroid
`Matroid.sparsityCountMatroid` on any finite hyperedge ground set `E : Finset β` with
vertex-incidence map `verts : β → Finset α` and integer parameters `k, ℓ : ℕ`, proved entirely
under standard Lean axioms.

## Main declarations

* `Matroid.sparsityCountFn`, `Matroid.sparsityCountFn_mono`,
  `Matroid.isSubmodularOn_sparsityCountFn`, `Matroid.isIntersectingSubmodularOn_sparsityCountFn`:
  the count function `X ↦ k · |⋃_{e ∈ X} verts e| - ℓ` and its monotonicity and submodularity.
* `Matroid.sparsityCountMatroid`, `Matroid.sparsityCountMatroid_ground`,
  `Matroid.sparsityCountMatroid_indep_iff`, `Matroid.sparsityCountMatroid_indep_coe_iff`,
  `Matroid.sparsityCountMatroid_isLoop_iff`, `Matroid.sparsityCountMatroid_loopless_of_lt`:
  construction of the hypergraph `(k, ℓ)`-sparsity count matroid via Edmonds' intersecting
  submodular matroid construction and matroid union with `loopyOn`, together with its ground-set,
  independence, loop, and looplessness API.
* `Matroid.sparsityCountMatroid_rk_eq_subpartitionRank_filter`,
  `Matroid.sparsityCountMatroid_rk_eq_subpartitionRank`,
  `Matroid.sparsityCountMatroid_rk_le_of_isSubpartition`,
  `Matroid.exists_isSubpartition_sparsityCountMatroid_rk_eq`,
  `Matroid.sparsityCountMatroid_rk_eq_partitionTrunc`,
  `Matroid.exists_isPartition_sparsityCountMatroid_rk_eq`:
  exact subpartition and partition-truncation rank formulas (both in the general regime with loops
  and in the loopless and unit-edge tight regimes).
* `Matroid.sparsityCountMatroid_eq_graph_countMatroid`,
  `Matroid.sparsityCountMatroid_one_one_eq_cycleMatroid`,
  `Matroid.sparsityCountMatroid_one_one_eq_graphicMatroid`,
  `Matroid.sparsityCountMatroid_diag_eq_finUnion_one_one`,
  `Matroid.sparsityCountMatroid_diag_eq_finUnion_cycleMatroid`,
  `Graph.countMatroid_diag_eq_finUnion_cycleMatroid`,
  `Matroid.sparsityCountMatroid_diag_eq_finUnion`:
  identification with `Graph.countMatroid`, graphic matroids at `(1, 1)`, and `k`-fold forest
  unions `Matroid.finUnion` at `(k, k)` via Nash--Williams covering.
* `SimpleGraph.lamanSparsityMatroid`, `SimpleGraph.lamanSparsityMatroid_rk_eq_partitionTrunc`,
  `SimpleGraph.lamanSparsityMatroid_indep_iff_isLamanSparse`,
  `SimpleGraph.lamanSparsityMatroid_indep_edgeSet_iff`,
  `SimpleGraph.IsLamanGraph.lamanSparsityMatroid_isBase_edgeSet`,
  `SimpleGraph.IsLamanGraph.lamanSparsityMatroid_rank_eq`,
  `SimpleGraph.lamanSparsityMatroid_indep_hennebergZeroExt`,
  `SimpleGraph.lamanSparsityMatroid_indep_hennebergOneExt`:
  the `(2, 3)` Laman 2D bar-joint sparsity matroid, Lovász--Yemini partition rank formula,
  identification with `SimpleGraph.IsLamanSparse`, and Henneberg `0`- and `1`-extension
  independence preservation.
* `Matroid.exists_threeUniform_sparsityCountMatroid_witness`,
  `SimpleGraph.exists_completeFour_laman_and_twoForest_witness`:
  concrete non-vacuity and sharpness witnesses on a 3-uniform hypergraph and on `K_4` / diamond.
-/

public section

open Set Function
open scoped BigOperators Graph Matroid

namespace Matroid

/-! ### 1. General Hypergraph `(k, ℓ)`-Sparsity Count Matroid -/

section SparsityCountFn

variable {α β : Type*} [DecidableEq α]

/-- The `(k, ℓ)`-sparsity count function on finite hyperedge subsets `X : Finset β` with vertex
incidence `verts : β → Finset α`: `f(X) = k · |⋃_{e ∈ X} verts e| - ℓ`. -/
def sparsityCountFn (verts : β → Finset α) (k ℓ : ℕ) (X : Finset β) : ℤ :=
  (k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ)

/-- Unapplied definitional equation for `Matroid.sparsityCountFn`. -/
theorem sparsityCountFn_def (verts : β → Finset α) (k ℓ : ℕ) :
    sparsityCountFn verts k ℓ = fun X ↦ (k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ) := by
  rfl

/-- Evaluation formula for `Matroid.sparsityCountFn`. -/
@[simp, grind =]
theorem sparsityCountFn_apply (verts : β → Finset α) (k ℓ : ℕ) (X : Finset β) :
    sparsityCountFn verts k ℓ X = (k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ) := by
  rfl

/-- Monotonicity of `Matroid.sparsityCountFn` with respect to subset inclusion. -/
theorem sparsityCountFn_mono (verts : β → Finset α) (k ℓ : ℕ) {X Y : Finset β} (hXY : X ⊆ Y) :
    sparsityCountFn verts k ℓ X ≤ sparsityCountFn verts k ℓ Y := by
  simp only [sparsityCountFn_apply]
  have hcard : (X.biUnion verts).card ≤ (Y.biUnion verts).card :=
    Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left verts hXY)
  have hmul : (k : ℤ) * ((X.biUnion verts).card : ℤ) ≤ (k : ℤ) * ((Y.biUnion verts).card : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard) (Int.natCast_nonneg k)
  omega

private lemma sparsityCountFn_nonneg_of_subset_filter (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) {X : Finset β} (hXE : X ⊆ E.filter fun e ↦ ℓ < k * (verts e).card)
    (hX : X.Nonempty) : 0 ≤ sparsityCountFn verts k ℓ X := by
  rcases hX with ⟨e, heX⟩
  have he := (Finset.mem_filter.mp (hXE heX)).2
  have hcard : (verts e).card ≤ (X.biUnion verts).card :=
    Finset.card_le_card (Finset.subset_biUnion_of_mem verts heX)
  have hmul : k * (verts e).card ≤ k * (X.biUnion verts).card := Nat.mul_le_mul_left k hcard
  rw [sparsityCountFn_apply]
  omega

end SparsityCountFn

section SparsityCountMatroid

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Full submodularity of `Matroid.sparsityCountFn` on every finite ground set `E`. -/
theorem isSubmodularOn_sparsityCountFn (verts : β → Finset α) (k ℓ : ℕ) (E : Finset β) :
    IsSubmodularOn (sparsityCountFn verts k ℓ) E := by
  intro X _ Y _
  simp only [sparsityCountFn_apply]
  have hinter : (X ∩ Y).biUnion verts ⊆ X.biUnion verts ∩ Y.biUnion verts := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨e, heXY, hve⟩
    rcases Finset.mem_inter.mp heXY with ⟨heX, heY⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, heX, hve⟩, Finset.mem_biUnion.mpr ⟨e, heY, hve⟩⟩
  have hcard_inter : ((X ∩ Y).biUnion verts).card ≤ (X.biUnion verts ∩ Y.biUnion verts).card :=
    Finset.card_le_card hinter
  have hunion : (X ∪ Y).biUnion verts = X.biUnion verts ∪ Y.biUnion verts :=
    Finset.union_biUnion
  have hsub : ((X ∩ Y).biUnion verts).card + ((X ∪ Y).biUnion verts).card ≤
      (X.biUnion verts).card + (Y.biUnion verts).card := by
    rw [hunion]
    have hci := Finset.card_union_add_card_inter (X.biUnion verts) (Y.biUnion verts)
    omega
  have hmul : (k : ℤ) * (((X ∩ Y).biUnion verts).card + ((X ∪ Y).biUnion verts).card : ℤ) ≤
      (k : ℤ) * (((X.biUnion verts).card + (Y.biUnion verts).card : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsub) (Int.natCast_nonneg k)
  push_cast at hmul
  linarith

/-- Intersecting submodularity of `Matroid.sparsityCountFn` on every finite ground set `E`. -/
theorem isIntersectingSubmodularOn_sparsityCountFn (verts : β → Finset α) (k ℓ : ℕ)
    (E : Finset β) : IsIntersectingSubmodularOn (sparsityCountFn verts k ℓ) E :=
  (isSubmodularOn_sparsityCountFn verts k ℓ E).isIntersectingSubmodularOn

private noncomputable def sparsityActiveMatroid (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) : Matroid β :=
  ofIntersectingSubmodular (E.filter fun e ↦ ℓ < k * (verts e).card)
    (sparsityCountFn verts k ℓ)
    (fun _ _ hXY _ _ ↦ sparsityCountFn_mono verts k ℓ hXY)
    (isIntersectingSubmodularOn_sparsityCountFn verts k ℓ _)
    (fun _ hXE hX ↦ sparsityCountFn_nonneg_of_subset_filter E verts k ℓ hXE hX)

private lemma sparsityActiveMatroid_finite (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ) :
    (sparsityActiveMatroid E verts k ℓ).Finite := by
  dsimp only [sparsityActiveMatroid]; infer_instance

/-- The general hypergraph `(k, ℓ)`-sparsity count matroid on a finite hyperedge ground set
`E : Finset β` with vertex-incidence map `verts : β → Finset α`. Non-loop hyperedges are governed
by Edmonds' intersecting-submodular matroid for `sparsityCountFn verts k ℓ`, while hyperedges with
`k * (verts e).card ≤ ℓ` are adjoined as loops via matroid union with `loopyOn (E : Set β)`. -/
noncomputable def sparsityCountMatroid (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ) :
    Matroid β :=
  let _ : (sparsityActiveMatroid E verts k ℓ).Finite := sparsityActiveMatroid_finite E verts k ℓ
  let _ : (loopyOn (E : Set β)).Finite := ⟨E.finite_toSet⟩
  (sparsityActiveMatroid E verts k ℓ).matroidUnion (loopyOn (E : Set β))

/-- The ground set of `Matroid.sparsityCountMatroid E verts k ℓ` is `(E : Set β)`. -/
@[simp, grind =]
theorem sparsityCountMatroid_ground (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ) :
    (sparsityCountMatroid E verts k ℓ).E = (E : Set β) := by
  let _ : (sparsityActiveMatroid E verts k ℓ).Finite := sparsityActiveMatroid_finite E verts k ℓ
  let _ : (loopyOn (E : Set β)).Finite := ⟨E.finite_toSet⟩
  change ((sparsityActiveMatroid E verts k ℓ).matroidUnion (loopyOn (E : Set β))).E = (E : Set β)
  rw [matroidUnion_ground, loopyOn_ground]
  have hsub : (sparsityActiveMatroid E verts k ℓ).E ⊆ (E : Set β) := by
    change ((E.filter fun e ↦ ℓ < k * (verts e).card : Finset β) : Set β) ⊆ (E : Set β)
    exact Finset.coe_subset.mpr (Finset.filter_subset _ E)
  exact Set.union_eq_right.mpr hsub

/-- `Matroid.sparsityCountMatroid E verts k ℓ` is a finite matroid. -/
instance instFiniteSparsityCountMatroid (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ) :
    (sparsityCountMatroid E verts k ℓ).Finite :=
  ⟨by rw [sparsityCountMatroid_ground]; exact E.finite_toSet⟩

private lemma sparsityCountMatroid_indep_iff_active (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) {I : Set β} :
    (sparsityCountMatroid E verts k ℓ).Indep I ↔ (sparsityActiveMatroid E verts k ℓ).Indep I := by
  let _ : (sparsityActiveMatroid E verts k ℓ).Finite := sparsityActiveMatroid_finite E verts k ℓ
  let _ : (loopyOn (E : Set β)).Finite := ⟨E.finite_toSet⟩
  change ((sparsityActiveMatroid E verts k ℓ).matroidUnion (loopyOn (E : Set β))).Indep I ↔ _
  rw [matroidUnion_indep_iff]
  refine ⟨fun ⟨I₁, I₂, hI₁, hI₂, hEq⟩ ↦ ?_, fun hI ↦ ⟨I, ∅, hI, by simp, by simp⟩⟩
  rw [loopyOn_indep_iff] at hI₂
  rw [hI₂, Set.union_empty] at hEq
  exact hEq ▸ hI₁

/-- Independence characterization for `Matroid.sparsityCountMatroid`: a subset `I` is independent
if and only if `I ⊆ E` and every nonempty finite subset `X ⊆ I` satisfies
`|X| + ℓ ≤ k · |⋃_{e ∈ X} verts e|`. -/
theorem sparsityCountMatroid_indep_iff (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ)
    {I : Set β} :
    (sparsityCountMatroid E verts k ℓ).Indep I ↔
      I ⊆ (E : Set β) ∧
        ∀ ⦃X : Finset β⦄, (X : Set β) ⊆ I → X.Nonempty →
          X.card + ℓ ≤ k * (X.biUnion verts).card := by
  rw [sparsityCountMatroid_indep_iff_active, sparsityActiveMatroid,
    ofIntersectingSubmodular_indep_iff]
  constructor
  · rintro ⟨hIE, hcount⟩
    refine ⟨hIE.trans (Finset.coe_subset.mpr (Finset.filter_subset _ E)), fun X hXI hX ↦ ?_⟩
    have hle := hcount hXI hX
    rw [sparsityCountFn_apply] at hle
    omega
  · rintro ⟨hIE, hcount⟩
    refine ⟨fun e heI ↦ ?_, fun X hXI hX ↦ ?_⟩
    · have h1 := hcount (X := {e}) (by simpa using heI) (Finset.singleton_nonempty e)
      simp only [Finset.card_singleton, Finset.singleton_biUnion] at h1
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hIE heI), by omega⟩)
    · have hle := hcount hXI hX
      rw [sparsityCountFn_apply]
      omega

/-- `Finset`-level independence characterization for `Matroid.sparsityCountMatroid`. -/
theorem sparsityCountMatroid_indep_coe_iff (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ)
    {I : Finset β} :
    (sparsityCountMatroid E verts k ℓ).Indep (I : Set β) ↔
      I ⊆ E ∧ ∀ ⦃X : Finset β⦄, X ⊆ I → X.Nonempty →
        X.card + ℓ ≤ k * (X.biUnion verts).card := by
  rw [sparsityCountMatroid_indep_iff, Finset.coe_subset]
  simp only [Finset.coe_subset]

/-- Loop characterization for `Matroid.sparsityCountMatroid`: `e` is a loop if and only if
`e ∈ E` and `k · |verts e| ≤ ℓ`. -/
theorem sparsityCountMatroid_isLoop_iff (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ)
    {e : β} :
    (sparsityCountMatroid E verts k ℓ).IsLoop e ↔ e ∈ E ∧ k * (verts e).card ≤ ℓ := by
  have htfae : (sparsityCountMatroid E verts k ℓ).IsLoop e ↔
      (sparsityCountMatroid E verts k ℓ).Dep {e} :=
    ((sparsityCountMatroid E verts k ℓ).isLoop_tfae e).out 1 4
  rw [htfae, dep_iff, sparsityCountMatroid_ground, sparsityCountMatroid_indep_iff,
    singleton_subset_iff, Finset.mem_coe]
  by_cases he : e ∈ E
  · simp only [he, and_true, true_and]
    have hsing : (∀ ⦃X : Finset β⦄, (X : Set β) ⊆ {e} → X.Nonempty →
        X.card + ℓ ≤ k * (X.biUnion verts).card) ↔ 1 + ℓ ≤ k * (verts e).card := by
      refine ⟨fun h ↦ ?_, fun h X hXe hX ↦ ?_⟩
      · simpa [Finset.singleton_biUnion] using
          h (X := {e}) (by simp) (Finset.singleton_nonempty e)
      · have hEq : X = {e} := by
          ext x
          refine ⟨fun hx ↦ Finset.mem_singleton.mpr (hXe hx), fun hx ↦ ?_⟩
          rcases hX with ⟨y, hy⟩
          have hye : y = e := hXe hy
          rwa [Finset.mem_singleton.mp hx, ← hye]
        subst hEq
        simpa [Finset.singleton_biUnion] using h
    rw [hsing]
    omega
  · simp [he]

/-- If every hyperedge `e ∈ E` satisfies `ℓ < k · |verts e|`, then
`Matroid.sparsityCountMatroid E verts k ℓ` is loopless. -/
theorem sparsityCountMatroid_loopless_of_lt (E : Finset β) (verts : β → Finset α) (k ℓ : ℕ)
    (hlt : ∀ e ∈ E, ℓ < k * (verts e).card) :
    (sparsityCountMatroid E verts k ℓ).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e _ hloop
  rw [sparsityCountMatroid_isLoop_iff] at hloop
  exact absurd (hlt e hloop.1) (not_lt.mpr hloop.2)

/-! ### 2. Exact Rank Formula via Subpartition and Partition-Truncation Decompositions -/

private lemma rk_eq_of_indep_iff {γ : Type*} {M₁ M₂ : Matroid γ}
    (h : ∀ I, M₁.Indep I ↔ M₂.Indep I) (X : Set γ) : M₁.rk X = M₂.rk X := by
  obtain ⟨B, hB⟩ := M₁.exists_isBasis' X
  have hB₂ : M₂.IsBasis' B X :=
    ⟨⟨(h B).mp hB.indep, hB.subset⟩, fun I hI hBI ↦ hB.2 ⟨(h I).mpr hI.1, hI.2⟩ hBI⟩
  rw [Matroid.rk_def, Matroid.rk_def, ← hB.encard_eq_eRk, ← hB₂.encard_eq_eRk]

/-- General rank formula for `Matroid.sparsityCountMatroid` (permitting loops in `E`): for any
`A ⊆ E`, the rank of `A` equals `subpartitionRank (sparsityCountFn verts k ℓ)` evaluated on the
active non-loop subset `A.filter (fun e ↦ ℓ < k * (verts e).card)`. -/
theorem sparsityCountMatroid_rk_eq_subpartitionRank_filter (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) {A : Finset β} (hAE : A ⊆ E) :
    ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) =
      subpartitionRank (sparsityCountFn verts k ℓ)
        (A.filter fun e ↦ ℓ < k * (verts e).card) := by
  have hrk : (sparsityCountMatroid E verts k ℓ).rk (A : Set β) =
      (sparsityActiveMatroid E verts k ℓ).rk (A : Set β) :=
    rk_eq_of_indep_iff (fun _ ↦ sparsityCountMatroid_indep_iff_active E verts k ℓ) (A : Set β)
  rw [hrk, ← rk_inter_ground]
  have hE : (sparsityActiveMatroid E verts k ℓ).E =
      ((E.filter fun e ↦ ℓ < k * (verts e).card : Finset β) : Set β) := by
    dsimp only [sparsityActiveMatroid]
    exact ofIntersectingSubmodular_ground ..
  have hinter : (A : Set β) ∩ (sparsityActiveMatroid E verts k ℓ).E =
      ((A.filter fun e ↦ ℓ < k * (verts e).card : Finset β) : Set β) := by
    rw [hE]
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨heA, _, hlt⟩ ↦ ⟨heA, hlt⟩, fun ⟨heA, hlt⟩ ↦ ⟨heA, hAE heA, hlt⟩⟩
  rw [hinter]
  dsimp only [sparsityActiveMatroid]
  exact ofIntersectingSubmodular_rk_eq_subpartitionRank
    (Finset.filter_subset_filter _ hAE)

/-- Exact subpartition rank formula for `Matroid.sparsityCountMatroid` in the loopless regime
`∀ e ∈ E, ℓ < k · |verts e|`. -/
theorem sparsityCountMatroid_rk_eq_subpartitionRank (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) (hlt : ∀ e ∈ E, ℓ < k * (verts e).card) {A : Finset β} (hAE : A ⊆ E) :
    ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) =
      subpartitionRank (sparsityCountFn verts k ℓ) A := by
  rw [sparsityCountMatroid_rk_eq_subpartitionRank_filter E verts k ℓ hAE]
  have hfilt : (A.filter fun e ↦ ℓ < k * (verts e).card) = A :=
    Finset.filter_true_of_mem fun e heA ↦ hlt e (hAE heA)
  rw [hfilt]

/-- Subpartition upper bound for the rank in `Matroid.sparsityCountMatroid` in the loopless
regime. -/
theorem sparsityCountMatroid_rk_le_of_isSubpartition (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) (hlt : ∀ e ∈ E, ℓ < k * (verts e).card) {A : Finset β} (hAE : A ⊆ E)
    {P : Finset (Finset β)} (hP : IsSubpartition P A) :
    ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) ≤
      ((A \ P.biUnion id).card : ℤ) +
        ∑ X ∈ P, ((k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ)) := by
  rw [sparsityCountMatroid_rk_eq_subpartitionRank E verts k ℓ hlt hAE]
  simpa only [sparsityCountFn_apply] using
    subpartitionRank_le_of_isSubpartition (sparsityCountFn verts k ℓ) hP

/-- Attainment of the subpartition rank formula in `Matroid.sparsityCountMatroid` in the loopless
regime. -/
theorem exists_isSubpartition_sparsityCountMatroid_rk_eq (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) (hlt : ∀ e ∈ E, ℓ < k * (verts e).card) {A : Finset β} (hAE : A ⊆ E) :
    ∃ P : Finset (Finset β), IsSubpartition P A ∧
      ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) =
        ((A \ P.biUnion id).card : ℤ) +
          ∑ X ∈ P, ((k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ)) := by
  rw [sparsityCountMatroid_rk_eq_subpartitionRank E verts k ℓ hlt hAE]
  simpa only [sparsityCountFn_apply] using
    exists_isSubpartition_subpartitionRank_eq (sparsityCountFn verts k ℓ) A

/-- Exact Dunstan partition-truncation rank formula in the tight unit-edge regime
`∀ e ∈ E, k · |verts e| = ℓ + 1` (covering `(1, 1)` graphic, `(2, 3)` Laman 2D, and `(k, 2k - 1)`
on loopless graphs). -/
theorem sparsityCountMatroid_rk_eq_partitionTrunc (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) (hunit : ∀ e ∈ E, k * (verts e).card = ℓ + 1) {A : Finset β} (hAE : A ⊆ E) :
    ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) =
      partitionTrunc (sparsityCountFn verts k ℓ) A := by
  have hfilt : (E.filter fun e ↦ ℓ < k * (verts e).card) = E :=
    Finset.filter_true_of_mem fun e heE ↦ by have := hunit e heE; omega
  have hrk : (sparsityCountMatroid E verts k ℓ).rk (A : Set β) =
      (sparsityActiveMatroid E verts k ℓ).rk (A : Set β) :=
    rk_eq_of_indep_iff (fun _ ↦ sparsityCountMatroid_indep_iff_active E verts k ℓ) (A : Set β)
  rw [hrk]
  dsimp only [sparsityActiveMatroid]
  refine ofIntersectingSubmodular_rk_eq_partitionTrunc (hsingle := fun e he ↦ ?_)
    (hAE := by rwa [hfilt])
  have heE : e ∈ E := (Finset.mem_filter.mp he).1
  have hu := hunit e heE
  simp only [sparsityCountFn_apply, Finset.singleton_biUnion]
  omega

/-- Attainment of the partition-truncation rank formula in the tight unit-edge regime
`∀ e ∈ E, k · |verts e| = ℓ + 1`. -/
theorem exists_isPartition_sparsityCountMatroid_rk_eq (E : Finset β) (verts : β → Finset α)
    (k ℓ : ℕ) (hunit : ∀ e ∈ E, k * (verts e).card = ℓ + 1) {A : Finset β} (hAE : A ⊆ E) :
    ∃ P : Finset (Finset β), IsPartition P A ∧
      ((sparsityCountMatroid E verts k ℓ).rk (A : Set β) : ℤ) =
        ∑ X ∈ P, ((k : ℤ) * ((X.biUnion verts).card : ℤ) - (ℓ : ℤ)) := by
  rw [sparsityCountMatroid_rk_eq_partitionTrunc E verts k ℓ hunit hAE]
  simpa only [sparsityCountFn_apply] using
    exists_isPartition_partitionTrunc_eq (sparsityCountFn verts k ℓ) A

/-! ### 3. Specializations and Bridges to Canonical Graph Matroids and Forest Unions -/

private lemma biUnion_edgeVertexSpan_toFinset {γ : Type*} (G : Graph α γ) (X : Finset γ) :
    ((X.biUnion fun e ↦ (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset : Finset α) :
      Set α) = G.edgeVertexSpan (X : Set γ) := by
  ext x
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
    Graph.mem_edgeVertexSpan_iff_exists_inc, Set.mem_singleton_iff, exists_eq_left, exists_prop]

/-- Bridge to Lee--Streinu multigraph count matroids: for every multigraph `G : Graph α β` with
finitely many edges and parameters `1 ≤ k`, `ℓ < 2 * k`, `Matroid.sparsityCountMatroid` on
`E(G)` with vertex-incidence `e ↦ G.edgeVertexSpan {e}` coincides with `G.countMatroid k ℓ`. -/
theorem sparsityCountMatroid_eq_graph_countMatroid (G : Graph α β) [Finite E(G)]
    (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) :
    sparsityCountMatroid (Set.toFinite E(G)).toFinset
      (fun e ↦ (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset) k ℓ =
      G.countMatroid k ℓ hk hℓ := by
  refine ext_indep ?_ fun I hI ↦ ?_
  · rw [sparsityCountMatroid_ground, G.countMatroid_ground, Set.Finite.coe_toFinset]
  · rw [sparsityCountMatroid_ground, Set.Finite.coe_toFinset] at hI
    rw [sparsityCountMatroid_indep_iff, Set.Finite.coe_toFinset, G.countMatroid_indep_iff,
      Graph.isKLSparseSet_iff, and_iff_right hI, and_iff_right hI,
      and_iff_right ((Set.toFinite E(G)).subset hI)]
    constructor
    · intro h F' hF' hne
      have hF'fin : F'.Finite := (Set.toFinite E(G)).subset (hF'.trans hI)
      have hsub : (hF'fin.toFinset : Set β) ⊆ I := by rwa [Set.Finite.coe_toFinset]
      have hne' : hF'fin.toFinset.Nonempty := by
        simpa [Set.Finite.toFinset_nonempty] using hne
      have hle := h hsub hne'
      have hcardF : hF'fin.toFinset.card = F'.ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardV : (hF'fin.toFinset.biUnion fun e ↦
          (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset).card =
          (G.edgeVertexSpan F').ncard := by
        rw [← Set.ncard_coe_finset, biUnion_edgeVertexSpan_toFinset, Set.Finite.coe_toFinset]
      rwa [hcardF, hcardV] at hle
    · intro h X hXI hne
      have hle := h (X : Set β) hXI (Finset.coe_nonempty.mpr hne)
      rw [Set.ncard_coe_finset] at hle
      have hcardV : (X.biUnion fun e ↦
          (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset).card =
          (G.edgeVertexSpan (X : Set β)).ncard := by
        rw [← Set.ncard_coe_finset, biUnion_edgeVertexSpan_toFinset]
      rwa [← hcardV] at hle

/-- Graphic cycle-matroid specialization for multigraphs: at `(1, 1)`,
`Matroid.sparsityCountMatroid` coincides with `G.cycleMatroid`. -/
theorem sparsityCountMatroid_one_one_eq_cycleMatroid (G : Graph α β) [Finite E(G)] :
    sparsityCountMatroid (Set.toFinite E(G)).toFinset
      (fun e ↦ (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset) 1 1 =
      G.cycleMatroid := by
  rw [sparsityCountMatroid_eq_graph_countMatroid G 1 1 le_rfl (by omega),
    G.countMatroid_one_one_eq_cycleMatroid]

private lemma edgeSet_fromEdgeSet_of_subset_edgeSet {V : Type*} {G : SimpleGraph V}
    {I : Set (Sym2 V)} (hIG : I ⊆ G.edgeSet) : (SimpleGraph.fromEdgeSet I).edgeSet = I := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  intro heI hdiag
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp (hIG heI))
    exact huv (by simpa [Sym2.diagSet] using hdiag)

/-- Graphic matroid specialization for finite simple graphs: at `(1, 1)`,
`Matroid.sparsityCountMatroid G.edgeFinset Sym2.toFinset 1 1 = G.graphicMatroid`. -/
theorem sparsityCountMatroid_one_one_eq_graphicMatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sparsityCountMatroid G.edgeFinset Sym2.toFinset 1 1 = G.graphicMatroid := by
  refine ext_indep ?_ fun I hI ↦ ?_
  · rw [sparsityCountMatroid_ground, SimpleGraph.coe_edgeFinset, G.graphicMatroid_ground]
  · rw [sparsityCountMatroid_ground, SimpleGraph.coe_edgeFinset] at hI
    rw [sparsityCountMatroid_indep_iff, SimpleGraph.coe_edgeFinset, G.graphicMatroid_indep_iff,
      and_iff_right hI, and_iff_right hI]
    constructor
    · intro hcount
      rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
      intro u c hc
      let X : Finset (Sym2 V) := c.edges.toFinset
      have hXI : (X : Set (Sym2 V)) ⊆ I := by
        intro e he
        have he' : e ∈ (SimpleGraph.fromEdgeSet I).edgeSet :=
          c.edges_subset_edgeSet (List.mem_toFinset.mp (Finset.mem_coe.mp he))
        exact edgeSet_fromEdgeSet_of_subset_edgeSet hI ▸ he'
      have hXne : X.Nonempty := by
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hc.not_nil])
        exact ⟨e, List.mem_toFinset.mpr he⟩
      have hXcard : X.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
      have hVsub : X.biUnion Sym2.toFinset ⊆ c.support.tail.toFinset := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, heX, hve⟩
        have he : e ∈ c.edges := List.mem_toFinset.mp heX
        have hv_supp : v ∈ c.support := by
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact c.fst_mem_support_of_mem_edges he
            · exact c.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ he)
        cases c with
        | nil => exact (hc.ne_nil rfl).elim
        | cons hadj p =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons,
            List.mem_toFinset] at hv_supp ⊢
          exact hv_supp.elim (fun hvu ↦ hvu ▸ p.end_mem_support) id
      have htail : c.support.tail.toFinset.card ≤ c.length := by
        have hlen : c.support.tail.length = c.length := by
          rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
        exact (List.toFinset_card_le _).trans_eq hlen
      have hVle : (X.biUnion Sym2.toFinset).card ≤ c.length :=
        (Finset.card_le_card hVsub).trans htail
      have hsp := hcount hXI hXne
      omega
    · intro hacyc X hXI hXne
      classical
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (X : Set (Sym2 V))
      have hHacyc : H.IsAcyclic := hacyc.anti (SimpleGraph.fromEdgeSet_mono hXI)
      have hXG : (X : Set (Sym2 V)) ⊆ G.edgeSet := hXI.trans hI
      have hHedge : H.edgeSet = (X : Set (Sym2 V)) := edgeSet_fromEdgeSet_of_subset_edgeSet hXG
      let S : Finset V := X.biUnion Sym2.toFinset
      let H' : SimpleGraph (S : Set V) := H.induce (S : Set V)
      have hH'acyc : H'.IsAcyclic := by
        have emb : H' ↪g H := SimpleGraph.Embedding.induce (S : Set V)
        intro v c hc
        exact hHacyc (c.map emb.toHom) (hc.map emb.injective)
      have hH'indep : H'.graphicMatroid.Indep H'.edgeFinset := by
        rw [H'.graphicMatroid_indep_iff, SimpleGraph.coe_edgeFinset,
          SimpleGraph.fromEdgeSet_edgeSet]
        exact ⟨Subset.rfl, hH'acyc⟩
      have hH'rk : H'.graphicMatroid.finsetRk H'.edgeFinset = H'.edgeFinset.card := by
        rw [Matroid.finsetRk_def, hH'indep.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
          ENat.toNat_natCast]
      have hcc := SimpleGraph.finsetRk_graphicMatroid_add_card_connectedComponent_of_subset_fintype
        (G := H') (F := H'.edgeFinset) (by simp)
      rw [hH'rk, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] at hcc
      have hScard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
      rw [hScard] at hcc
      have hSne : S.Nonempty := by
        rcases hXne with ⟨e, heX⟩
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, Finset.mem_biUnion.mpr ⟨s(u, v), heX, by simp⟩⟩
      have hcc_pos : 1 ≤ Nat.card H'.ConnectedComponent := by
        rcases hSne with ⟨v, hvS⟩
        have : Nonempty H'.ConnectedComponent := ⟨H'.connectedComponentMk ⟨v, hvS⟩⟩
        exact Nat.card_pos
      have hXle : X.card ≤ H'.edgeFinset.card := by
        have hsub : X ⊆ H'.edgeFinset.image (Sym2.map Subtype.val) := by
          intro e heX
          have heH : e ∈ H.edgeSet := hHedge ▸ Finset.mem_coe.mpr heX
          induction e using Sym2.ind with
          | _ u v =>
            have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨s(u, v), heX, by simp⟩
            have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨s(u, v), heX, by simp⟩
            refine Finset.mem_image.mpr ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact (SimpleGraph.mem_edgeSet H).mp heH
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      change X.card + 1 ≤ 1 * S.card
      omega

/-- General diagonal `(k, k)` forest-union theorem for hypergraphs of edge size at most `2`:
whenever `1 ≤ k` and `∀ e ∈ E, |verts e| ≤ 2`, the `(k, k)`-sparsity count matroid equals the
`k`-fold matroid union of the `(1, 1)`-sparsity count matroid. -/
theorem sparsityCountMatroid_diag_eq_finUnion_one_one (E : Finset β) (verts : β → Finset α)
    (hcard : ∀ e ∈ E, (verts e).card ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    sparsityCountMatroid E verts k k =
      finUnion (fun _ : Fin k ↦ sparsityCountMatroid E verts 1 1) := by
  let M₁ := sparsityCountMatroid E verts 1 1
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ext_indep ?_ fun I hI ↦ ?_
  · rw [sparsityCountMatroid_ground, finUnion_ground, Set.iUnion_const,
      sparsityCountMatroid_ground]
  · rw [sparsityCountMatroid_ground] at hI
    have hfinI : (M₁ ↾ I).Finite := ⟨by rw [restrict_ground_eq]; exact E.finite_toSet.subset hI⟩
    have hUnion_iff : (finUnion (fun _ : Fin k ↦ M₁)).Indep I ↔
        ∀ X ⊆ I, X.ncard ≤ k * M₁.rk X := by
      rw [finUnion_indep_iff]
      have h1 : (∃ Is : Fin k → Set β, (∀ i, M₁.Indep (Is i)) ∧ I = ⋃ i, Is i) ↔
          (∃ Is : Fin k → Set β, (∀ i, (M₁ ↾ I).Indep (Is i)) ∧ ⋃ i, Is i = (M₁ ↾ I).E) := by
        constructor
        · rintro ⟨Is, hIs, hEq⟩
          refine ⟨Is, fun i ↦ restrict_indep_iff.mpr ⟨hIs i, ?_⟩, ?_⟩
          · exact hEq ▸ Set.subset_iUnion Is i
          · rw [restrict_ground_eq, hEq]
        · rintro ⟨Is, hIs, hEq⟩
          refine ⟨Is, fun i ↦ (restrict_indep_iff.mp (hIs i)).1, ?_⟩
          rw [restrict_ground_eq] at hEq
          exact hEq.symm
      rw [h1, exists_indep_iUnion_eq_ground_iff (M₁ ↾ I) k, restrict_ground_eq]
      refine forall₂_congr fun X hXI ↦ ?_
      rw [restrict_rk_eq _ hXI]
    rw [hUnion_iff, sparsityCountMatroid_indep_iff, and_iff_right hI]
    constructor
    · intro hsp X hXI
      have hXfin : X.Finite := E.finite_toSet.subset (hXI.trans hI)
      let A : Finset β := hXfin.toFinset
      have hAX : (A : Set β) = X := Set.Finite.coe_toFinset hXfin
      have hAI : (A : Set β) ⊆ I := hAX.symm ▸ hXI
      have hAE : A ⊆ E := Finset.coe_subset.mp (hAI.trans hI)
      have hA_filt : ∀ e ∈ A, 1 * (verts e).card = 1 + 1 := by
        intro e heA
        have h1 := hsp (X := {e}) (by simpa using hAI (Finset.mem_coe.mpr heA))
          (Finset.singleton_nonempty e)
        simp only [Finset.card_singleton, Finset.singleton_biUnion] at h1
        have h2 := hcard e (hAE heA)
        have hlt : 1 < (verts e).card := by nlinarith
        omega
      let Epos := E.filter fun e ↦ 1 < 1 * (verts e).card
      have hA_Epos : A ⊆ Epos := fun e heA ↦
        Finset.mem_filter.mpr ⟨hAE heA, by have := hA_filt e heA; omega⟩
      have hrkA : (M₁.rk (A : Set β) : ℤ) =
          partitionTrunc (sparsityCountFn verts 1 1) A := by
        have hrk : M₁.rk (A : Set β) = (sparsityActiveMatroid E verts 1 1).rk (A : Set β) :=
          rk_eq_of_indep_iff (fun _ ↦ sparsityCountMatroid_indep_iff_active E verts 1 1) (A : Set β)
        rw [hrk]
        dsimp only [sparsityActiveMatroid]
        refine ofIntersectingSubmodular_rk_eq_partitionTrunc (hsingle := fun e he ↦ ?_) hA_Epos
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have h2 := hcard e heE
        simp only [sparsityCountFn_apply, Finset.singleton_biUnion]
        omega
      obtain ⟨P, hP, hPeq⟩ := exists_isPartition_partitionTrunc_eq (sparsityCountFn verts 1 1) A
      have hsum_le : (A.card : ℤ) ≤
          ∑ Y ∈ P, (k : ℤ) * sparsityCountFn verts 1 1 Y := by
        have hAcard : A.card = ∑ Y ∈ P, Y.card := by
          rw [← hP.2.2, Finset.card_biUnion hP.2.1]
          rfl
        rw [hAcard, Nat.cast_sum]
        refine Finset.sum_le_sum fun Y hYP ↦ ?_
        have hYne : Y.Nonempty := hP.1 Y hYP
        have hYI : (Y : Set β) ⊆ I :=
          (Finset.coe_subset.mpr (hP.isSubpartition.subset_of_mem hYP)).trans hAI
        have hYsp := hsp hYI hYne
        rw [sparsityCountFn_apply]
        have hYsp' : (Y.card : ℤ) + (k : ℤ) ≤ (k : ℤ) * ((Y.biUnion verts).card : ℤ) := by
          exact_mod_cast hYsp
        push_cast
        linarith
      rw [← Finset.mul_sum, ← hPeq, ← hrkA] at hsum_le
      rw [← hAX, Set.ncard_coe_finset]
      exact_mod_cast hsum_le
    · intro hrk X hXI hXne
      have hXE : X ⊆ E := Finset.coe_subset.mp (hXI.trans hI)
      have hX_pos : ∀ e ∈ X, 1 < 1 * (verts e).card := by
        intro e heX
        have h1 := hrk {e} (Set.singleton_subset_iff.mpr (hXI (Finset.mem_coe.mpr heX)))
        rw [Set.ncard_singleton] at h1
        have hnotloop : ¬ M₁.IsLoop e := by
          intro hloop
          have h0 : M₁.rk {e} = 0 := by
            rw [Matroid.rk_def, Matroid.IsLoop.eRk_eq hloop]; rfl
          rw [h0, mul_zero] at h1
          omega
        rw [sparsityCountMatroid_isLoop_iff] at hnotloop
        push Not at hnotloop
        exact hnotloop (hXE heX)
      have hX_filt : (X.filter fun e ↦ 1 < 1 * (verts e).card) = X :=
        Finset.filter_true_of_mem hX_pos
      have hrk_le : (M₁.rk (X : Set β) : ℤ) ≤ ((X.biUnion verts).card : ℤ) - 1 := by
        rw [sparsityCountMatroid_rk_eq_subpartitionRank_filter E verts 1 1 hXE, hX_filt]
        have hsub : IsSubpartition ({X} : Finset (Finset β)) X := by
          rw [isSubpartition_def]
          exact ⟨by simpa using hXne, by simp, by simp⟩
        have hle := subpartitionRank_le_of_isSubpartition (sparsityCountFn verts 1 1) hsub
        simpa [sparsityCountFn_apply] using hle
      have hXrk := hrk (X : Set β) hXI
      rw [Set.ncard_coe_finset] at hXrk
      have hVpos : 1 ≤ (X.biUnion verts).card := by
        rcases hXne with ⟨e, heX⟩
        have h1 := hX_pos e heX
        have hle := Finset.card_le_card (Finset.subset_biUnion_of_mem verts heX)
        omega
      have hrk_nat : M₁.rk (X : Set β) + 1 ≤ (X.biUnion verts).card := by omega
      calc X.card + k ≤ k * M₁.rk (X : Set β) + k := Nat.add_le_add_right hXrk k
        _ = k * (M₁.rk (X : Set β) + 1) := by ring
        _ ≤ k * (X.biUnion verts).card := Nat.mul_le_mul_left k hrk_nat

/-- Diagonal `(k, k)` specialization for multigraphs: `Matroid.sparsityCountMatroid` on `E(G)`
at `(k, k)` equals the `k`-fold union of `G.cycleMatroid`. -/
theorem sparsityCountMatroid_diag_eq_finUnion_cycleMatroid (G : Graph α β) [Finite E(G)]
    (k : ℕ) (hk : 1 ≤ k) :
    sparsityCountMatroid (Set.toFinite E(G)).toFinset
      (fun e ↦ (G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset) k k =
      finUnion (fun _ : Fin k ↦ G.cycleMatroid) := by
  have hcard : ∀ e ∈ (Set.toFinite E(G)).toFinset,
      ((G.finite_edgeVertexSpan (Set.finite_singleton e)).toFinset).card ≤ 2 := by
    intro e he
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (G.ncard_edgeVertexSpan_singleton_bounds ((Set.toFinite E(G)).mem_toFinset.mp he)).2
  rw [sparsityCountMatroid_diag_eq_finUnion_one_one _ _ hcard k hk]
  simp only [sparsityCountMatroid_one_one_eq_cycleMatroid]

/-- Diagonal `(k, k)` specialization for finite simple graphs: `Matroid.sparsityCountMatroid` on
`G.edgeFinset` at `(k, k)` equals the `k`-fold union of `G.graphicMatroid`. -/
theorem sparsityCountMatroid_diag_eq_finUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) :
    sparsityCountMatroid G.edgeFinset Sym2.toFinset k k =
      finUnion (fun _ : Fin k ↦ G.graphicMatroid) := by
  have hcard : ∀ e ∈ G.edgeFinset, e.toFinset.card ≤ 2 := fun e _ ↦
    Sym2.ind (fun u v ↦ by
      rw [Sym2.toFinset_mk_eq]
      exact Finset.card_le_two) e
  rw [sparsityCountMatroid_diag_eq_finUnion_one_one G.edgeFinset Sym2.toFinset hcard k hk]
  simp only [sparsityCountMatroid_one_one_eq_graphicMatroid]

end SparsityCountMatroid

end Matroid

namespace Graph

/-- Diagonal `(k, k)` specialization for `Graph.countMatroid`: for any multigraph `G` with finitely
many edges and `1 ≤ k`, `G.countMatroid k k` equals the `k`-fold union of `G.cycleMatroid`. -/
theorem countMatroid_diag_eq_finUnion_cycleMatroid {α β : Type*} (G : Graph α β) [Finite E(G)]
    (k : ℕ) (hk : 1 ≤ k) :
    G.countMatroid k k hk (by omega) = Matroid.finUnion (fun _ : Fin k ↦ G.cycleMatroid) := by
  classical
  rw [← Matroid.sparsityCountMatroid_eq_graph_countMatroid G k k hk (by omega),
    Matroid.sparsityCountMatroid_diag_eq_finUnion_cycleMatroid G k hk]

end Graph

/-! ### 4. Laman `(2, 3)` Bar-Joint Sparsity Matroid and Henneberg Independence Preservation -/

namespace SimpleGraph

section LamanSparsityMatroid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Laman 2D bar-joint `(2, 3)`-sparsity matroid** of a finite simple graph `G`, defined as
the `(2, 3)`-sparsity count matroid on `G.edgeFinset` with vertex-incidence `Sym2.toFinset`. -/
noncomputable def lamanSparsityMatroid (G : SimpleGraph ι) [DecidableRel G.Adj] :
    Matroid (Sym2 ι) :=
  Matroid.sparsityCountMatroid G.edgeFinset Sym2.toFinset 2 3

/-- Definitional formula for `SimpleGraph.lamanSparsityMatroid`. -/
theorem lamanSparsityMatroid_def (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.lamanSparsityMatroid = Matroid.sparsityCountMatroid G.edgeFinset Sym2.toFinset 2 3 := by
  rfl

/-- The ground set of `G.lamanSparsityMatroid` is `G.edgeSet`. -/
@[simp, grind =]
theorem lamanSparsityMatroid_ground (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.lamanSparsityMatroid.E = G.edgeSet := by
  rw [lamanSparsityMatroid_def, Matroid.sparsityCountMatroid_ground, coe_edgeFinset]

/-- `G.lamanSparsityMatroid` is a finite matroid. -/
instance instFiniteLamanSparsityMatroid (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.lamanSparsityMatroid.Finite := by
  rw [lamanSparsityMatroid_def]; infer_instance

private lemma card_toFinset_eq_two_of_mem_edgeFinset (G : SimpleGraph ι) [DecidableRel G.Adj]
    {e : Sym2 ι} (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
  have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.toFinset_mk_eq]
    exact Finset.card_pair (G.ne_of_adj ((mem_edgeSet G).mp he'))

/-- Every edge of a simple graph has two distinct endpoints, so `G.lamanSparsityMatroid` is
loopless. -/
theorem lamanSparsityMatroid_loopless (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.lamanSparsityMatroid.Loopless := by
  rw [lamanSparsityMatroid_def]
  exact Matroid.sparsityCountMatroid_loopless_of_lt G.edgeFinset Sym2.toFinset 2 3 fun e he ↦ by
    rw [card_toFinset_eq_two_of_mem_edgeFinset G he]; omega

/-- Independence characterization for `SimpleGraph.lamanSparsityMatroid`. -/
theorem lamanSparsityMatroid_indep_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    {I : Set (Sym2 ι)} :
    G.lamanSparsityMatroid.Indep I ↔
      I ⊆ G.edgeSet ∧
        ∀ ⦃X : Finset (Sym2 ι)⦄, (X : Set (Sym2 ι)) ⊆ I → X.Nonempty →
          X.card + 3 ≤ 2 * (X.biUnion Sym2.toFinset).card := by
  rw [lamanSparsityMatroid_def, Matroid.sparsityCountMatroid_indep_iff, coe_edgeFinset]

/-- **Lovász--Yemini Partition Rank Formula**: for every edge subset `A ⊆ G.edgeFinset`, the rank
of `A` in `G.lamanSparsityMatroid` equals the Dunstan partition truncation of the `(2, 3)` count
function `X ↦ 2 · |V(X)| - 3`. -/
theorem lamanSparsityMatroid_rk_eq_partitionTrunc (G : SimpleGraph ι) [DecidableRel G.Adj]
    {A : Finset (Sym2 ι)} (hAG : A ⊆ G.edgeFinset) :
    (G.lamanSparsityMatroid.rk (A : Set (Sym2 ι)) : ℤ) =
      Matroid.partitionTrunc (Matroid.sparsityCountFn Sym2.toFinset 2 3) A := by
  rw [lamanSparsityMatroid_def]
  exact Matroid.sparsityCountMatroid_rk_eq_partitionTrunc G.edgeFinset Sym2.toFinset 2 3
    (fun e he ↦ by rw [card_toFinset_eq_two_of_mem_edgeFinset G he]) hAG

/-- Identification of independence in `G.lamanSparsityMatroid` with `SimpleGraph.IsLamanSparse`:
`I` is independent if and only if `I ⊆ G.edgeSet` and `SimpleGraph.fromEdgeSet I` is Laman
`(2, 3)`-sparse. -/
theorem lamanSparsityMatroid_indep_iff_isLamanSparse (G : SimpleGraph ι) [DecidableRel G.Adj]
    {I : Set (Sym2 ι)} :
    G.lamanSparsityMatroid.Indep I ↔ I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsLamanSparse := by
  rw [lamanSparsityMatroid_indep_iff, isLamanSparse_iff]
  refine and_congr_right fun hIG ↦ ?_
  classical
  have hHedge : (fromEdgeSet I).edgeSet = I := by
    rw [edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    intro heI hdiag
    induction e using Sym2.ind with
    | _ u v =>
      exact G.ne_of_adj ((mem_edgeSet G).mp (hIG heI)) (by simpa [Sym2.diagSet] using hdiag)
  constructor
  · intro hcount S hS
    let X : Finset (Sym2 ι) :=
      ((fromEdgeSet I).induce (S : Set ι)).edgeFinset.image (Sym2.map Subtype.val)
    have hXcard : X.card = Nat.card ((fromEdgeSet I).induce (S : Set ι)).edgeSet := by
      rw [Nat.card_eq_fintype_card, card_edgeSet,
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hXI : (X : Set (Sym2 ι)) ⊆ I := by
      intro e he
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨e', he', rfl⟩
      have he'E : e' ∈ ((fromEdgeSet I).induce (S : Set ι)).edgeSet := mem_edgeFinset.mp he'
      induction e' using Sym2.ind with
      | _ u v =>
        rw [← hHedge]
        exact (mem_edgeSet (fromEdgeSet I)).mpr
          ((mem_edgeSet ((fromEdgeSet I).induce (S : Set ι))).mp he'E)
    have hVsub : X.biUnion Sym2.toFinset ⊆ S := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, heX, hve⟩
      rcases Finset.mem_image.mp heX with ⟨e', _, rfl⟩
      induction e' using Sym2.ind with
      | _ u w =>
        simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert,
          Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact u.2
        · exact w.2
    by_cases hXne : X.Nonempty
    · have hle := hcount hXI hXne
      have hVle := Finset.card_le_card hVsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hXne
      rw [← hXcard, hXne, Finset.card_empty]
      exact Nat.zero_le _
  · intro hsparse X hXI hXne
    let S : Finset ι := X.biUnion Sym2.toFinset
    have hS2 : 2 ≤ S.card := by
      rcases hXne with ⟨e, heX⟩
      have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (hIG (hXI (Finset.mem_coe.mpr heX)))
      have h2 := card_toFinset_eq_two_of_mem_edgeFinset G heG
      have hsub : e.toFinset ⊆ S := Finset.subset_biUnion_of_mem Sym2.toFinset heX
      exact h2 ▸ Finset.card_le_card hsub
    have hXsub : X ⊆ ((fromEdgeSet I).induce (S : Set ι)).edgeFinset.image
        (Sym2.map Subtype.val) := by
      intro e heX
      have heH : e ∈ (fromEdgeSet I).edgeSet := hHedge.symm ▸ hXI (Finset.mem_coe.mpr heX)
      induction e using Sym2.ind with
      | _ u v =>
        have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨s(u, v), heX, by simp⟩
        have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨s(u, v), heX, by simp⟩
        refine Finset.mem_image.mpr ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_, rfl⟩
        rw [mem_edgeFinset]
        exact (mem_edgeSet (fromEdgeSet I)).mp heH
    have hXle : X.card ≤ Nat.card ((fromEdgeSet I).induce (S : Set ι)).edgeSet := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]
      exact (Finset.card_le_card hXsub).trans Finset.card_image_le
    have hsp := hsparse S hS2
    change X.card + 3 ≤ 2 * S.card
    omega

/-- The full edge set `G.edgeSet` is independent in `G.lamanSparsityMatroid` if and only if
`G` is Laman `(2, 3)`-sparse. -/
theorem lamanSparsityMatroid_indep_edgeSet_iff (G : SimpleGraph ι) [DecidableRel G.Adj] :
    G.lamanSparsityMatroid.Indep G.edgeSet ↔ G.IsLamanSparse := by
  rw [lamanSparsityMatroid_indep_iff_isLamanSparse, fromEdgeSet_edgeSet, and_iff_right Subset.rfl]

/-- For every Laman graph `G`, its full edge set `G.edgeSet` is a base of
`G.lamanSparsityMatroid`. -/
theorem IsLamanGraph.lamanSparsityMatroid_isBase_edgeSet {G : SimpleGraph ι} [DecidableRel G.Adj]
    (hG : G.IsLamanGraph) : G.lamanSparsityMatroid.IsBase G.edgeSet := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨(lamanSparsityMatroid_indep_edgeSet_iff G).mpr hG.2.1, fun J hJ _ ↦ ?_⟩
  exact G.lamanSparsityMatroid_ground ▸ hJ.subset_ground

/-- For every Laman graph `G`, the rank of `G.lamanSparsityMatroid` equals
`2 * Fintype.card ι - 3`. -/
theorem IsLamanGraph.lamanSparsityMatroid_rank_eq {G : SimpleGraph ι} [DecidableRel G.Adj]
    (hG : G.IsLamanGraph) : G.lamanSparsityMatroid.rank = 2 * Fintype.card ι - 3 := by
  rw [← hG.lamanSparsityMatroid_isBase_edgeSet.ncard_eq_rank, Set.ncard_def,
    Set.encard_eq_coe_toFinset_card]
  have h1 : G.edgeSet.toFinset.card = Nat.card G.edgeSet := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [ENat.toNat_natCast, h1]
  exact hG.2.2

/-- **Henneberg `0`-extension independence preservation**: for any independent edge set `I` in
`G.lamanSparsityMatroid` and distinct `a ≠ b`, adjoining the new vertex `none` incident to
`some a` and `some b` yields an independent edge set in
`(G.hennebergZeroExt a b).lamanSparsityMatroid`. -/
theorem lamanSparsityMatroid_indep_hennebergZeroExt (G : SimpleGraph ι) [DecidableRel G.Adj]
    {I : Set (Sym2 ι)} (hI : G.lamanSparsityMatroid.Indep I) {a b : ι} (hab : a ≠ b)
    [DecidableRel (G.hennebergZeroExt a b).Adj] :
    (G.hennebergZeroExt a b).lamanSparsityMatroid.Indep
      ((Sym2.map Option.some '' I) ∪ {s(none, some a), s(none, some b)}) := by
  rw [lamanSparsityMatroid_indep_iff_isLamanSparse] at hI ⊢
  rcases hI with ⟨hIG, hIsparse⟩
  let I' : Set (Sym2 (Option ι)) :=
    (Sym2.map Option.some '' I) ∪ {s(none, some a), s(none, some b)}
  have hI'sub : I' ⊆ (G.hennebergZeroExt a b).edgeSet := by
    rintro e (⟨e₀, he₀, rfl⟩ | rfl | rfl)
    · have he₀G : e₀ ∈ G.edgeSet := hIG he₀
      induction e₀ using Sym2.ind with
      | _ u v =>
        exact (hennebergZeroExt_adj_some_some G a b u v).mpr ((mem_edgeSet G).mp he₀G)
    · exact (hennebergZeroExt_adj_none_some G a b a).mpr (Or.inl rfl)
    · exact (hennebergZeroExt_adj_none_some G a b b).mpr (Or.inr rfl)
  have hfrom : fromEdgeSet I' = (fromEdgeSet I).hennebergZeroExt a b := by
    ext x y
    cases x with
    | none =>
      cases y with
      | none => simp
      | some v =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, hennebergZeroExt_adj_none_some, ne_eq, reduceCtorEq,
          not_false_eq_true, and_true]
        constructor
        · rintro (⟨e₀, _, he₀⟩ | h | h)
          · induction e₀ using Sym2.ind with
            | _ u w => simp [Sym2.map_mk] at he₀
          · simp only [Sym2.eq_iff, true_and, Option.some.injEq, reduceCtorEq, false_and,
              or_false] at h
            exact Or.inl h
          · simp only [Sym2.eq_iff, true_and, Option.some.injEq, reduceCtorEq, false_and,
              or_false] at h
            exact Or.inr h
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    | some u =>
      cases y with
      | none =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, hennebergZeroExt_adj_some_none, ne_eq, reduceCtorEq,
          not_false_eq_true, and_true]
        constructor
        · rintro (⟨e₀, _, he₀⟩ | h | h)
          · induction e₀ using Sym2.ind with
            | _ v w => simp [Sym2.map_mk] at he₀
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_true, Option.some.injEq,
              false_or] at h
            exact Or.inl h
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_true, Option.some.injEq,
              false_or] at h
            exact Or.inr h
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
      | some v =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, hennebergZeroExt_adj_some_some, ne_eq, Option.some.injEq]
        refine and_congr_left fun _ ↦ ?_
        constructor
        · rintro (⟨e₀, he₀, hEq⟩ | h | h)
          · have hEq' : e₀ = s(u, v) :=
              Sym2.map.injective (Option.some_injective ι) (hEq.trans rfl)
            exact hEq' ▸ he₀
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at h
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at h
        · intro huv
          exact Or.inl ⟨s(u, v), huv, rfl⟩
  refine ⟨hI'sub, ?_⟩
  rw [hfrom]
  exact (isLamanSparse_hennebergZeroExt_iff (fromEdgeSet I) hab).mpr hIsparse

/-- **Henneberg `1`-extension independence preservation**: for any independent edge set `I` in
`G.lamanSparsityMatroid` containing `s(a, b)` and `c` distinct from `a` and `b`, deleting
`s(a, b)` and adjoining `none` incident to `some a`, `some b`, `some c` yields an independent
edge set in `(G.hennebergOneExt a b c).lamanSparsityMatroid`. -/
theorem lamanSparsityMatroid_indep_hennebergOneExt (G : SimpleGraph ι) [DecidableRel G.Adj]
    {I : Set (Sym2 ι)} (hI : G.lamanSparsityMatroid.Indep I) {a b c : ι}
    (hab : s(a, b) ∈ I) (hac : a ≠ c) (hbc : b ≠ c)
    [DecidableRel (G.hennebergOneExt a b c).Adj] :
    (G.hennebergOneExt a b c).lamanSparsityMatroid.Indep
      ((Sym2.map Option.some '' (I \ {s(a, b)})) ∪
        {s(none, some a), s(none, some b), s(none, some c)}) := by
  rw [lamanSparsityMatroid_indep_iff_isLamanSparse] at hI ⊢
  rcases hI with ⟨hIG, hIsparse⟩
  have habG : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp (hIG hab)
  have habH : (fromEdgeSet I).Adj a b :=
    (SimpleGraph.fromEdgeSet_adj I).mpr ⟨hab, habG.ne⟩
  let I' : Set (Sym2 (Option ι)) :=
    (Sym2.map Option.some '' (I \ {s(a, b)})) ∪
      {s(none, some a), s(none, some b), s(none, some c)}
  have hI'sub : I' ⊆ (G.hennebergOneExt a b c).edgeSet := by
    rintro e (⟨e₀, ⟨he₀, hne⟩, rfl⟩ | rfl | rfl | rfl)
    · have he₀G : e₀ ∈ G.edgeSet := hIG he₀
      induction e₀ using Sym2.ind with
      | _ u v =>
        exact (hennebergOneExt_adj_some_some G a b c u v).mpr ⟨(mem_edgeSet G).mp he₀G, hne⟩
    · exact (hennebergOneExt_adj_none_some G a b c a).mpr (Or.inl rfl)
    · exact (hennebergOneExt_adj_none_some G a b c b).mpr (Or.inr (Or.inl rfl))
    · exact (hennebergOneExt_adj_none_some G a b c c).mpr (Or.inr (Or.inr rfl))
  have hfrom : fromEdgeSet I' = (fromEdgeSet I).hennebergOneExt a b c := by
    ext x y
    cases x with
    | none =>
      cases y with
      | none => simp
      | some v =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, hennebergOneExt_adj_none_some, ne_eq, reduceCtorEq,
          not_false_eq_true, and_true]
        constructor
        · rintro (⟨e₀, _, he₀⟩ | h | h | h)
          · induction e₀ using Sym2.ind with
            | _ u w => simp [Sym2.map_mk] at he₀
          · simp only [Sym2.eq_iff, true_and, Option.some.injEq, reduceCtorEq, false_and,
              or_false] at h
            exact Or.inl h
          · simp only [Sym2.eq_iff, true_and, Option.some.injEq, reduceCtorEq, false_and,
              or_false] at h
            exact Or.inr (Or.inl h)
          · simp only [Sym2.eq_iff, true_and, Option.some.injEq, reduceCtorEq, false_and,
              or_false] at h
            exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    | some u =>
      cases y with
      | none =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, hennebergOneExt_adj_some_none, ne_eq, reduceCtorEq,
          not_false_eq_true, and_true]
        constructor
        · rintro (⟨e₀, _, he₀⟩ | h | h | h)
          · induction e₀ using Sym2.ind with
            | _ v w => simp [Sym2.map_mk] at he₀
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_true, Option.some.injEq,
              false_or] at h
            exact Or.inl h
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_true, Option.some.injEq,
              false_or] at h
            exact Or.inr (Or.inl h)
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_true, Option.some.injEq,
              false_or] at h
            exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      | some v =>
        simp only [fromEdgeSet_adj, I', Set.mem_union, Set.mem_image, Set.mem_sdiff,
          Set.mem_insert_iff, Set.mem_singleton_iff, hennebergOneExt_adj_some_some, ne_eq,
          Option.some.injEq]
        constructor
        · rintro ⟨(⟨e₀, ⟨he₀, hne⟩, hEq⟩ | h | h | h), huv⟩
          · have hEq' : e₀ = s(u, v) :=
              Sym2.map.injective (Option.some_injective ι) (hEq.trans rfl)
            subst hEq'
            exact ⟨⟨he₀, huv⟩, hne⟩
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at h
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at h
          · simp only [Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at h
        · rintro ⟨⟨huvI, huvne⟩, hne⟩
          exact ⟨Or.inl ⟨s(u, v), ⟨huvI, hne⟩, rfl⟩, huvne⟩
  refine ⟨hI'sub, ?_⟩
  rw [hfrom]
  exact hIsparse.hennebergOneExt habH hac hbc

end LamanSparsityMatroid

end SimpleGraph

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matroid

/-- Concrete `3`-uniform hypergraph witness on `Fin 4`: in the complete `3`-uniform hypergraph
with `4` triples, the `(1, 1)`-sparsity count matroid is loopless, has rank `3`, has every
`3`-edge subset independent, and fails to have the full `4`-edge ground set independent. -/
theorem exists_threeUniform_sparsityCountMatroid_witness :
    ∃ E : Finset (Finset (Fin 4)),
      (∀ e ∈ E, e.card = 3) ∧
      E.card = 4 ∧
      (sparsityCountMatroid E id 1 1).Loopless ∧
      (∀ B ⊆ E, B.card = 3 → (sparsityCountMatroid E id 1 1).Indep (B : Set (Finset (Fin 4)))) ∧
      ¬ (sparsityCountMatroid E id 1 1).Indep (E : Set (Finset (Fin 4))) ∧
      (sparsityCountMatroid E id 1 1).rank = 3 := by
  let E : Finset (Finset (Fin 4)) := Finset.powersetCard 3 Finset.univ
  have hE3 : ∀ e ∈ E, e.card = 3 := fun e he ↦ (Finset.mem_powersetCard.mp he).2
  have hEcard : E.card = 4 := by decide
  have hloopless : (sparsityCountMatroid E id 1 1).Loopless :=
    sparsityCountMatroid_loopless_of_lt E id 1 1 fun e he ↦ by
      dsimp only [id]; rw [hE3 e he]; omega
  have hBindep : ∀ B ⊆ E, B.card = 3 →
      (sparsityCountMatroid E id 1 1).Indep (B : Set (Finset (Fin 4))) := by
    intro B hBE hBcard
    rw [sparsityCountMatroid_indep_coe_iff]
    refine ⟨hBE, fun X hXB hXne ↦ ?_⟩
    have hXle3 : X.card ≤ 3 := (Finset.card_le_card hXB).trans_eq hBcard
    rcases hXne with ⟨e₁, he₁X⟩
    have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨e₁, he₁X⟩
    have he₁3 : e₁.card = 3 := hE3 e₁ (hBE (hXB he₁X))
    have hle1 : 3 ≤ (X.biUnion id).card := by
      have hsub : e₁ ⊆ X.biUnion id := Finset.subset_biUnion_of_mem id he₁X
      exact he₁3 ▸ Finset.card_le_card hsub
    by_cases hX1 : X.card = 1
    · omega
    · obtain ⟨e₂, he₂X, hne⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) e₁
      have he₂3 : e₂.card = 3 := hE3 e₂ (hBE (hXB he₂X))
      have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨v, hv₂, hv₁⟩ := Finset.not_subset.mp hnot_sub
      have hsub4 : insert v e₁ ⊆ X.biUnion id := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx₁
        · exact Finset.mem_biUnion.mpr ⟨e₂, he₂X, hv₂⟩
        · exact Finset.mem_biUnion.mpr ⟨e₁, he₁X, hx₁⟩
      have hcard4 : 4 ≤ (X.biUnion id).card := by
        have h := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem hv₁, he₁3] at h
        exact h
      omega
  have hnotE : ¬ (sparsityCountMatroid E id 1 1).Indep (E : Set (Finset (Fin 4))) := by
    rw [sparsityCountMatroid_indep_coe_iff]
    intro h
    have hsp := h.2 Subset.rfl (Finset.card_pos.mp (by omega))
    have hVle : (E.biUnion id).card ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    omega
  have hrk : (sparsityCountMatroid E id 1 1).rank = 3 := by
    have hge : 3 ≤ (sparsityCountMatroid E id 1 1).rank := by
      let B₀ : Finset (Finset (Fin 4)) := E.erase ({0, 1, 2} : Finset (Fin 4))
      have hB₀E : B₀ ⊆ E := Finset.erase_subset _ E
      have hB₀card : B₀.card = 3 := by decide
      obtain ⟨B', hB', hBB'⟩ := (hBindep B₀ hB₀E hB₀card).exists_isBase_superset
      have hB'fin : B'.Finite :=
        E.finite_toSet.subset (sparsityCountMatroid_ground E id 1 1 ▸ hB'.subset_ground)
      have hle := Set.ncard_le_ncard hBB' hB'fin
      rw [Set.ncard_coe_finset, hB₀card, hB'.ncard_eq_rank] at hle
      exact hle
    have hle : ((sparsityCountMatroid E id 1 1).rk (E : Set (Finset (Fin 4))) : ℤ) ≤ 3 := by
      have hsub : IsSubpartition ({E} : Finset (Finset (Finset (Fin 4)))) E := by
        rw [isSubpartition_def]
        exact ⟨by simpa using Finset.card_pos.mp (by omega : 0 < E.card), by simp, by simp⟩
      have hbd := sparsityCountMatroid_rk_le_of_isSubpartition E id 1 1
        (fun e he ↦ by dsimp only [id]; rw [hE3 e he]; omega) Subset.rfl hsub
      have hVle : (E.biUnion id).card ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have hdiff : E \ ({E} : Finset (Finset (Finset (Fin 4)))).biUnion id = ∅ := by
        rw [Finset.singleton_biUnion, id_eq, Finset.sdiff_self]
      rw [hdiff, Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_singleton] at hbd
      omega
    have hrkE : (sparsityCountMatroid E id 1 1).rank =
        (sparsityCountMatroid E id 1 1).rk (E : Set (Finset (Fin 4))) := by
      rw [← rk_ground, sparsityCountMatroid_ground]
    omega
  exact ⟨E, hE3, hEcard, hloopless, hBindep, hnotE, hrk⟩

end Matroid

namespace SimpleGraph

/-- Concrete `K_4` and diamond sharpness witness: `K_4` is dependent in its `(2, 3)` Laman
sparsity matroid with rank `5`, the diamond `K_4 \ {s(0, 2)}` is a base of rank `5`, and yet `K_4`
is independent in the `(2, 2)` count matroid and hence decomposes into `2` edge-disjoint spanning
forests (in fact spanning trees). -/
theorem exists_completeFour_laman_and_twoForest_witness :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let D : SimpleGraph (Fin 4) := K4.deleteEdges {s(0, 2)}
    ¬ K4.lamanSparsityMatroid.Indep K4.edgeSet ∧
    K4.lamanSparsityMatroid.rank = 5 ∧
    K4.lamanSparsityMatroid.IsBase D.edgeSet ∧
    D.lamanSparsityMatroid.IsBase D.edgeSet ∧
    D.lamanSparsityMatroid.rank = 5 ∧
    (Matroid.sparsityCountMatroid K4.edgeFinset Sym2.toFinset 2 2).Indep K4.edgeSet ∧
    (Matroid.finUnion (fun _ : Fin 2 ↦ K4.graphicMatroid)).Indep K4.edgeSet := by
  classical
  dsimp only
  let K4 : SimpleGraph (Fin 4) := ⊤
  let D : SimpleGraph (Fin 4) := K4.deleteEdges {s(0, 2)}
  have hnotK4 : ¬ K4.lamanSparsityMatroid.Indep K4.edgeSet := by
    rw [lamanSparsityMatroid_indep_edgeSet_iff]
    exact not_isLamanSparse_top_fin_four
  have hDLaman : D.IsLamanGraph := isLamanGraph_diamond_fin_four
  have hDsub : D.edgeSet ⊆ K4.edgeSet := edgeSet_mono (K4.deleteEdges_le _)
  have hDindepK4 : K4.lamanSparsityMatroid.Indep D.edgeSet := by
    rw [lamanSparsityMatroid_indep_iff_isLamanSparse, fromEdgeSet_edgeSet]
    exact ⟨hDsub, hDLaman.2.1⟩
  have hDcard : D.edgeSet.ncard = 5 := by
    have h1 : D.edgeSet.ncard = Nat.card D.edgeSet := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card,
        Nat.card_eq_fintype_card]
    rw [h1, hDLaman.2.2, Fintype.card_fin]
  have hK4rk_le : (K4.lamanSparsityMatroid.rk (K4.edgeFinset : Set (Sym2 (Fin 4))) : ℤ) ≤ 5 := by
    rw [lamanSparsityMatroid_def]
    have hne : K4.edgeFinset.Nonempty := ⟨s(0, 1), by simp [K4]⟩
    have hsub : Matroid.IsSubpartition ({K4.edgeFinset} : Finset (Finset (Sym2 (Fin 4))))
        K4.edgeFinset := by
      rw [Matroid.isSubpartition_def]
      exact ⟨by simpa using hne, by simp, by simp⟩
    have hbd := Matroid.sparsityCountMatroid_rk_le_of_isSubpartition K4.edgeFinset Sym2.toFinset
      2 3 (fun e he ↦ by rw [card_toFinset_eq_two_of_mem_edgeFinset K4 he]; omega) Subset.rfl hsub
    have hVle : (K4.edgeFinset.biUnion Sym2.toFinset).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hdiff : K4.edgeFinset \
        ({K4.edgeFinset} : Finset (Finset (Sym2 (Fin 4)))).biUnion id = ∅ := by
      rw [Finset.singleton_biUnion, id_eq, Finset.sdiff_self]
    rw [hdiff, Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_singleton] at hbd
    omega
  have hK4rk : K4.lamanSparsityMatroid.rank = 5 := by
    have hge : 5 ≤ K4.lamanSparsityMatroid.rank := by
      obtain ⟨B', hB', hDB'⟩ := hDindepK4.exists_isBase_superset
      have hB'fin : B'.Finite := Set.toFinite _
      have hle := Set.ncard_le_ncard hDB' hB'fin
      rw [hDcard, hB'.ncard_eq_rank] at hle
      exact hle
    have heq : K4.lamanSparsityMatroid.rank =
        K4.lamanSparsityMatroid.rk (K4.edgeFinset : Set (Sym2 (Fin 4))) := by
      rw [← Matroid.rk_ground, lamanSparsityMatroid_ground, coe_edgeFinset]
    omega
  have hDbaseK4 : K4.lamanSparsityMatroid.IsBase D.edgeSet := by
    obtain ⟨B', hB', hDB'⟩ := hDindepK4.exists_isBase_superset
    have hEq : D.edgeSet = B' :=
      Set.eq_of_subset_of_ncard_le hDB' (by rw [hB'.ncard_eq_rank, hK4rk, hDcard]) (Set.toFinite _)
    exact hEq ▸ hB'
  have hDbaseD : D.lamanSparsityMatroid.IsBase D.edgeSet :=
    hDLaman.lamanSparsityMatroid_isBase_edgeSet
  have hDrk : D.lamanSparsityMatroid.rank = 5 := by
    simpa using hDLaman.lamanSparsityMatroid_rank_eq
  have hK4_22 :
      (Matroid.sparsityCountMatroid K4.edgeFinset Sym2.toFinset 2 2).Indep K4.edgeSet := by
    rw [Matroid.sparsityCountMatroid_indep_iff, coe_edgeFinset]
    refine ⟨Subset.rfl, fun X hXK4 hXne ↦ ?_⟩
    let S : Finset (Fin 4) := X.biUnion Sym2.toFinset
    have hS2 : 2 ≤ S.card := by
      rcases hXne with ⟨e, heX⟩
      have heK : e ∈ K4.edgeFinset := mem_edgeFinset.mpr (hXK4 (Finset.mem_coe.mpr heX))
      have h2 := card_toFinset_eq_two_of_mem_edgeFinset K4 heK
      exact h2 ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem Sym2.toFinset heX)
    have hS4 : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
    have hXsub : X ⊆ (S.powersetCard 2).image (fun p ↦
        if h : p.card = 2 then
          let a := (Finset.card_eq_two.mp h).choose
          let b := (Finset.card_eq_two.mp h).choose_spec.choose
          s(a, b)
        else s(0, 0)) := by
      intro e heX
      have heK : e ∈ K4.edgeFinset := mem_edgeFinset.mpr (hXK4 (Finset.mem_coe.mpr heX))
      have he2 : e.toFinset.card = 2 := card_toFinset_eq_two_of_mem_edgeFinset K4 heK
      refine Finset.mem_image.mpr ⟨e.toFinset, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_biUnion_of_mem Sym2.toFinset heX, he2⟩, ?_⟩
      split_ifs
      set a := (Finset.card_eq_two.mp he2).choose
      set b := (Finset.card_eq_two.mp he2).choose_spec.choose
      have hspec : e.toFinset = {a, b} :=
        (Finset.card_eq_two.mp he2).choose_spec.choose_spec.2
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ ({a, b} : Finset (Fin 4)) := by rw [← hspec]; simp
        have hv : v ∈ ({a, b} : Finset (Fin 4)) := by rw [← hspec]; simp
        have huv : u ≠ v := K4.ne_of_adj ((mem_edgeSet K4).mp (mem_edgeFinset.mp heK))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact (huv (hu.trans hv.symm)).elim
        · exact congrArg₂ (fun x y ↦ s(x, y)) hu.symm hv.symm
        · exact (congrArg₂ (fun x y ↦ s(x, y)) hv.symm hu.symm).trans Sym2.eq_swap
        · exact (huv (hu.trans hv.symm)).elim
    have hXle : X.card ≤ S.card.choose 2 := by
      have h1 := (Finset.card_le_card hXsub).trans Finset.card_image_le
      rwa [Finset.card_powersetCard] at h1
    change X.card + 2 ≤ 2 * S.card
    interval_cases S.card
    · norm_num at hXle; omega
    · norm_num at hXle; omega
    · have h42 : Nat.choose 4 2 = 6 := by decide
      omega
  have hK4_union : (Matroid.finUnion (fun _ : Fin 2 ↦ K4.graphicMatroid)).Indep K4.edgeSet := by
    rwa [← Matroid.sparsityCountMatroid_diag_eq_finUnion K4 2 (by omega)]
  exact ⟨hnotK4, hK4rk, hDbaseK4, hDbaseD, hDrk, hK4_22, hK4_union⟩

end SimpleGraph
