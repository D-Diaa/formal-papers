module

public import PaperLib.Combinatorics.Matroid.Amalgam

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Rank-Two Proper Amalgams of Simple Matroids

This module develops flat classification for simple matroids of rank `2` and proves
Mayhew–Newman–Whittle's complete dependence and independence characterization for Oxley's proper
amalgam `Matroid.properAmalgam` of two finite matroids along a simple rank-$2$ common line
`ℓ = M₁.E ∩ M₂.E`.

## Main declarations

* `Matroid.restrict_rank_eq_rk`, `Matroid.rk_eq_two_iff_restrict_rank_eq_two`,
  `Matroid.isModularMatroid_restrict_of_rk_eq_two`: basic rank-`2` restriction helpers and automatic
  modularity along `ℓ`.
* `Matroid.isFlat_iff_eq_empty_or_singleton_or_ground`,
  `Matroid.isFlat_restrict_inter_eq_cases`: flat classification on a finite-rank simple matroid of
  rank `2` (`∅` of rank `0`, `{y}` of rank `1`, or the full ground set of rank `2`).
* `Matroid.closure_eq_ground_of_pair_of_rank_two`, `Matroid.subset_closure_pair_of_rk_eq_two`,
  `Matroid.inter_subset_closure_of_pair_subset`: any two distinct points on a simple rank-$2$ line
  span the entire line.
* `Matroid.properAmalgam_dep_iff_of_indep`: Mayhew–Newman–Whittle's rank-$2$ proper amalgam
  dependence theorem for subsets `X ⊆ M₁.E ∪ M₂.E` whose left and right intersections are
  independent (`M₁.Indep (X ∩ M₁.E)` and `M₂.Indep (X ∩ M₂.E)`).
* `Matroid.properAmalgam_dep_iff_of_rank_two`, `Matroid.properAmalgam_indep_iff_of_rank_two`:
  unconditional dependence and independence characterizations for arbitrary `X ⊆ M₁.E ∪ M₂.E`.
* `Matroid.properAmalgam_indep_partition_iff`: partition-form independence criterion expressed in
  terms of `X \ M₂.E`, `X \ M₁.E`, and `X ∩ (M₁.E ∩ M₂.E)` together with closure on the common
  line `ℓ`.
* `[Nontrivial]` separating witnesses illustrating independence and each of the three dependence
  obstructions individually:
  `Matroid.exists_properAmalgam_rank_two_indep`,
  `Matroid.exists_properAmalgam_rank_two_dep_left_span`,
  `Matroid.exists_properAmalgam_rank_two_dep_right_span`,
  `Matroid.exists_properAmalgam_rank_two_dep_shared_point`.
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Rank-Two Simple Matroids and Flat Classification -/

section RankTwoSimple
variable {α : Type*} {M : Matroid α} {R F X : Set α}

/-- The natural-number ambient rank of a restriction `M ↾ R` equals `M.rk R`. -/
lemma restrict_rank_eq_rk (M : Matroid α) (R : Set α) : (M ↾ R).rank = M.rk R := by
  rw [← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl]

/-- Equivalence between `M.rk R = 2` and `(M ↾ R).rank = 2`. -/
lemma rk_eq_two_iff_restrict_rank_eq_two (M : Matroid α) (R : Set α) :
    M.rk R = 2 ↔ (M ↾ R).rank = 2 := by
  rw [restrict_rank_eq_rk]

/-- Restricting a finite-rank matroid `M` to a subset `R` with `M.rk R = 2` yields a modular
matroid. -/
lemma isModularMatroid_restrict_of_rk_eq_two [M.RankFinite] (h : M.rk R = 2) :
    (M ↾ R).IsModularMatroid :=
  isModularMatroid_restrict_of_rk_le_two h.le

/-- In a finite-rank loopless matroid, a subset `F ⊆ M.E` has rank `0` iff `F = ∅`. -/
lemma rk_eq_zero_iff_of_loopless [M.RankFinite] [M.Loopless] (hFE : F ⊆ M.E) :
    M.rk F = 0 ↔ F = ∅ := by
  rw [← Nat.cast_inj (R := ℕ∞), cast_rk_eq (M.isRkFinite_set F), Nat.cast_zero,
    eRk_eq_zero_iff hFE, M.loops_eq_empty, subset_empty_iff]

/-- In a simple matroid, every pair `{u, v} ⊆ M.E` with `u ≠ v` has rank `2`. -/
lemma rk_pair_of_ne [M.Simple] {u v : α} (hu : u ∈ M.E) (hv : v ∈ M.E) (hne : u ≠ v) :
    M.rk {u, v} = 2 := by
  rw [(M.pair_indep hu hv).rk_eq_ncard, ncard_pair hne]

/-- In a simple finite-rank matroid `M` of rank `2`, any two distinct elements of `M.E` span `M.E`.
-/
theorem closure_eq_ground_of_pair_of_rank_two [M.RankFinite] [M.Simple] (hr : M.rank = 2)
    {u v : α} (hu : u ∈ M.E) (hv : v ∈ M.E) (hne : u ≠ v) :
    M.closure {u, v} = M.E := by
  refine Subset.antisymm (M.closure_subset_ground _) fun x hx ↦ ?_
  rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hx]
  have h1 : M.rk {u, v} = 2 := rk_pair_of_ne hu hv hne
  have h2 : M.rk {u, v} ≤ M.rk (insert x {u, v}) := M.rk_mono (subset_insert x _)
  have h3 : M.rk (insert x {u, v}) ≤ M.rank := M.rk_le_rank _
  omega

/-- Flat classification for a finite-rank simple matroid `M` of rank `2`: every flat `F` of `M` is
either `∅` (rank `0`), a singleton `{y}` with `y ∈ M.E` (rank `1`), or the entire ground set `M.E`
(rank `2`). -/
theorem isFlat_iff_eq_empty_or_singleton_or_ground [M.RankFinite] [M.Simple] (hr : M.rank = 2) :
    M.IsFlat F ↔ F = ∅ ∨ (∃ y ∈ M.E, F = {y}) ∨ F = M.E := by
  refine ⟨fun hF ↦ ?_, fun h ↦ ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | ⟨y, hyF⟩
    · exact Or.inl rfl
    · by_cases hsub : ∀ z ∈ F, z = y
      · refine Or.inr (Or.inl ⟨y, hF.subset_ground hyF, ?_⟩)
        exact Subset.antisymm (fun z hz ↦ hsub z hz) (singleton_subset_iff.mpr hyF)
      · push Not at hsub
        obtain ⟨z, hzF, hzy⟩ := hsub
        refine Or.inr (Or.inr (Subset.antisymm hF.subset_ground ?_))
        rw [← closure_eq_ground_of_pair_of_rank_two hr (hF.subset_ground hyF)
          (hF.subset_ground hzF) hzy.symm, ← hF.closure]
        exact M.closure_subset_closure (pair_subset hyF hzF)
  · obtain ⟨h0, hsing⟩ := simple_iff_isFlat_empty_and_singleton.mp ‹M.Simple›
    rcases h with rfl | ⟨y, hy, rfl⟩ | rfl
    · exact h0
    · exact hsing y hy
    · exact M.ground_isFlat

/-- If `M` is finite-rank, `R ⊆ M.E`, `M ↾ R` is simple, and `M.rk R = 2`, then any two distinct
elements `u, v ∈ R` satisfy `R ⊆ M.closure {u, v}`. -/
lemma subset_closure_pair_of_rk_eq_two [M.RankFinite] (hR : R ⊆ M.E) [(M ↾ R).Simple]
    (hr : M.rk R = 2) {u v : α} (hu : u ∈ R) (hv : v ∈ R) (hne : u ≠ v) :
    R ⊆ M.closure {u, v} := by
  have hcl := closure_eq_ground_of_pair_of_rank_two (M := M ↾ R)
    (by rw [restrict_rank_eq_rk, hr]) hu hv hne
  rw [restrict_ground_eq, M.restrict_closure_eq (pair_subset hu hv) hR] at hcl
  exact hcl ▸ inter_subset_left

/-- On a simple rank-$2$ line `R ⊆ M.E`, if a set `X` contains two distinct elements of `R` in
`M.closure X`, then `R ⊆ M.closure X`. -/
lemma inter_subset_closure_of_pair_subset [M.RankFinite] (hR : R ⊆ M.E) [(M ↾ R).Simple]
    (hr : M.rk R = 2) {u v : α} (hu : u ∈ R) (hv : v ∈ R) (hne : u ≠ v)
    (huX : u ∈ M.closure X) (hvX : v ∈ M.closure X) : R ⊆ M.closure X :=
  (subset_closure_pair_of_rk_eq_two hR hr hu hv hne).trans
    (M.closure_subset_closure_of_subset_closure (pair_subset huX hvX))

/-- Flat classification on a common restriction `ℓ = M₁.E ∩ M₂.E` that is simple of rank `2`. -/
theorem isFlat_restrict_inter_eq_cases {M₁ M₂ : Matroid α} [M₁.RankFinite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple] (hr : M₁.rk (M₁.E ∩ M₂.E) = 2) :
    (M₁ ↾ (M₁.E ∩ M₂.E)).IsFlat F ↔
      F = ∅ ∨ (∃ y ∈ M₁.E ∩ M₂.E, F = {y}) ∨ F = M₁.E ∩ M₂.E := by
  simpa [restrict_ground_eq] using
    isFlat_iff_eq_empty_or_singleton_or_ground (M := M₁ ↾ (M₁.E ∩ M₂.E))
      (F := F) (by rw [restrict_rank_eq_rk, hr])

end RankTwoSimple

/-! ### 2. Dependence and Independence Criteria Along a Rank-Two Line -/

section ProperAmalgamRankTwo
variable {α : Type*} {M₁ M₂ : Matroid α} {X : Set α}

private lemma ncard_split_left [M₁.Finite] [M₂.Finite] (hX : X ⊆ M₁.E ∪ M₂.E) :
    (X ∩ M₁.E).ncard + (X \ M₁.E).ncard = X.ncard :=
  ncard_inter_add_ncard_sdiff_eq_ncard X M₁.E ((M₁.ground_finite.union M₂.ground_finite).subset hX)

private lemma ncard_inter_add_inter [M₁.Finite] [M₂.Finite] (hX : X ⊆ M₁.E ∪ M₂.E) :
    (X ∩ M₁.E).ncard + (X ∩ M₂.E).ncard = X.ncard + (X ∩ (M₁.E ∩ M₂.E)).ncard := by
  have hfin : X.Finite := (M₁.ground_finite.union M₂.ground_finite).subset hX
  have hu : (X ∩ M₁.E) ∪ (X ∩ M₂.E) = X := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hX]
  have hi : (X ∩ M₁.E) ∩ (X ∩ M₂.E) = X ∩ (M₁.E ∩ M₂.E) := by tauto_set
  have h := ncard_union_add_ncard_inter (X ∩ M₁.E) (X ∩ M₂.E)
    (hfin.inter_of_left M₁.E) (hfin.inter_of_left M₂.E)
  rw [hu, hi] at h; exact h.symm

private lemma union_inter_eq_sdiff_union_right (hX : X ⊆ M₁.E ∪ M₂.E) :
    (X ∪ (M₁.E ∩ M₂.E)) ∩ M₂.E = (X \ M₁.E) ∪ (M₁.E ∩ M₂.E) := by
  ext z; constructor
  · rintro ⟨hzX | hzT, hz₂⟩
    · by_cases hz₁ : z ∈ M₁.E
      · exact Or.inr ⟨hz₁, hz₂⟩
      · exact Or.inl ⟨hzX, hz₁⟩
    · exact Or.inr hzT
  · rintro (⟨hzX, hz₁⟩ | hzT)
    · exact ⟨Or.inl hzX, (hX hzX).resolve_left hz₁⟩
    · exact ⟨Or.inr hzT, hzT.2⟩

private lemma union_inter_eq_sdiff_union_left (hX : X ⊆ M₁.E ∪ M₂.E) :
    (X ∪ (M₁.E ∩ M₂.E)) ∩ M₁.E = (X \ M₂.E) ∪ (M₁.E ∩ M₂.E) := by
  rw [inter_comm M₁.E M₂.E]
  exact union_inter_eq_sdiff_union_right (union_comm M₁.E M₂.E ▸ hX)

private lemma indep_sdiff_right (hX : X ⊆ M₁.E ∪ M₂.E) (hI₂ : M₂.Indep (X ∩ M₂.E)) :
    M₂.Indep (X \ M₁.E) :=
  hI₂.subset fun _ ⟨hzX, hz₁⟩ ↦ ⟨hzX, (hX hzX).resolve_left hz₁⟩

private lemma indep_sdiff_left (hX : X ⊆ M₁.E ∪ M₂.E) (hI₁ : M₁.Indep (X ∩ M₁.E)) :
    M₁.Indep (X \ M₂.E) :=
  hI₁.subset fun _ ⟨hzX, hz₂⟩ ↦ ⟨hzX, (hX hzX).resolve_right hz₂⟩

private lemma rk_eq_of_subset_closure {M : Matroid α} [M.RankFinite] {A B : Set α}
    (hB : B ⊆ M.closure A) : M.rk (A ∪ B) = M.rk A := by
  refine le_antisymm ?_ (M.rk_mono subset_union_left)
  calc M.rk (A ∪ B)
      ≤ M.rk (M.closure A) := by
        rw [← rk_inter_ground]; refine M.rk_mono ?_
        rintro x ⟨hxA | hxB, hxE⟩
        · exact M.mem_closure_of_mem' hxA hxE
        · exact hB hxB
    _ = M.rk A := M.rk_closure_eq A

private lemma subset_closure_iff_rk_union_eq {M : Matroid α} [M.RankFinite] {A B : Set α}
    (hBE : B ⊆ M.E) : B ⊆ M.closure A ↔ M.rk (A ∪ B) = M.rk A := by
  refine ⟨rk_eq_of_subset_closure, fun heq x hxB ↦ ?_⟩
  rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) (hBE hxB)]
  have h1 : M.rk A ≤ M.rk (insert x A) := M.rk_mono (subset_insert x A)
  have h2 : M.rk (insert x A) ≤ M.rk (A ∪ B) :=
    M.rk_mono (insert_subset (Or.inr hxB) subset_union_left)
  omega

private lemma rk_sdiff_union_le_add_two {M : Matroid α} [M.RankFinite] {A T : Set α}
    (hr : M.rk T = 2) : M.rk (A ∪ T) ≤ M.rk A + 2 := by
  have hsub := M.rk_submod A T
  omega

private lemma xi_union_inter_lt_of_cond_left [M₁.Finite] [M₂.Finite]
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2) (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E))
    (hcl : M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E))
    (hlt : M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) :
    amalgamXi M₁ M₂ (X ∪ (M₁.E ∩ M₂.E)) < X.ncard := by
  have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (X ∪ (M₁.E ∩ M₂.E))
  have hT : (X ∪ (M₁.E ∩ M₂.E)) ∩ (M₁.E ∩ M₂.E) = M₁.E ∩ M₂.E := by tauto_set
  have h1 : (X ∪ (M₁.E ∩ M₂.E)) ∩ M₁.E = (X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E) := by tauto_set
  have h2 : (X ∪ (M₁.E ∩ M₂.E)) ∩ M₂.E = (X \ M₁.E) ∪ (M₁.E ∩ M₂.E) :=
    union_inter_eq_sdiff_union_right hX
  rw [hT, h1, h2, hr, rk_eq_of_subset_closure hcl] at hadd
  have hcard := ncard_split_left (M₁ := M₁) (M₂ := M₂) hX
  have hr1 : M₁.rk (X ∩ M₁.E) = (X ∩ M₁.E).ncard := hI₁.rk_eq_ncard
  have hr2 : M₂.rk (X \ M₁.E) = (X \ M₁.E).ncard := (indep_sdiff_right hX hI₂).rk_eq_ncard
  omega

private lemma xi_union_inter_lt_of_cond_right [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2) (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E))
    (hcl : M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E))
    (hlt : M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) :
    amalgamXi M₁ M₂ (X ∪ (M₁.E ∩ M₂.E)) < X.ncard := by
  have hr2 : M₂.rk (M₂.E ∩ M₁.E) = 2 := by
    rw [inter_comm, ← restrict_rk_eq M₂ Subset.rfl, ← hagree, restrict_rk_eq M₁ Subset.rfl, hr]
  rw [amalgamXi_comm hagree, inter_comm M₁.E M₂.E]
  exact xi_union_inter_lt_of_cond_left hr2 (union_comm M₁.E M₂.E ▸ hX) hI₂ hI₁
    (inter_comm M₁.E M₂.E ▸ hcl) (inter_comm M₁.E M₂.E ▸ hlt)

private lemma cond_shared_notMem_of_indep (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) {y : α} (hyT : y ∈ M₁.E ∩ M₂.E)
    (hy₁ : y ∈ M₁.closure (X \ M₂.E)) : y ∉ X := by
  intro hyX
  have hsub : insert y (X \ M₂.E) ⊆ X ∩ M₁.E :=
    insert_subset ⟨hyX, hyT.1⟩ fun _ ⟨hzX, hz₂⟩ ↦ ⟨hzX, (hX hzX).resolve_right hz₂⟩
  have hnotmem : y ∉ X \ M₂.E := fun h ↦ h.2 hyT.2
  have hind : M₁.Indep (insert y (X \ M₂.E)) := hI₁.subset hsub
  exact ((indep_sdiff_left hX hI₁).insert_indep_iff_of_notMem hnotmem).mp hind |>.2 hy₁

private lemma card_inter_le_one_of_shared [M₁.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple] (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
    (hX : X ⊆ M₁.E ∪ M₂.E) (hI₁ : M₁.Indep (X ∩ M₁.E)) {y : α} (hyT : y ∈ M₁.E ∩ M₂.E)
    (hy₁ : y ∈ M₁.closure (X \ M₂.E)) :
    (X ∩ (M₁.E ∩ M₂.E)).ncard ≤ 1 := by
  by_contra! hgt
  have hfinT : (X ∩ (M₁.E ∩ M₂.E)).Finite :=
    M₁.ground_finite.subset (inter_subset_right.trans inter_subset_left)
  obtain ⟨u, v, hu, hv, huv⟩ := (one_lt_ncard_iff hfinT).mp hgt
  have hcl_uv : y ∈ M₁.closure {u, v} :=
    subset_closure_pair_of_rk_eq_two inter_subset_left hr hu.2 hv.2 huv hyT
  have hdisj : Disjoint (X \ M₂.E) {u, v} := by
    rw [disjoint_right]; rintro w (rfl | rfl) hw
    · exact hw.2 hu.2.2
    · exact hw.2 hv.2.2
  have hsubU : (X \ M₂.E) ∪ {u, v} ⊆ X ∩ M₁.E :=
    union_subset (fun _ ⟨hzX, hz₂⟩ ↦ ⟨hzX, (hX hzX).resolve_right hz₂⟩)
      (pair_subset ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩)
  have hI_U : M₁.Indep ((X \ M₂.E) ∪ {u, v}) := hI₁.subset hsubU
  have hfinL : (X \ M₂.E).Finite :=
    M₁.ground_finite.subset fun _ ⟨hzX, hz₂⟩ ↦ (hX hzX).resolve_right hz₂
  have hsubmod := M₁.rk_submod (insert y (X \ M₂.E)) (insert y {u, v})
  have hi_eq : insert y (X \ M₂.E) ∩ insert y {u, v} = {y} := by
    ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    rintro ⟨h | hzL, h' | rfl | rfl⟩
    · exact h
    · exact h
    · exact h
    · exact h'
    · exact (hzL.2 hu.2.2).elim
    · exact (hzL.2 hv.2.2).elim
  have hu_eq : insert y (X \ M₂.E) ∪ insert y {u, v} = insert y ((X \ M₂.E) ∪ {u, v}) := by
    rw [insert_union, union_insert, insert_idem]
  have hy_rk : M₁.rk {y} = 1 := by
    have hnon : (M₁ ↾ (M₁.E ∩ M₂.E)).IsNonloop y :=
      (M₁ ↾ (M₁.E ∩ M₂.E)).isNonloop_of_loopless hyT
    rw [← restrict_rk_eq M₁ (singleton_subset_iff.mpr hyT), hnon.indep.rk_eq_ncard, ncard_singleton]
  have hL_rk : M₁.rk (insert y (X \ M₂.E)) = (X \ M₂.E).ncard := by
    rw [(mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set _) hyT.1).mp hy₁,
      (indep_sdiff_left hX hI₁).rk_eq_ncard]
  have hP_rk : M₁.rk (insert y {u, v}) = 2 := by
    rw [(mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set _) hyT.1).mp hcl_uv,
      (hI₁.subset (pair_subset ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩)).rk_eq_ncard, ncard_pair huv]
  have hU_rk : (X \ M₂.E).ncard + 2 ≤ M₁.rk (insert y ((X \ M₂.E) ∪ {u, v})) := by
    have h1 : M₁.rk ((X \ M₂.E) ∪ {u, v}) = (X \ M₂.E).ncard + 2 := by
      rw [hI_U.rk_eq_ncard, ncard_union_eq hdisj hfinL (toFinite _), ncard_pair huv]
    exact h1 ▸ M₁.rk_mono (subset_insert y _)
  rw [hi_eq, hu_eq, hy_rk, hL_rk, hP_rk] at hsubmod
  omega

private lemma xi_lt_of_cond_shared [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple] (hr : M₁.rk (M₁.E ∩ M₂.E) = 2) (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E))
    {y : α} (hyT : y ∈ M₁.E ∩ M₂.E)
    (hy₁ : y ∈ M₁.closure (X \ M₂.E)) (hy₂ : y ∈ M₂.closure (X \ M₁.E)) :
    amalgamXi M₁ M₂ (insert y X) < X.ncard := by
  have hyX : y ∉ X := cond_shared_notMem_of_indep hX hI₁ hyT hy₁
  have hcardT : (X ∩ (M₁.E ∩ M₂.E)).ncard ≤ 1 :=
    card_inter_le_one_of_shared hr hX hI₁ hyT hy₁
  have hfinT : (X ∩ (M₁.E ∩ M₂.E)).Finite :=
    M₁.ground_finite.subset (inter_subset_right.trans inter_subset_left)
  have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (insert y X)
  rw [insert_inter_of_mem hyT.1, insert_inter_of_mem hyT.2, insert_inter_of_mem hyT] at hadd
  have hsub₁ : X \ M₂.E ⊆ X ∩ M₁.E := fun _ hz ↦ ⟨hz.1, (hX hz.1).resolve_right hz.2⟩
  have hsub₂ : X \ M₁.E ⊆ X ∩ M₂.E := fun _ hz ↦ ⟨hz.1, (hX hz.1).resolve_left hz.2⟩
  have hy_cl₁ : y ∈ M₁.closure (X ∩ M₁.E) := M₁.closure_subset_closure hsub₁ hy₁
  have hy_cl₂ : y ∈ M₂.closure (X ∩ M₂.E) := M₂.closure_subset_closure hsub₂ hy₂
  have hrk₁ : M₁.rk (insert y (X ∩ M₁.E)) = (X ∩ M₁.E).ncard := by
    rw [(mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set _) hyT.1).mp hy_cl₁, hI₁.rk_eq_ncard]
  have hrk₂ : M₂.rk (insert y (X ∩ M₂.E)) = (X ∩ M₂.E).ncard := by
    rw [(mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) hyT.2).mp hy_cl₂, hI₂.rk_eq_ncard]
  have hyXT : y ∉ X ∩ (M₁.E ∩ M₂.E) := fun h ↦ hyX h.1
  have hIns_ind : (M₁ ↾ (M₁.E ∩ M₂.E)).Indep (insert y (X ∩ (M₁.E ∩ M₂.E))) := by
    apply (M₁ ↾ (M₁.E ∩ M₂.E)).indep_of_encard_le_two
      (by rw [restrict_ground_eq]; exact insert_subset hyT inter_subset_right)
    have hle : (insert y (X ∩ (M₁.E ∩ M₂.E))).ncard ≤ 2 := by
      rw [ncard_insert_of_notMem hyXT hfinT]; omega
    rw [← (hfinT.insert y).cast_ncard_eq]; exact_mod_cast hle
  have hrkT : M₁.rk (insert y (X ∩ (M₁.E ∩ M₂.E))) = (X ∩ (M₁.E ∩ M₂.E)).ncard + 1 := by
    rw [← restrict_rk_eq M₁ (insert_subset hyT inter_subset_right), hIns_ind.rk_eq_ncard,
      ncard_insert_of_notMem hyXT hfinT]
  have hsum := ncard_inter_add_inter (M₁ := M₁) (M₂ := M₂) hX
  rw [hrk₁, hrk₂, hrkT] at hadd
  omega

private lemma cond_of_xi_union_singleton_lt [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple]
    (hX : X ⊆ M₁.E ∪ M₂.E) (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E))
    {y : α} (hyT : y ∈ M₁.E ∩ M₂.E) (hsub : X ∩ (M₁.E ∩ M₂.E) ⊆ {y})
    (hlt : amalgamXi M₁ M₂ (X ∪ {y}) < X.ncard) :
    y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E) := by
  have hyX : y ∉ X := by
    intro hyX
    have hXu : X ∪ {y} = X := union_eq_left.mpr (singleton_subset_iff.mpr hyX)
    rw [hXu] at hlt
    have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X
    have hsum := ncard_inter_add_inter (M₁ := M₁) (M₂ := M₂) hX
    have hrT : M₁.rk (X ∩ (M₁.E ∩ M₂.E)) = (X ∩ (M₁.E ∩ M₂.E)).ncard :=
      (hI₁.subset (inter_subset_inter_right X inter_subset_left)).rk_eq_ncard
    rw [hI₁.rk_eq_ncard, hI₂.rk_eq_ncard, hrT] at hadd
    omega
  have hXT : X ∩ (M₁.E ∩ M₂.E) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hzX, hzT⟩
    have hzy : z = y := hsub ⟨hzX, hzT⟩
    exact hyX (hzy ▸ hzX)
  have hX₁ : X ∩ M₁.E = X \ M₂.E := by
    ext z; simp only [mem_inter_iff, mem_sdiff]
    refine ⟨fun ⟨hzX, hz₁⟩ ↦ ⟨hzX, fun hz₂ ↦ ?_⟩,
      fun ⟨hzX, hz₂⟩ ↦ ⟨hzX, (hX hzX).resolve_right hz₂⟩⟩
    have hmem : z ∈ X ∩ (M₁.E ∩ M₂.E) := ⟨hzX, hz₁, hz₂⟩
    rw [hXT] at hmem; exact hmem
  have hX₂ : X ∩ M₂.E = X \ M₁.E := by
    ext z; simp only [mem_inter_iff, mem_sdiff]
    refine ⟨fun ⟨hzX, hz₂⟩ ↦ ⟨hzX, fun hz₁ ↦ ?_⟩,
      fun ⟨hzX, hz₁⟩ ↦ ⟨hzX, (hX hzX).resolve_left hz₁⟩⟩
    have hmem : z ∈ X ∩ (M₁.E ∩ M₂.E) := ⟨hzX, hz₁, hz₂⟩
    rw [hXT] at hmem; exact hmem
  have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (X ∪ {y})
  have hT_eq : (X ∪ {y}) ∩ (M₁.E ∩ M₂.E) = {y} := by
    rw [union_inter_distrib_right, hXT, empty_union,
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hyT)]
  have h1_eq : (X ∪ {y}) ∩ M₁.E = insert y (X ∩ M₁.E) := by
    rw [union_singleton, insert_inter_of_mem hyT.1]
  have h2_eq : (X ∪ {y}) ∩ M₂.E = insert y (X ∩ M₂.E) := by
    rw [union_singleton, insert_inter_of_mem hyT.2]
  have hrk_y : M₁.rk {y} = 1 := by
    have hnon : (M₁ ↾ (M₁.E ∩ M₂.E)).IsNonloop y :=
      (M₁ ↾ (M₁.E ∩ M₂.E)).isNonloop_of_loopless hyT
    rw [← restrict_rk_eq M₁ (singleton_subset_iff.mpr hyT), hnon.indep.rk_eq_ncard, ncard_singleton]
  have hsum := ncard_inter_add_inter (M₁ := M₁) (M₂ := M₂) hX
  rw [hXT, ncard_empty, add_zero] at hsum
  have hle₁ := M₁.rk_mono (subset_insert y (X ∩ M₁.E))
  have hle₂ := M₂.rk_mono (subset_insert y (X ∩ M₂.E))
  rw [hT_eq, h1_eq, h2_eq, hrk_y] at hadd
  rw [hI₁.rk_eq_ncard] at hle₁; rw [hI₂.rk_eq_ncard] at hle₂
  have heq₁ : M₁.rk (insert y (X \ M₂.E)) = M₁.rk (X \ M₂.E) := by
    rw [← hX₁, hI₁.rk_eq_ncard]; omega
  have heq₂ : M₂.rk (insert y (X \ M₁.E)) = M₂.rk (X \ M₁.E) := by
    rw [← hX₂, hI₂.rk_eq_ncard]; omega
  exact ⟨(mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set _) hyT.1).mpr heq₁,
    (mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) hyT.2).mpr heq₂⟩

private lemma cond_of_xi_union_inter_lt [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2) (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E))
    (hlt : amalgamXi M₁ M₂ (X ∪ (M₁.E ∩ M₂.E)) < X.ncard) :
    (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
      M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∨
    (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
      M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) := by
  have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (X ∪ (M₁.E ∩ M₂.E))
  have hT : (X ∪ (M₁.E ∩ M₂.E)) ∩ (M₁.E ∩ M₂.E) = M₁.E ∩ M₂.E := by tauto_set
  have h1 : (X ∪ (M₁.E ∩ M₂.E)) ∩ M₁.E = (X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E) := by tauto_set
  have h2 : (X ∪ (M₁.E ∩ M₂.E)) ∩ M₂.E = (X ∩ M₂.E) ∪ (M₁.E ∩ M₂.E) := by tauto_set
  have h1s : (X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E) = (X \ M₂.E) ∪ (M₁.E ∩ M₂.E) := by
    rw [← h1]; exact union_inter_eq_sdiff_union_left hX
  have h2s : (X ∩ M₂.E) ∪ (M₁.E ∩ M₂.E) = (X \ M₁.E) ∪ (M₁.E ∩ M₂.E) := by
    rw [← h2]; exact union_inter_eq_sdiff_union_right hX
  rw [hT, h1, h2, hr] at hadd
  have hsum := ncard_inter_add_inter (M₁ := M₁) (M₂ := M₂) hX
  have hr1 : M₁.rk (X ∩ M₁.E) = (X ∩ M₁.E).ncard := hI₁.rk_eq_ncard
  have hr2 : M₂.rk (X ∩ M₂.E) = (X ∩ M₂.E).ncard := hI₂.rk_eq_ncard
  have hr1s : M₁.rk (X \ M₂.E) = (X \ M₂.E).ncard := (indep_sdiff_left hX hI₁).rk_eq_ncard
  have hr2s : M₂.rk (X \ M₁.E) = (X \ M₁.E).ncard := (indep_sdiff_right hX hI₂).rk_eq_ncard
  have hsp1 := ncard_split_left (M₁ := M₁) (M₂ := M₂) hX
  have hsp2 : (X ∩ M₂.E).ncard + (X \ M₂.E).ncard = X.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard X M₂.E
      ((M₁.ground_finite.union M₂.ground_finite).subset hX)
  have hmono1 : M₁.rk (X ∩ M₁.E) ≤ M₁.rk ((X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E)) :=
    M₁.rk_mono subset_union_left
  have hmono2 : M₂.rk (X ∩ M₂.E) ≤ M₂.rk ((X ∩ M₂.E) ∪ (M₁.E ∩ M₂.E)) :=
    M₂.rk_mono subset_union_left
  have hrT_card : (X ∩ (M₁.E ∩ M₂.E)).ncard ≤ 2 := by
    have hIT : M₁.Indep (X ∩ (M₁.E ∩ M₂.E)) :=
      hI₁.subset (inter_subset_inter_right X inter_subset_left)
    rw [← hIT.rk_eq_ncard, ← hr]; exact M₁.rk_mono inter_subset_right
  have h_le1 : M₁.rk ((X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E)) ≤ M₁.rk (X ∩ M₁.E) + 2 :=
    rk_sdiff_union_le_add_two hr
  have hr2T : M₂.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [← restrict_rk_eq M₂ Subset.rfl, ← hagree, restrict_rk_eq M₁ Subset.rfl, hr]
  have h_le2 : M₂.rk ((X ∩ M₂.E) ∪ (M₁.E ∩ M₂.E)) ≤ M₂.rk (X ∩ M₂.E) + 2 :=
    rk_sdiff_union_le_add_two hr2T
  by_cases hspan1 : M₁.rk ((X ∩ M₁.E) ∪ (M₁.E ∩ M₂.E)) = M₁.rk (X ∩ M₁.E)
  · refine Or.inl ⟨(subset_closure_iff_rk_union_eq inter_subset_left).mpr hspan1, ?_⟩
    rw [← h2s]; omega
  · by_cases hspan2 : M₂.rk ((X ∩ M₂.E) ∪ (M₁.E ∩ M₂.E)) = M₂.rk (X ∩ M₂.E)
    · refine Or.inr ⟨(subset_closure_iff_rk_union_eq inter_subset_right).mpr hspan2, ?_⟩
      rw [← h1s]; omega
    · exfalso
      omega

/-- **Mayhew–Newman–Whittle's Rank-Two Proper Amalgam Theorem** (conditioned on left/right
independence): for finite matroids `M₁, M₂` agreeing on a simple rank-$2$ common line
`ℓ = M₁.E ∩ M₂.E`, and `X ⊆ M₁.E ∪ M₂.E` with `M₁.Indep (X ∩ M₁.E)` and `M₂.Indep (X ∩ M₂.E)`,
`X` is dependent in `properAmalgam M₁ M₂ hagree hmod` if and only if
1. `ℓ ⊆ M₁.closure (X ∩ M₁.E)` and `M₂.rk ((X \ M₁.E) ∪ ℓ) < M₂.rk (X \ M₁.E) + 2`,
2. `ℓ ⊆ M₂.closure (X ∩ M₂.E)` and `M₁.rk ((X \ M₂.E) ∪ ℓ) < M₁.rk (X \ M₂.E) + 2`, or
3. there exists `y ∈ ℓ` such that `y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)`. -/
theorem properAmalgam_dep_iff_of_indep [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid := isModularMatroid_restrict_of_rk_eq_two hr)
    (hX : X ⊆ M₁.E ∪ M₂.E)
    (hI₁ : M₁.Indep (X ∩ M₁.E)) (hI₂ : M₂.Indep (X ∩ M₂.E)) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X ↔
      (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∨
      (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) ∨
      (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) := by
  constructor
  · intro hdep
    obtain ⟨F, hflat, hXF, hlt⟩ := (properAmalgam_dep_iff_exists_isFlat_union_xi_lt hX).mp hdep
    rcases (isFlat_restrict_inter_eq_cases hr).mp hflat with rfl | ⟨y, hyT, rfl⟩ | rfl
    · exfalso
      rw [union_empty] at hlt
      have hXT : X ∩ (M₁.E ∩ M₂.E) = ∅ := subset_empty_iff.mp hXF
      have hadd := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X
      have hsum := ncard_inter_add_inter (M₁ := M₁) (M₂ := M₂) hX
      rw [hXT, rk_empty, hI₁.rk_eq_ncard, hI₂.rk_eq_ncard] at hadd
      rw [hXT, ncard_empty] at hsum
      omega
    · exact Or.inr (Or.inr ⟨y, hyT, cond_of_xi_union_singleton_lt hX hI₁ hI₂ hyT hXF hlt⟩)
    · rcases cond_of_xi_union_inter_lt hagree hr hX hI₁ hI₂ hlt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · rintro (⟨hcl, hlt⟩ | ⟨hcl, hlt⟩ | ⟨y, hyT, hy₁, hy₂⟩)
    · exact (properAmalgam_dep_iff_exists_isFlat_union_xi_lt hX).mpr
        ⟨M₁.E ∩ M₂.E, (isFlat_restrict_inter_eq_cases hr).mpr (Or.inr (Or.inr rfl)),
          inter_subset_right, xi_union_inter_lt_of_cond_left hr hX hI₁ hI₂ hcl hlt⟩
    · exact (properAmalgam_dep_iff_exists_isFlat_union_xi_lt hX).mpr
        ⟨M₁.E ∩ M₂.E, (isFlat_restrict_inter_eq_cases hr).mpr (Or.inr (Or.inr rfl)),
          inter_subset_right, xi_union_inter_lt_of_cond_right hagree hr hX hI₁ hI₂ hcl hlt⟩
    · exact (properAmalgam_dep_iff_exists_xi_lt hX).mpr
        ⟨insert y X, subset_insert y X,
          insert_subset (Or.inl hyT.1) hX, xi_lt_of_cond_shared hr hX hI₁ hI₂ hyT hy₁ hy₂⟩

/-- **Complete rank-two proper amalgam dependence characterization** for arbitrary `X ⊆ M₁.E ∪ M₂.E`
combining direct left/right dependence with obstructions (i)–(iii). -/
theorem properAmalgam_dep_iff_of_rank_two [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid := isModularMatroid_restrict_of_rk_eq_two hr)
    (hX : X ⊆ M₁.E ∪ M₂.E) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X ↔
      M₁.Dep (X ∩ M₁.E) ∨ M₂.Dep (X ∩ M₂.E) ∨
      (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∨
      (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) ∨
      (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) := by
  by_cases hI₁ : M₁.Indep (X ∩ M₁.E)
  · by_cases hI₂ : M₂.Indep (X ∩ M₂.E)
    · have hnd₁ : ¬ M₁.Dep (X ∩ M₁.E) := hI₁.not_dep
      have hnd₂ : ¬ M₂.Dep (X ∩ M₂.E) := hI₂.not_dep
      simp only [hnd₁, hnd₂, false_or]
      exact properAmalgam_dep_iff_of_indep hagree hr hmod hX hI₁ hI₂
    · have hd₂ : M₂.Dep (X ∩ M₂.E) := ⟨hI₂, inter_subset_right⟩
      exact ⟨fun _ ↦ Or.inr (Or.inl hd₂), fun _ ↦ properAmalgam_dep_of_dep_right hX hd₂⟩
  · have hd₁ : M₁.Dep (X ∩ M₁.E) := ⟨hI₁, inter_subset_right⟩
    exact ⟨fun _ ↦ Or.inl hd₁, fun _ ↦ properAmalgam_dep_of_dep_left hX hd₁⟩

/-- **Complete rank-two proper amalgam independence characterization** for arbitrary
`X ⊆ M₁.E ∪ M₂.E`. -/
theorem properAmalgam_indep_iff_of_rank_two [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid := isModularMatroid_restrict_of_rk_eq_two hr)
    (hX : X ⊆ M₁.E ∪ M₂.E) :
    (properAmalgam M₁ M₂ hagree hmod).Indep X ↔
      M₁.Indep (X ∩ M₁.E) ∧ M₂.Indep (X ∩ M₂.E) ∧
      (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) →
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) = M₂.rk (X \ M₁.E) + 2) ∧
      (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) →
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) = M₁.rk (X \ M₂.E) + 2) ∧
      ∀ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) → y ∉ M₂.closure (X \ M₁.E) := by
  have hr2T : M₂.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [← restrict_rk_eq M₂ Subset.rfl, ← hagree, restrict_rk_eq M₁ Subset.rfl, hr]
  have hle1 : M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) ≤ M₁.rk (X \ M₂.E) + 2 :=
    rk_sdiff_union_le_add_two hr
  have hle2 : M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) ≤ M₂.rk (X \ M₁.E) + 2 :=
    rk_sdiff_union_le_add_two hr2T
  have hdep := properAmalgam_dep_iff_of_rank_two hagree hr hmod hX
  have hnot_dep : (properAmalgam M₁ M₂ hagree hmod).Indep X ↔
      ¬ (properAmalgam M₁ M₂ hagree hmod).Dep X := by
    rw [Dep, properAmalgam_E, and_iff_left hX, not_not]
  rw [hnot_dep, hdep]
  have hd1 : ¬ M₁.Dep (X ∩ M₁.E) ↔ M₁.Indep (X ∩ M₁.E) := by
    rw [Dep, and_iff_left inter_subset_right, not_not]
  have hd2 : ¬ M₂.Dep (X ∩ M₂.E) ↔ M₂.Indep (X ∩ M₂.E) := by
    rw [Dep, and_iff_left inter_subset_right, not_not]
  push Not
  rw [hd1, hd2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun hcl ↦ le_antisymm hle2 (h3 hcl), fun hcl ↦ le_antisymm hle1 (h4 hcl), h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun hcl ↦ (h3 hcl).ge, fun hcl ↦ (h4 hcl).ge, h5⟩

private lemma rk_insert_le_add_one {M : Matroid α} [M.RankFinite] (e : α) (A : Set α) :
    M.rk (insert e A) ≤ M.rk A + 1 := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
    cast_rk_eq (M.isRkFinite_set _), cast_rk_eq (M.isRkFinite_set _)]
  exact M.eRk_insert_le_add_one e A

private lemma rk_union_eq_add_two_iff_forall_pair_closure {M : Matroid α} [M.RankFinite]
    {ℓ A : Set α} [(M ↾ ℓ).Simple] (hℓ : ℓ ⊆ M.E) (hr : M.rk ℓ = 2) :
    M.rk (A ∪ ℓ) = M.rk A + 2 ↔
      ∀ ⦃u v : α⦄, u ∈ ℓ → v ∈ ℓ → u ≠ v → u ∉ M.closure A ∧ v ∉ M.closure (insert u A) := by
  have hbasis : ∃ u v, u ∈ ℓ ∧ v ∈ ℓ ∧ u ≠ v := by
    have hcard : 2 ≤ ℓ.encard := by
      have hle := M.eRk_le_encard ℓ
      rw [← cast_rk_eq (M.isRkFinite_set ℓ), hr] at hle
      exact_mod_cast hle
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_encard_eq hcard
    obtain ⟨u, v, huv, rfl⟩ := encard_eq_two.mp hIcard
    exact ⟨u, v, hIsub (mem_insert u _), hIsub (mem_insert_of_mem u (mem_singleton v)), huv⟩
  have hpair_eq : ∀ {u v : α}, u ∈ ℓ → v ∈ ℓ → u ≠ v →
      M.rk (A ∪ ℓ) = M.rk (insert v (insert u A)) := fun {u v} hu hv huv ↦ by
    have hcl : ℓ ⊆ M.closure (insert v (insert u A)) :=
      (subset_closure_pair_of_rk_eq_two hℓ hr hu hv huv).trans
        (M.closure_subset_closure
          (pair_subset (mem_insert_of_mem v (mem_insert u A)) (mem_insert v _)))
    have hunion : insert v (insert u A) ∪ ℓ = A ∪ ℓ := by
      rw [insert_union, insert_union, insert_eq_of_mem (mem_insert_of_mem u (Or.inr hv)),
        insert_eq_of_mem (Or.inr hu)]
    rw [← hunion, rk_eq_of_subset_closure hcl]
  have hstep : ∀ {u v : α}, u ∈ ℓ → v ∈ ℓ → u ≠ v →
      (M.rk (insert v (insert u A)) = M.rk A + 2 ↔
        u ∉ M.closure A ∧ v ∉ M.closure (insert u A)) := fun {u v} hu hv _ ↦ by
    rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) (hℓ hu),
      mem_closure_iff_rk_insert_eq (M.isRkFinite_set (insert u A)) (hℓ hv)]
    have h1 : M.rk A ≤ M.rk (insert u A) := M.rk_mono (subset_insert u A)
    have h2 : M.rk (insert u A) ≤ M.rk A + 1 := rk_insert_le_add_one u A
    have h3 : M.rk (insert u A) ≤ M.rk (insert v (insert u A)) := M.rk_mono (subset_insert v _)
    have h4 : M.rk (insert v (insert u A)) ≤ M.rk (insert u A) + 1 := rk_insert_le_add_one v _
    omega
  constructor
  · intro heq u v hu hv huv
    rw [← hstep hu hv huv, ← hpair_eq hu hv huv]
    exact heq
  · intro hall
    obtain ⟨u, v, hu, hv, huv⟩ := hbasis
    rw [hpair_eq hu hv huv, hstep hu hv huv]
    exact hall hu hv huv

/-- Partition-form independence characterization for `X = X₁ ∪ X₂ ∪ X_ℓ` with
`X₁ = X \ M₂.E`, `X₂ = X \ M₁.E`, and `X_ℓ = X ∩ (M₁.E ∩ M₂.E)`. In particular, it expresses the
skewness / rank-increase conditions directly via `closure` membership of `M₁` and `M₂` on `ℓ`. -/
theorem properAmalgam_indep_partition_iff [M₁.Finite] [M₂.Finite]
    [(M₁ ↾ (M₁.E ∩ M₂.E)).Simple]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid := isModularMatroid_restrict_of_rk_eq_two hr)
    (hX : X ⊆ M₁.E ∪ M₂.E) :
    let ℓ := M₁.E ∩ M₂.E
    let X₁ := X \ M₂.E
    let X₂ := X \ M₁.E
    let Xₗ := X ∩ ℓ
    (properAmalgam M₁ M₂ hagree hmod).Indep X ↔
      M₁.Indep (X₁ ∪ Xₗ) ∧ M₂.Indep (X₂ ∪ Xₗ) ∧
      (ℓ ⊆ M₁.closure (X₁ ∪ Xₗ) →
        ∀ ⦃u v : α⦄, u ∈ ℓ → v ∈ ℓ → u ≠ v → u ∉ M₂.closure X₂ ∧ v ∉ M₂.closure (insert u X₂)) ∧
      (ℓ ⊆ M₂.closure (X₂ ∪ Xₗ) →
        ∀ ⦃u v : α⦄, u ∈ ℓ → v ∈ ℓ → u ≠ v → u ∉ M₁.closure X₁ ∧ v ∉ M₁.closure (insert u X₁)) ∧
      ∀ y ∈ ℓ, y ∈ M₁.closure X₁ → y ∉ M₂.closure X₂ := by
  dsimp only
  have h1 : (X \ M₂.E) ∪ (X ∩ (M₁.E ∩ M₂.E)) = X ∩ M₁.E := by
    ext z; simp only [mem_union, mem_sdiff, mem_inter_iff]
    constructor
    · rintro (⟨hzX, hz₂⟩ | ⟨hzX, hz₁, _⟩)
      · exact ⟨hzX, (hX hzX).resolve_right hz₂⟩
      · exact ⟨hzX, hz₁⟩
    · rintro ⟨hzX, hz₁⟩
      by_cases hz₂ : z ∈ M₂.E
      · exact Or.inr ⟨hzX, hz₁, hz₂⟩
      · exact Or.inl ⟨hzX, hz₂⟩
  have h2 : (X \ M₁.E) ∪ (X ∩ (M₁.E ∩ M₂.E)) = X ∩ M₂.E := by
    ext z; simp only [mem_union, mem_sdiff, mem_inter_iff]
    constructor
    · rintro (⟨hzX, hz₁⟩ | ⟨hzX, _, hz₂⟩)
      · exact ⟨hzX, (hX hzX).resolve_left hz₁⟩
      · exact ⟨hzX, hz₂⟩
    · rintro ⟨hzX, hz₂⟩
      by_cases hz₁ : z ∈ M₁.E
      · exact Or.inr ⟨hzX, hz₁, hz₂⟩
      · exact Or.inl ⟨hzX, hz₁⟩
  have hsimp₂ : (M₂ ↾ (M₁.E ∩ M₂.E)).Simple := hagree ▸ ‹(M₁ ↾ (M₁.E ∩ M₂.E)).Simple›
  have hr₂ : M₂.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [← restrict_rk_eq M₂ Subset.rfl, ← hagree, restrict_rk_eq M₁ Subset.rfl, hr]
  rw [h1, h2, properAmalgam_indep_iff_of_rank_two hagree hr hmod hX,
    rk_union_eq_add_two_iff_forall_pair_closure (M := M₂) inter_subset_right hr₂,
    rk_union_eq_add_two_iff_forall_pair_closure (M := M₁) inter_subset_left hr]

end ProperAmalgamRankTwo

/-! ### 3. Nontrivial Separating Witnesses -/

section Witnesses

private lemma unifOn_two_simple {α : Type*} (E : Set α) : (unifOn E 2).Simple where
  indep_of_encard_le_two _ hIE hcard := unifOn_indep_iff.mpr ⟨hIE, hcard⟩

private lemma unifOn_two_agree {α : Type*} (E₁ E₂ : Set α) :
    (unifOn E₁ 2) ↾ ((unifOn E₁ 2).E ∩ (unifOn E₂ 2).E) =
      (unifOn E₂ 2) ↾ ((unifOn E₁ 2).E ∩ (unifOn E₂ 2).E) :=
  ext_indep rfl fun I hI ↦ by
    rw [restrict_ground_eq] at hI
    have hI₁ : I ⊆ E₁ := hI.trans inter_subset_left
    have hI₂ : I ⊆ E₂ := hI.trans inter_subset_right
    rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hI, and_iff_left hI,
      unifOn_indep_iff, unifOn_indep_iff, and_iff_right hI₁, and_iff_right hI₂]

private lemma unifOn_two_notMem_closure_singleton {α : Type*} {E : Set α} {x y : α}
    (hx : x ∈ E) (hy : y ∈ E) (hxy : y ≠ x) :
    y ∉ (unifOn E 2).closure {x} := by
  have _ : (unifOn E 2).Simple := unifOn_two_simple E
  have hI : (unifOn E 2).Indep {x} := ((unifOn E 2).isNonloop_of_loopless hx).indep
  have hP : (unifOn E 2).Indep (insert y {x}) := (unifOn E 2).pair_indep hy hx
  exact ((hI.insert_indep_iff_of_notMem (by simpa using hxy)).mp hP).2

/-- `[Nontrivial]` witness of an independent set straddling both sides of a rank-$2$ proper
amalgam: `M₁ = U_{2,3}` on `{0, 1, 2}` and `M₂ = U_{2,3}` on `{0, 1, 3}` in `Fin 4` agree on
`ℓ = {0, 1}`, and `X = {2, 3}` is independent in their proper amalgam. -/
theorem exists_properAmalgam_rank_two_indep :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (_ : M₁.Finite) (_ : M₂.Finite)
      (_ : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple)
      (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
      (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
      (X : Set (Fin 4)),
      X ⊆ M₁.E ∪ M₂.E ∧ (X \ M₂.E).Nonempty ∧ (X \ M₁.E).Nonempty ∧
      (properAmalgam M₁ M₂ hagree (isModularMatroid_restrict_of_rk_eq_two hr)).Indep X := by
  let E₁ : Set (Fin 4) := {0, 1, 2}; let E₂ : Set (Fin 4) := {0, 1, 3}
  let M₁ : Matroid (Fin 4) := unifOn E₁ 2; let M₂ : Matroid (Fin 4) := unifOn E₂ 2
  let X : Set (Fin 4) := {2, 3}
  have _ : M₁.Simple := unifOn_two_simple E₁
  have hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) := unifOn_two_agree E₁ E₂
  have hT : M₁.E ∩ M₂.E = ({0, 1} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂]
  have hr : M₁.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [hT]; exact rk_pair_of_ne (by simp [M₁, E₁]) (by simp [M₁, E₁]) (by decide)
  have hX : X ⊆ M₁.E ∪ M₂.E := by intro x hx; fin_cases x <;> simp_all [M₁, M₂, E₁, E₂, X]
  have hX₁ : X ∩ M₁.E = ({2} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₁, E₁, X]
  have hX₂ : X ∩ M₂.E = ({3} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₂, E₂, X]
  have hXL : X \ M₂.E = ({2} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₂, E₂, X]
  have hXR : X \ M₁.E = ({3} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₁, E₁, X]
  refine ⟨M₁, M₂, inferInstance, inferInstance, inferInstance, hagree, hr, X, hX,
    ⟨2, by simp [hXL]⟩, ⟨3, by simp [hXR]⟩, ?_⟩
  rw [properAmalgam_indep_iff_of_rank_two hagree hr _ hX, hX₁, hX₂, hXL, hXR]
  have h0not₁ : (0 : Fin 4) ∉ M₁.closure {2} :=
    unifOn_two_notMem_closure_singleton (by simp [E₁]) (by simp [E₁]) (by decide)
  have h0not₂ : (0 : Fin 4) ∉ M₂.closure {3} :=
    unifOn_two_notMem_closure_singleton (by simp [E₂]) (by simp [E₂]) (by decide)
  refine ⟨unifOn_indep_iff.mpr ⟨by simp [E₁], by simp⟩,
    unifOn_indep_iff.mpr ⟨by simp [E₂], by simp⟩,
    fun hcl ↦ (h0not₁ (hcl (by simp [hT]))).elim,
    fun hcl ↦ (h0not₂ (hcl (by simp [hT]))).elim, fun y hy hy₁ ↦ ?_⟩
  rw [hT] at hy
  rcases hy with rfl | rfl
  · exact (h0not₁ hy₁).elim
  · exact (unifOn_two_notMem_closure_singleton (E := E₁)
      (by simp [E₁]) (by simp [E₁]) (by decide) hy₁).elim

/-- `[Nontrivial]` separating witness for obstruction (i) alone (`left_span`): `M₁ = U_{2,4}` on
`{0, 1, 2, 4}` and `M₂ = U_{2,3}` on `{0, 1, 3}` in `Fin 5` agree on `ℓ = {0, 1}`, and
`X = {2, 3, 4}` is left- and right-independent, satisfies obstruction (i), fails obstructions
(ii) and (iii), and is dependent in the proper amalgam. -/
theorem exists_properAmalgam_rank_two_dep_left_span :
    ∃ (M₁ M₂ : Matroid (Fin 5)) (_ : M₁.Finite) (_ : M₂.Finite)
      (_ : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple)
      (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
      (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
      (X : Set (Fin 5)),
      X ⊆ M₁.E ∪ M₂.E ∧ M₁.Indep (X ∩ M₁.E) ∧ M₂.Indep (X ∩ M₂.E) ∧
      (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∧
      ¬ (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) ∧
      ¬ (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) ∧
      (properAmalgam M₁ M₂ hagree (isModularMatroid_restrict_of_rk_eq_two hr)).Dep X := by
  let E₁ : Set (Fin 5) := {0, 1, 2, 4}; let E₂ : Set (Fin 5) := {0, 1, 3}
  let M₁ : Matroid (Fin 5) := unifOn E₁ 2; let M₂ : Matroid (Fin 5) := unifOn E₂ 2
  let X : Set (Fin 5) := {2, 3, 4}
  have _ : M₁.Simple := unifOn_two_simple E₁
  have _ : M₂.Simple := unifOn_two_simple E₂
  have hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) := unifOn_two_agree E₁ E₂
  have hT : M₁.E ∩ M₂.E = ({0, 1} : Set (Fin 5)) := by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂]
  have hr : M₁.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [hT]; exact rk_pair_of_ne (by simp [M₁, E₁]) (by simp [M₁, E₁]) (by decide)
  have hX : X ⊆ M₁.E ∪ M₂.E := by intro x hx; fin_cases x <;> simp_all [M₁, M₂, E₁, E₂, X]
  have hX₁ : X ∩ M₁.E = ({2, 4} : Set (Fin 5)) := by ext x; fin_cases x <;> simp [M₁, E₁, X]
  have hX₂ : X ∩ M₂.E = ({3} : Set (Fin 5)) := by ext x; fin_cases x <;> simp [M₂, E₂, X]
  have hXR : X \ M₁.E = ({3} : Set (Fin 5)) := by ext x; fin_cases x <;> simp [M₁, E₁, X]
  have hI₁ : M₁.Indep (X ∩ M₁.E) := by
    rw [hX₁]; exact M₁.pair_indep (by simp [M₁, E₁]) (by simp [M₁, E₁])
  have hI₂ : M₂.Indep (X ∩ M₂.E) := by
    rw [hX₂]; exact (M₂.isNonloop_of_loopless (by simp [M₂, E₂])).indep
  have hrank₁ : M₁.rank = 2 := le_antisymm
    (by rw [← rk_ground]; change (unifOn E₁ 2).rk E₁ ≤ 2
        rw [unifOn_rk_eq (toFinite E₁)]; exact min_le_right _ _)
    (by rw [← hr]; exact M₁.rk_le_rank _)
  have hcond1 : M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
      M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2 := by
    refine ⟨?_, ?_⟩
    · rw [hX₁, closure_eq_ground_of_pair_of_rank_two hrank₁
        (by simp [M₁, E₁]) (by simp [M₁, E₁]) (by decide)]
      exact inter_subset_left
    · have hr3 : M₂.rk (X \ M₁.E) = 1 := by
        rw [hXR, (M₂.isNonloop_of_loopless (by simp [M₂, E₂])).indep.rk_eq_ncard, ncard_singleton]
      have hle : M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) ≤ 2 := by
        rw [unifOn_rk_eq (toFinite E₂)]; exact min_le_right _ _
      omega
  have hnot2 : ¬ (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
      M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) := by
    rintro ⟨hcl, _⟩
    rw [hX₂] at hcl
    exact unifOn_two_notMem_closure_singleton (E := E₂) (by simp [E₂]) (by simp [E₂])
      (by decide : (0 : Fin 5) ≠ 3) (hcl (by simp [hT]))
  have hnot3 : ¬ (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) := by
    rintro ⟨y, hyT, _, hy₂⟩
    rw [hT] at hyT; rw [hXR] at hy₂
    rcases hyT with rfl | rfl
    · exact unifOn_two_notMem_closure_singleton (E := E₂) (by simp [E₂]) (by simp [E₂])
        (by decide : (0 : Fin 5) ≠ 3) hy₂
    · exact unifOn_two_notMem_closure_singleton (E := E₂) (by simp [E₂]) (by simp [E₂])
        (by decide : (1 : Fin 5) ≠ 3) hy₂
  exact ⟨M₁, M₂, inferInstance, inferInstance, inferInstance, hagree, hr, X, hX, hI₁, hI₂,
    hcond1, hnot2, hnot3,
    (properAmalgam_dep_iff_of_indep hagree hr _ hX hI₁ hI₂).mpr (Or.inl hcond1)⟩

/-- `[Nontrivial]` separating witness for obstruction (ii) alone (`right_span`), obtained by
swapping the two matroids in `exists_properAmalgam_rank_two_dep_left_span`. -/
theorem exists_properAmalgam_rank_two_dep_right_span :
    ∃ (M₁ M₂ : Matroid (Fin 5)) (_ : M₁.Finite) (_ : M₂.Finite)
      (_ : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple)
      (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
      (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
      (X : Set (Fin 5)),
      X ⊆ M₁.E ∪ M₂.E ∧ M₁.Indep (X ∩ M₁.E) ∧ M₂.Indep (X ∩ M₂.E) ∧
      ¬ (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∧
      (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) ∧
      ¬ (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) ∧
      (properAmalgam M₁ M₂ hagree (isModularMatroid_restrict_of_rk_eq_two hr)).Dep X := by
  obtain ⟨M₁, M₂, _, _, _, hagree, hr, X, hX, hI₁, hI₂, hcond1, hnot2, hnot3, _⟩ :=
    exists_properAmalgam_rank_two_dep_left_span
  have hagree' : M₂ ↾ (M₂.E ∩ M₁.E) = M₁ ↾ (M₂.E ∩ M₁.E) := by
    rw [inter_comm]; exact hagree.symm
  have hsimp' : (M₂ ↾ (M₂.E ∩ M₁.E)).Simple := by
    rw [inter_comm, ← hagree]; exact inferInstance
  have hr' : M₂.rk (M₂.E ∩ M₁.E) = 2 := by
    rw [inter_comm, ← restrict_rk_eq M₂ Subset.rfl, ← hagree, restrict_rk_eq M₁ Subset.rfl, hr]
  have hX' : X ⊆ M₂.E ∪ M₁.E := union_comm M₁.E M₂.E ▸ hX
  have hcond2' : M₂.E ∩ M₁.E ⊆ M₁.closure (X ∩ M₁.E) ∧
      M₂.rk ((X \ M₁.E) ∪ (M₂.E ∩ M₁.E)) < M₂.rk (X \ M₁.E) + 2 := by
    rwa [inter_comm]
  refine ⟨M₂, M₁, inferInstance, inferInstance, hsimp', hagree', hr', X, hX', hI₂, hI₁,
    by rwa [inter_comm], hcond2', ?_,
    (properAmalgam_dep_iff_of_indep hagree' hr' _ hX' hI₂ hI₁).mpr (Or.inr (Or.inl hcond2'))⟩
  rintro ⟨y, hy, hy₂, hy₁⟩
  exact hnot3 ⟨y, inter_comm M₂.E M₁.E ▸ hy, hy₁, hy₂⟩

/-- `[Nontrivial]` separating witness for obstruction (iii) alone (`shared_point`):
`M₁ = U_{2,3}({0, 2, 3}) ⊕ U_{1,1}({1})` and `M₂ = U_{2,3}({0, 4, 5}) ⊕ U_{1,1}({1})` in `Fin 6`
agree on `ℓ = {0, 1}` (free of rank `2`), and `X = {2, 3, 4, 5}` is left- and right-independent,
fails obstructions (i) and (ii), satisfies obstruction (iii) at `y = 0`, and is dependent in the
proper amalgam. -/
theorem exists_properAmalgam_rank_two_dep_shared_point :
    ∃ (M₁ M₂ : Matroid (Fin 6)) (_ : M₁.Finite) (_ : M₂.Finite)
      (_ : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple)
      (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
      (hr : M₁.rk (M₁.E ∩ M₂.E) = 2)
      (X : Set (Fin 6)),
      X ⊆ M₁.E ∪ M₂.E ∧ M₁.Indep (X ∩ M₁.E) ∧ M₂.Indep (X ∩ M₂.E) ∧
      ¬ (M₁.E ∩ M₂.E ⊆ M₁.closure (X ∩ M₁.E) ∧
        M₂.rk ((X \ M₁.E) ∪ (M₁.E ∩ M₂.E)) < M₂.rk (X \ M₁.E) + 2) ∧
      ¬ (M₁.E ∩ M₂.E ⊆ M₂.closure (X ∩ M₂.E) ∧
        M₁.rk ((X \ M₂.E) ∪ (M₁.E ∩ M₂.E)) < M₁.rk (X \ M₂.E) + 2) ∧
      (∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E)) ∧
      (properAmalgam M₁ M₂ hagree (isModularMatroid_restrict_of_rk_eq_two hr)).Dep X := by
  let A₁ : Set (Fin 6) := {0, 2, 3}; let A₂ : Set (Fin 6) := {0, 4, 5}; let B : Set (Fin 6) := {1}
  have hdj₁ : Disjoint (unifOn A₁ 2).E (freeOn B).E := by
    rw [disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp_all [A₁, B]
  have hdj₂ : Disjoint (unifOn A₂ 2).E (freeOn B).E := by
    rw [disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp_all [A₂, B]
  let M₁ : Matroid (Fin 6) := (unifOn A₁ 2).disjointSum (freeOn B) hdj₁
  let M₂ : Matroid (Fin 6) := (unifOn A₂ 2).disjointSum (freeOn B) hdj₂
  let X : Set (Fin 6) := {2, 3, 4, 5}
  have hT : M₁.E ∩ M₂.E = ({0, 1} : Set (Fin 6)) := by
    ext x; fin_cases x <;> simp [M₁, M₂, A₁, A₂, B]
  have hfree₁ : M₁ ↾ (M₁.E ∩ M₂.E) = freeOn (M₁.E ∩ M₂.E) := by
    refine ext_indep rfl fun I hI ↦ ?_
    rw [restrict_ground_eq] at hI
    rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hI, iff_true_intro hI, iff_true]
    refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
      freeOn_indep_iff.mpr inter_subset_right,
      by rw [← disjointSum_ground_eq (h := hdj₁)]; exact hI.trans inter_subset_left⟩
    have hsub : I ∩ A₁ ⊆ ({0} : Set (Fin 6)) := fun x ⟨hxI, hxA⟩ ↦ by
      have hxT := hT ▸ hI hxI; fin_cases x <;> simp_all [A₁]
    exact (encard_le_encard hsub).trans (by simp)
  have hfree₂ : M₂ ↾ (M₁.E ∩ M₂.E) = freeOn (M₁.E ∩ M₂.E) := by
    refine ext_indep rfl fun I hI ↦ ?_
    rw [restrict_ground_eq] at hI
    rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hI, iff_true_intro hI, iff_true]
    refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
      freeOn_indep_iff.mpr inter_subset_right,
      by rw [← disjointSum_ground_eq (h := hdj₂)]; exact hI.trans inter_subset_right⟩
    have hsub : I ∩ A₂ ⊆ ({0} : Set (Fin 6)) := fun x ⟨hxI, hxA⟩ ↦ by
      have hxT := hT ▸ hI hxI; fin_cases x <;> simp_all [A₂]
    exact (encard_le_encard hsub).trans (by simp)
  have hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) := hfree₁.trans hfree₂.symm
  have hsimp : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple := by rw [hfree₁]; infer_instance
  have hr : M₁.rk (M₁.E ∩ M₂.E) = 2 := by
    rw [← restrict_rk_eq M₁ Subset.rfl, hfree₁, (freeOn_indep_iff.mpr Subset.rfl).rk_eq_ncard, hT,
      ncard_pair (by decide : (0 : Fin 6) ≠ 1)]
  have hX : X ⊆ M₁.E ∪ M₂.E := by intro x hx; fin_cases x <;> simp_all [M₁, M₂, A₁, A₂, B, X]
  have hX₁ : X ∩ M₁.E = ({2, 3} : Set (Fin 6)) := by ext x; fin_cases x <;> simp [M₁, A₁, B, X]
  have hX₂ : X ∩ M₂.E = ({4, 5} : Set (Fin 6)) := by ext x; fin_cases x <;> simp [M₂, A₂, B, X]
  have hXL : X \ M₂.E = ({2, 3} : Set (Fin 6)) := by ext x; fin_cases x <;> simp [M₂, A₂, B, X]
  have hXR : X \ M₁.E = ({4, 5} : Set (Fin 6)) := by ext x; fin_cases x <;> simp [M₁, A₁, B, X]
  have hI₁ : M₁.Indep (X ∩ M₁.E) := by
    rw [hX₁]
    refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
      freeOn_indep_iff.mpr inter_subset_right, fun x hx ↦ by fin_cases x <;> simp_all [A₁, B]⟩
    exact (encard_le_encard inter_subset_left).trans
      (by rw [encard_pair (by decide : (2 : Fin 6) ≠ 3)]; exact le_rfl)
  have hI₂ : M₂.Indep (X ∩ M₂.E) := by
    rw [hX₂]
    refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
      freeOn_indep_iff.mpr inter_subset_right, fun x hx ↦ by fin_cases x <;> simp_all [A₂, B]⟩
    exact (encard_le_encard inter_subset_left).trans
      (by rw [encard_pair (by decide : (4 : Fin 6) ≠ 5)]; exact le_rfl)
  have h0cl₁ : (0 : Fin 6) ∈ M₁.closure (X \ M₂.E) := by
    rw [hXL]
    have hI : M₁.Indep ({2, 3} : Set (Fin 6)) := hX₁ ▸ hI₁
    by_contra hnot
    have hins : M₁.Indep (insert (0 : Fin 6) {2, 3}) :=
      (hI.insert_indep_iff_of_notMem (by simp)).mpr ⟨by simp [M₁, A₁, B], hnot⟩
    have hcard := (unifOn_indep_iff.mp (disjointSum_indep_iff.mp hins).1).2
    have heq : insert (0 : Fin 6) {2, 3} ∩ (unifOn A₁ 2).E = A₁ := by
      ext x; fin_cases x <;> simp [A₁]
    rw [heq, ← (toFinite A₁).cast_ncard_eq,
      ncard_insert_of_notMem (by simp : (0 : Fin 6) ∉ ({2, 3} : Set (Fin 6))) (toFinite _),
      ncard_pair (by decide : (2 : Fin 6) ≠ 3)] at hcard
    exact absurd hcard (by decide)
  have h0cl₂ : (0 : Fin 6) ∈ M₂.closure (X \ M₁.E) := by
    rw [hXR]
    have hI : M₂.Indep ({4, 5} : Set (Fin 6)) := hX₂ ▸ hI₂
    by_contra hnot
    have hins : M₂.Indep (insert (0 : Fin 6) {4, 5}) :=
      (hI.insert_indep_iff_of_notMem (by simp)).mpr ⟨by simp [M₂, A₂, B], hnot⟩
    have hcard := (unifOn_indep_iff.mp (disjointSum_indep_iff.mp hins).1).2
    have heq : insert (0 : Fin 6) {4, 5} ∩ (unifOn A₂ 2).E = A₂ := by
      ext x; fin_cases x <;> simp [A₂]
    rw [heq, ← (toFinite A₂).cast_ncard_eq,
      ncard_insert_of_notMem (by simp : (0 : Fin 6) ∉ ({4, 5} : Set (Fin 6))) (toFinite _),
      ncard_pair (by decide : (4 : Fin 6) ≠ 5)] at hcard
    exact absurd hcard (by decide)
  have h1not₁ : (1 : Fin 6) ∉ M₁.closure (X ∩ M₁.E) := by
    rw [hX₁]
    have hI : M₁.Indep ({2, 3} : Set (Fin 6)) := hX₁ ▸ hI₁
    have hins : M₁.Indep (insert (1 : Fin 6) {2, 3}) := by
      refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
        freeOn_indep_iff.mpr inter_subset_right, fun x hx ↦ by fin_cases x <;> simp_all [A₁, B]⟩
      have heq : insert (1 : Fin 6) {2, 3} ∩ (unifOn A₁ 2).E = {2, 3} := by
        ext x; fin_cases x <;> simp [A₁]
      rw [heq, encard_pair (by decide : (2 : Fin 6) ≠ 3)]; exact le_rfl
    exact ((hI.insert_indep_iff_of_notMem (by simp)).mp hins).2
  have h1not₂ : (1 : Fin 6) ∉ M₂.closure (X ∩ M₂.E) := by
    rw [hX₂]
    have hI : M₂.Indep ({4, 5} : Set (Fin 6)) := hX₂ ▸ hI₂
    have hins : M₂.Indep (insert (1 : Fin 6) {4, 5}) := by
      refine disjointSum_indep_iff.mpr ⟨unifOn_indep_iff.mpr ⟨inter_subset_right, ?_⟩,
        freeOn_indep_iff.mpr inter_subset_right, fun x hx ↦ by fin_cases x <;> simp_all [A₂, B]⟩
      have heq : insert (1 : Fin 6) {4, 5} ∩ (unifOn A₂ 2).E = {4, 5} := by
        ext x; fin_cases x <;> simp [A₂]
      rw [heq, encard_pair (by decide : (4 : Fin 6) ≠ 5)]; exact le_rfl
    exact ((hI.insert_indep_iff_of_notMem (by simp)).mp hins).2
  have hcond3 : ∃ y ∈ M₁.E ∩ M₂.E, y ∈ M₁.closure (X \ M₂.E) ∧ y ∈ M₂.closure (X \ M₁.E) :=
    ⟨0, by simp [hT], h0cl₁, h0cl₂⟩
  exact ⟨M₁, M₂, inferInstance, inferInstance, hsimp, hagree, hr, X, hX, hI₁, hI₂,
    fun h ↦ h1not₁ (h.1 (by simp [hT])), fun h ↦ h1not₂ (h.1 (by simp [hT])), hcond3,
    (properAmalgam_dep_iff_of_indep hagree hr _ hX hI₁ hI₂).mpr (Or.inr (Or.inr hcond3))⟩

end Witnesses

end Matroid
