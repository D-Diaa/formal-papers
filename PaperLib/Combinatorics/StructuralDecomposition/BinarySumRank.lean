/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BinaryCycle
public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import PaperLib.Combinatorics.Matroid.Flat

/-!
# Cycle Operations, Binary Chordal Circuits, and Sum Rank Identities

This module develops structural properties of matroid cycles (disjoint unions, restrictions,
deletions, isomorphisms, and sharpness witnesses), the binary chordal circuit theorem for non-loop
elements in the closure of a circuit, coindependent-deletion rank invariance, and exact restriction
and rank identities for valid binary `2`-sums and `3`-sums.

## Main declarations

- Cycle structure, minors, and witnesses: `Matroid.IsCycle.exists_isCircuit_subset`,
  `Matroid.IsCycle.dep`, `Matroid.IsCycle.exists_isCircuit_subset_mem`,
  `Matroid.IsCycle.isCyclic`, `Matroid.IsCycle.sUnion`, `Matroid.IsCycle.union`,
  `Matroid.restrict_isCycle_iff`, `Matroid.delete_isCycle_iff`,
  `Matroid.mapEquiv_isCycle_iff`, `Matroid.Iso.isCycle_image_iff`,
  `Matroid.exists_not_isCycle_isCyclic`, `Matroid.exists_isCycle_not_isCircuit`.
- Binary chordal circuits: `Matroid.IsBinary.exists_two_chordal_isCircuit_of_mem_closure`,
  `Matroid.exists_isBinary_isCircuit_mem_closure_isLoop_unique_chordal`.
- Coindependent deletion and sum rank formulas: `Matroid.Coindep.delete_eRank_eq`,
  `Matroid.Coindep.delete_rank_eq`, `Matroid.IsBinaryTwoSum.symm`,
  `Matroid.IsBinaryTwoSum.restrict_left_eq_delete`,
  `Matroid.IsBinaryTwoSum.restrict_right_eq_delete`, `Matroid.IsBinaryTwoSum.rank_add_one`,
  `Matroid.IsBinaryThreeSum.symm`, `Matroid.IsBinaryThreeSum.mem_ground_left`,
  `Matroid.IsBinaryThreeSum.mem_ground_right`,
  `Matroid.IsBinaryThreeSum.restrict_left_eq_delete`,
  `Matroid.IsBinaryThreeSum.restrict_right_eq_delete`,
  `Matroid.IsBinaryThreeSum.rank_add_two`.
-/

public section

open Set Function Submodule
open scoped symmDiff

namespace Matroid

/-! ### 1. Structural Properties, Minors, and Witnesses for Cycles -/

section CycleStructure

variable {α : Type*}

/-- Every nonempty cycle of a matroid contains at least one circuit. -/
theorem IsCycle.exists_isCircuit_subset {M : Matroid α} {S : Set α} (h : M.IsCycle S)
    (hne : S.Nonempty) : ∃ C, M.IsCircuit C ∧ C ⊆ S := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨𝒞, -, h𝒞, rfl⟩ := isCycle_iff.mp h
  obtain ⟨C, hC, _⟩ := mem_sUnion.mp he
  exact ⟨C, h𝒞 C hC, subset_sUnion_of_mem hC⟩

/-- Every nonempty cycle of a matroid is dependent. -/
theorem IsCycle.dep {M : Matroid α} {S : Set α} (h : M.IsCycle S) (hne : S.Nonempty) :
    M.Dep S := by
  obtain ⟨C, hC, hCS⟩ := h.exists_isCircuit_subset hne
  exact hC.dep.superset hCS h.subset_ground

/-- Every element of a cycle belongs to a circuit contained in that cycle. -/
theorem IsCycle.exists_isCircuit_subset_mem {M : Matroid α} {S : Set α} (h : M.IsCycle S)
    {e : α} (he : e ∈ S) : ∃ C, M.IsCircuit C ∧ C ⊆ S ∧ e ∈ C := by
  obtain ⟨𝒞, -, h𝒞, rfl⟩ := isCycle_iff.mp h
  obtain ⟨C, hC, heC⟩ := mem_sUnion.mp he
  exact ⟨C, h𝒞 C hC, subset_sUnion_of_mem hC, heC⟩

/-- Every cycle of a matroid is a cyclic set (`IsCyclic`). -/
theorem IsCycle.isCyclic {M : Matroid α} {S : Set α} (h : M.IsCycle S) : M.IsCyclic S :=
  isCyclic_iff_subset_cyclicCore.mpr ⟨h.subset_ground, fun _ he ↦ by
    obtain ⟨C, hC, hCS, heC⟩ := h.exists_isCircuit_subset_mem he
    exact mem_cyclicCore_iff.mpr ⟨C, hC, hCS, heC⟩⟩

/-- Any pairwise disjoint union of cycles is again a cycle. -/
theorem IsCycle.sUnion {M : Matroid α} {𝒮 : Set (Set α)} (hdisj : 𝒮.PairwiseDisjoint id)
    (h𝒮 : ∀ X ∈ 𝒮, M.IsCycle X) : M.IsCycle (⋃₀ 𝒮) := by
  have hch : ∀ X : 𝒮, ∃ 𝒞 : Set (Set α),
      𝒞.PairwiseDisjoint id ∧ (∀ C ∈ 𝒞, M.IsCircuit C) ∧ ⋃₀ 𝒞 = X.1 :=
    fun X ↦ isCycle_iff.mp (h𝒮 X.1 X.2)
  choose 𝒞 h𝒞_disj h𝒞_circ h𝒞_eq using hch
  refine isCycle_iff.mpr ⟨⋃ X : 𝒮, 𝒞 X, ?_, ?_, ?_⟩
  · intro C₁ hC₁ C₂ hC₂ hneC
    obtain ⟨X₁, hC₁X₁⟩ := mem_iUnion.mp hC₁
    obtain ⟨X₂, hC₂X₂⟩ := mem_iUnion.mp hC₂
    by_cases hX : X₁ = X₂
    · subst hX; exact h𝒞_disj X₁ hC₁X₁ hC₂X₂ hneC
    · have hdisjX := hdisj X₁.2 X₂.2 (fun h ↦ hX (Subtype.ext h))
      have hsub₁ : C₁ ⊆ X₁.1 := (h𝒞_eq X₁) ▸ subset_sUnion_of_mem hC₁X₁
      have hsub₂ : C₂ ⊆ X₂.1 := (h𝒞_eq X₂) ▸ subset_sUnion_of_mem hC₂X₂
      exact hdisjX.mono hsub₁ hsub₂
  · intro C hC
    obtain ⟨X, hCX⟩ := mem_iUnion.mp hC
    exact h𝒞_circ X C hCX
  · ext e
    simp only [mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨C, ⟨X, hCX⟩, heC⟩
      refine ⟨X.1, X.2, ?_⟩
      rw [← h𝒞_eq X]
      exact mem_sUnion_of_mem heC hCX
    · rintro ⟨X, hX, heX⟩
      have heq : ⋃₀ 𝒞 ⟨X, hX⟩ = X := h𝒞_eq ⟨X, hX⟩
      rw [← heq] at heX
      obtain ⟨C, hCX, heC⟩ := mem_sUnion.mp heX
      exact ⟨C, ⟨⟨X, hX⟩, hCX⟩, heC⟩

/-- The union of two disjoint cycles is a cycle. -/
theorem IsCycle.union {M : Matroid α} {S₁ S₂ : Set α} (h₁ : M.IsCycle S₁) (h₂ : M.IsCycle S₂)
    (hdisj : Disjoint S₁ S₂) : M.IsCycle (S₁ ∪ S₂) := by
  rw [← sUnion_pair]
  refine IsCycle.sUnion ?_ ?_
  · intro X hX Y hY hXY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hXY rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hXY rfl).elim
  · intro X hX
    rcases hX with rfl | rfl <;> assumption

/-- Cycles in a restriction `M ↾ R` (`R ⊆ M.E`) are precisely the cycles of `M` contained in
`R`. -/
theorem restrict_isCycle_iff {M : Matroid α} {R S : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).IsCycle S ↔ M.IsCycle S ∧ S ⊆ R := by
  constructor
  · intro h
    refine ⟨isCycle_iff.mpr ?_, by simpa using h.subset_ground⟩
    obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp h
    exact ⟨𝒞, hdisj, fun C hC ↦ ((restrict_isCircuit_iff hR).mp (h𝒞 C hC)).1, rfl⟩
  · rintro ⟨h, hSR⟩
    obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp h
    refine isCycle_iff.mpr ⟨𝒞, hdisj, fun C hC ↦ ?_, rfl⟩
    exact (restrict_isCircuit_iff hR).mpr ⟨h𝒞 C hC, (subset_sUnion_of_mem hC).trans hSR⟩

/-- Cycles in a deletion `M ＼ D` are precisely the cycles of `M` disjoint from `D`. -/
theorem delete_isCycle_iff {M : Matroid α} {D S : Set α} :
    (M ＼ D).IsCycle S ↔ M.IsCycle S ∧ Disjoint S D := by
  constructor
  · intro h
    obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp h
    refine ⟨isCycle_iff.mpr ⟨𝒞, hdisj, fun C hC ↦ ?_, rfl⟩,
      disjoint_sUnion_left.mpr fun C hC ↦ (delete_isCircuit_iff.mp (h𝒞 C hC)).2⟩
    exact (delete_isCircuit_iff.mp (h𝒞 C hC)).1
  · rintro ⟨h, hSD⟩
    obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp h
    refine isCycle_iff.mpr ⟨𝒞, hdisj, fun C hC ↦ ?_, rfl⟩
    exact delete_isCircuit_iff.mpr ⟨h𝒞 C hC, hSD.mono_left (subset_sUnion_of_mem hC)⟩

private lemma mapEquiv_isCircuit_iff {β : Type*} {M : Matroid α} {f : α ≃ β} {C : Set β} :
    (M.mapEquiv f).IsCircuit C ↔ M.IsCircuit (f.symm '' C) := by
  rw [isCircuit_iff, isCircuit_iff, mapEquiv_dep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h D hD hDC ↦ ?_, fun h D hD hDC ↦ ?_⟩
  · have hD' := h (mapEquiv_dep_iff.mpr (by rwa [f.symm_image_image])) fun x hx ↦ by
      obtain ⟨y, hyD, rfl⟩ := hx
      obtain ⟨z, hzC, hzy⟩ := hDC hyD
      rwa [← hzy, f.apply_symm_apply]
    have h1 := congr_arg (f.symm '' ·) hD'
    simpa [f.symm_image_image] using h1
  · have hD' := h (mapEquiv_dep_iff.mp hD) (image_mono hDC)
    have h1 := congr_arg (f '' ·) hD'
    simpa [f.image_symm_image] using h1

/-- Equivalence pushforward `M.mapEquiv f` preserves cycles via `f.symm '' S`. -/
theorem mapEquiv_isCycle_iff {β : Type*} {M : Matroid α} {f : α ≃ β} {S : Set β} :
    (M.mapEquiv f).IsCycle S ↔ M.IsCycle (f.symm '' S) := by
  constructor
  · intro h
    obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp h
    refine isCycle_iff.mpr ⟨(fun C ↦ f.symm '' C) '' 𝒞, ?_, ?_, (Set.image_sUnion).symm⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
      have hne' : C₁ ≠ C₂ := fun hEq ↦ hne (congr_arg (f.symm '' ·) hEq)
      exact disjoint_left.mpr fun _ ⟨x, hx₁, hx⟩ ⟨y, hy₂, hy⟩ ↦
        (hdisj hC₁ hC₂ hne').notMem_of_mem_left hx₁
          ((f.symm.injective (hx.trans hy.symm)) ▸ hy₂)
    · rintro _ ⟨C, hC, rfl⟩
      exact mapEquiv_isCircuit_iff.mp (h𝒞 C hC)
  · intro h
    obtain ⟨𝒞, hdisj, h𝒞, hEq⟩ := isCycle_iff.mp h
    refine isCycle_iff.mpr ⟨(fun C ↦ f '' C) '' 𝒞, ?_, ?_, ?_⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
      have hne' : C₁ ≠ C₂ := fun hEq' ↦ hne (congr_arg (f '' ·) hEq')
      exact disjoint_left.mpr fun _ ⟨x, hx₁, hx⟩ ⟨y, hy₂, hy⟩ ↦
        (hdisj hC₁ hC₂ hne').notMem_of_mem_left hx₁
          ((f.injective (hx.trans hy.symm)) ▸ hy₂)
    · rintro _ ⟨C, hC, rfl⟩
      exact mapEquiv_isCircuit_iff.mpr (by simpa [f.symm_image_image] using h𝒞 C hC)
    · rw [← Set.image_sUnion, hEq, f.image_symm_image]

private lemma iso_image_sUnion {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (𝒞 : Set (Set α)) : e.image (⋃₀ 𝒞) = ⋃₀ (e.image '' 𝒞) := by
  ext y
  simp only [Iso.image_def, mem_image, mem_preimage, mem_sUnion]
  constructor
  · rintro ⟨b, ⟨a, ⟨C, hC, haC⟩, hab⟩, rfl⟩
    exact ⟨e.image C, ⟨C, hC, rfl⟩, b, ⟨a, haC, hab⟩, rfl⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, b, ⟨a, haC, hab⟩, rfl⟩
    exact ⟨b, ⟨a, ⟨C, hC, haC⟩, hab⟩, rfl⟩

private lemma Iso.isCycle_image {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    {S : Set α} (hS : S ⊆ M.E) (hM : M.IsCycle S) : N.IsCycle (e.image S) := by
  obtain ⟨𝒞, hdisj, h𝒞, rfl⟩ := isCycle_iff.mp hM
  refine isCycle_iff.mpr ⟨e.image '' 𝒞, ?_, ?_, (iso_image_sUnion e 𝒞).symm⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hneC
    have hne' : C₁ ≠ C₂ := fun hEq ↦ hneC (congr_arg e.image hEq)
    change Disjoint (e.image C₁) (e.image C₂)
    have hcap : C₁ ∩ C₂ = ∅ := (hdisj hC₁ hC₂ hne').inter_eq
    rw [disjoint_iff_inter_eq_empty, ← e.image_inter, hcap, e.image_empty]
  · rintro _ ⟨C, hC, rfl⟩
    exact (e.isCircuit_image_iff ((subset_sUnion_of_mem hC).trans hS)).mpr (h𝒞 C hC)

/-- Bundled matroid isomorphisms preserve cycles on subsets of the ground set. -/
theorem Iso.isCycle_image_iff {β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {S : Set α} (hS : S ⊆ M.E) :
    N.IsCycle (e.image S) ↔ M.IsCycle S :=
  ⟨fun hN ↦ by
    have hM := e.symm.isCycle_image (e.image_subset_ground S) hN
    rwa [e.symm_image_image hS] at hM, e.isCycle_image hS⟩

/-- Sharpness witness: in `unif 2 4` on `Fin 4`, the ground set `Set.univ` is cyclic (every
element lies in a `3`-circuit) yet is not a cycle (no disjoint union of `3`-subsets has
cardinality `4`). -/
theorem exists_not_isCycle_isCyclic :
    ∃ (M : Matroid (Fin 4)) (S : Set (Fin 4)), M.IsCyclic S ∧ ¬ M.IsCycle S := by
  refine ⟨unif 2 4, Set.univ, ?_, ?_⟩
  · have hC₀ : (unif 2 4).IsCircuit ({0, 1, 2} : Set (Fin 4)) := by
      refine unif_isCircuit_iff.mpr ?_
      rw [show ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.encard_coe_eq_coe_finsetCard]
      decide
    have hC₁ : (unif 2 4).IsCircuit ({1, 2, 3} : Set (Fin 4)) := by
      refine unif_isCircuit_iff.mpr ?_
      rw [show ({1, 2, 3} : Set (Fin 4)) = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.encard_coe_eq_coe_finsetCard]
      decide
    refine isCyclic_iff_subset_cyclicCore.mpr ⟨subset_univ _, fun e _ ↦ ?_⟩
    fin_cases e
    · exact mem_cyclicCore_iff.mpr ⟨{0, 1, 2}, hC₀, subset_univ _, by simp⟩
    · exact mem_cyclicCore_iff.mpr ⟨{0, 1, 2}, hC₀, subset_univ _, by simp⟩
    · exact mem_cyclicCore_iff.mpr ⟨{0, 1, 2}, hC₀, subset_univ _, by simp⟩
    · exact mem_cyclicCore_iff.mpr ⟨{1, 2, 3}, hC₁, subset_univ _, by simp⟩
  · intro hcyc
    obtain ⟨𝒞, hdisj, h𝒞, hU⟩ := isCycle_iff.mp hcyc
    have hmem0 : (0 : Fin 4) ∈ ⋃₀ 𝒞 := hU ▸ mem_univ (0 : Fin 4)
    obtain ⟨C₀, hC₀, _⟩ := mem_sUnion.mp hmem0
    have hcard : ∀ C ∈ 𝒞, C.ncard = 3 := fun C hC ↦ by
      have henc : C.encard = 3 := unif_isCircuit_iff.mp (h𝒞 C hC)
      rw [← (Set.toFinite C).cast_ncard_eq] at henc
      exact Nat.cast_injective henc
    have hne_univ : C₀ ≠ Set.univ := fun hEq ↦ by
      have h3 := hcard C₀ hC₀
      rw [hEq, ncard_univ, Nat.card_fin] at h3
      omega
    obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ C₀ := by
      by_contra hall
      push Not at hall
      exact hne_univ (eq_univ_iff_forall.mpr hall)
    have hmemx : x ∈ ⋃₀ 𝒞 := hU ▸ mem_univ x
    obtain ⟨C₁, hC₁, hxC₁⟩ := mem_sUnion.mp hmemx
    have hne : C₀ ≠ C₁ := fun hEq ↦ hx (hEq ▸ hxC₁)
    have hcap : Disjoint C₀ C₁ := hdisj hC₀ hC₁ hne
    have hsum : (C₀ ∪ C₁).ncard = 6 := by
      rw [ncard_union_eq hcap (Set.toFinite C₀) (Set.toFinite C₁), hcard C₀ hC₀, hcard C₁ hC₁]
    have hle : (C₀ ∪ C₁).ncard ≤ 4 := by
      have h := ncard_le_ncard (subset_univ (C₀ ∪ C₁)) finite_univ
      rwa [ncard_univ, Nat.card_fin] at h
    omega

/-- Sharpness witness: on `Fin 4`, the disjoint union of two parallel pairs is a cycle that is
not a circuit. -/
theorem exists_isCycle_not_isCircuit :
    ∃ (M : Matroid (Fin 4)) (S : Set (Fin 4)), M.IsCycle S ∧ ¬ M.IsCircuit S := by
  let E₁ : Set (Fin 4) := {0, 1}
  let E₂ : Set (Fin 4) := {2, 3}
  have hdisj : Disjoint E₁ E₂ := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    fin_cases x <;> simp [E₁, E₂] at hx₁ hx₂
  have hdisj' : Disjoint (unifOn E₁ 1).E (unifOn E₂ 1).E := by
    rw [unifOn_ground, unifOn_ground]
    exact hdisj
  let M : Matroid (Fin 4) := (unifOn E₁ 1).disjointSum (unifOn E₂ 1) hdisj'
  have hmk : ∀ (A B : Set (Fin 4)) (hd : Disjoint (unifOn A 1).E (unifOn B 1).E),
      A.encard = 2 → ((unifOn A 1).disjointSum (unifOn B 1) hd).IsCircuit A := by
    intro A B hd hA
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, disjointSum_ground_eq,
      unifOn_ground, unifOn_ground]
    refine ⟨⟨fun hI ↦ ?_, subset_union_left⟩, fun e he ↦ ?_⟩
    · rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_ground, inter_self, hA] at hI
      exact absurd hI.1.2 (by norm_num)
    · rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff,
        unifOn_indep_iff]
      have hdisjAB : Disjoint A B := by simpa only [unifOn_ground] using hd
      have hle : (A \ {e}).encard ≤ 1 := by
        have h1 := encard_sdiff_singleton_add_one he
        rw [hA] at h1
        cases hx : (A \ {e}).encard with
        | top => simp [hx] at h1
        | coe m => rw [hx] at h1; norm_cast at h1 ⊢; omega
      refine ⟨⟨inter_subset_right, (encard_mono inter_subset_left).trans hle⟩,
        ⟨inter_subset_right, ?_⟩, sdiff_subset.trans subset_union_left⟩
      rw [disjoint_iff_inter_eq_empty.mp (hdisjAB.mono_left sdiff_subset)]
      simp
  have hC₁ : M.IsCircuit E₁ := hmk E₁ E₂ hdisj' (encard_pair (by decide))
  have hC₂ : M.IsCircuit E₂ := by
    dsimp only [M]
    rw [disjointSum_comm]
    exact hmk E₂ E₁ hdisj'.symm (encard_pair (by decide))
  have hU : E₁ ∪ E₂ = Set.univ := by
    ext x
    fin_cases x <;> simp [E₁, E₂]
  refine ⟨M, Set.univ, hU ▸ hC₁.isCycle.union hC₂.isCycle hdisj, fun hcirc ↦ ?_⟩
  have hss : E₁ ⊂ Set.univ := ssubset_univ_iff.mpr fun hEq ↦ by
    have : (2 : Fin 4) ∈ E₁ := hEq.symm ▸ mem_univ 2
    simp [E₁] at this
  exact hC₁.not_indep (hcirc.ssubset_indep hss)

end CycleStructure

/-! ### 2. Binary Chordal Circuit Theorem -/

section BinaryChordalCircuits

variable {α : Type*}

/-- **Binary Chordal Circuit Theorem**: in a finite binary matroid `M`, if `C` is a circuit and
`e ∈ M.closure C \ C` is not a loop, then `insert e C` contains exactly two circuits `D₁ ≠ D₂`
containing `e`, satisfying `D₁ ∩ D₂ = {e}`, `D₁ ∪ D₂ = insert e C`, and
`|D₁| + |D₂| = |C| + 2`. -/
theorem IsBinary.exists_two_chordal_isCircuit_of_mem_closure {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {C : Set α} {e : α} (hC : M.IsCircuit C)
    (he : e ∈ M.closure C \ C) (hnl : ¬ M.IsLoop e) :
    ∃ D₁ D₂ : Set α, M.IsCircuit D₁ ∧ M.IsCircuit D₂ ∧ D₁ ≠ D₂ ∧
      D₁ ⊆ insert e C ∧ D₂ ⊆ insert e C ∧ e ∈ D₁ ∧ e ∈ D₂ ∧
      D₁ ∩ D₂ = {e} ∧ D₁ ∪ D₂ = insert e C ∧
      D₁.ncard + D₂.ncard = C.ncard + 2 ∧
      ∀ D, M.IsCircuit D → D ⊆ insert e C → e ∈ D → D = D₁ ∨ D = D₂ := by
  obtain ⟨c, hcC⟩ := hC.nonempty
  have hI : M.Indep (C \ {c}) := hC.sdiff_singleton_indep hcC
  have heI : e ∉ C \ {c} := fun h ↦ he.2 h.1
  have heclI : e ∈ M.closure (C \ {c}) := by
    rw [hC.closure_sdiff_singleton_eq]
    exact he.1
  let D₁ : Set α := M.fundCircuit e (C \ {c})
  have hD₁ : M.IsCircuit D₁ := hI.fundCircuit_isCircuit heclI heI
  have hD₁_sub : D₁ ⊆ insert e C :=
    (M.fundCircuit_subset_insert e (C \ {c})).trans (insert_subset_insert sdiff_subset)
  have heD₁ : e ∈ D₁ := M.mem_fundCircuit e (C \ {c})
  have hcD₁ : c ∉ D₁ := fun hc ↦ by
    rcases M.fundCircuit_subset_insert e (C \ {c}) hc with rfl | hcI
    · exact he.2 hcC
    · exact hcI.2 rfl
  let D₂ : Set α := D₁ ∆ C
  have hD₂_sub : D₂ ⊆ insert e C := fun x hx ↦ by
    rcases Set.mem_symmDiff.mp hx with ⟨hx₁, _⟩ | ⟨hxC, _⟩
    · exact hD₁_sub hx₁
    · exact mem_insert_of_mem e hxC
  have heD₂ : e ∈ D₂ := Set.mem_symmDiff.mpr (Or.inl ⟨heD₁, he.2⟩)
  have hD₁_ne_D₂ : D₁ ≠ D₂ := fun hEq ↦ hcD₁ (hEq ▸ Set.mem_symmDiff.mpr (Or.inr ⟨hcC, hcD₁⟩))
  have hD₂_cyc : M.IsCycle D₂ := hD₁.isCycle.symmDiff hC.isCycle hbin
  have hC_not_sub_D₂ : ¬ C ⊆ D₂ := fun hCD₂ ↦ by
    have hD₁_sub_e : D₁ ⊆ {e} := fun x hxD₁ ↦ by
      by_contra hxe
      rcases hD₁_sub hxD₁ with rfl | hxC
      · exact hxe rfl
      · exact (Set.mem_symmDiff.mp (hCD₂ hxC)).elim (fun h ↦ h.2 hxC) (fun h ↦ h.2 hxD₁)
    have hD₁_eq : D₁ = {e} := Subset.antisymm hD₁_sub_e (singleton_subset_iff.mpr heD₁)
    exact hnl (singleton_dep.mp (hD₁_eq ▸ hD₁.dep))
  have hK_eq_D₂ : ∀ K, M.IsCircuit K → K ⊆ D₂ → K = D₂ := fun K hK hKD₂ ↦ by
    by_contra hne
    by_cases heK : e ∈ K
    · have hcyc' := hD₂_cyc.symmDiff hK.isCycle hbin
      have hne' : (D₂ ∆ K).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp (Ne.symm hne))
      obtain ⟨K', hK', hK'sub⟩ := hcyc'.exists_isCircuit_subset hne'
      have hK'C : K' ⊆ C := fun x hxK' ↦ by
        have hx := hK'sub hxK'
        have hxD₂ : x ∈ D₂ := (Set.mem_symmDiff.mp hx).elim (·.1) (fun h ↦ hKD₂ h.1)
        have hxe : x ≠ e := fun hxeq ↦ by
          subst hxeq
          exact (Set.mem_symmDiff.mp hx).elim (fun h ↦ h.2 heK) (fun h ↦ h.2 heD₂)
        exact (hD₂_sub hxD₂).resolve_left hxe
      have hK'_eq : K' = C := hC.eq_of_dep_subset hK'.dep hK'C
      exact hC_not_sub_D₂ (fun x hxC ↦
        (Set.mem_symmDiff.mp (hK'sub (hK'_eq ▸ hxC))).elim (·.1) (fun h ↦ hKD₂ h.1))
    · have hKC : K ⊆ C := fun x hxK ↦
        (hD₂_sub (hKD₂ hxK)).resolve_left fun hxeq ↦ heK (hxeq ▸ hxK)
      have hK_eq : K = C := hC.eq_of_dep_subset hK.dep hKC
      exact hC_not_sub_D₂ (hK_eq ▸ hKD₂)
  have hD₂ : M.IsCircuit D₂ := by
    obtain ⟨K, hK, hKD₂⟩ := hD₂_cyc.exists_isCircuit_subset ⟨e, heD₂⟩
    exact (hK_eq_D₂ K hK hKD₂) ▸ hK
  have hinter : D₁ ∩ D₂ = {e} := by
    ext x
    simp only [D₂, mem_inter_iff, Set.mem_symmDiff, mem_singleton_iff]
    constructor
    · rintro ⟨hx₁, ⟨-, hxC⟩ | ⟨hxC, hx₁'⟩⟩
      · exact (hD₁_sub hx₁).resolve_right hxC
      · exact (hx₁' hx₁).elim
    · rintro rfl
      exact ⟨heD₁, Or.inl ⟨heD₁, he.2⟩⟩
  have hunion : D₁ ∪ D₂ = insert e C := by
    refine Subset.antisymm (union_subset hD₁_sub hD₂_sub)
      (insert_subset (Or.inl heD₁) fun x hxC ↦ ?_)
    by_cases hx₁ : x ∈ D₁
    · exact Or.inl hx₁
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hxC, hx₁⟩))
  have hcard : D₁.ncard + D₂.ncard = C.ncard + 2 := by
    have hD₁fin : D₁.Finite := M.ground_finite.subset hD₁.subset_ground
    have hD₂fin : D₂.Finite := M.ground_finite.subset hD₂.subset_ground
    have hCfin : C.Finite := M.ground_finite.subset hC.subset_ground
    have h := ncard_union_add_ncard_inter D₁ D₂ hD₁fin hD₂fin
    rw [hunion, hinter, ncard_insert_of_notMem he.2 hCfin, ncard_singleton] at h
    omega
  refine ⟨D₁, D₂, hD₁, hD₂, hD₁_ne_D₂, hD₁_sub, hD₂_sub, heD₁, heD₂, hinter, hunion, hcard, ?_⟩
  intro D hD hDsub heD
  by_cases hEq₁ : D = D₁
  · exact Or.inl hEq₁
  · refine Or.inr ?_
    have hcyc' := hD.isCycle.symmDiff hD₁.isCycle hbin
    have hne' : (D ∆ D₁).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp hEq₁)
    obtain ⟨K, hK, hKsub⟩ := hcyc'.exists_isCircuit_subset hne'
    have hKC : K ⊆ C := fun x hxK ↦ by
      have hx := hKsub hxK
      have hxins : x ∈ insert e C := (Set.mem_symmDiff.mp hx).elim
        (fun h ↦ hDsub h.1) (fun h ↦ hD₁_sub h.1)
      have hxe : x ≠ e := fun hxeq ↦ by
        subst hxeq
        exact (Set.mem_symmDiff.mp hx).elim (fun h ↦ h.2 heD₁) (fun h ↦ h.2 heD)
      exact hxins.resolve_left hxe
    have hK_eq : K = C := hC.eq_of_dep_subset hK.dep hKC
    have hsym_eq : D ∆ D₁ = C := Subset.antisymm
      (fun x hx ↦ by
        have hxins : x ∈ insert e C := (Set.mem_symmDiff.mp hx).elim
          (fun h ↦ hDsub h.1) (fun h ↦ hD₁_sub h.1)
        have hxe : x ≠ e := fun hxeq ↦ by
          subst hxeq
          exact (Set.mem_symmDiff.mp hx).elim (fun h ↦ h.2 heD₁) (fun h ↦ h.2 heD)
        exact hxins.resolve_left hxe)
      (hK_eq ▸ hKsub)
    have hcancel : (D ∆ D₁) ∆ D₁ = D := by
      ext x
      by_cases hxD : x ∈ D <;> simp [hxD]
    rw [← hcancel, hsym_eq, symmDiff_comm C D₁]

/-- Sharpness witness for `exists_two_chordal_isCircuit_of_mem_closure`: if `e ∈ M.closure C \ C`
is a loop, then `{e}` is the unique circuit of `insert e C` containing `e`. -/
theorem exists_isBinary_isCircuit_mem_closure_isLoop_unique_chordal :
    ∃ (M : Matroid (Fin 3)) (C : Set (Fin 3)) (e : Fin 3),
      M.Finite ∧ M.IsBinary ∧ M.IsCircuit C ∧ e ∈ M.closure C \ C ∧ M.IsLoop e ∧
        ∀ D, M.IsCircuit D → D ⊆ insert e C → e ∈ D → D = {e} := by
  let v : Fin 3 → ZMod 2 := ![1, 1, 0]
  let M : Matroid (Fin 3) := vectorMatroid (ZMod 2) v Set.univ
  have hfin : M.Finite := ⟨finite_univ⟩
  have hbin : M.IsBinary := vectorMatroid_isRepresentableOver (ZMod 2) v Set.univ
  have hC : M.IsCircuit ({0, 1} : Set (Fin 3)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, vectorMatroid_ground,
      vectorMatroid_indep_iff]
    refine ⟨⟨fun ⟨_, hli⟩ ↦ ?_, subset_univ _⟩, fun x hx ↦ ?_⟩
    · have hsum : ∑ i : ({0, 1} : Set (Fin 3)), (1 : ZMod 2) • v i.1 = 0 := by
        have huniv : (Finset.univ : Finset ({0, 1} : Set (Fin 3))) =
            {⟨0, by simp⟩, ⟨1, by simp⟩} := by
          ext ⟨y, hy⟩
          fin_cases y <;> simp at hy ⊢
        rw [huniv, Finset.sum_pair (by decide)]
        dsimp only [v]
        decide
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hsum ⟨0, by simp⟩)
    · rw [vectorMatroid_indep_iff]
      refine ⟨subset_univ _, ?_⟩
      rcases hx with rfl | rfl
      · have hEq : ({0, 1} : Set (Fin 3)) \ {0} = {1} := by
          ext y; fin_cases y <;> simp
        rw [hEq]
        exact LinearIndepOn.singleton (by simp [v])
      · have hEq : ({0, 1} : Set (Fin 3)) \ {1} = {0} := by
          ext y; fin_cases y <;> simp
        rw [hEq]
        exact LinearIndepOn.singleton (by simp [v])
  have hloop : M.IsLoop 2 := by
    rw [← singleton_dep, dep_iff, vectorMatroid_ground, vectorMatroid_indep_iff]
    refine ⟨fun ⟨_, hli⟩ ↦ ?_, subset_univ _⟩
    have hsum : (1 : ZMod 2) • v 2 = 0 := by simp [v]
    have h0 := Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) (by simpa using hsum)
      (⟨(2 : Fin 3), mem_singleton 2⟩ : ({2} : Set (Fin 3)))
    exact one_ne_zero h0
  have hmemcl : (2 : Fin 3) ∈ M.closure ({0, 1} : Set (Fin 3)) := hloop.mem_closure _
  refine ⟨M, {0, 1}, 2, hfin, hbin, hC, ⟨hmemcl, by simp⟩, hloop, ?_⟩
  intro D hD _ heD
  exact hD.eq_of_superset_isCircuit hloop.isCircuit (singleton_subset_iff.mpr heD)

end BinaryChordalCircuits

/-! ### 3. Coindependent Deletion Rank and Binary Sum Formulas -/

section CoindepAndSumRanks

variable {α : Type*}

/-- Deleting a coindependent set preserves extended rank `eRank`. -/
theorem Coindep.delete_eRank_eq {M : Matroid α} {D : Set α} (hD : M.Coindep D) :
    (M ＼ D).eRank = M.eRank := by
  rw [delete_eq_restrict]
  exact hD.compl_spanning.eRank_restrict

/-- Deleting a coindependent set preserves natural-number rank `rank`. -/
theorem Coindep.delete_rank_eq {M : Matroid α} {D : Set α} (hD : M.Coindep D) :
    (M ＼ D).rank = M.rank := by
  rw [rank_def, rank_def, hD.delete_eRank_eq]

private lemma cycleIndicator_of_mem {E S : Set α} {e : E} (he : (e : α) ∈ S) :
    cycleIndicator E S e = 1 := by
  classical simp [cycleIndicator_apply, he]

private lemma cycleIndicator_of_notMem {E S : Set α} {e : E} (he : (e : α) ∉ S) :
    cycleIndicator E S e = 0 := by
  classical simp [cycleIndicator_apply, he]

private lemma binaryCycleSpace_eq_smul_of_supp_subset_isCircuit {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {C : Set α} (hC : M.IsCircuit C) {e₀ : M.E} (he₀ : (e₀ : α) ∈ C)
    {y : M.E → ZMod 2} (hy : y ∈ M.binaryCycleSpace)
    (hsupp : ∀ e : M.E, y e ≠ 0 → (e : α) ∈ C) :
    y = y e₀ • cycleIndicator M.E C := by
  have : Finite M.E := M.ground_finite.to_subtype
  have ht := hC.cycleIndicator_mem_binaryCycleSpace hbin
  have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (C \ {(e₀ : α)}) := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]
    exact hC.sdiff_singleton_indep he₀
  refine sub_eq_zero.mp
    ((ofBinaryCycleSpace_indep_iff.mp hind).2 (y - y e₀ • cycleIndicator M.E C)
      (M.binaryCycleSpace.sub_mem hy (M.binaryCycleSpace.smul_mem (y e₀) ht)) fun e he ↦ ?_)
  refine ⟨by_contra fun hnot ↦ he ?_, fun he0 ↦ he ?_⟩
  · have hy0 : y e = 0 := by_contra fun hne ↦ hnot (hsupp e hne)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy0, cycleIndicator_of_notMem hnot, mul_zero,
      sub_zero]
  · have hEq : e = e₀ := Subtype.ext he0
    subst hEq
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cycleIndicator_of_mem he₀, mul_one, sub_self]

private lemma binarySum_indep_restrict_mp {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    {T I : Set α} (hbin₁ : M₁.IsBinary) (hinter : M₁.E ∩ M₂.E = T) (hI : I ⊆ M₁.E \ T)
    (hInd : (binarySum M₁ M₂).Indep I) : M₁.Indep I := by
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E \ T) ∪ (M₂.E \ T) := by
    ext a
    simp only [Set.mem_symmDiff, mem_union, mem_sdiff]
    have hm : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← hinter, mem_inter_iff]
    tauto
  have hE₁_sub : M₁.E \ T ⊆ M₁.E ∆ M₂.E := hE_eq ▸ subset_union_left
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite (M₁.E ∆ M₂.E : Set α) :=
    (hE_eq ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁, ofBinaryCycleSpace_indep_iff]
  refine ⟨hI.trans sdiff_subset, fun x₁ hx₁ hsupp₁ ↦ ?_⟩
  let z : (M₁.E ∆ M₂.E : Set α) → ZMod 2 := fun e ↦ zeroExt x₁ e.1
  have hx₁_ext : zeroExt x₁ + zeroExt (0 : M₂.E → ZMod 2) = zeroExt z := by
    rw [zeroExt_zero, add_zero]
    ext a
    by_cases ha : a ∈ M₁.E ∆ M₂.E
    · simp [z, ha]
    · simp only [zeroExt_of_notMem _ ha]
      by_cases ha1 : a ∈ M₁.E
      · by_contra hne
        have haI : a ∈ I := hsupp₁ ⟨a, ha1⟩ (by simpa [ha1] using hne)
        exact ha (hE₁_sub (hI haI))
      · simp [ha1]
  have hz_mem : z ∈ binarySumCycleSpace M₁ M₂ :=
    mem_binarySumCycleSpace.mpr ⟨x₁, hx₁, 0, M₂.binaryCycleSpace.zero_mem, hx₁_ext⟩
  have hz0 := (ofBinaryCycleSpace_indep_iff.mp hInd).2 z hz_mem fun e he ↦ by
    by_cases he1 : (e : α) ∈ M₁.E
    · exact hsupp₁ ⟨e.1, he1⟩ (by simpa [z, he1] using he)
    · exact (he (by simp [z, he1])).elim
  rw [hz0, zeroExt_zero, zeroExt_zero, add_zero] at hx₁_ext
  exact zeroExt_injective (hx₁_ext.trans zeroExt_zero.symm)

private lemma zeroExt_sum_eq_of_inter {M₁ M₂ : Matroid α} {T : Set α}
    (hinter : M₁.E ∩ M₂.E = T) (hT1 : T ⊆ M₁.E) (hT2 : T ⊆ M₂.E)
    (x₁ : M₁.E → ZMod 2) (x₂ : M₂.E → ZMod 2)
    (hT : ∀ a, ∀ haT : a ∈ T, x₁ ⟨a, hT1 haT⟩ + x₂ ⟨a, hT2 haT⟩ = 0) :
    zeroExt x₁ + zeroExt x₂ =
      zeroExt (fun e : (M₁.E ∆ M₂.E : Set α) ↦ zeroExt x₁ e.1 + zeroExt x₂ e.1) := by
  ext a
  by_cases ha : a ∈ M₁.E ∆ M₂.E
  · simp [ha]
  · rw [zeroExt_of_notMem _ ha, Pi.add_apply]
    rcases em (a ∈ M₁.E) with ha1 | ha1 <;> rcases em (a ∈ M₂.E) with ha2 | ha2
    · have haT : a ∈ T := hinter ▸ ⟨ha1, ha2⟩
      rw [zeroExt_of_mem _ ha1, zeroExt_of_mem _ ha2]
      exact hT a haT
    · exact (ha (Set.mem_symmDiff.mpr (Or.inl ⟨ha1, ha2⟩))).elim
    · exact (ha (Set.mem_symmDiff.mpr (Or.inr ⟨ha2, ha1⟩))).elim
    · rw [zeroExt_of_notMem _ ha1, zeroExt_of_notMem _ ha2, add_zero]

private lemma zeroExt_cycleIndicator_eq {M₁ M₂ : Matroid α} {T : Set α}
    (hinter : M₁.E ∩ M₂.E = T) (hT1 : T ⊆ M₁.E) (hT2 : T ⊆ M₂.E) :
    zeroExt (cycleIndicator M₁.E T) = zeroExt (cycleIndicator M₂.E T) := by
  ext a
  by_cases haT : a ∈ T
  · simp [zeroExt_of_mem _ (hT1 haT), zeroExt_of_mem _ (hT2 haT), cycleIndicator_apply, haT]
  · by_cases ha1 : a ∈ M₁.E <;> by_cases ha2 : a ∈ M₂.E
    · exact (haT (hinter ▸ ⟨ha1, ha2⟩)).elim
    · simp [zeroExt_of_mem _ ha1, zeroExt_of_notMem _ ha2, cycleIndicator_apply, haT]
    · simp [zeroExt_of_notMem _ ha1, zeroExt_of_mem _ ha2, cycleIndicator_apply, haT]
    · simp [zeroExt_of_notMem _ ha1, zeroExt_of_notMem _ ha2]

/-- Symmetry of `IsBinaryTwoSum`. -/
theorem IsBinaryTwoSum.symm {M₁ M₂ : Matroid α} {p : α} (h : IsBinaryTwoSum M₁ M₂ p) :
    IsBinaryTwoSum M₂ M₁ p := by
  rw [isBinaryTwoSum_iff] at h ⊢
  rcases h with ⟨h1, h2, hb1, hb2, hinter, hc1, hc2, hl1, hco1, hl2, hco2⟩
  exact ⟨h2, h1, hb2, hb1, by rwa [inter_comm], hc2, hc1, hl2, hco2, hl1, hco1⟩

/-- Restricting a valid binary `2`-sum `binarySum M₁ M₂` to `M₁.E \ {p}` recovers `M₁ ＼ {p}`. -/
theorem IsBinaryTwoSum.restrict_left_eq_delete {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂) ↾ (M₁.E \ {p}) = M₁ ＼ {p} := by
  have := h.1
  have := h.2.1
  have hbin₁ := h.2.2.1
  have hbin₂ := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = {p} := h.2.2.2.2.1
  have hp₂ : p ∈ M₂.E := (hinter.symm.subset rfl).2
  have hnl₂ : ¬ M₂.IsLoop p := h.2.2.2.2.2.2.2.2.2.1
  have hE₁_sub : M₁.E \ {p} ⊆ (binarySum M₁ M₂).E := h.ground_eq_union ▸ subset_union_left
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  have : Finite (M₁.E ∆ M₂.E : Set α) :=
    (h.ground_eq_union ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  refine ext_indep rfl fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  have hI₁ : I ⊆ M₁.E := hI.trans sdiff_subset
  rw [restrict_indep_iff, delete_indep_iff, and_iff_left hI,
    and_iff_left (disjoint_sdiff_left.mono_left hI)]
  refine ⟨binarySum_indep_restrict_mp hbin₁ hinter hI, fun hInd₁ ↦ ?_⟩
  have hZ₁ : ∀ x₁ ∈ M₁.binaryCycleSpace, (∀ e : M₁.E, x₁ e ≠ 0 → (e : α) ∈ I) → x₁ = 0 := by
    rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁, ofBinaryCycleSpace_indep_iff] at hInd₁
    exact hInd₁.2
  refine ofBinaryCycleSpace_indep_iff.mpr
    ⟨hI.trans (by simpa [binarySum_ground] using hE₁_sub), fun z hz hsupp ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hxz⟩ := mem_binarySumCycleSpace.mp hz
  have hx₂_supp : ∀ e : M₂.E, x₂ e ≠ 0 → (e : α) = p := fun e he ↦ by
    by_contra hep
    have he1 : (e : α) ∉ M₁.E := fun h1 ↦ hep (mem_singleton_iff.mp (hinter ▸ ⟨h1, e.2⟩))
    have heD : (e : α) ∈ M₁.E ∆ M₂.E := Set.mem_symmDiff.mpr (Or.inr ⟨e.2, he1⟩)
    have heI : (e : α) ∉ I := fun hI' ↦ he1 (hI₁ hI')
    have hval := congr_fun hxz e.1
    simp only [Pi.add_apply, zeroExt_of_notMem _ he1, zeroExt_of_mem _ e.2, zero_add,
      zeroExt_of_mem _ heD] at hval
    exact heI (hsupp ⟨e.1, heD⟩ (hval ▸ he))
  have hx₂0 : x₂ = 0 := by
    have : (ofBinaryCycleSpace M₂.E M₂.binaryCycleSpace).Indep {p} := by
      rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₂]
      exact indep_singleton.mpr ⟨hnl₂, hp₂⟩
    exact (ofBinaryCycleSpace_indep_iff.mp this).2 x₂ hx₂ fun e he ↦
      mem_singleton_iff.mpr (hx₂_supp e he)
  rw [hx₂0, zeroExt_zero, add_zero] at hxz
  have hx₁0 : x₁ = 0 := hZ₁ x₁ hx₁ fun e he ↦ by
    by_cases hep : (e : α) = p
    · exfalso
      have hpE : p ∉ M₁.E ∆ M₂.E := by
        have hpU := h.ground_eq_union
        rw [binarySum_ground] at hpU
        rw [hpU]
        rintro (h1 | h2)
        · exact h1.2 rfl
        · exact h2.2 rfl
      have hval := congr_fun hxz e.1
      rw [zeroExt_of_mem _ e.2, zeroExt_of_notMem _ (hep ▸ hpE)] at hval
      exact he hval
    · have he2 : (e : α) ∉ M₂.E := fun h2 ↦ hep (mem_singleton_iff.mp (hinter ▸ ⟨e.2, h2⟩))
      have heD : (e : α) ∈ M₁.E ∆ M₂.E := Set.mem_symmDiff.mpr (Or.inl ⟨e.2, he2⟩)
      have hval := congr_fun hxz e.1
      rw [zeroExt_of_mem _ e.2, zeroExt_of_mem _ heD] at hval
      exact hsupp ⟨e.1, heD⟩ (hval ▸ he)
  rw [hx₁0, zeroExt_zero] at hxz
  exact zeroExt_injective (hxz.symm.trans zeroExt_zero.symm)

/-- Restricting a valid binary `2`-sum `binarySum M₁ M₂` to `M₂.E \ {p}` recovers `M₂ ＼ {p}`. -/
theorem IsBinaryTwoSum.restrict_right_eq_delete {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂) ↾ (M₂.E \ {p}) = M₂ ＼ {p} := by
  rw [binarySum_comm]
  exact h.symm.restrict_left_eq_delete

/-- Exact rank identity for a valid binary `2`-sum:
`(binarySum M₁ M₂).rank + 1 = M₁.rank + M₂.rank`. -/
theorem IsBinaryTwoSum.rank_add_one {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂).rank + 1 = M₁.rank + M₂.rank := by
  classical
  have := h.1
  have := h.2.1
  have hbin₁ := h.2.2.1
  have hbin₂ := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = {p} := h.2.2.2.2.1
  have hp₁ : p ∈ M₁.E := (hinter.symm.subset rfl).1
  have hp₂ : p ∈ M₂.E := (hinter.symm.subset rfl).2
  have hnl₁ : ¬ M₁.IsLoop p := h.2.2.2.2.2.2.2.1
  have hco₁ : ¬ M₁.IsColoop p := h.2.2.2.2.2.2.2.2.1
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  have : Finite (M₁.E ∆ M₂.E : Set α) :=
    (h.ground_eq_union ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  let Z₁ := M₁.binaryCycleSpace
  let Z₂ := M₂.binaryCycleSpace
  let Z := binarySumCycleSpace M₁ M₂
  let Δ : (↥Z₁ × ↥Z₂) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ x.1.1 ⟨p, hp₁⟩ + x.2.1 ⟨p, hp₂⟩
      map_add' := fun x y ↦ by
        change (x.1.1 ⟨p, hp₁⟩ + y.1.1 ⟨p, hp₁⟩) + (x.2.1 ⟨p, hp₂⟩ + y.2.1 ⟨p, hp₂⟩) = _
        ring
      map_smul' := fun c x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have hrange : LinearMap.range Δ = ⊤ := by
    obtain ⟨C₁, hC₁, hpC₁⟩ := exists_mem_isCircuit_of_not_isColoop hp₁ hco₁
    let x₁ := cycleIndicator M₁.E C₁
    have hx₁ : x₁ ∈ Z₁ := hC₁.cycleIndicator_mem_binaryCycleSpace hbin₁
    refine eq_top_iff.mpr fun c _ ↦ ?_
    fin_cases c
    · exact ⟨0, map_zero Δ⟩
    · refine ⟨(⟨x₁, hx₁⟩, 0), ?_⟩
      change x₁ ⟨p, hp₁⟩ + (0 : M₂.E → ZMod 2) ⟨p, hp₂⟩ = 1
      rw [Pi.zero_apply, add_zero]
      exact cycleIndicator_of_mem (e := ⟨p, hp₁⟩) hpC₁
  have huniq : ∀ {x₁ : M₁.E → ZMod 2} {x₂ : M₂.E → ZMod 2},
      x₁ ∈ Z₁ → x₂ ∈ Z₂ → zeroExt x₁ + zeroExt x₂ = 0 → x₁ = 0 ∧ x₂ = 0 := by
    intro x₁ x₂ hx₁ hx₂ hsum
    have hx₁0 : x₁ = 0 := by
      have hind : (ofBinaryCycleSpace M₁.E Z₁).Indep {p} := by
        rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁]
        exact indep_singleton.mpr ⟨hnl₁, hp₁⟩
      refine (ofBinaryCycleSpace_indep_iff.mp hind).2 x₁ hx₁ fun e he ↦ by
        by_contra hep
        have he2 : (e : α) ∉ M₂.E := fun h2 ↦ hep (mem_singleton_iff.mp (hinter ▸ ⟨e.2, h2⟩))
        have hv := congr_fun hsum e.1
        simp only [Pi.add_apply, Pi.zero_apply, zeroExt_of_mem _ e.2, zeroExt_of_notMem _ he2,
          add_zero] at hv
        exact he hv
    have hx₂0 : x₂ = 0 := by
      rw [hx₁0, zeroExt_zero, zero_add] at hsum
      exact zeroExt_injective (hsum.trans zeroExt_zero.symm)
    exact ⟨hx₁0, hx₂0⟩
  have hpE : p ∉ M₁.E ∆ M₂.E := fun hpD ↦ by
    have hpU : p ∈ (M₁.E \ {p}) ∪ (M₂.E \ {p}) := by
      have hG := h.ground_eq_union
      rw [binarySum_ground] at hG
      exact hG ▸ hpD
    rcases hpU with h1 | h2
    · exact h1.2 rfl
    · exact h2.2 rfl
  have hker_ext : ∀ x : LinearMap.ker Δ,
      zeroExt x.1.1.1 + zeroExt x.1.2.1 =
        zeroExt (fun e : (M₁.E ∆ M₂.E : Set α) ↦ zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1) :=
    fun x ↦ zeroExt_sum_eq_of_inter hinter (singleton_subset_iff.mpr hp₁)
      (singleton_subset_iff.mpr hp₂) x.1.1.1 x.1.2.1 fun a ha ↦ by
        obtain rfl : a = p := mem_singleton_iff.mp ha
        exact x.2
  let Φ : LinearMap.ker Δ →ₗ[ZMod 2] ↥Z :=
    { toFun := fun x ↦ ⟨fun e ↦ zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1,
        mem_binarySumCycleSpace.mpr ⟨x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2, hker_ext x⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun e ↦ by
        change (zeroExt (x.1.1.1 + y.1.1.1) e.1 + zeroExt (x.1.2.1 + y.1.2.1) e.1) =
          (zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1) +
            (zeroExt y.1.1.1 e.1 + zeroExt y.1.2.1 e.1)
        simp only [zeroExt_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ Subtype.ext <| funext fun e ↦ by
        change (zeroExt (c • x.1.1.1) e.1 + zeroExt (c • x.1.2.1) e.1) =
          c * (zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1)
        simp only [zeroExt_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hΦ_bij : Bijective Φ := by
    constructor
    · intro x y hxy
      have hsub : Φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hsum : zeroExt (x - y).1.1.1 + zeroExt (x - y).1.2.1 = 0 := by
        rw [hker_ext (x - y)]
        change zeroExt (Φ (x - y)).1 = 0
        rw [hsub]
        simp
      obtain ⟨h1, h2⟩ := huniq (x - y).1.1.2 (x - y).1.2.2 hsum
      exact sub_eq_zero.mp (Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
    · intro z
      obtain ⟨x₁, hx₁, x₂, hx₂, hxz⟩ := mem_binarySumCycleSpace.mp z.2
      have hxker : (⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩) ∈ LinearMap.ker Δ := by
        change x₁ ⟨p, hp₁⟩ + x₂ ⟨p, hp₂⟩ = 0
        have hv := congr_fun hxz p
        simpa [zeroExt_of_mem _ hp₁, zeroExt_of_mem _ hp₂, zeroExt_of_notMem _ hpE] using hv
      refine ⟨⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩, Subtype.ext (zeroExt_injective ?_)⟩
      have hval : (Φ ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩).1 =
          fun e ↦ zeroExt x₁ e.1 + zeroExt x₂ e.1 := rfl
      rw [hval, ← hker_ext ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩]
      exact hxz
  let eKer : LinearMap.ker Δ ≃ₗ[ZMod 2] ↥Z := LinearEquiv.ofBijective Φ hΦ_bij
  have hdim := LinearMap.finrank_range_add_finrank_ker Δ
  rw [hrange, finrank_top, Module.finrank_self, eKer.finrank_eq, Module.finrank_prod] at hdim
  have hcardE : (binarySum M₁ M₂).E.ncard + 2 = M₁.E.ncard + M₂.E.ncard := by
    have hU : (binarySum M₁ M₂).E.ncard = (M₁.E \ {p}).ncard + (M₂.E \ {p}).ncard := by
      rw [h.ground_eq_union,
        ncard_union_eq h.disjoint_sdiff M₁.ground_finite.sdiff M₂.ground_finite.sdiff]
    have hc1 := ncard_insert_of_notMem (by simp : p ∉ M₁.E \ {p}) M₁.ground_finite.sdiff
    have hc2 := ncard_insert_of_notMem (by simp : p ∉ M₂.E \ {p}) M₂.ground_finite.sdiff
    rw [insert_sdiff_singleton, insert_eq_of_mem hp₁] at hc1
    rw [insert_sdiff_singleton, insert_eq_of_mem hp₂] at hc2
    omega
  have hrk1 := ofBinaryCycleSpace_rank_add_finrank Z₁
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁] at hrk1
  have hrk2 := ofBinaryCycleSpace_rank_add_finrank Z₂
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₂] at hrk2
  have hrk12 := ofBinaryCycleSpace_rank_add_finrank Z
  change (binarySum M₁ M₂).rank + Module.finrank (ZMod 2) ↥Z = (binarySum M₁ M₂).E.ncard at hrk12
  omega

/-- Symmetry of `IsBinaryThreeSum`. -/
theorem IsBinaryThreeSum.symm {M₁ M₂ : Matroid α} {T : Set α} (h : IsBinaryThreeSum M₁ M₂ T) :
    IsBinaryThreeSum M₂ M₁ T := by
  rw [isBinaryThreeSum_iff] at h ⊢
  rcases h with ⟨h1, h2, hb1, hb2, hinter, hT3, hc1, hc2, hC1, hC2, hCo1, hCo2⟩
  exact ⟨h2, h1, hb2, hb1, by rwa [inter_comm], hT3, hc2, hc1, hC2, hC1, hCo2, hCo1⟩

/-- In a valid binary `3`-sum along `T`, `T` is contained in `M₁.E`. -/
theorem IsBinaryThreeSum.mem_ground_left {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : T ⊆ M₁.E :=
  h.2.2.2.2.1 ▸ inter_subset_left

/-- In a valid binary `3`-sum along `T`, `T` is contained in `M₂.E`. -/
theorem IsBinaryThreeSum.mem_ground_right {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : T ⊆ M₂.E :=
  h.2.2.2.2.1 ▸ inter_subset_right

/-- Restricting a valid binary `3`-sum `binarySum M₁ M₂` to `M₁.E \ T` recovers `M₁ ＼ T`. -/
theorem IsBinaryThreeSum.restrict_left_eq_delete {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) :
    (binarySum M₁ M₂) ↾ (M₁.E \ T) = M₁ ＼ T := by
  have := h.1
  have := h.2.1
  have hbin₁ := h.2.2.1
  have hbin₂ := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = T := h.2.2.2.2.1
  have hC₁ : M₁.IsCircuit T := h.2.2.2.2.2.2.2.2.1
  have hC₂ : M₂.IsCircuit T := h.2.2.2.2.2.2.2.2.2.1
  have hT1 : T ⊆ M₁.E := h.mem_ground_left
  have hT2 : T ⊆ M₂.E := h.mem_ground_right
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E \ T) ∪ (M₂.E \ T) := by
    ext a
    simp only [Set.mem_symmDiff, mem_union, mem_sdiff]
    have hm : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← hinter, mem_inter_iff]
    tauto
  have hE₁_sub : M₁.E \ T ⊆ (binarySum M₁ M₂).E := by
    rw [binarySum_ground, hE_eq]
    exact subset_union_left
  have hTE : Disjoint T (M₁.E ∆ M₂.E) := disjoint_left.mpr fun a haT haD ↦ by
    rw [hE_eq] at haD
    exact haD.elim (fun h1 ↦ h1.2 haT) (fun h2 ↦ h2.2 haT)
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  have : Finite (M₁.E ∆ M₂.E : Set α) :=
    (hE_eq ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  refine ext_indep rfl fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  have hI₁ : I ⊆ M₁.E := hI.trans sdiff_subset
  rw [restrict_indep_iff, delete_indep_iff, and_iff_left hI,
    and_iff_left (disjoint_sdiff_left.mono_left hI)]
  refine ⟨binarySum_indep_restrict_mp hbin₁ hinter hI, fun hInd₁ ↦ ?_⟩
  have hZ₁ : ∀ x₁ ∈ M₁.binaryCycleSpace, (∀ e : M₁.E, x₁ e ≠ 0 → (e : α) ∈ I) → x₁ = 0 := by
    rw [← ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁, ofBinaryCycleSpace_indep_iff] at hInd₁
    exact hInd₁.2
  refine ofBinaryCycleSpace_indep_iff.mpr
    ⟨hI.trans (by simpa [binarySum_ground] using hE₁_sub), fun z hz hsupp ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hxz⟩ := mem_binarySumCycleSpace.mp hz
  have hx₂_supp : ∀ e : M₂.E, x₂ e ≠ 0 → (e : α) ∈ T := fun e he ↦ by
    by_contra heT
    have he1 : (e : α) ∉ M₁.E := fun h1 ↦ heT (hinter ▸ ⟨h1, e.2⟩)
    have heD : (e : α) ∈ M₁.E ∆ M₂.E := Set.mem_symmDiff.mpr (Or.inr ⟨e.2, he1⟩)
    have heI : (e : α) ∉ I := fun hI' ↦ he1 (hI₁ hI')
    have hval := congr_fun hxz e.1
    simp only [Pi.add_apply, zeroExt_of_notMem _ he1, zeroExt_of_mem _ e.2, zero_add,
      zeroExt_of_mem _ heD] at hval
    exact heI (hsupp ⟨e.1, heD⟩ (hval ▸ he))
  obtain ⟨e₀, he₀T⟩ := hC₂.nonempty
  have hx₂_eq := binaryCycleSpace_eq_smul_of_supp_subset_isCircuit hbin₂ hC₂
    (e₀ := ⟨e₀, hT2 he₀T⟩) he₀T hx₂ hx₂_supp
  let c : ZMod 2 := x₂ ⟨e₀, hT2 he₀T⟩
  let t₁ : M₁.E → ZMod 2 := cycleIndicator M₁.E T
  let t₂ : M₂.E → ZMod 2 := cycleIndicator M₂.E T
  have ht₁_mem : t₁ ∈ M₁.binaryCycleSpace := hC₁.cycleIndicator_mem_binaryCycleSpace hbin₁
  have ht_ext : zeroExt t₁ = zeroExt t₂ := zeroExt_cycleIndicator_eq hinter hT1 hT2
  let x₁' : M₁.E → ZMod 2 := x₁ + c • t₁
  have hx₁'_mem : x₁' ∈ M₁.binaryCycleSpace :=
    M₁.binaryCycleSpace.add_mem hx₁ (M₁.binaryCycleSpace.smul_mem c ht₁_mem)
  have hx₁'_ext : zeroExt x₁' = zeroExt z := by
    rw [← hxz, hx₂_eq]
    change zeroExt (x₁ + c • t₁) = zeroExt x₁ + zeroExt (c • t₂)
    rw [zeroExt_add, zeroExt_smul, zeroExt_smul, ht_ext]
  have hx₁'_0 : x₁' = 0 := hZ₁ x₁' hx₁'_mem fun e he ↦ by
    by_cases heT : (e : α) ∈ T
    · exfalso
      have hval := congr_fun hx₁'_ext e.1
      rw [zeroExt_of_mem _ e.2, zeroExt_of_notMem _ (disjoint_left.mp hTE heT)] at hval
      exact he hval
    · have he2 : (e : α) ∉ M₂.E := fun h2 ↦ heT (hinter ▸ ⟨e.2, h2⟩)
      have heD : (e : α) ∈ M₁.E ∆ M₂.E := Set.mem_symmDiff.mpr (Or.inl ⟨e.2, he2⟩)
      have hval := congr_fun hx₁'_ext e.1
      rw [zeroExt_of_mem _ e.2, zeroExt_of_mem _ heD] at hval
      exact hsupp ⟨e.1, heD⟩ (hval ▸ he)
  rw [hx₁'_0, zeroExt_zero] at hx₁'_ext
  exact zeroExt_injective (hx₁'_ext.symm.trans zeroExt_zero.symm)

/-- Restricting a valid binary `3`-sum `binarySum M₁ M₂` to `M₂.E \ T` recovers `M₂ ＼ T`. -/
theorem IsBinaryThreeSum.restrict_right_eq_delete {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) :
    (binarySum M₁ M₂) ↾ (M₂.E \ T) = M₂ ＼ T := by
  rw [binarySum_comm]
  exact h.symm.restrict_left_eq_delete

/-- Exact rank identity for a valid binary `3`-sum:
`(binarySum M₁ M₂).rank + 2 = M₁.rank + M₂.rank`. -/
theorem IsBinaryThreeSum.rank_add_two {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) :
    (binarySum M₁ M₂).rank + 2 = M₁.rank + M₂.rank := by
  classical
  have := h.1
  have := h.2.1
  have hbin₁ := h.2.2.1
  have hbin₂ := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = T := h.2.2.2.2.1
  have hT3 : T.ncard = 3 := h.2.2.2.2.2.1
  have hC₁ : M₁.IsCircuit T := h.2.2.2.2.2.2.2.2.1
  have hC₂ : M₂.IsCircuit T := h.2.2.2.2.2.2.2.2.2.1
  have hco₁ : M₁.Coindep T := h.2.2.2.2.2.2.2.2.2.2.1
  have hT1 : T ⊆ M₁.E := h.mem_ground_left
  have hT2 : T ⊆ M₂.E := h.mem_ground_right
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E \ T) ∪ (M₂.E \ T) := by
    ext a
    simp only [Set.mem_symmDiff, mem_union, mem_sdiff]
    have hm : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← hinter, mem_inter_iff]
    tauto
  have hTE : Disjoint T (M₁.E ∆ M₂.E) := disjoint_left.mpr fun a haT haD ↦ by
    rw [hE_eq] at haD
    exact haD.elim (fun h1 ↦ h1.2 haT) (fun h2 ↦ h2.2 haT)
  have hTfin : T.Finite := M₁.ground_finite.subset hT1
  let _ : Fintype T := hTfin.fintype
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  have : Finite (M₁.E ∆ M₂.E : Set α) :=
    (hE_eq ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  let Z₁ := M₁.binaryCycleSpace
  let Z₂ := M₂.binaryCycleSpace
  let Z := binarySumCycleSpace M₁ M₂
  let Δ : (↥Z₁ × ↥Z₂) →ₗ[ZMod 2] (T → ZMod 2) :=
    { toFun := fun x t ↦ x.1.1 ⟨t.1, hT1 t.2⟩ + x.2.1 ⟨t.1, hT2 t.2⟩
      map_add' := fun x y ↦ funext fun t ↦ by
        change (x.1.1 ⟨t.1, hT1 t.2⟩ + y.1.1 ⟨t.1, hT1 t.2⟩) +
          (x.2.1 ⟨t.1, hT2 t.2⟩ + y.2.1 ⟨t.1, hT2 t.2⟩) =
          (x.1.1 ⟨t.1, hT1 t.2⟩ + x.2.1 ⟨t.1, hT2 t.2⟩) +
            (y.1.1 ⟨t.1, hT1 t.2⟩ + y.2.1 ⟨t.1, hT2 t.2⟩)
        ring
      map_smul' := fun c x ↦ funext fun t ↦ by
        change (c * x.1.1 ⟨t.1, hT1 t.2⟩ + c * x.2.1 ⟨t.1, hT2 t.2⟩) =
          c * (x.1.1 ⟨t.1, hT1 t.2⟩ + x.2.1 ⟨t.1, hT2 t.2⟩)
        ring }
  have hrangeΔ : LinearMap.range Δ = ⊤ := by
    obtain ⟨B₁, hB₁, hB₁sub⟩ := hco₁.compl_spanning.exists_isBase_subset
    have hsingle : ∀ t : T, Pi.single t (1 : ZMod 2) ∈ LinearMap.range Δ := fun t ↦ by
      have htB₁ : t.1 ∉ B₁ := fun htB ↦ (hB₁sub htB).2 t.2
      have hCₜ : M₁.IsCircuit (M₁.fundCircuit t.1 B₁) :=
        hB₁.fundCircuit_isCircuit (hT1 t.2) htB₁
      let xₜ := cycleIndicator M₁.E (M₁.fundCircuit t.1 B₁)
      have hxₜ : xₜ ∈ Z₁ := hCₜ.cycleIndicator_mem_binaryCycleSpace hbin₁
      refine ⟨(⟨xₜ, hxₜ⟩, 0), funext fun s ↦ ?_⟩
      change xₜ ⟨s.1, hT1 s.2⟩ + (0 : M₂.E → ZMod 2) ⟨s.1, hT2 s.2⟩ =
        (Pi.single t (1 : ZMod 2) : T → ZMod 2) s
      rw [Pi.zero_apply, add_zero]
      by_cases hst : s = t
      · subst hst
        simp [xₜ, M₁.mem_fundCircuit s.1 B₁]
      · have hsnot : s.1 ∉ M₁.fundCircuit t.1 B₁ := fun hsC ↦ by
          rcases M₁.fundCircuit_subset_insert t.1 B₁ hsC with hEq | hsB
          · exact hst (Subtype.ext hEq)
          · exact (hB₁sub hsB).2 s.2
        simp [xₜ, hst, hsnot]
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have hg : g = ∑ t : T, g t • Pi.single t (1 : ZMod 2) := by
      ext s
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hg]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ (g t) (hsingle t)
  have hker_ext : ∀ x : LinearMap.ker Δ,
      zeroExt x.1.1.1 + zeroExt x.1.2.1 =
        zeroExt (fun e : (M₁.E ∆ M₂.E : Set α) ↦ zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1) :=
    fun x ↦ zeroExt_sum_eq_of_inter hinter hT1 hT2 x.1.1.1 x.1.2.1 fun a ha ↦
      congr_fun x.2 ⟨a, ha⟩
  let Φ : LinearMap.ker Δ →ₗ[ZMod 2] ↥Z :=
    { toFun := fun x ↦ ⟨fun e ↦ zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1,
        mem_binarySumCycleSpace.mpr ⟨x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2, hker_ext x⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun e ↦ by
        change (zeroExt (x.1.1.1 + y.1.1.1) e.1 + zeroExt (x.1.2.1 + y.1.2.1) e.1) =
          (zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1) +
            (zeroExt y.1.1.1 e.1 + zeroExt y.1.2.1 e.1)
        simp only [zeroExt_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ Subtype.ext <| funext fun e ↦ by
        change (zeroExt (c • x.1.1.1) e.1 + zeroExt (c • x.1.2.1) e.1) =
          c * (zeroExt x.1.1.1 e.1 + zeroExt x.1.2.1 e.1)
        simp only [zeroExt_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hrangeΦ : LinearMap.range Φ = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨x₁, hx₁, x₂, hx₂, hxz⟩ := mem_binarySumCycleSpace.mp z.2
    have hxker : (⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩) ∈ LinearMap.ker Δ := funext fun t ↦ by
      change x₁ ⟨t.1, hT1 t.2⟩ + x₂ ⟨t.1, hT2 t.2⟩ = 0
      have hv := congr_fun hxz t.1
      rw [Pi.add_apply, zeroExt_of_mem _ (hT1 t.2), zeroExt_of_mem _ (hT2 t.2),
        zeroExt_of_notMem _ (disjoint_left.mp hTE t.2)] at hv
      exact hv
    refine ⟨⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩, Subtype.ext (zeroExt_injective ?_)⟩
    have hval : (Φ ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩).1 =
        fun e ↦ zeroExt x₁ e.1 + zeroExt x₂ e.1 := rfl
    rw [hval, ← hker_ext ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hxker⟩]
    exact hxz
  let t₁ : M₁.E → ZMod 2 := cycleIndicator M₁.E T
  let t₂ : M₂.E → ZMod 2 := cycleIndicator M₂.E T
  have ht₁_mem : t₁ ∈ Z₁ := hC₁.cycleIndicator_mem_binaryCycleSpace hbin₁
  have ht₂_mem : t₂ ∈ Z₂ := hC₂.cycleIndicator_mem_binaryCycleSpace hbin₂
  have hw₀_kerΔ : (⟨t₁, ht₁_mem⟩, ⟨t₂, ht₂_mem⟩) ∈ LinearMap.ker Δ := funext fun t ↦ by
    change t₁ ⟨t.1, hT1 t.2⟩ + t₂ ⟨t.1, hT2 t.2⟩ = 0
    dsimp only [t₁, t₂]
    rw [cycleIndicator_of_mem (e := ⟨t.1, hT1 t.2⟩) t.2,
      cycleIndicator_of_mem (e := ⟨t.1, hT2 t.2⟩) t.2]
    decide
  let w₀ : LinearMap.ker Δ := ⟨(⟨t₁, ht₁_mem⟩, ⟨t₂, ht₂_mem⟩), hw₀_kerΔ⟩
  obtain ⟨e₀, he₀T⟩ := hC₁.nonempty
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun (congr_arg Subtype.val (congr_arg Prod.fst (congr_arg Subtype.val h0)))
      ⟨e₀, hT1 he₀T⟩
    change t₁ ⟨e₀, hT1 he₀T⟩ = 0 at hv
    dsimp only [t₁] at hv
    rw [cycleIndicator_of_mem (e := ⟨e₀, hT1 he₀T⟩) he₀T] at hv
    exact one_ne_zero hv
  have ht_ext : zeroExt t₁ = zeroExt t₂ := zeroExt_cycleIndicator_eq hinter hT1 hT2
  have hkerΦ_eq : LinearMap.ker Φ = Submodule.span (ZMod 2) {w₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
    · intro w hw
      have h0 : zeroExt w.1.1.1 + zeroExt w.1.2.1 = 0 := by
        rw [hker_ext w]
        change zeroExt (Φ w).1 = 0
        rw [LinearMap.mem_ker.mp hw]
        simp
      have hsupp₁ : ∀ e : M₁.E, w.1.1.1 e ≠ 0 → (e : α) ∈ T := fun e he ↦ by
        by_contra heT
        have he2 : (e : α) ∉ M₂.E := fun h2 ↦ heT (hinter ▸ ⟨e.2, h2⟩)
        have hv := congr_fun h0 e.1
        simp only [Pi.add_apply, Pi.zero_apply, zeroExt_of_mem _ e.2, zeroExt_of_notMem _ he2,
          add_zero] at hv
        exact he hv
      have hx₁_eq := binaryCycleSpace_eq_smul_of_supp_subset_isCircuit hbin₁ hC₁
        (e₀ := ⟨e₀, hT1 he₀T⟩) he₀T w.1.1.2 hsupp₁
      let c : ZMod 2 := w.1.1.1 ⟨e₀, hT1 he₀T⟩
      have hx₂_eq : w.1.2.1 = c • t₂ := zeroExt_injective <| by
        ext a
        have hv := congr_fun h0 a
        rw [Pi.add_apply] at hv
        have hneg : ∀ u : ZMod 2, -u = u := by decide
        have ha2 : zeroExt w.1.2.1 a = zeroExt w.1.1.1 a := by
          rw [eq_neg_of_add_eq_zero_right hv, hneg]
        rw [ha2, hx₁_eq]
        change zeroExt (c • t₁) a = zeroExt (c • t₂) a
        rw [zeroExt_smul, zeroExt_smul, ht_ext]
      have hw_eq : w = c • w₀ := Subtype.ext (Prod.ext (Subtype.ext hx₁_eq) (Subtype.ext hx₂_eq))
      rw [hw_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton w₀))
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext e
      change zeroExt t₁ e.1 + zeroExt t₂ e.1 = 0
      rw [congr_fun ht_ext e.1]
      exact (by decide : ∀ u : ZMod 2, u + u = 0) _
  have hdimΔ := LinearMap.finrank_range_add_finrank_ker Δ
  rw [hrangeΔ, finrank_top, Module.finrank_pi, Set.fintypeCard_eq_ncard, hT3,
    Module.finrank_prod] at hdimΔ
  have hdimΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrangeΦ, finrank_top, hkerΦ_eq, finrank_span_singleton hw₀_ne] at hdimΦ
  have hcardE := h.ncard_ground_add_six
  have hrk1 := ofBinaryCycleSpace_rank_add_finrank Z₁
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₁] at hrk1
  have hrk2 := ofBinaryCycleSpace_rank_add_finrank Z₂
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin₂] at hrk2
  have hrk12 := ofBinaryCycleSpace_rank_add_finrank Z
  change (binarySum M₁ M₂).rank + Module.finrank (ZMod 2) ↥Z = (binarySum M₁ M₂).E.ncard at hrk12
  omega

end CoindepAndSumRanks

end Matroid
