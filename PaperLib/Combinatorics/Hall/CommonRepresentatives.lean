/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite

/-!
# Systems of Distinct and Common Representatives

This module establishes Hall's theorem for systems of distinct representatives (SDRs) of finite
families of possibly infinite sets and Hall's criterion for systems of common representatives
(SCRs) of two finite families of sets.

## Main results

* `Set.encard_le_biUnion_of_exists_sdr`: necessity of Hall's extended-cardinality condition for
  the existence of an SDR.
* `Set.exists_sdr_of_encard_le_biUnion`: Hall's SDR theorem for a finite family `A : ι → Set α` of
  arbitrary (possibly infinite) sets under `(I.card : ℕ∞) ≤ (⋃ i ∈ I, A i).encard`.
* `Set.exists_sdr_iff_encard_le_biUnion`: exact equivalence between the existence of an SDR and
  Hall's extended-cardinality condition.
* `Set.exists_sdr_of_card_le_ncard_biUnion`: specialization to finite sets using `Set.ncard`.
* `Set.card_le_intersecting_of_exists_scr`: necessity of Hall's intersecting-family condition for
  two finite families of sets.
* `Set.exists_scr_of_card_le_intersecting`: existence of an injective index assignment `σ : ι → κ`
  with `(A i ∩ B (σ i)).Nonempty` whenever every `I : Finset ι` meets at least `I.card` members
  of `B`.
* `Set.exists_scr_iff_card_le_intersecting`: exact equivalence for index-level SCRs.
* `Set.exists_common_representatives_of_pairwise_disjoint_right` and
  `Set.exists_common_representatives_of_pairwise_disjoint_left`: element-level systems of common
  representatives when one of the two families is pairwise disjoint.
* `Set.exists_bijective_scr_of_card_eq`: bijective index-level SCR when `|ι| = |κ|`.
* Positive and negative concrete witnesses on `ℕ` demonstrating SDRs with infinite sets, SDR
  failure when Hall's condition fails, and SCR existence and failure.
-/

public section

namespace Set

/-! ### Systems of Distinct Representatives for Possibly Infinite Sets -/

/-- Necessity of Hall's extended-cardinality condition: if `f : ι → α` is an injective system of
distinct representatives for `A : ι → Set α`, then for every finite index set `I`, the union
`⋃ i ∈ I, A i` has extended cardinality at least `I.card`. -/
theorem encard_le_biUnion_of_exists_sdr {ι α : Type*} {A : ι → Set α}
    (hf : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i) (I : Finset ι) :
    (I.card : ℕ∞) ≤ (⋃ i ∈ I, A i).encard := by
  obtain ⟨f, hinj, hmem⟩ := hf
  have hsub : f '' (I : Set ι) ⊆ ⋃ i ∈ I, A i := by
    rintro _ ⟨i, hi, rfl⟩
    exact Set.mem_biUnion hi (hmem i)
  calc
    (I.card : ℕ∞) = (I : Set ι).encard := (Set.encard_coe_eq_coe_finsetCard I).symm
    _ = (f '' (I : Set ι)).encard := (hinj.injOn.encard_image).symm
    _ ≤ (⋃ i ∈ I, A i).encard := Set.encard_le_encard hsub

/-- **Hall's theorem for finite families of possibly infinite sets.** Let `A : ι → Set α` be a
finite family of arbitrary sets. If every finite subset `I : Finset ι` satisfies
`(I.card : ℕ∞) ≤ (⋃ i ∈ I, A i).encard`, then `A` admits a system of distinct representatives
`f : ι → α`. -/
theorem exists_sdr_of_encard_le_biUnion {ι α : Type*} [Finite ι] (A : ι → Set α)
    (h : ∀ I : Finset ι, (I.card : ℕ∞) ≤ (⋃ i ∈ I, A i).encard) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  have := Fintype.ofFinite ι
  have htrunc : ∀ i : ι, ∃ t : Finset α, (t : Set α) ⊆ A i ∧
      ((A i).Infinite → t.card = Fintype.card ι) ∧
      ((A i).Finite → (t : Set α) = A i) := by
    intro i
    by_cases hfin : (A i).Finite
    · refine ⟨hfin.toFinset, by simp, fun hinf ↦ (hinf hfin).elim, fun _ ↦ by simp⟩
    · have hinf : (A i).Infinite := hfin
      obtain ⟨t, htA, htcard⟩ := hinf.exists_subset_card_eq (Fintype.card ι)
      exact ⟨t, htA, fun _ ↦ htcard, fun hf ↦ (hinf hf).elim⟩
  choose t ht_sub ht_inf ht_fin using htrunc
  have hhall : ∀ I : Finset ι, I.card ≤ (I.biUnion t).card := by
    intro I
    by_cases hex : ∃ i ∈ I, (A i).Infinite
    · obtain ⟨i, hiI, hinf⟩ := hex
      calc
        I.card ≤ Fintype.card ι := Finset.card_le_univ I
        _ = (t i).card := (ht_inf i hinf).symm
        _ ≤ (I.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hiI)
    · push Not at hex
      have hunion : ((I.biUnion t : Finset α) : Set α) = ⋃ i ∈ I, A i := by
        ext x
        simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
        refine exists_congr fun i ↦ and_congr_right fun hiI ↦ ?_
        rw [← Finset.mem_coe, ht_fin i (hex i hiI)]
      have hcard : (I.card : ℕ∞) ≤ ((I.biUnion t).card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard (I.biUnion t), hunion]
        exact h I
      exact Nat.cast_le.mp hcard
  obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨f, hinj, fun i ↦ ht_sub i (hmem i)⟩

/-- Hall's extended-cardinality criterion is both necessary and sufficient for a finite family of
possibly infinite sets to admit a system of distinct representatives. -/
theorem exists_sdr_iff_encard_le_biUnion {ι α : Type*} [Finite ι] (A : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i) ↔
      ∀ I : Finset ι, (I.card : ℕ∞) ≤ (⋃ i ∈ I, A i).encard :=
  ⟨encard_le_biUnion_of_exists_sdr, exists_sdr_of_encard_le_biUnion A⟩

/-- Specialization of `Set.exists_sdr_of_encard_le_biUnion` to finite sets expressed via
`Set.ncard`. -/
theorem exists_sdr_of_card_le_ncard_biUnion {ι α : Type*} [Finite ι] (A : ι → Set α)
    (hfin : ∀ i, (A i).Finite)
    (h : ∀ I : Finset ι, I.card ≤ (⋃ i ∈ I, A i).ncard) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  refine exists_sdr_of_encard_le_biUnion A fun I ↦ ?_
  have hIfin : (⋃ i ∈ I, A i).Finite := Set.Finite.biUnion I.finite_toSet fun i _ ↦ hfin i
  rw [← hIfin.cast_ncard_eq]
  exact Nat.cast_le.mpr (h I)

/-! ### Systems of Common Representatives -/

/-- Necessity of Hall's intersecting-family condition for an index-level system of common
representatives. -/
theorem card_le_intersecting_of_exists_scr {ι κ α : Type*} [Fintype κ]
    (A : ι → Set α) (B : κ → Set α)
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty]
    (hσ : ∃ σ : ι → κ, Function.Injective σ ∧ ∀ i, (A i ∩ B (σ i)).Nonempty)
    (I : Finset ι) :
    I.card ≤ (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card := by
  classical
  obtain ⟨σ, hinj, hne⟩ := hσ
  have hsub : I.image σ ⊆ Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty := by
    intro j hj
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨x, hxA, hxB⟩ := hne i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Set.mem_biUnion hiI hxA, hxB⟩
  calc
    I.card = (I.image σ).card := (Finset.card_image_of_injective I hinj).symm
    _ ≤ (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card :=
      Finset.card_le_card hsub

/-- **Hall's theorem for systems of common representatives (index form).** Given finite families
`A : ι → Set α` and `B : κ → Set α`, if for every `I : Finset ι` the union `⋃ i ∈ I, A i` meets
at least `I.card` sets `B j`, then there exists an injection `σ : ι → κ` such that
`(A i ∩ B (σ i)).Nonempty` for every `i`. -/
theorem exists_scr_of_card_le_intersecting {ι κ α : Type*} [Finite ι] [Fintype κ]
    (A : ι → Set α) (B : κ → Set α)
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty]
    (h : ∀ I : Finset ι, I.card ≤
      (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card) :
    ∃ σ : ι → κ, Function.Injective σ ∧ ∀ i, (A i ∩ B (σ i)).Nonempty := by
  classical
  let t : ι → Finset κ := fun i ↦ Finset.univ.filter fun j : κ ↦ (A i ∩ B j).Nonempty
  have hbiUnion : ∀ I : Finset ι,
      I.biUnion t = Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty := by
    intro I
    ext j
    simp only [t, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hiI, x, hxA, hxB⟩
      exact ⟨x, ⟨i, hiI, hxA⟩, hxB⟩
    · rintro ⟨x, ⟨i, hiI, hxA⟩, hxB⟩
      exact ⟨i, hiI, x, hxA, hxB⟩
  have hhall : ∀ I : Finset ι, I.card ≤ (I.biUnion t).card := fun I ↦ by
    rw [hbiUnion I]
    exact h I
  obtain ⟨σ, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨σ, hinj, fun i ↦ ?_⟩
  have hi := hmem i
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi

/-- Exact equivalence for index-level systems of common representatives of two finite families. -/
theorem exists_scr_iff_card_le_intersecting {ι κ α : Type*} [Finite ι] [Fintype κ]
    (A : ι → Set α) (B : κ → Set α)
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty] :
    (∃ σ : ι → κ, Function.Injective σ ∧ ∀ i, (A i ∩ B (σ i)).Nonempty) ↔
      ∀ I : Finset ι, I.card ≤
        (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card :=
  ⟨card_le_intersecting_of_exists_scr A B, exists_scr_of_card_le_intersecting A B⟩

/-- When `|ι| = |κ|`, Hall's intersecting-family condition yields a bijection `σ : ι → κ` pairing
every `A i` with an intersecting set `B (σ i)`. -/
theorem exists_bijective_scr_of_card_eq {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Set α) (B : κ → Set α) (hcard : Fintype.card ι = Fintype.card κ)
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty]
    (h : ∀ I : Finset ι, I.card ≤
      (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card) :
    ∃ σ : ι → κ, Function.Bijective σ ∧ ∀ i, (A i ∩ B (σ i)).Nonempty := by
  obtain ⟨σ, hinj, hne⟩ := exists_scr_of_card_le_intersecting A B h
  exact ⟨σ, (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, hcard⟩, hne⟩

/-- **Element-level SCR with a pairwise disjoint right family.** If `B : κ → Set α` is pairwise
disjoint and satisfies Hall's intersecting-family condition against `A : ι → Set α`, then there
exist an injective `f : ι → α` and an injective `σ : ι → κ` such that `f i ∈ A i ∩ B (σ i)` for
every `i`. -/
theorem exists_common_representatives_of_pairwise_disjoint_right {ι κ α : Type*}
    [Finite ι] [Fintype κ] (A : ι → Set α) (B : κ → Set α)
    (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty]
    (h : ∀ I : Finset ι, I.card ≤
      (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card) :
    ∃ (f : ι → α) (σ : ι → κ), Function.Injective f ∧ Function.Injective σ ∧
      ∀ i, f i ∈ A i ∧ f i ∈ B (σ i) := by
  obtain ⟨σ, hσ, hne⟩ := exists_scr_of_card_le_intersecting A B h
  choose f hfA hfB using hne
  refine ⟨f, σ, fun i₁ i₂ hfeq ↦ ?_, hσ, fun i ↦ ⟨hfA i, hfB i⟩⟩
  apply hσ
  by_contra hneσ
  exact Set.disjoint_left.mp (hB hneσ) (hfB i₁) (hfeq ▸ hfB i₂)

/-- **Element-level SCR with a pairwise disjoint left family.** If `A : ι → Set α` is pairwise
disjoint and satisfies Hall's intersecting-family condition against `B : κ → Set α`, then there
exist an injective `f : ι → α` and an injective `σ : ι → κ` such that `f i ∈ A i ∩ B (σ i)` for
every `i`. -/
theorem exists_common_representatives_of_pairwise_disjoint_left {ι κ α : Type*}
    [Finite ι] [Fintype κ] (A : ι → Set α) (B : κ → Set α)
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (A i₁) (A i₂))
    [∀ I : Finset ι, DecidablePred fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty]
    (h : ∀ I : Finset ι, I.card ≤
      (Finset.univ.filter fun j : κ ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty).card) :
    ∃ (f : ι → α) (σ : ι → κ), Function.Injective f ∧ Function.Injective σ ∧
      ∀ i, f i ∈ A i ∧ f i ∈ B (σ i) := by
  obtain ⟨σ, hσ, hne⟩ := exists_scr_of_card_le_intersecting A B h
  choose f hfA hfB using hne
  refine ⟨f, σ, fun i₁ i₂ hfeq ↦ ?_, hσ, fun i ↦ ⟨hfA i, hfB i⟩⟩
  by_contra hnei
  exact Set.disjoint_left.mp (hA hnei) (hfA i₁) (hfeq ▸ hfA i₂)

/-! ### Positive and Negative Witnesses -/

/-- Positive SDR witness: a three-set family on `ℕ` containing an infinite set that satisfies
Hall's extended-cardinality condition and therefore admits an SDR. -/
theorem exists_sdr_witness_infinite_nat :
    let A : Fin 3 → Set ℕ := fun i ↦ match i with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {0, 1}
      | ⟨2, _⟩ => Set.Ici 2
    (A 2).Infinite ∧ ∃ f : Fin 3 → ℕ, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  intro A
  have hinf : (A 2).Infinite := Set.Ici_infinite 2
  refine ⟨hinf, exists_sdr_of_encard_le_biUnion A fun I ↦ ?_⟩
  by_cases h2 : (2 : Fin 3) ∈ I
  · have hsub : A 2 ⊆ ⋃ i ∈ I, A i := Set.subset_biUnion_of_mem h2
    have htop : (⋃ i ∈ I, A i).encard = ⊤ := (hinf.mono hsub).encard_eq
    rw [htop]
    exact le_top
  · have hsub : I ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · simp
      · simp
      · exact (h2 hi).elim
      · omega
    by_cases h1 : (1 : Fin 3) ∈ I
    · have h01 : ({0, 1} : Set ℕ) ⊆ ⋃ i ∈ I, A i := Set.subset_biUnion_of_mem (u := A) h1
      have hcardI : I.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      calc
        (I.card : ℕ∞) ≤ (2 : ℕ∞) := by exact_mod_cast hcardI
        _ = ({0, 1} : Set ℕ).encard := by
          rw [Set.encard_pair (by decide : (0 : ℕ) ≠ 1)]
        _ ≤ (⋃ i ∈ I, A i).encard := Set.encard_le_encard h01
    · by_cases h0 : (0 : Fin 3) ∈ I
      · have hIeq : I = {0} := by
          ext i
          simp only [Finset.mem_singleton]
          refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ h0⟩
          have hi' := hsub hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          exact hi'.resolve_right fun h ↦ h1 (h ▸ hi)
        rw [hIeq]
        simp [A]
      · have hIeq : I = ∅ := by
          ext i
          simp only [Finset.notMem_empty, iff_false]
          intro hi
          have hi' := hsub hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          rcases hi' with rfl | rfl
          · exact h0 hi
          · exact h1 hi
        rw [hIeq]
        simp

/-- Negative SDR witness: two copies of `{0}` fail Hall's condition and admit no SDR. -/
theorem not_exists_sdr_witness_nat :
    let A : Fin 2 → Set ℕ := fun _ ↦ {0}
    ¬ ∃ f : Fin 2 → ℕ, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  intro A ⟨f, hinj, hmem⟩
  have h0 : f 0 = 0 := by simpa [A] using hmem 0
  have h1 : f 1 = 0 := by simpa [A] using hmem 1
  have h01 : (0 : Fin 2) = 1 := hinj (h0.trans h1.symm)
  exact absurd h01 (by decide)

/-- Positive SCR witness: two sets `{0, 2}` and `{0, 3}` on `ℕ` admit an element-level common
representative system with the pairwise-disjoint three-set family `{{0, 1}, {2, 3}, {4}}`. -/
theorem exists_scr_witness_nat :
    let A : Fin 2 → Set ℕ := fun i ↦ match i with
      | ⟨0, _⟩ => {0, 2}
      | ⟨1, _⟩ => {0, 3}
    let B : Fin 3 → Set ℕ := fun j ↦ match j with
      | ⟨0, _⟩ => {0, 1}
      | ⟨1, _⟩ => {2, 3}
      | ⟨2, _⟩ => {4}
    ∃ (f : Fin 2 → ℕ) (σ : Fin 2 → Fin 3), Function.Injective f ∧ Function.Injective σ ∧
      ∀ i, f i ∈ A i ∧ f i ∈ B (σ i) := by
  classical
  intro A B
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hij
    rw [Set.disjoint_left]
    rcases j₁ with ⟨_ | _ | _ | k₁, h₁⟩ <;> rcases j₂ with ⟨_ | _ | _ | k₂, h₂⟩ <;>
      simp_all [B] <;> omega
  refine exists_common_representatives_of_pairwise_disjoint_right A B hdisj fun I ↦ ?_
  have hsub2 : I.card ≤ 2 := Finset.card_le_univ I
  by_cases hI : I = ∅
  · simp [hI]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have hm0 : (0 : Fin 3) ∈
        Finset.univ.filter fun j : Fin 3 ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_, by simp [B]⟩
      refine Set.mem_biUnion hi₀ ?_
      rcases i₀ with ⟨_ | _ | k, hk⟩
      · simp [A]
      · simp [A]
      · omega
    have hm1 : (1 : Fin 3) ∈
        Finset.univ.filter fun j : Fin 3 ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases i₀ with ⟨_ | _ | k, hk⟩
      · exact ⟨2, Set.mem_biUnion hi₀ (by simp [A]), by simp [B]⟩
      · exact ⟨3, Set.mem_biUnion hi₀ (by simp [A]), by simp [B]⟩
      · omega
    have hpair : ({0, 1} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun j : Fin 3 ↦ ((⋃ i ∈ I, A i) ∩ B j).Nonempty := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    exact hsub2.trans (Finset.card_le_card hpair)

/-- Negative SCR witness: if every set in `A : Fin 2 → Set ℕ` is contained in `{0}` while only
`B 0` meets `{0}`, then no injective assignment `σ : Fin 2 → Fin 2` can pair each `A i` with an
intersecting `B (σ i)`. -/
theorem not_exists_scr_witness_nat :
    let A : Fin 2 → Set ℕ := fun _ ↦ {0}
    let B : Fin 2 → Set ℕ := fun j ↦ match j with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {1}
    ¬ ∃ σ : Fin 2 → Fin 2, Function.Injective σ ∧ ∀ i, (A i ∩ B (σ i)).Nonempty := by
  intro A B ⟨σ, hinj, hne⟩
  have hzero : ∀ i : Fin 2, σ i = 0 := by
    intro i
    obtain ⟨x, hxA, hxB⟩ := hne i
    have hx0 : x = 0 := by simpa [A] using hxA
    subst hx0
    rcases hσ : σ i with ⟨_ | _ | k, hk⟩
    · rfl
    · rw [hσ] at hxB
      simp [B] at hxB
    · omega
  have h01 : (0 : Fin 2) = 1 := hinj ((hzero 0).trans (hzero 1).symm)
  exact absurd h01 (by decide)

end Set
