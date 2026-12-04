/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.Families

/-!
# Furstenberg Family Duality and Cofinite Stability

This module develops duality for Furstenberg families of subsets of `ℕ`, the family
`furstenbergSyndetic` of additively syndetic sets, and cofinite intersection stability
(`IsCofiniteStableFamily`).

## Main definitions

- `PaperLib.Dynamics.furstenbergDual`: the dual family `𝒜* = {B ⊆ ℕ | ∀ A ∈ 𝒜, (B ∩ A).Nonempty}`
  (with membership characterization `mem_furstenbergDual_iff`).
- `PaperLib.Dynamics.furstenbergSyndetic`: the Furstenberg family of additively syndetic subsets of
  `ℕ` (with membership characterization `mem_furstenbergSyndetic_iff`).
- `PaperLib.Dynamics.IsCofiniteStableFamily`: predicate characterizing families closed under
  intersection with cofinite subsets of `ℕ` (with characterization `isCofiniteStableFamily_iff`).

## Main results

- **Duality algebra**: `furstenbergDual_mono_set`, `furstenbergDual_antitone`,
  `furstenbergDual_empty`, `furstenbergDual_union`, `univ_mem_furstenbergDual_iff`,
  `mem_furstenbergDual_iff_compl_notMem`, `isFurstenbergFamily_furstenbergDual`,
  `empty_notMem_furstenbergDual`, and `furstenbergDual_furstenbergDual`.
- **Canonical dual pairs and inclusions**: `isFurstenbergFamily_furstenbergSyndetic`,
  `empty_notMem_furstenbergSyndetic`, `univ_mem_furstenbergSyndetic`,
  `furstenbergDual_furstenbergInfinite`, `furstenbergDual_furstenbergCofinite`,
  `furstenbergDual_furstenbergThick`, `furstenbergDual_furstenbergSyndetic`,
  `furstenbergCofinite_subset_furstenbergSyndetic`,
  `furstenbergSyndetic_subset_furstenbergInfinite`, and `Ici_mem_furstenbergCofinite`.
- **Cofinite stability**: `isCofiniteStableFamily_iff_Ici`,
  `isCofiniteStableFamily_furstenbergInfinite`, `isCofiniteStableFamily_furstenbergCofinite`,
  `isCofiniteStableFamily_furstenbergThick`, `isCofiniteStableFamily_furstenbergSyndetic`,
  `furstenbergDual_cofiniteInter_simp`, `furstenbergDual_inter_Ici_iff`,
  `cofiniteInter_mem_iff_of_isUpperSet`, `inter_cofinite_mem_furstenbergInfinite_iff`,
  `inter_cofinite_mem_furstenbergSyndetic_iff`, `inter_cofinite_mem_furstenbergThick_iff`, and the
  principal-ultrafilter counterexample `not_isCofiniteStableFamily_principalZero`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, M. B. Porter
  Lectures, Princeton University Press, 1981, Chapters 2 and 9.
- E. Akin, *Recurrence in Topological Dynamics: Furstenberg Families and Ellis Actions*,
  University Series in Mathematics, Plenum Press, New York, 1997, Chapters 1–2.

## Tags

Furstenberg family, dual family, syndetic set, thick set, cofinite stability
-/

public section

open Filter Set

namespace PaperLib.Dynamics

open _root_.Dynamics

section FurstenbergDuality

/-- The dual Furstenberg family $\mathcal{A}^* = \{B \subseteq \mathbb{N} \mid \forall A \in
\mathcal{A},\, B \cap A \neq \emptyset\}$ of a family $\mathcal{A} \subseteq
\mathcal{P}(\mathbb{N})$. -/
@[expose] def furstenbergDual (𝒜 : Set (Set ℕ)) : Set (Set ℕ) :=
  {B : Set ℕ | ∀ A ∈ 𝒜, (B ∩ A).Nonempty}

/-- Membership characterization for `furstenbergDual`. -/
@[grind =]
lemma mem_furstenbergDual_iff {𝒜 : Set (Set ℕ)} {B : Set ℕ} :
    B ∈ furstenbergDual 𝒜 ↔ ∀ A ∈ 𝒜, (B ∩ A).Nonempty := Iff.rfl

/-- Upward closure of `furstenbergDual` in the set argument. -/
theorem furstenbergDual_mono_set {𝒜 : Set (Set ℕ)} {B₁ B₂ : Set ℕ}
    (hB : B₁ ⊆ B₂) (h₁ : B₁ ∈ furstenbergDual 𝒜) : B₂ ∈ furstenbergDual 𝒜 :=
  fun A hA ↦ (h₁ A hA).mono (Set.inter_subset_inter_left A hB)

/-- Antitonicity of `furstenbergDual` in the family argument. -/
@[gcongr]
theorem furstenbergDual_antitone {𝒜 ℬ : Set (Set ℕ)} (h : 𝒜 ⊆ ℬ) :
    furstenbergDual ℬ ⊆ furstenbergDual 𝒜 :=
  fun _ hB A hA ↦ hB A (h hA)

/-- The Furstenberg dual of the empty family is `Set.univ`. -/
@[simp]
theorem furstenbergDual_empty : furstenbergDual ∅ = Set.univ := by
  ext B
  simp [mem_furstenbergDual_iff]

/-- The Furstenberg dual turns binary unions of families into intersections. -/
@[simp]
theorem furstenbergDual_union (𝒜 ℬ : Set (Set ℕ)) :
    furstenbergDual (𝒜 ∪ ℬ) = furstenbergDual 𝒜 ∩ furstenbergDual ℬ := by
  ext B
  simp only [mem_furstenbergDual_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
    fun ⟨h₁, h₂⟩ A hA ↦ hA.elim (h₁ A) (h₂ A)⟩

/-- `Set.univ` belongs to `furstenbergDual 𝒜` iff every member of `𝒜` is nonempty. -/
theorem univ_mem_furstenbergDual_iff {𝒜 : Set (Set ℕ)} :
    Set.univ ∈ furstenbergDual 𝒜 ↔ ∀ A ∈ 𝒜, A.Nonempty := by
  simp only [mem_furstenbergDual_iff, Set.univ_inter]

/-- Complement characterization of the dual of any upper set:
$B \in \mathcal{A}^* \iff B^{\mathrm{c}} \notin \mathcal{A}$. -/
theorem mem_furstenbergDual_iff_compl_notMem {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsUpperSet 𝒜) {B : Set ℕ} :
    B ∈ furstenbergDual 𝒜 ↔ Bᶜ ∉ 𝒜 := by
  refine ⟨fun hB hBc ↦ ?_, fun hBc A hA ↦ ?_⟩
  · obtain ⟨n, hnB, hnBc⟩ := hB Bᶜ hBc
    exact hnBc hnB
  · by_contra hdisj
    have hsub : A ⊆ Bᶜ := fun n hnA hnB ↦ hdisj ⟨n, hnB, hnA⟩
    exact hBc (h𝒜 hsub hA)

/-- The dual of any nonempty family of subsets of $\mathbb{N}$ is a Furstenberg family. -/
theorem isFurstenbergFamily_furstenbergDual {𝒜 : Set (Set ℕ)} (hne : 𝒜.Nonempty) :
    IsFurstenbergFamily (furstenbergDual 𝒜) := by
  refine ⟨fun B₁ B₂ hB h₁ ↦ furstenbergDual_mono_set hB h₁, fun h0 ↦ ?_⟩
  obtain ⟨A, hA⟩ := hne
  obtain ⟨n, hn0, _⟩ := mem_furstenbergDual_iff.mp h0 A hA
  exact hn0

/-- The empty set does not belong to `furstenbergDual 𝒜` when `𝒜` is nonempty. -/
theorem empty_notMem_furstenbergDual {𝒜 : Set (Set ℕ)} (hne : 𝒜.Nonempty) :
    ∅ ∉ furstenbergDual 𝒜 :=
  (isFurstenbergFamily_furstenbergDual hne).notMem_empty

/-- Involution of `furstenbergDual` on any upper set: $(\mathcal{A}^*)^* = \mathcal{A}$. -/
theorem furstenbergDual_furstenbergDual {𝒜 : Set (Set ℕ)} (h𝒜 : IsUpperSet 𝒜) :
    furstenbergDual (furstenbergDual 𝒜) = 𝒜 := by
  ext B
  have hdual : IsUpperSet (furstenbergDual 𝒜) := fun _ _ hB h₁ ↦ furstenbergDual_mono_set hB h₁
  rw [mem_furstenbergDual_iff_compl_notMem hdual, mem_furstenbergDual_iff_compl_notMem h𝒜,
    compl_compl, not_not]

/-- The Furstenberg family $\mathcal{A}_{\mathrm{sy}}$ of additively syndetic subsets of
$\mathbb{N}$. -/
@[expose] def furstenbergSyndetic : Set (Set ℕ) :=
  {A : Set ℕ | Set.IsAddSyndeticSet A}

/-- Membership characterization for `furstenbergSyndetic`. -/
@[simp, grind =]
lemma mem_furstenbergSyndetic_iff {A : Set ℕ} :
    A ∈ furstenbergSyndetic ↔ Set.IsAddSyndeticSet A := Iff.rfl

/-- `furstenbergSyndetic` is a Furstenberg family. -/
theorem isFurstenbergFamily_furstenbergSyndetic :
    IsFurstenbergFamily furstenbergSyndetic :=
  ⟨fun _ _ hAB hA ↦ hA.mono hAB, Set.not_isAddSyndeticSet_empty⟩

/-- The empty set is not additively syndetic. -/
theorem empty_notMem_furstenbergSyndetic : ∅ ∉ furstenbergSyndetic :=
  isFurstenbergFamily_furstenbergSyndetic.notMem_empty

/-- `Set.univ` belongs to `furstenbergSyndetic`. -/
theorem univ_mem_furstenbergSyndetic : Set.univ ∈ furstenbergSyndetic :=
  Set.isAddSyndeticSet_univ

/-- The dual of `furstenbergInfinite` is `furstenbergCofinite`. -/
@[simp]
theorem furstenbergDual_furstenbergInfinite :
    furstenbergDual furstenbergInfinite = furstenbergCofinite := by
  ext B
  rw [mem_furstenbergDual_iff_compl_notMem isFurstenbergFamily_furstenbergInfinite.1,
    mem_furstenbergInfinite_iff, mem_furstenbergCofinite_iff, Set.not_infinite]

/-- The dual of `furstenbergCofinite` is `furstenbergInfinite`. -/
@[simp]
theorem furstenbergDual_furstenbergCofinite :
    furstenbergDual furstenbergCofinite = furstenbergInfinite := by
  rw [← furstenbergDual_furstenbergInfinite,
    furstenbergDual_furstenbergDual isFurstenbergFamily_furstenbergInfinite.1]

/-- The dual of `furstenbergThick` is `furstenbergSyndetic`. -/
@[simp]
theorem furstenbergDual_furstenbergThick :
    furstenbergDual furstenbergThick = furstenbergSyndetic := by
  ext B
  rw [mem_furstenbergDual_iff_compl_notMem isFurstenbergFamily_furstenbergThick.1,
    furstenbergThick_eq_isAddThickSet, Set.mem_ofPred_eq, mem_furstenbergSyndetic_iff,
    Set.isAddSyndeticSet_iff_not_isAddThickSet_compl]

/-- The dual of `furstenbergSyndetic` is `furstenbergThick`. -/
@[simp]
theorem furstenbergDual_furstenbergSyndetic :
    furstenbergDual furstenbergSyndetic = furstenbergThick := by
  rw [← furstenbergDual_furstenbergThick,
    furstenbergDual_furstenbergDual isFurstenbergFamily_furstenbergThick.1]

/-- Every cofinite subset of $\mathbb{N}$ is additively syndetic. -/
theorem furstenbergCofinite_subset_furstenbergSyndetic :
    furstenbergCofinite ⊆ furstenbergSyndetic := by
  rw [← furstenbergDual_furstenbergInfinite, ← furstenbergDual_furstenbergThick]
  exact furstenbergDual_antitone furstenbergThick_subset_furstenbergInfinite

/-- Every additively syndetic subset of $\mathbb{N}$ is infinite. -/
theorem furstenbergSyndetic_subset_furstenbergInfinite :
    furstenbergSyndetic ⊆ furstenbergInfinite := by
  rw [← furstenbergDual_furstenbergThick, ← furstenbergDual_furstenbergCofinite]
  exact furstenbergDual_antitone furstenbergCofinite_subset_furstenbergThick

/-- Every upper tail `Set.Ici N` belongs to `furstenbergCofinite`. -/
theorem Ici_mem_furstenbergCofinite (N : ℕ) : Set.Ici N ∈ furstenbergCofinite := by
  rw [mem_furstenbergCofinite_iff]
  have hcomp : (Set.Ici N)ᶜ = Set.Iio N := by ext n; simp
  rw [hcomp]
  exact Set.finite_lt_nat N

/-- A family $\mathcal{A} \subseteq \mathcal{P}(\mathbb{N})$ is *cofinite-stable* if
$A \cap C \in \mathcal{A}$ whenever $A \in \mathcal{A}$ and $C \in \mathcal{A}_{\mathrm{cf}}$. -/
@[expose] def IsCofiniteStableFamily (𝒜 : Set (Set ℕ)) : Prop :=
  ∀ A ∈ 𝒜, ∀ C ∈ furstenbergCofinite, A ∩ C ∈ 𝒜

/-- Equivalence characterization of `IsCofiniteStableFamily`. -/
@[grind =]
lemma isCofiniteStableFamily_iff {𝒜 : Set (Set ℕ)} :
    IsCofiniteStableFamily 𝒜 ↔ ∀ A ∈ 𝒜, ∀ C ∈ furstenbergCofinite, A ∩ C ∈ 𝒜 := Iff.rfl

/-- For an upper set $\mathcal{A}$, cofinite stability is equivalent to tail invariance
$A \cap [N, \infty) \in \mathcal{A}$ for all $N \in \mathbb{N}$. -/
theorem isCofiniteStableFamily_iff_Ici {𝒜 : Set (Set ℕ)} (h𝒜 : IsUpperSet 𝒜) :
    IsCofiniteStableFamily 𝒜 ↔ ∀ A ∈ 𝒜, ∀ N : ℕ, A ∩ Set.Ici N ∈ 𝒜 := by
  refine ⟨fun hcf A hA N ↦ hcf A hA (Set.Ici N) (Ici_mem_furstenbergCofinite N),
    fun htail A hA C hC ↦ ?_⟩
  rw [mem_furstenbergCofinite_iff] at hC
  let N : ℕ := hC.toFinset.sup id + 1
  have hsub : Set.Ici N ⊆ C := fun m hm ↦ by
    by_contra hmC
    have hle : m ≤ hC.toFinset.sup id := Finset.le_sup (f := id) (hC.mem_toFinset.mpr hmC)
    change m ≤ _ at hle
    have hmN : N ≤ m := hm
    omega
  exact h𝒜 (Set.inter_subset_inter_right A hsub) (htail A hA N)

/-- `furstenbergInfinite` is cofinite-stable. -/
theorem isCofiniteStableFamily_furstenbergInfinite :
    IsCofiniteStableFamily furstenbergInfinite := by
  rw [isCofiniteStableFamily_iff_Ici isFurstenbergFamily_furstenbergInfinite.1]
  intro A hA N
  rw [mem_furstenbergInfinite_iff] at hA ⊢
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨n, hnA, hnnot⟩ := hA.exists_notMem_finite (Set.finite_lt_nat (max M N + 1))
  rw [Set.mem_ofPred_eq, not_lt] at hnnot
  have hMN : M ≤ max M N := le_max_left M N
  have hNN : N ≤ max M N := le_max_right M N
  have hnN : N ≤ n := hNN.trans ((Nat.le_succ _).trans hnnot)
  have hle : n ≤ M := hM ⟨hnA, hnN⟩
  omega

/-- `furstenbergCofinite` is cofinite-stable. -/
theorem isCofiniteStableFamily_furstenbergCofinite :
    IsCofiniteStableFamily furstenbergCofinite := by
  intro A hA C hC
  rw [mem_furstenbergCofinite_iff] at hA hC ⊢
  rw [Set.compl_inter]
  exact hA.union hC

/-- `furstenbergThick` is cofinite-stable. -/
theorem isCofiniteStableFamily_furstenbergThick :
    IsCofiniteStableFamily furstenbergThick := by
  rw [isCofiniteStableFamily_iff_Ici isFurstenbergFamily_furstenbergThick.1]
  intro A hA N
  rw [mem_furstenbergThick_iff] at hA ⊢
  intro ℓ hℓ
  obtain ⟨n, _, hn⟩ := hA (N + ℓ) (by omega)
  refine ⟨n + N, ⟨hn ⟨Nat.le_add_right n N, by omega⟩, Nat.le_add_left N n⟩,
    fun k hk ↦ ?_⟩
  rcases Set.mem_Icc.mp hk with ⟨hk1, hk2⟩
  exact ⟨hn ⟨(Nat.le_add_right n N).trans hk1, hk2.trans_eq (Nat.add_assoc n N ℓ)⟩,
    (Nat.le_add_left N n).trans hk1⟩

/-- `furstenbergSyndetic` is cofinite-stable. -/
theorem isCofiniteStableFamily_furstenbergSyndetic :
    IsCofiniteStableFamily furstenbergSyndetic := by
  rw [isCofiniteStableFamily_iff_Ici isFurstenbergFamily_furstenbergSyndetic.1]
  intro A hA N
  have hinf : A.Infinite := furstenbergSyndetic_subset_furstenbergInfinite hA
  rw [mem_furstenbergSyndetic_iff, Set.isAddSyndeticSet_iff] at hA ⊢
  obtain ⟨F, hF⟩ := hA
  obtain ⟨a, haA, ha_not⟩ := hinf.exists_notMem_finite (Set.finite_lt_nat N)
  rw [Set.mem_ofPred_eq, not_lt] at ha_not
  refine ⟨F ∪ (Finset.range N).image (fun s ↦ a - s), fun s ↦ ?_⟩
  by_cases hs : s < N
  · refine ⟨a - s, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨s, Finset.mem_range.mpr hs, rfl⟩), ?_⟩
    have hadd : a - s + s = a := Nat.sub_add_cancel (by omega)
    rw [hadd]
    exact ⟨haA, ha_not⟩
  · obtain ⟨t, htF, hts⟩ := hF s
    exact ⟨t, Finset.mem_union_left _ htF, hts,
      le_trans (not_lt.mp hs) (Nat.le_add_left s t)⟩

/-- **Cofinite intersection simplification in Furstenberg duals**: for any cofinite-stable
family $\mathcal{A}$ and cofinite set $C \in \mathcal{A}_{\mathrm{cf}}$,
$B \cap C \in \mathcal{A}^* \iff B \in \mathcal{A}^*$. -/
theorem furstenbergDual_cofiniteInter_simp {𝒜 : Set (Set ℕ)}
    (hcf : IsCofiniteStableFamily 𝒜) {B C : Set ℕ} (hC : C ∈ furstenbergCofinite) :
    B ∩ C ∈ furstenbergDual 𝒜 ↔ B ∈ furstenbergDual 𝒜 := by
  refine ⟨fun hBC ↦ furstenbergDual_mono_set Set.inter_subset_left hBC, fun hB A hA ↦ ?_⟩
  obtain ⟨n, hnB, hnAC⟩ := hB (A ∩ C) (hcf A hA C hC)
  exact ⟨n, ⟨hnB, hnAC.2⟩, hnAC.1⟩

/-- Tail-interval specialization of `furstenbergDual_cofiniteInter_simp`. -/
theorem furstenbergDual_inter_Ici_iff {𝒜 : Set (Set ℕ)}
    (hcf : IsCofiniteStableFamily 𝒜) (B : Set ℕ) (N : ℕ) :
    B ∩ Set.Ici N ∈ furstenbergDual 𝒜 ↔ B ∈ furstenbergDual 𝒜 :=
  furstenbergDual_cofiniteInter_simp hcf (Ici_mem_furstenbergCofinite N)

/-- **Symmetric cofinite-intersection invariance**: for any cofinite-stable upper set
$\mathcal{A}$ and cofinite $C \in \mathcal{A}_{\mathrm{cf}}$,
$B \cap C \in \mathcal{A} \iff B \in \mathcal{A}$. -/
theorem cofiniteInter_mem_iff_of_isUpperSet {𝒜 : Set (Set ℕ)}
    (hcf : IsCofiniteStableFamily 𝒜) (h𝒜 : IsUpperSet 𝒜) {B C : Set ℕ}
    (hC : C ∈ furstenbergCofinite) :
    B ∩ C ∈ 𝒜 ↔ B ∈ 𝒜 :=
  ⟨fun hBC ↦ h𝒜 Set.inter_subset_left hBC, fun hB ↦ hcf B hB C hC⟩

/-- Intersecting with a cofinite set preserves infiniteness. -/
theorem inter_cofinite_mem_furstenbergInfinite_iff {B C : Set ℕ}
    (hC : C ∈ furstenbergCofinite) :
    B ∩ C ∈ furstenbergInfinite ↔ B ∈ furstenbergInfinite :=
  cofiniteInter_mem_iff_of_isUpperSet isCofiniteStableFamily_furstenbergInfinite
    isFurstenbergFamily_furstenbergInfinite.1 hC

/-- Intersecting with a cofinite set preserves additive syndeticity. -/
theorem inter_cofinite_mem_furstenbergSyndetic_iff {B C : Set ℕ}
    (hC : C ∈ furstenbergCofinite) :
    B ∩ C ∈ furstenbergSyndetic ↔ B ∈ furstenbergSyndetic :=
  cofiniteInter_mem_iff_of_isUpperSet isCofiniteStableFamily_furstenbergSyndetic
    isFurstenbergFamily_furstenbergSyndetic.1 hC

/-- Intersecting with a cofinite set preserves thickness. -/
theorem inter_cofinite_mem_furstenbergThick_iff {B C : Set ℕ}
    (hC : C ∈ furstenbergCofinite) :
    B ∩ C ∈ furstenbergThick ↔ B ∈ furstenbergThick :=
  cofiniteInter_mem_iff_of_isUpperSet isCofiniteStableFamily_furstenbergThick
    isFurstenbergFamily_furstenbergThick.1 hC

/-- Counterexample showing that cofinite stability is necessary for
`furstenbergDual_cofiniteInter_simp`: the principal ultrafilter $\{A \subseteq \mathbb{N} \mid
0 \in A\}$ is a Furstenberg family that is not cofinite-stable, and $\{0\}$ belongs to its dual
while $\{0\} \cap [1, \infty)$ does not. -/
theorem not_isCofiniteStableFamily_principalZero :
    let 𝒜 : Set (Set ℕ) := {A : Set ℕ | 0 ∈ A}
    IsFurstenbergFamily 𝒜 ∧ ¬ IsCofiniteStableFamily 𝒜 ∧
      ({0} : Set ℕ) ∈ furstenbergDual 𝒜 ∧
      ({0} : Set ℕ) ∩ Set.Ici 1 ∉ furstenbergDual 𝒜 := by
  dsimp only
  refine ⟨⟨fun A B hAB hA ↦ hAB hA, fun h0 ↦ h0⟩, fun hcf ↦ ?_,
    fun A hA ↦ ⟨0, Set.mem_singleton 0, hA⟩, fun hmem ↦ ?_⟩
  · have hmem : Set.univ ∩ Set.Ici 1 ∈ {A : Set ℕ | 0 ∈ A} :=
      hcf Set.univ trivial (Set.Ici 1) (Ici_mem_furstenbergCofinite 1)
    exact absurd hmem.2 (by decide)
  · obtain ⟨n, ⟨hn0, hn1⟩, _⟩ := hmem Set.univ trivial
    rw [Set.mem_singleton_iff] at hn0
    rw [hn0] at hn1
    exact absurd hn1 (by decide)

end FurstenbergDuality

end PaperLib.Dynamics

end
