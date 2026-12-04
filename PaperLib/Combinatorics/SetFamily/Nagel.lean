module

public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Tactic.Linarith

/-!
# Near-`k`-Cubes and Nagel's Generalization of Frankl's Union-Closed Sets Conjecture

This module develops *near-`k`-cubes* (`PaperLib.Finset.IsNearKCube`), the canonical open
`k`-element generalization of Frankl's union-closed sets conjecture proposed by Nicolas Nagel (2023)
(`PaperLib.Finset.NagelConjectureFor`, `PaperLib.Finset.NagelConjectureAt`,
`PaperLib.Finset.NagelConjecture`), equivalent formulations and ground-set transfers under standard
Lean axioms, unconditional special cases, and threshold- and hypothesis-sharpness results.

## Main declarations

* `PaperLib.Finset.IsNearKCube`, `PaperLib.Finset.isNearKCube_def`,
  `PaperLib.Finset.isNearKCube_iff`, `PaperLib.Finset.isNearKCube_iff_union_singleton`,
  `PaperLib.Finset.not_isNearKCube_empty`,
  `PaperLib.Finset.IsNearKCube.isUnionClosed`, `PaperLib.Finset.IsNearKCube.card_eq`,
  `PaperLib.Finset.IsNearKCube.biUnion_eq`, `PaperLib.Finset.IsNearKCube.card_biUnion_ge`,
  `PaperLib.Finset.IsNearKCube.memberFreq_of_mem_base`,
  `PaperLib.Finset.IsNearKCube.memberFreq_of_mem_sdiff`, `PaperLib.Finset.IsNearKCube.map`,
  `PaperLib.Finset.isNearKCube_image_map_iff`, `PaperLib.Finset.exists_isNearKCube`.
* `PaperLib.Finset.NagelConjectureFor`, `PaperLib.Finset.NagelConjectureAt`,
  `PaperLib.Finset.NagelConjecture`, `PaperLib.Finset.nagelConjectureFor_def`,
  `PaperLib.Finset.nagelConjectureFor_iff`, `PaperLib.Finset.nagelConjectureAt_def`,
  `PaperLib.Finset.nagelConjectureAt_iff`, `PaperLib.Finset.nagelConjecture_def`,
  `PaperLib.Finset.nagelConjecture_iff`.
* `PaperLib.Finset.nagelConjectureFor_iff_exists_finset`,
  `PaperLib.Finset.nagelConjectureFor_iff_real`,
  `PaperLib.Finset.nagelConjectureFor_one_iff_franklUnionClosedFor`,
  `PaperLib.Finset.nagelConjectureAt_one_iff_franklUnionClosedConjectureAt`,
  `PaperLib.Finset.nagelConjecture_implies_frankl`,
  `PaperLib.Finset.nagelConjectureFor_image_map_iff`, `PaperLib.Finset.nagelConjectureAt_mono`,
  `PaperLib.Finset.nagelConjectureAt_iff_fintype`,
  `PaperLib.Finset.nagelConjecture_iff_forall_type`,
  `PaperLib.Finset.NagelConjecture.nagelConjectureFor`.
* `PaperLib.Finset.nagelConjectureFor_zero`, `PaperLib.Finset.nagelConjectureAt_zero`,
  `PaperLib.Finset.nagelConjectureAt_of_lt`, `PaperLib.Finset.nagelConjectureAt_one_of_le_three`,
  `PaperLib.Finset.nagelConjectureAt_two_two`, `PaperLib.Finset.nagelConjectureFor_of_isNearKCube`,
  `PaperLib.Finset.isNearKCube_sharp_freq`, `PaperLib.Finset.IsNearKCube.not_exists_strict_freq`,
  `PaperLib.Finset.exists_not_nagelConjectureFor_not_isUnionClosed_fin_four`.

## References

* N. Nagel, *Notes on the union closed sets conjecture*, 2023.
* Y. Hu, "On the union-closed sets conjecture", *Discrete Math.* **346** (2023), no. 8, 113430,
  `doi:10.1016/j.disc.2023.113430`.
* H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", *Graphs Combin.*
  **31** (2015), no. 6, 2043–2074, `doi:10.1007/s00373-014-1515-0`.
* B. Poonen, "Union-closed families", *J. Combin. Theory Ser. A* **59** (1992), no. 2, 253–268,
  `doi:10.1016/0097-3165(92)90068-6`.
* I. Balla, B. Bollobás, and T. Eccles, "Union-closed families of sets", *J. Combin. Theory Ser. A*
  **120** (2013), no. 3, 531–544, `doi:10.1016/j.jcta.2012.10.005`.
-/

public section

open Finset

namespace PaperLib.Finset

section NearKCube

/-- A finite set family `ℱ` is a *near-`k`-cube* if there exist finite sets `K ⊂ U` with
`#K = k - 1` such that `ℱ = insert U K.powerset`. -/
def IsNearKCube {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∃ K U : Finset α, #K = k - 1 ∧ K ⊂ U ∧ ℱ = insert U K.powerset

/-- Definitional expansion of `PaperLib.Finset.IsNearKCube`. -/
theorem isNearKCube_def {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) :
    IsNearKCube k ℱ = (∃ K U : Finset α, #K = k - 1 ∧ K ⊂ U ∧ ℱ = insert U K.powerset) := by rfl

/-- Characterization of `PaperLib.Finset.IsNearKCube`. -/
theorem isNearKCube_iff {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} :
    IsNearKCube k ℱ ↔ ∃ K U : Finset α, #K = k - 1 ∧ K ⊂ U ∧ ℱ = insert U K.powerset := by
  rfl

/-- Alternative union-with-singleton characterization of `PaperLib.Finset.IsNearKCube`. -/
theorem isNearKCube_iff_union_singleton {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} :
    IsNearKCube k ℱ ↔ ∃ K U : Finset α, #K = k - 1 ∧ K ⊂ U ∧ ℱ = K.powerset ∪ {U} := by
  simp only [isNearKCube_iff, union_singleton]

/-- The empty set family is not a near-`k`-cube. -/
@[simp]
theorem not_isNearKCube_empty {α : Type*} [DecidableEq α] (k : ℕ) :
    ¬ IsNearKCube k (∅ : Finset (Finset α)) := by
  rintro ⟨K, U, _, _, hEq⟩
  exact notMem_empty U (hEq ▸ mem_insert_self U K.powerset)

/-- Every near-`k`-cube is union-closed. -/
theorem IsNearKCube.isUnionClosed {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsNearKCube k ℱ) : IsUnionClosed ℱ := by
  obtain ⟨K, U, _, hKU, rfl⟩ := hℱ
  rw [isUnionClosed_iff]
  intro A hA B hB
  rcases mem_insert.mp hA with hAU | hAK <;> rcases mem_insert.mp hB with hBU | hBK
  · subst hAU; subst hBU; simp
  · subst hAU
    rw [union_eq_left.mpr ((mem_powerset.mp hBK).trans hKU.subset)]
    exact mem_insert_self _ _
  · subst hBU
    rw [union_eq_right.mpr ((mem_powerset.mp hAK).trans hKU.subset)]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem
      (mem_powerset.mpr (union_subset (mem_powerset.mp hAK) (mem_powerset.mp hBK)))

/-- Any near-`k`-cube has cardinality `2 ^ (k - 1) + 1`. -/
theorem IsNearKCube.card_eq {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsNearKCube k ℱ) : #ℱ = 2 ^ (k - 1) + 1 := by
  obtain ⟨K, U, hK, hKU, rfl⟩ := hℱ
  have hU_notMem : U ∉ K.powerset := fun h ↦ hKU.not_subset (mem_powerset.mp h)
  rw [card_insert_of_notMem hU_notMem, card_powerset, hK]

/-- Any near-`k`-cube admits witnessing sets `K ⊂ U` with `#K = k - 1`, `ℱ = insert U K.powerset`,
and union support `ℱ.biUnion id = U`. -/
theorem IsNearKCube.biUnion_eq {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsNearKCube k ℱ) :
    ∃ K U : Finset α, #K = k - 1 ∧ K ⊂ U ∧ ℱ = insert U K.powerset ∧ ℱ.biUnion id = U := by
  obtain ⟨K, U, hK, hKU, rfl⟩ := hℱ
  refine ⟨K, U, hK, hKU, rfl, Subset.antisymm ?_ ?_⟩
  · refine biUnion_subset.mpr fun A hA ↦ ?_
    rcases mem_insert.mp hA with rfl | hA
    · exact Subset.rfl
    · exact (mem_powerset.mp hA).trans hKU.subset
  · exact subset_biUnion_of_mem id (mem_insert_self U K.powerset)

/-- For `1 ≤ k`, the union support of any near-`k`-cube has cardinality at least `k`. -/
theorem IsNearKCube.card_biUnion_ge {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) : k ≤ #(ℱ.biUnion id) := by
  obtain ⟨K, U, hK, hKU, _, hbi⟩ := hℱ.biUnion_eq
  rw [hbi]
  have hlt : #K < #U := card_lt_card hKU
  omega

/-- In a near-`k`-cube `ℱ = insert U K.powerset` (`K ⊂ U`), every base element `x ∈ K` has member
frequency `2 ^ (#K - 1) + 1`. -/
theorem IsNearKCube.memberFreq_of_mem_base {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {K U : Finset α} (hKU : K ⊂ U) (hℱ : ℱ = insert U K.powerset) {x : α} (hx : x ∈ K) :
    memberFreq ℱ x = 2 ^ (#K - 1) + 1 := by
  subst hℱ
  have hxU : x ∈ U := hKU.subset hx
  have hU_notMem : U ∉ K.powerset := fun h ↦ hKU.not_subset (mem_powerset.mp h)
  have hfilter : (insert U K.powerset).filter (x ∈ ·) =
      insert U ((K.erase x).powerset.image (insert x)) := by
    ext A
    simp only [mem_filter, mem_insert, mem_powerset, mem_image]
    constructor
    · rintro ⟨rfl | hAK, hxA⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨A.erase x, fun y hy ↦ ?_, insert_erase hxA⟩
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hAK (mem_of_mem_erase hy)⟩
    · rintro (rfl | ⟨B, hB, rfl⟩)
      · exact ⟨Or.inl rfl, hxU⟩
      · refine ⟨Or.inr fun y hy ↦ ?_, mem_insert_self x B⟩
        rcases mem_insert.mp hy with rfl | hyB
        · exact hx
        · exact mem_of_mem_erase (hB hyB)
  have hU_notMem_img : U ∉ (K.erase x).powerset.image (insert x) := by
    intro hU
    obtain ⟨B, hB, hBU⟩ := mem_image.mp hU
    apply hU_notMem
    rw [mem_powerset, ← hBU]
    intro y hy
    rcases mem_insert.mp hy with rfl | hyB
    · exact hx
    · exact mem_of_mem_erase (mem_powerset.mp hB hyB)
  have hinj : Set.InjOn (insert x) ((K.erase x).powerset : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hx1 : x ∉ B₁ := fun h ↦ notMem_erase x K (mem_powerset.mp hB₁ h)
    have hx2 : x ∉ B₂ := fun h ↦ notMem_erase x K (mem_powerset.mp hB₂ h)
    simpa [erase_insert hx1, erase_insert hx2] using congrArg (·.erase x) hEq
  rw [memberFreq_def, hfilter, card_insert_of_notMem hU_notMem_img,
    card_image_of_injOn hinj, card_powerset, card_erase_of_mem hx]

/-- In a near-`k`-cube `ℱ = insert U K.powerset` (`K ⊂ U`), every element `x ∈ U \ K` has member
frequency `1`. -/
theorem IsNearKCube.memberFreq_of_mem_sdiff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {K U : Finset α} (hKU : K ⊂ U) (hℱ : ℱ = insert U K.powerset) {x : α} (hx : x ∈ U \ K) :
    memberFreq ℱ x = 1 := by
  obtain ⟨hxU, hxK⟩ := mem_sdiff.mp hx
  subst hℱ
  have hfilter : (insert U K.powerset).filter (x ∈ ·) = {U} := by
    ext A
    simp only [mem_filter, mem_insert, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨rfl | hAK, hxA⟩
      · rfl
      · exact (hxK (hAK hxA)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hxU⟩
  rw [memberFreq_def, hfilter, card_singleton]

private lemma powerset_image_map {α β : Type*} [DecidableEq β]
    (K : Finset α) (e : α ↪ β) : K.powerset.image (map e) = (K.map e).powerset := by
  classical
  ext B
  simp only [mem_image, mem_powerset]
  constructor
  · rintro ⟨A, hAK, rfl⟩
    exact map_subset_map.mpr hAK
  · intro hB
    refine ⟨K.filter (fun x ↦ e x ∈ B), filter_subset _ _, ?_⟩
    ext y
    simp only [mem_map, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxB⟩, rfl⟩
      exact hxB
    · intro hyB
      obtain ⟨x, hxK, rfl⟩ := mem_map.mp (hB hyB)
      exact ⟨x, ⟨hxK, hyB⟩, rfl⟩

/-- Transporting a near-`k`-cube along an embedding `e : α ↪ β` yields a near-`k`-cube. -/
theorem IsNearKCube.map {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) (e : α ↪ β) :
    IsNearKCube k (ℱ.image (map e)) := by
  obtain ⟨K, U, hK, hKU, rfl⟩ := hℱ
  refine ⟨K.map e, U.map e, by simpa using hK, ?_, ?_⟩
  · rw [ssubset_iff_subset_ne]
    exact ⟨map_subset_map.mpr hKU.subset,
      fun hEq ↦ hKU.ne (map_injective e hEq)⟩
  · rw [image_insert, powerset_image_map]

/-- Injective ground-set transport preserves and reflects `PaperLib.Finset.IsNearKCube`. -/
@[simp]
theorem isNearKCube_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}
    {ℱ : Finset (Finset α)} (e : α ↪ β) :
    IsNearKCube k (ℱ.image (map e)) ↔ IsNearKCube k ℱ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  obtain ⟨K', U', hK', hKU', hEq⟩ := h
  have hU'_mem : U' ∈ ℱ.image (map e) := hEq ▸ mem_insert_self U' K'.powerset
  have hK'_mem : K' ∈ ℱ.image (map e) :=
    hEq ▸ mem_insert_of_mem (mem_powerset.mpr Subset.rfl)
  obtain ⟨U, _, rfl⟩ := mem_image.mp hU'_mem
  obtain ⟨K, _, rfl⟩ := mem_image.mp hK'_mem
  refine ⟨K, U, by simpa using hK', ?_, ?_⟩
  · rw [ssubset_iff_subset_ne]
    exact ⟨map_subset_map.mp hKU'.subset,
      fun hKU ↦ hKU'.ne (congrArg (map e) hKU)⟩
  · ext A
    have hiff : A ∈ ℱ ↔ A.map e ∈ ℱ.image (map e) := by
      simp only [mem_image]
      exact ⟨fun hA ↦ ⟨A, hA, rfl⟩, fun ⟨B, hB, hBA⟩ ↦ (map_injective e hBA) ▸ hB⟩
    rw [hiff, hEq, ← powerset_image_map, ← image_insert, mem_image]
    exact ⟨fun ⟨B, hB, hBA⟩ ↦ (map_injective e hBA) ▸ hB, fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- For every `k ≥ 1`, there exists a near-`k`-cube on `Fin k`. -/
theorem exists_isNearKCube {k : ℕ} (hk : 1 ≤ k) :
    ∃ ℱ : Finset (Finset (Fin k)), IsNearKCube k ℱ := by
  let top : Fin k := ⟨k - 1, by omega⟩
  let K : Finset (Fin k) := univ.erase top
  refine ⟨insert univ K.powerset, K, univ, ?_, ?_, rfl⟩
  · simp [K]
  · exact _root_.ssubset_iff_subset_ne.mpr ⟨subset_univ K, fun h ↦ by
      have : top ∈ K := h.symm ▸ mem_univ top
      exact notMem_erase top univ this⟩

end NearKCube

section ConjectureDefs

/-- Pointwise **Nagel `k`-Element Union-Closed Property** for a finite set family `ℱ`: if `ℱ` is
union-closed and `k ≤ #(ℱ.biUnion id)`, then there exists a subset `K ⊆ ℱ.biUnion id` of
cardinality `k` such that every `x ∈ K` satisfies `#ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x`
(N. Nagel, *Notes on the union closed sets conjecture*, 2023). -/
def NagelConjectureFor {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
    ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x

/-- Definitional expansion of `PaperLib.Finset.NagelConjectureFor`. -/
theorem nagelConjectureFor_def {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) :
    NagelConjectureFor k ℱ =
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
        ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x) := by
  rfl

/-- Characterization of `PaperLib.Finset.NagelConjectureFor`. -/
theorem nagelConjectureFor_iff {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} :
    NagelConjectureFor k ℱ ↔
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
        ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x) := by
  rfl

/-- **Nagel's Conjecture** at parameter `k : ℕ` and ambient ground-set size `n : ℕ`. -/
def NagelConjectureAt (k n : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n)), NagelConjectureFor k ℱ

/-- Definitional expansion of `PaperLib.Finset.NagelConjectureAt`. -/
theorem nagelConjectureAt_def (k n : ℕ) :
    NagelConjectureAt k n = (∀ ℱ : Finset (Finset (Fin n)), NagelConjectureFor k ℱ) := by rfl

/-- Characterization of `PaperLib.Finset.NagelConjectureAt`. -/
theorem nagelConjectureAt_iff (k n : ℕ) :
    NagelConjectureAt k n ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
          ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x := by
  rfl

/-- **Nagel's Union-Closed Sets Conjecture** (N. Nagel, *Notes on the union closed sets
conjecture*, 2023): `NagelConjectureAt k n` holds for every `k ≥ 1` and every `n : ℕ`. -/
def NagelConjecture : Prop := ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, NagelConjectureAt k n

/-- Definitional expansion of `PaperLib.Finset.NagelConjecture`. -/
theorem nagelConjecture_def :
    NagelConjecture = (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, NagelConjectureAt k n) := by rfl

/-- Characterization of `PaperLib.Finset.NagelConjecture`. -/
theorem nagelConjecture_iff :
    NagelConjecture ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
          ∃ K ⊆ ℱ.biUnion id, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x := by
  rfl

end ConjectureDefs

section Equivalences

/-- For `1 ≤ k`, the ambient support condition `K ⊆ ℱ.biUnion id` in
`PaperLib.Finset.NagelConjectureFor` is redundant and holds automatically from the frequency lower
bound. -/
theorem nagelConjectureFor_iff_exists_finset {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} :
    NagelConjectureFor k ℱ ↔
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
        ∃ K : Finset α, #K = k ∧ ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x) := by
  refine ⟨fun h huc hle ↦ ?_, fun h huc hle ↦ ?_⟩
  · obtain ⟨K, _, hKcard, hKfreq⟩ := h huc hle
    exact ⟨K, hKcard, hKfreq⟩
  · obtain ⟨K, hKcard, hKfreq⟩ := h huc hle
    have hbi_ne : (ℱ.biUnion id).Nonempty := card_pos.mp (le_trans hk hle)
    obtain ⟨x₀, hx₀⟩ := hbi_ne
    obtain ⟨A₀, hA₀, _⟩ := mem_biUnion.mp hx₀
    have hℱ_pos : 0 < #ℱ := card_pos.mpr ⟨A₀, hA₀⟩
    refine ⟨K, fun x hxK ↦ ?_, hKcard, hKfreq⟩
    have hfreq := hKfreq x hxK
    refine mem_biUnion_of_memberFreq_pos (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    rw [h0, mul_zero] at hfreq
    omega

/-- Real-valued frequency-threshold characterization of `PaperLib.Finset.NagelConjectureFor`. -/
theorem nagelConjectureFor_iff_real {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} :
    NagelConjectureFor k ℱ ↔
      (IsUnionClosed ℱ → k ≤ #(ℱ.biUnion id) →
        ∃ K ⊆ ℱ.biUnion id, #K = k ∧
          ∀ x ∈ K, (#ℱ : ℝ) / ((2 : ℝ) ^ (k - 1) + 1) ≤ (memberFreq ℱ x : ℝ)) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) + 1 := by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
  rw [nagelConjectureFor_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun K ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [div_le_iff₀ hk_pos]
  constructor
  · intro h
    have h' : (#ℱ : ℝ) ≤ ((2 ^ (k - 1) + 1 : ℕ) : ℝ) * (memberFreq ℱ x : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  · intro h
    have h' : (#ℱ : ℝ) ≤ ((2 ^ (k - 1) + 1) * memberFreq ℱ x : ℕ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-- At `k = 1`, `PaperLib.Finset.NagelConjectureFor` is equivalent to
`PaperLib.Finset.FranklUnionClosedFor`. -/
theorem nagelConjectureFor_one_iff_franklUnionClosedFor {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    NagelConjectureFor 1 ℱ ↔ FranklUnionClosedFor ℱ := by
  have hbi_iff : 1 ≤ #(ℱ.biUnion id) ↔ ∃ A ∈ ℱ, A.Nonempty := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨fun ⟨x, hx⟩ ↦ let ⟨A, hA, hxA⟩ := mem_biUnion.mp hx; ⟨A, hA, x, hxA⟩,
      fun ⟨A, hA, x, hx⟩ ↦ ⟨x, mem_biUnion.mpr ⟨A, hA, hx⟩⟩⟩
  have hex_iff :
      (∃ K ⊆ ℱ.biUnion id, #K = 1 ∧
        ∀ x ∈ K, #ℱ ≤ (2 ^ (1 - 1) + 1) * memberFreq ℱ x) ↔ HasAbundantElement ℱ := by
    rw [hasAbundantElement_iff]
    constructor
    · rintro ⟨K, hKsub, hKcard, hKfreq⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp hKcard
      have hxbi : x ∈ ℱ.biUnion id := hKsub (mem_singleton_self x)
      have hfreq := hKfreq x (mem_singleton_self x)
      norm_num at hfreq
      exact ⟨x, hxbi, hfreq⟩
    · rintro ⟨x, hxbi, hfreq⟩
      refine ⟨{x}, singleton_subset_iff.mpr hxbi, card_singleton x, fun y hy ↦ ?_⟩
      rw [mem_singleton.mp hy]
      simpa using hfreq
  simp only [nagelConjectureFor_iff, franklUnionClosedFor_iff, hbi_iff, hex_iff]

/-- At `k = 1` and any ambient ground-set size `n`, `NagelConjectureAt 1 n` is equivalent to
`FranklUnionClosedConjectureAt n`. -/
theorem nagelConjectureAt_one_iff_franklUnionClosedConjectureAt (n : ℕ) :
    NagelConjectureAt 1 n ↔ FranklUnionClosedConjectureAt n :=
  forall_congr' nagelConjectureFor_one_iff_franklUnionClosedFor

/-- Nagel's Conjecture implies Frankl's Union-Closed Sets Conjecture in Lean with standard
axioms. -/
theorem nagelConjecture_implies_frankl (h : NagelConjecture) : FranklUnionClosedConjecture :=
  fun n ↦ (nagelConjectureAt_one_iff_franklUnionClosedConjectureAt n).mp (h 1 le_rfl n)

private lemma biUnion_image_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    (ℱ.image (map e)).biUnion id = (ℱ.biUnion id).map e := by
  ext y
  simp only [mem_biUnion, mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
    obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact ⟨A.map e, ⟨A, hA, rfl⟩, mem_map_of_mem e hxA⟩

/-- Injective ground-set transport preserves and reflects `PaperLib.Finset.NagelConjectureFor`. -/
@[simp]
theorem nagelConjectureFor_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} {ℱ : Finset (Finset α)} (e : α ↪ β) :
    NagelConjectureFor k (ℱ.image (map e)) ↔ NagelConjectureFor k ℱ := by
  have hcard : #(ℱ.image (map e)) = #ℱ :=
    card_image_of_injective ℱ (map_injective e)
  have hbi : (ℱ.image (map e)).biUnion id = (ℱ.biUnion id).map e :=
    biUnion_image_map ℱ e
  have hcard_bi : #((ℱ.image (map e)).biUnion id) = #(ℱ.biUnion id) := by
    rw [hbi, card_map]
  have hex_iff :
      (∃ K' ⊆ (ℱ.image (map e)).biUnion id, #K' = k ∧
        ∀ y ∈ K', #(ℱ.image (map e)) ≤
          (2 ^ (k - 1) + 1) * memberFreq (ℱ.image (map e)) y) ↔
      (∃ K ⊆ ℱ.biUnion id, #K = k ∧
        ∀ x ∈ K, #ℱ ≤ (2 ^ (k - 1) + 1) * memberFreq ℱ x) := by
    rw [hbi, hcard]
    constructor
    · rintro ⟨K', hK'sub, hK'card, hK'freq⟩
      refine ⟨(ℱ.biUnion id).filter (fun x ↦ e x ∈ K'), filter_subset _ _, ?_, ?_⟩
      · have hmap_eq : ((ℱ.biUnion id).filter (fun x ↦ e x ∈ K')).map e = K' := by
          ext y
          simp only [mem_map, mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hxK'⟩, rfl⟩; exact hxK'
          · intro hyK'
            obtain ⟨x, hxbi, rfl⟩ := mem_map.mp (hK'sub hyK')
            exact ⟨x, ⟨hxbi, hyK'⟩, rfl⟩
        rw [← card_map, hmap_eq, hK'card]
      · intro x hx
        have hxK' : e x ∈ K' := (mem_filter.mp hx).2
        simpa [memberFreq_image_map] using hK'freq (e x) hxK'
    · rintro ⟨K, hKsub, hKcard, hKfreq⟩
      refine ⟨K.map e, map_subset_map.mpr hKsub, by simpa using hKcard, fun y hy ↦ ?_⟩
      obtain ⟨x, hxK, rfl⟩ := mem_map.mp hy
      simpa [memberFreq_image_map] using hKfreq x hxK
  simp only [nagelConjectureFor_iff, isUnionClosed_image_map_iff e, hcard_bi, hex_iff]

/-- `PaperLib.Finset.NagelConjectureAt` is antitone in the ambient ground-set size `n`. -/
theorem nagelConjectureAt_mono {k m n : ℕ} (hmn : m ≤ n) (hn : NagelConjectureAt k n) :
    NagelConjectureAt k m := fun ℱ ↦
  (nagelConjectureFor_image_map_iff (ℱ := ℱ) (Fin.castLEEmb hmn)).mp (hn _)

/-- Equivalence between `NagelConjectureAt k n` on `Fin n` and on any `n`-element type. -/
theorem nagelConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hn : Fintype.card α = n) :
    NagelConjectureAt k n ↔ ∀ ℱ : Finset (Finset α), NagelConjectureFor k ℱ := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  exact ⟨fun h ℱ ↦ (nagelConjectureFor_image_map_iff (ℱ := ℱ) e.toEmbedding).mp (h _),
    fun h ℱ ↦ (nagelConjectureFor_image_map_iff (ℱ := ℱ) e.symm.toEmbedding).mp (h _)⟩

private lemma exists_fin_family_image_map_eq {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ∃ (n : ℕ) (j : Fin n ↪ α) (ℱ' : Finset (Finset (Fin n))), ℱ'.image (map j) = ℱ := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin (Fintype.card ↥U) := Fintype.equivFin ↥U
  let j : Fin (Fintype.card ↥U) ↪ α :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let g : Finset α → Finset (Fin (Fintype.card ↥U)) := fun A ↦ univ.filter (fun i ↦ j i ∈ A)
  refine ⟨Fintype.card ↥U, j, ℱ.image g, ?_⟩
  have hmap : ∀ A ∈ ℱ, (g A).map j = A := fun A hA ↦ by
    ext x
    simp only [g, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hi, rfl⟩; exact hi
    · exact fun hxA ↦ ⟨e ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩⟩, by simpa [j] using hxA, by simp [j]⟩
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rw [hmap B hB]
    exact hB
  · exact fun hA ↦ ⟨g A, ⟨A, hA, rfl⟩, hmap A hA⟩

/-- **Universe-Polymorphic Ground-Set Equivalence**: `PaperLib.Finset.NagelConjecture` holds if and
only if `NagelConjectureFor k ℱ` holds for every `1 ≤ k` and every `ℱ : Finset (Finset α)` over
`α : Type u`. -/
theorem nagelConjecture_iff_forall_type.{u} :
    NagelConjecture ↔
      ∀ k : ℕ, 1 ≤ k → ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)),
        NagelConjectureFor k ℱ := by
  refine ⟨fun h k hk {α} _ ℱ ↦ ?_, fun h k hk n ℱ ↦
    (nagelConjectureFor_image_map_iff (ℱ := ℱ) (Equiv.ulift.{u}.symm.toEmbedding)).mp
      (h k hk _)⟩
  obtain ⟨n, j, ℱ', hℱ'⟩ := exists_fin_family_image_map_eq ℱ
  rw [← hℱ', nagelConjectureFor_image_map_iff]
  exact h k hk n ℱ'

/-- Conditional elimination of `PaperLib.Finset.NagelConjecture` over an arbitrary ground type
`α`. -/
theorem NagelConjecture.nagelConjectureFor {α : Type*} [DecidableEq α]
    (hconj : NagelConjecture) {k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset α)) :
    NagelConjectureFor k ℱ :=
  nagelConjecture_iff_forall_type.mp hconj k hk ℱ

end Equivalences

section SpecialCasesAndSharpness

/-- For `k = 0`, `NagelConjectureFor 0 ℱ` holds unconditionally via `K = ∅`. -/
@[simp]
theorem nagelConjectureFor_zero {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    NagelConjectureFor 0 ℱ := by
  intro _ _
  exact ⟨∅, empty_subset _, card_empty, fun _ hx ↦ (notMem_empty _ hx).elim⟩

/-- Unconditional validity of `PaperLib.Finset.NagelConjectureAt 0 n` for every `n : ℕ`. -/
@[simp]
theorem nagelConjectureAt_zero (n : ℕ) : NagelConjectureAt 0 n :=
  fun ℱ ↦ nagelConjectureFor_zero ℱ

/-- Whenever `n < k`, `PaperLib.Finset.NagelConjectureAt k n` holds vacuously. -/
theorem nagelConjectureAt_of_lt {k n : ℕ} (h : n < k) : NagelConjectureAt k n := by
  intro ℱ _ hle
  have hbi : #(ℱ.biUnion id) ≤ n := by
    simpa using card_le_univ (ℱ.biUnion id)
  omega

/-- Unconditional validity of `PaperLib.Finset.NagelConjectureAt 1 n` for every `n ≤ 3`. -/
theorem nagelConjectureAt_one_of_le_three {n : ℕ} (hn : n ≤ 3) : NagelConjectureAt 1 n :=
  (nagelConjectureAt_one_iff_franklUnionClosedConjectureAt n).mpr
    (franklUnionClosedConjectureAt_of_le_three hn)

/-- Unconditional validity of `PaperLib.Finset.NagelConjectureAt 2 2`. -/
theorem nagelConjectureAt_two_two : NagelConjectureAt 2 2 := by
  intro ℱ _ hle
  have hbi_le : #(ℱ.biUnion id) ≤ 2 := by
    simpa using card_le_univ (ℱ.biUnion id)
  have hbi_eq : ℱ.biUnion id = univ :=
    eq_univ_of_card (ℱ.biUnion id) (by simpa using (by omega : #(ℱ.biUnion id) = 2))
  refine ⟨univ, hbi_eq ▸ Subset.rfl, by simp, fun x _ ↦ ?_⟩
  have hsub : ℱ ⊆ (univ : Finset (Fin 2)).powerset :=
    fun A _ ↦ mem_powerset.mpr (subset_univ A)
  have hcard_le : #ℱ ≤ 4 := by
    have h := card_le_card hsub
    simpa using h
  by_cases hle3 : #ℱ ≤ 3
  · have hpos : 0 < memberFreq ℱ x := memberFreq_pos_iff.mpr (hbi_eq ▸ mem_univ x)
    norm_num
    omega
  · have hℱ_eq : ℱ = (univ : Finset (Fin 2)).powerset :=
      eq_of_subset_of_card_le hsub (by simpa using (by omega : 4 ≤ #ℱ))
    have hx_freq : 2 ≤ memberFreq ℱ x := by
      have h1 : ({x} : Finset (Fin 2)) ∈ ℱ := by
        rw [hℱ_eq, mem_powerset]
        exact subset_univ _
      have h2 : (univ : Finset (Fin 2)) ∈ ℱ := by
        rw [hℱ_eq, mem_powerset]
      have hne : ({x} : Finset (Fin 2)) ≠ univ := by
        intro hEq
        have hcard := congrArg card hEq
        simp at hcard
      exact one_lt_card.mpr ⟨{x}, mem_filter.mpr ⟨h1, mem_singleton_self x⟩,
        univ, mem_filter.mpr ⟨h2, mem_univ x⟩, hne⟩
    norm_num
    omega

/-- Every near-`k`-cube satisfies `PaperLib.Finset.NagelConjectureFor k`. -/
theorem nagelConjectureFor_of_isNearKCube {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) : NagelConjectureFor k ℱ := by
  intro _ hle
  obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq hle
  refine ⟨K, hKsub, hKcard, fun x hx ↦ ?_⟩
  have hpos : 0 < memberFreq ℱ x := memberFreq_pos_iff.mpr (hKsub hx)
  rw [hℱ.card_eq]
  exact Nat.le_mul_of_pos_right _ hpos

/-- **Threshold Sharpness of `PaperLib.Finset.NagelConjectureFor` on Near-`k`-Cubes**: for
`1 ≤ k`, every near-`k`-cube `ℱ = insert U K.powerset` (`#K = k - 1`, `K ⊂ U`) has
`(U \ K).Nonempty`, attains exact equality `#ℱ = (2 ^ (k - 1) + 1) * memberFreq ℱ x` at every
`x ∈ U \ K`, and admits no `k`-element set `K' : Finset α` with
`#ℱ < (2 ^ (k - 1) + 1) * memberFreq ℱ x` for all `x ∈ K'`. -/
theorem isNearKCube_sharp_freq {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} {K U : Finset α} (hK : #K = k - 1) (hKU : K ⊂ U)
    (hℱ : ℱ = insert U K.powerset) :
    (U \ K).Nonempty ∧
      (∀ x ∈ U \ K, #ℱ = (2 ^ (k - 1) + 1) * memberFreq ℱ x) ∧
      ¬ ∃ K' : Finset α, #K' = k ∧ ∀ x ∈ K', #ℱ < (2 ^ (k - 1) + 1) * memberFreq ℱ x := by
  have hnear : IsNearKCube k ℱ := ⟨K, U, hK, hKU, hℱ⟩
  have hcard : #ℱ = 2 ^ (k - 1) + 1 := hnear.card_eq
  have hbi : ℱ.biUnion id = U := by
    subst hℱ
    refine Subset.antisymm (biUnion_subset.mpr fun A hA ↦ ?_)
      (subset_biUnion_of_mem id (mem_insert_self U K.powerset))
    rcases mem_insert.mp hA with rfl | hA
    · exact Subset.rfl
    · exact (mem_powerset.mp hA).trans hKU.subset
  refine ⟨sdiff_nonempty.mpr hKU.not_subset, fun x hx ↦ ?_, ?_⟩
  · rw [hcard, IsNearKCube.memberFreq_of_mem_sdiff hKU hℱ hx, mul_one]
  · rintro ⟨K', hK'card, hstrict⟩
    have hnot_sub : ¬ K' ⊆ K := fun hsub ↦ by
      have hle := card_le_card hsub
      omega
    obtain ⟨x, hxK', hxK⟩ := not_subset.mp hnot_sub
    have hfreq_le : memberFreq ℱ x ≤ 1 := by
      by_cases hxU : x ∈ U
      · rw [IsNearKCube.memberFreq_of_mem_sdiff hKU hℱ (mem_sdiff.mpr ⟨hxU, hxK⟩)]
      · rw [memberFreq_eq_zero_of_notMem_biUnion (hbi ▸ hxU)]
        exact Nat.zero_le 1
    have hlt := hstrict x hxK'
    have hmul_le : (2 ^ (k - 1) + 1) * memberFreq ℱ x ≤ 2 ^ (k - 1) + 1 := by
      simpa using Nat.mul_le_mul_left (2 ^ (k - 1) + 1) hfreq_le
    omega

/-- For `1 ≤ k`, no near-`k`-cube admits a `k`-element set `K'` whose elements all have strictly
better-than-threshold frequency `#ℱ < (2 ^ (k - 1) + 1) * memberFreq ℱ x`. -/
theorem IsNearKCube.not_exists_strict_freq {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : IsNearKCube k ℱ) :
    ¬ ∃ K' : Finset α, #K' = k ∧ ∀ x ∈ K', #ℱ < (2 ^ (k - 1) + 1) * memberFreq ℱ x := by
  obtain ⟨K, U, hK, hKU, hℱeq⟩ := hℱ
  exact (isNearKCube_sharp_freq hk hK hKU hℱeq).2.2

/-- **Sharpness Witness (`ℱ = {{0}, {1}, {2}, {3}}` on `Fin 4`)**: the family of singletons on
`Fin 4` is not union-closed and satisfies `2 ≤ #(ℱ.biUnion id)`, yet admits no `2`-element subset
`K ⊆ ℱ.biUnion id` with `#ℱ ≤ 3 * memberFreq ℱ x` for all `x ∈ K`. -/
theorem exists_not_nagelConjectureFor_not_isUnionClosed_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)),
      ¬ IsUnionClosed ℱ ∧
        2 ≤ #(ℱ.biUnion id) ∧
        ¬ ∃ K ⊆ ℱ.biUnion id, #K = 2 ∧ ∀ x ∈ K, #ℱ ≤ 3 * memberFreq ℱ x := by
  let ℱ : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro huc
    have h0 : ({0} : Finset (Fin 4)) ∈ ℱ := by decide
    have h1 : ({1} : Finset (Fin 4)) ∈ ℱ := by decide
    have hmem : ({0} ∪ {1} : Finset (Fin 4)) ∈ ℱ := huc.union_mem h0 h1
    revert hmem
    decide
  · have hbi : #(ℱ.biUnion id) = 4 := by decide
    omega
  · rintro ⟨K, _, hK2, hfreq⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #K)
    have hall : ∀ y : Fin 4, memberFreq ℱ y = 1 := by
      simp only [ℱ, memberFreq_def]
      decide
    have hfx := hall x
    have hcard : #ℱ = 4 := by decide
    have hle := hfreq x hx
    omega

end SpecialCasesAndSharpness

end PaperLib.Finset
