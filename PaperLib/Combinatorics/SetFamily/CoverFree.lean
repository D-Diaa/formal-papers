module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cover-Free Set Families and the Erdős–Frankl–Füredi Threshold

This module develops the foundational theory of $r$-cover-free set families, their extremal
cardinality function $f(n, r)$, the Erdős–Frankl–Füredi threshold $T(r)$, the finite affine-plane
upper bound and its asymptotic consequence $T(r) \le (1 + o(1)) r^2$, the canonical open strong
Erdős–Frankl–Füredi conjecture, and the minimality preprocessing reductions at $n = T(r)$.

## Main declarations

- `Finset.IsCoverFree`, `Finset.coverFreeMax`, `Finset.coverFreeThreshold`: core definitions and
  complete `_def`/`_iff`/monotonicity/embedding-invariance/exact-small-value APIs.
- `Finset.affinePlaneLines`, `Finset.isCoverFree_affinePlaneLines`,
  `Finset.exists_isCoverFree_affinePlane`, `Finset.sq_lt_coverFreeMax_of_isPrimePow`: finite
  affine-plane construction yielding `T(r) ≤ q ^ 2` for every prime power `q > r`.
- `Finset.eventually_coverFreeThreshold_le_one_add_mul_sq`,
  `Finset.tendsto_coverFreeThreshold_div_sq_of_eventually_ge`: asymptotic upper bound
  `T(r) ≤ (1 + o(1)) r^2` and reduction of `T(r) / r^2 → 1` to the matching lower bound.
- `Finset.ErdosFranklFurediStrongConjecture`,
  `Finset.erdosFranklFurediStrongConjecture_implies_eq_of_isPrimePow`: open conjecture predicate
  and prime-power optimality corollary.
- `Finset.exists_isCoverFree_card_eq_succ_threshold`,
  `Finset.IsCoverFree.two_le_card_filter_mem_of_threshold`,
  `Finset.IsCoverFree.biUnion_id_eq_univ_of_threshold`,
  `Finset.IsCoverFree.succ_le_card_of_threshold`,
  `Finset.IsCoverFree.card_add_threshold_pred_le_threshold`,
  `Finset.IsCoverFree.card_lt_two_mul_of_threshold`: minimal-threshold preprocessing reductions.
-/

public section

namespace Finset

/-! ### Core Definitions and Basic API -/

section Core

/-- A finite set family `ℱ` is `r`-cover-free if every member `A ∈ ℱ` is nonempty and no member
is covered by the union of at most `r` other members of `ℱ`. -/
def IsCoverFree {α : Type*} (r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  (∀ A ∈ ℱ, A.Nonempty) ∧
    ∀ A ∈ ℱ, ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A) → ℬ.card ≤ r →
      ∃ x ∈ A, ∀ B ∈ ℬ, x ∉ B

/-- Definitional unfolding of `IsCoverFree`. -/
theorem isCoverFree_def {α : Type*} (r : ℕ) (ℱ : Finset (Finset α)) :
    ℱ.IsCoverFree r ↔
      (∀ A ∈ ℱ, A.Nonempty) ∧
        ∀ A ∈ ℱ, ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A) → ℬ.card ≤ r →
          ∃ x ∈ A, ∀ B ∈ ℬ, x ∉ B :=
  Iff.rfl

/-- Characterization of `IsCoverFree` using `Finset.erase` and `Finset.biUnion`. -/
theorem isCoverFree_iff {α : Type*} [DecidableEq α] {r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsCoverFree r ↔
      (∀ A ∈ ℱ, A.Nonempty) ∧
        ∀ A ∈ ℱ, ∀ ℬ ⊆ ℱ.erase A, ℬ.card ≤ r → ¬ A ⊆ ℬ.biUnion id := by
  rw [isCoverFree_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ forall_congr' fun ℬ ↦ ?_
  have hsub : (∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A) ↔ ℬ ⊆ ℱ.erase A := by
    simp [Finset.subset_iff, Finset.mem_erase, and_comm]
  have hcov : (∃ x ∈ A, ∀ B ∈ ℬ, x ∉ B) ↔ ¬ A ⊆ ℬ.biUnion id := by
    simp [Finset.subset_iff]
  rw [hsub, hcov]

/-- The empty family is `r`-cover-free for every `r`. -/
@[simp]
theorem isCoverFree_empty {α : Type*} (r : ℕ) : (∅ : Finset (Finset α)).IsCoverFree r :=
  ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩

/-- Every member of an `r`-cover-free family is nonempty. -/
theorem IsCoverFree.nonempty_of_mem {α : Type*} {r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r) {A : Finset α} (hA : A ∈ ℱ) : A.Nonempty :=
  hℱ.1 A hA

/-- Any subfamily of an `r`-cover-free family is `r`-cover-free. -/
theorem IsCoverFree.subset {α : Type*} {r : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r) (hsub : 𝒢 ⊆ ℱ) : 𝒢.IsCoverFree r :=
  ⟨fun A hA ↦ hℱ.1 A (hsub hA),
    fun A hA ℬ hℬ hcard ↦ hℱ.2 A (hsub hA) ℬ (fun B hB ↦ ⟨hsub (hℬ B hB).1, (hℬ B hB).2⟩) hcard⟩

/-- If `ℱ` is `r₂`-cover-free and `r₁ ≤ r₂`, then `ℱ` is `r₁`-cover-free. -/
theorem IsCoverFree.mono_left {α : Type*} {r₁ r₂ : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r₂) (hr : r₁ ≤ r₂) : ℱ.IsCoverFree r₁ :=
  ⟨hℱ.1, fun A hA ℬ hℬ hcard ↦ hℱ.2 A hA ℬ hℬ (hcard.trans hr)⟩

/-- A family is `0`-cover-free if and only if all its members are nonempty. -/
theorem isCoverFree_zero_iff {α : Type*} {ℱ : Finset (Finset α)} :
    ℱ.IsCoverFree 0 ↔ ∀ A ∈ ℱ, A.Nonempty := by
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun A hA ℬ _ hcard ↦ ?_⟩⟩
  have hℬ : ℬ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  obtain ⟨x, hx⟩ := hne A hA
  exact ⟨x, hx, by simp [hℬ]⟩

/-- A family is `1`-cover-free if and only if its members are nonempty and form a `⊆`-antichain. -/
theorem isCoverFree_one_iff {α : Type*} {ℱ : Finset (Finset α)} :
    ℱ.IsCoverFree 1 ↔ (∀ A ∈ ℱ, A.Nonempty) ∧ IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hne, hanti⟩ ↦ ⟨hne, ?_⟩⟩
  · intro A hA B hB hneAB hAB
    obtain ⟨x, hxA, hx⟩ := h.2 A hA {B} (fun C hC ↦ by
      rw [Finset.mem_singleton.mp hC]; exact ⟨hB, hneAB.symm⟩) (by simp)
    exact hx B (Finset.mem_singleton_self B) (hAB hxA)
  · intro A hA ℬ hℬ hcard
    rcases ℬ.eq_empty_or_nonempty with rfl | hℬne
    · obtain ⟨x, hx⟩ := hne A hA
      exact ⟨x, hx, by simp⟩
    · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hℬne))
      have hB := hℬ B (Finset.mem_singleton_self B)
      obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp (hanti hA hB.1 hB.2.symm)
      exact ⟨x, hxA, fun C hC ↦ by rwa [Finset.mem_singleton.mp hC]⟩

/-- Mapping a family along an embedding `f : α ↪ β` preserves and reflects `IsCoverFree`. -/
theorem isCoverFree_map_embedding_iff {α β : Type*} {r : ℕ} {ℱ : Finset (Finset α)}
    (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsCoverFree r ↔ ℱ.IsCoverFree r := by
  classical
  let F : Finset α ↪ Finset β := (Finset.mapEmbedding f).toEmbedding
  have hF_apply : ∀ A : Finset α, F A = A.map f := fun _ ↦ rfl
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · intro A hA
    exact Finset.map_nonempty.mp (h.1 (F A) (Finset.mem_map.mpr ⟨A, hA, rfl⟩))
  · intro A hA ℬ hℬ hcard
    have hℬ' : ∀ C ∈ ℬ.map F, C ∈ ℱ.map F ∧ C ≠ F A := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hC
      exact ⟨Finset.mem_map.mpr ⟨B, (hℬ B hB).1, rfl⟩, fun heq ↦ (hℬ B hB).2 (F.injective heq)⟩
    obtain ⟨y, hyA, hy⟩ := h.2 (F A) (Finset.mem_map.mpr ⟨A, hA, rfl⟩) (ℬ.map F) hℬ'
      (by simpa [Finset.card_map] using hcard)
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp (by rwa [hF_apply] at hyA)
    exact ⟨x, hxA, fun B hB hxB ↦
      hy (F B) (Finset.mem_map.mpr ⟨B, hB, rfl⟩) (Finset.mem_map.mpr ⟨x, hxB, rfl⟩)⟩
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hC
    exact Finset.map_nonempty.mpr (h.1 A hA)
  · intro C hC 𝒞 h𝒞 hcard
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hC
    let ℬ : Finset (Finset α) := ℱ.filter (fun B ↦ F B ∈ 𝒞)
    have hℬ_map : ℬ.map F = 𝒞 := by
      ext D
      simp only [ℬ, Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hFB⟩, heq⟩ ↦ heq ▸ hFB, fun hD ↦ ?_⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (h𝒞 D hD).1
      exact ⟨B, ⟨hB, hD⟩, rfl⟩
    have hℬ_mem : ∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A := fun B hB ↦ by
      rw [Finset.mem_filter] at hB
      exact ⟨hB.1, fun heq ↦ (h𝒞 (F B) hB.2).2 (congrArg F heq)⟩
    obtain ⟨x, hxA, hx⟩ := h.2 A hA ℬ hℬ_mem (by simpa [← hℬ_map, Finset.card_map] using hcard)
    refine ⟨f x, Finset.mem_map.mpr ⟨x, hxA, rfl⟩, fun D hD hfxD ↦ ?_⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (h𝒞 D hD).1
    obtain ⟨x', hx'B, hxx'⟩ := Finset.mem_map.mp (by rwa [hF_apply] at hfxD)
    exact hx B (Finset.mem_filter.mpr ⟨hB, hD⟩) (by rwa [← f.injective hxx'])

/-- Mapping an `r`-cover-free family along an embedding `f : α ↪ β` yields an `r`-cover-free
family. -/
theorem IsCoverFree.image_embedding {α β : Type*} {r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r) (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsCoverFree r :=
  (isCoverFree_map_embedding_iff f).mpr hℱ

/-- The family of singletons `{x}` for `x ∈ s` is `r`-cover-free for every `r`. -/
theorem isCoverFree_singletons {α : Type*} [DecidableEq α] (r : ℕ) (s : Finset α) :
    (s.image singleton).IsCoverFree r := by
  refine ⟨fun A hA ↦ ?_, fun A hA ℬ hℬ _ ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.singleton_nonempty x
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨x, Finset.mem_singleton_self x, fun B hB hxB ↦ ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hℬ B hB).1
    exact (hℬ {y} hB).2 (by rw [Finset.mem_singleton.mp hxB])

/-- Nontrivial positive and negative witnesses for `IsCoverFree` on `Fin 2`. -/
theorem exists_isCoverFree_and_not_isCoverFree_fin_two (r : ℕ) :
    (∃ ℱ : Finset (Finset (Fin 2)), ℱ.IsCoverFree r ∧ ℱ.card = 2) ∧
      (∃ ℱ : Finset (Finset (Fin 2)), (∀ A ∈ ℱ, A.Nonempty) ∧ ¬ ℱ.IsCoverFree 1) ∧
      (∃ ℱ : Finset (Finset (Fin 2)), ¬ ℱ.IsCoverFree r) := by
  refine ⟨?_, ?_, ⟨{∅}, fun h ↦ Finset.not_nonempty_empty (h.1 ∅ (Finset.mem_singleton_self ∅))⟩⟩
  · refine ⟨(Finset.univ : Finset (Fin 2)).image singleton, isCoverFree_singletons r _, ?_⟩
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]; simp
  · refine ⟨{{(0 : Fin 2)}, {(0 : Fin 2), 1}}, fun A hA ↦ ?_, fun h ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> simp
    · have h0 : ({(0 : Fin 2)} : Finset (Fin 2)) ∈
          ({{(0 : Fin 2)}, {(0 : Fin 2), 1}} : Finset (Finset (Fin 2))) := by simp
      have h01 : ({(0 : Fin 2), 1} : Finset (Fin 2)) ∈
          ({{(0 : Fin 2)}, {(0 : Fin 2), 1}} : Finset (Finset (Fin 2))) := by simp
      exact (isCoverFree_one_iff.mp h).2 h0 h01 (by decide) (by decide)

/-- On `Fin 4`, the `2`-element subsets form a `1`-cover-free family of cardinality `6 > 4`. -/
theorem exists_isCoverFree_gt_card_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)), ℱ.IsCoverFree 1 ∧ ℱ.card = 6 := by
  refine ⟨Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)), ?_, by decide⟩
  rw [isCoverFree_one_iff]
  refine ⟨fun A hA ↦ Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hA).2]; omega),
    fun A hA B hB hne hsub ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

end Core

/-! ### Extremal Function `coverFreeMax` -/

section ExtremalFunction

/-- The extremal cover-free number `f(n, r)`: the maximum cardinality of an `r`-cover-free family
of subsets of `Fin n`. -/
noncomputable def coverFreeMax (n r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = k}

/-- Definitional unfolding of `coverFreeMax`. -/
theorem coverFreeMax_def (n r : ℕ) :
    coverFreeMax n r =
      sSup {k : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = k} := by
  rfl

private theorem coverFreeMax_set_bddAbove (n r : ℕ) :
    BddAbove {k : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = k} :=
  ⟨Fintype.card (Finset (Fin n)), by rintro k ⟨ℱ, _, rfl⟩; exact Finset.card_le_univ ℱ⟩

private theorem coverFreeMax_set_nonempty (n r : ℕ) :
    {k : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = k}.Nonempty :=
  ⟨0, ∅, isCoverFree_empty r, Finset.card_empty⟩

/-- Every `r`-cover-free family on `Fin n` has cardinality at most `coverFreeMax n r`. -/
theorem IsCoverFree.card_le_coverFreeMax_fin {n r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsCoverFree r) : ℱ.card ≤ coverFreeMax n r :=
  le_csSup (coverFreeMax_set_bddAbove n r) ⟨ℱ, hℱ, rfl⟩

/-- Every `r`-cover-free family on a finite type `α` of cardinality `n` has cardinality at most
`coverFreeMax n r`. -/
theorem IsCoverFree.card_le_coverFreeMax {α : Type*} [Fintype α] {n r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsCoverFree r) (hn : Fintype.card α = n) :
    ℱ.card ≤ coverFreeMax n r := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  simpa [Finset.card_map] using (hℱ.image_embedding e.toEmbedding).card_le_coverFreeMax_fin

/-- There exists an `r`-cover-free family on `Fin n` attaining cardinality `coverFreeMax n r`. -/
theorem exists_isCoverFree_card_eq_coverFreeMax (n r : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = coverFreeMax n r :=
  Nat.sSup_mem (coverFreeMax_set_nonempty n r) (coverFreeMax_set_bddAbove n r)

/-- `k ≤ coverFreeMax n r` holds if and only if there exists an `r`-cover-free family on `Fin n`
of cardinality `k`. -/
theorem le_coverFreeMax_iff {n r k : ℕ} :
    k ≤ coverFreeMax n r ↔
      ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = k := by
  refine ⟨fun hk ↦ ?_, fun ⟨ℱ, hℱ, hcard⟩ ↦ hcard ▸ hℱ.card_le_coverFreeMax_fin⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_coverFreeMax n r
  obtain ⟨𝒢, h𝒢sub, h𝒢card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hk)
  exact ⟨𝒢, hℱ.subset h𝒢sub, h𝒢card⟩

/-- The family of all singletons shows `n ≤ coverFreeMax n r`. -/
theorem le_coverFreeMax_self (n r : ℕ) : n ≤ coverFreeMax n r := by
  have h := (isCoverFree_singletons r (Finset.univ : Finset (Fin n))).card_le_coverFreeMax_fin
  rwa [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
    Fintype.card_fin] at h

/-- `coverFreeMax n r` is antitone in `r`. -/
theorem coverFreeMax_anti_right {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    coverFreeMax n r₂ ≤ coverFreeMax n r₁ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_coverFreeMax n r₂
  exact hcard ▸ (hℱ.mono_left hr).card_le_coverFreeMax_fin

/-- Adjoining a new ground element and its singleton increases `coverFreeMax` by at least `1`. -/
theorem coverFreeMax_succ_ge (n r : ℕ) : coverFreeMax n r + 1 ≤ coverFreeMax (n + 1) r := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_coverFreeMax n r
  let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  let ℱ' : Finset (Finset (Fin (n + 1))) := ℱ.map (Finset.mapEmbedding f).toEmbedding
  have hℱ' : ℱ'.IsCoverFree r := hℱ.image_embedding f
  have hlast_notMem : ∀ A ∈ ℱ', Fin.last n ∉ A := fun A hA hmem ↦ by
    obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
    exact Fin.castSucc_ne_last x hx
  have hsing_notMem : {Fin.last n} ∉ ℱ' := fun h ↦
    hlast_notMem {Fin.last n} h (Finset.mem_singleton_self _)
  let 𝒢 : Finset (Finset (Fin (n + 1))) := insert {Fin.last n} ℱ'
  have h𝒢 : 𝒢.IsCoverFree r := by
    refine ⟨fun A hA ↦ ?_, fun A hA ℬ hℬ hℬcard ↦ ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact Finset.singleton_nonempty _
      · exact hℱ'.1 A hA'
    · rcases Finset.mem_insert.mp hA with rfl | hA'
      · refine ⟨Fin.last n, Finset.mem_singleton_self _, fun B hB ↦ ?_⟩
        rcases Finset.mem_insert.mp (hℬ B hB).1 with rfl | hB'
        · exact ((hℬ _ hB).2 rfl).elim
        · exact hlast_notMem B hB'
      · let ℬ' : Finset (Finset (Fin (n + 1))) := ℬ.erase {Fin.last n}
        have hℬ'_mem : ∀ B ∈ ℬ', B ∈ ℱ' ∧ B ≠ A := fun B hB ↦ by
          rw [Finset.mem_erase] at hB
          rcases Finset.mem_insert.mp (hℬ B hB.2).1 with rfl | hB'
          · exact (hB.1 rfl).elim
          · exact ⟨hB', (hℬ B hB.2).2⟩
        obtain ⟨x, hxA, hx⟩ := hℱ'.2 A hA' ℬ' hℬ'_mem (Finset.card_erase_le.trans hℬcard)
        refine ⟨x, hxA, fun B hB hxB ↦ ?_⟩
        by_cases hBlast : B = {Fin.last n}
        · subst hBlast
          exact hlast_notMem A hA' (Finset.mem_singleton.mp hxB ▸ hxA)
        · exact hx B (Finset.mem_erase.mpr ⟨hBlast, hB⟩) hxB
  have h𝒢card : 𝒢.card = coverFreeMax n r + 1 := by
    rw [Finset.card_insert_of_notMem hsing_notMem, Finset.card_map, hcard]
  exact h𝒢card ▸ h𝒢.card_le_coverFreeMax_fin

/-- If `n < coverFreeMax n r`, then `n + 1 < coverFreeMax (n + 1) r`. -/
theorem coverFreeMax_step_gt {n r : ℕ} (h : n < coverFreeMax n r) :
    n + 1 < coverFreeMax (n + 1) r :=
  lt_of_lt_of_le (Nat.add_lt_add_right h 1) (coverFreeMax_succ_ge n r)

/-- Monotonicity of the strict inequality `n < coverFreeMax n r` in `n`. -/
theorem coverFreeMax_gt_of_le {n₀ n r : ℕ} (h : n₀ < coverFreeMax n₀ r) (hle : n₀ ≤ n) :
    n < coverFreeMax n r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact coverFreeMax_step_gt ih

end ExtremalFunction

/-! ### Finite Affine-Plane Construction -/

section AffinePlane

section AffineHelpers

variable {K : Type*} [Field K] [Fintype K]

private def affineNonVertLine (a b : K) : Finset (K × K) :=
  Finset.univ.map ⟨fun x : K ↦ (x, a * x + b), fun _ _ h ↦ (Prod.mk.inj h).1⟩

omit [Field K] in
private def affineVertLine (c : K) : Finset (K × K) :=
  Finset.univ.map ⟨fun y : K ↦ (c, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private theorem mem_affineNonVertLine {a b x y : K} :
    (x, y) ∈ affineNonVertLine a b ↔ y = a * x + b := by
  rw [affineNonVertLine, Finset.mem_map]
  exact ⟨fun ⟨_, _, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl,
    fun h ↦ ⟨x, Finset.mem_univ _, Prod.ext rfl h.symm⟩⟩

omit [Field K] in
private theorem mem_affineVertLine {c x y : K} :
    (x, y) ∈ affineVertLine c ↔ x = c := by
  rw [affineVertLine, Finset.mem_map]
  exact ⟨fun ⟨_, _, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl,
    fun h ↦ ⟨y, Finset.mem_univ _, Prod.ext h.symm rfl⟩⟩

private theorem affineNonVertLine_injective :
    Function.Injective (fun p : K × K ↦ affineNonVertLine p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only at h
  have hb : b₁ = b₂ := by
    simpa [mem_affineNonVertLine] using (show (0, b₁) ∈ affineNonVertLine a₂ b₂ by
      rw [← h, mem_affineNonVertLine]; simp)
  have h1 : (1, a₁ + b₁) ∈ affineNonVertLine a₂ b₂ := by rw [← h, mem_affineNonVertLine]; simp
  rw [mem_affineNonVertLine, mul_one, hb] at h1
  exact Prod.ext (add_right_cancel h1) hb

private theorem affineVertLine_injective :
    Function.Injective (affineVertLine (K := K)) := fun c₁ c₂ h ↦
  mem_affineVertLine.mp (show (c₁, (0 : K)) ∈ affineVertLine c₂ by rw [← h, mem_affineVertLine])

private theorem affineNonVertLine_ne_affineVertLine (a b c : K) :
    affineNonVertLine a b ≠ affineVertLine c := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : K, x ≠ c := by
    by_cases hc : (0 : K) = c
    · exact ⟨1, fun h1 ↦ one_ne_zero (h1.trans hc.symm)⟩
    · exact ⟨0, hc⟩
  exact hx (mem_affineVertLine.mp (show (x, a * x + b) ∈ affineVertLine c by
    rw [← h, mem_affineNonVertLine]))

end AffineHelpers

/-- The family of all affine lines (both non-vertical and vertical) in the affine plane `K × K`
over a finite field `K`. -/
def affinePlaneLines (K : Type*) [Field K] [Fintype K] : Finset (Finset (K × K)) :=
  ((Finset.univ : Finset (K × K)).map
    ⟨fun p : K × K ↦ affineNonVertLine p.1 p.2, affineNonVertLine_injective⟩).disjUnion
    ((Finset.univ : Finset K).map ⟨affineVertLine, affineVertLine_injective⟩)
    (by
      rw [Finset.disjoint_left]
      intro L hL1 hL2
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_map.mp hL1
      obtain ⟨c, _, heq⟩ := Finset.mem_map.mp hL2
      exact affineNonVertLine_ne_affineVertLine a b c heq.symm)

/-- The affine plane over a finite field `K` of order `q` has `q ^ 2 + q` lines. -/
theorem card_affinePlaneLines (K : Type*) [Field K] [Fintype K] :
    (affinePlaneLines K).card = Fintype.card K ^ 2 + Fintype.card K := by
  simp [affinePlaneLines, sq]

private theorem mem_affinePlaneLines_iff {K : Type*} [Field K] [Fintype K] {L : Finset (K × K)} :
    L ∈ affinePlaneLines K ↔
      (∃ a b : K, L = affineNonVertLine a b) ∨ ∃ c : K, L = affineVertLine c := by
  simp only [affinePlaneLines, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Prod.exists, eq_comm]

private theorem card_eq_of_mem_affinePlaneLines {K : Type*} [Field K] [Fintype K]
    {L : Finset (K × K)} (hL : L ∈ affinePlaneLines K) : L.card = Fintype.card K := by
  rcases mem_affinePlaneLines_iff.mp hL with ⟨a, b, rfl⟩ | ⟨c, rfl⟩
  · simp [affineNonVertLine]
  · simp [affineVertLine]

private theorem affinePlaneLines_inter_subsingleton {K : Type*} [Field K] [Fintype K]
    {L₁ L₂ : Finset (K × K)}
    (hL₁ : L₁ ∈ affinePlaneLines K) (hL₂ : L₂ ∈ affinePlaneLines K) (hne : L₁ ≠ L₂)
    {p₁ p₂ : K × K} (hp₁ : p₁ ∈ L₁ ∧ p₁ ∈ L₂) (hp₂ : p₂ ∈ L₁ ∧ p₂ ∈ L₂) :
    p₁ = p₂ := by
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  rcases mem_affinePlaneLines_iff.mp hL₁ with ⟨a₁, b₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
  rcases mem_affinePlaneLines_iff.mp hL₂ with ⟨a₂, b₂, rfl⟩ | ⟨c₂, rfl⟩
  · rw [mem_affineNonVertLine, mem_affineNonVertLine] at hp₁ hp₂
    have ha : a₁ ≠ a₂ := fun ha ↦ by
      subst ha; exact hne (by rw [add_left_cancel (hp₁.1.symm.trans hp₁.2)])
    have hx : x₁ = x₂ := by
      have h1 : (a₁ - a₂) * x₁ = b₂ - b₁ := by
        rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm b₂]; exact hp₁.1.symm.trans hp₁.2
      have h2 : (a₁ - a₂) * x₂ = b₂ - b₁ := by
        rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm b₂]; exact hp₂.1.symm.trans hp₂.2
      exact mul_left_cancel₀ (sub_ne_zero.mpr ha) (h1.trans h2.symm)
    subst hx; exact Prod.ext rfl (hp₁.1.trans hp₂.1.symm)
  · rw [mem_affineNonVertLine, mem_affineVertLine] at hp₁ hp₂
    have hx : x₁ = x₂ := hp₁.2.trans hp₂.2.symm
    subst hx; exact Prod.ext rfl (hp₁.1.trans hp₂.1.symm)
  · rw [mem_affineVertLine, mem_affineNonVertLine] at hp₁ hp₂
    have hx : x₁ = x₂ := hp₁.1.trans hp₂.1.symm
    subst hx; exact Prod.ext rfl (hp₁.2.trans hp₂.2.symm)
  · rw [mem_affineVertLine, mem_affineVertLine] at hp₁
    exact (hne (by rw [← hp₁.1, hp₁.2])).elim

/-- The lines of the affine plane over a finite field `K` form an `r`-cover-free family whenever
`r < Fintype.card K`. -/
theorem isCoverFree_affinePlaneLines {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hr : r < Fintype.card K) :
    (affinePlaneLines K).IsCoverFree r := by
  classical
  refine ⟨fun L hL ↦ by
    rw [← Finset.card_pos, card_eq_of_mem_affinePlaneLines hL]; exact Fintype.card_pos, ?_⟩
  intro L hL ℬ hℬ hℬcard
  by_contra hcov
  push Not at hcov
  have hLsub : L ⊆ ℬ.biUnion (fun B ↦ L ∩ B) := fun p hp ↦ by
    obtain ⟨B, hB, hpB⟩ := hcov p hp
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hp, hpB⟩⟩
  have hcard_le : L.card ≤ ∑ B ∈ ℬ, (L ∩ B).card :=
    (Finset.card_le_card hLsub).trans Finset.card_biUnion_le
  have hinter_le : ∀ B ∈ ℬ, (L ∩ B).card ≤ 1 := fun B hB ↦
    Finset.card_le_one.mpr fun _ hp₁ _ hp₂ ↦
      affinePlaneLines_inter_subsingleton hL (hℬ B hB).1 (hℬ B hB).2.symm
        (Finset.mem_inter.mp hp₁) (Finset.mem_inter.mp hp₂)
  have hsum_le : ∑ B ∈ ℬ, (L ∩ B).card ≤ ℬ.card :=
    (Finset.sum_le_sum hinter_le).trans (by simp)
  have hLcard := card_eq_of_mem_affinePlaneLines hL
  omega

/-- For every prime power `q > r`, there exists an `r`-cover-free family on `Fin (q ^ 2)` of
cardinality `q ^ 2 + q`. -/
theorem exists_isCoverFree_affinePlane {r q : ℕ} (hq : IsPrimePow q) (hrq : r < q) :
    ∃ ℱ : Finset (Finset (Fin (q ^ 2))), ℱ.IsCoverFree r ∧ ℱ.card = q ^ 2 + q := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, k, hp, hk, hpk⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  have : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  have hprod : Fintype.card (K × K) = q ^ 2 := by rw [Fintype.card_prod, hKcard, sq]
  let e : K × K ≃ Fin (q ^ 2) := Fintype.equivFinOfCardEq hprod
  refine ⟨(affinePlaneLines K).map (Finset.mapEmbedding e.toEmbedding).toEmbedding, ?_, ?_⟩
  · exact (isCoverFree_affinePlaneLines (hKcard.symm ▸ hrq)).image_embedding e.toEmbedding
  · rw [Finset.card_map, card_affinePlaneLines, hKcard]

/-- For every prime power `q > r`, the affine-plane construction yields
`q ^ 2 < coverFreeMax (q ^ 2) r`. -/
theorem sq_lt_coverFreeMax_of_isPrimePow {r q : ℕ} (hq : IsPrimePow q) (hrq : r < q) :
    q ^ 2 < coverFreeMax (q ^ 2) r := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_affinePlane hq hrq
  have hle : q ^ 2 + q ≤ coverFreeMax (q ^ 2) r := hcard ▸ hℱ.card_le_coverFreeMax_fin
  omega

end AffinePlane

/-! ### The Erdős–Frankl–Füredi Threshold `T(r)` -/

section Threshold

/-- The Erdős–Frankl–Füredi threshold `T(r)`: the least natural number `n` for which an
`n`-element set admits an `r`-cover-free family with more than `n` members. -/
noncomputable def coverFreeThreshold (r : ℕ) : ℕ :=
  sInf {n : ℕ | n < coverFreeMax n r}

/-- Definitional unfolding of `coverFreeThreshold`. -/
theorem coverFreeThreshold_def (r : ℕ) :
    coverFreeThreshold r = sInf {n : ℕ | n < coverFreeMax n r} := by
  rfl

private theorem exists_lt_coverFreeMax (r : ℕ) :
    {n : ℕ | n < coverFreeMax n r}.Nonempty := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (r + 1)
  exact ⟨p ^ 2, sq_lt_coverFreeMax_of_isPrimePow hp.isPrimePow (by omega)⟩

/-- At `n = coverFreeThreshold r`, there exists an `r`-cover-free family of size strictly exceeding
`coverFreeThreshold r`. -/
theorem coverFreeThreshold_spec (r : ℕ) :
    coverFreeThreshold r < coverFreeMax (coverFreeThreshold r) r :=
  Nat.sInf_mem (exists_lt_coverFreeMax r)

/-- `coverFreeThreshold r ≤ n` if and only if `n < coverFreeMax n r`. -/
theorem coverFreeThreshold_le_iff {r n : ℕ} :
    coverFreeThreshold r ≤ n ↔ n < coverFreeMax n r :=
  ⟨fun h ↦ coverFreeMax_gt_of_le (coverFreeThreshold_spec r) h, fun h ↦ Nat.sInf_le h⟩

/-- `n < coverFreeThreshold r` if and only if `coverFreeMax n r ≤ n`. -/
theorem lt_coverFreeThreshold_iff {r n : ℕ} :
    n < coverFreeThreshold r ↔ coverFreeMax n r ≤ n := by
  rw [← not_le, coverFreeThreshold_le_iff, not_lt]

/-- The threshold `coverFreeThreshold` is monotone in `r`. -/
theorem coverFreeThreshold_mono : Monotone coverFreeThreshold := fun _ r₂ hr ↦
  coverFreeThreshold_le_iff.mpr (lt_of_lt_of_le (coverFreeThreshold_spec r₂)
    (coverFreeMax_anti_right hr))

/-- For every prime power `q > r`, `coverFreeThreshold r ≤ q ^ 2`. -/
theorem coverFreeThreshold_le_sq_of_isPrimePow {r q : ℕ} (hq : IsPrimePow q) (hrq : r < q) :
    coverFreeThreshold r ≤ q ^ 2 :=
  coverFreeThreshold_le_iff.mpr (sq_lt_coverFreeMax_of_isPrimePow hq hrq)

/-- Whenever `r + 1` is a prime power, `coverFreeThreshold r ≤ (r + 1) ^ 2`. -/
theorem coverFreeThreshold_le_sq_succ_of_isPrimePow {r : ℕ} (hr : IsPrimePow (r + 1)) :
    coverFreeThreshold r ≤ (r + 1) ^ 2 :=
  coverFreeThreshold_le_sq_of_isPrimePow hr (Nat.lt_succ_self r)

/-- Exact evaluation at `r = 0`: `coverFreeThreshold 0 = 2`. -/
theorem coverFreeThreshold_zero : coverFreeThreshold 0 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [coverFreeThreshold_le_iff]
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
    have hℱ : ℱ.IsCoverFree 0 := isCoverFree_zero_iff.mpr fun A hA ↦ by
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> simp
    have hcard : ℱ.card = 3 := by decide
    have hle := hℱ.card_le_coverFreeMax_fin
    omega
  · suffices h : 1 < coverFreeThreshold 0 by omega
    rw [lt_coverFreeThreshold_iff]
    obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_coverFreeMax 1 0
    have hsub : ℱ ⊆ {({(0 : Fin 1)} : Finset (Fin 1))} := fun A hA ↦ by
      rw [Finset.mem_singleton]
      obtain ⟨x, hx⟩ := hℱ.1 A hA
      ext y
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hy0 : y = 0 := Subsingleton.elim y 0
      subst hx0 hy0
      simp [hx]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega

/-- Exact evaluation at `r = 1`: `coverFreeThreshold 1 = 4`. -/
theorem coverFreeThreshold_one : coverFreeThreshold 1 = 4 := by
  refine le_antisymm (coverFreeThreshold_le_sq_of_isPrimePow Nat.prime_two.isPrimePow (by omega)) ?_
  suffices h : 3 < coverFreeThreshold 1 by omega
  rw [lt_coverFreeThreshold_iff]
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_coverFreeMax 3 1
  have hsperner := (isCoverFree_one_iff.mp hℱ).2.sperner
  simp only [Fintype.card_fin] at hsperner
  have hchoose : Nat.choose 3 (3 / 2) = 3 := by decide
  omega

/-- For every `r`, `2 ≤ coverFreeThreshold r`. -/
theorem two_le_coverFreeThreshold (r : ℕ) : 2 ≤ coverFreeThreshold r :=
  coverFreeThreshold_zero ▸ coverFreeThreshold_mono (Nat.zero_le r)

end Threshold

/-! ### Asymptotic Upper Bound -/

section Asymptotics

/-- Asymptotic upper bound `T(r) ≤ (1 + o(1)) r^2`: for every `ε > 0`, eventually
`(coverFreeThreshold r : ℝ) ≤ (1 + ε) * (r : ℝ) ^ 2`. -/
theorem eventually_coverFreeThreshold_le_one_add_mul_sq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, (coverFreeThreshold r : ℝ) ≤ (1 + ε) * (r : ℝ) ^ 2 := by
  obtain ⟨X₀, _, hprime⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (θ := (3 : ℝ) / 4) (by norm_num) (by norm_num)
  set δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 3 := min_le_left _ _
  have hsq_le : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith
  set N : ℕ := max ⌈X₀⌉₊ ⌈δ⁻¹ ^ 4⌉₊ + 1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun r hr ↦ ?_⟩
  have hr_ge_X₀ : X₀ ≤ (r : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (Nat.le_of_succ_le hr)))
  have hr_ge_inv : δ⁻¹ ^ 4 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_of_succ_le hr)))
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := hprime (r : ℝ) hr_ge_X₀
  have hT_le : (coverFreeThreshold r : ℝ) ≤ (p : ℝ) ^ 2 := by
    exact_mod_cast coverFreeThreshold_le_sq_of_isPrimePow hp_prime.isPrimePow (Nat.cast_lt.mp hp_gt)
  have hrpow_le : (r : ℝ) ^ ((3 : ℝ) / 4) ≤ δ * (r : ℝ) := by
    have hpow4 : ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (δ * (r : ℝ)) ^ (4 : ℕ) := by
      have h1 : ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (r : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_nonneg]; norm_num
      have h2 : (1 : ℝ) ≤ δ ^ 4 * (r : ℝ) := by
        have hmul : δ ^ 4 * δ⁻¹ ^ 4 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hδ_pos.ne', one_pow]
        calc (1 : ℝ) = δ ^ 4 * δ⁻¹ ^ 4 := hmul.symm
          _ ≤ δ ^ 4 * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge_inv (by positivity)
      rw [h1, mul_pow]
      have h3 : (r : ℝ) ^ (3 : ℕ) * 1 ≤ (r : ℝ) ^ (3 : ℕ) * (δ ^ 4 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hpow4
  have hp_sq : (p : ℝ) ^ 2 ≤ ((1 + δ) * (r : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) (by linarith) 2
  calc (coverFreeThreshold r : ℝ)
      ≤ (p : ℝ) ^ 2 := hT_le
    _ ≤ ((1 + δ) * (r : ℝ)) ^ 2 := hp_sq
    _ = (1 + δ) ^ 2 * (r : ℝ) ^ 2 := mul_pow _ _ _
    _ ≤ (1 + ε) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

/-- Any matching `(1 - o(1)) r^2` lower bound on `coverFreeThreshold r` combines with the
affine-plane upper bound to give `coverFreeThreshold r / r^2 → 1` as `r → ∞`. -/
theorem tendsto_coverFreeThreshold_div_sq_of_eventually_ge
    (hlo : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : ℕ in Filter.atTop, (1 - ε) * (r : ℝ) ^ 2 ≤ (coverFreeThreshold r : ℝ)) :
    Filter.Tendsto (fun r : ℕ ↦ (coverFreeThreshold r : ℝ) / (r : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  have hall := (hlo (ε / 2) hδ).and
    ((eventually_coverFreeThreshold_le_one_add_mul_sq hδ).and (Filter.eventually_ge_atTop 1))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun r hr ↦ ?_⟩
  obtain ⟨hlo_r, hhi_r, hr1⟩ := hN r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hdiv_lo : 1 - ε / 2 ≤ (coverFreeThreshold r : ℝ) / (r : ℝ) ^ 2 :=
    (le_div_iff₀ hr_pos).mpr hlo_r
  have hdiv_hi : (coverFreeThreshold r : ℝ) / (r : ℝ) ^ 2 ≤ 1 + ε / 2 :=
    (div_le_iff₀ hr_pos).mpr hhi_r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Asymptotics

/-! ### The Strong Erdős–Frankl–Füredi Conjecture -/

section Conjecture

/-- The strong Erdős–Frankl–Füredi conjecture: `T(r) ≥ (r + 1)^2` for every `r ≥ 1`. -/
def ErdosFranklFurediStrongConjecture : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r + 1) ^ 2 ≤ coverFreeThreshold r

/-- Definitional unfolding of `ErdosFranklFurediStrongConjecture`. -/
theorem erdosFranklFurediStrongConjecture_def :
    ErdosFranklFurediStrongConjecture ↔
      ∀ r : ℕ, 1 ≤ r → (r + 1) ^ 2 ≤ coverFreeThreshold r :=
  Iff.rfl

/-- Characterization of `ErdosFranklFurediStrongConjecture`: for every `r ≥ 1` and every
`n < (r + 1)^2`, every `r`-cover-free family on `Fin n` has at most `n` members. -/
theorem erdosFranklFurediStrongConjecture_iff :
    ErdosFranklFurediStrongConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ n < (r + 1) ^ 2, coverFreeMax n r ≤ n := by
  refine ⟨fun h r hr n hn ↦ lt_coverFreeThreshold_iff.mp (lt_of_lt_of_le hn (h r hr)),
    fun h r hr ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (h r hr (coverFreeThreshold r) hlt) (coverFreeThreshold_spec r)

/-- Conditional on `ErdosFranklFurediStrongConjecture`, the affine-plane bound is exact whenever
`r + 1` is a prime power (`r ≥ 1`): `coverFreeThreshold r = (r + 1) ^ 2`. -/
theorem erdosFranklFurediStrongConjecture_implies_eq_of_isPrimePow
    (hconj : ErdosFranklFurediStrongConjecture) {r : ℕ} (hr : 1 ≤ r)
    (hp : IsPrimePow (r + 1)) :
    coverFreeThreshold r = (r + 1) ^ 2 :=
  le_antisymm (coverFreeThreshold_le_sq_succ_of_isPrimePow hp) (hconj r hr)

end Conjecture

/-! ### Minimal-Threshold Witnesses and Preprocessing Reductions -/

section Preprocessing

/-- For every `r`, there exists an `r`-cover-free family on `Fin (coverFreeThreshold r)` of
cardinality exactly `coverFreeThreshold r + 1`. -/
theorem exists_isCoverFree_card_eq_succ_threshold (r : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (coverFreeThreshold r))),
      ℱ.IsCoverFree r ∧ ℱ.card = coverFreeThreshold r + 1 :=
  le_coverFreeMax_iff.mp (coverFreeThreshold_spec r)

private theorem map_subtype_ne_eq {α : Type*} [DecidableEq α] {x : α} {B : Finset α}
    (hxB : x ∉ B) :
    (B.subtype (· ≠ x)).map (Function.Embedding.subtype (· ≠ x)) = B := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨z, _⟩, hz, rfl⟩
    exact Finset.mem_subtype.mp hz
  · intro hy
    exact ⟨⟨y, fun hxy ↦ hxB (hxy ▸ hy)⟩, Finset.mem_subtype.mpr hy, rfl⟩

/-- In any `r`-cover-free family on `Fin (coverFreeThreshold r)` with strictly more than
`coverFreeThreshold r` members, every ground element belongs to at least two members (there are no
unused or private elements). -/
theorem IsCoverFree.two_le_card_filter_mem_of_threshold {r : ℕ}
    {ℱ : Finset (Finset (Fin (coverFreeThreshold r)))}
    (hℱ : ℱ.IsCoverFree r) (hcard : coverFreeThreshold r < ℱ.card)
    (x : Fin (coverFreeThreshold r)) :
    2 ≤ (ℱ.filter (x ∈ ·)).card := by
  have hn_pos : 1 ≤ coverFreeThreshold r := by
    have := two_le_coverFreeThreshold r; omega
  by_contra hlt
  have hle1 : (ℱ.filter (x ∈ ·)).card ≤ 1 := by omega
  let ℱ' : Finset (Finset (Fin (coverFreeThreshold r))) := ℱ.filter (x ∉ ·)
  have hsplit : (ℱ.filter (x ∈ ·)).card + ℱ'.card = ℱ.card :=
    Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun A ↦ x ∈ A)
  have hℱ'card : coverFreeThreshold r - 1 < ℱ'.card := by omega
  let α := {y : Fin (coverFreeThreshold r) // y ≠ x}
  let f : α ↪ Fin (coverFreeThreshold r) := Function.Embedding.subtype (· ≠ x)
  let 𝒢 : Finset (Finset α) := ℱ'.image (fun A ↦ A.subtype (· ≠ x))
  have hmap_eq : 𝒢.map (Finset.mapEmbedding f).toEmbedding = ℱ' := by
    ext A
    simp only [𝒢, Finset.mem_map, Finset.mem_image]
    refine ⟨?_, fun hA ↦ ⟨A.subtype (· ≠ x), ⟨A, hA, rfl⟩,
      map_subtype_ne_eq (Finset.mem_filter.mp hA).2⟩⟩
    rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    have hBeq : (Finset.mapEmbedding f).toEmbedding (B.subtype (· ≠ x)) = B :=
      map_subtype_ne_eq (Finset.mem_filter.mp hB).2
    rwa [hBeq]
  have h𝒢 : 𝒢.IsCoverFree r := by
    rw [← isCoverFree_map_embedding_iff f, hmap_eq]
    exact hℱ.subset (Finset.filter_subset _ _)
  have h𝒢card : 𝒢.card = ℱ'.card := by
    rw [← Finset.card_map (Finset.mapEmbedding f).toEmbedding, hmap_eq]
  have hαcard : Fintype.card α = coverFreeThreshold r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hmax : coverFreeThreshold r - 1 < coverFreeMax (coverFreeThreshold r - 1) r :=
    lt_of_lt_of_le (h𝒢card ▸ hℱ'card) (h𝒢.card_le_coverFreeMax hαcard)
  have hle := coverFreeThreshold_le_iff.mpr hmax
  omega

/-- Every `r`-cover-free family on `Fin (coverFreeThreshold r)` with strictly more than
`coverFreeThreshold r` members covers the entire ground set. -/
theorem IsCoverFree.biUnion_id_eq_univ_of_threshold {r : ℕ}
    {ℱ : Finset (Finset (Fin (coverFreeThreshold r)))}
    (hℱ : ℱ.IsCoverFree r) (hcard : coverFreeThreshold r < ℱ.card) :
    ℱ.biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  have h2 := hℱ.two_le_card_filter_mem_of_threshold hcard x
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < (ℱ.filter (x ∈ ·)).card)
  rw [Finset.mem_filter] at hA
  exact ⟨A, hA.1, hA.2⟩

/-- In any `r`-cover-free family on `Fin (coverFreeThreshold r)` with strictly more than
`coverFreeThreshold r` members, every member has cardinality at least `r + 1`. -/
theorem IsCoverFree.succ_le_card_of_threshold {r : ℕ}
    {ℱ : Finset (Finset (Fin (coverFreeThreshold r)))}
    (hℱ : ℱ.IsCoverFree r) (hcard : coverFreeThreshold r < ℱ.card)
    {A : Finset (Fin (coverFreeThreshold r))} (hA : A ∈ ℱ) :
    r + 1 ≤ A.card := by
  by_contra hlt
  have hle : A.card ≤ r := by omega
  have hex : ∀ x : Fin (coverFreeThreshold r), ∃ B ∈ ℱ, B ≠ A ∧ x ∈ B := fun x ↦ by
    have h2 := hℱ.two_le_card_filter_mem_of_threshold hcard x
    have hpos : 0 < ((ℱ.filter (x ∈ ·)).erase A).card := by
      by_cases hmem : A ∈ ℱ.filter (x ∈ ·)
      · have := Finset.card_erase_add_one (s := ℱ.filter (x ∈ ·)) (a := A) hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, Finset.mem_filter] at hB
    exact ⟨B, hB.2.1, hB.1, hB.2.2⟩
  choose g hg_mem hg_ne hg_in using hex
  let ℬ : Finset (Finset (Fin (coverFreeThreshold r))) := A.image g
  have hℬ_mem : ∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A := fun B hB ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨hg_mem x, hg_ne x⟩
  obtain ⟨x, hxA, hx⟩ := hℱ.2 A hA ℬ hℬ_mem (Finset.card_image_le.trans hle)
  exact hx (g x) (Finset.mem_image.mpr ⟨x, hxA, rfl⟩) (hg_in x)

/-- Deletion-projection reduction for `r ≥ 2`: for any `r`-cover-free family `ℱ` on
`Fin (coverFreeThreshold r)` with `coverFreeThreshold r < ℱ.card` and any `A ∈ ℱ`, projecting
`ℱ \ {A}` onto the complement of `A` yields an `(r - 1)`-cover-free family, giving
`A.card + coverFreeThreshold (r - 1) ≤ coverFreeThreshold r`. -/
theorem IsCoverFree.card_add_threshold_pred_le_threshold {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Finset (Fin (coverFreeThreshold r)))}
    (hℱ : ℱ.IsCoverFree r) (hcard : coverFreeThreshold r < ℱ.card)
    {A : Finset (Fin (coverFreeThreshold r))} (hA : A ∈ ℱ) :
    A.card + coverFreeThreshold (r - 1) ≤ coverFreeThreshold r := by
  let ψ : Finset (Fin (coverFreeThreshold r)) →
      Finset {x : Fin (coverFreeThreshold r) // x ∉ A} := fun B ↦ B.subtype (· ∉ A)
  have hψ_inj : Set.InjOn ψ (ℱ.erase A : Set (Finset (Fin (coverFreeThreshold r)))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_coe, Finset.mem_erase] at hB₁ hB₂
    by_contra hne
    have hℬ_mem : ∀ C ∈ ({A, B₂} : Finset (Finset (Fin (coverFreeThreshold r)))),
        C ∈ ℱ ∧ C ≠ B₁ := fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact ⟨hA, hB₁.1.symm⟩
      · rw [Finset.mem_singleton.mp hC']; exact ⟨hB₂.2, Ne.symm hne⟩
    obtain ⟨x, hxB₁, hx⟩ := hℱ.2 B₁ hB₁.2 {A, B₂} hℬ_mem (Finset.card_le_two.trans hr)
    have hxA : x ∉ A := hx A (Finset.mem_insert_self _ _)
    have hxB₂ : x ∉ B₂ := hx B₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hmem1 : (⟨x, hxA⟩ : {x : Fin (coverFreeThreshold r) // x ∉ A}) ∈ ψ B₁ :=
      Finset.mem_subtype.mpr hxB₁
    rw [heq, Finset.mem_subtype] at hmem1
    exact hxB₂ hmem1
  let 𝒢 := (ℱ.erase A).image ψ
  have h𝒢 : 𝒢.IsCoverFree (r - 1) := by
    refine ⟨fun S hS ↦ ?_, fun S hS ℋ hℋ hℋcard ↦ ?_⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_erase] at hB
      obtain ⟨x, hxB, hx⟩ := hℱ.2 B hB.2 {A}
        (fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact ⟨hA, hB.1.symm⟩)
        (by simp only [Finset.card_singleton]; omega)
      exact ⟨⟨x, hx A (Finset.mem_singleton_self A)⟩, Finset.mem_subtype.mpr hxB⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_erase] at hB
      let ℬ₀ := (ℱ.erase A).filter (fun C ↦ ψ C ∈ ℋ)
      have hℬ₀_img : ℬ₀.image ψ = ℋ := by
        ext T
        simp only [ℬ₀, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨_, ⟨_, hCT⟩, heq⟩ ↦ heq ▸ hCT, fun hT ↦ ?_⟩
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hℋ T hT).1
        exact ⟨C, ⟨hC, hT⟩, rfl⟩
      have hℬ₀_card : ℬ₀.card = ℋ.card := by
        rw [← hℬ₀_img, Finset.card_image_of_injOn
          (hψ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      let ℬ := insert A ℬ₀
      have hℬ_mem : ∀ C ∈ ℬ, C ∈ ℱ ∧ C ≠ B := fun C hC ↦ by
        rcases Finset.mem_insert.mp hC with rfl | hC₀
        · exact ⟨hA, hB.1.symm⟩
        · rw [Finset.mem_filter, Finset.mem_erase] at hC₀
          exact ⟨hC₀.1.2, fun heq ↦ (hℋ (ψ C) hC₀.2).2 (congrArg ψ heq)⟩
      have hℬ_card : ℬ.card ≤ r := by
        have h1 : ℬ.card ≤ ℬ₀.card + 1 := Finset.card_insert_le _ _
        omega
      obtain ⟨x, hxB, hx⟩ := hℱ.2 B hB.2 ℬ hℬ_mem hℬ_card
      refine ⟨⟨x, hx A (Finset.mem_insert_self _ _)⟩, Finset.mem_subtype.mpr hxB,
        fun T hT hmemT ↦ ?_⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hℋ T hT).1
      exact hx C (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hC, hT⟩))
        (Finset.mem_subtype.mp hmemT)
  have h𝒢card : 𝒢.card = ℱ.card - 1 := by
    rw [Finset.card_image_of_injOn hψ_inj, Finset.card_erase_of_mem hA]
  have hαcard : Fintype.card {x : Fin (coverFreeThreshold r) // x ∉ A} =
      coverFreeThreshold r - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr (hℱ.1 A hA)
  have hAle : A.card ≤ coverFreeThreshold r := by
    simpa [Fintype.card_fin] using A.card_le_univ
  have hmax : coverFreeThreshold r - A.card <
      coverFreeMax (coverFreeThreshold r - A.card) (r - 1) := by
    have hle := h𝒢.card_le_coverFreeMax hαcard
    omega
  have hTle := coverFreeThreshold_le_iff.mpr hmax
  omega

/-- Upper bound `A.card < 2 * r` (i.e. `A.card ≤ 2 * r - 1`) in an inductive minimal
counterexample to `T(r) ≥ r^2 + r + 2` for `r ≥ 2`. -/
theorem IsCoverFree.card_lt_two_mul_of_threshold {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Finset (Fin (coverFreeThreshold r)))}
    (hℱ : ℱ.IsCoverFree r) (hcard : coverFreeThreshold r < ℱ.card)
    (hup : coverFreeThreshold r ≤ r ^ 2 + r + 1)
    (hlo : (r - 1) ^ 2 + (r - 1) + 2 ≤ coverFreeThreshold (r - 1))
    {A : Finset (Fin (coverFreeThreshold r))} (hA : A ∈ ℱ) :
    A.card < 2 * r := by
  have hsum := hℱ.card_add_threshold_pred_le_threshold hr hcard hA
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  simp only [Nat.add_sub_cancel] at hlo hsum
  nlinarith

end Preprocessing

end Finset
