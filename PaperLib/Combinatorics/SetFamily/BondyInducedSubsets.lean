module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.SymmDiff

/-!
# Bondy's Induced Subsets Theorem

This module proves Bondy's induced subsets theorem (J. A. Bondy, *Induced subsets*,
J. Combin. Theory Ser. B 12(2):201--202, 1972) unconditionally under standard Lean axioms,
universe-polymorphic over arbitrary ground and index types:

1. **Injective trace subset (`Finset.exists_subset_injOn_inter_card_lt`)**: any nonempty finite
   family `ℱ` of subsets of a finite set `X` admits a subset `S ⊆ X` with `S.card + 1 ≤ ℱ.card`
   such that the trace map `A ↦ A ∩ S` is injective on `ℱ`.
2. **Bondy's induced subsets theorem (`Finset.exists_mem_injOn_erase` and variants)**: if `X` is
   nonempty, every `A ∈ ℱ` satisfies `A ⊆ X`, and `ℱ.card ≤ X.card`, then there exists `x ∈ X`
   such that `A ↦ A.erase x` is injective on `ℱ` (with `Fintype` and indexed-family variants).
3. **Sharpness witness (`Finset.not_exists_mem_injOn_erase_fin_two`)**: on `Fin 2`, the family
   `{∅, {0}, {1}}` of cardinality `Fintype.card (Fin 2) + 1 = 3` shows that `ℱ.card ≤ X.card`
   cannot be relaxed.

## Main declarations

- `Finset.exists_subset_injOn_inter_card_lt`: existence of a separating trace set `S ⊆ X` with
  `S.card + 1 ≤ ℱ.card`.
- `Finset.exists_mem_injOn_erase`: Bondy's induced subsets theorem for `ℱ ⊆ X.powerset`.
- `Finset.exists_injOn_erase_of_card_le`: `Fintype` specialization on `Finset.univ`.
- `Finset.exists_mem_injOn_erase_of_injective`: indexed-family version over `X`.
- `Finset.exists_inj_erase_of_card_le`: indexed `Fintype` version.
- `Finset.not_exists_mem_injOn_erase_fin_two`: concrete sharpness witness on `Fin 2`.
-/

public section

namespace Finset

section BondyTheorem

variable {α ι : Type*}

/-- **Injective trace subset lemma**: for any nonempty finite family `ℱ` of subsets of a finite
set `X`, there exists a subset `S ⊆ X` with `S.card + 1 ≤ ℱ.card` such that the intersection map
`A ↦ A ∩ S` is injective on `ℱ`. -/
theorem exists_subset_injOn_inter_card_lt [DecidableEq α] {X : Finset α}
    {ℱ : Finset (Finset α)} (hsub : ∀ A ∈ ℱ, A ⊆ X) (hℱ : ℱ.Nonempty) :
    ∃ S ⊆ X, S.card + 1 ≤ ℱ.card ∧ (ℱ : Set (Finset α)).InjOn fun A ↦ A ∩ S := by
  induction ℱ using Finset.induction with
  | empty => exact absurd hℱ not_nonempty_empty
  | @insert A ℱ' hA ih =>
    rcases ℱ'.eq_empty_or_nonempty with rfl | hℱ'
    · refine ⟨∅, empty_subset X, by simp, fun C₁ hC₁ C₂ hC₂ _ ↦ ?_⟩
      simp only [mem_coe, mem_insert, notMem_empty, or_false] at hC₁ hC₂
      exact hC₁.trans hC₂.symm
    · have hsub' : ∀ B ∈ ℱ', B ⊆ X := fun B hB ↦ hsub B (mem_insert_of_mem hB)
      obtain ⟨S', hS'X, hS'card, hS'inj⟩ := ih hsub' hℱ'
      by_cases huniq : ∀ B ∈ ℱ', A ∩ S' ≠ B ∩ S'
      · refine ⟨S', hS'X, ?_, ?_⟩
        · rw [card_insert_of_notMem hA]
          exact Nat.le_succ_of_le hS'card
        · intro C₁ hC₁ C₂ hC₂ hCeq
          simp only [mem_coe, mem_insert] at hC₁ hC₂
          rcases hC₁ with rfl | hC₁ <;> rcases hC₂ with rfl | hC₂
          · rfl
          · exact absurd hCeq (huniq C₂ hC₂)
          · exact absurd hCeq.symm (huniq C₁ hC₁)
          · exact hS'inj hC₁ hC₂ hCeq
      · push Not at huniq
        obtain ⟨B, hB, hAB_inter⟩ := huniq
        have hne : A ≠ B := fun h ↦ hA (h ▸ hB)
        have hsd : (symmDiff A B).Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro h
          exact hne (symmDiff_eq_bot.mp h)
        obtain ⟨x, hx⟩ := hsd
        have hxX : x ∈ X := by
          rcases mem_symmDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
          · exact hsub A (mem_insert_self A ℱ') hxA
          · exact hsub B (mem_insert_of_mem hB) hxB
        have hxS' : x ∉ S' := by
          intro hxS'
          rcases mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
          · have hxB' : x ∈ B ∩ S' := hAB_inter ▸ mem_inter.mpr ⟨hxA, hxS'⟩
            exact hxB (mem_inter.mp hxB').1
          · have hxA' : x ∈ A ∩ S' := hAB_inter.symm ▸ mem_inter.mpr ⟨hxB, hxS'⟩
            exact hxA (mem_inter.mp hxA').1
        have hsep : ∀ C ∈ ℱ', A ∩ insert x S' ≠ C ∩ insert x S' := by
          intro C hC hAC
          have hAC' : A ∩ S' = C ∩ S' := by
            have := congrArg (· ∩ S') hAC
            simpa only [inter_assoc, inter_eq_right.mpr (subset_insert x S')] using this
          have hCB : C = B := hS'inj hC hB (hAC'.symm.trans hAB_inter)
          subst hCB
          rcases mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
          · have hxB' : x ∈ C ∩ insert x S' := hAC ▸ mem_inter.mpr ⟨hxA, mem_insert_self x S'⟩
            exact hxB (mem_inter.mp hxB').1
          · have hxA' : x ∈ A ∩ insert x S' :=
              hAC.symm ▸ mem_inter.mpr ⟨hxB, mem_insert_self x S'⟩
            exact hxA (mem_inter.mp hxA').1
        refine ⟨insert x S', insert_subset hxX hS'X, ?_, ?_⟩
        · rw [card_insert_of_notMem hxS', card_insert_of_notMem hA]
          exact Nat.succ_le_succ hS'card
        · intro C₁ hC₁ C₂ hC₂ hCeq
          simp only [mem_coe, mem_insert] at hC₁ hC₂
          rcases hC₁ with rfl | hC₁ <;> rcases hC₂ with rfl | hC₂
          · rfl
          · exact absurd hCeq (hsep C₂ hC₂)
          · exact absurd hCeq.symm (hsep C₁ hC₁)
          · have hCeq' : C₁ ∩ S' = C₂ ∩ S' := by
              have := congrArg (· ∩ S') hCeq
              simpa only [inter_assoc, inter_eq_right.mpr (subset_insert x S')] using this
            exact hS'inj hC₁ hC₂ hCeq'

/-- **Bondy's induced subsets theorem**: if `X` is a nonempty finite set and `ℱ` is a family of
at most `X.card` subsets of `X`, then there exists an element `x ∈ X` such that deleting `x` keeps
all members of `ℱ` pairwise distinct. -/
theorem exists_mem_injOn_erase [DecidableEq α] {X : Finset α} {ℱ : Finset (Finset α)}
    (hX : X.Nonempty) (hsub : ∀ A ∈ ℱ, A ⊆ X) (hcard : ℱ.card ≤ X.card) :
    ∃ x ∈ X, (ℱ : Set (Finset α)).InjOn fun A ↦ A.erase x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · obtain ⟨x, hx⟩ := hX
    exact ⟨x, hx, by simp⟩
  · obtain ⟨S, hSX, hScard, hSinj⟩ := exists_subset_injOn_inter_card_lt hsub hℱ
    have hlt : S.card < X.card := Nat.lt_of_succ_le (hScard.trans hcard)
    have hss : S ⊂ X := ssubset_iff_subset_ne.mpr ⟨hSX, fun h ↦ (h ▸ hlt).false⟩
    obtain ⟨x, hxX, hxS⟩ := exists_of_ssubset hss
    refine ⟨x, hxX, fun A hA B hB hAB ↦ ?_⟩
    have h_inter_erase (C : Finset α) : (C.erase x) ∩ S = C ∩ S := by
      ext y
      simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨_, hyC⟩, hyS⟩ ↦ ⟨hyC, hyS⟩,
        fun ⟨hyC, hyS⟩ ↦ ⟨⟨fun hyx ↦ hxS (hyx ▸ hyS), hyC⟩, hyS⟩⟩
    exact hSinj hA hB (by
      dsimp only at hAB ⊢
      rw [← h_inter_erase A, hAB, h_inter_erase B])

/-- **Bondy's induced subsets theorem** (`Fintype` form): if `ℱ` is a family of at most
`Fintype.card α` subsets of a nonempty finite type `α`, then there exists `x : α` such that
`A ↦ A.erase x` is injective on `ℱ`. -/
theorem exists_injOn_erase_of_card_le [Fintype α] [DecidableEq α] [Nonempty α]
    {ℱ : Finset (Finset α)} (hcard : ℱ.card ≤ Fintype.card α) :
    ∃ x : α, (ℱ : Set (Finset α)).InjOn fun A ↦ A.erase x := by
  obtain ⟨x, -, hx⟩ := exists_mem_injOn_erase (Finset.univ_nonempty (α := α))
    (fun A _ ↦ subset_univ A) (by simpa only [card_univ] using hcard)
  exact ⟨x, hx⟩

/-- **Bondy's induced subsets theorem** (indexed form over a finite set `X`): for an injective
family `f` of subsets of `X` indexed by `s` with `s.card ≤ X.card` and `X.Nonempty`, there exists
`x ∈ X` such that `i ↦ (f i).erase x` remains injective on `s`. -/
theorem exists_mem_injOn_erase_of_injective [DecidableEq α] {X : Finset α} {s : Finset ι}
    {f : ι → Finset α} (hX : X.Nonempty) (hsub : ∀ i ∈ s, f i ⊆ X) (hf : (s : Set ι).InjOn f)
    (hcard : s.card ≤ X.card) :
    ∃ x ∈ X, (s : Set ι).InjOn fun i ↦ (f i).erase x := by
  have hsub' : ∀ A ∈ s.image f, A ⊆ X := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact hsub i hi
  have hcard' : (s.image f).card ≤ X.card := card_image_le.trans hcard
  obtain ⟨x, hxX, hxinj⟩ := exists_mem_injOn_erase hX hsub' hcard'
  refine ⟨x, hxX, fun i hi j hj hij ↦ ?_⟩
  exact hf hi hj (hxinj (mem_image_of_mem f hi) (mem_image_of_mem f hj) hij)

/-- **Bondy's induced subsets theorem** (indexed `Fintype` form): for an injective family
`f : ι → Finset α` with `Fintype.card ι ≤ Fintype.card α` and `[Nonempty ι]`, there exists
`x : α` such that `i ↦ (f i).erase x` is injective. -/
theorem exists_inj_erase_of_card_le [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι]
    {f : ι → Finset α} (hf : Function.Injective f) (hcard : Fintype.card ι ≤ Fintype.card α) :
    ∃ x : α, Function.Injective fun i ↦ (f i).erase x := by
  have hpos : 0 < Fintype.card α := lt_of_lt_of_le Fintype.card_pos hcard
  have hX : (Finset.univ : Finset α).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
  have hcard' : (Finset.univ : Finset ι).card ≤ (Finset.univ : Finset α).card := by
    simp only [card_univ]
    exact hcard
  obtain ⟨x, -, hx⟩ := exists_mem_injOn_erase_of_injective hX
    (s := (Finset.univ : Finset ι)) (fun i _ ↦ subset_univ (f i)) hf.injOn hcard'
  rw [coe_univ] at hx
  exact ⟨x, Set.injOn_univ.mp hx⟩

end BondyTheorem

section SharpnessWitness

/-- Sharpness witness for Bondy's theorem on `Fin 2`: the family `{∅, {0}, {1}}` of subsets of
`Finset.univ` has cardinality `Fintype.card (Fin 2) + 1`, and deleting either `0` or `1`
identifies a singleton with `∅`. -/
theorem not_exists_mem_injOn_erase_fin_two :
    let ℱ : Finset (Finset (Fin 2)) := {∅, {0}, {1}}
    ℱ.card = Fintype.card (Fin 2) + 1 ∧
      (∀ A ∈ ℱ, A ⊆ Finset.univ) ∧
      ¬ ∃ x : Fin 2, (ℱ : Set (Finset (Fin 2))).InjOn fun A ↦ A.erase x := by
  dsimp only
  refine ⟨by decide, fun A _ ↦ subset_univ A, ?_⟩
  rintro ⟨x, hx⟩
  match x with
  | ⟨0, _⟩ =>
    have h0 : ({0} : Finset (Fin 2)) = ∅ :=
      hx (by simp) (by simp)
        (by decide : ({0} : Finset (Fin 2)).erase 0 = (∅ : Finset (Fin 2)).erase 0)
    exact absurd h0 (by decide)
  | ⟨1, _⟩ =>
    have h1 : ({1} : Finset (Fin 2)) = ∅ :=
      hx (by simp) (by simp)
        (by decide : ({1} : Finset (Fin 2)).erase 1 = (∅ : Finset (Fin 2)).erase 1)
    exact absurd h1 (by decide)

end SharpnessWitness

end Finset
