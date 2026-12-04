/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Basically Generated Filters and Ultrafilters

Following Dobrinen and Todorčević (2011), a filter `F : Filter α` is *basically generated*
(`Filter.IsBasicallyGenerated F`) if it admits a filter base `ℬ ⊆ F` such that whenever a
sequence `X : ℕ → Set α` in `ℬ` converges pointwise to some `Y ∈ ℬ` (meaning
`∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y)`), there exists an infinite subset `A : Set ℕ`
whose intersection `⋂ n ∈ A, X n` belongs to `F`. An ultrafilter `U : Ultrafilter α` is
basically generated (`Ultrafilter.IsBasicallyGenerated U`) when its underlying filter
`(U : Filter α)` is basically generated.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Filter.IsBasicallyGenerated`: predicate expressing that a filter `F : Filter α` admits a
  witnessing filter base closed under taking infinite subsequential intersections of pointwise
  convergent sequences.
* `Ultrafilter.IsBasicallyGenerated`: predicate expressing that an ultrafilter `U : Ultrafilter α`
  is basically generated as a filter.

## Main results

* `Filter.isBasicallyGenerated_def`, `Filter.isBasicallyGenerated_iff`,
  `Ultrafilter.isBasicallyGenerated_def`, `Ultrafilter.isBasicallyGenerated_iff`: definitional
  unfoldings and characterizations.
* `Filter.IsBasicallyGenerated.of_map_equiv`, `Filter.map_equiv_isBasicallyGenerated_iff`,
  `Ultrafilter.IsBasicallyGenerated.of_map_equiv`,
  `Ultrafilter.map_equiv_isBasicallyGenerated_iff`: invariance under equivalences `α ≃ β`.
* `Filter.isBasicallyGenerated_pure`, `Ultrafilter.isBasicallyGenerated_pure`,
  `Filter.isBasicallyGenerated_top`, `Filter.isBasicallyGenerated_bot`: principal and trivial
  examples.
* `Filter.IsBasicallyGenerated.of_isCountablyGenerated`, `Filter.isBasicallyGenerated_cofinite`:
  every countably generated filter, and in particular the cofinite filter on any countable type,
  is basically generated.

## References

* N. Dobrinen and S. Todorčević, *Tukey types of ultrafilters*, Illinois J. Math. **55** (2011),
  907–951, `doi:10.1215/ijm/1369841791`, `arXiv:1110.4153`.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  `ISBN 3-540-06604-7`, `doi:10.1007/978-3-642-65780-1`.

## Tags

basically generated, filter, ultrafilter, Tukey order, countably generated
-/

public section

universe u v

open Filter Set

namespace Filter

/-- A filter `F : Filter α` is *basically generated* (Dobrinen–Todorčević, 2011) if there exists a
filter base `ℬ ⊆ F` such that whenever a sequence `X : ℕ → Set α` with `∀ n, X n ∈ ℬ` converges
pointwise to `Y ∈ ℬ` (`∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y)`), there exists an infinite
set `A : Set ℕ` with `(⋂ n ∈ A, X n) ∈ F`. -/
@[expose]
def IsBasicallyGenerated {α : Type u} (F : Filter α) : Prop :=
  ∃ ℬ : Set (Set α),
    ((∀ B ∈ ℬ, B ∈ F) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A) ∧
      ∀ (X : ℕ → Set α) (Y : Set α), (∀ n : ℕ, X n ∈ ℬ) → Y ∈ ℬ →
        (∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y)) →
        ∃ A : Set ℕ, A.Infinite ∧ (⋂ n ∈ A, X n) ∈ F

/-- Definitional unfolding of `Filter.IsBasicallyGenerated`. -/
theorem isBasicallyGenerated_def {α : Type u} (F : Filter α) :
    F.IsBasicallyGenerated =
      ∃ ℬ : Set (Set α),
        ((∀ B ∈ ℬ, B ∈ F) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A) ∧
          ∀ (X : ℕ → Set α) (Y : Set α), (∀ n : ℕ, X n ∈ ℬ) → Y ∈ ℬ →
            (∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y)) →
            ∃ A : Set ℕ, A.Infinite ∧ (⋂ n ∈ A, X n) ∈ F :=
  rfl

/-- Characterization of `Filter.IsBasicallyGenerated` in terms of a witnessing filter base. -/
@[simp, grind =]
theorem isBasicallyGenerated_iff {α : Type u} {F : Filter α} :
    F.IsBasicallyGenerated ↔
      ∃ ℬ : Set (Set α),
        ((∀ B ∈ ℬ, B ∈ F) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A) ∧
          ∀ (X : ℕ → Set α) (Y : Set α), (∀ n : ℕ, X n ∈ ℬ) → Y ∈ ℬ →
            (∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y)) →
            ∃ A : Set ℕ, A.Infinite ∧ (⋂ n ∈ A, X n) ∈ F :=
  Iff.rfl

/-- Being basically generated is preserved under pushing forward along an equivalence `α ≃ β`. -/
theorem IsBasicallyGenerated.of_map_equiv {α : Type u} {β : Type v} {F : Filter α}
    (hF : F.IsBasicallyGenerated) (e : α ≃ β) : (Filter.map e F).IsBasicallyGenerated := by
  obtain ⟨ℬ, ⟨hℬF, hℬbase⟩, hℬseq⟩ := hF
  refine ⟨(Set.image e) '' ℬ, ⟨?_, ?_⟩, ?_⟩
  -- Step 1: Verify that `e '' ℬ` is a filter base for `Filter.map e F`.
  · rintro _ ⟨B, hB, rfl⟩
    rw [Filter.mem_map, e.injective.preimage_image]
    exact hℬF B hB
  · intro A hA
    obtain ⟨B, hB, hBA⟩ := hℬbase (e ⁻¹' A) (Filter.mem_map.mp hA)
    exact ⟨e '' B, ⟨B, hB, rfl⟩, image_subset_iff.mpr hBA⟩
  -- Step 2: Pull back a pointwise convergent sequence in `e '' ℬ` to `ℬ` via `e`.
  · intro X' Y' hX' hY' hconv
    choose X hX hXe using fun n : ℕ ↦ hX' n
    obtain ⟨Y, hY, rfl⟩ := hY'
    have hconvX : ∀ x : α, ∃ N : ℕ, ∀ n ≥ N, (x ∈ X n ↔ x ∈ Y) := by
      intro x
      obtain ⟨N, hN⟩ := hconv (e x)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hiff := hN n hn
      rw [← hXe n, e.injective.mem_set_image, e.injective.mem_set_image] at hiff
      exact hiff
    -- Step 3: Transport the witnessing infinite intersection forward along `e`.
    obtain ⟨A, hAinf, hAinter⟩ := hℬseq X Y hX hY hconvX
    refine ⟨A, hAinf, ?_⟩
    have heq : (⋂ n ∈ A, X' n) = e '' (⋂ n ∈ A, X n) := by
      ext y
      simp only [mem_iInter, mem_image]
      refine ⟨fun hy ↦ ⟨e.symm y, fun n hn ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
      · have hyn := hy n hn
        rw [← hXe n, mem_image] at hyn
        obtain ⟨x, hx, hxy⟩ := hyn
        exact (e.symm_apply_eq.mpr hxy.symm).symm ▸ hx
      · rintro ⟨x, hx, rfl⟩ n hn
        rw [← hXe n]
        exact mem_image_of_mem e (hx n hn)
    rw [heq, Filter.mem_map, e.injective.preimage_image]
    exact hAinter

/-- Pushing forward a filter along an equivalence `α ≃ β` preserves and reflects being basically
generated. -/
theorem map_equiv_isBasicallyGenerated_iff {α : Type u} {β : Type v} (F : Filter α) (e : α ≃ β) :
    (Filter.map e F).IsBasicallyGenerated ↔ F.IsBasicallyGenerated := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_map_equiv e⟩
  have hmap : Filter.map e.symm (Filter.map e F) = F := by
    rw [Filter.map_map, Equiv.symm_comp_self, Filter.map_id]
  rw [← hmap]
  exact h.of_map_equiv e.symm

/-- Every principal pure filter `pure a` is basically generated. -/
theorem isBasicallyGenerated_pure {α : Type u} (a : α) :
    (pure a : Filter α).IsBasicallyGenerated := by
  refine ⟨{({a} : Set α)}, ⟨?_, ?_⟩, ?_⟩
  · rintro _ rfl
    exact Filter.mem_pure.mpr rfl
  · intro A hA
    exact ⟨{a}, rfl, singleton_subset_iff.mpr (Filter.mem_pure.mp hA)⟩
  · intro X _ hX _ _
    refine ⟨Set.univ, Set.infinite_univ, ?_⟩
    have huniv : (⋂ n ∈ (Set.univ : Set ℕ), X n) = {a} := by
      ext x
      simp only [mem_iInter, mem_univ, forall_true_left]
      exact ⟨fun hx ↦ (mem_singleton_iff.mp (hX 0)) ▸ hx 0,
        fun hx n ↦ (mem_singleton_iff.mp (hX n)).symm ▸ hx⟩
    rw [huniv]
    exact Filter.mem_pure.mpr rfl

/-- The top filter `⊤ : Filter α` is basically generated. -/
theorem isBasicallyGenerated_top {α : Type u} : (⊤ : Filter α).IsBasicallyGenerated := by
  refine ⟨{(Set.univ : Set α)}, ⟨?_, ?_⟩, ?_⟩
  · rintro _ rfl
    exact Filter.univ_mem
  · intro A hA
    exact ⟨Set.univ, rfl, (Filter.mem_top.mp hA) ▸ Subset.rfl⟩
  · intro X _ hX _ _
    refine ⟨Set.univ, Set.infinite_univ, ?_⟩
    have huniv : (⋂ n ∈ (Set.univ : Set ℕ), X n) = Set.univ := by
      ext x
      simp only [mem_iInter, mem_univ, forall_true_left, iff_true]
      intro n
      rw [mem_singleton_iff.mp (hX n)]
      exact mem_univ x
    rw [huniv]
    exact Filter.univ_mem

/-- The improper bottom filter `⊥ : Filter α` is vacuously basically generated since `∅ ∈ ⊥` and
every subset of `α` belongs to `⊥`. -/
theorem isBasicallyGenerated_bot {α : Type u} : (⊥ : Filter α).IsBasicallyGenerated :=
  ⟨{(∅ : Set α)},
    ⟨by rintro _ rfl; exact Filter.mem_bot,
      fun A _ ↦ ⟨∅, rfl, empty_subset A⟩⟩,
    fun _ _ _ _ _ ↦ ⟨Set.univ, Set.infinite_univ, Filter.mem_bot⟩⟩

/-- Every countably generated filter is basically generated (Dobrinen–Todorčević, 2011). -/
theorem IsBasicallyGenerated.of_isCountablyGenerated {α : Type u} {F : Filter α}
    [F.IsCountablyGenerated] : F.IsBasicallyGenerated := by
  -- Step 1: Take an antitone countable basis `B : ℕ → Set α` for `F` and set `ℬ = Set.range B`.
  obtain ⟨B, hB⟩ := F.exists_antitone_basis
  refine ⟨Set.range B, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hB.mem n
  · intro A hA
    obtain ⟨n, hnA⟩ := hB.mem_iff.mp hA
    exact ⟨B n, ⟨n, rfl⟩, hnA⟩
  · intro X Y hX hY hconv
    choose f hf using hX
    obtain ⟨m, rfl⟩ := hY
    by_cases hbdd : ∃ M : ℕ, ∀ n : ℕ, f n ≤ M
    -- Step 2: If `f` is bounded, pigeonhole gives a constant infinite fiber `f ⁻¹' {c}`.
    · obtain ⟨M, hM⟩ := hbdd
      have hrange_fin : (Set.range f).Finite :=
        (Finset.range (M + 1)).finite_toSet.subset fun _ ⟨n, hn⟩ ↦
          hn ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM n)))
      have hex_inf : ∃ c ∈ Set.range f, (f ⁻¹' {c}).Infinite := by
        by_contra! hall
        have huniv_eq : (Set.univ : Set ℕ) = ⋃ c ∈ Set.range f, f ⁻¹' {c} := by
          ext n
          simp only [mem_univ, mem_iUnion, mem_range, mem_preimage, mem_singleton_iff, true_iff]
          exact ⟨f n, ⟨n, rfl⟩, rfl⟩
        exact Set.infinite_univ (huniv_eq ▸ hrange_fin.biUnion hall)
      obtain ⟨c, -, hc⟩ := hex_inf
      refine ⟨f ⁻¹' {c}, hc, Filter.mem_of_superset (hB.mem c) fun x hx ↦ ?_⟩
      simp only [mem_iInter, mem_preimage, mem_singleton_iff]
      intro n hfn
      rw [← hf n, hfn]
      exact hx
    -- Step 3: If `f` is unbounded, pointwise convergence and antitonicity yield `B m ⊆ B k`.
    · push Not at hbdd
      have hYsub : ∀ k : ℕ, B m ⊆ B k := by
        intro k x hx
        obtain ⟨N, hN⟩ := hconv x
        let S : ℕ := (Finset.range N).sup f
        obtain ⟨n, hn⟩ := hbdd (max S k)
        have hnN : N ≤ n := by
          by_contra! hlt
          have hleS : f n ≤ S := Finset.le_sup (Finset.mem_range.mpr hlt)
          exact not_lt_of_ge (hleS.trans (le_max_left S k)) hn
        have hkfn : k ≤ f n := (le_max_right S k).trans hn.le
        have hxXn : x ∈ X n := (hN n hnN).mpr hx
        rw [← hf n] at hxXn
        exact hB.antitone hkfn hxXn
      refine ⟨Set.univ, Set.infinite_univ, Filter.mem_of_superset (hB.mem m) fun x hx ↦ ?_⟩
      simp only [mem_iInter, mem_univ, forall_true_left]
      intro n
      rw [← hf n]
      exact hYsub (f n) hx

/-- The cofinite filter on any countable type is basically generated. -/
theorem isBasicallyGenerated_cofinite {α : Type u} [Countable α] :
    (Filter.cofinite : Filter α).IsBasicallyGenerated := by
  have hcg : (Filter.cofinite : Filter α).IsCountablyGenerated :=
    Filter.HasCountableBasis.isCountablyGenerated
      (p := fun _ : Finset α ↦ True) (s := fun s : Finset α ↦ (s : Set α)ᶜ)
      ⟨Filter.hasBasis_iff.mpr fun A ↦ by
          simp only [Filter.mem_cofinite, true_and]
          refine ⟨fun hA ↦ ⟨hA.toFinset, fun x hx ↦ ?_⟩, fun ⟨s, hs⟩ ↦
            s.finite_toSet.subset (compl_subset_comm.mp hs)⟩
          simp only [mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset] at hx
          exact not_not.mp hx,
        Set.to_countable _⟩
  exact IsBasicallyGenerated.of_isCountablyGenerated

end Filter

namespace Ultrafilter

/-- An ultrafilter `U : Ultrafilter α` is *basically generated* if its underlying filter
`(U : Filter α)` is basically generated. -/
@[expose]
def IsBasicallyGenerated {α : Type u} (U : Ultrafilter α) : Prop :=
  (U : Filter α).IsBasicallyGenerated

/-- Definitional unfolding of `Ultrafilter.IsBasicallyGenerated`. -/
theorem isBasicallyGenerated_def {α : Type u} (U : Ultrafilter α) :
    U.IsBasicallyGenerated = (U : Filter α).IsBasicallyGenerated :=
  rfl

/-- An ultrafilter is basically generated iff its underlying filter is basically generated. -/
@[simp, grind =]
theorem isBasicallyGenerated_iff {α : Type u} {U : Ultrafilter α} :
    U.IsBasicallyGenerated ↔ (U : Filter α).IsBasicallyGenerated :=
  Iff.rfl

/-- Being basically generated is preserved under pushing forward an ultrafilter along an
equivalence `α ≃ β`. -/
theorem IsBasicallyGenerated.of_map_equiv {α : Type u} {β : Type v} {U : Ultrafilter α}
    (hU : U.IsBasicallyGenerated) (e : α ≃ β) : (Ultrafilter.map e U).IsBasicallyGenerated := by
  rw [isBasicallyGenerated_iff, Ultrafilter.coe_map]
  exact Filter.IsBasicallyGenerated.of_map_equiv hU e

/-- Pushing forward an ultrafilter along an equivalence `α ≃ β` preserves and reflects being
basically generated. -/
theorem map_equiv_isBasicallyGenerated_iff {α : Type u} {β : Type v} (U : Ultrafilter α)
    (e : α ≃ β) : (Ultrafilter.map e U).IsBasicallyGenerated ↔ U.IsBasicallyGenerated := by
  rw [isBasicallyGenerated_iff, Ultrafilter.coe_map, isBasicallyGenerated_iff]
  exact Filter.map_equiv_isBasicallyGenerated_iff (U : Filter α) e

/-- Every principal ultrafilter `pure a` is basically generated. -/
theorem isBasicallyGenerated_pure {α : Type u} (a : α) :
    (pure a : Ultrafilter α).IsBasicallyGenerated :=
  Filter.isBasicallyGenerated_pure a

end Ultrafilter
