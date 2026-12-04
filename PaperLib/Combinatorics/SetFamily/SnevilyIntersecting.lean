module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import PaperLib.Combinatorics.SetFamily.LinearAlgebra
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Snevily's $L$-Intersecting Set Family Conjecture

This module states Snevily's open conjecture on the maximum cardinality of nonuniform
$L$-intersecting set families whose member sizes all exceed $\max L$, together with equivalent
reformulations, unconditional verification for consecutive initial segments
$L = \{0, 1, \dots, s - 1\}$, and explicit sharpness and hypothesis-necessity witnesses.

## Main declarations

- `Finset.SnevilyIntersectingConjecture`: Snevily's 1995 conjecture that any $L$-intersecting
  family $\mathcal{A}$ of subsets of $\mathrm{Fin}(n)$ with sizes in $K \subseteq \mathbb{N}_{>0}$
  satisfying $\max L < \min K$ has cardinality $|\mathcal{A}| \le \binom{n}{|L|}$.
- `Finset.snevilyIntersectingConjecture_def`, `Finset.snevilyIntersectingConjecture_iff`:
  definitional and logical-equivalence unfoldings.
- `Finset.snevilyIntersectingConjecture_iff_forall_lt`: equivalence with the quantifier-simplified
  formulation requiring $l < #A$ for all $l \in L$ and $A \in \mathcal{A}$.
- `Finset.SnevilyIntersectingConjecture.card_le_choose`: universe-polymorphic specialization of
  `Finset.SnevilyIntersectingConjecture` to an arbitrary finite ground type $\alpha$.
- `Finset.card_le_choose_of_isIntersectingOf_range`: Snevily's unconditional theorem establishing
  the bound $|\mathcal{A}| \le \binom{|\alpha|}{s}$ when $L = \{0, 1, \dots, s - 1\}$ and every
  member of $\mathcal{A}$ has cardinality at least $s$.
- `Finset.exists_snevily_range_attained`, `Finset.exists_snevily_range_attained_fin_four`,
  `Finset.exists_snevily_lt_counterexample_fin_three`: general and concrete attainment and
  hypothesis-necessity witnesses.

## Source correspondence

- H. S. Snevily, "A Generalization of the Ray-Chaudhuri-Wilson Theorem", *Journal of Combinatorial
  Designs* **3** (1995), 349--352: `\label{conj:sf_snevily_intersecting}`,
  `\label{thm:sf_snevily_range}`, `\label{prop:sf_snevily_witnesses}`.
-/

public section

namespace Finset

section Conjecture

/-- **Snevily's $L$-Intersecting Conjecture** (Snevily 1995): for every natural number `n`, every
nonempty finite set `L : Finset ℕ` of nonnegative integers, every nonempty finite set
`K : Finset ℕ` of positive integers satisfying `L.max' hL < K.min' hK`, and every
`L`-intersecting family `𝒜 : Finset (Finset (Fin n))` whose members all have cardinalities in `K`,
`#𝒜 ≤ n.choose #L`. -/
def SnevilyIntersectingConjecture : Prop :=
  ∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
    (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
    ∀ (𝒜 : Finset (Finset (Fin n))),
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
      (∀ A ∈ 𝒜, #A ∈ K) →
      #𝒜 ≤ n.choose #L

/-- Definitional unfolding of `Finset.SnevilyIntersectingConjecture`. -/
theorem snevilyIntersectingConjecture_def :
    SnevilyIntersectingConjecture =
      (∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
        (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
        ∀ (𝒜 : Finset (Finset (Fin n))),
          Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
          (∀ A ∈ 𝒜, #A ∈ K) →
          #𝒜 ≤ n.choose #L) := by rfl

/-- Logical equivalence unfolding `Finset.SnevilyIntersectingConjecture`. -/
theorem snevilyIntersectingConjecture_iff :
    SnevilyIntersectingConjecture ↔
      ∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
        (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
        ∀ (𝒜 : Finset (Finset (Fin n))),
          Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
          (∀ A ∈ 𝒜, #A ∈ K) →
          #𝒜 ≤ n.choose #L := by rfl

/-- `Finset.SnevilyIntersectingConjecture` is equivalent to the bound `#𝒜 ≤ n.choose #L` for all
`L : Finset ℕ` (including `L = ∅`) and all `L`-intersecting families `𝒜` on `Fin n` satisfying
`∀ l ∈ L, ∀ A ∈ 𝒜, l < #A`. -/
theorem snevilyIntersectingConjecture_iff_forall_lt :
    SnevilyIntersectingConjecture ↔
      ∀ (n : ℕ) (L : Finset ℕ) (𝒜 : Finset (Finset (Fin n))),
        Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
        (∀ l ∈ L, ∀ A ∈ 𝒜, l < #A) →
        #𝒜 ≤ n.choose #L := by
  refine ⟨fun hconj n L 𝒜 h𝒜 hlt ↦ ?_, fun hlt n L K hL hK _ hmax 𝒜 h𝒜 hAK ↦ ?_⟩
  · rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜ne
    · simp
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · rw [card_empty, Nat.choose_zero_right, card_le_one]
      intro A hA B hB
      by_contra hne
      have hfalse : #(A ∩ B) ∈ (∅ : Finset ℕ) := mem_coe.mp (h𝒜 hA hB hne)
      simp at hfalse
    · let K : Finset ℕ := 𝒜.image card
      have hKne : K.Nonempty := h𝒜ne.image card
      have hKpos : ∀ k ∈ K, 0 < k := by
        intro k hk
        rcases mem_image.mp hk with ⟨A, hA, rfl⟩
        rcases hLne with ⟨l, hl⟩
        exact (Nat.zero_le l).trans_lt (hlt l hl A hA)
      have hmax : L.max' hLne < K.min' hKne := by
        rw [max'_lt_iff]
        intro l hl
        rw [lt_min'_iff]
        intro k hk
        rcases mem_image.mp hk with ⟨A, hA, rfl⟩
        exact hlt l hl A hA
      exact hconj n L K hLne hKne hKpos hmax 𝒜 h𝒜 (fun A hA ↦ mem_image_of_mem card hA)
  · exact hlt n L 𝒜 h𝒜 fun l hl A hA ↦
      (le_max' L l hl).trans_lt (hmax.trans_le (min'_le K #A (hAK A hA)))

/-- Universe-polymorphic transport of `Finset.SnevilyIntersectingConjecture` to any finite ground
type `α`. -/
theorem SnevilyIntersectingConjecture.card_le_choose {α : Type*} [Fintype α] [DecidableEq α]
    (hconj : SnevilyIntersectingConjecture) {L : Finset ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hlt : ∀ l ∈ L, ∀ A ∈ 𝒜, l < #A) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒜' : Finset (Finset (Fin (Fintype.card α))) := 𝒜.image (fun A ↦ A.map e.toEmbedding)
  have h𝒜'_coe : (𝒜' : Set (Finset (Fin (Fintype.card α)))) =
      (fun A : Finset α ↦ A.map e.toEmbedding) '' (𝒜 : Set (Finset α)) := by
    simp [𝒜', coe_image]
  have h𝒜' : Set.IsIntersectingOf (L : Set ℕ) (𝒜' : Set (Finset (Fin (Fintype.card α)))) := by
    rw [h𝒜'_coe]
    exact h𝒜.image_map e.toEmbedding
  have hlt' : ∀ l ∈ L, ∀ A' ∈ 𝒜', l < #A' := by
    intro l hl A' hA'
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rw [card_map]
    exact hlt l hl A hA
  have hinj : Function.Injective (fun A : Finset α ↦ A.map e.toEmbedding) := by
    intro A B hAB
    ext x
    simpa using Finset.ext_iff.mp hAB (e x)
  have hbound := (snevilyIntersectingConjecture_iff_forall_lt.mp hconj) (Fintype.card α) L 𝒜'
    h𝒜' hlt'
  rwa [card_image_of_injective 𝒜 hinj] at hbound

end Conjecture

section UnconditionalRangeCase

/-- **Snevily's Initial-Segment Intersection Theorem** (Snevily 1995): if `𝒜` is a
`(Finset.range s)`-intersecting family of subsets of a finite ground type `α` and every member
`A ∈ 𝒜` satisfies `s ≤ #A`, then `#𝒜 ≤ (Fintype.card α).choose s`. -/
theorem card_le_choose_of_isIntersectingOf_range {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf ((range s : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)))
    (hs : ∀ A ∈ 𝒜, s ≤ #A) :
    #𝒜 ≤ (Fintype.card α).choose s := by
  have hex : ∀ A ∈ 𝒜, ∃ S ∈ powersetCard s (univ : Finset α), S ⊆ A := by
    intro A hA
    obtain ⟨S, hSA, hScard⟩ := exists_subset_card_eq (hs A hA)
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hScard⟩, hSA⟩
  let pick : ↥𝒜 → ↥(powersetCard s (univ : Finset α)) := fun A ↦
    ⟨(hex A.1 A.2).choose, (hex A.1 A.2).choose_spec.1⟩
  have hinj : Function.Injective pick := by
    intro A B hAB
    by_contra hne
    have hSA : (pick A).1 ⊆ A.1 := (hex A.1 A.2).choose_spec.2
    have hSB : (pick A).1 ⊆ B.1 := by
      have heq : (pick A).1 = (pick B).1 := congrArg Subtype.val hAB
      exact heq ▸ (hex B.1 B.2).choose_spec.2
    have hScard : #(pick A).1 = s := (mem_powersetCard.mp (pick A).2).2
    have hsub : (pick A).1 ⊆ A.1 ∩ B.1 := subset_inter hSA hSB
    have hle : s ≤ #(A.1 ∩ B.1) := hScard ▸ card_le_card hsub
    have hlt : #(A.1 ∩ B.1) < s :=
      mem_range.mp (mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hne (Subtype.ext h)))
    exact Nat.lt_irrefl s (hle.trans_lt hlt)
  have hcard := Fintype.card_le_of_injective pick hinj
  simpa [Fintype.card_coe, card_powersetCard, card_univ] using hcard

end UnconditionalRangeCase

section Witnesses

/-- Sharpness of Snevily's initial-segment theorem for any finite ground type `α` and `s : ℕ`:
the `s`-uniform slice `powersetCard s univ` is `(range s)`-intersecting, has all member sizes
equal to `s`, and attains the exact bound `(Fintype.card α).choose s`. -/
theorem exists_snevily_range_attained (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ) :
    ∃ 𝒜 : Finset (Finset α),
      Set.IsIntersectingOf ((range s : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)) ∧
      (∀ A ∈ 𝒜, #A = s) ∧
      #𝒜 = (Fintype.card α).choose s := by
  refine ⟨powersetCard s univ, ?_, ?_, ?_⟩
  · intro A hA B hB hne
    have hA' : #A = s := (mem_powersetCard.mp (mem_coe.mp hA)).2
    have hB' : #B = s := (mem_powersetCard.mp (mem_coe.mp hB)).2
    rw [mem_coe, mem_range]
    have hnsub : ¬ A ⊆ B := fun hsub ↦ hne (eq_of_subset_of_card_le hsub (by omega))
    have hssub : A ∩ B ⊂ A :=
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
    exact hA' ▸ card_lt_card hssub
  · intro A hA
    exact (mem_powersetCard.mp hA).2
  · rw [card_powersetCard, card_univ]

/-- Sharpness of Snevily's initial-segment theorem on `Fin 4`: the `2`-uniform slice
`powersetCard 2 univ` is `(range 2)`-intersecting, has all member sizes equal to `2`, and attains
the exact bound `4.choose 2 = 6`. -/
theorem exists_snevily_range_attained_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      Set.IsIntersectingOf ((range 2 : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset (Fin 4))) ∧
      (∀ A ∈ 𝒜, 2 ≤ #A) ∧
      #𝒜 = (4 : ℕ).choose 2 := by
  obtain ⟨𝒜, h𝒜, hcard, hsize⟩ := exists_snevily_range_attained (Fin 4) 2
  exact ⟨𝒜, h𝒜, fun A hA ↦ (hcard A hA).ge, by rwa [Fintype.card_fin] at hsize⟩

/-- Necessity of the strict separation `max L < min K` in `Finset.SnevilyIntersectingConjecture`:
on `Fin 3`, taking `L = {0, 2, 3}` and `𝒜 = {{0}, {1}, {2}}` (`K = {1}`, so `1 ∉ L` and `#A = 1`
violates `max L < min K`) produces an `L`-intersecting family of size `3 > 1 = 3.choose 3`. -/
theorem exists_snevily_lt_counterexample_fin_three :
    ∃ (L : Finset ℕ) (𝒜 : Finset (Finset (Fin 3))),
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin 3))) ∧
      (∀ A ∈ 𝒜, #A ∉ L) ∧
      (3 : ℕ).choose #L < #𝒜 := by
  refine ⟨{0, 2, 3}, {{0}, {1}, {2}}, ?_, ?_, ?_⟩
  · rw [Set.isIntersectingOf_iff]
    decide
  · decide
  · decide

end Witnesses

end Finset
end
