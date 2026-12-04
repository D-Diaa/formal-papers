module

public import PaperLib.Combinatorics.Additive.AdditiveDimension

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Balanced Sets, Irreducible Balanced Sets, and Additive Bases

This module develops the theory of balanced and irreducible balanced subsets of additive
commutative monoids and finite abelian groups under standard Lean axioms:

1. **Balanced and irreducible balanced sets**: `Set.IsBalanced B` holds when every `b ∈ B` is the
   midpoint of a nontrivial 3-term arithmetic progression `2 • b = b₁ + b₂` with distinct
   `b₁, b₂ ∈ B`. `Set.IsIrreducibleBalanced B` holds when `B` is nonempty, balanced, and does not
   contain two disjoint nonempty balanced subsets. We provide closure under unions, injective
   homomorphisms, and translations, the lower bound `3 ≤ #B` in cancellative monoids, minimal
   balanced subset extraction (`Finset.exists_minimal_isBalanced_subset`), the minimum subgroup
   span `Finset.minSubgroupSpan`, and the minimum balanced cardinality
   `AddCommGroup.minBalancedCard` (`b(G)`).
2. **Additive basis theorem**: for any finite irreducible balanced set `B` in an abelian
   group `G`, selecting a minimal nonempty balanced subset `B' ⊆ B` and analyzing reachability in
   a 2-outregular directed graph on `B` (`Finset.reflTransGen_of_isIrreducibleBalanced`) shows every
   vertex reaches any `g' ∈ B'`. Weight-compression with `2 ^ (M - s(b))` then yields `g ∈ -B` such
   that `B + g` is an additive basis for `⟨B + g⟩`
   (`Finset.exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan`). In `ZMod p` for prime `p`,
   any nonempty balanced set has a translate `B + g` with `g ∈ -B` whose subset-sum span is
   all of `ZMod p` (`ZMod.exists_mem_neg_subsetSumSpan_eq_univ`).
3. **Logarithmic lower bounds and non-irreducible counterexample**: we deduce `#B ≥ log₂ p + 1` in
   `ZMod p`, `#B ≥ log₂ (minspan B) + 1` for irreducible balanced sets,
   `#B ≥ log₂ (minFac |G|) + 1` for general nonempty balanced sets in finite abelian
   groups, and the combined bound
   `#B ≥ min (log₂ (minspan B)) (2 * log₂ (minFac |G|) + 1) + 1`. We also verify that
   `ZMod 3 ×ˢ {0, 1} ⊆ ZMod 3 × ZMod p` (`23 ≤ p`) is a balanced, non-irreducible set of size `6`
   no translate of which is an additive basis of its generated subgroup.
4. **Constructive `O(log p)` balanced set**: for every odd `p ≥ 3` (in particular every odd prime
   `p`), the binary-prefix construction produces a nonempty balanced subset of `ZMod p` of size at
   most `2 * Nat.log 2 p + 1` (`ZMod.exists_isBalanced_card_le_two_log2`).

## Main declarations

* `Set.IsBalanced`, `Set.isBalanced_def`, `Set.isBalanced_iff`: balanced subsets of an additive
  commutative monoid.
* `Set.IsIrreducibleBalanced`, `Set.isIrreducibleBalanced_def`, `Set.isIrreducibleBalanced_iff`:
  irreducible balanced subsets.
* `Set.IsBalanced.union`, `Set.IsBalanced.image`, `Set.IsBalanced.translate`,
  `Set.IsIrreducibleBalanced.translate`, `Set.IsBalanced.three_le_card`,
  `Finset.exists_minimal_isBalanced_subset`: structural properties of balanced sets.
* `Finset.minSubgroupSpan`, `AddCommGroup.minBalancedCard`,
  `AddCommGroup.minBalancedCard_le_min_prime`: minimum subgroup span and minimum balanced
  cardinality `b(G)`.
* `Finset.reflTransGen_of_isIrreducibleBalanced`,
  `Finset.exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan`,
  `Finset.exists_mem_neg_subsetSumSpan_eq_addSubgroupClosure`,
  `ZMod.exists_mem_neg_subsetSumSpan_eq_univ`: directed reachability and additive basis theorems.
* `ZMod.logb_add_one_le_card_of_isBalanced`, `Finset.logb_minSubgroupSpan_add_one_le_card`,
  `Finset.logb_minFac_add_one_le_card_of_isBalanced`,
  `Finset.min_logb_minSubgroupSpan_add_one_le_card_of_isBalanced`,
  `ZMod.exists_isBalanced_prod_not_basis`: logarithmic lower bounds and counterexample.
* `ZMod.exists_isBalanced_card_le_two_nat_log`, `ZMod.exists_isBalanced_card_le_two_log2`:
  constructive `O(log p)` balanced set in `ZMod p` for odd `p ≥ 3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Set

section BalancedDefs

variable {G : Type*} [AddCommMonoid G]

/-- A subset `B` of an additive commutative monoid `G` is *balanced* if every element `b ∈ B` is
the midpoint of a nontrivial 3-term arithmetic progression in `B`, i.e., there exist distinct
`b₁, b₂ ∈ B` with `2 • b = b₁ + b₂`. -/
def IsBalanced (B : Set G) : Prop :=
  ∀ b ∈ B, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ 2 • b = b₁ + b₂

/-- Definitional unfolding of `Set.IsBalanced`. -/
theorem isBalanced_def (B : Set G) :
    IsBalanced B = ∀ b ∈ B, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ 2 • b = b₁ + b₂ :=
  rfl

/-- Logical characterization of `Set.IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff {B : Set G} :
    IsBalanced B ↔ ∀ b ∈ B, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ 2 • b = b₁ + b₂ :=
  Iff.rfl

/-- A subset `B` of an additive commutative monoid `G` is *irreducible balanced* if it is nonempty,
balanced, and does not contain two disjoint nonempty balanced subsets. -/
def IsIrreducibleBalanced (B : Set G) : Prop :=
  B.Nonempty ∧ B.IsBalanced ∧
    ¬ ∃ B₁ B₂ : Set G,
      B₁.Nonempty ∧ B₂.Nonempty ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ Disjoint B₁ B₂ ∧
        B₁.IsBalanced ∧ B₂.IsBalanced

/-- Definitional unfolding of `Set.IsIrreducibleBalanced`. -/
theorem isIrreducibleBalanced_def (B : Set G) :
    IsIrreducibleBalanced B =
      (B.Nonempty ∧ B.IsBalanced ∧
        ¬ ∃ B₁ B₂ : Set G,
          B₁.Nonempty ∧ B₂.Nonempty ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ Disjoint B₁ B₂ ∧
            B₁.IsBalanced ∧ B₂.IsBalanced) :=
  rfl

/-- Logical characterization of `Set.IsIrreducibleBalanced`. -/
@[simp, grind =]
theorem isIrreducibleBalanced_iff {B : Set G} :
    IsIrreducibleBalanced B ↔
      B.Nonempty ∧ B.IsBalanced ∧
        ¬ ∃ B₁ B₂ : Set G,
          B₁.Nonempty ∧ B₂.Nonempty ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ Disjoint B₁ B₂ ∧
            B₁.IsBalanced ∧ B₂.IsBalanced :=
  Iff.rfl

/-- The empty set is vacuously balanced. -/
theorem isBalanced_empty : IsBalanced (∅ : Set G) :=
  fun _ hb ↦ False.elim hb

/-- No singleton set is balanced. -/
theorem not_isBalanced_singleton (a : G) : ¬ IsBalanced ({a} : Set G) := by
  intro h
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, _⟩ := h a (mem_singleton a)
  exact hne ((mem_singleton_iff.mp hb₁).trans (mem_singleton_iff.mp hb₂).symm)

/-- The union of two balanced sets is balanced. -/
theorem IsBalanced.union {B₁ B₂ : Set G} (h₁ : IsBalanced B₁) (h₂ : IsBalanced B₂) :
    IsBalanced (B₁ ∪ B₂) := by
  intro b hb
  rcases hb with hb₁ | hb₂
  · obtain ⟨x, hx, y, hy, hne, hsum⟩ := h₁ b hb₁
    exact ⟨x, mem_union_left B₂ hx, y, mem_union_left B₂ hy, hne, hsum⟩
  · obtain ⟨x, hx, y, hy, hne, hsum⟩ := h₂ b hb₂
    exact ⟨x, mem_union_right B₁ hx, y, mem_union_right B₁ hy, hne, hsum⟩

/-- An injective additive monoid homomorphism maps balanced sets to balanced sets. -/
theorem IsBalanced.image {H F : Type*} [AddCommMonoid H] [FunLike F G H]
    [AddMonoidHomClass F G H] {f : F} (hf : Function.Injective f) {B : Set G}
    (hB : IsBalanced B) : IsBalanced (f '' B) := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := hB b hb
  refine ⟨f b₁, mem_image_of_mem f hb₁, f b₂, mem_image_of_mem f hb₂, hf.ne hne, ?_⟩
  rw [← map_nsmul, hsum, map_add]

/-- Every finite nonempty balanced subset of an additive commutative monoid has cardinality at
least `2`. -/
theorem IsBalanced.two_le_card {B : Finset G} (hBne : B.Nonempty) (hB : IsBalanced (B : Set G)) :
    2 ≤ #B := by
  classical
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, _⟩ := hB b (Finset.mem_coe.mpr hb)
  have hsub : ({b₁, b₂} : Finset G) ⊆ B := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_coe.mp hb₁, Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hb₂)⟩
  calc
    2 = #({b₁, b₂} : Finset G) := (Finset.card_pair hne).symm
    _ ≤ #B := Finset.card_le_card hsub

/-- Every finite nonempty balanced subset of a cancellative additive commutative monoid has
cardinality at least `3`. -/
theorem IsBalanced.three_le_card [IsCancelAdd G] {B : Finset G} (hBne : B.Nonempty)
    (hB : IsBalanced (B : Set G)) : 3 ≤ #B := by
  classical
  have h2 : 2 ≤ #B := IsBalanced.two_le_card hBne hB
  by_contra hlt
  have hcard : #B = 2 := by omega
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := hB b (Finset.mem_coe.mpr hb)
  have hb₁' : b₁ ∈ B := Finset.mem_coe.mp hb₁
  have hb₂' : b₂ ∈ B := Finset.mem_coe.mp hb₂
  have hsub : {b₁, b₂} ⊆ B := Finset.insert_subset_iff.mpr
    ⟨hb₁', Finset.singleton_subset_iff.mpr hb₂'⟩
  have heq : {b₁, b₂} = B :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
  have hb_mem : b ∈ ({b₁, b₂} : Finset G) := heq ▸ hb
  rcases Finset.mem_insert.mp hb_mem with rfl | hb_mem2
  · rw [two_nsmul] at hsum
    exact hne (add_left_cancel hsum)
  · rw [Finset.mem_singleton.mp hb_mem2, two_nsmul] at hsum
    exact hne (add_right_cancel hsum).symm

end BalancedDefs

section BalancedGroup

variable {G : Type*} [AddCommGroup G]

private lemma vadd_set_eq_image_add (g : G) (B : Set G) : g +ᵥ B = (· + g) '' B := by
  ext x
  simp only [Set.mem_vadd_set, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm y g⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm g y⟩

/-- Translating a balanced set by `g` in an additive commutative group yields a balanced set. -/
theorem IsBalanced.translate {B : Set G} (hB : IsBalanced B) (g : G) :
    IsBalanced ((· + g) '' B) := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := hB b hb
  refine ⟨b₁ + g, mem_image_of_mem _ hb₁, b₂ + g, mem_image_of_mem _ hb₂, ?_, ?_⟩
  · intro h
    exact hne (add_right_cancel h)
  · rw [two_nsmul] at hsum ⊢
    calc
      b + g + (b + g) = (b + b) + (g + g) := by abel
      _ = (b₁ + b₂) + (g + g) := by rw [hsum]
      _ = (b₁ + g) + (b₂ + g) := by abel

/-- Pointwise translation `g +ᵥ B` preserves `Set.IsBalanced`. -/
theorem IsBalanced.vadd {B : Set G} (hB : IsBalanced B) (g : G) : IsBalanced (g +ᵥ B) := by
  rw [vadd_set_eq_image_add]
  exact hB.translate g

/-- Translation invariance of `Set.IsBalanced` along `(· + g) '' B`. -/
theorem isBalanced_translate_iff {B : Set G} (g : G) :
    IsBalanced ((· + g) '' B) ↔ IsBalanced B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate g⟩
  have heq : (· + -g) '' ((· + g) '' B) = B := by
    ext x
    simp [add_assoc]
  rw [← heq]
  exact h.translate (-g)

/-- Translation invariance of `Set.IsBalanced` along `g +ᵥ B`. -/
theorem isBalanced_vadd_iff {B : Set G} (g : G) : IsBalanced (g +ᵥ B) ↔ IsBalanced B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.vadd g⟩
  simpa using h.vadd (-g)

/-- Translating an irreducible balanced set by `g` yields an irreducible balanced set. -/
theorem IsIrreducibleBalanced.translate {B : Set G} (hB : IsIrreducibleBalanced B) (g : G) :
    IsIrreducibleBalanced ((· + g) '' B) := by
  refine ⟨hB.1.image _, hB.2.1.translate g, ?_⟩
  rintro ⟨B₁, B₂, h1ne, h2ne, h1sub, h2sub, hdisj, h1bal, h2bal⟩
  refine hB.2.2 ⟨(· + -g) '' B₁, (· + -g) '' B₂, h1ne.image _, h2ne.image _, ?_, ?_, ?_,
    h1bal.translate (-g), h2bal.translate (-g)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hbx⟩ := h1sub hx
    simpa [← hbx] using hb
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hbx⟩ := h2sub hx
    simpa [← hbx] using hb
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, hyx⟩
    have hxy : x = y := add_right_cancel hyx.symm
    exact hdisj hx₁ (hxy ▸ hy₂)

/-- Pointwise translation `g +ᵥ B` preserves `Set.IsIrreducibleBalanced`. -/
theorem IsIrreducibleBalanced.vadd {B : Set G} (hB : IsIrreducibleBalanced B) (g : G) :
    IsIrreducibleBalanced (g +ᵥ B) := by
  rw [vadd_set_eq_image_add]
  exact hB.translate g

/-- Translation invariance of `Set.IsIrreducibleBalanced` along `(· + g) '' B`. -/
theorem isIrreducibleBalanced_translate_iff {B : Set G} (g : G) :
    IsIrreducibleBalanced ((· + g) '' B) ↔ IsIrreducibleBalanced B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate g⟩
  have heq : (· + -g) '' ((· + g) '' B) = B := by
    ext x
    simp [add_assoc]
  rw [← heq]
  exact h.translate (-g)

/-- Translation invariance of `Set.IsIrreducibleBalanced` along `g +ᵥ B`. -/
theorem isIrreducibleBalanced_vadd_iff {B : Set G} (g : G) :
    IsIrreducibleBalanced (g +ᵥ B) ↔ IsIrreducibleBalanced B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.vadd g⟩
  simpa using h.vadd (-g)

end BalancedGroup

section Witnesses

/-- Non-vacuity witness on `ℤ`: `Set.univ` is balanced, whereas `{0, 1, 2}` is not balanced. -/
theorem isBalanced_witness_int :
    Nontrivial ℤ ∧ IsBalanced (Set.univ : Set ℤ) ∧
      ¬ IsBalanced (({0, 1, 2} : Finset ℤ) : Set ℤ) := by
  refine ⟨inferInstance, fun b _ ↦ ⟨b - 1, mem_univ _, b + 1, mem_univ _, by omega, by ring⟩, ?_⟩
  intro h
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := h 2 (by simp)
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hb₁ hb₂
  rw [two_nsmul] at hsum
  rcases hb₁ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl <;> omega

/-- Positive irreducible balanced witness on `ZMod 3`: `Set.univ` is irreducible balanced. -/
theorem isIrreducibleBalanced_univ_zmod_three :
    IsIrreducibleBalanced (Set.univ : Set (ZMod 3)) := by
  refine ⟨Set.univ_nonempty, ?_, ?_⟩
  · intro b _
    refine ⟨b + 1, mem_univ _, b + 2, mem_univ _, ?_, ?_⟩
    · intro h
      have h12 : (1 : ZMod 3) = 2 := add_left_cancel h
      exact absurd h12 (by decide)
    · rw [two_nsmul]
      have h3 : (1 : ZMod 3) + 2 = 0 := by decide
      calc
        b + b = b + b + (1 + 2) := by rw [h3, add_zero]
        _ = (b + 1) + (b + 2) := by abel
  · rintro ⟨B₁, B₂, h1ne, h2ne, _, _, hdisj, h1bal, h2bal⟩
    classical
    let C₁ : Finset (ZMod 3) := (Set.toFinite B₁).toFinset
    let C₂ : Finset (ZMod 3) := (Set.toFinite B₂).toFinset
    have hC₁_ne : C₁.Nonempty := by
      obtain ⟨x, hx⟩ := h1ne
      exact ⟨x, (Set.toFinite B₁).mem_toFinset.mpr hx⟩
    have hC₂_ne : C₂.Nonempty := by
      obtain ⟨x, hx⟩ := h2ne
      exact ⟨x, (Set.toFinite B₂).mem_toFinset.mpr hx⟩
    have hC₁_bal : IsBalanced (C₁ : Set (ZMod 3)) := by simpa [C₁] using h1bal
    have hC₂_bal : IsBalanced (C₂ : Set (ZMod 3)) := by simpa [C₂] using h2bal
    have h3_1 : 3 ≤ #C₁ := IsBalanced.three_le_card hC₁_ne hC₁_bal
    have h3_2 : 3 ≤ #C₂ := IsBalanced.three_le_card hC₂_ne hC₂_bal
    have hC_disj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hdisj (by simpa [C₁] using hx1) (by simpa [C₂] using hx2)
    have hsum : #(C₁ ∪ C₂) = #C₁ + #C₂ := Finset.card_union_of_disjoint hC_disj
    have hle : #(C₁ ∪ C₂) ≤ 3 :=
      (Finset.card_le_univ (C₁ ∪ C₂)).trans (by rw [ZMod.card])
    omega

end Witnesses

end Set

namespace Finset

section BalancedFinset

variable {G : Type*} [AddCommGroup G]

/-- Translating a balanced `Finset` by `g` preserves `Set.IsBalanced`. -/
theorem isBalanced_image_add [DecidableEq G] {B : Finset G} (hB : Set.IsBalanced (B : Set G))
    (g : G) : Set.IsBalanced ((B.image (· + g) : Finset G) : Set G) := by
  simpa [Finset.coe_image] using hB.translate g

/-- Translating an irreducible balanced `Finset` by `g` preserves
`Set.IsIrreducibleBalanced`. -/
theorem isIrreducibleBalanced_image_add [DecidableEq G] {B : Finset G}
    (hB : Set.IsIrreducibleBalanced (B : Set G)) (g : G) :
    Set.IsIrreducibleBalanced ((B.image (· + g) : Finset G) : Set G) := by
  simpa [Finset.coe_image] using hB.translate g

end BalancedFinset

section MinimalBalanced

/-- Every finite nonempty balanced subset `B` of an additive commutative monoid contains a
minimal nonempty balanced subset `B' ⊆ B`, which is in particular irreducible balanced. -/
theorem exists_minimal_isBalanced_subset {G : Type*} [AddCommMonoid G] {B : Finset G}
    (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set G)) :
    ∃ B' ⊆ B, B'.Nonempty ∧ Set.IsBalanced (B' : Set G) ∧
      (∀ C ⊆ B', C.Nonempty → Set.IsBalanced (C : Set G) → C = B') ∧
      Set.IsIrreducibleBalanced (B' : Set G) := by
  classical
  let cands : Finset (Finset G) :=
    B.powerset.filter fun C ↦ C.Nonempty ∧ Set.IsBalanced (C : Set G)
  have hB_mem : B ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hBne, hB⟩
  obtain ⟨B', hB'mem, hB'min⟩ := Finset.exists_min_image cands Finset.card ⟨B, hB_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB'mem
  obtain ⟨hB'sub, hB'ne, hB'bal⟩ := hB'mem
  have hmin : ∀ C ⊆ B', C.Nonempty → Set.IsBalanced (C : Set G) → C = B' := by
    intro C hCB' hCne hCbal
    have hCmem : C ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hCB'.trans hB'sub), hCne, hCbal⟩
    exact Finset.eq_of_subset_of_card_le hCB' (hB'min C hCmem)
  refine ⟨B', hB'sub, hB'ne, hB'bal, hmin, ?_⟩
  refine ⟨Finset.coe_nonempty.mpr hB'ne, hB'bal, ?_⟩
  rintro ⟨B₁, B₂, h1ne, h2ne, h1sub, h2sub, hdisj, h1bal, h2bal⟩
  let C₁ : Finset G := (B'.finite_toSet.subset h1sub).toFinset
  let C₂ : Finset G := (B'.finite_toSet.subset h2sub).toFinset
  have hC₁_sub : C₁ ⊆ B' := fun x hx ↦
    Finset.mem_coe.mp (h1sub ((B'.finite_toSet.subset h1sub).mem_toFinset.mp hx))
  have hC₂_sub : C₂ ⊆ B' := fun x hx ↦
    Finset.mem_coe.mp (h2sub ((B'.finite_toSet.subset h2sub).mem_toFinset.mp hx))
  have hC₁_ne : C₁.Nonempty := by
    obtain ⟨x, hx⟩ := h1ne
    exact ⟨x, (B'.finite_toSet.subset h1sub).mem_toFinset.mpr hx⟩
  have hC₂_ne : C₂.Nonempty := by
    obtain ⟨x, hx⟩ := h2ne
    exact ⟨x, (B'.finite_toSet.subset h2sub).mem_toFinset.mpr hx⟩
  have hC₁_coe : (C₁ : Set G) = B₁ := by
    ext x
    simp [C₁]
  have hC₂_coe : (C₂ : Set G) = B₂ := by
    ext x
    simp [C₂]
  have hC₁_eq : C₁ = B' := hmin C₁ hC₁_sub hC₁_ne (hC₁_coe ▸ h1bal)
  have hC₂_eq : C₂ = B' := hmin C₂ hC₂_sub hC₂_ne (hC₂_coe ▸ h2bal)
  obtain ⟨x, hx⟩ := hB'ne
  have hx1 : x ∈ B₁ := hC₁_coe ▸ hC₁_eq.symm ▸ Finset.mem_coe.mpr hx
  have hx2 : x ∈ B₂ := hC₂_coe ▸ hC₂_eq.symm ▸ Finset.mem_coe.mpr hx
  exact Set.disjoint_left.mp hdisj hx1 hx2

end MinimalBalanced

section MinSubgroupSpan

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The minimum subgroup span `minspan(C) = min_{g ∈ G} |⟨C + g⟩|` of a finite subset `C` of a
finite abelian group `G`. -/
noncomputable def minSubgroupSpan (C : Finset G) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun g : G ↦
    Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G)))

/-- Definitional unfolding of `Finset.minSubgroupSpan`. -/
theorem minSubgroupSpan_def (C : Finset G) :
    C.minSubgroupSpan =
      Finset.univ.inf' Finset.univ_nonempty fun g : G ↦
        Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G))) :=
  rfl

/-- Characterization of `Finset.minSubgroupSpan` using `Finset.image (· + g)`. -/
theorem minSubgroupSpan_eq_inf_image [DecidableEq G] (C : Finset G) :
    C.minSubgroupSpan =
      Finset.univ.inf' Finset.univ_nonempty fun g : G ↦
        Nat.card (AddSubgroup.closure ((C.image (· + g) : Finset G) : Set G)) := by
  simp [minSubgroupSpan_def]

/-- `C.minSubgroupSpan` bounds the cardinality of `⟨C + g⟩` from below for every `g : G`. -/
theorem minSubgroupSpan_le (C : Finset G) (g : G) :
    C.minSubgroupSpan ≤ Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G))) :=
  Finset.inf'_le _ (Finset.mem_univ g)

/-- `C.minSubgroupSpan` bounds the cardinality of `⟨C.image (· + g)⟩` from below for every
`g : G`. -/
theorem minSubgroupSpan_le_image [DecidableEq G] (C : Finset G) (g : G) :
    C.minSubgroupSpan ≤
      Nat.card (AddSubgroup.closure ((C.image (· + g) : Finset G) : Set G)) := by
  simpa [Finset.coe_image] using minSubgroupSpan_le C g

/-- There exists `g : G` attaining `C.minSubgroupSpan = Nat.card ⟨C + g⟩`. -/
theorem exists_minSubgroupSpan_eq (C : Finset G) :
    ∃ g : G, C.minSubgroupSpan = Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G))) := by
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun g : G ↦ Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G))))
  exact ⟨g, hg⟩

/-- `C.minSubgroupSpan` is strictly positive for any subset `C` of a finite abelian group `G`. -/
theorem minSubgroupSpan_pos (C : Finset G) : 0 < C.minSubgroupSpan := by
  obtain ⟨g, hg⟩ := exists_minSubgroupSpan_eq C
  rw [hg]
  exact Nat.card_pos

/-- Translating a subset preserves `Finset.minSubgroupSpan`. -/
theorem minSubgroupSpan_image_add [DecidableEq G] (C : Finset G) (h : G) :
    (C.image (· + h)).minSubgroupSpan = C.minSubgroupSpan := by
  let f : G → ℕ := fun g ↦ Nat.card (AddSubgroup.closure ((· + g) '' (C : Set G)))
  have hcongr : ∀ g : G,
      Nat.card (AddSubgroup.closure ((· + g) '' ((C.image (· + h) : Finset G) : Set G))) =
        f (h + g) := by
    intro g
    have himg : (· + g) '' ((C.image (· + h) : Finset G) : Set G) =
        (· + (h + g)) '' (C : Set G) := by
      ext x
      simp [add_assoc]
    rw [himg]
  rw [minSubgroupSpan_def, minSubgroupSpan_def]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun g _ ↦ ?_
    calc
      Finset.univ.inf' Finset.univ_nonempty
          (fun g' : G ↦
            Nat.card (AddSubgroup.closure ((· + g') '' ((C.image (· + h) : Finset G) : Set G))))
        ≤ Nat.card
            (AddSubgroup.closure ((· + (g - h)) '' ((C.image (· + h) : Finset G) : Set G))) :=
          Finset.inf'_le _ (Finset.mem_univ (g - h))
      _ = f (h + (g - h)) := hcongr (g - h)
      _ = f g := by simp [f]
  · refine Finset.le_inf' _ _ fun g _ ↦ ?_
    rw [hcongr g]
    exact Finset.inf'_le f (Finset.mem_univ (h + g))

/-- For any nonempty balanced subset `B` of a finite abelian group `G`,
`Nat.minFac (Fintype.card G) ≤ B.minSubgroupSpan`. -/
theorem minFac_le_minSubgroupSpan_of_isBalanced {B : Finset G}
    (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set G)) :
    Nat.minFac (Fintype.card G) ≤ B.minSubgroupSpan := by
  classical
  obtain ⟨g, hg⟩ := exists_minSubgroupSpan_eq B
  rw [hg]
  let H : AddSubgroup G := AddSubgroup.closure ((B.image (· + g) : Finset G) : Set G)
  have hH_eq : Nat.card (AddSubgroup.closure ((· + g) '' (B : Set G))) = Nat.card H := by
    simp [H]
  rw [hH_eq]
  have hB' : Set.IsBalanced ((B.image (· + g) : Finset G) : Set G) :=
    isBalanced_image_add hB g
  have hcard3 : 3 ≤ #(B.image (· + g)) :=
    Set.IsBalanced.three_le_card (hBne.image _) hB'
  have hH_ge2 : 1 < Nat.card H := by
    have hsub : ((B.image (· + g) : Finset G) : Set G) ⊆ (H : Set G) :=
      AddSubgroup.subset_closure
    have hex : ∃ x ∈ B.image (· + g), x ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub0 : B.image (· + g) ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (hno x hx)
      have hle1 := Finset.card_le_card hsub0
      rw [Finset.card_singleton] at hle1
      omega
    obtain ⟨x, hx, hx0⟩ := hex
    have hxH : (⟨x, hsub hx⟩ : H) ≠ 0 := by
      intro h0
      exact hx0 (congr_arg Subtype.val h0)
    have hnt : Nontrivial H := ⟨⟨⟨x, hsub hx⟩, 0, hxH⟩⟩
    exact Finite.one_lt_card
  have hdvd : Nat.card H ∣ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_addSubgroup_dvd_card H
  exact Nat.minFac_le_of_dvd hH_ge2 hdvd

end MinSubgroupSpan

end Finset

namespace AddCommGroup

section MinBalancedCard

/-- The minimum cardinality `b(G) ∈ ℕ∞` of a nonempty balanced subset of an abelian group `G`,
taking the value `⊤` when `G` has no nonempty balanced subset. -/
noncomputable def minBalancedCard (G : Type*) [AddCommGroup G] : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ B : Finset G, B.Nonempty ∧ Set.IsBalanced (B : Set G) ∧ (#B : ℕ∞) = n}

/-- Definitional unfolding of `AddCommGroup.minBalancedCard`. -/
theorem minBalancedCard_def (G : Type*) [AddCommGroup G] :
    minBalancedCard G =
      sInf {n : ℕ∞ | ∃ B : Finset G, B.Nonempty ∧ Set.IsBalanced (B : Set G) ∧ (#B : ℕ∞) = n} :=
  rfl

/-- Any nonempty balanced subset `B` of `G` gives an upper bound `minBalancedCard G ≤ #B`. -/
theorem minBalancedCard_le_card {G : Type*} [AddCommGroup G] {B : Finset G}
    (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set G)) :
    minBalancedCard G ≤ (#B : ℕ∞) :=
  sInf_le ⟨B, hBne, hB, rfl⟩

/-- Every nonempty balanced subset has size at least `3`, so `3 ≤ minBalancedCard G`. -/
theorem three_le_minBalancedCard (G : Type*) [AddCommGroup G] :
    (3 : ℕ∞) ≤ minBalancedCard G := by
  refine le_sInf ?_
  rintro n ⟨B, hBne, hB, rfl⟩
  exact_mod_cast Set.IsBalanced.three_le_card hBne hB

/-- If a prime `p` divides `Fintype.card G`, then `b(G) ≤ b(ZMod p)`. -/
theorem minBalancedCard_le_min_prime {G : Type*} [AddCommGroup G] [Fintype G] {p : ℕ}
    [Fact p.Prime] (hdvd : p ∣ Fintype.card G) :
    minBalancedCard G ≤ minBalancedCard (ZMod p) := by
  classical
  refine le_sInf ?_
  rintro n ⟨B, hBne, hB, rfl⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  let φ0 : ℤ →+ G := zmultiplesHom G x
  let φ : ZMod p →+ G := ZMod.lift p ⟨φ0, by simp [φ0, ← hx]⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hlift : φ ((a.val : ℤ) : ZMod p) = (a.val : ℤ) • x :=
      ZMod.lift_coe (n := p) ⟨φ0, by simp [φ0, ← hx]⟩ (a.val : ℤ)
    have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    have ha' : a.val • x = 0 := by
      rw [← natCast_zsmul, ← hlift, hcast]
      exact ha
    have hdvd_ord : addOrderOf x ∣ a.val := addOrderOf_dvd_of_nsmul_eq_zero ha'
    have hdvd_a : p ∣ a.val := by simpa [hx] using hdvd_ord
    have hmod : a.val % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_a
    have hlt : a.val < p := ZMod.val_lt a
    have hval0 : a.val = 0 := by
      rw [Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    exact ZMod.val_injective p (by simpa using hval0)
  have himg_bal : Set.IsBalanced ((B.image φ : Finset G) : Set G) := by
    simpa [Finset.coe_image] using hB.image hinj
  have hcard : #(B.image φ) = #B := Finset.card_image_of_injective B hinj
  calc
    minBalancedCard G ≤ (#(B.image φ) : ℕ∞) := minBalancedCard_le_card (hBne.image φ) himg_bal
    _ = (#B : ℕ∞) := by rw [hcard]

end MinBalancedCard

end AddCommGroup

namespace Finset

section AdditiveBasis

/-- The subset-sum span of a finite set `S` is contained in the additive subgroup generated by
`S`. -/
theorem subsetSumSpan_subset_addSubgroupClosure {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) :
    (S.subsetSumSpan : Set G) ⊆ (AddSubgroup.closure (S : Set G) : Set G) := by
  intro y hy
  obtain ⟨T, hTS, rfl⟩ := mem_subsetSumSpan_iff.mp hy
  exact sum_mem fun x hx ↦ AddSubgroup.subset_closure (hTS hx)

private lemma exists_nat_coeff_sum_eq_of_mem_closure {G : Type*} [AddCommGroup G]
    (S U : Finset G) (hU : ∀ n : G → ℕ, ∑ x ∈ S, n x • x ∈ U)
    {y : G} (hy : y ∈ AddSubgroup.closure (S : Set G)) :
    ∃ n : G → ℕ, ∑ x ∈ S, n x • x = y := by
  classical
  refine AddSubgroup.closure_induction (p := fun y _ ↦ ∃ n : G → ℕ, ∑ x ∈ S, n x • x = y)
    ?_ ?_ ?_ ?_ hy
  · exact fun x hx ↦ ⟨fun z ↦ if z = x then 1 else 0, by simp [Finset.mem_coe.mp hx]⟩
  · exact ⟨0, by simp⟩
  · rintro a b _ _ ⟨na, ha⟩ ⟨nb, hb⟩
    exact ⟨na + nb, by simp [add_nsmul, Finset.sum_add_distrib, ha, hb]⟩
  · rintro a _ ⟨na, ha⟩
    have hmul : ∀ k : ℕ, k • a ∈ U := fun k ↦ by
      have hk : k • a = ∑ x ∈ S, (k * na x) • x := by
        rw [← ha, Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (mul_nsmul' x k (na x)).symm
      exact hk ▸ hU _
    obtain ⟨j₁, j₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (#U + 1) ↦ (⟨(j : ℕ) • a, hmul j⟩ : U)) (by simp)
    have hval : (j₁ : ℕ) • a = (j₂ : ℕ) • a := congrArg Subtype.val hfeq
    let d : ℕ := max (j₁ : ℕ) (j₂ : ℕ) - min (j₁ : ℕ) (j₂ : ℕ)
    have hd1 : 1 ≤ d := by have := Fin.val_ne_of_ne hne; omega
    have hd0 : d • a = 0 := by
      have h1 : d • a + min (j₁ : ℕ) (j₂ : ℕ) • a = max (j₁ : ℕ) (j₂ : ℕ) • a := by
        rw [← add_nsmul, Nat.sub_add_cancel min_le_max]
      have h2 : min (j₁ : ℕ) (j₂ : ℕ) • a = max (j₁ : ℕ) (j₂ : ℕ) • a := by
        rcases le_total (j₁ : ℕ) (j₂ : ℕ) with h | h <;> simp [h, hval]
      exact add_right_cancel (h1.trans (by rw [h2, zero_add]))
    have hneg : -a = (d - 1) • a :=
      (eq_neg_of_add_eq_zero_left ((succ_nsmul a (d - 1)).symm.trans
        ((congrArg (· • a) (Nat.sub_add_cancel hd1)).trans hd0))).symm
    refine ⟨fun x ↦ (d - 1) * na x, ?_⟩
    rw [hneg, ← ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ mul_nsmul' x (d - 1) (na x)

private inductive ReachN {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | zero (x : α) : ReachN r 0 x x
  | succ {n : ℕ} {x y z : α} : r x y → ReachN r n y z → ReachN r (n + 1) x z

private lemma reachN_iff_reflTransGen {α : Type*} (r : α → α → Prop) (x y : α) :
    (∃ n : ℕ, ReachN r n x y) ↔ Relation.ReflTransGen r x y := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      cases hn
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      cases hn with
      | succ hxz hzy => exact Relation.ReflTransGen.head hxz (ih _ hzy)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, ReachN.zero y⟩
    | head hxz _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, ReachN.succ hxz hn⟩

/-- **Directed reachability in irreducible balanced sets**: if `B` is a finite irreducible balanced
subset of an additive commutative monoid `G`, `B' ⊆ B` is a minimal nonempty balanced subset with
`g' ∈ B'`, and `step₁, step₂ : G → G` assign distinct midpoint decompositions `2 • x = step₁ x +
step₂ x` in `B` preserving `B'`, then every `b ∈ B` reaches `g'` along a directed path in `B`. -/
theorem reflTransGen_of_isIrreducibleBalanced {G : Type*} [AddCommMonoid G]
    {B B' : Finset G} (hB : Set.IsIrreducibleBalanced (B : Set G)) (hB'sub : B' ⊆ B)
    (hB'bal : Set.IsBalanced (B' : Set G))
    (hB'min : ∀ C ⊆ B', C.Nonempty → Set.IsBalanced (C : Set G) → C = B')
    {g' : G} (hg' : g' ∈ B') (step₁ step₂ : G → G)
    (hstepB : ∀ x ∈ B, step₁ x ∈ B ∧ step₂ x ∈ B ∧ step₁ x ≠ step₂ x ∧ 2 • x = step₁ x + step₂ x)
    (hstepB' : ∀ x ∈ B', step₁ x ∈ B' ∧ step₂ x ∈ B')
    {b : G} (hb : b ∈ B) :
    Relation.ReflTransGen (fun x y ↦ x ∈ B ∧ (y = step₁ x ∨ y = step₂ x)) b g' := by
  classical
  let edge : G → G → Prop := fun x y ↦ x ∈ B ∧ (y = step₁ x ∨ y = step₂ x)
  let Reach : G → G → Prop := Relation.ReflTransGen edge
  have hreach_mem_B' : ∀ {x y : G}, x ∈ B' → Reach x y → y ∈ B' := by
    intro x y hx hxy
    induction hxy with
    | refl => exact hx
    | @tail a c _ hac ih =>
      rcases hac with ⟨_, rfl | rfl⟩
      · exact (hstepB' a ih).1
      · exact (hstepB' a ih).2
  have hR_bal : ∀ h ∈ B,
      (B.filter fun x ↦ Reach h x).Nonempty ∧
        Set.IsBalanced ((B.filter fun x ↦ Reach h x : Finset G) : Set G) := by
    intro h hh
    refine ⟨⟨h, Finset.mem_filter.mpr ⟨hh, Relation.ReflTransGen.refl⟩⟩, ?_⟩
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxB, hxh⟩ := hx
    have hs := hstepB x hxB
    refine ⟨step₁ x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs.1,
        hxh.tail ⟨hxB, Or.inl rfl⟩⟩),
      step₂ x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs.2.1,
        hxh.tail ⟨hxB, Or.inr rfl⟩⟩),
      hs.2.2.1, hs.2.2.2⟩
  have hRb_ne : (B.filter fun x ↦ Reach b x).Nonempty := (hR_bal b hb).1
  have hRb_bal : Set.IsBalanced ((B.filter fun x ↦ Reach b x : Finset G) : Set G) :=
    (hR_bal b hb).2
  have hnot_disj : ¬ Disjoint ((B.filter fun x ↦ Reach b x : Finset G) : Set G) (B' : Set G) := by
    intro hdisj
    exact hB.2.2 ⟨_, _, Finset.coe_nonempty.mpr hRb_ne, Finset.coe_nonempty.mpr ⟨g', hg'⟩,
      Finset.coe_subset.mpr (Finset.filter_subset _ _), Finset.coe_subset.mpr hB'sub,
      hdisj, hRb_bal, hB'bal⟩
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨c, hcR, hcB'⟩ := hnot_disj
  rw [Finset.mem_coe, Finset.mem_filter] at hcR
  have hc_reach : (B.filter fun x ↦ Reach c x) = B' := by
    refine hB'min _ (fun x hx ↦ ?_) (hR_bal c hcR.1).1 (hR_bal c hcR.1).2
    rw [Finset.mem_filter] at hx
    exact hreach_mem_B' hcB' hx.2
  have hg'_mem : g' ∈ B.filter fun x ↦ Reach c x := hc_reach ▸ hg'
  rw [Finset.mem_filter] at hg'_mem
  exact hcR.2.trans hg'_mem.2

private lemma exists_reachN_of_steps {G : Type*} [AddCommMonoid G]
    {B B' : Finset G} (hB : Set.IsIrreducibleBalanced (B : Set G)) (hB'sub : B' ⊆ B)
    (hB'bal : Set.IsBalanced (B' : Set G))
    (hB'min : ∀ C ⊆ B', C.Nonempty → Set.IsBalanced (C : Set G) → C = B')
    {g' : G} (hg' : g' ∈ B') (step₁ step₂ : G → G)
    (hstepB : ∀ x ∈ B, step₁ x ∈ B ∧ step₂ x ∈ B ∧ step₁ x ≠ step₂ x ∧ 2 • x = step₁ x + step₂ x)
    (hstepB' : ∀ x ∈ B', step₁ x ∈ B' ∧ step₂ x ∈ B') :
    ∀ b ∈ B, ∃ n, ReachN (fun x y ↦ x ∈ B ∧ (y = step₁ x ∨ y = step₂ x)) n b g' := fun _ hb ↦
  (reachN_iff_reflTransGen _ _ _).mpr
    (reflTransGen_of_isIrreducibleBalanced hB hB'sub hB'bal hB'min hg' step₁ step₂
      hstepB hstepB' hb)

private lemma weight_compression_step {G : Type*} [AddCommGroup G]
    {B : Finset G} {g y : G} {N : ℕ} {w : G → ℕ} (k : B → ℕ)
    (hk_card : ∑ c : B, k c = N) (hk_sum : ∑ c : B, k c • (c.1 + g) = y)
    {b u₁ u₂ : B} (hk2 : 2 ≤ k b) (hsum2 : 2 • b.1 = u₁.1 + u₂.1)
    (hw_gt : 2 * w b.1 < w u₁.1 + w u₂.1) :
    ∃ k' : B → ℕ, (∀ c : B, k' c < N + 1) ∧ ∑ c : B, k' c = N ∧
      ∑ c : B, k' c • (c.1 + g) = y ∧ ∑ c : B, k c * w c.1 < ∑ c : B, k' c * w c.1 := by
  classical
  let k' : B → ℕ := fun c ↦
    (if c = b then k c - 2 else k c) + (if c = u₁ then 1 else 0) + (if c = u₂ then 1 else 0)
  have hk'_card : ∑ c : B, k' c = N := by
    have hsub : ∑ c : B, (if c = b then k c - 2 else k c) + 2 = ∑ c : B, k c := by
      rw [← Finset.add_sum_erase Finset.univ (fun c : B ↦ if c = b then k c - 2 else k c)
          (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ b)]
      have her : ∑ c ∈ Finset.univ.erase b, (if c = b then k c - 2 else k c) =
          ∑ c ∈ Finset.univ.erase b, k c :=
        Finset.sum_congr rfl fun c hc ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_erase.mp hc).1
      rw [her, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      omega
    simp only [k', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hk'_y : ∑ c : B, k' c • (c.1 + g) = y := by
    have hstep_g : 2 • (b.1 + g) = (u₁.1 + g) + (u₂.1 + g) := by
      rw [two_nsmul] at hsum2 ⊢
      calc
        b.1 + g + (b.1 + g) = (b.1 + b.1) + (g + g) := by abel
        _ = (u₁.1 + u₂.1) + (g + g) := by rw [hsum2]
        _ = (u₁.1 + g) + (u₂.1 + g) := by abel
    have hsum_k' : ∑ c : B, k' c • (c.1 + g) =
        ∑ c : B, (if c = b then k c - 2 else k c) • (c.1 + g) + (u₁.1 + g) + (u₂.1 + g) := by
      simp only [k', add_nsmul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_sub :
        ∑ c : B, (if c = b then k c - 2 else k c) • (c.1 + g) + 2 • (b.1 + g) = y := by
      rw [← hk_sum,
        ← Finset.add_sum_erase Finset.univ
          (fun c : B ↦ (if c = b then k c - 2 else k c) • (c.1 + g)) (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ (fun c : B ↦ k c • (c.1 + g)) (Finset.mem_univ b)]
      have her :
          ∑ c ∈ Finset.univ.erase b, (if c = b then k c - 2 else k c) • (c.1 + g) =
            ∑ c ∈ Finset.univ.erase b, k c • (c.1 + g) :=
        Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
      rw [her, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hk2_eq : (k b - 2) • (b.1 + g) + 2 • (b.1 + g) = k b • (b.1 + g) := by
        rw [← add_nsmul, Nat.sub_add_cancel hk2]
      calc
        (k b - 2) • (b.1 + g) + ∑ x ∈ Finset.univ.erase b, k x • (x.1 + g) + 2 • (b.1 + g)
          = ((k b - 2) • (b.1 + g) + 2 • (b.1 + g)) +
              ∑ x ∈ Finset.univ.erase b, k x • (x.1 + g) := by abel
        _ = k b • (b.1 + g) + ∑ x ∈ Finset.univ.erase b, k x • (x.1 + g) := by rw [hk2_eq]
    have hsum_add :
        ∑ c : B, k' c • (c.1 + g) + 2 • (b.1 + g) = y + ((u₁.1 + g) + (u₂.1 + g)) := by
      calc
        ∑ c : B, k' c • (c.1 + g) + 2 • (b.1 + g)
          = (∑ c : B, (if c = b then k c - 2 else k c) • (c.1 + g) + 2 • (b.1 + g)) +
              ((u₁.1 + g) + (u₂.1 + g)) := by
            rw [hsum_k']
            abel
        _ = y + ((u₁.1 + g) + (u₂.1 + g)) := by rw [hsum_sub]
    rw [hstep_g] at hsum_add
    exact add_right_cancel hsum_add
  have hk'_w : ∑ c : B, k c * w c.1 < ∑ c : B, k' c * w c.1 := by
    have hsum_w' : ∑ c : B, k' c * w c.1 =
        ∑ c : B, (if c = b then k c - 2 else k c) * w c.1 + w u₁.1 + w u₂.1 := by
      simp only [k', add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_wsub : ∑ c : B, (if c = b then k c - 2 else k c) * w c.1 + 2 * w b.1 =
        ∑ c : B, k c * w c.1 := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun c : B ↦ (if c = b then k c - 2 else k c) * w c.1) (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ (fun c : B ↦ k c * w c.1) (Finset.mem_univ b)]
      have her :
          ∑ c ∈ Finset.univ.erase b, (if c = b then k c - 2 else k c) * w c.1 =
            ∑ c ∈ Finset.univ.erase b, k c * w c.1 :=
        Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
      rw [her, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hk2_eq : (k b - 2) * w b.1 + 2 * w b.1 = k b * w b.1 := by
        rw [← add_mul, Nat.sub_add_cancel hk2]
      omega
    omega
  refine ⟨k', fun c ↦ ?_, hk'_card, hk'_y, hk'_w⟩
  have hle : k' c ≤ ∑ d : B, k' d :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  omega

/-- **Additive basis theorem for irreducible balanced sets**: if `B` is a finite irreducible
balanced subset of an abelian group `G`, then there exists `g ∈ -B` such that `B + g` is an
additive basis for its generated subgroup `⟨B + g⟩`. -/
theorem exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan {G : Type*} [AddCommGroup G]
    [DecidableEq G] {B : Finset G} (hB : Set.IsIrreducibleBalanced (B : Set G)) :
    ∃ g ∈ -B,
      (AddSubgroup.closure ((B.image (· + g) : Finset G) : Set G) : Set G) ⊆
        ((B.image (· + g)).subsetSumSpan : Set G) := by
  classical
  have hBne : B.Nonempty := Finset.coe_nonempty.mp hB.1
  have hBbal : Set.IsBalanced (B : Set G) := hB.2.1
  obtain ⟨B', hB'sub, hB'ne, hB'bal, hB'min, _⟩ := exists_minimal_isBalanced_subset hBne hBbal
  obtain ⟨g', hg'⟩ := hB'ne
  let g : G := -g'
  have hg_mem : g ∈ -B := Finset.mem_neg.mpr ⟨g', hB'sub hg', rfl⟩
  have hstep_exists : ∀ x : G, ∃ p : G × G,
      (x ∈ B → p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ 2 • x = p.1 + p.2) ∧
      (x ∈ B' → p.1 ∈ B' ∧ p.2 ∈ B') := by
    intro x
    by_cases hx' : x ∈ B'
    · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := hB'bal x (Finset.mem_coe.mpr hx')
      exact ⟨(b₁, b₂), fun _ ↦ ⟨hB'sub hb₁, hB'sub hb₂, hne, hsum⟩, fun _ ↦ ⟨hb₁, hb₂⟩⟩
    · by_cases hx : x ∈ B
      · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ := hBbal x (Finset.mem_coe.mpr hx)
        exact ⟨(b₁, b₂), fun _ ↦ ⟨hb₁, hb₂, hne, hsum⟩, fun h ↦ absurd h hx'⟩
      · exact ⟨(0, 0), fun h ↦ absurd h hx, fun h ↦ absurd h hx'⟩
  choose step hstep_spec using hstep_exists
  let step₁ : G → G := fun x ↦ (step x).1
  let step₂ : G → G := fun x ↦ (step x).2
  let edge : G → G → Prop := fun x y ↦ x ∈ B ∧ (y = step₁ x ∨ y = step₂ x)
  have hexN : ∀ b ∈ B, ∃ n, ReachN edge n b g' :=
    exists_reachN_of_steps hB hB'sub hB'bal hB'min hg' step₁ step₂
      (fun x hx ↦ (hstep_spec x).1 hx) (fun x hx ↦ (hstep_spec x).2 hx)
  let s : G → ℕ := fun b ↦ if hb : b ∈ B then Nat.find (hexN b hb) else 0
  have hs_spec : ∀ b (hb : b ∈ B), ReachN edge (s b) b g' := fun b hb ↦ by
    simp only [s, hb, ↓reduceDIte]
    exact Nat.find_spec (hexN b hb)
  have hs_le : ∀ b (hb : b ∈ B) (n : ℕ), ReachN edge n b g' → s b ≤ n := fun b hb _ hn ↦ by
    simp only [s, hb, ↓reduceDIte]
    exact Nat.find_min' (hexN b hb) hn
  let M : ℕ := B.sup s
  let w : G → ℕ := fun b ↦ 2 ^ (M - s b)
  have hnat_span : ∀ m_img : G → ℕ,
      ∑ x ∈ B.image (· + g), m_img x • x ∈ (B.image (· + g)).subsetSumSpan := by
    intro m_img
    set y : G := ∑ x ∈ B.image (· + g), m_img x • x
    let n : G → ℕ := fun b ↦ m_img (b + g)
    have hn_sum : ∑ b ∈ B, n b • (b + g) = y :=
      (Finset.sum_image (f := fun x : G ↦ m_img x • x)
        (fun a _ b _ h ↦ add_right_cancel h)).symm
    let N : ℕ := ∑ b ∈ B, n b
    let Pi : Finset (B → ℕ) := Fintype.piFinset fun _ : B ↦ Finset.range (N + 1)
    let S : Finset (B → ℕ) := Pi.filter fun k ↦
      (∑ b : B, k b = N) ∧ (∑ b : B, k b • (b.1 + g) = y)
    have hk0_mem : (fun b : B ↦ n b.1) ∈ S := by
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun b ↦ Finset.mem_range.mpr ?_, ?_, ?_⟩
      · have hle : n b.1 ≤ ∑ c : B, n c.1 :=
          Finset.single_le_sum (f := fun c : B ↦ n c.1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ b)
        have heq : ∑ c : B, n c.1 = N := Finset.sum_coe_sort B n
        omega
      · exact Finset.sum_coe_sort B n
      · exact (Finset.sum_coe_sort B (fun b ↦ n b • (b + g))).trans hn_sum
    obtain ⟨k, hkS, hkmax⟩ :=
      Finset.exists_max_image S (fun m ↦ ∑ b : B, m b * w b.1) ⟨_, hk0_mem⟩
    rw [Finset.mem_filter] at hkS
    obtain ⟨_, hk_card, hk_sum⟩ := hkS
    have hk_le_one : ∀ b : B, b.1 ≠ g' → k b ≤ 1 := by
      intro b hbg'
      by_contra hgt
      have hk2 : 2 ≤ k b := by omega
      have hs_pos : 0 < s b.1 := by
        by_contra hs0
        have hr0 := hs_spec b.1 b.2
        rw [show s b.1 = 0 by omega] at hr0
        cases hr0
        exact hbg' rfl
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
      have hrm := hs_spec b.1 b.2
      rw [hm] at hrm
      have hstep_choice : ∃ u₁ u₂ : B,
          2 • b.1 = u₁.1 + u₂.1 ∧ s u₁.1 + 1 ≤ s b.1 := by
        cases hrm with
        | succ hbedge hbreach =>
          rcases hbedge with ⟨_, rfl | rfl⟩
          · have hs1 := (hstep_spec b.1).1 b.2
            refine ⟨⟨step₁ b.1, hs1.1⟩, ⟨step₂ b.1, hs1.2.1⟩, hs1.2.2.2, ?_⟩
            have hle := hs_le (step₁ b.1) hs1.1 m hbreach
            dsimp only; omega
          · have hs1 := (hstep_spec b.1).1 b.2
            refine ⟨⟨step₂ b.1, hs1.2.1⟩, ⟨step₁ b.1, hs1.1⟩,
              hs1.2.2.2.trans (add_comm (step₁ b.1) (step₂ b.1)), ?_⟩
            have hle := hs_le (step₂ b.1) hs1.2.1 m hbreach
            dsimp only; omega
      obtain ⟨u₁, u₂, hsum2, hs_lt⟩ := hstep_choice
      have hs_le_M : s b.1 ≤ M := Finset.le_sup b.2
      have hw_gt : 2 * w b.1 < w u₁.1 + w u₂.1 := by
        have hpow1 : 2 * w b.1 ≤ w u₁.1 := by
          simp only [w]; rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 0 < w u₂.1 := Nat.pow_pos (by decide)
        omega
      obtain ⟨k', hk'_lt, hk'_card, hk'_sum, hk'_w⟩ :=
        weight_compression_step k hk_card hk_sum hk2 hsum2 hw_gt
      have hk'S : k' ∈ S := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_range.mpr (hk'_lt c), hk'_card, hk'_sum⟩
      exact absurd (hkmax k' hk'S) (not_le_of_gt hk'_w)
    let U : Finset B := Finset.univ.filter fun b : B ↦ b.1 ≠ g' ∧ k b = 1
    let T : Finset G := U.image fun b : B ↦ b.1 + g
    refine mem_subsetSumSpan_iff.mpr ⟨T, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ b.2
    · have hinj : Set.InjOn (fun b : B ↦ b.1 + g) (U : Set B) := fun a _ b _ hab ↦
        Subtype.ext (add_right_cancel hab)
      rw [Finset.sum_image hinj, Finset.sum_filter, ← hk_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbg : b.1 = g'
      · have hzero : b.1 + g = 0 := by simp [g, hbg]
        rw [hzero, smul_zero, ite_eq_right_iff]
        exact fun h ↦ absurd hbg h.1
      · rcases (by have := hk_le_one b hbg; omega : k b = 0 ∨ k b = 1) with h0 | h1 <;>
          simp [*]
  refine ⟨g, hg_mem, fun y hy ↦ ?_⟩
  obtain ⟨m_img, hm_img⟩ := exists_nat_coeff_sum_eq_of_mem_closure
    (B.image (· + g)) (B.image (· + g)).subsetSumSpan hnat_span hy
  exact mem_coe.mpr (hm_img ▸ hnat_span m_img)

/-- Equality form of the additive basis theorem for irreducible balanced sets: there exists
`g ∈ -B` such that `((B.image (· + g)).subsetSumSpan : Set G) = AddSubgroup.closure (B + g)`. -/
theorem exists_mem_neg_subsetSumSpan_eq_addSubgroupClosure {G : Type*} [AddCommGroup G]
    [DecidableEq G] {B : Finset G} (hB : Set.IsIrreducibleBalanced (B : Set G)) :
    ∃ g ∈ -B,
      ((B.image (· + g)).subsetSumSpan : Set G) =
        (AddSubgroup.closure ((B.image (· + g) : Finset G) : Set G) : Set G) := by
  obtain ⟨g, hg, hsub⟩ := exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan hB
  exact ⟨g, hg, Set.Subset.antisymm (subsetSumSpan_subset_addSubgroupClosure _) hsub⟩

end AdditiveBasis

end Finset

namespace ZMod

/-- **Additive basis theorem in prime cyclic groups**: for any prime `p` and any nonempty balanced
subset `B ⊆ ZMod p`, there exists `g ∈ -B` such that `(B.image (· + g)).subsetSumSpan = univ`. -/
theorem exists_mem_neg_subsetSumSpan_eq_univ {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set (ZMod p))) :
    ∃ g ∈ -B, (B.image (· + g)).subsetSumSpan = Finset.univ := by
  obtain ⟨B', hB'sub, hB'ne, hB'bal, _, hB'irr⟩ :=
    Finset.exists_minimal_isBalanced_subset hBne hB
  obtain ⟨g, hg', hspan⟩ :=
    Finset.exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan hB'irr
  have hg : g ∈ -B := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hg'
    exact Finset.mem_neg.mpr ⟨b, hB'sub hb, rfl⟩
  refine ⟨g, hg, Finset.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  have hsub_span : (B'.image (· + g)).subsetSumSpan ⊆ (B.image (· + g)).subsetSumSpan :=
    Finset.subsetSumSpan_mono (Finset.image_subset_image hB'sub)
  refine hsub_span (Finset.mem_coe.mp (hspan ?_))
  let H : AddSubgroup (ZMod p) :=
    AddSubgroup.closure ((B'.image (· + g) : Finset (ZMod p)) : Set (ZMod p))
  have hB'_img_bal : Set.IsBalanced ((B'.image (· + g) : Finset (ZMod p)) : Set (ZMod p)) :=
    Finset.isBalanced_image_add hB'bal g
  have hcard3 : 3 ≤ #(B'.image (· + g)) :=
    Set.IsBalanced.three_le_card (hB'ne.image _) hB'_img_bal
  have hex : ∃ x ∈ B'.image (· + g), x ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle1 := Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr (hno x hx))
    rw [Finset.card_singleton] at hle1
    omega
  obtain ⟨x, hx, hx0⟩ := hex
  have hxH : (⟨x, AddSubgroup.subset_closure hx⟩ : H) ≠ 0 := fun h0 ↦
    hx0 (congr_arg Subtype.val h0)
  have hnt : Nontrivial H := ⟨⟨⟨x, AddSubgroup.subset_closure hx⟩, 0, hxH⟩⟩
  have h1lt : 1 < Nat.card H := Finite.one_lt_card
  have hdvd : Nat.card H ∣ p := by
    have hcard_dvd := AddSubgroup.card_addSubgroup_dvd_card H
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hcard_dvd
  have hcard_eq : Nat.card H = p := (Nat.dvd_prime Fact.out).mp hdvd |>.resolve_left h1lt.ne'
  have hHtop : H = ⊤ := AddSubgroup.eq_top_of_card_eq H (by simpa [ZMod.card] using hcard_eq)
  change y ∈ H
  rw [hHtop]
  trivial

end ZMod

section Corollaries

private lemma logb_two_add_one_le_card_of_zero_mem_subsetSumSpan_le
    {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G} {n : ℕ} (hn : 0 < n)
    (hBne : B.Nonempty) (g : G) (hg : g ∈ -B)
    (hle : n ≤ #((B.image (· + g)).subsetSumSpan)) :
    Real.logb 2 n + 1 ≤ #B := by
  have h0 : (0 : G) ∈ B.image (· + g) := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hg
    exact Finset.mem_image.mpr ⟨b, hb, by simp⟩
  have hupper : #((B.image (· + g)).subsetSumSpan) ≤ 2 ^ (#(B.image (· + g)) - 1) :=
    Finset.card_subsetSumSpan_le_two_pow_pred_of_zero_mem h0
  have hcard_img : #(B.image (· + g)) = #B :=
    Finset.card_image_of_injective B (add_left_injective g)
  rw [hcard_img] at hupper
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (#B - 1) := by
    exact_mod_cast hle.trans hupper
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : Real.logb 2 n ≤ ((#B - 1 : ℕ) : ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two hn_pos hpow
    rwa [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)] at h
  have h1le : 1 ≤ #B := Finset.card_pos.mpr hBne
  rw [Nat.cast_sub h1le, Nat.cast_one] at hlog
  linarith

/-- Any nonempty balanced subset `B ⊆ ZMod p` (`p` prime) satisfies `Real.logb 2 p + 1 ≤ #B`. -/
theorem ZMod.logb_add_one_le_card_of_isBalanced {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set (ZMod p))) :
    Real.logb 2 p + 1 ≤ #B := by
  obtain ⟨g, hg, hspan⟩ := ZMod.exists_mem_neg_subsetSumSpan_eq_univ hBne hB
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle : p ≤ #((B.image (· + g)).subsetSumSpan) := by
    rw [hspan, Finset.card_univ, ZMod.card]
  exact logb_two_add_one_le_card_of_zero_mem_subsetSumSpan_le hp_pos hBne g hg hle

/-- Any finite irreducible balanced subset `B` of a finite abelian group `G` satisfies
`Real.logb 2 B.minSubgroupSpan + 1 ≤ #B`. -/
theorem Finset.logb_minSubgroupSpan_add_one_le_card {G : Type*} [AddCommGroup G] [Fintype G]
    {B : Finset G} (hB : Set.IsIrreducibleBalanced (B : Set G)) :
    Real.logb 2 B.minSubgroupSpan + 1 ≤ #B := by
  classical
  have hBne : B.Nonempty := Finset.coe_nonempty.mp hB.1
  obtain ⟨g, hg, hsub⟩ := Finset.exists_mem_neg_addSubgroupClosure_subset_subsetSumSpan hB
  let H : AddSubgroup G := AddSubgroup.closure ((B.image (· + g) : Finset G) : Set G)
  have hcard_le : Nat.card H ≤ #((B.image (· + g)).subsetSumSpan) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe ((B.image (· + g)).subsetSumSpan)]
    refine Fintype.card_le_of_injective
      (fun x : H ↦ ⟨x.1, Finset.mem_coe.mp (hsub x.2)⟩)
      (fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
  have hle : B.minSubgroupSpan ≤ #((B.image (· + g)).subsetSumSpan) :=
    (Finset.minSubgroupSpan_le_image B g).trans hcard_le
  exact logb_two_add_one_le_card_of_zero_mem_subsetSumSpan_le B.minSubgroupSpan_pos hBne g hg hle

/-- Any nonempty balanced subset `B` of a finite abelian group `G` satisfies
`Real.logb 2 (Nat.minFac (Fintype.card G)) + 1 ≤ #B`. -/
theorem Finset.logb_minFac_add_one_le_card_of_isBalanced {G : Type*} [AddCommGroup G] [Fintype G]
    {B : Finset G} (hBne : B.Nonempty) (hB : Set.IsBalanced (B : Set G)) :
    Real.logb 2 (Nat.minFac (Fintype.card G)) + 1 ≤ #B := by
  obtain ⟨B', hB'sub, hB'ne, hB'bal, _, hB'irr⟩ :=
    Finset.exists_minimal_isBalanced_subset hBne hB
  have hmin : Nat.minFac (Fintype.card G) ≤ B'.minSubgroupSpan :=
    Finset.minFac_le_minSubgroupSpan_of_isBalanced hB'ne hB'bal
  have hm_pos : (0 : ℝ) < Nat.minFac (Fintype.card G) :=
    Nat.cast_pos.mpr (Nat.minFac_pos _)
  have hlog_le : Real.logb 2 (Nat.minFac (Fintype.card G)) ≤ Real.logb 2 B'.minSubgroupSpan :=
    Real.logb_le_logb_of_le one_lt_two hm_pos (by exact_mod_cast hmin)
  have hB' := Finset.logb_minSubgroupSpan_add_one_le_card hB'irr
  have hcard_le : (#B' : ℝ) ≤ #B := by exact_mod_cast Finset.card_le_card hB'sub
  linarith

/-- Combined lower bound for nonempty balanced subsets `B` of a finite abelian group `G`:
`min (Real.logb 2 B.minSubgroupSpan) (2 * Real.logb 2 (Nat.minFac (Fintype.card G)) + 1) + 1 ≤ #B`.
-/
theorem Finset.min_logb_minSubgroupSpan_add_one_le_card_of_isBalanced {G : Type*} [AddCommGroup G]
    [Fintype G] {B : Finset G} (hBne : B.Nonempty)
    (hB : Set.IsBalanced (B : Set G)) :
    min (Real.logb 2 B.minSubgroupSpan)
        (2 * Real.logb 2 (Nat.minFac (Fintype.card G)) + 1) + 1 ≤ #B := by
  by_cases hirr : Set.IsIrreducibleBalanced (B : Set G)
  · have h := Finset.logb_minSubgroupSpan_add_one_le_card hirr
    linarith [min_le_left (Real.logb 2 B.minSubgroupSpan)
      (2 * Real.logb 2 (Nat.minFac (Fintype.card G)) + 1)]
  · classical
    rw [Set.isIrreducibleBalanced_iff] at hirr
    push Not at hirr
    obtain ⟨B₁, B₂, h1ne, h2ne, h1sub, h2sub, hdisj, h1bal, h2bal⟩ :=
      hirr (Finset.coe_nonempty.mpr hBne) hB
    let C₁ : Finset G := (B.finite_toSet.subset h1sub).toFinset
    let C₂ : Finset G := (B.finite_toSet.subset h2sub).toFinset
    have hC₁_sub : C₁ ⊆ B := fun x hx ↦
      Finset.mem_coe.mp (h1sub ((B.finite_toSet.subset h1sub).mem_toFinset.mp hx))
    have hC₂_sub : C₂ ⊆ B := fun x hx ↦
      Finset.mem_coe.mp (h2sub ((B.finite_toSet.subset h2sub).mem_toFinset.mp hx))
    have hC₁_ne : C₁.Nonempty := by
      obtain ⟨x, hx⟩ := h1ne
      exact ⟨x, (B.finite_toSet.subset h1sub).mem_toFinset.mpr hx⟩
    have hC₂_ne : C₂.Nonempty := by
      obtain ⟨x, hx⟩ := h2ne
      exact ⟨x, (B.finite_toSet.subset h2sub).mem_toFinset.mpr hx⟩
    have hC₁_coe : (C₁ : Set G) = B₁ := by ext x; simp [C₁]
    have hC₂_coe : (C₂ : Set G) = B₂ := by ext x; simp [C₂]
    have hC_disj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hdisj (hC₁_coe ▸ Finset.mem_coe.mpr hx1)
        (hC₂_coe ▸ Finset.mem_coe.mpr hx2)
    have h1 := Finset.logb_minFac_add_one_le_card_of_isBalanced hC₁_ne (hC₁_coe ▸ h1bal)
    have h2 := Finset.logb_minFac_add_one_le_card_of_isBalanced hC₂_ne (hC₂_coe ▸ h2bal)
    have hcard_sum : #C₁ + #C₂ ≤ #B := by
      rw [← Finset.card_union_of_disjoint hC_disj]
      exact Finset.card_le_card (Finset.union_subset hC₁_sub hC₂_sub)
    have hcard_real : (#C₁ : ℝ) + #C₂ ≤ #B := by exact_mod_cast hcard_sum
    have hmin_le : min (Real.logb 2 B.minSubgroupSpan)
        (2 * Real.logb 2 (Nat.minFac (Fintype.card G)) + 1) ≤
        2 * Real.logb 2 (Nat.minFac (Fintype.card G)) + 1 := min_le_right _ _
    linarith

end Corollaries

namespace ZMod

section Counterexample

/-- For every `p ≥ 23`, `B = Finset.univ ×ˢ ({0, 1} : Finset (ZMod p)) ⊆ ZMod 3 × ZMod p` is a
nonempty balanced (non-irreducible) set of size `6` such that no translate `B + g` is an additive
basis for `⟨B + g⟩`. -/
theorem isBalanced_prod_not_basis {p : ℕ} (hp : 23 ≤ p) :
    let B : Finset (ZMod 3 × ZMod p) := Finset.univ ×ˢ ({0, 1} : Finset (ZMod p))
    B.Nonempty ∧ Set.IsBalanced (B : Set (ZMod 3 × ZMod p)) ∧
      ¬ Set.IsIrreducibleBalanced (B : Set (ZMod 3 × ZMod p)) ∧ #B = 6 ∧
      ∀ g : ZMod 3 × ZMod p,
        ((B.image (· + g)).subsetSumSpan : Set (ZMod 3 × ZMod p)) ≠
          (AddSubgroup.closure ((B.image (· + g) : Finset (ZMod 3 × ZMod p)) :
            Set (ZMod 3 × ZMod p)) : Set (ZMod 3 × ZMod p)) := by
  have : NeZero p := ⟨by omega⟩
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h.symm)
    have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  let B : Finset (ZMod 3 × ZMod p) := Finset.univ ×ˢ ({0, 1} : Finset (ZMod p))
  have hBne : B.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hslice_bal : ∀ y : ZMod p,
      Set.IsBalanced ((Finset.univ ×ˢ ({y} : Finset (ZMod p)) :
        Finset (ZMod 3 × ZMod p)) : Set (ZMod 3 × ZMod p)) := by
    intro y
    rintro ⟨x, y'⟩ hxy
    simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_singleton, Set.mem_prod,
      Set.mem_univ, Set.mem_singleton_iff, true_and] at hxy
    subst hxy
    refine ⟨(x + 1, y'), by simp, (x + 2, y'), by simp, ?_, ?_⟩
    · intro h
      have h12 : (1 : ZMod 3) = 2 := add_left_cancel (congr_arg Prod.fst h)
      exact absurd h12 (by decide)
    · ext
      · simp only [two_nsmul, Prod.fst_add]
        have h3 : (1 : ZMod 3) + 2 = 0 := by decide
        calc
          x + x = x + x + (1 + 2) := by rw [h3, add_zero]
          _ = (x + 1) + (x + 2) := by abel
      · simp only [two_nsmul, Prod.snd_add]
  have hB_eq_union : (B : Set (ZMod 3 × ZMod p)) =
      ((Finset.univ ×ˢ ({0} : Finset (ZMod p)) : Finset (ZMod 3 × ZMod p)) : Set _) ∪
      ((Finset.univ ×ˢ ({1} : Finset (ZMod p)) : Finset (ZMod 3 × ZMod p)) : Set _) := by
    ext ⟨x, y⟩
    simp [B, eq_comm]
  have hBbal : Set.IsBalanced (B : Set (ZMod 3 × ZMod p)) := by
    rw [hB_eq_union]
    exact (hslice_bal 0).union (hslice_bal 1)
  have hBnotirr : ¬ Set.IsIrreducibleBalanced (B : Set (ZMod 3 × ZMod p)) := by
    intro hirr
    refine hirr.2.2 ⟨_, _, ?_, ?_, ?_, ?_, ?_, hslice_bal 0, hslice_bal 1⟩
    · exact ⟨(0, 0), by simp⟩
    · exact ⟨(0, 1), by simp⟩
    · intro x hx
      rw [hB_eq_union]
      exact Set.mem_union_left _ hx
    · intro x hx
      rw [hB_eq_union]
      exact Set.mem_union_right _ hx
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h0 h1
      simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_singleton, Set.mem_prod,
        Set.mem_univ, Set.mem_singleton_iff, true_and] at h0 h1
      exact h01 (h0.symm.trans h1)
  have hBcard : #B = 6 := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_pair h01]
  refine ⟨hBne, hBbal, hBnotirr, hBcard, fun g heq ↦ ?_⟩
  let H : AddSubgroup (ZMod 3 × ZMod p) :=
    AddSubgroup.closure ((B.image (· + g) : Finset (ZMod 3 × ZMod p)) : Set (ZMod 3 × ZMod p))
  have h01H : ((0 : ZMod 3), (1 : ZMod p)) ∈ H := by
    have ha : (0, 0) + g ∈ B.image (· + g) :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩)
    have hb : (0, 1) + g ∈ B.image (· + g) :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩)
    have hdiff : ((0, 1) + g) - ((0, 0) + g) ∈ H :=
      H.sub_mem (AddSubgroup.subset_closure hb) (AddSubgroup.subset_closure ha)
    simpa using hdiff
  have h10H : ((1 : ZMod 3), (0 : ZMod p)) ∈ H := by
    have ha : (0, 0) + g ∈ B.image (· + g) :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩)
    have hb : (1, 0) + g ∈ B.image (· + g) :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩)
    have hdiff : ((1, 0) + g) - ((0, 0) + g) ∈ H :=
      H.sub_mem (AddSubgroup.subset_closure hb) (AddSubgroup.subset_closure ha)
    simpa using hdiff
  have hHtop : H = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    rintro ⟨a, b⟩
    have ha : (a.val : ℕ) • ((1 : ZMod 3), (0 : ZMod p)) ∈ H := H.nsmul_mem h10H a.val
    have hb : (b.val : ℕ) • ((0 : ZMod 3), (1 : ZMod p)) ∈ H := H.nsmul_mem h01H b.val
    have hsum := H.add_mem ha hb
    simpa [Prod.smul_mk, nsmul_eq_mul, ZMod.natCast_zmod_val] using hsum
  have hspan_univ : (B.image (· + g)).subsetSumSpan = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    have hxH : x ∈ (H : Set (ZMod 3 × ZMod p)) := by
      rw [hHtop]
      trivial
    have hx_coe : x ∈ ((B.image (· + g)).subsetSumSpan : Set (ZMod 3 × ZMod p)) := by
      rw [heq]
      exact hxH
    exact Finset.mem_coe.mp hx_coe
  have hcard_le : #((B.image (· + g)).subsetSumSpan) ≤ 2 ^ 6 := by
    calc
      #((B.image (· + g)).subsetSumSpan) ≤ 2 ^ #(B.image (· + g)) :=
        Finset.card_subsetSumSpan_le_two_pow _
      _ ≤ 2 ^ #B := Nat.pow_le_pow_right (by decide) Finset.card_image_le
      _ = 2 ^ 6 := by rw [hBcard]
  rw [hspan_univ, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hcard_le
  omega

/-- Existence of a prime `p` and a balanced (non-irreducible) subset of `ZMod 3 × ZMod p` of size
`6` no translate of which is an additive basis of its generated subgroup. -/
theorem exists_isBalanced_prod_not_basis :
    ∃ (p : ℕ) (_ : p.Prime) (B : Finset (ZMod 3 × ZMod p)),
      B.Nonempty ∧ Set.IsBalanced (B : Set (ZMod 3 × ZMod p)) ∧
        ¬ Set.IsIrreducibleBalanced (B : Set (ZMod 3 × ZMod p)) ∧ #B = 6 ∧
        ∀ g : ZMod 3 × ZMod p,
          ((B.image (· + g)).subsetSumSpan : Set (ZMod 3 × ZMod p)) ≠
            (AddSubgroup.closure ((B.image (· + g) : Finset (ZMod 3 × ZMod p)) :
              Set (ZMod 3 × ZMod p)) : Set (ZMod 3 × ZMod p)) :=
  ⟨23, by decide, _, isBalanced_prod_not_basis (p := 23) (by decide)⟩

end Counterexample

section LogConstruction

private def prefixVal (p k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * prefixVal p k i + (p / 2 ^ (k - i)) % 2

private lemma prefixVal_eq_div (p k : ℕ) (hk : p < 2 ^ (k + 1)) :
    ∀ i ≤ k + 1, prefixVal p k i = p / 2 ^ (k + 1 - i)
  | 0, _ => by
    simp only [prefixVal, Nat.sub_zero]
    exact (Nat.div_eq_of_lt hk).symm
  | i + 1, hi => by
    have hik : i ≤ k := by omega
    rw [prefixVal, prefixVal_eq_div p k hk i (by omega)]
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    have hsub1 : k + 1 - (i + 1) = k - i := by omega
    rw [hsub, hsub1, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

private lemma prefixVal_one (p : ℕ) (hp : 3 ≤ p) :
    prefixVal p (Nat.log 2 p) 1 = 1 := by
  have hk_pos : 1 ≤ Nat.log 2 p := by
    rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
    omega
  have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
  have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  rw [prefixVal_eq_div p (Nat.log 2 p) hlt 1 (by omega), Nat.add_sub_cancel]
  apply Nat.div_eq_of_lt_le (by simpa using hle)
  rw [pow_add, pow_one, mul_comm] at hlt
  exact hlt

private lemma prefixVal_succ_le_half (p i : ℕ) (hi : i < Nat.log 2 p) :
    prefixVal p (Nat.log 2 p) (i + 1) ≤ p / 2 := by
  have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
  rw [prefixVal_eq_div p (Nat.log 2 p) hlt (i + 1) (by omega)]
  have h1 : 1 ≤ Nat.log 2 p + 1 - (i + 1) := by omega
  have h2 : 2 ≤ 2 ^ (Nat.log 2 p + 1 - (i + 1)) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.log 2 p + 1 - (i + 1)) := Nat.pow_le_pow_right (by decide) h1
  exact Nat.div_le_div_left h2 (by decide)

private lemma prefixVal_succ_pos (p i : ℕ) (hp : 3 ≤ p) (hi : i ≤ Nat.log 2 p) :
    0 < prefixVal p (Nat.log 2 p) (i + 1) := by
  have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
  have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  rw [prefixVal_eq_div p (Nat.log 2 p) hlt (i + 1) (by omega)]
  refine Nat.div_pos ?_ (Nat.pow_pos (by decide))
  calc
    2 ^ (Nat.log 2 p + 1 - (i + 1)) ≤ 2 ^ Nat.log 2 p :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p := hle

/-- Constructive `O(log p)` balanced set in `ZMod p` for every odd integer `p ≥ 3`. -/
theorem exists_isBalanced_card_le_two_nat_log {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    ∃ B : Finset (ZMod p), B.Nonempty ∧ Set.IsBalanced (B : Set (ZMod p)) ∧
      #B ≤ 2 * Nat.log 2 p + 1 := by
  have : NeZero p := ⟨by omega⟩
  let k : ℕ := Nat.log 2 p
  let m : ℕ := k + 1
  have hk_pos : 1 ≤ k := by
    rw [show k = Nat.log 2 p from rfl, Nat.le_log_iff_pow_le (by decide) (by omega)]
    omega
  let c : ℕ → ℕ := fun i ↦ (p / 2 ^ (k - i)) % 2
  let posSet : Finset (ZMod p) := (Finset.Ico 1 m).image fun i ↦ (prefixVal p k i : ZMod p)
  let negSet : Finset (ZMod p) := (Finset.Ico 1 m).image fun i ↦ -(prefixVal p k i : ZMod p)
  let B : Finset (ZMod p) := insert (0 : ZMod p) (posSet ∪ negSet)
  have h0B : (0 : ZMod p) ∈ B := Finset.mem_insert_self 0 _
  have h1_mem_Ico : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h1B : (1 : ZMod p) ∈ B := by
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.mpr ⟨1, h1_mem_Ico, ?_⟩
    rw [prefixVal_one p hp3, Nat.cast_one]
  have hneg1B : (-1 : ZMod p) ∈ B := by
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.mpr ⟨1, h1_mem_Ico, ?_⟩
    rw [prefixVal_one p hp3, Nat.cast_one]
  have hc_mem : ∀ i : ℕ, (c i : ZMod p) ∈ B ∧ (-(c i : ZMod p)) ∈ B := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ (k - i)) with h0 | h1
    · have hc0 : c i = 0 := h0
      simp [hc0, h0B]
    · have hc1 : c i = 1 := h1
      simp [hc1, h1B, hneg1B]
  have hu_mem : ∀ i ∈ Finset.Ico 1 (m + 1),
      ((prefixVal p k i : ZMod p)) ∈ B ∧ (-(prefixVal p k i : ZMod p)) ∈ B := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    by_cases him : i < m
    · have hiIco : i ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hi.1, him⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiIco)),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiIco))⟩
    · have him_eq : i = m := by omega
      subst him_eq
      have hm_eq : prefixVal p k m = p := by
        have hlt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two p
        rw [prefixVal_eq_div p k hlt m le_rfl]
        simp [m]
      simp [hm_eq, h0B]
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hne_step : ∀ i ∈ Finset.Ico 1 m,
      -(prefixVal p k (i + 1) : ZMod p) ≠ (c i : ZMod p) := by
    intro i hi hEq
    rw [Finset.mem_Ico] at hi
    have hsum0 : ((prefixVal p k (i + 1) + c i : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -hEq
    have hdvd : p ∣ prefixVal p k (i + 1) + c i := (ZMod.natCast_eq_zero_iff _ p).mp hsum0
    by_cases hik : i < k
    · have hpos_val : 0 < prefixVal p k (i + 1) :=
        prefixVal_succ_pos p i hp3 (by omega)
      have hpos : 0 < prefixVal p k (i + 1) + c i := Nat.add_pos_left hpos_val _
      have hhalf : prefixVal p k (i + 1) ≤ p / 2 :=
        prefixVal_succ_le_half p i hik
      have hlt2 : c i ≤ 1 := by
        have hmod : (p / 2 ^ (k - i)) % 2 < 2 := Nat.mod_lt _ (by decide)
        change (p / 2 ^ (k - i)) % 2 ≤ 1
        omega
      have hlt_p : prefixVal p k (i + 1) + c i < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt_p)
    · have hik_eq : i = k := by omega
      subst hik_eq
      have hm_eq : prefixVal p k (k + 1) = p := by
        have hlt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two p
        rw [prefixVal_eq_div p k hlt (k + 1) le_rfl]
        simp
      have hc_eq : c k = 1 := by
        simp only [c, Nat.sub_self, pow_zero, Nat.div_one]
        exact Nat.odd_iff.mp hp_odd
      rw [hm_eq, hc_eq] at hdvd
      have hdvd1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
      have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
      omega
  refine ⟨B, ⟨0, h0B⟩, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb_union
    · exact ⟨1, Finset.mem_coe.mpr h1B, -1, Finset.mem_coe.mpr hneg1B, h1_ne_neg1, by simp⟩
    · rcases Finset.mem_union.mp hb_union with hb_pos | hb_neg
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb_pos
        have hi1 : i + 1 ∈ Finset.Ico 1 (m + 1) := by
          rw [Finset.mem_Ico] at hi ⊢
          omega
        refine ⟨(prefixVal p k (i + 1) : ZMod p), Finset.mem_coe.mpr (hu_mem (i + 1) hi1).1,
          -(c i : ZMod p), Finset.mem_coe.mpr (hc_mem i).2, ?_, ?_⟩
        · intro h
          apply hne_step i hi
          linear_combination -h
        · have hrec : prefixVal p k (i + 1) = 2 * prefixVal p k i + c i := rfl
          have hrecZ : (prefixVal p k (i + 1) : ZMod p) =
              2 * (prefixVal p k i : ZMod p) + (c i : ZMod p) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) hrec
          rw [two_nsmul]
          linear_combination -hrecZ
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb_neg
        have hi1 : i + 1 ∈ Finset.Ico 1 (m + 1) := by
          rw [Finset.mem_Ico] at hi ⊢
          omega
        refine ⟨-(prefixVal p k (i + 1) : ZMod p), Finset.mem_coe.mpr (hu_mem (i + 1) hi1).2,
          (c i : ZMod p), Finset.mem_coe.mpr (hc_mem i).1, hne_step i hi, ?_⟩
        have hrec : prefixVal p k (i + 1) = 2 * prefixVal p k i + c i := rfl
        have hrecZ : (prefixVal p k (i + 1) : ZMod p) =
            2 * (prefixVal p k i : ZMod p) + (c i : ZMod p) := by
          simpa [Nat.cast_add, Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) hrec
        rw [two_nsmul]
        linear_combination hrecZ
  · calc
      #B ≤ #(posSet ∪ negSet) + 1 := Finset.card_insert_le _ _
      _ ≤ #posSet + #negSet + 1 := by gcongr; exact Finset.card_union_le _ _
      _ ≤ #(Finset.Ico 1 m) + #(Finset.Ico 1 m) + 1 := by
        gcongr <;> exact Finset.card_image_le
      _ = 2 * Nat.log 2 p + 1 := by
        rw [Nat.card_Ico]
        omega

/-- Constructive `O(log p)` balanced set in `ZMod p` for every odd prime `p`: there exists a
nonempty balanced subset `B ⊆ ZMod p` with `#B ≤ 2 * Nat.log 2 p + 1` (and hence
`(#B : ℝ) ≤ 2 * Real.logb 2 p + 1`). -/
theorem exists_isBalanced_card_le_two_log2 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ B : Finset (ZMod p), B.Nonempty ∧ Set.IsBalanced (B : Set (ZMod p)) ∧
      #B ≤ 2 * Nat.log 2 p + 1 ∧ (#B : ℝ) ≤ 2 * Real.logb 2 p + 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨B, hBne, hBbal, hcard⟩ := exists_isBalanced_card_le_two_nat_log hp_odd hp3
  refine ⟨B, hBne, hBbal, hcard, ?_⟩
  have hlog_le : (Nat.log 2 p : ℝ) ≤ Real.logb 2 p := by
    have hpow : ((2 ^ Nat.log 2 p : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hpow_pos : (0 : ℝ) < (2 ^ Nat.log 2 p : ℕ) := by positivity
    have h := Real.logb_le_logb_of_le one_lt_two hpow_pos hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.logb_rpow zero_lt_two (by norm_num)] at h
  have hcard_real : (#B : ℝ) ≤ 2 * (Nat.log 2 p : ℝ) + 1 := by exact_mod_cast hcard
  linarith

end LogConstruction

end ZMod

end
