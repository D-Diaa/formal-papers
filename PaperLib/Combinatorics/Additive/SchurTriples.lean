module

public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur Triples, Maximum Restricted Sum-Free Sets, and Green's Removal Lemma on Intervals

This module develops quantitative Schur triple supersaturation bounds, the exact extremal
classification of restricted sum-free subsets of `{1, ..., n}`, and Green's arithmetic triangle
removal lemma on integer intervals `{1, ..., n}` under standard Lean axioms:

1. **Schur triples and restricted sum-free sets**: Universe-polymorphic definitions of
   `Finset.schurTriples`, `Finset.orderedSchurTriples`, `Finset.restrictedSchurTriples`,
   `Finset.restrictedSchurCount`, and `Finset.IsRestrictedSumFree` with membership, monotonicity,
   comparison, decidability, and sum-free characterizations.
2. **Staden's Schur triple bound and non-uniqueness**: Staden's sharp bound
   `(#A - (n + 1) / 2) * (#A - n / 2) ≤ #(Finset.schurTriples A)` for `A ⊆ Finset.Icc 1 n`,
   exact attainment on `Finset.Icc (n - k + 1) n`, and non-uniqueness via `(Finset.Icc 1 n).erase 2`
   for `n ≥ 4`.
3. **Restricted Schur triple bound and exact count on `{1, ..., n}`**: Sharp discrete and real
   lower bounds for `Finset.restrictedSchurCount A` together with the exact closed form
   `restrictedSchurCount (Finset.Icc 1 n) = (n / 2) * ((n - 1) / 2)` and parity quadratics.
4. **Maximum restricted sum-free sets and sporadic sharpness**: Cardinality bound `#A ≤ n / 2 + 1`,
   exact classifications for even `n ≥ 6` and odd `n ≥ 11`, and sporadic sharpness at `n = 4, 7, 9`.
5. **Green's arithmetic removal lemma on `{1, ..., n}`**: Tripartite and monochromatic removal
   lemmas via the Král'--Serra--Vena graph on `Fin 3 × ZMod (2 * n + 1)` and
   `SimpleGraph.triangle_removal`.

## Main declarations

- `Finset.schurTriples`, `Finset.orderedSchurTriples`, `Finset.restrictedSchurTriples`,
  `Finset.restrictedSchurCount`, `Finset.IsRestrictedSumFree`,
  `Finset.instDecidableIsRestrictedSumFree`,
  `Finset.isSumFree_coe_iff_orderedSchurTriples_eq_empty`,
  `Finset.isSumFree_coe_iff_schurTriples_eq_empty`,
  `Finset.isRestrictedSumFree_iff_restrictedSchurCount_eq_zero`: carriers and characterizations.
- `Finset.mul_le_card_schurTriples_of_subset_Icc`, `Finset.card_schurTriples_Icc_sub_add_one`,
  `Finset.card_schurTriples_Icc_erase_two`: Staden's bound, attainment, and non-uniqueness.
- `Finset.mul_le_restrictedSchurCount_of_subset_Icc`,
  `Finset.le_restrictedSchurCount_of_subset_Icc_real`, `Finset.restrictedSchurCount_Icc`,
  `Finset.four_mul_restrictedSchurCount_Icc_of_even`,
  `Finset.four_mul_restrictedSchurCount_Icc_of_odd`,
  `Finset.four_mul_restrictedSchurCount_Icc_of_odd_ge_three`: restricted supersaturation and counts.
- `Finset.card_le_div_two_add_one_of_subset_Icc_isRestrictedSumFree`,
  `Finset.eq_Icc_of_even_subset_Icc_isRestrictedSumFree`,
  `Finset.mem_max_restrictedSumFree_of_odd_subset_Icc`, `Finset.isRestrictedSumFree_sporadic_four`,
  `Finset.isRestrictedSumFree_sporadic_seven`, `Finset.isRestrictedSumFree_sporadic_nine`: maximum
  restricted sum-free classification and sporadic sharpness.
- `Finset.exists_sdiff_le_of_add_triples_le_Icc`,
  `Finset.exists_isSumFree_subset_of_orderedSchurTriples_le_Icc`,
  `Finset.exists_isSumFree_subset_of_schurTriples_le_Icc`: Green's arithmetic removal lemmas.
-/

public section

namespace Finset

/-! ### 1. Schur triples, restricted Schur triples, and restricted sum-free sets -/

section Carriers

section Unordered
variable {α : Type*} [Add α] [LE α] [DecidableRel ((· ≤ ·) : α → α → Prop)] [DecidableEq α]

/-- Unordered Schur triples `(a, b, c) ∈ A × A × A` satisfying `a ≤ b` and `a + b = c`. -/
def schurTriples (A : Finset α) : Finset (α × α × α) :=
  (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2

/-- Definitional unfolding of `Finset.schurTriples`. -/
lemma schurTriples_def (A : Finset α) :
    schurTriples A = (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 := by rfl

/-- Membership characterization for `Finset.schurTriples`. -/
@[simp] lemma mem_schurTriples {A : Finset α} {t : α × α × α} :
    t ∈ schurTriples A ↔
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 := by
  simp only [schurTriples_def, mem_filter, mem_product, and_assoc]

/-- `Finset.schurTriples` is monotone under set inclusion. -/
lemma schurTriples_mono {A B : Finset α} (h : A ⊆ B) :
    schurTriples A ⊆ schurTriples B := fun _ ht ↦ by
  simp only [mem_schurTriples] at ht ⊢; exact ⟨h ht.1, h ht.2.1, h ht.2.2.1, ht.2.2.2⟩

end Unordered

section Ordered
variable {α : Type*} [Add α] [DecidableEq α]

/-- Ordered Schur triples `(a, b, c) ∈ A × A × A` satisfying `a + b = c`. -/
def orderedSchurTriples (A : Finset α) : Finset (α × α × α) :=
  (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 + t.2.1 = t.2.2

/-- Definitional unfolding of `Finset.orderedSchurTriples`. -/
lemma orderedSchurTriples_def (A : Finset α) :
    orderedSchurTriples A = (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 + t.2.1 = t.2.2 := by rfl

/-- Membership characterization for `Finset.orderedSchurTriples`. -/
@[simp] lemma mem_orderedSchurTriples {A : Finset α} {t : α × α × α} :
    t ∈ orderedSchurTriples A ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 = t.2.2 := by
  simp only [orderedSchurTriples_def, mem_filter, mem_product, and_assoc]

/-- `Finset.orderedSchurTriples` is monotone under set inclusion. -/
lemma orderedSchurTriples_mono {A B : Finset α} (h : A ⊆ B) :
    orderedSchurTriples A ⊆ orderedSchurTriples B := fun _ ht ↦ by
  simp only [mem_orderedSchurTriples] at ht ⊢; exact ⟨h ht.1, h ht.2.1, h ht.2.2.1, ht.2.2.2⟩

/-- A finite set `A` is sum-free if and only if its set of ordered Schur triples is empty. -/
theorem isSumFree_coe_iff_orderedSchurTriples_eq_empty {A : Finset α} :
    Set.IsSumFree (A : Set α) ↔ orderedSchurTriples A = ∅ := by
  rw [Set.isSumFree_iff, eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨_, _, _⟩ ht ↦ ?_, fun h a ha b hb hsum ↦
    h (a, b, a + b) (mem_orderedSchurTriples.mpr ⟨ha, hb, hsum, rfl⟩)⟩
  have hm := mem_orderedSchurTriples.mp ht; exact h hm.1 hm.2.1 (hm.2.2.2 ▸ hm.2.2.1)

end Ordered

/-- Every unordered Schur triple is an ordered Schur triple, so
`#(schurTriples A) ≤ #(orderedSchurTriples A)`. -/
theorem card_schurTriples_le_card_orderedSchurTriples {α : Type*} [Add α] [LE α]
    [DecidableRel ((· ≤ ·) : α → α → Prop)] [DecidableEq α] (A : Finset α) :
    #(schurTriples A) ≤ #(orderedSchurTriples A) :=
  card_le_card fun _ ht ↦ by
    simp only [mem_schurTriples, mem_orderedSchurTriples] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2⟩

/-- In a linearly ordered commutative additive magma, every ordered Schur triple is obtained from
an unordered Schur triple directly or by swapping its first two coordinates, so
`#(orderedSchurTriples A) ≤ 2 * #(schurTriples A)`. -/
theorem card_orderedSchurTriples_le_two_mul_card_schurTriples {α : Type*} [AddCommMagma α]
    [LinearOrder α] (A : Finset α) : #(orderedSchurTriples A) ≤ 2 * #(schurTriples A) := by
  let swap : α × α × α → α × α × α := fun t ↦ (t.2.1, t.1, t.2.2)
  have hsub : orderedSchurTriples A ⊆ schurTriples A ∪ (schurTriples A).image swap := by
    intro ⟨a, b, c⟩ ht; simp only [mem_orderedSchurTriples] at ht
    rcases le_total a b with hab | hba
    · exact mem_union_left _ (mem_schurTriples.mpr ⟨ht.1, ht.2.1, ht.2.2.1, hab, ht.2.2.2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(b, a, c),
        mem_schurTriples.mpr ⟨ht.2.1, ht.1, ht.2.2.1, hba, by rw [add_comm, ht.2.2.2]⟩, rfl⟩)
  calc #(orderedSchurTriples A)
      ≤ #(schurTriples A ∪ (schurTriples A).image swap) := card_le_card hsub
    _ ≤ #(schurTriples A) + #((schurTriples A).image swap) := card_union_le _ _
    _ ≤ #(schurTriples A) + #(schurTriples A) := Nat.add_le_add_left card_image_le _
    _ = 2 * #(schurTriples A) := (two_mul _).symm

/-- In a linearly ordered commutative additive magma, a finite set `A` is sum-free if and only if
its set of unordered Schur triples is empty. -/
theorem isSumFree_coe_iff_schurTriples_eq_empty {α : Type*} [AddCommMagma α] [LinearOrder α]
    {A : Finset α} : Set.IsSumFree (A : Set α) ↔ schurTriples A = ∅ := by
  rw [isSumFree_coe_iff_orderedSchurTriples_eq_empty, ← card_eq_zero, ← card_eq_zero]
  have := card_schurTriples_le_card_orderedSchurTriples A
  have := card_orderedSchurTriples_le_two_mul_card_schurTriples A; omega

section Restricted
variable {α : Type*} [Add α] [LT α]

/-- A finite set `A` is *restricted sum-free* if no two elements `a < b` in `A` satisfy
`a + b ∈ A`. -/
def IsRestrictedSumFree (A : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ A, a < b → a + b ∉ A

/-- Definitional characterization of `Finset.IsRestrictedSumFree`. -/
lemma isRestrictedSumFree_iff {A : Finset α} :
    IsRestrictedSumFree A ↔ ∀ a ∈ A, ∀ b ∈ A, a < b → a + b ∉ A := by rfl

/-- Restricted sum-freeness is hereditary under taking subsets. -/
lemma IsRestrictedSumFree.subset {A B : Finset α} (hB : IsRestrictedSumFree B) (hAB : A ⊆ B) :
    IsRestrictedSumFree A := fun a ha b hb hab hsum ↦ hB a (hAB ha) b (hAB hb) hab (hAB hsum)

variable [DecidableRel ((· < ·) : α → α → Prop)] [DecidableEq α]

/-- Restricted Schur triples `(a, b, c) ∈ A × A × A` satisfying `a < b` and `a + b = c`. -/
def restrictedSchurTriples (A : Finset α) : Finset (α × α × α) :=
  (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 < t.2.1 ∧ t.1 + t.2.1 = t.2.2

/-- Definitional unfolding of `Finset.restrictedSchurTriples`. -/
lemma restrictedSchurTriples_def (A : Finset α) :
    restrictedSchurTriples A =
      (A ×ˢ A ×ˢ A).filter fun t ↦ t.1 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 := by rfl

/-- Membership characterization for `Finset.restrictedSchurTriples`. -/
@[simp] lemma mem_restrictedSchurTriples {A : Finset α} {t : α × α × α} :
    t ∈ restrictedSchurTriples A ↔
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 := by
  simp only [restrictedSchurTriples_def, mem_filter, mem_product, and_assoc]

/-- `Finset.restrictedSchurTriples` is monotone under set inclusion. -/
lemma restrictedSchurTriples_mono {A B : Finset α} (h : A ⊆ B) :
    restrictedSchurTriples A ⊆ restrictedSchurTriples B := fun _ ht ↦ by
  simp only [mem_restrictedSchurTriples] at ht ⊢; exact ⟨h ht.1, h ht.2.1, h ht.2.2.1, ht.2.2.2⟩

/-- The number of restricted Schur triples in `A`. -/
def restrictedSchurCount (A : Finset α) : ℕ := #(restrictedSchurTriples A)

/-- Definitional unfolding of `Finset.restrictedSchurCount`. -/
lemma restrictedSchurCount_def (A : Finset α) :
    restrictedSchurCount A = #(restrictedSchurTriples A) := by rfl

/-- `Finset.restrictedSchurCount` is monotone under set inclusion. -/
lemma restrictedSchurCount_mono {A B : Finset α} (h : A ⊆ B) :
    restrictedSchurCount A ≤ restrictedSchurCount B := card_le_card (restrictedSchurTriples_mono h)

/-- A finite set `A` is restricted sum-free if and only if `Finset.restrictedSchurTriples A = ∅`. -/
lemma isRestrictedSumFree_iff_restrictedSchurTriples_eq_empty {A : Finset α} :
    IsRestrictedSumFree A ↔ restrictedSchurTriples A = ∅ := by
  rw [isRestrictedSumFree_iff, eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨_, _, _⟩ ht ↦ ?_, fun h a ha b hb hab hsum ↦
    h (a, b, a + b) (mem_restrictedSchurTriples.mpr ⟨ha, hb, hsum, hab, rfl⟩)⟩
  have hm := mem_restrictedSchurTriples.mp ht
  exact h _ hm.1 _ hm.2.1 hm.2.2.2.1 (hm.2.2.2.2 ▸ hm.2.2.1)

/-- A finite set `A` is restricted sum-free if and only if `Finset.restrictedSchurCount A = 0`. -/
theorem isRestrictedSumFree_iff_restrictedSchurCount_eq_zero {A : Finset α} :
    IsRestrictedSumFree A ↔ restrictedSchurCount A = 0 := by
  rw [restrictedSchurCount_def, card_eq_zero,
    isRestrictedSumFree_iff_restrictedSchurTriples_eq_empty]

/-- Finite decidability of `Finset.IsRestrictedSumFree`. -/
instance instDecidableIsRestrictedSumFree (A : Finset α) : Decidable (IsRestrictedSumFree A) :=
  decidable_of_iff (restrictedSchurTriples A = ∅)
    isRestrictedSumFree_iff_restrictedSchurTriples_eq_empty.symm

end Restricted

/-- In a linearly ordered commutative additive magma, `A` is restricted sum-free if and only if
no two distinct elements `a ≠ b` in `A` satisfy `a + b ∈ A`. -/
lemma isRestrictedSumFree_iff_ne {α : Type*} [AddCommMagma α] [LinearOrder α] {A : Finset α} :
    IsRestrictedSumFree A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ∉ A := by
  refine ⟨fun h a ha b hb hne ↦ ?_, fun h a ha b hb hab ↦ h a ha b hb (ne_of_lt hab)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h a ha b hb hlt
  · rw [add_comm]; exact h b hb a ha hgt

end Carriers

/-! ### 2. Staden's Schur triple lower bound and non-uniqueness -/

section StadenBound

private lemma erase_subset_Icc_pred {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    A.erase M ⊆ Finset.Icc 1 (M - 1) := fun _ hx ↦ by
  have hI := mem_Icc.mp (hA (mem_of_mem_erase hx)); have := ne_of_mem_erase hx
  exact mem_Icc.mpr ⟨hI.1, by omega⟩

private lemma card_pair_decomp {M : ℕ} {A' : Finset ℕ} (hA' : A' ⊆ Finset.Icc 1 (M - 1)) :
    #A' = #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A' ∧ M - x ∈ A') +
      #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A' ∨ M - x ∈ A') +
      if Even M ∧ M / 2 ∈ A' then 1 else 0 := by
  set S₁ := A'.filter fun x ↦ x ≤ (M - 1) / 2; set S₂ := A'.filter fun x ↦ M / 2 + 1 ≤ x
  have hS₁ : #S₁ = #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A') := by
    congr 1; ext x; simp only [S₁, mem_filter, mem_Icc]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨(mem_Icc.mp (hA' hx)).1, h⟩, hx⟩, fun ⟨⟨_, h⟩, hx⟩ ↦ ⟨hx, h⟩⟩
  have hS₂ : #S₂ = #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ M - x ∈ A') :=
    card_bij (fun y _ ↦ M - y)
      (fun _ hy ↦ by
        simp only [S₂, mem_filter] at hy; have := mem_Icc.mp (hA' hy.1)
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by rw [Nat.sub_sub_self (by omega)]; exact hy.1⟩)
      (fun _ h1 _ h2 _ ↦ by
        have := mem_Icc.mp (hA' (mem_filter.mp h1).1)
        have := mem_Icc.mp (hA' (mem_filter.mp h2).1); omega)
      (fun x hx ↦ by
        simp only [mem_filter, mem_Icc] at hx
        exact ⟨M - x, by simp only [S₂, mem_filter]; exact ⟨hx.2, by omega⟩, by omega⟩)
  have hPQ : #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A' ∧ M - x ∈ A') +
      #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A' ∨ M - x ∈ A') = #S₁ + #S₂ := by
    rw [hS₁, hS₂]; simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A' <;> by_cases hy : M - x ∈ A' <;> simp [hx, hy]
  have hdisj : Disjoint S₁ S₂ := disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  by_cases hmid : Even M ∧ M / 2 ∈ A'
  · rcases hmid.1 with ⟨r, hr⟩
    have hU : A' = insert (M / 2) (S₁ ∪ S₂) := by
      ext x; simp only [mem_insert, mem_union, S₁, S₂, mem_filter]
      refine ⟨fun hx ↦ ?_, by rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> first | exact hmid.2 | exact hx⟩
      have := mem_Icc.mp (hA' hx)
      exact if h1 : x ≤ (M - 1) / 2 then Or.inr (Or.inl ⟨hx, h1⟩)
        else if h2 : M / 2 + 1 ≤ x then Or.inr (Or.inr ⟨hx, h2⟩) else Or.inl (by omega)
    have hnot : M / 2 ∉ S₁ ∪ S₂ := by
      simp only [mem_union, S₁, S₂, mem_filter]; have := (mem_Icc.mp (hA' hmid.2)).1; omega
    have hcardU : #A' = #S₁ + #S₂ + 1 := by
      rw [hU, card_insert_of_notMem hnot, card_union_of_disjoint hdisj]
    simp only [hmid, and_self, ↓reduceIte]; omega
  · have hU : A' = S₁ ∪ S₂ := by
      ext x; simp only [mem_union, S₁, S₂, mem_filter]
      refine ⟨fun hx ↦ ?_, by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
      have := mem_Icc.mp (hA' hx)
      exact if h1 : x ≤ (M - 1) / 2 then Or.inl ⟨hx, h1⟩
        else if h2 : M / 2 + 1 ≤ x then Or.inr ⟨hx, h2⟩
        else (hmid ⟨⟨M / 2, by omega⟩, (show x = M / 2 by omega) ▸ hx⟩).elim
    have hcardU : #A' = #S₁ + #S₂ := by rw [hU, card_union_of_disjoint hdisj]
    simp only [hmid, ↓reduceIte, add_zero]; omega

private lemma card_biUnion_third_coord {I : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ t ∈ T, t.2.2 ∈ I) : #T = ∑ c ∈ I, #(T.filter fun t ↦ t.2.2 = c) := by
  have hmap : T = I.biUnion fun c ↦ T.filter fun t ↦ t.2.2 = c := by
    ext t; simp only [mem_biUnion, mem_filter]
    exact ⟨fun ht ↦ ⟨t.2.2, hT t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
  conv_lhs => rw [hmap]
  exact card_biUnion fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma card_erase_add_filter_third {T : Finset ℕ → Finset (ℕ × ℕ × ℕ)}
    (hmono : ∀ ⦃A B⦄, A ⊆ B → T A ⊆ T B) (hmem : ∀ ⦃A t⦄, t ∈ T A → t.2.2 ∈ A)
    {M : ℕ} {A : Finset ℕ} :
    #(T (A.erase M)) + #((T A).filter fun t ↦ t.2.2 = M) ≤ #(T A) := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun t h1 h2 ↦ by
    have ht := hmem h1; rw [(mem_filter.mp h2).2] at ht; exact notMem_erase M A ht)]
  exact card_le_card (union_subset (hmono (erase_subset _ _)) (filter_subset _ _))

private lemma card_pair_bounds {M : ℕ} {A : Finset ℕ} (hM : M ∈ A) (hsub : A ⊆ Finset.Icc 1 M) :
    #A - (M + 1) / 2 ≤
        #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∧ M - x ∈ A.erase M) +
          (if Even M ∧ M / 2 ∈ A.erase M then 1 else 0) ∧
      #A - M / 2 - 1 ≤
        #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∧ M - x ∈ A.erase M) := by
  have hdecomp := card_pair_decomp (erase_subset_Icc_pred hsub)
  have hQ : #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦
      x ∈ A.erase M ∨ M - x ∈ A.erase M) ≤ (M - 1) / 2 :=
    (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have hcard : #(A.erase M) + 1 = #A := card_erase_add_one hM
  have hM1 : 1 ≤ M := (mem_Icc.mp (hsub hM)).1
  by_cases hmid : Even M ∧ M / 2 ∈ A.erase M
  · rcases hmid.1 with ⟨r, hr⟩; simp only [hmid, and_self, ↓reduceIte] at hdecomp ⊢; omega
  · simp only [hmid, ↓reduceIte, add_zero] at hdecomp ⊢; omega

private lemma card_schurTriples_step {M : ℕ} {A : Finset ℕ} (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc 1 M) :
    #(schurTriples (A.erase M)) + (#A - (M + 1) / 2) ≤ #(schurTriples A) := by
  have hbound := (card_pair_bounds hM hsub).1
  set P := (Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∧ M - x ∈ A.erase M
  set New := (schurTriples A).filter fun t ↦ t.2.2 = M
  have hcu : #(schurTriples (A.erase M)) + #New ≤ #(schurTriples A) :=
    card_erase_add_filter_third (fun _ _ h ↦ schurTriples_mono h)
      (fun _ _ ht ↦ (mem_schurTriples.mp ht).2.2.1)
  set S : Finset (ℕ × ℕ × ℕ) := P.image fun x ↦ (x, M - x, M)
  have hS_sub : S ⊆ New := fun _ ht ↦ by
    rcases mem_image.mp ht with ⟨x, hx, rfl⟩; simp only [P, mem_filter, mem_Icc] at hx
    exact mem_filter.mpr ⟨mem_schurTriples.mpr
      ⟨mem_of_mem_erase hx.2.1, mem_of_mem_erase hx.2.2, hM, by dsimp; omega, by dsimp; omega⟩, rfl⟩
  have hS_card : #S = #P := card_image_of_injOn fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  by_cases hmid : Even M ∧ M / 2 ∈ A.erase M
  · rcases hmid.1 with ⟨r, hr⟩
    have hdiag : (M / 2, M / 2, M) ∈ New := mem_filter.mpr ⟨mem_schurTriples.mpr
      ⟨mem_of_mem_erase hmid.2, mem_of_mem_erase hmid.2, hM, le_rfl, by dsimp; omega⟩, rfl⟩
    have hnot : (M / 2, M / 2, M) ∉ S := fun hm ↦ by
      rcases mem_image.mp hm with ⟨x, hx, hxy⟩
      have := (Prod.mk.inj hxy).1; have := mem_Icc.mp (mem_filter.mp hx).1; omega
    have hc := card_le_card (insert_subset hdiag hS_sub)
    rw [card_insert_of_notMem hnot, hS_card] at hc
    simp only [hmid, and_self, ↓reduceIte] at hbound; omega
  · have := hS_card ▸ card_le_card hS_sub
    simp only [hmid, ↓reduceIte, add_zero] at hbound; omega

/-- **Staden's Schur triple lower bound**: every subset `A ⊆ {1, ..., n}` contains at least
`(#A - (n + 1) / 2) * (#A - n / 2)` unordered Schur triples. -/
theorem mul_le_card_schurTriples_of_subset_Icc {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    (#A - (n + 1) / 2) * (#A - n / 2) ≤ #(schurTriples A) := by
  induction n generalizing A with
  | zero => rw [show Finset.Icc 1 0 = ∅ by decide, subset_empty] at hA; simp [hA]
  | succ m ih =>
    by_cases hM : m + 1 ∈ A
    · have hstep := card_schurTriples_step hM hA; have hih := ih (erase_subset_Icc_pred hA)
      have hcard : #(A.erase (m + 1)) + 1 = #A := card_erase_add_one hM; set k := #A
      by_cases hk : k ≤ (m + 1 + 1) / 2
      · rw [show k - (m + 1 + 1) / 2 = 0 by omega, zero_mul]; exact Nat.zero_le _
      · have halg : (k - (m + 1 + 1) / 2) * (k - (m + 1) / 2) =
            (k - 1 - (m + 1) / 2) * (k - 1 - m / 2) + (k - (m + 1 + 1) / 2) := by
          rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
          · set d := k - (r + 1)
            rw [show (m + 1 + 1) / 2 = r + 1 by omega, show (m + 1) / 2 = r by omega,
              show m / 2 = r by omega, show k - r = d + 1 by omega, show k - 1 - r = d by omega]
            ring
          · set d := k - (r + 1)
            rw [show (m + 1 + 1) / 2 = r + 1 by omega, show (m + 1) / 2 = r + 1 by omega,
              show m / 2 = r by omega, show k - 1 - (r + 1) = d - 1 by omega,
              show k - 1 - r = d by omega]
            have : (d - 1) * d + d = (d - 1 + 1) * d := by ring
            rw [this, show d - 1 + 1 = d by omega]
        rw [show #(A.erase (m + 1)) = k - 1 by omega] at hih; omega
    · exact (Nat.mul_le_mul (by omega) (by omega)).trans (ih fun _ hx ↦ by
        have hI := mem_Icc.mp (hA hx); have : _ ≠ m + 1 := fun h ↦ hM (h ▸ hx)
        exact mem_Icc.mpr ⟨hI.1, by omega⟩)

private lemma sum_div_two_add_one (N : ℕ) :
    ∑ d ∈ Finset.Icc 0 N, (d / 2 + 1) = ((N + 1) / 2 + 1) * (N / 2 + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) by
        ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), ih]
    rcases Nat.even_or_odd N with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
      [rw [show (N + 1) / 2 = r by omega, show N / 2 = r by omega,
          show (N + 1 + 1) / 2 = r + 1 by omega];
       rw [show (N + 1) / 2 = r + 1 by omega, show N / 2 = r by omega,
          show (N + 1 + 1) / 2 = r + 1 by omega]] <;> ring

/-- Exact attainment of Staden's Schur triple bound on every upper interval
`Finset.Icc (n - k + 1) n` (`k ≤ n`). -/
theorem card_schurTriples_Icc_sub_add_one {n k : ℕ} (hk : k ≤ n) :
    #(schurTriples (Finset.Icc (n - k + 1) n)) = (k - (n + 1) / 2) * (k - n / 2) := by
  set a := n - k + 1; set I := Finset.Icc a n
  have hfiber : ∀ c ∈ I, #((schurTriples I).filter fun t ↦ t.2.2 = c) =
      if 2 * a ≤ c then (c - 2 * a) / 2 + 1 else 0 := fun c hc ↦ by
    by_cases h2a : 2 * a ≤ c
    · simp only [h2a, ↓reduceIte]
      have hbij : #((schurTriples I).filter fun t ↦ t.2.2 = c) = #(Finset.Icc a (c / 2)) :=
        card_bij (fun t _ ↦ t.1)
          (fun _ ht ↦ by
            simp only [mem_filter, mem_schurTriples, I, mem_Icc] at ht
            exact mem_Icc.mpr ⟨ht.1.1.1, by omega⟩)
          (fun ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 hxy ↦ by
            simp only [mem_filter, mem_schurTriples] at h1 h2
            exact Prod.ext hxy (Prod.ext (show y₁ = y₂ by omega) (show z₁ = z₂ by omega)))
          (fun x hx ↦ by
            rw [mem_Icc] at hx; have hcI := mem_Icc.mp hc
            refine ⟨(x, c - x, c), ?_, rfl⟩
            simp only [mem_filter, mem_schurTriples, I, mem_Icc]
            exact ⟨⟨⟨hx.1, by omega⟩, ⟨by omega, by omega⟩, hcI, by omega, by omega⟩, trivial⟩)
      rw [hbij, Nat.card_Icc]; omega
    · simp only [h2a, ↓reduceIte]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro _ ht; simp only [mem_filter, mem_schurTriples, I, mem_Icc] at ht; omega
  rw [card_biUnion_third_coord (fun _ ht ↦ (mem_schurTriples.mp ht).2.2.1), sum_congr rfl hfiber]
  by_cases h2a : 2 * a ≤ n
  · set N := n - 2 * a
    have hsum_eq : (∑ c ∈ I, if 2 * a ≤ c then (c - 2 * a) / 2 + 1 else 0) =
        ∑ d ∈ Finset.Icc 0 N, (d / 2 + 1) := by
      rw [← sum_filter]; refine sum_bij (fun c _ ↦ c - 2 * a)
        (fun _ hc ↦ by
          simp only [mem_filter, I, mem_Icc] at hc; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ h1 _ h2 _ ↦ by simp only [mem_filter] at h1 h2; omega)
        (fun d hd ↦ ⟨d + 2 * a, by simp only [mem_filter, I, mem_Icc] at hd ⊢; omega, by omega⟩)
        (fun _ hc ↦ by simp only [mem_filter] at hc; omega)
    rw [hsum_eq, sum_div_two_add_one, show (N + 1) / 2 + 1 = k - n / 2 by omega,
      show N / 2 + 1 = k - (n + 1) / 2 by omega, mul_comm]
  · rw [sum_eq_zero fun c hc ↦ by
        have := mem_Icc.mp hc; simp only [show ¬ 2 * a ≤ c by omega, ↓reduceIte],
      show k - (n + 1) / 2 = 0 by omega, zero_mul]

/-- **Non-uniqueness of Schur-triple minimizers**: for every `n ≥ 4`, the set
`A = (Finset.Icc 1 n).erase 2` is distinct from the upper interval `Finset.Icc 2 n` yet attains
the exact Staden minimum `(#A - (n + 1) / 2) * (#A - n / 2)` with `(n + 1) / 2 < #A`. -/
theorem card_schurTriples_Icc_erase_two {n : ℕ} (hn : 4 ≤ n) :
    let A := (Finset.Icc 1 n).erase 2
    A ⊆ Finset.Icc 1 n ∧ #A = n - 1 ∧ (n + 1) / 2 < #A ∧
      A ≠ Finset.Icc (n - #A + 1) n ∧
      #(schurTriples A) = (#A - (n + 1) / 2) * (#A - n / 2) := by
  intro A
  have hcard : #A = n - 1 := by
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]; omega
  refine ⟨erase_subset _ _, hcard, by omega, fun heq ↦ by
    have h1I : 1 ∈ Finset.Icc (n - #A + 1) n :=
      heq ▸ mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [mem_Icc] at h1I; omega, ?_⟩
  have hfull : #(schurTriples (Finset.Icc 1 n)) = (n - (n + 1) / 2) * (n - n / 2) := by
    simpa only [Nat.sub_self, zero_add] using card_schurTriples_Icc_sub_add_one (n := n) le_rfl
  set Lost := (schurTriples (Finset.Icc 1 n)).filter fun t ↦ t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2 = 2
  have hadd : #(schurTriples (Finset.Icc 1 n)) = #(schurTriples A) + #Lost := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun t h1 h2 ↦ by
      have ht := mem_schurTriples.mp h1
      rcases (mem_filter.mp h2).2 with h | h | h <;>
        [exact notMem_erase 2 _ (h ▸ ht.1); exact notMem_erase 2 _ (h ▸ ht.2.1);
         exact notMem_erase 2 _ (h ▸ ht.2.2.1)])]
    congr 1; ext t; simp only [mem_union, Lost, mem_filter, mem_schurTriples, A, mem_erase]; tauto
  have hLost_eq : Lost = insert (1, 1, 2) (insert (1, 2, 3)
      ((Finset.Icc 2 (n - 2)).image fun b ↦ (2, b, 2 + b))) := by
    ext ⟨a, b, c⟩
    simp only [Lost, mem_filter, mem_schurTriples, mem_Icc, mem_insert, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, hsum⟩, rfl | rfl | rfl⟩
      · exact Or.inr (Or.inr ⟨b, ⟨by omega, by omega⟩, rfl, rfl, hsum⟩)
      · exact if ha : a = 1 then Or.inr (Or.inl ⟨ha, rfl, by omega⟩)
          else Or.inr (Or.inr ⟨2, ⟨by omega, by omega⟩, by omega, rfl, by omega⟩)
      · exact Or.inl ⟨by omega, by omega, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, ⟨_, _⟩, rfl, rfl, rfl⟩) <;>
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          by omega, by omega⟩, by omega⟩
  have hLost_card : #Lost = n - 1 := by
    rw [hLost_eq,
      card_insert_of_notMem (by simp only [mem_insert, mem_image, Prod.mk.injEq]; omega),
      card_insert_of_notMem (by simp only [mem_image, Prod.mk.injEq]; omega),
      card_image_of_injOn (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1), Nat.card_Icc]; omega
  rw [hfull, hLost_card] at hadd; rw [hcard]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show n - (n + 1) / 2 = r by omega, show n - n / 2 = r by omega] at hadd
    rw [show n - 1 - (n + 1) / 2 = r - 1 by omega, show n - 1 - n / 2 = r - 1 by omega]
    set s := r - 1; have : r * r = s * s + (2 * s + 1) := by rw [show r = s + 1 by omega]; ring
    omega
  · rw [show n - (n + 1) / 2 = r by omega, show n - n / 2 = r + 1 by omega] at hadd
    rw [show n - 1 - (n + 1) / 2 = r - 1 by omega, show n - 1 - n / 2 = r by omega]
    set s := r - 1; have : r * (r + 1) = s * r + 2 * r := by rw [show r = s + 1 by omega]; ring
    omega

end StadenBound

/-! ### 3. Restricted Schur triple lower bound and exact count on `{1, ..., n}` -/

section RestrictedBound

private lemma card_restrictedSchurTriples_step {M : ℕ} {A : Finset ℕ} (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc 1 M) :
    restrictedSchurCount (A.erase M) + (#A - M / 2 - 1) ≤ restrictedSchurCount A := by
  have hbound := (card_pair_bounds hM hsub).2
  set P := (Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∧ M - x ∈ A.erase M
  have hcu : restrictedSchurCount (A.erase M) +
      #((restrictedSchurTriples A).filter fun t ↦ t.2.2 = M) ≤ restrictedSchurCount A :=
    card_erase_add_filter_third (fun _ _ h ↦ restrictedSchurTriples_mono h)
      (fun _ _ ht ↦ (mem_restrictedSchurTriples.mp ht).2.2.1)
  have hNew_ge : #P ≤ #((restrictedSchurTriples A).filter fun t ↦ t.2.2 = M) :=
    (card_image_of_injOn (s := P) (f := fun x ↦ (x, M - x, M))
        fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ▸
      card_le_card fun _ ht ↦ by
        rcases mem_image.mp ht with ⟨x, hx, rfl⟩; simp only [P, mem_filter, mem_Icc] at hx
        exact mem_filter.mpr ⟨mem_restrictedSchurTriples.mpr
          ⟨mem_of_mem_erase hx.2.1, mem_of_mem_erase hx.2.2, hM, by dsimp; omega, by dsimp; omega⟩,
          rfl⟩
  omega

/-- **Sharp restricted Schur triple lower bound**: every subset `A ⊆ {1, ..., n}` satisfies
`(#A - (n + 1) / 2) * (#A - n / 2 - 1) ≤ restrictedSchurCount A`. -/
theorem mul_le_restrictedSchurCount_of_subset_Icc {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) :
    (#A - (n + 1) / 2) * (#A - n / 2 - 1) ≤ restrictedSchurCount A := by
  induction n generalizing A with
  | zero => rw [show Finset.Icc 1 0 = ∅ by decide, subset_empty] at hA; simp [hA]
  | succ m ih =>
    by_cases hM : m + 1 ∈ A
    · have hstep := card_restrictedSchurTriples_step hM hA
      have hih := ih (erase_subset_Icc_pred hA)
      have hcard : #(A.erase (m + 1)) + 1 = #A := card_erase_add_one hM; set k := #A
      by_cases hk : k ≤ (m + 1) / 2 + 1
      · rw [show k - (m + 1) / 2 - 1 = 0 by omega, mul_zero]; exact Nat.zero_le _
      · have halg : (k - (m + 1 + 1) / 2) * (k - (m + 1) / 2 - 1) =
            (k - 1 - (m + 1) / 2) * (k - 1 - m / 2 - 1) + (k - (m + 1) / 2 - 1) := by
          rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
          · set d := k - r - 1
            rw [show (m + 1 + 1) / 2 = r + 1 by omega, show (m + 1) / 2 = r by omega,
              show m / 2 = r by omega, show k - (r + 1) = d by omega,
              show k - 1 - r - 1 = d - 1 by omega, show k - 1 - r = d by omega]
            have : d * (d - 1) + d = d * (d - 1 + 1) := by ring
            rw [this, show d - 1 + 1 = d by omega]
          · set d := k - (r + 1) - 1
            rw [show (m + 1 + 1) / 2 = r + 1 by omega, show (m + 1) / 2 = r + 1 by omega,
              show m / 2 = r by omega, show k - (r + 1) = d + 1 by omega,
              show k - 1 - (r + 1) = d by omega, show k - 1 - r - 1 = d by omega,
              show d + 1 - 1 = d by omega]; ring
        rw [show #(A.erase (m + 1)) = k - 1 by omega] at hih; omega
    · exact (Nat.mul_le_mul (by omega) (by omega)).trans (ih fun _ hx ↦ by
        have hI := mem_Icc.mp (hA hx); have : _ ≠ m + 1 := fun h ↦ hM (h ▸ hx)
        exact mem_Icc.mpr ⟨hI.1, by omega⟩)

/-- Real-valued restricted Schur triple supersaturation bound: whenever `A ⊆ {1, ..., n}` has
`(n + 1) / 2 < #A`,
`(#A - ⌈n / 2⌉) * (#A - ⌊n / 2⌋) - #A / 2 ≤ restrictedSchurCount A`. -/
theorem le_restrictedSchurCount_of_subset_Icc_real {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hcard : (n + 1) / 2 < #A) :
    ((#A : ℝ) - (((n + 1) / 2 : ℕ) : ℝ)) * ((#A : ℝ) - ((n / 2 : ℕ) : ℝ)) - (#A : ℝ) / 2 ≤
      (restrictedSchurCount A : ℝ) := by
  have hreal : ((((#A - (n + 1) / 2) * (#A - n / 2 - 1) : ℕ) : ℝ)) ≤
      (restrictedSchurCount A : ℝ) := by exact_mod_cast mul_le_restrictedSchurCount_of_subset_Icc hA
  have hleA : #A ≤ n := (card_le_card hA).trans (by rw [Nat.card_Icc]; omega)
  have hcast : ((((#A - (n + 1) / 2) * (#A - n / 2 - 1) : ℕ) : ℝ)) =
      ((#A : ℝ) - (((n + 1) / 2 : ℕ) : ℝ)) * ((#A : ℝ) - ((n / 2 : ℕ) : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.sub_sub, Nat.cast_sub (by omega),
      Nat.cast_add, Nat.cast_one]; ring
  have hle_n : (#A : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show #A ≤ 2 * ((n + 1) / 2) by omega)
  linarith

private lemma sum_pred_div_two (n : ℕ) :
    ∑ c ∈ Finset.Icc 1 n, (c - 1) / 2 = (n / 2) * ((n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), ih]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show (m + 1 - 1) / 2 = r by omega, show m / 2 = r by omega,
        show (m - 1) / 2 = r - 1 by omega, show (m + 1) / 2 = r by omega]
      cases r with | zero => simp | succ r => simp only [Nat.add_sub_cancel]; ring
    · rw [show (m + 1 - 1) / 2 = r by omega, show m / 2 = r by omega,
        show (m - 1) / 2 = r by omega, show (m + 1) / 2 = r + 1 by omega]; ring

/-- Exact closed form for the number of restricted Schur triples in `{1, ..., n}`:
`restrictedSchurCount (Finset.Icc 1 n) = (n / 2) * ((n - 1) / 2)`. -/
theorem restrictedSchurCount_Icc (n : ℕ) :
    restrictedSchurCount (Finset.Icc 1 n) = (n / 2) * ((n - 1) / 2) := by
  set I := Finset.Icc 1 n
  have hfiber : ∀ c ∈ I, #((restrictedSchurTriples I).filter fun t ↦ t.2.2 = c) =
      (c - 1) / 2 := fun c hc ↦ by
    have hbij : #((restrictedSchurTriples I).filter fun t ↦ t.2.2 = c) =
        #(Finset.Icc 1 ((c - 1) / 2)) :=
      card_bij (fun t _ ↦ t.1)
        (fun _ ht ↦ by
          simp only [mem_filter, mem_restrictedSchurTriples, I, mem_Icc] at ht
          exact mem_Icc.mpr ⟨ht.1.1.1, by omega⟩)
        (fun ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 hxy ↦ by
          simp only [mem_filter, mem_restrictedSchurTriples] at h1 h2
          exact Prod.ext hxy (Prod.ext (show y₁ = y₂ by omega) (show z₁ = z₂ by omega)))
        (fun x hx ↦ by
          rw [mem_Icc] at hx; have hcI := mem_Icc.mp hc
          refine ⟨(x, c - x, c), ?_, rfl⟩
          simp only [mem_filter, mem_restrictedSchurTriples, I, mem_Icc]
          exact ⟨⟨⟨hx.1, by omega⟩, ⟨by omega, by omega⟩, hcI, by omega, by omega⟩, trivial⟩)
    rw [hbij, Nat.card_Icc]; omega
  rw [restrictedSchurCount_def,
    card_biUnion_third_coord (fun _ ht ↦ (mem_restrictedSchurTriples.mp ht).2.2.1),
    sum_congr rfl hfiber]
  exact sum_pred_div_two n

/-- Quadratic identity for the restricted Schur triple count on `{1, ..., n}` when `n` is even. -/
theorem four_mul_restrictedSchurCount_Icc_of_even {n : ℕ} (heven : Even n) :
    4 * restrictedSchurCount (Finset.Icc 1 n) = n ^ 2 - 2 * n := by
  rw [restrictedSchurCount_Icc]; rcases heven with ⟨r, rfl⟩
  cases r with
  | zero => simp
  | succ r =>
    rw [show (r + 1 + (r + 1)) / 2 = r + 1 by omega, show (r + 1 + (r + 1) - 1) / 2 = r by omega]
    have hsub : 2 * (r + 1 + (r + 1)) ≤ (r + 1 + (r + 1)) ^ 2 := by nlinarith
    zify [hsub]; ring

/-- Quadratic identity for the restricted Schur triple count on `{1, ..., n}` when `n` is odd:
`4 * restrictedSchurCount (Finset.Icc 1 n) = (n - 1) ^ 2`. -/
theorem four_mul_restrictedSchurCount_Icc_of_odd {n : ℕ} (hodd : Odd n) :
    4 * restrictedSchurCount (Finset.Icc 1 n) = (n - 1) ^ 2 := by
  rw [restrictedSchurCount_Icc]; rcases hodd with ⟨r, rfl⟩
  rw [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 - 1) / 2 = r by omega, Nat.add_sub_cancel]
  ring

/-- Expanded quadratic identity for the restricted Schur triple count on `{1, ..., n}` when
`n ≥ 3` is odd: `4 * restrictedSchurCount (Finset.Icc 1 n) = n ^ 2 - 2 * n + 1`. -/
theorem four_mul_restrictedSchurCount_Icc_of_odd_ge_three {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    4 * restrictedSchurCount (Finset.Icc 1 n) = n ^ 2 - 2 * n + 1 := by
  rw [four_mul_restrictedSchurCount_Icc_of_odd hodd]
  have hle : 2 * n ≤ n ^ 2 := by nlinarith
  have h1 : 1 ≤ n := by omega
  zify [hle, h1]; ring

end RestrictedBound

/-! ### 4. Maximum restricted sum-free sets and sporadic sharpness -/

section MaxRestrictedSumFree

private lemma rsf_pair_card_eq {M : ℕ} {A : Finset ℕ} (hM : M ∈ A) (hsub : A ⊆ Finset.Icc 1 M)
    (hrsf : IsRestrictedSumFree A) :
    #A = #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∨ M - x ∈ A.erase M) +
      (if Even M ∧ M / 2 ∈ A.erase M then 1 else 0) + 1 := by
  have hdecomp := card_pair_decomp (erase_subset_Icc_pred hsub)
  have hP0 : #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦
      x ∈ A.erase M ∧ M - x ∈ A.erase M) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; simp only [mem_filter, mem_Icc] at hx
    exact hrsf x (mem_of_mem_erase hx.2.1) (M - x) (mem_of_mem_erase hx.2.2) (by omega)
      (by rwa [Nat.add_sub_cancel' (by omega)])
  have := card_erase_add_one hM; omega

private lemma rsf_card_le_max_div_two_add_one {A : Finset ℕ} {M : ℕ} (hM : M ∈ A)
    (hsub : A ⊆ Finset.Icc 1 M) (hrsf : IsRestrictedSumFree A) : #A ≤ M / 2 + 1 := by
  have hdecomp := rsf_pair_card_eq hM hsub hrsf
  have hQ : #((Finset.Icc 1 ((M - 1) / 2)).filter fun x ↦ x ∈ A.erase M ∨ M - x ∈ A.erase M) ≤
      (M - 1) / 2 := (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have hM1 : 1 ≤ M := (mem_Icc.mp (hsub hM)).1
  by_cases hmid : Even M ∧ M / 2 ∈ A.erase M
  · rcases hmid.1 with ⟨r, hr⟩; simp only [hmid, and_self, ↓reduceIte] at hdecomp; omega
  · simp only [hmid, ↓reduceIte, add_zero] at hdecomp; omega

/-- **Maximum restricted sum-free cardinality bound**: every restricted sum-free subset
`A ⊆ {1, ..., n}` satisfies `#A ≤ n / 2 + 1`. -/
theorem card_le_div_two_add_one_of_subset_Icc_isRestrictedSumFree {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hrsf : IsRestrictedSumFree A) : #A ≤ n / 2 + 1 := by
  by_cases hne : A.Nonempty
  · have hM := max'_mem A hne; have hM_le := (mem_Icc.mp (hA hM)).2
    exact (rsf_card_le_max_div_two_add_one hM
      (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩) hrsf).trans (by omega)
  · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma rsf_even_pairing {m : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (2 * m))
    (hrsf : IsRestrictedSumFree A) (hcard : #A = m + 1) :
    2 * m ∈ A ∧ m ∈ A ∧ ∀ x ∈ Finset.Icc 1 (m - 1), (x ∈ A ↔ 2 * m - x ∉ A) := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  set M := A.max' hne; have hM := max'_mem A hne; have hM_le := (mem_Icc.mp (hA hM)).2
  have hM_ge := rsf_card_le_max_div_two_add_one hM
    (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩) hrsf
  have h2m : 2 * m ∈ A := (show M = 2 * m by omega) ▸ hM
  have hm1 : 1 ≤ m := by have := (mem_Icc.mp (hA h2m)).1; omega
  have hdecomp := rsf_pair_card_eq h2m hA hrsf
  set Q := (Finset.Icc 1 ((2 * m - 1) / 2)).filter fun x ↦
    x ∈ A.erase (2 * m) ∨ 2 * m - x ∈ A.erase (2 * m)
  have hQ_le : #Q ≤ m - 1 :=
    (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have hmid : Even (2 * m) ∧ (2 * m) / 2 ∈ A.erase (2 * m) := by
    by_contra hnot; simp only [hnot, ↓reduceIte, add_zero] at hdecomp; omega
  have hQ_eq : Q = Finset.Icc 1 (m - 1) := by
    simp only [hmid, and_self, ↓reduceIte] at hdecomp
    exact eq_of_subset_of_card_le
      ((show Finset.Icc 1 ((2 * m - 1) / 2) = Finset.Icc 1 (m - 1) by congr 1; omega) ▸
        filter_subset _ _) (by rw [Nat.card_Icc]; omega)
  refine ⟨h2m, by simpa only [Nat.mul_div_right _ (by omega : 0 < 2)] using mem_of_mem_erase hmid.2,
    fun x hx ↦ ?_⟩
  have := mem_Icc.mp hx
  refine ⟨fun hxA h2mxA ↦ hrsf x hxA (2 * m - x) h2mxA (by omega)
      (by rwa [Nat.add_sub_cancel' (by omega)]), fun hnot ↦ ?_⟩
  rcases (mem_filter.mp (hQ_eq ▸ hx)).2 with h1 | h2
  · exact mem_of_mem_erase h1
  · exact (hnot (mem_of_mem_erase h2)).elim

/-- **Even classification of maximum restricted sum-free sets**: for every even `n ≥ 6`, the unique
restricted sum-free subset `A ⊆ {1, ..., n}` of cardinality `n / 2 + 1` is `Finset.Icc (n / 2) n`.
-/
theorem eq_Icc_of_even_subset_Icc_isRestrictedSumFree {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    IsRestrictedSumFree A ∧ #A = n / 2 + 1 ↔ A = Finset.Icc (n / 2) n := by
  rcases heven with ⟨m, rfl⟩; have hm : 3 ≤ m := by omega
  rw [show (m + m) / 2 = m by omega]
  refine ⟨fun ⟨hrsf, hcard⟩ ↦ ?_, by rintro rfl; exact ⟨fun _ ha _ hb _ hs ↦ by
    rw [mem_Icc] at ha hb hs; omega, by rw [Nat.card_Icc]; omega⟩⟩
  rw [show m + m = 2 * m by omega] at hA
  obtain ⟨h2m, hmA, hpair⟩ := rsf_even_pairing hA hrsf hcard
  have hlow_imp : ∀ x ∈ Finset.Icc 1 (m - 1), x ∈ A → 2 * x = m := fun x hx hxA ↦ by
    have := mem_Icc.mp hx
    have hmxA : m - x ∈ A := (hpair (m - x) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr <| by
      rw [show 2 * m - (m - x) = x + m by omega]; exact hrsf x hxA m hmA (by omega)
    by_contra hne
    rcases lt_or_gt_of_ne (show x ≠ m - x by omega) with hlt | hgt
    · exact hrsf x hxA (m - x) hmxA hlt (by rwa [Nat.add_sub_cancel' (by omega)])
    · exact hrsf (m - x) hmxA x hxA hgt (by rwa [Nat.sub_add_cancel (by omega)])
  have hlow_empty : ∀ x ∈ Finset.Icc 1 (m - 1), x ∉ A := fun x hx hxA ↦ by
    have h2x := hlow_imp x hx hxA; have := mem_Icc.mp hx
    have h2m1 : 2 * m - 1 ∈ A := by
      by_contra hnot; have := hlow_imp 1 (mem_Icc.mpr ⟨by omega, by omega⟩)
        ((hpair 1 (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hnot); omega
    have h3t1 : 2 * m - (x + 1) ∈ A := by
      by_contra hnot; have := hlow_imp (x + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        ((hpair (x + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hnot); omega
    exact hrsf x hxA (2 * m - (x + 1)) h3t1 (by omega)
      ((show x + (2 * m - (x + 1)) = 2 * m - 1 by omega) ▸ h2m1)
  exact eq_of_subset_of_card_le (fun x hxA ↦ by
    have hxI := mem_Icc.mp (hA hxA)
    refine mem_Icc.mpr ⟨?_, by omega⟩
    by_contra hlt; exact hlow_empty x (mem_Icc.mpr ⟨hxI.1, by omega⟩) hxA)
    (by rw [Nat.card_Icc]; omega)

private lemma rsf_odd_pairing {m : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (2 * m + 1))
    (hrsf : IsRestrictedSumFree A) (hcard : #A = m + 1) (hM : 2 * m + 1 ∈ A) :
    ∀ y ∈ Finset.Icc 1 (2 * m), (y ∈ A ↔ 2 * m + 1 - y ∉ A) := by
  have hdecomp := rsf_pair_card_eq hM hA hrsf
  set Q := (Finset.Icc 1 ((2 * m + 1 - 1) / 2)).filter fun x ↦
    x ∈ A.erase (2 * m + 1) ∨ 2 * m + 1 - x ∈ A.erase (2 * m + 1)
  have hnot_even : ¬ (Even (2 * m + 1) ∧ (2 * m + 1) / 2 ∈ A.erase (2 * m + 1)) :=
    fun ⟨⟨k, hk⟩, _⟩ ↦ by omega
  have hQ_eq : Q = Finset.Icc 1 m := by
    simp only [hnot_even, ↓reduceIte, add_zero] at hdecomp
    exact eq_of_subset_of_card_le
      ((show Finset.Icc 1 ((2 * m + 1 - 1) / 2) = Finset.Icc 1 m by congr 1; omega) ▸
        filter_subset _ _) (by rw [Nat.card_Icc]; omega)
  intro y hy; have hyI := mem_Icc.mp hy
  refine ⟨fun hyA hpart ↦ ?_, fun hnot ↦ ?_⟩
  · rcases lt_or_gt_of_ne (show y ≠ 2 * m + 1 - y by omega) with hlt | hgt
    · exact hrsf y hyA (2 * m + 1 - y) hpart hlt (by rwa [Nat.add_sub_cancel' (by omega)])
    · exact hrsf (2 * m + 1 - y) hpart y hyA hgt (by rwa [Nat.sub_add_cancel (by omega)])
  · by_cases hle : y ≤ m
    · rcases (mem_filter.mp (hQ_eq ▸ mem_Icc.mpr ⟨hyI.1, hle⟩)).2 with h1 | h2
      · exact mem_of_mem_erase h1
      · exact (hnot (mem_of_mem_erase h2)).elim
    · have hzI : 2 * m + 1 - y ∈ Finset.Icc 1 m := mem_Icc.mpr ⟨by omega, by omega⟩
      rcases (mem_filter.mp (hQ_eq ▸ hzI)).2 with h1 | h2
      · exact (hnot (mem_of_mem_erase h1)).elim
      · exact (show 2 * m + 1 - (2 * m + 1 - y) = y by omega) ▸ mem_of_mem_erase h2

private lemma sumFree_odd_max_classification {m : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * m + 1)) (hsf : Set.IsSumFree (A : Set ℕ))
    (hcard : #A = m + 1) (hM : 2 * m + 1 ∈ A)
    (hpair : ∀ y ∈ Finset.Icc 1 (2 * m), (y ∈ A ↔ 2 * m + 1 - y ∉ A)) :
    A = Finset.Icc (m + 1) (2 * m + 1) ∨ A = (Finset.Icc 1 (2 * m + 1)).filter Odd := by
  by_cases h1 : 1 ∈ A
  · right
    have hstep : ∀ y : ℕ, 1 ≤ y → y ≤ 2 * m + 1 → (y ∈ A ↔ Odd y) := fun y ↦ by
      induction y with
      | zero => omega
      | succ y ih =>
        intro hy1 hy2; by_cases hy0 : y = 0
        · subst hy0; simp [h1]
        · have hsucc : y + 1 ∈ A ↔ y ∉ A :=
            ⟨fun hys hyA ↦ hsf h1 hyA (by simpa only [mem_coe, Nat.add_comm] using hys),
              fun hy_not ↦ by
                have hpart : 2 * m + 1 - y ∈ A := by
                  by_contra h; exact hy_not ((hpair y (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr h)
                have hprev : 2 * m - y ∉ A := fun hp ↦ hsf h1 hp (by
                  simpa only [mem_coe, show 1 + (2 * m - y) = 2 * m + 1 - y by omega] using hpart)
                exact if hl : y = 2 * m then hl ▸ hM
                  else (hpair (y + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
                    (by rwa [show 2 * m + 1 - (y + 1) = 2 * m - y by omega])⟩
          rw [hsucc, ih (by omega) (by omega), Nat.not_odd_iff_even]
          exact ⟨fun ⟨k, _⟩ ↦ ⟨k, by omega⟩, fun ⟨k, _⟩ ↦ ⟨k, by omega⟩⟩
    exact eq_of_subset_of_card_le (fun x hxA ↦ by
      have hxI := mem_Icc.mp (hA hxA)
      exact mem_filter.mpr ⟨hA hxA, (hstep x hxI.1 hxI.2).mp hxA⟩)
      (by rw [card_filter_odd_Icc]; omega)
  · left
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : A = {1} := eq_of_subset_of_card_le (by simpa using hA) (by simp [hcard])
      exact (h1 (this ▸ mem_singleton_self 1)).elim
    · have h2m : 2 * m ∈ A := by
        by_contra hnot; exact h1 ((hpair 1 (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
          (by rwa [show 2 * m + 1 - 1 = 2 * m by omega]))
      have hm_not : m ∉ A := fun hmA ↦ hsf hmA hmA (by simpa only [mem_coe, two_mul] using h2m)
      have hup : ∀ d : ℕ, d ≤ m → m - d ∉ A := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hm_not
        | succ d ih =>
          intro hd hmem
          have hpn : 2 * m - (m - (d + 1)) ∉ A := fun hp ↦ hsf hmem hp (by
            simpa only [mem_coe, show m - (d + 1) + (2 * m - (m - (d + 1))) = 2 * m by omega]
              using h2m)
          exact ih (by omega) ((hpair (m - d) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
            (by rwa [show 2 * m + 1 - (m - d) = 2 * m - (m - (d + 1)) by omega]))
      exact eq_of_subset_of_card_le (fun x hxA ↦ by
        have hxI := mem_Icc.mp (hA hxA)
        refine mem_Icc.mpr ⟨?_, hxI.2⟩
        by_contra hlt; exact hup (m - x) (by omega) (by rwa [show m - (m - x) = x by omega]))
        (by rw [Nat.card_Icc]; omega)

private lemma rsf_odd_doubling_case {m : ℕ} (hm : 5 ≤ m) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * m + 1)) (hrsf : IsRestrictedSumFree A) (hcard : #A = m + 1)
    (hpair : ∀ y ∈ Finset.Icc 1 (2 * m), (y ∈ A ↔ 2 * m + 1 - y ∉ A))
    {x : ℕ} (hxA : x ∈ A) (h2xA : 2 * x ∈ A) :
    A = insert m (Finset.Icc (m + 2) (2 * m + 1)) := by
  have := mem_Icc.mp (hA hxA); have := mem_Icc.mp (hA h2xA)
  have hmid_sub : A ∩ Finset.Icc (x + 1) (2 * m - x) ⊆ {2 * x, 2 * m + 1 - 3 * x} := by
    intro y hy; rw [mem_inter, mem_Icc] at hy; obtain ⟨hyA, _, _⟩ := hy
    simp only [mem_insert, mem_singleton]; by_contra hnot; push Not at hnot
    have hyx : y + x ∉ A := by rw [add_comm]; exact hrsf x hxA y hyA (by omega)
    set z := 2 * m + 1 - (y + x)
    have hz : z ∈ A := by
      by_contra h; exact hyx ((hpair (y + x) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr h)
    have hz2x : z + 2 * x ∉ A := by
      rcases lt_or_gt_of_ne (show z ≠ 2 * x by omega) with hlt | hgt
      · exact hrsf z hz (2 * x) h2xA hlt
      · rw [add_comm]; exact hrsf (2 * x) h2xA z hz hgt
    have hw : y - x ∈ A := by
      by_contra h; exact hz2x ((hpair (z + 2 * x) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
        (by rwa [show 2 * m + 1 - (z + 2 * x) = y - x by omega]))
    rcases lt_or_gt_of_ne (show y - x ≠ x by omega) with hlt | hgt
    · exact hrsf (y - x) hw x hxA hlt (by rwa [Nat.sub_add_cancel (by omega)])
    · exact hrsf x hxA (y - x) hw hgt (by rwa [Nat.add_sub_cancel' (by omega)])
  have hmid_card : #(A ∩ Finset.Icc (x + 1) (2 * m - x)) = m - x := by
    set J := Finset.Icc (x + 1) m
    have hbij : #(A ∩ Finset.Icc (m + 1) (2 * m - x)) = #(J.filter (· ∉ A)) :=
      card_bij (fun y _ ↦ 2 * m + 1 - y)
        (fun y hy ↦ by
          simp only [mem_inter, mem_Icc] at hy; simp only [J, mem_filter, mem_Icc]
          exact ⟨⟨by omega, by omega⟩, (hpair y (mem_Icc.mpr ⟨by omega, by omega⟩)).mp hy.1⟩)
        (fun _ h1 _ h2 _ ↦ by simp only [mem_inter, mem_Icc] at h1 h2; omega)
        (fun z hz ↦ by
          simp only [J, mem_filter, mem_Icc] at hz
          have hnot : 2 * m + 1 - z ∈ A := by
            by_contra h; exact hz.2 ((hpair z (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr h)
          exact ⟨2 * m + 1 - z, mem_inter.mpr ⟨hnot, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩)
    rw [show A ∩ Finset.Icc (x + 1) (2 * m - x) = (A ∩ J) ∪ (A ∩ Finset.Icc (m + 1) (2 * m - x)) by
        ext y; simp only [mem_inter, mem_union, J, mem_Icc]
        exact ⟨fun ⟨hyA, h1, h2⟩ ↦ if hm' : y ≤ m then Or.inl ⟨hyA, h1, hm'⟩
            else Or.inr ⟨hyA, by omega, h2⟩,
          by rintro (⟨hyA, _, _⟩ | ⟨hyA, _, _⟩) <;> exact ⟨hyA, by omega, by omega⟩⟩,
      card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr <| by
        ext y; simp only [mem_inter, J, mem_Icc, notMem_empty, iff_false]; omega), hbij,
      show A ∩ J = J.filter (· ∈ A) by ext y; simp only [mem_inter, mem_filter, and_comm],
      card_filter_add_card_filter_not, Nat.card_Icc]; omega
  have hx_eq : x = m := by
    have hle2 : m - x ≤ 2 := hmid_card ▸ (card_le_card hmid_sub).trans card_le_two
    by_cases hx1 : x = m - 2
    · have hle1 : m - x ≤ 1 := hmid_card ▸ (card_le_card
        (show A ∩ Finset.Icc (x + 1) (2 * m - x) ⊆ {2 * x} from fun y hy ↦ by
          have hm' := hmid_sub hy; simp only [mem_insert, mem_singleton] at hm' ⊢
          rcases hm' with rfl | rfl
          · rfl
          · have := mem_Icc.mp (mem_inter.mp hy).2; omega)).trans (by simp)
      omega
    · by_cases hx2 : x = m - 1
      · have hempty : A ∩ Finset.Icc (x + 1) (2 * m - x) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
            have hm' := hmid_sub hy; have := mem_Icc.mp (mem_inter.mp hy).2
            simp only [mem_insert, mem_singleton] at hm'; omega
        rw [hempty, card_empty] at hmid_card; omega
      · omega
  have hmA : m ∈ A := hx_eq ▸ hxA; have h2mA : 2 * m ∈ A := hx_eq ▸ h2xA
  have h1_not : 1 ∉ A := fun h1 ↦ ((hpair 1 (mem_Icc.mpr ⟨by omega, by omega⟩)).mp h1)
    (by rwa [show 2 * m + 1 - 1 = 2 * m by omega])
  have hm1_not : m + 1 ∉ A := by
    have h := (hpair m (mem_Icc.mpr ⟨by omega, by omega⟩)).mp hmA
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hup : ∀ y : ℕ, 2 ≤ y → y ≤ m - 1 → y ∈ A → ∀ z : ℕ, y ≤ z → z ≤ m → z ∈ A := by
    intro y hy1 hy2 hyA z hz1 hz2
    induction z with
    | zero => omega
    | succ z ih =>
      by_cases heq : z + 1 = y
      · exact heq ▸ hyA
      · have hzA : z ∈ A := ih (by omega) (by omega)
        exact if hzm : z + 1 = m then hzm ▸ hmA
          else (hpair (z + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
            (by rw [show 2 * m + 1 - (z + 1) = 2 * m - z by omega]
                exact fun hm' ↦ hrsf z hzA (2 * m - z) hm' (by omega)
                  (by rwa [Nat.add_sub_cancel' (by omega)]))
  have hlow_empty : ∀ y ∈ Finset.Icc 1 (m - 1), y ∉ A := fun y hy hyA ↦ by
    have hyI := mem_Icc.mp hy
    have hy2 : 2 ≤ y := by by_contra hlt; exact h1_not ((show y = 1 by omega) ▸ hyA)
    have hm1A : m - 1 ∈ A := hup y hy2 hyI.2 hyA (m - 1) hyI.2 (by omega)
    have h2A : 2 ∈ A := (hpair 2 (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr
      (by rw [show 2 * m + 1 - 2 = 2 * m - 1 by omega]
          exact fun hm' ↦ hrsf (m - 1) hm1A m hmA (by omega)
            (by rwa [show m - 1 + m = 2 * m - 1 by omega]))
    exact hrsf 2 h2A 3 (hup 2 le_rfl (by omega) h2A 3 (by omega) (by omega)) (by omega)
      (hup 2 le_rfl (by omega) h2A 5 (by omega) (by omega))
  exact eq_of_subset_of_card_le (fun z hzA ↦ by
    have hzI := mem_Icc.mp (hA hzA); rw [mem_insert, mem_Icc]
    by_cases hzm : z = m
    · exact Or.inl hzm
    · refine Or.inr ⟨?_, hzI.2⟩
      by_contra hlt
      rcases (show z ≤ m - 1 ∨ z = m + 1 by omega) with h1 | rfl
      · exact hlow_empty z (mem_Icc.mpr ⟨hzI.1, h1⟩) hzA
      · exact hm1_not hzA) (by rw [card_insert_of_notMem (by simp), Nat.card_Icc]; omega)

/-- **Odd classification of maximum restricted sum-free sets**: for every odd `n ≥ 11`, a subset
`A ⊆ {1, ..., n}` is restricted sum-free of cardinality `n / 2 + 1` if and only if `A` is one of
the four canonical extremal families. -/
theorem mem_max_restrictedSumFree_of_odd_subset_Icc {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    IsRestrictedSumFree A ∧ #A = n / 2 + 1 ↔
      A = Finset.Icc ((n - 1) / 2) (n - 1) ∨
      A = insert ((n - 1) / 2) (Finset.Icc ((n + 3) / 2) n) ∨
      A = Finset.Icc ((n + 1) / 2) n ∨
      A = (Finset.Icc 1 n).filter Odd := by
  rcases hodd with ⟨m, rfl⟩; have hm : 5 ≤ m := by omega
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega,
    show (2 * m + 1 + 3) / 2 = m + 2 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show 2 * m + 1 - 1 = 2 * m by omega]
  constructor
  · rintro ⟨hrsf, hcard⟩
    have hne : A.Nonempty := card_pos.mp (by omega)
    set M := A.max' hne; have hM := max'_mem A hne; have hM_le := (mem_Icc.mp (hA hM)).2
    have hsubM : A ⊆ Finset.Icc 1 M := fun x hx ↦
      mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩
    have hM_ge := rsf_card_le_max_div_two_add_one hM hsubM hrsf
    by_cases hM_eq : M = 2 * m
    · left
      have hres := (eq_Icc_of_even_subset_Icc_isRestrictedSumFree (n := 2 * m) (by omega)
        ⟨m, by omega⟩ (hM_eq ▸ hsubM)).mp ⟨hrsf, by omega⟩
      simpa only [Nat.mul_div_right _ (by omega : 0 < 2)] using hres
    · have hM2m1 : 2 * m + 1 ∈ A := (show M = 2 * m + 1 by omega) ▸ hM
      have hpair := rsf_odd_pairing hA hrsf hcard hM2m1
      by_cases hdouble : ∃ x ∈ A, 2 * x ∈ A
      · obtain ⟨x, hxA, h2xA⟩ := hdouble
        exact Or.inr (Or.inl (rsf_odd_doubling_case hm hA hrsf hcard hpair hxA h2xA))
      · push Not at hdouble
        have hsf : Set.IsSumFree (A : Set ℕ) := fun a ha b hb hsum ↦ by
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact hrsf a ha b hb hlt hsum
          · exact hdouble a ha (by simpa only [mem_coe, two_mul] using hsum)
          · exact hrsf b hb a ha hgt (by rwa [add_comm])
        rcases sumFree_odd_max_classification hA hsf hcard hM2m1 hpair with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h2))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨fun _ ha _ hb _ hs ↦ by rw [mem_Icc] at ha hb hs; omega, by rw [Nat.card_Icc]; omega⟩
    · exact ⟨fun _ ha _ hb _ hs ↦ by simp only [mem_insert, mem_Icc] at ha hb hs; omega,
        by rw [card_insert_of_notMem (by simp), Nat.card_Icc]; omega⟩
    · exact ⟨fun _ ha _ hb _ hs ↦ by rw [mem_Icc] at ha hb hs; omega, by rw [Nat.card_Icc]; omega⟩
    · exact ⟨fun _ ha _ hb _ hs ↦ by
          simp only [mem_filter] at ha hb hs
          exact Nat.not_odd_iff_even.mpr (ha.2.add_odd hb.2) hs.2,
        by rw [card_filter_odd_Icc]; omega⟩

/-- Sharpness of the even threshold `n ≥ 6`: at `n = 4`, `{1, 2, 4} ⊆ {1, ..., 4}` is restricted
sum-free of maximum cardinality `3`, distinct from `Finset.Icc 2 4`. -/
theorem isRestrictedSumFree_sporadic_four :
    let A : Finset ℕ := {1, 2, 4}
    A ⊆ Finset.Icc 1 4 ∧ IsRestrictedSumFree A ∧ #A = 4 / 2 + 1 ∧ A ≠ Finset.Icc 2 4 := by
  decide

/-- Sharpness of the odd threshold `n ≥ 11` at `n = 7`: `{1, 2, 4, 7} ⊆ {1, ..., 7}` is restricted
sum-free of maximum cardinality `4`, distinct from all four canonical odd families. -/
theorem isRestrictedSumFree_sporadic_seven :
    let A : Finset ℕ := {1, 2, 4, 7}
    A ⊆ Finset.Icc 1 7 ∧ IsRestrictedSumFree A ∧ #A = 7 / 2 + 1 ∧
      A ≠ Finset.Icc 3 6 ∧ A ≠ insert 3 (Finset.Icc 5 7) ∧
      A ≠ Finset.Icc 4 7 ∧ A ≠ (Finset.Icc 1 7).filter Odd := by
  decide

/-- Sharpness of the odd threshold `n ≥ 11` at `n = 9`: `{2, 3, 4, 8, 9} ⊆ {1, ..., 9}` is
restricted sum-free of maximum cardinality `5`, distinct from all four canonical odd families. -/
theorem isRestrictedSumFree_sporadic_nine :
    let A : Finset ℕ := {2, 3, 4, 8, 9}
    A ⊆ Finset.Icc 1 9 ∧ IsRestrictedSumFree A ∧ #A = 9 / 2 + 1 ∧
      A ≠ Finset.Icc 4 8 ∧ A ≠ insert 4 (Finset.Icc 6 9) ∧
      A ≠ Finset.Icc 5 9 ∧ A ≠ (Finset.Icc 1 9).filter Odd := by
  decide

end MaxRestrictedSumFree

/-! ### 5. Green's arithmetic removal lemma on `{1, ..., n}` -/

section GreenRemoval

private lemma natCast_zmod_add_eq_iff {n a b c : ℕ}
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hc : c ∈ Finset.Icc 1 n) :
    ((a : ZMod (2 * n + 1)) + (b : ZMod (2 * n + 1)) = (c : ZMod (2 * n + 1))) ↔ a + b = c := by
  have := mem_Icc.mp ha; have := mem_Icc.mp hb; have := mem_Icc.mp hc
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, Nat.cast_add]⟩
  have hval := congrArg ZMod.val (show ((a + b : ℕ) : ZMod (2 * n + 1)) = c by
    simpa only [Nat.cast_add] using h)
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

private lemma natCast_zmod_injOn_Icc (n : ℕ) :
    Set.InjOn (Nat.cast : ℕ → ZMod (2 * n + 1)) (Finset.Icc 1 n : Set ℕ) := fun _ ha _ hb hab ↦ by
  have := mem_Icc.mp ha; have := mem_Icc.mp hb; have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

private def ksvAdj {m : ℕ} (X Y Z : Finset (ZMod m)) (p q : Fin 3 × ZMod m) : Prop :=
  (p.1 = 0 ∧ q.1 = 1 ∧ q.2 - p.2 ∈ X) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 - q.2 ∈ X) ∨
  (p.1 = 1 ∧ q.1 = 2 ∧ q.2 - p.2 ∈ Y) ∨ (p.1 = 2 ∧ q.1 = 1 ∧ p.2 - q.2 ∈ Y) ∨
  (p.1 = 0 ∧ q.1 = 2 ∧ q.2 - p.2 ∈ Z) ∨ (p.1 = 2 ∧ q.1 = 0 ∧ p.2 - q.2 ∈ Z)

private def ksvGraph {m : ℕ} (X Y Z : Finset (ZMod m)) : SimpleGraph (Fin 3 × ZMod m) where
  Adj := ksvAdj X Y Z
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [ksvAdj, h1, h2, h3]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1] at h2⟩

private lemma ksvGraph_clique_card {m : ℕ} [NeZero m] (X Y Z : Finset (ZMod m))
    [DecidableRel (ksvGraph X Y Z).Adj] :
    #((ksvGraph X Y Z).cliqueFinset 3) =
      m * #((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) := by
  let G := ksvGraph X Y Z
  set T := (X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2
  rw [← show #((Finset.univ : Finset (ZMod m)) ×ˢ T) = m * #T by
    rw [card_product, card_univ, ZMod.card]]; symm
  refine card_bij (fun p _ ↦ ({((0 : Fin 3), p.1), ((1 : Fin 3), p.1 + p.2.1),
      ((2 : Fin 3), p.1 + p.2.2.2)} : Finset (Fin 3 × ZMod m))) ?_ ?_ ?_
  · intro ⟨u, x, y, z⟩ hp
    simp only [mem_product, mem_univ, true_and, T, mem_filter] at hp
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    refine ⟨(0, u), (1, u + x), (2, u + z), by simp [ksvGraph, ksvAdj, hp.1.1],
      by simp [ksvGraph, ksvAdj, hp.1.2.2], by
        simp [ksvGraph, ksvAdj, show u + z - (u + x) = y by rw [← hp.2]; ring, hp.1.2.1], rfl⟩
  · intro ⟨u₁, x₁, y₁, z₁⟩ hp₁ ⟨u₂, x₂, y₂, z₂⟩ hp₂ heq
    simp only [mem_product, mem_univ, true_and, T, mem_filter] at hp₁ hp₂
    have hmem : ∀ v ∈ ({((0 : Fin 3), u₁), ((1 : Fin 3), u₁ + x₁),
        ((2 : Fin 3), u₁ + z₁)} : Finset (Fin 3 × ZMod m)),
        v = ((0 : Fin 3), u₂) ∨ v = ((1 : Fin 3), u₂ + x₂) ∨ v = ((2 : Fin 3), u₂ + z₂) := by
      intro v hv; rw [heq] at hv; simpa only [mem_insert, mem_singleton] using hv
    have hu : u₁ = u₂ := by
      rcases hmem (0, u₁) (by simp) with h | h | h
      · exact (Prod.mk.inj h).2
      · simp at h
      · simp at h
    have hux : u₁ + x₁ = u₂ + x₂ := by
      rcases hmem (1, u₁ + x₁) (by simp) with h | h | h
      · simp at h
      · exact (Prod.mk.inj h).2
      · simp at h
    have huz : u₁ + z₁ = u₂ + z₂ := by
      rcases hmem (2, u₁ + z₁) (by simp) with h | h | h
      · simp at h
      · simp at h
      · exact (Prod.mk.inj h).2
    subst hu; have hx := add_left_cancel hux; have hz := add_left_cancel huz; subst hx; subst hz
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (add_left_cancel (hp₁.2.trans hp₂.2.symm)) rfl))
  · intro s hs; rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have hne : ∀ p q : Fin 3 × ZMod m, G.Adj p q → p.1 ≠ q.1 := fun _ _ h ↦ by
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
    have h01 := hne a b hab; have h02 := hne a c hac; have h12 := hne b c hbc
    have hpart_ex : ∀ i : Fin 3, ∃ v ∈ ({a, b, c} : Finset (Fin 3 × ZMod m)), v.1 = i := fun i ↦ by
      have huniv : ({a.1, b.1, c.1} : Finset (Fin 3)) = Finset.univ := eq_univ_of_card _ <| by
        rw [card_insert_of_notMem (by simp [h01, h02]), card_insert_of_notMem (by simp [h12]),
          card_singleton, Fintype.card_fin]
      have hi : i ∈ ({a.1, b.1, c.1} : Finset (Fin 3)) := huniv ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨b, by simp, rfl⟩
      · exact ⟨c, by simp, rfl⟩
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hpart_ex 0; obtain ⟨v₁, hv₁, hv₁_eq⟩ := hpart_ex 1
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := hpart_ex 2
    have hcl : ∀ p ∈ ({a, b, c} : Finset (Fin 3 × ZMod m)),
        ∀ q ∈ ({a, b, c} : Finset (Fin 3 × ZMod m)), p.1 ≠ q.1 → G.Adj p q := by
      intro p hp q hq hne'; simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first | exact (hne' rfl).elim | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
    have hx : v₁.2 - v₀.2 ∈ X := by
      have h := hcl v₀ hv₀ v₁ hv₁ (by simp [hv₀_eq, hv₁_eq])
      simpa [G, ksvGraph, ksvAdj, hv₀_eq, hv₁_eq] using h
    have hy : v₂.2 - v₁.2 ∈ Y := by
      have h := hcl v₁ hv₁ v₂ hv₂ (by simp [hv₁_eq, hv₂_eq])
      simpa [G, ksvGraph, ksvAdj, hv₁_eq, hv₂_eq] using h
    have hz : v₂.2 - v₀.2 ∈ Z := by
      have h := hcl v₀ hv₀ v₂ hv₂ (by simp [hv₀_eq, hv₂_eq])
      simpa [G, ksvGraph, ksvAdj, hv₀_eq, hv₂_eq] using h
    refine ⟨(v₀.2, v₁.2 - v₀.2, v₂.2 - v₁.2, v₂.2 - v₀.2),
      by simp only [mem_product, mem_univ, true_and, T, mem_filter]; exact ⟨⟨hx, hy, hz⟩, by ring⟩,
      ?_⟩
    have hv₀' : ((0 : Fin 3), v₀.2) = v₀ := Prod.ext hv₀_eq.symm rfl
    have hv₁' : ((1 : Fin 3), v₀.2 + (v₁.2 - v₀.2)) = v₁ := Prod.ext hv₁_eq.symm (by ring)
    have hv₂' : ((2 : Fin 3), v₀.2 + (v₂.2 - v₀.2)) = v₂ := Prod.ext hv₂_eq.symm (by ring)
    have hab' : a ≠ b := fun h ↦ h01 (congrArg Prod.fst h)
    have hac' : a ≠ c := fun h ↦ h02 (congrArg Prod.fst h)
    have hbc' : b ≠ c := fun h ↦ h12 (congrArg Prod.fst h)
    refine eq_of_subset_of_card_le (fun _ hw ↦ by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> [rwa [hv₀']; rwa [hv₁']; rwa [hv₂']]) ?_
    rw [card_insert_of_notMem (by simp [hab', hac']), card_insert_of_notMem (by simp [hbc']),
      card_singleton, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_singleton]

private lemma ksv_removed_edges_ge {m : ℕ} [NeZero m] {X Y Z : Finset (ZMod m)}
    {G' : SimpleGraph (Fin 3 × ZMod m)} (hle : G' ≤ ksvGraph X Y Z)
    [DecidableRel (ksvGraph X Y Z).Adj] [DecidableRel G'.Adj]
    (i j : Fin 3) (hij : i ≠ j) {S : Finset (ZMod m)}
    (hS : ∀ s ∈ S, ∀ u : ZMod m, (ksvGraph X Y Z).Adj (i, u) (j, u + s)) :
    #(S.filter fun s ↦
      m ≤ 3 * #(Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (i, u) (j, u + s))) * m ≤
      3 * (#((ksvGraph X Y Z).edgeFinset) - #(G'.edgeFinset)) := by
  set bad := S.filter fun s ↦
    m ≤ 3 * #(Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (i, u) (j, u + s))
  set E := (ksvGraph X Y Z).edgeFinset \ G'.edgeFinset
  have hE_card : #E = #((ksvGraph X Y Z).edgeFinset) - #(G'.edgeFinset) := by
    rw [card_sdiff, inter_eq_left.mpr fun _ he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hle he]
  let f : ZMod m × ZMod m → Sym2 (Fin 3 × ZMod m) := fun p ↦ s((i, p.1), (j, p.1 + p.2))
  set B : Finset (ZMod m × ZMod m) := bad.biUnion fun s ↦
    (Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (i, u) (j, u + s)).image fun u ↦ (u, s)
  have hB_card : #bad * m ≤ 3 * #B := by
    rw [card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases mem_image.mp hp₁ with ⟨_, _, rfl⟩; rcases mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm]
    have hsum : ∑ _ ∈ bad, m ≤ ∑ s ∈ bad, 3 * #((Finset.univ.filter fun u : ZMod m ↦
          ¬ G'.Adj (i, u) (j, u + s)).image fun u ↦ (u, s)) := sum_le_sum fun s hs ↦ by
      rw [card_image_of_injOn fun _ _ _ _ h ↦ (Prod.mk.inj h).1]; exact (mem_filter.mp hs).2
    rwa [sum_const, smul_eq_mul, ← mul_sum] at hsum
  have hB_le : #B ≤ #E :=
    (card_image_of_injOn (s := B) (f := f) fun ⟨u₁, _⟩ _ ⟨u₂, _⟩ _ heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hu : u₁ = u₂ := (Prod.mk.inj h1).2
        subst hu; exact Prod.ext rfl (add_left_cancel (Prod.mk.inj h2).2)
      · exact (hij (Prod.mk.inj h1).1).elim) ▸ card_le_card fun _ he ↦ by
        rcases mem_image.mp he with ⟨⟨u, s⟩, hus, rfl⟩
        rcases mem_biUnion.mp hus with ⟨s', hs', hus'⟩; rcases mem_image.mp hus' with ⟨u', hu', hp⟩
        have hu_eq : u' = u := (Prod.mk.inj hp).1; have hs_eq : s' = s := (Prod.mk.inj hp).2
        rw [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
        exact ⟨hS s (hs_eq ▸ (mem_filter.mp hs').1) u,
          by rw [← hu_eq, ← hs_eq]; exact (mem_filter.mp hu').2⟩
  rw [← hE_card]; omega

/-- **Green's tripartite arithmetic removal lemma on `{1, ..., n}`**: for every `ε > 0`, there
exists `δ > 0` such that for every `n ≥ 1` and all subsets `X, Y, Z ⊆ Finset.Icc 1 n` with at most
`δ * n ^ 2` additive triples `(x, y, z) ∈ X × Y × Z` satisfying `x + y = z`, one can remove at
most `ε * n` elements from each of `X`, `Y`, `Z` to destroy all such triples. -/
theorem exists_sdiff_le_of_add_triples_le_Icc {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {X Y Z : Finset ℕ},
      X ⊆ Finset.Icc 1 n → Y ⊆ Finset.Icc 1 n → Z ⊆ Finset.Icc 1 n →
      (#((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ) ≤ δ * (n : ℝ) ^ 2 →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
        (#(X \ X') : ℝ) ≤ ε * (n : ℝ) ∧
        (#(Y \ Y') : ℝ) ≤ ε * (n : ℝ) ∧
        (#(Z \ Z') : ℝ) ≤ ε * (n : ℝ) ∧
        ∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z := by
  classical
  set ε₀ : ℝ := ε / 81; have hε₀ : 0 < ε₀ := by positivity
  set δ₀ : ℝ := SimpleGraph.triangleRemovalBound ε₀
  refine ⟨δ₀, SimpleGraph.triangleRemovalBound_pos hε₀, fun n hn X Y Z hX hY hZ htriples ↦ ?_⟩
  set m : ℕ := 2 * n + 1; have : NeZero m := ⟨by omega⟩
  let ι : ℕ → ZMod m := Nat.cast
  have hinj : Set.InjOn ι (Finset.Icc 1 n : Set ℕ) := natCast_zmod_injOn_Icc n
  set Xm := X.image ι; set Ym := Y.image ι; set Zm := Z.image ι; let G := ksvGraph Xm Ym Zm
  have htri_eq : #((Xm ×ˢ Ym ×ˢ Zm).filter fun t ↦ t.1 + t.2.1 = t.2.2) =
      #((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) := by
    symm; refine card_bij (fun t _ ↦ (ι t.1, ι t.2.1, ι t.2.2))
      (fun _ ht ↦ by
        simp only [mem_filter, mem_product] at ht ⊢
        exact ⟨⟨mem_image_of_mem ι ht.1.1, mem_image_of_mem ι ht.1.2.1,
          mem_image_of_mem ι ht.1.2.2⟩,
          (natCast_zmod_add_eq_iff (hX ht.1.1) (hY ht.1.2.1) (hZ ht.1.2.2)).mpr ht.2⟩)
      (fun _ h1 _ h2 heq ↦ by
        simp only [mem_filter, mem_product] at h1 h2
        exact Prod.ext (hinj (hX h1.1.1) (hX h2.1.1) (Prod.mk.inj heq).1)
          (Prod.ext (hinj (hY h1.1.2.1) (hY h2.1.2.1) (Prod.mk.inj (Prod.mk.inj heq).2).1)
            (hinj (hZ h1.1.2.2) (hZ h2.1.2.2) (Prod.mk.inj (Prod.mk.inj heq).2).2)))
      (fun ⟨_, _, _⟩ ht ↦ by
        simp only [mem_filter, mem_product, Xm, Ym, Zm, mem_image] at ht
        obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩, hsum⟩ := ht
        exact ⟨(x, y, z), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_product.mpr ⟨hy, hz⟩⟩,
          (natCast_zmod_add_eq_iff (hX hx) (hY hy) (hZ hz)).mp hsum⟩, rfl⟩)
  have hcardV : Fintype.card (Fin 3 × ZMod m) = 3 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hG_lt : (#(G.cliqueFinset 3) : ℝ) <
      SimpleGraph.triangleRemovalBound ε₀ * (Fintype.card (Fin 3 × ZMod m) : ℝ) ^ 3 := by
    rw [ksvGraph_clique_card, htri_eq, hcardV, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hδ₀ : 0 < δ₀ := SimpleGraph.triangleRemovalBound_pos hε₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmn : (n : ℝ) < (m : ℝ) := by exact_mod_cast (show n < m by omega)
    calc (m : ℝ) * (#((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ)
        ≤ (m : ℝ) * (δ₀ * (n : ℝ) ^ 2) := by gcongr
      _ < (m : ℝ) * (δ₀ * (m : ℝ) ^ 2) := by gcongr
      _ < δ₀ * (3 * (m : ℝ)) ^ 3 := by nlinarith [pow_pos hm_pos 3]
  obtain ⟨G', hG'_le, _, hEdge_lt, hG'_free⟩ := SimpleGraph.triangle_removal hG_lt
  let badOf : Fin 3 → Fin 3 → Finset (ZMod m) → Finset (ZMod m) := fun i j S ↦
    S.filter fun s ↦ m ≤ 3 * #(Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (i, u) (j, u + s))
  set X' := X.filter fun x ↦ ι x ∉ badOf 0 1 Xm
  set Y' := Y.filter fun y ↦ ι y ∉ badOf 1 2 Ym
  set Z' := Z.filter fun z ↦ ι z ∉ badOf 0 2 Zm
  have hrem_bound : ∀ {A : Finset ℕ} (_ : A ⊆ Finset.Icc 1 n) (i j : Fin 3), i ≠ j →
      (∀ s ∈ A.image ι, ∀ u : ZMod m, G.Adj (i, u) (j, u + s)) →
      (#(A \ A.filter fun a ↦ ι a ∉ badOf i j (A.image ι)) : ℝ) ≤ ε * (n : ℝ) := by
    intro A hA i j hij hS; set B := badOf i j (A.image ι)
    have hcard_sdiff : #(A \ A.filter fun a ↦ ι a ∉ B) ≤ #B := by
      rw [← card_image_of_injOn (hinj.mono (sdiff_subset.trans hA))]
      refine card_le_card fun _ hb ↦ by
        rcases mem_image.mp hb with ⟨a, ha, rfl⟩
        simp only [mem_sdiff, mem_filter, not_and, not_not] at ha; exact ha.2 ha.1
    have hE_le : #(G'.edgeFinset) ≤ #(G.edgeFinset) := card_le_card fun _ he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hG'_le he
    have hB_real : (#B : ℝ) * (m : ℝ) ≤ 3 * ((#(G.edgeFinset) : ℝ) - (#(G'.edgeFinset) : ℝ)) := by
      have hc : ((#B * m : ℕ) : ℝ) ≤ ((3 * (#(G.edgeFinset) - #(G'.edgeFinset)) : ℕ) : ℝ) := by
        exact_mod_cast ksv_removed_edges_ge hG'_le i j hij hS
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hE_le] at hc
    have hEdge_real : (#(G.edgeFinset) : ℝ) - (#(G'.edgeFinset) : ℝ) < ε₀ * (3 * (m : ℝ)) ^ 2 := by
      rw [hcardV] at hEdge_lt; simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hEdge_lt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_le_3n : (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show m ≤ 3 * n by omega)
    have h2 : (#B : ℝ) ≤ 27 * ε₀ * (m : ℝ) := by nlinarith
    exact (Nat.cast_le.mpr hcard_sdiff).trans (by dsimp only [ε₀] at h2; nlinarith)
  refine ⟨X', filter_subset _ _, Y', filter_subset _ _, Z', filter_subset _ _,
    hrem_bound hX 0 1 (by decide) (fun _ hx _ ↦ by simp [G, ksvGraph, ksvAdj, Xm, hx]),
    hrem_bound hY 1 2 (by decide) (fun _ hy _ ↦ by simp [G, ksvGraph, ksvAdj, Ym, hy]),
    hrem_bound hZ 0 2 (by decide) (fun _ hz _ ↦ by simp [G, ksvGraph, ksvAdj, Zm, hz]), ?_⟩
  intro x hx y hy z hz hsum
  have hgood : ∀ {A : Finset ℕ} {a : ℕ} {i j : Fin 3},
      a ∈ A.filter (fun t ↦ ι t ∉ badOf i j (A.image ι)) →
      3 * #(Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (i, u) (j, u + ι a)) < m := fun ha ↦ by
    have h2 := (mem_filter.mp ha).2
    have hm' : ι _ ∈ _ := mem_image_of_mem ι (mem_filter.mp ha).1
    simp only [badOf, mem_filter, hm', true_and, not_le] at h2; exact h2
  have hx_good := hgood hx; have hy_good := hgood hy; have hz_good := hgood hz
  set U₁ := Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (0, u) (1, u + ι x)
  set U₂ := Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (1, u + ι x) (2, u + ι x + ι y)
  set U₃ := Finset.univ.filter fun u : ZMod m ↦ ¬ G'.Adj (0, u) (2, u + ι z)
  have hU₂_card : #U₂ = #(Finset.univ.filter fun v : ZMod m ↦ ¬ G'.Adj (1, v) (2, v + ι y)) :=
    card_bij (fun u _ ↦ u + ι x)
      (fun _ hu ↦ by simp only [U₂, mem_filter, mem_univ, true_and] at hu ⊢; exact hu)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun v hv ↦ ⟨v - ι x, by
        simp only [U₂, mem_filter, mem_univ, true_and] at hv ⊢; simpa [sub_add_cancel] using hv,
        by ring⟩)
  have hunion_lt : #(U₁ ∪ U₂ ∪ U₃) < #(Finset.univ : Finset (ZMod m)) := by
    have hle := (card_union_le (U₁ ∪ U₂) U₃).trans (Nat.add_le_add_right (card_union_le U₁ U₂) _)
    rw [card_univ, ZMod.card]; omega
  obtain ⟨u, _, hu_not⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
  simp only [mem_union, not_or, U₁, U₂, U₃, mem_filter, mem_univ, true_and, not_not] at hu_not
  have hadd_zmod : ι x + ι y = ι z :=
    (natCast_zmod_add_eq_iff (hX (mem_filter.mp hx).1) (hY (mem_filter.mp hy).1)
      (hZ (mem_filter.mp hz).1)).mpr hsum
  refine hG'_free ({(0, u), (1, u + ι x), (2, u + ι z)} : Finset (Fin 3 × ZMod m)) ?_
  rw [SimpleGraph.is3Clique_iff]
  exact ⟨(0, u), (1, u + ι x), (2, u + ι z), hu_not.1.1, hu_not.2,
    (show u + ι x + ι y = u + ι z by rw [add_assoc, hadd_zmod]) ▸ hu_not.1.2, rfl⟩

/-- **Green's monochromatic ordered-Schur-triple removal lemma on `{1, ..., n}`**: for every
`ε > 0`, there exists `δ > 0` such that every `A ⊆ Finset.Icc 1 n` (`n ≥ 1`) with at most
`δ * n ^ 2` ordered Schur triples contains a sum-free subset `B ⊆ A` with `#(A \ B) ≤ ε * n`. -/
theorem exists_isSumFree_subset_of_orderedSchurTriples_le_Icc {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {A : Finset ℕ}, A ⊆ Finset.Icc 1 n →
      (#(orderedSchurTriples A) : ℝ) ≤ δ * (n : ℝ) ^ 2 →
      ∃ B ⊆ A, Set.IsSumFree (B : Set ℕ) ∧ (#(A \ B) : ℝ) ≤ ε * (n : ℝ) := by
  obtain ⟨δ, hδ, hrem⟩ := exists_sdiff_le_of_add_triples_le_Icc (ε := ε / 3) (by positivity)
  refine ⟨δ, hδ, fun n hn A hA hcard ↦ ?_⟩
  rw [orderedSchurTriples_def] at hcard
  obtain ⟨X', hX', Y', hY', Z', hZ', hX_le, hY_le, hZ_le, hfree⟩ := hrem n hn hA hA hA hcard
  set B := X' ∩ Y' ∩ Z'
  have hsdiff : A \ B ⊆ (A \ X') ∪ (A \ Y') ∪ (A \ Z') := fun a ha ↦ by
    simp only [mem_sdiff, B, mem_inter, mem_union] at ha ⊢; tauto
  have hcard_real : (#(A \ B) : ℝ) ≤ (#(A \ X') : ℝ) + (#(A \ Y') : ℝ) + (#(A \ Z') : ℝ) := by
    exact_mod_cast (card_le_card hsdiff).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine ⟨B, (inter_subset_left.trans inter_subset_left).trans hX', fun a ha b hb hsum ↦ ?_,
    by linarith⟩
  simp only [mem_coe, B, mem_inter] at ha hb hsum
  exact hfree a ha.1.1 b hb.1.2 (a + b) hsum.2 rfl

/-- **Green's monochromatic Schur-triple removal lemma on `{1, ..., n}`**: for every `ε > 0`,
there exists `δ > 0` such that every `A ⊆ Finset.Icc 1 n` (`n ≥ 1`) with at most `δ * n ^ 2`
unordered Schur triples contains a sum-free subset `B ⊆ A` with `#(A \ B) ≤ ε * n`. -/
theorem exists_isSumFree_subset_of_schurTriples_le_Icc {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {A : Finset ℕ}, A ⊆ Finset.Icc 1 n →
      (#(schurTriples A) : ℝ) ≤ δ * (n : ℝ) ^ 2 →
      ∃ B ⊆ A, Set.IsSumFree (B : Set ℕ) ∧ (#(A \ B) : ℝ) ≤ ε * (n : ℝ) := by
  obtain ⟨δ, hδ, hrem⟩ := exists_isSumFree_subset_of_orderedSchurTriples_le_Icc hε
  refine ⟨δ / 2, by positivity, fun n hn A hA hcard ↦ ?_⟩
  have hord : (#(orderedSchurTriples A) : ℝ) ≤ 2 * (#(schurTriples A) : ℝ) := by
    exact_mod_cast card_orderedSchurTriples_le_two_mul_card_schurTriples A
  exact hrem n hn hA (by linarith)

end GreenRemoval

end Finset
