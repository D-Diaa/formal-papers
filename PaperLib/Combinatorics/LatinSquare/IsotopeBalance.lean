module

public import PaperLib.Combinatorics.LatinSquare.Avoidance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# Extremal Isotopism Violation Balancing and Pullback Reduction

This module develops violation-count invariants for a bundled `LatinSquare α` against a
forbidden-symbol list array `A : α → α → Finset α`, proves an extremal transposition-averaging
bound showing that minimizing total violations over all isotopisms `(σR, σC, σS)` bounds every
row, column, and symbol violation count by `2 * k` whenever `IsBoundedForbiddenArray k A`, and
packages the isotopic pullback reduction for restricted partial Latin square completion:

1. **Total, row, column, and symbol violation counts (`LatinSquare.arrayViolationCount`,
   `LatinSquare.arrayRowViolations`, `LatinSquare.arrayColViolations`,
   `LatinSquare.arraySymViolations`)**: fiber decompositions of `arrayViolationCount` along rows,
   columns, and symbols, and vanishing characterization `arrayViolationCount = 0 ↔ AvoidsArray`.
2. **Extremal isotopism balancing (`LatinSquare.exists_isotopicMap_violations_le_two_mul`)**:
   choosing `(σR, σC, σS)` of minimum total violation count and averaging single-transposition
   perturbations in each coordinate yields `≤ 2 * k` violations in every row, column, and symbol.
3. **Isotopic pullback of partial squares and forbidden arrays
   (`LatinSquare.isotopicPullbackPartial`, `LatinSquare.isotopicPullbackArray`,
   `LatinSquare.exists_isotopicPullback_bounded_violations`)**: pulling `(P, A)` back to template
   coordinates preserves partial Latinity, row/column/symbol fill bounds, `k`-boundedness, and
   compatibility while reducing template violations per row, column, and symbol to at most `2 * k`.

## Main declarations

- `LatinSquare.arrayViolationCount`, `LatinSquare.arrayRowViolations`,
  `LatinSquare.arrayColViolations`, `LatinSquare.arraySymViolations`: total and line/symbol
  forbidden-entry counts of a Latin square against a list array.
- `LatinSquare.arrayViolationCount_eq_zero_iff`, `LatinSquare.sum_arrayRowViolations`,
  `LatinSquare.sum_arrayColViolations`, `LatinSquare.sum_arraySymViolations`: zero-violation
  equivalence and row, column, and symbol partition identities.
- `LatinSquare.isotopicMap_comp_perm`, `LatinSquare.exists_isotopicMap_violations_le_two_mul`:
  composition law for `isotopicMap` and extremal `2 * k` line/symbol balancing theorem.
- `LatinSquare.isotopicPullbackPartial`, `LatinSquare.isotopicPullbackArray`,
  `LatinSquare.exists_isotopicPullback_bounded_violations`: coordinate pullback and template-aligned
  reduction for restricted completion.
-/

public section

namespace LatinSquare

/-! ### Total, row, column, and symbol violation counts -/

section ViolationCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total number of cells `(r, c) : α × α` at which `L r c ∈ A r c`. -/
@[expose]
def arrayViolationCount (L : LatinSquare α) (A : α → α → Finset α) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun rc : α × α ↦ L rc.1 rc.2 ∈ A rc.1 rc.2)).card

/-- Definitional unfolding of `LatinSquare.arrayViolationCount`. -/
lemma arrayViolationCount_def (L : LatinSquare α) (A : α → α → Finset α) :
    L.arrayViolationCount A =
      ((Finset.univ ×ˢ Finset.univ).filter (fun rc : α × α ↦ L rc.1 rc.2 ∈ A rc.1 rc.2)).card :=
  rfl

/-- Number of columns `c : α` in row `r` at which `L r c ∈ A r c`. -/
@[expose]
def arrayRowViolations (L : LatinSquare α) (A : α → α → Finset α) (r : α) : ℕ :=
  (Finset.univ.filter (fun c ↦ L r c ∈ A r c)).card

/-- Definitional unfolding of `LatinSquare.arrayRowViolations`. -/
lemma arrayRowViolations_def (L : LatinSquare α) (A : α → α → Finset α) (r : α) :
    L.arrayRowViolations A r = (Finset.univ.filter (fun c ↦ L r c ∈ A r c)).card := rfl

/-- Number of rows `r : α` in column `c` at which `L r c ∈ A r c`. -/
@[expose]
def arrayColViolations (L : LatinSquare α) (A : α → α → Finset α) (c : α) : ℕ :=
  (Finset.univ.filter (fun r ↦ L r c ∈ A r c)).card

/-- Definitional unfolding of `LatinSquare.arrayColViolations`. -/
lemma arrayColViolations_def (L : LatinSquare α) (A : α → α → Finset α) (c : α) :
    L.arrayColViolations A c = (Finset.univ.filter (fun r ↦ L r c ∈ A r c)).card := rfl

/-- Number of cells `(r, c) : α × α` carrying symbol `s` at which `s ∈ A r c`. -/
@[expose]
def arraySymViolations (L : LatinSquare α) (A : α → α → Finset α) (s : α) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun rc : α × α ↦ L rc.1 rc.2 = s ∧ s ∈ A rc.1 rc.2)).card

/-- Definitional unfolding of `LatinSquare.arraySymViolations`. -/
lemma arraySymViolations_def (L : LatinSquare α) (A : α → α → Finset α) (s : α) :
    L.arraySymViolations A s =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun rc : α × α ↦ L rc.1 rc.2 = s ∧ s ∈ A rc.1 rc.2)).card :=
  rfl

/-- A Latin square `L` has zero total violations against `A` if and only if `L.AvoidsArray A`. -/
theorem arrayViolationCount_eq_zero_iff {L : LatinSquare α} {A : α → α → Finset α} :
    L.arrayViolationCount A = 0 ↔ L.AvoidsArray A := by
  rw [arrayViolationCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, avoidsArray_iff]
  refine ⟨fun h r c ↦ @h (r, c) (Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ c⟩),
    fun h rc _ ↦ h rc.1 rc.2⟩

/-- Using left division `L.ldiv`, `L.arraySymViolations A s` counts rows `r` with
`s ∈ A r (L.ldiv r s)`. -/
theorem arraySymViolations_eq_card_filter_ldiv (L : LatinSquare α) (A : α → α → Finset α)
    (s : α) :
    L.arraySymViolations A s = (Finset.univ.filter (fun r ↦ s ∈ A r (L.ldiv r s))).card := by
  rw [arraySymViolations_def]
  refine Finset.card_bij (fun rc _ ↦ rc.1)
    (fun rc hrc ↦ ?_)
    (fun rc₁ h₁ rc₂ h₂ hr ↦ ?_)
    (fun r hr ↦ ⟨(r, L.ldiv r s), ?_, rfl⟩)
  · rcases (Finset.mem_filter.mp hrc).2 with ⟨heq, hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.ldiv_eq_iff.mpr heq ▸ hm⟩
  · rcases rc₁ with ⟨r₁, c₁⟩
    rcases rc₂ with ⟨r₂, c₂⟩
    dsimp only at hr
    subst hr
    have hc₁ := L.ldiv_eq_iff.mpr (Finset.mem_filter.mp h₁).2.1
    have hc₂ := L.ldiv_eq_iff.mpr (Finset.mem_filter.mp h₂).2.1
    exact Prod.ext rfl (hc₁.symm.trans hc₂)
  · have hm := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, L.apply_ldiv r s, hm⟩

/-- Summing `L.arrayRowViolations A r` over all rows `r : α` recovers `L.arrayViolationCount A`. -/
theorem sum_arrayRowViolations (L : LatinSquare α) (A : α → α → Finset α) :
    ∑ r : α, L.arrayRowViolations A r = L.arrayViolationCount A := by
  simp only [arrayRowViolations_def, arrayViolationCount_def, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]

/-- Summing `L.arrayColViolations A c` over all columns `c : α` recovers
`L.arrayViolationCount A`. -/
theorem sum_arrayColViolations (L : LatinSquare α) (A : α → α → Finset α) :
    ∑ c : α, L.arrayColViolations A c = L.arrayViolationCount A := by
  simp only [arrayColViolations_def, arrayViolationCount_def, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product_right]

/-- Summing `L.arraySymViolations A s` over all symbols `s : α` recovers
`L.arrayViolationCount A`. -/
theorem sum_arraySymViolations (L : LatinSquare α) (A : α → α → Finset α) :
    ∑ s : α, L.arraySymViolations A s = L.arrayViolationCount A := by
  simp only [arraySymViolations_def, arrayViolationCount_def, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rc _ ↦ ?_
  by_cases hm : L rc.1 rc.2 ∈ A rc.1 rc.2
  · have hcongr : ∀ s : α,
        (if L rc.1 rc.2 = s ∧ s ∈ A rc.1 rc.2 then (1 : ℕ) else 0) =
          if L rc.1 rc.2 = s then 1 else 0 := fun s ↦ by
      by_cases hs : L rc.1 rc.2 = s
      · subst hs; simp [hm]
      · simp [hs]
    simp_rw [hcongr]
    simp [hm]
  · have hno : ∀ s : α, ¬ (L rc.1 rc.2 = s ∧ s ∈ A rc.1 rc.2) := by
      rintro s ⟨rfl, hs⟩; exact hm hs
    simp [hm, hno]

end ViolationCounts

/-! ### Extremal transposition averaging over isotopisms -/

section ExtremalBalance

/-- Iterated `isotopicMap` composes componentwise via group multiplication in `Equiv.Perm α`. -/
theorem isotopicMap_comp_perm {α : Type*} (L : LatinSquare α)
    (σR σC σS τR τC τS : Equiv.Perm α) :
    (L.isotopicMap σR σC σS).isotopicMap τR τC τS =
      L.isotopicMap (τR * σR) (τC * σC) (τS * σS) :=
  ext fun _ _ ↦ rfl

private lemma sum_card_filter_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    ∑ a : α, (Finset.univ.filter (fun b ↦ p a b)).card =
      ∑ b : β, (Finset.univ.filter (fun a ↦ p a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun a ↦ p (e a))).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

private lemma two_point_le_of_sum_le {α : Type*} [Fintype α]
    (f g : α → ℕ) {x₀ x₁ : α} (hne : x₁ ≠ x₀)
    (hfg : ∀ x : α, x ≠ x₀ → x ≠ x₁ → g x = f x)
    (hsum : ∑ x : α, f x ≤ ∑ x : α, g x) :
    f x₀ + f x₁ ≤ g x₀ + g x₁ := by
  classical
  have hmem₀ : x₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ x₀
  have hmem₁ : x₁ ∈ (Finset.univ : Finset α).erase x₀ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x₁⟩
  rw [← Finset.add_sum_erase _ _ hmem₀, ← Finset.add_sum_erase _ _ hmem₁] at hsum
  rw [← Finset.add_sum_erase _ _ hmem₀, ← Finset.add_sum_erase _ _ hmem₁] at hsum
  have hrest : ∑ x ∈ ((Finset.univ : Finset α).erase x₀).erase x₁, g x =
      ∑ x ∈ ((Finset.univ : Finset α).erase x₀).erase x₁, f x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx₁ : x ≠ x₁ := (Finset.mem_erase.mp hx).1
    have hx₀ : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact hfg x hx₀ hx₁
  rw [hrest] at hsum
  omega

private lemma rowViolations_le_of_row_minimal {α : Type*} [Fintype α] [DecidableEq α]
    {M : LatinSquare α} {k : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray k A)
    (hmin : ∀ τ : Equiv.Perm α,
      M.arrayViolationCount A ≤ (M.isotopicMap τ 1 1).arrayViolationCount A)
    (r₀ : α) : M.arrayRowViolations A r₀ ≤ 2 * k := by
  have hpair : ∀ r₁ : α,
      M.arrayRowViolations A r₀ + M.arrayRowViolations A r₁ ≤
        (Finset.univ.filter (fun c ↦ M r₁ c ∈ A r₀ c)).card +
          (Finset.univ.filter (fun c ↦ M r₀ c ∈ A r₁ c)).card := fun r₁ ↦ by
    by_cases hne : r₁ = r₀
    · subst hne; rfl
    · let τ := Equiv.swap r₀ r₁
      let M' := M.isotopicMap τ 1 1
      have hM' : ∀ r c, M' r c = M (Equiv.swap r₀ r₁ r) c := fun r c ↦ by
        simp [M', τ, Equiv.symm_swap, Equiv.Perm.one_def]
      have hsum : ∑ r, M.arrayRowViolations A r ≤ ∑ r, M'.arrayRowViolations A r := by
        rw [sum_arrayRowViolations, sum_arrayRowViolations]
        exact hmin τ
      have htwo := two_point_le_of_sum_le (M.arrayRowViolations A) (M'.arrayRowViolations A) hne
        (fun r hr₀ hr₁ ↦ by
          simp only [arrayRowViolations_def, hM', Equiv.swap_apply_of_ne_of_ne hr₀ hr₁])
        hsum
      have hg₀ : M'.arrayRowViolations A r₀ =
          (Finset.univ.filter (fun c ↦ M r₁ c ∈ A r₀ c)).card := by
        simp [arrayRowViolations_def, hM']
      have hg₁ : M'.arrayRowViolations A r₁ =
          (Finset.univ.filter (fun c ↦ M r₀ c ∈ A r₁ c)).card := by
        simp [arrayRowViolations_def, hM']
      omega
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun r₁ _ ↦ hpair r₁
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_add_distrib, sum_card_filter_comm (fun r₁ c ↦ M r₁ c ∈ A r₀ c),
    sum_card_filter_comm (fun r₁ c ↦ M r₀ c ∈ A r₁ c)] at hsum_all
  have hterm₁ : ∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₁ c ∈ A r₀ c)).card ≤
      Fintype.card α * k := by
    calc ∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₁ c ∈ A r₀ c)).card
        = ∑ c : α, (A r₀ c).card := Finset.sum_congr rfl fun c _ ↦
          (card_filter_equiv (M.colEquiv c) (fun s ↦ s ∈ A r₀ c)).trans (by simp)
      _ ≤ ∑ _c : α, k := Finset.sum_le_sum fun c _ ↦ hA.1 r₀ c
      _ = Fintype.card α * k := by simp
  have hterm₂ : ∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₀ c ∈ A r₁ c)).card ≤
      Fintype.card α * k := by
    calc ∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₀ c ∈ A r₁ c)).card
        = ∑ c : α, arrayColSymCount A c (M r₀ c) := rfl
      _ ≤ ∑ _c : α, k := Finset.sum_le_sum fun c _ ↦ hA.2.2 c (M r₀ c)
      _ = Fintype.card α * k := by simp
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨r₀⟩
  have hmul : Fintype.card α * M.arrayRowViolations A r₀ ≤ Fintype.card α * (2 * k) := by
    calc Fintype.card α * M.arrayRowViolations A r₀
        ≤ Fintype.card α * M.arrayRowViolations A r₀ + ∑ r₁ : α, M.arrayRowViolations A r₁ :=
          Nat.le_add_right _ _
      _ ≤ (∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₁ c ∈ A r₀ c)).card) +
            ∑ c : α, (Finset.univ.filter (fun r₁ ↦ M r₀ c ∈ A r₁ c)).card := hsum_all
      _ ≤ Fintype.card α * k + Fintype.card α * k := add_le_add hterm₁ hterm₂
      _ = Fintype.card α * (2 * k) := by rw [← mul_add, ← two_mul]
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma colViolations_le_of_col_minimal {α : Type*} [Fintype α] [DecidableEq α]
    {M : LatinSquare α} {k : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray k A)
    (hmin : ∀ τ : Equiv.Perm α,
      M.arrayViolationCount A ≤ (M.isotopicMap 1 τ 1).arrayViolationCount A)
    (c₀ : α) : M.arrayColViolations A c₀ ≤ 2 * k := by
  have hpair : ∀ c₁ : α,
      M.arrayColViolations A c₀ + M.arrayColViolations A c₁ ≤
        (Finset.univ.filter (fun r ↦ M r c₁ ∈ A r c₀)).card +
          (Finset.univ.filter (fun r ↦ M r c₀ ∈ A r c₁)).card := fun c₁ ↦ by
    by_cases hne : c₁ = c₀
    · subst hne; rfl
    · let τ := Equiv.swap c₀ c₁
      let M' := M.isotopicMap 1 τ 1
      have hM' : ∀ r c, M' r c = M r (Equiv.swap c₀ c₁ c) := fun r c ↦ by
        simp [M', τ, Equiv.symm_swap, Equiv.Perm.one_def]
      have hsum : ∑ c, M.arrayColViolations A c ≤ ∑ c, M'.arrayColViolations A c := by
        rw [sum_arrayColViolations, sum_arrayColViolations]
        exact hmin τ
      have htwo := two_point_le_of_sum_le (M.arrayColViolations A) (M'.arrayColViolations A) hne
        (fun c hc₀ hc₁ ↦ by
          simp only [arrayColViolations_def, hM', Equiv.swap_apply_of_ne_of_ne hc₀ hc₁])
        hsum
      have hg₀ : M'.arrayColViolations A c₀ =
          (Finset.univ.filter (fun r ↦ M r c₁ ∈ A r c₀)).card := by
        simp [arrayColViolations_def, hM']
      have hg₁ : M'.arrayColViolations A c₁ =
          (Finset.univ.filter (fun r ↦ M r c₀ ∈ A r c₁)).card := by
        simp [arrayColViolations_def, hM']
      omega
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun c₁ _ ↦ hpair c₁
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_add_distrib, sum_card_filter_comm (fun c₁ r ↦ M r c₁ ∈ A r c₀),
    sum_card_filter_comm (fun c₁ r ↦ M r c₀ ∈ A r c₁)] at hsum_all
  have hterm₁ : ∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₁ ∈ A r c₀)).card ≤
      Fintype.card α * k := by
    calc ∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₁ ∈ A r c₀)).card
        = ∑ r : α, (A r c₀).card := Finset.sum_congr rfl fun r _ ↦
          (card_filter_equiv (M.rowEquiv r) (fun s ↦ s ∈ A r c₀)).trans (by simp)
      _ ≤ ∑ _r : α, k := Finset.sum_le_sum fun r _ ↦ hA.1 r c₀
      _ = Fintype.card α * k := by simp
  have hterm₂ : ∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₀ ∈ A r c₁)).card ≤
      Fintype.card α * k := by
    calc ∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₀ ∈ A r c₁)).card
        = ∑ r : α, arrayRowSymCount A r (M r c₀) := rfl
      _ ≤ ∑ _r : α, k := Finset.sum_le_sum fun r _ ↦ hA.2.1 r (M r c₀)
      _ = Fintype.card α * k := by simp
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨c₀⟩
  have hmul : Fintype.card α * M.arrayColViolations A c₀ ≤ Fintype.card α * (2 * k) := by
    calc Fintype.card α * M.arrayColViolations A c₀
        ≤ Fintype.card α * M.arrayColViolations A c₀ + ∑ c₁ : α, M.arrayColViolations A c₁ :=
          Nat.le_add_right _ _
      _ ≤ (∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₁ ∈ A r c₀)).card) +
            ∑ r : α, (Finset.univ.filter (fun c₁ ↦ M r c₀ ∈ A r c₁)).card := hsum_all
      _ ≤ Fintype.card α * k + Fintype.card α * k := add_le_add hterm₁ hterm₂
      _ = Fintype.card α * (2 * k) := by rw [← mul_add, ← two_mul]
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma symViolations_le_of_sym_minimal {α : Type*} [Fintype α] [DecidableEq α]
    {M : LatinSquare α} {k : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray k A)
    (hmin : ∀ τ : Equiv.Perm α,
      M.arrayViolationCount A ≤ (M.isotopicMap 1 1 τ).arrayViolationCount A)
    (s₀ : α) : M.arraySymViolations A s₀ ≤ 2 * k := by
  have hpair : ∀ s₁ : α,
      M.arraySymViolations A s₀ + M.arraySymViolations A s₁ ≤
        (Finset.univ.filter (fun r ↦ s₀ ∈ A r (M.ldiv r s₁))).card +
          (Finset.univ.filter (fun r ↦ s₁ ∈ A r (M.ldiv r s₀))).card := fun s₁ ↦ by
    by_cases hne : s₁ = s₀
    · subst hne
      rw [arraySymViolations_eq_card_filter_ldiv]
    · let τ := Equiv.swap s₀ s₁
      let M' := M.isotopicMap 1 1 τ
      have hldiv : ∀ r s, M'.ldiv r s = M.ldiv r (Equiv.swap s₀ s₁ s) := fun r s ↦ by
        rw [ldiv_eq_iff, isotopicMap_apply]
        simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, τ]
        rw [← (Equiv.swap s₀ s₁).eq_symm_apply, Equiv.symm_swap]
        exact M.apply_ldiv r _
      have hsum : ∑ s, M.arraySymViolations A s ≤ ∑ s, M'.arraySymViolations A s := by
        rw [sum_arraySymViolations, sum_arraySymViolations]
        exact hmin τ
      have htwo := two_point_le_of_sum_le (M.arraySymViolations A) (M'.arraySymViolations A) hne
        (fun s hs₀ hs₁ ↦ by
          rw [arraySymViolations_eq_card_filter_ldiv, arraySymViolations_eq_card_filter_ldiv]
          simp only [hldiv, Equiv.swap_apply_of_ne_of_ne hs₀ hs₁])
        hsum
      have hg₀ : M'.arraySymViolations A s₀ =
          (Finset.univ.filter (fun r ↦ s₀ ∈ A r (M.ldiv r s₁))).card := by
        rw [arraySymViolations_eq_card_filter_ldiv]
        simp [hldiv]
      have hg₁ : M'.arraySymViolations A s₁ =
          (Finset.univ.filter (fun r ↦ s₁ ∈ A r (M.ldiv r s₀))).card := by
        rw [arraySymViolations_eq_card_filter_ldiv]
        simp [hldiv]
      omega
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun s₁ _ ↦ hpair s₁
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_add_distrib, sum_card_filter_comm (fun s₁ r ↦ s₀ ∈ A r (M.ldiv r s₁)),
    sum_card_filter_comm (fun s₁ r ↦ s₁ ∈ A r (M.ldiv r s₀))] at hsum_all
  have hterm₁ : ∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₀ ∈ A r (M.ldiv r s₁))).card ≤
      Fintype.card α * k := by
    calc ∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₀ ∈ A r (M.ldiv r s₁))).card
        = ∑ r : α, arrayRowSymCount A r s₀ := Finset.sum_congr rfl fun r _ ↦
          card_filter_equiv (M.rowEquiv r).symm (fun c ↦ s₀ ∈ A r c)
      _ ≤ ∑ _r : α, k := Finset.sum_le_sum fun r _ ↦ hA.2.1 r s₀
      _ = Fintype.card α * k := by simp
  have hterm₂ : ∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₁ ∈ A r (M.ldiv r s₀))).card ≤
      Fintype.card α * k := by
    calc ∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₁ ∈ A r (M.ldiv r s₀))).card
        = ∑ r : α, (A r (M.ldiv r s₀)).card := Finset.sum_congr rfl fun r _ ↦ by simp
      _ ≤ ∑ _r : α, k := Finset.sum_le_sum fun r _ ↦ hA.1 r (M.ldiv r s₀)
      _ = Fintype.card α * k := by simp
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hmul : Fintype.card α * M.arraySymViolations A s₀ ≤ Fintype.card α * (2 * k) := by
    calc Fintype.card α * M.arraySymViolations A s₀
        ≤ Fintype.card α * M.arraySymViolations A s₀ + ∑ s₁ : α, M.arraySymViolations A s₁ :=
          Nat.le_add_right _ _
      _ ≤ (∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₀ ∈ A r (M.ldiv r s₁))).card) +
            ∑ r : α, (Finset.univ.filter (fun s₁ ↦ s₁ ∈ A r (M.ldiv r s₀))).card := hsum_all
      _ ≤ Fintype.card α * k + Fintype.card α * k := add_le_add hterm₁ hterm₂
      _ = Fintype.card α * (2 * k) := by rw [← mul_add, ← two_mul]
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Extremal Isotopism Violation Balancing**: for any Latin square `L` on a finite carrier `α`
and any `k`-bounded forbidden-symbol array `A`, there exist permutations `σR σC σS : Equiv.Perm α`
such that `L.isotopicMap σR σC σS` has at most `2 * k` violations in every row, column, and
symbol. -/
theorem exists_isotopicMap_violations_le_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {k : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray k A) :
    ∃ σR σC σS : Equiv.Perm α,
      (∀ r : α, (L.isotopicMap σR σC σS).arrayRowViolations A r ≤ 2 * k) ∧
      (∀ c : α, (L.isotopicMap σR σC σS).arrayColViolations A c ≤ 2 * k) ∧
      ∀ s : α, (L.isotopicMap σR σC σS).arraySymViolations A s ≤ 2 * k := by
  let U : Finset (Equiv.Perm α × Equiv.Perm α × Equiv.Perm α) := Finset.univ
  have hUne : U.Nonempty := ⟨(1, 1, 1), Finset.mem_univ _⟩
  obtain ⟨⟨σR, σC, σS⟩, _, hmin⟩ :=
    Finset.exists_min_image U
      (fun p ↦ (L.isotopicMap p.1 p.2.1 p.2.2).arrayViolationCount A) hUne
  have hmin_all : ∀ τR τC τS : Equiv.Perm α,
      (L.isotopicMap σR σC σS).arrayViolationCount A ≤
        ((L.isotopicMap σR σC σS).isotopicMap τR τC τS).arrayViolationCount A :=
    fun τR τC τS ↦ by
      rw [isotopicMap_comp_perm]
      exact hmin (τR * σR, τC * σC, τS * σS) (Finset.mem_univ _)
  exact ⟨σR, σC, σS,
    rowViolations_le_of_row_minimal hA (fun τ ↦ hmin_all τ 1 1),
    colViolations_le_of_col_minimal hA (fun τ ↦ hmin_all 1 τ 1),
    symViolations_le_of_sym_minimal hA (fun τ ↦ hmin_all 1 1 τ)⟩

end ExtremalBalance

/-! ### Isotopic pullback reduction to template coordinates -/

section IsotopicPullback

/-- Pull back a partial array `P` along `(σR, σC, σS)` to template coordinates, sending `(r, c)` to
`(P (σR r) (σC c)).map σS.symm`. -/
@[expose]
def isotopicPullbackPartial {α : Type*} (σR σC σS : Equiv.Perm α)
    (P : α → α → Option α) : α → α → Option α :=
  fun r c ↦ (P (σR r) (σC c)).map σS.symm

/-- Definitional unfolding of `LatinSquare.isotopicPullbackPartial`. -/
lemma isotopicPullbackPartial_def {α : Type*} (σR σC σS : Equiv.Perm α)
    (P : α → α → Option α) :
    isotopicPullbackPartial σR σC σS P = fun r c ↦ (P (σR r) (σC c)).map σS.symm := rfl

@[simp, grind =]
lemma isotopicPullbackPartial_apply {α : Type*} (σR σC σS : Equiv.Perm α)
    (P : α → α → Option α) (r c : α) :
    isotopicPullbackPartial σR σC σS P r c = (P (σR r) (σC c)).map σS.symm := rfl

/-- Pull back a forbidden-symbol list array `A` along `(σR, σC, σS)` to template coordinates,
sending `(r, c)` to `(A (σR r) (σC c)).map σS.symm.toEmbedding`. -/
@[expose]
def isotopicPullbackArray {α : Type*} (σR σC σS : Equiv.Perm α)
    (A : α → α → Finset α) : α → α → Finset α :=
  fun r c ↦ (A (σR r) (σC c)).map σS.symm.toEmbedding

/-- Definitional unfolding of `LatinSquare.isotopicPullbackArray`. -/
lemma isotopicPullbackArray_def {α : Type*} (σR σC σS : Equiv.Perm α)
    (A : α → α → Finset α) :
    isotopicPullbackArray σR σC σS A =
      fun r c ↦ (A (σR r) (σC c)).map σS.symm.toEmbedding := rfl

@[simp, grind =]
lemma isotopicPullbackArray_apply {α : Type*} (σR σC σS : Equiv.Perm α)
    (A : α → α → Finset α) (r c : α) :
    isotopicPullbackArray σR σC σS A r c =
      (A (σR r) (σC c)).map σS.symm.toEmbedding := rfl

/-- A symbol `s` belongs to `isotopicPullbackArray σR σC σS A r c` iff `σS s ∈ A (σR r) (σC c)`. -/
theorem mem_isotopicPullbackArray_iff {α : Type*} (σR σC σS : Equiv.Perm α)
    (A : α → α → Finset α) (r c s : α) :
    s ∈ isotopicPullbackArray σR σC σS A r c ↔ σS s ∈ A (σR r) (σC c) := by
  rw [isotopicPullbackArray_apply, Finset.mem_map_equiv, Equiv.symm_symm]

/-- Pulling back a partial Latin square along `(σR, σC, σS)` preserves `IsPartialLatinSquare`. -/
theorem isPartialLatinSquare_isotopicPullbackPartial {α : Type*} (σR σC σS : Equiv.Perm α)
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsPartialLatinSquare (isotopicPullbackPartial σR σC σS P) := by
  rw [isPartialLatinSquare_iff] at hP ⊢
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := σS.symm.injective heq
    exact σC.injective (hP.1 (σR r) (σC c₁) (σC c₂) s₂ hs₁ hs₂)
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := σS.symm.injective heq
    exact σR.injective (hP.2 (σC c) (σR r₁) (σR r₂) s₂ hs₁ hs₂)

/-- Row fill count of `isotopicPullbackPartial σR σC σS P` at `r` equals
`rowFilledCount P (σR r)`. -/
theorem rowFilledCount_isotopicPullbackPartial {α : Type*} [Fintype α]
    (σR σC σS : Equiv.Perm α) (P : α → α → Option α) (r : α) :
    rowFilledCount (isotopicPullbackPartial σR σC σS P) r = rowFilledCount P (σR r) := by
  rw [rowFilledCount_def, rowFilledCount_def]
  refine Finset.card_bij (fun c _ ↦ σC c)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ σC.injective h)
    (fun c' hc' ↦ ⟨σC.symm c', ?_, σC.apply_symm_apply c'⟩)
  · rw [mem_filledColsInRow_iff] at hc ⊢
    exact fun hn ↦ hc (by simp [hn])
  · rw [mem_filledColsInRow_iff] at hc' ⊢
    simpa using hc'

/-- Column fill count of `isotopicPullbackPartial σR σC σS P` at `c` equals
`colFilledCount P (σC c)`. -/
theorem colFilledCount_isotopicPullbackPartial {α : Type*} [Fintype α]
    (σR σC σS : Equiv.Perm α) (P : α → α → Option α) (c : α) :
    colFilledCount (isotopicPullbackPartial σR σC σS P) c = colFilledCount P (σC c) := by
  rw [colFilledCount_def, colFilledCount_def]
  refine Finset.card_bij (fun r _ ↦ σR r)
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ σR.injective h)
    (fun r' hr' ↦ ⟨σR.symm r', ?_, σR.apply_symm_apply r'⟩)
  · rw [mem_filledRowsInCol_iff] at hr ⊢
    exact fun hn ↦ hr (by simp [hn])
  · rw [mem_filledRowsInCol_iff] at hr' ⊢
    simpa using hr'

/-- Symbol fill count of `isotopicPullbackPartial σR σC σS P` at `s` equals
`symFilledCount P (σS s)`. -/
theorem symFilledCount_isotopicPullbackPartial {α : Type*} [Fintype α] [DecidableEq α]
    (σR σC σS : Equiv.Perm α) (P : α → α → Option α) (s : α) :
    symFilledCount (isotopicPullbackPartial σR σC σS P) s = symFilledCount P (σS s) := by
  rw [symFilledCount_def, symFilledCount_def]
  refine Finset.card_bij (fun rc _ ↦ (σR rc.1, σC rc.2))
    (fun rc hrc ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext (σR.injective (Prod.mk.inj h).1) (σC.injective (Prod.mk.inj h).2))
    (fun ⟨r', c'⟩ hrc' ↦
      ⟨(σR.symm r', σC.symm c'), ?_, Prod.ext (σR.apply_symm_apply r') (σC.apply_symm_apply c')⟩)
  · rcases Option.map_eq_some_iff.mp (Finset.mem_filter.mp hrc).2 with ⟨s₀, hs₀, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs₀⟩
  · have hm := (Finset.mem_filter.mp hrc').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm]⟩

/-- Pulling back a `k`-bounded forbidden-symbol array along `(σR, σC, σS)` preserves
`IsBoundedForbiddenArray k`. -/
theorem isBoundedForbiddenArray_isotopicPullbackArray {α : Type*} [Fintype α] [DecidableEq α]
    (σR σC σS : Equiv.Perm α) {k : ℕ} {A : α → α → Finset α}
    (hA : IsBoundedForbiddenArray k A) :
    IsBoundedForbiddenArray k (isotopicPullbackArray σR σC σS A) := by
  rw [isBoundedForbiddenArray_iff] at hA ⊢
  refine ⟨fun r c ↦ ?_, fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [isotopicPullbackArray_apply, Finset.card_map]
    exact hA.1 (σR r) (σC c)
  · rw [arrayRowSymCount_def]
    have heq := card_filter_equiv σC (fun c' ↦ σS s ∈ A (σR r) c')
    simp only [mem_isotopicPullbackArray_iff]
    exact heq.trans_le (hA.2.1 (σR r) (σS s))
  · rw [arrayColSymCount_def]
    have heq := card_filter_equiv σR (fun r' ↦ σS s ∈ A r' (σC c))
    simp only [mem_isotopicPullbackArray_iff]
    exact heq.trans_le (hA.2.2 (σC c) (σS s))

/-- Pulling back compatible `(P, A)` along `(σR, σC, σS)` preserves `IsCompatiblePartialArray`. -/
theorem isCompatiblePartialArray_isotopicPullback {α : Type*} (σR σC σS : Equiv.Perm α)
    {P : α → α → Option α} {A : α → α → Finset α} (hcomp : IsCompatiblePartialArray P A) :
    IsCompatiblePartialArray (isotopicPullbackPartial σR σC σS P)
      (isotopicPullbackArray σR σC σS A) := by
  rw [isCompatiblePartialArray_iff] at hcomp ⊢
  intro r c s hp hm
  rcases Option.map_eq_some_iff.mp hp with ⟨s', hs', rfl⟩
  rw [mem_isotopicPullbackArray_iff, σS.apply_symm_apply] at hm
  exact hcomp (σR r) (σC c) s' hs' hm

/-- Pushing a completion `L'` of `isotopicPullbackPartial σR σC σS P` forward by `isotopicMap`
extends `P`. -/
theorem partialExtends_isotopicMap_of_isotopicPullback {α : Type*} (σR σC σS : Equiv.Perm α)
    {P : α → α → Option α} {L' : LatinSquare α}
    (hExt : PartialExtends (isotopicPullbackPartial σR σC σS P) L') :
    PartialExtends P (L'.isotopicMap σR σC σS) := by
  rw [partialExtends_iff] at hExt ⊢
  intro r c s hp
  have hp' : isotopicPullbackPartial σR σC σS P (σR.symm r) (σC.symm c) = some (σS.symm s) := by
    simp [hp]
  rw [isotopicMap_apply, hExt (σR.symm r) (σC.symm c) (σS.symm s) hp', σS.apply_symm_apply]

/-- Pushing an avoiding square `L'` of `isotopicPullbackArray σR σC σS A` forward by `isotopicMap`
avoids `A`. -/
theorem avoidsArray_isotopicMap_of_isotopicPullback {α : Type*} (σR σC σS : Equiv.Perm α)
    {A : α → α → Finset α} {L' : LatinSquare α}
    (hAv : L'.AvoidsArray (isotopicPullbackArray σR σC σS A)) :
    (L'.isotopicMap σR σC σS).AvoidsArray A := by
  rw [avoidsArray_iff] at hAv ⊢
  intro r c hm
  apply hAv (σR.symm r) (σC.symm c)
  rw [mem_isotopicPullbackArray_iff, σR.apply_symm_apply, σC.apply_symm_apply]
  exact hm

/-- **Template-Aligned Isotopic Pullback Reduction**: given a template `T : LatinSquare α` and a
`k`-bounded forbidden array `A`, there exist `σR σC σS : Equiv.Perm α` such that `T` itself has at
most `2 * k` violations in every row, column, and symbol against
`isotopicPullbackArray σR σC σS A`. -/
theorem exists_isotopicPullback_bounded_violations {α : Type*} [Fintype α] [DecidableEq α]
    (T : LatinSquare α) {k : ℕ} {A : α → α → Finset α} (hA : IsBoundedForbiddenArray k A) :
    ∃ σR σC σS : Equiv.Perm α,
      (∀ r : α, T.arrayRowViolations (isotopicPullbackArray σR σC σS A) r ≤ 2 * k) ∧
      (∀ c : α, T.arrayColViolations (isotopicPullbackArray σR σC σS A) c ≤ 2 * k) ∧
      ∀ s : α, T.arraySymViolations (isotopicPullbackArray σR σC σS A) s ≤ 2 * k := by
  obtain ⟨σR, σC, σS, hrow, hcol, hsym⟩ := T.exists_isotopicMap_violations_le_two_mul hA
  let A' := isotopicPullbackArray σR σC σS A
  let M := T.isotopicMap σR σC σS
  refine ⟨σR, σC, σS, fun r ↦ ?_, fun c ↦ ?_, fun s ↦ ?_⟩
  · have hflt : Finset.univ.filter (fun c ↦ T r c ∈ A' r c) =
        Finset.univ.filter (fun c ↦ M (σR r) (σC c) ∈ A (σR r) (σC c)) := by
      ext c
      simp [A', M]
    have heq : T.arrayRowViolations A' r = M.arrayRowViolations A (σR r) := by
      rw [arrayRowViolations_def, arrayRowViolations_def, hflt]
      exact card_filter_equiv σC (fun c' ↦ M (σR r) c' ∈ A (σR r) c')
    exact heq.trans_le (hrow (σR r))
  · have hflt : Finset.univ.filter (fun r ↦ T r c ∈ A' r c) =
        Finset.univ.filter (fun r ↦ M (σR r) (σC c) ∈ A (σR r) (σC c)) := by
      ext r
      simp [A', M]
    have heq : T.arrayColViolations A' c = M.arrayColViolations A (σC c) := by
      rw [arrayColViolations_def, arrayColViolations_def, hflt]
      exact card_filter_equiv σR (fun r' ↦ M r' (σC c) ∈ A r' (σC c))
    exact heq.trans_le (hcol (σC c))
  · have hldiv : ∀ r, σC (T.ldiv r s) = M.ldiv (σR r) (σS s) := fun r ↦ by
      symm
      rw [ldiv_eq_iff, isotopicMap_apply, σR.symm_apply_apply, σC.symm_apply_apply,
        T.apply_ldiv]
    have hflt : Finset.univ.filter (fun r ↦ s ∈ A' r (T.ldiv r s)) =
        Finset.univ.filter (fun r ↦ σS s ∈ A (σR r) (M.ldiv (σR r) (σS s))) := by
      ext r
      simp [A', hldiv]
    have heq : T.arraySymViolations A' s = M.arraySymViolations A (σS s) := by
      rw [arraySymViolations_eq_card_filter_ldiv, arraySymViolations_eq_card_filter_ldiv, hflt]
      exact card_filter_equiv σR (fun r' ↦ σS s ∈ A r' (M.ldiv r' (σS s)))
    exact heq.trans_le (hsym (σS s))

end IsotopicPullback

end LatinSquare
