/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Chain.SymmetricChain

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranked Posets, Normalized Matching Property, and Engel's Strong Sperner Theorem

This module develops finite ranked and graded posets, Whitney numbers, upper shadows, the
normalized matching property (NMP), and Engel's theorem that every normal poset satisfies the
Lubell–Yamamoto–Meshalkin (LYM) inequality and the Strong Sperner Property, all proved under
standard Lean axioms.

## Main definitions

* `Order.IsRankFunction`: a function `ρ : α → ℕ` increasing by `1` across every covering relation.
* `Order.IsGradedRank`: a rank function on a nonempty poset whose minimal elements share a common
  rank and whose maximal elements share a common rank.
* `Order.posetMinRank`, `Order.posetMaxRank`: minimum and maximum ranks attained on a finite poset
  (totalized to `0` on empty types).
* `Order.whitneyNumber`: the `i`-th Whitney number `#(rankLayer ρ i)`.
* `Order.upperShadow`: the upper shadow `∇(A)` of elements covering some element of `A`.
* `Order.sumTopWhitney`: the sum of the `ℓ` largest Whitney numbers of `(α, ρ)`.
* `Order.IsNormalPoset`: a graded poset satisfying the normalized matching property
  `|A| / W_i ≤ |∇(A)| / W_{i + 1}` for all `A ⊆ rankLayer ρ i` and
  `posetMinRank ρ ≤ i < posetMaxRank ρ`.
* `Order.HasSpernerProperty`, `Order.HasStrongSpernerProperty`: the `ℓ`-Sperner property and the
  Strong Sperner Property.

## Main results

* `Order.IsRankFunction.lt_of_lt`, `Order.IsRankFunction.le_of_le`,
  `Order.IsRankFunction.exists_between_rank_eq`: strict monotonicity and intermediate-rank
  attainment for rank functions on finite posets.
* `Order.IsGradedRank.posetMinRank_le`, `Order.IsGradedRank.le_posetMaxRank`,
  `Order.IsGradedRank.image_rank_eq_Icc`, `Order.IsGradedRank.whitneyNumber_pos`: full rank
  interval coverage and strict positivity of Whitney numbers in graded posets.
* `Order.isNormalPoset_iff_mul`: multiplicative characterization of normality.
* `Order.lym_of_normalized_matching`, `Order.IsNormalPoset.sum_card_filter_rank_div_le_one`:
  the rank-normalized LYM inequality from NMP via inductive upper-shadow propagation.
* `Order.IsNormalPoset.card_le_sumTopWhitney_of_isChainFree`,
  `Order.IsNormalPoset.hasSpernerProperty`, `Order.IsNormalPoset.hasStrongSpernerProperty`:
  Engel's Strong Sperner Theorem combining LYM with Mirsky's minimal-element peeling.
* `Order.isNormalPoset_boolCube_fin_three`, `Order.exists_isGradedRank_not_isNormalPoset`:
  non-vacuity and separation witnesses for normality.

## References

* K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and Its Applications 65, Cambridge
  University Press, Cambridge, 1997, ISBN 978-0-521-45206-9.
* J. R. Griggs, *On chains and Sperner k-families in ranked posets*, Journal of Combinatorial
  Theory, Series A 28 (1980), 156–168, doi:10.1016/0097-3165(80)90082-5.
* L. Mirsky, *A dual of Dilworth's decomposition theorem*, American Mathematical Monthly 78
  (1971), 876–877, doi:10.1080/00029890.1971.11992886.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
-/

public section

open scoped Finset FinsetFamily

namespace Order

/-! ### Rank functions, graded posets, Whitney numbers, and upper shadows -/

section RankDefs

variable {α : Type*}

/-- A function `ρ : α → ℕ` is a rank function on a partial order `α` if every covering pair
`x ⋖ y` increases rank by exactly `1`. -/
@[expose] def IsRankFunction [PartialOrder α] (ρ : α → ℕ) : Prop :=
  ∀ ⦃x y : α⦄, x ⋖ y → ρ y = ρ x + 1

/-- Definitional unfolding of `Order.IsRankFunction`. -/
theorem isRankFunction_def [PartialOrder α] (ρ : α → ℕ) :
    IsRankFunction ρ = ∀ ⦃x y : α⦄, x ⋖ y → ρ y = ρ x + 1 := rfl

/-- Characterization of `Order.IsRankFunction`. -/
@[simp, grind =]
theorem isRankFunction_iff [PartialOrder α] {ρ : α → ℕ} :
    IsRankFunction ρ ↔ ∀ ⦃x y : α⦄, x ⋖ y → ρ y = ρ x + 1 := Iff.rfl

/-- A function `ρ : α → ℕ` is a graded rank function on a finite partial order `α` if `α` is
nonempty, `ρ` increases by `1` across covers, all minimal elements share the same rank, and all
maximal elements share the same rank. -/
@[expose] def IsGradedRank [PartialOrder α] (ρ : α → ℕ) : Prop :=
  Nonempty α ∧ IsRankFunction ρ ∧
    (∀ x y : α, IsMin x → IsMin y → ρ x = ρ y) ∧
    (∀ x y : α, IsMax x → IsMax y → ρ x = ρ y)

/-- Definitional unfolding of `Order.IsGradedRank`. -/
theorem isGradedRank_def [PartialOrder α] (ρ : α → ℕ) :
    IsGradedRank ρ = (Nonempty α ∧ IsRankFunction ρ ∧
      (∀ x y : α, IsMin x → IsMin y → ρ x = ρ y) ∧
      (∀ x y : α, IsMax x → IsMax y → ρ x = ρ y)) := rfl

/-- Characterization of `Order.IsGradedRank`. -/
@[simp, grind =]
theorem isGradedRank_iff [PartialOrder α] {ρ : α → ℕ} :
    IsGradedRank ρ ↔ Nonempty α ∧ IsRankFunction ρ ∧
      (∀ x y : α, IsMin x → IsMin y → ρ x = ρ y) ∧
      (∀ x y : α, IsMax x → IsMax y → ρ x = ρ y) := Iff.rfl

/-- Minimum rank attained by `ρ : α → ℕ` on a finite type `α` (`0` if `α` is empty). -/
@[expose] def posetMinRank [Fintype α] (ρ : α → ℕ) : ℕ :=
  if h : (Finset.univ.image ρ).Nonempty then (Finset.univ.image ρ).min' h else 0

/-- Definitional unfolding of `Order.posetMinRank`. -/
theorem posetMinRank_def [Fintype α] (ρ : α → ℕ) :
    posetMinRank ρ =
      if h : (Finset.univ.image ρ).Nonempty then (Finset.univ.image ρ).min' h else 0 := rfl

/-- Maximum rank attained by `ρ : α → ℕ` on a finite type `α` (`0` if `α` is empty). -/
@[expose] def posetMaxRank [Fintype α] (ρ : α → ℕ) : ℕ :=
  if h : (Finset.univ.image ρ).Nonempty then (Finset.univ.image ρ).max' h else 0

/-- Definitional unfolding of `Order.posetMaxRank`. -/
theorem posetMaxRank_def [Fintype α] (ρ : α → ℕ) :
    posetMaxRank ρ =
      if h : (Finset.univ.image ρ).Nonempty then (Finset.univ.image ρ).max' h else 0 := rfl

/-- The `i`-th Whitney number `W_i` of `(α, ρ)`: cardinality of `rankLayer ρ i`. -/
@[expose] def whitneyNumber [Fintype α] (ρ : α → ℕ) (i : ℕ) : ℕ := #(rankLayer ρ i)

/-- Definitional unfolding of `Order.whitneyNumber`. -/
theorem whitneyNumber_def [Fintype α] (ρ : α → ℕ) (i : ℕ) :
    whitneyNumber ρ i = #(rankLayer ρ i) := rfl

/-- Upper shadow `∇(A)` of a finite subset `A : Finset α`: all elements `y` covering some
`x ∈ A`. -/
@[expose] noncomputable def upperShadow [PartialOrder α] [Fintype α] (A : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun y ↦ ∃ x ∈ A, x ⋖ y

/-- Definitional unfolding of `Order.upperShadow`. -/
theorem upperShadow_def [PartialOrder α] [Fintype α] (A : Finset α) :
    upperShadow A = by classical exact Finset.univ.filter fun y ↦ ∃ x ∈ A, x ⋖ y := rfl

/-- Membership characterization for `Order.upperShadow`. -/
@[simp, grind =]
theorem mem_upperShadow_iff [PartialOrder α] [Fintype α] {A : Finset α} {y : α} :
    y ∈ upperShadow A ↔ ∃ x ∈ A, x ⋖ y := by
  classical
  rw [upperShadow_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

/-- Sum of the `ℓ` largest Whitney numbers of `(α, ρ)`. -/
@[expose] def sumTopWhitney [Fintype α] (ρ : α → ℕ) (ℓ : ℕ) : ℕ :=
  ((Finset.univ.image ρ).powerset.filter fun M ↦ #M ≤ ℓ).sup
    fun M ↦ ∑ i ∈ M, whitneyNumber ρ i

/-- Definitional unfolding of `Order.sumTopWhitney`. -/
theorem sumTopWhitney_def [Fintype α] (ρ : α → ℕ) (ℓ : ℕ) :
    sumTopWhitney ρ ℓ =
      ((Finset.univ.image ρ).powerset.filter fun M ↦ #M ≤ ℓ).sup
        fun M ↦ ∑ i ∈ M, whitneyNumber ρ i := rfl

/-- A graded poset `(α, ρ)` satisfies the normalized matching property (is a normal poset) if
for every rank `i` from `posetMinRank ρ` to `posetMaxRank ρ - 1` and every `A ⊆ rankLayer ρ i`,
`|A| / W_i ≤ |∇(A)| / W_{i+1}`. -/
@[expose] def IsNormalPoset [PartialOrder α] [Fintype α] (ρ : α → ℕ) : Prop :=
  IsGradedRank ρ ∧
    ∀ i, posetMinRank ρ ≤ i → i < posetMaxRank ρ → ∀ A ⊆ rankLayer ρ i,
      (#A : ℝ) / whitneyNumber ρ i ≤ #(upperShadow A) / whitneyNumber ρ (i + 1)

/-- Definitional unfolding of `Order.IsNormalPoset`. -/
theorem isNormalPoset_def [PartialOrder α] [Fintype α] (ρ : α → ℕ) :
    IsNormalPoset ρ = (IsGradedRank ρ ∧
      ∀ i, posetMinRank ρ ≤ i → i < posetMaxRank ρ → ∀ A ⊆ rankLayer ρ i,
        (#A : ℝ) / whitneyNumber ρ i ≤ #(upperShadow A) / whitneyNumber ρ (i + 1)) := rfl

/-- Equivalence characterization of `Order.IsNormalPoset`. -/
@[simp, grind =]
theorem isNormalPoset_iff [PartialOrder α] [Fintype α] {ρ : α → ℕ} :
    IsNormalPoset ρ ↔ IsGradedRank ρ ∧
      ∀ i, posetMinRank ρ ≤ i → i < posetMaxRank ρ → ∀ A ⊆ rankLayer ρ i,
        (#A : ℝ) / whitneyNumber ρ i ≤ #(upperShadow A) / whitneyNumber ρ (i + 1) := Iff.rfl

/-- `(α, ρ)` has the `ℓ`-Sperner property if the maximum cardinality of an `ℓ`-chain-free family
equals `sumTopWhitney ρ ℓ`. -/
@[expose] def HasSpernerProperty [PartialOrder α] [Fintype α] (ρ : α → ℕ) (ℓ : ℕ) : Prop := by
  classical
  exact (Finset.univ.powerset.filter fun S : Finset α ↦ (S : Set α).IsChainFree ℓ).sup
      Finset.card = sumTopWhitney ρ ℓ

/-- Definitional unfolding of `Order.HasSpernerProperty`. -/
theorem hasSpernerProperty_def [PartialOrder α] [Fintype α] (ρ : α → ℕ) (ℓ : ℕ) :
    HasSpernerProperty ρ ℓ = by
      classical
      exact (Finset.univ.powerset.filter fun S : Finset α ↦ (S : Set α).IsChainFree ℓ).sup
        Finset.card = sumTopWhitney ρ ℓ := rfl

/-- `(α, ρ)` has the Strong Sperner Property if it has the `ℓ`-Sperner property for every
`ℓ ≥ 1`. -/
@[expose] def HasStrongSpernerProperty [PartialOrder α] [Fintype α] (ρ : α → ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → HasSpernerProperty ρ ℓ

/-- Definitional unfolding of `Order.HasStrongSpernerProperty`. -/
theorem hasStrongSpernerProperty_def [PartialOrder α] [Fintype α] (ρ : α → ℕ) :
    HasStrongSpernerProperty ρ = ∀ ℓ : ℕ, 1 ≤ ℓ → HasSpernerProperty ρ ℓ := rfl

/-- Characterization of `Order.HasStrongSpernerProperty`. -/
@[simp, grind =]
theorem hasStrongSpernerProperty_iff [PartialOrder α] [Fintype α] {ρ : α → ℕ} :
    HasStrongSpernerProperty ρ ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → HasSpernerProperty ρ ℓ := Iff.rfl

end RankDefs

/-! ### Saturated chain refinement and graded-poset structure -/

section RankMonotonicity

variable {α : Type*} [PartialOrder α] [Finite α]

private lemma exists_covBy_le_of_lt {x y : α} (hxy : x < y) : ∃ m : α, x ⋖ m ∧ m ≤ y := by
  obtain ⟨m, hm⟩ := (Set.toFinite {z : α | x < z ∧ z ≤ y}).exists_minimal ⟨y, hxy, le_rfl⟩
  exact ⟨m, ⟨hm.prop.1, fun c hxc hcm ↦ hm.not_lt ⟨hxc, hcm.le.trans hm.prop.2⟩ hcm⟩, hm.prop.2⟩

/-- On a finite poset, any rank function `ρ` (increasing by `1` on covers) is strictly
monotone. -/
theorem IsRankFunction.lt_of_lt {ρ : α → ℕ} (hρ : IsRankFunction ρ) {x y : α} (hxy : x < y) :
    ρ x < ρ y := by
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    obtain ⟨m, hxm, hmy⟩ := exists_covBy_le_of_lt hxy
    have hρm : ρ m = ρ x + 1 := hρ hxm
    rcases eq_or_lt_of_le hmy with rfl | hlt
    · omega
    · have := ih m hxm.lt hlt
      omega

/-- On a finite poset, any rank function `ρ` is monotone. -/
theorem IsRankFunction.le_of_le {ρ : α → ℕ} (hρ : IsRankFunction ρ) {x y : α} (hxy : x ≤ y) :
    ρ x ≤ ρ y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (hρ.lt_of_lt hlt).le

private lemma rank_mem_image_of_le_aux {ρ : α → ℕ} (hρ : IsRankFunction ρ) :
    ∀ d : ℕ, ∀ x y : α, x ≤ y → ρ y - ρ x = d →
      ∀ r, ρ x ≤ r → r ≤ ρ y → ∃ z : α, x ≤ z ∧ z ≤ y ∧ ρ z = r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x y hxy hd r hrx hry
    rcases eq_or_lt_of_le hrx with rfl | hx_lt
    · exact ⟨x, le_rfl, hxy, rfl⟩
    · have hxy_lt : x < y := lt_of_le_of_ne hxy fun h ↦ by subst h; omega
      obtain ⟨m, hxm, hmy⟩ := exists_covBy_le_of_lt hxy_lt
      have hρm : ρ m = ρ x + 1 := hρ hxm
      have hρmy : ρ m ≤ ρ y := hρ.le_of_le hmy
      obtain ⟨z, hmz, hzy, hzr⟩ := ih (ρ y - ρ m) (by omega) m y hmy rfl r (by omega) hry
      exact ⟨z, hxm.lt.le.trans hmz, hzy, hzr⟩

/-- In a finite poset with rank function `ρ`, every rank between `ρ x` and `ρ y` (`x ≤ y`) is
attained in `[x, y]`. -/
theorem IsRankFunction.exists_between_rank_eq {ρ : α → ℕ} (hρ : IsRankFunction ρ)
    {x y : α} (hxy : x ≤ y) {r : ℕ} (hr₁ : ρ x ≤ r) (hr₂ : r ≤ ρ y) :
    ∃ z : α, x ≤ z ∧ z ≤ y ∧ ρ z = r :=
  rank_mem_image_of_le_aux hρ _ x y hxy rfl r hr₁ hr₂

private lemma exists_isMin_le (x : α) : ∃ m : α, IsMin m ∧ m ≤ x := by
  obtain ⟨m, hm⟩ := (Set.toFinite {w : α | w ≤ x}).exists_minimal ⟨x, le_rfl⟩
  exact ⟨m, fun b hbm ↦ hm.le_of_le (hbm.trans hm.prop) hbm, hm.prop⟩

private lemma exists_le_isMax (x : α) : ∃ M : α, IsMax M ∧ x ≤ M := by
  obtain ⟨M, hxM, hM⟩ := Finite.exists_le_maximal (p := fun _ : α ↦ True) (a := x) trivial
  exact ⟨M, fun b hMb ↦ hM.le_of_ge trivial hMb, hxM⟩

end RankMonotonicity

section GradedRankBounds

variable {α : Type*} [Fintype α]

/-- Lower bound `posetMinRank ρ ≤ ρ x` when `α` is nonempty. -/
theorem posetMinRank_le [Nonempty α] (ρ : α → ℕ) (x : α) : posetMinRank ρ ≤ ρ x := by
  classical
  have hne : (Finset.univ.image ρ).Nonempty := Finset.univ_nonempty.image ρ
  simp only [posetMinRank_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem ρ (Finset.mem_univ x))

/-- Upper bound `ρ x ≤ posetMaxRank ρ` when `α` is nonempty. -/
theorem le_posetMaxRank [Nonempty α] (ρ : α → ℕ) (x : α) : ρ x ≤ posetMaxRank ρ := by
  classical
  have hne : (Finset.univ.image ρ).Nonempty := Finset.univ_nonempty.image ρ
  simp only [posetMaxRank_def, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem ρ (Finset.mem_univ x))

/-- Ordering `posetMinRank ρ ≤ posetMaxRank ρ`. -/
theorem posetMinRank_le_posetMaxRank (ρ : α → ℕ) : posetMinRank ρ ≤ posetMaxRank ρ := by
  by_cases hne : Nonempty α
  · have : Nonempty α := hne
    obtain ⟨x⟩ := hne
    exact (posetMinRank_le ρ x).trans (le_posetMaxRank ρ x)
  · simp [posetMinRank_def, posetMaxRank_def,
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

/-- There exists an element achieving `posetMinRank ρ` when `α` is nonempty. -/
theorem exists_rank_eq_posetMinRank [Nonempty α] (ρ : α → ℕ) :
    ∃ x : α, ρ x = posetMinRank ρ := by
  classical
  have hne : (Finset.univ.image ρ).Nonempty := Finset.univ_nonempty.image ρ
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨x, by simp only [posetMinRank_def, hne, ↓reduceDIte]; exact hx⟩

/-- There exists an element achieving `posetMaxRank ρ` when `α` is nonempty. -/
theorem exists_rank_eq_posetMaxRank [Nonempty α] (ρ : α → ℕ) :
    ∃ x : α, ρ x = posetMaxRank ρ := by
  classical
  have hne : (Finset.univ.image ρ).Nonempty := Finset.univ_nonempty.image ρ
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  exact ⟨x, by simp only [posetMaxRank_def, hne, ↓reduceDIte]; exact hx⟩

end GradedRankBounds

section GradedRankProperties

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- In a graded poset, every minimal element has rank `posetMinRank ρ`. -/
theorem IsGradedRank.rank_eq_posetMinRank_of_isMin {ρ : α → ℕ} (hρ : IsGradedRank ρ)
    {m : α} (hm : IsMin m) : ρ m = posetMinRank ρ := by
  have : Nonempty α := hρ.1
  obtain ⟨x, hx⟩ := exists_rank_eq_posetMinRank ρ
  obtain ⟨m₀, hm₀, hm₀x⟩ := exists_isMin_le x
  have hle : ρ m₀ ≤ ρ x := hρ.2.1.le_of_le hm₀x
  have heq : ρ m = ρ m₀ := hρ.2.2.1 m m₀ hm hm₀
  have hmin : posetMinRank ρ ≤ ρ m := posetMinRank_le ρ m
  omega

/-- In a graded poset, every maximal element has rank `posetMaxRank ρ`. -/
theorem IsGradedRank.rank_eq_posetMaxRank_of_isMax {ρ : α → ℕ} (hρ : IsGradedRank ρ)
    {M : α} (hM : IsMax M) : ρ M = posetMaxRank ρ := by
  have : Nonempty α := hρ.1
  obtain ⟨x, hx⟩ := exists_rank_eq_posetMaxRank ρ
  obtain ⟨M₀, hM₀, hxM₀⟩ := exists_le_isMax x
  have hle : ρ x ≤ ρ M₀ := hρ.2.1.le_of_le hxM₀
  have heq : ρ M = ρ M₀ := hρ.2.2.2 M M₀ hM hM₀
  have hmax : ρ M ≤ posetMaxRank ρ := le_posetMaxRank ρ M
  omega

/-- In a graded poset, every element satisfies `posetMinRank ρ ≤ ρ x`. -/
theorem IsGradedRank.posetMinRank_le {ρ : α → ℕ} (hρ : IsGradedRank ρ) (x : α) :
    posetMinRank ρ ≤ ρ x := by
  have : Nonempty α := hρ.1
  exact Order.posetMinRank_le ρ x

/-- In a graded poset, every element satisfies `ρ x ≤ posetMaxRank ρ`. -/
theorem IsGradedRank.le_posetMaxRank {ρ : α → ℕ} (hρ : IsGradedRank ρ) (x : α) :
    ρ x ≤ posetMaxRank ρ := by
  have : Nonempty α := hρ.1
  exact Order.le_posetMaxRank ρ x

/-- The rank image of a graded poset is the full integer interval
`[posetMinRank ρ, posetMaxRank ρ]`. -/
theorem IsGradedRank.image_rank_eq_Icc {ρ : α → ℕ} (hρ : IsGradedRank ρ) :
    Finset.univ.image ρ = Finset.Icc (posetMinRank ρ) (posetMaxRank ρ) := by
  classical
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨hρ.posetMinRank_le x, hρ.le_posetMaxRank x⟩, fun ⟨hr₁, hr₂⟩ ↦ ?_⟩
  obtain ⟨x₀⟩ := hρ.1
  obtain ⟨m, hm, hmx⟩ := exists_isMin_le x₀
  obtain ⟨M, hM, hxM⟩ := exists_le_isMax x₀
  have hrm : ρ m = posetMinRank ρ := hρ.rank_eq_posetMinRank_of_isMin hm
  have hrM : ρ M = posetMaxRank ρ := hρ.rank_eq_posetMaxRank_of_isMax hM
  obtain ⟨z, _, _, hzr⟩ := hρ.2.1.exists_between_rank_eq (hmx.trans hxM) (hrm ▸ hr₁) (hrM ▸ hr₂)
  exact ⟨z, hzr⟩

/-- In a graded poset, every Whitney number in `[posetMinRank ρ, posetMaxRank ρ]` is strictly
positive. -/
theorem IsGradedRank.whitneyNumber_pos {ρ : α → ℕ} (hρ : IsGradedRank ρ)
    {i : ℕ} (hi₁ : posetMinRank ρ ≤ i) (hi₂ : i ≤ posetMaxRank ρ) :
    0 < whitneyNumber ρ i := by
  rw [whitneyNumber_def, Finset.card_pos]
  have him : i ∈ Finset.univ.image ρ := by
    rw [hρ.image_rank_eq_Icc, Finset.mem_Icc]; exact ⟨hi₁, hi₂⟩
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp him
  exact ⟨x, mem_rankLayer_iff.mpr hx⟩

/-- Multiplicative equivalence characterization of `Order.IsNormalPoset`: under `IsGradedRank`,
density NMP holds iff `#A * whitneyNumber ρ (i + 1) ≤ #(upperShadow A) * whitneyNumber ρ i`
for all `i ∈ [posetMinRank ρ, posetMaxRank ρ)` and `A ⊆ rankLayer ρ i`. -/
theorem isNormalPoset_iff_mul {ρ : α → ℕ} :
    IsNormalPoset ρ ↔ IsGradedRank ρ ∧
      ∀ i, posetMinRank ρ ≤ i → i < posetMaxRank ρ → ∀ A ⊆ rankLayer ρ i,
        #A * whitneyNumber ρ (i + 1) ≤ #(upperShadow A) * whitneyNumber ρ i := by
  rw [isNormalPoset_iff]
  refine and_congr_right fun hgr ↦
    forall₃_congr fun i hi₁ hi₂ ↦ forall₂_congr fun A _ ↦ ?_
  have hw₀ : (0 : ℝ) < whitneyNumber ρ i :=
    Nat.cast_pos.mpr (hgr.whitneyNumber_pos hi₁ hi₂.le)
  have hw₁ : (0 : ℝ) < whitneyNumber ρ (i + 1) :=
    Nat.cast_pos.mpr (hgr.whitneyNumber_pos (by omega) hi₂)
  rw [div_le_div_iff₀ hw₀ hw₁]
  exact_mod_cast Iff.rfl

end GradedRankProperties

/-! ### Top-$\ell$ Whitney number API -/

section TopWhitney

variable {α : Type*} [Fintype α]

/-- Any set of ranks `M` of size at most `ℓ` has Whitney sum at most `sumTopWhitney ρ ℓ`. -/
theorem sum_whitneyNumber_le_sumTopWhitney (ρ : α → ℕ) {ℓ : ℕ} {M : Finset ℕ} (hM : #M ≤ ℓ) :
    ∑ i ∈ M, whitneyNumber ρ i ≤ sumTopWhitney ρ ℓ := by
  classical
  let J : Finset ℕ := Finset.univ.image ρ
  let M' : Finset ℕ := M ∩ J
  have hM'_card : #M' ≤ ℓ := (Finset.card_le_card Finset.inter_subset_left).trans hM
  have hsum_eq : ∑ i ∈ M, whitneyNumber ρ i = ∑ i ∈ M', whitneyNumber ρ i := by
    refine (Finset.sum_subset Finset.inter_subset_left fun i hiM hiM' ↦ ?_).symm
    have hiJ : i ∉ J := fun h ↦ hiM' (Finset.mem_inter.mpr ⟨hiM, h⟩)
    have hempty : rankLayer ρ i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hiJ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, mem_rankLayer_iff.mp hx⟩)
    rw [whitneyNumber_def, hempty, Finset.card_empty]
  rw [hsum_eq, sumTopWhitney_def]
  exact Finset.le_sup (f := fun S ↦ ∑ i ∈ S, whitneyNumber ρ i)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hM'_card⟩)

private lemma exists_subset_card_eq_of_le {J M₀ : Finset ℕ} {m : ℕ}
    (hsub : M₀ ⊆ J) (hcard : #M₀ ≤ m) (hmJ : m ≤ #J) :
    ∃ M : Finset ℕ, M₀ ⊆ M ∧ M ⊆ J ∧ #M = m := by
  have hle : m - #M₀ ≤ #(J \ M₀) := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint M₀ T := Finset.disjoint_sdiff.mono_right hTsub
  refine ⟨M₀ ∪ T, Finset.subset_union_left,
    Finset.union_subset hsub (hTsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- For any `ℓ : ℕ`, there exists a subset `M ⊆ Finset.univ.image ρ` of cardinality
`min ℓ #(Finset.univ.image ρ)` whose Whitney sum equals `sumTopWhitney ρ ℓ` and whose members have
Whitney numbers at least as large as every rank outside `M`. -/
theorem exists_topWhitney_subset (ρ : α → ℕ) (ℓ : ℕ) :
    ∃ M ⊆ Finset.univ.image ρ,
      #M = min ℓ #(Finset.univ.image ρ) ∧
      ∑ i ∈ M, whitneyNumber ρ i = sumTopWhitney ρ ℓ ∧
      ∀ r ∈ M, ∀ s ∈ Finset.univ.image ρ, s ∉ M → whitneyNumber ρ s ≤ whitneyNumber ρ r := by
  classical
  let J : Finset ℕ := Finset.univ.image ρ
  let m : ℕ := min ℓ #J
  let C : Finset (Finset ℕ) := J.powersetCard m
  have hC : C.Nonempty := by
    obtain ⟨M, _, hMJ, hMc⟩ := exists_subset_card_eq_of_le (Finset.empty_subset J)
      (by simp) (min_le_right ℓ #J)
    exact ⟨M, Finset.mem_powersetCard.mpr ⟨hMJ, hMc⟩⟩
  obtain ⟨M, hMC, hM_max⟩ := Finset.exists_max_image C (fun S ↦ ∑ i ∈ S, whitneyNumber ρ i) hC
  rw [Finset.mem_powersetCard] at hMC
  have hsum_le : sumTopWhitney ρ ℓ ≤ ∑ i ∈ M, whitneyNumber ρ i := by
    rw [sumTopWhitney_def]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rcases le_or_gt #S m with hSm | hSm
    · obtain ⟨S', hSS', hS'J, hS'c⟩ :=
        exists_subset_card_eq_of_le hS.1 hSm (min_le_right ℓ #J)
      have hS'_le := Finset.sum_le_sum_of_subset hSS' (f := whitneyNumber ρ)
      exact hS'_le.trans (hM_max S' (Finset.mem_powersetCard.mpr ⟨hS'J, hS'c⟩))
    · have : #S ≤ #J := Finset.card_le_card hS.1
      omega
  have hsum_eq : ∑ i ∈ M, whitneyNumber ρ i = sumTopWhitney ρ ℓ :=
    le_antisymm (sum_whitneyNumber_le_sumTopWhitney ρ (hMC.2 ▸ min_le_left ℓ #J)) hsum_le
  refine ⟨M, hMC.1, hMC.2, hsum_eq, fun r hrM s hsJ hsM ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let M' : Finset ℕ := insert s (M.erase r)
  have hs_not_erase : s ∉ M.erase r := fun h ↦ hsM (Finset.mem_of_mem_erase h)
  have hM'sub : M' ⊆ J := Finset.insert_subset_iff.mpr
    ⟨hsJ, (Finset.erase_subset r M).trans hMC.1⟩
  have hM'card : #M' = m := by
    rw [Finset.card_insert_of_notMem hs_not_erase, Finset.card_erase_of_mem hrM, ← hMC.2]
    have hpos : 0 < #M := Finset.card_pos.mpr ⟨r, hrM⟩
    omega
  have hM'sum : ∑ i ∈ M', whitneyNumber ρ i + whitneyNumber ρ r =
      ∑ i ∈ M, whitneyNumber ρ i + whitneyNumber ρ s := by
    have hsplit := Finset.add_sum_erase M (whitneyNumber ρ) hrM
    rw [Finset.sum_insert hs_not_erase]
    linarith
  have hM'_le := hM_max M' (Finset.mem_powersetCard.mpr ⟨hM'sub, hM'card⟩)
  omega

/-- The union of the top `min ℓ #(Finset.univ.image ρ)` rank layers is `ℓ`-chain-free and
attains cardinality `sumTopWhitney ρ ℓ`. -/
theorem exists_isChainFree_card_eq_sumTopWhitney [PartialOrder α] (ρ : α → ℕ)
    (hρ : IsRankFunction ρ) (ℓ : ℕ) :
    ∃ S : Finset α, (S : Set α).IsChainFree ℓ ∧ #S = sumTopWhitney ρ ℓ := by
  classical
  obtain ⟨M, _, hM_card, hM_sum, _⟩ := exists_topWhitney_subset ρ ℓ
  let S : Finset α := M.biUnion (rankLayer ρ)
  have hdisj : (M : Set ℕ).PairwiseDisjoint (rankLayer ρ) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [mem_rankLayer_iff] at hxi hxj
    exact hij (hxi.symm.trans hxj)
  refine ⟨S, ?_, ?_⟩
  · rw [Set.isChainFree_iff]
    intro f hmono
    by_contra hmem
    push Not at hmem
    have hstrict : StrictMono (ρ ∘ f) := fun _ _ hij ↦ hρ.lt_of_lt (hmono hij)
    let emb : Fin (ℓ + 1) ↪ ℕ := ⟨ρ ∘ f, hstrict.injective⟩
    have hsub : Finset.univ.map emb ⊆ M := fun k hk ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨i, hiM, hx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (hmem j))
      change ρ (f j) ∈ M
      rw [mem_rankLayer_iff.mp hx]
      exact hiM
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hM_card] at hcard
    have hmin : min ℓ #(Finset.univ.image ρ) ≤ ℓ := min_le_left _ _
    omega
  · rw [Finset.card_biUnion hdisj, ← hM_sum]
    rfl

end TopWhitney

/-! ### LYM inequality from NMP and Engel's Strong Sperner Theorem -/

section EngelTheorem

variable {α : Type*} [PartialOrder α] [Fintype α]

private lemma mem_upperShadow_of_rankLayer {ρ : α → ℕ} (hρ : IsRankFunction ρ) {i : ℕ}
    {B : Finset α} (hB : B ⊆ rankLayer ρ i) {y : α} (hy : y ∈ upperShadow B) :
    y ∈ rankLayer ρ (i + 1) := by
  obtain ⟨x, hxB, hxy⟩ := mem_upperShadow_iff.mp hy
  rw [mem_rankLayer_iff, hρ hxy, mem_rankLayer_iff.mp (hB hxB)]

omit [PartialOrder α] in
private lemma filter_rank_subset_rankLayer (A : Finset α) (ρ : α → ℕ) (i : ℕ) :
    A.filter (fun x ↦ ρ x = i) ⊆ rankLayer ρ i := fun _ hx ↦
  mem_rankLayer_iff.mpr (Finset.mem_filter.mp hx).2

private lemma lym_inductive_step {ρ : α → ℕ} (hρ : IsRankFunction ρ) {lo hi : ℕ}
    (hnmp : ∀ i, lo ≤ i → i < hi → ∀ B ⊆ rankLayer ρ i,
      (#B : ℚ) / whitneyNumber ρ i ≤ #(upperShadow B) / whitneyNumber ρ (i + 1))
    {A : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α)) :
    ∀ k : ℕ, lo + k ≤ hi →
      ∃ B : Finset α, B ⊆ rankLayer ρ (lo + k) ∧
        (∀ b ∈ B, ∃ a ∈ A, a ≤ b) ∧
        ∑ i ∈ Finset.Icc lo (lo + k), (#(A.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i ≤
          (#B : ℚ) / whitneyNumber ρ (lo + k) := by
  classical
  intro k hk
  induction k with
  | zero =>
    refine ⟨A.filter fun x ↦ ρ x = lo, filter_rank_subset_rankLayer A ρ lo,
      fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).1, le_rfl⟩, ?_⟩
    simp [Finset.Icc_self]
  | succ k ih =>
    obtain ⟨B, hB_sub, hB_above, hsum⟩ := ih (by omega)
    let C : Finset α := upperShadow B ∪ A.filter fun x ↦ ρ x = lo + (k + 1)
    have hdisj : Disjoint (upperShadow B) (A.filter fun x ↦ ρ x = lo + (k + 1)) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨x, hxB, hxy⟩ := mem_upperShadow_iff.mp hy₁
      obtain ⟨a, haA, hax⟩ := hB_above x hxB
      have hay : a < y := lt_of_le_of_lt hax hxy.lt
      exact hA.not_lt haA (Finset.mem_filter.mp hy₂).1 hay
    have hC_sub : C ⊆ rankLayer ρ (lo + (k + 1)) :=
      Finset.union_subset (fun y hy ↦ mem_upperShadow_of_rankLayer hρ hB_sub hy)
        (filter_rank_subset_rankLayer A ρ _)
    have hC_above : ∀ c ∈ C, ∃ a ∈ A, a ≤ c := fun c hc ↦ by
      rcases Finset.mem_union.mp hc with hc₁ | hc₂
      · obtain ⟨x, hxB, hxc⟩ := mem_upperShadow_iff.mp hc₁
        obtain ⟨a, haA, hax⟩ := hB_above x hxB
        exact ⟨a, haA, hax.trans hxc.lt.le⟩
      · exact ⟨c, (Finset.mem_filter.mp hc₂).1, le_rfl⟩
    have hnmp_step := hnmp (lo + k) (by omega) (by omega) B hB_sub
    have hcard_C : (#C : ℚ) = #(upperShadow B) + #(A.filter fun x ↦ ρ x = lo + (k + 1)) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hIcc : Finset.Icc lo (lo + (k + 1)) =
        insert (lo + (k + 1)) (Finset.Icc lo (lo + k)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotmem : lo + (k + 1) ∉ Finset.Icc lo (lo + k) := by simp
    refine ⟨C, hC_sub, hC_above, ?_⟩
    rw [hIcc, Finset.sum_insert hnotmem, hcard_C, add_div, add_comm]
    exact add_le_add (hsum.trans hnmp_step) le_rfl

/-- **Generalized LYM inequality from the normalized matching property**: if `ρ` is a rank
function with positive Whitney number at `hi` and NMP holds on `[lo, hi)`, then every antichain `A`
satisfies $\sum_{i = \mathrm{lo}}^{\mathrm{hi}} |A \cap N_i| / W_i \le 1$. -/
theorem lym_of_normalized_matching {ρ : α → ℕ} (hρ : IsRankFunction ρ) {lo hi : ℕ}
    (hle : lo ≤ hi) (hw_hi : 0 < whitneyNumber ρ hi)
    (hnmp : ∀ i, lo ≤ i → i < hi → ∀ B ⊆ rankLayer ρ i,
      (#B : ℚ) / whitneyNumber ρ i ≤ #(upperShadow B) / whitneyNumber ρ (i + 1))
    {A : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α)) :
    ∑ i ∈ Finset.Icc lo hi, (#(A.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i ≤ 1 := by
  obtain ⟨B, hB_sub, _, hsum⟩ :=
    lym_inductive_step hρ hnmp hA (hi - lo) (by omega)
  rw [Nat.add_sub_cancel' hle] at hB_sub hsum
  have hw_pos : (0 : ℚ) < whitneyNumber ρ hi := Nat.cast_pos.mpr hw_hi
  have hB_le : (#B : ℚ) / whitneyNumber ρ hi ≤ 1 := by
    rw [div_le_one hw_pos]
    exact_mod_cast (Finset.card_le_card hB_sub).trans_eq (whitneyNumber_def ρ hi).symm
  exact hsum.trans hB_le

/-- **LYM inequality for normal posets**: in any normal poset `(α, ρ)`, every antichain `A`
satisfies $\sum_{i = \mu(Q)}^{r(Q)} |A \cap N_i| / W_i \le 1$. -/
theorem IsNormalPoset.sum_card_filter_rank_div_le_one {ρ : α → ℕ} (hQ : IsNormalPoset ρ)
    {A : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α)) :
    ∑ i ∈ Finset.Icc (posetMinRank ρ) (posetMaxRank ρ),
      (#(A.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i ≤ 1 := by
  have hnmp_rat : ∀ i, posetMinRank ρ ≤ i → i < posetMaxRank ρ → ∀ B ⊆ rankLayer ρ i,
      (#B : ℚ) / whitneyNumber ρ i ≤ #(upperShadow B) / whitneyNumber ρ (i + 1) := by
    intro i hi₁ hi₂ B hB
    have hmul := (isNormalPoset_iff_mul.mp hQ).2 i hi₁ hi₂ B hB
    have hw₀ : (0 : ℚ) < whitneyNumber ρ i :=
      Nat.cast_pos.mpr (hQ.1.whitneyNumber_pos hi₁ hi₂.le)
    have hw₁ : (0 : ℚ) < whitneyNumber ρ (i + 1) :=
      Nat.cast_pos.mpr (hQ.1.whitneyNumber_pos (by omega) hi₂)
    rw [div_le_div_iff₀ hw₀ hw₁]
    exact_mod_cast hmul
  exact lym_of_normalized_matching hQ.1.2.1 (posetMinRank_le_posetMaxRank ρ)
    (hQ.1.whitneyNumber_pos (posetMinRank_le_posetMaxRank ρ) le_rfl) hnmp_rat hA

private lemma card_eq_sum_card_filter_rank {ρ : α → ℕ} (hgr : IsGradedRank ρ) (S : Finset α) :
    #S = ∑ i ∈ Finset.Icc (posetMinRank ρ) (posetMaxRank ρ), #(S.filter fun x ↦ ρ x = i) := by
  classical
  have hpart : S = (Finset.Icc (posetMinRank ρ) (posetMaxRank ρ)).biUnion fun i ↦
      S.filter fun x ↦ ρ x = i := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨ρ x, ⟨hgr.posetMinRank_le x, hgr.le_posetMaxRank x⟩, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (Finset.Icc (posetMinRank ρ) (posetMaxRank ρ) : Set ℕ).PairwiseDisjoint
      fun i ↦ S.filter fun x ↦ ρ x = i := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_filter] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion hdisj

private lemma card_le_sumTopWhitney_of_lym_le {ρ : α → ℕ} (hgr : IsGradedRank ρ)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < #(Finset.Icc (posetMinRank ρ) (posetMaxRank ρ)))
    {S : Finset α}
    (hlym : ∑ i ∈ Finset.Icc (posetMinRank ρ) (posetMaxRank ρ),
        (#(S.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i ≤ ℓ) :
    #S ≤ sumTopWhitney ρ ℓ := by
  classical
  let J : Finset ℕ := Finset.Icc (posetMinRank ρ) (posetMaxRank ρ)
  have hJ_eq : Finset.univ.image ρ = J := hgr.image_rank_eq_Icc
  -- Step 1: pick an `ℓ`-element maximizing set `M ⊆ J` and threshold `C = min_{r ∈ M} W_r`.
  obtain ⟨M, hMJ, hM_card, hM_sum, hM_top⟩ := exists_topWhitney_subset ρ ℓ
  rw [hJ_eq] at hMJ hM_card hM_top
  rw [min_eq_left hℓ_lt.le] at hM_card
  have hM_ne : M.Nonempty := Finset.card_pos.mp (hM_card ▸ hℓ_pos)
  obtain ⟨r₀, hr₀M, hr₀_min⟩ := Finset.exists_min_image M (whitneyNumber ρ) hM_ne
  let C : ℚ := whitneyNumber ρ r₀
  -- Step 2: bound the non-top layers `J \ M` via `W_s ≤ C` and the LYM slack on `M`.
  have hrest_le : (∑ s ∈ J \ M, (#(S.filter fun x ↦ ρ x = s) : ℚ)) ≤
      C * ∑ s ∈ J \ M, (#(S.filter fun x ↦ ρ x = s) : ℚ) / whitneyNumber ρ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_sdiff] at hs
    have hsJ := Finset.mem_Icc.mp hs.1
    have hw_pos : (0 : ℚ) < whitneyNumber ρ s :=
      Nat.cast_pos.mpr (hgr.whitneyNumber_pos hsJ.1 hsJ.2)
    have hws_le : (whitneyNumber ρ s : ℚ) ≤ C :=
      Nat.cast_le.mpr (hM_top r₀ hr₀M s (hJ_eq.symm ▸ hs.1) hs.2)
    rw [← mul_div_assoc, le_div_iff₀ hw_pos, mul_comm C]
    exact mul_le_mul_of_nonneg_left hws_le (Nat.cast_nonneg _)
  have hsplit := Finset.sum_sdiff
    (f := fun i ↦ (#(S.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i) hMJ
  have hdiff_le : (∑ s ∈ J \ M, (#(S.filter fun x ↦ ρ x = s) : ℚ) / whitneyNumber ρ s) ≤
      ∑ r ∈ M, (1 - (#(S.filter fun x ↦ ρ x = r) : ℚ) / whitneyNumber ρ r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hM_card, nsmul_one]
    linarith
  have hmid_le : C * (∑ r ∈ M, (1 - (#(S.filter fun x ↦ ρ x = r) : ℚ) / whitneyNumber ρ r)) ≤
      ∑ r ∈ M, ((whitneyNumber ρ r : ℚ) - #(S.filter fun x ↦ ρ x = r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hrM ↦ ?_
    have hrJ := Finset.mem_Icc.mp (hMJ hrM)
    have hw_pos : (0 : ℚ) < whitneyNumber ρ r :=
      Nat.cast_pos.mpr (hgr.whitneyNumber_pos hrJ.1 hrJ.2)
    have hnonneg : 0 ≤ 1 - (#(S.filter fun x ↦ ρ x = r) : ℚ) / whitneyNumber ρ r := by
      rw [sub_nonneg, div_le_iff₀ hw_pos, one_mul]
      exact_mod_cast (Finset.card_le_card (filter_rank_subset_rankLayer S ρ r)).trans_eq
        (whitneyNumber_def ρ r).symm
    calc C * (1 - (#(S.filter fun x ↦ ρ x = r) : ℚ) / whitneyNumber ρ r)
        ≤ (whitneyNumber ρ r : ℚ) *
            (1 - (#(S.filter fun x ↦ ρ x = r) : ℚ) / whitneyNumber ρ r) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr₀_min r hrM)) hnonneg
      _ = (whitneyNumber ρ r : ℚ) - #(S.filter fun x ↦ ρ x = r) := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hw_pos.ne']
  -- Step 3: recombine `J \ M` and `M` to recover `#S ≤ ∑_{r ∈ M} W_r = sumTopWhitney ρ ℓ`.
  have hS_split : (#S : ℚ) = (∑ s ∈ J \ M, (#(S.filter fun x ↦ ρ x = s) : ℚ)) +
      ∑ r ∈ M, (#(S.filter fun x ↦ ρ x = r) : ℚ) := by
    rw [Finset.sum_sdiff hMJ, ← Nat.cast_sum, card_eq_sum_card_filter_rank hgr S]
  have hchain := hrest_le.trans
    ((mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)).trans hmid_le)
  rw [Finset.sum_sub_distrib] at hchain
  have htot : (#S : ℚ) ≤ (sumTopWhitney ρ ℓ : ℚ) := by
    rw [← hM_sum, Nat.cast_sum]; linarith
  exact_mod_cast htot

/-- **Engel's theorem (upper bound)**: in any normal poset `(α, ρ)`, every `ℓ`-chain-free subset
`S` has cardinality at most the sum of the `ℓ` largest Whitney numbers `sumTopWhitney ρ ℓ`. -/
theorem IsNormalPoset.card_le_sumTopWhitney_of_isChainFree {ρ : α → ℕ} (hQ : IsNormalPoset ρ)
    {ℓ : ℕ} {S : Finset α} (hS : (S : Set α).IsChainFree ℓ) :
    #S ≤ sumTopWhitney ρ ℓ := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · rw [Finset.coe_eq_empty.mp (Set.isChainFree_zero_iff.mp hS), Finset.card_empty]
    exact Nat.zero_le _
  let J : Finset ℕ := Finset.Icc (posetMinRank ρ) (posetMaxRank ρ)
  rcases le_or_gt #J ℓ with hJ_le | hℓ_lt
  · calc #S ≤ Fintype.card α := Finset.card_le_univ S
      _ = ∑ i ∈ J, whitneyNumber ρ i := by
          simpa [whitneyNumber_def, rankLayer_def] using
            card_eq_sum_card_filter_rank hQ.1 Finset.univ
      _ ≤ sumTopWhitney ρ ℓ := sum_whitneyNumber_le_sumTopWhitney ρ hJ_le
  · obtain ⟨A, hA_disj, hA_anti, hA_union⟩ :=
      Finset.isChainFree_coe_iff_exists_antichain_partition.mp hS
    have hcard_split : ∀ i ∈ J, #(S.filter fun x ↦ ρ x = i) =
        ∑ t : Fin ℓ, #((A t).filter fun x ↦ ρ x = i) := fun i _ ↦ by
      have hpart : (S.filter fun x ↦ ρ x = i) =
          Finset.univ.biUnion fun t : Fin ℓ ↦ (A t).filter fun x ↦ ρ x = i := by
        ext x; simp [← hA_union, and_comm]
      have hdisj' : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint
          fun t ↦ (A t).filter fun x ↦ ρ x = i := fun t₁ _ t₂ _ ht ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        exact Finset.disjoint_left.mp (hA_disj ht)
          (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
      rw [hpart, Finset.card_biUnion hdisj']
    have hlym : ∑ i ∈ J, (#(S.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i ≤ ℓ := by
      calc ∑ i ∈ J, (#(S.filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i
          = ∑ i ∈ J, ∑ t : Fin ℓ,
              (#((A t).filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [hcard_split i hi, Nat.cast_sum]
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = ∑ t : Fin ℓ, ∑ i ∈ J,
              (#((A t).filter fun x ↦ ρ x = i) : ℚ) / whitneyNumber ρ i := Finset.sum_comm
        _ ≤ ∑ _t : Fin ℓ, (1 : ℚ) := Finset.sum_le_sum fun t _ ↦
              hQ.sum_card_filter_rank_div_le_one (hA_anti t)
        _ = ℓ := by simp
    exact card_le_sumTopWhitney_of_lym_le hQ.1 hℓ_pos hℓ_lt hlym

/-- Every normal poset `(α, ρ)` has the `ℓ`-Sperner property for every `ℓ : ℕ`. -/
theorem IsNormalPoset.hasSpernerProperty {ρ : α → ℕ} (hQ : IsNormalPoset ρ) (ℓ : ℕ) :
    HasSpernerProperty ρ ℓ := by
  classical
  rw [hasSpernerProperty_def]
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun S hS ↦
      hQ.card_le_sumTopWhitney_of_isChainFree (Finset.mem_filter.mp hS).2
  · obtain ⟨S, hS_cf, hS_card⟩ := exists_isChainFree_card_eq_sumTopWhitney ρ hQ.1.2.1 ℓ
    exact hS_card ▸ Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS_cf⟩)

/-- **Engel's Strong Sperner Theorem**: every normal poset `(α, ρ)` has the Strong Sperner
Property (`HasStrongSpernerProperty ρ`). -/
theorem IsNormalPoset.hasStrongSpernerProperty {ρ : α → ℕ} (hQ : IsNormalPoset ρ) :
    HasStrongSpernerProperty ρ :=
  fun ℓ _ ↦ hQ.hasSpernerProperty ℓ

end EngelTheorem

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma boolCube_covBy_iff {s t : Finset (Fin 3)} :
    s ⋖ t ↔ ∃ a ∉ s, t = insert a s :=
  Finset.covBy_iff_exists_insert.trans (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)

/-- Positive witness: the Boolean cube `Finset (Fin 3)` ranked by cardinality `Finset.card` is a
normal poset (and hence satisfies the Strong Sperner Property). -/
theorem isNormalPoset_boolCube_fin_three :
    IsNormalPoset (Finset.card : Finset (Fin 3) → ℕ) := by
  have hrank : IsRankFunction (Finset.card : Finset (Fin 3) → ℕ) := by
    intro s t hst
    obtain ⟨a, has, rfl⟩ := boolCube_covBy_iff.mp hst
    exact Finset.card_insert_of_notMem has
  have hmin : ∀ s : Finset (Fin 3), IsMin s → s = ∅ := fun s hs ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have := hs (Finset.empty_subset s); exact Finset.notMem_empty a (this ha)
  have hmax : ∀ s : Finset (Fin 3), IsMax s → s = Finset.univ := fun s hs ↦
    Finset.eq_univ_iff_forall.mpr fun a ↦ hs (Finset.subset_univ s) (Finset.mem_univ a)
  have hgr : IsGradedRank (Finset.card : Finset (Fin 3) → ℕ) :=
    ⟨⟨∅⟩, hrank, fun x y hx hy ↦ by rw [hmin x hx, hmin y hy],
      fun x y hx hy ↦ by rw [hmax x hx, hmax y hy]⟩
  rw [isNormalPoset_iff_mul]
  refine ⟨hgr, fun i _ _ A hA ↦ ?_⟩
  have hsized : (A : Set (Finset (Fin 3))).Sized i := fun s hs ↦
    mem_rankLayer_iff.mp (hA hs)
  have hup_sub : ∂⁺ A ⊆ upperShadow A := fun t ht ↦ by
    obtain ⟨a, hat, hter⟩ := Finset.mem_upShadow_iff_erase_mem.mp ht
    exact mem_upperShadow_iff.mpr ⟨t.erase a, hter, boolCube_covBy_iff.mpr
      ⟨a, Finset.notMem_erase a t, (Finset.insert_erase hat).symm⟩⟩
  have hlym := Finset.local_lubell_yamamoto_meshalkin_upShadow_mul hsized
  have hw (k : ℕ) : whitneyNumber (Finset.card : Finset (Fin 3) → ℕ) k = (3 : ℕ).choose k := by
    rw [whitneyNumber_def, show rankLayer (Finset.card : Finset (Fin 3) → ℕ) k =
        Finset.powersetCard k Finset.univ by ext s; simp,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hw i, hw (i + 1)]
  have hch : (3 : ℕ).choose (i + 1) * (i + 1) = (3 : ℕ).choose i * (3 - i) := by
    have h := Nat.choose_succ_right_eq 3 i
    linarith
  have hmul : (#A * (3 : ℕ).choose (i + 1)) * (i + 1) ≤
      (#(upperShadow A) * (3 : ℕ).choose i) * (i + 1) := by
    calc #A * (3 : ℕ).choose (i + 1) * (i + 1)
        = #A * ((3 : ℕ).choose (i + 1) * (i + 1)) := by ring
      _ = #A * ((3 : ℕ).choose i * (3 - i)) := by rw [hch]
      _ = (#A * (3 - i)) * (3 : ℕ).choose i := by ring
      _ ≤ (#(∂⁺ A) * (i + 1)) * (3 : ℕ).choose i :=
          Nat.mul_le_mul_right _ (by simpa [Fintype.card_fin] using hlym)
      _ ≤ (#(upperShadow A) * (i + 1)) * (3 : ℕ).choose i :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_card hup_sub))
      _ = (#(upperShadow A) * (3 : ℕ).choose i) * (i + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos i)

private def fiveLE (a b : Fin 5) : Prop :=
  a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ (b = 3 ∨ b = 4))

@[instance_reducible]
private def fivePO : PartialOrder (Fin 5) where
  le := fiveLE
  lt a b := fiveLE a b ∧ ¬ fiveLE b a
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      all_goals contradiction
    · rcases hbc with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      all_goals contradiction
    · rcases hbc with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
      all_goals contradiction
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rfl
    all_goals
      rcases hba with heq | ⟨_, _⟩ | ⟨_, _ | _⟩
      · exact heq.symm
      all_goals contradiction

/-- Negative witness: there exists a finite graded poset that does not satisfy the normalized
matching property (realized on `Fin 5` with two minimal elements at rank `0` and three maximal
elements at rank `1`, where the minimal element of degree `1` violates NMP). -/
theorem exists_isGradedRank_not_isNormalPoset :
    ∃ (inst : PartialOrder (Fin 5)) (ρ : Fin 5 → ℕ),
      @IsGradedRank (Fin 5) inst ρ ∧ ¬ @IsNormalPoset (Fin 5) inst _ ρ := by
  let ρ : Fin 5 → ℕ := fun a ↦ if a.val < 2 then 0 else 1
  have hcov : ∀ a b : Fin 5, @CovBy (Fin 5) fivePO.toLT a b → ρ b = ρ a + 1 := by
    intro a b hab
    have hlt : fiveLE a b ∧ ¬ fiveLE b a := @CovBy.lt _ fivePO.toLT a b hab
    rcases hlt.1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact False.elim (hlt.2 (Or.inl rfl))
    all_goals rfl
  have hmin : ∀ a : Fin 5, @IsMin (Fin 5) fivePO.toLE a → a.val < 2 := by
    intro a ha
    fin_cases a
    · decide
    · decide
    · have h : fiveLE 2 0 := ha (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · have h : fiveLE 3 1 := ha (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · have h : fiveLE 4 1 := ha (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hmax : ∀ a : Fin 5, @IsMax (Fin 5) fivePO.toLE a → 2 ≤ a.val := by
    intro a ha
    fin_cases a
    · have h : fiveLE 2 0 := ha (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · have h : fiveLE 3 1 := ha (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · decide
    · decide
    · decide
  have hgr : @IsGradedRank (Fin 5) fivePO ρ :=
    ⟨⟨0⟩, hcov,
      fun x y hx hy ↦ by have := hmin x hx; have := hmin y hy; dsimp [ρ]; split_ifs; rfl,
      fun x y hx hy ↦ by have := hmax x hx; have := hmax y hy; dsimp [ρ]; split_ifs <;> omega⟩
  refine ⟨fivePO, ρ, hgr, fun hnmp ↦ ?_⟩
  rw [@isNormalPoset_iff_mul (Fin 5) fivePO _ ρ] at hnmp
  have h0_min : @posetMinRank (Fin 5) _ ρ = 0 :=
    le_antisymm (@posetMinRank_le (Fin 5) _ ⟨0⟩ ρ 0) (Nat.zero_le _)
  have h1_max : @posetMaxRank (Fin 5) _ ρ = 1 := by
    have hle : ∀ a : Fin 5, ρ a ≤ 1 := fun a ↦ by dsimp [ρ]; split_ifs <;> omega
    have hge : 1 ≤ @posetMaxRank (Fin 5) _ ρ := by
      simpa [ρ] using @le_posetMaxRank (Fin 5) _ ⟨0⟩ ρ 2
    obtain ⟨a, ha⟩ := @exists_rank_eq_posetMaxRank (Fin 5) _ ⟨0⟩ ρ
    have := hle a
    omega
  have hw0 : @whitneyNumber (Fin 5) _ ρ 0 = 2 := by
    have hs : rankLayer ρ 0 = {0, 1} := by ext a; fin_cases a <;> simp [ρ]
    rw [whitneyNumber_def, hs]; decide
  have hw1 : @whitneyNumber (Fin 5) _ ρ 1 = 3 := by
    have hs : rankLayer ρ 1 = {2, 3, 4} := by ext a; fin_cases a <;> simp [ρ]
    rw [whitneyNumber_def, hs]; decide
  have hsub : ({0} : Finset (Fin 5)) ⊆ rankLayer ρ 0 := by
    intro a ha; rw [Finset.mem_singleton] at ha; subst ha; simp [ρ]
  have hup_le : #(@upperShadow (Fin 5) fivePO _ {0}) ≤ 1 := by
    have hsub' : @upperShadow (Fin 5) fivePO _ {0} ⊆ {2} := by
      intro y hy
      rw [@mem_upperShadow_iff (Fin 5) fivePO _] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      rw [Finset.mem_singleton] at hx; subst hx
      have hlt : fiveLE 0 y ∧ ¬ fiveLE y 0 := @CovBy.lt _ fivePO.toLT 0 y hxy
      rcases hlt.1 with heq | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact False.elim (hlt.2 (Or.inl heq.symm))
      · exact Finset.mem_singleton_self 2
      · exact False.elim ((by decide : (0 : Fin 5) ≠ 1) h1)
    exact (Finset.card_le_card hsub').trans_eq (Finset.card_singleton 2)
  have hmul := hnmp.2 0 h0_min.le (h1_max ▸ Nat.zero_lt_one) {0} hsub
  rw [Finset.card_singleton, one_mul, hw0, hw1] at hmul
  omega

end Witnesses

end Order
