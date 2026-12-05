module

public import PaperLib.Order.LinearOrder.Scattered.VeryDiscrete

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Infinite Normal-Form Decomposition of Very Discrete Order Types

Every countably infinite very discrete order type `ξ ∈ VD_α` at hierarchy stage `α ≥ 2` admits a
spacer-core decomposition: either `ξ` is already one of the three infinite basic index chains `ω`,
`ω*`, or `ζ`, or `ξ` decomposes over a nonempty basic index chain `ι` (canonically `Fin (m + 1)`,
`ℕ`, `ℕᵒᵈ`, or `ℤ`) as `ξ = ∑_{i ∈ ι} (h i + core i + k i)` with finite spacers `h i, k i : ℕ` and
countably infinite strictly lower-stage cores `core i ∈ ⋃_{β < α} VD_β`
(`PaperLib.OrderType.IsInfiniteCoreBelow α (core i)`). Conversely, every nonempty basic-indexed
spacer sum of lower-stage infinite cores defines a countably infinite member of `VD_α`. We also
formalize the sharpness witnesses at stages `α = 1` (no infinite cores exist below `1`) and
`α = 2` (`vdRank (ω* + ζ + ω) = 2`).

## Main definitions

- `PaperLib.OrderType.IsInfiniteCoreBelow`: countably infinite order types appearing at strictly
  lower stages `β < α` of Hausdorff's very discrete hierarchy, together with
  `PaperLib.OrderType.isInfiniteCoreBelow_def` and `PaperLib.OrderType.isInfiniteCoreBelow_iff`.

## Main results

- `PaperLib.OrderType.sum_comp_orderIso`, `PaperLib.OrderType.sum_sumLex`,
  `PaperLib.OrderType.sum_sigmaLex`, `PaperLib.OrderType.sum_fin_succ`,
  `PaperLib.OrderType.sum_fin_three`, `PaperLib.OrderType.sum_subtype_ne_zero`: structural
  reindexing, binary-split, associativity, `Fin`-step, three-term, and nonzero-support laws for
  `PaperLib.OrderType.sum`.
- `PaperLib.OrderType.sum_fin_natCast`, `PaperLib.OrderType.sum_nat_pos_natCast`,
  `PaperLib.OrderType.sum_nat_dual_pos_natCast`, `PaperLib.OrderType.sum_int_pos_natCast`:
  evaluation of finite and positive-finite sums over `Fin k`, `ℕ`, `ℕᵒᵈ`, and `ℤ`.
- `PaperLib.OrderType.eq_natCast_or_card_eq_aleph0_of_card_le_aleph0`,
  `PaperLib.OrderType.eq_basic_of_card_eq_aleph0_of_isVeryDiscreteAt_one`,
  `PaperLib.OrderType.IsVeryDiscreteAt.isVeryDiscrete`: countable cardinality dichotomies and
  stabilization of `VD_α` inside `VD`.
- `PaperLib.OrderType.IsVeryDiscreteAt.eq_basic_or_exists_spacer_sum`,
  `PaperLib.OrderType.IsVeryDiscreteAt.eq_basic_or_four_way_spacer_sum`,
  `PaperLib.OrderType.isVeryDiscreteAt_and_card_eq_aleph0_spacer_sum`,
  `PaperLib.OrderType.isVeryDiscreteAt_and_card_eq_aleph0_iff_spacer_sum`: general basic-index,
  canonical four-way (`Fin (m + 1)`, `ℕ`, `ℕᵒᵈ`, `ℤ`), converse, and biconditional infinite
  normal-form decompositions at stages `α ≥ 2`.
- `PaperLib.OrderType.not_isInfiniteCoreBelow_one`,
  `PaperLib.OrderType.isVeryDiscreteAt_two_omegaStar_add_zeta_add_omega0`,
  `PaperLib.OrderType.vdRank_omegaStar_add_zeta_add_omega0`,
  `PaperLib.OrderType.omegaStar_add_zeta_add_omega0_eq_sum_int`: stage-`1` and stage-`2` sharpness
  witnesses.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  doi:10.1007/bf01451165.
- J. G. Rosenstein, *Linear Orderings*, Ch. 5, Academic Press, 1982,
  doi:10.1016/s0079-8169(08)60590-5.
-/

public section

universe u v w

/-! ### Private lexicographic, convex-split, and partial-sum `OrderIso` helpers -/

section PrivateHelpers

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} : (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) fun ⟨_, hle⟩ ↦ hle,
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.le_def]; exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private lemma sigmaLex_mk_lt_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LT (β a)]
    {a : α} {b₁ b₂ : β a} : (toLex ⟨a, b₁⟩ : Σₗ a', β a') < toLex ⟨a, b₂⟩ ↔ b₁ < b₂ := by
  rw [Sigma.Lex.lt_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) fun ⟨_, hlt⟩ ↦ hlt,
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma sigmaLex_mk_lt_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LT (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') < toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.lt_def]; exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private noncomputable def sumLexSigmaLexOrderIso {ι₁ ι₂ : Type v} [LinearOrder ι₁] [LinearOrder ι₂]
    (L : ι₁ ⊕ₗ ι₂ → Type u) [∀ s, LinearOrder (L s)] :
    (Σₗ s : ι₁ ⊕ₗ ι₂, L s) ≃o
      (Σₗ i₁ : ι₁, L (toLex (Sum.inl i₁))) ⊕ₗ (Σₗ i₂ : ι₂, L (toLex (Sum.inr i₂))) :=
  (StrictMono.orderIsoOfSurjective
    (fun q : (Σₗ i₁ : ι₁, L (toLex (Sum.inl i₁))) ⊕ₗ (Σₗ i₂ : ι₂, L (toLex (Sum.inr i₂))) ↦
      match ofLex q with
      | Sum.inl p₁ => toLex ⟨toLex (Sum.inl (ofLex p₁).1), (ofLex p₁).2⟩
      | Sum.inr p₂ => toLex ⟨toLex (Sum.inr (ofLex p₂).1), (ofLex p₂).2⟩)
    (fun q₁ q₂ hlt ↦ by
      induction q₁ using Lex.rec with | h q₁ =>
      induction q₂ using Lex.rec with | h q₂ =>
      rcases q₁ with p₁ | p₁ <;> rcases q₂ with p₂ | p₂
      · induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        have hp := Sum.Lex.inl_lt_inl_iff.mp hlt
        by_cases hi : i₁ = i₂
        · subst hi
          exact sigmaLex_mk_lt_mk_iff.mpr
            ((sigmaLex_mk_lt_mk_iff (β := fun i ↦ L (toLex (Sum.inl i)))).mp hp)
        · have hs : (toLex (Sum.inl i₁) : ι₁ ⊕ₗ ι₂) ≠ toLex (Sum.inl i₂) :=
            fun he ↦ hi (Sum.inl.inj (toLex_inj.mp he))
          exact (sigmaLex_mk_lt_mk_iff_of_ne hs).mpr
            (Sum.Lex.inl_lt_inl_iff.mpr ((sigmaLex_mk_lt_mk_iff_of_ne hi).mp hp))
      · induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨i₁, _⟩ := p₁; obtain ⟨i₂, _⟩ := p₂
        exact (sigmaLex_mk_lt_mk_iff_of_ne (Sum.Lex.inl_lt_inr i₁ i₂).ne).mpr
          (Sum.Lex.inl_lt_inr i₁ i₂)
      · exact (not_lt_of_gt (Sum.Lex.inl_lt_inr p₂ p₁) hlt).elim
      · induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        have hp := Sum.Lex.inr_lt_inr_iff.mp hlt
        by_cases hi : i₁ = i₂
        · subst hi
          exact sigmaLex_mk_lt_mk_iff.mpr
            ((sigmaLex_mk_lt_mk_iff (β := fun i ↦ L (toLex (Sum.inr i)))).mp hp)
        · have hs : (toLex (Sum.inr i₁) : ι₁ ⊕ₗ ι₂) ≠ toLex (Sum.inr i₂) :=
            fun he ↦ hi (Sum.inr.inj (toLex_inj.mp he))
          exact (sigmaLex_mk_lt_mk_iff_of_ne hs).mpr
            (Sum.Lex.inr_lt_inr_iff.mpr ((sigmaLex_mk_lt_mk_iff_of_ne hi).mp hp)))
    (fun p ↦ by
      induction p using Lex.rec with | h p =>
      obtain ⟨s, x⟩ := p; revert x
      induction s using Lex.rec with | h s =>
      rcases s with i₁ | i₂ <;> intro x
      · exact ⟨toLex (Sum.inl (toLex ⟨i₁, x⟩)), rfl⟩
      · exact ⟨toLex (Sum.inr (toLex ⟨i₂, x⟩)), rfl⟩)).symm

private def sumULiftOrderIso {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    (Σₗ x : ULift.{w} ι, (f x.down).ToType) ≃o ULift.{w} (Σₗ i : ι, (f i).ToType) where
  toFun p := ULift.up (toLex ⟨(ofLex p).1.down, (ofLex p).2⟩)
  invFun q := toLex ⟨ULift.up (ofLex q.down).1, (ofLex q.down).2⟩
  left_inv p := by induction p using Lex.rec with | h p => obtain ⟨⟨_⟩, _⟩ := p; rfl
  right_inv q := by obtain ⟨p⟩ := q; induction p using Lex.rec with | h p => obtain ⟨_, _⟩ := p; rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨⟨i₁⟩, x₁⟩ := p₁; obtain ⟨⟨i₂⟩, x₂⟩ := p₂
    change (toLex ⟨i₁, x₁⟩ : Σₗ i, (f i).ToType) ≤ toLex ⟨i₂, x₂⟩ ↔
      (toLex ⟨ULift.up i₁, x₁⟩ : Σₗ x : ULift.{w} ι, (f x.down).ToType) ≤ toLex ⟨ULift.up i₂, x₂⟩
    by_cases h : i₁ = i₂
    · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
    · have hu : ULift.up.{w} i₁ ≠ ULift.up.{w} i₂ := fun he ↦ h (congrArg ULift.down he)
      rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne hu]; rfl

private def uLiftSigmaLexFiberOrderIso {ι : Type 0} [LinearOrder ι] (A : ι → Type 0)
    [∀ i, LinearOrder (A i)] : ULift.{u} (Σₗ i : ι, A i) ≃o Σₗ i : ι, ULift.{u} (A i) where
  toFun q := toLex ⟨(ofLex q.down).1, ULift.up (ofLex q.down).2⟩
  invFun p := ULift.up (toLex ⟨(ofLex p).1, (ofLex p).2.down⟩)
  left_inv q := by obtain ⟨p⟩ := q; induction p using Lex.rec with | h p => obtain ⟨_, _⟩ := p; rfl
  right_inv p := by induction p using Lex.rec with | h p => obtain ⟨_, ⟨_⟩⟩ := p; rfl
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨p₁⟩ := q₁; obtain ⟨p₂⟩ := q₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨i₁, a₁⟩ := p₁; obtain ⟨i₂, a₂⟩ := p₂
    change (toLex ⟨i₁, ULift.up a₁⟩ : Σₗ i, ULift.{u} (A i)) ≤ toLex ⟨i₂, ULift.up a₂⟩ ↔
      (toLex ⟨i₁, a₁⟩ : Σₗ i, A i) ≤ toLex ⟨i₂, a₂⟩
    by_cases h : i₁ = i₂
    · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]; rfl
    · rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne h]

private noncomputable def convexSplitOrderIso {α : Type u} [LinearOrder α] {A B : Set α}
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) : ↥A ⊕ₗ ↥B ≃o α :=
  StrictMono.orderIsoOfSurjective
    (fun s ↦ match ofLex s with | Sum.inl a => a.1 | Sum.inr b => b.1)
    (fun s₁ s₂ hs ↦ by
      induction s₁ using Lex.rec with | h s₁ =>
      induction s₂ using Lex.rec with | h s₂ =>
      rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
      · exact Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hs)
      · exact hlt a₁.1 a₁.2 b₂.1 b₂.2
      · exact (not_lt_of_gt (Sum.Lex.inl_lt_inr a₂ b₁) hs).elim
      · exact Subtype.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mp hs))
    (fun x ↦ (hcov x).elim (fun ha ↦ ⟨toLex (Sum.inl ⟨x, ha⟩), rfl⟩)
      (fun hb ↦ ⟨toLex (Sum.inr ⟨x, hb⟩), rfl⟩))

@[simp] private lemma convexSplitOrderIso_inl {α : Type u} [LinearOrder α] {A B : Set α}
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) (a : ↥A) :
    convexSplitOrderIso hcov hlt (toLex (Sum.inl a)) = a.1 := rfl

@[simp] private lemma convexSplitOrderIso_inr {α : Type u} [LinearOrder α] {A B : Set α}
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) (b : ↥B) :
    convexSplitOrderIso hcov hlt (toLex (Sum.inr b)) = b.1 := rfl

private def partialSum (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => partialSum m n + m n

private lemma partialSum_mono (m : ℕ → ℕ) : Monotone (partialSum m) :=
  monotone_nat_of_le_succ fun n ↦ Nat.le_add_right (partialSum m n) (m n)

private lemma le_partialSum_of_pos {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ m n) (n : ℕ) :
    n ≤ partialSum m n := by
  induction n with | zero => exact Nat.zero_le _ | succ n ih => exact Nat.add_le_add ih (hm n)

private noncomputable def partialSumOrderIso {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ m n) :
    (Σₗ n : ℕ, Fin (m n)) ≃o ℕ :=
  StrictMono.orderIsoOfSurjective (fun p ↦ partialSum m (ofLex p).1 + (ofLex p).2.1)
    (fun p₁ p₂ hp ↦ by
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨n₁, i₁⟩ := p₁; obtain ⟨n₂, i₂⟩ := p₂; dsimp only [ofLex_toLex]
      by_cases hn_eq : n₁ = n₂
      · subst hn_eq
        exact Nat.add_lt_add_left
          ((sigmaLex_mk_lt_mk_iff (β := fun n ↦ Fin (m n))).mp hp) (partialSum m n₁)
      · have hn : n₁ + 1 ≤ n₂ := (sigmaLex_mk_lt_mk_iff_of_ne hn_eq).mp hp
        exact lt_of_lt_of_le (Nat.add_lt_add_left i₁.2 (partialSum m n₁))
          (le_trans (partialSum_mono m hn) (Nat.le_add_right _ i₂.1)))
    (fun k ↦ by
      classical
      have hex : ∃ n : ℕ, k < partialSum m n :=
        ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (le_partialSum_of_pos hm (k + 1))⟩
      have hN_spec : k < partialSum m (Nat.find hex) := Nat.find_spec hex
      cases hN : Nat.find hex with
      | zero => rw [hN] at hN_spec; exact (Nat.not_lt_zero k hN_spec).elim
      | succ n =>
        have hlt_find : n < Nat.find hex := Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) hN.symm
        have hge : partialSum m n ≤ k := not_lt.mp (Nat.find_min hex hlt_find)
        have hlt : k - partialSum m n < m n := by rw [hN, partialSum] at hN_spec; omega
        exact ⟨toLex ⟨n, ⟨k - partialSum m n, hlt⟩⟩, by dsimp; omega⟩)

private def intOrderIsoNatDualSumLexNat : ℤ ≃o ℕᵒᵈ ⊕ₗ ℕ where
  toFun z := if 0 ≤ z then toLex (Sum.inr z.toNat)
    else toLex (Sum.inl (OrderDual.toDual (-z - 1).toNat))
  invFun s := match ofLex s with
    | Sum.inl n => -((OrderDual.ofDual n : ℕ) : ℤ) - 1 | Sum.inr n => (n : ℤ)
  left_inv z := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, ofLex_toLex, Int.toNat_of_nonneg hz]
    · simp only [hz, ↓reduceIte, ofLex_toLex, OrderDual.ofDual_toDual]
      have hcast : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
      omega
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with n | n <;> dsimp only [ofLex_toLex]
    · have hk : ¬ (0 ≤ -((OrderDual.ofDual n : ℕ) : ℤ) - 1) := by omega
      simp only [hk, ↓reduceIte]; congr 2; apply OrderDual.ext; rw [OrderDual.ofDual_toDual]; omega
    · simp only [Nat.cast_nonneg n, ↓reduceIte, Int.toNat_natCast]
  map_rel_iff' {z₁ z₂} := by
    change (if 0 ≤ z₁ then toLex (Sum.inr z₁.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₁ - 1).toNat))) ≤
      (if 0 ≤ z₂ then toLex (Sum.inr z₂.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₂ - 1).toNat))) ↔ z₁ ≤ z₂
    by_cases h₁ : 0 ≤ z₁ <;> by_cases h₂ : 0 ≤ z₂
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inr_le_inr_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.not_inr_le_inl, false_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inr, true_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual]; omega

private def finSuccOrderIsoFinSumLexPUnit (n : ℕ) : Fin (n + 1) ≃o Fin n ⊕ₗ PUnit.{1} where
  toFun := Fin.lastCases (toLex (Sum.inr PUnit.unit)) fun i ↦ toLex (Sum.inl i)
  invFun s := match ofLex s with | Sum.inl i => i.castSucc | Sum.inr _ => Fin.last n
  left_inv i := by rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  right_inv s := by induction s using Lex.rec with | h s => rcases s with i | ⟨⟩ <;> simp
  map_rel_iff' {i j} := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp
    · simp [(Fin.castSucc_lt_last i').le]
    · simp [not_le_of_gt (Fin.castSucc_lt_last j')]
    · simp

end PrivateHelpers

namespace PaperLib.OrderType
open _root_.OrderType PaperLib

/-! ### Structural laws for `PaperLib.sum`, finite-summand sums, and cardinality dichotomies -/

section SumAndCardinality

private lemma card_add (o₁ o₂ : OrderType.{u}) : (o₁ + o₂).card = o₁.card + o₂.card := by
  induction o₁, o₂ using inductionOn₂ with | H α β =>
  rw [← type_lex_sum, card_type, card_type, card_type, Cardinal.mk_congr ofLex, Cardinal.mk_sum,
    Cardinal.lift_id, Cardinal.lift_id]

private lemma card_natCast (k : ℕ) : (k : OrderType.{u}).card = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, card_add, ih, card_one, Nat.cast_add, Nat.cast_one]

private lemma lift_type_fin (k : ℕ) : lift.{u} (type (Fin k)) = (k : OrderType.{u}) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(finSuccOrderIsoFinSumLexPUnit k).type_congr, type_lex_sum, lift_add, ih, type_of_unique,
      lift_one, Nat.cast_succ]

private lemma type_fin (k : ℕ) : type (Fin k) = (k : OrderType.{0}) := by
  simpa using lift_type_fin.{0} k

private lemma sum_ulift_uzero {ι : Type 0} [LinearOrder ι] (f : ι → OrderType.{max u v}) :
    sum (fun x : ULift.{u} ι ↦ f x.down) = sum f := by
  rw [sum_def, sum_def]; exact ((sumULiftOrderIso f).trans ULift.orderIso).type_congr

private lemma lift_sum_uzero {ι : Type 0} [LinearOrder ι] (f : ι → OrderType.{0}) :
    lift.{u} (sum f) = sum (fun i : ι ↦ lift.{u} (f i)) := by
  rw [sum_def, ← type_ulift, (uLiftSigmaLexFiberOrderIso fun i ↦ (f i).ToType).type_congr,
    ← sum_type]
  exact sum_congr (OrderIso.refl ι) fun i ↦ by rw [type_ulift, type_toType]; rfl

/-- Reindexing `PaperLib.sum` along an order isomorphism `e : ι₁ ≃o ι₂` leaves the sum
unchanged. -/
theorem sum_comp_orderIso {ι₁ ι₂ : Type v} [LinearOrder ι₁] [LinearOrder ι₂]
    (e : ι₁ ≃o ι₂) (f : ι₂ → OrderType.{u}) :
    sum (fun i : ι₁ ↦ f (e i)) = sum f := sum_congr e fun _ ↦ rfl

/-- Splitting an indexed lexicographic sum over a binary sum `ι₁ ⊕ₗ ι₂` gives the binary sum of the
two component sums. -/
theorem sum_sumLex {ι₁ ι₂ : Type v} [LinearOrder ι₁] [LinearOrder ι₂]
    (f : ι₁ ⊕ₗ ι₂ → OrderType.{u}) :
    sum f = sum (fun i₁ : ι₁ ↦ f (toLex (Sum.inl i₁))) +
      sum (fun i₂ : ι₂ ↦ f (toLex (Sum.inr i₂))) := by
  rw [sum_def, sum_def, sum_def, ← type_lex_sum]
  exact (sumLexSigmaLexOrderIso fun s ↦ (f s).ToType).type_congr

/-- Associativity of nested indexed lexicographic sums on `OrderType`: summing over `Σₗ i : ι, κ i`
equals summing over `i : ι` the inner sums over `κ i`. -/
theorem sum_sigmaLex {ι : Type v} [LinearOrder ι] {κ : ι → Type w} [∀ i, LinearOrder (κ i)]
    (f : (Σₗ i : ι, κ i) → OrderType.{u}) :
    sum f =
      sum (fun i : ι ↦ sum (fun k : κ i ↦ f (toLex ⟨i, k⟩))) := by
  have hinner : (fun i : ι ↦ sum (fun k : κ i ↦ f (toLex ⟨i, k⟩))) =
      fun i : ι ↦ type (Σₗ k : κ i, (f (toLex ⟨i, k⟩)).ToType) := rfl
  rw [sum_def, hinner, sum_type]
  exact (OrderIso.sigmaLexAssoc (γ := fun i k ↦ (f (toLex ⟨i, k⟩)).ToType)).type_congr

/-- Peeling off the last index `Fin.last k` of a `Fin (k + 1)`-indexed sum of order types. -/
theorem sum_fin_succ {k : ℕ} (f : Fin (k + 1) → OrderType.{u}) :
    sum f = sum (fun i : Fin k ↦ f i.castSucc) + f (Fin.last k) := by
  rw [← sum_comp_orderIso (finSuccOrderIsoFinSumLexPUnit k).symm, sum_sumLex,
    sum_unique (ι := PUnit.{1}), lift_uzero]; rfl

/-- A `Fin 3`-indexed sum of order types equals `f 0 + f 1 + f 2`. -/
theorem sum_fin_three (f : Fin 3 → OrderType.{u}) : sum f = f 0 + f 1 + f 2 := by
  rw [sum_fin_succ, sum_fin_two]; rfl

/-- Restricting an indexed sum `PaperLib.sum f` to its nonzero support `{i : ι // f i ≠ 0}` leaves
the sum unchanged. -/
theorem sum_subtype_ne_zero {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    sum (fun i : {i : ι // f i ≠ 0} ↦ f i.1) = sum f := by
  rw [sum_def, sum_def]
  have hne : ∀ (p : Σₗ i : ι, (f i).ToType), f (ofLex p).1 ≠ 0 := fun p h0 ↦
    (by rw [← @type_eq_zero (f (ofLex p).1).ToType, type_toType]; exact h0 :
      IsEmpty (f (ofLex p).1).ToType).false (ofLex p).2
  refine type_congr
    { toFun := fun p ↦ toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
      invFun := fun q ↦ toLex ⟨⟨(ofLex q).1, hne q⟩, (ofLex q).2⟩
      left_inv := fun p ↦ by induction p using Lex.rec with | h p => obtain ⟨⟨_, _⟩, _⟩ := p; rfl
      right_inv := fun q ↦ by induction q using Lex.rec with | h q => obtain ⟨_, _⟩ := q; rfl
      map_rel_iff' := fun {p₁ p₂} ↦ by
        induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨⟨i₁, hi₁⟩, x₁⟩ := p₁; obtain ⟨⟨i₂, hi₂⟩, x₂⟩ := p₂
        change (toLex ⟨i₁, x₁⟩ : Σₗ i, (f i).ToType) ≤ toLex ⟨i₂, x₂⟩ ↔
          (toLex ⟨⟨i₁, hi₁⟩, x₁⟩ : Σₗ j : {i : ι // f i ≠ 0}, (f j.1).ToType) ≤
            toLex ⟨⟨i₂, hi₂⟩, x₂⟩
        by_cases h : i₁ = i₂
        · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
        · have hs : (⟨i₁, hi₁⟩ : {i : ι // f i ≠ 0}) ≠ ⟨i₂, hi₂⟩ :=
            fun he ↦ h (congrArg Subtype.val he)
          rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne hs]; rfl }

/-- A `Fin k`-indexed sum of finite order types `(m i : OrderType.{u})` equals the finite order type
of their natural-number sum `∑ i : Fin k, m i`. -/
theorem sum_fin_natCast {k : ℕ} (m : Fin k → ℕ) :
    sum (fun i : Fin k ↦ (m i : OrderType.{u})) =
      ((∑ i : Fin k, m i : ℕ) : OrderType.{u}) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_fin_succ, ih, Fin.sum_univ_castSucc, Nat.cast_add]

/-- An `ℕ`-indexed sum of positive finite order types `m n ≥ 1` has order type `ω`. -/
theorem sum_nat_pos_natCast {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ m n) :
    sum (fun n : ℕ ↦ (m n : OrderType.{u})) = omega0 := by
  have h0 : sum (fun n : ℕ ↦ (m n : OrderType.{0})) = omega0 := by
    have hfun : (fun n : ℕ ↦ (m n : OrderType.{0})) = fun n : ℕ ↦ type (Fin (m n)) :=
      funext fun n ↦ (type_fin (m n)).symm
    rw [hfun, sum_type, (partialSumOrderIso hm).type_congr, type_nat]
  simpa only [lift_sum_uzero, lift_natCast, lift_omega0] using congrArg (lift.{u}) h0

/-- An `ℕᵒᵈ`-indexed sum of positive finite order types `m n ≥ 1` has order type `ω*`. -/
theorem sum_nat_dual_pos_natCast {m : ℕᵒᵈ → ℕ} (hm : ∀ n, 1 ≤ m n) :
    sum (fun n : ℕᵒᵈ ↦ (m n : OrderType.{u})) = omegaStar := by
  apply dual.injective
  rw [dual_sum, dual_omegaStar]
  have hcongr : sum (fun i : ℕᵒᵈᵒᵈ ↦ dual (m (OrderDual.ofDual i) : OrderType.{u})) =
      sum (fun n : ℕ ↦ (m (OrderDual.toDual n) : OrderType.{u})) :=
    sum_congr (OrderIso.dualDual ℕ).symm fun _ ↦ dual_natCast _
  rw [hcongr]; exact sum_nat_pos_natCast fun n ↦ hm (OrderDual.toDual n)

/-- A `ℤ`-indexed sum of positive finite order types `m z ≥ 1` has order type `ζ`. -/
theorem sum_int_pos_natCast {m : ℤ → ℕ} (hm : ∀ z, 1 ≤ m z) :
    sum (fun z : ℤ ↦ (m z : OrderType.{u})) = zeta := by
  rw [← sum_comp_orderIso intOrderIsoNatDualSumLexNat.symm, sum_sumLex,
    sum_nat_dual_pos_natCast (fun _ ↦ hm _), sum_nat_pos_natCast (fun _ ↦ hm _), ← zeta_def]

/-- Every countable order type `o` (`o.card ≤ ℵ₀`) is either a finite natural-number order type
`n : ℕ` or countably infinite (`o.card = ℵ₀`). -/
theorem eq_natCast_or_card_eq_aleph0_of_card_le_aleph0 {o : OrderType.{u}}
    (ho : o.card ≤ Cardinal.aleph0) : (∃ n : ℕ, o = n) ∨ o.card = Cardinal.aleph0 := by
  rcases lt_or_eq_of_le ho with hlt | heq
  · refine Or.inl ?_
    induction o using inductionOn with | H α =>
    rw [card_type, Cardinal.lt_aleph0_iff_finite] at hlt; cases nonempty_fintype α
    exact ⟨Fintype.card α, by
      rw [((Fintype.orderIsoFinOfCardEq α rfl).symm.trans ULift.orderIso.symm).type_congr,
        type_ulift, lift_type_fin]⟩
  · exact Or.inr heq

/-- Every countably infinite order type at stage `1` of the very discrete hierarchy is `ω`, `ω*`,
or `ζ`. -/
theorem eq_basic_of_card_eq_aleph0_of_isVeryDiscreteAt_one {o : OrderType.{u}}
    (hcard : o.card = Cardinal.aleph0) (ho : IsVeryDiscreteAt 1 o) :
    o = omega0 ∨ o = omegaStar ∨ o = zeta := by
  rcases isVeryDiscreteAt_one_iff.mp ho with ⟨k, rfl⟩ | h | h | h
  · rw [card_natCast] at hcard; exact (Cardinal.natCast_lt_aleph0 (n := k)).ne hcard |>.elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Every order type belonging to any stage `VD_α` of Hausdorff's hierarchy is very discrete (the
hierarchy stabilizes before `ω₁`). -/
theorem IsVeryDiscreteAt.isVeryDiscrete {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : IsVeryDiscrete o := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rcases isVeryDiscreteAt_zero_iff.mp ho with rfl | rfl
    · exact isVeryDiscrete_zero
    · exact isVeryDiscrete_one
  · obtain ⟨ι, inst, hι, f, hf, rfl⟩ := (isVeryDiscreteAt_pos_iff hα).mp ho
    exact @IsVeryDiscrete.sum ι inst hι f fun i ↦ let ⟨β, hβα, hβ⟩ := hf i; ih β hβα hβ

end SumAndCardinality

/-! ### Countably infinite cores strictly below stage `α` (`IsInfiniteCoreBelow`) -/

section InfiniteCoreBelow

/-- An order type `σ : OrderType.{u}` is a *countably infinite core strictly below stage `α`* when
`σ.card = ℵ₀` and `σ ∈ VD_β` for some ordinal `β < α`. -/
@[expose] def IsInfiniteCoreBelow (α : Ordinal.{u}) (σ : OrderType.{u}) : Prop :=
  σ.card = Cardinal.aleph0 ∧ ∃ β < α, IsVeryDiscreteAt β σ

/-- Definitional expansion of `PaperLib.OrderType.IsInfiniteCoreBelow`. -/
theorem isInfiniteCoreBelow_def (α : Ordinal.{u}) (σ : OrderType.{u}) :
    IsInfiniteCoreBelow α σ ↔ σ.card = Cardinal.aleph0 ∧ ∃ β < α, IsVeryDiscreteAt β σ := Iff.rfl

/-- Biconditional characterization of `PaperLib.OrderType.IsInfiniteCoreBelow`. -/
@[grind =] theorem isInfiniteCoreBelow_iff {α : Ordinal.{u}} {σ : OrderType.{u}} :
    IsInfiniteCoreBelow α σ ↔ σ.card = Cardinal.aleph0 ∧ ∃ β < α, IsVeryDiscreteAt β σ := Iff.rfl

/-- Every infinite core below `α` has cardinality `ℵ₀`. -/
theorem IsInfiniteCoreBelow.card_eq_aleph0 {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : σ.card = Cardinal.aleph0 := h.1

/-- Every infinite core below `α` belongs to `VD_β` for some `β < α`. -/
theorem IsInfiniteCoreBelow.exists_lt_isVeryDiscreteAt {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : ∃ β < α, IsVeryDiscreteAt β σ := h.2

/-- Monotonicity of `PaperLib.OrderType.IsInfiniteCoreBelow` in the stage bound `α`. -/
theorem IsInfiniteCoreBelow.mono {α₁ α₂ : Ordinal.{u}} (h₁₂ : α₁ ≤ α₂) {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α₁ σ) : IsInfiniteCoreBelow α₂ σ :=
  ⟨h.1, let ⟨β, hβ, hσ⟩ := h.2; ⟨β, hβ.trans_le h₁₂, hσ⟩⟩

/-- Every infinite core below `α` is very discrete. -/
theorem IsInfiniteCoreBelow.isVeryDiscrete {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : IsVeryDiscrete σ := let ⟨_, _, hσ⟩ := h.2; hσ.isVeryDiscrete

/-- Every infinite core below `α` is scattered. -/
theorem IsInfiniteCoreBelow.isScattered {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : IsScattered σ := h.isVeryDiscrete.isScattered

/-- Every infinite core below `α` has Hausdorff rank strictly less than `α`. -/
theorem IsInfiniteCoreBelow.vdRank_lt {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : vdRank σ < α :=
  let ⟨_, hβ, hσ⟩ := h.2; (vdRank_le_of_isVeryDiscreteAt hσ).trans_lt hβ

/-- Every infinite core below `α` is nonzero. -/
theorem IsInfiniteCoreBelow.ne_zero {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : σ ≠ 0 := by
  rintro rfl; have hc := h.1; rw [card_zero] at hc; exact Cardinal.aleph0_ne_zero hc.symm

/-- Order reversal preserves `PaperLib.OrderType.IsInfiniteCoreBelow`. -/
theorem IsInfiniteCoreBelow.dual {α : Ordinal.{u}} {σ : OrderType.{u}}
    (h : IsInfiniteCoreBelow α σ) : IsInfiniteCoreBelow α (dual σ) :=
  ⟨by rw [card_dual]; exact h.1, let ⟨β, hβ, hσ⟩ := h.2; ⟨β, hβ, hσ.dual⟩⟩

/-- `dual σ` is an infinite core below `α` if and only if `σ` is an infinite core below `α`. -/
@[simp, grind =] theorem isInfiniteCoreBelow_dual {α : Ordinal.{u}} {σ : OrderType.{u}} :
    IsInfiniteCoreBelow α (dual σ) ↔ IsInfiniteCoreBelow α σ :=
  ⟨fun h ↦ dual_dual σ ▸ h.dual, IsInfiniteCoreBelow.dual⟩

/-- For a very discrete order type `σ`, `IsInfiniteCoreBelow α σ` holds iff `σ.card = ℵ₀` and
`vdRank σ < α`. -/
theorem isInfiniteCoreBelow_iff_of_isVeryDiscrete {α : Ordinal.{u}} {σ : OrderType.{u}}
    (hσ : IsVeryDiscrete σ) :
    IsInfiniteCoreBelow α σ ↔ σ.card = Cardinal.aleph0 ∧ vdRank σ < α :=
  and_congr_right fun _ ↦
    ⟨fun ⟨_, hβ, h⟩ ↦ (vdRank_le_of_isVeryDiscreteAt h).trans_lt hβ,
      fun hlt ↦ ⟨vdRank σ, hlt, isVeryDiscreteAt_vdRank hσ⟩⟩

private lemma one_lt_two_ordinal : (1 : Ordinal.{u}) < 2 :=
  (one_add_one_eq_two : (1 : Ordinal.{u}) + 1 = 2) ▸ _root_.Order.lt_succ (1 : Ordinal.{u})

/-- For `2 ≤ α`, `ω` is a countably infinite core strictly below stage `α`. -/
theorem isInfiniteCoreBelow_omega0 {α : Ordinal.{u}} (h2 : 2 ≤ α) :
    IsInfiniteCoreBelow α (omega0 : OrderType.{u}) :=
  ⟨card_omega0, 1, one_lt_two_ordinal.trans_le h2, isVeryDiscreteAt_one_iff.mpr isBasicIndex_omega0⟩

/-- For `2 ≤ α`, `ω*` is a countably infinite core strictly below stage `α`. -/
theorem isInfiniteCoreBelow_omegaStar {α : Ordinal.{u}} (h2 : 2 ≤ α) :
    IsInfiniteCoreBelow α (omegaStar : OrderType.{u}) :=
  ⟨card_omegaStar, 1, one_lt_two_ordinal.trans_le h2,
    isVeryDiscreteAt_one_iff.mpr isBasicIndex_omegaStar⟩

/-- For `2 ≤ α`, `ζ` is a countably infinite core strictly below stage `α`. -/
theorem isInfiniteCoreBelow_zeta {α : Ordinal.{u}} (h2 : 2 ≤ α) :
    IsInfiniteCoreBelow α (zeta : OrderType.{u}) :=
  ⟨card_zeta, 1, one_lt_two_ordinal.trans_le h2, isVeryDiscreteAt_one_iff.mpr isBasicIndex_zeta⟩

end InfiniteCoreBelow

/-! ### Infinite normal-form decomposition (`\label{lem:ord-vd-infinite-normal-form}`) -/

section InfiniteNormalForm

private lemma exists_uzero_isBasicIndex_sum {ι_u : Type u} [LinearOrder ι_u]
    (hι : IsBasicIndex (type ι_u)) (f : ι_u → OrderType.{u}) :
    ∃ (J : Type 0) (inst : LinearOrder J), IsBasicIndex (@type J inst) ∧
      ∃ g : J → OrderType.{u},
        (∀ j : J, ∃ i : ι_u, g j = f i) ∧ sum f = @sum J inst g := by
  have hcase : ∀ (J : Type 0) [LinearOrder J], IsBasicIndex (type J) →
      type (ULift.{u} J) = type ι_u →
      ∃ (J' : Type 0) (inst : LinearOrder J'), IsBasicIndex (@type J' inst) ∧
        ∃ g : J' → OrderType.{u},
          (∀ j : J', ∃ i : ι_u, g j = f i) ∧ sum f = @sum J' inst g := by
    intro J _ hJ hEq; obtain ⟨e⟩ := type_eq_type.mp hEq
    refine ⟨J, inferInstance, hJ, fun j ↦ f (e (ULift.up j)), fun j ↦ ⟨e (ULift.up j), rfl⟩, ?_⟩
    rw [← sum_comp_orderIso e]; exact sum_ulift_uzero.{u, u} (fun j ↦ f (e (ULift.up j)))
  rcases hι with ⟨k, hk⟩ | h | h | h
  · exact hcase (Fin k) (isBasicIndex_type_fin k) (by rw [type_ulift, lift_type_fin, hk])
  · exact hcase ℕ isBasicIndex_type_nat (by rw [type_ulift, ← omega0, h])
  · exact hcase ℕᵒᵈ isBasicIndex_type_nat_dual
      (by rw [type_ulift, type_nat_dual, lift_omegaStar, h])
  · exact hcase ℤ isBasicIndex_type_int (by rw [type_ulift, lift_type_int, h])

private lemma nonempty_basicIndex_four_way {ι : Type 0} [LinearOrder ι] [Nonempty ι]
    (hι : IsBasicIndex (type ι)) :
    (∃ m : ℕ, Nonempty (Fin (m + 1) ≃o ι)) ∨
      Nonempty (ℕ ≃o ι) ∨ Nonempty (ℕᵒᵈ ≃o ι) ∨ Nonempty (ℤ ≃o ι) := by
  rcases hι with ⟨k, hk⟩ | h | h | h
  · cases k with
    | zero => simp at hk
    | succ m => rw [← type_fin (m + 1), type_eq_type] at hk; exact Or.inl ⟨m, ⟨hk.some.symm⟩⟩
  · rw [← type_nat, type_eq_type] at h; exact Or.inr (Or.inl ⟨h.some.symm⟩)
  · rw [← type_nat_dual, type_eq_type] at h; exact Or.inr (Or.inr (Or.inl ⟨h.some.symm⟩))
  · rw [← type_int, type_eq_type] at h; exact Or.inr (Or.inr (Or.inr ⟨h.some.symm⟩))

private lemma sum_pos_natCast_of_isBasicIndex {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) {m : J → ℕ} (hm : ∀ j, 1 ≤ m j) :
    (∃ n : ℕ, sum (fun j : J ↦ (m j : OrderType.{u})) = n) ∨
      sum (fun j : J ↦ (m j : OrderType.{u})) = omega0 ∨
      sum (fun j : J ↦ (m j : OrderType.{u})) = omegaStar ∨
      sum (fun j : J ↦ (m j : OrderType.{u})) = zeta := by
  rcases hJ with ⟨k, hk⟩ | h | h | h
  · rw [← type_fin k, type_eq_type] at hk; obtain ⟨e⟩ := hk
    exact Or.inl ⟨∑ i : Fin k, m (e.symm i), by rw [← sum_comp_orderIso e.symm, sum_fin_natCast]⟩
  · rw [← type_nat, type_eq_type] at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inl (by
      rw [← sum_comp_orderIso e.symm, sum_nat_pos_natCast (fun n ↦ hm (e.symm n))]))
  · rw [← type_nat_dual, type_eq_type] at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl (by
      rw [← sum_comp_orderIso e.symm, sum_nat_dual_pos_natCast (fun n ↦ hm (e.symm n))])))
  · rw [← type_int, type_eq_type] at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (by
      rw [← sum_comp_orderIso e.symm, sum_int_pos_natCast (fun z ↦ hm (e.symm z))])))

private lemma sum_natCast_of_finite {J : Type 0} [LinearOrder J] [Finite J] (m : J → ℕ) :
    ∃ n : ℕ, sum (fun j : J ↦ (m j : OrderType.{u})) = n := by
  cases nonempty_fintype J
  let e : Fin (Fintype.card J) ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  exact ⟨∑ i : Fin (Fintype.card J), m (e i), by rw [← sum_comp_orderIso e, sum_fin_natCast]⟩

private lemma sum_eq_min_add_sum_gt {ι : Type 0} [LinearOrder ι] {m : ι} (hm : ∀ i : ι, m ≤ i)
    (f : ι → OrderType.{u}) :
    sum f = f m + sum (fun i : {i : ι // m < i} ↦ f i.1) := by
  let A : Set ι := {i : ι | i ≤ m}; let B : Set ι := {i : ι | m < i}
  have hcov : ∀ i : ι, i ∈ A ∨ i ∈ B := fun i ↦ le_or_gt i m
  have hlt : ∀ a ∈ A, ∀ b ∈ B, a < b := fun _ ha _ hb ↦ lt_of_le_of_lt ha hb
  let huniq : Unique ↥A := ⟨⟨⟨m, le_rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (le_antisymm hi (hm i))⟩
  rw [← sum_comp_orderIso (convexSplitOrderIso hcov hlt), sum_sumLex]
  have hA := @sum_unique ↥A _ huniq (fun a : ↥A ↦ f a.1)
  simp only [convexSplitOrderIso_inl, convexSplitOrderIso_inr]; rw [hA, lift_uzero]; rfl

private lemma sum_eq_sum_lt_add_max {ι : Type 0} [LinearOrder ι] {M : ι} (hM : ∀ i : ι, i ≤ M)
    (f : ι → OrderType.{u}) :
    sum f = sum (fun i : {i : ι // i < M} ↦ f i.1) + f M := by
  let A : Set ι := {i : ι | i < M}; let B : Set ι := {i : ι | M ≤ i}
  have hcov : ∀ i : ι, i ∈ A ∨ i ∈ B := fun i ↦ lt_or_ge i M
  have hlt : ∀ a ∈ A, ∀ b ∈ B, a < b := fun _ ha _ hb ↦ lt_of_lt_of_le ha hb
  let huniq : Unique ↥B := ⟨⟨⟨M, le_rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (le_antisymm (hM i) hi)⟩
  rw [← sum_comp_orderIso (convexSplitOrderIso hcov hlt), sum_sumLex]
  have hB := @sum_unique ↥B _ huniq (fun b : ↥B ↦ f b.1)
  simp only [convexSplitOrderIso_inl, convexSplitOrderIso_inr]; rw [hB, lift_uzero]; rfl

private noncomputable def midPredecessorSet {J : Type 0} [LinearOrder J] (I₀ : Set J) (ℓ : ↥I₀) :
    Set J := {j : J | (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ j < ℓ.1 ∧ ∀ ℓ' ∈ I₀, ℓ' < ℓ.1 → ℓ' < j}

private lemma midPredecessorSet_finite {J : Type 0} [LinearOrder J] (hJ : IsBasicIndex (type J))
    (I₀ : Set J) (ℓ : ↥I₀) : (midPredecessorSet I₀ ℓ).Finite := by
  by_cases hne : (midPredecessorSet I₀ ℓ).Nonempty
  · obtain ⟨j₀, ⟨ℓ₁, hℓ₁, hℓ₁_le⟩, hj₀_lt, _⟩ := hne
    exact (hJ.finite_Ioo ℓ₁ ℓ.1).subset fun j hj ↦
      ⟨hj.2.2 ℓ₁ hℓ₁ (lt_of_le_of_lt hℓ₁_le hj₀_lt), hj.2.1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma midPredecessorSet_not_mem {J : Type 0} [LinearOrder J] (I₀ : Set J) (ℓ : ↥I₀)
    {j : J} (hj : j ∈ midPredecessorSet I₀ ℓ) : j ∉ I₀ :=
  fun hjI ↦ lt_irrefl j (hj.2.2 j hjI hj.2.1)

private noncomputable def midReassocOrderIso {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) (I₀ : Set J) :
    (Σₗ ℓ : ↥I₀, ↥(midPredecessorSet I₀ ℓ) ⊕ₗ PUnit.{1}) ≃o
      {j : J // (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ (∃ ℓ₂ ∈ I₀, j ≤ ℓ₂)} :=
  let Jmid : Set J := {j : J | (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ (∃ ℓ₂ ∈ I₀, j ≤ ℓ₂)}
  let ψ : (Σₗ ℓ : ↥I₀, ↥(midPredecessorSet I₀ ℓ) ⊕ₗ PUnit.{1}) → ↥Jmid := fun p ↦
    match ofLex (ofLex p).2 with
    | Sum.inl j => ⟨j.1, ⟨j.2.1, ⟨(ofLex p).1.1, (ofLex p).1.2, j.2.2.1.le⟩⟩⟩
    | Sum.inr _ =>
      ⟨(ofLex p).1.1, ⟨⟨(ofLex p).1.1, (ofLex p).1.2, le_rfl⟩,
        ⟨(ofLex p).1.1, (ofLex p).1.2, le_rfl⟩⟩⟩
  StrictMono.orderIsoOfSurjective ψ
    (fun p₁ p₂ hp ↦ by
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨ℓ₁, s₁⟩ := p₁; obtain ⟨ℓ₂, s₂⟩ := p₂
      by_cases hℓ_eq : ℓ₁ = ℓ₂
      · subst hℓ_eq
        have hs : s₁ < s₂ := sigmaLex_mk_lt_mk_iff.mp hp
        induction s₁ using Lex.rec with | h s₁ =>
        induction s₂ using Lex.rec with | h s₂ =>
        rcases s₁ with j₁ | ⟨⟩ <;> rcases s₂ with j₂ | ⟨⟩
        · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hs))
        · exact Subtype.coe_lt_coe.mp j₁.2.2.1
        · exact (not_lt_of_gt (Sum.Lex.inl_lt_inr j₂ PUnit.unit) hs).elim
        · exact (lt_irrefl _ (Sum.Lex.inr_lt_inr_iff.mp hs)).elim
      · have hℓ : ℓ₁ < ℓ₂ := (sigmaLex_mk_lt_mk_iff_of_ne hℓ_eq).mp hp
        have hle₁ : (ψ (toLex ⟨ℓ₁, s₁⟩)).1 ≤ ℓ₁.1 := by
          induction s₁ using Lex.rec with | h s₁ =>
          rcases s₁ with j₁ | ⟨⟩
          · exact j₁.2.2.1.le
          · exact le_rfl
        have hlt₂ : ℓ₁.1 < (ψ (toLex ⟨ℓ₂, s₂⟩)).1 := by
          induction s₂ using Lex.rec with | h s₂ =>
          rcases s₂ with j₂ | ⟨⟩
          · exact j₂.2.2.2 ℓ₁.1 ℓ₁.2 hℓ
          · exact hℓ
        exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt hle₁ hlt₂))
    (fun ⟨j, ⟨ℓ₁, hℓ₁, hℓ₁_le⟩, ⟨ℓ₂, hℓ₂, hj_le_ℓ₂⟩⟩ ↦ by
      by_cases hjI : j ∈ I₀
      · exact ⟨toLex ⟨⟨j, hjI⟩, toLex (Sum.inr PUnit.unit)⟩, rfl⟩
      · have hS_fin : (I₀ ∩ Set.Icc j ℓ₂).Finite :=
          (hJ.finite_Icc j ℓ₂).subset Set.inter_subset_right
        have hS_ne : hS_fin.toFinset.Nonempty :=
          ⟨ℓ₂, hS_fin.mem_toFinset.mpr ⟨hℓ₂, hj_le_ℓ₂, le_rfl⟩⟩
        let ℓ₀ : J := hS_fin.toFinset.min' hS_ne
        have hℓ₀_mem : ℓ₀ ∈ I₀ ∩ Set.Icc j ℓ₂ :=
          hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
        have hj_lt_ℓ₀ : j < ℓ₀ := lt_of_le_of_ne hℓ₀_mem.2.1 fun heq ↦ hjI (heq ▸ hℓ₀_mem.1)
        have hmin : ∀ ℓ' ∈ I₀, ℓ' < ℓ₀ → ℓ' < j := fun ℓ' hℓ' hlt ↦ by
          by_contra hge
          exact not_le_of_gt hlt (Finset.min'_le _ ℓ'
            (hS_fin.mem_toFinset.mpr ⟨hℓ', not_lt.mp hge, hlt.le.trans hℓ₀_mem.2.2⟩))
        exact ⟨toLex ⟨⟨ℓ₀, hℓ₀_mem.1⟩,
          toLex (Sum.inl ⟨j, ⟨⟨ℓ₁, hℓ₁, hℓ₁_le⟩, hj_lt_ℓ₀, hmin⟩⟩)⟩, rfl⟩)

@[simp] private lemma midReassocOrderIso_inl_val {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) (I₀ : Set J) (ℓ : ↥I₀) (j : ↥(midPredecessorSet I₀ ℓ)) :
    (midReassocOrderIso hJ I₀ (toLex ⟨ℓ, toLex (Sum.inl j)⟩)).1 = j.1 := rfl

@[simp] private lemma midReassocOrderIso_inr_val {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) (I₀ : Set J) (ℓ : ↥I₀) (u : PUnit.{1}) :
    (midReassocOrderIso hJ I₀ (toLex ⟨ℓ, toLex (Sum.inr u)⟩)).1 = ℓ.1 := rfl

private lemma sum_split_left_mid_right {J : Type 0} [LinearOrder J]
    {I₀ : Set J} (hI₀ : Nonempty ↥I₀) (σ : J → OrderType.{u}) :
    sum σ =
      sum (fun x : ↥{j : J | ∀ ℓ ∈ I₀, j < ℓ} ↦ σ x.1) +
        sum
          (fun x : ↥{j : J | (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ (∃ ℓ₂ ∈ I₀, j ≤ ℓ₂)} ↦ σ x.1) +
          sum (fun x : ↥{j : J | ∀ ℓ ∈ I₀, ℓ < j} ↦ σ x.1) := by
  let Jlt : Set J := {j : J | ∀ ℓ ∈ I₀, j < ℓ}; let Jge : Set J := {j : J | ∃ ℓ ∈ I₀, ℓ ≤ j}
  let Jmid : Set J := {j : J | (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ (∃ ℓ₂ ∈ I₀, j ≤ ℓ₂)}
  let Jgt : Set J := {j : J | ∀ ℓ ∈ I₀, ℓ < j}; obtain ⟨⟨ℓ_wit, hℓ_wit⟩⟩ := hI₀
  have hcov₁ : ∀ j : J, j ∈ Jlt ∨ j ∈ Jge := fun j ↦ by
    by_cases h : ∃ ℓ ∈ I₀, ℓ ≤ j
    · exact Or.inr h
    · push Not at h; exact Or.inl h
  have hlt₁ : ∀ a ∈ Jlt, ∀ b ∈ Jge, a < b := fun _ ha _ ⟨ℓ, hℓ, hle⟩ ↦ (ha ℓ hℓ).trans_le hle
  have hcov₂ : ∀ x : ↥Jge, x.1 ∈ Jmid ∨ x.1 ∈ Jgt := fun x ↦ by
    by_cases h : ∃ ℓ₂ ∈ I₀, x.1 ≤ ℓ₂
    · exact Or.inl ⟨x.2, h⟩
    · push Not at h; exact Or.inr h
  have hsplit₁ : sum σ =
      sum (fun x : ↥Jlt ↦ σ x.1) + sum (fun x : ↥Jge ↦ σ x.1) := by
    rw [← sum_comp_orderIso (convexSplitOrderIso hcov₁ hlt₁), sum_sumLex]
    simp only [convexSplitOrderIso_inl, convexSplitOrderIso_inr]
  let Amid : Set ↥Jge := {x : ↥Jge | x.1 ∈ Jmid}; let Bgt : Set ↥Jge := {x : ↥Jge | x.1 ∈ Jgt}
  have hlt₂ : ∀ a ∈ Amid, ∀ b ∈ Bgt, a < b := fun _ ⟨_, ⟨ℓ₂, hℓ₂, hle⟩⟩ _ hb ↦
    Subtype.coe_lt_coe.mp (hle.trans_lt (hb ℓ₂ hℓ₂))
  have hsplit₂ : sum (fun x : ↥Jge ↦ σ x.1) =
      sum (fun x : ↥Jmid ↦ σ x.1) + sum (fun x : ↥Jgt ↦ σ x.1) := by
    rw [← sum_comp_orderIso (convexSplitOrderIso hcov₂ hlt₂), sum_sumLex]
    simp only [convexSplitOrderIso_inl, convexSplitOrderIso_inr]
    let eMid : ↥Jmid ≃o ↥Amid :=
      ⟨⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let eGt : ↥Jgt ≃o ↥Bgt :=
      ⟨⟨fun y ↦ ⟨⟨y.1, ⟨ℓ_wit, hℓ_wit, (y.2 ℓ_wit hℓ_wit).le⟩⟩, y.2⟩, fun x ↦ ⟨x.1.1, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    rw [← sum_comp_orderIso eMid, ← sum_comp_orderIso eGt]; rfl
  rw [hsplit₁, hsplit₂, add_assoc]

private lemma exists_min_and_tail_max_of_left_tail {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) {I₀ : Set J} (hI₀ : Nonempty ↥I₀)
    (hJlt : Nonempty ↥{j : J | ∀ ℓ ∈ I₀, j < ℓ}) :
    (∃ m : ↥I₀, ∀ x : ↥I₀, m ≤ x) ∧
      ((∃ k : ℕ, 1 ≤ k ∧ type ↥{j : J | ∀ ℓ ∈ I₀, j < ℓ} = k) ∨
        type ↥{j : J | ∀ ℓ ∈ I₀, j < ℓ} = omegaStar) := by
  obtain ⟨⟨ℓ₀, hℓ₀⟩⟩ := hI₀; obtain ⟨⟨j₀, hj₀⟩⟩ := hJlt
  have hS_fin : (I₀ ∩ Set.Icc j₀ ℓ₀).Finite :=
    (hJ.finite_Icc j₀ ℓ₀).subset Set.inter_subset_right
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨ℓ₀, hS_fin.mem_toFinset.mpr ⟨hℓ₀, (hj₀ ℓ₀ hℓ₀).le, le_rfl⟩⟩
  let ℓ_min : J := hS_fin.toFinset.min' hS_ne
  have hℓ_min_mem : ℓ_min ∈ I₀ ∩ Set.Icc j₀ ℓ₀ :=
    hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
  have hmin : ∀ x : ↥I₀, (⟨ℓ_min, hℓ_min_mem.1⟩ : ↥I₀) ≤ x := fun ⟨x, hx⟩ ↦
    (le_or_gt x ℓ₀).elim
      (fun hx_le ↦ Finset.min'_le _ x (hS_fin.mem_toFinset.mpr ⟨hx, (hj₀ x hx).le, hx_le⟩))
      (fun hx_gt ↦ hℓ_min_mem.2.2.trans hx_gt.le)
  let Jlt : Set J := {j : J | ∀ ℓ ∈ I₀, j < ℓ}
  have hT_fin : (Jlt ∩ Set.Icc j₀ ℓ₀).Finite :=
    (hJ.finite_Icc j₀ ℓ₀).subset Set.inter_subset_right
  have hT_ne : hT_fin.toFinset.Nonempty :=
    ⟨j₀, hT_fin.mem_toFinset.mpr ⟨hj₀, le_rfl, (hj₀ ℓ₀ hℓ₀).le⟩⟩
  let j_max : J := hT_fin.toFinset.max' hT_ne
  have hj_max_mem : j_max ∈ Jlt ∩ Set.Icc j₀ ℓ₀ :=
    hT_fin.mem_toFinset.mp (Finset.max'_mem _ hT_ne)
  have hmax : ∃ M : ↥Jlt, ∀ x : ↥Jlt, x ≤ M :=
    ⟨⟨j_max, hj_max_mem.1⟩, fun ⟨x, hx⟩ ↦ (le_or_gt x j₀).elim
      (fun hx_le ↦ hx_le.trans hj_max_mem.2.1)
      (fun hx_gt ↦ Finset.le_max' _ x (hT_fin.mem_toFinset.mpr ⟨hx, hx_gt.le, (hx ℓ₀ hℓ₀).le⟩))⟩
  exact ⟨⟨⟨ℓ_min, hℓ_min_mem.1⟩, hmin⟩,
    (hJ.subtype Jlt).eq_pos_natCast_or_omegaStar_of_exists_max hmax⟩

private lemma exists_max_and_tail_min_of_right_tail {J : Type 0} [LinearOrder J]
    (hJ : IsBasicIndex (type J)) {I₀ : Set J} (hI₀ : Nonempty ↥I₀)
    (hJgt : Nonempty ↥{j : J | ∀ ℓ ∈ I₀, ℓ < j}) :
    (∃ M : ↥I₀, ∀ x : ↥I₀, x ≤ M) ∧
      ((∃ k : ℕ, 1 ≤ k ∧ type ↥{j : J | ∀ ℓ ∈ I₀, ℓ < j} = k) ∨
        type ↥{j : J | ∀ ℓ ∈ I₀, ℓ < j} = omega0) := by
  obtain ⟨⟨ℓ₀, hℓ₀⟩⟩ := hI₀; obtain ⟨⟨j₁, hj₁⟩⟩ := hJgt
  have hS_fin : (I₀ ∩ Set.Icc ℓ₀ j₁).Finite :=
    (hJ.finite_Icc ℓ₀ j₁).subset Set.inter_subset_right
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨ℓ₀, hS_fin.mem_toFinset.mpr ⟨hℓ₀, le_rfl, (hj₁ ℓ₀ hℓ₀).le⟩⟩
  let ℓ_max : J := hS_fin.toFinset.max' hS_ne
  have hℓ_max_mem : ℓ_max ∈ I₀ ∩ Set.Icc ℓ₀ j₁ :=
    hS_fin.mem_toFinset.mp (Finset.max'_mem _ hS_ne)
  have hmax : ∀ x : ↥I₀, x ≤ (⟨ℓ_max, hℓ_max_mem.1⟩ : ↥I₀) := fun ⟨x, hx⟩ ↦
    (le_or_gt ℓ₀ x).elim
      (fun hx_ge ↦ Finset.le_max' _ x (hS_fin.mem_toFinset.mpr ⟨hx, hx_ge, (hj₁ x hx).le⟩))
      (fun hx_lt ↦ hx_lt.le.trans hℓ_max_mem.2.1)
  let Jgt : Set J := {j : J | ∀ ℓ ∈ I₀, ℓ < j}
  have hT_fin : (Jgt ∩ Set.Icc ℓ₀ j₁).Finite :=
    (hJ.finite_Icc ℓ₀ j₁).subset Set.inter_subset_right
  have hT_ne : hT_fin.toFinset.Nonempty :=
    ⟨j₁, hT_fin.mem_toFinset.mpr ⟨hj₁, (hj₁ ℓ₀ hℓ₀).le, le_rfl⟩⟩
  let j_min : J := hT_fin.toFinset.min' hT_ne
  have hj_min_mem : j_min ∈ Jgt ∩ Set.Icc ℓ₀ j₁ :=
    hT_fin.mem_toFinset.mp (Finset.min'_mem _ hT_ne)
  have hmin : ∃ m : ↥Jgt, ∀ x : ↥Jgt, m ≤ x :=
    ⟨⟨j_min, hj_min_mem.1⟩, fun ⟨x, hx⟩ ↦ (le_or_gt j₁ x).elim
      (fun hx_ge ↦ hj_min_mem.2.2.trans hx_ge)
      (fun hx_lt ↦ Finset.min'_le _ x (hT_fin.mem_toFinset.mpr ⟨hx, (hx ℓ₀ hℓ₀).le, hx_lt.le⟩))⟩
  exact ⟨⟨⟨ℓ_max, hℓ_max_mem.1⟩, hmax⟩,
    (hJ.subtype Jgt).eq_pos_natCast_or_omega0_of_exists_min hmin⟩

private lemma absorb_left_tail {α : Ordinal.{u}} (h2 : 2 ≤ α)
    {I₀ : Type 0} [LinearOrder I₀] [Nonempty I₀] (hI₀ : IsBasicIndex (type I₀))
    (h0 : I₀ → ℕ) {core₀ : I₀ → OrderType.{u}}
    (hcore₀ : ∀ i : I₀, IsInfiniteCoreBelow α (core₀ i)) {σ_lt : OrderType.{u}}
    (h_lt : σ_lt = 0 ∨ ((∃ m : I₀, ∀ i : I₀, m ≤ i) ∧
      ((∃ n : ℕ, σ_lt = n) ∨ σ_lt = omegaStar))) :
    ∃ (I₁ : Type 0) (inst₁ : LinearOrder I₁) (_ : Nonempty I₁),
      IsBasicIndex (@type I₁ inst₁) ∧
        ((∃ M : I₀, ∀ i : I₀, i ≤ M) → ∃ M₁ : I₁, ∀ i : I₁, @LE.le I₁ inst₁.toLE i M₁) ∧
          ∃ (h₁ : I₁ → ℕ) (core₁ : I₁ → OrderType.{u}),
            (∀ i : I₁, IsInfiniteCoreBelow α (core₁ i)) ∧
              σ_lt + sum (fun i : I₀ ↦ (h0 i : OrderType.{u}) + core₀ i) =
                @sum I₁ inst₁ (fun i : I₁ ↦ (h₁ i : OrderType.{u}) + core₁ i) := by
  classical
  rcases h_lt with rfl | ⟨⟨m, hm⟩, ⟨n, rfl⟩ | rfl⟩
  · exact ⟨I₀, inferInstance, inferInstance, hI₀, id, h0, core₀, hcore₀, zero_add _⟩
  · let h₁ : I₀ → ℕ := fun i ↦ if i = m then n + h0 i else h0 i
    refine ⟨I₀, inferInstance, inferInstance, hI₀, id, h₁, core₀, hcore₀, ?_⟩
    rw [sum_eq_min_add_sum_gt hm, sum_eq_min_add_sum_gt hm, ← add_assoc]
    have hhead : (n : OrderType.{u}) + ((h0 m : OrderType.{u}) + core₀ m) =
        (h₁ m : OrderType.{u}) + core₀ m := by simp [h₁, Nat.cast_add, add_assoc]
    rw [hhead]; congr 1; exact sum_congr (OrderIso.refl _) fun i ↦ by simp [h₁, i.2.ne']
  · let I₁ := PUnit.{1} ⊕ₗ I₀
    have hI₁_bi : IsBasicIndex (type I₁) := by
      rcases hI₀.eq_pos_natCast_or_omega0_of_exists_min ⟨m, hm⟩ with ⟨k, _, hk⟩ | hk
      · rw [type_lex_sum, type_of_unique, hk, ← Nat.cast_one, ← Nat.cast_add]
        exact isBasicIndex_natCast (1 + k)
      · rw [type_lex_sum, type_of_unique, hk, one_add_omega0]; exact isBasicIndex_omega0
    have hmax_imp : (∃ M : I₀, ∀ i : I₀, i ≤ M) → ∃ M₁ : I₁, ∀ i : I₁, i ≤ M₁ := by
      rintro ⟨M, hM⟩; refine ⟨toLex (Sum.inr M), fun s ↦ ?_⟩
      induction s using Lex.rec with | h s =>
      rcases s with ⟨⟩ | i
      · exact Sum.Lex.inl_le_inr PUnit.unit M
      · exact Sum.Lex.inr_le_inr_iff.mpr (hM i)
    let h₁ : I₁ → ℕ := fun s ↦ match ofLex s with | Sum.inl _ => 0 | Sum.inr i => h0 i
    let core₁ : I₁ → OrderType.{u} := fun s ↦ match ofLex s with
      | Sum.inl _ => omegaStar | Sum.inr i => core₀ i
    have hcore₁ : ∀ s : I₁, IsInfiniteCoreBelow α (core₁ s) := fun s ↦ by
      induction s using Lex.rec with | h s =>
      rcases s with ⟨⟩ | i
      · exact isInfiniteCoreBelow_omegaStar h2
      · exact hcore₀ i
    refine ⟨I₁, inferInstance, ⟨toLex (Sum.inl PUnit.unit)⟩, hI₁_bi, hmax_imp, h₁, core₁,
      hcore₁, ?_⟩
    rw [sum_sumLex, sum_unique (ι := PUnit.{1}), lift_uzero]
    simp only [h₁, core₁, ofLex_toLex, Nat.cast_zero, zero_add]

private lemma absorb_right_tail {α : Ordinal.{u}} (h2 : 2 ≤ α)
    {I₁ : Type 0} [LinearOrder I₁] [Nonempty I₁] (hI₁ : IsBasicIndex (type I₁))
    (h₁ : I₁ → ℕ) {core₁ : I₁ → OrderType.{u}}
    (hcore₁ : ∀ i : I₁, IsInfiniteCoreBelow α (core₁ i)) {σ_gt : OrderType.{u}}
    (h_gt : σ_gt = 0 ∨ ((∃ M : I₁, ∀ i : I₁, i ≤ M) ∧
      ((∃ n : ℕ, σ_gt = n) ∨ σ_gt = omega0))) :
    ∃ (I' : Type 0) (inst' : LinearOrder I') (_ : Nonempty I'),
      IsBasicIndex (@type I' inst') ∧
        ∃ (h k : I' → ℕ) (core : I' → OrderType.{u}),
          (∀ i : I', IsInfiniteCoreBelow α (core i)) ∧
            sum (fun i : I₁ ↦ (h₁ i : OrderType.{u}) + core₁ i) + σ_gt =
              @sum I' inst'
                (fun i : I' ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u})) := by
  classical
  rcases h_gt with rfl | ⟨⟨M, hM⟩, ⟨n, rfl⟩ | rfl⟩
  · refine ⟨I₁, inferInstance, inferInstance, hI₁, h₁, fun _ ↦ 0, core₁, hcore₁, ?_⟩
    rw [add_zero]; exact sum_congr (OrderIso.refl _) fun _ ↦ by simp
  · let k : I₁ → ℕ := fun i ↦ if i = M then n else 0
    refine ⟨I₁, inferInstance, inferInstance, hI₁, h₁, k, core₁, hcore₁, ?_⟩
    rw [sum_eq_sum_lt_add_max hM, sum_eq_sum_lt_add_max hM, add_assoc]
    simp only [k, ↓reduceIte]; congr 1
    exact sum_congr (OrderIso.refl _) fun ⟨i, hi⟩ ↦ by simp [hi.ne]
  · let I' := I₁ ⊕ₗ PUnit.{1}
    have hI'_bi : IsBasicIndex (type I') := by
      rcases hI₁.eq_pos_natCast_or_omegaStar_of_exists_max ⟨M, hM⟩ with ⟨r, _, hr⟩ | hr
      · rw [type_lex_sum, hr, type_of_unique, ← Nat.cast_one, ← Nat.cast_add]
        exact isBasicIndex_natCast (r + 1)
      · rw [type_lex_sum, hr, type_of_unique, omegaStar_add_one]; exact isBasicIndex_omegaStar
    let h : I' → ℕ := fun s ↦ match ofLex s with | Sum.inl i => h₁ i | Sum.inr _ => 0
    let k : I' → ℕ := fun _ ↦ 0
    let core : I' → OrderType.{u} := fun s ↦ match ofLex s with
      | Sum.inl i => core₁ i | Sum.inr _ => omega0
    have hcore : ∀ s : I', IsInfiniteCoreBelow α (core s) := fun s ↦ by
      induction s using Lex.rec with | h s =>
      rcases s with i | ⟨⟩
      · exact hcore₁ i
      · exact isInfiniteCoreBelow_omega0 h2
    refine ⟨I', inferInstance, ⟨toLex (Sum.inr PUnit.unit)⟩, hI'_bi, h, k, core, hcore, ?_⟩
    rw [sum_sumLex, sum_unique (ι := PUnit.{1}), lift_uzero]
    simp only [h, k, core, ofLex_toLex, Nat.cast_zero, add_zero, zero_add]

/-- **Infinite Normal-Form Decomposition (General Basic-Index Form)**: every countably infinite
order type `ξ` (`ξ.card = ℵ₀`) at hierarchy stage `α ≥ 2` is either one of the three basic chains
`ω`, `ω*`, `ζ`, or a nonempty basic-indexed lexicographic sum
`∑_{i ∈ ι} (h i + core i + k i)` of finite spacers `h i, k i : ℕ` around countably infinite cores
`core i` strictly below stage `α`. -/
theorem IsVeryDiscreteAt.eq_basic_or_exists_spacer_sum {α : Ordinal.{u}} {ξ : OrderType.{u}}
    (hξ : IsVeryDiscreteAt α ξ) (h2 : 2 ≤ α) (hcard : ξ.card = Cardinal.aleph0) :
    (ξ = omega0 ∨ ξ = omegaStar ∨ ξ = zeta) ∨
      ∃ (ι : Type 0) (inst : LinearOrder ι) (_ : Nonempty ι),
        IsBasicIndex (@type ι inst) ∧
          ∃ (h k : ι → ℕ) (core : ι → OrderType.{u}),
            (∀ i : ι, IsInfiniteCoreBelow α (core i)) ∧
              ξ = @sum ι inst
                (fun i : ι ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u})) := by
  classical
  have hα_pos : (0 : Ordinal.{u}) < α := (zero_lt_one.trans one_lt_two_ordinal).trans_le h2
  obtain ⟨ι₀, inst₀, hι₀, f₀, hf₀, rfl⟩ := (isVeryDiscreteAt_pos_iff hα_pos).mp hξ
  let ι_nz : Type u := {i : ι₀ // f₀ i ≠ 0}
  have hι_nz : IsBasicIndex (type ι_nz) := hι₀.subtype {i : ι₀ | f₀ i ≠ 0}
  have hsum_nz : @sum ι₀ inst₀ f₀ = sum (fun x : ι_nz ↦ f₀ x.1) :=
    (@sum_subtype_ne_zero ι₀ inst₀ f₀).symm
  obtain ⟨J, instJ, hJ, σ, hσ_orig, hsumJ⟩ :=
    exists_uzero_isBasicIndex_sum hι_nz (fun x : ι_nz ↦ f₀ x.1)
  let _ : LinearOrder J := instJ
  have hξ_eq : @sum ι₀ inst₀ f₀ = sum σ := hsum_nz.trans hsumJ
  have hσ_ne : ∀ j : J, σ j ≠ 0 := fun j ↦ let ⟨x, hx⟩ := hσ_orig j; hx ▸ x.2
  have hσ_vd : ∀ j : J, ∃ β < α, IsVeryDiscreteAt β (σ j) := fun j ↦
    let ⟨x, hx⟩ := hσ_orig j; hx ▸ hf₀ x.1
  have hσ_dichot : ∀ j : J, (∃ m : ℕ, 1 ≤ m ∧ σ j = m) ∨ (σ j).card = Cardinal.aleph0 := fun j ↦ by
    obtain ⟨β, -, hβ⟩ := hσ_vd j
    rcases eq_natCast_or_card_eq_aleph0_of_card_le_aleph0 hβ.card_le_aleph0 with ⟨m, hm⟩ | hinf
    · refine Or.inl ⟨m, ?_, hm⟩
      cases m with
      | zero => exact (hσ_ne j (by simpa using hm)).elim
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
    · exact Or.inr hinf
  let I₀ : Set J := {j : J | (σ j).card = Cardinal.aleph0}
  by_cases hI₀_ne : Nonempty ↥I₀
  · refine Or.inr ?_
    let Jlt : Set J := {j : J | ∀ ℓ ∈ I₀, j < ℓ}
    let Jmid : Set J := {j : J | (∃ ℓ₁ ∈ I₀, ℓ₁ ≤ j) ∧ (∃ ℓ₂ ∈ I₀, j ≤ ℓ₂)}
    let Jgt : Set J := {j : J | ∀ ℓ ∈ I₀, ℓ < j}
    have hsum_three := sum_split_left_mid_right hI₀_ne σ
    have hm_ex : ∀ j : J, j ∉ I₀ → ∃ m : ℕ, 1 ≤ m ∧ σ j = m := fun j hj ↦
      (hσ_dichot j).resolve_right hj
    have hP_fin_val : ∀ ℓ : ↥I₀, ∃ n : ℕ,
        sum (fun j : ↥(midPredecessorSet I₀ ℓ) ↦ σ j.1) = n := fun ℓ ↦ by
      have : Finite ↥(midPredecessorSet I₀ ℓ) := (midPredecessorSet_finite hJ I₀ ℓ).to_subtype
      choose m _ hm_eq using fun j : ↥(midPredecessorSet I₀ ℓ) ↦
        hm_ex j.1 (midPredecessorSet_not_mem I₀ ℓ j.2)
      obtain ⟨n, hn⟩ := sum_natCast_of_finite.{u} m
      exact ⟨n, (sum_congr (OrderIso.refl _) hm_eq).trans hn⟩
    choose h0 hh0 using hP_fin_val
    have hmid_eq : sum (fun x : ↥Jmid ↦ σ x.1) =
        sum (fun ℓ : ↥I₀ ↦ (h0 ℓ : OrderType.{u}) + σ ℓ.1) := by
      rw [← sum_comp_orderIso (midReassocOrderIso hJ I₀), sum_sigmaLex]
      refine sum_congr (OrderIso.refl _) fun ℓ ↦ ?_
      rw [sum_sumLex, sum_unique (ι := PUnit.{1}), lift_uzero]
      simp only [midReassocOrderIso_inl_val, midReassocOrderIso_inr_val, hh0 ℓ]; rfl
    have hcore₀ : ∀ ℓ : ↥I₀, IsInfiniteCoreBelow α (σ ℓ.1) := fun ℓ ↦ ⟨ℓ.2, hσ_vd ℓ.1⟩
    have h_lt_cases :
        sum (fun x : ↥Jlt ↦ σ x.1) = 0 ∨
          ((∃ m : ↥I₀, ∀ x : ↥I₀, m ≤ x) ∧
            ((∃ n : ℕ, sum (fun x : ↥Jlt ↦ σ x.1) = n) ∨
              sum (fun x : ↥Jlt ↦ σ x.1) = omegaStar)) := by
      by_cases hJlt_ne : Nonempty ↥Jlt
      · obtain ⟨hmin_I₀, hJlt_tp⟩ := exists_min_and_tail_max_of_left_tail hJ hI₀_ne hJlt_ne
        refine Or.inr ⟨hmin_I₀, ?_⟩
        choose mLT hmLT_pos hmLT_eq using fun x : ↥Jlt ↦
          hm_ex x.1 (fun hxI ↦ lt_irrefl x.1 (x.2 x.1 hxI))
        rw [show (fun x : ↥Jlt ↦ σ x.1) = fun x : ↥Jlt ↦ (mLT x : OrderType.{u}) from
          funext hmLT_eq]
        rcases hJlt_tp with ⟨k, _, hk⟩ | hstar
        · rw [← type_fin k, type_eq_type] at hk; obtain ⟨e⟩ := hk
          exact Or.inl ⟨∑ i : Fin k, mLT (e.symm i),
            by rw [← sum_comp_orderIso e.symm, sum_fin_natCast]⟩
        · rw [← type_nat_dual, type_eq_type] at hstar; obtain ⟨e⟩ := hstar
          exact Or.inr (by rw [← sum_comp_orderIso e.symm,
            sum_nat_dual_pos_natCast (fun n ↦ hmLT_pos (e.symm n))])
      · have : IsEmpty ↥Jlt := not_nonempty_iff.mp hJlt_ne; exact Or.inl (sum_of_isEmpty _)
    obtain ⟨I₁, inst₁, hne₁, hI₁_bi, hmax_imp, h₁, core₁, hcore₁, hleft_eq⟩ :=
      absorb_left_tail h2 (hJ.subtype I₀) h0 hcore₀ h_lt_cases
    let _ : LinearOrder I₁ := inst₁; let _ : Nonempty I₁ := hne₁
    have h_gt_cases :
        sum (fun x : ↥Jgt ↦ σ x.1) = 0 ∨
          ((∃ M₁ : I₁, ∀ x : I₁, x ≤ M₁) ∧
            ((∃ n : ℕ, sum (fun x : ↥Jgt ↦ σ x.1) = n) ∨
              sum (fun x : ↥Jgt ↦ σ x.1) = omega0)) := by
      by_cases hJgt_ne : Nonempty ↥Jgt
      · obtain ⟨hmax_I₀, hJgt_tp⟩ := exists_max_and_tail_min_of_right_tail hJ hI₀_ne hJgt_ne
        refine Or.inr ⟨hmax_imp hmax_I₀, ?_⟩
        choose mGT hmGT_pos hmGT_eq using fun x : ↥Jgt ↦
          hm_ex x.1 (fun hxI ↦ lt_irrefl x.1 (x.2 x.1 hxI))
        rw [show (fun x : ↥Jgt ↦ σ x.1) = fun x : ↥Jgt ↦ (mGT x : OrderType.{u}) from
          funext hmGT_eq]
        rcases hJgt_tp with ⟨k, _, hk⟩ | homega
        · rw [← type_fin k, type_eq_type] at hk; obtain ⟨e⟩ := hk
          exact Or.inl ⟨∑ i : Fin k, mGT (e.symm i),
            by rw [← sum_comp_orderIso e.symm, sum_fin_natCast]⟩
        · rw [← type_nat, type_eq_type] at homega; obtain ⟨e⟩ := homega
          exact Or.inr (by rw [← sum_comp_orderIso e.symm,
            sum_nat_pos_natCast (fun n ↦ hmGT_pos (e.symm n))])
      · have : IsEmpty ↥Jgt := not_nonempty_iff.mp hJgt_ne; exact Or.inl (sum_of_isEmpty _)
    obtain ⟨I', inst', hne', hI'_bi, h_fin, k_fin, core_fin, hcore_fin, hright_eq⟩ :=
      absorb_right_tail h2 hI₁_bi h₁ hcore₁ h_gt_cases
    refine ⟨I', inst', hne', hI'_bi, h_fin, k_fin, core_fin, hcore_fin, ?_⟩
    rw [hξ_eq, hsum_three, hmid_eq, hleft_eq, hright_eq]
  · refine Or.inl ?_
    choose m hm_pos hm_eq using fun j : J ↦
      (hσ_dichot j).resolve_right fun hinf ↦ hI₀_ne ⟨⟨j, hinf⟩⟩
    rw [hξ_eq, show σ = fun j : J ↦ (m j : OrderType.{u}) from funext hm_eq] at hcard ⊢
    rcases sum_pos_natCast_of_isBasicIndex.{u} hJ hm_pos with ⟨n, hn⟩ | h | h | h
    · rw [hn, card_natCast] at hcard
      exact (Cardinal.natCast_lt_aleph0 (n := n)).ne hcard |>.elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **Infinite Normal-Form Decomposition (Canonical Four-Way Index Form)**: every countably infinite
order type `ξ` (`ξ.card = ℵ₀`) at hierarchy stage `α ≥ 2` either equals `ω`, `ω*`, or `ζ`, or
decomposes as a spacer-core sum `∑_{i ∈ ι} (h i + core i + k i)` with `core i` infinite below `α`
and index chain `ι` explicitly equal to `Fin (m + 1)`, `ℕ`, `ℕᵒᵈ`, or `ℤ`. -/
theorem IsVeryDiscreteAt.eq_basic_or_four_way_spacer_sum {α : Ordinal.{u}} {ξ : OrderType.{u}}
    (hξ : IsVeryDiscreteAt α ξ) (h2 : 2 ≤ α) (hcard : ξ.card = Cardinal.aleph0) :
    (ξ = omega0 ∨ ξ = omegaStar ∨ ξ = zeta) ∨
      (∃ (m : ℕ) (h k : Fin (m + 1) → ℕ) (core : Fin (m + 1) → OrderType.{u}),
        (∀ i, IsInfiniteCoreBelow α (core i)) ∧
          ξ = sum
            (fun i : Fin (m + 1) ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))) ∨
      (∃ (h k : ℕ → ℕ) (core : ℕ → OrderType.{u}),
        (∀ i, IsInfiniteCoreBelow α (core i)) ∧
          ξ = sum
            (fun i : ℕ ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))) ∨
      (∃ (h k : ℕᵒᵈ → ℕ) (core : ℕᵒᵈ → OrderType.{u}),
        (∀ i, IsInfiniteCoreBelow α (core i)) ∧
          ξ = sum
            (fun i : ℕᵒᵈ ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))) ∨
      (∃ (h k : ℤ → ℕ) (core : ℤ → OrderType.{u}),
        (∀ i, IsInfiniteCoreBelow α (core i)) ∧
          ξ = sum
            (fun i : ℤ ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))) := by
  rcases hξ.eq_basic_or_exists_spacer_sum h2 hcard with hbasic |
    ⟨ι, inst, hne, hι, h, k, core, hcore, rfl⟩
  · exact Or.inl hbasic
  · let _ : LinearOrder ι := inst; let _ : Nonempty ι := hne
    rcases nonempty_basicIndex_four_way hι with ⟨m, he⟩ | he | he | he
    · obtain ⟨e⟩ := he
      exact Or.inr (Or.inl ⟨m, fun i ↦ h (e i), fun i ↦ k (e i), fun i ↦ core (e i),
        fun i ↦ hcore (e i), (sum_comp_orderIso e _).symm⟩)
    · obtain ⟨e⟩ := he
      exact Or.inr (Or.inr (Or.inl ⟨fun i ↦ h (e i), fun i ↦ k (e i), fun i ↦ core (e i),
        fun i ↦ hcore (e i), (sum_comp_orderIso e _).symm⟩))
    · obtain ⟨e⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun i ↦ h (e i), fun i ↦ k (e i),
        fun i ↦ core (e i), fun i ↦ hcore (e i), (sum_comp_orderIso e _).symm⟩)))
    · obtain ⟨e⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun i ↦ h (e i), fun i ↦ k (e i),
        fun i ↦ core (e i), fun i ↦ hcore (e i), (sum_comp_orderIso e _).symm⟩)))

/-- Converse to the infinite normal form: for `2 ≤ α` and any nonempty basic index chain `ι`, any
spacer-core sum `∑_{i ∈ ι} (h i + core i + k i)` with infinite cores strictly below stage `α`
belongs to `VD_α` and has cardinality `ℵ₀`. -/
theorem isVeryDiscreteAt_and_card_eq_aleph0_spacer_sum {α : Ordinal.{u}} (h2 : 2 ≤ α)
    {ι : Type 0} [LinearOrder ι] [Nonempty ι] (hι : IsBasicIndex (type ι))
    (h k : ι → ℕ) {core : ι → OrderType.{u}}
    (hcore : ∀ i : ι, IsInfiniteCoreBelow α (core i)) :
    IsVeryDiscreteAt α (sum
      (fun i : ι ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))) ∧
      (sum
        (fun i : ι ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u}))).card =
        Cardinal.aleph0 := by
  let g : (Σₗ _ : ι, Fin 3) → OrderType.{u} := fun p ↦ match (ofLex p).2 with
    | ⟨0, _⟩ => (h (ofLex p).1 : OrderType.{u})
    | ⟨1, _⟩ => core (ofLex p).1
    | ⟨2, _⟩ => (k (ofLex p).1 : OrderType.{u})
  have hsum_eq :
      sum (fun i : ι ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u})) =
        sum g := by
    rw [sum_sigmaLex]
    exact sum_congr (OrderIso.refl ι) fun i ↦ (sum_fin_three fun r : Fin 3 ↦ g (toLex ⟨i, r⟩)).symm
  have hbi_prod : IsBasicIndex (type (Σₗ _ : ι, Fin 3)) := by
    have htp : type (Σₗ _ : ι, Fin 3) =
        sum (fun _ : ι ↦ ((3 : ℕ) : OrderType.{0})) := by
      rw [show (fun _ : ι ↦ ((3 : ℕ) : OrderType.{0})) = fun _ : ι ↦ type (Fin 3) from
        funext fun _ ↦ (type_fin 3).symm, sum_type]
    rw [htp]
    rcases sum_pos_natCast_of_isBasicIndex.{0} hι (m := fun _ ↦ 3) (fun _ ↦ by omega) with
      ⟨n, hn⟩ | hn | hn | hn
    · rw [hn]; exact isBasicIndex_natCast n
    · rw [hn]; exact isBasicIndex_omega0
    · rw [hn]; exact isBasicIndex_omegaStar
    · rw [hn]; exact isBasicIndex_zeta
  have hα_pos : (0 : Ordinal.{u}) < α := (zero_lt_one.trans one_lt_two_ordinal).trans_le h2
  have h1_lt : (1 : Ordinal.{u}) < α := one_lt_two_ordinal.trans_le h2
  have hvd : IsVeryDiscreteAt α (sum g) := by
    refine IsVeryDiscreteAt.sum_of_isBasicIndex_uzero hbi_prod hα_pos fun p ↦ ?_
    induction p using Lex.rec with | h p =>
    obtain ⟨i, ⟨_ | _ | _ | r, hr⟩⟩ := p
    · exact ⟨1, h1_lt, isVeryDiscreteAt_one_iff.mpr (isBasicIndex_natCast (h i))⟩
    · exact (hcore i).2
    · exact ⟨1, h1_lt, isVeryDiscreteAt_one_iff.mpr (isBasicIndex_natCast (k i))⟩
    · omega
  refine ⟨hsum_eq.symm ▸ hvd, le_antisymm (hsum_eq.symm ▸ hvd).card_le_aleph0 ?_⟩
  let i₀ : ι := Classical.arbitrary ι
  have hle : core i₀ ≤ sum g := by
    rw [← type_toType (core i₀), sum_def, type_le_type_iff]
    exact ⟨OrderEmbedding.sigmaLexMk (V := fun p : Σₗ _ : ι, Fin 3 ↦ (g p).ToType)
      (toLex ⟨i₀, (1 : Fin 3)⟩)⟩
  rw [hsum_eq, ← (hcore i₀).1]; exact card_mono hle

/-- **Biconditional Infinite Normal-Form Theorem**: for `2 ≤ α`, an order type `ξ` belongs to `VD_α`
and has cardinality `ℵ₀` if and only if either `ξ ∈ {ω, ω*, ζ}` or `ξ` is a nonempty basic-indexed
spacer-core sum of infinite cores strictly below `α`. -/
theorem isVeryDiscreteAt_and_card_eq_aleph0_iff_spacer_sum {α : Ordinal.{u}} (h2 : 2 ≤ α)
    {ξ : OrderType.{u}} :
    (IsVeryDiscreteAt α ξ ∧ ξ.card = Cardinal.aleph0) ↔
      (ξ = omega0 ∨ ξ = omegaStar ∨ ξ = zeta) ∨
        ∃ (ι : Type 0) (inst : LinearOrder ι) (_ : Nonempty ι),
          IsBasicIndex (@type ι inst) ∧
            ∃ (h k : ι → ℕ) (core : ι → OrderType.{u}),
              (∀ i : ι, IsInfiniteCoreBelow α (core i)) ∧
                ξ = @sum ι inst
                  (fun i : ι ↦ (h i : OrderType.{u}) + core i + (k i : OrderType.{u})) where
  mp := fun ⟨hξ, hcard⟩ ↦ hξ.eq_basic_or_exists_spacer_sum h2 hcard
  mpr := by
    rintro ((rfl | rfl | rfl) | ⟨ι, inst, hne, hι, h, k, core, hcore, rfl⟩)
    · exact ⟨(isVeryDiscreteAt_one_iff.mpr isBasicIndex_omega0).mono
        (one_lt_two_ordinal.le.trans h2), card_omega0⟩
    · exact ⟨(isVeryDiscreteAt_one_iff.mpr isBasicIndex_omegaStar).mono
        (one_lt_two_ordinal.le.trans h2), card_omegaStar⟩
    · exact ⟨(isVeryDiscreteAt_one_iff.mpr isBasicIndex_zeta).mono
        (one_lt_two_ordinal.le.trans h2), card_zeta⟩
    · let _ : LinearOrder ι := inst; let _ : Nonempty ι := hne
      exact isVeryDiscreteAt_and_card_eq_aleph0_spacer_sum h2 hι h k hcore

end InfiniteNormalForm

/-! ### Sharpness witnesses at stages `α = 1` and `α = 2` (`\label{rem:ord-vd-uncountable}`) -/

section SharpnessWitnesses

/-- No order type is an infinite core strictly below stage `0`. -/
@[simp] theorem not_isInfiniteCoreBelow_zero (σ : OrderType.{u}) : ¬ IsInfiniteCoreBelow 0 σ :=
  fun ⟨_, _, hβ, _⟩ ↦ (not_lt_of_ge (bot_le : (0 : Ordinal.{u}) ≤ _) hβ).elim

/-- **Sharpness of `2 ≤ α` at `α = 1`**: no order type is a countably infinite core strictly below
stage `1`, because `⋃_{β < 1} VD_β = VD_0 = {0, 1}` contains only finite order types. -/
@[simp] theorem not_isInfiniteCoreBelow_one (σ : OrderType.{u}) : ¬ IsInfiniteCoreBelow 1 σ := by
  rintro ⟨hcard, β, hβ1, hβ⟩; rw [_root_.Order.lt_one_iff] at hβ1; subst hβ1
  rcases isVeryDiscreteAt_zero_iff.mp hβ with rfl | rfl
  · rw [card_zero] at hcard; exact Cardinal.aleph0_ne_zero hcard.symm
  · rw [card_one] at hcard; exact Cardinal.one_lt_aleph0.ne hcard

/-- Finite natural-number order types are never infinite cores below any stage `α`. -/
@[simp] theorem not_isInfiniteCoreBelow_natCast (α : Ordinal.{u}) (n : ℕ) :
    ¬ IsInfiniteCoreBelow α (n : OrderType.{u}) := by
  rintro ⟨hcard, -⟩; rw [card_natCast] at hcard
  exact (Cardinal.natCast_lt_aleph0 (n := n)).ne hcard

/-- The rational order type `lift.{u} η` is not an infinite core below any stage `α`. -/
theorem not_isInfiniteCoreBelow_eta (α : Ordinal.{u}) :
    ¬ IsInfiniteCoreBelow α (lift.{u} eta) :=
  fun h ↦ not_isVeryDiscrete_eta h.isVeryDiscrete

/-- The order type `ω* + ζ + ω` belongs to stage `2` of the very discrete hierarchy. -/
theorem isVeryDiscreteAt_two_omegaStar_add_zeta_add_omega0 :
    IsVeryDiscreteAt 2 (omegaStar + zeta + omega0 : OrderType.{u}) := by
  let f : Fin 3 → OrderType.{u} := fun i ↦ match i with
    | ⟨0, _⟩ => omegaStar | ⟨1, _⟩ => zeta | ⟨2, _⟩ => omega0
  rw [(sum_fin_three f).symm]
  refine IsVeryDiscreteAt.sum_fin (zero_lt_one.trans one_lt_two_ordinal) fun i ↦ ?_
  rcases i with ⟨_ | _ | _ | r, hr⟩
  · exact ⟨1, one_lt_two_ordinal, isVeryDiscreteAt_one_iff.mpr isBasicIndex_omegaStar⟩
  · exact ⟨1, one_lt_two_ordinal, isVeryDiscreteAt_one_iff.mpr isBasicIndex_zeta⟩
  · exact ⟨1, one_lt_two_ordinal, isVeryDiscreteAt_one_iff.mpr isBasicIndex_omega0⟩
  · omega

/-- The order type `ω* + ζ + ω` does not belong to stage `1` of the very discrete hierarchy. -/
theorem not_isVeryDiscreteAt_one_omegaStar_add_zeta_add_omega0 :
    ¬ IsVeryDiscreteAt 1 (omegaStar + zeta + omega0 : OrderType.{u}) := by
  intro h
  have hle0 : (omega0 + omega0 : OrderType.{0}) ≤
      omegaStar + zeta + omega0 := by
    rw [← type_nat, ← type_lex_sum, ← type_nat_dual, ← type_int, ← type_lex_sum, ← type_lex_sum,
      type_le_type_iff]
    refine ⟨OrderEmbedding.ofStrictMono
      (fun s ↦ match ofLex s with
        | Sum.inl n => toLex (Sum.inl (toLex (Sum.inr (n : ℤ))))
        | Sum.inr n => toLex (Sum.inr n))
      fun s₁ s₂ hs ↦ ?_⟩
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with n₁ | n₁ <;> rcases s₂ with n₂ | n₂
    · exact Sum.Lex.inl_lt_inl_iff.mpr
        (Sum.Lex.inr_lt_inr_iff.mpr (Int.ofNat_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hs)))
    · exact Sum.Lex.inl_lt_inr _ _
    · exact (not_lt_of_gt (Sum.Lex.inl_lt_inr n₂ n₁) hs).elim
    · exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp hs)
  have hle : (omega0 + omega0 : OrderType.{u}) ≤
      omegaStar + zeta + omega0 := by
    have hlift : lift.{u} (omega0 + omega0 : OrderType.{0}) ≤
        lift.{u} (omegaStar + zeta + omega0 : OrderType.{0}) := by
      induction h1 : (omega0 + omega0 : OrderType.{0}),
          h2 : (omegaStar + zeta + omega0 : OrderType.{0})
          using inductionOn₂ with | H A B =>
      rw [h1, h2] at hle0; exact lift_type_le_iff.mpr (type_le_type_iff.mp hle0)
    simpa only [lift_add, lift_omega0, lift_omegaStar, lift_zeta] using hlift
  exact not_isBasicIndex_omega0_add_omega0 (isVeryDiscreteAt_one_iff.mp (h.of_le hle))

/-- The order type `ω* + ζ + ω` is very discrete. -/
theorem isVeryDiscrete_omegaStar_add_zeta_add_omega0 :
    IsVeryDiscrete (omegaStar + zeta + omega0 : OrderType.{u}) :=
  isVeryDiscreteAt_two_omegaStar_add_zeta_add_omega0.isVeryDiscrete

/-- **Explicit `[Nontrivial]` Rank-2 Witness**: the Hausdorff rank of `ω* + ζ + ω` equals `2`. -/
@[simp] theorem vdRank_omegaStar_add_zeta_add_omega0 :
    vdRank (omegaStar + zeta + omega0 : OrderType.{u}) = 2 := by
  refine (vdRank_eq_iff_of_isVeryDiscrete isVeryDiscrete_omegaStar_add_zeta_add_omega0).mpr
    ⟨isVeryDiscreteAt_two_omegaStar_add_zeta_add_omega0, fun β hβ hcontra ↦ ?_⟩
  rw [← one_add_one_eq_two] at hβ
  exact not_isVeryDiscreteAt_one_omegaStar_add_zeta_add_omega0
    (hcontra.mono (_root_.Order.lt_succ_iff.mp hβ))

/-- Explicit `ℤ`-indexed sum realization of the rank-`2` witness `ω* + ζ + ω`: placing `ζ` at `0`
and `1` at every nonzero integer yields `ω* + ζ + ω`, requiring promotion of the infinite left and
right tails `ω*` and `ω` into infinite cores in its stage-`2` normal form. -/
theorem omegaStar_add_zeta_add_omega0_eq_sum_int :
    (omegaStar + zeta + omega0 : OrderType.{u}) =
      sum (fun z : ℤ ↦
        if z = 0 then (zeta : OrderType.{u}) else (1 : OrderType.{u})) := by
  rw [← sum_comp_orderIso intOrderIsoNatDualSumLexNat.symm, sum_sumLex]
  have hleft : sum
      (fun n : ℕᵒᵈ ↦ if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inl n)) = 0
        then (zeta : OrderType.{u}) else (1 : OrderType.{u})) = omegaStar := by
    have hfun : (fun n : ℕᵒᵈ ↦ if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inl n)) = 0
        then (zeta : OrderType.{u}) else (1 : OrderType.{u})) =
        fun _ : ℕᵒᵈ ↦ ((1 : ℕ) : OrderType.{u}) := by
      ext n
      have hneg : intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inl n)) < 0 := by
        change -((OrderDual.ofDual n : ℕ) : ℤ) - 1 < 0; omega
      simp [hneg.ne]
    rw [hfun]; exact sum_nat_dual_pos_natCast fun _ ↦ le_rfl
  have hright : sum
      (fun n : ℕ ↦ if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inr n)) = 0
        then (zeta : OrderType.{u}) else (1 : OrderType.{u})) =
        zeta + omega0 := by
    rw [sum_eq_min_add_sum_gt (m := (0 : ℕ)) Nat.zero_le]
    have h0 : (if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inr (0 : ℕ))) = 0
        then (zeta : OrderType.{u}) else (1 : OrderType.{u})) = zeta := by
      change (if ((0 : ℕ) : ℤ) = 0 then (zeta : OrderType.{u}) else 1) = zeta
      simp
    let ePos : ℕ ≃o {n : ℕ // 0 < n} :=
      { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
        invFun := fun x ↦ x.1 - 1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Nat.sub_add_cancel hx)
        map_rel_iff' := fun {k₁ k₂} ↦ by change k₁ + 1 ≤ k₂ + 1 ↔ k₁ ≤ k₂; omega }
    have hpos : sum (fun x : {n : ℕ // 0 < n} ↦
        if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inr x.1)) = 0
          then (zeta : OrderType.{u}) else (1 : OrderType.{u})) = omega0 := by
      rw [← sum_comp_orderIso ePos]
      have hfun : (fun k : ℕ ↦
          if intOrderIsoNatDualSumLexNat.symm (toLex (Sum.inr (ePos k).1)) = 0
            then (zeta : OrderType.{u}) else (1 : OrderType.{u})) =
          fun _ : ℕ ↦ ((1 : ℕ) : OrderType.{u}) := by
        ext k
        have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        change (if ((k + 1 : ℕ) : ℤ) = 0 then (zeta : OrderType.{u})
          else (1 : OrderType.{u})) = ((1 : ℕ) : OrderType.{u})
        simp only [hne, ↓reduceIte, Nat.cast_one]
      rw [hfun]; exact sum_nat_pos_natCast fun _ ↦ le_rfl
    rw [h0, hpos]
  rw [hleft, hright, add_assoc]

end SharpnessWitnesses

end PaperLib.OrderType
