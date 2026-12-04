module

public import PaperLib.Order.LinearOrder.Scattered.Basic
public import PaperLib.Order.LinearOrder.Condensation.Basic
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.Order.LinearOrder.Scattered.NormalForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Generalized Lexicographic Sums, Hausdorff's Rank Hierarchy, and Scattered Linear Orders

This module develops generalized lexicographic sums and products, Hausdorff's transfinite
rank hierarchy and inductive class of Hausdorff linear orders, transfinite Hausdorff
condensations, and **Hausdorff's Structure Theorem for arbitrary (possibly uncountable)
scattered linear orders**.

## Main declarations

- `PaperLib.Order.LinearOrder.HausdorffRank.linearOrderGeneralizedSum`, `prodLexAssoc`,
  `sumLexProdLexRightDistrib`, `linearOrderGeneralizedSumProdLexRightDistrib`,
  `not_nonempty_orderIso_nat_mul_two_add`.
- `PaperLib.Order.LinearOrder.HausdorffRank.IsFinPiecewiseWellOrdered`,
  `PaperLib.Order.LinearOrder.HausdorffRank.IsHausdorffRankAt`,
  `PaperLib.Order.LinearOrder.HausdorffRank.IsHausdorffOrderType`,
  `PaperLib.Order.LinearOrder.HausdorffRank.IsHausdorffLinearOrder`.
- `PaperLib.Order.LinearOrder.HausdorffRank.HausdorffIntervalRel`,
  `PaperLib.Order.LinearOrder.HausdorffRank.hausdorffCondensation`,
  `PaperLib.Order.LinearOrder.HausdorffRank.HausdorffCondensation`.
- `PaperLib.Order.LinearOrder.HausdorffRank.scattered_closedUnder_scatteredLexSum`,
  `PaperLib.Order.LinearOrder.HausdorffRank.hausdorff_scatteredHierarchy_exhausts`,
  `PaperLib.Order.LinearOrder.HausdorffRank.hausdorffRank_scattered_iff`.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. **65** (1908),
  435--505, DOI `10.1007/bf01451165`.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics **98**, Academic Press, New
  York, 1982, DOI `10.1016/s0079-8169(08)x6040-4`.
- R. Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics **118**,
  North-Holland, Amsterdam, 1986.
-/

namespace PaperLib.Order.LinearOrder.HausdorffRank

public section

open Cardinal
open scoped Ordinal

universe u v w

/-! ### Private Helpers -/

section PrivateHelpers

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} : (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ :=
  Sigma.Lex.le_def.trans ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) (·.2),
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma sigmaLex_mk_lt_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LT (β a)]
    {a : α} {b₁ b₂ : β a} : (toLex ⟨a, b₁⟩ : Σₗ a', β a') < toLex ⟨a, b₂⟩ ↔ b₁ < b₂ :=
  Sigma.Lex.lt_def.trans ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) (·.2),
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ :=
  Sigma.Lex.le_def.trans ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private noncomputable def orderIsoOfStrictMonoSurjective {α β : Type*} [LinearOrder α]
    [LinearOrder β] (f : α → β) (hf : StrictMono f) (hsurj : Function.Surjective f) : α ≃o β where
  toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  map_rel_iff' := hf.le_iff_le

private def sigmaLexDualOrderIso {ι : Type v} {α : ι → Type u} [Preorder ι]
    [∀ i, Preorder (α i)] : (Σₗ i : ι, α i)ᵒᵈ ≃o Σₗ i : ιᵒᵈ, (α (OrderDual.ofDual i))ᵒᵈ where
  toFun p := toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual p)).1,
    OrderDual.toDual (ofLex (OrderDual.ofDual p)).2⟩
  invFun q := OrderDual.toDual (toLex ⟨OrderDual.ofDual (ofLex q).1, OrderDual.ofDual (ofLex q).2⟩)
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {p₁ p₂} := by
    induction h₁ : OrderDual.ofDual p₁ using Lex.rec with | h q₁ =>
    induction h₂ : OrderDual.ofDual p₂ using Lex.rec with | h q₂ =>
    obtain ⟨i₁, x₁⟩ := q₁; obtain ⟨i₂, x₂⟩ := q₂
    have hp₁ : p₁ = OrderDual.toDual (toLex ⟨i₁, x₁⟩) := by rw [← h₁, OrderDual.toDual_ofDual]
    have hp₂ : p₂ = OrderDual.toDual (toLex ⟨i₂, x₂⟩) := by rw [← h₂, OrderDual.toDual_ofDual]
    subst hp₁ hp₂; let β : ιᵒᵈ → Type u := fun i ↦ (α (OrderDual.ofDual i))ᵒᵈ
    by_cases hi : i₁ = i₂
    · subst hi; exact (sigmaLex_mk_le_mk_iff (β := β)).trans
        (OrderDual.toDual_le_toDual.trans sigmaLex_mk_le_mk_iff.symm)
    · exact (sigmaLex_mk_le_mk_iff_of_ne (β := β) (OrderDual.toDual.injective.ne hi)).trans
        (OrderDual.toDual_lt_toDual.trans (sigmaLex_mk_le_mk_iff_of_ne (Ne.symm hi)).symm)

private def finDualOrderIso (k : ℕ) : Fin k ≃o (Fin k)ᵒᵈ where
  toFun r := OrderDual.toDual r.rev; invFun r := (OrderDual.ofDual r).rev
  left_inv r := Fin.rev_rev r
  right_inv r := by change OrderDual.toDual (OrderDual.ofDual r).rev.rev = r; simp [Fin.rev_rev]
  map_rel_iff' := by
    change ∀ {r₁ r₂ : Fin k}, OrderDual.toDual r₁.rev ≤ OrderDual.toDual r₂.rev ↔ r₁ ≤ r₂
    intro r₁ r₂; rw [OrderDual.toDual_le_toDual, Fin.rev_le_rev]

private noncomputable def fiberSigmaOrderIsoOfEmb {M : Type u} [LinearOrder M] {ι : Type v}
    [LinearOrder ι] {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) :
    M ≃o Σₗ i : ι, {m : M // (ofLex (φ m)).1 = i} :=
  ((OrderHom.sigmaLexFst L).comp φ.toOrderHom).fiberSigmaOrderIso

private noncomputable def fiberEmbOfEmb {M : Type u} [LinearOrder M] {ι : Type v} [LinearOrder ι]
    {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) (i : ι) :
    {m : M // (ofLex (φ m)).1 = i} ↪o L i :=
  OrderEmbedding.ofStrictMono (fun m ↦ m.2 ▸ (ofLex (φ m.1)).2) fun m₁ m₂ hm ↦ by
    obtain ⟨m₁, h₁⟩ := m₁; obtain ⟨m₂, h₂⟩ := m₂
    have h12 : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) = φ m₁ := by cases h₁; simp
    have h22 : (toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ : Σₗ j, L j) = φ m₂ := by cases h₂; simp
    have hlt : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) <
        toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ := by rw [h12, h22]; exact φ.lt_iff_lt.mpr hm
    exact (Sigma.Lex.lt_def.mp hlt).elim (fun hne ↦ (lt_irrefl _ hne).elim) (·.2)

private lemma wfLT_of_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT B] (f : A ↪o B) : WellFoundedLT A := f.ltEmbedding.wellFounded wellFounded_lt

private lemma wfGT_of_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    [WellFoundedGT B] (f : A ↪o B) : WellFoundedGT A :=
  f.dual.ltEmbedding.wellFounded wellFounded_lt

private noncomputable def iccSplitOrderIso {L : Type u} [LinearOrder L] {a y c : L} (hay : a ≤ y)
    (hyc : y ≤ c) : ↥(Set.Icc a c) ≃o ↥(Set.Ico a y) ⊕ₗ ↥(Set.Icc y c) :=
  let ψ : ↥(Set.Ico a y) ⊕ₗ ↥(Set.Icc y c) → ↥(Set.Icc a c) := fun s ↦ match ofLex s with
    | Sum.inl v => ⟨v.1, v.2.1, v.2.2.le.trans hyc⟩ | Sum.inr w => ⟨w.1, hay.trans w.2.1, w.2.2⟩
  (orderIsoOfStrictMonoSurjective ψ
    (fun s₁ s₂ hlt ↦ by
      induction s₁ using Lex.rec with | h s₁ => induction s₂ using Lex.rec with | h s₂ =>
      rcases s₁ with v₁ | w₁ <;> rcases s₂ with v₂ | w₂
      · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hlt))
      · exact Subtype.mk_lt_mk.mpr (v₁.2.2.trans_le w₂.2.1)
      · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
      · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mp hlt)))
    fun u ↦ (lt_or_ge u.1 y).elim (fun h ↦ ⟨toLex (Sum.inl ⟨u.1, u.2.1, h⟩), rfl⟩)
      fun h ↦ ⟨toLex (Sum.inr ⟨u.1, h, u.2.2⟩), rfl⟩).symm

private noncomputable def iccBinaryPartitionOrderIso {L : Type u} [LinearOrder L] {x y : L}
    (P : L → Prop) (hsep : ∀ u v : ↥(Set.Icc x y), P u.1 → ¬ P v.1 → u.1 < v.1) :
    ↥(Set.Icc x y) ≃o ↥({z : L | P z} ∩ Set.Icc x y) ⊕ₗ ↥({z : L | ¬ P z} ∩ Set.Icc x y) :=
  let ψ : ↥({z : L | P z} ∩ Set.Icc x y) ⊕ₗ ↥({z : L | ¬ P z} ∩ Set.Icc x y) →
      ↥(Set.Icc x y) := fun s ↦ match ofLex s with
    | Sum.inl v => ⟨v.1, v.2.2⟩ | Sum.inr w => ⟨w.1, w.2.2⟩
  (orderIsoOfStrictMonoSurjective ψ
    (fun s₁ s₂ hlt ↦ by
      induction s₁ using Lex.rec with | h s₁ => induction s₂ using Lex.rec with | h s₂ =>
      rcases s₁ with v₁ | w₁ <;> rcases s₂ with v₂ | w₂
      · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hlt))
      · exact Subtype.mk_lt_mk.mpr (hsep ⟨v₁.1, v₁.2.2⟩ ⟨w₂.1, w₂.2.2⟩ v₁.2.1 w₂.2.1)
      · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
      · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mp hlt)))
    fun u ↦ (Classical.em (P u.1)).elim (fun h ↦ ⟨toLex (Sum.inl ⟨u.1, h, u.2⟩), rfl⟩)
      fun h ↦ ⟨toLex (Sum.inr ⟨u.1, h, u.2⟩), rfl⟩).symm

private def uIccDualOrderIso {L : Type u} [LinearOrder L] (x y : L) :
    ↥(Set.uIcc (OrderDual.toDual x) (OrderDual.toDual y)) ≃o (↥(Set.uIcc x y))ᵒᵈ where
  toFun a := OrderDual.toDual ⟨OrderDual.ofDual a.1, by
    rcases Set.mem_uIcc.mp a.2 with _ | _ <;> exact Set.mem_uIcc.mpr (by tauto)⟩
  invFun b := ⟨OrderDual.toDual (OrderDual.ofDual b).1, by
    rcases Set.mem_uIcc.mp (OrderDual.ofDual b).2 with _ | _ <;> exact Set.mem_uIcc.mpr (by tauto)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

end PrivateHelpers

/-! ### 1. Generalized Lexicographic Sums and Products -/

section GeneralizedLexSumProduct

/-- Generalized lexicographic sum of a family `L : I → Type v` indexed by `I : Type u`. -/
abbrev linearOrderGeneralizedSum (I : Type u) (L : I → Type v) : Type (max u v) := Σₗ i : I, L i

/-- Definitional expansion of `linearOrderGeneralizedSum`. -/
theorem linearOrderGeneralizedSum_def (I : Type u) (L : I → Type v) :
    linearOrderGeneralizedSum I L = Σₗ i : I, L i := rfl

/-- Non-strict order comparison in a generalized lexicographic sum. -/
@[grind =]
theorem linearOrderGeneralizedSum_le_iff {I : Type u} {L : I → Type v} [LinearOrder I]
    [∀ i, LinearOrder (L i)] {x y : linearOrderGeneralizedSum I L} :
    x ≤ y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ∃ h : (ofLex x).1 = (ofLex y).1, h ▸ (ofLex x).2 ≤ (ofLex y).2 := Sigma.Lex.le_def

/-- Strict order comparison in a generalized lexicographic sum. -/
@[grind =]
theorem linearOrderGeneralizedSum_lt_iff {I : Type u} {L : I → Type v} [LinearOrder I]
    [∀ i, LinearOrder (L i)] {x y : linearOrderGeneralizedSum I L} :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ∃ h : (ofLex x).1 = (ofLex y).1, h ▸ (ofLex x).2 < (ofLex y).2 := Sigma.Lex.lt_def

/-- Associativity of generalized lexicographic sums. -/
def linearOrderGeneralizedSumAssoc (I : Type u) (J : I → Type v) (L : ∀ i, J i → Type w)
    [LinearOrder I] [∀ i, LinearOrder (J i)] [∀ i j, LinearOrder (L i j)] :
    linearOrderGeneralizedSum (linearOrderGeneralizedSum I J)
        (fun p ↦ L (ofLex p).1 (ofLex p).2) ≃o
      linearOrderGeneralizedSum I (fun i ↦ linearOrderGeneralizedSum (J i) (L i)) :=
  OrderIso.sigmaLexAssoc

/-- Forward evaluation of `linearOrderGeneralizedSumAssoc`. -/
@[simp, grind =] theorem linearOrderGeneralizedSumAssoc_apply {I : Type u} {J : I → Type v}
    {L : ∀ i, J i → Type w} [LinearOrder I] [∀ i, LinearOrder (J i)] [∀ i j, LinearOrder (L i j)]
    (i : I) (j : J i) (x : L i j) :
    linearOrderGeneralizedSumAssoc I J L (toLex ⟨toLex ⟨i, j⟩, x⟩) =
      toLex ⟨i, toLex ⟨j, x⟩⟩ := OrderIso.sigmaLexAssoc_apply i j x

/-- Inverse evaluation of `linearOrderGeneralizedSumAssoc`. -/
@[simp, grind =] theorem linearOrderGeneralizedSumAssoc_symm_apply {I : Type u} {J : I → Type v}
    {L : ∀ i, J i → Type w} [LinearOrder I] [∀ i, LinearOrder (J i)] [∀ i j, LinearOrder (L i j)]
    (i : I) (j : J i) (x : L i j) :
    (linearOrderGeneralizedSumAssoc I J L).symm (toLex ⟨i, toLex ⟨j, x⟩⟩) =
      toLex ⟨toLex ⟨i, j⟩, x⟩ := OrderIso.sigmaLexAssoc_symm_apply i j x

/-- Associativity of binary lexicographic products `(A ×ₗ B) ×ₗ C ≃o A ×ₗ (B ×ₗ C)`. -/
def prodLexAssoc (A : Type u) (B : Type v) (C : Type w) [LinearOrder A] [LinearOrder B]
    [LinearOrder C] : (A ×ₗ B) ×ₗ C ≃o A ×ₗ (B ×ₗ C) where
  toFun p := toLex ((ofLex (ofLex p).1).1, toLex ((ofLex (ofLex p).1).2, (ofLex p).2))
  invFun q := toLex (toLex ((ofLex q).1, (ofLex (ofLex q).2).1), (ofLex (ofLex q).2).2)
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨ab₁, c₁⟩ := p₁; obtain ⟨ab₂, c₂⟩ := p₂
    induction ab₁ using Lex.rec with | h ab₁ => induction ab₂ using Lex.rec with | h ab₂ =>
    obtain ⟨a₁, b₁⟩ := ab₁; obtain ⟨a₂, b₂⟩ := ab₂
    change toLex (a₁, toLex (b₁, c₁)) ≤ toLex (a₂, toLex (b₂, c₂)) ↔
      toLex (toLex (a₁, b₁), c₁) ≤ toLex (toLex (a₂, b₂), c₂)
    simp [Prod.Lex.le_iff, Prod.Lex.lt_iff]; tauto

/-- Forward evaluation of `prodLexAssoc`. -/
@[simp, grind =] theorem prodLexAssoc_apply {A : Type u} {B : Type v} {C : Type w} [LinearOrder A]
    [LinearOrder B] [LinearOrder C] (a : A) (b : B) (c : C) :
    prodLexAssoc A B C (toLex (toLex (a, b), c)) = toLex (a, toLex (b, c)) := by rfl

/-- Inverse evaluation of `prodLexAssoc`. -/
@[simp, grind =] theorem prodLexAssoc_symm_apply {A : Type u} {B : Type v} {C : Type w}
    [LinearOrder A] [LinearOrder B] [LinearOrder C] (a : A) (b : B) (c : C) :
    (prodLexAssoc A B C).symm (toLex (a, toLex (b, c))) = toLex (toLex (a, b), c) := by rfl

/-- Right distributivity of lexicographic product over binary lexicographic sum. -/
def sumLexProdLexRightDistrib (A : Type u) (B : Type v) (C : Type w) [LinearOrder A]
    [LinearOrder B] [LinearOrder C] : (A ⊕ₗ B) ×ₗ C ≃o (A ×ₗ C) ⊕ₗ (B ×ₗ C) where
  toFun p := match ofLex (ofLex p).1 with
    | Sum.inl a => toLex (Sum.inl (toLex (a, (ofLex p).2)))
    | Sum.inr b => toLex (Sum.inr (toLex (b, (ofLex p).2)))
  invFun q := match ofLex q with
    | Sum.inl ac => toLex (toLex (Sum.inl (ofLex ac).1), (ofLex ac).2)
    | Sum.inr bc => toLex (toLex (Sum.inr (ofLex bc).1), (ofLex bc).2)
  left_inv p := by induction p using Lex.rec with | h p =>
    obtain ⟨ab, _⟩ := p; induction ab using Lex.rec with | h ab => rcases ab with _ | _ <;> rfl
  right_inv q := by induction q using Lex.rec with | h q => rcases q with _ | _ <;> rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨ab₁, c₁⟩ := p₁; obtain ⟨ab₂, c₂⟩ := p₂
    induction ab₁ using Lex.rec with | h ab₁ => induction ab₂ using Lex.rec with | h ab₂ =>
    rcases ab₁ with a₁ | b₁ <;> rcases ab₂ with a₂ | b₂ <;> simp [Prod.Lex.le_iff]

/-- Left-branch evaluation of `sumLexProdLexRightDistrib`. -/
@[simp, grind =] theorem sumLexProdLexRightDistrib_apply_inl {A : Type u} {B : Type v}
    {C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C] (a : A) (c : C) :
    sumLexProdLexRightDistrib A B C (toLex (toLex (Sum.inl a), c)) =
      toLex (Sum.inl (toLex (a, c))) := by rfl

/-- Right-branch evaluation of `sumLexProdLexRightDistrib`. -/
@[simp, grind =] theorem sumLexProdLexRightDistrib_apply_inr {A : Type u} {B : Type v}
    {C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C] (b : B) (c : C) :
    sumLexProdLexRightDistrib A B C (toLex (toLex (Sum.inr b), c)) =
      toLex (Sum.inr (toLex (b, c))) := by rfl

/-- Left-branch inverse evaluation of `sumLexProdLexRightDistrib`. -/
@[simp, grind =] theorem sumLexProdLexRightDistrib_symm_apply_inl {A : Type u} {B : Type v}
    {C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C] (a : A) (c : C) :
    (sumLexProdLexRightDistrib A B C).symm (toLex (Sum.inl (toLex (a, c)))) =
      toLex (toLex (Sum.inl a), c) := by rfl

/-- Right-branch inverse evaluation of `sumLexProdLexRightDistrib`. -/
@[simp, grind =] theorem sumLexProdLexRightDistrib_symm_apply_inr {A : Type u} {B : Type v}
    {C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C] (b : B) (c : C) :
    (sumLexProdLexRightDistrib A B C).symm (toLex (Sum.inr (toLex (b, c)))) =
      toLex (toLex (Sum.inr b), c) := by rfl

/-- Right distributivity of lexicographic product over generalized lexicographic sums. -/
def linearOrderGeneralizedSumProdLexRightDistrib (I : Type u) (L : I → Type v) (M : Type w)
    [LinearOrder I] [∀ i, LinearOrder (L i)] [LinearOrder M] :
    (linearOrderGeneralizedSum I L) ×ₗ M ≃o linearOrderGeneralizedSum I (fun i ↦ L i ×ₗ M) where
  toFun p := toLex ⟨(ofLex (ofLex p).1).1, toLex ((ofLex (ofLex p).1).2, (ofLex p).2)⟩
  invFun q := toLex (toLex ⟨(ofLex q).1, (ofLex (ofLex q).2).1⟩, (ofLex (ofLex q).2).2)
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, m₁⟩ := p₁; obtain ⟨s₂, m₂⟩ := p₂
    induction s₁ using Lex.rec with | h s₁ => induction s₂ using Lex.rec with | h s₂ =>
    obtain ⟨i₁, x₁⟩ := s₁; obtain ⟨i₂, x₂⟩ := s₂
    change (toLex ⟨i₁, toLex (x₁, m₁)⟩ : Σₗ i : I, L i ×ₗ M) ≤ toLex ⟨i₂, toLex (x₂, m₂)⟩ ↔
      (toLex ((toLex ⟨i₁, x₁⟩ : Σₗ i : I, L i), m₁) : (Σₗ i : I, L i) ×ₗ M) ≤
        toLex ((toLex ⟨i₂, x₂⟩ : Σₗ i : I, L i), m₂)
    by_cases hi : i₁ = i₂
    · subst hi; rw [sigmaLex_mk_le_mk_iff, Prod.Lex.le_iff]
      conv_rhs => rw [Prod.Lex.le_iff]
      dsimp only [ofLex_toLex]
      rw [sigmaLex_mk_lt_mk_iff, toLex.injective.eq_iff, Sigma.mk.injEq, heq_eq_eq]; simp
    · rw [sigmaLex_mk_le_mk_iff_of_ne hi, Prod.Lex.le_iff]; dsimp only [ofLex_toLex]
      refine ⟨fun h ↦ Or.inl (Sigma.Lex.lt_def.mpr (Or.inl h)), fun h ↦ ?_⟩
      rcases h with hlt | ⟨heq, _⟩
      · exact (Sigma.Lex.lt_def.mp hlt).elim id fun ⟨he, _⟩ ↦ (hi he).elim
      · exact (hi (congrArg Sigma.fst (toLex.injective heq))).elim

/-- Forward evaluation of `linearOrderGeneralizedSumProdLexRightDistrib`. -/
@[simp, grind =] theorem linearOrderGeneralizedSumProdLexRightDistrib_apply {I : Type u}
    {L : I → Type v} {M : Type w} [LinearOrder I] [∀ i, LinearOrder (L i)] [LinearOrder M]
    (i : I) (x : L i) (m : M) :
    linearOrderGeneralizedSumProdLexRightDistrib I L M (toLex (toLex ⟨i, x⟩, m)) =
      toLex ⟨i, toLex (x, m)⟩ := by rfl

/-- Inverse evaluation of `linearOrderGeneralizedSumProdLexRightDistrib`. -/
@[simp, grind =] theorem linearOrderGeneralizedSumProdLexRightDistrib_symm_apply {I : Type u}
    {L : I → Type v} {M : Type w} [LinearOrder I] [∀ i, LinearOrder (L i)] [LinearOrder M]
    (i : I) (x : L i) (m : M) :
    (linearOrderGeneralizedSumProdLexRightDistrib I L M).symm (toLex ⟨i, toLex (x, m)⟩) =
      toLex (toLex ⟨i, x⟩, m) := by rfl

/-- Negative sharpness witness: left distributivity of `×ₗ` over `⊕ₗ` fails on `ℕ ×ₗ Fin 2`
versus `ℕ ⊕ₗ ℕ`. -/
theorem not_nonempty_orderIso_nat_mul_two_add : ¬ Nonempty ((ℕ ×ₗ Fin 2) ≃o (ℕ ⊕ₗ ℕ)) := by
  rintro ⟨e⟩; let b := e.symm (toLex (Sum.inr (0 : ℕ)))
  let f : ℕ → Fin ((ofLex b).1 + 1) × Fin 2 := fun k ↦
    let p := e.symm (toLex (Sum.inl k))
    have hle : (ofLex p).1 ≤ (ofLex b).1 :=
      (Prod.Lex.lt_iff.mp (e.symm.lt_iff_lt.mpr (Sum.Lex.inl_lt_inr k 0))).elim
        le_of_lt fun ⟨h, _⟩ ↦ h.le
    (⟨(ofLex p).1, Nat.lt_succ_of_le hle⟩, (ofLex p).2)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have h1 : (f k₁).1.val = (f k₂).1.val := congrArg (fun x ↦ x.1.val) hk
    have h2 : (f k₁).2 = (f k₂).2 := congrArg Prod.snd hk
    exact Sum.inl.inj (toLex.injective (e.symm.injective (ofLex.injective (Prod.ext h1 h2))))
  have : Finite ℕ := Finite.of_injective f hf_inj; exact not_finite ℕ

end GeneralizedLexSumProduct

/-! ### 2. Piecewise Well-Ordered Index Class and Hausdorff Hierarchy -/

section PiecewiseWellOrdered

/-- A linear order `I : Type u` is *finitely piecewise well-ordered* if it is order-isomorphic
to a finite lexicographic sum `Σₗ r : Fin k, J r` of well-ordered or reverse well-ordered
linear orders. -/
def IsFinPiecewiseWellOrdered (I : Type u) [LinearOrder I] : Prop :=
  ∃ (k : ℕ) (J : Fin k → Type u) (_ : ∀ r, LinearOrder (J r)),
    (∀ r, WellFoundedLT (J r) ∨ WellFoundedGT (J r)) ∧ Nonempty (I ≃o Σₗ r : Fin k, J r)

/-- Definitional expansion of `IsFinPiecewiseWellOrdered`. -/
theorem isFinPiecewiseWellOrdered_def (I : Type u) [LinearOrder I] :
    IsFinPiecewiseWellOrdered I ↔ ∃ (k : ℕ) (J : Fin k → Type u) (_ : ∀ r, LinearOrder (J r)),
      (∀ r, WellFoundedLT (J r) ∨ WellFoundedGT (J r)) ∧ Nonempty (I ≃o Σₗ r : Fin k, J r) :=
  Iff.rfl

/-- Equational characterization of `IsFinPiecewiseWellOrdered`. -/
@[grind =] theorem isFinPiecewiseWellOrdered_iff {I : Type u} [LinearOrder I] :
    IsFinPiecewiseWellOrdered I ↔ ∃ (k : ℕ) (J : Fin k → Type u) (_ : ∀ r, LinearOrder (J r)),
      (∀ r, WellFoundedLT (J r) ∨ WellFoundedGT (J r)) ∧ Nonempty (I ≃o Σₗ r : Fin k, J r) :=
  isFinPiecewiseWellOrdered_def I

/-- Every well-ordered linear order is finitely piecewise well-ordered. -/
theorem IsFinPiecewiseWellOrdered.of_wellFoundedLT (I : Type u) [LinearOrder I]
    [WellFoundedLT I] : IsFinPiecewiseWellOrdered I :=
  ⟨1, fun _ ↦ I, fun _ ↦ inferInstance, fun _ ↦ Or.inl inferInstance,
    ⟨(OrderIso.uniqueSigmaLex (fun _ : Fin 1 ↦ I)).symm⟩⟩

/-- Every reverse well-ordered linear order is finitely piecewise well-ordered. -/
theorem IsFinPiecewiseWellOrdered.of_wellFoundedGT (I : Type u) [LinearOrder I]
    [WellFoundedGT I] : IsFinPiecewiseWellOrdered I :=
  ⟨1, fun _ ↦ I, fun _ ↦ inferInstance, fun _ ↦ Or.inr inferInstance,
    ⟨(OrderIso.uniqueSigmaLex (fun _ : Fin 1 ↦ I)).symm⟩⟩

/-- Every empty linear order is finitely piecewise well-ordered. -/
theorem IsFinPiecewiseWellOrdered.of_isEmpty (I : Type u) [LinearOrder I] [IsEmpty I] :
    IsFinPiecewiseWellOrdered I :=
  ⟨0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
    ⟨{ toEquiv := @Equiv.equivOfIsEmpty I (Σₗ r : Fin 0, Fin.elim0 r) _
         ⟨fun p ↦ Fin.elim0 (ofLex p).1⟩, map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩⟩

/-- Every finite linear order is finitely piecewise well-ordered. -/
theorem IsFinPiecewiseWellOrdered.of_finite (I : Type u) [LinearOrder I] [Finite I] :
    IsFinPiecewiseWellOrdered I := IsFinPiecewiseWellOrdered.of_wellFoundedLT I

/-- `IsFinPiecewiseWellOrdered` pulls back along any order embedding, even across universes. -/
theorem IsFinPiecewiseWellOrdered.of_orderEmbedding {I₁ : Type u} {I₂ : Type v}
    [LinearOrder I₁] [LinearOrder I₂] (hI₂ : IsFinPiecewiseWellOrdered I₂) (f : I₁ ↪o I₂) :
    IsFinPiecewiseWellOrdered I₁ := by
  obtain ⟨k, J, _, hJ, ⟨e⟩⟩ := hI₂
  let φ : I₁ ↪o Σₗ r : Fin k, J r := f.trans e.toOrderEmbedding
  refine ⟨k, fun r ↦ {i : I₁ // (ofLex (φ i)).1 = r}, fun _ ↦ inferInstance, fun r ↦ ?_,
    ⟨fiberSigmaOrderIsoOfEmb φ⟩⟩
  exact (hJ r).elim (fun _ ↦ Or.inl (wfLT_of_orderEmbedding (fiberEmbOfEmb φ r)))
    fun _ ↦ Or.inr (wfGT_of_orderEmbedding (fiberEmbOfEmb φ r))

/-- Order-isomorphic linear orders share `IsFinPiecewiseWellOrdered` across universes. -/
theorem IsFinPiecewiseWellOrdered.orderIso_iff {I₁ : Type u} {I₂ : Type v}
    [LinearOrder I₁] [LinearOrder I₂] (e : I₁ ≃o I₂) :
    IsFinPiecewiseWellOrdered I₁ ↔ IsFinPiecewiseWellOrdered I₂ :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

section SumBranchLocal

private abbrev sumBranch {k₁ k₂ : ℕ} (J₁ : Fin k₁ → Type u) (J₂ : Fin k₂ → Type u)
    (s : Fin k₁ ⊕ Fin k₂) : Type u := Sum.casesOn s J₁ J₂

private local instance instLinearOrderSumBranch {k₁ k₂ : ℕ} (J₁ : Fin k₁ → Type u)
    (J₂ : Fin k₂ → Type u) [∀ i, LinearOrder (J₁ i)] [∀ j, LinearOrder (J₂ j)]
    (s : Fin k₁ ⊕ Fin k₂) : LinearOrder (sumBranch J₁ J₂ s) :=
  match s with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance

private def finSumOrderIso (k₁ k₂ : ℕ) : Fin k₁ ⊕ₗ Fin k₂ ≃o Fin (k₁ + k₂) where
  toFun s := finSumFinEquiv (ofLex s)
  invFun r := toLex (finSumFinEquiv.symm r)
  left_inv s := by induction s using Lex.rec with | h _ => simp
  right_inv r := finSumFinEquiv.apply_symm_apply r
  map_rel_iff' {s₁ s₂} := by
    induction s₁ using Lex.rec with | h s₁ => induction s₂ using Lex.rec with | h s₂ =>
    change finSumFinEquiv s₁ ≤ finSumFinEquiv s₂ ↔ toLex s₁ ≤ toLex s₂
    rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Sum.Lex.inl_le_inl_iff,
        Fin.le_def, Fin.le_def, Fin.val_castAdd, Fin.val_castAdd]
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.le_def, Fin.val_castAdd,
        Fin.val_natAdd]; exact ⟨fun _ ↦ (Sum.Lex.inl_lt_inr i₁ j₂).le, fun _ ↦ by omega⟩
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.le_def, Fin.val_natAdd,
        Fin.val_castAdd]; exact ⟨fun _ ↦ by have := i₂.isLt; omega, fun h ↦
        (Sum.Lex.not_inr_le_inl h).elim⟩
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Sum.Lex.inr_le_inr_iff,
        Fin.le_def, Fin.le_def, Fin.val_natAdd, Fin.val_natAdd]; exact Nat.add_le_add_iff_left

private lemma wf_sumBranch {k₁ k₂ : ℕ} {J₁ : Fin k₁ → Type u} {J₂ : Fin k₂ → Type u}
    [∀ i, LinearOrder (J₁ i)] [∀ j, LinearOrder (J₂ j)]
    (hJ₁ : ∀ i, WellFoundedLT (J₁ i) ∨ WellFoundedGT (J₁ i))
    (hJ₂ : ∀ j, WellFoundedLT (J₂ j) ∨ WellFoundedGT (J₂ j)) (s : Fin k₁ ⊕ Fin k₂) :
    WellFoundedLT (sumBranch J₁ J₂ s) ∨ WellFoundedGT (sumBranch J₁ J₂ s) := by
  rcases s with i | j <;> [exact hJ₁ i; exact hJ₂ j]

private noncomputable def sigmaLexFinAddOrderIso {k₁ k₂ : ℕ} (J₁ : Fin k₁ → Type u)
    (J₂ : Fin k₂ → Type u) [∀ i, LinearOrder (J₁ i)] [∀ j, LinearOrder (J₂ j)] :
    (Σₗ i : Fin k₁, J₁ i) ⊕ₗ (Σₗ j : Fin k₂, J₂ j) ≃o
      Σₗ r : Fin (k₁ + k₂), sumBranch J₁ J₂ (finSumFinEquiv.symm r) :=
  let φ : (Σₗ i : Fin k₁, J₁ i) ⊕ₗ (Σₗ j : Fin k₂, J₂ j) →
      Σₗ s : Fin k₁ ⊕ₗ Fin k₂, sumBranch J₁ J₂ (ofLex s) := fun q ↦ match ofLex q with
    | Sum.inl p => toLex ⟨toLex (Sum.inl (ofLex p).1), (ofLex p).2⟩
    | Sum.inr p => toLex ⟨toLex (Sum.inr (ofLex p).1), (ofLex p).2⟩
  have hφ_strict : StrictMono φ := fun q₁ q₂ hlt ↦ by
    induction q₁ using Lex.rec with | h q₁ => induction q₂ using Lex.rec with | h q₂ =>
    rcases q₁ with p₁ | p₁ <;> rcases q₂ with p₂ | p₂
    · induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
      rcases Sigma.Lex.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hlt) with hi | ⟨he, hx⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inl_lt_inl_iff.mpr hi))
      · obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        change i₁ = i₂ at he; subst he; exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hx⟩)
    · exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inl_lt_inr _ _))
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
      rcases Sigma.Lex.lt_def.mp (Sum.Lex.inr_lt_inr_iff.mp hlt) with hj | ⟨he, hx⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr hj))
      · obtain ⟨j₁, x₁⟩ := p₁; obtain ⟨j₂, x₂⟩ := p₂
        change j₁ = j₂ at he; subst he; exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hx⟩)
  have hφ_surj : Function.Surjective φ := fun p ↦ by
    induction p using Lex.rec with | h p =>
    obtain ⟨s, x⟩ := p; induction s using Lex.rec with | h s =>
    cases s with
    | inl i => exact ⟨toLex (Sum.inl (toLex ⟨i, x⟩)), rfl⟩
    | inr j => exact ⟨toLex (Sum.inr (toLex ⟨j, x⟩)), rfl⟩
  (orderIsoOfStrictMonoSurjective φ hφ_strict hφ_surj).trans
    (OrderIso.sigmaLexCongr (finSumOrderIso k₁ k₂) fun s ↦
      OrderIso.castFiber (sumBranch J₁ J₂) (finSumFinEquiv.symm_apply_apply (ofLex s)).symm)

/-- `IsFinPiecewiseWellOrdered` is closed under binary lexicographic sum `⊕ₗ`. -/
theorem IsFinPiecewiseWellOrdered.sumLex {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂]
    (h₁ : IsFinPiecewiseWellOrdered I₁) (h₂ : IsFinPiecewiseWellOrdered I₂) :
    IsFinPiecewiseWellOrdered (I₁ ⊕ₗ I₂) := by
  obtain ⟨k₁, J₁, _, hJ₁, ⟨e₁⟩⟩ := h₁; obtain ⟨k₂, J₂, _, hJ₂, ⟨e₂⟩⟩ := h₂
  exact ⟨k₁ + k₂, fun r ↦ sumBranch J₁ J₂ (finSumFinEquiv.symm r), fun _ ↦ inferInstance,
    fun r ↦ wf_sumBranch hJ₁ hJ₂ (finSumFinEquiv.symm r),
    ⟨(OrderIso.sumLexCongr e₁ e₂).trans (sigmaLexFinAddOrderIso J₁ J₂)⟩⟩

end SumBranchLocal

/-- Order reversal preserves `IsFinPiecewiseWellOrdered`. -/
theorem IsFinPiecewiseWellOrdered.dual {I : Type u} [LinearOrder I]
    (h : IsFinPiecewiseWellOrdered I) : IsFinPiecewiseWellOrdered Iᵒᵈ := by
  obtain ⟨k, J, _, hJ, ⟨e⟩⟩ := h; let eIdx : (Fin k)ᵒᵈ ≃o Fin k := (finDualOrderIso k).symm
  refine ⟨k, fun r ↦ (J (OrderDual.ofDual (eIdx.symm r)))ᵒᵈ, fun _ ↦ inferInstance, fun r ↦
    (hJ (OrderDual.ofDual (eIdx.symm r))).elim (fun _ ↦ Or.inr inferInstance)
      fun _ ↦ Or.inl inferInstance, ⟨e.dual.trans (sigmaLexDualOrderIso.trans
    (OrderIso.sigmaLexCongr eIdx fun s ↦ OrderIso.castFiber
      (fun t ↦ (J (OrderDual.ofDual t))ᵒᵈ) (eIdx.symm_apply_apply s).symm))⟩⟩

/-- A linear order is finitely piecewise well-ordered iff its dual is. -/
@[simp] theorem isFinPiecewiseWellOrdered_dual {I : Type u} [LinearOrder I] :
    IsFinPiecewiseWellOrdered Iᵒᵈ ↔ IsFinPiecewiseWellOrdered I :=
  ⟨fun h ↦ (IsFinPiecewiseWellOrdered.orderIso_iff (OrderIso.dualDual I)).mpr h.dual,
    IsFinPiecewiseWellOrdered.dual⟩

/-- Every finitely piecewise well-ordered linear order is scattered. -/
theorem IsFinPiecewiseWellOrdered.isScattered {I : Type u} [LinearOrder I]
    (h : IsFinPiecewiseWellOrdered I) : Order.IsScattered I := by
  obtain ⟨k, J, _, hJ, ⟨e⟩⟩ := h
  have : ∀ r, Order.IsScattered (J r) := fun r ↦ (hJ r).elim
    (fun _ ↦ Order.instIsScatteredOfWellFoundedLT) fun _ ↦ Order.instIsScatteredOfWellFoundedGT
  exact (PaperLib.Order.OrderIso.isScattered_iff e).mpr Order.instIsScatteredSigmaLex

end PiecewiseWellOrdered

section HausdorffHierarchy

private def isHausdorffRankAtStep (α : Ordinal.{u})
    (ih : ∀ β : Ordinal.{u}, β < α → OrderType.{u} → Prop) (o : OrderType.{u}) : Prop :=
  if α = 0 then o = 0 ∨ o = 1
  else ∃ (I : Type u) (_ : LinearOrder I), IsFinPiecewiseWellOrdered I ∧
    ∃ f : I → OrderType.{u}, (∀ i, ∃ (β : Ordinal.{u}) (hβ : β < α), ih β hβ (f i)) ∧
      o = OrderType.sum f

/-- Stage `α` of Hausdorff's transfinite hierarchy on `OrderType.{u}`, defined via
`WellFounded.fix Ordinal.lt_wf` from `{0, 1}` at stage `0` under `IsFinPiecewiseWellOrdered`
lexicographic sums from strictly earlier stages. -/
def IsHausdorffRankAt (α : Ordinal.{u}) (o : OrderType.{u}) : Prop :=
  WellFounded.fix Ordinal.lt_wf isHausdorffRankAtStep α o

/-- Stage `0` characterization of `IsHausdorffRankAt`. -/
@[simp, grind =]
theorem isHausdorffRankAt_zero_iff {o : OrderType.{u}} : IsHausdorffRankAt 0 o ↔ o = 0 ∨ o = 1 := by
  rw [IsHausdorffRankAt, WellFounded.fix_eq, isHausdorffRankAtStep, ite_eq_left_iff.mpr]
  exact fun h ↦ (h rfl).elim

/-- Positive stage characterization of `IsHausdorffRankAt`. -/
theorem isHausdorffRankAt_pos_iff {α : Ordinal.{u}} (hα : 0 < α) {o : OrderType.{u}} :
    IsHausdorffRankAt α o ↔ ∃ (I : Type u) (_ : LinearOrder I), IsFinPiecewiseWellOrdered I ∧
      ∃ f : I → OrderType.{u}, (∀ i, ∃ β < α, IsHausdorffRankAt β (f i)) ∧ o = OrderType.sum f := by
  rw [IsHausdorffRankAt, WellFounded.fix_eq, isHausdorffRankAtStep, ite_eq_right_iff.mpr]
  · have hfix : ∀ (β : Ordinal.{u}) (o' : OrderType.{u}),
        WellFounded.fix Ordinal.lt_wf isHausdorffRankAtStep β o' = IsHausdorffRankAt β o' :=
      fun _ _ ↦ rfl
    simp only [hfix, exists_prop]
  · exact fun h ↦ (hα.ne' h).elim

/-- `0` lies at every stage `α` of the Hausdorff rank hierarchy. -/
theorem isHausdorffRankAt_zero (α : Ordinal.{u}) : IsHausdorffRankAt α 0 := by
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · exact isHausdorffRankAt_zero_iff.mpr (Or.inl rfl)
  · exact (isHausdorffRankAt_pos_iff hα).mpr ⟨PEmpty.{u + 1}, inferInstance,
      .of_isEmpty _, PEmpty.elim, fun x ↦ PEmpty.elim x, (OrderType.sum_of_isEmpty _).symm⟩

/-- `1` lies at every stage `α` of the Hausdorff rank hierarchy. -/
theorem isHausdorffRankAt_one (α : Ordinal.{u}) : IsHausdorffRankAt α 1 := by
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · exact isHausdorffRankAt_zero_iff.mpr (Or.inr rfl)
  · refine (isHausdorffRankAt_pos_iff hα).mpr ⟨PUnit.{u + 1}, inferInstance,
      .of_wellFoundedLT _, fun _ ↦ 1,
      fun _ ↦ ⟨0, hα, isHausdorffRankAt_zero_iff.mpr (Or.inr rfl)⟩, ?_⟩
    rw [OrderType.sum_unique, OrderType.lift_one]

/-- Cumulativity of `IsHausdorffRankAt`: stages increase monotonically with `α`. -/
theorem IsHausdorffRankAt.mono {α β : Ordinal.{u}} (hβα : β ≤ α) {o : OrderType.{u}}
    (ho : IsHausdorffRankAt β o) : IsHausdorffRankAt α o := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact ho
  · refine (isHausdorffRankAt_pos_iff ((zero_le : (0 : Ordinal.{u}) ≤ β).trans_lt hlt)).mpr
      ⟨PUnit.{u + 1}, inferInstance, .of_wellFoundedLT _, fun _ ↦ o, fun _ ↦ ⟨β, hlt, ho⟩, ?_⟩
    rw [OrderType.sum_def]; conv_lhs => rw [← OrderType.type_toType o]
    exact (OrderIso.uniqueSigmaLex (fun _ : PUnit.{u + 1} ↦ o.ToType)).symm.type_congr

/-- Sums over finitely piecewise well-ordered chains from earlier stages lie in
`IsHausdorffRankAt α`. -/
theorem IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered {α : Ordinal.{u}} (hα : 0 < α)
    {I : Type u} [LinearOrder I] (hI : IsFinPiecewiseWellOrdered I) {f : I → OrderType.{u}}
    (hf : ∀ i, ∃ β < α, IsHausdorffRankAt β (f i)) : IsHausdorffRankAt α (OrderType.sum f) :=
  (isHausdorffRankAt_pos_iff hα).mpr ⟨I, inferInstance, hI, f, hf, rfl⟩

/-- `IsHausdorffRankAt α` is downward closed under order-type embeddability `≤`. -/
theorem IsHausdorffRankAt.of_le {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₂ : IsHausdorffRankAt α o₂) (hle : o₁ ≤ o₂) : IsHausdorffRankAt α o₁ := by
  induction α using WellFoundedLT.induction generalizing o₁ o₂ with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rw [isHausdorffRankAt_zero_iff] at ho₂ ⊢
    induction o₁ using OrderType.inductionOn with | H M =>
    rcases ho₂ with rfl | rfl
    · rw [← OrderType.type_of_isEmpty (α := PEmpty.{u + 1}), OrderType.type_le_type_iff] at hle
      obtain ⟨f⟩ := hle; have : IsEmpty M := ⟨fun m ↦ isEmptyElim (f m)⟩
      exact Or.inl OrderType.type_of_isEmpty
    · rw [← OrderType.type_of_unique (α := PUnit.{u + 1}), OrderType.type_le_type_iff] at hle
      obtain ⟨f⟩ := hle; have : Subsingleton M := f.injective.subsingleton
      by_cases hne : Nonempty M
      · exact Or.inr OrderType.type_of_unique
      · have : IsEmpty M := not_nonempty_iff.mp hne; exact Or.inl OrderType.type_of_isEmpty
  · obtain ⟨I, instI, hI, f, hf, rfl⟩ := (isHausdorffRankAt_pos_iff hα).mp ho₂
    induction o₁ using OrderType.inductionOn with | H M =>
    rw [@OrderType.sum_def I instI f, OrderType.type_le_type_iff] at hle; obtain ⟨φ⟩ := hle
    let e := @fiberSigmaOrderIsoOfEmb M _ I instI (fun i ↦ (f i).ToType) _ φ
    let g : I → OrderType.{u} := fun i ↦ OrderType.type {m : M // (ofLex (φ m)).1 = i}
    rw [show OrderType.type M = @OrderType.sum I instI g from by
      rw [e.type_congr, @OrderType.sum_type I instI]]
    refine (@isHausdorffRankAt_pos_iff α hα _).mpr ⟨I, instI, hI, g, fun i ↦ ?_, rfl⟩
    obtain ⟨β, hβα, hβ⟩ := hf i; refine ⟨β, hβα, ih β hβα hβ ?_⟩
    rw [← OrderType.type_toType (f i)]
    exact (@fiberEmbOfEmb M _ I instI (fun i ↦ (f i).ToType) _ φ i).type_le_type

/-- Binary addition preserves `IsHausdorffRankAt α` at every positive ordinal stage `0 < α`. -/
theorem IsHausdorffRankAt.add {α : Ordinal.{u}} (hα : 0 < α) {o₁ o₂ : OrderType.{u}}
    (ho₁ : IsHausdorffRankAt α o₁) (ho₂ : IsHausdorffRankAt α o₂) :
    IsHausdorffRankAt α (o₁ + o₂) := by
  obtain ⟨I₁, inst₁, hI₁, f₁, hf₁, rfl⟩ := (isHausdorffRankAt_pos_iff hα).mp ho₁
  obtain ⟨I₂, inst₂, hI₂, f₂, hf₂, rfl⟩ := (isHausdorffRankAt_pos_iff hα).mp ho₂
  let f : I₁ ⊕ₗ I₂ → OrderType.{u} := fun p ↦
    match ofLex p with | Sum.inl i => f₁ i | Sum.inr j => f₂ j
  rw [show @OrderType.sum I₁ inst₁ f₁ + @OrderType.sum I₂ inst₂ f₂ =
      @OrderType.sum (I₁ ⊕ₗ I₂) _ f from by rw [@OrderType.sum_sumLex I₁ I₂ inst₁ inst₂ f]; rfl]
  refine @IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered α hα (I₁ ⊕ₗ I₂) _
    (@IsFinPiecewiseWellOrdered.sumLex I₁ I₂ inst₁ inst₂ hI₁ hI₂) f fun p ↦ ?_
  induction p using Lex.rec with | h p => rcases p with i | j <;> [exact hf₁ i; exact hf₂ j]

/-- Binary addition moves stage `α` to `α + 1`. -/
theorem IsHausdorffRankAt.add_succ {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₁ : IsHausdorffRankAt α o₁) (ho₂ : IsHausdorffRankAt α o₂) :
    IsHausdorffRankAt (α + 1) (o₁ + o₂) :=
  IsHausdorffRankAt.add (add_pos_of_nonneg_of_pos bot_le one_pos)
    (ho₁.mono (Order.le_succ α)) (ho₂.mono (Order.le_succ α))

/-- Order reversal preserves `IsHausdorffRankAt α`. -/
theorem IsHausdorffRankAt.dual {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsHausdorffRankAt α o) : IsHausdorffRankAt α (PaperLib.OrderType.dual o) := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rcases isHausdorffRankAt_zero_iff.mp ho with rfl | rfl
    · rw [OrderType.dual_zero]; exact isHausdorffRankAt_zero 0
    · rw [OrderType.dual_one]; exact isHausdorffRankAt_one 0
  · obtain ⟨I, instI, hI, f, hf, rfl⟩ := (isHausdorffRankAt_pos_iff hα).mp ho
    rw [OrderType.dual_sum]
    refine @IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered α hα Iᵒᵈ _
      (@IsFinPiecewiseWellOrdered.dual I instI hI)
      (fun i : Iᵒᵈ ↦ PaperLib.OrderType.dual (f (OrderDual.ofDual i))) fun i ↦
      let ⟨β, hβα, hβ⟩ := hf (OrderDual.ofDual i); ⟨β, hβα, ih β hβα hβ⟩

/-- `PaperLib.OrderType.dual o` has Hausdorff rank `≤ α` iff `o` does. -/
@[simp, grind =] theorem isHausdorffRankAt_dual {α : Ordinal.{u}} {o : OrderType.{u}} :
    IsHausdorffRankAt α (PaperLib.OrderType.dual o) ↔ IsHausdorffRankAt α o :=
  ⟨fun h ↦ OrderType.dual_dual o ▸ h.dual, IsHausdorffRankAt.dual⟩

/-- Every order type in `IsHausdorffRankAt α` is scattered. -/
theorem IsHausdorffRankAt.isScattered {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsHausdorffRankAt α o) : PaperLib.OrderType.IsScattered o := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · exact (isHausdorffRankAt_zero_iff.mp ho).elim
      (fun h ↦ h ▸ OrderType.isScattered_zero) fun h ↦ h ▸ OrderType.isScattered_one
  · obtain ⟨I, instI, hI, f, hf, rfl⟩ := (isHausdorffRankAt_pos_iff hα).mp ho
    exact @OrderType.IsScattered.sum I instI (@IsFinPiecewiseWellOrdered.isScattered I instI hI) f
      fun i ↦ let ⟨β, hβα, hβ⟩ := hf i; ih β hβα hβ

/-- Inductive characterization of Hausdorff's class of order types: generated from `0` and `1`
under well-ordered (`WellFoundedLT`) and reverse well-ordered (`WellFoundedGT`) lexicographic
sums. -/
inductive IsHausdorffOrderType : OrderType.{u} → Prop where
  | zero : IsHausdorffOrderType 0
  | one : IsHausdorffOrderType 1
  | sum_wellOrdered {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → OrderType.{u}) :
      (∀ i, IsHausdorffOrderType (f i)) → IsHausdorffOrderType (OrderType.sum f)
  | sum_revWellOrdered {ι : Type u} [LinearOrder ι] [WellFoundedGT ι] (f : ι → OrderType.{u}) :
      (∀ i, IsHausdorffOrderType (f i)) → IsHausdorffOrderType (OrderType.sum f)

/-- Minimality induction principle for `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.minimal {P : OrderType.{u} → Prop} (hzero : P 0) (hone : P 1)
    (hwo : ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → OrderType.{u}),
      (∀ i, P (f i)) → P (OrderType.sum f))
    (hrwo : ∀ {ι : Type u} [LinearOrder ι] [WellFoundedGT ι] (f : ι → OrderType.{u}),
      (∀ i, P (f i)) → P (OrderType.sum f))
    {o : OrderType.{u}} (ho : IsHausdorffOrderType o) : P o := by
  induction ho with
  | zero => exact hzero | one => exact hone
  | sum_wellOrdered f _ ih => exact hwo f ih | sum_revWellOrdered f _ ih => exact hrwo f ih

/-- Ordinal-indexed (`κ.ToType`) closure constructor for `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.sum_ordinal {κ : Ordinal.{u}} (f : κ.ToType → OrderType.{u})
    (hf : ∀ i, IsHausdorffOrderType (f i)) : IsHausdorffOrderType (OrderType.sum f) :=
  .sum_wellOrdered f hf

/-- Reverse ordinal-indexed (`(κ.ToType)ᵒᵈ`) closure constructor for `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.sum_ordinal_dual {κ : Ordinal.{u}} (f : (κ.ToType)ᵒᵈ → OrderType.{u})
    (hf : ∀ i, IsHausdorffOrderType (f i)) : IsHausdorffOrderType (OrderType.sum f) :=
  .sum_revWellOrdered f hf

/-- Characterization of `IsHausdorffOrderType` as the smallest class containing `0` and `1` and
closed under ordinal (`κ.ToType`) and reverse-ordinal (`(κ.ToType)ᵒᵈ`) lexicographic sums. -/
theorem isHausdorffOrderType_iff_ordinal (o : OrderType.{u}) :
    IsHausdorffOrderType o ↔ ∀ P : OrderType.{u} → Prop, P 0 → P 1 →
      (∀ (κ : Ordinal.{u}) (f : κ.ToType → OrderType.{u}), (∀ i, P (f i)) → P (OrderType.sum f)) →
      (∀ (κ : Ordinal.{u}) (f : (κ.ToType)ᵒᵈ → OrderType.{u}),
        (∀ i, P (f i)) → P (OrderType.sum f)) → P o := by
  constructor
  · intro ho P h0 h1 hord hord_dual
    refine ho.minimal h0 h1 (fun {ι} _ _ f hf ↦ ?_) (fun {ι} _ _ f hf ↦ ?_)
    · obtain ⟨e_rel⟩ := Ordinal.type_eq.mp (Ordinal.type_toType (typeLT ι))
      let e : (typeLT ι).ToType ≃o ι := OrderIso.ofRelIsoLT e_rel
      rw [← OrderType.sum_comp_orderIso e f]; exact hord (typeLT ι) _ fun i ↦ hf (e i)
    · obtain ⟨e_rel⟩ := Ordinal.type_eq.mp (Ordinal.type_toType (typeLT ιᵒᵈ))
      let e : ((typeLT ιᵒᵈ).ToType)ᵒᵈ ≃o ι :=
        (OrderIso.ofRelIsoLT e_rel).dual.trans (OrderIso.dualDual ι)
      rw [← OrderType.sum_comp_orderIso e f]; exact hord_dual (typeLT ιᵒᵈ) _ fun i ↦ hf (e i)
  · exact fun h ↦ h IsHausdorffOrderType .zero .one
      (fun _ f hf ↦ .sum_ordinal f hf) (fun _ f hf ↦ .sum_ordinal_dual f hf)

/-- Finite-indexed lexicographic sums preserve `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.sum_fin {k : ℕ} {f : Fin k → OrderType.{u}}
    (hf : ∀ i, IsHausdorffOrderType (f i)) : IsHausdorffOrderType (OrderType.sum f) := by
  have heq : OrderType.sum f = OrderType.sum (fun i : ULift.{u} (Fin k) ↦ f i.down) := by
    rw [OrderType.sum_def, OrderType.sum_def]
    refine OrderIso.type_congr
      { toFun := fun p ↦ toLex ⟨ULift.up (ofLex p).1, (ofLex p).2⟩
        invFun := fun q ↦ toLex ⟨(ofLex q).1.down, (ofLex q).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {p₁ p₂} ↦ by
          induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
          obtain ⟨i₁, _⟩ := p₁; obtain ⟨i₂, _⟩ := p₂
          by_cases hi : i₁ = i₂
          · subst hi; exact (sigmaLex_mk_le_mk_iff (β := fun i : ULift.{u} (Fin k) ↦
              (f i.down).ToType)).trans (sigmaLex_mk_le_mk_iff (β := fun i : Fin k ↦
              (f i).ToType)).symm
          · exact (sigmaLex_mk_le_mk_iff_of_ne (β := fun i : ULift.{u} (Fin k) ↦
              (f i.down).ToType) (fun h ↦ hi (congrArg ULift.down h))).trans
              (sigmaLex_mk_le_mk_iff_of_ne (β := fun i : Fin k ↦ (f i).ToType) hi).symm }
  rw [heq]; exact .sum_wellOrdered _ fun i ↦ hf i.down

/-- Finitely piecewise well-ordered lexicographic sums preserve `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.sum_of_isFinPiecewiseWellOrdered {I : Type u} [LinearOrder I]
    (hI : IsFinPiecewiseWellOrdered I) {f : I → OrderType.{u}}
    (hf : ∀ i, IsHausdorffOrderType (f i)) : IsHausdorffOrderType (OrderType.sum f) := by
  obtain ⟨k, J, instJ, hJ, ⟨e⟩⟩ := hI
  rw [← OrderType.sum_comp_orderIso e.symm f, @OrderType.sum_sigmaLex (Fin k) _ J instJ]
  refine IsHausdorffOrderType.sum_fin fun r ↦ ?_
  rcases hJ r with hlt | hgt
  · exact @IsHausdorffOrderType.sum_wellOrdered (J r) (instJ r) hlt _ fun j ↦ hf _
  · exact @IsHausdorffOrderType.sum_revWellOrdered (J r) (instJ r) hgt _ fun j ↦ hf _

private lemma exists_rankAt_of_rankAt_family {ι : Type u} [LinearOrder ι]
    (hI : IsFinPiecewiseWellOrdered ι) {f : ι → OrderType.{u}}
    (ih : ∀ i : ι, ∃ α : Ordinal.{u}, IsHausdorffRankAt α (f i)) :
    ∃ α : Ordinal.{u}, IsHausdorffRankAt α (OrderType.sum f) := by
  choose β hβ using ih
  refine ⟨(⨆ i : ι, β i) + 1, IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered
    (add_pos_of_nonneg_of_pos bot_le one_pos) hI fun i ↦
      ⟨β i, (le_ciSup Ordinal.bddAbove_of_small i).trans_lt (Order.lt_succ _), hβ i⟩⟩

/-- Equivalence between Hausdorff's inductive class `IsHausdorffOrderType` and the transfinite
rank hierarchy `∃ α, IsHausdorffRankAt α o`. -/
theorem isHausdorffOrderType_iff_exists_isHausdorffRankAt (o : OrderType.{u}) :
    IsHausdorffOrderType o ↔ ∃ α : Ordinal.{u}, IsHausdorffRankAt α o := by
  constructor
  · exact fun ho ↦ ho.minimal (P := fun x ↦ ∃ α : Ordinal.{u}, IsHausdorffRankAt α x)
      ⟨0, isHausdorffRankAt_zero 0⟩ ⟨0, isHausdorffRankAt_one 0⟩
      (fun {ι} _ _ _ ih ↦ exists_rankAt_of_rankAt_family (.of_wellFoundedLT ι) ih)
      (fun {ι} _ _ _ ih ↦ exists_rankAt_of_rankAt_family (.of_wellFoundedGT ι) ih)
  · rintro ⟨α, hα⟩
    induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hpos
    · rcases isHausdorffRankAt_zero_iff.mp hα with rfl | rfl
      · exact .zero
      · exact .one
    · obtain ⟨I, instI, hI, f, hf, rfl⟩ := (isHausdorffRankAt_pos_iff hpos).mp hα
      exact @IsHausdorffOrderType.sum_of_isFinPiecewiseWellOrdered I instI hI f fun i ↦
        let ⟨β, hβα, hβ⟩ := hf i; ih β hβα (f i) hβ

/-- Binary addition preserves `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.add {o₁ o₂ : OrderType.{u}} (ho₁ : IsHausdorffOrderType o₁)
    (ho₂ : IsHausdorffOrderType o₂) : IsHausdorffOrderType (o₁ + o₂) := by
  let f : Fin 2 → OrderType.{u} := ![o₁, o₂]
  rw [show o₁ + o₂ = OrderType.sum f from by rw [OrderType.sum_fin_two f]; rfl]
  refine IsHausdorffOrderType.sum_fin fun i ↦ ?_; fin_cases i <;> assumption

/-- Order reversal preserves `IsHausdorffOrderType`. -/
theorem IsHausdorffOrderType.dual {o : OrderType.{u}} (ho : IsHausdorffOrderType o) :
    IsHausdorffOrderType (PaperLib.OrderType.dual o) :=
  let ⟨α, hα⟩ := (isHausdorffOrderType_iff_exists_isHausdorffRankAt o).mp ho
  (isHausdorffOrderType_iff_exists_isHausdorffRankAt (PaperLib.OrderType.dual o)).mpr ⟨α, hα.dual⟩

/-- `PaperLib.OrderType.dual o` satisfies `IsHausdorffOrderType` iff `o` does. -/
@[simp, grind =] theorem isHausdorffOrderType_dual {o : OrderType.{u}} :
    IsHausdorffOrderType (PaperLib.OrderType.dual o) ↔ IsHausdorffOrderType o :=
  ⟨fun h ↦ OrderType.dual_dual o ▸ h.dual, IsHausdorffOrderType.dual⟩

/-- `IsHausdorffOrderType` is downward closed under order-type embeddability `≤`. -/
theorem IsHausdorffOrderType.of_le {o₁ o₂ : OrderType.{u}} (ho₂ : IsHausdorffOrderType o₂)
    (hle : o₁ ≤ o₂) : IsHausdorffOrderType o₁ :=
  let ⟨α, hα⟩ := (isHausdorffOrderType_iff_exists_isHausdorffRankAt o₂).mp ho₂
  (isHausdorffOrderType_iff_exists_isHausdorffRankAt o₁).mpr ⟨α, hα.of_le hle⟩

/-- Every order type in `IsHausdorffOrderType` is scattered. -/
theorem IsHausdorffOrderType.isScattered {o : OrderType.{u}} (ho : IsHausdorffOrderType o) :
    PaperLib.OrderType.IsScattered o :=
  ((isHausdorffOrderType_iff_exists_isHausdorffRankAt o).mp ho).choose_spec.isScattered

/-- A linear order `L : Type u` belongs to Hausdorff's class when `OrderType.type L` satisfies
`IsHausdorffOrderType`. -/
def IsHausdorffLinearOrder (L : Type u) [LinearOrder L] : Prop :=
  IsHausdorffOrderType (OrderType.type L)

/-- Definitional expansion of `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_def (L : Type u) [LinearOrder L] :
    IsHausdorffLinearOrder L ↔ IsHausdorffOrderType (OrderType.type L) := Iff.rfl

/-- Characterization of `IsHausdorffLinearOrder` via `OrderType.type`. -/
@[grind =] theorem isHausdorffLinearOrder_iff {L : Type u} [LinearOrder L] :
    IsHausdorffLinearOrder L ↔ IsHausdorffOrderType (OrderType.type L) := Iff.rfl

/-- Every empty linear order satisfies `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_of_isEmpty (L : Type u) [LinearOrder L] [IsEmpty L] :
    IsHausdorffLinearOrder L := by
  rw [isHausdorffLinearOrder_def, OrderType.type_of_isEmpty]; exact .zero

/-- Every singleton linear order satisfies `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_of_unique (L : Type u) [LinearOrder L] [Unique L] :
    IsHausdorffLinearOrder L := by
  rw [isHausdorffLinearOrder_def, OrderType.type_of_unique]; exact .one

private lemma orderType_eq_sum_one (L : Type u) [LinearOrder L] :
    OrderType.type L = OrderType.sum (fun _ : L ↦ (1 : OrderType.{u})) := by
  rw [show (fun _ : L ↦ (1 : OrderType.{u})) = fun _ : L ↦ OrderType.type PUnit.{u + 1} from
    funext fun _ ↦ OrderType.type_of_unique.symm, OrderType.sum_type]
  exact (OrderIso.sigmaLexUnique L (fun _ ↦ PUnit.{u + 1})).symm.type_congr

/-- Every well-ordered linear order satisfies `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_of_wellFoundedLT (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    IsHausdorffLinearOrder L := by
  rw [isHausdorffLinearOrder_def, orderType_eq_sum_one]; exact .sum_wellOrdered _ fun _ ↦ .one

/-- Every reverse well-ordered linear order satisfies `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_of_wellFoundedGT (L : Type u) [LinearOrder L] [WellFoundedGT L] :
    IsHausdorffLinearOrder L := by
  rw [isHausdorffLinearOrder_def, orderType_eq_sum_one]; exact .sum_revWellOrdered _ fun _ ↦ .one

/-- Every finite linear order satisfies `IsHausdorffLinearOrder`. -/
theorem isHausdorffLinearOrder_of_finite (L : Type u) [LinearOrder L] [Finite L] :
    IsHausdorffLinearOrder L := isHausdorffLinearOrder_of_wellFoundedLT L

/-- Binary lexicographic sums preserve `IsHausdorffLinearOrder`. -/
theorem IsHausdorffLinearOrder.sumLex {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (h₁ : IsHausdorffLinearOrder L₁) (h₂ : IsHausdorffLinearOrder L₂) :
    IsHausdorffLinearOrder (L₁ ⊕ₗ L₂) := by
  rw [isHausdorffLinearOrder_def, OrderType.type_lex_sum]; exact IsHausdorffOrderType.add h₁ h₂

/-- Well-ordered lexicographic sums preserve `IsHausdorffLinearOrder`. -/
theorem IsHausdorffLinearOrder.sigmaLex_of_wellFoundedLT {ι : Type u} [LinearOrder ι]
    [WellFoundedLT ι] {L : ι → Type u} [∀ i, LinearOrder (L i)]
    (hL : ∀ i, IsHausdorffLinearOrder (L i)) : IsHausdorffLinearOrder (Σₗ i : ι, L i) := by
  rw [isHausdorffLinearOrder_def, ← OrderType.sum_type]; exact .sum_wellOrdered _ hL

/-- Reverse well-ordered lexicographic sums preserve `IsHausdorffLinearOrder`. -/
theorem IsHausdorffLinearOrder.sigmaLex_of_wellFoundedGT {ι : Type u} [LinearOrder ι]
    [WellFoundedGT ι] {L : ι → Type u} [∀ i, LinearOrder (L i)]
    (hL : ∀ i, IsHausdorffLinearOrder (L i)) : IsHausdorffLinearOrder (Σₗ i : ι, L i) := by
  rw [isHausdorffLinearOrder_def, ← OrderType.sum_type]; exact .sum_revWellOrdered _ hL

/-- Order reversal preserves `IsHausdorffLinearOrder`. -/
theorem IsHausdorffLinearOrder.dual {L : Type u} [LinearOrder L] (hL : IsHausdorffLinearOrder L) :
    IsHausdorffLinearOrder Lᵒᵈ := by
  rw [isHausdorffLinearOrder_def, ← OrderType.dual_type]; exact IsHausdorffOrderType.dual hL

/-- A linear order satisfies `IsHausdorffLinearOrder` iff its dual does. -/
@[simp] theorem isHausdorffLinearOrder_dual {L : Type u} [LinearOrder L] :
    IsHausdorffLinearOrder Lᵒᵈ ↔ IsHausdorffLinearOrder L := by
  refine ⟨fun h ↦ ?_, IsHausdorffLinearOrder.dual⟩
  rw [isHausdorffLinearOrder_def, (OrderIso.dualDual L).type_congr, ← OrderType.dual_type]
  exact IsHausdorffOrderType.dual h

/-- Every linear order satisfying `IsHausdorffLinearOrder` is scattered. -/
theorem IsHausdorffLinearOrder.isScattered {L : Type u} [LinearOrder L]
    (hL : IsHausdorffLinearOrder L) : Order.IsScattered L :=
  OrderType.isScattered_type.mp (IsHausdorffOrderType.isScattered hL)

end HausdorffHierarchy

/-! ### 3. Transfinite Hausdorff Condensation -/

section HausdorffCondensationSection

/-- Two points `x, y : L` are `α`-Hausdorff-equivalent when `Set.uIcc x y` has rank `≤ α`. -/
def HausdorffIntervalRel (α : Ordinal.{u}) (L : Type u) [LinearOrder L] (x y : L) : Prop :=
  IsHausdorffRankAt α (OrderType.type ↥(Set.uIcc x y))

/-- Definitional expansion of `HausdorffIntervalRel`. -/
theorem hausdorffIntervalRel_def (α : Ordinal.{u}) (L : Type u) [LinearOrder L] (x y : L) :
    HausdorffIntervalRel α L x y ↔ IsHausdorffRankAt α (OrderType.type ↥(Set.uIcc x y)) := Iff.rfl

/-- Equational characterization of `HausdorffIntervalRel`. -/
@[grind =] theorem hausdorffIntervalRel_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    {x y : L} :
    HausdorffIntervalRel α L x y ↔ IsHausdorffRankAt α (OrderType.type ↥(Set.uIcc x y)) := Iff.rfl

/-- When `x ≤ y`, `HausdorffIntervalRel α L x y` holds iff `Set.Icc x y` has rank `≤ α`. -/
theorem hausdorffIntervalRel_iff_Icc {α : Ordinal.{u}} {L : Type u} [LinearOrder L] {x y : L}
    (hxy : x ≤ y) : HausdorffIntervalRel α L x y ↔
      IsHausdorffRankAt α (OrderType.type ↥(Set.Icc x y)) := by
  rw [hausdorffIntervalRel_iff, Set.uIcc_of_le hxy]

/-- At rank `0`, `HausdorffIntervalRel 0 L` collapses to equality. -/
@[simp, grind =] theorem hausdorffIntervalRel_zero_iff {L : Type u} [LinearOrder L] {x y : L} :
    HausdorffIntervalRel 0 L x y ↔ x = y := by
  rw [hausdorffIntervalRel_iff, isHausdorffRankAt_zero_iff]
  constructor
  · rintro (h0 | h1)
    · exfalso; have : Nonempty ↥(Set.uIcc x y) := ⟨⟨x, Set.left_mem_uIcc⟩⟩
      exact OrderType.type_ne_zero h0
    · rw [← OrderType.type_of_unique (α := PUnit.{u + 1}), OrderType.type_eq_type] at h1
      obtain ⟨e⟩ := h1; have hsub : Subsingleton ↥(Set.uIcc x y) := e.toEquiv.subsingleton
      exact Subtype.ext_iff.mp (hsub.elim ⟨x, Set.left_mem_uIcc⟩ ⟨y, Set.right_mem_uIcc⟩)
  · rintro rfl; rw [Set.uIcc_self]; exact Or.inr OrderType.type_of_unique

/-- `HausdorffIntervalRel α L` is monotone in the ordinal stage `α`. -/
theorem hausdorffIntervalRel_mono {α β : Ordinal.{u}} (hβα : β ≤ α) {L : Type u}
    [LinearOrder L] {x y : L} (h : HausdorffIntervalRel β L x y) : HausdorffIntervalRel α L x y :=
  IsHausdorffRankAt.mono hβα h

/-- `HausdorffIntervalRel α L` is reflexive. -/
theorem hausdorffIntervalRel_refl (α : Ordinal.{u}) (L : Type u) [LinearOrder L] (x : L) :
    HausdorffIntervalRel α L x x := by
  rw [hausdorffIntervalRel_iff, Set.uIcc_self,
    OrderType.type_of_unique]; exact isHausdorffRankAt_one α

/-- `HausdorffIntervalRel α L` is symmetric. -/
theorem hausdorffIntervalRel_symm {α : Ordinal.{u}} {L : Type u} [LinearOrder L] {x y : L}
    (h : HausdorffIntervalRel α L x y) : HausdorffIntervalRel α L y x := by
  rwa [hausdorffIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `HausdorffIntervalRel α L` as a biconditional. -/
theorem hausdorffIntervalRel_comm {α : Ordinal.{u}} {L : Type u} [LinearOrder L] {x y : L} :
    HausdorffIntervalRel α L x y ↔ HausdorffIntervalRel α L y x :=
  ⟨hausdorffIntervalRel_symm, hausdorffIntervalRel_symm⟩

private lemma hausdorffIntervalRel_trans_of_le {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    {x y z : L} (hxz : x ≤ z) (hxy : HausdorffIntervalRel α L x y)
    (hyz : HausdorffIntervalRel α L y z) : HausdorffIntervalRel α L x z := by
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rw [hausdorffIntervalRel_zero_iff] at hxy hyz ⊢; exact hxy.trans hyz
  · rw [hausdorffIntervalRel_iff_Icc hxz]
    rcases le_or_gt y x with hyx | hxy_lt
    · exact ((hausdorffIntervalRel_iff_Icc (hyx.trans hxz)).mp hyz).of_le
        (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Icc_subset_Icc_left hyx))
          fun _ _ h ↦ h).type_le_type
    · rcases le_or_gt z y with hzy | hyz_lt
      · exact ((hausdorffIntervalRel_iff_Icc (hxz.trans hzy)).mp hxy).of_le
          (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Icc_subset_Icc_right hzy))
            fun _ _ h ↦ h).type_le_type
      · have hleft : IsHausdorffRankAt α (OrderType.type ↥(Set.Ico x y)) :=
          ((hausdorffIntervalRel_iff_Icc hxy_lt.le).mp hxy).of_le (OrderEmbedding.ofStrictMono
            (Set.inclusion Set.Ico_subset_Icc_self) fun _ _ h ↦ h).type_le_type
        rw [show OrderType.type ↥(Set.Icc x z) =
            OrderType.type ↥(Set.Ico x y) + OrderType.type ↥(Set.Icc y z) from by
          rw [← OrderType.type_lex_sum]; exact (iccSplitOrderIso hxy_lt.le hyz_lt.le).type_congr]
        exact IsHausdorffRankAt.add hα hleft ((hausdorffIntervalRel_iff_Icc hyz_lt.le).mp hyz)

/-- `HausdorffIntervalRel α L` is transitive. -/
theorem hausdorffIntervalRel_trans {α : Ordinal.{u}} {L : Type u} [LinearOrder L] {x y z : L}
    (hxy : HausdorffIntervalRel α L x y) (hyz : HausdorffIntervalRel α L y z) :
    HausdorffIntervalRel α L x z :=
  (le_total x z).elim (fun h ↦ hausdorffIntervalRel_trans_of_le h hxy hyz) fun h ↦
    hausdorffIntervalRel_symm (hausdorffIntervalRel_trans_of_le h
      (hausdorffIntervalRel_symm hyz) (hausdorffIntervalRel_symm hxy))

/-- Every `HausdorffIntervalRel α L` equivalence class is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_hausdorffIntervalRel (α : Ordinal.{u}) (L : Type u) [LinearOrder L]
    (x : L) : Set.OrdConnected {y : L | HausdorffIntervalRel α L x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have hle : OrderType.type ↥(Set.Icc a z) ≤ OrderType.type ↥(Set.Icc a b) :=
    (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Icc_subset_Icc_right hz.2))
      fun _ _ h ↦ h).type_le_type
  exact hausdorffIntervalRel_trans ha ((hausdorffIntervalRel_iff_Icc hz.1).mpr
    (((hausdorffIntervalRel_iff_Icc (hz.1.trans hz.2)).mp
      (hausdorffIntervalRel_trans (hausdorffIntervalRel_symm ha) hb)).of_le hle))

/-- The `α`-th transfinite Hausdorff condensation `PaperLib.Order.Condensation L` on `L`. -/
def hausdorffCondensation (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    PaperLib.Order.Condensation L where
  r := HausdorffIntervalRel α L
  iseqv := ⟨hausdorffIntervalRel_refl α L, hausdorffIntervalRel_symm, hausdorffIntervalRel_trans⟩
  ordConnected_class' := ordConnected_hausdorffIntervalRel α L

/-- Definitional relation of `hausdorffCondensation`. -/
theorem hausdorffCondensation_def (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    (hausdorffCondensation L α).r = HausdorffIntervalRel α L := by rfl

/-- Relation characterization of `hausdorffCondensation`. -/
@[simp] theorem hausdorffCondensation_rel_iff {L : Type u} [LinearOrder L] {α : Ordinal.{u}}
    {x y : L} : (hausdorffCondensation L α).r x y ↔ HausdorffIntervalRel α L x y := Iff.rfl

/-- The `α`-th Hausdorff condensation quotient `L / ∼_α` of `L`. -/
abbrev HausdorffCondensation (L : Type u) [LinearOrder L] (α : Ordinal.{u}) : Type u :=
  (hausdorffCondensation L α).Quotient

/-- At stage `0`, `HausdorffCondensation L 0` is order-isomorphic to `L`. -/
noncomputable def hausdorffCondensationZeroOrderIso (L : Type u) [LinearOrder L] :
    HausdorffCondensation L 0 ≃o L :=
  (hausdorffCondensation L 0).quotientOrderIsoOfSurjective OrderHom.id Function.surjective_id
    fun _ _ ↦ hausdorffIntervalRel_zero_iff

/-- Forward evaluation of `hausdorffCondensationZeroOrderIso`. -/
@[simp, grind =] theorem hausdorffCondensationZeroOrderIso_apply {L : Type u} [LinearOrder L]
    (x : L) : hausdorffCondensationZeroOrderIso L ((hausdorffCondensation L 0).mk x) = x :=
  (hausdorffCondensation L 0).quotientOrderIsoOfSurjective_mk OrderHom.id
    Function.surjective_id (fun _ _ ↦ hausdorffIntervalRel_zero_iff) x

private lemma isHausdorffRankAt_succ_classOf_inter_Ici (L : Type u) [LinearOrder L]
    (α : Ordinal.{u}) (x₀ : L) : IsHausdorffRankAt (α + 1)
      (OrderType.type ↥((hausdorffCondensation L α).classOf x₀ ∩ Set.Ici x₀)) := by
  let S := ↥((hausdorffCondensation L α).classOf x₀ ∩ Set.Ici x₀)
  obtain ⟨f, hf⟩ := PaperLib.Order.exists_strictMono_isCofinal_range S
  let ι := (Order.cof S).ord.ToType
  have hex : ∀ u : S, {i : ι | u ≤ f i}.Nonempty := fun u ↦ let ⟨_, ⟨i, rfl⟩, huy⟩ := hf u; ⟨i, huy⟩
  let idx : S → ι := fun u ↦ WellFounded.min wellFounded_lt {i : ι | u ≤ f i} (hex u)
  let ψ : (Σₗ i : ι, {u : S // (∀ j < i, f j < u) ∧ u ≤ f i}) → S := fun p ↦ (ofLex p).2.1
  have hψ_strict : StrictMono ψ := fun p₁ p₂ hlt ↦ by
    induction p₁ using Lex.rec with | h p₁ => induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨i₁, u₁⟩ := p₁; obtain ⟨i₂, u₂⟩ := p₂; dsimp only [ψ, ofLex_toLex]
    rcases Sigma.Lex.lt_def.mp hlt with hi | ⟨heq, hu⟩
    · exact u₁.2.2.trans_lt (u₂.2.1 i₁ hi)
    · change i₁ = i₂ at heq; subst heq; exact Subtype.coe_lt_coe.mpr hu
  have hψ_surj : Function.Surjective ψ := fun u ↦ ⟨toLex ⟨idx u, ⟨u, fun j hj ↦ by
    by_contra! hle; exact WellFounded.not_lt_min wellFounded_lt {i : ι | u ≤ f i} hle hj,
    WellFounded.min_mem wellFounded_lt {i : ι | u ≤ f i} (hex u)⟩⟩, rfl⟩
  rw [(orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm.type_congr, ← OrderType.sum_type]
  refine IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered
    (add_pos_of_nonneg_of_pos bot_le one_pos) (IsFinPiecewiseWellOrdered.of_wellFoundedLT ι)
    fun i ↦ ⟨α, Order.lt_succ α, ((hausdorffCondensation L α).mem_classOf_iff.mp (f i).2.1).of_le
      (OrderEmbedding.ofStrictMono (fun u ↦ ⟨u.1.1, Set.mem_uIcc.mpr
        (Or.inl ⟨u.1.2.2, Subtype.coe_le_coe.mpr u.2.2⟩)⟩) fun _ _ h ↦ h).type_le_type⟩

private lemma hausdorffIntervalRel_dual_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    {x y : L} : HausdorffIntervalRel α Lᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) ↔
      HausdorffIntervalRel α L x y := by
  rw [hausdorffIntervalRel_iff, hausdorffIntervalRel_iff, (uIccDualOrderIso x y).type_congr,
    ← OrderType.dual_type, isHausdorffRankAt_dual]

private lemma isHausdorffRankAt_succ_classOf_inter_Iic (L : Type u) [LinearOrder L]
    (α : Ordinal.{u}) (y₀ : L) : IsHausdorffRankAt (α + 1)
      (OrderType.type ↥((hausdorffCondensation L α).classOf y₀ ∩ Set.Iic y₀)) := by
  let S₁ := ↥((hausdorffCondensation L α).classOf y₀ ∩ Set.Iic y₀)
  let S₂ := ↥((hausdorffCondensation Lᵒᵈ α).classOf (OrderDual.toDual y₀) ∩
    Set.Ici (OrderDual.toDual y₀))
  let e : S₁ᵒᵈ ≃o S₂ :=
    { toFun := fun a ↦ ⟨OrderDual.toDual (OrderDual.ofDual a).1,
        hausdorffIntervalRel_dual_iff.mpr (OrderDual.ofDual a).2.1,
        OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual a).2.2⟩
      invFun := fun b ↦ OrderDual.toDual ⟨OrderDual.ofDual b.1,
        hausdorffIntervalRel_dual_iff.mp b.2.1, OrderDual.toDual_le_toDual.mp b.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine isHausdorffRankAt_dual.mp ?_
  rw [OrderType.dual_type, e.type_congr]
  exact isHausdorffRankAt_succ_classOf_inter_Ici Lᵒᵈ α (OrderDual.toDual y₀)

/-- If `hausdorffCondensation L α = hausdorffCondensation L (α + 1)`, then
`HausdorffCondensation L α` is densely ordered. -/
theorem hausdorffCondensation_dense_of_stabilizes {L : Type u} [LinearOrder L] {α : Ordinal.{u}}
    (hstab : hausdorffCondensation L α = hausdorffCondensation L (α + 1)) :
    DenselyOrdered (HausdorffCondensation L α) where
  dense c₁ c₂ := (hausdorffCondensation L α).ind₂ (fun x₀ y₀ hlt ↦ by
    obtain ⟨hxy, hn⟩ := (hausdorffCondensation L α).mk_lt_mk_iff.mp hlt
    by_contra! hno; let c := hausdorffCondensation L α
    have heq_y : ∀ z ∈ Set.Icc x₀ y₀, c.mk z ≠ c.mk x₀ → c.mk z = c.mk y₀ := fun z hz hzx ↦
      le_antisymm (c.mk_le_mk_iff.mpr (Or.inl hz.2))
        (hno (c.mk z) (lt_of_le_of_ne (c.mk_le_mk_iff.mpr (Or.inl hz.1)) hzx.symm))
    have hsep : ∀ u v : ↥(Set.Icc x₀ y₀),
        c.mk u.1 = c.mk x₀ → c.mk v.1 ≠ c.mk x₀ → u.1 < v.1 := fun u v hu hv ↦
      c.lt_of_mem_classOf_of_lt_of_not_rel hxy hn
        (c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp hu.symm))
        (c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp (heq_y v.1 v.2 hv).symm))
    have hL : IsHausdorffRankAt (α + 1)
        (OrderType.type ↥({z : L | c.mk z = c.mk x₀} ∩ Set.Icc x₀ y₀)) :=
      (isHausdorffRankAt_succ_classOf_inter_Ici L α x₀).of_le (OrderEmbedding.ofStrictMono
        (fun z : ↥({z : L | c.mk z = c.mk x₀} ∩ Set.Icc x₀ y₀) ↦
          ⟨z.1, c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp z.2.1.symm), z.2.2.1⟩)
        fun _ _ h ↦ h).type_le_type
    have hR : IsHausdorffRankAt (α + 1)
        (OrderType.type ↥({z : L | ¬ c.mk z = c.mk x₀} ∩ Set.Icc x₀ y₀)) :=
      (isHausdorffRankAt_succ_classOf_inter_Iic L α y₀).of_le (OrderEmbedding.ofStrictMono
        (fun z : ↥({z : L | ¬ c.mk z = c.mk x₀} ∩ Set.Icc x₀ y₀) ↦
          ⟨z.1, c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp (heq_y z.1 z.2.2 z.2.1).symm), z.2.2.2⟩)
        fun _ _ h ↦ h).type_le_type
    have hIcc : IsHausdorffRankAt (α + 1) (OrderType.type ↥(Set.Icc x₀ y₀)) := by
      rw [show OrderType.type ↥(Set.Icc x₀ y₀) = OrderType.type ↥({z : L | c.mk z = c.mk x₀} ∩
          Set.Icc x₀ y₀) + OrderType.type ↥({z : L | ¬ c.mk z = c.mk x₀} ∩ Set.Icc x₀ y₀) from by
        rw [← OrderType.type_lex_sum]
        exact (iccBinaryPartitionOrderIso (fun z ↦ c.mk z = c.mk x₀) hsep).type_congr]
      exact IsHausdorffRankAt.add (add_pos_of_nonneg_of_pos bot_le one_pos) hL hR
    exact hn (hstab ▸ ((hausdorffIntervalRel_iff_Icc hxy.le).mpr hIcc))) c₁ c₂

/-- For any linear order `L : Type u`, the transfinite sequence of Hausdorff condensations
stabilizes at some stage `α : Ordinal.{u}`. -/
theorem exists_hausdorffCondensation_stabilizes (L : Type u) [LinearOrder L] :
    ∃ α : Ordinal.{u}, hausdorffCondensation L α = hausdorffCondensation L (α + 1) := by
  let θ : Ordinal.{u} := (Order.succ #(Set (L × L))).ord
  let G : θ.ToType → Set (L × L) := fun b ↦
    {p : L × L | HausdorffIntervalRel (Ordinal.typein (α := θ.ToType) (· < ·) b) L p.1 p.2}
  have hnotinj : ¬ Function.Injective G := fun h ↦
    (by rw [Cardinal.mk_toType, Cardinal.card_ord]; exact Order.lt_succ #(Set (L × L)) :
      #(Set (L × L)) < #θ.ToType).not_ge (Cardinal.mk_le_of_injective h)
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨b₁, b₂, heq, hne⟩ := hnotinj
  obtain ⟨a, b, hab, hGab⟩ : ∃ a b : θ.ToType, a < b ∧ G a = G b :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨b₁, b₂, h, heq⟩) fun h ↦ ⟨b₂, b₁, h, heq.symm⟩
  let α : Ordinal.{u} := Ordinal.typein (α := θ.ToType) (· < ·) a
  refine ⟨α, PaperLib.Order.Condensation.ext fun x y ↦ ⟨hausdorffIntervalRel_mono (Order.le_succ α),
    fun h ↦ ?_⟩⟩
  have hmem : (x, y) ∈ G b := hausdorffIntervalRel_mono
    (Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein (· < ·)).mpr hab)) h
  rwa [← hGab] at hmem

/-- For any scattered linear order `L : Type u`, there exists `α : Ordinal.{u}` such that
`HausdorffCondensation L α` collapses to a subsingleton. -/
theorem hausdorffCondensation_subsingleton_of_isScattered (L : Type u) [LinearOrder L]
    (hL : Order.IsScattered L) : ∃ α : Ordinal.{u}, Subsingleton (HausdorffCondensation L α) := by
  obtain ⟨α, hstab⟩ := exists_hausdorffCondensation_stabilizes L
  refine ⟨α, ?_⟩; by_contra hnot
  obtain ⟨c₁, c₂, hne⟩ := not_subsingleton_iff_nontrivial.mp hnot
  have hd : DenselyOrdered (HausdorffCondensation L α) :=
    hausdorffCondensation_dense_of_stabilizes hstab
  have hsc : Order.IsScattered (HausdorffCondensation L α) :=
    Order.IsScattered.of_orderEmbedding (hausdorffCondensation L α).outEmbedding
  refine (Order.isScattered_iff_forall_nontrivial_not_denselyOrdered.mp hsc) Set.univ
    ⟨c₁, trivial, c₂, trivial, hne⟩ ⟨fun a b hab ↦ ?_⟩
  obtain ⟨m, ham, hmb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
  exact ⟨⟨m, trivial⟩, ham, hmb⟩

end HausdorffCondensationSection

/-! ### 4. Closure of Scatteredness under Generalized Sums and Products -/

section ScatteredClosure

/-- Scattered linear orders are closed under arbitrary generalized lexicographic sums over a
scattered index order. -/
theorem scattered_closedUnder_scatteredLexSum {I : Type u} [LinearOrder I]
    (hI : Order.IsScattered I) {L : I → Type v} [∀ i, LinearOrder (L i)]
    (hL : ∀ i, Order.IsScattered (L i)) : Order.IsScattered (linearOrderGeneralizedSum I L) :=
  Order.instIsScatteredSigmaLex (hι := hI) (hα := hL)

/-- Every fiber of a scattered generalized lexicographic sum is scattered. -/
theorem scattered_of_scatteredLexSum_fibers {I : Type u} [LinearOrder I] {L : I → Type v}
    [∀ i, LinearOrder (L i)] (h : Order.IsScattered (linearOrderGeneralizedSum I L)) (i : I) :
    Order.IsScattered (L i) := Order.IsScattered.of_orderEmbedding (hβ := h) (.sigmaLexMk i)

/-- If every fiber of a scattered generalized lexicographic sum is nonempty, then `I` is
scattered. -/
theorem scattered_of_scatteredLexSum_index {I : Type u} [LinearOrder I] {L : I → Type v}
    [∀ i, LinearOrder (L i)] (hnon : ∀ i, Nonempty (L i))
    (h : Order.IsScattered (linearOrderGeneralizedSum I L)) : Order.IsScattered I :=
  Order.IsScattered.of_orderEmbedding (hβ := h) <| OrderEmbedding.ofStrictMono
    (fun i ↦ (toLex ⟨i, Classical.choice (hnon i)⟩ : linearOrderGeneralizedSum I L))
    fun _ _ hlt ↦ Sigma.Lex.lt_def.mpr (Or.inl hlt)

/-- Scatteredness equivalence for generalized lexicographic sums with nonempty fibers. -/
theorem scatteredLexSum_iff {I : Type u} [LinearOrder I] {L : I → Type v}
    [∀ i, LinearOrder (L i)] (hnon : ∀ i, Nonempty (L i)) : Order.IsScattered
      (linearOrderGeneralizedSum I L) ↔ Order.IsScattered I ∧ ∀ i, Order.IsScattered (L i) :=
  ⟨fun h ↦ ⟨scattered_of_scatteredLexSum_index hnon h, scattered_of_scatteredLexSum_fibers h⟩,
    fun ⟨hI, hL⟩ ↦ scattered_closedUnder_scatteredLexSum hI hL⟩

/-- Binary lexicographic sums of scattered linear orders are scattered. -/
theorem scattered_closedUnder_sumLex {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (hA : Order.IsScattered A) (hB : Order.IsScattered B) : Order.IsScattered (A ⊕ₗ B) :=
  Order.instIsScatteredSumLex (hα := hA) (hβ := hB)

/-- A binary lexicographic sum `A ⊕ₗ B` is scattered iff both `A` and `B` are scattered. -/
theorem scattered_sumLex_iff {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B] :
    Order.IsScattered (A ⊕ₗ B) ↔ Order.IsScattered A ∧ Order.IsScattered B :=
  ⟨fun h ↦ ⟨Order.IsScattered.of_orderEmbedding (hβ := h) (OrderEmbedding.ofStrictMono
    (fun a : A ↦ (toLex (Sum.inl a) : A ⊕ₗ B)) fun _ _ hlt ↦ Sum.Lex.inl_lt_inl_iff.mpr hlt),
    Order.IsScattered.of_orderEmbedding (hβ := h) (OrderEmbedding.ofStrictMono
      (fun b : B ↦ (toLex (Sum.inr b) : A ⊕ₗ B)) fun _ _ hlt ↦ Sum.Lex.inr_lt_inr_iff.mpr hlt)⟩,
    fun ⟨hA, hB⟩ ↦ scattered_closedUnder_sumLex hA hB⟩

/-- Binary lexicographic products of scattered linear orders are scattered. -/
theorem scattered_closedUnder_prodLex {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (hA : Order.IsScattered A) (hB : Order.IsScattered B) : Order.IsScattered (A ×ₗ B) :=
  (PaperLib.Order.OrderIso.isScattered_iff (OrderIso.sigmaLexProdLex A B)).mp
    (scattered_closedUnder_scatteredLexSum hA fun _ ↦ hB)

/-- A binary lexicographic product `A ×ₗ B` of nonempty linear orders is scattered iff both
`A` and `B` are scattered. -/
theorem scattered_prodLex_iff {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    [Nonempty A] [Nonempty B] :
    Order.IsScattered (A ×ₗ B) ↔ Order.IsScattered A ∧ Order.IsScattered B :=
  ⟨fun h ↦ ⟨Order.IsScattered.of_orderEmbedding (hβ := h) (OrderEmbedding.ofStrictMono
    (fun a : A ↦ toLex (a, Classical.arbitrary B)) fun _ _ hlt ↦ Prod.Lex.lt_iff.mpr (Or.inl hlt)),
    Order.IsScattered.of_orderEmbedding (hβ := h) (OrderEmbedding.ofStrictMono
      (fun b : B ↦ toLex (Classical.arbitrary A, b))
      fun _ _ hlt ↦ Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩))⟩,
    fun ⟨hA, hB⟩ ↦ scattered_closedUnder_prodLex hA hB⟩

end ScatteredClosure

/-! ### 5. Hausdorff's Structure Theorem for Arbitrary Scattered Linear Orders -/

section HausdorffStructureTheorem

/-- **Hausdorff's Structure Theorem (Rank Form)** for arbitrary (possibly uncountable) linear
orders: `L : Type u` is scattered iff its order type has a Hausdorff rank `α : Ordinal.{u}`. -/
theorem hausdorffRank_scattered_iff (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ ∃ α : Ordinal.{u}, IsHausdorffRankAt α (OrderType.type L) := by
  refine ⟨fun hL ↦ ?_, fun ⟨_, hα⟩ ↦ OrderType.isScattered_type.mp hα.isScattered⟩
  obtain ⟨α, hsub⟩ := hausdorffCondensation_subsingleton_of_isScattered L hL
  by_cases hne : Nonempty L
  · obtain ⟨x₀⟩ := hne
    have hall : ∀ y : L, (hausdorffCondensation L α).r x₀ y :=
      (hausdorffCondensation L α).subsingleton_quotient_iff.mp hsub x₀
    have hsub_eq (S : Set L) : S = (hausdorffCondensation L α).classOf x₀ ∩ S := Set.ext fun y ↦
      ⟨fun hy ↦ ⟨(hausdorffCondensation L α).mem_classOf_iff.mpr (hall y), hy⟩, (·.2)⟩
    have hIic : IsHausdorffRankAt (α + 1) (OrderType.type ↥(Set.Iic x₀)) := by
      rw [hsub_eq (Set.Iic x₀)]; exact isHausdorffRankAt_succ_classOf_inter_Iic L α x₀
    have hIci : IsHausdorffRankAt (α + 1) (OrderType.type ↥(Set.Ici x₀)) := by
      rw [hsub_eq (Set.Ici x₀)]; exact isHausdorffRankAt_succ_classOf_inter_Ici L α x₀
    have hIoi : IsHausdorffRankAt (α + 1) (OrderType.type ↥(Set.Ioi x₀)) := hIci.of_le
      (OrderEmbedding.ofStrictMono (Set.inclusion Set.Ioi_subset_Ici_self)
        fun _ _ h ↦ h).type_le_type
    refine ⟨α + 1, ?_⟩
    rw [show OrderType.type L = OrderType.type ↥(Set.Iic x₀) + OrderType.type ↥(Set.Ioi x₀) from by
      rw [← Set.compl_Iic, ← OrderType.type_lex_sum]
      exact (PaperLib.IsLowerSet.sumLexComplOrderIso (IsLowerSet.Iic x₀)).type_congr]
    exact IsHausdorffRankAt.add (add_pos_of_nonneg_of_pos bot_le one_pos) hIic hIoi
  · have : IsEmpty L := not_nonempty_iff.mp hne
    exact ⟨0, by rw [OrderType.type_of_isEmpty]; exact isHausdorffRankAt_zero 0⟩

/-- **Hausdorff's Structure Theorem** for arbitrary (possibly uncountable) linear orders:
`L : Type u` is scattered iff `L` belongs to Hausdorff's inductive class
`IsHausdorffLinearOrder L`. -/
theorem hausdorff_scatteredHierarchy_exhausts (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ IsHausdorffLinearOrder L := by
  rw [hausdorffRank_scattered_iff, isHausdorffLinearOrder_def,
    isHausdorffOrderType_iff_exists_isHausdorffRankAt]

/-- Order-type form of Hausdorff's Structure Theorem (`IsHausdorffOrderType`). -/
theorem orderType_isScattered_iff_isHausdorffOrderType (o : OrderType.{u}) :
    PaperLib.OrderType.IsScattered o ↔ IsHausdorffOrderType o := by
  induction o using OrderType.inductionOn with | H L =>
  rw [OrderType.isScattered_type, hausdorff_scatteredHierarchy_exhausts, isHausdorffLinearOrder_def]

/-- Order-type form of Hausdorff's Structure Theorem (`IsHausdorffRankAt`). -/
theorem orderType_isScattered_iff_exists_isHausdorffRankAt (o : OrderType.{u}) :
    PaperLib.OrderType.IsScattered o ↔ ∃ α : Ordinal.{u}, IsHausdorffRankAt α o := by
  rw [orderType_isScattered_iff_isHausdorffOrderType,
    isHausdorffOrderType_iff_exists_isHausdorffRankAt]

/-- `IsHausdorffLinearOrder` pulls back along any order embedding, even across universes. -/
theorem IsHausdorffLinearOrder.of_orderEmbedding {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (hL₂ : IsHausdorffLinearOrder L₂) (f : L₁ ↪o L₂) :
    IsHausdorffLinearOrder L₁ :=
  (hausdorff_scatteredHierarchy_exhausts L₁).mp
    (Order.IsScattered.of_orderEmbedding (hβ := hL₂.isScattered) f)

/-- Order-isomorphic linear orders share `IsHausdorffLinearOrder` across universes. -/
theorem IsHausdorffLinearOrder.orderIso_iff {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsHausdorffLinearOrder L₁ ↔ IsHausdorffLinearOrder L₂ :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

end HausdorffStructureTheorem

/-! ### 6. Concrete Witnesses (Uncountable, Negative, and Condensation Collapse) -/

section ConcreteWitnesses

private lemma isHausdorffRankAt_one_of_wellFoundedLT (L : Type u) [LinearOrder L]
    [WellFoundedLT L] : IsHausdorffRankAt 1 (OrderType.type L) := by
  rw [orderType_eq_sum_one]
  refine IsHausdorffRankAt.sum_of_isFinPiecewiseWellOrdered one_pos
    (IsFinPiecewiseWellOrdered.of_wellFoundedLT L) fun _ ↦ ⟨0, one_pos, ?_⟩
  rw [isHausdorffRankAt_zero_iff]; exact Or.inr rfl

/-- The first uncountable ordinal carrier `(Ordinal.omega 1 : Ordinal.{0}).ToType` is
uncountable and nontrivial. -/
theorem omega1_uncountable_nontrivial :
    ¬ Countable (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      Nontrivial (Ordinal.omega 1 : Ordinal.{0}).ToType := by
  have hcard : Cardinal.aleph0 < #(Ordinal.omega 1 : Ordinal.{0}).ToType := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]; exact Cardinal.aleph0_lt_aleph_one
  exact ⟨fun _ ↦ hcard.not_ge Cardinal.mk_le_aleph0,
    Cardinal.one_lt_iff_nontrivial.mp (Cardinal.one_lt_aleph0.trans hcard)⟩

/-- Uncountable scattered witness: `(Ordinal.omega 1 : Ordinal.{0}).ToType` is scattered and
satisfies `IsHausdorffLinearOrder`. -/
theorem omega1_scattered_and_isHausdorffLinearOrder :
    Order.IsScattered (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      IsHausdorffLinearOrder (Ordinal.omega 1 : Ordinal.{0}).ToType :=
  ⟨inferInstance, isHausdorffLinearOrder_of_wellFoundedLT _⟩

/-- Exact rank witness: `(Ordinal.omega 1 : Ordinal.{0}).ToType` has Hausdorff rank at `1`. -/
theorem isHausdorffRankAt_one_omega1 :
    IsHausdorffRankAt 1 (OrderType.type (Ordinal.omega 1 : Ordinal.{0}).ToType) :=
  isHausdorffRankAt_one_of_wellFoundedLT _

/-- Negative non-scattered witness: `ℚ` does not satisfy `IsHausdorffLinearOrder`. -/
theorem not_isHausdorffLinearOrder_rat : ¬ IsHausdorffLinearOrder ℚ := fun h ↦
  Order.not_isScattered_rat ((hausdorff_scatteredHierarchy_exhausts ℚ).mpr h)

/-- Negative non-scattered witness: `ℝ` does not satisfy `IsHausdorffLinearOrder`. -/
theorem not_isHausdorffLinearOrder_real : ¬ IsHausdorffLinearOrder ℝ := fun h ↦
  Order.not_isScattered_real ((hausdorff_scatteredHierarchy_exhausts ℝ).mpr h)

/-- Non-collapse witness at stage `0` on `ℤ`: `HausdorffCondensation ℤ 0` is nontrivial. -/
theorem hausdorffCondensation_int_zero_nontrivial : Nontrivial (HausdorffCondensation ℤ 0) :=
  (hausdorffCondensationZeroOrderIso ℤ).symm.injective.nontrivial

/-- Collapse witness at stage `1` on `ℤ`: `HausdorffCondensation ℤ 1 ≃o PUnit`. -/
theorem hausdorffCondensation_int_one_subsingleton : Subsingleton (HausdorffCondensation ℤ 1) ∧
    Nonempty (HausdorffCondensation ℤ 1 ≃o PUnit.{1}) := by
  have hall : ∀ x y : ℤ, (hausdorffCondensation ℤ 1).r x y := fun x y ↦ by
    rw [hausdorffCondensation_rel_iff, hausdorffIntervalRel_iff]
    have : Finite ↥(Set.uIcc x y) := (Set.finite_Icc (min x y) (max x y)).to_subtype
    exact isHausdorffRankAt_one_of_wellFoundedLT ↥(Set.uIcc x y)
  exact ⟨(hausdorffCondensation ℤ 1).subsingleton_quotient_iff.mpr hall,
    (hausdorffCondensation ℤ 1).nonempty_quotient_orderIso_punit_iff.mpr ⟨⟨0⟩, hall⟩⟩

/-- Non-collapse witness at stage `0` on `ω₁`: `HausdorffCondensation ω₁ 0` is nontrivial. -/
theorem hausdorffCondensation_omega1_zero_nontrivial :
    Nontrivial (HausdorffCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType 0) :=
  let _ : Nontrivial (Ordinal.omega 1 : Ordinal.{0}).ToType := omega1_uncountable_nontrivial.2
  (hausdorffCondensationZeroOrderIso _).symm.injective.nontrivial

/-- Collapse witness at stage `1` on `ω₁`: `HausdorffCondensation ω₁ 1 ≃o PUnit`. -/
theorem hausdorffCondensation_omega1_one_subsingleton :
    Subsingleton (HausdorffCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType 1) ∧
      Nonempty (HausdorffCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType 1 ≃o PUnit.{1}) := by
  have hall : ∀ x y : (Ordinal.omega 1 : Ordinal.{0}).ToType,
      (hausdorffCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType 1).r x y := fun x y ↦ by
    rw [hausdorffCondensation_rel_iff, hausdorffIntervalRel_iff]
    exact isHausdorffRankAt_one_of_wellFoundedLT ↥(Set.uIcc x y)
  have hne : Nonempty (Ordinal.omega 1 : Ordinal.{0}).ToType := Cardinal.mk_ne_zero_iff.mp
    (by rw [Cardinal.mk_toType, Ordinal.card_omega]; exact (Cardinal.aleph_pos 1).ne')
  exact ⟨(hausdorffCondensation _ 1).subsingleton_quotient_iff.mpr hall,
    (hausdorffCondensation _ 1).nonempty_quotient_orderIso_punit_iff.mpr ⟨hne, hall⟩⟩

end ConcreteWitnesses

end

end PaperLib.Order.LinearOrder.HausdorffRank
