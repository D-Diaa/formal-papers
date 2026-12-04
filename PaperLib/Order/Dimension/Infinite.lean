module

public import PaperLib.Order.Dimension.Basic
public import PaperLib.Order.Dimension.Product
public import PaperLib.Order.Dimension.LexSum
public import Mathlib.SetTheory.Cardinal.ENat

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Hom.WithTopBot
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Infinite Order Dimension, Cardinal Dimension, and Bounded Dimension

This module extends Dushnik–Miller order dimension (`PaperLib.Order.Dimension.Basic`,
`PaperLib.Order.Dimension.Product`, `PaperLib.Order.Dimension.LexSum`) to arbitrary
(possibly infinite) partial orders:

1. **Cardinal order dimension** (`Order.HasCardinalRealizer`, `Order.HasCardinalChainProduct`,
   `Order.cardinalDim`, `Order.toENat_cardinalDim`, `Order.cardinalDim_sigmaLex`): cardinal
   Dushnik–Miller theorem, finite agreement, functoriality, low dimensions, and lexicographic
   sums.
2. **Extended product bounds and Kirby Baker's theorem** (`Order.orderDim_prod_le`,
   `Order.orderDim_pi_le`, `Order.orderDim_prod_of_exists_isBot_isTop`,
   `Order.orderDim_pi_of_boundedOrder`): product bounds and additivity in $\mathbb{N}_\infty$.
3. **Extended Hiraguchi lexicographic sum formula and evaluations** (`Order.orderDim_sigmaLex`,
   `Order.orderDim_sumLex`, `Order.orderDim_sigma_of_nontrivial`, `Order.orderDim_sum`,
   `Order.orderDim_withTop_of_nontrivial`, `Order.orderDim_withBot_of_nontrivial`).
4. **Extended absorbency and bounded dimension** (`Order.OrderAbsorbsChainArity`,
   `Order.orderAbsorbency`, `Order.orderAbsorbency_eq_iInf_finset`, `Order.orderBoundedDim`,
   `Order.orderBoundedDim_prod`, `Order.orderBoundedDim_eq_iSup_finset`): compactness
   characterizations, product additivity, and infinite bounded sharpness via `Set ℕ`.
-/

public section

universe u v w

namespace Order

open Cardinal

/-! ### Private structural helpers -/

section PrivateHelpers

private structure RealizerChain {P : Type u} (_r : P → P → Prop) : Type u where
  ofVal ::
  val : P

@[instance_reducible]
private noncomputable def linearOrderRealizerChain {P : Type u} {r : P → P → Prop}
    (hr : IsLinearOrder P r) : LinearOrder (RealizerChain r) where
  le a b := r a.val b.val
  le_refl a := hr.refl a.val
  le_trans a b c := hr.trans a.val b.val c.val
  le_antisymm a b hab hba := by cases a; cases b; congr; exact hr.antisymm _ _ hab hba
  le_total a b := hr.total a.val b.val
  toDecidableLE := Classical.decRel _

private lemma exists_isRealizer_of_orderEmbedding_pi {P : Type u} [PartialOrder P]
    {ι : Type v} {C : ι → Type w} [∀ i, LinearOrder (C i)] (f : P ↪o ∀ i, C i) :
    ∃ L : ι → P → P → Prop, IsRealizer L := by
  obtain ⟨s₀, hs₀, hle_s₀⟩ := exists_linearExtension P
  let L : ι → P → P → Prop := fun i x y ↦ f x i < f y i ∨ (f x i = f y i ∧ s₀ x y)
  refine ⟨L, IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)⟩
  · refine { refl := fun x ↦ Or.inr ⟨rfl, hs₀.refl x⟩, trans := ?_, antisymm := ?_, total := ?_ }
    · rintro x y z (hxy | ⟨hxy, hsxy⟩) (hyz | ⟨hyz, hsyz⟩)
      exacts [Or.inl (lt_trans hxy hyz), Or.inl (hyz ▸ hxy), Or.inl (hxy.symm ▸ hyz),
        Or.inr ⟨hxy.trans hyz, hs₀.trans x y z hsxy hsyz⟩]
    · rintro x y (hxy | ⟨hxy, hsxy⟩) (hyx | ⟨hyx, hsyx⟩)
      exacts [absurd (lt_trans hxy hyx) (lt_irrefl _), absurd (hyx ▸ hxy) (lt_irrefl _),
        absurd (hxy ▸ hyx) (lt_irrefl _), hs₀.antisymm x y hsxy hsyx]
    · intro x y
      rcases lt_trichotomy (f x i) (f y i) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact (hs₀.total x y).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
      · exact Or.inr (Or.inl hgt)
  · refine ⟨fun hxy i ↦ ?_, fun hall ↦ f.le_iff_le.mp fun i ↦ ?_⟩
    · rcases lt_or_eq_of_le (f.monotone hxy i) with hlt | heq
      exacts [Or.inl hlt, Or.inr ⟨heq, hle_s₀ x y hxy⟩]
    · rcases hall i with hlt | ⟨heq, _⟩
      exacts [le_of_lt hlt, le_of_eq heq]

private def prodLeftEmb {P Q : Type*} [PartialOrder P] [Preorder Q] (q₀ : Q) : P ↪o P × Q :=
  OrderEmbedding.ofMapLEIff (fun p ↦ (p, q₀)) fun _ _ ↦ Prod.mk_le_mk.trans (and_iff_left le_rfl)

private def prodRightEmb {P Q : Type*} [Preorder P] [PartialOrder Q] (p₀ : P) : Q ↪o P × Q :=
  OrderEmbedding.ofMapLEIff (fun q ↦ (p₀, q)) fun _ _ ↦ Prod.mk_le_mk.trans (and_iff_right le_rfl)

private def prodCongrIso {A B C D : Type*} [Preorder A] [Preorder B]
    [Preorder C] [Preorder D] (e₁ : A ≃o B) (e₂ : C ≃o D) : A × C ≃o B × D where
  toFun ac := (e₁ ac.1, e₂ ac.2)
  invFun bd := (e₁.symm bd.1, e₂.symm bd.2)
  left_inv ac := Prod.ext (e₁.symm_apply_apply ac.1) (e₂.symm_apply_apply ac.2)
  right_inv bd := Prod.ext (e₁.apply_symm_apply bd.1) (e₂.apply_symm_apply bd.2)
  map_rel_iff' := Prod.mk_le_mk.trans (and_congr e₁.le_iff_le e₂.le_iff_le)

private def piCongrLeftIso {α β : Type*} (P : β → Type*) [∀ b, Preorder (P b)]
    (e : α ≃ β) : (∀ b, P b) ≃o (∀ a, P (e a)) :=
  { Equiv.piCongrLeft' P e.symm with
    map_rel_iff' := ⟨fun h b ↦ by
      have hb := h (e.symm b)
      dsimp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm] at hb
      exact e.apply_symm_apply b ▸ hb, fun h a ↦ h (e a)⟩ }

private def BoolSumFiber (P₀ : Type u) (P₁ : Type v) : Bool → Type (max u v)
  | false => ULift.{v} P₀
  | true => ULift.{u} P₁

private instance instPartialOrderBoolSumFiber {P₀ : Type u} {P₁ : Type v}
    [PartialOrder P₀] [PartialOrder P₁] : ∀ b, PartialOrder (BoolSumFiber P₀ P₁ b)
  | false => inferInstanceAs (PartialOrder (ULift.{v} P₀))
  | true => inferInstanceAs (PartialOrder (ULift.{u} P₁))

private instance instNonemptyBoolSumFiber {P₀ : Type u} {P₁ : Type v}
    [Nonempty P₀] [Nonempty P₁] : ∀ b, Nonempty (BoolSumFiber P₀ P₁ b)
  | false => inferInstanceAs (Nonempty (ULift.{v} P₀))
  | true => inferInstanceAs (Nonempty (ULift.{u} P₁))

private def sigmaEquivSigmaLexUnit {ι : Type*} (P : ι → Type*) [∀ i, LE (P i)] :
    (Σ i, P i) ≃o Σₗ a : (Σ _ : ι, Unit), P a.1 where
  toFun p := toLex ⟨⟨p.1, ()⟩, p.2⟩
  invFun q := ⟨(ofLex q).1.1, (ofLex q).2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv q := by induction q using Lex.rec with | h q => obtain ⟨⟨_, ⟨⟩⟩, _⟩ := q; rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    change (toLex (⟨⟨i, ()⟩, x⟩ : Σ a : (Σ _ : ι, Unit), P a.1)) ≤
      toLex ⟨⟨j, ()⟩, y⟩ ↔ (⟨i, x⟩ : Σ k, P k) ≤ ⟨j, y⟩
    rw [Sigma.Lex.le_def, Sigma.le_def]; dsimp only [ofLex_toLex]
    by_cases hij : i = j
    · subst hij; refine ⟨fun h ↦ ?_, fun ⟨_, hxy⟩ ↦ Or.inr ⟨rfl, hxy⟩⟩
      rcases h with hlt | ⟨h, hxy⟩
      · exact absurd hlt (lt_irrefl _)
      · have hrfl : h = rfl := rfl; rw [hrfl] at hxy; exact ⟨rfl, hxy⟩
    · refine iff_of_false ?_ (fun ⟨heq, _⟩ ↦ hij heq)
      rintro (hlt | ⟨heq, _⟩)
      exacts [hij (Sigma.lt_def.mp hlt).1, hij (Sigma.mk.inj_iff.mp heq).1]

private lemma isRealizer_sigmaLex {ι : Type*} [PartialOrder ι] {Q : ι → Type*}
    [∀ i, PartialOrder (Q i)] {α : Type*} {L : α → ι → ι → Prop}
    {M : ∀ i, α → Q i → Q i → Prop} (hL : IsRealizer L) (hM : ∀ i, IsRealizer (M i)) :
    IsRealizer (fun (r : α) (p₁ p₂ : Σₗ i, Q i) ↦
      (L r (ofLex p₁).1 (ofLex p₂).1 ∧ (ofLex p₁).1 ≠ (ofLex p₂).1) ∨
        ∃ h : (ofLex p₁).1 = (ofLex p₂).1, M (ofLex p₂).1 r (h ▸ (ofLex p₁).2) (ofLex p₂).2) := by
  refine IsRealizer.of_forall_isLinearOrder (fun r ↦ ?_) (fun p₁ p₂ ↦ ?_)
  · refine { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }
    · exact fun p ↦ Or.inr ⟨rfl, ((hM (ofLex p).1).isLinearOrder r).refl (ofLex p).2⟩
    · intro p₁ p₂ p₃ h₁₂ h₂₃
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      induction p₃ using Lex.rec with | h p₃ =>
      obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂; obtain ⟨i₃, x₃⟩ := p₃
      rcases h₁₂ with ⟨hij, hne_ij⟩ | ⟨heq_ij, hxy⟩ <;>
        rcases h₂₃ with ⟨hjk, hne_jk⟩ | ⟨heq_jk, hyz⟩
      · exact Or.inl ⟨(hL.isLinearOrder r).trans _ _ _ hij hjk, fun hik ↦
          hne_ij ((hL.isLinearOrder r).antisymm _ _ hij (hik ▸ hjk))⟩
      · dsimp only [ofLex_toLex] at hij hne_ij heq_jk ⊢; subst heq_jk; exact Or.inl ⟨hij, hne_ij⟩
      · dsimp only [ofLex_toLex] at heq_ij hjk hne_jk ⊢; subst heq_ij; exact Or.inl ⟨hjk, hne_jk⟩
      · dsimp only [ofLex_toLex] at heq_ij hxy heq_jk hyz ⊢; subst heq_ij; subst heq_jk
        exact Or.inr ⟨rfl, ((hM i₁).isLinearOrder r).trans x₁ x₂ x₃ hxy hyz⟩
    · intro p₁ p₂ h₁₂ h₂₁
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
      rcases h₁₂ with ⟨hij, hne⟩ | ⟨heq, hxy⟩
      · rcases h₂₁ with ⟨hji, _⟩ | ⟨heq, _⟩
        exacts [absurd ((hL.isLinearOrder r).antisymm i₁ i₂ hij hji) hne, absurd heq.symm hne]
      · dsimp only [ofLex_toLex] at heq hxy; subst heq
        rcases h₂₁ with ⟨_, hne⟩ | ⟨_, hyx⟩
        · exact absurd rfl hne
        · exact congrArg (fun w : Q i₁ ↦ (toLex (⟨i₁, w⟩ : Σ i, Q i)))
            (((hM i₁).isLinearOrder r).antisymm x₁ x₂ hxy hyx)
    · intro p₁ p₂
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
      change ((L r i₁ i₂ ∧ i₁ ≠ i₂) ∨ ∃ h : i₁ = i₂, M i₂ r (h ▸ x₁) x₂) ∨
        ((L r i₂ i₁ ∧ i₂ ≠ i₁) ∨ ∃ h : i₂ = i₁, M i₁ r (h ▸ x₂) x₁)
      by_cases hij : i₁ = i₂
      · subst hij
        exact (((hM i₁).isLinearOrder r).total x₁ x₂).imp
          (fun h ↦ Or.inr ⟨rfl, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
      · exact ((hL.isLinearOrder r).total i₁ i₂).imp
          (fun h ↦ Or.inl ⟨h, hij⟩) (fun h ↦ Or.inl ⟨h, Ne.symm hij⟩)
  · induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
    rw [Sigma.Lex.le_def]; refine ⟨fun hle r ↦ ?_, fun hall ↦ ?_⟩
    · rcases hle with hlt | ⟨heq, hxy⟩
      exacts [Or.inl ⟨hL.le_of_le r (le_of_lt hlt), hlt.ne⟩, Or.inr ⟨heq, (hM _).le_of_le r hxy⟩]
    · have hi : i₁ ≤ i₂ := hL.le_iff.mpr fun r ↦ by
        rcases hall r with ⟨hij, _⟩ | ⟨heq, _⟩
        · exact hij
        · dsimp only [ofLex_toLex] at heq; exact heq ▸ (hL.isLinearOrder r).refl i₁
      by_cases hij : i₁ = i₂
      · subst hij; refine Or.inr ⟨rfl, (hM i₁).le_iff.mpr fun r ↦ ?_⟩
        rcases hall r with ⟨_, hne⟩ | ⟨_, hxy⟩
        exacts [absurd rfl hne, hxy]
      · exact Or.inl (lt_of_le_of_ne hi hij)

private lemma exists_finset_posetDim_eq_of_orderDim_eq_coe {P : Type*} [PartialOrder P] {d : ℕ}
    (hd : orderDim P = d) : ∃ s : Finset P, posetDim s = d := by
  cases d with
  | zero => exact ⟨∅, posetDim_of_subsingleton _⟩
  | succ k =>
    have hnot : ¬ orderDim P ≤ k := by
      rw [hd]; exact not_le_of_gt (Nat.cast_lt.mpr k.lt_succ_self)
    rw [orderDim_le_coe_iff_forall_finset] at hnot; push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    have hsle : posetDim s ≤ k + 1 := orderDim_le_coe_iff_forall_finset.mp hd.le s
    exact ⟨s, by omega⟩

end PrivateHelpers

/-! ### Cardinal order dimension -/

section CardinalDimension

/-- A partial order $P$ in `Type u` admits a *cardinal realizer* of cardinality $\kappa :
\mathrm{Cardinal}.\{u\}$ if there exists an index type $\iota : \mathrm{Type}\;u$ with
$|\iota| = \kappa$ and a realizer $L : \iota \to P \to P \to \mathrm{Prop}$. -/
def HasCardinalRealizer (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u) (L : ι → P → P → Prop), #ι = κ ∧ IsRealizer L

/-- Definitional unfolding of `Order.HasCardinalRealizer`. -/
lemma hasCardinalRealizer_def (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) :
    HasCardinalRealizer P κ =
      ∃ (ι : Type u) (L : ι → P → P → Prop), #ι = κ ∧ IsRealizer L := by rfl

/-- Characterization of `Order.HasCardinalRealizer`. -/
@[simp, grind =]
lemma hasCardinalRealizer_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    HasCardinalRealizer P κ ↔
      ∃ (ι : Type u) (L : ι → P → P → Prop), #ι = κ ∧ IsRealizer L := Iff.rfl

/-- A partial order $P$ in `Type u` admits a *cardinal chain-product embedding* of cardinality
$\kappa : \mathrm{Cardinal}.\{u\}$ if $P$ order-embeds into a product of $\kappa$ linear orders in
`Type u`. -/
def HasCardinalChainProduct (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)),
    #ι = κ ∧ Nonempty (P ↪o ∀ i, C i)

/-- Definitional unfolding of `Order.HasCardinalChainProduct`. -/
lemma hasCardinalChainProduct_def (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) :
    HasCardinalChainProduct P κ =
      ∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)),
        #ι = κ ∧ Nonempty (P ↪o ∀ i, C i) := by rfl

/-- Characterization of `Order.HasCardinalChainProduct`. -/
@[simp, grind =]
lemma hasCardinalChainProduct_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    HasCardinalChainProduct P κ ↔
      ∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, LinearOrder (C i)),
        #ι = κ ∧ Nonempty (P ↪o ∀ i, C i) := Iff.rfl

/-- **Cardinal Dushnik–Miller theorem**: $P$ admits a $\kappa$-realizer if and only if $P$
order-embeds into a $\kappa$-indexed product of chains. -/
theorem hasCardinalRealizer_iff_hasCardinalChainProduct {P : Type u} [PartialOrder P]
    {κ : Cardinal.{u}} : HasCardinalRealizer P κ ↔ HasCardinalChainProduct P κ := by
  refine ⟨fun ⟨ι, L, hκ, hL⟩ ↦ ?_, fun ⟨ι, C, hC, hκ, ⟨f⟩⟩ ↦ ?_⟩
  · let _ : ∀ i, LinearOrder (RealizerChain (L i)) :=
      fun i ↦ linearOrderRealizerChain (hL.isLinearOrder i)
    exact ⟨ι, fun i ↦ RealizerChain (L i), inferInstance, hκ, ⟨OrderEmbedding.ofMapLEIff
      (fun x i ↦ (⟨x⟩ : RealizerChain (L i))) fun _ _ ↦ hL.le_iff.symm⟩⟩
  · obtain ⟨L, hL⟩ := @exists_isRealizer_of_orderEmbedding_pi P _ ι C hC f
    exact ⟨ι, L, hκ, hL⟩

/-- Upward monotonicity of `Order.HasCardinalRealizer` in $\kappa$. -/
theorem HasCardinalRealizer.mono {P : Type u} [PartialOrder P] {κ₁ κ₂ : Cardinal.{u}}
    (hle : κ₁ ≤ κ₂) (h₁ : HasCardinalRealizer P κ₁) : HasCardinalRealizer P κ₂ := by
  classical
  obtain ⟨ι₁, L₁, rfl, hL₁⟩ := h₁
  rcases eq_or_ne (#ι₁) 0 with h0 | hne
  · have : IsEmpty ι₁ := Cardinal.mk_eq_zero_iff.mp h0
    have hle_all : ∀ x y : P, x ≤ y := fun x y ↦ hL₁.le_iff.mpr fun i ↦ isEmptyElim i
    have hlin : IsLinearOrder P (· ≤ ·) :=
      { refl := le_refl, trans := fun _ _ _ ↦ le_trans, antisymm := fun _ _ ↦ le_antisymm,
        total := fun x y ↦ Or.inl (hle_all x y) }
    refine ⟨κ₂.out, fun _ ↦ (· ≤ ·), Cardinal.mk_out κ₂, ?_⟩
    rcases eq_or_ne κ₂ 0 with rfl | hκ₂
    · exact IsRealizer.of_forall_isLinearOrder (fun _ ↦ hlin)
        fun x y ↦ ⟨fun h _ ↦ h, fun _ ↦ hle_all x y⟩
    · have : Nonempty κ₂.out := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
      exact IsRealizer.of_forall_isLinearOrder (fun _ ↦ hlin)
        fun x y ↦ ⟨fun h _ ↦ h, fun h ↦ h (Classical.arbitrary _)⟩
  · have : Nonempty ι₁ := Cardinal.mk_ne_zero_iff.mp hne
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp (hle.trans_eq (Cardinal.mk_out κ₂).symm)
    refine ⟨κ₂.out, fun j ↦ L₁ (Function.invFun g j), Cardinal.mk_out κ₂,
      IsRealizer.of_forall_isLinearOrder (fun j ↦ hL₁.isLinearOrder _) fun x y ↦ ?_⟩
    refine ⟨fun hxy j ↦ hL₁.le_of_le _ hxy, fun hall ↦ hL₁.le_iff.mpr fun i ↦ ?_⟩
    simpa only [Function.leftInverse_invFun g.injective i] using hall (g i)

/-- Upward monotonicity of `Order.HasCardinalChainProduct` in $\kappa$. -/
theorem HasCardinalChainProduct.mono {P : Type u} [PartialOrder P] {κ₁ κ₂ : Cardinal.{u}}
    (hle : κ₁ ≤ κ₂) (h₁ : HasCardinalChainProduct P κ₁) : HasCardinalChainProduct P κ₂ :=
  hasCardinalRealizer_iff_hasCardinalChainProduct.mp
    ((hasCardinalRealizer_iff_hasCardinalChainProduct.mpr h₁).mono hle)

/-- For $d \in \mathbb{N}$, `Order.HasCardinalRealizer P d` is equivalent to a
`Fin d`-realizer. -/
theorem hasCardinalRealizer_natCast_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    HasCardinalRealizer P (d : Cardinal.{u}) ↔ ∃ L : Fin d → P → P → Prop, IsRealizer L := by
  refine ⟨fun ⟨ι, L, hι, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have hmk : #ι = #(ULift.{u} (Fin d)) := by
      simpa only [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast] using hι
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    exact ⟨L ∘ e.symm ∘ ULift.up, hL.comp_equiv (Equiv.ulift.symm.trans e.symm)⟩
  · refine ⟨ULift.{u} (Fin d), L ∘ ULift.down, ?_, hL.comp_equiv Equiv.ulift⟩
    simp only [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]

/-- For $d \in \mathbb{N}$, `Order.HasCardinalChainProduct P d` is equivalent to
`Order.HasChainProductEmbedding P d`. -/
theorem hasCardinalChainProduct_natCast_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    HasCardinalChainProduct P (d : Cardinal.{u}) ↔ HasChainProductEmbedding P d :=
  hasCardinalRealizer_iff_hasCardinalChainProduct.symm.trans
    (hasCardinalRealizer_natCast_iff.trans hasChainProductEmbedding_iff_exists_isRealizer.symm)

private lemma nonempty_hasCardinalRealizer (P : Type u) [PartialOrder P] :
    {κ : Cardinal.{u} | HasCardinalRealizer P κ}.Nonempty :=
  ⟨_, _, _, rfl, isRealizer_linearExtensions P⟩

/-- The *cardinal order dimension* $\dim_{\mathrm{card}}(P) \in \mathrm{Cardinal}.\{u\}$ of a
partial order $P$ in `Type u`, defined as the least cardinal $\kappa$ for which $P$ admits a
$\kappa$-realizer. -/
noncomputable def cardinalDim (P : Type u) [PartialOrder P] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | HasCardinalRealizer P κ}

/-- Definitional unfolding of `Order.cardinalDim`. -/
lemma cardinalDim_def (P : Type u) [PartialOrder P] :
    cardinalDim P = sInf {κ : Cardinal.{u} | HasCardinalRealizer P κ} := by rfl

/-- Every partial order $P$ admits a cardinal realizer of size `cardinalDim P`. -/
theorem hasCardinalRealizer_cardinalDim (P : Type u) [PartialOrder P] :
    HasCardinalRealizer P (cardinalDim P) :=
  csInf_mem (nonempty_hasCardinalRealizer P)

/-- Every partial order $P$ admits a chain-product embedding of arity `cardinalDim P`. -/
theorem hasCardinalChainProduct_cardinalDim (P : Type u) [PartialOrder P] :
    HasCardinalChainProduct P (cardinalDim P) :=
  hasCardinalRealizer_iff_hasCardinalChainProduct.mp (hasCardinalRealizer_cardinalDim P)

/-- Upper-bound characterization of `Order.cardinalDim`. -/
theorem cardinalDim_le_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    cardinalDim P ≤ κ ↔ HasCardinalRealizer P κ :=
  ⟨fun hle ↦ (hasCardinalRealizer_cardinalDim P).mono hle,
    fun hκ ↦ csInf_le (OrderBot.bddBelow _) hκ⟩

/-- Upper-bound characterization of `Order.cardinalDim` via chain-product embeddings. -/
theorem cardinalDim_le_iff_hasCardinalChainProduct {P : Type u} [PartialOrder P]
    {κ : Cardinal.{u}} : cardinalDim P ≤ κ ↔ HasCardinalChainProduct P κ :=
  cardinalDim_le_iff.trans hasCardinalRealizer_iff_hasCardinalChainProduct

/-- Lower-bound characterization of `Order.cardinalDim`. -/
theorem le_cardinalDim_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    κ ≤ cardinalDim P ↔ ∀ μ : Cardinal.{u}, HasCardinalRealizer P μ → κ ≤ μ :=
  ⟨fun hle _ hμ ↦ hle.trans (cardinalDim_le_iff.mpr hμ),
    fun h ↦ le_csInf (nonempty_hasCardinalRealizer P) h⟩

/-- Lower-bound characterization of `Order.cardinalDim` quantified over all realizers in `Type u`.
-/
theorem le_cardinalDim_iff_forall_isRealizer {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    κ ≤ cardinalDim P ↔ ∀ (ι : Type u) (L : ι → P → P → Prop), IsRealizer L → κ ≤ #ι := by
  rw [le_cardinalDim_iff]
  exact ⟨fun h ι L hL ↦ h #ι ⟨ι, L, rfl, hL⟩, fun h _ ⟨ι, L, hμ, hL⟩ ↦ hμ ▸ h ι L hL⟩

/-- Strict lower-bound characterization of `Order.cardinalDim`. -/
theorem lt_cardinalDim_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} :
    κ < cardinalDim P ↔ ¬ HasCardinalRealizer P κ :=
  not_le.symm.trans cardinalDim_le_iff.not

/-- Agreement at finite thresholds: `orderDim P ≤ d ↔ cardinalDim P ≤ d` for $d \in \mathbb{N}$.
-/
theorem orderDim_le_coe_iff_cardinalDim {P : Type u} [PartialOrder P] {d : ℕ} :
    orderDim P ≤ d ↔ cardinalDim P ≤ d :=
  orderDim_le_coe_iff.trans (hasCardinalChainProduct_natCast_iff.symm.trans
    cardinalDim_le_iff_hasCardinalChainProduct.symm)

/-- Projection `Cardinal.toENat (cardinalDim P) = orderDim P`. -/
theorem toENat_cardinalDim (P : Type u) [PartialOrder P] :
    Cardinal.toENat (cardinalDim P) = orderDim P := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  cases c with
  | top => simp only [le_top]
  | coe d => rw [Cardinal.toENat_le_natCast]; exact orderDim_le_coe_iff_cardinalDim.symm

/-- Exact finite-value agreement: `orderDim P = d ↔ cardinalDim P = d` for $d \in \mathbb{N}$. -/
theorem orderDim_eq_coe_iff_cardinalDim {P : Type u} [PartialOrder P] {d : ℕ} :
    orderDim P = d ↔ cardinalDim P = d := by
  rw [← toENat_cardinalDim P, Cardinal.toENat_eq_natCast]

/-- Infinite-dimension threshold: `orderDim P = ⊤ ↔ ℵ₀ ≤ cardinalDim P`. -/
theorem orderDim_eq_top_iff_aleph0_le_cardinalDim {P : Type u} [PartialOrder P] :
    orderDim P = ⊤ ↔ Cardinal.aleph0 ≤ cardinalDim P := by
  rw [← toENat_cardinalDim P, Cardinal.toENat_eq_top]

/-- Cardinality upper bound: $\dim_{\mathrm{card}}(P) \le |P|$ for every partial order $P$. -/
theorem cardinalDim_le_mk (P : Type u) [PartialOrder P] : cardinalDim P ≤ #P := by
  rcases finite_or_infinite P with hfin | hinf
  · have := Fintype.ofFinite P
    have hle : (posetDim P : Cardinal.{u}) ≤ Fintype.card P := by
      exact_mod_cast (posetDim_le_natCard P).trans_eq Nat.card_eq_fintype_card
    have hdim : cardinalDim P ≤ (posetDim P : Cardinal.{u}) :=
      orderDim_le_coe_iff_cardinalDim.mp (coe_posetDim_eq_orderDim P).symm.le
    exact hdim.trans (hle.trans_eq (Cardinal.mk_fintype P).symm)
  · choose L hL using fun p : {p : P × P // ¬ p.1 ≤ p.2} ↦ exists_linearExtension_of_not_le p.2
    have hsub : #{p : P × P // ¬ p.1 ≤ p.2} ≤ #P := by
      have := Cardinal.mk_subtype_le (fun p : P × P ↦ ¬ p.1 ≤ p.2)
      rwa [Cardinal.mk_prod, Cardinal.lift_id,
        Cardinal.mul_eq_self (Cardinal.aleph0_le_mk P)] at this
    refine cardinalDim_le_iff.mpr ((HasCardinalRealizer.mono hsub) ⟨_, L, rfl, ?_⟩)
    exact IsRealizer.of_forall_isLinearOrder (fun p ↦ (hL p).1) fun x y ↦
      ⟨fun hxy p ↦ (hL p).2.1 x y hxy, fun hall ↦ by
        by_contra hxy; exact (hL ⟨(x, y), hxy⟩).2.2.2 (hall ⟨(x, y), hxy⟩)⟩

private lemma lift_cardinalDim_le_lift_mk_of_isRealizer {P : Type u} [PartialOrder P]
    {ι : Type v} {L : ι → P → P → Prop} (hL : IsRealizer L) :
    Cardinal.lift.{v} (cardinalDim P) ≤ Cardinal.lift.{u} #ι := by
  let R : Type u := Set.range L
  have hR : IsRealizer (fun r : R ↦ r.1) :=
    IsRealizer.of_forall_isLinearOrder (fun ⟨_, i, hi⟩ ↦ hi ▸ hL.isLinearOrder i)
      fun x y ↦ hL.le_iff.trans ⟨fun h ⟨_, i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h ⟨L i, i, rfl⟩⟩
  exact (Cardinal.lift_le.mpr (cardinalDim_le_iff.mpr ⟨R, _, rfl, hR⟩)).trans
    (Cardinal.lift_mk_le_lift_mk_of_surjective Set.rangeFactorization_surjective)

/-- Cardinal order dimension is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem cardinalDim_orderDual (P : Type u) [PartialOrder P] :
    cardinalDim Pᵒᵈ = cardinalDim P := by
  have haux : ∀ {Q : Type u} [PartialOrder Q], cardinalDim Qᵒᵈ ≤ cardinalDim Q := fun {Q} _ ↦ by
    obtain ⟨ι, L, hκ, hL⟩ := hasCardinalRealizer_cardinalDim Q
    exact cardinalDim_le_iff.mpr ⟨ι, _, hκ, hL.dual⟩
  exact le_antisymm (haux (Q := P)) (haux (Q := Pᵒᵈ))

/-- A partial order $P$ has cardinal dimension $0$ if and only if it is a subsingleton. -/
@[simp, grind =]
theorem cardinalDim_eq_zero_iff {P : Type u} [PartialOrder P] :
    cardinalDim P = 0 ↔ Subsingleton P := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, ← orderDim_le_coe_iff_cardinalDim, Nat.cast_zero,
    nonpos_iff_eq_zero]
  exact orderDim_eq_zero_iff

/-- Every subsingleton partial order has cardinal order dimension $0$. -/
theorem cardinalDim_of_subsingleton (P : Type u) [PartialOrder P] [Subsingleton P] :
    cardinalDim P = 0 :=
  cardinalDim_eq_zero_iff.mpr inferInstance

/-- A partial order $P$ has positive cardinal dimension if and only if it is nontrivial. -/
@[simp, grind =]
theorem cardinalDim_pos_iff {P : Type u} [PartialOrder P] :
    0 < cardinalDim P ↔ Nontrivial P :=
  pos_iff_ne_zero.trans (cardinalDim_eq_zero_iff.not.trans not_subsingleton_iff_nontrivial)

/-- A partial order $P$ has cardinal dimension at most $1$ if and only if its order is total. -/
theorem cardinalDim_le_one_iff {P : Type u} [PartialOrder P] :
    cardinalDim P ≤ 1 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [← Nat.cast_one, ← orderDim_le_coe_iff_cardinalDim, Nat.cast_one, orderDim_le_one_iff]

/-- A partial order $P$ has cardinal dimension $1$ if and only if it is a nontrivial chain. -/
theorem cardinalDim_eq_one_iff {P : Type u} [PartialOrder P] :
    cardinalDim P = 1 ↔ Nontrivial P ∧ Std.Total (α := P) (· ≤ ·) := by
  rw [← Nat.cast_one, ← orderDim_eq_coe_iff_cardinalDim, Nat.cast_one, orderDim_eq_one_iff]

/-- Every nontrivial linear order has cardinal order dimension $1$. -/
theorem cardinalDim_of_linearOrder (P : Type u) [LinearOrder P] [Nontrivial P] :
    cardinalDim P = 1 :=
  cardinalDim_eq_one_iff.mpr ⟨‹_›, inferInstance⟩

/-- Every nontrivial antichain (finite or infinite) has cardinal order dimension $2$. -/
theorem cardinalDim_of_forall_le_imp_eq {A : Type u} [PartialOrder A] [Nontrivial A]
    (hanti : ∀ x y : A, x ≤ y → x = y) : cardinalDim A = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨L₀, hL₀, -⟩ := exists_linearExtension A
    let L₁ : A → A → Prop := fun x y ↦ L₀ y x
    have hL₁ : IsLinearOrder A L₁ :=
      { refl := fun x ↦ hL₀.refl x, trans := fun x y z hxy hyz ↦ hL₀.trans z y x hyz hxy,
        antisymm := fun x y hxy hyx ↦ hL₀.antisymm x y hyx hxy,
        total := fun x y ↦ hL₀.total y x }
    let L : Fin 2 → A → A → Prop := fun i ↦ if i.1 = 0 then L₀ else L₁
    have hR : IsRealizer L := by
      refine IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_)
        (fun x y ↦ ⟨fun hxy i ↦ ?_, fun hall ↦ ?_⟩)
      · by_cases hi : i.1 = 0 <;> simp only [L, hi, ↓reduceIte, hL₀, hL₁]
      · obtain rfl : x = y := hanti x y hxy
        by_cases hi : i.1 = 0 <;> simp only [L, hi, ↓reduceIte]
        exacts [hL₀.refl x, hL₁.refl x]
      · have h0 : L₀ x y := by simpa only [L, Fin.val_zero, ↓reduceIte] using hall 0
        have h1 : L₀ y x := by
          simpa only [L, Fin.val_one, one_ne_zero, ↓reduceIte] using hall 1
        exact le_of_eq (hL₀.antisymm x y h0 h1)
    exact cardinalDim_le_iff.mpr (hasCardinalRealizer_natCast_iff.mpr ⟨L, hR⟩)
  · rw [← not_lt]
    intro hlt
    have hlt' : cardinalDim A < ((1 : ℕ) : Cardinal.{u}) + 1 := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hlt
    have hle1 : cardinalDim A ≤ 1 := by
      simpa only [Nat.cast_one] using Cardinal.lt_natCast_add_one_iff.mp hlt'
    obtain ⟨x, y, hne⟩ := ‹Nontrivial A›
    rcases (cardinalDim_le_one_iff.mp hle1).total x y with hxy | hyx
    exacts [hne (hanti x y hxy), hne (hanti y x hyx).symm]

private lemma exists_isRealizer_of_lift_cardinalDim_le {P : Type u} [PartialOrder P]
    {α : Type v} (h : Cardinal.lift.{v} (cardinalDim P) ≤ Cardinal.lift.{u} #α) :
    ∃ L : α → P → P → Prop, IsRealizer L := by
  rcases eq_or_ne (cardinalDim P) 0 with h0 | hne
  · have hsub : Subsingleton P := cardinalDim_eq_zero_iff.mp h0
    have hle_all : ∀ x y : P, x ≤ y := fun x y ↦ le_of_eq (hsub.elim x y)
    have hlin : IsLinearOrder P (· ≤ ·) :=
      { refl := le_refl, trans := fun _ _ _ ↦ le_trans, antisymm := fun _ _ ↦ le_antisymm,
        total := fun x y ↦ Or.inl (hle_all x y) }
    exact ⟨fun _ ↦ (· ≤ ·), IsRealizer.of_forall_isLinearOrder (fun _ ↦ hlin)
      fun x y ↦ ⟨fun hxy _ ↦ hxy, fun _ ↦ hle_all x y⟩⟩
  · obtain ⟨ι₀, L₀, hι₀, hL₀⟩ := hasCardinalRealizer_cardinalDim P
    have : Nonempty ι₀ := Cardinal.mk_ne_zero_iff.mp (hι₀ ▸ hne)
    rw [← hι₀] at h
    obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp h
    refine ⟨fun a ↦ L₀ (Function.invFun g a),
      IsRealizer.of_forall_isLinearOrder (fun a ↦ hL₀.isLinearOrder _) fun x y ↦ ?_⟩
    refine ⟨fun hxy a ↦ hL₀.le_of_le _ hxy, fun hall ↦ hL₀.le_iff.mpr fun i ↦ ?_⟩
    simpa only [Function.leftInverse_invFun g.injective i] using hall (g i)

/-- **Cross-universe cardinal Hiraguchi lexicographic sum formula**. -/
theorem lift_cardinalDim_sigmaLex {ι : Type u} [PartialOrder ι]
    {Q : ι → Type v} [∀ i, PartialOrder (Q i)] [∀ i, Nonempty (Q i)] :
    cardinalDim (Σₗ i, Q i) =
      max (Cardinal.lift.{v} (cardinalDim ι)) (⨆ i, Cardinal.lift.{u} (cardinalDim (Q i))) := by
  set κ : Cardinal.{max u v} :=
    max (Cardinal.lift.{v} (cardinalDim ι)) (⨆ i, Cardinal.lift.{u} (cardinalDim (Q i)))
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have hbase :
        Cardinal.lift.{max u v, u} (cardinalDim ι) ≤ Cardinal.lift.{u, max u v} #(κ.out) := by
      rw [Cardinal.lift_umax, Cardinal.mk_out, Cardinal.lift_id' κ]
      exact le_max_left (Cardinal.lift.{v} (cardinalDim ι)) _
    have hfib : ∀ i : ι,
        Cardinal.lift.{max u v, v} (cardinalDim (Q i)) ≤ Cardinal.lift.{v, max u v} #(κ.out) := by
      intro i
      rw [Cardinal.lift_umax, Cardinal.mk_out, Cardinal.lift_id' κ]
      exact (le_ciSup Cardinal.bddAbove_of_small i).trans (le_max_right _ _)
    obtain ⟨L, hL⟩ := exists_isRealizer_of_lift_cardinalDim_le hbase
    have hexM : ∀ i : ι, ∃ M : κ.out → Q i → Q i → Prop, IsRealizer M :=
      fun i ↦ exists_isRealizer_of_lift_cardinalDim_le (hfib i)
    choose M hM using hexM
    exact cardinalDim_le_iff.mpr ⟨κ.out, _, Cardinal.mk_out κ, isRealizer_sigmaLex hL hM⟩
  · have hsec := (OrderEmbedding.sigmaLexSection fun i ↦ Classical.arbitrary (Q i))
    obtain ⟨ι', L, hκ', hL⟩ := hasCardinalRealizer_cardinalDim (Σₗ i, Q i)
    have hle := lift_cardinalDim_le_lift_mk_of_isRealizer (hL.comap hsec)
    rwa [hκ', Cardinal.lift_umax, Cardinal.lift_id' (cardinalDim (Σₗ i, Q i))] at hle
  · refine ciSup_le' fun i ↦ ?_
    obtain ⟨ι', L, hκ', hL⟩ := hasCardinalRealizer_cardinalDim (Σₗ i, Q i)
    have hle := lift_cardinalDim_le_lift_mk_of_isRealizer
      (hL.comap (OrderEmbedding.sigmaLexMk (V := Q) i))
    rwa [hκ', Cardinal.lift_umax, Cardinal.lift_id' (cardinalDim (Σₗ i, Q i))] at hle

/-- **Cardinal Hiraguchi lexicographic sum formula**: for an arbitrary partial order $\iota$ and a
family $(Q_i)_{i \in \iota}$ of nonempty partial orders in the same universe,
$\dim_{\mathrm{card}}(\Sigma_{\mathrm{lex}}\, i,\, Q_i) =
\max\bigl(\dim_{\mathrm{card}}(\iota),\, \sup_{i \in \iota} \dim_{\mathrm{card}}(Q_i)\bigr)$. -/
theorem cardinalDim_sigmaLex {ι : Type u} [PartialOrder ι]
    {Q : ι → Type u} [∀ i, PartialOrder (Q i)] [∀ i, Nonempty (Q i)] :
    cardinalDim (Σₗ i, Q i) = max (cardinalDim ι) (⨆ i, cardinalDim (Q i)) := by
  simpa only [Cardinal.lift_id] using lift_cardinalDim_sigmaLex (ι := ι) (Q := Q)

end CardinalDimension

end Order

namespace OrderEmbedding

open Order

/-- Cross-universe monotonicity of cardinal order dimension under order embeddings
$f : P \hookrightarrow_o Q$. -/
theorem lift_cardinalDim_le {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) : Cardinal.lift.{v} (cardinalDim P) ≤ Cardinal.lift.{u} (cardinalDim Q) := by
  obtain ⟨ι, L, hκ, hL⟩ := hasCardinalRealizer_cardinalDim Q
  rw [← hκ]
  exact lift_cardinalDim_le_lift_mk_of_isRealizer (hL.comap f)

/-- Monotonicity of cardinal order dimension under order embeddings
$f : P \hookrightarrow_o Q$. -/
theorem cardinalDim_le {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    cardinalDim P ≤ cardinalDim Q :=
  Cardinal.lift_le.mp f.lift_cardinalDim_le

end OrderEmbedding

namespace OrderIso

open Order

/-- Cross-universe invariance of cardinal order dimension under order isomorphisms
$e : P \simeq_o Q$. -/
theorem lift_cardinalDim_eq {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : Cardinal.lift.{v} (cardinalDim P) = Cardinal.lift.{u} (cardinalDim Q) :=
  le_antisymm e.toOrderEmbedding.lift_cardinalDim_le e.symm.toOrderEmbedding.lift_cardinalDim_le

/-- Invariance of cardinal order dimension under order isomorphisms $e : P \simeq_o Q$. -/
theorem cardinalDim_eq {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    cardinalDim P = cardinalDim Q :=
  Cardinal.lift_inj.mp e.lift_cardinalDim_eq

end OrderIso

namespace Order

open Cardinal

/-! ### Extended product bounds and Kirby Baker's theorem -/

section ExtendedProducts

/-- Slicing along an element of a nonempty partial order $Q$ gives
$\dim_\infty(P) \le \dim_\infty(P \times Q)$. -/
theorem orderDim_left_le_prod (P Q : Type*) [PartialOrder P] [PartialOrder Q] [Nonempty Q] :
    orderDim P ≤ orderDim (P × Q) :=
  let ⟨q₀⟩ := ‹Nonempty Q›; (prodLeftEmb q₀).orderDim_le

/-- Slicing along an element of a nonempty partial order $P$ gives
$\dim_\infty(Q) \le \dim_\infty(P \times Q)$. -/
theorem orderDim_right_le_prod (P Q : Type*) [PartialOrder P] [Nonempty P] [PartialOrder Q] :
    orderDim Q ≤ orderDim (P × Q) :=
  let ⟨p₀⟩ := ‹Nonempty P›; (prodRightEmb p₀).orderDim_le

/-- Lower bound for direct products of nonempty partial orders:
$\max(\dim_\infty(P), \dim_\infty(Q)) \le \dim_\infty(P \times Q)$. -/
theorem max_orderDim_le_prod (P Q : Type*) [PartialOrder P] [Nonempty P]
    [PartialOrder Q] [Nonempty Q] :
    max (orderDim P) (orderDim Q) ≤ orderDim (P × Q) :=
  max_le (orderDim_left_le_prod P Q) (orderDim_right_le_prod P Q)

/-- Symmetry of extended order dimension under swapping direct-product factors. -/
theorem orderDim_prod_comm (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    orderDim (P × Q) = orderDim (Q × P) :=
  (OrderIso.prodComm : P × Q ≃o Q × P).orderDim_eq

/-- Associativity of extended order dimension on direct products. -/
theorem orderDim_prod_assoc (P Q R : Type*) [PartialOrder P] [PartialOrder Q] [PartialOrder R] :
    orderDim ((P × Q) × R) = orderDim (P × Q × R) :=
  (OrderIso.prodAssoc P Q R).orderDim_eq

/-- Subadditivity of extended order dimension under direct products:
$\dim_\infty(P \times Q) \le \dim_\infty(P) + \dim_\infty(Q)$ in $\mathbb{N}_\infty$. -/
theorem orderDim_prod_le (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    orderDim (P × Q) ≤ orderDim P + orderDim Q := by
  classical
  rw [orderDim_eq_iSup_finset (P × Q)]
  refine iSup_le fun s ↦ ?_
  let s₁ : Finset P := s.image Prod.fst
  let s₂ : Finset Q := s.image Prod.snd
  let emb : s ↪o s₁ × s₂ := OrderEmbedding.ofMapLEIff
    (fun x ↦ (⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩,
      ⟨x.1.2, Finset.mem_image_of_mem _ x.2⟩))
    fun _ _ ↦ Iff.rfl
  have h1 : (posetDim s : ℕ∞) ≤ (posetDim s₁ : ℕ∞) + (posetDim s₂ : ℕ∞) := by
    exact_mod_cast emb.posetDim_le.trans (posetDim_prod_le s₁ s₂)
  have hP : (posetDim s₁ : ℕ∞) ≤ orderDim P :=
    (coe_posetDim_eq_orderDim s₁).trans_le (OrderEmbedding.subtype (· ∈ s₁)).orderDim_le
  have hQ : (posetDim s₂ : ℕ∞) ≤ orderDim Q :=
    (coe_posetDim_eq_orderDim s₂).trans_le (OrderEmbedding.subtype (· ∈ s₂)).orderDim_le
  exact h1.trans (add_le_add hP hQ)

private lemma orderDim_pi_fin_le :
    ∀ (n : ℕ) (P : Fin n → Type*) [∀ i, PartialOrder (P i)],
      orderDim (∀ i, P i) ≤ ∑ i, orderDim (P i)
  | 0, P, _ => by simp [orderDim_of_subsingleton (∀ i : Fin 0, P i)]
  | n + 1, P, _ => by
    rw [(Fin.consOrderIso P).symm.orderDim_eq, Fin.sum_univ_succ]
    exact (orderDim_prod_le (P 0) (∀ i : Fin n, P i.succ)).trans
      (add_le_add le_rfl (orderDim_pi_fin_le n (fun i ↦ P i.succ)))

/-- Subadditivity of extended order dimension over finite indexed products:
$\dim_\infty\bigl(\prod_i P_i\bigr) \le \sum_i \dim_\infty(P_i)$ in $\mathbb{N}_\infty$. -/
theorem orderDim_pi_le {ι : Type*} [Fintype ι] (P : ι → Type*) [∀ i, PartialOrder (P i)] :
    orderDim (∀ i, P i) ≤ ∑ i, orderDim (P i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [(piCongrLeftIso P e).orderDim_eq, ← e.sum_comp (fun i ↦ orderDim (P i))]
  exact orderDim_pi_fin_le (Fintype.card ι) (fun k ↦ P (e k))

/-- Multiplying on the left by a nonempty subsingleton partial order preserves `orderDim`. -/
theorem orderDim_prod_of_subsingleton_left (P Q : Type*) [PartialOrder P] [Nonempty P]
    [Subsingleton P] [PartialOrder Q] : orderDim (P × Q) = orderDim Q :=
  le_antisymm
    ((orderDim_prod_le P Q).trans (by simp [orderDim_of_subsingleton P]))
    (orderDim_right_le_prod P Q)

/-- Multiplying on the right by a nonempty subsingleton partial order preserves `orderDim`. -/
theorem orderDim_prod_of_subsingleton_right (P Q : Type*) [PartialOrder P]
    [PartialOrder Q] [Nonempty Q] [Subsingleton Q] : orderDim (P × Q) = orderDim P :=
  (orderDim_prod_comm P Q).trans (orderDim_prod_of_subsingleton_left Q P)

/-- **Extended Kirby Baker's theorem** (unbundled `IsBot` / `IsTop` form): if $P$ and $Q$ are
arbitrary (possibly infinite) partial orders each possessing both a least element and a greatest
element, then $\dim_\infty(P \times Q) = \dim_\infty(P) + \dim_\infty(Q)$ in $\mathbb{N}_\infty$.
-/
theorem orderDim_prod_of_exists_isBot_isTop {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hbP : ∃ b : P, IsBot b) (htP : ∃ t : P, IsTop t)
    (hbQ : ∃ b : Q, IsBot b) (htQ : ∃ t : Q, IsTop t) :
    orderDim (P × Q) = orderDim P + orderDim Q := by
  classical
  refine le_antisymm (orderDim_prod_le P Q) ?_
  rcases eq_or_ne (orderDim (P × Q)) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨bP, hbP⟩ := hbP; obtain ⟨tP, htP⟩ := htP
    obtain ⟨bQ, hbQ⟩ := hbQ; obtain ⟨tQ, htQ⟩ := htQ
    have hfin : ∀ (s₁ : Finset P) (s₂ : Finset Q), posetDim s₁ + posetDim s₂ ≤ d := by
      intro s₁ s₂
      let s₁' : Finset P := insert bP (insert tP s₁)
      let s₂' : Finset Q := insert bQ (insert tQ s₂)
      have hs₁ : posetDim s₁ ≤ posetDim s₁' := OrderEmbedding.posetDim_le
        (OrderEmbedding.ofMapLEIff (fun x : s₁ ↦ (⟨x.1, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem x.2)⟩ : s₁')) fun _ _ ↦ Iff.rfl)
      have hs₂ : posetDim s₂ ≤ posetDim s₂' := OrderEmbedding.posetDim_le
        (OrderEmbedding.ofMapLEIff (fun y : s₂ ↦ (⟨y.1, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem y.2)⟩ : s₂')) fun _ _ ↦ Iff.rfl)
      have hprod := posetDim_prod_of_exists_isBot_isTop (P := s₁') (Q := s₂')
        ⟨⟨bP, Finset.mem_insert_self _ _⟩, fun x ↦ hbP x.1⟩
        ⟨⟨tP, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, fun x ↦ htP x.1⟩
        ⟨⟨bQ, Finset.mem_insert_self _ _⟩, fun y ↦ hbQ y.1⟩
        ⟨⟨tQ, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, fun y ↦ htQ y.1⟩
      let emb : s₁' × s₂' ↪o P × Q :=
        OrderEmbedding.ofMapLEIff (fun p ↦ (p.1.1, p.2.1)) fun _ _ ↦ Iff.rfl
      have hdim_le : posetDim (s₁' × s₂') ≤ d := by
        rw [← Nat.cast_le (α := ℕ∞), coe_posetDim_eq_orderDim, hd]; exact emb.orderDim_le
      omega
    have hP_le : orderDim P ≤ d :=
      orderDim_le_coe_iff_forall_finset.mpr fun s₁ ↦ le_trans (Nat.le_add_right _ _) (hfin s₁ ∅)
    have hQ_le : orderDim Q ≤ d :=
      orderDim_le_coe_iff_forall_finset.mpr fun s₂ ↦ le_trans (Nat.le_add_left _ _) (hfin ∅ s₂)
    obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hP_le (WithTop.coe_lt_top d)).ne
    obtain ⟨d₂, hd₂⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hQ_le (WithTop.coe_lt_top d)).ne
    obtain ⟨s₁, hs₁⟩ := exists_finset_posetDim_eq_of_orderDim_eq_coe hd₁.symm
    obtain ⟨s₂, hs₂⟩ := exists_finset_posetDim_eq_of_orderDim_eq_coe hd₂.symm
    rw [← hd₁, ← hd₂, ← hd, ← hs₁, ← hs₂]
    exact_mod_cast hfin s₁ s₂

/-- **Extended Kirby Baker's theorem** (`BoundedOrder` form): for arbitrary bounded partial
orders $P$ and $Q$, $\dim_\infty(P \times Q) = \dim_\infty(P) + \dim_\infty(Q)$. -/
theorem orderDim_prod_of_boundedOrder (P Q : Type*) [PartialOrder P] [BoundedOrder P]
    [PartialOrder Q] [BoundedOrder Q] : orderDim (P × Q) = orderDim P + orderDim Q :=
  orderDim_prod_of_exists_isBot_isTop ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩ ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩

private lemma orderDim_pi_fin_of_boundedOrder :
    ∀ (n : ℕ) (P : Fin n → Type*) [∀ i, PartialOrder (P i)] [∀ i, BoundedOrder (P i)],
      orderDim (∀ i, P i) = ∑ i, orderDim (P i)
  | 0, P, _, _ => by simp [orderDim_of_subsingleton (∀ i : Fin 0, P i)]
  | n + 1, P, _, _ => by
    rw [(Fin.consOrderIso P).symm.orderDim_eq, orderDim_prod_of_boundedOrder, Fin.sum_univ_succ]
    congr 1
    exact orderDim_pi_fin_of_boundedOrder n (fun i ↦ P i.succ)

/-- Iterated extended Kirby Baker additivity over finite indexed products of arbitrary bounded
partial orders: $\dim_\infty\bigl(\prod_i P_i\bigr) = \sum_i \dim_\infty(P_i)$. -/
theorem orderDim_pi_of_boundedOrder {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, BoundedOrder (P i)] :
    orderDim (∀ i, P i) = ∑ i, orderDim (P i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [(piCongrLeftIso P e).orderDim_eq, ← e.sum_comp (fun i ↦ orderDim (P i))]
  exact orderDim_pi_fin_of_boundedOrder (Fintype.card ι) (fun k ↦ P (e k))

end ExtendedProducts

/-! ### Extended Hiraguchi lexicographic sum formula and evaluations -/

section ExtendedHiraguchi

/-- **Extended Hiraguchi lexicographic sum formula**: for an arbitrary index poset $\iota$
and a family $(Q_i)_{i \in \iota}$ of arbitrary nonempty posets,
$\dim_\infty(\Sigma_{\mathrm{lex}}\, i,\, Q_i) =
\max\bigl(\dim_\infty(\iota),\, \sup_{i \in \iota} \dim_\infty(Q_i)\bigr)$. -/
theorem orderDim_sigmaLex {ι : Type u} [PartialOrder ι]
    {Q : ι → Type v} [∀ i, PartialOrder (Q i)] [∀ i, Nonempty (Q i)] :
    orderDim (Σₗ i, Q i) = max (orderDim ι) (⨆ i, orderDim (Q i)) := by
  rw [← toENat_cardinalDim (Σₗ i, Q i), lift_cardinalDim_sigmaLex]
  have hmax : Cardinal.toENat
      (max (Cardinal.lift.{v} (cardinalDim ι)) (⨆ i, Cardinal.lift.{u} (cardinalDim (Q i)))) =
      max (Cardinal.toENat (Cardinal.lift.{v} (cardinalDim ι)))
        (Cardinal.toENat (⨆ i, Cardinal.lift.{u} (cardinalDim (Q i)))) := by
    rcases le_total (Cardinal.lift.{v} (cardinalDim ι))
        (⨆ i, Cardinal.lift.{u} (cardinalDim (Q i))) with h | h
    · rw [max_eq_right h, max_eq_right (OrderHomClass.mono Cardinal.toENat h)]
    · rw [max_eq_left h, max_eq_left (OrderHomClass.mono Cardinal.toENat h)]
  rw [hmax, Cardinal.toENat_lift, toENat_cardinalDim]
  congr 1
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rcases eq_top_or_lt_top (⨆ i, orderDim (Q i)) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hd, Cardinal.toENat_le_natCast]
      refine ciSup_le' fun i ↦ ?_
      have hi : orderDim (Q i) ≤ d := hd ▸ le_iSup (fun j ↦ orderDim (Q j)) i
      rw [← toENat_cardinalDim, Cardinal.toENat_le_natCast] at hi
      simpa only [Cardinal.lift_natCast] using Cardinal.lift_le.mpr hi
  · rw [← toENat_cardinalDim (Q i), ← Cardinal.toENat_lift (c := cardinalDim (Q i))]
    exact OrderHomClass.mono Cardinal.toENat (le_ciSup Cardinal.bddAbove_of_small i)

/-- **Extended order dimension of a binary ordinal sum**:
$\dim_\infty(P_0 \oplus_{\mathrm{lex}} P_1) =
\max\bigl(1, \max(\dim_\infty(P_0), \dim_\infty(P_1))\bigr)$. -/
theorem orderDim_sumLex (P₀ : Type u) (P₁ : Type v) [PartialOrder P₀] [Nonempty P₀]
    [PartialOrder P₁] [Nonempty P₁] :
    orderDim (P₀ ⊕ₗ P₁) = max 1 (max (orderDim P₀) (orderDim P₁)) := by
  let Q := BoolSumFiber P₀ P₁
  let e₀ : Q false ≃o P₀ := ULift.orderIso
  let e₁ : Q true ≃o P₁ := ULift.orderIso
  let e : (Σₗ b : Bool, Q b) ≃o P₀ ⊕ₗ P₁ :=
    (OrderIso.boolSigmaLexSumLex Q).trans (OrderIso.sumLexCongr e₀ e₁)
  rw [← e.orderDim_eq, orderDim_sigmaLex, orderDim_of_linearOrder Bool]
  congr 1
  have hfalse : orderDim (Q false) = orderDim P₀ := e₀.orderDim_eq
  have htrue : orderDim (Q true) = orderDim P₁ := e₁.orderDim_eq
  refine le_antisymm (iSup_le fun b ↦ ?_) (max_le ?_ ?_)
  · cases b
    exacts [hfalse.trans_le (le_max_left _ _), htrue.trans_le (le_max_right _ _)]
  · exact hfalse.symm.trans_le (le_iSup (fun b ↦ orderDim (Q b)) false)
  · exact htrue.symm.trans_le (le_iSup (fun b ↦ orderDim (Q b)) true)

/-- When at least one summand of a binary ordinal sum of nonempty posets is nontrivial,
$\dim_\infty(P_0 \oplus_{\mathrm{lex}} P_1) = \max\bigl(\dim_\infty(P_0), \dim_\infty(P_1)\bigr)$.
-/
theorem orderDim_sumLex_of_nontrivial {P₀ P₁ : Type*} [PartialOrder P₀] [Nonempty P₀]
    [PartialOrder P₁] [Nonempty P₁] (h : Nontrivial P₀ ∨ Nontrivial P₁) :
    orderDim (P₀ ⊕ₗ P₁) = max (orderDim P₀) (orderDim P₁) := by
  rw [orderDim_sumLex]
  rcases h with h₀ | h₁
  · exact max_eq_right ((one_le_iff_ne_zero.mpr (orderDim_pos_iff.mpr h₀).ne').trans
      (le_max_left _ _))
  · exact max_eq_right ((one_le_iff_ne_zero.mpr (orderDim_pos_iff.mpr h₁).ne').trans
      (le_max_right _ _))

/-- Every nontrivial antichain (finite or infinite) has extended order dimension $2$. -/
theorem orderDim_of_forall_le_imp_eq {A : Type*} [PartialOrder A] [Nontrivial A]
    (hanti : ∀ x y : A, x ≤ y → x = y) : orderDim A = 2 := by
  simpa only [Nat.cast_ofNat] using
    orderDim_eq_coe_iff_cardinalDim.mpr (cardinalDim_of_forall_le_imp_eq hanti)

/-- **Extended order dimension of a nontrivial disjoint sum**: for any nontrivial index type
$\iota$ and nonempty partial orders $(P_i)_{i \in \iota}$,
$\dim_\infty\bigl(\Sigma_i P_i\bigr) = \max\bigl(2, \sup_i \dim_\infty(P_i)\bigr)$. -/
theorem orderDim_sigma_of_nontrivial {ι : Type*} [Nontrivial ι] {P : ι → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, Nonempty (P i)] :
    orderDim (Σ i, P i) = max 2 (⨆ i, orderDim (P i)) := by
  have : Nontrivial (Σ _ : ι, Unit) :=
    let ⟨i, j, hij⟩ := ‹Nontrivial ι›
    ⟨⟨⟨i, ()⟩, ⟨j, ()⟩, fun h ↦ hij (Sigma.mk.inj_iff.mp h).1⟩⟩
  have hanti : orderDim (Σ _ : ι, Unit) = 2 := orderDim_of_forall_le_imp_eq fun a b hab ↦ by
    obtain ⟨i, ⟨⟩⟩ := a; obtain ⟨j, ⟨⟩⟩ := b
    obtain rfl : i = j := (Sigma.le_def.mp hab).1; rfl
  rw [(sigmaEquivSigmaLexUnit P).orderDim_eq, orderDim_sigmaLex, hanti]
  congr 1
  exact le_antisymm (iSup_le fun ⟨i, ()⟩ ↦ le_iSup (fun j ↦ orderDim (P j)) i)
    (iSup_le fun i ↦ le_iSup (fun a : Σ _ : ι, Unit ↦ orderDim (P a.1)) ⟨i, ()⟩)

/-- **Extended order dimension of a finite-index disjoint sum ($n \ge 2$)**: for $n \ge 2$ and
arbitrary nonempty partial orders $P_0, \dots, P_{n-1}$,
$\dim_\infty\bigl(\Sigma_{i : \mathrm{Fin}\,n} P_i\bigr) =
\max\bigl(2, \sup_{i < n} \dim_\infty(P_i)\bigr)$. -/
theorem orderDim_sigma_of_two_le {n : ℕ} (hn : 2 ≤ n) {P : Fin n → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, Nonempty (P i)] :
    orderDim (Σ i, P i) = max 2 (Finset.univ.sup fun i ↦ orderDim (P i)) := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  rw [orderDim_sigma_of_nontrivial]
  congr 1
  exact le_antisymm
    (iSup_le fun i ↦ Finset.le_sup (f := fun j ↦ orderDim (P j)) (Finset.mem_univ i))
    (Finset.sup_le fun i _ ↦ le_iSup (fun j ↦ orderDim (P j)) i)

/-- **Extended order dimension of a binary disjoint sum**:
$\dim_\infty(P_0 \oplus P_1) = \max\bigl(2, \max(\dim_\infty(P_0), \dim_\infty(P_1))\bigr)$. -/
theorem orderDim_sum (P₀ : Type u) (P₁ : Type v) [PartialOrder P₀] [Nonempty P₀]
    [PartialOrder P₁] [Nonempty P₁] :
    orderDim (P₀ ⊕ P₁) = max 2 (max (orderDim P₀) (orderDim P₁)) := by
  let Q := BoolSumFiber P₀ P₁
  let eSumBool : (P₀ ⊕ P₁) ≃o Σ b : Bool, Q b :=
    { toFun := Sum.elim (fun x ↦ ⟨false, ULift.up x⟩) (fun y ↦ ⟨true, ULift.up y⟩)
      invFun := fun | ⟨false, x⟩ => Sum.inl x.down | ⟨true, y⟩ => Sum.inr y.down
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨_ | _, ⟨_⟩⟩ <;> rfl
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · exact Sigma.mk_le_mk_iff.trans (Sum.inl_le_inl_iff (α := P₀) (β := P₁)).symm
        · exact iff_of_false (fun h ↦ Bool.false_ne_true (Sigma.le_def.mp h).1) Sum.not_inl_le_inr
        · exact iff_of_false (fun h ↦ Bool.false_ne_true (Sigma.le_def.mp h).1.symm)
            Sum.not_inr_le_inl
        · exact Sigma.mk_le_mk_iff.trans (Sum.inr_le_inr_iff (α := P₀) (β := P₁)).symm }
  rw [eSumBool.orderDim_eq, orderDim_sigma_of_nontrivial]
  congr 1
  have hfalse : orderDim (Q false) = orderDim P₀ := ULift.orderIso.orderDim_eq
  have htrue : orderDim (Q true) = orderDim P₁ := ULift.orderIso.orderDim_eq
  exact le_antisymm
    (iSup_le fun
      | false => hfalse.trans_le (le_max_left _ _)
      | true => htrue.trans_le (le_max_right _ _))
    (max_le (hfalse.symm.trans_le (le_iSup (fun b ↦ orderDim (Q b)) false))
      (htrue.symm.trans_le (le_iSup (fun b ↦ orderDim (Q b)) true)))

/-- **Extended top-adjunction invariance**: for every nontrivial partial order $P$,
$\dim_\infty(\mathrm{WithTop}\,P) = \dim_\infty(P)$. -/
@[simp]
theorem orderDim_withTop_of_nontrivial (P : Type*) [PartialOrder P] [Nontrivial P] :
    orderDim (WithTop P) = orderDim P := by
  rw [(WithTop.orderIsoSumLexPUnit.{_, 0} (α := P)).orderDim_eq, orderDim_sumLex,
    orderDim_of_subsingleton Unit, max_eq_left zero_le]
  exact max_eq_right (one_le_iff_ne_zero.mpr (orderDim_pos_iff.mpr ‹_›).ne')

/-- **Extended bottom-adjunction invariance**: for every nontrivial partial order $P$,
$\dim_\infty(\mathrm{WithBot}\,P) = \dim_\infty(P)$. -/
@[simp]
theorem orderDim_withBot_of_nontrivial (P : Type*) [PartialOrder P] [Nontrivial P] :
    orderDim (WithBot P) = orderDim P := by
  rw [(WithBot.orderIsoPUnitSumLex.{_, 0} (α := P)).orderDim_eq, orderDim_sumLex,
    orderDim_of_subsingleton Unit, max_eq_right zero_le]
  exact max_eq_right (one_le_iff_ne_zero.mpr (orderDim_pos_iff.mpr ‹_›).ne')

/-- **Two-sided adjunction invariance (`WithBot (WithTop P)`)** for nontrivial partial orders. -/
theorem orderDim_withBot_withTop_of_nontrivial (P : Type*) [PartialOrder P] [Nontrivial P] :
    orderDim (WithBot (WithTop P)) = orderDim P := by simp

/-- **Two-sided adjunction invariance (`WithTop (WithBot P)`)** for nontrivial partial orders. -/
theorem orderDim_withTop_withBot_of_nontrivial (P : Type*) [PartialOrder P] [Nontrivial P] :
    orderDim (WithTop (WithBot P)) = orderDim P := by simp

end ExtendedHiraguchi

/-! ### Extended absorbency, bounded dimension, and compactness characterizations -/

section AbsorbencyAndBoundedDim

/-- A partial order $P$ satisfies `OrderAbsorbsChainArity P k` if multiplying $P$ by any
$k$-tuple of finite nonempty chains $\prod_{i < k} \mathrm{Fin}(m_i)$ ($m_i \ge 1$) leaves
$\dim_\infty(P)$ unchanged. -/
def OrderAbsorbsChainArity (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) → orderDim (P × ∀ i, Fin (m i)) = orderDim P

/-- Definitional unfolding of `Order.OrderAbsorbsChainArity`. -/
lemma orderAbsorbsChainArity_def (P : Type*) [PartialOrder P] (k : ℕ) :
    OrderAbsorbsChainArity P k =
      ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) → orderDim (P × ∀ i, Fin (m i)) = orderDim P := by rfl

/-- Characterization of `Order.OrderAbsorbsChainArity` on canonical finite chains `Fin (m i)`. -/
@[simp, grind =]
lemma orderAbsorbsChainArity_iff {P : Type*} [PartialOrder P] {k : ℕ} :
    OrderAbsorbsChainArity P k ↔
      ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) → orderDim (P × ∀ i, Fin (m i)) = orderDim P := Iff.rfl

/-- On finite partial orders, `Order.OrderAbsorbsChainArity P k` coincides with
`Order.AbsorbsChainArity P k`. -/
theorem orderAbsorbsChainArity_iff_absorbsChainArity {P : Type*} [PartialOrder P] [Finite P]
    {k : ℕ} : OrderAbsorbsChainArity P k ↔ AbsorbsChainArity P k := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have := h m hm
    rwa [← coe_posetDim_eq_orderDim, ← coe_posetDim_eq_orderDim, Nat.cast_inj] at this
  · rw [← coe_posetDim_eq_orderDim, ← coe_posetDim_eq_orderDim, h m hm]

/-- **Compactness equivalence for extended chain absorption**: $P$ absorbs $k$ finite chains if
and only if $\dim_\infty\bigl(P \times \prod_{i < k} T_i\bigr) = \dim_\infty(P)$ for every
$k$-tuple of arbitrary (possibly infinite) nonempty linear orders $T_i$ in `Type u`. -/
theorem orderAbsorbsChainArity_iff_univ {P : Type*} [PartialOrder P] {k : ℕ} :
    OrderAbsorbsChainArity P k ↔
      ∀ (T : Fin k → Type u) [∀ i, LinearOrder (T i)] [∀ i, Nonempty (T i)],
        orderDim (P × ∀ i, T i) = orderDim P := by
  classical
  refine ⟨fun hk T _ _ ↦ ?_, fun hT m hm ↦ ?_⟩
  · refine le_antisymm ?_ (orderDim_left_le_prod P (∀ i, T i))
    rcases eq_or_ne (orderDim P) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hd, orderDim_le_coe_iff_forall_finset]
      intro F
      let S : ∀ i : Fin k, Finset (T i) :=
        fun i ↦ insert (Classical.arbitrary (T i)) (F.image fun x ↦ x.2 i)
      let iso : ∀ i, S i ≃o Fin (S i).card := fun i ↦ ((S i).orderIsoOfFin rfl).symm
      let emb : F ↪o (P × ∀ i, Fin (S i).card) := OrderEmbedding.ofMapLEIff
        (fun x ↦ (x.1.1, fun i ↦ iso i ⟨x.1.2 i,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ x.2)⟩))
        fun _ _ ↦ by change (_ ∧ ∀ i, iso i _ ≤ iso i _) ↔ _; simp only [(iso _).le_iff_le]; rfl
      have hcard : ∀ i, 1 ≤ (S i).card := fun i ↦
        Finset.card_pos.mpr ⟨Classical.arbitrary _, Finset.mem_insert_self _ _⟩
      have hle : (posetDim F : ℕ∞) ≤ orderDim (P × ∀ i, Fin (S i).card) :=
        (coe_posetDim_eq_orderDim F).trans_le emb.orderDim_le
      rw [hk (fun i ↦ (S i).card) hcard, ← hd, Nat.cast_le] at hle
      exact hle
  · let T : Fin k → Type u := fun i ↦ ULift.{u} (Fin (m i))
    have hne : ∀ i, Nonempty (T i) := fun i ↦ ⟨ULift.up ⟨0, hm i⟩⟩
    let e : (P × ∀ i, Fin (m i)) ≃o (P × ∀ i, T i) :=
      { toFun := fun pf ↦ (pf.1, fun i ↦ ULift.up (pf.2 i))
        invFun := fun pg ↦ (pg.1, fun i ↦ (pg.2 i).down)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact e.orderDim_eq.trans (hT T)

/-- Every partial order absorbs $0$ chains. -/
theorem orderAbsorbsChainArity_zero (P : Type*) [PartialOrder P] :
    OrderAbsorbsChainArity P 0 :=
  fun m _ ↦ orderDim_prod_of_subsingleton_right P (∀ i : Fin 0, Fin (m i))

/-- Downward closure of extended absorbed chain arities. -/
theorem OrderAbsorbsChainArity.antitone {P : Type*} [PartialOrder P] {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hk₂ : OrderAbsorbsChainArity P k₂) : OrderAbsorbsChainArity P k₁ := by
  intro m hm
  let m' : Fin k₂ → ℕ := fun j ↦ if hj : (j : ℕ) < k₁ then m ⟨j, hj⟩ else 1
  have hm' : ∀ j, 1 ≤ m' j := fun j ↦ by
    dsimp only [m']; split_ifs with hj; exacts [hm ⟨j, hj⟩, le_rfl]
  let pad : (∀ i : Fin k₁, Fin (m i)) → (∀ j : Fin k₂, Fin (m' j)) := fun f j ↦
    if hj : (j : ℕ) < k₁ then
      ⟨(f ⟨j, hj⟩).1, by simpa only [m', hj, ↓reduceDIte] using (f ⟨j, hj⟩).2⟩
    else ⟨0, by simp [m', hj]⟩
  let unpad : (∀ j : Fin k₂, Fin (m' j)) → (∀ i : Fin k₁, Fin (m i)) := fun g i ↦
    ⟨(g ⟨i.1, lt_of_lt_of_le i.2 h⟩).1, by
      simpa only [m', i.2, ↓reduceDIte] using (g ⟨i.1, lt_of_lt_of_le i.2 h⟩).2⟩
  let eqv : (P × ∀ i : Fin k₁, Fin (m i)) ≃ (P × ∀ j : Fin k₂, Fin (m' j)) :=
    { toFun := fun pf ↦ (pf.1, pad pf.2), invFun := fun pg ↦ (pg.1, unpad pg.2)
      left_inv := fun pf ↦ Prod.ext rfl (funext fun i ↦ Fin.ext (by simp [pad, unpad, i.2]))
      right_inv := fun pg ↦ Prod.ext rfl (funext fun j ↦ Fin.ext (by
        by_cases hj : (j : ℕ) < k₁
        · simp [pad, unpad, hj]
        · have hj' : (pg.2 j).1 < 1 := by simpa only [m', hj, ↓reduceDIte] using (pg.2 j).2
          simp only [pad, hj, ↓reduceDIte]; omega)) }
  let e : (P × ∀ i : Fin k₁, Fin (m i)) ≃o (P × ∀ j : Fin k₂, Fin (m' j)) := eqv.toOrderIso
    (fun a b hab ↦ ⟨hab.1, fun j ↦ by
      by_cases hj : (j : ℕ) < k₁
      · simpa only [eqv, Equiv.coe_fn_mk, pad, hj, ↓reduceDIte, Fin.le_def] using hab.2 ⟨j, hj⟩
      · simp [eqv, pad, hj]⟩)
    (fun a b hab ↦ ⟨hab.1, fun i ↦ by
      simpa only [eqv, Equiv.coe_fn_symm_mk, unpad, Fin.le_def] using
        hab.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩⟩)
  exact e.orderDim_eq.trans (hk₂ m' hm')

/-- If a nonempty partial order $P$ absorbs $k$ chains, then $k \le \dim_\infty(P)$. -/
theorem OrderAbsorbsChainArity.le_orderDim {P : Type*} [PartialOrder P] [Nonempty P]
    {k : ℕ} (hk : OrderAbsorbsChainArity P k) : (k : ℕ∞) ≤ orderDim P := by
  have hpi : (k : ℕ∞) = orderDim (Fin k → Fin 2) := by
    rw [← coe_posetDim_eq_orderDim (Fin k → Fin 2), posetDim_pi_fin_two]
  exact hpi ▸ (orderDim_right_le_prod P (Fin k → Fin 2)).trans_eq
    (hk (fun _ ↦ 2) fun _ ↦ by omega)

private theorem exists_orderAbsorbency (P : Type*) [PartialOrder P] [Nonempty P] :
    ∃ d : ℕ∞, d = (⨆ k : {k : ℕ // OrderAbsorbsChainArity P k}, (k.1 : ℕ∞)) ∧ d ≤ orderDim P :=
  ⟨_, rfl, iSup_le fun k ↦ k.2.le_orderDim⟩

/-- The *extended absorbency* $\mathrm{abs}_\infty(P) \in \mathbb{N}_\infty$ of a nonempty partial
order $P$, defined as the supremum of all $k \in \mathbb{N}$ absorbed by $P$. -/
noncomputable def orderAbsorbency (P : Type*) [PartialOrder P] [Nonempty P] : ℕ∞ :=
  (exists_orderAbsorbency P).choose

/-- Definitional characterization of `Order.orderAbsorbency`. -/
lemma orderAbsorbency_def (P : Type*) [PartialOrder P] [Nonempty P] :
    orderAbsorbency P = ⨆ k : {k : ℕ // OrderAbsorbsChainArity P k}, (k.1 : ℕ∞) :=
  (exists_orderAbsorbency P).choose_spec.1

/-- Threshold characterization of `Order.orderAbsorbency`. -/
@[simp, grind =]
theorem le_orderAbsorbency_iff {P : Type*} [PartialOrder P] [Nonempty P] {k : ℕ} :
    (k : ℕ∞) ≤ orderAbsorbency P ↔ OrderAbsorbsChainArity P k := by
  rw [orderAbsorbency_def]
  refine ⟨fun hle ↦ ?_, fun hk ↦
    le_iSup (fun j : {j : ℕ // OrderAbsorbsChainArity P j} ↦ (j.1 : ℕ∞)) ⟨k, hk⟩⟩
  cases k with
  | zero => exact orderAbsorbsChainArity_zero P
  | succ m =>
    have hlt : (m : ℕ∞) < ⨆ j : {j : ℕ // OrderAbsorbsChainArity P j}, (j.1 : ℕ∞) :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp hlt
    exact j.2.antitone (Nat.succ_le_of_lt (Nat.cast_lt.mp hj))

/-- On finite nonempty partial orders, `Order.orderAbsorbency` coincides with
`Order.posetAbsorbency`. -/
theorem orderAbsorbency_eq_posetAbsorbency (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    orderAbsorbency P = posetAbsorbency P := by
  refine le_antisymm ?_
    (le_orderAbsorbency_iff.mpr
      (orderAbsorbsChainArity_iff_absorbsChainArity.mpr (absorbsChainArity_posetAbsorbency P)))
  rw [orderAbsorbency_def]
  exact iSup_le fun k ↦ Nat.cast_le.mpr
    (le_posetAbsorbency_iff.mpr (orderAbsorbsChainArity_iff_absorbsChainArity.mp k.2))

/-- The extended absorbency of any nonempty partial order $P$ is at most $\dim_\infty(P)$. -/
theorem orderAbsorbency_le_orderDim (P : Type*) [PartialOrder P] [Nonempty P] :
    orderAbsorbency P ≤ orderDim P :=
  (exists_orderAbsorbency P).choose_spec.2

/-- Any nonempty partial order with $\dim_\infty(P) = \top$ has extended absorbency $\top$. -/
theorem orderAbsorbency_eq_top_of_orderDim_eq_top {P : Type*} [PartialOrder P] [Nonempty P]
    (hdim : orderDim P = ⊤) : orderAbsorbency P = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← ENat.iSup_natCast]
  refine iSup_le fun k ↦ le_orderAbsorbency_iff.mpr fun m hm ↦ ?_
  have : ∀ i, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, hm i⟩⟩
  exact le_antisymm (hdim ▸ le_top) (hdim ▸ orderDim_left_le_prod P (∀ i, Fin (m i)))

/-- Every nonempty partial order of finite extended dimension ($\dim_\infty(P) < \top$) possessing
both a least element and a greatest element has extended absorbency $0$. -/
theorem orderAbsorbency_eq_zero_of_exists_isBot_isTop {P : Type*} [PartialOrder P] [Nonempty P]
    (hdim : orderDim P < ⊤) (hb : ∃ b : P, IsBot b) (ht : ∃ t : P, IsTop t) :
    orderAbsorbency P = 0 := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hdim.ne
  by_contra hne
  have h1 : OrderAbsorbsChainArity P 1 := le_orderAbsorbency_iff.mp (one_le_iff_ne_zero.mpr hne)
  have heq : orderDim (P × Fin 2) = orderDim P :=
    (prodCongrIso (OrderIso.refl P) (OrderIso.funUnique (Fin 1) (Fin 2))).symm.orderDim_eq.trans
      (h1 (fun _ ↦ 2) fun _ ↦ by omega)
  have hprod : orderDim (P × Fin 2) = orderDim P + 1 := by
    rw [orderDim_prod_of_exists_isBot_isTop hb ht ⟨0, isBot_bot⟩ ⟨1, isTop_top⟩,
      ← coe_posetDim_eq_orderDim (Fin 2), posetDim_fin_two, Nat.cast_one]
  rw [heq, ← hd] at hprod
  have hcast : (d : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hprod
  exact absurd (Nat.cast_injective hcast) (by omega)

/-- Every bounded partial order of finite extended dimension has extended absorbency $0$. -/
theorem orderAbsorbency_eq_zero_of_boundedOrder (P : Type*) [PartialOrder P] [BoundedOrder P]
    (hdim : orderDim P < ⊤) : orderAbsorbency P = 0 :=
  orderAbsorbency_eq_zero_of_exists_isBot_isTop hdim ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩

private lemma orderAbsorbency_eq_of_iff {P Q : Type*} [PartialOrder P] [Nonempty P]
    [PartialOrder Q] [Nonempty Q]
    (hiff : ∀ k : ℕ, OrderAbsorbsChainArity P k ↔ OrderAbsorbsChainArity Q k) :
    orderAbsorbency P = orderAbsorbency Q := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  cases c with
  | top =>
    simp only [top_le_iff]; rw [eq_top_iff, eq_top_iff, ← ENat.iSup_natCast]
    exact ⟨fun h ↦ iSup_le fun k ↦ le_orderAbsorbency_iff.mpr
        ((hiff k).mp (le_orderAbsorbency_iff.mp ((le_iSup (fun n : ℕ ↦ (n : ℕ∞)) k).trans h))),
      fun h ↦ iSup_le fun k ↦ le_orderAbsorbency_iff.mpr
        ((hiff k).mpr (le_orderAbsorbency_iff.mp ((le_iSup (fun n : ℕ ↦ (n : ℕ∞)) k).trans h)))⟩
  | coe k => simp only [le_orderAbsorbency_iff, hiff k]

private lemma orderAbsorbsChainArity_orderDual {Q : Type*} [PartialOrder Q] {k : ℕ}
    (hQ : OrderAbsorbsChainArity Q k) : OrderAbsorbsChainArity Qᵒᵈ k := fun m hm ↦ by
  let e : (Qᵒᵈ × ∀ i, Fin (m i)) ≃o (Q × ∀ i, Fin (m i))ᵒᵈ :=
    { toFun := fun qf ↦ OrderDual.toDual (OrderDual.ofDual qf.1, fun i ↦ (qf.2 i).rev)
      invFun := fun p ↦
        (OrderDual.toDual (OrderDual.ofDual p).1, fun i ↦ ((OrderDual.ofDual p).2 i).rev)
      left_inv := fun qf ↦ Prod.ext (OrderDual.toDual_ofDual qf.1) (funext fun i ↦ by simp)
      right_inv := fun p ↦ by
        change OrderDual.toDual
            ((OrderDual.ofDual p).1, fun i ↦ ((OrderDual.ofDual p).2 i).rev.rev) = p
        simp [Fin.rev_rev]
      map_rel_iff' := fun {a b} ↦ by
        change (OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1 ∧
            ∀ i, (b.2 i).rev ≤ (a.2 i).rev) ↔ a ≤ b
        simp only [Fin.rev_le_rev]; rfl }
  rw [e.orderDim_eq, orderDim_orderDual, hQ m hm, orderDim_orderDual]

/-- Extended absorbency is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem orderAbsorbency_orderDual (P : Type*) [PartialOrder P] [Nonempty P] :
    orderAbsorbency Pᵒᵈ = orderAbsorbency P :=
  orderAbsorbency_eq_of_iff fun _ ↦
    ⟨fun h ↦ orderAbsorbsChainArity_orderDual h, fun h ↦ orderAbsorbsChainArity_orderDual h⟩

/-- **Finite-subposet compactness characterization of extended absorbency**:
$\mathrm{abs}_\infty(P) =
\inf\{\mathrm{abs}(s) : s \subseteq P \text{ finite nonempty with } \dim(s) = \dim_\infty(P)\}$
in $\mathbb{N}_\infty$. -/
theorem orderAbsorbency_eq_iInf_finset (P : Type*) [PartialOrder P] [Nonempty P] :
    orderAbsorbency P =
      ⨅ s : {s : Finset P // s.Nonempty ∧ (posetDim s : ℕ∞) = orderDim P},
        (@posetAbsorbency s.1 _ _ s.2.1.to_subtype : ℕ∞) := by
  classical
  rcases eq_or_ne (orderDim P) ⊤ with htop | hne
  · rw [orderAbsorbency_eq_top_of_orderDim_eq_top htop]
    exact (iInf_eq_top.mpr fun s ↦ False.elim (ENat.natCast_ne_top _ (s.2.2.trans htop))).symm
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨s₀, hs₀⟩ := exists_finset_posetDim_eq_of_orderDim_eq_coe hd.symm
    let s₀' : Finset P := insert (Classical.arbitrary P) s₀
    have hs₀'_ne : s₀'.Nonempty := Finset.insert_nonempty _ _
    have hs₀'_dim : (posetDim s₀' : ℕ∞) = orderDim P := by
      have hle : posetDim s₀ ≤ posetDim s₀' := (OrderEmbedding.ofMapLEIff
        (fun x : s₀ ↦ (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : s₀')) fun _ _ ↦ Iff.rfl).posetDim_le
      have hge : (posetDim s₀' : ℕ∞) ≤ orderDim P :=
        (coe_posetDim_eq_orderDim s₀').trans_le (OrderEmbedding.subtype (· ∈ s₀')).orderDim_le
      rw [← hd, Nat.cast_le] at hge; rw [← hd, Nat.cast_inj]; omega
    let t₀ : {s : Finset P // s.Nonempty ∧ (posetDim s : ℕ∞) = orderDim P} :=
      ⟨s₀', hs₀'_ne, hs₀'_dim⟩
    have hiff : ∀ k : ℕ, OrderAbsorbsChainArity P k ↔
        ∀ s : {s : Finset P // s.Nonempty ∧ (posetDim s : ℕ∞) = orderDim P},
          @AbsorbsChainArity s.1 _ _ k := fun k ↦ by
      refine ⟨?_, fun hs m hm ↦ ?_⟩
      · rintro hk ⟨s, hs_ne, hs_dim⟩ m hm
        have : Nonempty (∀ i, Fin (m i)) := ⟨fun i ↦ ⟨0, hm i⟩⟩
        have hle := posetDim_left_le_prod s (∀ i, Fin (m i))
        let emb : (s × ∀ i, Fin (m i)) ↪o (P × ∀ i, Fin (m i)) :=
          OrderEmbedding.ofMapLEIff (fun p ↦ (p.1.1, p.2)) fun _ _ ↦ Iff.rfl
        have hge : (posetDim (s × ∀ i, Fin (m i)) : ℕ∞) ≤ orderDim (P × ∀ i, Fin (m i)) :=
          (coe_posetDim_eq_orderDim _).trans_le emb.orderDim_le
        rw [hk m hm, ← hs_dim, Nat.cast_le] at hge; exact le_antisymm hge hle
      · refine le_antisymm ?_ (let _ : Nonempty (∀ i, Fin (m i)) := ⟨fun i ↦ ⟨0, hm i⟩⟩;
          orderDim_left_le_prod P (∀ i, Fin (m i)))
        rw [← hd, orderDim_le_coe_iff_forall_finset]; intro F
        let s : Finset P := s₀' ∪ F.image Prod.fst
        have hs_ne : s.Nonempty := hs₀'_ne.mono Finset.subset_union_left
        have hs_dim : (posetDim s : ℕ∞) = orderDim P := by
          have hle : posetDim s₀' ≤ posetDim s := (OrderEmbedding.ofMapLEIff
            (fun x : s₀' ↦ (⟨x.1, Finset.subset_union_left x.2⟩ : s))
            fun _ _ ↦ Iff.rfl).posetDim_le
          have hge : (posetDim s : ℕ∞) ≤ orderDim P :=
            (coe_posetDim_eq_orderDim s).trans_le (OrderEmbedding.subtype (· ∈ s)).orderDim_le
          have hs₀'_d : posetDim s₀' = d := by exact_mod_cast (hs₀'_dim.trans hd.symm)
          rw [← hd, Nat.cast_le] at hge; rw [← hd, Nat.cast_inj]; omega
        let emb : F ↪o (s × ∀ i, Fin (m i)) := OrderEmbedding.ofMapLEIff
          (fun p ↦ (⟨p.1.1, Finset.subset_union_right (Finset.mem_image_of_mem _ p.2)⟩, p.1.2))
          fun _ _ ↦ Iff.rfl
        have hFs := emb.posetDim_le; rw [hs ⟨s, hs_ne, hs_dim⟩ m hm] at hFs
        exact hFs.trans_eq (by exact_mod_cast (hs_dim.trans hd.symm))
    refine eq_of_forall_le_iff fun c ↦ ?_
    cases c with
    | top =>
      have hlhs : orderAbsorbency P < ⊤ :=
        lt_of_le_of_lt (orderAbsorbency_le_orderDim P) (by rw [← hd]; exact WithTop.coe_lt_top d)
      have hrhs : (⨅ s : {s : Finset P // s.Nonempty ∧ (posetDim s : ℕ∞) = orderDim P},
          (@posetAbsorbency s.1 _ _ s.2.1.to_subtype : ℕ∞)) < ⊤ :=
        lt_of_le_of_lt (iInf_le _ t₀) (WithTop.coe_lt_top _)
      simp only [top_le_iff, hlhs.ne, hrhs.ne]
    | coe k =>
      simp only [le_orderAbsorbency_iff, le_iInf_iff, Nat.cast_le, le_posetAbsorbency_iff]
      exact hiff k

/-- Witness that `orderDim P < ⊤` cannot be omitted from
`orderAbsorbency_eq_zero_of_exists_isBot_isTop`: `Set ℕ` is a `BoundedOrder` with
$\dim_\infty(\mathcal{P}(\mathbb{N})) = \top$ and
$\mathrm{abs}_\infty(\mathcal{P}(\mathbb{N})) = \top$. -/
theorem orderDim_set_nat : orderDim (Set ℕ) = ⊤ := by
  refine eq_top_iff.mpr ?_; rw [← ENat.iSup_natCast]; refine iSup_le fun d ↦ ?_
  let emb : (Fin d → Fin 2) ↪o Set ℕ := OrderEmbedding.ofMapLEIff
    (fun g ↦ {n : ℕ | ∃ h : n < d, g ⟨n, h⟩ = 1}) fun g₁ g₂ ↦ by
      refine ⟨fun h i ↦ ?_, fun h n ⟨hn, hg₁⟩ ↦ ⟨hn, ?_⟩⟩
      · by_cases hi : g₁ i = 0
        · rw [hi]; exact Fin.zero_le _
        · have hi1 : g₁ i = 1 := by omega
          have hmem : (i : ℕ) ∈ {n : ℕ | ∃ h : n < d, g₁ ⟨n, h⟩ = 1} := ⟨i.2, hi1⟩
          obtain ⟨_, hg₂⟩ := h hmem; rw [hi1, hg₂]
      · have hle := h ⟨n, hn⟩; rw [hg₁] at hle
        exact Fin.ext (by have hval : (1 : Fin 2).1 ≤ (g₂ ⟨n, hn⟩).1 := hle
                          have hlt := (g₂ ⟨n, hn⟩).2; omega)
  have hdim : (d : ℕ∞) = orderDim (Fin d → Fin 2) := by
    rw [← coe_posetDim_eq_orderDim, posetDim_pi_fin_two]
  exact hdim ▸ emb.orderDim_le

/-- The bounded poset `Set ℕ` has extended absorbency $\top$. -/
theorem orderAbsorbency_set_nat : orderAbsorbency (Set ℕ) = ⊤ :=
  orderAbsorbency_eq_top_of_orderDim_eq_top orderDim_set_nat

/-- The *bounded dimension* $\dim_{\mathrm{bdd}}(P) \in \mathbb{N}_\infty$ of a partial order
$P$, defined as the supremum of the extended order dimensions of all closed intervals
$[a, b] \subseteq P$ ($a \le b$). -/
noncomputable def orderBoundedDim (P : Type*) [PartialOrder P] : ℕ∞ :=
  ⨆ p : {p : P × P // p.1 ≤ p.2}, orderDim (Set.Icc p.1.1 p.1.2)

/-- Definitional unfolding of `Order.orderBoundedDim`. -/
lemma orderBoundedDim_def (P : Type*) [PartialOrder P] :
    orderBoundedDim P = ⨆ p : {p : P × P // p.1 ≤ p.2}, orderDim (Set.Icc p.1.1 p.1.2) := by
  rfl

/-- Threshold characterization of `Order.orderBoundedDim`. -/
@[grind =]
theorem orderBoundedDim_le_iff {P : Type*} [PartialOrder P] {d : ℕ∞} :
    orderBoundedDim P ≤ d ↔ ∀ a b : P, a ≤ b → orderDim (Set.Icc a b) ≤ d := by
  rw [orderBoundedDim_def, iSup_le_iff]
  exact ⟨fun h a b hab ↦ h ⟨(a, b), hab⟩, fun h ⟨⟨a, b⟩, hab⟩ ↦ h a b hab⟩

/-- **Bounded-subposet characterization of `Order.orderBoundedDim`**: $\dim_{\mathrm{bdd}}(P)$
equals the supremum of $\dim_\infty(B)$ over all subposets $B \subseteq P$ possessing both a least
element and a greatest element. -/
theorem orderBoundedDim_eq_boundedSubposet (P : Type*) [PartialOrder P] :
    orderBoundedDim P =
      ⨆ B : {B : Set P // (∃ b : B, IsBot b) ∧ (∃ t : B, IsTop t)}, orderDim B := by
  refine le_antisymm (iSup_le fun ⟨⟨a, b⟩, hab⟩ ↦ ?_) (iSup_le fun ⟨B, ⟨b, hb⟩, ⟨t, ht⟩⟩ ↦ ?_)
  · exact le_iSup (fun B : {B : Set P // (∃ b : B, IsBot b) ∧ (∃ t : B, IsTop t)} ↦ orderDim B)
      ⟨Set.Icc a b, ⟨⟨⟨a, le_rfl, hab⟩, fun x ↦ x.2.1⟩, ⟨⟨b, hab, le_rfl⟩, fun x ↦ x.2.2⟩⟩⟩
  · have hbt : b.1 ≤ t.1 := hb t
    let emb : B ↪o Set.Icc b.1 t.1 :=
      OrderEmbedding.ofMapLEIff (fun x : B ↦ (⟨x.1, hb x, ht x⟩ : Set.Icc b.1 t.1))
        fun _ _ ↦ Iff.rfl
    exact emb.orderDim_le.trans (le_iSup
      (fun p : {p : P × P // p.1 ≤ p.2} ↦ orderDim (Set.Icc p.1.1 p.1.2)) ⟨(b.1, t.1), hbt⟩)

/-- **Additivity of bounded dimension under direct products**: for all nonempty partial orders $P$
and $Q$, $\dim_{\mathrm{bdd}}(P \times Q) = \dim_{\mathrm{bdd}}(P) + \dim_{\mathrm{bdd}}(Q)$. -/
theorem orderBoundedDim_prod (P Q : Type*) [PartialOrder P] [Nonempty P]
    [PartialOrder Q] [Nonempty Q] :
    orderBoundedDim (P × Q) = orderBoundedDim P + orderBoundedDim Q := by
  let I_P := {p : P × P // p.1 ≤ p.2}
  let I_Q := {q : Q × Q // q.1 ≤ q.2}
  let I_PQ := {r : (P × Q) × (P × Q) // r.1 ≤ r.2}
  have hP : Nonempty I_P := ⟨⟨(Classical.arbitrary P, Classical.arbitrary P), le_rfl⟩⟩
  have hQ : Nonempty I_Q := ⟨⟨(Classical.arbitrary Q, Classical.arbitrary Q), le_rfl⟩⟩
  let eIdx : I_P × I_Q ≃ I_PQ :=
    { toFun := fun pq ↦ ⟨((pq.1.1.1, pq.2.1.1), (pq.1.1.2, pq.2.1.2)), ⟨pq.1.2, pq.2.2⟩⟩
      invFun := fun r ↦ (⟨(r.1.1.1, r.1.2.1), r.2.1⟩, ⟨(r.1.1.2, r.1.2.2), r.2.2⟩)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl }
  have hIcc : ∀ (p : I_P) (q : I_Q),
      orderDim (Set.Icc (eIdx (p, q)).1.1 (eIdx (p, q)).1.2) =
        orderDim (Set.Icc p.1.1 p.1.2) + orderDim (Set.Icc q.1.1 q.1.2) := by
    intro p q
    let iso : Set.Icc (eIdx (p, q)).1.1 (eIdx (p, q)).1.2 ≃o
        Set.Icc p.1.1 p.1.2 × Set.Icc q.1.1 q.1.2 :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1.1, x.2.2.1⟩, ⟨x.1.2, x.2.1.2, x.2.2.2⟩)
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2.1, y.2.2.1⟩, ⟨y.1.2.2, y.2.2.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [iso.orderDim_eq]
    exact orderDim_prod_of_exists_isBot_isTop
      ⟨⟨p.1.1, le_rfl, p.2⟩, fun x ↦ x.2.1⟩ ⟨⟨p.1.2, p.2, le_rfl⟩, fun x ↦ x.2.2⟩
      ⟨⟨q.1.1, le_rfl, q.2⟩, fun y ↦ y.2.1⟩ ⟨⟨q.1.2, q.2, le_rfl⟩, fun y ↦ y.2.2⟩
  rw [orderBoundedDim_def, orderBoundedDim_def, orderBoundedDim_def, ENat.iSup_add]
  simp_rw [ENat.add_iSup, ← hIcc]
  rw [← iSup_prod (f := fun pq : I_P × I_Q ↦ orderDim (Set.Icc (eIdx pq).1.1 (eIdx pq).1.2))]
  exact (eIdx.iSup_comp (g := fun r : I_PQ ↦ orderDim (Set.Icc r.1.1 r.1.2))).symm

/-- Bounded dimension is always at most extended order dimension:
$\dim_{\mathrm{bdd}}(P) \le \dim_\infty(P)$. -/
theorem orderBoundedDim_le_orderDim (P : Type*) [PartialOrder P] :
    orderBoundedDim P ≤ orderDim P :=
  iSup_le fun ⟨⟨a, b⟩, _⟩ ↦ (OrderEmbedding.subtype (· ∈ Set.Icc a b)).orderDim_le

/-- Lower bound for products via bounded dimension:
$\dim_{\mathrm{bdd}}(P) + \dim_{\mathrm{bdd}}(Q) \le \dim_\infty(P \times Q)$. -/
theorem orderBoundedDim_add_le_orderDim_prod (P Q : Type*) [PartialOrder P] [Nonempty P]
    [PartialOrder Q] [Nonempty Q] :
    orderBoundedDim P + orderBoundedDim Q ≤ orderDim (P × Q) :=
  (orderBoundedDim_prod P Q).symm.trans_le (orderBoundedDim_le_orderDim (P × Q))

/-- **Finite-subposet compactness characterization of bounded dimension**:
$\dim_{\mathrm{bdd}}(P)$ equals the supremum in $\mathbb{N}_\infty$ of $\dim(s)$ over all finite
bounded subposets $s \subseteq P$. -/
theorem orderBoundedDim_eq_iSup_finset (P : Type*) [PartialOrder P] :
    orderBoundedDim P =
      ⨆ s : {s : Finset P // (∃ b : s, IsBot b) ∧ (∃ t : s, IsTop t)}, (posetDim s.1 : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [orderBoundedDim_def]
    refine iSup_le fun ⟨⟨a, b⟩, hab⟩ ↦ ?_
    rw [orderDim_eq_iSup_finset]
    refine iSup_le fun t ↦ ?_
    let s : Finset P := insert a (insert b (t.image Subtype.val))
    have hbot : ∃ b₀ : s, IsBot b₀ := ⟨⟨a, Finset.mem_insert_self _ _⟩, fun x ↦ by
      change a ≤ x.1
      rcases Finset.mem_insert.mp x.2 with hxa | hx
      · exact le_of_eq hxa.symm
      · rcases Finset.mem_insert.mp hx with hxb | hx'
        · exact hxb ▸ hab
        · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx'; exact hy ▸ y.2.1⟩
    have htop : ∃ t₀ : s, IsTop t₀ :=
      ⟨⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, fun x ↦ by
        change x.1 ≤ b
        rcases Finset.mem_insert.mp x.2 with hxa | hx
        · exact hxa ▸ hab
        · rcases Finset.mem_insert.mp hx with hxb | hx'
          · exact le_of_eq hxb
          · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx'; exact hy ▸ y.2.2⟩
    let emb : t ↪o s := OrderEmbedding.ofMapLEIff (fun y : t ↦ (⟨y.1.1,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ y.2))⟩ : s))
      fun _ _ ↦ Iff.rfl
    exact (Nat.cast_le.mpr emb.posetDim_le).trans (le_iSup (fun s' :
      {s' : Finset P // (∃ b : s', IsBot b) ∧ (∃ t : s', IsTop t)} ↦ (posetDim s'.1 : ℕ∞))
      ⟨s, hbot, htop⟩)
  · rw [orderBoundedDim_eq_boundedSubposet]
    refine iSup_le fun ⟨s, hb, ht⟩ ↦ ?_
    have hle : (posetDim s : ℕ∞) = orderDim (s : Set P) :=
      (coe_posetDim_eq_orderDim s).trans (OrderIso.refl _).orderDim_eq
    exact hle ▸ le_iSup (fun B : {B : Set P // (∃ b : B, IsBot b) ∧ (∃ t : B, IsTop t)} ↦
      orderDim B) ⟨(s : Set P), hb, ht⟩

/-- On any partial order possessing both a least element and a greatest element, bounded dimension
coincides with extended order dimension. -/
theorem orderBoundedDim_eq_orderDim_of_exists_isBot_isTop {P : Type*} [PartialOrder P]
    (hb : ∃ b : P, IsBot b) (ht : ∃ t : P, IsTop t) :
    orderBoundedDim P = orderDim P := by
  refine le_antisymm (orderBoundedDim_le_orderDim P) ?_
  obtain ⟨b, hb⟩ := hb; obtain ⟨t, ht⟩ := ht
  let emb : P ↪o Set.Icc b t :=
    OrderEmbedding.ofMapLEIff (fun x : P ↦ (⟨x, hb x, ht x⟩ : Set.Icc b t)) fun _ _ ↦ Iff.rfl
  exact emb.orderDim_le.trans (le_iSup
    (fun p : {p : P × P // p.1 ≤ p.2} ↦ orderDim (Set.Icc p.1.1 p.1.2)) ⟨(b, t), hb t⟩)

private lemma orderBoundedDim_orderDual_le (Q : Type*) [PartialOrder Q] :
    orderBoundedDim Qᵒᵈ ≤ orderBoundedDim Q := by
  rw [orderBoundedDim_def]
  refine iSup_le fun ⟨⟨a, b⟩, hab⟩ ↦ ?_
  let iso : (Set.Icc a b)ᵒᵈ ≃o Set.Icc (OrderDual.ofDual b) (OrderDual.ofDual a) :=
    { toFun := fun x ↦ ⟨OrderDual.ofDual x.1, x.2.2, x.2.1⟩
      invFun := fun y ↦ OrderDual.toDual ⟨OrderDual.toDual y.1, y.2.2, y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [← orderDim_orderDual (Set.Icc a b), iso.orderDim_eq]
  exact le_iSup (fun p : {p : Q × Q // p.1 ≤ p.2} ↦ orderDim (Set.Icc p.1.1 p.1.2))
    ⟨(OrderDual.ofDual b, OrderDual.ofDual a), hab⟩

/-- Bounded dimension is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem orderBoundedDim_orderDual (P : Type*) [PartialOrder P] :
    orderBoundedDim Pᵒᵈ = orderBoundedDim P :=
  le_antisymm (orderBoundedDim_orderDual_le P) (orderBoundedDim_orderDual_le Pᵒᵈ)

end AbsorbencyAndBoundedDim

end Order

namespace OrderEmbedding

open Order

/-- Monotonicity of bounded dimension under order embeddings $f : P \hookrightarrow_o Q$. -/
theorem orderBoundedDim_le {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) : orderBoundedDim P ≤ orderBoundedDim Q := by
  rw [orderBoundedDim_eq_boundedSubposet, orderBoundedDim_eq_boundedSubposet]
  refine iSup_le fun ⟨B, ⟨b, hb⟩, ⟨t, ht⟩⟩ ↦ ?_
  have himg : B ≃o (f '' B : Set Q) :=
    { toFun := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x ↦
        Subtype.ext (f.injective (Classical.choose_spec (Set.mem_image_of_mem f x.2)).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
      map_rel_iff' := fun {_ _} ↦ f.le_iff_le }
  have hbot : ∃ b' : (f '' B : Set Q), IsBot b' :=
    ⟨himg b, fun y ↦ by rw [← himg.apply_symm_apply y, himg.le_iff_le]; exact hb _⟩
  have htop : ∃ t' : (f '' B : Set Q), IsTop t' :=
    ⟨himg t, fun y ↦ by rw [← himg.apply_symm_apply y, himg.le_iff_le]; exact ht _⟩
  exact himg.orderDim_eq.symm ▸ le_iSup (fun B' :
    {B' : Set Q // (∃ b : B', IsBot b) ∧ (∃ t : B', IsTop t)} ↦ orderDim B') ⟨f '' B, hbot, htop⟩

end OrderEmbedding

namespace OrderIso

open Order

/-- Order-isomorphic nonempty partial orders have equal extended absorbency. -/
theorem orderAbsorbency_eq {P Q : Type*} [PartialOrder P] [Nonempty P]
    [PartialOrder Q] [Nonempty Q] (e : P ≃o Q) :
    orderAbsorbency P = orderAbsorbency Q :=
  orderAbsorbency_eq_of_iff fun _ ↦
    ⟨fun h m hm ↦ by
      rw [(prodCongrIso e.symm (OrderIso.refl _)).orderDim_eq, h m hm, e.orderDim_eq],
     fun h m hm ↦ by
      rw [(prodCongrIso e (OrderIso.refl _)).orderDim_eq, h m hm, ← e.orderDim_eq]⟩

/-- Invariance of bounded dimension under order isomorphisms $e : P \simeq_o Q$. -/
theorem orderBoundedDim_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    orderBoundedDim P = orderBoundedDim Q :=
  le_antisymm e.toOrderEmbedding.orderBoundedDim_le e.symm.toOrderEmbedding.orderBoundedDim_le

end OrderIso
