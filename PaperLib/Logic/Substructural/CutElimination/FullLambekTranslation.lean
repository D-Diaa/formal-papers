/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Substructural.CutElimination.OrderedFullLambek
public import PaperLib.Logic.Substructural.CutElimination.CommutativeFullLambek

import Mathlib.Data.Finset.Image

/-!
# Commutative Full Lambek Calculi: Ordered-to-Commutative Translation and Unified Package

This module bridges non-commutative Full Lambek calculus $\mathrm{FL}$ (`OrderedFullLambek`)
with the commutative Full Lambek calculi $\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$
(`CommutativeFullLambek`) under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.Substructural.orderedToCommFL`: forgetful translation mapping ordered
  $\mathrm{FL}$ formulas into commutative `CommFLFormula`, collapsing both residuals `A \ B` and
  `B / A` into `A ⊸ B`.
* `PaperLib.Logic.Substructural.orderedFLDerivToCommFLDeriv`: structural translation of ordered
  $\mathrm{FL}$ derivations into multiset `CommFLDeriv` derivations, preserving cut-freeness.
* `PaperLib.Logic.Substructural.pointedOfComm`: pointed residuated lattice structure on a
  commutative residuated lattice equipped with a distinguished element `z`.

## Main results

* `PaperLib.Logic.Substructural.orderedToCommFL_weight`,
  `PaperLib.Logic.Substructural.orderedToCommFL_seqWeight`: preservation of formula and sequent
  weights along `orderedToCommFL`.
* `PaperLib.Logic.Substructural.orderedToCommFL_subformulas`,
  `PaperLib.Logic.Substructural.orderedToCommFL_seqSubformulas`: commutation of `orderedToCommFL`
  with finite formula and sequent subformula sets.
* `PaperLib.Logic.Substructural.orderedFL_to_commFLDerivable`: embedding of ordered $\mathrm{FL}$
  derivability into $\mathrm{FL}_e$ and $\mathrm{FL}_{ew}$.
* `PaperLib.Logic.Substructural.orderedFLEval_eq_commEval`,
  `PaperLib.Logic.Substructural.orderedFLCtxEval_eq_commCtxEval`: algebraic valuation
  compatibility in bounded commutative residuated lattices.
* `PaperLib.Logic.Substructural.decideOrderedFL_iff_derivable`: explicit Boolean proof-search
  decidability for cut-enabled non-commutative $\mathrm{FL}$.
* `PaperLib.Logic.Substructural.orderedFL_strictly_weaker_than_fle`: strict separation
  $\mathrm{FL} \subsetneq \mathrm{FL}_e$.
* `PaperLib.Logic.Substructural.flEwSequent_cutElimination_subformula`: unified package
  combining cut-elimination, subformula closure, Boolean decidability, algebraic soundness and
  completeness, forgetful translation, and strict separation for $\mathrm{FL}$, $\mathrm{FL}_e$,
  and $\mathrm{FL}_{ew}$.

## References

* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics* (2007), Studies in Logic and the Foundations of Mathematics, Vol. 151,
  Elsevier, Ch. 2–3.
* J. Lambek, *The mathematics of sentence structure* (1958), *The American Mathematical Monthly*
  **65**(3), 154–170.
* W. J. Blok and D. Pigozzi, *Algebraizable Logics* (1989), Memoirs of the American Mathematical
  Society 77(396), Ch. 2 & Ch. 5, doi:10.1090/memo/0396.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, Ch. 1–2, doi:10.1017/CBO9780511809088, ISBN
  0-521-78451-4, MR1902334.

## Tags

substructural logic, Full Lambek calculus, residuated lattice, cut elimination, decidability
-/

public section

namespace PaperLib.Logic.Substructural


universe u v

/-! ### Commutative Forgetful Translation FL -> FL_e -> FL_ew -/

/-- Forgetful translation from ordered non-commutative `OrderedFLFormula` to commutative
`CommFLFormula`, collapsing both residuals `A \ B` and `B / A` into `A ⊸ B`. -/
@[expose] def orderedToCommFL {α : Type u} : OrderedFLFormula α → CommFLFormula α
  | .atom a => .atom a
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .bot => .bot
  | .tensor A B => (orderedToCommFL A).tensor (orderedToCommFL B)
  | .ldiv A B => (orderedToCommFL A).lolli (orderedToCommFL B)
  | .rdiv B A => (orderedToCommFL A).lolli (orderedToCommFL B)
  | .«with» A B => (orderedToCommFL A).«with» (orderedToCommFL B)
  | .plus A B => (orderedToCommFL A).plus (orderedToCommFL B)

section OrderedToCommSimp

variable {α : Type u} (a : α) (A B : OrderedFLFormula α)

/-- `orderedToCommFL` maps propositional atoms to themselves. -/
@[simp] theorem orderedToCommFL_atom : orderedToCommFL (.atom a) = .atom a := rfl

/-- `orderedToCommFL` preserves the multiplicative unit `.one`. -/
@[simp] theorem orderedToCommFL_one : orderedToCommFL (.one : OrderedFLFormula α) = .one := rfl

/-- `orderedToCommFL` preserves the pointed constant `.zero`. -/
@[simp] theorem orderedToCommFL_zero : orderedToCommFL (.zero : OrderedFLFormula α) = .zero := rfl

/-- `orderedToCommFL` preserves the additive top `.top`. -/
@[simp] theorem orderedToCommFL_top : orderedToCommFL (.top : OrderedFLFormula α) = .top := rfl

/-- `orderedToCommFL` preserves the additive bottom `.bot`. -/
@[simp] theorem orderedToCommFL_bot : orderedToCommFL (.bot : OrderedFLFormula α) = .bot := rfl

/-- `orderedToCommFL` preserves multiplicative conjunction `tensor`. -/
@[simp] theorem orderedToCommFL_tensor :
    orderedToCommFL (A.tensor B) = (orderedToCommFL A).tensor (orderedToCommFL B) := rfl

/-- `orderedToCommFL` maps the left residual `A.ldiv B` to `lolli`. -/
@[simp] theorem orderedToCommFL_ldiv :
    orderedToCommFL (A.ldiv B) = (orderedToCommFL A).lolli (orderedToCommFL B) := rfl

/-- `orderedToCommFL` maps the right residual `B.rdiv A` to `lolli`. -/
@[simp] theorem orderedToCommFL_rdiv :
    orderedToCommFL (B.rdiv A) = (orderedToCommFL A).lolli (orderedToCommFL B) := rfl

/-- `orderedToCommFL` preserves additive conjunction `with`. -/
@[simp] theorem orderedToCommFL_with :
    orderedToCommFL (A.«with» B) = (orderedToCommFL A).«with» (orderedToCommFL B) := rfl

/-- `orderedToCommFL` preserves additive disjunction `plus`. -/
@[simp] theorem orderedToCommFL_plus :
    orderedToCommFL (A.plus B) = (orderedToCommFL A).plus (orderedToCommFL B) := rfl

end OrderedToCommSimp

/-- The forgetful commutative translation preserves syntactic formula weight. -/
theorem orderedToCommFL_weight {α : Type u} :
    ∀ A : OrderedFLFormula α, (orderedToCommFL A).weight = A.weight
  | .atom _ | .one | .zero | .top | .bot => rfl
  | .tensor A B => by
      change (orderedToCommFL A).weight + (orderedToCommFL B).weight + 1 =
        A.weight + B.weight + 1
      rw [orderedToCommFL_weight A, orderedToCommFL_weight B]
  | .ldiv A B => by
      change (orderedToCommFL A).weight + (orderedToCommFL B).weight + 1 =
        A.weight + B.weight + 1
      rw [orderedToCommFL_weight A, orderedToCommFL_weight B]
  | .rdiv B A => by
      change (orderedToCommFL A).weight + (orderedToCommFL B).weight + 1 =
        B.weight + A.weight + 1
      rw [orderedToCommFL_weight A, orderedToCommFL_weight B, Nat.add_comm A.weight B.weight]
  | .«with» A B => by
      change (orderedToCommFL A).weight + (orderedToCommFL B).weight + 1 =
        A.weight + B.weight + 1
      rw [orderedToCommFL_weight A, orderedToCommFL_weight B]
  | .plus A B => by
      change (orderedToCommFL A).weight + (orderedToCommFL B).weight + 1 =
        A.weight + B.weight + 1
      rw [orderedToCommFL_weight A, orderedToCommFL_weight B]

/-- The forgetful commutative translation preserves total sequent weight. -/
theorem orderedToCommFL_seqWeight {α : Type u}
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    commSeqWeight ((Γ.map orderedToCommFL : List _) : Multiset _) (orderedToCommFL A) =
      orderedSeqWeight Γ A := by
  rw [commSeqWeight_def]
  change ((Γ.map orderedToCommFL : List _).map CommFLFormula.weight).sum +
    (orderedToCommFL A).weight = (Γ.map OrderedFLFormula.weight).sum + A.weight
  rw [orderedToCommFL_weight, List.map_map]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun X _ ↦ orderedToCommFL_weight X)

/-- The forgetful commutative translation commutes with finite subformula sets. -/
theorem orderedToCommFL_subformulas {α : Type u} [DecidableEq α] :
    ∀ A : OrderedFLFormula α,
      (orderedToCommFL A).subformulas = A.subformulas.image orderedToCommFL
  | .atom a => by
      simp only [orderedToCommFL_atom, CommFLFormula.subformulas_atom]
      exact (Finset.image_singleton orderedToCommFL (.atom a)).symm
  | .one => by
      simp only [orderedToCommFL_one, CommFLFormula.subformulas_one]
      exact (Finset.image_singleton orderedToCommFL .one).symm
  | .zero => by
      simp only [orderedToCommFL_zero, CommFLFormula.subformulas_zero]
      exact (Finset.image_singleton orderedToCommFL .zero).symm
  | .top => by
      simp only [orderedToCommFL_top, CommFLFormula.subformulas_top]
      exact (Finset.image_singleton orderedToCommFL .top).symm
  | .bot => by
      simp only [orderedToCommFL_bot, CommFLFormula.subformulas_bot]
      exact (Finset.image_singleton orderedToCommFL .bot).symm
  | .tensor A B => by
      change insert ((orderedToCommFL A).tensor (orderedToCommFL B))
          ((orderedToCommFL A).subformulas ∪ (orderedToCommFL B).subformulas) =
        (insert (A.tensor B) (A.subformulas ∪ B.subformulas)).image orderedToCommFL
      simp only [Finset.image_insert, Finset.image_union, orderedToCommFL_subformulas A,
        orderedToCommFL_subformulas B, orderedToCommFL_tensor]
  | .ldiv A B => by
      change insert ((orderedToCommFL A).lolli (orderedToCommFL B))
          ((orderedToCommFL A).subformulas ∪ (orderedToCommFL B).subformulas) =
        (insert (A.ldiv B) (A.subformulas ∪ B.subformulas)).image orderedToCommFL
      simp only [Finset.image_insert, Finset.image_union, orderedToCommFL_subformulas A,
        orderedToCommFL_subformulas B, orderedToCommFL_ldiv]
  | .rdiv B A => by
      change insert ((orderedToCommFL A).lolli (orderedToCommFL B))
          ((orderedToCommFL A).subformulas ∪ (orderedToCommFL B).subformulas) =
        (insert (B.rdiv A) (B.subformulas ∪ A.subformulas)).image orderedToCommFL
      simp only [Finset.image_insert, Finset.image_union, orderedToCommFL_subformulas A,
        orderedToCommFL_subformulas B, orderedToCommFL_rdiv, Finset.union_comm]
  | .«with» A B => by
      change insert ((orderedToCommFL A).«with» (orderedToCommFL B))
          ((orderedToCommFL A).subformulas ∪ (orderedToCommFL B).subformulas) =
        (insert (A.«with» B) (A.subformulas ∪ B.subformulas)).image orderedToCommFL
      simp only [Finset.image_insert, Finset.image_union, orderedToCommFL_subformulas A,
        orderedToCommFL_subformulas B, orderedToCommFL_with]
  | .plus A B => by
      change insert ((orderedToCommFL A).plus (orderedToCommFL B))
          ((orderedToCommFL A).subformulas ∪ (orderedToCommFL B).subformulas) =
        (insert (A.plus B) (A.subformulas ∪ B.subformulas)).image orderedToCommFL
      simp only [Finset.image_insert, Finset.image_union, orderedToCommFL_subformulas A,
        orderedToCommFL_subformulas B, orderedToCommFL_plus]

private theorem list_ctx_subformulas_image {α : Type u} [DecidableEq α] :
    ∀ Γ : List (OrderedFLFormula α),
      (((Γ.map orderedToCommFL : List _) : Multiset _).toFinset.biUnion
        CommFLFormula.subformulas) =
        (Γ.toFinset.biUnion OrderedFLFormula.subformulas).image orderedToCommFL
  | [] => by simp
  | X :: Γ => by
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.toFinset_cons, Finset.biUnion_insert,
        List.toFinset_cons, Finset.image_union, orderedToCommFL_subformulas X,
        list_ctx_subformulas_image Γ]

/-- The forgetful commutative translation commutes with sequent subformula sets. -/
theorem orderedToCommFL_seqSubformulas {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    commSeqSubformulas ((Γ.map orderedToCommFL : List _) : Multiset _) (orderedToCommFL A) =
      (orderedSeqSubformulas Γ A).image orderedToCommFL := by
  rw [commSeqSubformulas_def]
  change (((Γ.map orderedToCommFL : List _) : Multiset _).toFinset.biUnion
      CommFLFormula.subformulas ∪ (orderedToCommFL A).subformulas) =
    (Γ.toFinset.biUnion OrderedFLFormula.subformulas ∪ A.subformulas).image orderedToCommFL
  rw [Finset.image_union, orderedToCommFL_subformulas A, list_ctx_subformulas_image Γ]

private def commDerivCastCtx {bW bCut : Bool} {α : Type u}
    {Γ₁ Γ₂ : Multiset (CommFLFormula α)} {A : CommFLFormula α}
    (h : Γ₁ = Γ₂) (d : CommFLDeriv bW bCut Γ₁ A) : CommFLDeriv bW bCut Γ₂ A :=
  h ▸ d

private theorem map_coe_append_singleton_append {α : Type u}
    (Γ₁ Γ₂ : List (OrderedFLFormula α)) (X : OrderedFLFormula α) :
    (((Γ₁ ++ [X] ++ Γ₂).map orderedToCommFL : List _) : Multiset _) =
      ((Γ₁.map orderedToCommFL : List _) : Multiset _) +
        ((Γ₂.map orderedToCommFL : List _) : Multiset _) + {orderedToCommFL X} := by
  simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton]
  ac_rfl

/-- Every derivation in non-commutative $\mathrm{FL}$ translates directly to a derivation in
`CommFLDeriv` (preserving cut-freeness). -/
def orderedFLDerivToCommFLDeriv {α : Type u} (bW : Bool) {bCut : Bool} :
    ∀ {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α},
      OrderedFLDeriv bCut Γ A →
      CommFLDeriv bW bCut ((Γ.map orderedToCommFL : List _) : Multiset _) (orderedToCommFL A)
  | _, _, .ax A => commDerivCastCtx (by simp) (.ax (orderedToCommFL A))
  | _, _, .oneR => commDerivCastCtx (by simp) .oneR
  | _, _, .oneL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.oneL (commDerivCastCtx (by simp [List.map_append, ← Multiset.coe_add])
          (orderedFLDerivToCommFLDeriv bW d)))
  | _, _, .topR Γ => .topR _
  | _, _, .botL Γ₁ Γ₂ C =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.botL (((Γ₁.map orderedToCommFL : List _) : Multiset _) +
          ((Γ₂.map orderedToCommFL : List _) : Multiset _)) (orderedToCommFL C))
  | _, _, .tensorL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) (B := B) d =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.tensorL (commDerivCastCtx (by
          simp only [List.map_append, List.map_cons, List.map_nil, ← Multiset.coe_add,
            ← Multiset.cons_coe, ← Multiset.singleton_add]
          ac_rfl) (orderedFLDerivToCommFLDeriv bW d)))
  | _, _, .tensorR d₁ d₂ =>
      commDerivCastCtx (by simp [List.map_append, ← Multiset.coe_add])
        (.tensorR (orderedFLDerivToCommFLDeriv bW d₁) (orderedFLDerivToCommFLDeriv bW d₂))
  | _, _, .ldivL (Γ₁ := Γ₁) (Δ := Δ) (Γ₂ := Γ₂) (A := A) (B := B) d₁ d₂ =>
      commDerivCastCtx (by
        simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton,
          orderedToCommFL_ldiv]
        ac_rfl)
        (.lolliL (orderedFLDerivToCommFLDeriv bW d₁)
          (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ B)
            (orderedFLDerivToCommFLDeriv bW d₂)))
  | _, _, .ldivR (Γ := Γ) (A := A) d =>
      .lolliR (commDerivCastCtx (by
        simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl) (orderedFLDerivToCommFLDeriv bW d))
  | _, _, .rdivL (Γ₁ := Γ₁) (Δ := Δ) (Γ₂ := Γ₂) (A := A) (B := B) d₁ d₂ =>
      commDerivCastCtx (by
        simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton,
          orderedToCommFL_rdiv]
        ac_rfl)
        (.lolliL (orderedFLDerivToCommFLDeriv bW d₁)
          (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ B)
            (orderedFLDerivToCommFLDeriv bW d₂)))
  | _, _, .rdivR (Γ := Γ) (A := A) d =>
      .lolliR (commDerivCastCtx (by
        simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton])
        (orderedFLDerivToCommFLDeriv bW d))
  | _, _, .withL₁ (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) d =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.withL₁ (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ A)
          (orderedFLDerivToCommFLDeriv bW d)))
  | _, _, .withL₂ (Γ₁ := Γ₁) (Γ₂ := Γ₂) (B := B) d =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.withL₂ (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ B)
          (orderedFLDerivToCommFLDeriv bW d)))
  | _, _, .withR d₁ d₂ =>
      .withR (orderedFLDerivToCommFLDeriv bW d₁) (orderedFLDerivToCommFLDeriv bW d₂)
  | _, _, .plusL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) (B := B) d₁ d₂ =>
      commDerivCastCtx (by rw [map_coe_append_singleton_append]; rfl)
        (.plusL (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ A)
            (orderedFLDerivToCommFLDeriv bW d₁))
          (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ B)
            (orderedFLDerivToCommFLDeriv bW d₂)))
  | _, _, .plusR₁ d => .plusR₁ (orderedFLDerivToCommFLDeriv bW d)
  | _, _, .plusR₂ d => .plusR₂ (orderedFLDerivToCommFLDeriv bW d)
  | _, _, .cut (Γ₁ := Γ₁) (Δ := Δ) (Γ₂ := Γ₂) (A := A) hcut d₁ d₂ =>
      commDerivCastCtx (by simp only [List.map_append, ← Multiset.coe_add]; ac_rfl)
        (.cut hcut (orderedFLDerivToCommFLDeriv bW d₁)
          (commDerivCastCtx (map_coe_append_singleton_append Γ₁ Γ₂ A)
            (orderedFLDerivToCommFLDeriv bW d₂)))

/-- Derivability in non-commutative $\mathrm{FL}$ embeds into `CommFLDerivable` for both
$\mathrm{FL}_e$ (`bW = false`) and $\mathrm{FL}_{ew}$ (`bW = true`). -/
theorem orderedFL_to_commFLDerivable {α : Type u} (bW bCut : Bool)
    {Γ : List (OrderedFLFormula α)} {A : OrderedFLFormula α}
    (h : OrderedFLDerivable bCut Γ A) :
    CommFLDerivable bW bCut ((Γ.map orderedToCommFL : List _) : Multiset _)
      (orderedToCommFL A) :=
  let ⟨d⟩ := h
  ⟨orderedFLDerivToCommFLDeriv bW d⟩

/-- Pointed residuated lattice structure on a commutative residuated lattice with distinguished
constant `z`. -/
@[expose, instance_reducible] def pointedOfComm {L : Type v} [CommResiduatedLattice L] (z : L) :
    PointedResiduatedLattice L where
  toResiduatedLattice := CommResiduatedLattice.toResiduatedLattice
  zeroPt := z

/-- Algebraic compatibility of `orderedToCommFL` on formula evaluation in any bounded commutative
residuated lattice valuation. -/
theorem orderedFLEval_eq_commEval {α : Type u} {L : Type v}
    [CommResiduatedLattice L] [BoundedOrder L] (M : CommFLValuation α L) :
    ∀ A : OrderedFLFormula α,
      @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A = M.eval (orderedToCommFL A)
  | .atom _ | .one | .zero | .top | .bot => rfl
  | .tensor A B => by
      change @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A *
          @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val B =
        M.eval (orderedToCommFL A) * M.eval (orderedToCommFL B)
      rw [orderedFLEval_eq_commEval M A, orderedFLEval_eq_commEval M B]
  | .ldiv A B => by
      change ResiduatedLatticeOps.ldiv
          (@orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A)
          (@orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val B) =
        M.eval (orderedToCommFL A) ⇨ M.eval (orderedToCommFL B)
      rw [orderedFLEval_eq_commEval M A, orderedFLEval_eq_commEval M B]
      exact CommResiduatedLattice.ldiv_eq_himp _ _
  | .rdiv B A => by
      change ResiduatedLatticeOps.rdiv
          (@orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val B)
          (@orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A) =
        M.eval (orderedToCommFL A) ⇨ M.eval (orderedToCommFL B)
      rw [orderedFLEval_eq_commEval M A, orderedFLEval_eq_commEval M B]
      exact CommResiduatedLattice.rdiv_eq_himp _ _
  | .«with» A B => by
      change @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A ⊓
          @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val B =
        M.eval (orderedToCommFL A) ⊓ M.eval (orderedToCommFL B)
      rw [orderedFLEval_eq_commEval M A, orderedFLEval_eq_commEval M B]
  | .plus A B => by
      change @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A ⊔
          @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val B =
        M.eval (orderedToCommFL A) ⊔ M.eval (orderedToCommFL B)
      rw [orderedFLEval_eq_commEval M A, orderedFLEval_eq_commEval M B]

/-- Algebraic compatibility of `orderedToCommFL` on context evaluation in any bounded commutative
residuated lattice valuation. -/
theorem orderedFLCtxEval_eq_commCtxEval {α : Type u} {L : Type v}
    [CommResiduatedLattice L] [BoundedOrder L]
    (M : CommFLValuation α L) (Γ : List (OrderedFLFormula α)) :
    @orderedFLCtxEval α L (pointedOfComm M.zeroElem) _ M.val Γ =
      M.ctxEval ((Γ.map orderedToCommFL : List _) : Multiset _) := by
  induction Γ with
  | nil =>
      rw [List.map_nil, Multiset.coe_nil, CommFLValuation.ctxEval_zero]
      rfl
  | cons A Γ ih =>
      calc
        @orderedFLCtxEval α L (pointedOfComm M.zeroElem) _ M.val (A :: Γ)
          = @orderedFLEval α L (pointedOfComm M.zeroElem) _ M.val A *
              @orderedFLCtxEval α L (pointedOfComm M.zeroElem) _ M.val Γ := rfl
        _ = M.eval (orderedToCommFL A) *
              M.ctxEval ((Γ.map orderedToCommFL : List _) : Multiset _) := by
            rw [orderedFLEval_eq_commEval M A, ih]
        _ = M.ctxEval (((A :: Γ).map orderedToCommFL : List _) : Multiset _) := by
            rw [List.map_cons, ← Multiset.cons_coe, CommFLValuation.ctxEval_cons]

/-! ### Explicit Decision-Procedure Bridge, Strict Hierarchy, and Unified Package -/

/-- Explicit Boolean proof-search decidability for cut-enabled non-commutative $\mathrm{FL}$. -/
theorem decideOrderedFL_iff_derivable {α : Type u} [DecidableEq α]
    (Γ : List (OrderedFLFormula α)) (A : OrderedFLFormula α) :
    decideOrderedFL (orderedSeqWeight Γ A) Γ A = true ↔ OrderedFLDerivable true Γ A :=
  (decideOrderedFL_iff Γ A).trans (orderedFL_cutElimination Γ A).symm

/-- Strict separation $\mathrm{FL} \subsetneq \mathrm{FL}_e$: for distinct atoms $a \ne b$,
exchange fails in $\mathrm{FL}$ while its commutative translation is derivable in
$\mathrm{FL}_e$. -/
theorem orderedFL_strictly_weaker_than_fle {α : Type u} {a b : α} (hab : a ≠ b) :
    ¬ OrderedFLDerivable true [(OrderedFLFormula.atom a).tensor (.atom b)]
        ((OrderedFLFormula.atom b).tensor (.atom a)) ∧
      FLeDerivable {orderedToCommFL ((OrderedFLFormula.atom a).tensor (.atom b))}
        (orderedToCommFL ((OrderedFLFormula.atom b).tensor (.atom a))) :=
  ⟨orderedFL_not_comm hab,
   let ⟨d⟩ := tensor_comm_derivable (.atom a) (.atom b)
   ⟨d.embedCut⟩⟩

/-- Unified theorem combining cut-elimination, the cut-free subformula property, explicit Boolean
decision procedures, algebraic soundness and completeness (over bounded `PointedResiduatedLattice`,
bounded `CommResiduatedLattice`, and canonical `ResiduatedLattice.IsIntegral` models), forgetful
translation, and strict separation for $\mathrm{FL}$, $\mathrm{FL}_e$, and $\mathrm{FL}_{ew}$. -/
theorem flEwSequent_cutElimination_subformula {α : Type u} [DecidableEq α] :
    (∀ Γ (A : OrderedFLFormula α),
      OrderedFLDerivable true Γ A ↔ OrderedFLDerivable false Γ A) ∧
    (∀ Γ (A : OrderedFLFormula α) (d : OrderedFLDeriv false Γ A),
      d.AllFormulasIn (orderedSeqSubformulas Γ A)) ∧
    (∀ Γ (A : OrderedFLFormula α),
      decideOrderedFL (orderedSeqWeight Γ A) Γ A = true ↔ OrderedFLDerivable true Γ A) ∧
    (∀ Γ (A : OrderedFLFormula α), OrderedFLDerivable true Γ A ↔
      ∀ (L : Type u) [PointedResiduatedLattice L] [BoundedOrder L] (v : α → L),
        orderedFLCtxEval v Γ ≤ orderedFLEval v A) ∧
    (∀ (bW : Bool) Γ (A : CommFLFormula α),
      CommFLDerivable bW true Γ A ↔ CommFLDerivable bW false Γ A) ∧
    (∀ (bW : Bool) Γ (A : CommFLFormula α) (d : CommFLDeriv bW false Γ A),
      d.AllFormulasIn (commSeqSubformulas Γ A)) ∧
    (∀ (bW : Bool) Γ (A : CommFLFormula α),
      decideCommFL (commSeqWeight Γ A) bW Γ A = true ↔ CommFLDerivable bW true Γ A) ∧
    (∀ Γ (A : CommFLFormula α), FLeDerivable Γ A ↔
      ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] (M : CommFLValuation α L),
        M.ctxEval Γ ≤ M.eval A) ∧
    (∀ Γ (A : CommFLFormula α), FLewDerivable Γ A ↔
      ∀ (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] (M : CommFLValuation α L),
        ResiduatedLattice.IsIntegral L → M.ctxEval Γ ≤ M.eval A) ∧
    (∀ (bW bCut : Bool) Γ (A : OrderedFLFormula α), OrderedFLDerivable bCut Γ A →
      CommFLDerivable bW bCut ((Γ.map orderedToCommFL : List _) : Multiset _)
        (orderedToCommFL A)) ∧
    (∀ a : α, FLewDerivable {.atom a} .one ∧ ¬ FLeDerivable {.atom a} .one) :=
  ⟨orderedFL_cutElimination, fun _ _ d ↦ orderedFL_subformulaProperty d,
   decideOrderedFL_iff_derivable,
   orderedFL_sound_and_complete_pointedResiduatedLattice,
   fun bW _ _ ↦ commFL_cutElimination bW _ _,
   fun _ _ _ d ↦ commFL_subformulaProperty d,
   decideCommFL_iff_derivable,
   fle_sound_and_complete_commResiduatedLattice,
   flew_sound_and_complete_residuatedIsIntegral,
   fun bW bCut _ _ h ↦ orderedFL_to_commFLDerivable bW bCut h,
   fle_strictly_weaker_than_flew⟩

end PaperLib.Logic.Substructural
