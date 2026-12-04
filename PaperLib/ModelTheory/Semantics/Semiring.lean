/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import PaperLib.ModelTheory.Semantics.SemiringSyntax

import Mathlib.Data.Fintype.Perm

/-!
# Semiring Semantics of First-Order Logic

Semiring interpretations, compositional evaluation, elementary equivalence, and core structural
theorems for first-order logic in negation normal form over relational vocabularies, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Semiring Interpretations and Semantics**: `FirstOrder.Language.SemiringInterpretation`,
   `IsModelDefining`, `toStructure`, `ofStructure`, `Iso`, `compRingHom`, `eval`,
   `FirstOrder.Language.NNFSentence.eval`, `ElemEquiv`, `ElemEquivUpTo`, `SentenceElemEquiv`,
   and `SentenceElemEquivUpTo`.
2. **Core General Theorems**: Isomorphism Lemma (`Iso.eval_eq`, `Iso.sentenceEval_eq`,
   `Iso.elemEquiv`, `Iso.elemEquivUpTo`), Fundamental Property (`eval_compRingHom`,
   `sentenceEval_compRingHom`, `elemEquiv_compRingHom`, `elemEquivUpTo_compRingHom`), Separating
   Homomorphism Reduction (`IsSeparatingPairs`, `IsDiagonalSeparating`,
   `eval_eq_of_isSeparatingPairs`, `eval_eq_of_isDiagonalSeparating`), and the Domain-Size Formula
   and Lemma (`exactCardFormula`, `eval_exactCardFormula`,
   `card_eq_of_eval_exactCardFormula_ne_zero`, `sentenceEval_exsOfFin_exactCardFormula`,
   `bijective_of_elemEquivUpTo`, `isEmpty_iff_of_sentenceElemEquivUpTo`,
   `card_eq_of_sentenceElemEquivUpTo`, `card_eq_of_sentenceElemEquiv`).

## Main definitions

* `FirstOrder.Language.SemiringInterpretation`: `K`-valued interpretation on instantiated
  relational literals `Literal L A`.
* `FirstOrder.Language.SemiringInterpretation.IsModelDefining`: condition that `π l = 0` iff
  `π l.negate ≠ 0` for every literal `l`.
* `FirstOrder.Language.SemiringInterpretation.toStructure`,
  `FirstOrder.Language.SemiringInterpretation.ofStructure`: bridge between classical `L`-structures
  and `{0, 1}`-valued semiring interpretations.
* `FirstOrder.Language.SemiringInterpretation.Iso`: carrier bijection preserving literal weights.
* `FirstOrder.Language.SemiringInterpretation.compRingHom`: pushforward of a semiring
  interpretation along a ring homomorphism `K →+* K'`.
* `FirstOrder.Language.SemiringInterpretation.eval`,
  `FirstOrder.Language.NNFSentence.eval`: compositional `K`-valued evaluation of NNF formulas and
  sentences over finite carriers.
* `FirstOrder.Language.SemiringInterpretation.ElemEquiv`,
  `FirstOrder.Language.SemiringInterpretation.ElemEquivUpTo`,
  `FirstOrder.Language.SemiringInterpretation.SentenceElemEquiv`,
  `FirstOrder.Language.SemiringInterpretation.SentenceElemEquivUpTo`: full and
  quantifier-rank-bounded elementary `K`-equivalence.
* `FirstOrder.Language.IsSeparatingPairs`, `FirstOrder.Language.IsDiagonalSeparating`:
  pair-separating and diagonally separating families of ring homomorphisms.
* `FirstOrder.Language.distinctClause`, `FirstOrder.Language.coverClause`,
  `FirstOrder.Language.exactCardFormula`: rank-`1` NNF formula detecting bijections `Fin n → B`.

## Main results

* `FirstOrder.Language.SemiringInterpretation.Iso.eval_eq`,
  `FirstOrder.Language.SemiringInterpretation.Iso.sentenceEval_eq`,
  `FirstOrder.Language.SemiringInterpretation.Iso.elemEquiv`,
  `FirstOrder.Language.SemiringInterpretation.Iso.elemEquivUpTo`: Isomorphism Lemma.
* `FirstOrder.Language.SemiringInterpretation.eval_compRingHom`,
  `FirstOrder.Language.SemiringInterpretation.sentenceEval_compRingHom`,
  `FirstOrder.Language.SemiringInterpretation.elemEquiv_compRingHom`,
  `FirstOrder.Language.SemiringInterpretation.elemEquivUpTo_compRingHom`: Fundamental Property
  (commutation of semiring evaluation with ring homomorphisms).
* `FirstOrder.Language.SemiringInterpretation.eval_eq_of_isSeparatingPairs`,
  `FirstOrder.Language.SemiringInterpretation.eval_eq_of_isDiagonalSeparating`: Separating
  Homomorphism Reduction.
* `FirstOrder.Language.SemiringInterpretation.eval_exactCardFormula`,
  `FirstOrder.Language.SemiringInterpretation.card_eq_of_eval_exactCardFormula_ne_zero`,
  `FirstOrder.Language.SemiringInterpretation.sentenceEval_exsOfFin_exactCardFormula`,
  `FirstOrder.Language.SemiringInterpretation.bijective_of_elemEquivUpTo`,
  `FirstOrder.Language.SemiringInterpretation.isEmpty_iff_of_sentenceElemEquivUpTo`,
  `FirstOrder.Language.SemiringInterpretation.card_eq_of_sentenceElemEquivUpTo`,
  `FirstOrder.Language.SemiringInterpretation.card_eq_of_sentenceElemEquiv`: Domain-Size Lemma.

## References

* E. Grädel and V. Tannen, *Provenance analysis for logic and games*, Moscow J. Combin. Number
  Theory **9** (2020), 203–228, `doi:10.2140/moscow.2020.9.203`, `arXiv:1907.08470`.
* E. Grädel and L. Mrkonjić, *Elementary equivalence versus isomorphism in semiring semantics*,
  2021, `doi:10.18154/rwth-2021-02138`, `arXiv:2102.05473`.
* H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, Springer, 1994,
  `doi:10.1007/978-1-4757-2355-7`.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`,
  `ISBN 978-0-521-30442-9`.

## Tags

model theory, semiring semantics, provenance semantics, elementary equivalence, domain-size lemma
-/

public section

namespace FirstOrder.Language

universe u v u' w w' w''

/-! ### 3. Semiring Interpretations, Model-Definingness, Isomorphism, and Semantics -/

section SemiringInterpretations

/-- A `K`-interpretation of `L` on `A` assigns a value in `K` to every instantiated literal. -/
abbrev SemiringInterpretation (L : Language.{u, v}) (A : Type w) (K : Type*) := Literal L A → K

namespace SemiringInterpretation

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}

/-- A semiring interpretation `π` is *model-defining* if `π l = 0 ↔ π l.negate ≠ 0` for all
literals `l`. -/
@[expose] def IsModelDefining {K : Type*} [Zero K] (π : SemiringInterpretation L A K) : Prop :=
  ∀ l : Literal L A, π l = 0 ↔ π l.negate ≠ 0

section

variable {K : Type*} [Zero K]

theorem isModelDefining_def (π : SemiringInterpretation L A K) :
    π.IsModelDefining ↔ ∀ l : Literal L A, π l = 0 ↔ π l.negate ≠ 0 := Iff.rfl

theorem IsModelDefining.ne_zero_iff {π : SemiringInterpretation L A K} (hπ : π.IsModelDefining)
    (l : Literal L A) : π l ≠ 0 ↔ π l.negate = 0 := by
  rw [hπ l.negate, Literal.negate_negate]

theorem IsModelDefining.not_both_ne_zero {π : SemiringInterpretation L A K}
    (hπ : π.IsModelDefining) (l : Literal L A) :
    ¬ (π l ≠ 0 ∧ π l.negate ≠ 0) := fun ⟨h1, h2⟩ ↦ h1 ((hπ l).2 h2)

theorem IsModelDefining.not_both_zero {π : SemiringInterpretation L A K} (hπ : π.IsModelDefining)
    (l : Literal L A) : ¬ (π l = 0 ∧ π l.negate = 0) := fun ⟨h1, h2⟩ ↦ ((hπ l).1 h1) h2

end

/-- Classical `L`-structure induced by `π`, interpreting `R(a)` by `π (.pos R a) ≠ 0`. -/
@[expose, instance_reducible]
def toStructure [L.IsRelational] {K : Type*} [Zero K]
    (π : SemiringInterpretation L A K) : L.Structure A where
  RelMap R a := π (.pos R a) ≠ 0

@[simp] theorem toStructure_relMap [L.IsRelational] {K : Type*} [Zero K]
    (π : SemiringInterpretation L A K) {n : ℕ} (R : L.Relations n) (a : Fin n → A) :
    @Structure.RelMap _ _ π.toStructure n R a ↔ π (.pos R a) ≠ 0 := Iff.rfl

/-- Negated relation interpretation in `π.toStructure` for a model-defining `π`. -/
theorem IsModelDefining.not_toStructure_relMap [L.IsRelational] {K : Type*} [Zero K]
    {π : SemiringInterpretation L A K} (hπ : π.IsModelDefining)
    {n : ℕ} (R : L.Relations n) (a : Fin n → A) :
    ¬ @Structure.RelMap _ _ π.toStructure n R a ↔ π (.neg R a) ≠ 0 := by
  rw [toStructure_relMap, not_not, ← Literal.negate_pos, hπ]

/-- Standard `{0, 1}`-valued semiring interpretation induced by an `L`-structure on `A`. -/
@[expose] noncomputable def ofStructure (L : Language.{u, v}) (K : Type*) [Zero K] [One K]
    (A : Type*) [L.Structure A] : SemiringInterpretation L A K
  | .pos R a => by classical exact if Structure.RelMap R a then 1 else 0
  | .neg R a => by classical exact if Structure.RelMap R a then 0 else 1

@[simp] theorem ofStructure_pos (L : Language.{u, v}) (K : Type*) [Zero K] [One K]
    (A : Type*) [L.Structure A] {n : ℕ} (R : L.Relations n) (a : Fin n → A) :
    ofStructure L K A (.pos R a) =
      by classical exact if Structure.RelMap R a then 1 else 0 := rfl

@[simp] theorem ofStructure_neg (L : Language.{u, v}) (K : Type*) [Zero K] [One K]
    (A : Type*) [L.Structure A] {n : ℕ} (R : L.Relations n) (a : Fin n → A) :
    ofStructure L K A (.neg R a) =
      by classical exact if Structure.RelMap R a then 0 else 1 := rfl

/-- The standard `{0, 1}`-interpretation `ofStructure` over a nontrivial semiring is
model-defining. -/
theorem isModelDefining_ofStructure (L : Language.{u, v})
    (K : Type*) [NonAssocSemiring K] [Nontrivial K] (A : Type*) [L.Structure A] :
    (ofStructure L K A).IsModelDefining := by
  intro l
  cases l with
  | pos R a => simp only [ofStructure_pos, Literal.negate_pos, ofStructure_neg]; split_ifs <;> simp
  | neg R a => simp only [ofStructure_neg, Literal.negate_neg, ofStructure_pos]; split_ifs <;> simp

@[simp] theorem toStructure_ofStructure (L : Language.{u, v}) [L.IsRelational]
    (K : Type*) [NonAssocSemiring K] [Nontrivial K] (A : Type*) [S : L.Structure A] :
    (ofStructure L K A).toStructure = S := by
  apply Structure.ext
  · funext n f; exact isEmptyElim f
  · funext n R a; apply propext
    simp only [toStructure_relMap, ofStructure_pos]; split_ifs with h <;> simp [h]

/-- An isomorphism between two `K`-interpretations `π₁` and `π₂` is a carrier bijection `A ≃ B`
preserving the semiring weight of every instantiated literal. -/
@[ext]
structure Iso {K : Type*} (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) where
  /-- Underlying bijection between carriers. -/
  toEquiv : A ≃ B
  /-- Preservation of semiring weights on all literals. -/
  map_literal : ∀ l : Literal L A, π₁ l = π₂ (l.map toEquiv)

instance {K : Type*} (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) :
    CoeFun (π₁.Iso π₂) (fun _ ↦ A → B) := ⟨fun e ↦ e.toEquiv⟩

section

variable {K : Type*} {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K}
  {π₃ : SemiringInterpretation L C K}

theorem Iso.ext_fun {e₁ e₂ : π₁.Iso π₂} (h : ∀ a, e₁ a = e₂ a) :
    e₁ = e₂ := Iso.ext (_root_.Equiv.ext fun a ↦ h a)

/-- Identity isomorphism on a semiring interpretation. -/
@[expose, refl] def Iso.refl (π : SemiringInterpretation L A K) : π.Iso π where
  toEquiv := _root_.Equiv.refl A; map_literal l := by simp

@[simp] theorem Iso.refl_apply (π : SemiringInterpretation L A K) (a : A) :
    Iso.refl π a = a := rfl

/-- Inverse of an isomorphism of semiring interpretations. -/
@[expose, symm] def Iso.symm (e : π₁.Iso π₂) : π₂.Iso π₁ where
  toEquiv := e.toEquiv.symm
  map_literal l := by rw [e.map_literal (l.map e.toEquiv.symm), ← Literal.map_comp]; simp

@[simp] theorem Iso.symm_apply (e : π₁.Iso π₂) (b : B) : e.symm b = e.toEquiv.symm b := rfl

@[simp] theorem Iso.symm_symm (e : π₁.Iso π₂) : e.symm.symm = e := Iso.ext e.toEquiv.symm_symm

theorem Iso.apply_symm_apply (e : π₁.Iso π₂) (b : B) :
    e (e.symm b) = b := e.toEquiv.apply_symm_apply b

theorem Iso.symm_apply_apply (e : π₁.Iso π₂) (a : A) :
    e.symm (e a) = a := e.toEquiv.symm_apply_apply a

/-- Composition of two isomorphisms of semiring interpretations. -/
@[expose, trans] def Iso.trans (e₁ : π₁.Iso π₂) (e₂ : π₂.Iso π₃) : π₁.Iso π₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_literal l := by
    rw [e₁.map_literal l, e₂.map_literal (l.map e₁.toEquiv), ← Literal.map_comp]; rfl

@[simp] theorem Iso.trans_apply (e₁ : π₁.Iso π₂) (e₂ : π₂.Iso π₃) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Isomorphic semiring interpretations are simultaneously model-defining. -/
theorem Iso.isModelDefining_iff [Zero K] (e : π₁.Iso π₂) :
    π₁.IsModelDefining ↔ π₂.IsModelDefining := by
  constructor
  · intro h l; rw [e.symm.map_literal l, e.symm.map_literal l.negate, Literal.map_negate]
    exact h (l.map e.toEquiv.symm)
  · intro h l; rw [e.map_literal l, e.map_literal l.negate, Literal.map_negate]
    exact h (l.map e.toEquiv)

/-- An isomorphism of semiring interpretations induces an `L`-structure isomorphism between
their induced classical structures. -/
@[expose] def Iso.toStructureEquiv [L.IsRelational] [Zero K] (e : π₁.Iso π₂) :
    @Language.Equiv L A B π₁.toStructure π₂.toStructure :=
  let := π₁.toStructure; let := π₂.toStructure
  { toEquiv := e.toEquiv
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun R x ↦ by
      change π₂ (.pos R (e.toEquiv ∘ x)) ≠ 0 ↔ π₁ (.pos R x) ≠ 0
      rw [← Literal.map_pos e.toEquiv R x, ← e.map_literal (.pos R x)] }

end

/-- Pushforward of a `K`-interpretation `π` along a ring homomorphism `h : K →+* K'`. -/
@[expose] def compRingHom {K K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (h : K →+* K') (π : SemiringInterpretation L A K) : SemiringInterpretation L A K' :=
  fun l ↦ h (π l)

section

variable {K K' K'' : Type*} [NonAssocSemiring K] [NonAssocSemiring K'] [NonAssocSemiring K'']

theorem compRingHom_def (h : K →+* K') (π : SemiringInterpretation L A K) :
    π.compRingHom h = fun l ↦ h (π l) := rfl

@[simp] theorem compRingHom_apply (h : K →+* K') (π : SemiringInterpretation L A K)
    (l : Literal L A) : π.compRingHom h l = h (π l) := rfl

@[simp] theorem compRingHom_id (π : SemiringInterpretation L A K) :
    π.compRingHom (RingHom.id K) = π := rfl

@[simp] theorem compRingHom_comp (g : K' →+* K'') (h : K →+* K')
    (π : SemiringInterpretation L A K) :
    π.compRingHom (g.comp h) = (π.compRingHom h).compRingHom g := rfl

/-- Pushforward along a ring homomorphism with trivial kernel preserves model-definingness. -/
theorem IsModelDefining.compRingHom {h : K →+* K'} (hh : ∀ x : K, h x = 0 → x = 0)
    {π : SemiringInterpretation L A K} (hπ : π.IsModelDefining) :
    (π.compRingHom h).IsModelDefining := by
  intro l
  have hzero : ∀ x : K, h x = 0 ↔ x = 0 := fun x ↦ ⟨hh x, fun hx ↦ by simp [hx]⟩
  simp only [compRingHom_apply, hzero, ne_eq]
  exact hπ l

end

/-! #### Semiring Evaluation of NNF Formulas and Sentences -/

/-- Recursive evaluation of an `NNFFormula L α n` in `π` over a finite carrier `A` and
commutative semiring `K`. -/
@[expose] noncomputable def eval [L.IsRelational] [Fintype A] {K : Type*} [CommSemiring K]
    (π : SemiringInterpretation L A K) {α : Type w''} :
    ∀ {n : ℕ}, NNFFormula L α n → (α → A) → (Fin n → A) → K
  | _, .top, _, _ => 1
  | _, .bot, _, _ => 0
  | _, .equal t₁ t₂, v, xs => by
    classical exact if t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs) then 1 else 0
  | _, .notEqual t₁ t₂, v, xs => by
    classical exact if t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs) then 0 else 1
  | _, .rel R ts, v, xs => π (Literal.pos R (fun i ↦ (ts i).evalRel (Sum.elim v xs)))
  | _, .negRel R ts, v, xs => π (Literal.neg R (fun i ↦ (ts i).evalRel (Sum.elim v xs)))
  | _, .and φ ψ, v, xs => eval π φ v xs * eval π ψ v xs
  | _, .or φ ψ, v, xs => eval π φ v xs + eval π ψ v xs
  | _, .all φ, v, xs => ∏ a : A, eval π φ v (Fin.snoc xs a)
  | _, .ex φ, v, xs => ∑ a : A, eval π φ v (Fin.snoc xs a)

private theorem sum_elim_closeShiftMap {α A : Type*} {n m : ℕ} (v₀ : α → A) (v : Fin (n + 1) → A)
    (xs : Fin m → A) (xs' : Fin (m + 1) → A)
    (h0 : xs' 0 = v (Fin.last n)) (hsucc : ∀ j : Fin m, xs' j.succ = xs j) :
    Sum.elim (Sum.elim v₀ (v ∘ Fin.castSucc)) xs' ∘ NNFFormula.closeShiftMap α n m =
      Sum.elim (Sum.elim v₀ v) xs := by
  ext x; rcases x with (a | k) | j
  · rfl
  · induction k using Fin.lastCases with | last => simp [h0] | cast _ => simp
  · simp [hsucc j]

private theorem sum_elim_comp_map {α β A : Type*} {n : ℕ} (f : α → β) (v : β → A) (xs : Fin n → A) :
    Sum.elim v xs ∘ Sum.map f id = Sum.elim (v ∘ f) xs := by ext x; cases x <;> rfl

private abbrev finCongr {A : Type*} {a b : ℕ} (h : a = b) : (Fin a → A) ≃ (Fin b → A) where
  toFun x j := x (j.cast h.symm)
  invFun x i := x (i.cast h)
  left_inv _ := rfl
  right_inv _ := rfl

section EvalSimp

variable [L.IsRelational] [Fintype A] {K : Type*} [CommSemiring K]
variable (π : SemiringInterpretation L A K) {α : Type w''} {n : ℕ}

@[simp] theorem eval_top (v : α → A) (xs : Fin n → A) :
    eval π (.top : NNFFormula L α n) v xs = 1 := rfl

@[simp] theorem eval_bot (v : α → A) (xs : Fin n → A) :
    eval π (.bot : NNFFormula L α n) v xs = 0 := rfl

@[simp] theorem eval_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    eval π (.equal t₁ t₂) v xs =
      by classical exact if t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs) then 1 else 0 :=
  rfl

@[simp] theorem eval_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    eval π (.notEqual t₁ t₂) v xs =
      by classical exact if t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs) then 0 else 1 :=
  rfl

@[simp] theorem eval_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (v : α → A) (xs : Fin n → A) : eval π (.rel R ts) v xs =
      π (Literal.pos R (fun i ↦ (ts i).evalRel (Sum.elim v xs))) := rfl

@[simp] theorem eval_negRel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (v : α → A) (xs : Fin n → A) : eval π (.negRel R ts) v xs =
      π (Literal.neg R (fun i ↦ (ts i).evalRel (Sum.elim v xs))) := rfl

@[simp] theorem eval_and (φ ψ : NNFFormula L α n) (v : α → A) (xs : Fin n → A) :
    eval π (.and φ ψ) v xs = eval π φ v xs * eval π ψ v xs := rfl

@[simp] theorem eval_or (φ ψ : NNFFormula L α n) (v : α → A) (xs : Fin n → A) :
    eval π (.or φ ψ) v xs = eval π φ v xs + eval π ψ v xs := rfl

@[simp] theorem eval_all (φ : NNFFormula L α (n + 1)) (v : α → A) (xs : Fin n → A) :
    eval π (.all φ) v xs = ∏ a : A, eval π φ v (Fin.snoc xs a) := rfl

@[simp] theorem eval_ex (φ : NNFFormula L α (n + 1)) (v : α → A) (xs : Fin n → A) :
    eval π (.ex φ) v xs = ∑ a : A, eval π φ v (Fin.snoc xs a) := rfl

section

variable {t₁ t₂ : L.Term (α ⊕ Fin n)} {v : α → A} {xs : Fin n → A}

theorem eval_equal_of_eq (h : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)) :
    eval π (.equal t₁ t₂) v xs = 1 := by simp [eval_equal, h]

theorem eval_equal_of_ne (h : t₁.evalRel (Sum.elim v xs) ≠ t₂.evalRel (Sum.elim v xs)) :
    eval π (.equal t₁ t₂) v xs = 0 := by simp [eval_equal, h]

theorem eval_notEqual_of_eq (h : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)) :
    eval π (.notEqual t₁ t₂) v xs = 0 := by simp [eval_notEqual, h]

theorem eval_notEqual_of_ne (h : t₁.evalRel (Sum.elim v xs) ≠ t₂.evalRel (Sum.elim v xs)) :
    eval π (.notEqual t₁ t₂) v xs = 1 := by simp [eval_notEqual, h]

end

private theorem eval_equal_congr {β : Type*} {m : ℕ} {t₁ t₂ : L.Term (α ⊕ Fin n)}
    {s₁ s₂ : L.Term (β ⊕ Fin m)} {v₁ : α → A} {xs₁ : Fin n → A} {v₂ : β → A} {xs₂ : Fin m → A}
    (h1 : t₁.evalRel (Sum.elim v₁ xs₁) = s₁.evalRel (Sum.elim v₂ xs₂))
    (h2 : t₂.evalRel (Sum.elim v₁ xs₁) = s₂.evalRel (Sum.elim v₂ xs₂)) :
    eval π (.equal t₁ t₂) v₁ xs₁ = eval π (.equal s₁ s₂) v₂ xs₂ := by
  by_cases h : t₁.evalRel (Sum.elim v₁ xs₁) = t₂.evalRel (Sum.elim v₁ xs₁)
  · rw [eval_equal_of_eq π h, eval_equal_of_eq π (by rw [← h1, ← h2, h])]
  · rw [eval_equal_of_ne π h, eval_equal_of_ne π (by rw [← h1, ← h2]; exact h)]

private theorem eval_notEqual_congr {β : Type*} {m : ℕ} {t₁ t₂ : L.Term (α ⊕ Fin n)}
    {s₁ s₂ : L.Term (β ⊕ Fin m)} {v₁ : α → A} {xs₁ : Fin n → A} {v₂ : β → A} {xs₂ : Fin m → A}
    (h1 : t₁.evalRel (Sum.elim v₁ xs₁) = s₁.evalRel (Sum.elim v₂ xs₂))
    (h2 : t₂.evalRel (Sum.elim v₁ xs₁) = s₂.evalRel (Sum.elim v₂ xs₂)) :
    eval π (.notEqual t₁ t₂) v₁ xs₁ = eval π (.notEqual s₁ s₂) v₂ xs₂ := by
  by_cases h : t₁.evalRel (Sum.elim v₁ xs₁) = t₂.evalRel (Sum.elim v₁ xs₁)
  · rw [eval_notEqual_of_eq π h, eval_notEqual_of_eq π (by rw [← h1, ← h2, h])]
  · rw [eval_notEqual_of_ne π h, eval_notEqual_of_ne π (by rw [← h1, ← h2]; exact h)]

@[simp] theorem eval_relabel {β : Type*} (f : α → β) :
    ∀ {n : ℕ} (φ : NNFFormula L α n) (v : β → A) (xs : Fin n → A),
      eval π (φ.relabel f) v xs = eval π φ (v ∘ f) xs
  | _, .top, _, _ => rfl
  | _, .bot, _, _ => rfl
  | _, .equal _ _, _, _ =>
    eval_equal_congr π (by simp [sum_elim_comp_map]) (by simp [sum_elim_comp_map])
  | _, .notEqual _ _, _, _ =>
    eval_notEqual_congr π (by simp [sum_elim_comp_map]) (by simp [sum_elim_comp_map])
  | _, .rel _ _, _, _ => by simp [Term.evalRel_relabel, sum_elim_comp_map]
  | _, .negRel _ _, _, _ => by simp [Term.evalRel_relabel, sum_elim_comp_map]
  | _, .and φ ψ, v, xs => by rw [NNFFormula.relabel_and, eval_and, eval_and,
      eval_relabel f φ v xs, eval_relabel f ψ v xs]
  | _, .or φ ψ, v, xs => by rw [NNFFormula.relabel_or, eval_or, eval_or,
      eval_relabel f φ v xs, eval_relabel f ψ v xs]
  | _, .all φ, v, xs => Finset.prod_congr rfl fun a _ ↦ eval_relabel f φ v (Fin.snoc xs a)
  | _, .ex φ, v, xs => Finset.sum_congr rfl fun a _ ↦ eval_relabel f φ v (Fin.snoc xs a)

@[simp] theorem eval_conjList (φs : List (NNFFormula L α n)) (v : α → A) (xs : Fin n → A) :
    eval π (NNFFormula.conjList φs) v xs = (φs.map fun φ ↦ eval π φ v xs).prod := by
  induction φs with | nil => rfl | cons _ _ ih => rw [NNFFormula.conjList_cons, eval_and, ih]; rfl

@[simp] theorem eval_disjList (φs : List (NNFFormula L α n)) (v : α → A) (xs : Fin n → A) :
    eval π (NNFFormula.disjList φs) v xs = (φs.map fun φ ↦ eval π φ v xs).sum := by
  induction φs with | nil => rfl | cons _ _ ih => rw [NNFFormula.disjList_cons, eval_or, ih]; rfl

@[simp] theorem eval_powAnd (θ : NNFFormula L α n) (e : ℕ) (v : α → A) (xs : Fin n → A) :
    eval π (NNFFormula.powAnd θ e) v xs = (eval π θ v xs) ^ e := by
  induction e with | zero => simp | succ _ ih => rw [NNFFormula.powAnd_succ, eval_and, ih, pow_succ]

@[simp] theorem eval_nsmulOr (e : ℕ) (θ : NNFFormula L α n) (v : α → A) (xs : Fin n → A) :
    eval π (NNFFormula.nsmulOr e θ) v xs = (e : K) * eval π θ v xs := by
  induction e with
  | zero => simp [eval_bot]
  | succ _ ih => rw [NNFFormula.nsmulOr_succ, eval_or, ih, Nat.cast_succ, add_mul, one_mul]

private theorem eval_closeShift {n : ℕ} :
    ∀ {m : ℕ} (φ : NNFFormula L (α ⊕ Fin (n + 1)) m) (v₀ : α → A)
      (v : Fin (n + 1) → A) (xs : Fin m → A) (xs' : Fin (m + 1) → A),
      xs' 0 = v (Fin.last n) → (∀ j : Fin m, xs' j.succ = xs j) →
      eval π φ.closeShift (Sum.elim v₀ (v ∘ Fin.castSucc)) xs' =
        eval π φ (Sum.elim v₀ v) xs
  | _, .top, _, _, _, _, _, _ => rfl
  | _, .bot, _, _, _, _, _, _ => rfl
  | _, .equal _ _, v₀, v, xs, xs', h0, hsucc =>
    eval_equal_congr π (by simp [sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc])
      (by simp [sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc])
  | _, .notEqual _ _, v₀, v, xs, xs', h0, hsucc =>
    eval_notEqual_congr π (by simp [sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc])
      (by simp [sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc])
  | _, .rel _ _, v₀, v, xs, xs', h0, hsucc => by
    simp [Term.evalRel_relabel, sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc]
  | _, .negRel _ _, v₀, v, xs, xs', h0, hsucc => by
    simp [Term.evalRel_relabel, sum_elim_closeShiftMap v₀ v xs xs' h0 hsucc]
  | _, .and φ ψ, v₀, v, xs, xs', h0, hsucc => by
    rw [NNFFormula.closeShift_and, eval_and, eval_and,
      eval_closeShift φ v₀ v xs xs' h0 hsucc, eval_closeShift ψ v₀ v xs xs' h0 hsucc]
  | _, .or φ ψ, v₀, v, xs, xs', h0, hsucc => by
    rw [NNFFormula.closeShift_or, eval_or, eval_or,
      eval_closeShift φ v₀ v xs xs' h0 hsucc, eval_closeShift ψ v₀ v xs xs' h0 hsucc]
  | _, .all φ, v₀, v, xs, xs', h0, hsucc => by
    refine Finset.prod_congr rfl fun a _ ↦ eval_closeShift φ v₀ v (Fin.snoc xs a) (Fin.snoc xs' a)
      (by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]) (fun j ↦ ?_)
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    | cast k => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hsucc k]
  | _, .ex φ, v₀, v, xs, xs', h0, hsucc => by
    refine Finset.sum_congr rfl fun a _ ↦ eval_closeShift φ v₀ v (Fin.snoc xs a) (Fin.snoc xs' a)
      (by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]) (fun j ↦ ?_)
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    | cast k => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hsucc k]

private theorem eval_exsBound : ∀ {m : ℕ} (φ : NNFFormula L α m) (v : α → A),
    eval π (NNFFormula.exsBound φ) v Fin.elim0 = ∑ xs : Fin m → A, eval π φ v xs
  | 0, φ, v => by
    have huniv : (Finset.univ : Finset (Fin 0 → A)) = {Fin.elim0} := by
      ext xs; simp [Subsingleton.elim xs Fin.elim0, Subsingleton.elim Fin.elim0 default]
    rw [NNFFormula.exsBound_zero, huniv, Finset.sum_singleton]
  | m + 1, φ, v => by
    rw [NNFFormula.exsBound_succ, eval_exsBound φ.ex v, ← Fintype.sum_equiv (Fin.snocEquiv _)
      (fun p : A × (Fin m → A) ↦ eval π φ v (Fin.snoc p.2 p.1)) _ fun _ ↦ rfl,
      Fintype.sum_prod_type, Finset.sum_comm]; rfl

private theorem eval_allsBound : ∀ {m : ℕ} (φ : NNFFormula L α m) (v : α → A),
    eval π (NNFFormula.allsBound φ) v Fin.elim0 = ∏ xs : Fin m → A, eval π φ v xs
  | 0, φ, v => by
    have huniv : (Finset.univ : Finset (Fin 0 → A)) = {Fin.elim0} := by
      ext xs; simp [Subsingleton.elim xs Fin.elim0, Subsingleton.elim Fin.elim0 default]
    rw [NNFFormula.allsBound_zero, huniv, Finset.prod_singleton]
  | m + 1, φ, v => by
    rw [NNFFormula.allsBound_succ, eval_allsBound φ.all v, ← Fintype.prod_equiv (Fin.snocEquiv _)
      (fun p : A × (Fin m → A) ↦ eval π φ v (Fin.snoc p.2 p.1)) _ fun _ ↦ rfl,
      Fintype.prod_prod_type, Finset.prod_comm]; rfl

private theorem eval_exsAux : ∀ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) m),
    eval π (NNFFormula.exsAux φ) Empty.elim Fin.elim0 = ∑ x : Fin (n + m) → A,
      eval π φ (Sum.elim Empty.elim (fun i ↦ x (Fin.castAdd m i))) (fun j ↦ x (Fin.natAdd n j))
  | 0, m, φ => by
    rw [NNFFormula.exsAux_zero, eval_exsBound]
    refine (Fintype.sum_equiv (finCongr (Nat.zero_add m)) _ _ fun x ↦ ?_).symm
    simp only [eval_relabel]; congr 1
    · ext y; rcases y with e | i; { exact Empty.elim e }; { exact Fin.elim0 i }
    · ext j; exact congrArg x (Fin.ext (by dsimp; omega))
  | n + 1, m, φ => by
    rw [NNFFormula.exsAux_succ, eval_exsAux φ.closeShift]
    refine (Fintype.sum_equiv (finCongr (by omega : n + 1 + m = n + (m + 1))) _ _ fun x ↦ ?_).symm
    exact (eval_closeShift π φ Empty.elim (fun k ↦ x (Fin.castAdd m k))
      (fun j ↦ x (Fin.natAdd (n + 1) j)) (fun j ↦ x ((Fin.natAdd n j).cast (by omega)))
      (congrArg x (Fin.ext (by dsimp))) fun j ↦ congrArg x (Fin.ext (by dsimp; omega))).symm

private theorem eval_allsAux : ∀ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) m),
    eval π (NNFFormula.allsAux φ) Empty.elim Fin.elim0 = ∏ x : Fin (n + m) → A,
      eval π φ (Sum.elim Empty.elim (fun i ↦ x (Fin.castAdd m i))) (fun j ↦ x (Fin.natAdd n j))
  | 0, m, φ => by
    rw [NNFFormula.allsAux_zero, eval_allsBound]
    refine (Fintype.prod_equiv (finCongr (Nat.zero_add m)) _ _ fun x ↦ ?_).symm
    simp only [eval_relabel]; congr 1
    · ext y; rcases y with e | i; { exact Empty.elim e }; { exact Fin.elim0 i }
    · ext j; exact congrArg x (Fin.ext (by dsimp; omega))
  | n + 1, m, φ => by
    rw [NNFFormula.allsAux_succ, eval_allsAux φ.closeShift]
    refine (Fintype.prod_equiv (finCongr (by omega : n + 1 + m = n + (m + 1))) _ _ fun x ↦ ?_).symm
    exact (eval_closeShift π φ Empty.elim (fun k ↦ x (Fin.castAdd m k))
      (fun j ↦ x (Fin.natAdd (n + 1) j)) (fun j ↦ x ((Fin.natAdd n j).cast (by omega)))
      (congrArg x (Fin.ext (by dsimp))) fun j ↦ congrArg x (Fin.ext (by dsimp; omega))).symm

@[simp] theorem eval_exsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    eval π φ.exsOfFin Empty.elim Fin.elim0 = ∑ x : Fin n → A, eval π φ x Fin.elim0 := by
  rw [NNFFormula.exsOfFin_def, NNFFormula.exs_def, eval_exsAux]
  refine Fintype.sum_equiv (finCongr (Nat.add_zero n)) _ _ fun x ↦ ?_
  simp only [eval_relabel]; congr 1; ext i; exact Fin.elim0 i

@[simp] theorem eval_allsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    eval π φ.allsOfFin Empty.elim Fin.elim0 = ∏ x : Fin n → A, eval π φ x Fin.elim0 := by
  rw [NNFFormula.allsOfFin_def, NNFFormula.alls_def, eval_allsAux]
  refine Fintype.prod_equiv (finCongr (Nat.add_zero n)) _ _ fun x ↦ ?_
  simp only [eval_relabel]; congr 1; ext i; exact Fin.elim0 i

end EvalSimp

end SemiringInterpretation

section SentenceEval

variable {L : Language.{u, v}} [L.IsRelational] {A : Type w} [Fintype A]
variable {K : Type*} [CommSemiring K]

/-- Evaluation of a closed `NNFSentence` in a semiring interpretation `π`. -/
@[expose] noncomputable def NNFSentence.eval (π : SemiringInterpretation L A K)
    (φ : NNFSentence L) : K :=
  SemiringInterpretation.eval π φ Empty.elim Fin.elim0

theorem NNFSentence.eval_def (π : SemiringInterpretation L A K) (φ : NNFSentence L) :
    FirstOrder.Language.NNFSentence.eval π φ =
      SemiringInterpretation.eval π φ Empty.elim Fin.elim0 := rfl

@[simp] theorem NNFSentence.eval_exsOfFin (π : SemiringInterpretation L A K)
    {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    FirstOrder.Language.NNFSentence.eval π φ.exsOfFin =
      ∑ x : Fin n → A, SemiringInterpretation.eval π φ x Fin.elim0 :=
  SemiringInterpretation.eval_exsOfFin π φ

@[simp] theorem NNFSentence.eval_allsOfFin (π : SemiringInterpretation L A K)
    {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    FirstOrder.Language.NNFSentence.eval π φ.allsOfFin =
      ∏ x : Fin n → A, SemiringInterpretation.eval π φ x Fin.elim0 :=
  SemiringInterpretation.eval_allsOfFin π φ

end SentenceEval

namespace SemiringInterpretation

/-! #### Elementary Equivalence and Rank-Bounded Equivalence -/

section ElemEquiv

variable {L : Language.{u, v}} [L.IsRelational]
variable {A : Type w} {B : Type w'} {C : Type w''} [Fintype A] [Fintype B] [Fintype C]
variable {K : Type*} [CommSemiring K]

/-- Elementary `K`-equivalence of `n`-tuples `a : Fin n → A` and `b : Fin n → B`. -/
@[expose] def ElemEquiv (π₁ : SemiringInterpretation L A K) (π₂ : SemiringInterpretation L B K)
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L (Fin n) 0, eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0

/-- Quantifier-rank-`m` elementary `K`-equivalence of `n`-tuples `a` and `b`. -/
@[expose] def ElemEquivUpTo (m : ℕ) (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : NNFFormula L (Fin n) 0, φ.quantifierRank ≤ m →
    eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0

/-- Sentence-level elementary `K`-equivalence of semiring interpretations `π₁` and `π₂`. -/
@[expose] def SentenceElemEquiv (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) : Prop := ∀ φ : NNFSentence L,
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ

/-- Sentence-level quantifier-rank-`m` elementary `K`-equivalence of `π₁` and `π₂`. -/
@[expose] def SentenceElemEquivUpTo (m : ℕ) (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) : Prop := ∀ φ : NNFSentence L, φ.quantifierRank ≤ m →
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ

section

variable (m : ℕ) (π₁ : SemiringInterpretation L A K) (π₂ : SemiringInterpretation L B K)
  {n : ℕ} (a : Fin n → A) (b : Fin n → B)

theorem elemEquiv_def : ElemEquiv π₁ π₂ a b =
    ∀ φ : NNFFormula L (Fin n) 0, eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0 := rfl

@[simp] theorem elemEquiv_iff : ElemEquiv π₁ π₂ a b ↔
    ∀ φ : NNFFormula L (Fin n) 0, eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0 := Iff.rfl

theorem elemEquivUpTo_def : ElemEquivUpTo m π₁ π₂ a b = ∀ φ : NNFFormula L (Fin n) 0,
    φ.quantifierRank ≤ m → eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0 := rfl

@[simp] theorem elemEquivUpTo_iff : ElemEquivUpTo m π₁ π₂ a b ↔ ∀ φ : NNFFormula L (Fin n) 0,
    φ.quantifierRank ≤ m → eval π₁ φ a Fin.elim0 = eval π₂ φ b Fin.elim0 := Iff.rfl

theorem sentenceElemEquiv_def : SentenceElemEquiv π₁ π₂ = ∀ φ : NNFSentence L,
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ := rfl

@[simp] theorem sentenceElemEquiv_iff : SentenceElemEquiv π₁ π₂ ↔ ∀ φ : NNFSentence L,
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ := Iff.rfl

theorem sentenceElemEquivUpTo_def : SentenceElemEquivUpTo m π₁ π₂ =
    ∀ φ : NNFSentence L, φ.quantifierRank ≤ m →
      FirstOrder.Language.NNFSentence.eval π₁ φ =
        FirstOrder.Language.NNFSentence.eval π₂ φ := rfl

@[simp] theorem sentenceElemEquivUpTo_iff : SentenceElemEquivUpTo m π₁ π₂ ↔
    ∀ φ : NNFSentence L, φ.quantifierRank ≤ m →
      FirstOrder.Language.NNFSentence.eval π₁ φ =
        FirstOrder.Language.NNFSentence.eval π₂ φ := Iff.rfl

end

section

variable {m m₁ m₂ : ℕ} {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K}
  {π₃ : SemiringInterpretation L C K} {n : ℕ} {a : Fin n → A} {b : Fin n → B} {c : Fin n → C}

theorem ElemEquiv.refl (π : SemiringInterpretation L A K) (a : Fin n → A) :
    ElemEquiv π π a a := fun _ ↦ rfl

theorem ElemEquiv.symm (h : ElemEquiv π₁ π₂ a b) : ElemEquiv π₂ π₁ b a := fun φ ↦ (h φ).symm

theorem ElemEquiv.trans (hab : ElemEquiv π₁ π₂ a b) (hbc : ElemEquiv π₂ π₃ b c) :
    ElemEquiv π₁ π₃ a c := fun φ ↦ (hab φ).trans (hbc φ)

theorem ElemEquiv.elemEquivUpTo (h : ElemEquiv π₁ π₂ a b) (m : ℕ) :
    ElemEquivUpTo m π₁ π₂ a b := fun φ _ ↦ h φ

theorem ElemEquivUpTo.refl (m : ℕ) (π : SemiringInterpretation L A K) (a : Fin n → A) :
    ElemEquivUpTo m π π a a := fun _ _ ↦ rfl

theorem ElemEquivUpTo.symm (h : ElemEquivUpTo m π₁ π₂ a b) :
    ElemEquivUpTo m π₂ π₁ b a := fun φ hφ ↦ (h φ hφ).symm

theorem ElemEquivUpTo.trans (hab : ElemEquivUpTo m π₁ π₂ a b) (hbc : ElemEquivUpTo m π₂ π₃ b c) :
    ElemEquivUpTo m π₁ π₃ a c := fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

theorem ElemEquivUpTo.mono (h : ElemEquivUpTo m₂ π₁ π₂ a b) (hm : m₁ ≤ m₂) :
    ElemEquivUpTo m₁ π₁ π₂ a b := fun φ hφ ↦ h φ (hφ.trans hm)

theorem SentenceElemEquiv.refl (π : SemiringInterpretation L A K) :
    SentenceElemEquiv π π := fun _ ↦ rfl

theorem SentenceElemEquiv.symm (h : SentenceElemEquiv π₁ π₂) :
    SentenceElemEquiv π₂ π₁ := fun φ ↦ (h φ).symm

theorem SentenceElemEquiv.trans (hab : SentenceElemEquiv π₁ π₂) (hbc : SentenceElemEquiv π₂ π₃) :
    SentenceElemEquiv π₁ π₃ := fun φ ↦ (hab φ).trans (hbc φ)

theorem SentenceElemEquiv.sentenceElemEquivUpTo (h : SentenceElemEquiv π₁ π₂) (m : ℕ) :
    SentenceElemEquivUpTo m π₁ π₂ := fun φ _ ↦ h φ

theorem SentenceElemEquivUpTo.refl (m : ℕ) (π : SemiringInterpretation L A K) :
    SentenceElemEquivUpTo m π π := fun _ _ ↦ rfl

theorem SentenceElemEquivUpTo.symm (h : SentenceElemEquivUpTo m π₁ π₂) :
    SentenceElemEquivUpTo m π₂ π₁ := fun φ hφ ↦ (h φ hφ).symm

theorem SentenceElemEquivUpTo.trans (hab : SentenceElemEquivUpTo m π₁ π₂)
    (hbc : SentenceElemEquivUpTo m π₂ π₃) :
    SentenceElemEquivUpTo m π₁ π₃ := fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

theorem SentenceElemEquivUpTo.mono (h : SentenceElemEquivUpTo m₂ π₁ π₂) (hm : m₁ ≤ m₂) :
    SentenceElemEquivUpTo m₁ π₁ π₂ := fun φ hφ ↦ h φ (hφ.trans hm)

end

section

variable (π₁ : SemiringInterpretation L A K) (π₂ : SemiringInterpretation L B K)

/-- Full tuple elementary `K`-equivalence is the intersection of all finite-rank equivalences. -/
theorem forall_elemEquivUpTo_iff_elemEquiv {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (∀ m, ElemEquivUpTo m π₁ π₂ a b) ↔ ElemEquiv π₁ π₂ a b :=
  ⟨fun h ↦ by intro φ; exact h φ.quantifierRank φ le_rfl, fun h m ↦ h.elemEquivUpTo m⟩

/-- Full sentence elementary `K`-equivalence is the intersection of all finite-rank sentence
equivalences. -/
theorem forall_sentenceElemEquivUpTo_iff_sentenceElemEquiv :
    (∀ m, SentenceElemEquivUpTo m π₁ π₂) ↔ SentenceElemEquiv π₁ π₂ :=
  ⟨fun h ↦ by intro φ; exact h φ.quantifierRank φ le_rfl, fun h m ↦ h.sentenceElemEquivUpTo m⟩

/-- Quantifier-rank-`m` elementary `K`-equivalence on `0`-tuples agrees with sentence-level
rank-`m` equivalence. -/
theorem elemEquivUpTo_elim0_iff_sentenceElemEquivUpTo (m : ℕ) :
    ElemEquivUpTo m π₁ π₂ Fin.elim0 Fin.elim0 ↔ SentenceElemEquivUpTo m π₁ π₂ := by
  constructor
  · intro h φ hφ; have h1 := h (φ.relabel Empty.elim) (by simpa using hφ)
    simpa [NNFSentence.eval_def, Subsingleton.elim (Fin.elim0 ∘ Empty.elim) Empty.elim] using h1
  · intro h φ hφ; have h1 := h (φ.relabel Fin.elim0) (by simpa using hφ)
    simpa [NNFSentence.eval_def, Subsingleton.elim (Empty.elim ∘ Fin.elim0) Fin.elim0] using h1

/-- Full elementary `K`-equivalence on `0`-tuples agrees with sentence-level equivalence. -/
theorem elemEquiv_elim0_iff_sentenceElemEquiv :
    ElemEquiv π₁ π₂ Fin.elim0 Fin.elim0 ↔ SentenceElemEquiv π₁ π₂ := by
  rw [← forall_elemEquivUpTo_iff_elemEquiv, ← forall_sentenceElemEquivUpTo_iff_sentenceElemEquiv]
  exact forall_congr' fun m ↦ elemEquivUpTo_elim0_iff_sentenceElemEquivUpTo π₁ π₂ m

end

end ElemEquiv

end SemiringInterpretation

end SemiringInterpretations

/-! ### 4. Core General Theorems -/

section CoreTheorems

private theorem evalRel_comp_elim {L : Language.{u, v}} [L.IsRelational] {A B α : Type*} {n : ℕ}
    (e : A ≃ B) (v : α → A) (xs : Fin n → A) (t : L.Term (α ⊕ Fin n)) :
    t.evalRel (Sum.elim (e ∘ v) (e ∘ xs)) = e (t.evalRel (Sum.elim v xs)) := by
  rw [← Sum.comp_elim, Term.evalRel_comp]

namespace SemiringInterpretation

section IsomorphismAndFundamental

variable {L : Language.{u, v}} [L.IsRelational]
variable {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
variable {K : Type*} {K' : Type*} [CommSemiring K] [CommSemiring K']

/-- **Isomorphism Lemma**: An isomorphism `e : π₁.Iso π₂` preserves formula evaluation. -/
theorem Iso.eval_eq {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K}
    (e : π₁.Iso π₂) : ∀ {α : Type w''} {n : ℕ} (φ : NNFFormula L α n) (v : α → A) (xs : Fin n → A),
      SemiringInterpretation.eval π₁ φ v xs = SemiringInterpretation.eval π₂ φ (e ∘ v) (e ∘ xs)
  | _, _, .top, _, _ => by simp
  | _, _, .bot, _, _ => by simp
  | _, _, .equal t₁ t₂, v, xs => by
    by_cases h : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)
    · rw [eval_equal_of_eq π₁ h,
        eval_equal_of_eq π₂ (by rw [evalRel_comp_elim, evalRel_comp_elim, h])]
    · rw [eval_equal_of_ne π₁ h, eval_equal_of_ne π₂ (by
        rw [evalRel_comp_elim, evalRel_comp_elim]; exact e.toEquiv.injective.ne h)]
  | _, _, .notEqual t₁ t₂, v, xs => by
    by_cases h : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)
    · rw [eval_notEqual_of_eq π₁ h,
        eval_notEqual_of_eq π₂ (by rw [evalRel_comp_elim, evalRel_comp_elim, h])]
    · rw [eval_notEqual_of_ne π₁ h, eval_notEqual_of_ne π₂ (by
        rw [evalRel_comp_elim, evalRel_comp_elim]; exact e.toEquiv.injective.ne h)]
  | _, _, .rel R ts, v, xs => by
    simp only [eval_rel]; rw [e.map_literal]; congr 1; simp only [Literal.map_pos]; congr 1
    ext i; exact (evalRel_comp_elim e.toEquiv v xs (ts i)).symm
  | _, _, .negRel R ts, v, xs => by
    simp only [eval_negRel]; rw [e.map_literal]; congr 1; simp only [Literal.map_neg]; congr 1
    ext i; exact (evalRel_comp_elim e.toEquiv v xs (ts i)).symm
  | _, _, .and φ ψ, v, xs => by rw [eval_and, eval_and, e.eval_eq φ v xs, e.eval_eq ψ v xs]
  | _, _, .or φ ψ, v, xs => by rw [eval_or, eval_or, e.eval_eq φ v xs, e.eval_eq ψ v xs]
  | _, _, .all φ, v, xs => by
    simp only [eval_all]; refine Fintype.prod_equiv e.toEquiv _ _ fun a ↦ ?_
    simpa only [Fin.comp_snoc] using e.eval_eq φ v (Fin.snoc xs a)
  | _, _, .ex φ, v, xs => by
    simp only [eval_ex]; refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    simpa only [Fin.comp_snoc] using e.eval_eq φ v (Fin.snoc xs a)

section

variable {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K} (e : π₁.Iso π₂)
include e

/-- An isomorphism of semiring interpretations preserves sentence evaluation. -/
theorem Iso.sentenceEval_eq (φ : NNFSentence L) : FirstOrder.Language.NNFSentence.eval π₁ φ =
    FirstOrder.Language.NNFSentence.eval π₂ φ := by
  simpa [NNFSentence.eval_def, Subsingleton.elim (e ∘ Empty.elim) Empty.elim,
    Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0] using e.eval_eq φ Empty.elim Fin.elim0

/-- An isomorphism of semiring interpretations yields elementary `K`-equivalence on tuples. -/
theorem Iso.elemEquiv {n : ℕ} (a : Fin n → A) : ElemEquiv π₁ π₂ a (e ∘ a) := fun φ ↦ by
  simpa [Subsingleton.elim (e ∘ Fin.elim0) Fin.elim0] using e.eval_eq φ a Fin.elim0

/-- An isomorphism of semiring interpretations yields rank-`m` elementary `K`-equivalence on
tuples. -/
theorem Iso.elemEquivUpTo (m : ℕ) {n : ℕ} (a : Fin n → A) :
    ElemEquivUpTo m π₁ π₂ a (e ∘ a) := (e.elemEquiv a).elemEquivUpTo m

/-- Isomorphic semiring interpretations are sentence-level elementarily `K`-equivalent. -/
theorem Iso.sentenceElemEquiv : SentenceElemEquiv π₁ π₂ := fun φ ↦ e.sentenceEval_eq φ

/-- Isomorphic semiring interpretations are rank-`m` sentence-level elementarily
`K`-equivalent. -/
theorem Iso.sentenceElemEquivUpTo (m : ℕ) :
    SentenceElemEquivUpTo m π₁ π₂ := (e.sentenceElemEquiv).sentenceElemEquivUpTo m

end

/-- **Fundamental Property of Semiring Semantics**: Ring homomorphisms commute with evaluation. -/
@[simp] theorem eval_compRingHom (h : K →+* K') (π : SemiringInterpretation L A K)
    {α : Type w''} {n : ℕ} (φ : NNFFormula L α n) (v : α → A) (xs : Fin n → A) :
    SemiringInterpretation.eval (π.compRingHom h) φ v xs =
      h (SemiringInterpretation.eval π φ v xs) := by
  induction φ with
  | equal t₁ t₂ =>
    by_cases heq : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)
    · rw [eval_equal_of_eq _ heq, eval_equal_of_eq _ heq, map_one]
    · rw [eval_equal_of_ne _ heq, eval_equal_of_ne _ heq, map_zero]
  | notEqual t₁ t₂ =>
    by_cases heq : t₁.evalRel (Sum.elim v xs) = t₂.evalRel (Sum.elim v xs)
    · rw [eval_notEqual_of_eq _ heq, eval_notEqual_of_eq _ heq, map_zero]
    · rw [eval_notEqual_of_ne _ heq, eval_notEqual_of_ne _ heq, map_one]
  | _ => simp_all

section

variable (h : K →+* K') {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K}

@[simp] theorem sentenceEval_compRingHom (π : SemiringInterpretation L A K) (φ : NNFSentence L) :
    FirstOrder.Language.NNFSentence.eval (π.compRingHom h) φ =
      h (FirstOrder.Language.NNFSentence.eval π φ) :=
  eval_compRingHom h π φ Empty.elim Fin.elim0

/-- Pushforward along a ring homomorphism preserves tuple elementary equivalence. -/
theorem elemEquiv_compRingHom {n : ℕ} {a : Fin n → A} {b : Fin n → B} (hab : ElemEquiv π₁ π₂ a b) :
    ElemEquiv (π₁.compRingHom h) (π₂.compRingHom h) a b := fun φ ↦ by simp [hab φ]

/-- Pushforward along a ring homomorphism preserves rank-`m` tuple elementary equivalence. -/
theorem elemEquivUpTo_compRingHom {m n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (hab : ElemEquivUpTo m π₁ π₂ a b) : ElemEquivUpTo m (π₁.compRingHom h) (π₂.compRingHom h) a b :=
  fun φ hφ ↦ by simp [hab φ hφ]

/-- Pushforward along a ring homomorphism preserves sentence-level elementary equivalence. -/
theorem sentenceElemEquiv_compRingHom (hπ : SentenceElemEquiv π₁ π₂) :
    SentenceElemEquiv (π₁.compRingHom h) (π₂.compRingHom h) := fun φ ↦ by simp [hπ φ]

/-- Pushforward along a ring homomorphism preserves rank-`m` sentence-level elementary
equivalence. -/
theorem sentenceElemEquivUpTo_compRingHom {m : ℕ} (hπ : SentenceElemEquivUpTo m π₁ π₂) :
    SentenceElemEquivUpTo m (π₁.compRingHom h) (π₂.compRingHom h) := fun φ hφ ↦ by simp [hπ φ hφ]

end

end IsomorphismAndFundamental

end SemiringInterpretation

/-! #### Separating Homomorphism Pairs and Reduction Technique -/

section SeparatingHomomorphisms

/-- A set `S` of pairs of ring homomorphisms `K →+* K'` *separates pairs* if distinct elements
`a ≠ b` of `K` satisfy `p.1 a ≠ p.2 b` for some `p ∈ S`. -/
@[expose] def IsSeparatingPairs {K K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (S : Set ((K →+* K') × (K →+* K'))) : Prop := ∀ a b : K, a ≠ b → ∃ p ∈ S, p.1 a ≠ p.2 b

theorem isSeparatingPairs_def {K K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (S : Set ((K →+* K') × (K →+* K'))) :
    IsSeparatingPairs S = ∀ a b : K, a ≠ b → ∃ p ∈ S, p.1 a ≠ p.2 b := rfl

/-- A set `S` of ring homomorphisms `K →+* K'` is *diagonally separating* if distinct elements
`a ≠ b` of `K` satisfy `h a ≠ h b` for some `h ∈ S`. -/
@[expose] def IsDiagonalSeparating {K K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (S : Set (K →+* K')) : Prop := ∀ a b : K, a ≠ b → ∃ h ∈ S, h a ≠ h b

theorem isDiagonalSeparating_def {K K' : Type*} [NonAssocSemiring K] [NonAssocSemiring K']
    (S : Set (K →+* K')) : IsDiagonalSeparating S = ∀ a b : K, a ≠ b → ∃ h ∈ S, h a ≠ h b := rfl

/-- Any diagonally separating family `S` induces a pair-separating diagonal family. -/
theorem IsDiagonalSeparating.isSeparatingPairs {K K' : Type*} [NonAssocSemiring K]
    [NonAssocSemiring K'] {S : Set (K →+* K')} (hS : IsDiagonalSeparating S) :
    IsSeparatingPairs ((fun h : K →+* K' ↦ (h, h)) '' S) := by
  intro a b hab; obtain ⟨h, hh, hne⟩ := hS a b hab; exact ⟨(h, h), ⟨h, hh, rfl⟩, hne⟩

namespace SemiringInterpretation

variable {L : Language.{u, v}} [L.IsRelational]
variable {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
variable {K : Type*} {K' : Type*} [CommSemiring K] [CommSemiring K']

/-- **Reduction Technique (Formula Evaluation)**: Transfer of formula evaluation equality from a
pair-separating family of ring homomorphisms. -/
theorem eval_eq_of_isSeparatingPairs {S : Set ((K →+* K') × (K →+* K'))}
    (hS : IsSeparatingPairs S) (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) {α : Type w''} {n : ℕ} (φ : NNFFormula L α n)
    (v₁ : α → A) (xs₁ : Fin n → A) (v₂ : α → B) (xs₂ : Fin n → B)
    (h : ∀ p ∈ S, SemiringInterpretation.eval (π₁.compRingHom p.1) φ v₁ xs₁ =
      SemiringInterpretation.eval (π₂.compRingHom p.2) φ v₂ xs₂) :
    SemiringInterpretation.eval π₁ φ v₁ xs₁ = SemiringInterpretation.eval π₂ φ v₂ xs₂ := by
  by_contra hne; obtain ⟨p, hp, hsep⟩ := hS _ _ hne; apply hsep
  have hp' := h p hp; rwa [eval_compRingHom, eval_compRingHom] at hp'

/-- **Reduction Technique (Diagonal Formula Evaluation)**: Transfer of formula evaluation equality
from a diagonally separating family of ring homomorphisms. -/
theorem eval_eq_of_isDiagonalSeparating {S : Set (K →+* K')}
    (hS : IsDiagonalSeparating S) (π₁ : SemiringInterpretation L A K)
    (π₂ : SemiringInterpretation L B K) {α : Type w''} {n : ℕ} (φ : NNFFormula L α n)
    (v₁ : α → A) (xs₁ : Fin n → A) (v₂ : α → B) (xs₂ : Fin n → B)
    (h : ∀ g ∈ S, SemiringInterpretation.eval (π₁.compRingHom g) φ v₁ xs₁ =
      SemiringInterpretation.eval (π₂.compRingHom g) φ v₂ xs₂) :
    SemiringInterpretation.eval π₁ φ v₁ xs₁ = SemiringInterpretation.eval π₂ φ v₂ xs₂ := by
  refine eval_eq_of_isSeparatingPairs hS.isSeparatingPairs π₁ π₂ φ v₁ xs₁ v₂ xs₂ ?_
  rintro p ⟨g, hg, rfl⟩; exact h g hg

section

variable {S : Set ((K →+* K') × (K →+* K'))} (hS : IsSeparatingPairs S)
  (π₁ : SemiringInterpretation L A K) (π₂ : SemiringInterpretation L B K)
include hS

/-- Transfer of sentence evaluation equality from a pair-separating family of homomorphisms. -/
theorem sentenceEval_eq_of_isSeparatingPairs (φ : NNFSentence L)
    (h : ∀ p ∈ S, FirstOrder.Language.NNFSentence.eval (π₁.compRingHom p.1) φ =
      FirstOrder.Language.NNFSentence.eval (π₂.compRingHom p.2) φ) :
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ :=
  eval_eq_of_isSeparatingPairs hS π₁ π₂ φ Empty.elim Fin.elim0 Empty.elim Fin.elim0 h

/-- Transfer of tuple elementary equivalence from a pair-separating family of homomorphisms. -/
theorem elemEquiv_of_isSeparatingPairs {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ p ∈ S, ElemEquiv (π₁.compRingHom p.1) (π₂.compRingHom p.2) a b) : ElemEquiv π₁ π₂ a b :=
  fun φ ↦ eval_eq_of_isSeparatingPairs hS π₁ π₂ φ a Fin.elim0 b Fin.elim0 fun p hp ↦ h p hp φ

/-- Transfer of rank-`m` tuple elementary equivalence from a pair-separating family of
homomorphisms. -/
theorem elemEquivUpTo_of_isSeparatingPairs (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ p ∈ S, ElemEquivUpTo m (π₁.compRingHom p.1) (π₂.compRingHom p.2) a b) :
    ElemEquivUpTo m π₁ π₂ a b :=
  fun φ hφ ↦ eval_eq_of_isSeparatingPairs hS π₁ π₂ φ a Fin.elim0 b Fin.elim0 fun p hp ↦ h p hp φ hφ

/-- Transfer of sentence-level elementary equivalence from a pair-separating family of
homomorphisms. -/
theorem sentenceElemEquiv_of_isSeparatingPairs
    (h : ∀ p ∈ S, SentenceElemEquiv (π₁.compRingHom p.1) (π₂.compRingHom p.2)) :
    SentenceElemEquiv π₁ π₂ :=
  fun φ ↦ sentenceEval_eq_of_isSeparatingPairs hS π₁ π₂ φ fun p hp ↦ h p hp φ

/-- Transfer of rank-`m` sentence-level elementary equivalence from a pair-separating family of
homomorphisms. -/
theorem sentenceElemEquivUpTo_of_isSeparatingPairs (m : ℕ)
    (h : ∀ p ∈ S, SentenceElemEquivUpTo m (π₁.compRingHom p.1) (π₂.compRingHom p.2)) :
    SentenceElemEquivUpTo m π₁ π₂ :=
  fun φ hφ ↦ sentenceEval_eq_of_isSeparatingPairs hS π₁ π₂ φ fun p hp ↦ h p hp φ hφ

end

section

variable {S : Set (K →+* K')} (hS : IsDiagonalSeparating S)
  (π₁ : SemiringInterpretation L A K) (π₂ : SemiringInterpretation L B K)
include hS

/-- Transfer of sentence evaluation equality from a diagonally separating family of
homomorphisms. -/
theorem sentenceEval_eq_of_isDiagonalSeparating (φ : NNFSentence L)
    (h : ∀ g ∈ S, FirstOrder.Language.NNFSentence.eval (π₁.compRingHom g) φ =
      FirstOrder.Language.NNFSentence.eval (π₂.compRingHom g) φ) :
    FirstOrder.Language.NNFSentence.eval π₁ φ =
      FirstOrder.Language.NNFSentence.eval π₂ φ :=
  eval_eq_of_isDiagonalSeparating hS π₁ π₂ φ Empty.elim Fin.elim0 Empty.elim Fin.elim0 h

/-- Transfer of tuple elementary equivalence from a diagonally separating family of
homomorphisms. -/
theorem elemEquiv_of_isDiagonalSeparating {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ g ∈ S, ElemEquiv (π₁.compRingHom g) (π₂.compRingHom g) a b) : ElemEquiv π₁ π₂ a b :=
  fun φ ↦ eval_eq_of_isDiagonalSeparating hS π₁ π₂ φ a Fin.elim0 b Fin.elim0 fun g hg ↦ h g hg φ

/-- Transfer of rank-`m` tuple elementary equivalence from a diagonally separating family of
homomorphisms. -/
theorem elemEquivUpTo_of_isDiagonalSeparating (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B)
    (h : ∀ g ∈ S, ElemEquivUpTo m (π₁.compRingHom g) (π₂.compRingHom g) a b) :
    ElemEquivUpTo m π₁ π₂ a b := fun φ hφ ↦
  eval_eq_of_isDiagonalSeparating hS π₁ π₂ φ a Fin.elim0 b Fin.elim0 fun g hg ↦ h g hg φ hφ

/-- Transfer of sentence-level elementary equivalence from a diagonally separating family of
homomorphisms. -/
theorem sentenceElemEquiv_of_isDiagonalSeparating
    (h : ∀ g ∈ S, SentenceElemEquiv (π₁.compRingHom g) (π₂.compRingHom g)) :
    SentenceElemEquiv π₁ π₂ :=
  fun φ ↦ sentenceEval_eq_of_isDiagonalSeparating hS π₁ π₂ φ fun g hg ↦ h g hg φ

/-- Transfer of rank-`m` sentence-level elementary equivalence from a diagonally separating family
of homomorphisms. -/
theorem sentenceElemEquivUpTo_of_isDiagonalSeparating (m : ℕ)
    (h : ∀ g ∈ S, SentenceElemEquivUpTo m (π₁.compRingHom g) (π₂.compRingHom g)) :
    SentenceElemEquivUpTo m π₁ π₂ :=
  fun φ hφ ↦ sentenceEval_eq_of_isDiagonalSeparating hS π₁ π₂ φ fun g hg ↦ h g hg φ hφ

end

end SemiringInterpretation

end SeparatingHomomorphisms

/-! #### Domain-Size Formula and Lemma -/

section DomainSize

/-- Conjunction of `x_i ≠ x_j` over all pairs `(i, j)` in `Fin n` with `i < j`. -/
@[expose] def distinctClause (L : Language.{u, v}) (n : ℕ) : NNFFormula L (Fin n) 0 :=
  let pairs := ((List.finRange n).product (List.finRange n)).filter fun p ↦ decide (p.1 < p.2)
  NNFFormula.conjList
    (pairs.map fun p ↦ NNFFormula.notEqual (.var (Sum.inl p.1)) (.var (Sum.inl p.2)))

/-- Universal covering clause `∀ y, ⋁_{i < n} (y = x_i)` in `n` free variables. -/
@[expose] def coverClause (L : Language.{u, v}) (n : ℕ) : NNFFormula L (Fin n) 0 :=
  NNFFormula.all
    (NNFFormula.disjList
      ((List.finRange n).map fun i ↦ NNFFormula.equal (.var (Sum.inr 0)) (.var (Sum.inl i))))

/-- A first-order NNF formula in `n` free variables evaluating to `1` on bijections `Fin n → B`
and to `0` otherwise. -/
@[expose] def exactCardFormula (L : Language.{u, v}) : (n : ℕ) → NNFFormula L (Fin n) 0
  | 0 => NNFFormula.all NNFFormula.bot
  | n + 1 => NNFFormula.and (distinctClause L (n + 1)) (coverClause L (n + 1))

@[simp] theorem quantifierRank_distinctClause (L : Language.{u, v}) (n : ℕ) :
    (distinctClause L n).quantifierRank = 0 := by
  rw [← Nat.le_zero]; dsimp only [distinctClause]; rw [NNFFormula.quantifierRank_conjList_le]
  intro φ hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hφ; rfl

@[simp] theorem quantifierRank_coverClause (L : Language.{u, v}) (n : ℕ) :
    (coverClause L n).quantifierRank = 1 := by
  dsimp only [coverClause]; rw [NNFFormula.quantifierRank_all, Nat.add_eq_right, ← Nat.le_zero,
    NNFFormula.quantifierRank_disjList_le]
  intro φ hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hφ; rfl

@[simp] theorem quantifierRank_exactCardFormula (L : Language.{u, v}) (n : ℕ) :
    (exactCardFormula L n).quantifierRank = 1 := by
  cases n with | zero => rfl | succ n => simp [exactCardFormula]

namespace SemiringInterpretation

variable {L : Language.{u, v}} [L.IsRelational]
variable {B : Type w} [Fintype B] {K : Type*} [CommSemiring K]

section

variable (π : SemiringInterpretation L B K)

private theorem eval_distinctClause_of_injective {n : ℕ} {b : Fin n → B}
    (hb : Function.Injective b) :
    SemiringInterpretation.eval π (distinctClause L n) b Fin.elim0 = 1 := by
  dsimp only [distinctClause]; rw [eval_conjList, List.map_map]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; rw [List.mem_filter] at hp
  exact eval_notEqual_of_ne π (hb.ne (by simpa using hp.2 : p.1 < p.2).ne)

private theorem eval_distinctClause_of_not_injective {n : ℕ} {b : Fin n → B}
    (hb : ¬ Function.Injective b) :
    SemiringInterpretation.eval π (distinctClause L n) b Fin.elim0 = 0 := by
  dsimp only [distinctClause]; rw [eval_conjList, List.map_map]; refine List.prod_eq_zero ?_
  unfold Function.Injective at hb; push Not at hb; obtain ⟨i, j, hij, hne⟩ := hb
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact List.mem_map.2 ⟨(i, j), by simp [hlt], eval_notEqual_of_eq π hij⟩
  · exact absurd rfl hne
  · exact List.mem_map.2 ⟨(j, i), by simp [hgt], eval_notEqual_of_eq π hij.symm⟩

private theorem eval_cover_disj (n : ℕ) (b : Fin n → B) (y : B) :
    ((List.finRange n).map ((fun φ ↦ SemiringInterpretation.eval π φ b
      (Fin.snoc Fin.elim0 y)) ∘ fun i ↦ NNFFormula.equal (.var (Sum.inr 0))
      (.var (Sum.inl i)))).sum =
      by classical exact ∑ i : Fin n, if y = b i then (1 : K) else 0 := by
  classical
  rw [← Fin.sum_univ_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  simp only [Function.comp_apply, eval_equal, Term.evalRel_var, Sum.elim_inr, Sum.elim_inl, h0,
    Fin.snoc_last]

private theorem eval_coverClause_of_bijective {n : ℕ} {b : Fin n → B} (hb : Function.Bijective b) :
    SemiringInterpretation.eval π (coverClause L n) b Fin.elim0 = 1 := by
  classical
  dsimp only [coverClause]; rw [eval_all]; refine Finset.prod_eq_one fun y _ ↦ ?_
  obtain ⟨i₀, rfl⟩ := hb.2 y; rw [eval_disjList, List.map_map, eval_cover_disj]
  rw [Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ite_eq_right_iff.2 fun h ↦
    absurd (hb.1 h).symm hii₀) (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
  exact ite_eq_left_iff.2 fun h ↦ absurd rfl h

private theorem eval_coverClause_of_not_surjective {n : ℕ} {b : Fin n → B}
    (hb : ¬ Function.Surjective b) :
    SemiringInterpretation.eval π (coverClause L n) b Fin.elim0 = 0 := by
  classical
  dsimp only [coverClause]; rw [eval_all]; obtain ⟨y₀, hy₀⟩ := not_forall.1 hb
  refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
  rw [eval_disjList, List.map_map, eval_cover_disj]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd ⟨i, h.symm⟩ hy₀

private theorem eval_exactCardFormula_of_bijective {n : ℕ} {b : Fin n → B}
    (hb : Function.Bijective b) :
    SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 = 1 := by
  cases n with
  | zero =>
    have hempty : IsEmpty B := ⟨fun y ↦ by obtain ⟨i, _⟩ := hb.2 y; exact i.elim0⟩
    simp [exactCardFormula]
  | succ n =>
    rw [exactCardFormula, eval_and, eval_distinctClause_of_injective π hb.1,
      eval_coverClause_of_bijective π hb, mul_one]

private theorem eval_exactCardFormula_of_not_bijective {n : ℕ} {b : Fin n → B}
    (hb : ¬ Function.Bijective b) :
    SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 = 0 := by
  cases n with
  | zero =>
    have hne : Nonempty B := by
      by_contra h; rw [not_nonempty_iff] at h; exact hb ⟨fun i ↦ i.elim0, fun y ↦ isEmptyElim y⟩
    obtain ⟨y₀⟩ := hne; rw [exactCardFormula, eval_all]
    exact Finset.prod_eq_zero (Finset.mem_univ y₀) (eval_bot π b (Fin.snoc Fin.elim0 y₀))
  | succ n =>
    rw [exactCardFormula, eval_and]; by_cases hinj : Function.Injective b
    · rw [eval_coverClause_of_not_surjective π (fun hs ↦ hb ⟨hinj, hs⟩), mul_zero]
    · rw [eval_distinctClause_of_not_injective π hinj, zero_mul]

/-- **Domain-Size Lemma (Evaluation)**: For any `K`-interpretation `π` on a finite carrier `B`
and tuple `b : Fin n → B`, `exactCardFormula L n` evaluates to `1` if `b` is bijective and `0`
otherwise. -/
theorem eval_exactCardFormula {n : ℕ} (b : Fin n → B) :
    SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 =
      by classical exact if Function.Bijective b then 1 else 0 := by
  split_ifs with hb <;> [exact eval_exactCardFormula_of_bijective π hb;
    exact eval_exactCardFormula_of_not_bijective π hb]

/-- Over a nontrivial commutative semiring, `exactCardFormula L n` evaluates to a nonzero element
at `b` iff `b` is bijective. -/
theorem eval_exactCardFormula_ne_zero_iff [Nontrivial K] {n : ℕ} (b : Fin n → B) :
    SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 ≠ 0 ↔
      Function.Bijective b := by
  by_cases hb : Function.Bijective b
  · rw [eval_exactCardFormula_of_bijective π hb]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, hb]
  · rw [eval_exactCardFormula_of_not_bijective π hb]
    simp only [ne_eq, not_true_eq_false, hb]

/-- **Domain-Size Lemma (Cardinality Characterization)**: Over a nontrivial commutative semiring
`K`, if `exactCardFormula L n` evaluates to a nonzero element at `b : Fin n → B`, then
`Fintype.card B = n`. -/
theorem card_eq_of_eval_exactCardFormula_ne_zero [Nontrivial K] {n : ℕ} {b : Fin n → B}
    (h : SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 ≠ 0) :
    Fintype.card B = n :=
  (Fintype.card_of_bijective ((eval_exactCardFormula_ne_zero_iff π b).1 h)).symm.trans
    (Fintype.card_fin n)

/-- Existence of a tuple where `exactCardFormula L n` is nonzero characterizes `Fintype.card B = n`
over any nontrivial commutative semiring. -/
theorem exists_eval_exactCardFormula_ne_zero_iff [Nontrivial K] (n : ℕ) :
    (∃ b : Fin n → B, SemiringInterpretation.eval π (exactCardFormula L n) b Fin.elim0 ≠ 0) ↔
      Fintype.card B = n := by
  refine ⟨fun ⟨_, hb⟩ ↦ card_eq_of_eval_exactCardFormula_ne_zero π hb, fun hcard ↦ ?_⟩
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨e.symm, (eval_exactCardFormula_ne_zero_iff π e.symm).2 e.symm.bijective⟩

/-- Evaluation of the existentially closed domain-size sentence `(exactCardFormula L n).exsOfFin`
equals `(n! : K)` if `Fintype.card B = n` and `0` otherwise. -/
theorem sentenceEval_exsOfFin_exactCardFormula (n : ℕ) :
    FirstOrder.Language.NNFSentence.eval π (exactCardFormula L n).exsOfFin =
      by classical exact if Fintype.card B = n then (Nat.factorial n : K) else 0 := by
  classical
  rw [NNFSentence.eval_exsOfFin]; simp_rw [eval_exactCardFormula]
  split_ifs with hcard
  · have hbij : (Finset.univ.filter (Function.Bijective : (Fin n → B) → Prop)) =
        (Finset.univ : Finset (Fin n ≃ B)).map ⟨Equiv.toFun, Equiv.coe_fn_injective⟩ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hb ↦ ⟨Equiv.ofBijective b hb, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ e.bijective⟩
    rw [← Finset.sum_filter, hbij, Finset.sum_map]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact congrArg (Nat.cast : ℕ → K)
      ((Fintype.card_congr (_root_.Equiv.equivCongr (_root_.Equiv.refl (Fin n))
        (Fintype.equivFinOfCardEq hcard))).trans (by simp [Fintype.card_perm]))
  · refine Finset.sum_eq_zero fun b _ ↦ ?_; rw [ite_eq_right_iff]; intro hb
    exact absurd ((Fintype.card_of_bijective hb).symm.trans (Fintype.card_fin n)) hcard

end

section

variable {A : Type w'} [Fintype A]
  {π₁ : SemiringInterpretation L A K} {π₂ : SemiringInterpretation L B K}

/-- **Domain-Size Lemma (Tuple Transfer)**: Over any nontrivial commutative semiring `K`, rank-1
elementary `K`-equivalence of `n`-tuples preserves bijectivity and forces equal carrier
cardinalities. -/
theorem bijective_of_elemEquivUpTo [Nontrivial K] {m n : ℕ} (hm : 1 ≤ m)
    {a : Fin n → A} {b : Fin n → B} (hab : ElemEquivUpTo m π₁ π₂ a b)
    (ha : Function.Bijective a) : Function.Bijective b := by
  have heval := hab (exactCardFormula L n) (by simpa using hm)
  rw [eval_exactCardFormula_of_bijective π₁ ha] at heval
  exact (eval_exactCardFormula_ne_zero_iff π₂ b).1 (by rw [← heval]; exact one_ne_zero)

/-- Rank-1 elementary `K`-equivalence between a bijective tuple `a` and `b` forces
`Fintype.card A = Fintype.card B`. -/
theorem card_eq_of_elemEquivUpTo [Nontrivial K] {m n : ℕ} (hm : 1 ≤ m)
    {a : Fin n → A} {b : Fin n → B} (hab : ElemEquivUpTo m π₁ π₂ a b)
    (ha : Function.Bijective a) : Fintype.card A = Fintype.card B :=
  (Fintype.card_of_bijective ha).symm.trans
    (Fintype.card_of_bijective (bijective_of_elemEquivUpTo hm hab ha))

/-- **Domain-Size Lemma (Emptiness Transfer)**: Over any nontrivial commutative semiring `K`,
rank-1 sentence-level `K`-equivalence preserves carrier emptiness. -/
theorem isEmpty_iff_of_sentenceElemEquivUpTo [Nontrivial K] {m : ℕ} (hm : 1 ≤ m)
    (hπ : SentenceElemEquivUpTo m π₁ π₂) : IsEmpty A ↔ IsEmpty B := by
  have heval := hπ (exactCardFormula L 0).exsOfFin (by simpa using hm)
  simp only [sentenceEval_exsOfFin_exactCardFormula, Nat.factorial_zero, Nat.cast_one] at heval
  split_ifs at heval <;> simp_all [Fintype.card_eq_zero_iff]

/-- **Domain-Size Lemma (Sentence Transfer)**: If `Fintype.card A + 1 ≤ m`,
`SentenceElemEquivUpTo m π₁ π₂`, and `((Fintype.card A)! : K) ≠ 0`, then
`Fintype.card A = Fintype.card B`. -/
theorem card_eq_of_sentenceElemEquivUpTo {m : ℕ} (hm : Fintype.card A + 1 ≤ m)
    (hπ : SentenceElemEquivUpTo m π₁ π₂) (hfac : (Nat.factorial (Fintype.card A) : K) ≠ 0) :
    Fintype.card A = Fintype.card B := by
  have heval := hπ (exactCardFormula L (Fintype.card A)).exsOfFin (by simpa [Nat.add_comm] using hm)
  simp only [sentenceEval_exsOfFin_exactCardFormula, ↓reduceIte] at heval
  split_ifs at heval with hcard <;> [exact hcard.symm; exact absurd heval hfac]

/-- **Domain-Size Lemma (Characteristic Zero)**: Sentence-level elementary `K`-equivalence over a
characteristic-zero commutative semiring forces equal finite carrier cardinalities. -/
theorem card_eq_of_sentenceElemEquiv [CharZero K] (hπ : SentenceElemEquiv π₁ π₂) :
    Fintype.card A = Fintype.card B :=
  card_eq_of_sentenceElemEquivUpTo le_rfl (hπ.sentenceElemEquivUpTo (Fintype.card A + 1))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

end

end SemiringInterpretation

end DomainSize

end CoreTheorems

end FirstOrder.Language
