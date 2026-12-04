module

public import PaperLib.ModelTheory.Interpretation.InterpretationBridges
public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
public import PaperLib.ModelTheory.MultiSorted.SyntacticFragment

import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
import PaperLib.ModelTheory.Interpretation.InterpretationComposition
import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
import PaperLib.ModelTheory.MultiSorted.Basic
import PaperLib.ModelTheory.MultiSorted.Defs
import PaperLib.ModelTheory.MultiSorted.FragmentBridge
import PaperLib.ModelTheory.MultiSorted.Syntax
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Tactic.FinCases

/-!
# Two-Sorted Definable Quotient Language, Embeddings, and Quotient Theory

This module defines the canonical two-sorted (`Bool`) definable quotient language
`twoSortQuotLang L₂ L₁ d` pairing a base single-sorted language `L₂` on sort `false`, a quotient
language `L₁` on sort `true`, and a `(d + 1)`-ary cross-sort projection relation `proj`.
It develops sort-restricted term, formula, and sentence embeddings (`embedBase*`, `embedQuot*`),
lifts any `FirstOrder.Language.Interpretation` to its two-sorted coordinate quotient structure
`twoSortCoordMSStruct` equipped with the canonical `L₁`-isomorphism `coordQuotIso`, and axiomatizes
the first-order two-sorted quotient theory `twoSortQuotTheory S T₂` with its exact semantic
characterization `models_twoSortQuotTheory_iff`.
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ModelTheory.Quotient.TwoSortFunc`,
  `PaperLib.ModelTheory.Quotient.TwoSortRel`,
  `PaperLib.ModelTheory.Quotient.twoSortQuotLang`,
  `PaperLib.ModelTheory.Quotient.twoSortBaseStructure`,
  `PaperLib.ModelTheory.Quotient.twoSortQuotStructure`,
  `PaperLib.ModelTheory.Quotient.projInit`,
  `PaperLib.ModelTheory.Quotient.projLast`,
  `PaperLib.ModelTheory.Quotient.projCons`: the canonical two-sorted quotient signature,
  base/quotient reduct extractors, and projection-tuple projections/constructors.
- `PaperLib.ModelTheory.Quotient.bvarReplicateEquivFin`,
  `PaperLib.ModelTheory.Quotient.embedBaseTerm`,
  `PaperLib.ModelTheory.Quotient.embedQuotTerm`,
  `PaperLib.ModelTheory.Quotient.embedBaseBoundedFormula`,
  `PaperLib.ModelTheory.Quotient.embedQuotBoundedFormula`,
  `PaperLib.ModelTheory.Quotient.embedBaseSentence`,
  `PaperLib.ModelTheory.Quotient.embedQuotSentence`,
  `PaperLib.ModelTheory.Quotient.embedBaseMSSentence`,
  `PaperLib.ModelTheory.Quotient.embedQuotMSSentence`: sort-faithful embeddings of single-sorted
  terms, formulas, and sentences into `twoSortQuotLang L₂ L₁ d` with exact realization laws.
- `PaperLib.ModelTheory.Quotient.coordQuotStructure`,
  `PaperLib.ModelTheory.Quotient.coordQuotIso`,
  `PaperLib.ModelTheory.Quotient.twoSortCoordCarrier`,
  `PaperLib.ModelTheory.Quotient.twoSortCoordStruct`,
  `PaperLib.ModelTheory.Quotient.twoSortCoordMSStruct`,
  `PaperLib.ModelTheory.Quotient.coordQuotIso_agrees_with_proj`: canonical two-sorted
  coordinate quotient structure and `L₁`-isomorphism with `N`.
- `PaperLib.ModelTheory.Quotient.twoSortQuotTheory`,
  `PaperLib.ModelTheory.Quotient.models_twoSortQuotTheory_iff`: first-order axiomatization of
  definable `d`-dimensional quotient sorts over `T₂` and its semantic characterization (accompanied
  by a concrete non-degenerate `(ZMod 9, ZMod 3)` witness).
-/

public section

namespace PaperLib.ModelTheory.Quotient

/-! ### 1. Two-Sorted Quotient Language and Projection Tuples -/

section TwoSortedQuotientLanguage

open FirstOrder FirstOrder.MSLanguage

universe u₁ v₁ u₂ v₂ w

/-- Function symbols of the two-sorted (`Bool`) quotient language: `L₂.Functions` on sort
`false` and `L₁.Functions` on sort `true`. -/
inductive TwoSortFunc (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) :
    (n : ℕ) → (Fin n → Bool) → Bool → Type (max u₁ u₂)
  | base {n : ℕ} (f : L₂.Functions n) : TwoSortFunc L₂ L₁ n (fun _ ↦ false) false
  | quot {n : ℕ} (f : L₁.Functions n) : TwoSortFunc L₂ L₁ n (fun _ ↦ true) true

/-- Relation symbols of the two-sorted (`Bool`) quotient language: `L₂.Relations` on sort
`false`, `L₁.Relations` on sort `true`, and the `(d + 1)`-ary cross-sort projection
relation `proj` on `Fin.snoc (fun _ ↦ false) true`. -/
inductive TwoSortRel (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ) :
    (n : ℕ) → (Fin n → Bool) → Type (max v₁ v₂)
  | base {n : ℕ} (r : L₂.Relations n) : TwoSortRel L₂ L₁ d n (fun _ ↦ false)
  | quot {n : ℕ} (r : L₁.Relations n) : TwoSortRel L₂ L₁ d n (fun _ ↦ true)
  | proj : TwoSortRel L₂ L₁ d (d + 1) (Fin.snoc (fun _ ↦ false) true)

/-- Canonical two-sorted (`Bool`) quotient language over base language `L₂` (sort `false`),
quotient language `L₁` (sort `true`), and `d`-tuple projection `proj`. -/
@[expose] def twoSortQuotLang (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁})
    (d : ℕ) : MSLanguage.{max u₁ u₂, max v₁ v₂, 0} Bool where
  Functions := TwoSortFunc L₂ L₁
  Relations := TwoSortRel L₂ L₁ d

/-- Definitional unfolding of `twoSortQuotLang`. -/
theorem twoSortQuotLang_def (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ) :
    twoSortQuotLang L₂ L₁ d = ⟨TwoSortFunc L₂ L₁, TwoSortRel L₂ L₁ d⟩ := rfl

/-- Extracts the `L₂.Structure` on `M false` from a `(twoSortQuotLang L₂ L₁ d)`-structure. -/
@[expose, instance_reducible] def twoSortBaseStructure (L₂ : Language.{u₂, v₂})
    (L₁ : Language.{u₁, v₁}) (d : ℕ) (M : Bool → Type w)
    [S : (twoSortQuotLang L₂ L₁ d).MSStructure M] : L₂.Structure (M false) where
  funMap f x := S.funMap (TwoSortFunc.base f) x
  RelMap r x := x ∈ S.relMap (TwoSortRel.base r)

/-- Extracts the `L₁.Structure` on `M true` from a `(twoSortQuotLang L₂ L₁ d)`-structure. -/
@[expose, instance_reducible] def twoSortQuotStructure (L₂ : Language.{u₂, v₂})
    (L₁ : Language.{u₁, v₁}) (d : ℕ) (M : Bool → Type w)
    [S : (twoSortQuotLang L₂ L₁ d).MSStructure M] : L₁.Structure (M true) where
  funMap f x := S.funMap (TwoSortFunc.quot f) x
  RelMap r x := x ∈ S.relMap (TwoSortRel.quot r)

/-- Extracts the first `d` coordinates of sort `false` from a `proj`-profile tuple. -/
@[expose] def projInit {d : ℕ} {M : Bool → Type w}
    (x : ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i)) :
    Fin d → M false :=
  fun i ↦ cast (congrArg M (Fin.snoc_castSucc (α := fun _ ↦ Bool) true (fun _ ↦ false) i))
    (x i.castSucc)

/-- Extracts the final coordinate of sort `true` from a `proj`-profile tuple. -/
@[expose] def projLast {d : ℕ} {M : Bool → Type w}
    (x : ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i)) :
    M true :=
  cast (congrArg M (Fin.snoc_last (α := fun _ ↦ Bool) true (fun _ ↦ false))) (x (Fin.last d))

/-- Assembles a `proj`-profile tuple from `xv : Fin d → M false` and `q : M true`. -/
@[expose] def projCons {d : ℕ} {M : Bool → Type w} (xv : Fin d → M false) (q : M true) :
    ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i) :=
  Fin.lastCases
    (cast (congrArg M (Fin.snoc_last (α := fun _ ↦ Bool) true (fun _ ↦ false)).symm) q)
    (fun i ↦ cast
      (congrArg M (Fin.snoc_castSucc (α := fun _ ↦ Bool) true (fun _ ↦ false) i).symm) (xv i))

/-- Definitional evaluation of `projInit`. -/
theorem projInit_apply {d : ℕ} {M : Bool → Type w}
    (x : ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i)) (i : Fin d) :
    projInit x i =
      cast (congrArg M (Fin.snoc_castSucc (α := fun _ ↦ Bool) true (fun _ ↦ false) i))
        (x i.castSucc) := rfl

/-- Definitional unfolding of `projLast`. -/
theorem projLast_def {d : ℕ} {M : Bool → Type w}
    (x : ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i)) :
    projLast x =
      cast (congrArg M (Fin.snoc_last (α := fun _ ↦ Bool) true (fun _ ↦ false)))
        (x (Fin.last d)) := rfl

/-- `projInit` of `projCons xv q` recovers `xv`. -/
@[simp] theorem projInit_projCons {d : ℕ} {M : Bool → Type w}
    (xv : Fin d → M false) (q : M true) : projInit (projCons xv q) = xv := by
  ext i; simp [projInit, projCons]

/-- `projLast` of `projCons xv q` recovers `q`. -/
@[simp] theorem projLast_projCons {d : ℕ} {M : Bool → Type w}
    (xv : Fin d → M false) (q : M true) : projLast (projCons xv q) = q := by
  simp [projLast, projCons]

/-- Reassembling `projInit x` and `projLast x` via `projCons` recovers `x`. -/
@[simp] theorem projCons_projInit_projLast {d : ℕ} {M : Bool → Type w}
    (x : ∀ i : Fin (d + 1), M (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ false) true i)) :
    projCons (projInit x) (projLast x) = x := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [projCons, projLast]
  · simp [projCons, projInit]

end TwoSortedQuotientLanguage

section TwoSortedEmbeddings

open FirstOrder FirstOrder.MSLanguage

universe u₁ v₁ u₂ v₂ w z₁

/-- Sort-restricted free-variable family supporting `α` on sort `false` and empty on `true`. -/
@[expose] def baseVar (α : Type z₁) : Bool → Type z₁
  | false => α
  | true => PEmpty

/-- Sort-restricted free-variable family supporting `α` on sort `true` and empty on `false`. -/
@[expose] def quotVar (α : Type z₁) : Bool → Type z₁
  | false => PEmpty
  | true => α

private def bvarRepToFin {S : Type*} {s₀ : S} :
    ∀ {n : ℕ}, BVar (List.replicate n s₀) s₀ → Fin n
  | _ + 1, .zero => Fin.last _
  | _ + 1, .succ w => (bvarRepToFin w).castSucc

private def bvarRepOfFin {S : Type*} (s₀ : S) :
    ∀ (n : ℕ), Fin n → BVar (List.replicate n s₀) s₀
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases BVar.zero (fun j ↦ BVar.succ (bvarRepOfFin s₀ n j)) i

/-- Order-reversing bijection `BVar (List.replicate n s₀) s₀ ≃ Fin n`. -/
def bvarReplicateEquivFin {S : Type*} (s₀ : S) (n : ℕ) :
    BVar (List.replicate n s₀) s₀ ≃ Fin n where
  toFun := bvarRepToFin
  invFun := bvarRepOfFin s₀ n
  left_inv := by
    induction n with
    | zero => intro u; cases u
    | succ _ ih =>
      intro u; cases u with
      | zero => simp [bvarRepToFin, bvarRepOfFin]
      | succ w => simp [bvarRepToFin, bvarRepOfFin, ih w]
  right_inv := by
    induction n with
    | zero => intro i; exact i.elim0
    | succ _ ih =>
      exact Fin.lastCases (by simp [bvarRepToFin, bvarRepOfFin])
        fun j ↦ by simp [bvarRepToFin, bvarRepOfFin, ih j]

/-- Evaluates a homogeneous bound-variable context `List.replicate n s₀` from a `Fin n`-tuple. -/
def bvarRepCons {S : Type*} {M : S → Type*} {s₀ : S} :
    ∀ {n : ℕ}, (Fin n → M s₀) → ∀ ⦃s⦄, BVar (List.replicate n s₀) s → M s
  | 0, _, _, u => nomatch u
  | n + 1, xs, _, .zero => xs (Fin.last n)
  | n + 1, xs, _, .succ w => bvarRepCons (fun i ↦ xs i.castSucc) w

private lemma bvarRepCons_snoc {S : Type*} {M : S → Type*} {s₀ : S} {n : ℕ}
    (a : M s₀) (xs : Fin n → M s₀) :
    bvarRepCons (s₀ := s₀) (Fin.snoc xs a) = BVar.cons a (bvarRepCons (s₀ := s₀) xs) := by
  funext s u; cases u with
  | zero => simp [bvarRepCons]
  | succ w => simp [bvarRepCons]

private lemma bvarRepCons_ofFin {S : Type*} {M : S → Type*} {s₀ : S} :
    ∀ {n : ℕ} (xs : Fin n → M s₀) (i : Fin n),
      bvarRepCons (s₀ := s₀) xs ((bvarReplicateEquivFin s₀ n).symm i) = xs i
  | 0, _, i => i.elim0
  | n + 1, xs, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [bvarReplicateEquivFin, bvarRepOfFin, bvarRepCons]
    · simp only [bvarReplicateEquivFin, Equiv.coe_fn_symm_mk, bvarRepOfFin,
        Fin.lastCases_castSucc, bvarRepCons]
      exact bvarRepCons_ofFin _ j

/-- Embeds an `L₂`-term into sort `false` of `twoSortQuotLang L₂ L₁ d`. -/
def embedBaseTerm (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} : L₂.Term α → (twoSortQuotLang L₂ L₁ d).MSTerm (baseVar α) false
  | .var a => MSTerm.var a
  | .func f ts => MSTerm.func (TwoSortFunc.base f) (fun i ↦ embedBaseTerm L₂ L₁ d (ts i))

/-- Embeds an `L₁`-term into sort `true` of `twoSortQuotLang L₂ L₁ d`. -/
def embedQuotTerm (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} : L₁.Term α → (twoSortQuotLang L₂ L₁ d).MSTerm (quotVar α) true
  | .var a => MSTerm.var a
  | .func f ts => MSTerm.func (TwoSortFunc.quot f) (fun i ↦ embedQuotTerm L₂ L₁ d (ts i))

/-- Realization of `embedBaseTerm` agrees with `Term.realize` in `twoSortBaseStructure`. -/
@[simp] theorem realize_embedBaseTerm {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Type z₁} (v : ∀ s, baseVar α s → M s) (t : L₂.Term α) :
    (embedBaseTerm L₂ L₁ d t).realize v =
      @FirstOrder.Language.Term.realize L₂ (M false)
        (twoSortBaseStructure L₂ L₁ d M) α (v false) t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.base f) _ =
      @FirstOrder.Language.Structure.funMap L₂ (M false)
        (twoSortBaseStructure L₂ L₁ d M) _ f _
    exact congrArg (MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.base f))
      (funext ih)

/-- Realization of `embedQuotTerm` agrees with `Term.realize` in `twoSortQuotStructure`. -/
@[simp] theorem realize_embedQuotTerm {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Type z₁} (v : ∀ s, quotVar α s → M s) (t : L₁.Term α) :
    (embedQuotTerm L₂ L₁ d t).realize v =
      @FirstOrder.Language.Term.realize L₁ (M true)
        (twoSortQuotStructure L₂ L₁ d M) α (v true) t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.quot f) _ =
      @FirstOrder.Language.Structure.funMap L₁ (M true)
        (twoSortQuotStructure L₂ L₁ d M) _ f _
    exact congrArg (MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.quot f))
      (funext ih)

private def embedBaseVarMap (α : Type z₁) (n : ℕ) :
    ∀ ⦃s : Bool⦄, baseVar (α ⊕ Fin n) s → baseVar α s ⊕ BVar (List.replicate n false) s
  | false, x => Sum.map id (bvarReplicateEquivFin false n).symm x
  | true, e => e.elim

private def embedQuotVarMap (α : Type z₁) (n : ℕ) :
    ∀ ⦃s : Bool⦄, quotVar (α ⊕ Fin n) s → quotVar α s ⊕ BVar (List.replicate n true) s
  | false, e => e.elim
  | true, x => Sum.map id (bvarReplicateEquivFin true n).symm x

/-- Embeds a bounded `L₂`-formula into sort `false` of `twoSortQuotLang L₂ L₁ d`. -/
def embedBaseBoundedFormula (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} :
    ∀ {n : ℕ}, L₂.BoundedFormula α n →
      (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (baseVar α) (List.replicate n false)
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    .equal ((embedBaseTerm L₂ L₁ d t₁).relabel (embedBaseVarMap α n))
      ((embedBaseTerm L₂ L₁ d t₂).relabel (embedBaseVarMap α n))
  | n, .rel R ts =>
    .rel (TwoSortRel.base R)
      (fun i ↦ (embedBaseTerm L₂ L₁ d (ts i)).relabel (embedBaseVarMap α n))
  | _, .imp φ₁ φ₂ =>
    .imp (embedBaseBoundedFormula L₂ L₁ d φ₁) (embedBaseBoundedFormula L₂ L₁ d φ₂)
  | _, .all θ => .all false (embedBaseBoundedFormula L₂ L₁ d θ)

/-- Embeds a bounded `L₁`-formula into sort `true` of `twoSortQuotLang L₂ L₁ d`. -/
def embedQuotBoundedFormula (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} :
    ∀ {n : ℕ}, L₁.BoundedFormula α n →
      (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (quotVar α) (List.replicate n true)
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    .equal ((embedQuotTerm L₂ L₁ d t₁).relabel (embedQuotVarMap α n))
      ((embedQuotTerm L₂ L₁ d t₂).relabel (embedQuotVarMap α n))
  | n, .rel R ts =>
    .rel (TwoSortRel.quot R)
      (fun i ↦ (embedQuotTerm L₂ L₁ d (ts i)).relabel (embedQuotVarMap α n))
  | _, .imp φ₁ φ₂ =>
    .imp (embedQuotBoundedFormula L₂ L₁ d φ₁) (embedQuotBoundedFormula L₂ L₁ d φ₂)
  | _, .all θ => .all true (embedQuotBoundedFormula L₂ L₁ d θ)

/-- Realization of `embedBaseBoundedFormula` agrees with `BoundedFormula.Realize` in
`twoSortBaseStructure`. -/
theorem realize_embedBaseBoundedFormula {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Type z₁} (v : ∀ s, baseVar α s → M s) :
    ∀ {n : ℕ} (φ : L₂.BoundedFormula α n) (xs : Fin n → M false),
      (embedBaseBoundedFormula L₂ L₁ d φ).Realize v (bvarRepCons (s₀ := false) xs) ↔
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
          (twoSortBaseStructure L₂ L₁ d M) α n φ (v false) xs := by
  let _ := twoSortBaseStructure L₂ L₁ d M
  intro n φ; induction φ with
  | falsum => intro _; rfl
  | @equal n t₁ t₂ =>
    intro xs
    have hsub : (fun a : α ⊕ Fin n ↦ Sum.elim (v false) (@bvarRepCons Bool M false n xs false)
        (embedBaseVarMap α n a)) = Sum.elim (v false) xs := by
      funext a
      cases a with
      | inl a => rfl
      | inr i => exact bvarRepCons_ofFin xs i
    change ((embedBaseTerm L₂ L₁ d t₁).relabel (embedBaseVarMap α n)).realize _ =
        ((embedBaseTerm L₂ L₁ d t₂).relabel (embedBaseVarMap α n)).realize _ ↔ _
    simp only [MSTerm.realize_relabel, realize_embedBaseTerm]
    exact iff_of_eq (congrArg₂ Eq (congrArg (fun f ↦ t₁.realize f) hsub)
      (congrArg (fun f ↦ t₂.realize f) hsub))
  | @rel n _ R ts =>
    intro xs
    have hsub : (fun a : α ⊕ Fin n ↦ Sum.elim (v false) (@bvarRepCons Bool M false n xs false)
        (embedBaseVarMap α n a)) = Sum.elim (v false) xs := by
      funext a
      cases a with
      | inl a => rfl
      | inr i => exact bvarRepCons_ofFin xs i
    change (fun i ↦ ((embedBaseTerm L₂ L₁ d (ts i)).relabel (embedBaseVarMap α n)).realize _) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.base R) ↔ _
    simp only [MSTerm.realize_relabel, realize_embedBaseTerm]
    exact iff_of_eq (congrArg
      (fun f ↦ (fun i ↦ (ts i).realize f) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.base R)) hsub)
  | imp _ _ ih₁ ih₂ =>
    intro xs
    change ((embedBaseBoundedFormula L₂ L₁ d _).Realize v (bvarRepCons xs) →
      (embedBaseBoundedFormula L₂ L₁ d _).Realize v (bvarRepCons xs)) ↔ _
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih =>
    intro xs
    refine forall_congr' fun a ↦ ?_
    rw [← bvarRepCons_snoc a xs]
    exact ih (Fin.snoc xs a)

/-- Realization of `embedQuotBoundedFormula` agrees with `BoundedFormula.Realize` in
`twoSortQuotStructure`. -/
theorem realize_embedQuotBoundedFormula {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Type z₁} (v : ∀ s, quotVar α s → M s) :
    ∀ {n : ℕ} (φ : L₁.BoundedFormula α n) (xs : Fin n → M true),
      (embedQuotBoundedFormula L₂ L₁ d φ).Realize v (bvarRepCons (s₀ := true) xs) ↔
        @FirstOrder.Language.BoundedFormula.Realize L₁ (M true)
          (twoSortQuotStructure L₂ L₁ d M) α n φ (v true) xs := by
  let _ := twoSortQuotStructure L₂ L₁ d M
  intro n φ; induction φ with
  | falsum => intro _; rfl
  | @equal n t₁ t₂ =>
    intro xs
    have hsub : (fun a : α ⊕ Fin n ↦ Sum.elim (v true) (@bvarRepCons Bool M true n xs true)
        (embedQuotVarMap α n a)) = Sum.elim (v true) xs := by
      funext a
      cases a with
      | inl a => rfl
      | inr i => exact bvarRepCons_ofFin xs i
    change ((embedQuotTerm L₂ L₁ d t₁).relabel (embedQuotVarMap α n)).realize _ =
        ((embedQuotTerm L₂ L₁ d t₂).relabel (embedQuotVarMap α n)).realize _ ↔ _
    simp only [MSTerm.realize_relabel, realize_embedQuotTerm]
    exact iff_of_eq (congrArg₂ Eq (congrArg (fun f ↦ t₁.realize f) hsub)
      (congrArg (fun f ↦ t₂.realize f) hsub))
  | @rel n _ R ts =>
    intro xs
    have hsub : (fun a : α ⊕ Fin n ↦ Sum.elim (v true) (@bvarRepCons Bool M true n xs true)
        (embedQuotVarMap α n a)) = Sum.elim (v true) xs := by
      funext a
      cases a with
      | inl a => rfl
      | inr i => exact bvarRepCons_ofFin xs i
    change (fun i ↦ ((embedQuotTerm L₂ L₁ d (ts i)).relabel (embedQuotVarMap α n)).realize _) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.quot R) ↔ _
    simp only [MSTerm.realize_relabel, realize_embedQuotTerm]
    exact iff_of_eq (congrArg
      (fun f ↦ (fun i ↦ (ts i).realize f) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.quot R)) hsub)
  | imp _ _ ih₁ ih₂ =>
    intro xs
    change ((embedQuotBoundedFormula L₂ L₁ d _).Realize v (bvarRepCons xs) →
      (embedQuotBoundedFormula L₂ L₁ d _).Realize v (bvarRepCons xs)) ↔ _
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih =>
    intro xs
    refine forall_congr' fun a ↦ ?_
    rw [← bvarRepCons_snoc a xs]
    exact ih (Fin.snoc xs a)

/-- Embeds an open `L₂`-formula `L₂.Formula α` into `(twoSortQuotLang L₂ L₁ d).MSFormula`. -/
def embedBaseFormula (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} (φ : L₂.Formula α) : (twoSortQuotLang L₂ L₁ d).MSFormula (baseVar α) :=
  embedBaseBoundedFormula L₂ L₁ d φ

/-- Embeds an open `L₁`-formula `L₁.Formula α` into `(twoSortQuotLang L₂ L₁ d).MSFormula`. -/
def embedQuotFormula (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    {α : Type z₁} (φ : L₁.Formula α) : (twoSortQuotLang L₂ L₁ d).MSFormula (quotVar α) :=
  embedQuotBoundedFormula L₂ L₁ d φ

/-- Embeds an `L₂`-sentence into `(twoSortQuotLang L₂ L₁ d).MSSentence` on sort `false`. -/
def embedBaseSentence (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    (φ : L₂.Sentence) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  (embedBaseFormula L₂ L₁ d φ).relabelFree fun s x ↦ by cases s <;> exact x.elim

/-- Embeds an `L₁`-sentence into `(twoSortQuotLang L₂ L₁ d).MSSentence` on sort `true`. -/
def embedQuotSentence (L₂ : Language.{u₂, v₂}) (L₁ : Language.{u₁, v₁}) (d : ℕ)
    (φ : L₁.Sentence) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  (embedQuotFormula L₂ L₁ d φ).relabelFree fun s x ↦ by cases s <;> exact x.elim

/-- Embeds an `(MSLanguage.ofSingleSorted L₂).MSSentence` into sort `false` of
`twoSortQuotLang L₂ L₁ d`. -/
def embedBaseMSSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₂).MSSentence) :
    (twoSortQuotLang L₂ L₁ d).MSSentence :=
  embedBaseSentence L₂ L₁ d (MSSentence.equivSingleSorted φ)

/-- Embeds an `(MSLanguage.ofSingleSorted L₁).MSSentence` into sort `true` of
`twoSortQuotLang L₂ L₁ d`. -/
def embedQuotMSSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₁).MSSentence) :
    (twoSortQuotLang L₂ L₁ d).MSSentence :=
  embedQuotSentence L₂ L₁ d (MSSentence.equivSingleSorted φ)

/-- Realization of `embedBaseSentence` in `M` agrees with `twoSortBaseStructure`. -/
@[simp] theorem realize_embedBaseSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    (φ : L₂.Sentence) :
    M ⊨ embedBaseSentence L₂ L₁ d φ ↔
      @FirstOrder.Language.Sentence.Realize L₂ (M false)
        (twoSortBaseStructure L₂ L₁ d M) φ := by
  let _ := twoSortBaseStructure L₂ L₁ d M
  rw [MSSentence.realize_iff, embedBaseSentence, MSBoundedFormula.realize_relabelFree]
  have hnil : bvarRepCons (s₀ := false) (M := M) (default : Fin 0 → M false) = BVar.elimNil :=
    BVar.eq_elimNil _
  have hreal := realize_embedBaseBoundedFormula (L₂ := L₂) (L₁ := L₁) (d := d) (M := M)
    (fun s (x : baseVar Empty s) ↦ Empty.elim (by cases s <;> exact x.elim))
    φ (default : Fin 0 → M false)
  rw [hnil] at hreal
  rw [embedBaseFormula, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  refine (iff_of_eq (congrArg
    (fun u ↦ (embedBaseBoundedFormula L₂ L₁ d φ).Realize u BVar.elimNil)
    (by funext s x; cases s <;> exact x.elim))).trans (hreal.trans (iff_of_eq
      (congrArg (fun u ↦ FirstOrder.Language.BoundedFormula.Realize φ u default)
        (by funext e; exact e.elim))))

/-- Realization of `embedQuotSentence` in `M` agrees with `twoSortQuotStructure`. -/
@[simp] theorem realize_embedQuotSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    (φ : L₁.Sentence) :
    M ⊨ embedQuotSentence L₂ L₁ d φ ↔
      @FirstOrder.Language.Sentence.Realize L₁ (M true)
        (twoSortQuotStructure L₂ L₁ d M) φ := by
  let _ := twoSortQuotStructure L₂ L₁ d M
  rw [MSSentence.realize_iff, embedQuotSentence, MSBoundedFormula.realize_relabelFree]
  have hnil : bvarRepCons (s₀ := true) (M := M) (default : Fin 0 → M true) = BVar.elimNil :=
    BVar.eq_elimNil _
  have hreal := realize_embedQuotBoundedFormula (L₂ := L₂) (L₁ := L₁) (d := d) (M := M)
    (fun s (x : quotVar Empty s) ↦ Empty.elim (by cases s <;> exact x.elim))
    φ (default : Fin 0 → M true)
  rw [hnil] at hreal
  rw [embedQuotFormula, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  refine (iff_of_eq (congrArg
    (fun u ↦ (embedQuotBoundedFormula L₂ L₁ d φ).Realize u BVar.elimNil)
    (by funext s x; cases s <;> exact x.elim))).trans (hreal.trans (iff_of_eq
      (congrArg (fun u ↦ FirstOrder.Language.BoundedFormula.Realize φ u default)
        (by funext e; exact e.elim))))

/-- Realization of `embedBaseMSSentence` in `M` agrees with `MSStructure.ofSingleSorted`. -/
@[simp] theorem realize_embedBaseMSSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    (φ : (MSLanguage.ofSingleSorted L₂).MSSentence) :
    M ⊨ embedBaseMSSentence (L₁ := L₁) (d := d) φ ↔
      @MSSentence.Realize Unit (MSLanguage.ofSingleSorted L₂) (fun _ ↦ M false)
        (MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M)) φ := by
  let _ := twoSortBaseStructure L₂ L₁ d M
  let _ := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M)
  rw [embedBaseMSSentence, realize_embedBaseSentence, MSSentence.realize_equivSingleSorted]

/-- Realization of `embedQuotMSSentence` in `M` agrees with `MSStructure.ofSingleSorted`. -/
@[simp] theorem realize_embedQuotMSSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    (φ : (MSLanguage.ofSingleSorted L₁).MSSentence) :
    M ⊨ embedQuotMSSentence (L₂ := L₂) (d := d) φ ↔
      @MSSentence.Realize Unit (MSLanguage.ofSingleSorted L₁) (fun _ ↦ M true)
        (MSStructure.ofSingleSorted (twoSortQuotStructure L₂ L₁ d M)) φ := by
  let _ := twoSortQuotStructure L₂ L₁ d M
  let _ := MSStructure.ofSingleSorted (twoSortQuotStructure L₂ L₁ d M)
  rw [embedQuotMSSentence, realize_embedQuotSentence, MSSentence.realize_equivSingleSorted]

end TwoSortedEmbeddings

section CoordinateQuotientBridge

open FirstOrder FirstOrder.MSLanguage

universe u₁ v₁ u₂ v₂ w₁ w₂

/-- Canonical `L₁.Structure` on `Quotient I.toCoordinateInterpretation.kernelSetoid`
transported from `N` along `I.toCoordinateInterpretation.quotientEquiv`. -/
@[expose, instance_reducible] noncomputable def coordQuotStructure
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    L₁.Structure (Quotient I.toCoordinateInterpretation.kernelSetoid) where
  funMap f xs :=
    let e := I.toCoordinateInterpretation.quotientEquiv
      I.isSurjectiveOnDomain_toCoordinateInterpretation
    e.symm (FirstOrder.Language.Structure.funMap f (e ∘ xs))
  RelMap r xs :=
    let e := I.toCoordinateInterpretation.quotientEquiv
      I.isSurjectiveOnDomain_toCoordinateInterpretation
    FirstOrder.Language.Structure.RelMap r (e ∘ xs)

/-- Canonical `L₁`-isomorphism `Quotient I.toCoordinateInterpretation.kernelSetoid ≃[L₁] N`. -/
noncomputable def coordQuotIso {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    @FirstOrder.Language.Equiv L₁
      (Quotient I.toCoordinateInterpretation.kernelSetoid) N (coordQuotStructure I) _ :=
  let _ : L₁.Structure (Quotient I.toCoordinateInterpretation.kernelSetoid) :=
    coordQuotStructure I
  { toEquiv := I.toCoordinateInterpretation.quotientEquiv
      I.isSurjectiveOnDomain_toCoordinateInterpretation
    map_fun' := fun _ _ ↦
      (I.toCoordinateInterpretation.quotientEquiv
        I.isSurjectiveOnDomain_toCoordinateInterpretation).apply_symm_apply _
    map_rel' := fun _ _ ↦ Iff.rfl }

/-- Evaluating `coordQuotIso I` on `[x]` recovers `I.toCoordinateInterpretation.interpFun x.1`. -/
@[simp] theorem coordQuotIso_mk {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N]
    (x : I.toCoordinateInterpretation.domain) :
    coordQuotIso I (Quotient.mk I.toCoordinateInterpretation.kernelSetoid x) =
      I.toCoordinateInterpretation.interpFun x.1 := by rfl

/-- Carrier family for the canonical two-sorted quotient structure associated to `I`. -/
@[expose] def twoSortCoordCarrier {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    Bool → Type w₂
  | false => M
  | true => Quotient I.toCoordinateInterpretation.kernelSetoid

/-- Canonical `(twoSortQuotLang L₂ L₁ I.dim)`-structure on `twoSortCoordCarrier I`. -/
@[expose, instance_reducible] noncomputable def twoSortCoordStruct
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    (twoSortQuotLang L₂ L₁ I.dim).MSStructure (twoSortCoordCarrier I) where
  funMap {_ _ _} f x :=
    match f with
    | .base f₂ => @FirstOrder.Language.Structure.funMap L₂ M _ _ f₂ x
    | .quot f₁ => (coordQuotStructure I).funMap f₁ x
  relMap {_ _} r :=
    match r with
    | .base r₂ => { x | @FirstOrder.Language.Structure.RelMap L₂ M _ _ r₂ x }
    | .quot r₁ => { x | (coordQuotStructure I).RelMap r₁ x }
    | .proj =>
      { x | ∃ hdom : projInit x ∈ I.toCoordinateInterpretation.domain,
          Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨projInit x, hdom⟩ =
            projLast x }

/-- The base reduct of `twoSortCoordStruct I` coincides with the given `L₂.Structure M`. -/
theorem twoSortBaseStructure_twoSortCoordStruct
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [sM : FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    @twoSortBaseStructure L₂ L₁ I.dim (twoSortCoordCarrier I) (twoSortCoordStruct I) = sM := rfl

/-- The quotient reduct of `twoSortCoordStruct I` coincides with `coordQuotStructure I`. -/
theorem twoSortQuotStructure_twoSortCoordStruct
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N] :
    @twoSortQuotStructure L₂ L₁ I.dim (twoSortCoordCarrier I) (twoSortCoordStruct I) =
      coordQuotStructure I := rfl

/-- Bundled nonempty-sort `MSStruct (twoSortQuotLang L₂ L₁ I.dim)` associated to `I`. -/
@[expose] noncomputable def twoSortCoordMSStruct
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {N : Type w₁} {M : Type (max u₁ u₂ v₁ v₂)}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A)
    [Nonempty M] [Nonempty N] :
    MSStruct (twoSortQuotLang L₂ L₁ I.dim) where
  carrier := twoSortCoordCarrier I
  struc := twoSortCoordStruct I
  nonempty := fun s ↦ by
    cases s
    · exact ‹Nonempty M›
    · let _ := coordQuotStructure I
      obtain ⟨b⟩ := ‹Nonempty N›
      exact ⟨(coordQuotIso I).symm b⟩

/-- Membership of `projCons xv q` in `TwoSortRel.proj` under `twoSortCoordStruct I`. -/
theorem twoSortCoordStruct_proj_iff
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N]
    (xv : Fin I.dim → M) (q : Quotient I.toCoordinateInterpretation.kernelSetoid) :
    projCons xv q ∈
        @MSStructure.relMap Bool (twoSortQuotLang L₂ L₁ I.dim) (twoSortCoordCarrier I)
          (twoSortCoordStruct I) (I.dim + 1) _ TwoSortRel.proj ↔
      ∃ hdom : xv ∈ I.toCoordinateInterpretation.domain,
        Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨xv, hdom⟩ = q := by
  have hi : projInit (M := twoSortCoordCarrier I)
      (projCons (M := twoSortCoordCarrier I) xv q) = xv :=
    projInit_projCons (M := twoSortCoordCarrier I) xv q
  have hl : projLast (M := twoSortCoordCarrier I)
      (projCons (M := twoSortCoordCarrier I) xv q) = q :=
    projLast_projCons (M := twoSortCoordCarrier I) xv q
  change (∃ hdom : projInit (M := twoSortCoordCarrier I)
      (projCons (M := twoSortCoordCarrier I) xv q) ∈ I.toCoordinateInterpretation.domain,
    Quotient.mk I.toCoordinateInterpretation.kernelSetoid
      ⟨projInit (M := twoSortCoordCarrier I)
        (projCons (M := twoSortCoordCarrier I) xv q), hdom⟩ =
      projLast (M := twoSortCoordCarrier I) (projCons (M := twoSortCoordCarrier I) xv q)) ↔ _
  rw [hi, hl]
  rfl

/-- The quotient sort equivalence `coordQuotIso I : Q ≃[L₁] N` agrees with `TwoSortRel.proj`. -/
theorem coordQuotIso_agrees_with_proj
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {N : Type w₁} {M : Type w₂}
    [FirstOrder.Language.Structure L₁ N] [FirstOrder.Language.Structure L₂ M]
    {A : Set M} (I : FirstOrder.Language.Interpretation L₁ N L₂ M A) [Nonempty N]
    (xv : Fin I.dim → M) (q : Quotient I.toCoordinateInterpretation.kernelSetoid) :
    (projCons xv q ∈
        @MSStructure.relMap Bool (twoSortQuotLang L₂ L₁ I.dim) (twoSortCoordCarrier I)
          (twoSortCoordStruct I) (I.dim + 1) _ TwoSortRel.proj ↔
      ∃ _ : xv ∈ I.toCoordinateInterpretation.domain,
        coordQuotIso I q = I.toCoordinateInterpretation.interpFun xv) ∧
    (projCons xv q ∈
        @MSStructure.relMap Bool (twoSortQuotLang L₂ L₁ I.dim) (twoSortCoordCarrier I)
          (twoSortCoordStruct I) (I.dim + 1) _ TwoSortRel.proj ↔
      ∃ hdom : I.domainFormula.Realize xv, coordQuotIso I q = I.coord ⟨xv, hdom⟩) := by
  let _ := coordQuotStructure I
  rw [twoSortCoordStruct_proj_iff]
  constructor
  · refine ⟨fun ⟨hdom, hq⟩ ↦ hq ▸ ⟨hdom, coordQuotIso_mk I ⟨xv, hdom⟩⟩,
      fun ⟨hdom, heq⟩ ↦ ⟨hdom, (coordQuotIso I).injective ?_⟩⟩
    rw [coordQuotIso_mk]
    exact heq.symm
  · refine ⟨fun ⟨hdom, hq⟩ ↦ ?_, fun ⟨hx, heq⟩ ↦ ?_⟩
    · have hx : I.domainFormula.Realize xv := (I.mem_domain_iff xv).mp hdom
      refine ⟨hx, ?_⟩
      rw [← hq, coordQuotIso_mk, I.toCoordinateInterpretation_interpFun_of_mem hx]
    · have hdom : xv ∈ I.toCoordinateInterpretation.domain := (I.mem_domain_iff xv).mpr hx
      refine ⟨hdom, (coordQuotIso I).injective ?_⟩
      rw [coordQuotIso_mk, I.toCoordinateInterpretation_interpFun_of_mem hx, heq]

end CoordinateQuotientBridge

section TwoSortQuotientTheory

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

universe u₁ v₁ u₂ v₂ w

private def allsNil {S : Type*} {L : MSLanguage S} {α : S → Type*} :
    ∀ {n : ℕ} {s₀ : S}, L.MSBoundedFormula α (List.replicate n s₀) → L.MSBoundedFormula α []
  | 0, _, φ => φ
  | _ + 1, s₀, φ => allsNil (φ.all s₀)

private def bvarVec {S : Type*} :
    ∀ {n : ℕ} {s₀ : S} {Γ : List S}, Fin n → BVar (List.replicate n s₀ ++ Γ) s₀
  | 0, _, _, i => i.elim0
  | _ + 1, _, _, i => Fin.lastCases BVar.zero (fun j ↦ (bvarVec j).succ) i

private def consBVarVec {S : Type*} {M : S → Type*} :
    ∀ {n : ℕ} {s₀ : S} {Γ : List S},
      (Fin n → M s₀) → (∀ ⦃s⦄, BVar Γ s → M s) → ∀ ⦃s⦄, BVar (List.replicate n s₀ ++ Γ) s → M s
  | 0, _, _, _, xs, _, u => xs u
  | n + 1, _, _, ys, xs, _, u =>
    BVar.cons (ys (Fin.last n)) (consBVarVec (fun i ↦ ys i.castSucc) xs) u

private lemma consBVarVec_bvarVec {S : Type*} {M : S → Type*} :
    ∀ {n : ℕ} {s₀ : S} {Γ : List S} (ys : Fin n → M s₀) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
      (i : Fin n), consBVarVec ys xs (bvarVec i) = ys i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, _, _, ys, xs, i =>
    Fin.lastCases (by simp [bvarVec, consBVarVec])
      (fun j ↦ by simp only [bvarVec, consBVarVec, Fin.lastCases_castSucc, BVar.cons_succ]
                  exact consBVarVec_bvarVec _ xs j) i

private lemma consBVarVec_snoc {S : Type*} {M : S → Type*} {n : ℕ} {s₀ : S} {Γ : List S}
    (ys : Fin n → M s₀) (a : M s₀) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    consBVarVec (Fin.snoc ys a) xs = BVar.cons a (consBVarVec ys xs) := by
  funext s u; cases u with
  | zero => simp [consBVarVec]
  | succ w => simp only [consBVarVec, BVar.cons_succ]; congr 1; funext i; simp

private lemma realize_alls_replicate {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} {s₀ : S} {Γ : List S} (v : ∀ s, α s → M s) :
    ∀ {n : ℕ} (φ : L.MSBoundedFormula α (List.replicate n s₀ ++ Γ))
      (xs : ∀ ⦃s⦄, BVar Γ s → M s),
      (φ.alls (List.replicate n s₀)).Realize v xs ↔
        ∀ ys : Fin n → M s₀, φ.Realize v (consBVarVec ys xs)
  | 0, _, _ => ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | n + 1, φ, xs => by
    simp only [List.replicate_succ, MSBoundedFormula.alls]
    rw [realize_alls_replicate v (φ.all s₀) xs]
    refine ⟨fun h ys ↦ h (fun i ↦ ys i.castSucc) (ys (Fin.last n)),
      fun h ys a ↦ by rw [← consBVarVec_snoc ys a xs]; exact h (Fin.snoc ys a)⟩

private lemma realize_exs_replicate {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} {s₀ : S} {Γ : List S} (v : ∀ s, α s → M s) :
    ∀ {n : ℕ} (φ : L.MSBoundedFormula α (List.replicate n s₀ ++ Γ))
      (xs : ∀ ⦃s⦄, BVar Γ s → M s),
      (φ.exs (List.replicate n s₀)).Realize v xs ↔
        ∃ ys : Fin n → M s₀, φ.Realize v (consBVarVec ys xs)
  | 0, _, _ => ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | n + 1, φ, xs => by
    simp only [List.replicate_succ, MSBoundedFormula.exs]
    rw [realize_exs_replicate v (φ.ex s₀) xs]
    refine ⟨fun ⟨ys, h⟩ ↦ ?_, fun ⟨ys, h⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (MSBoundedFormula.realize_ex).mp h
      exact ⟨Fin.snoc ys a, by rwa [consBVarVec_snoc]⟩
    · refine ⟨fun i ↦ ys i.castSucc, (MSBoundedFormula.realize_ex).mpr ⟨ys (Fin.last n), ?_⟩⟩
      rw [← consBVarVec_snoc]
      have hys : Fin.snoc (fun i ↦ ys i.castSucc) (ys (Fin.last n)) = ys := Fin.snoc_init_self ys
      rwa [hys]

private lemma realize_allsNil_replicate {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} {s₀ : S} (v : ∀ s, α s → M s) :
    ∀ {n : ℕ} (φ : L.MSBoundedFormula α (List.replicate n s₀)),
      (allsNil φ).Realize v BVar.elimNil ↔
        ∀ ys : Fin n → M s₀, φ.Realize v (bvarRepCons (s₀ := s₀) ys)
  | 0, φ => by
    simp only [allsNil]
    refine ⟨fun h ys ↦ ?_, fun h ↦ ?_⟩
    · rwa [BVar.eq_elimNil (bvarRepCons (s₀ := s₀) ys)]
    · have h0 := h Fin.elim0
      rwa [BVar.eq_elimNil (bvarRepCons (s₀ := s₀) Fin.elim0)] at h0
  | n + 1, φ => by
    simp only [allsNil]
    rw [realize_allsNil_replicate v (φ.all s₀)]
    refine ⟨fun h ys ↦ ?_, fun h ys a ↦ ?_⟩
    · have ha := h (fun i ↦ ys i.castSucc) (ys (Fin.last n))
      rw [← bvarRepCons_snoc] at ha
      have hys : Fin.snoc (fun i ↦ ys i.castSucc) (ys (Fin.last n)) = ys := Fin.snoc_init_self ys
      rwa [hys] at ha
    · rw [← bvarRepCons_snoc a ys]
      exact h (Fin.snoc ys a)

private lemma bvar_inrAppend_zero {S : Type*} {M : S → Type*} {s₀ s₁ : S}
    {Γ : List S} (a : M s₁) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ∀ (n : ℕ) (ys : Fin n → M s₀),
      consBVarVec ys (BVar.cons a xs) (BVar.inrAppend (List.replicate n s₀) BVar.zero) = a
  | 0, _ => rfl
  | _ + 1, _ => by
    simp only [List.replicate_succ, BVar.inrAppend_cons, consBVarVec, BVar.cons_succ]
    exact bvar_inrAppend_zero a xs _ _

private lemma bvar_inrAppend_vec {S : Type*} {M : S → Type*} {s₀ : S}
    {Γ : List S} (zs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ∀ (n : ℕ) (ys : Fin n → M s₀) {s : S} (u : BVar Γ s),
      consBVarVec ys zs (BVar.inrAppend (List.replicate n s₀) u) = zs u
  | 0, _, _, _ => rfl
  | _ + 1, ys, _, u => by
    simp only [List.replicate_succ, BVar.inrAppend_cons, consBVarVec, BVar.cons_succ]
    exact bvar_inrAppend_vec zs _ (fun i ↦ ys i.castSucc) u

private lemma cast_realize_msTerm {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} (v : ∀ s, α s → M s) {s₁ s₂ : S} (h : s₁ = s₂)
    (t : L.MSTerm α s₁) :
    (cast (congrArg (L.MSTerm α) h) t).realize v = cast (congrArg M h) (t.realize v) := by
  cases h; rfl

private lemma realize_projCons_vars {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {Γ : List Bool} (v : ∀ s, Empty → M s) (ys : ∀ ⦃s⦄, BVar Γ s → M s)
    (xs : Fin d → BVar Γ false) (q : BVar Γ true) :
    (fun i : Fin (d + 1) ↦
      (projCons (M := (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ Empty ⊕ BVar Γ r))
        (fun j ↦ MSTerm.var (Sum.inr (xs j))) (MSTerm.var (Sum.inr q)) i).realize
        (fun s ↦ Sum.elim (v s) (@ys s))) =
      projCons (fun j ↦ ys (xs j)) (ys q) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [projCons, Fin.lastCases_last]
    exact cast_realize_msTerm _
      (Fin.snoc_last (α := fun _ ↦ Bool) true (fun _ ↦ false)).symm _
  · simp only [projCons, Fin.lastCases_castSucc]
    exact cast_realize_msTerm _
      (Fin.snoc_castSucc (α := fun _ ↦ Bool) true (fun _ ↦ false) j).symm _

private def projAtom {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} (d : ℕ)
    {Γ : List Bool} (xs : Fin d → BVar Γ false) (q : BVar Γ true) :
    (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (fun _ ↦ Empty) Γ :=
  MSBoundedFormula.rel TwoSortRel.proj
    (projCons (M := (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ Empty ⊕ BVar Γ r))
      (fun i ↦ MSTerm.var (Sum.inr (xs i))) (MSTerm.var (Sum.inr q)))

private lemma realize_projAtom {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {Γ : List Bool} (v : ∀ s, Empty → M s) (ys : ∀ ⦃s⦄, BVar Γ s → M s)
    (xs : Fin d → BVar Γ false) (q : BVar Γ true) :
    (projAtom (L₂ := L₂) (L₁ := L₁) d xs q).Realize v ys ↔
      projCons (fun i ↦ ys (xs i)) (ys q) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj := by
  change (fun i ↦ _) ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj ↔ _
  exact iff_of_eq (congrArg (· ∈ _) (realize_projCons_vars v ys xs q))

private def embedBaseIntoContext {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} (d : ℕ)
    {α : Type*} {Γ : List Bool} (b : α → BVar Γ false) (φ : L₂.Formula α) :
    (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (fun _ ↦ Empty) Γ :=
  (embedBaseFormula L₂ L₁ d φ).mapVars (β := fun _ ↦ Empty) (Δ := Γ)
    (fun ⦃s⦄ ↦ match s with
      | false => fun x ↦ match x with
        | Sum.inl a => Sum.inr (b a)
        | Sum.inr u => nomatch u
      | true => fun x ↦ match x with
        | Sum.inl e => e.elim
        | Sum.inr u => nomatch u)

private lemma realize_embedBaseIntoContext {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Type*} {Γ : List Bool} (b : α → BVar Γ false) (φ : L₂.Formula α)
    (v : ∀ s, Empty → M s) (ys : ∀ ⦃s⦄, BVar Γ s → M s) :
    (embedBaseIntoContext (L₁ := L₁) d b φ).Realize v ys ↔
      @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
        (twoSortBaseStructure L₂ L₁ d M) α 0 φ (fun a ↦ ys (b a)) default := by
  rw [embedBaseIntoContext, MSBoundedFormula.realize_mapVars]
  have hnil : bvarRepCons (s₀ := false) (M := M) (default : Fin 0 → M false) = BVar.elimNil :=
    BVar.eq_elimNil _
  have hreal := realize_embedBaseBoundedFormula (L₂ := L₂) (L₁ := L₁) (d := d) (M := M)
    (fun s ↦ match s with | false => fun a ↦ ys (b a) | true => fun e ↦ e.elim)
    φ (default : Fin 0 → M false)
  rw [hnil] at hreal
  refine (iff_of_eq ?_).trans hreal
  congr 1
  · funext s x
    cases s with
    | false => rfl
    | true => exact x.elim
  · exact BVar.eq_elimNil _

private def twoSortDomainSoundSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  ((projAtom d bvarVec (BVar.inrAppend (List.replicate d false) BVar.zero)) ⟹
      embedBaseIntoContext d bvarVec S.domFormula).alls (List.replicate d false) |>.all true

private def twoSortTotalitySentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  let xVar : Fin d → BVar (List.replicate d false) false := (bvarReplicateEquivFin false d).symm
  let xVar' : Fin d → BVar (true :: List.replicate d false) false := fun i ↦ (xVar i).succ
  allsNil (embedBaseIntoContext d xVar S.domFormula ⟹
    (projAtom (L₂ := L₂) (L₁ := L₁) d xVar' BVar.zero).ex true)

private def twoSortSurjSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  ((embedBaseIntoContext d bvarVec S.domFormula ⊓
      projAtom (L₂ := L₂) (L₁ := L₁) d bvarVec
        (BVar.inrAppend (List.replicate d false) BVar.zero)).exs
    (List.replicate d false)).all true

private def twoSortEqKernelSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : (twoSortQuotLang L₂ L₁ d).MSSentence :=
  let Γ : List Bool := List.replicate (2 * d) false ++ List.replicate 2 true
  let x₁ : Fin d → BVar Γ false := fun j ↦ bvarVec (finProdFinEquiv ((0 : Fin 2), j))
  let x₂ : Fin d → BVar Γ false := fun j ↦ bvarVec (finProdFinEquiv ((1 : Fin 2), j))
  let qVar : Fin 2 → BVar Γ true := fun k ↦
    BVar.inrAppend (List.replicate (2 * d) false) ((bvarReplicateEquivFin true 2).symm k)
  let hyp := projAtom (L₂ := L₂) (L₁ := L₁) d x₁ (qVar 0) ⊓
    projAtom (L₂ := L₂) (L₁ := L₁) d x₂ (qVar 1)
  let eqQ : (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (fun _ ↦ Empty) Γ :=
    MSBoundedFormula.equal (MSTerm.var (Sum.inr (qVar 0))) (MSTerm.var (Sum.inr (qVar 1)))
  let eqE := embedBaseIntoContext (L₁ := L₁) d
    (fun p : Fin 2 × Fin d ↦ bvarVec (finProdFinEquiv p)) S.eqFormula
  allsNil ((hyp ⟹ (eqQ ⇔ eqE)).alls (List.replicate (2 * d) false))

private def twoSortFunCompatSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (f : L₁.Functions m) :
    (twoSortQuotLang L₂ L₁ d).MSSentence :=
  let Γ : List Bool := List.replicate ((m + 1) * d) false ++ List.replicate (m + 1) true
  let zVar : Fin m → Fin d → BVar Γ false := fun i j ↦ bvarVec (finProdFinEquiv (i.castSucc, j))
  let yVar : Fin d → BVar Γ false := fun j ↦ bvarVec (finProdFinEquiv (Fin.last m, j))
  let qVar : Fin m → BVar Γ true := fun i ↦
    BVar.inrAppend (List.replicate ((m + 1) * d) false)
      ((bvarReplicateEquivFin true (m + 1)).symm i.castSucc)
  let qyVar : BVar Γ true :=
    BVar.inrAppend (List.replicate ((m + 1) * d) false)
      ((bvarReplicateEquivFin true (m + 1)).symm (Fin.last m))
  let hyp := MSBoundedFormula.listInf (List.ofFn fun i : Fin m ↦
      projAtom (L₂ := L₂) (L₁ := L₁) d (zVar i) (qVar i)) ⊓
    projAtom (L₂ := L₂) (L₁ := L₁) d yVar qyVar
  let lhs : (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (fun _ ↦ Empty) Γ :=
    MSBoundedFormula.equal
      (MSTerm.func (TwoSortFunc.quot f) (fun i ↦ MSTerm.var (Sum.inr (qVar i))))
      (MSTerm.var (Sum.inr qyVar))
  let rhs := embedBaseIntoContext (L₁ := L₁) d
    (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
      match p.1 with | Sum.inl i => zVar i p.2 | Sum.inr _ => yVar p.2)
    (S.funFormula f)
  allsNil ((hyp ⟹ (lhs ⇔ rhs)).alls (List.replicate ((m + 1) * d) false))

private def twoSortRelCompatSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (R : L₁.Relations m) :
    (twoSortQuotLang L₂ L₁ d).MSSentence :=
  let Γ : List Bool := List.replicate (m * d) false ++ List.replicate m true
  let zVar : Fin m → Fin d → BVar Γ false := fun i j ↦ bvarVec (finProdFinEquiv (i, j))
  let qVar : Fin m → BVar Γ true := fun i ↦
    BVar.inrAppend (List.replicate (m * d) false) ((bvarReplicateEquivFin true m).symm i)
  let hyp := MSBoundedFormula.listInf (List.ofFn fun i : Fin m ↦
    projAtom (L₂ := L₂) (L₁ := L₁) d (zVar i) (qVar i))
  let lhs : (twoSortQuotLang L₂ L₁ d).MSBoundedFormula (fun _ ↦ Empty) Γ :=
    MSBoundedFormula.rel (TwoSortRel.quot R) (fun i ↦ MSTerm.var (Sum.inr (qVar i)))
  let rhs := embedBaseIntoContext (L₁ := L₁) d (fun p : Fin m × Fin d ↦ zVar p.1 p.2)
    (S.relFormula R)
  allsNil ((hyp ⟹ (lhs ⇔ rhs)).alls (List.replicate (m * d) false))

/-- Canonical two-sorted quotient theory extending `T₂` on sort `false` with the
definable quotient axioms for `S` and `TwoSortRel.proj`. -/
def twoSortQuotTheory {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory) :
    (twoSortQuotLang L₂ L₁ d).MSTheory :=
  (embedBaseSentence L₂ L₁ d '' T₂) ∪
    { twoSortDomainSoundSentence S, twoSortTotalitySentence S,
      twoSortSurjSentence S, twoSortEqKernelSentence S } ∪
    (Set.range (fun p : Σ m, L₁.Functions m ↦ twoSortFunCompatSentence S p.2)) ∪
    (Set.range (fun p : Σ m, L₁.Relations m ↦ twoSortRelCompatSentence S p.2))

private lemma models_twoSortDomainSound {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d) (M : Bool → Type w)
    [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortDomainSoundSentence S ↔
      ∀ (xv : Fin d → M false) (q : M true),
        projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
          (twoSortBaseStructure L₂ L₁ d M) _ 0 S.domFormula xv default := by
  rw [MSSentence.realize_iff, twoSortDomainSoundSentence, MSBoundedFormula.realize_all]
  simp only [realize_alls_replicate, MSBoundedFormula.realize_imp, realize_projAtom,
    realize_embedBaseIntoContext, consBVarVec_bvarVec, bvar_inrAppend_zero]
  exact ⟨fun h xv q ↦ h q xv, fun h q xv ↦ h xv q⟩

private lemma models_twoSortTotality {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (M : Bool → Type w)
    [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortTotalitySentence S ↔
      ∀ (xv : Fin d → M false),
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
          (twoSortBaseStructure L₂ L₁ d M) _ 0 S.domFormula xv default →
        ∃ q : M true,
          projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj := by
  rw [MSSentence.realize_iff, twoSortTotalitySentence, realize_allsNil_replicate]
  refine forall_congr' fun xv ↦ ?_
  rw [MSBoundedFormula.realize_imp, realize_embedBaseIntoContext, MSBoundedFormula.realize_ex]
  simp only [bvarRepCons_ofFin, realize_projAtom]
  have h1 (q : M true) : (fun i : Fin d ↦
      BVar.cons q (bvarRepCons (s₀ := false) xv) ((bvarReplicateEquivFin false d).symm i).succ) =
      xv := funext fun i ↦ bvarRepCons_ofFin xv i
  refine imp_congr Iff.rfl (exists_congr fun q ↦ ?_)
  rw [h1 q]; exact Iff.rfl

private lemma models_twoSortSurj {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (M : Bool → Type w)
    [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortSurjSentence S ↔
      ∀ (q : M true), ∃ xv : Fin d → M false,
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
          (twoSortBaseStructure L₂ L₁ d M) _ 0 S.domFormula xv default ∧
        projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj := by
  rw [MSSentence.realize_iff, twoSortSurjSentence, MSBoundedFormula.realize_all]
  refine forall_congr' fun q ↦ ?_
  rw [realize_exs_replicate]
  refine exists_congr fun xv ↦ ?_
  simp only [MSBoundedFormula.realize_inf, realize_embedBaseIntoContext, realize_projAtom,
    consBVarVec_bvarVec, bvar_inrAppend_zero]

private lemma models_twoSortEqKernel {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (M : Bool → Type w)
    [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortEqKernelSentence S ↔
      ∀ (xv yv : Fin d → M false) (q₁ q₂ : M true),
        projCons xv q₁ ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        projCons yv q₂ ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        (q₁ = q₂ ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
            (twoSortBaseStructure L₂ L₁ d M) _ 0 S.eqFormula
            (Function.uncurry (Fin.cases xv (fun _ ↦ yv))) default) := by
  rw [MSSentence.realize_iff, twoSortEqKernelSentence, realize_allsNil_replicate]
  simp only [realize_alls_replicate, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    realize_projAtom, MSBoundedFormula.realize_iff, MSBoundedFormula.realize_equal,
    MSTerm.realize_var, Sum.elim_inr, realize_embedBaseIntoContext,
    bvar_inrAppend_vec, bvarRepCons_ofFin, consBVarVec_bvarVec]
  constructor
  · intro h xv yv q₁ q₂ hp₁ hp₂
    let xys : Fin (2 * d) → M false :=
      fun idx ↦ Fin.cases xv (fun _ ↦ yv) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have h' := h (Fin.cases q₁ (fun _ ↦ q₂)) xys
    have h0 : (fun j : Fin d ↦ xys (finProdFinEquiv (0, j))) = xv :=
      funext fun j ↦ by dsimp only [xys]; rw [Equiv.symm_apply_apply]; rfl
    have h1 : (fun j : Fin d ↦ xys (finProdFinEquiv (1, j))) = yv :=
      funext fun j ↦ by dsimp only [xys]; rw [Equiv.symm_apply_apply]; rfl
    have hxy : (fun p : Fin 2 × Fin d ↦ xys (finProdFinEquiv p)) =
        Function.uncurry (Fin.cases xv (fun _ ↦ yv)) :=
      funext fun ⟨i, j⟩ ↦ by dsimp only [xys]; rw [Equiv.symm_apply_apply]; rfl
    rw [h0, h1, hxy] at h'; exact h' ⟨hp₁, hp₂⟩
  · intro h qs xys ⟨hp₁, hp₂⟩
    have hxy : (fun p : Fin 2 × Fin d ↦ xys (finProdFinEquiv p)) =
        Function.uncurry (Fin.cases (fun j ↦ xys (finProdFinEquiv (0, j)))
          (fun _ j ↦ xys (finProdFinEquiv (1, j)))) :=
      funext fun ⟨i, _⟩ ↦ Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    rw [hxy]; exact h _ _ (qs 0) (qs 1) hp₁ hp₂

private lemma models_twoSortFunCompat {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (f : L₁.Functions m)
    (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortFunCompatSentence S f ↔
      ∀ (zv : Fin m → Fin d → M false) (yv : Fin d → M false)
        (q : Fin m → M true) (qy : M true),
        (∀ i, projCons (zv i) (q i) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) →
        projCons yv qy ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        (@FirstOrder.Language.Structure.funMap L₁ (M true)
            (twoSortQuotStructure L₂ L₁ d M) m f q = qy ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
            (twoSortBaseStructure L₂ L₁ d M) _ 0 (S.funFormula f)
            (Function.uncurry (Sum.elim zv (fun _ ↦ yv))) default) := by
  rw [MSSentence.realize_iff, twoSortFunCompatSentence, realize_allsNil_replicate]
  simp only [realize_alls_replicate, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_projAtom, MSBoundedFormula.realize_iff,
    MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr,
    realize_embedBaseIntoContext, bvar_inrAppend_vec, bvarRepCons_ofFin, consBVarVec_bvarVec]
  constructor
  · intro h zv yv q qy hqz hqy
    let zys : Fin ((m + 1) * d) → M false :=
      fun idx ↦ Fin.lastCases yv zv (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have h' := h (Fin.snoc q qy) zys
    have hz (i : Fin m) : (fun j : Fin d ↦ zys (finProdFinEquiv (i.castSucc, j))) = zv i :=
      funext fun j ↦ by dsimp only [zys]; rw [Equiv.symm_apply_apply]; simp
    have hy : (fun j : Fin d ↦ zys (finProdFinEquiv (Fin.last m, j))) = yv :=
      funext fun j ↦ by dsimp only [zys]; rw [Equiv.symm_apply_apply]; simp
    have hfun : (fun a : (Fin m ⊕ Fin 1) × Fin d ↦
        consBVarVec zys (bvarRepCons (s₀ := true) (Fin.snoc q qy))
          (match a.1 with
          | Sum.inl i => bvarVec (finProdFinEquiv (i.castSucc, a.2))
          | Sum.inr _ => bvarVec (finProdFinEquiv (Fin.last m, a.2)))) =
        Function.uncurry (Sum.elim zv (fun _ ↦ yv)) := by
      ext ⟨i | _, j⟩
      · exact (consBVarVec_bvarVec _ _ _).trans (congrFun (hz i) j)
      · exact (consBVarVec_bvarVec _ _ _).trans (congrFun hy j)
    simp_rw [hz, hy, Fin.snoc_castSucc, Fin.snoc_last, hfun] at h'
    have h'' := h' ⟨hqz, hqy⟩
    change MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (M := M) (TwoSortFunc.quot f)
        (fun i ↦ _) = qy ↔ _ at h''
    simp only [MSTerm.realize_var, Sum.elim_inr, bvar_inrAppend_vec, bvarRepCons_ofFin,
      Fin.snoc_castSucc] at h''
    exact h''
  · intro h qs zys ⟨hqz, hqy⟩
    have hfun : (fun a : (Fin m ⊕ Fin 1) × Fin d ↦
        consBVarVec zys (bvarRepCons (s₀ := true) qs)
          (match a.1 with
          | Sum.inl i => bvarVec (finProdFinEquiv (i.castSucc, a.2))
          | Sum.inr _ => bvarVec (finProdFinEquiv (Fin.last m, a.2)))) =
        Function.uncurry (Sum.elim
          (fun i j ↦ zys (finProdFinEquiv (i.castSucc, j)))
          (fun _ j ↦ zys (finProdFinEquiv (Fin.last m, j)))) := by
      ext ⟨i | _, j⟩ <;> simp only [consBVarVec_bvarVec] <;> rfl
    have hres := h (fun i j ↦ zys (finProdFinEquiv (i.castSucc, j)))
      (fun j ↦ zys (finProdFinEquiv (Fin.last m, j)))
      (fun i ↦ qs i.castSucc) (qs (Fin.last m)) hqz hqy
    change MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (M := M) (TwoSortFunc.quot f)
        (fun i ↦ _) = qs (Fin.last m) ↔ _
    simp only [MSTerm.realize_var, Sum.elim_inr, bvar_inrAppend_vec, bvarRepCons_ofFin, hfun]
    exact hres

private lemma models_twoSortRelCompat {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (R : L₁.Relations m)
    (M : Bool → Type w) [(twoSortQuotLang L₂ L₁ d).MSStructure M] :
    M ⊨ twoSortRelCompatSentence S R ↔
      ∀ (zv : Fin m → Fin d → M false) (q : Fin m → M true),
        (∀ i, projCons (zv i) (q i) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) →
        (@FirstOrder.Language.Structure.RelMap L₁ (M true)
            (twoSortQuotStructure L₂ L₁ d M) m R q ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M false)
            (twoSortBaseStructure L₂ L₁ d M) _ 0 (S.relFormula R)
            (Function.uncurry zv) default) := by
  rw [MSSentence.realize_iff, twoSortRelCompatSentence, realize_allsNil_replicate]
  simp only [realize_alls_replicate, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_projAtom, MSBoundedFormula.realize_iff,
    realize_embedBaseIntoContext, bvar_inrAppend_vec, bvarRepCons_ofFin, consBVarVec_bvarVec]
  constructor
  · intro h zv q hqz
    let zs : Fin (m * d) → M false :=
      fun idx ↦ zv (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have h' := h q zs
    have hz (i : Fin m) : (fun j : Fin d ↦ zs (finProdFinEquiv (i, j))) = zv i :=
      funext fun j ↦ by dsimp only [zs]; rw [Equiv.symm_apply_apply]
    have hrel : (fun p : Fin m × Fin d ↦ zs (finProdFinEquiv p)) = Function.uncurry zv := by
      ext ⟨i, j⟩; dsimp only [zs]; rw [Equiv.symm_apply_apply]; rfl
    have hq' : (fun i : Fin m ↦
        (MSTerm.var (Sum.inr (BVar.inrAppend (List.replicate (m * d) false)
          ((bvarReplicateEquivFin true m).symm i))) :
          (twoSortQuotLang L₂ L₁ d).MSTerm _ true).realize
            (fun s ↦ Sum.elim Empty.elim
              (consBVarVec zs (bvarRepCons (s₀ := true) q) (s := s)))) =
        q := by
      funext i
      simp only [MSTerm.realize_var, Sum.elim_inr, bvar_inrAppend_vec, bvarRepCons_ofFin]
    simp_rw [hz, hrel] at h'
    have h'' := h' hqz
    change (fun i ↦ _) ∈
      MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (M := M) (TwoSortRel.quot R) ↔ _ at h''
    rwa [hq'] at h''
  · intro h q zs hqz
    have hq' : (fun i : Fin m ↦
        (MSTerm.var (Sum.inr (BVar.inrAppend (List.replicate (m * d) false)
          ((bvarReplicateEquivFin true m).symm i))) :
          (twoSortQuotLang L₂ L₁ d).MSTerm _ true).realize
            (fun s ↦ Sum.elim Empty.elim
              (consBVarVec zs (bvarRepCons (s₀ := true) q) (s := s)))) =
        q := by
      funext i
      simp only [MSTerm.realize_var, Sum.elim_inr, bvar_inrAppend_vec, bvarRepCons_ofFin]
    change (fun i ↦ _) ∈
      MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (M := M) (TwoSortRel.quot R) ↔ _
    rw [hq']
    exact h (fun i j ↦ zs (finProdFinEquiv (i, j))) q hqz

/-- Semantic characterization of models of `twoSortQuotTheory S T₂`. -/
theorem models_twoSortQuotTheory_iff {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}}
    {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory)
    (M : MSStruct (twoSortQuotLang L₂ L₁ d)) :
    M.Models (twoSortQuotTheory S T₂) ↔
      (@FirstOrder.Language.Theory.Model L₂ (M.carrier false)
        (twoSortBaseStructure L₂ L₁ d M.carrier) T₂) ∧
      (∀ (xv : Fin d → M.carrier false) (q : M.carrier true),
        projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
          (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 S.domFormula xv default) ∧
      (∀ (xv : Fin d → M.carrier false),
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
          (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 S.domFormula xv default →
        ∃ q : M.carrier true,
          projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) ∧
      (∀ (q : M.carrier true), ∃ xv : Fin d → M.carrier false,
        @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
          (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 S.domFormula xv default ∧
        projCons xv q ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) ∧
      (∀ (xv yv : Fin d → M.carrier false) (q₁ q₂ : M.carrier true),
        projCons xv q₁ ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        projCons yv q₂ ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        (q₁ = q₂ ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
            (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 S.eqFormula
            (Function.uncurry (Fin.cases xv (fun _ ↦ yv))) default)) ∧
      (∀ {m : ℕ} (f : L₁.Functions m) (zv : Fin m → Fin d → M.carrier false)
        (yv : Fin d → M.carrier false) (q : Fin m → M.carrier true) (qy : M.carrier true),
        (∀ i, projCons (zv i) (q i) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) →
        projCons yv qy ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
        (@FirstOrder.Language.Structure.funMap L₁ (M.carrier true)
            (twoSortQuotStructure L₂ L₁ d M.carrier) m f q = qy ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
            (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 (S.funFormula f)
            (Function.uncurry (Sum.elim zv (fun _ ↦ yv))) default)) ∧
      (∀ {m : ℕ} (R : L₁.Relations m) (zv : Fin m → Fin d → M.carrier false)
        (q : Fin m → M.carrier true),
        (∀ i, projCons (zv i) (q i) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) →
        (@FirstOrder.Language.Structure.RelMap L₁ (M.carrier true)
            (twoSortQuotStructure L₂ L₁ d M.carrier) m R q ↔
          @FirstOrder.Language.BoundedFormula.Realize L₂ (M.carrier false)
            (twoSortBaseStructure L₂ L₁ d M.carrier) _ 0 (S.relFormula R)
            (Function.uncurry zv) default)) := by
  let _ := twoSortBaseStructure L₂ L₁ d M.carrier
  rw [MSStruct.models_iff]
  simp only [twoSortQuotTheory, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [FirstOrder.Language.Theory.model_iff]
      intro φ hφ
      exact (realize_embedBaseSentence M.carrier φ).mp (h _ (Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))))
    · exact (models_twoSortDomainSound S M.carrier).mp (h _ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
    · exact (models_twoSortTotality S M.carrier).mp
        (h _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
    · exact (models_twoSortSurj S M.carrier).mp
        (h _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact (models_twoSortEqKernel S M.carrier).mp
        (h _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · intro m f
      exact (models_twoSortFunCompat S f M.carrier).mp (h _ (Or.inl (Or.inr ⟨⟨m, f⟩, rfl⟩)))
    · intro m R; exact (models_twoSortRelCompat S R M.carrier).mp (h _ (Or.inr ⟨⟨m, R⟩, rfl⟩))
  · rintro ⟨hT₂, hdom, htot, hsurj, heq, hfun, hrel⟩ ψ hψ
    rcases hψ with (((⟨φ, hφ, rfl⟩ | (rfl | rfl | rfl | rfl)) | ⟨⟨m, f⟩, rfl⟩) | ⟨⟨m, R⟩, rfl⟩)
    · exact (realize_embedBaseSentence M.carrier φ).mpr
        (FirstOrder.Language.Theory.realize_sentence_of_mem T₂ hφ)
    · exact (models_twoSortDomainSound S M.carrier).mpr hdom
    · exact (models_twoSortTotality S M.carrier).mpr htot
    · exact (models_twoSortSurj S M.carrier).mpr hsurj
    · exact (models_twoSortEqKernel S M.carrier).mpr heq
    · exact (models_twoSortFunCompat S f M.carrier).mpr (hfun f)
    · exact (models_twoSortRelCompat S R M.carrier).mpr (hrel R)

end TwoSortQuotientTheory

section NonDegenerateWitness

open FirstOrder FirstOrder.Language FirstOrder.MSLanguage

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Concrete non-degenerate satisfiability witness for `twoSortCoordMSStruct` and
`models_twoSortQuotTheory_iff`: the `d = 1` modular ring interpretation `ZMod 9 → ZMod 3` yields
a two-sorted coordinate quotient structure modeling
`twoSortQuotTheory (SyntacticInterpretation.mulNatRingInterp 3).toSyntacticInterpretationD
  (Language.ring.completeTheory (ZMod 9))` with non-injective projection (`![0] ≠ ![3]` map to
the same quotient class) and nontrivial quotient sort. -/
private theorem twoSortCoordMSStruct_mulNatRing_witness :
    let S := (SyntacticInterpretation.mulNatRingInterp 3).toSyntacticInterpretationD
    let hS := SyntacticInterpretation.interprets_mulNatRingInterp_zmod_nine_three
      |>.interprets_toSyntacticInterpretationD
    let M₂ := twoSortCoordMSStruct hS.toEmptyInterpretation
    M₂.Models (twoSortQuotTheory S (Language.ring.completeTheory (ZMod 9))) ∧
      (∃ (q : M₂.carrier true) (x y : Fin 1 → ZMod 9), x ≠ y ∧
        projCons x q ∈ @MSStructure.relMap Bool
          (twoSortQuotLang Language.ring Language.ring 1) M₂.carrier M₂.struc 2 _
          TwoSortRel.proj ∧
        projCons y q ∈ @MSStructure.relMap Bool
          (twoSortQuotLang Language.ring Language.ring 1) M₂.carrier M₂.struc 2 _
          TwoSortRel.proj) ∧
      Nontrivial (M₂.carrier true) := by
  let S := (SyntacticInterpretation.mulNatRingInterp 3).toSyntacticInterpretationD
  let π : (Fin 1 → ZMod 9) → ZMod 3 := fun x ↦ ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3) (x 0)
  have hS : S.Interprets (ZMod 9) (ZMod 3) π :=
    SyntacticInterpretation.interprets_mulNatRingInterp_zmod_nine_three
      |>.interprets_toSyntacticInterpretationD
  let I := hS.toEmptyInterpretation
  let M₂ := twoSortCoordMSStruct I
  let _ := coordQuotStructure I
  let _ : (twoSortQuotLang Language.ring Language.ring 1).MSStructure M₂.carrier := M₂.struc
  let _ : Language.ring.Structure (M₂.carrier false) :=
    twoSortBaseStructure Language.ring Language.ring 1 M₂.carrier
  have hdom_iff : ∀ xv : Fin 1 → ZMod 9,
      xv ∈ I.toCoordinateInterpretation.domain ↔ S.domFormula.Realize xv default := fun xv ↦
    (I.toCoordinateInterpretation_domain ▸ hS.mem_toEmptyInterpretation_domain_iff xv).trans
      (S.mem_domSet_iff xv)
  have hpi : ∀ (xv : Fin 1 → ZMod 9) (hx : xv ∈ I.toCoordinateInterpretation.domain),
      coordQuotIso I (Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨xv, hx⟩) = π xv :=
    fun xv hx ↦ by
      rw [coordQuotIso_mk, I.toCoordinateInterpretation_interpFun_of_mem
        ((I.mem_domain_iff xv).mp (I.toCoordinateInterpretation_domain ▸ hx))]
      rfl
  refine ⟨(models_twoSortQuotTheory_iff S _ M₂).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Language.Theory.model_iff _).mpr fun _ h ↦ h
  · intro xv q hproj
    exact (hdom_iff xv).mp ((twoSortCoordStruct_proj_iff I xv q).mp hproj).1
  · intro xv hx
    have hx' := (hdom_iff xv).mpr hx
    exact ⟨Quotient.mk _ ⟨xv, hx'⟩, (twoSortCoordStruct_proj_iff I xv _).mpr ⟨hx', rfl⟩⟩
  · intro q
    obtain ⟨⟨xv, hx⟩, hqx⟩ := Quotient.exists_rep q
    exact ⟨xv, (hdom_iff xv).mp hx, (twoSortCoordStruct_proj_iff I xv q).mpr ⟨hx, hqx⟩⟩
  · intro xv yv q₁ q₂ hp₁ hp₂
    obtain ⟨hx, rfl⟩ := (twoSortCoordStruct_proj_iff I xv q₁).mp hp₁
    obtain ⟨hy, hq2⟩ := (twoSortCoordStruct_proj_iff I yv q₂).mp hp₂
    rw [← hq2]
    have heq₁ : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨xv, hx⟩ =
        Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨yv, hy⟩ ↔ π xv = π yv := by
      rw [← (coordQuotIso I).injective.eq_iff, hpi xv hx, hpi yv hy]
    exact heq₁.trans (hS.eqFormula_iff ((S.mem_domSet_iff xv).mpr ((hdom_iff xv).mp hx))
      ((S.mem_domSet_iff yv).mpr ((hdom_iff yv).mp hy))).symm
  · intro m f zv yv q qy hqz hqy
    choose hz hqeq using fun i ↦ (twoSortCoordStruct_proj_iff I (zv i) (q i)).mp (hqz i)
    obtain ⟨hy, hqyeq⟩ := (twoSortCoordStruct_proj_iff I yv qy).mp hqy
    let q' : Fin m → Quotient I.toCoordinateInterpretation.kernelSetoid := q
    let qy' : Quotient I.toCoordinateInterpretation.kernelSetoid := qy
    let zv' : Fin m → Fin 1 → ZMod 9 := zv
    let yv' : Fin 1 → ZMod 9 := yv
    have hfunL : (@Language.Structure.funMap Language.ring _
        (twoSortQuotStructure Language.ring Language.ring 1 M₂.carrier) m f q = qy) ↔
        Language.Structure.funMap f (π ∘ zv') = π yv' := by
      change (coordQuotStructure I).funMap f q' = qy' ↔ _
      rw [← (coordQuotIso I).injective.eq_iff, (coordQuotIso I).map_fun]
      have hzq : (⇑(coordQuotIso I) ∘ q') = π ∘ zv' := funext fun i ↦ by
        change coordQuotIso I (q' i) = π (zv' i)
        have hqi : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨zv' i, hz i⟩ = q' i :=
          hqeq i
        rw [← hqi, hpi (zv' i) (hz i)]
      have hqy_eq : coordQuotIso I qy' = π yv' := by
        have hqy' : Quotient.mk I.toCoordinateInterpretation.kernelSetoid ⟨yv', hy⟩ = qy' := hqyeq
        rw [← hqy', hpi yv' hy]
      rw [hzq, hqy_eq]
    exact hfunL.trans (hS.funFormula_iff f zv yv
      (fun i ↦ (S.mem_domSet_iff (zv i)).mpr ((hdom_iff (zv i)).mp (hz i)))
      ((S.mem_domSet_iff yv).mpr ((hdom_iff yv).mp hy))).symm
  · intro m R _ _; exact R.elim
  · have hx0 : (![0] : Fin 1 → ZMod 9) ∈ I.toCoordinateInterpretation.domain := by
      rw [hdom_iff]; exact Language.BoundedFormula.realize_top.mpr trivial
    have hx3 : (![3] : Fin 1 → ZMod 9) ∈ I.toCoordinateInterpretation.domain := by
      rw [hdom_iff]; exact Language.BoundedFormula.realize_top.mpr trivial
    refine ⟨Quotient.mk _ ⟨![0], hx0⟩, ![0], ![3], fun h ↦ by
      have h0 : (0 : ZMod 9) = 3 := congrFun h 0
      exact absurd h0 (by decide),
      (twoSortCoordStruct_proj_iff I ![0] _).mpr ⟨hx0, rfl⟩,
      (twoSortCoordStruct_proj_iff I ![3] _).mpr ⟨hx3, ?_⟩⟩
    rw [← (coordQuotIso I).injective.eq_iff, hpi ![3] hx3, hpi ![0] hx0]
    decide
  · exact (coordQuotIso I).toEquiv.nontrivial

end NonDegenerateWitness

end PaperLib.ModelTheory.Quotient
