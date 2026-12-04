module

public import CslibFrontier.Computability.Complexity.Fagin.Verifier
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.SecondOrder.Existential
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.List.Basic

/-!
# Strict NP (SNP) and Its Descriptive-Complexity Fragments

This module defines the syntax and semantics of Strict NP (`SNP`) over arbitrary relational
first-order languages and its standard fragments: monotone monadic SNP without inequality
(`MMSNP`), its version with inequality (`MMSNPineq`), guarded monotone SNP (`GMSNP`), MMSNP
with guarded inequality (`GMMSNPineq`), and the matrix-partition fragments `GMPARTineq` and
`MPART`.

Every SNP sentence embeds canonically into `Cslib.Logic.ESO.Sentence`, yielding membership of its
query language in `Cslib.Complexity.NP` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). We also provide the disjoint union of relational structures, inverse-homomorphism
closure of monotone SNP without inequality, and Hell's matrix-partition problem with its
`GMPARTineq` encoding and strict separation of `MPART` from `MMSNP`.

## Main definitions

* `PaperLib.Logic.SNP.NegatedConjunct`, `PaperLib.Logic.SNP.Sentence`: SNP syntax, semantics
  (`Sentence.Realize`), canonical embedding `Sentence.toESO`, and query language `Sentence.sat`.
* `PaperLib.Logic.SNP.Sentence.IsMonadic`, `IsMonotone`, `IsWithoutIneq`, `IsMMSNP`,
  `IsMMSNPineq`, `IsGMSNP`, `IsGMMSNPineq`, `IsGMPARTineq`, `IsMPART`, `IsConnected`,
  `IsEnriched`: the standard syntactic fragments of SNP.
* `PaperLib.Logic.SNP.disjointUnionStructure`: disjoint union of relational `L`-structures.
* `PaperLib.Logic.SNP.MatrixPartition`: Hell's graph matrix-partition problem and its
  `GMPARTineq` sentence encoding.

## Main results

* `PaperLib.Logic.SNP.Sentence.realize_toESO`, `PaperLib.Logic.SNP.Sentence.sat_mem_NP`:
  every SNP sentence embeds faithfully into existential second-order logic and lies in `NP`.
* `PaperLib.Logic.SNP.Sentence.realize_of_hom`: monotone SNP without inequality is closed under
  inverse homomorphisms.
* `PaperLib.Logic.SNP.MatrixPartition.realize_toSentence`: exact equivalence between `M`-partition
  of a loopless graph and its `GMPARTineq` sentence.
* `PaperLib.Logic.SNP.exists_mpart_not_equiv_mmsnp`: `MPART` is strictly more expressive than
  `MMSNP`.

## References

* T. Feder and M. Y. Vardi, *The Computational Structure of Monotone Monadic SNP and Constraint
  Satisfaction: A Study through Datalog and Group Theory*, SIAM J. Comput. 28(1), 57–104, 1998,
  doi:10.1137/S0097539794266766.
* P. Hell, *Graph partitions with prescribed patterns*, Eur. J. Comb. 35, 335–353, 2014,
  doi:10.1016/j.ejc.2013.06.043.
-/

public section

universe u v w w'

namespace PaperLib.Logic.SNP

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory
open Cslib.Logic Cslib.Complexity

/-! ### Positive-arity relational languages -/

/-- A relational language whose relation symbols all have positive arity. -/
@[expose]
def IsPositiveRelational (L : Language.{u, v}) : Prop :=
  L.IsRelational ∧ IsEmpty (L.Relations 0)

/-! ### Syntax and semantics of SNP -/

/-- An atomic formula `R(x₁, …, xₙ)` of the input language `L` over variables `Fin width`. -/
@[ext]
structure TauAtom (L : Language.{u, v}) (width : ℕ) where
  /-- The arity of the relation symbol. -/
  arity : ℕ
  /-- The input relation symbol. -/
  rel : L.Relations arity
  /-- The argument variables. -/
  args : Fin arity → Fin width

/-- A literal `R(x̄)` or `¬R(x̄)` of the input language `L`. -/
@[ext]
structure TauLiteral (L : Language.{u, v}) (width : ℕ) where
  /-- The underlying input atom. -/
  atom : TauAtom L width
  /-- `true` for a positive atom `R(x̄)`, `false` for a negated atom `¬R(x̄)`. -/
  positive : Bool

/-- An atomic formula `X(x₁, …, xₖ)` of an existential relation signature. -/
@[ext]
structure SigmaAtom {V : Type} (arity : V → ℕ) (width : ℕ) where
  /-- The existential relation symbol. -/
  rel : V
  /-- The argument variables. -/
  args : Fin (arity rel) → Fin width

/-- A literal `X(x̄)` or `¬X(x̄)` of an existential relation signature. -/
@[ext]
structure SigmaLiteral {V : Type} (arity : V → ℕ) (width : ℕ) where
  /-- The underlying existential atom. -/
  atom : SigmaAtom arity width
  /-- `true` for a positive atom `X(x̄)`, `false` for a negated atom `¬X(x̄)`. -/
  positive : Bool

/-- A single negated conjunct `∀ x̄, ¬(α ∧ β ∧ ε)` of an SNP sentence, where `α` is a
conjunction of input literals, `β` is a conjunction of existential literals, and `ε` is a
conjunction of variable inequalities `xᵢ ≠ xⱼ`. -/
@[ext]
structure NegatedConjunct (L : Language.{u, v}) {V : Type} (arity : V → ℕ) where
  /-- Number of universally quantified first-order variables. -/
  width : ℕ
  /-- Input literals in `α`. -/
  tauLits : List (TauLiteral L width)
  /-- Existential literals in `β`. -/
  sigmaLits : List (SigmaLiteral arity width)
  /-- Variable inequalities `xᵢ ≠ xⱼ` in `ε`. -/
  ineqs : List (Fin width × Fin width)

namespace TauLiteral

/-- Evaluation of an input literal under an assignment `v` in an `L`-structure `M`. -/
@[expose]
def Holds {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    (ℓ : TauLiteral L width) (v : Fin width → M) : Prop :=
  if ℓ.positive then RelMap ℓ.atom.rel (v ∘ ℓ.atom.args)
  else ¬ RelMap ℓ.atom.rel (v ∘ ℓ.atom.args)

@[simp]
theorem holds_pos {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    (a : TauAtom L width) (v : Fin width → M) :
    (TauLiteral.mk a true).Holds v ↔ RelMap a.rel (v ∘ a.args) :=
  Iff.rfl

@[simp]
theorem holds_neg {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    (a : TauAtom L width) (v : Fin width → M) :
    (TauLiteral.mk a false).Holds v ↔ ¬ RelMap a.rel (v ∘ a.args) :=
  Iff.rfl

theorem holds_iff_of_pos {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    {ℓ : TauLiteral L width} (h : ℓ.positive = true) (v : Fin width → M) :
    ℓ.Holds v ↔ RelMap ℓ.atom.rel (v ∘ ℓ.atom.args) := by
  simp [Holds, h]

theorem holds_iff_of_neg {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    {ℓ : TauLiteral L width} (h : ℓ.positive = false) (v : Fin width → M) :
    ℓ.Holds v ↔ ¬ RelMap ℓ.atom.rel (v ∘ ℓ.atom.args) := by
  simp [Holds, h]

theorem holds_congr_val {L : Language.{u, v}} {width : ℕ} {M : Type w} [L.Structure M]
    (ℓ : TauLiteral L width) {v₁ v₂ : Fin width → M}
    (hv : v₁ ∘ ℓ.atom.args = v₂ ∘ ℓ.atom.args) :
    ℓ.Holds v₁ ↔ ℓ.Holds v₂ := by
  cases hp : ℓ.positive <;> simp [Holds, hp, hv]

theorem holds_iff_of_comp_eq {L : Language.{u, v}} {w₁ w₂ : ℕ} {M : Type w} [L.Structure M]
    {a : ℕ} {r : L.Relations a} {args₁ : Fin a → Fin w₁} {args₂ : Fin a → Fin w₂}
    {p : Bool} {v₁ : Fin w₁ → M} {v₂ : Fin w₂ → M}
    (hv : v₁ ∘ args₁ = v₂ ∘ args₂) :
    (TauLiteral.mk ⟨a, r, args₁⟩ p).Holds v₁ ↔ (TauLiteral.mk ⟨a, r, args₂⟩ p).Holds v₂ := by
  cases p <;> simp [Holds, hv]

end TauLiteral

namespace SigmaLiteral

/-- Evaluation of an existential literal under relations `R` and assignment `v`. -/
@[expose]
def Holds {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    (ℓ : SigmaLiteral arity width) (R : ∀ i, Set (Fin (arity i) → M))
    (v : Fin width → M) : Prop :=
  if ℓ.positive then (v ∘ ℓ.atom.args) ∈ R ℓ.atom.rel
  else (v ∘ ℓ.atom.args) ∉ R ℓ.atom.rel

@[simp]
theorem holds_pos {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    (a : SigmaAtom arity width) (R : ∀ i, Set (Fin (arity i) → M)) (v : Fin width → M) :
    (SigmaLiteral.mk a true).Holds R v ↔ (v ∘ a.args) ∈ R a.rel :=
  Iff.rfl

@[simp]
theorem holds_neg {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    (a : SigmaAtom arity width) (R : ∀ i, Set (Fin (arity i) → M)) (v : Fin width → M) :
    (SigmaLiteral.mk a false).Holds R v ↔ (v ∘ a.args) ∉ R a.rel :=
  Iff.rfl

theorem holds_iff_of_pos {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    {ℓ : SigmaLiteral arity width} (h : ℓ.positive = true)
    (R : ∀ i, Set (Fin (arity i) → M)) (v : Fin width → M) :
    ℓ.Holds R v ↔ (v ∘ ℓ.atom.args) ∈ R ℓ.atom.rel := by
  simp [Holds, h]

theorem holds_iff_of_neg {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    {ℓ : SigmaLiteral arity width} (h : ℓ.positive = false)
    (R : ∀ i, Set (Fin (arity i) → M)) (v : Fin width → M) :
    ℓ.Holds R v ↔ (v ∘ ℓ.atom.args) ∉ R ℓ.atom.rel := by
  simp [Holds, h]

theorem holds_congr_val {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type w}
    (ℓ : SigmaLiteral arity width) (R : ∀ i, Set (Fin (arity i) → M))
    {v₁ v₂ : Fin width → M} (hv : v₁ ∘ ℓ.atom.args = v₂ ∘ ℓ.atom.args) :
    ℓ.Holds R v₁ ↔ ℓ.Holds R v₂ := by
  cases hp : ℓ.positive <;> simp [Holds, hp, hv]

theorem holds_iff_of_comp_eq {V : Type} {arity : V → ℕ} {w₁ w₂ : ℕ} {M : Type w}
    {rel : V} {args₁ : Fin (arity rel) → Fin w₁} {args₂ : Fin (arity rel) → Fin w₂}
    {p : Bool} (R : ∀ i, Set (Fin (arity i) → M))
    {v₁ : Fin w₁ → M} {v₂ : Fin w₂ → M} (hv : v₁ ∘ args₁ = v₂ ∘ args₂) :
    (SigmaLiteral.mk ⟨rel, args₁⟩ p).Holds R v₁ ↔
      (SigmaLiteral.mk ⟨rel, args₂⟩ p).Holds R v₂ := by
  cases p <;> simp [Holds, hv]

end SigmaLiteral

namespace NegatedConjunct

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ}

/-- The unnegated body `α ∧ β ∧ ε` of a negated conjunct holds at assignment `v`. -/
@[expose]
def BodyHolds {M : Type w} [L.Structure M] (C : NegatedConjunct L arity)
    (R : ∀ i, Set (Fin (arity i) → M)) (v : Fin C.width → M) : Prop :=
  (∀ ℓ ∈ C.tauLits, ℓ.Holds v) ∧
  (∀ ℓ ∈ C.sigmaLits, ℓ.Holds R v) ∧
  (∀ p ∈ C.ineqs, v p.1 ≠ v p.2)

theorem setOf_bodyHolds_eq {α : Type*} {M : Type w} [L.Structure M]
    (C : NegatedConjunct L arity) (R : α → ∀ i, Set (Fin (arity i) → M))
    (v : Fin C.width → M) :
    {a : α | C.BodyHolds (R a) v} =
      {_a : α | ∀ ℓ ∈ C.tauLits, ℓ.Holds v} ∩
      ({a : α | ∀ ℓ ∈ C.sigmaLits, ℓ.Holds (R a) v} ∩
       {_a : α | ∀ p ∈ C.ineqs, v p.1 ≠ v p.2}) :=
  rfl

/-- A negated conjunct holds under relations `R` when no assignment satisfies its body. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (C : NegatedConjunct L arity)
    (R : ∀ i, Set (Fin (arity i) → M)) : Prop :=
  ∀ v : Fin C.width → M, ¬ C.BodyHolds R v

theorem not_holds_iff {M : Type w} [L.Structure M] (C : NegatedConjunct L arity)
    (R : ∀ i, Set (Fin (arity i) → M)) :
    ¬ C.Holds R ↔ ∃ v : Fin C.width → M, C.BodyHolds R v := by
  simp [Holds]

/-- Relabel the first-order variables of a negated conjunct along `f`. -/
@[expose, simps]
def mapVars (C : NegatedConjunct L arity) {w' : ℕ} (f : Fin C.width → Fin w') :
    NegatedConjunct L arity where
  width := w'
  tauLits := C.tauLits.map fun ℓ => ⟨⟨ℓ.atom.arity, ℓ.atom.rel, f ∘ ℓ.atom.args⟩, ℓ.positive⟩
  sigmaLits := C.sigmaLits.map fun ℓ => ⟨⟨ℓ.atom.rel, f ∘ ℓ.atom.args⟩, ℓ.positive⟩
  ineqs := C.ineqs.map fun p => (f p.1, f p.2)

theorem bodyHolds_mapVars {M : Type w} [L.Structure M] (C : NegatedConjunct L arity)
    {w' : ℕ} (f : Fin C.width → Fin w') (R : ∀ i, Set (Fin (arity i) → M))
    (v : Fin w' → M) :
    (C.mapVars f).BodyHolds R v ↔ C.BodyHolds R (v ∘ f) := by
  dsimp only [BodyHolds, mapVars]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨ht, hs, hi⟩
    refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun p hp => hi p hp⟩
    · have h := ht ℓ hℓ
      cases hp : ℓ.positive <;> simpa [TauLiteral.Holds, hp, Function.comp_assoc] using h
    · have h := hs ℓ hℓ
      cases hp : ℓ.positive <;> simpa [SigmaLiteral.Holds, hp, Function.comp_assoc] using h
  · rintro ⟨ht, hs, hi⟩
    refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun p hp => hi p hp⟩
    · have h := ht ℓ hℓ
      cases hp : ℓ.positive <;> simpa [TauLiteral.Holds, hp, Function.comp_assoc] using h
    · have h := hs ℓ hℓ
      cases hp : ℓ.positive <;> simpa [SigmaLiteral.Holds, hp, Function.comp_assoc] using h

/-- Relabel the existential relation symbols of a negated conjunct along an arity-preserving
map. -/
@[expose, simps]
def mapSigma {V' : Type} {arity' : V' → ℕ} (C : NegatedConjunct L arity)
    (g : V → V') (hg : ∀ i, arity' (g i) = arity i) :
    NegatedConjunct L arity' where
  width := C.width
  tauLits := C.tauLits
  sigmaLits := C.sigmaLits.map fun ℓ =>
    ⟨⟨g ℓ.atom.rel, ℓ.atom.args ∘ Fin.cast (hg ℓ.atom.rel)⟩, ℓ.positive⟩
  ineqs := C.ineqs

theorem bodyHolds_mapSigma {V' : Type} {arity' : V' → ℕ} {M : Type w} [L.Structure M]
    (C : NegatedConjunct L arity) (g : V → V') (hg : ∀ i, arity' (g i) = arity i)
    (R : ∀ j, Set (Fin (arity' j) → M)) (v : Fin C.width → M) :
    (C.mapSigma g hg).BodyHolds R v ↔
      C.BodyHolds (fun i => {x | x ∘ Fin.cast (hg i) ∈ R (g i)}) v := by
  dsimp only [BodyHolds, mapSigma]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  refine forall₂_congr fun ℓ _ => ?_
  cases hp : ℓ.positive <;> simp [SigmaLiteral.Holds, hp, Function.comp_assoc]

/-- Disjoint-variable conjunction of two negated conjuncts: `¬(C₁(x̄) ∧ C₂(ȳ))`. -/
@[expose, simps]
def merge {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (C₁ : NegatedConjunct L ar₁) (C₂ : NegatedConjunct L ar₂) :
    NegatedConjunct L (Sum.elim ar₁ ar₂) where
  width := C₁.width + C₂.width
  tauLits :=
    (C₁.tauLits.map fun ℓ =>
      ⟨⟨ℓ.atom.arity, ℓ.atom.rel, Fin.castAdd C₂.width ∘ ℓ.atom.args⟩, ℓ.positive⟩) ++
    (C₂.tauLits.map fun ℓ =>
      ⟨⟨ℓ.atom.arity, ℓ.atom.rel, Fin.natAdd C₁.width ∘ ℓ.atom.args⟩, ℓ.positive⟩)
  sigmaLits :=
    (C₁.sigmaLits.map fun ℓ =>
      ⟨⟨.inl ℓ.atom.rel, Fin.castAdd C₂.width ∘ ℓ.atom.args⟩, ℓ.positive⟩) ++
    (C₂.sigmaLits.map fun ℓ =>
      ⟨⟨.inr ℓ.atom.rel, Fin.natAdd C₁.width ∘ ℓ.atom.args⟩, ℓ.positive⟩)
  ineqs :=
    (C₁.ineqs.map fun p => (Fin.castAdd C₂.width p.1, Fin.castAdd C₂.width p.2)) ++
    (C₂.ineqs.map fun p => (Fin.natAdd C₁.width p.1, Fin.natAdd C₁.width p.2))

theorem holds_merge {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {M : Type w} [L.Structure M]
    (C₁ : NegatedConjunct L ar₁) (C₂ : NegatedConjunct L ar₂)
    (R : ∀ i, Set (Fin (Sum.elim ar₁ ar₂ i) → M)) :
    (C₁.merge C₂).Holds R ↔
      C₁.Holds (fun i => R (.inl i)) ∨ C₂.Holds (fun i => R (.inr i)) := by
  classical
  rw [← not_iff_not, not_or]
  simp only [Holds, not_forall, not_not]
  constructor
  · rintro ⟨v, ht, hs, hi⟩
    dsimp only [merge] at ht hs hi
    refine ⟨⟨v ∘ Fin.castAdd C₂.width, ?_, ?_,
              fun p hp => hi _ (List.mem_append_left _ (List.mem_map_of_mem hp))⟩,
            ⟨v ∘ Fin.natAdd C₁.width, ?_, ?_,
              fun p hp => hi _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩⟩
    · intro ℓ hℓ
      have h := ht _ (List.mem_append_left _ (List.mem_map_of_mem hℓ))
      cases hp : ℓ.positive <;>
        (simp only [TauLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
    · intro ℓ hℓ
      have h := hs _ (List.mem_append_left _ (List.mem_map_of_mem hℓ))
      cases hp : ℓ.positive <;>
        (simp only [SigmaLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
    · intro ℓ hℓ
      have h := ht _ (List.mem_append_right _ (List.mem_map_of_mem hℓ))
      cases hp : ℓ.positive <;>
        (simp only [TauLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
    · intro ℓ hℓ
      have h := hs _ (List.mem_append_right _ (List.mem_map_of_mem hℓ))
      cases hp : ℓ.positive <;>
        (simp only [SigmaLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
  · rintro ⟨⟨v₁, ht₁, hs₁, hi₁⟩, ⟨v₂, ht₂, hs₂, hi₂⟩⟩
    refine ⟨Fin.addCases v₁ v₂, ?_, ?_, ?_⟩
    · dsimp only [merge]
      rintro ℓ hℓ
      rcases List.mem_append.mp hℓ with hℓ | hℓ
      · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        have h := ht₁ ℓ₀ hℓ₀
        cases hp : ℓ₀.positive <;>
          simpa [TauLiteral.Holds, hp, Function.comp_def, Fin.addCases_left] using h
      · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        have h := ht₂ ℓ₀ hℓ₀
        cases hp : ℓ₀.positive <;>
          simpa [TauLiteral.Holds, hp, Function.comp_def, Fin.addCases_right] using h
    · dsimp only [merge]
      rintro ℓ hℓ
      rcases List.mem_append.mp hℓ with hℓ | hℓ
      · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        have h := hs₁ ℓ₀ hℓ₀
        have hcomp : Fin.addCases v₁ v₂ ∘ (Fin.castAdd C₂.width ∘ ℓ₀.atom.args) =
            v₁ ∘ ℓ₀.atom.args := funext fun j => by simp [Fin.addCases_left]
        cases hp : ℓ₀.positive
        · simp only [SigmaLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          change Fin.addCases v₁ v₂ ∘ (Fin.castAdd C₂.width ∘ ℓ₀.atom.args) ∉ R (.inl ℓ₀.atom.rel)
          rwa [hcomp]
        · simp only [SigmaLiteral.Holds, hp, ↓reduceIte] at h ⊢
          change Fin.addCases v₁ v₂ ∘ (Fin.castAdd C₂.width ∘ ℓ₀.atom.args) ∈ R (.inl ℓ₀.atom.rel)
          rwa [hcomp]
      · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        have h := hs₂ ℓ₀ hℓ₀
        have hcomp : Fin.addCases v₁ v₂ ∘ (Fin.natAdd C₁.width ∘ ℓ₀.atom.args) =
            v₂ ∘ ℓ₀.atom.args := funext fun j => by simp [Fin.addCases_right]
        cases hp : ℓ₀.positive
        · simp only [SigmaLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          change Fin.addCases v₁ v₂ ∘ (Fin.natAdd C₁.width ∘ ℓ₀.atom.args) ∉ R (.inr ℓ₀.atom.rel)
          rwa [hcomp]
        · simp only [SigmaLiteral.Holds, hp, ↓reduceIte] at h ⊢
          change Fin.addCases v₁ v₂ ∘ (Fin.natAdd C₁.width ∘ ℓ₀.atom.args) ∈ R (.inr ℓ₀.atom.rel)
          rwa [hcomp]
    · dsimp only [merge]
      rintro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        simpa [Fin.addCases_left] using hi₁ p₀ hp₀
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        simpa [Fin.addCases_right] using hi₂ p₀ hp₀

/-- Every negated existential atom in `C` is guarded by a positive input atom or a positive
existential atom whose variables contain all variables of the negated atom. -/
@[expose]
def IsGuardedSigma (C : NegatedConjunct L arity) : Prop :=
  ∀ ℓ ∈ C.sigmaLits, ℓ.positive = false →
    (∃ t ∈ C.tauLits, t.positive = true ∧ ∀ k, ∃ j, t.atom.args j = ℓ.atom.args k) ∨
    (∃ s ∈ C.sigmaLits, s.positive = true ∧ ∀ k, ∃ j, s.atom.args j = ℓ.atom.args k)

/-- Every inequality `x ≠ y` in `C` is guarded by some input atom in `C` containing both `x`
and `y`. -/
@[expose]
def IsGuardedIneq (C : NegatedConjunct L arity) : Prop :=
  ∀ p ∈ C.ineqs, ∃ t ∈ C.tauLits,
    (∃ i, t.atom.args i = p.1) ∧ (∃ j, t.atom.args j = p.2)

/-- The input literals of `C` are either all positive or all negated. -/
@[expose]
def IsPureSignTau (C : NegatedConjunct L arity) : Prop :=
  (∀ t ∈ C.tauLits, t.positive = true) ∨ (∀ t ∈ C.tauLits, t.positive = false)

/-- `C` is connected: it cannot be partitioned into two nonempty sub-conjuncts whose variable sets
are disjoint. -/
@[expose]
def IsConnected (C : NegatedConjunct L arity) : Prop :=
  ∀ P : Fin C.width → Prop,
    (∀ t ∈ C.tauLits, (∀ i, P (t.atom.args i)) ∨ (∀ i, ¬ P (t.atom.args i))) →
    (∀ s ∈ C.sigmaLits, (∀ i, P (s.atom.args i)) ∨ (∀ i, ¬ P (s.atom.args i))) →
    (∀ p ∈ C.ineqs, (P p.1 ∧ P p.2) ∨ (¬ P p.1 ∧ ¬ P p.2)) →
    ((∀ t ∈ C.tauLits, ∀ i, P (t.atom.args i)) ∧
     (∀ s ∈ C.sigmaLits, ∀ i, P (s.atom.args i)) ∧
     (∀ p ∈ C.ineqs, P p.1)) ∨
    ((∀ t ∈ C.tauLits, ∀ i, ¬ P (t.atom.args i)) ∧
     (∀ s ∈ C.sigmaLits, ∀ i, ¬ P (s.atom.args i)) ∧
     (∀ p ∈ C.ineqs, ¬ P p.1))

theorem exists_partition_of_not_isConnected (C : NegatedConjunct L arity)
    (h : ¬ C.IsConnected) :
    ∃ P : Fin C.width → Prop,
      (∀ t ∈ C.tauLits, (∀ i, P (t.atom.args i)) ∨ (∀ i, ¬ P (t.atom.args i))) ∧
      (∀ s ∈ C.sigmaLits, (∀ i, P (s.atom.args i)) ∨ (∀ i, ¬ P (s.atom.args i))) ∧
      (∀ p ∈ C.ineqs, (P p.1 ∧ P p.2) ∨ (¬ P p.1 ∧ ¬ P p.2)) ∧
      ¬ ((∀ t ∈ C.tauLits, ∀ i, P (t.atom.args i)) ∧
         (∀ s ∈ C.sigmaLits, ∀ i, P (s.atom.args i)) ∧
         (∀ p ∈ C.ineqs, P p.1)) ∧
      ¬ ((∀ t ∈ C.tauLits, ∀ i, ¬ P (t.atom.args i)) ∧
         (∀ s ∈ C.sigmaLits, ∀ i, ¬ P (s.atom.args i)) ∧
         (∀ p ∈ C.ineqs, ¬ P p.1)) := by
  simpa [IsConnected] using h

theorem isGuardedSigma_merge {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    {C₁ : NegatedConjunct L ar₁} {C₂ : NegatedConjunct L ar₂}
    (h₁ : C₁.IsGuardedSigma) (h₂ : C₂.IsGuardedSigma) :
    (C₁.merge C₂).IsGuardedSigma := by
  intro ℓ hℓ hneg
  dsimp only [merge] at hℓ
  rcases List.mem_append.mp hℓ with hℓ | hℓ
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
    rcases h₁ ℓ₀ hℓ₀ hneg with ⟨t, ht, hpos, hcov⟩ | ⟨s, hs, hpos, hcov⟩
    · refine .inl ⟨⟨⟨t.atom.arity, t.atom.rel, Fin.castAdd C₂.width ∘ t.atom.args⟩, t.positive⟩,
        List.mem_append_left _ (List.mem_map_of_mem ht), hpos, fun k => ?_⟩
      obtain ⟨j, hj⟩ := hcov k; exact ⟨j, congrArg (Fin.castAdd C₂.width) hj⟩
    · refine .inr ⟨⟨⟨.inl s.atom.rel, Fin.castAdd C₂.width ∘ s.atom.args⟩, s.positive⟩,
        List.mem_append_left _ (List.mem_map_of_mem hs), hpos, fun k => ?_⟩
      obtain ⟨j, hj⟩ := hcov k; exact ⟨j, congrArg (Fin.castAdd C₂.width) hj⟩
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
    rcases h₂ ℓ₀ hℓ₀ hneg with ⟨t, ht, hpos, hcov⟩ | ⟨s, hs, hpos, hcov⟩
    · refine .inl ⟨⟨⟨t.atom.arity, t.atom.rel, Fin.natAdd C₁.width ∘ t.atom.args⟩, t.positive⟩,
        List.mem_append_right _ (List.mem_map_of_mem ht), hpos, fun k => ?_⟩
      obtain ⟨j, hj⟩ := hcov k; exact ⟨j, congrArg (Fin.natAdd C₁.width) hj⟩
    · refine .inr ⟨⟨⟨.inr s.atom.rel, Fin.natAdd C₁.width ∘ s.atom.args⟩, s.positive⟩,
        List.mem_append_right _ (List.mem_map_of_mem hs), hpos, fun k => ?_⟩
      obtain ⟨j, hj⟩ := hcov k; exact ⟨j, congrArg (Fin.natAdd C₁.width) hj⟩

end NegatedConjunct

/-- An SNP sentence `∃ X₁ … Xₛ, ⋀ᵢ ∀ x̄ᵢ, ¬(αᵢ ∧ βᵢ ∧ εᵢ)` over a relational language `L`. -/
structure Sentence (L : Language.{u, v}) where
  /-- The finite type of existential second-order relation symbols (`σ`). -/
  Var : Type
  [finite : Finite Var]
  /-- The arity of each existential relation symbol. -/
  arity : Var → ℕ
  /-- The finite list of negated conjuncts. -/
  conjuncts : List (NegatedConjunct L arity)

attribute [instance] Sentence.finite

namespace Sentence

variable {L : Language.{u, v}}

/-- An SNP sentence holds in an `L`-structure `M` when some interpretation of its existential
relations satisfies every negated conjunct. -/
@[expose]
def Realize (Φ : Sentence L) (M : Type w) [L.Structure M] : Prop :=
  ∃ R : ∀ i, Set (Fin (Φ.arity i) → M), ∀ C ∈ Φ.conjuncts, C.Holds R

/-- Logical equivalence of SNP sentences over all finite `L`-structures. -/
@[expose]
def Equiv (Φ Ψ : Sentence L) : Prop :=
  ∀ (M : Type) [L.Structure M] [Finite M], Φ.Realize M ↔ Ψ.Realize M

/-- Logical equivalence of SNP sentences over all `L`-structures in universe `w`. -/
@[expose]
def EquivAll (Φ Ψ : Sentence L) : Prop :=
  ∀ (M : Type w) [L.Structure M], Φ.Realize M ↔ Ψ.Realize M

theorem equiv_of_equivAll {Φ Ψ : Sentence L} (h : EquivAll.{u, v, 0} Φ Ψ) : Φ.Equiv Ψ :=
  fun M _ _ => h M

/-- The always-true SNP sentence (zero negated conjuncts). -/
@[expose, simps]
def top : Sentence L where
  Var := Empty
  arity := Empty.elim
  conjuncts := []

@[simp]
theorem realize_top {M : Type w} [L.Structure M] : (top : Sentence L).Realize M :=
  ⟨fun i => i.elim, fun _ hC => by dsimp only [top] at hC; cases hC⟩

/-- The always-false SNP sentence (single 0-variable empty negated conjunct). -/
@[expose, simps]
def bot : Sentence L where
  Var := Empty
  arity := Empty.elim
  conjuncts := [⟨0, [], [], []⟩]

@[simp]
theorem not_realize_bot {M : Type w} [L.Structure M] : ¬ (bot : Sentence L).Realize M := by
  rintro ⟨R, hR⟩
  exact hR ⟨0, [], [], []⟩ (by dsimp only [bot]; exact List.mem_singleton_self _)
    (fun i => i.elim0) ⟨by simp, by simp, by simp⟩

/-- Conjunction of two SNP sentences over disjoint existential signatures. -/
@[expose, simps]
def and (Φ Ψ : Sentence L) : Sentence L where
  Var := Φ.Var ⊕ Ψ.Var
  arity := Sum.elim Φ.arity Ψ.arity
  conjuncts :=
    (Φ.conjuncts.map fun C => C.mapSigma Sum.inl fun _ => rfl) ++
    (Ψ.conjuncts.map fun C => C.mapSigma Sum.inr fun _ => rfl)

theorem realize_and {Φ Ψ : Sentence L} {M : Type w} [L.Structure M] :
    (Φ.and Ψ).Realize M ↔ Φ.Realize M ∧ Ψ.Realize M := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨⟨fun i => R (.inl i), fun C hC v hv => ?_⟩,
            ⟨fun i => R (.inr i), fun C hC v hv => ?_⟩⟩
    · refine hR (C.mapSigma Sum.inl fun _ => rfl) (List.mem_append_left _ (List.mem_map_of_mem hC))
        v ?_
      exact (NegatedConjunct.bodyHolds_mapSigma C Sum.inl (fun _ => rfl) R v).mpr hv
    · refine hR (C.mapSigma Sum.inr fun _ => rfl) (List.mem_append_right _ (List.mem_map_of_mem hC))
        v ?_
      exact (NegatedConjunct.bodyHolds_mapSigma C Sum.inr (fun _ => rfl) R v).mpr hv
  · rintro ⟨⟨R₁, h₁⟩, ⟨R₂, h₂⟩⟩
    refine ⟨Sum.rec R₁ R₂, fun C hC => ?_⟩
    dsimp only [and] at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      intro v hv
      exact h₁ C₀ hC₀ v ((NegatedConjunct.bodyHolds_mapSigma C₀ Sum.inl (fun _ => rfl) _ v).mp hv)
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      intro v hv
      exact h₂ C₀ hC₀ v ((NegatedConjunct.bodyHolds_mapSigma C₀ Sum.inr (fun _ => rfl) _ v).mp hv)

/-- Disjunction of two SNP sentences via pairwise merging of negated conjuncts on disjoint
variables. -/
@[expose, simps]
def or (Φ Ψ : Sentence L) : Sentence L where
  Var := Φ.Var ⊕ Ψ.Var
  arity := Sum.elim Φ.arity Ψ.arity
  conjuncts := Φ.conjuncts.flatMap fun C => Ψ.conjuncts.map fun D => C.merge D

theorem realize_or {Φ Ψ : Sentence L} {M : Type w} [L.Structure M] :
    (Φ.or Ψ).Realize M ↔ Φ.Realize M ∨ Ψ.Realize M := by
  constructor
  · rintro ⟨R, hR⟩
    by_cases hΦ : ∀ C ∈ Φ.conjuncts, C.Holds (fun i => R (.inl i))
    · exact .inl ⟨_, hΦ⟩
    · push Not at hΦ
      obtain ⟨C, hC, hCn⟩ := hΦ
      refine .inr ⟨fun i => R (.inr i), fun D hD => ?_⟩
      have hm : (C.merge D).Holds R := hR (C.merge D) (by
        dsimp only [or]
        exact List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨D, hD, rfl⟩⟩)
      exact ((NegatedConjunct.holds_merge C D R).mp hm).resolve_left hCn
  · rintro (⟨R₁, h₁⟩ | ⟨R₂, h₂⟩)
    · refine ⟨Sum.rec R₁ fun _ => ∅, fun E hE => ?_⟩
      dsimp only [or] at hE
      obtain ⟨C, hC, hE'⟩ := List.mem_flatMap.mp hE
      obtain ⟨D, _, rfl⟩ := List.mem_map.mp hE'
      exact (NegatedConjunct.holds_merge C D _).mpr (.inl (h₁ C hC))
    · refine ⟨Sum.rec (fun _ => ∅) R₂, fun E hE => ?_⟩
      dsimp only [or] at hE
      obtain ⟨C, _, hE'⟩ := List.mem_flatMap.mp hE
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hE'
      exact (NegatedConjunct.holds_merge C D _).mpr (.inr (h₂ D hD))

/-- Finite disjunction of a list of SNP sentences. -/
@[expose]
def disjoin : List (Sentence L) → Sentence L
  | [] => bot
  | Φ :: rest => Φ.or (disjoin rest)

@[simp]
theorem disjoin_nil : (disjoin [] : Sentence L) = bot := rfl

@[simp]
theorem disjoin_cons (Φ : Sentence L) (rest : List (Sentence L)) :
    disjoin (Φ :: rest) = Φ.or (disjoin rest) := rfl

theorem realize_disjoin {M : Type w} [L.Structure M] :
    ∀ (l : List (Sentence L)), (disjoin l).Realize M ↔ ∃ Φ ∈ l, Φ.Realize M
  | [] => by simp [disjoin]
  | Φ :: rest => by
    rw [disjoin, realize_or, realize_disjoin rest]
    simp

/-- Finite conjunction of a list of SNP sentences. -/
@[expose]
def conjoin : List (Sentence L) → Sentence L
  | [] => top
  | Φ :: rest => Φ.and (conjoin rest)

theorem realize_conjoin {M : Type w} [L.Structure M] :
    ∀ (l : List (Sentence L)), (conjoin l).Realize M ↔ ∀ Φ ∈ l, Φ.Realize M
  | [] => by simp [conjoin]
  | Φ :: rest => by
    rw [conjoin, realize_and, realize_conjoin rest]
    simp

end Sentence

/-! ### Embedding into existential second-order logic and membership in NP -/

/-- Translate an input literal into an `L.sum (varLanguage arity)` formula. -/
def TauLiteral.toFormula {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {width : ℕ}
    (ℓ : TauLiteral L width) : (L.sum (ESO.varLanguage arity)).Formula (Fin width) :=
  let a : (L.sum (ESO.varLanguage arity)).Formula (Fin width) :=
    Relations.formula (Sum.inl ℓ.atom.rel) fun i => .var (ℓ.atom.args i)
  if ℓ.positive then a else a.not

/-- Translate an existential literal into an `L.sum (varLanguage arity)` formula. -/
def SigmaLiteral.toFormula {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {width : ℕ}
    (ℓ : SigmaLiteral arity width) : (L.sum (ESO.varLanguage arity)).Formula (Fin width) :=
  let a : (L.sum (ESO.varLanguage arity)).Formula (Fin width) :=
    Relations.formula (Sum.inr ⟨ℓ.atom.rel, rfl⟩) fun i => .var (ℓ.atom.args i)
  if ℓ.positive then a else a.not

/-- Translate a negated conjunct into a universally closed first-order sentence over
`L.sum (varLanguage arity)`. -/
noncomputable def NegatedConjunct.toSentence {L : Language.{u, v}} {V : Type} {arity : V → ℕ}
    (C : NegatedConjunct L arity) : (L.sum (ESO.varLanguage arity)).Sentence :=
  let tauPart := (C.tauLits.map (TauLiteral.toFormula (arity := arity))).foldr (· ⊓ ·) ⊤
  let sigmaPart := (C.sigmaLits.map (SigmaLiteral.toFormula (L := L))).foldr (· ⊓ ·) ⊤
  let ineqPart := (C.ineqs.map fun p =>
    (Term.equal (.var p.1) (.var p.2) :
      (L.sum (ESO.varLanguage arity)).Formula (Fin C.width)).not).foldr (· ⊓ ·) ⊤
  Formula.iAlls (Fin C.width) (Formula.relabel Sum.inr (tauPart ⊓ sigmaPart ⊓ ineqPart).not)

namespace Sentence

variable {L : Language.{u, v}}

/-- Embed an SNP sentence into `Cslib.Logic.ESO.Sentence`. -/
noncomputable def toESO (Φ : Sentence L) : ESO.Sentence L where
  Var := Φ.Var
  arity := Φ.arity
  matrix := (Φ.conjuncts.map NegatedConjunct.toSentence).foldr (· ⊓ ·) ⊤

theorem realize_toESO (Φ : Sentence L) {M : Type w} [L.Structure M] :
    Φ.toESO.Realize M ↔ Φ.Realize M := by
  refine exists_congr fun R => ?_
  let _ : (ESO.varLanguage Φ.arity).Structure M := ESO.varLanguage.structure R
  change Language.Sentence.Realize M
    ((Φ.conjuncts.map NegatedConjunct.toSentence).foldr (· ⊓ ·) ⊤ :
      (L.sum (ESO.varLanguage Φ.arity)).Sentence) ↔ _
  rw [Language.Sentence.Realize, Formula.Realize, BoundedFormula.realize_foldr_inf,
    List.forall_mem_map]
  refine forall₂_congr fun C _ => ?_
  change Formula.Realize C.toSentence default ↔ _
  rw [NegatedConjunct.toSentence, Formula.realize_iAlls]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_relabel, Formula.realize_not, Formula.realize_inf, Formula.realize_inf,
    and_assoc]
  refine not_congr (and_congr ?_ (and_congr ?_ ?_))
  · rw [Formula.Realize, BoundedFormula.realize_foldr_inf, List.forall_mem_map]
    refine forall₂_congr fun ℓ _ => ?_
    cases hp : ℓ.positive
    · simp only [TauLiteral.toFormula, TauLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [TauLiteral.toFormula, TauLiteral.Holds, hp, ↓reduceIte]
      rfl
  · rw [Formula.Realize, BoundedFormula.realize_foldr_inf, List.forall_mem_map]
    refine forall₂_congr fun ℓ _ => ?_
    cases hp : ℓ.positive
    · simp only [SigmaLiteral.toFormula, SigmaLiteral.Holds, hp, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [SigmaLiteral.toFormula, SigmaLiteral.Holds, hp, ↓reduceIte]
      rfl
  · rw [Formula.Realize, BoundedFormula.realize_foldr_inf, List.forall_mem_map]
    refine forall₂_congr fun p _ => ?_
    rfl

/-- The class of bundled `L`-structures satisfying `Φ`. -/
def satClass (Φ : Sentence L) : Set (Bundled.{w} L.Structure) :=
  {M | Φ.Realize M}

theorem isoClosed_satClass (Φ : Sentence L) : IsoClosed (satClass.{u, v, w} Φ) := by
  intro M N _ e
  change Φ.Realize M ↔ Φ.Realize N
  rw [← Φ.realize_toESO, ← Φ.realize_toESO]
  exact Φ.toESO.realize_iff_of_equiv e

/-- The satisfiability decision problem `SAT(Φ)` as a `Cslib.Logic.Vocabulary` query language on
encoded finite relational structures. -/
def sat [Language.IsRelational L] (v : Vocabulary L) (Φ : Sentence L) : Set EncodedStructure :=
  v.queryLanguage (satClass.{u, v, 0} Φ)

theorem mem_sat_iff [Language.IsRelational L] (v : Vocabulary L) (Φ : Sentence L)
    (a : EncodedStructure) :
    a ∈ Φ.sat v ↔ v.WellFormed a ∧ @Sentence.Realize L Φ (Fin a.1) (v.decode a) :=
  Iff.rfl

/-- Every SNP sentence defines a query language in `NP`. -/
theorem sat_mem_NP [Language.IsRelational L] (v : Vocabulary L) (Φ : Sentence L) :
    Φ.sat v ∈ NP encStructure := by
  have h : Φ.sat v = v.queryLanguage {M | Φ.toESO.Realize M} := by
    ext a
    simp only [sat, Vocabulary.mem_queryLanguage, satClass, Set.mem_ofPred_eq, realize_toESO]
  rw [h]
  exact Φ.toESO.queryLanguage_mem_NP v

/-! ### Syntactic fragments of SNP -/

/-- `Φ` is monadic: all existential relation symbols have arity `1`. -/
@[expose]
def IsMonadic (Φ : Sentence L) : Prop :=
  ∀ i : Φ.Var, Φ.arity i = 1

/-- `Φ` is monotone: every input literal in every negated conjunct is positive. -/
@[expose]
def IsMonotone (Φ : Sentence L) : Prop :=
  ∀ C ∈ Φ.conjuncts, ∀ ℓ ∈ C.tauLits, ℓ.positive = true

/-- `Φ` is without inequality: every inequality list `εᵢ` is empty. -/
@[expose]
def IsWithoutIneq (Φ : Sentence L) : Prop :=
  ∀ C ∈ Φ.conjuncts, C.ineqs = []

/-- All existential relations of `Φ` have positive arity. -/
@[expose]
def HasPositiveArity (Φ : Sentence L) : Prop :=
  ∀ i : Φ.Var, 0 < Φ.arity i

/-- Monotone monadic SNP without inequality (`MMSNP`). -/
@[expose]
def IsMMSNP (Φ : Sentence L) : Prop :=
  Φ.IsMonotone ∧ Φ.IsMonadic ∧ Φ.IsWithoutIneq

/-- Monotone monadic SNP with inequality (`MMSNP≠`). -/
@[expose]
def IsMMSNPineq (Φ : Sentence L) : Prop :=
  Φ.IsMonotone ∧ Φ.IsMonadic

/-- Guarded monotone SNP (`GMSNP`): monotone, without inequality, and every negated existential
atom is guarded by a positive input atom or a positive existential atom. -/
@[expose]
def IsGMSNP (Φ : Sentence L) : Prop :=
  Φ.IsMonotone ∧ Φ.IsWithoutIneq ∧ ∀ C ∈ Φ.conjuncts, C.IsGuardedSigma

/-- MMSNP with guarded inequality (`GMMSNP≠`). -/
@[expose]
def IsGMMSNPineq (Φ : Sentence L) : Prop :=
  Φ.IsMonotone ∧ Φ.IsMonadic ∧ ∀ C ∈ Φ.conjuncts, C.IsGuardedIneq

/-- Guarded matrix-partition SNP with inequality (`GMPART≠`). -/
@[expose]
def IsGMPARTineq (Φ : Sentence L) : Prop :=
  Φ.IsMonadic ∧ ∀ C ∈ Φ.conjuncts, C.IsPureSignTau ∧ C.IsGuardedIneq

/-- Matrix-partition SNP without inequality (`MPART`). -/
@[expose]
def IsMPART (Φ : Sentence L) : Prop :=
  Φ.IsGMPARTineq ∧ Φ.IsWithoutIneq

/-- `Φ` is connected when every negated conjunct of `Φ` is connected. -/
@[expose]
def IsConnected (Φ : Sentence L) : Prop :=
  ∀ C ∈ Φ.conjuncts, C.IsConnected

/-- `Φ` is enriched over `L` when every input relation symbol of `L` appears positively in every
negated conjunct of `Φ`. -/
@[expose]
def IsEnriched (Φ : Sentence L) : Prop :=
  ∀ C ∈ Φ.conjuncts, ∀ (n : ℕ) (r : L.Relations n),
    ∃ t ∈ C.tauLits, t.positive = true ∧ t.atom.arity = n ∧ HEq t.atom.rel r

/-- `Φ` is nontrivial if it has both a finite YES instance and a finite NO instance. -/
@[expose]
def IsNontrivial (Φ : Sentence L) : Prop :=
  (∃ (M : Type) (_ : L.Structure M) (_ : Finite M), Φ.Realize M) ∧
  (∃ (M : Type) (_ : L.Structure M) (_ : Finite M), ¬ Φ.Realize M)

theorem isMMSNP_of_isGMMSNPineq_withoutIneq {Φ : Sentence L}
    (h1 : Φ.IsGMMSNPineq) (h2 : Φ.IsWithoutIneq) : Φ.IsMMSNP :=
  ⟨h1.1, h1.2.1, h2⟩

theorem isGMPARTineq_of_isGMMSNPineq {Φ : Sentence L} (h : Φ.IsGMMSNPineq) :
    Φ.IsGMPARTineq :=
  ⟨h.2.1, fun C hC => ⟨.inl (h.1 C hC), h.2.2 C hC⟩⟩

theorem isMPART_of_isMMSNP {Φ : Sentence L} (h : Φ.IsMMSNP) : Φ.IsMPART :=
  ⟨⟨h.2.1, fun C hC => ⟨.inl (h.1 C hC), fun p hp => by simp [h.2.2 C hC] at hp⟩⟩, h.2.2⟩

theorem isMMSNP_top : (top : Sentence L).IsMMSNP :=
  ⟨fun _ hC => (by dsimp only [top] at hC; cases hC),
   fun i => i.elim,
   fun _ hC => (by dsimp only [top] at hC; cases hC)⟩

theorem isGMSNP_top : (top : Sentence L).IsGMSNP :=
  ⟨fun _ hC => (by dsimp only [top] at hC; cases hC),
   fun _ hC => (by dsimp only [top] at hC; cases hC),
   fun _ hC => (by dsimp only [top] at hC; cases hC)⟩

theorem isConnected_bot : (bot : Sentence L).IsConnected := by
  intro C hC P _ _ _
  dsimp only [bot] at hC
  rcases List.mem_singleton.mp hC with rfl
  exact .inl ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem isGMSNP_bot : (bot : Sentence L).IsGMSNP :=
  ⟨fun C hC => (by
     dsimp only [bot] at hC; rcases List.mem_singleton.mp hC with rfl; exact fun _ h => by cases h),
   fun C hC => (by dsimp only [bot] at hC; rcases List.mem_singleton.mp hC with rfl; rfl),
   fun C hC => (by
     dsimp only [bot] at hC; rcases List.mem_singleton.mp hC with rfl
     exact fun _ h => by cases h)⟩

theorem isGMSNP_and {Φ Ψ : Sentence L} (hΦ : Φ.IsGMSNP) (hΨ : Ψ.IsGMSNP) :
    (Φ.and Ψ).IsGMSNP := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC ℓ hℓ
    dsimp only [and] at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hΦ.1 C₀ hC₀ ℓ hℓ
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hΨ.1 C₀ hC₀ ℓ hℓ
  · intro C hC
    dsimp only [and] at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hΦ.2.1 C₀ hC₀
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hΨ.2.1 C₀ hC₀
  · intro C hC ℓ hℓ hneg
    dsimp only [and] at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      dsimp only [NegatedConjunct.mapSigma] at hℓ
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
      rcases hΦ.2.2 C₀ hC₀ ℓ₀ hℓ₀ hneg with ⟨t, ht, hp, hcov⟩ | ⟨s, hs, hp, hcov⟩
      · exact .inl ⟨t, ht, hp, fun k => hcov (Fin.cast rfl k)⟩
      · refine .inr ⟨⟨⟨.inl s.atom.rel, s.atom.args ∘ Fin.cast rfl⟩, s.positive⟩,
          List.mem_map_of_mem hs, hp, fun k => hcov (Fin.cast rfl k)⟩
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      dsimp only [NegatedConjunct.mapSigma] at hℓ
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
      rcases hΨ.2.2 C₀ hC₀ ℓ₀ hℓ₀ hneg with ⟨t, ht, hp, hcov⟩ | ⟨s, hs, hp, hcov⟩
      · exact .inl ⟨t, ht, hp, fun k => hcov (Fin.cast rfl k)⟩
      · refine .inr ⟨⟨⟨.inr s.atom.rel, s.atom.args ∘ Fin.cast rfl⟩, s.positive⟩,
          List.mem_map_of_mem hs, hp, fun k => hcov (Fin.cast rfl k)⟩

theorem isGMSNP_or {Φ Ψ : Sentence L} (hΦ : Φ.IsGMSNP) (hΨ : Ψ.IsGMSNP) :
    (Φ.or Ψ).IsGMSNP := by
  refine ⟨?_, ?_, ?_⟩
  · intro E hE ℓ hℓ
    dsimp only [or] at hE
    obtain ⟨C, hC, hE'⟩ := List.mem_flatMap.mp hE
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hE'
    dsimp only [NegatedConjunct.merge] at hℓ
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ; exact hΦ.1 C hC ℓ₀ hℓ₀
    · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ; exact hΨ.1 D hD ℓ₀ hℓ₀
  · intro E hE
    dsimp only [or] at hE
    obtain ⟨C, hC, hE'⟩ := List.mem_flatMap.mp hE
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hE'
    dsimp only [NegatedConjunct.merge]
    simp [hΦ.2.1 C hC, hΨ.2.1 D hD]
  · intro E hE
    dsimp only [or] at hE
    obtain ⟨C, hC, hE'⟩ := List.mem_flatMap.mp hE
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hE'
    exact NegatedConjunct.isGuardedSigma_merge (hΦ.2.2 C hC) (hΨ.2.2 D hD)

theorem isGMSNP_disjoin : ∀ {l : List (Sentence L)},
    (∀ Φ ∈ l, Φ.IsGMSNP) → (disjoin l).IsGMSNP
  | [], _ => isGMSNP_bot
  | Φ :: rest, h =>
    isGMSNP_or (h Φ (by simp)) (isGMSNP_disjoin fun Ψ hΨ => h Ψ (List.mem_cons_of_mem _ hΨ))

theorem isGMSNP_conjoin : ∀ {l : List (Sentence L)},
    (∀ Φ ∈ l, Φ.IsGMSNP) → (conjoin l).IsGMSNP
  | [], _ => isGMSNP_top
  | Φ :: rest, h =>
    isGMSNP_and (h Φ (by simp)) (isGMSNP_conjoin fun Ψ hΨ => h Ψ (List.mem_cons_of_mem _ hΨ))

/-! ### Inverse-homomorphism closure -/

/-- A class of finite `L`-structures is closed under inverse homomorphisms if whenever `A →[L] B`
and `B` satisfies `Φ`, `A` also satisfies `Φ`. -/
@[expose]
def ClosedUnderInvHom (Φ : Sentence L) : Prop :=
  ∀ (A B : Type) [L.Structure A] [L.Structure B] [Finite A] [Finite B],
    Nonempty (A →[L] B) → Φ.Realize B → Φ.Realize A

/-- Every monotone SNP sentence without inequality is closed under inverse homomorphisms (over
arbitrary universes). -/
theorem realize_of_hom {Φ : Sentence L} (hmono : Φ.IsMonotone) (hnoineq : Φ.IsWithoutIneq)
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (hB : Φ.Realize B) : Φ.Realize A := by
  obtain ⟨R, hR⟩ := hB
  refine ⟨fun i => {x | h ∘ x ∈ R i}, fun C hC v hv => ?_⟩
  refine hR C hC (h ∘ v) ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun p hp => ?_⟩
  · have hpos := hmono C hC ℓ hℓ
    have hℓv := hv.1 ℓ hℓ
    simp only [TauLiteral.Holds, hpos, ↓reduceIte] at hℓv ⊢
    exact h.map_rel ℓ.atom.rel (v ∘ ℓ.atom.args) hℓv
  · have hℓv := hv.2.1 ℓ hℓ
    cases hp : ℓ.positive <;>
      simpa [SigmaLiteral.Holds, hp, Function.comp_assoc] using hℓv
  · simp [hnoineq C hC] at hp

/-! ### Disjoint unions of relational structures -/

/-- The disjoint union of two relational `L`-structures on `A ⊕ B`. -/
@[expose, instance_reducible]
def disjointUnionStructure [Language.IsRelational L] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] : L.Structure (A ⊕ B) where
  funMap f := isEmptyElim f
  RelMap {n} r x :=
    (∃ y : Fin n → A, x = Sum.inl ∘ y ∧ RelMap r y) ∨
    (∃ z : Fin n → B, x = Sum.inr ∘ z ∧ RelMap r z)

/-- Left inclusion `A →[L] A ⊕ B` into the disjoint union. -/
@[expose]
def disjointUnionInl [Language.IsRelational L] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] :
    @FirstOrder.Language.Hom L A (A ⊕ B) _ disjointUnionStructure :=
  @FirstOrder.Language.Hom.mk L A (A ⊕ B) _ disjointUnionStructure Sum.inl
    (fun f => isEmptyElim f) (fun _ x h => .inl ⟨x, rfl, h⟩)

/-- Right inclusion `B →[L] A ⊕ B` into the disjoint union. -/
@[expose]
def disjointUnionInr [Language.IsRelational L] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] :
    @FirstOrder.Language.Hom L B (A ⊕ B) _ disjointUnionStructure :=
  @FirstOrder.Language.Hom.mk L B (A ⊕ B) _ disjointUnionStructure Sum.inr
    (fun f => isEmptyElim f) (fun _ x h => .inr ⟨x, rfl, h⟩)

/-- A sentence `Φ` has `SAT(Φ)` closed under disjoint unions on finite structures. -/
@[expose]
def ClosedUnderDisjointUnion [Language.IsRelational L] (Φ : Sentence L) : Prop :=
  ∀ (A B : Type) [L.Structure A] [L.Structure B] [Finite A] [Finite B],
    Φ.Realize A → Φ.Realize B → @Sentence.Realize L Φ (A ⊕ B) disjointUnionStructure

end Sentence

/-! ### Hell's Matrix Partition and strict separation of `MPART` from `MMSNP` -/

/-- Entry of a partition matrix in Hell's Matrix Partition problem: `0` (forbid edge), `1`
(require edge), or `⋆` (unrestricted). -/
inductive MatrixEntry : Type
  | zero
  | one
  | star
deriving DecidableEq, Repr

/-- The directed-graph language `L_digraph` with a single binary edge relation `E`. -/
@[expose]
def digraphLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Fin 1
    | _ => Empty

instance : digraphLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The unique binary edge symbol `E` of `digraphLanguage`. -/
@[expose]
def digraphEdge : digraphLanguage.Relations 2 := (0 : Fin 1)

/-- A directed graph `G` on `V` is loopless if no vertex has a self-loop. -/
@[expose]
def IsLoopless {V : Type w} [digraphLanguage.Structure V] : Prop :=
  ∀ x : V, ¬ RelMap digraphEdge ![x, x]

/-- Hell's `M`-partition property for a matrix `M : Fin s → Fin s → MatrixEntry` on a graph `G`:
`V` can be partitioned into `s` classes `X₁, …, Xₛ` such that for all distinct `x ∈ Xᵢ, y ∈ Xⱼ`,
`M i j = zero` forbids `E(x, y)` and `M i j = one` requires `E(x, y)`. -/
@[expose]
def HasMatrixPartition {s : ℕ} (M : Fin s → Fin s → MatrixEntry)
    (V : Type w) [digraphLanguage.Structure V] : Prop :=
  ∃ c : V → Fin s, ∀ x y : V, x ≠ y →
    (M (c x) (c y) = .zero → ¬ RelMap digraphEdge ![x, y]) ∧
    (M (c x) (c y) = .one → RelMap digraphEdge ![x, y])

/-- The `GMPART≠` sentence expressing Hell's `M`-partition problem for an `s × s` matrix `M`. -/
@[expose, simps]
def matrixPartitionSentence {s : ℕ} (M : Fin s → Fin s → MatrixEntry) :
    Sentence digraphLanguage where
  Var := Fin s
  arity _ := 1
  conjuncts :=
    -- Cover: `∀ x, ¬(⋀ᵢ ¬Xᵢ(x))`
    [{ width := 1
       tauLits := []
       sigmaLits := (List.finRange s).map fun i => ⟨⟨i, fun _ => 0⟩, false⟩
       ineqs := [] }] ++
    -- Disjointness: `∀ x, ¬(Xᵢ(x) ∧ Xⱼ(x))` for `i ≠ j`
    ((List.finRange s).flatMap fun i =>
      ((List.finRange s).filter fun j => i != j).map fun j =>
        { width := 1
          tauLits := []
          sigmaLits := [⟨⟨i, fun _ => 0⟩, true⟩, ⟨⟨j, fun _ => 0⟩, true⟩]
          ineqs := [] }) ++
    -- Zero entries: `∀ x y, ¬(E(x, y) ∧ Xᵢ(x) ∧ Xⱼ(y) ∧ x ≠ y)`
    ((List.finRange s).flatMap fun i =>
      ((List.finRange s).filter fun j => M i j == .zero).map fun j =>
        { width := 2
          tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, true⟩]
          sigmaLits := [⟨⟨i, fun _ => 0⟩, true⟩, ⟨⟨j, fun _ => 1⟩, true⟩]
          ineqs := [(0, 1)] }) ++
    -- One entries: `∀ x y, ¬(¬E(x, y) ∧ Xᵢ(x) ∧ Xⱼ(y) ∧ x ≠ y)`
    ((List.finRange s).flatMap fun i =>
      ((List.finRange s).filter fun j => M i j == .one).map fun j =>
        { width := 2
          tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩]
          sigmaLits := [⟨⟨i, fun _ => 0⟩, true⟩, ⟨⟨j, fun _ => 1⟩, true⟩]
          ineqs := [(0, 1)] })

theorem isGMPARTineq_matrixPartitionSentence {s : ℕ} (M : Fin s → Fin s → MatrixEntry) :
    (matrixPartitionSentence M).IsGMPARTineq := by
  refine ⟨fun _ => rfl, fun C hC => ?_⟩
  dsimp only [matrixPartitionSentence] at hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · rcases List.mem_singleton.mp hC with rfl
        exact ⟨.inl (by simp), by simp [NegatedConjunct.IsGuardedIneq]⟩
      · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
        exact ⟨.inl (by simp), by simp [NegatedConjunct.IsGuardedIneq]⟩
    · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
      refine ⟨.inl (by simp), fun p hp => ?_⟩
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨⟨⟨2, digraphEdge, ![0, 1]⟩, true⟩, by simp, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC'
    refine ⟨.inr (by simp), fun p hp => ?_⟩
    rcases List.mem_singleton.mp hp with rfl
    exact ⟨⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩, by simp, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- Hell's `M`-partition problem is faithfully expressed by `matrixPartitionSentence M`. -/
theorem realize_matrixPartitionSentence {s : ℕ} (M : Fin s → Fin s → MatrixEntry)
    (V : Type w) [digraphLanguage.Structure V] :
    (matrixPartitionSentence M).Realize V ↔ HasMatrixPartition M V := by
  constructor
  · rintro ⟨R, hR⟩
    have hcov : ∀ x : V, ∃ i : Fin s, (fun _ : Fin 1 => x) ∈ R i := by
      intro x
      by_contra hall
      push Not at hall
      refine hR { width := 1
                  tauLits := []
                  sigmaLits := (List.finRange s).map fun i => ⟨⟨i, fun _ => 0⟩, false⟩
                  ineqs := [] }
        (by
          dsimp only [matrixPartitionSentence]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_singleton_self _))))
        (fun _ => x) ⟨by simp, fun ℓ hℓ => ?_, by simp⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hℓ
      exact hall i
    have hdisj : ∀ (x : V) (i j : Fin s), i ≠ j →
        (fun _ : Fin 1 => x) ∈ R i → (fun _ : Fin 1 => x) ∈ R j → False := by
      intro x i j hij hi hj
      refine hR { width := 1
                  tauLits := []
                  sigmaLits := [⟨⟨i, fun _ => 0⟩, true⟩, ⟨⟨j, fun _ => 0⟩, true⟩]
                  ineqs := [] }
        (by
          dsimp only [matrixPartitionSentence]
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr
            ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, bne_iff_ne.mpr hij⟩, rfl⟩⟩)
        (fun _ => x) ⟨by simp, fun ℓ hℓ => ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl
      · exact hi
      · exact hj
    choose c hc using hcov
    refine ⟨c, fun x y hxy => ⟨fun h0 hE => ?_, fun h1 => ?_⟩⟩
    · refine hR { width := 2
                  tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, true⟩]
                  sigmaLits := [⟨⟨c x, fun _ => 0⟩, true⟩, ⟨⟨c y, fun _ => 1⟩, true⟩]
                  ineqs := [(0, 1)] }
        (by
          dsimp only [matrixPartitionSentence]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          exact List.mem_flatMap.mpr ⟨c x, List.mem_finRange _, List.mem_map.mpr
            ⟨c y, List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr h0⟩, rfl⟩⟩)
        ![x, y] ⟨?_, ?_, ?_⟩
      · intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
        have hcomp : ![x, y] ∘ ![0, 1] = ![x, y] := by ext k; fin_cases k <;> rfl
        simp only [TauLiteral.Holds, ↓reduceIte, hcomp]; exact hE
      · intro ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl
        · simp only [SigmaLiteral.Holds, ↓reduceIte]; exact hc x
        · simp only [SigmaLiteral.Holds, ↓reduceIte]; exact hc y
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hxy
    · by_contra hnE
      refine hR { width := 2
                  tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩]
                  sigmaLits := [⟨⟨c x, fun _ => 0⟩, true⟩, ⟨⟨c y, fun _ => 1⟩, true⟩]
                  ineqs := [(0, 1)] }
        (by
          dsimp only [matrixPartitionSentence]
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨c x, List.mem_finRange _, List.mem_map.mpr
            ⟨c y, List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr h1⟩, rfl⟩⟩)
        ![x, y] ⟨?_, ?_, ?_⟩
      · intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
        have hcomp : ![x, y] ∘ ![0, 1] = ![x, y] := by ext k; fin_cases k <;> rfl
        simp only [TauLiteral.Holds, Bool.false_eq_true, ↓reduceIte, hcomp]; exact hnE
      · intro ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl
        · simp only [SigmaLiteral.Holds, ↓reduceIte]; exact hc x
        · simp only [SigmaLiteral.Holds, ↓reduceIte]; exact hc y
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hxy
  · rintro ⟨c, hc⟩
    refine ⟨fun (i : Fin s) => ({x : Fin 1 → V | c (x 0) = i} : Set (Fin 1 → V)),
      fun C hC v hv => ?_⟩
    dsimp only [matrixPartitionSentence] at hC
    rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · rcases List.mem_append.mp hC with hC | hC
        · rcases List.mem_singleton.mp hC with rfl
          have h := hv.2.1 ⟨⟨c (v 0), fun _ => 0⟩, false⟩
            (List.mem_map.mpr ⟨c (v 0), List.mem_finRange _, rfl⟩)
          exact h rfl
        · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hC'
          have hij : i ≠ j := bne_iff_ne.mp (List.mem_filter.mp hj).2
          have hi : c (v 0) = i := hv.2.1 ⟨⟨i, fun _ => 0⟩, true⟩ List.mem_cons_self
          have hj' : c (v 0) = j := hv.2.1 ⟨⟨j, fun _ => 0⟩, true⟩
            (List.mem_cons_of_mem _ List.mem_cons_self)
          exact hij (hi.symm.trans hj')
      · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hC'
        have h0 : M i j = .zero := beq_iff_eq.mp (List.mem_filter.mp hj).2
        have hE : RelMap digraphEdge ![v 0, v 1] := by
          have h := hv.1 ⟨⟨2, digraphEdge, ![0, 1]⟩, true⟩ List.mem_cons_self
          have hcomp : v ∘ ![0, 1] = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
          simpa only [TauLiteral.Holds, ↓reduceIte, hcomp] using h
        have hi : c (v 0) = i := hv.2.1 ⟨⟨i, fun _ => 0⟩, true⟩ List.mem_cons_self
        have hj' : c (v 1) = j := hv.2.1 ⟨⟨j, fun _ => 1⟩, true⟩
          (List.mem_cons_of_mem _ List.mem_cons_self)
        have hne : v 0 ≠ v 1 := hv.2.2 (0, 1) List.mem_cons_self
        exact (hc (v 0) (v 1) hne).1 (by rw [hi, hj']; exact h0) hE
    · obtain ⟨i, _, hC'⟩ := List.mem_flatMap.mp hC
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hC'
      have h1 : M i j = .one := beq_iff_eq.mp (List.mem_filter.mp hj).2
      have hnE : ¬ RelMap digraphEdge ![v 0, v 1] := by
        have h := hv.1 ⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩ List.mem_cons_self
        have hcomp : v ∘ ![0, 1] = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
        simpa only [TauLiteral.Holds, Bool.false_eq_true, ↓reduceIte, hcomp] using h
      have hi : c (v 0) = i := hv.2.1 ⟨⟨i, fun _ => 0⟩, true⟩ List.mem_cons_self
      have hj' : c (v 1) = j := hv.2.1 ⟨⟨j, fun _ => 1⟩, true⟩
        (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : v 0 ≠ v 1 := hv.2.2 (0, 1) List.mem_cons_self
      exact hnE ((hc (v 0) (v 1) hne).2 (by rw [hi, hj']; exact h1))

/-- The `MPART` sentence accepting precisely complete directed graphs with loops:
`∀ x y, ¬(¬E(x, y))`. -/
@[expose, simps]
def completeLoopDigraphSentence : Sentence digraphLanguage where
  Var := Empty
  arity := Empty.elim
  conjuncts :=
    [{ width := 2
       tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩]
       sigmaLits := []
       ineqs := [] }]

theorem isMPART_completeLoopDigraphSentence : completeLoopDigraphSentence.IsMPART := by
  refine ⟨⟨fun i => i.elim, fun C hC => ?_⟩, fun C hC => ?_⟩
  · dsimp only [completeLoopDigraphSentence] at hC
    rcases List.mem_singleton.mp hC with rfl
    exact ⟨.inr (by simp), by simp [NegatedConjunct.IsGuardedIneq]⟩
  · dsimp only [completeLoopDigraphSentence] at hC
    rcases List.mem_singleton.mp hC with rfl; rfl

/-- `MPART` is strictly more expressive than `MMSNP`: the sentence accepting complete directed
graphs with loops belongs to `MPART` and is not logically equivalent on finite structures to any
`MMSNP` sentence. -/
theorem exists_mpart_not_equiv_mmsnp :
    ∃ Φ : Sentence digraphLanguage, Φ.IsMPART ∧
      ∀ Ψ : Sentence digraphLanguage, Ψ.IsMMSNP → ¬ Φ.Equiv Ψ := by
  refine ⟨completeLoopDigraphSentence, isMPART_completeLoopDigraphSentence, fun Ψ hΨ heqv => ?_⟩
  let sB : digraphLanguage.Structure (Fin 1) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {n} r _ =>
        match n, r with
        | 2, _ => True
        | 0, r => r.elim
        | 1, r => r.elim
        | _ + 3, r => r.elim }
  let sA : digraphLanguage.Structure (Fin 2) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {n} r x =>
        match n, r with
        | 2, _ => x 0 = x 1
        | 0, r => r.elim
        | 1, r => r.elim
        | _ + 3, r => r.elim }
  have hB_phi : @Sentence.Realize digraphLanguage completeLoopDigraphSentence (Fin 1) sB := by
    refine ⟨fun i => i.elim, fun C hC v hv => ?_⟩
    dsimp only [completeLoopDigraphSentence] at hC
    rcases List.mem_singleton.mp hC with rfl
    have h := hv.1 ⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩ (by simp)
    exact h trivial
  have hB_psi : @Sentence.Realize digraphLanguage Ψ (Fin 1) sB := (heqv (Fin 1)).mp hB_phi
  let h : @FirstOrder.Language.Hom digraphLanguage (Fin 2) (Fin 1) sA sB :=
    { toFun := fun _ => 0
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun {n} r _ _ =>
        match n, r with
        | 2, _ => trivial
        | 0, r => r.elim
        | 1, r => r.elim
        | _ + 3, r => r.elim }
  have hA_psi : @Sentence.Realize digraphLanguage Ψ (Fin 2) sA :=
    Sentence.realize_of_hom hΨ.1 hΨ.2.2 h hB_psi
  have hA_phi : @Sentence.Realize digraphLanguage completeLoopDigraphSentence (Fin 2) sA :=
    (heqv (Fin 2)).mpr hA_psi
  obtain ⟨_, hR⟩ := hA_phi
  refine hR { width := 2
              tauLits := [⟨⟨2, digraphEdge, ![0, 1]⟩, false⟩]
              sigmaLits := []
              ineqs := [] }
    (by dsimp only [completeLoopDigraphSentence]; exact List.mem_singleton_self _) ![0, 1]
    ⟨?_, by simp, by simp⟩
  intro ℓ hℓ
  simp only [List.mem_singleton] at hℓ; subst hℓ
  change ¬ ((0 : Fin 2) = (1 : Fin 2))
  decide

end PaperLib.Logic.SNP
