/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.MultiSorted.Defs
public import PaperLib.ModelTheory.MultiSorted.Syntax
public import PaperLib.ModelTheory.Stability.DefinableClosure

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.ModelTheory.Order

/-!
# Definable Equivalence Relations, Shelah's $M^{\mathrm{eq}}$, and Elimination of Imaginaries

Develops the multi-sorted imaginary expansion $M^{\mathrm{eq}}$ and elimination of imaginaries
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `DefinableEquivSort`: $\emptyset$-definable equivalence relations on $n$-tuples, quotient
   carriers `DefinableEquivSort.Quot`, and canonical automorphism actions.
2. Shelah's $M^{\mathrm{eq}}$ as a concrete `MSLanguage` (`eqMSLanguage`) and `MSStructure`
   (`eqMSStructure`) with canonical quotient projections `EqFunctions.proj`, together with the
   canonical automorphism equivalence `autEquivEqAut`.
3. Canonical parameters (`IsAutCanonicalCode`, `IsDefinableCanonicalCode`), elimination of
   imaginaries (`HasElimImaginaries`, `HasUniformElimImaginaries`), weak elimination of imaginaries
   (`HasWeakElimImaginaries`, `HasUniformWeakElimImaginaries`), finite tuple coding
   (`HasFiniteTupleCoding`, `HasUniformFiniteTupleCoding`), and the uniform canonical-parameter
   characterization `uniformElimImaginaries_canonicalParameter_iff`.
4. Poizat's theorem (`hasElimImaginaries_of_weak_of_finiteTupleCoding` and
   `hasUniformElimImaginaries_of_weak_of_finiteTupleCoding`): weak elimination of imaginaries plus
   finite-set coding implies full elimination of imaginaries.
5. Concrete `DLO` witnesses: `(ℚ, ≤)` (`Language.order`) fails uniform elimination of imaginaries
   (`not_hasUniformElimImaginaries_rat_order`) while uniformly coding unordered pairs
   (`rat_order_unorderedPair_coded`).

## Main definitions

* `PaperLib.ModelTheory.Quotient.DefinableEquivSort`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.setoid`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.Quot`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.proj`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.mapEquiv`.
* `PaperLib.ModelTheory.Quotient.EqSort`,
  `PaperLib.ModelTheory.Quotient.EqFunctions`,
  `PaperLib.ModelTheory.Quotient.EqRelations`,
  `PaperLib.ModelTheory.Quotient.eqMSLanguage`,
  `PaperLib.ModelTheory.Quotient.EqCarrier`,
  `PaperLib.ModelTheory.Quotient.eqMSStructure`,
  `PaperLib.ModelTheory.Quotient.autToEqAut`,
  `PaperLib.ModelTheory.Quotient.eqAutToAut`,
  `PaperLib.ModelTheory.Quotient.autEquivEqAut`.
* `PaperLib.ModelTheory.Quotient.IsAutCanonicalCode`,
  `PaperLib.ModelTheory.Quotient.IsDefinableCanonicalCode`,
  `PaperLib.ModelTheory.Quotient.HasElimImaginaries`,
  `PaperLib.ModelTheory.Quotient.HasUniformElimImaginaries`,
  `PaperLib.ModelTheory.Quotient.HasWeakElimImaginaries`,
  `PaperLib.ModelTheory.Quotient.HasUniformWeakElimImaginaries`,
  `PaperLib.ModelTheory.Quotient.HasFiniteTupleCoding`,
  `PaperLib.ModelTheory.Quotient.HasUniformFiniteTupleCoding`.
* `PaperLib.ModelTheory.Quotient.ratShiftEquiv`,
  `PaperLib.ModelTheory.Quotient.signOrderEquivRat`,
  `PaperLib.ModelTheory.Quotient.pairEqRatFormula`,
  `PaperLib.ModelTheory.Quotient.unorderedPairEquivRat`.

## Main results

* `PaperLib.ModelTheory.Quotient.DefinableEquivSort.proj_eq_proj_iff`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.mapEquiv_proj`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.mapEquiv_refl`,
  `PaperLib.ModelTheory.Quotient.DefinableEquivSort.mapEquiv_comp`.
* `PaperLib.ModelTheory.Quotient.autEquivEqAut_refl`,
  `PaperLib.ModelTheory.Quotient.autEquivEqAut_comp`.
* `PaperLib.ModelTheory.Quotient.IsDefinableCanonicalCode.isAutCanonicalCode`,
  `PaperLib.ModelTheory.Quotient.uniformElimImaginaries_canonicalParameter_iff`,
  `PaperLib.ModelTheory.Quotient.hasElimImaginaries_of_weak_of_finiteTupleCoding`,
  `PaperLib.ModelTheory.Quotient.hasUniformElimImaginaries_of_weak_of_finiteTupleCoding`.
* `PaperLib.ModelTheory.Quotient.not_hasUniformElimImaginaries_rat_order`,
  `PaperLib.ModelTheory.Quotient.rat_order_unorderedPair_coded`.

## References

* S. Shelah, *Classification Theory and the Number of Non-Isomorphic Models*, 2nd ed.,
  North-Holland, 1990, Chapter III, ISBN 978-0-444-70260-9.
* B. Poizat, *Une théorie de Galois imaginaire*, J. Symbolic Logic **48** (1983), 1151–1170,
  doi:10.2307/2273680.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic **40**, Cambridge
  University Press, 2012, Chapter 8, doi:10.1017/CBO9781139015417.

## Tags

model theory, imaginaries, Shelah M^eq, elimination of imaginaries, canonical parameter, Poizat
-/

public section

universe u v u₁ w

namespace PaperLib.ModelTheory.Quotient

open FirstOrder FirstOrder.Language FirstOrder.MSLanguage

/-! ### 1. Definable Equivalence Relations and Quotient Sorts -/

section DefinableEquivSorts

/-- An `∅`-definable equivalence relation of arity `arity` on an `L`-structure `M`. -/
@[ext] structure DefinableEquivSort (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Type (max u v) where
  /-- Tuple arity of the ambient cartesian power `M ^ arity`. -/
  arity : ℕ
  /-- Defining `∅`-formula in free variables `Fin arity ⊕ Fin arity`. -/
  formula : L.Formula (Fin arity ⊕ Fin arity)
  /-- Witness that `formula` defines an equivalence relation on `Fin arity → M`. -/
  equiv : Equivalence (fun x y : Fin arity → M ↦ formula.Realize (Sum.elim x y))

namespace DefinableEquivSort

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The setoid on `Fin e.arity → M` induced by `e : DefinableEquivSort L M`. -/
@[expose] def setoid (e : DefinableEquivSort L M) : Setoid (Fin e.arity → M) where
  r x y := e.formula.Realize (Sum.elim x y)
  iseqv := e.equiv

/-- The imaginary quotient sort `M ^ e.arity / e` associated to `e`. -/
abbrev Quot (e : DefinableEquivSort L M) : Type w := Quotient e.setoid

/-- Quotient projection `Fin e.arity → M → e.Quot`. -/
@[expose] def proj (e : DefinableEquivSort L M) (x : Fin e.arity → M) : e.Quot :=
  Quotient.mk e.setoid x

/-- Soundness characterization for equality of quotient classes `e.proj x = e.proj y`. -/
@[simp] theorem proj_eq_proj_iff (e : DefinableEquivSort L M) (x y : Fin e.arity → M) :
    e.proj x = e.proj y ↔ e.formula.Realize (Sum.elim x y) :=
  Quotient.eq (r := e.setoid)

/-- An `L`-automorphism `σ : M ≃[L] M` induces a bijection on `e.Quot`. -/
@[expose] def mapEquiv (e : DefinableEquivSort L M) (σ : M ≃[L] M) : e.Quot ≃ e.Quot where
  toFun := Quotient.lift (fun x ↦ e.proj (σ ∘ x)) fun x y hxy ↦
    Quotient.sound (by
      change e.formula.Realize (Sum.elim (σ ∘ x) (σ ∘ y))
      rw [show Sum.elim (σ ∘ x) (σ ∘ y) = σ ∘ Sum.elim x y from
        funext fun z ↦ by cases z <;> rfl]
      exact (StrongHomClass.realize_formula σ e.formula).mpr hxy)
  invFun := Quotient.lift (fun x ↦ e.proj (σ.symm ∘ x)) fun x y hxy ↦
    Quotient.sound (by
      change e.formula.Realize (Sum.elim (σ.symm ∘ x) (σ.symm ∘ y))
      rw [show Sum.elim (σ.symm ∘ x) (σ.symm ∘ y) = σ.symm ∘ Sum.elim x y from
        funext fun z ↦ by cases z <;> rfl]
      exact (StrongHomClass.realize_formula σ.symm e.formula).mpr hxy)
  left_inv q := Quotient.inductionOn q fun x ↦ by
    change Quotient.lift _ _ (e.proj (σ ∘ x)) = e.proj x
    change e.proj (σ.symm ∘ (σ ∘ x)) = e.proj x
    congr 1; funext i; exact σ.symm_apply_apply (x i)
  right_inv q := Quotient.inductionOn q fun x ↦ by
    change Quotient.lift _ _ (e.proj (σ.symm ∘ x)) = e.proj x
    change e.proj (σ ∘ (σ.symm ∘ x)) = e.proj x
    congr 1; funext i; exact σ.apply_symm_apply (x i)

/-- Action of `e.mapEquiv σ` on a projected class `e.proj x`. -/
@[simp] theorem mapEquiv_proj (e : DefinableEquivSort L M) (σ : M ≃[L] M) (x : Fin e.arity → M) :
    e.mapEquiv σ (e.proj x) = e.proj (σ ∘ x) := rfl

/-- `mapEquiv` sends the identity automorphism to `Equiv.refl`. -/
@[simp] theorem mapEquiv_refl (e : DefinableEquivSort L M) :
    e.mapEquiv (FirstOrder.Language.Equiv.refl L M) = _root_.Equiv.refl e.Quot := by
  ext q; refine Quotient.inductionOn q fun x ↦ rfl

/-- `mapEquiv` preserves automorphism composition. -/
theorem mapEquiv_comp (e : DefinableEquivSort L M) (σ₁ σ₂ : M ≃[L] M) :
    e.mapEquiv (σ₂.comp σ₁) = (e.mapEquiv σ₁).trans (e.mapEquiv σ₂) := by
  ext q; refine Quotient.inductionOn q fun x ↦ rfl

end DefinableEquivSort

end DefinableEquivSorts

/-! ### 2. Shelah's Multi-Sorted Expansion $M^{\mathrm{eq}}$ and `Aut(M) ≃ Aut(M^{eq})` -/

section MeqConstruction

/-- Sort index set for Shelah's `M^{eq}`: `none` is the home sort and `some e` is the imaginary
sort for `e : DefinableEquivSort L M`. -/
abbrev EqSort (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type (max u v) :=
  Option (DefinableEquivSort L M)

/-- Function symbols of Shelah's `M^{eq}` language: original `L`-functions on the home sort `none`
and canonical quotient projections `proj e : none^arity → some e`. -/
inductive EqFunctions (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (n : ℕ) → (Fin n → EqSort L M) → EqSort L M → Type (max u v)
  | home {n : ℕ} (f : L.Functions n) : EqFunctions L M n (fun _ ↦ none) none
  | proj (e : DefinableEquivSort L M) : EqFunctions L M e.arity (fun _ ↦ none) (some e)

/-- Relation symbols of Shelah's `M^{eq}` language: original `L`-relations on the home sort
`none`. -/
inductive EqRelations (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (n : ℕ) → (Fin n → EqSort L M) → Type (max u v)
  | home {n : ℕ} (r : L.Relations n) : EqRelations L M n (fun _ ↦ none)

/-- Shelah's multi-sorted language `L^{eq}` over `EqSort L M`. -/
@[expose] def eqMSLanguage (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    MSLanguage.{max u v, max u v, max u v} (EqSort L M) where
  Functions := EqFunctions L M
  Relations := EqRelations L M

/-- Multi-sorted carrier family for Shelah's `M^{eq}`:
`M` at sort `none` and `e.Quot` at `some e`. -/
abbrev EqCarrier (L : Language.{u, v}) (M : Type w) [L.Structure M] : EqSort L M → Type w
  | none => M
  | some e => e.Quot

/-- Canonical multi-sorted `eqMSLanguage L M`-structure on `EqCarrier L M` (`M^{eq}`). -/
@[expose, instance_reducible] def eqMSStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : (eqMSLanguage L M).MSStructure (EqCarrier L M) where
  funMap {_ _ _} fn x := match fn with
    | .home f => Structure.funMap f x
    | .proj e => e.proj x
  relMap {_ _} rel := match rel with
    | .home r => { x | Structure.RelMap r x }

/-- Canonical lift of an `L`-automorphism `σ : M ≃[L] M` to an automorphism of `M^{eq}`. -/
@[expose] def autToEqAut (L : Language.{u, v}) (M : Type w) [L.Structure M] (σ : M ≃[L] M) :
    @FirstOrder.MSLanguage.Equiv (EqSort L M) (eqMSLanguage L M) (EqCarrier L M) (EqCarrier L M)
      (eqMSStructure L M) (eqMSStructure L M) :=
  let _ := eqMSStructure L M
  { toEquiv s := match s with
      | none => σ.toEquiv
      | some e => e.mapEquiv σ
    map_fun' {n σs s} fn x := by
      cases fn with
      | home f => exact σ.map_fun f x
      | proj e => rfl
    map_rel' {n σs} r x := by
      cases r with
      | home rel => exact σ.map_rel rel x }

/-- Restriction of an `eqMSLanguage`-automorphism of `M^{eq}` back to the home sort `M`. -/
@[expose] def eqAutToAut (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (Φ : @FirstOrder.MSLanguage.Equiv (EqSort L M) (eqMSLanguage L M)
      (EqCarrier L M) (EqCarrier L M) (eqMSStructure L M) (eqMSStructure L M)) :
    M ≃[L] M :=
  let _ := eqMSStructure L M
  { toEquiv := Φ.toEquiv none
    map_fun' {_} f x := Φ.map_fun (EqFunctions.home f) x
    map_rel' {_} r x := Φ.map_rel (EqRelations.home r) x }

/-- **Shelah's $M^{\mathrm{eq}}$ Automorphism Equivalence**: every `L`-automorphism of `M`
extends uniquely to an `L^{eq}`-automorphism of `M^{eq}` (`Aut(M) ≃ Aut(M^{eq})`), respecting
composition, identity, and inversion. -/
@[expose] def autEquivEqAut (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (M ≃[L] M) ≃
      @FirstOrder.MSLanguage.Equiv (EqSort L M) (eqMSLanguage L M)
        (EqCarrier L M) (EqCarrier L M) (eqMSStructure L M) (eqMSStructure L M) where
  toFun := autToEqAut L M
  invFun := eqAutToAut L M
  left_inv σ := by ext x; rfl
  right_inv Φ := by
    let _ := eqMSStructure L M
    ext s q
    cases s with
    | none => rfl
    | some e =>
      refine Quotient.inductionOn q fun x ↦ ?_
      change DefinableEquivSort.proj e ((Φ.toEquiv none) ∘ x) =
        (Φ.toEquiv (some e)) (DefinableEquivSort.proj e x)
      exact (Φ.map_fun (EqFunctions.proj e) x).symm

/-- `autEquivEqAut` respects the identity automorphism. -/
@[simp] theorem autEquivEqAut_refl (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    autEquivEqAut L M (FirstOrder.Language.Equiv.refl L M) =
      @FirstOrder.MSLanguage.Equiv.refl (EqSort L M) (eqMSLanguage L M) (EqCarrier L M)
        (eqMSStructure L M) := by
  let _ := eqMSStructure L M
  ext s q
  cases s with
  | none => rfl
  | some e =>
    refine Quotient.inductionOn q fun x ↦ ?_
    change DefinableEquivSort.proj e (FirstOrder.Language.Equiv.refl L M ∘ x) =
      DefinableEquivSort.proj e x
    rfl

/-- `autEquivEqAut` preserves composition of automorphisms. -/
theorem autEquivEqAut_comp (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (σ₁ σ₂ : M ≃[L] M) :
    autEquivEqAut L M (σ₂.comp σ₁) =
      @FirstOrder.MSLanguage.Equiv.comp (EqSort L M) (eqMSLanguage L M)
        (EqCarrier L M) (EqCarrier L M) (EqCarrier L M)
        (eqMSStructure L M) (eqMSStructure L M) (eqMSStructure L M)
        (autEquivEqAut L M σ₂) (autEquivEqAut L M σ₁) := by
  let _ := eqMSStructure L M
  ext s q
  cases s with
  | none => rfl
  | some e =>
    refine Quotient.inductionOn q fun x ↦ ?_
    change DefinableEquivSort.proj e (σ₂.comp σ₁ ∘ x) =
      DefinableEquivSort.proj e (σ₂ ∘ (σ₁ ∘ x))
    rfl

end MeqConstruction

/-! ### 3. Canonical Parameters, Elimination of Imaginaries, and Poizat's Theorem -/

section EliminationOfImaginaries

/-- A tuple `c : Fin k → M` is an *automorphism canonical code* for a set of tuples
`D : Set (α → M)` when an `L`-automorphism fixes `D` setwise iff it fixes `c` pointwise. -/
@[expose] def IsAutCanonicalCode (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {α : Type u₁} (D : Set (α → M)) (k : ℕ) (c : Fin k → M) : Prop :=
  ∀ σ : M ≃[L] M, (∀ x : α → M, x ∈ D ↔ (σ ∘ x) ∈ D) ↔ ∀ i : Fin k, σ (c i) = c i

/-- A pair `(ψ, c)` is a *definable canonical parameter* for a set `D : Set (Fin n → M)` when
`ψ(x; c)` defines `D` and `c` is the unique parameter tuple in `M^k` defining `D` via `ψ`. -/
@[expose] def IsDefinableCanonicalCode (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (D : Set (Fin n → M)) (k : ℕ) (ψ : L.Formula (Fin n ⊕ Fin k))
    (c : Fin k → M) : Prop :=
  (∀ x : Fin n → M, x ∈ D ↔ ψ.Realize (Sum.elim x c)) ∧
  ∀ c' : Fin k → M, (∀ x : Fin n → M, x ∈ D ↔ ψ.Realize (Sum.elim x c')) → c' = c

/-- Structure-level *elimination of imaginaries*: every class `[a]_e` of an `∅`-definable
equivalence relation `e` admits a definable canonical parameter `(k, ψ, c)`. -/
@[expose] def HasElimImaginaries (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (e : DefinableEquivSort L M) (a : Fin e.arity → M),
    ∃ (k : ℕ) (ψ : L.Formula (Fin e.arity ⊕ Fin k)) (c : Fin k → M),
      IsDefinableCanonicalCode L M {x | e.formula.Realize (Sum.elim x a)} k ψ c

/-- *Uniform elimination of imaginaries*: every `∅`-definable equivalence relation `e` admits a
single `(k, ψ)` assigning a unique canonical code `c : Fin k → M` to every class `[a]_e`. -/
@[expose] def HasUniformElimImaginaries (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ e : DefinableEquivSort L M,
    ∃ (k : ℕ) (ψ : L.Formula (Fin e.arity ⊕ Fin k)),
      ∀ a : Fin e.arity → M, ∃ c : Fin k → M,
        IsDefinableCanonicalCode L M {x | e.formula.Realize (Sum.elim x a)} k ψ c

/-- *Weak elimination of imaginaries*: every class `[a]_e` is defined by `ψ(x; c)` whose set of
alternative parameter codes `{c' | ∀ x, e(x, a) ↔ ψ(x, c')}` is finite. -/
@[expose] def HasWeakElimImaginaries (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (e : DefinableEquivSort L M) (a : Fin e.arity → M),
    ∃ (k : ℕ) (ψ : L.Formula (Fin e.arity ⊕ Fin k)) (c : Fin k → M),
      (∀ x : Fin e.arity → M, e.formula.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x c)) ∧
      {c' : Fin k → M | ∀ x : Fin e.arity → M,
        e.formula.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x c')}.Finite

/-- *Uniform weak elimination of imaginaries*: every `e : DefinableEquivSort L M` has a single
`(k, N, ψ)` such that every class `[a]_e` is coded by at least one `c` and at most `N` codes. -/
@[expose] def HasUniformWeakElimImaginaries (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ e : DefinableEquivSort L M,
    ∃ (k N : ℕ) (ψ : L.Formula (Fin e.arity ⊕ Fin k)),
      ∀ a : Fin e.arity → M,
        (∃ c : Fin k → M, ∀ x : Fin e.arity → M,
          e.formula.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x c)) ∧
        {c' : Fin k → M | ∀ x : Fin e.arity → M,
          e.formula.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x c')}.encard ≤ N

/-- *Finite tuple coding*: every nonempty finite set `F` of `k`-tuples has a definable canonical
parameter. -/
@[expose] def HasFiniteTupleCoding (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (k : ℕ) (F : Finset (Fin k → M)), F.Nonempty →
    ∃ (m : ℕ) (θ : L.Formula (Fin k ⊕ Fin m)) (d : Fin m → M),
      IsDefinableCanonicalCode L M (F : Set (Fin k → M)) m θ d

/-- *Uniform finite tuple coding*: for each `k` and size bound `N`, a single `(m, θ)` codes every
nonempty finite set `F` of `k`-tuples with `F.card ≤ N` via a unique parameter `d`. -/
@[expose] def HasUniformFiniteTupleCoding (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ (k N : ℕ), ∃ (m : ℕ) (θ : L.Formula (Fin k ⊕ Fin m)),
    ∀ F : Finset (Fin k → M), F.Nonempty → F.card ≤ N →
      ∃ d : Fin m → M, IsDefinableCanonicalCode L M (F : Set (Fin k → M)) m θ d

/-- Every definable canonical code `c` for `D` is an automorphism canonical code for `D`. -/
theorem IsDefinableCanonicalCode.isAutCanonicalCode {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n k : ℕ} {D : Set (Fin n → M)} {ψ : L.Formula (Fin n ⊕ Fin k)}
    {c : Fin k → M} (hcode : IsDefinableCanonicalCode L M D k ψ c) :
    IsAutCanonicalCode L M D k c := by
  intro σ
  refine ⟨fun hD ↦ ?_, fun hc x ↦ ?_⟩
  · have huniq : ∀ x : Fin n → M, x ∈ D ↔ ψ.Realize (Sum.elim x (σ ∘ c)) := fun x ↦ by
      have h1 : σ.symm ∘ x ∈ D ↔ x ∈ D := by
        have hstep := hD (σ.symm ∘ x)
        rwa [show σ ∘ (σ.symm ∘ x) = x from funext fun i ↦ σ.apply_symm_apply _] at hstep
      constructor
      · intro hx
        have hr := (hcode.1 (σ.symm ∘ x)).mp (h1.mpr hx)
        rw [← StrongHomClass.realize_formula σ ψ, show σ ∘ Sum.elim (σ.symm ∘ x) c =
          Sum.elim x (σ ∘ c) from funext fun z ↦ by
            cases z with | inl i => exact σ.apply_symm_apply _ | inr j => rfl] at hr
        exact hr
      · intro hr
        rw [show Sum.elim x (σ ∘ c) = σ ∘ Sum.elim (σ.symm ∘ x) c from funext fun z ↦ by
            cases z with | inl i => exact (σ.apply_symm_apply _).symm | inr j => rfl,
          StrongHomClass.realize_formula σ ψ] at hr
        exact h1.mp ((hcode.1 (σ.symm ∘ x)).mpr hr)
    exact fun i ↦ congrFun (hcode.2 (σ ∘ c) huniq) i
  · have hstep := (StrongHomClass.realize_formula σ ψ (v := Sum.elim x c)).symm
    have hcomp : σ ∘ Sum.elim x c = Sum.elim (σ ∘ x) c := funext fun z ↦ by
      cases z with | inl i => rfl | inr j => exact hc j
    rw [hcomp] at hstep
    exact (hcode.1 x).trans (hstep.trans (hcode.1 (σ ∘ x)).symm)

/-- **Uniform Elimination of Imaginaries & Canonical Parameter Characterization**:
1. Uniform elimination of imaginaries implies structure-level elimination of imaginaries.
2. Under `HasUniformElimImaginaries L M`, every `e : DefinableEquivSort L M` admits a canonical
   parameter map `cb : (Fin e.arity → M) → Fin k → M` satisfying `cb a = cb b ↔ e(a, b)`,
   `Aut`-equivariance `cb (σ ∘ a) = σ ∘ cb a`, and `IsAutCanonicalCode` for each class `[a]_e`. -/
theorem uniformElimImaginaries_canonicalParameter_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    (HasUniformElimImaginaries L M → HasElimImaginaries L M) ∧
    (HasUniformElimImaginaries L M ↔
      ∀ e : DefinableEquivSort L M,
        ∃ (k : ℕ) (ψ : L.Formula (Fin e.arity ⊕ Fin k)) (cb : (Fin e.arity → M) → Fin k → M),
          (∀ a : Fin e.arity → M,
            IsDefinableCanonicalCode L M {x | e.formula.Realize (Sum.elim x a)} k ψ (cb a)) ∧
          (∀ a b : Fin e.arity → M, cb a = cb b ↔ e.formula.Realize (Sum.elim a b)) ∧
          (∀ (σ : M ≃[L] M) (a : Fin e.arity → M), cb (σ ∘ a) = σ ∘ cb a)) := by
  refine ⟨fun hu e a ↦ ?_, fun hu ↦ ?_, fun hcb e ↦ ?_⟩
  · obtain ⟨k, ψ, hc⟩ := hu e
    obtain ⟨c, hcode⟩ := hc a
    exact ⟨k, ψ, c, hcode⟩
  · intro e
    obtain ⟨k, ψ, hc⟩ := hu e
    choose cb hcb using hc
    refine ⟨k, ψ, cb, hcb, fun a b ↦ ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩, fun σ a ↦ ?_⟩
    · have haa : a ∈ {x | e.formula.Realize (Sum.elim x a)} := e.equiv.refl a
      rw [(hcb a).1 a, heq, ← (hcb b).1 a] at haa
      exact haa
    · refine (hcb b).2 (cb a) fun x ↦ ?_
      rw [← (hcb a).1 x]
      exact ⟨fun hxb ↦ e.equiv.trans hxb (e.equiv.symm hab), fun hxa ↦ e.equiv.trans hxa hab⟩
    · refine ((hcb (σ ∘ a)).2 (σ ∘ cb a) fun x ↦ ?_).symm
      change e.formula.Realize (Sum.elim x (σ ∘ a)) ↔ ψ.Realize (Sum.elim x (σ ∘ cb a))
      have h1 : e.formula.Realize (Sum.elim x (σ ∘ a)) ↔
          e.formula.Realize (Sum.elim (σ.symm ∘ x) a) := by
        rw [show Sum.elim x (σ ∘ a) = σ ∘ Sum.elim (σ.symm ∘ x) a from funext fun z ↦ by
          cases z with | inl i => exact (σ.apply_symm_apply _).symm | inr j => rfl]
        exact StrongHomClass.realize_formula σ e.formula
      have h2 : ψ.Realize (Sum.elim x (σ ∘ cb a)) ↔
          ψ.Realize (Sum.elim (σ.symm ∘ x) (cb a)) := by
        rw [show Sum.elim x (σ ∘ cb a) = σ ∘ Sum.elim (σ.symm ∘ x) (cb a) from funext fun z ↦ by
          cases z with | inl i => exact (σ.apply_symm_apply _).symm | inr j => rfl]
        exact StrongHomClass.realize_formula σ ψ
      rw [h1, h2]
      exact (hcb a).1 (σ.symm ∘ x)
  · obtain ⟨k, ψ, cb, hcb, _, _⟩ := hcb e
    exact ⟨k, ψ, fun a ↦ ⟨cb a, hcb a⟩⟩

private noncomputable def poizatUnivBody {L : Language.{u, v}} {n k m : ℕ}
    (ψ : L.Formula (Fin n ⊕ Fin k)) (θ : L.Formula (Fin k ⊕ Fin m)) :
    L.Formula (Fin n ⊕ Fin m) :=
  Formula.iAlls (Fin k)
    ((Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) θ).imp
      (Formula.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ψ))

private lemma realize_poizatUnivBody {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n k m : ℕ} (ψ : L.Formula (Fin n ⊕ Fin k)) (θ : L.Formula (Fin k ⊕ Fin m))
    (u : Fin n → M) (w : Fin m → M) :
    (poizatUnivBody ψ θ).Realize (Sum.elim u w) ↔
      ∀ c : Fin k → M, θ.Realize (Sum.elim c w) → ψ.Realize (Sum.elim u c) := by
  simp only [poizatUnivBody, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel]
  refine forall_congr' fun c ↦ imp_congr (Eq.to_iff (congr_arg θ.Realize ?_))
    (Eq.to_iff (congr_arg ψ.Realize ?_)) <;> funext s <;> cases s <;> rfl

private noncomputable def poizatCodeFormula {L : Language.{u, v}} {n k m : ℕ}
    (ψ : L.Formula (Fin n ⊕ Fin k)) (θ : L.Formula (Fin k ⊕ Fin m)) :
    L.Formula (Fin n ⊕ Fin m) :=
  let cExists : L.Formula (Fin n ⊕ Fin m) :=
    Formula.relabel (Sum.inr : Fin m → Fin n ⊕ Fin m)
      (∼(Formula.iAlls (Fin k)
        (∼(Formula.relabel (Sum.elim Sum.inr Sum.inl : Fin k ⊕ Fin m → Fin m ⊕ Fin k) θ))))
  let univBody := poizatUnivBody ψ θ
  let compatConj : L.Formula (Fin n ⊕ Fin m) :=
    Formula.relabel (Sum.inr : Fin m → Fin n ⊕ Fin m) (Formula.iAlls (Fin k)
      ((Formula.relabel (Sum.elim Sum.inr Sum.inl : Fin k ⊕ Fin m → Fin m ⊕ Fin k) θ).imp
        (Formula.iAlls (Fin n)
          ((Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ψ).iff
            (Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) univBody)))))
  let maxConj : L.Formula (Fin n ⊕ Fin m) :=
    Formula.relabel (Sum.inr : Fin m → Fin n ⊕ Fin m) (Formula.iAlls (Fin k)
      ((Formula.iAlls (Fin n)
        ((Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) univBody).iff
          (Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ψ))).imp
        (Formula.relabel (Sum.elim Sum.inr Sum.inl : Fin k ⊕ Fin m → Fin m ⊕ Fin k) θ)))
  cExists ⊓ univBody ⊓ compatConj ⊓ maxConj

private lemma realize_poizatCodeFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n k m : ℕ} (ψ : L.Formula (Fin n ⊕ Fin k)) (θ : L.Formula (Fin k ⊕ Fin m))
    (x : Fin n → M) (z : Fin m → M) :
    (poizatCodeFormula ψ θ).Realize (Sum.elim x z) ↔
      (∃ c : Fin k → M, θ.Realize (Sum.elim c z)) ∧
      (∀ c : Fin k → M, θ.Realize (Sum.elim c z) → ψ.Realize (Sum.elim x c)) ∧
      (∀ c' : Fin k → M, θ.Realize (Sum.elim c' z) → ∀ y : Fin n → M,
        ψ.Realize (Sum.elim y c') ↔ ∀ c : Fin k → M, θ.Realize (Sum.elim c z) →
          ψ.Realize (Sum.elim y c)) ∧
      (∀ c'' : Fin k → M,
        (∀ y : Fin n → M,
          (∀ c : Fin k → M, θ.Realize (Sum.elim c z) → ψ.Realize (Sum.elim y c)) ↔
            ψ.Realize (Sum.elim y c'')) → θ.Realize (Sum.elim c'' z)) := by
  simp only [poizatCodeFormula, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_not, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [not_forall_not]
    refine exists_congr fun c ↦ Eq.to_iff (congr_arg θ.Realize ?_)
    funext s; cases s <;> rfl
  · exact realize_poizatUnivBody ψ θ x z
  · refine forall_congr' fun c' ↦ imp_congr (Eq.to_iff (congr_arg θ.Realize ?_))
      (forall_congr' fun y ↦ iff_congr (Eq.to_iff (congr_arg ψ.Realize ?_)) ?_)
    · funext s; cases s <;> rfl
    · funext s; cases s <;> rfl
    · rw [show ((Sum.elim (Sum.elim (Sum.elim x z ∘ Sum.inr) c') y) ∘
          Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) = Sum.elim y z from funext fun s ↦ by
            cases s <;> rfl]
      exact realize_poizatUnivBody ψ θ y z
  · refine forall_congr' fun c'' ↦ imp_congr (forall_congr' fun y ↦ iff_congr ?_
      (Eq.to_iff (congr_arg ψ.Realize ?_))) (Eq.to_iff (congr_arg θ.Realize ?_))
    · rw [show ((Sum.elim (Sum.elim (Sum.elim x z ∘ Sum.inr) c'') y) ∘
          Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) = Sum.elim y z from funext fun s ↦ by
            cases s <;> rfl]
      exact realize_poizatUnivBody ψ θ y z
    · funext s; cases s <;> rfl
    · funext s; cases s <;> rfl

/-- **Poizat's Theorem (Structure-Level)**: weak elimination of imaginaries together with finite
tuple coding implies full elimination of imaginaries. -/
theorem hasElimImaginaries_of_weak_of_finiteTupleCoding {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hw : HasWeakElimImaginaries L M) (hc : HasFiniteTupleCoding L M) :
    HasElimImaginaries L M := by
  classical
  intro e a
  obtain ⟨k, ψ, c₀, hc₀, hS_fin⟩ := hw e a
  let F : Finset (Fin k → M) := hS_fin.toFinset
  have hF_ne : F.Nonempty := ⟨c₀, hS_fin.mem_toFinset.mpr hc₀⟩
  obtain ⟨m, θ, d, hd_code⟩ := hc k F hF_ne
  refine ⟨m, poizatCodeFormula ψ θ, d, fun x ↦ ?_, fun d' hd' ↦ ?_⟩
  · rw [realize_poizatCodeFormula]
    have hd_iff : ∀ c : Fin k → M, θ.Realize (Sum.elim c d) ↔ c ∈ F := fun c ↦
      (hd_code.1 c).symm
    have hF_iff : ∀ c : Fin k → M, c ∈ F ↔ ∀ y, e.formula.Realize (Sum.elim y a) ↔
        ψ.Realize (Sum.elim y c) := fun c ↦ hS_fin.mem_toFinset
    refine ⟨fun hxa ↦ ⟨⟨c₀, (hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)⟩,
      fun c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) x).mp hxa,
      fun c' hcd' y ↦ ?_, fun c'' hc'' ↦ ?_⟩, fun ⟨_, hfor, _, _⟩ ↦ ?_⟩
    · refine ((hF_iff c').mp ((hd_iff c').mp hcd') y).symm.trans
        ⟨fun hya c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) y).mp hya,
         fun hall ↦ (hc₀ y).mpr (hall c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))⟩
    · refine (hd_iff c'').mpr ((hF_iff c'').mpr fun y ↦ ?_)
      rw [← hc'' y]
      exact ⟨fun hya c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) y).mp hya,
        fun hall ↦ (hc₀ y).mpr (hall c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))⟩
    · exact (hc₀ x).mpr (hfor c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))
  · have ha_mem : e.formula.Realize (Sum.elim a a) := e.equiv.refl a
    have hpoiz := (realize_poizatCodeFormula ψ θ a d').mp ((hd' a).mp ha_mem)
    rcases hpoiz with ⟨⟨c_wit, hcwit⟩, _, hcompat, hmax⟩
    have hfib : ∀ y : Fin e.arity → M,
        (∀ c : Fin k → M, θ.Realize (Sum.elim c d') → ψ.Realize (Sum.elim y c)) ↔
          e.formula.Realize (Sum.elim y a) := by
      intro y
      have hy_iff := (hd' y).trans (realize_poizatCodeFormula ψ θ y d')
      refine ⟨fun hall ↦ hy_iff.mpr ⟨⟨c_wit, hcwit⟩, hall, hcompat, hmax⟩,
        fun hya ↦ (hy_iff.mp hya).2.1⟩
    refine hd_code.2 d' fun c ↦ ?_
    change c ∈ F ↔ θ.Realize (Sum.elim c d')
    rw [hS_fin.mem_toFinset]
    refine ⟨fun hc_spec ↦ hmax c fun y ↦ (hfib y).trans (hc_spec y),
      fun hcd' y ↦ (hfib y).symm.trans (hcompat c hcd' y).symm⟩

/-- **Poizat's Theorem (Uniform Version)**: uniform weak elimination of imaginaries together with
uniform finite tuple coding implies uniform elimination of imaginaries. -/
theorem hasUniformElimImaginaries_of_weak_of_finiteTupleCoding {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hw : HasUniformWeakElimImaginaries L M)
    (hc : HasUniformFiniteTupleCoding L M) : HasUniformElimImaginaries L M := by
  classical
  intro e
  obtain ⟨k, N, ψ, hspec⟩ := hw e
  obtain ⟨m, θ, hcode⟩ := hc k N
  refine ⟨m, poizatCodeFormula ψ θ, fun a ↦ ?_⟩
  obtain ⟨⟨c₀, hc₀⟩, hcard⟩ := hspec a
  let S : Set (Fin k → M) :=
    {c' : Fin k → M | ∀ x : Fin e.arity → M,
      e.formula.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x c')}
  have hS_fin : S.Finite := Set.finite_of_encard_le_coe hcard
  let F : Finset (Fin k → M) := hS_fin.toFinset
  have hF_ne : F.Nonempty := ⟨c₀, hS_fin.mem_toFinset.mpr hc₀⟩
  have hF_card : F.card ≤ N := by
    have h1 : (F.card : ℕ∞) = S.encard := by rw [← hS_fin.encard_eq_coe_toFinset_card]
    exact ENat.natCast_le_natCast.mp (h1 ▸ hcard)
  obtain ⟨d, hd_code⟩ := hcode F hF_ne hF_card
  refine ⟨d, fun x ↦ ?_, fun d' hd' ↦ ?_⟩
  · rw [realize_poizatCodeFormula]
    have hd_iff : ∀ c : Fin k → M, θ.Realize (Sum.elim c d) ↔ c ∈ F := fun c ↦
      (hd_code.1 c).symm
    have hF_iff : ∀ c : Fin k → M, c ∈ F ↔ ∀ y, e.formula.Realize (Sum.elim y a) ↔
        ψ.Realize (Sum.elim y c) := fun c ↦ hS_fin.mem_toFinset
    refine ⟨fun hxa ↦ ⟨⟨c₀, (hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)⟩,
      fun c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) x).mp hxa,
      fun c' hcd' y ↦ ?_, fun c'' hc'' ↦ ?_⟩, fun ⟨_, hfor, _, _⟩ ↦ ?_⟩
    · refine ((hF_iff c').mp ((hd_iff c').mp hcd') y).symm.trans
        ⟨fun hya c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) y).mp hya,
         fun hall ↦ (hc₀ y).mpr (hall c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))⟩
    · refine (hd_iff c'').mpr ((hF_iff c'').mpr fun y ↦ ?_)
      rw [← hc'' y]
      exact ⟨fun hya c hcd ↦ ((hF_iff c).mp ((hd_iff c).mp hcd) y).mp hya,
        fun hall ↦ (hc₀ y).mpr (hall c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))⟩
    · exact (hc₀ x).mpr (hfor c₀ ((hd_iff c₀).mpr (hS_fin.mem_toFinset.mpr hc₀)))
  · have ha_mem : e.formula.Realize (Sum.elim a a) := e.equiv.refl a
    have hpoiz := (realize_poizatCodeFormula ψ θ a d').mp ((hd' a).mp ha_mem)
    rcases hpoiz with ⟨⟨c_wit, hcwit⟩, _, hcompat, hmax⟩
    have hfib : ∀ y : Fin e.arity → M,
        (∀ c : Fin k → M, θ.Realize (Sum.elim c d') → ψ.Realize (Sum.elim y c)) ↔
          e.formula.Realize (Sum.elim y a) := by
      intro y
      have hy_iff := (hd' y).trans (realize_poizatCodeFormula ψ θ y d')
      refine ⟨fun hall ↦ hy_iff.mpr ⟨⟨c_wit, hcwit⟩, hall, hcompat, hmax⟩,
        fun hya ↦ (hy_iff.mp hya).2.1⟩
    refine hd_code.2 d' fun c ↦ ?_
    change c ∈ F ↔ θ.Realize (Sum.elim c d')
    rw [hS_fin.mem_toFinset]
    refine ⟨fun hc_spec ↦ hmax c fun y ↦ (hfib y).trans (hc_spec y),
      fun hcd' y ↦ (hfib y).symm.trans (hcompat c hcd' y).symm⟩

end EliminationOfImaginaries

/-! ### 4. Dense Linear Orders (`DLO`): Failure of Uniform EI vs Unordered Pair Coding -/

section DLOImaginaries

/-- Translation automorphism `x ↦ x + q` on `(ℚ, ≤)` in `Language.order`. -/
@[expose] def ratShiftEquiv (q : ℚ) :
    @FirstOrder.Language.Equiv Language.order ℚ ℚ
      (Language.orderStructure ℚ) (Language.orderStructure ℚ) :=
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  { toEquiv := _root_.Equiv.addRight q
    map_fun' {n} fn _ := isEmptyElim fn
    map_rel' {n} r xs := by
      cases r
      change (xs 0 + q) ≤ (xs 1 + q) ↔ xs 0 ≤ xs 1
      exact add_le_add_iff_right q }

/-- Canonical 2-class `∅`-definable equivalence relation on `ℚ^2` equating `(x₀, x₁)` and
`(y₀, y₁)` iff `(x₀ < x₁ ↔ y₀ < y₁)`. -/
@[expose] def signOrderEquivRat :
    @DefinableEquivSort Language.order ℚ (Language.orderStructure ℚ) :=
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let ltL : Language.order.Formula (Fin 2 ⊕ Fin 2) :=
    Term.le (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ⊓
      ∼((Term.var (Sum.inl (Sum.inl 0))).bdEqual (Term.var (Sum.inl (Sum.inl 1))))
  let ltR : Language.order.Formula (Fin 2 ⊕ Fin 2) :=
    Term.le (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inr 1))) ⊓
      ∼((Term.var (Sum.inl (Sum.inr 0))).bdEqual (Term.var (Sum.inl (Sum.inr 1))))
  { arity := 2
    formula := ltL.iff ltR
    equiv :=
      { refl := fun x ↦ by
          simp [ltL, ltR, Formula.Realize, BoundedFormula.Realize]
        symm := fun {x y} h ↦ by
          simp only [ltL, ltR, Formula.Realize, BoundedFormula.realize_iff,
            BoundedFormula.realize_inf, BoundedFormula.realize_not,
            BoundedFormula.realize_bdEqual] at h ⊢
          exact h.symm
        trans := fun {x y z} hxy hyz ↦ by
          simp only [ltL, ltR, Formula.Realize, BoundedFormula.realize_iff,
            BoundedFormula.realize_inf, BoundedFormula.realize_not,
            BoundedFormula.realize_bdEqual] at hxy hyz ⊢
          exact hxy.trans hyz } }

/-- **`DLO` Failure of Uniform Elimination of Imaginaries**: `(ℚ, ≤)` fails both
`HasUniformElimImaginaries` and `HasUniformWeakElimImaginaries` over `∅` because `signOrderEquivRat`
has two distinct `Aut(ℚ, ≤)`-invariant classes while `ℚ` has no fixed points under translations. -/
theorem not_hasUniformElimImaginaries_rat_order :
    ¬ @HasUniformElimImaginaries Language.order ℚ (Language.orderStructure ℚ) ∧
    ¬ @HasUniformWeakElimImaginaries Language.order ℚ (Language.orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hweak : ¬ HasUniformWeakElimImaginaries Language.order ℚ := by
    intro hw
    obtain ⟨k, N, ψ, hspec⟩ := hw signOrderEquivRat
    let a₀ : Fin 2 → ℚ := ![0, 1]
    let a₁ : Fin 2 → ℚ := ![1, 0]
    have hna : ¬ signOrderEquivRat.formula.Realize (Sum.elim a₀ a₁) := by
      simp [signOrderEquivRat, a₀, a₁, Formula.Realize, BoundedFormula.Realize]
    rcases k with _ | k
    · obtain ⟨⟨c₀, hc₀⟩, _⟩ := hspec a₀
      obtain ⟨⟨c₁, hc₁⟩, _⟩ := hspec a₁
      have hceq : c₀ = c₁ := Subsingleton.elim c₀ c₁
      have ha₀ : signOrderEquivRat.formula.Realize (Sum.elim a₀ a₀) :=
        signOrderEquivRat.equiv.refl a₀
      rw [hc₀ a₀, hceq, ← hc₁ a₀] at ha₀
      exact hna ha₀
    · obtain ⟨⟨c₀, hc₀⟩, hcard⟩ := hspec a₀
      have hfin : {c' : Fin (k + 1) → ℚ | ∀ x, signOrderEquivRat.formula.Realize
          (Sum.elim x a₀) ↔ ψ.Realize (Sum.elim x c')}.Finite :=
        Set.finite_of_encard_le_coe hcard
      have hinj : Function.Injective (fun q : ℚ ↦ ratShiftEquiv q ∘ c₀) := fun q₁ q₂ hq ↦ by
        have h0 := congrFun hq 0
        change c₀ 0 + q₁ = c₀ 0 + q₂ at h0
        exact add_left_cancel h0
      have hsub : Set.range (fun q : ℚ ↦ ratShiftEquiv q ∘ c₀) ⊆
          {c' : Fin (k + 1) → ℚ | ∀ x, signOrderEquivRat.formula.Realize
            (Sum.elim x a₀) ↔ ψ.Realize (Sum.elim x c')} := by
        rintro _ ⟨q, rfl⟩ x
        have hsh_inv : ∀ y : Fin 2 → ℚ,
            signOrderEquivRat.formula.Realize (Sum.elim ((ratShiftEquiv q).symm ∘ y) a₀) ↔
              signOrderEquivRat.formula.Realize (Sum.elim y a₀) := fun y ↦ by
          simp only [signOrderEquivRat, Formula.Realize, BoundedFormula.realize_iff,
            BoundedFormula.realize_inf, BoundedFormula.realize_not,
            BoundedFormula.realize_bdEqual]
          have hsh : ∀ u v : ℚ,
              ((ratShiftEquiv q).symm u ≤ (ratShiftEquiv q).symm v ↔ u ≤ v) := fun u v ↦ by
            have hu : (ratShiftEquiv q).symm u + q = u := (ratShiftEquiv q).apply_symm_apply u
            have hv : (ratShiftEquiv q).symm v + q = v := (ratShiftEquiv q).apply_symm_apply v
            rw [← add_le_add_iff_right q, hu, hv]
          have hrel : ((ratShiftEquiv q).symm ∘ y) 0 ≤ ((ratShiftEquiv q).symm ∘ y) 1 ∧
              ((ratShiftEquiv q).symm ∘ y) 0 ≠ ((ratShiftEquiv q).symm ∘ y) 1 ↔
              y 0 ≤ y 1 ∧ y 0 ≠ y 1 := by
            simp only [Function.comp_apply, hsh, ne_eq, EmbeddingLike.apply_eq_iff_eq]
          exact iff_congr hrel Iff.rfl
        have hψ : ψ.Realize (Sum.elim x (ratShiftEquiv q ∘ c₀)) ↔
            ψ.Realize (Sum.elim ((ratShiftEquiv q).symm ∘ x) c₀) := by
          rw [show Sum.elim x (ratShiftEquiv q ∘ c₀) =
            ratShiftEquiv q ∘ Sum.elim ((ratShiftEquiv q).symm ∘ x) c₀ from funext fun z ↦ by
              cases z with
              | inl i => exact ((ratShiftEquiv q).apply_symm_apply _).symm
              | inr j => rfl]
          exact StrongHomClass.realize_formula (ratShiftEquiv q) ψ
        rw [hψ, ← hc₀ ((ratShiftEquiv q).symm ∘ x), hsh_inv x]
      exact (Set.infinite_range_of_injective hinj).not_finite (hfin.subset hsub)
  refine ⟨fun hu ↦ hweak fun e ↦ ?_, hweak⟩
  obtain ⟨k, ψ, hc⟩ := hu e
  refine ⟨k, 1, ψ, fun a ↦ ?_⟩
  obtain ⟨c, hcode⟩ := hc a
  refine ⟨⟨c, hcode.1⟩, ?_⟩
  have hsing : {c' : Fin k → ℚ | ∀ x, e.formula.Realize (Sum.elim x a) ↔
      ψ.Realize (Sum.elim x c')} = {c} := Set.ext fun c' ↦
    ⟨fun h ↦ hcode.2 c' h, fun hc' ↦ hc' ▸ hcode.1⟩
  rw [hsing, Set.encard_singleton]; exact le_rfl

/-- Defining `∅`-formula for unordered pair equality `{x₀, x₁} = {y₀, y₁}` on `ℚ^2`. -/
@[expose] def pairEqRatFormula : Language.order.Formula (Fin 2 ⊕ Fin 2) :=
  ((Term.var (Sum.inl (Sum.inl 0))).bdEqual (Term.var (Sum.inl (Sum.inr 0))) ⊓
    (Term.var (Sum.inl (Sum.inl 1))).bdEqual (Term.var (Sum.inl (Sum.inr 1)))) ⊔
  ((Term.var (Sum.inl (Sum.inl 0))).bdEqual (Term.var (Sum.inl (Sum.inr 1))) ⊓
    (Term.var (Sum.inl (Sum.inl 1))).bdEqual (Term.var (Sum.inl (Sum.inr 0))))

private lemma realize_pairEqRatFormula (x y : Fin 2 → ℚ) :
    @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
      (Sum.elim x y) ↔ ({x 0, x 1} : Set ℚ) = {y 0, y 1} := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  simp only [pairEqRatFormula, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
  change (x 0 = y 0 ∧ x 1 = y 1) ∨ (x 0 = y 1 ∧ x 1 = y 0) ↔ ({x 0, x 1} : Set ℚ) = {y 0, y 1}
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [h0, h1]
    · rw [h0, h1, Set.pair_comm]
  · intro heq
    have hx0 : x 0 = y 0 ∨ x 0 = y 1 := by
      have h : x 0 ∈ ({y 0, y 1} : Set ℚ) := by rw [← heq]; simp
      simpa using h
    have hx1 : x 1 = y 0 ∨ x 1 = y 1 := by
      have h : x 1 ∈ ({y 0, y 1} : Set ℚ) := by rw [← heq]; simp
      simpa using h
    have hy0 : y 0 = x 0 ∨ y 0 = x 1 := by
      have h : y 0 ∈ ({x 0, x 1} : Set ℚ) := by rw [heq]; simp
      simpa using h
    have hy1 : y 1 = x 0 ∨ y 1 = x 1 := by
      have h : y 1 ∈ ({x 0, x 1} : Set ℚ) := by rw [heq]; simp
      simpa using h
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · rcases hy1 with h3 | h3
      · exact Or.inl ⟨h0, h1.trans (h0.symm.trans h3.symm)⟩
      · exact Or.inl ⟨h0, h3.symm⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · rcases hy0 with h2 | h2
      · exact Or.inl ⟨h2.symm, h1⟩
      · exact Or.inr ⟨h0, h2.symm⟩

private lemma equiv_pairEqRatFormula :
    @Equivalence (Fin 2 → ℚ) (fun x y ↦
      @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
        (Sum.elim x y)) :=
  { refl := fun x ↦ (realize_pairEqRatFormula x x).mpr rfl
    symm := fun {x y} h ↦ (realize_pairEqRatFormula y x).mpr
      ((realize_pairEqRatFormula x y).mp h).symm
    trans := fun {x y z} h1 h2 ↦ (realize_pairEqRatFormula x z).mpr
      (((realize_pairEqRatFormula x y).mp h1).trans
        ((realize_pairEqRatFormula y z).mp h2)) }

/-- `∅`-definable equivalence relation on `ℚ^2` equating `(x₀, x₁)` and `(y₀, y₁)` iff
`{x₀, x₁} = {y₀, y₁}`. -/
def unorderedPairEquivRat :
    @DefinableEquivSort Language.order ℚ (Language.orderStructure ℚ) :=
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  { arity := 2
    formula := pairEqRatFormula
    equiv := equiv_pairEqRatFormula }

/-- Positive companion in `DLO`: unordered pairs `{x₀, x₁}` of rationals are uniformly coded
by ordered pairs `(min x₀ x₁, max x₀ x₁)` in `ℚ^2`. -/
theorem rat_order_unorderedPair_coded :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    ∃ ψ : Language.order.Formula (Fin 2 ⊕ Fin 2),
      (∀ x y : Fin 2 → ℚ, pairEqRatFormula.Realize (Sum.elim x y) ↔
        ({x 0, x 1} : Set ℚ) = {y 0, y 1}) ∧
      (∀ a : Fin 2 → ℚ, ∃ c : Fin 2 → ℚ,
        IsDefinableCanonicalCode Language.order ℚ
          {x | pairEqRatFormula.Realize (Sum.elim x a)} 2 ψ c) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let ψ : Language.order.Formula (Fin 2 ⊕ Fin 2) :=
    pairEqRatFormula ⊓
      Term.le (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inr 1)))
  refine ⟨ψ, realize_pairEqRatFormula, fun a ↦ ?_⟩
  refine ⟨![min (a 0) (a 1), max (a 0) (a 1)], fun x ↦ ?_, fun c' hc' ↦ ?_⟩
  · have hmin : ({min (a 0) (a 1), max (a 0) (a 1)} : Set ℚ) = {a 0, a 1} := by
      rcases le_total (a 0) (a 1) with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, Set.pair_comm]
    dsimp only [ψ]
    simp only [Set.mem_ofPred_eq, Formula.realize_inf]
    change @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
        (Sum.elim x a) ↔
      @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
          (Sum.elim x ![min (a 0) (a 1), max (a 0) (a 1)]) ∧
        min (a 0) (a 1) ≤ max (a 0) (a 1)
    rw [realize_pairEqRatFormula, realize_pairEqRatFormula]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hmin]
    exact ⟨fun h ↦ ⟨h, min_le_max⟩, And.left⟩
  · have ha_mem : pairEqRatFormula.Realize (Sum.elim a a) := equiv_pairEqRatFormula.refl a
    have hreal := (hc' a).mp ha_mem
    dsimp only [ψ] at hreal
    simp only [Formula.realize_inf] at hreal
    change @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
        (Sum.elim a c') ∧ c' 0 ≤ c' 1 at hreal
    have hset : ({c' 0, c' 1} : Set ℚ) = {a 0, a 1} :=
      ((realize_pairEqRatFormula a c').mp hreal.1).symm
    have hle : c' 0 ≤ c' 1 := hreal.2
    have hc_cases : (c' 0 = a 0 ∧ c' 1 = a 1) ∨ (c' 0 = a 1 ∧ c' 1 = a 0) := by
      simpa only [pairEqRatFormula, Formula.Realize, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr] using (realize_pairEqRatFormula c' a).mpr hset
    rcases le_total (a 0) (a 1) with hab | hab
    · rcases hc_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · ext i; fin_cases i <;> simp [min_eq_left hab, max_eq_right hab, h0, h1]
      · have h01 : a 0 = a 1 := le_antisymm hab (h0 ▸ h1 ▸ hle)
        ext i; fin_cases i <;> simp [h0, h1, h01]
    · rcases hc_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have h01 : a 0 = a 1 := le_antisymm (h0 ▸ h1 ▸ hle) hab
        ext i; fin_cases i <;> simp [h0, h1, h01]
      · ext i; fin_cases i <;> simp [min_eq_right hab, max_eq_left hab, h0, h1]

end DLOImaginaries

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

example :
    let _ := Language.orderStructure ℚ
    DefinableEquivSort.proj signOrderEquivRat ![0, 1] ≠
      DefinableEquivSort.proj signOrderEquivRat ![1, 0] := by
  dsimp only
  let _ := Language.orderStructure ℚ
  intro h
  have h01 := (DefinableEquivSort.proj_eq_proj_iff signOrderEquivRat ![0, 1] ![1, 0]).mp h
  simp [signOrderEquivRat, Formula.Realize, BoundedFormula.Realize] at h01
  norm_num at h01

example :
    let _ := Language.orderStructure ℚ
    let _ := eqMSStructure Language.order ℚ
    (autEquivEqAut Language.order ℚ (ratShiftEquiv 1)).toEquiv
      (some unorderedPairEquivRat)
      (DefinableEquivSort.proj unorderedPairEquivRat ![0, 2]) =
      DefinableEquivSort.proj unorderedPairEquivRat ![3, 1] := by
  dsimp only
  let _ := Language.orderStructure ℚ
  let _ := eqMSStructure Language.order ℚ
  change DefinableEquivSort.proj unorderedPairEquivRat (ratShiftEquiv 1 ∘ ![0, 2]) =
    DefinableEquivSort.proj unorderedPairEquivRat ![3, 1]
  refine (DefinableEquivSort.proj_eq_proj_iff unorderedPairEquivRat _ _).mpr ?_
  change @Formula.Realize Language.order ℚ (Language.orderStructure ℚ) _ pairEqRatFormula
      (Sum.elim (ratShiftEquiv 1 ∘ ![0, 2]) ![3, 1])
  rw [realize_pairEqRatFormula]
  ext x
  have h0 : (ratShiftEquiv 1) 0 = 1 := by change (0 : ℚ) + 1 = 1; norm_num
  have h2 : (ratShiftEquiv 1) 2 = 3 := by change (2 : ℚ) + 1 = 3; norm_num
  simp [h0, h2, or_comm]

end Witnesses

end PaperLib.ModelTheory.Quotient
