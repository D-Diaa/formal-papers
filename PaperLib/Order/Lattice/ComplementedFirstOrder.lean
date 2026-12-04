/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import PaperLib.Order.Lattice.WeaklyOrthomodular.Basic

/-!
# First-Order Signature, Equational Varieties, and Congruences of Complemented Lattices

This module formalizes the purely functional algebraic first-order signature
`PaperLib.FirstOrder.Language.boundedComplLattice` ($\mathcal{L}_{\mathrm{bcl}}$) of bounded
lattices with a unary operation $(\vee, \wedge, {}', 0, 1)$, equips every
`[Lattice L] [BoundedOrder L] [Compl L]` with its canonical `boundedComplLattice`-structure,
establishes the bijective model correspondences and equational variety characterizations for
complemented lattices, complemented weakly orthomodular lattices, and complemented dually weakly
orthomodular lattices, proves that the class of nontrivial complemented lattices is not an
equational variety, and establishes congruence lattice order isomorphisms, simplicity transfer from
simple lattices, and a general three-element congruence chain monolith criterion. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.BoundedComplLatticeFunc`,
  `PaperLib.FirstOrder.Language.boundedComplLattice`,
  `PaperLib.FirstOrder.Language.instIsAlgebraicBoundedComplLattice`,
  `PaperLib.FirstOrder.Language.instStructureBoundedComplLattice`,
  `PaperLib.FirstOrder.Language.botTerm`, `PaperLib.FirstOrder.Language.topTerm`,
  `PaperLib.FirstOrder.Language.closedBotTerm`, `PaperLib.FirstOrder.Language.closedTopTerm`,
  `PaperLib.FirstOrder.Language.complTerm`, `PaperLib.FirstOrder.Language.supTerm`,
  `PaperLib.FirstOrder.Language.infTerm`: algebraic signature $\mathcal{L}_{\mathrm{bcl}}$,
  canonical structures, and syntactic term constructors.
- `PaperLib.FirstOrder.Language.ComplementedLatticeAxiom`,
  `PaperLib.FirstOrder.Language.ComplementedLatticeAxiom.toFinEquation`,
  `PaperLib.FirstOrder.Language.complementedLatticeEquations`,
  `PaperLib.FirstOrder.Language.weaklyOrthomodularFinEquation`,
  `PaperLib.FirstOrder.Language.duallyWeaklyOrthomodularFinEquation`,
  `PaperLib.FirstOrder.Language.weaklyOrthomodularEquations`,
  `PaperLib.FirstOrder.Language.duallyWeaklyOrthomodularEquations`,
  `PaperLib.FirstOrder.Language.nontrivialComplementedLatticeClass`: finitary equational theories
  $E_{\mathrm{cl}}$, $E_{\mathrm{wom}}$, and $E_{\mathrm{dwom}}$, and the class of nontrivial
  complemented lattices.
- `PaperLib.FirstOrder.Language.maxOfBoundedComplStructure`,
  `PaperLib.FirstOrder.Language.minOfBoundedComplStructure`,
  `PaperLib.FirstOrder.Language.complOfModelsComplementedLatticeEquations`,
  `PaperLib.FirstOrder.Language.latticeOfModelsComplementedLatticeEquations`,
  `PaperLib.FirstOrder.Language.boundedOrderOfModelsComplementedLatticeEquations`: inverse model
  reconstruction from a structure modeling $E_{\mathrm{cl}}$.
- `PaperLib.FirstOrder.Language.IsBoundedComplConSet`,
  `PaperLib.FirstOrder.Language.boundedComplConOrderIso`,
  `PaperLib.FirstOrder.Language.boundedComplConSetOrderIso`: congruence pair-sets and canonical
  congruence lattice order isomorphisms.

## Main results

- `PaperLib.FirstOrder.Language.isWeaklyOrthomodularLattice_iff_sup_eq`,
  `PaperLib.FirstOrder.Language.isDuallyWeaklyOrthomodularLattice_iff_inf_eq`,
  `PaperLib.FirstOrder.Language.satisfiesEquation_weaklyOrthomodularFinEquation_iff`,
  `PaperLib.FirstOrder.Language.satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff`:
  pure equational characterizations of weak and dual weak orthomodularity.
- `PaperLib.FirstOrder.Language.mem_modelsFinEquations_complementedLatticeEquations`,
  `PaperLib.FirstOrder.Language.instStructure_eq_of_modelsComplementedLatticeEquations`,
  `PaperLib.FirstOrder.Language.lattice_and_compl_eq_of_instStructure_eq`,
  `PaperLib.FirstOrder.Language.mem_models_complementedLatticeEquations_iff`,
  `PaperLib.FirstOrder.Language.mem_models_weaklyOrthomodularEquations_iff`,
  `PaperLib.FirstOrder.Language.mem_models_duallyWeaklyOrthomodularEquations_iff`: bijective
  model correspondences and uniqueness of reconstructed operations.
- `PaperLib.FirstOrder.Language.isEquationalVariety_complementedLatticeModels`,
  `PaperLib.FirstOrder.Language.isEquationalVariety_weaklyOrthomodularModels`,
  `PaperLib.FirstOrder.Language.isEquationalVariety_duallyWeaklyOrthomodularModels`,
  `PaperLib.FirstOrder.Language.not_isEquationalVariety_nontrivialComplementedLatticeClass`,
  `PaperLib.FirstOrder.Language.bool_mem_nontrivialComplementedLatticeClass`,
  `PaperLib.FirstOrder.Language.exists_mem_complementedLatticeModels_not_weakly_not_duallyWeakly`:
  variety, non-variety, non-vacuity, and strict subvariety separation results.
- `PaperLib.FirstOrder.Language.isSimpleStructure_boundedComplLattice_of_isSimpleLattice`,
  `PaperLib.FirstOrder.Language.isSubdirectlyIrreducible_boundedComplLattice_of_isSimpleLattice`,
  `PaperLib.FirstOrder.Language.isMonolith_of_unique_nontrivial_congruence`,
  `PaperLib.FirstOrder.Language.isSubdirectlyIrreducible_of_unique_nontrivial_congruence`, and
  `isSubdirectlyIrreducible_and_not_simple_of_unique_nontrivial_congruence` (in
  `PaperLib.FirstOrder.Language`): simplicity transfer and three-element congruence chain
  monolith criteria.

## References

- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, vol. 78, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
- Ivan Chajda and Helmut Länger, *Weakly Orthomodular and Dually Weakly Orthomodular Lattices*,
  Order 35 (2018), 527–540, `doi:10.1007/s11083-017-9448-x`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  ISBN `978-3-0348-0018-1`, `doi:10.1007/978-3-0348-0018-1`.
- Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997,
  ISBN `0-521-58713-1`.
- Gudrun Kalmbach, *Orthomodular Lattices*, London Mathematical Society Monographs, Academic Press,
  1983, ISBN `0-12-394580-1`.

## Tags

complemented lattice, weakly orthomodular lattice, equational variety, universal algebra,
congruence lattice
-/

public section

universe u v w

open CategoryTheory (Bundled)

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language

/-! ### Algebraic Signature `(∨, ∧, ', 0, 1)` and Canonical Structures -/

/-- Function symbols for the algebraic language `PaperLib.FirstOrder.Language.boundedComplLattice`
of bounded lattices with a unary operation: nullary constants `bot` and `top`, unary operation
`compl`, and binary operations `sup` and `inf`. -/
inductive BoundedComplLatticeFunc : ℕ → Type
  /-- Bottom constant symbol `0` (arity `0`). -/ | bot : BoundedComplLatticeFunc 0
  /-- Top constant symbol `1` (arity `0`). -/ | top : BoundedComplLatticeFunc 0
  /-- Unary complementation symbol `'` (arity `1`). -/ | compl : BoundedComplLatticeFunc 1
  /-- Binary join symbol `∨` (arity `2`). -/ | sup : BoundedComplLatticeFunc 2
  /-- Binary meet symbol `∧` (arity `2`). -/ | inf : BoundedComplLatticeFunc 2

/-- Computable decidable equality at each arity for `BoundedComplLatticeFunc`. -/
instance instDecidableEqBoundedComplLatticeFunc : ∀ n : ℕ, DecidableEq (BoundedComplLatticeFunc n)
  | _, .bot, .bot => isTrue rfl
  | _, .bot, .top => isFalse fun h ↦ nomatch h
  | _, .top, .bot => isFalse fun h ↦ nomatch h
  | _, .top, .top => isTrue rfl
  | _, .compl, .compl => isTrue rfl
  | _, .sup, .sup => isTrue rfl
  | _, .sup, .inf => isFalse fun h ↦ nomatch h
  | _, .inf, .sup => isFalse fun h ↦ nomatch h
  | _, .inf, .inf => isTrue rfl

/-- Computable `Fintype` enumeration at each arity for `BoundedComplLatticeFunc`. -/
instance instFintypeBoundedComplLatticeFunc : ∀ n : ℕ, Fintype (BoundedComplLatticeFunc n)
  | 0 => ⟨⟨([BoundedComplLatticeFunc.bot, .top] : List (BoundedComplLatticeFunc 0)), by decide⟩,
      fun f ↦ by cases f <;> decide⟩
  | 1 => ⟨⟨([BoundedComplLatticeFunc.compl] : List (BoundedComplLatticeFunc 1)), by decide⟩,
      fun f ↦ by cases f; decide⟩
  | 2 => ⟨⟨([BoundedComplLatticeFunc.sup, .inf] : List (BoundedComplLatticeFunc 2)), by decide⟩,
      fun f ↦ by cases f <;> decide⟩
  | _ + 3 => ⟨∅, fun f ↦ nomatch f⟩

/-- The purely functional algebraic first-order language $\mathcal{L}_{\mathrm{bcl}}$ of bounded
lattices with a unary operation $(\vee, \wedge, {}', 0, 1)$. -/
@[expose]
protected def boundedComplLattice : Language.{0, 0} :=
  ⟨BoundedComplLatticeFunc, fun _ ↦ Empty⟩

/-- Definitional equality unfolding `PaperLib.FirstOrder.Language.boundedComplLattice`. -/
theorem boundedComplLattice_def :
    PaperLib.FirstOrder.Language.boundedComplLattice =
      ⟨BoundedComplLatticeFunc, fun _ ↦ Empty⟩ := rfl

@[simp, grind =]
theorem boundedComplLattice_functions :
    PaperLib.FirstOrder.Language.boundedComplLattice.Functions = BoundedComplLatticeFunc := rfl

@[simp, grind =]
theorem boundedComplLattice_relations :
    PaperLib.FirstOrder.Language.boundedComplLattice.Relations = fun _ ↦ Empty := rfl

/-- `PaperLib.FirstOrder.Language.boundedComplLattice` is an algebraic language (empty relation
alphabet). -/
instance instIsAlgebraicBoundedComplLattice :
    PaperLib.FirstOrder.Language.boundedComplLattice.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Computable `Fintype` instance on function symbols of `boundedComplLattice` at each arity
`n`. -/
instance instFintypeBoundedComplLatticeFunctions (n : ℕ) :
    Fintype (PaperLib.FirstOrder.Language.boundedComplLattice.Functions n) :=
  instFintypeBoundedComplLatticeFunc n

/-- Canonical `boundedComplLattice`-structure on any bounded lattice `L` equipped with a unary
operation `Compl L`. -/
instance instStructureBoundedComplLattice (L : Type w) [Lattice L] [BoundedOrder L] [Compl L] :
    PaperLib.FirstOrder.Language.boundedComplLattice.Structure L where
  funMap
    | .bot, _ => ⊥
    | .top, _ => ⊤
    | .compl, x => (x 0)ᶜ
    | .sup, x => x 0 ⊔ x 1
    | .inf, x => x 0 ⊓ x 1
  RelMap r := Empty.elim r

section StructureAPI

variable {L : Type w} [Lattice L] [BoundedOrder L] [Compl L]

@[simp, grind =]
theorem funMap_boundedComplLattice_bot (x : Fin 0 → L) :
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.bot x = ⊥ := rfl

@[simp, grind =]
theorem funMap_boundedComplLattice_top (x : Fin 0 → L) :
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.top x = ⊤ := rfl

@[simp, grind =]
theorem funMap_boundedComplLattice_compl (x : Fin 1 → L) :
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.compl x = (x 0)ᶜ := rfl

@[simp, grind =]
theorem funMap_boundedComplLattice_sup (x : Fin 2 → L) :
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.sup x = x 0 ⊔ x 1 := rfl

@[simp, grind =]
theorem funMap_boundedComplLattice_inf (x : Fin 2 → L) :
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.inf x = x 0 ⊓ x 1 := rfl

end StructureAPI

section Terms

variable {α : Type*}

/-- Syntactic bottom constant term `0` in `boundedComplLattice.Term α`. -/
@[expose]
def botTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α :=
  Term.func BoundedComplLatticeFunc.bot Fin.elim0

/-- Syntactic top constant term `1` in `boundedComplLattice.Term α`. -/
@[expose]
def topTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α :=
  Term.func BoundedComplLatticeFunc.top Fin.elim0

/-- Closed syntactic bottom term in `boundedComplLattice.Term Empty`. -/
@[expose]
def closedBotTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term Empty :=
  botTerm

/-- Closed syntactic top term in `boundedComplLattice.Term Empty`. -/
@[expose]
def closedTopTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term Empty :=
  topTerm

/-- Syntactic unary complementation term `t'` in `boundedComplLattice.Term α`. -/
@[expose]
def complTerm (t : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    PaperLib.FirstOrder.Language.boundedComplLattice.Term α :=
  Term.func BoundedComplLatticeFunc.compl ![t]

/-- Syntactic binary join term `t₁ ∨ t₂` in `boundedComplLattice.Term α`. -/
@[expose]
def supTerm (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    PaperLib.FirstOrder.Language.boundedComplLattice.Term α :=
  Term.func BoundedComplLatticeFunc.sup ![t₁, t₂]

/-- Syntactic binary meet term `t₁ ∧ t₂` in `boundedComplLattice.Term α`. -/
@[expose]
def infTerm (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    PaperLib.FirstOrder.Language.boundedComplLattice.Term α :=
  Term.func BoundedComplLatticeFunc.inf ![t₁, t₂]

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.botTerm`. -/
theorem botTerm_def :
    (botTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) =
      Term.func BoundedComplLatticeFunc.bot Fin.elim0 := rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.topTerm`. -/
theorem topTerm_def :
    (topTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) =
      Term.func BoundedComplLatticeFunc.top Fin.elim0 := rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.closedBotTerm`. -/
theorem closedBotTerm_def :
    closedBotTerm = (botTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term Empty) :=
  rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.closedTopTerm`. -/
theorem closedTopTerm_def :
    closedTopTerm = (topTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term Empty) :=
  rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.complTerm`. -/
theorem complTerm_def (t : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    complTerm t = Term.func BoundedComplLatticeFunc.compl ![t] := rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.supTerm`. -/
theorem supTerm_def (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    supTerm t₁ t₂ = Term.func BoundedComplLatticeFunc.sup ![t₁, t₂] := rfl

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.infTerm`. -/
theorem infTerm_def (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    infTerm t₁ t₂ = Term.func BoundedComplLatticeFunc.inf ![t₁, t₂] := rfl

section Realize

variable {L : Type w} [Lattice L] [BoundedOrder L] [Compl L] (v : α → L)

@[simp, grind =]
theorem realize_botTerm :
    (botTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α).realize v = ⊥ := rfl

@[simp, grind =]
theorem realize_topTerm :
    (topTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α).realize v = ⊤ := rfl

@[simp, grind =]
theorem realize_closedBotTerm (u : Empty → L) :
    closedBotTerm.realize u = ⊥ := rfl

@[simp, grind =]
theorem realize_closedTopTerm (u : Empty → L) :
    closedTopTerm.realize u = ⊤ := rfl

@[simp, grind =]
theorem realize_complTerm (t : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    (complTerm t).realize v = (t.realize v)ᶜ := rfl

@[simp, grind =]
theorem realize_supTerm (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    (supTerm t₁ t₂).realize v = t₁.realize v ⊔ t₂.realize v := rfl

@[simp, grind =]
theorem realize_infTerm (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) :
    (infTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := rfl

end Realize

end Terms

/-! ### Equational Theories and Bijective Model Correspondences -/

/-- Enumeration of the ten finitary equational axioms defining bounded lattices with
complementation over `PaperLib.FirstOrder.Language.boundedComplLattice`. -/
inductive ComplementedLatticeAxiom : Type
  /-- Join commutativity `x₀ ∨ x₁ ≈ x₁ ∨ x₀`. -/ | supComm
  /-- Join associativity `(x₀ ∨ x₁) ∨ x₂ ≈ x₀ ∨ (x₁ ∨ x₂)`. -/ | supAssoc
  /-- Meet commutativity `x₀ ∧ x₁ ≈ x₁ ∧ x₀`. -/ | infComm
  /-- Meet associativity `(x₀ ∧ x₁) ∧ x₂ ≈ x₀ ∧ (x₁ ∧ x₂)`. -/ | infAssoc
  /-- Join-meet absorption `x₀ ∨ (x₀ ∧ x₁) ≈ x₀`. -/ | supInfSelf
  /-- Meet-join absorption `x₀ ∧ (x₀ ∨ x₁) ≈ x₀`. -/ | infSupSelf
  /-- Join identity of `0`: `x₀ ∨ 0 ≈ x₀`. -/ | supBot
  /-- Meet identity of `1`: `x₀ ∧ 1 ≈ x₀`. -/ | infTop
  /-- Join complementation `x₀ ∨ x₀' ≈ 1`. -/ | supCompl
  /-- Meet complementation `x₀' ∧ x₀ ≈ 0`. -/ | complInf
  deriving DecidableEq

/-- Computable `Fintype` enumeration of the ten `ComplementedLatticeAxiom` tags. -/
instance instFintypeComplementedLatticeAxiom : Fintype ComplementedLatticeAxiom :=
  ⟨⟨([ComplementedLatticeAxiom.supComm, .supAssoc, .infComm, .infAssoc, .supInfSelf, .infSupSelf,
      .supBot, .infTop, .supCompl, .complInf] : List ComplementedLatticeAxiom), by decide⟩,
    fun a ↦ by cases a <;> decide⟩

/-- Finitary `boundedComplLattice` equation corresponding to each `ComplementedLatticeAxiom`. -/
@[expose]
def ComplementedLatticeAxiom.toFinEquation :
    ComplementedLatticeAxiom → PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation
  | .supComm => ⟨2, supTerm (.var 0) (.var 1), supTerm (.var 1) (.var 0)⟩
  | .supAssoc =>
    ⟨3, supTerm (supTerm (.var 0) (.var 1)) (.var 2),
      supTerm (.var 0) (supTerm (.var 1) (.var 2))⟩
  | .infComm => ⟨2, infTerm (.var 0) (.var 1), infTerm (.var 1) (.var 0)⟩
  | .infAssoc =>
    ⟨3, infTerm (infTerm (.var 0) (.var 1)) (.var 2),
      infTerm (.var 0) (infTerm (.var 1) (.var 2))⟩
  | .supInfSelf => ⟨2, supTerm (.var 0) (infTerm (.var 0) (.var 1)), .var 0⟩
  | .infSupSelf => ⟨2, infTerm (.var 0) (supTerm (.var 0) (.var 1)), .var 0⟩
  | .supBot => ⟨1, supTerm (.var 0) botTerm, .var 0⟩
  | .infTop => ⟨1, infTerm (.var 0) topTerm, .var 0⟩
  | .supCompl => ⟨1, supTerm (.var 0) (complTerm (.var 0)), topTerm⟩
  | .complInf => ⟨1, infTerm (complTerm (.var 0)) (.var 0), botTerm⟩

/-- Finitary equational theory $E_{\mathrm{cl}}$ axiomatizing bounded lattices with
complementation. -/
def complementedLatticeEquations :
    Set PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation :=
  Set.range ComplementedLatticeAxiom.toFinEquation

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.complementedLatticeEquations`. -/
theorem complementedLatticeEquations_def :
    complementedLatticeEquations = Set.range ComplementedLatticeAxiom.toFinEquation := by rfl

/-- Membership characterization for `complementedLatticeEquations`. -/
theorem mem_complementedLatticeEquations_iff
    {e : PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation} :
    e ∈ complementedLatticeEquations ↔ ∃ ax : ComplementedLatticeAxiom, ax.toFinEquation = e :=
  Iff.rfl

/-- Every `ComplementedLatticeAxiom` maps into `complementedLatticeEquations`. -/
@[simp]
theorem toFinEquation_mem_complementedLatticeEquations (ax : ComplementedLatticeAxiom) :
    ax.toFinEquation ∈ complementedLatticeEquations :=
  ⟨ax, rfl⟩

/-- Finitary weak orthomodular identity `x₀ ∨ x₁ ≈ x₀ ∨ ((x₀ ∨ x₁) ∧ x₀')`. -/
def weaklyOrthomodularFinEquation :
    PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation :=
  ⟨2, supTerm (.var 0) (.var 1),
    supTerm (.var 0) (infTerm (supTerm (.var 0) (.var 1)) (complTerm (.var 0)))⟩

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.weaklyOrthomodularFinEquation`. -/
theorem weaklyOrthomodularFinEquation_def :
    weaklyOrthomodularFinEquation =
      ⟨2, supTerm (.var 0) (.var 1),
        supTerm (.var 0) (infTerm (supTerm (.var 0) (.var 1)) (complTerm (.var 0)))⟩ := by rfl

/-- Finitary dual weak orthomodular identity `x₀ ∧ x₁ ≈ x₀ ∧ ((x₀ ∧ x₁) ∨ x₀')`. -/
def duallyWeaklyOrthomodularFinEquation :
    PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation :=
  ⟨2, infTerm (.var 0) (.var 1),
    infTerm (.var 0) (supTerm (infTerm (.var 0) (.var 1)) (complTerm (.var 0)))⟩

/-- Definitional unfolding of
`PaperLib.FirstOrder.Language.duallyWeaklyOrthomodularFinEquation`. -/
theorem duallyWeaklyOrthomodularFinEquation_def :
    duallyWeaklyOrthomodularFinEquation =
      ⟨2, infTerm (.var 0) (.var 1),
        infTerm (.var 0) (supTerm (infTerm (.var 0) (.var 1)) (complTerm (.var 0)))⟩ := by rfl

/-- Finitary equational theory $E_{\mathrm{wom}}$ of complemented weakly orthomodular lattices. -/
def weaklyOrthomodularEquations :
    Set PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation :=
  insert weaklyOrthomodularFinEquation complementedLatticeEquations

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.weaklyOrthomodularEquations`. -/
theorem weaklyOrthomodularEquations_def :
    weaklyOrthomodularEquations =
      insert weaklyOrthomodularFinEquation complementedLatticeEquations := by rfl

@[simp, grind =]
theorem mem_weaklyOrthomodularEquations_iff
    {e : PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation} :
    e ∈ weaklyOrthomodularEquations ↔
      e = weaklyOrthomodularFinEquation ∨ e ∈ complementedLatticeEquations := Iff.rfl

/-- `weaklyOrthomodularFinEquation` belongs to `weaklyOrthomodularEquations`. -/
theorem weaklyOrthomodularFinEquation_mem_weaklyOrthomodularEquations :
    weaklyOrthomodularFinEquation ∈ weaklyOrthomodularEquations :=
  Set.mem_insert _ _

/-- Inclusion `E_cl ⊆ E_wom`. -/
theorem complementedLatticeEquations_subset_weaklyOrthomodularEquations :
    complementedLatticeEquations ⊆ weaklyOrthomodularEquations :=
  Set.subset_insert _ _

/-- Finitary equational theory $E_{\mathrm{dwom}}$ of complemented dually weakly orthomodular
lattices. -/
def duallyWeaklyOrthomodularEquations :
    Set PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation :=
  insert duallyWeaklyOrthomodularFinEquation complementedLatticeEquations

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.duallyWeaklyOrthomodularEquations`. -/
theorem duallyWeaklyOrthomodularEquations_def :
    duallyWeaklyOrthomodularEquations =
      insert duallyWeaklyOrthomodularFinEquation complementedLatticeEquations := by rfl

@[simp, grind =]
theorem mem_duallyWeaklyOrthomodularEquations_iff
    {e : PaperLib.FirstOrder.Language.boundedComplLattice.FinEquation} :
    e ∈ duallyWeaklyOrthomodularEquations ↔
      e = duallyWeaklyOrthomodularFinEquation ∨ e ∈ complementedLatticeEquations := Iff.rfl

/-- `duallyWeaklyOrthomodularFinEquation` belongs to `duallyWeaklyOrthomodularEquations`. -/
theorem duallyWeaklyOrthomodularFinEquation_mem_duallyWeaklyOrthomodularEquations :
    duallyWeaklyOrthomodularFinEquation ∈ duallyWeaklyOrthomodularEquations :=
  Set.mem_insert _ _

/-- Inclusion `E_cl ⊆ E_dwom`. -/
theorem complementedLatticeEquations_subset_duallyWeaklyOrthomodularEquations :
    complementedLatticeEquations ⊆ duallyWeaklyOrthomodularEquations :=
  Set.subset_insert _ _

/-- Join-form equational characterization of `IsWeaklyOrthomodularLattice`: a lattice `L` with
unary operation `ᶜ` is weakly orthomodular if and only if
$x \sqcup y = x \sqcup ((x \sqcup y) \sqcap x^{\mathrm{c}})$ holds for all $x, y \in L$. -/
theorem isWeaklyOrthomodularLattice_iff_sup_eq {L : Type*} [Lattice L] [Compl L] :
    IsWeaklyOrthomodularLattice L ↔ ∀ x y : L, x ⊔ y = x ⊔ ((x ⊔ y) ⊓ xᶜ) := by
  refine ⟨fun h x y ↦ @IsWeaklyOrthomodularLattice.orthomodular L _ _ h x (x ⊔ y) le_sup_left,
    fun h ↦ IsWeaklyOrthomodularLattice.ofLeImp fun {x y} hxy ↦ ?_⟩
  have heq := h x y
  rwa [sup_eq_right.mpr hxy] at heq

/-- Meet-form equational characterization of `IsDuallyWeaklyOrthomodularLattice`: a lattice `L`
with unary operation `ᶜ` is dually weakly orthomodular if and only if
$x \sqcap y = x \sqcap ((x \sqcap y) \sqcup x^{\mathrm{c}})$ holds for all $x, y \in L$. -/
theorem isDuallyWeaklyOrthomodularLattice_iff_inf_eq {L : Type*} [Lattice L] [Compl L] :
    IsDuallyWeaklyOrthomodularLattice L ↔ ∀ x y : L, x ⊓ y = x ⊓ ((x ⊓ y) ⊔ xᶜ) := by
  refine ⟨fun h x y ↦
      @IsDuallyWeaklyOrthomodularLattice.duallyOrthomodular L _ _ h (x ⊓ y) x inf_le_left,
    fun h ↦ IsDuallyWeaklyOrthomodularLattice.ofLeImp fun {x y} hxy ↦ ?_⟩
  have heq := h y x
  rwa [inf_eq_right.mpr hxy] at heq

/-- A canonical `boundedComplLattice`-structure on `L` satisfies `weaklyOrthomodularFinEquation`
if and only if `IsWeaklyOrthomodularLattice L` holds. -/
@[grind =]
theorem satisfiesEquation_weaklyOrthomodularFinEquation_iff {L : Type w} [Lattice L]
    [BoundedOrder L] [Compl L] :
    SatisfiesEquation (L := PaperLib.FirstOrder.Language.boundedComplLattice) L
      weaklyOrthomodularFinEquation.2.1 weaklyOrthomodularFinEquation.2.2 ↔
      IsWeaklyOrthomodularLattice L := by
  rw [weaklyOrthomodularFinEquation_def, satisfiesEquation_iff,
    isWeaklyOrthomodularLattice_iff_sup_eq]
  refine ⟨fun h x y ↦ ?_, fun h v ↦ ?_⟩
  · simpa using h ![x, y]
  · simpa using h (v 0) (v 1)

/-- A canonical `boundedComplLattice`-structure on `L` satisfies
`duallyWeaklyOrthomodularFinEquation` if and only if `IsDuallyWeaklyOrthomodularLattice L`
holds. -/
@[grind =]
theorem satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff {L : Type w} [Lattice L]
    [BoundedOrder L] [Compl L] :
    SatisfiesEquation (L := PaperLib.FirstOrder.Language.boundedComplLattice) L
      duallyWeaklyOrthomodularFinEquation.2.1 duallyWeaklyOrthomodularFinEquation.2.2 ↔
      IsDuallyWeaklyOrthomodularLattice L := by
  rw [duallyWeaklyOrthomodularFinEquation_def, satisfiesEquation_iff,
    isDuallyWeaklyOrthomodularLattice_iff_inf_eq]
  refine ⟨fun h x y ↦ ?_, fun h v ↦ ?_⟩
  · simpa using h ![x, y]
  · simpa using h (v 0) (v 1)

private lemma satisfies_complementedLatticeAxiom (L : Type w) [Lattice L] [BoundedOrder L]
    [Compl L] (hc : IsComplementation (Compl.compl : L → L)) (ax : ComplementedLatticeAxiom) :
    SatisfiesEquation (L := PaperLib.FirstOrder.Language.boundedComplLattice) L
      ax.toFinEquation.2.1 ax.toFinEquation.2.2 := by
  obtain ⟨hsup, hinf⟩ := isComplementation_iff.mp hc
  cases ax <;> rw [ComplementedLatticeAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
  · simp [sup_comm]
  · simp [sup_assoc]
  · simp [inf_comm]
  · simp [inf_assoc]
  · simp
  · simp
  · simp
  · simp
  · simp [hsup]
  · simpa [inf_comm] using hinf (v 0)

/-- Every bounded lattice whose unary operation `ᶜ` satisfies `IsComplementation` models
`complementedLatticeEquations`. -/
theorem mem_modelsFinEquations_complementedLatticeEquations (L : Type w) [Lattice L]
    [BoundedOrder L] [Compl L] (hc : IsComplementation (Compl.compl : L → L)) :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) L ∈
      modelsFinEquations complementedLatticeEquations := by
  rw [mem_modelsFinEquations_iff]
  rintro _ ⟨ax, rfl⟩
  exact satisfies_complementedLatticeAxiom L hc ax

section InverseModelConstruction

variable (M : Type w) [hM : PaperLib.FirstOrder.Language.boundedComplLattice.Structure M]

/-- Binary join induced on `M` by a `boundedComplLattice`-structure. -/
@[expose, instance_reducible]
def maxOfBoundedComplStructure : Max M where
  max a b :=
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.sup ![a, b]

/-- Binary meet induced on `M` by a `boundedComplLattice`-structure. -/
@[expose, instance_reducible]
def minOfBoundedComplStructure : Min M where
  min a b :=
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.inf ![a, b]

/-- Unary operation `ᶜ` induced on `M` by a `boundedComplLattice`-structure. -/
@[expose, instance_reducible]
def complOfModelsComplementedLatticeEquations : Compl M where
  compl a :=
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.compl ![a]

@[simp, grind =]
theorem maxOfBoundedComplStructure_max (a b : M) :
    (maxOfBoundedComplStructure M).max a b =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.sup ![a, b] := rfl

@[simp, grind =]
theorem minOfBoundedComplStructure_min (a b : M) :
    (minOfBoundedComplStructure M).min a b =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.inf ![a, b] := rfl

@[simp, grind =]
theorem complOfModelsComplementedLatticeEquations_compl (a : M) :
    (complOfModelsComplementedLatticeEquations M).compl a =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.compl ![a] := rfl

private lemma realize_supTerm_of_max {α : Type*}
    (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) (v : α → M) :
    (supTerm t₁ t₂).realize v =
      (maxOfBoundedComplStructure M).max (t₁.realize v) (t₂.realize v) :=
  congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2
    BoundedComplLatticeFunc.sup) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_infTerm_of_min {α : Type*}
    (t₁ t₂ : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) (v : α → M) :
    (infTerm t₁ t₂).realize v =
      (minOfBoundedComplStructure M).min (t₁.realize v) (t₂.realize v) :=
  congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2
    BoundedComplLatticeFunc.inf) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_complTerm_of_compl {α : Type*}
    (t : PaperLib.FirstOrder.Language.boundedComplLattice.Term α) (v : α → M) :
    (complTerm t).realize v =
      (complOfModelsComplementedLatticeEquations M).compl (t.realize v) :=
  congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 1
    BoundedComplLatticeFunc.compl) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_botTerm_of_structure {α : Type*} (v : α → M) :
    (botTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α).realize v =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.bot Fin.elim0 :=
  congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0
    BoundedComplLatticeFunc.bot) (Subsingleton.elim _ _)

private lemma realize_topTerm_of_structure {α : Type*} (v : α → M) :
    (topTerm : PaperLib.FirstOrder.Language.boundedComplLattice.Term α).realize v =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.top Fin.elim0 :=
  congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0
    BoundedComplLatticeFunc.top) (Subsingleton.elim _ _)

/-- Canonical `Lattice M` induced on any `boundedComplLattice`-structure modeling
`complementedLatticeEquations`. -/
@[expose, instance_reducible]
def latticeOfModelsComplementedLatticeEquations
    (h : ∀ e ∈ complementedLatticeEquations, SatisfiesEquation M e.2.1 e.2.2) : Lattice M :=
  let _ : Max M := maxOfBoundedComplStructure M
  let _ : Min M := minOfBoundedComplStructure M
  have hax (ax : ComplementedLatticeAxiom) :=
    satisfiesEquation_iff.mp
      (h ax.toFinEquation (toFinEquation_mem_complementedLatticeEquations ax))
  Lattice.mk'
    (fun a b ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max] using
        hax .supComm ![a, b])
    (fun a b c ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max] using
        hax .supAssoc ![a, b, c])
    (fun a b ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_infTerm_of_min] using
        hax .infComm ![a, b])
    (fun a b c ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_infTerm_of_min] using
        hax .infAssoc ![a, b, c])
    (fun a b ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max,
        realize_infTerm_of_min] using hax .supInfSelf ![a, b])
    (fun a b ↦ by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max,
        realize_infTerm_of_min] using hax .infSupSelf ![a, b])

/-- Canonical `BoundedOrder M` induced on any `boundedComplLattice`-structure modeling
`complementedLatticeEquations`. -/
@[expose, instance_reducible]
def boundedOrderOfModelsComplementedLatticeEquations
    (h : ∀ e ∈ complementedLatticeEquations, SatisfiesEquation M e.2.1 e.2.2) :
    @BoundedOrder M (latticeOfModelsComplementedLatticeEquations M h).toPreorder.toLE :=
  let _ : Lattice M := latticeOfModelsComplementedLatticeEquations M h
  have hax (ax : ComplementedLatticeAxiom) :=
    satisfiesEquation_iff.mp
      (h ax.toFinEquation (toFinEquation_mem_complementedLatticeEquations ax))
  let b₀ : M :=
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.bot Fin.elim0
  let t₀ : M :=
    Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
      BoundedComplLatticeFunc.top Fin.elim0
  { top := t₀
    le_top := fun a ↦ inf_eq_left.mp (by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_infTerm_of_min,
        realize_topTerm_of_structure, t₀] using hax .infTop ![a])
    bot := b₀
    bot_le := fun a ↦ sup_eq_right.mp ((sup_comm b₀ a).trans (by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max,
        realize_botTerm_of_structure, b₀] using hax .supBot ![a])) }

/-- Canonical `IsComplementation` proof induced on any `boundedComplLattice`-structure
modeling `complementedLatticeEquations`. -/
theorem isComplementationOfModelsComplementedLatticeEquations
    (h : ∀ e ∈ complementedLatticeEquations, SatisfiesEquation M e.2.1 e.2.2) :
    @IsComplementation M (latticeOfModelsComplementedLatticeEquations M h)
      (boundedOrderOfModelsComplementedLatticeEquations M h)
      (@Compl.compl M (complOfModelsComplementedLatticeEquations M)) := by
  let _ : Lattice M := latticeOfModelsComplementedLatticeEquations M h
  let _ : BoundedOrder M := boundedOrderOfModelsComplementedLatticeEquations M h
  let _ : Compl M := complOfModelsComplementedLatticeEquations M
  have hax (ax : ComplementedLatticeAxiom) :=
    satisfiesEquation_iff.mp (h ax.toFinEquation ⟨ax, rfl⟩)
  rw [isComplementation_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · change a ⊔ aᶜ =
      Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.top Fin.elim0
    simpa [ComplementedLatticeAxiom.toFinEquation, realize_supTerm_of_max,
      realize_complTerm_of_compl, realize_topTerm_of_structure] using hax .supCompl ![a]
  · have h1 : aᶜ ⊓ a = Structure.funMap (L := PaperLib.FirstOrder.Language.boundedComplLattice)
        BoundedComplLatticeFunc.bot Fin.elim0 := by
      simpa [ComplementedLatticeAxiom.toFinEquation, realize_infTerm_of_min,
        realize_complTerm_of_compl, realize_botTerm_of_structure] using hax .complInf ![a]
    exact (inf_comm a aᶜ).trans h1

/-- Re-inducing `instStructureBoundedComplLattice` from the reconstructed `Lattice`,
`BoundedOrder`, and `Compl` instances recovers `hM` on the nose. -/
theorem instStructure_eq_of_modelsComplementedLatticeEquations
    (h : ∀ e ∈ complementedLatticeEquations, SatisfiesEquation M e.2.1 e.2.2) :
    @instStructureBoundedComplLattice M
      (latticeOfModelsComplementedLatticeEquations M h)
      (boundedOrderOfModelsComplementedLatticeEquations M h)
      (complOfModelsComplementedLatticeEquations M) = hM := by
  apply Language.Structure.ext
  · funext n f x
    cases f with
    | bot =>
      change @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0 .bot
        Fin.elim0 = _
      exact congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0
        .bot) (Subsingleton.elim Fin.elim0 x)
    | top =>
      change @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0 .top
        Fin.elim0 = _
      exact congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 0
        .top) (Subsingleton.elim Fin.elim0 x)
    | compl =>
      change @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 1 .compl
        ![x 0] = _
      exact congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 1
        .compl) (funext fun i ↦ by fin_cases i; rfl)
    | sup =>
      change @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2 .sup
        ![x 0, x 1] = _
      exact congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2
        .sup) (funext fun i ↦ by fin_cases i <;> rfl)
    | inf =>
      change @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2 .inf
        ![x 0, x 1] = _
      exact congrArg (@Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice M hM 2
        .inf) (funext fun i ↦ by fin_cases i <;> rfl)
  · funext _ r
    exact Empty.elim r

end InverseModelConstruction

/-- Equality of induced `instStructureBoundedComplLattice` instances forces equality of the
underlying `Lattice` and `Compl` instances. -/
theorem lattice_and_compl_eq_of_instStructure_eq {L : Type w} {instL instL₀ : Lattice L}
    {instB : @BoundedOrder L instL.toPreorder.toLE}
    {instB₀ : @BoundedOrder L instL₀.toPreorder.toLE} {instC instC₀ : Compl L}
    (h : @instStructureBoundedComplLattice L instL instB instC =
      @instStructureBoundedComplLattice L instL₀ instB₀ instC₀) :
    instL = instL₀ ∧ instC = instC₀ := by
  refine ⟨Lattice.ext fun a b ↦ ?_, ?_⟩
  · have hsup : @Max.max L instL.toSemilatticeSup.toMax a b =
        @Max.max L instL₀.toSemilatticeSup.toMax a b :=
      congrArg (fun s ↦ @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice L s 2
        .sup ![a, b]) h
    rw [← @sup_eq_right L instL.toSemilatticeSup a b,
      ← @sup_eq_right L instL₀.toSemilatticeSup a b]
    exact Eq.congr_left hsup
  · cases instC
    cases instC₀
    congr
    funext a
    exact congrArg (fun s ↦ @Structure.funMap PaperLib.FirstOrder.Language.boundedComplLattice L s 1
      .compl ![a]) h

/-- Any two `BoundedOrder` instances over the same `Lattice` partial order are equal. -/
theorem boundedOrder_eq_of_lattice_eq {L : Type w} {instL : Lattice L}
    (instB instB₀ : @BoundedOrder L instL.toPreorder.toLE) : instB = instB₀ := by
  let _ : Lattice L := instL
  exact Subsingleton.elim instB instB₀

/-- **Bijective model correspondence for complemented lattices**: `A ∈ Mod(E_cl)` if and only if
`A` carries `Lattice`, `BoundedOrder`, and `Compl` instances satisfying `IsComplementation` whose
induced `boundedComplLattice`-structure equals `A.str`. -/
theorem mem_models_complementedLatticeEquations_iff
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure} :
    A ∈ modelsFinEquations complementedLatticeEquations ↔
      ∃ (instL : Lattice A) (instB : @BoundedOrder A instL.toPreorder.toLE) (instC : Compl A),
        @IsComplementation A instL instB (@Compl.compl A instC) ∧
          @instStructureBoundedComplLattice A instL instB instC = A.str := by
  rcases A with ⟨M, str⟩
  change Bundled.mk M str ∈ modelsFinEquations complementedLatticeEquations ↔
    ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toPreorder.toLE) (instC : Compl M),
      @IsComplementation M instL instB (@Compl.compl M instC) ∧
        @instStructureBoundedComplLattice M instL instB instC = str
  refine ⟨fun hM ↦ ?_, fun ⟨instL, instB, instC, hComp, hstr⟩ ↦ ?_⟩
  · have hEq := mem_modelsFinEquations_iff.mp hM
    exact ⟨@latticeOfModelsComplementedLatticeEquations M str hEq,
      @boundedOrderOfModelsComplementedLatticeEquations M str hEq,
      @complOfModelsComplementedLatticeEquations M str,
      @isComplementationOfModelsComplementedLatticeEquations M str hEq,
      @instStructure_eq_of_modelsComplementedLatticeEquations M str hEq⟩
  · subst hstr
    exact @mem_modelsFinEquations_complementedLatticeEquations M instL instB instC hComp

/-- **Bijective model correspondence for complemented weakly orthomodular lattices**:
`A ∈ Mod(E_wom)` if and only if `A` arises from a bounded lattice with complementation satisfying
`IsWeaklyOrthomodularLattice`. -/
theorem mem_models_weaklyOrthomodularEquations_iff
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure} :
    A ∈ modelsFinEquations weaklyOrthomodularEquations ↔
      ∃ (instL : Lattice A) (instB : @BoundedOrder A instL.toPreorder.toLE) (instC : Compl A),
        @IsComplementation A instL instB (@Compl.compl A instC) ∧
          @IsWeaklyOrthomodularLattice A instL instC ∧
          @instStructureBoundedComplLattice A instL instB instC = A.str := by
  rcases A with ⟨M, str⟩
  change Bundled.mk M str ∈ modelsFinEquations weaklyOrthomodularEquations ↔
    ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toPreorder.toLE) (instC : Compl M),
      @IsComplementation M instL instB (@Compl.compl M instC) ∧
        @IsWeaklyOrthomodularLattice M instL instC ∧
        @instStructureBoundedComplLattice M instL instB instC = str
  refine ⟨fun h ↦ ?_, fun ⟨instL, instB, instC, hComp, hW, hstr⟩ ↦ ?_⟩
  · have hcl : Bundled.mk M str ∈ modelsFinEquations complementedLatticeEquations :=
      modelsFinEquations_anti complementedLatticeEquations_subset_weaklyOrthomodularEquations h
    have hcl' : ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toPreorder.toLE)
        (instC : Compl M),
        @IsComplementation M instL instB (@Compl.compl M instC) ∧
          @instStructureBoundedComplLattice M instL instB instC = str :=
      (mem_models_complementedLatticeEquations_iff (A := Bundled.mk M str)).mp hcl
    obtain ⟨instL, instB, instC, hComp, hstr⟩ := hcl'
    subst hstr
    have hw := mem_modelsFinEquations_iff.mp h weaklyOrthomodularFinEquation
      weaklyOrthomodularFinEquation_mem_weaklyOrthomodularEquations
    exact ⟨instL, instB, instC, hComp,
      (@satisfiesEquation_weaklyOrthomodularFinEquation_iff M instL instB instC).mp hw, rfl⟩
  · subst hstr
    rw [weaklyOrthomodularEquations_def, mem_modelsFinEquations_iff]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_weaklyOrthomodularFinEquation_iff M instL instB instC).mpr hW
    · exact mem_modelsFinEquations_iff.mp
        (@mem_modelsFinEquations_complementedLatticeEquations M instL instB instC hComp) e he

/-- **Bijective model correspondence for complemented dually weakly orthomodular lattices**:
`A ∈ Mod(E_dwom)` if and only if `A` arises from a bounded lattice with complementation satisfying
`IsDuallyWeaklyOrthomodularLattice`. -/
theorem mem_models_duallyWeaklyOrthomodularEquations_iff
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure} :
    A ∈ modelsFinEquations duallyWeaklyOrthomodularEquations ↔
      ∃ (instL : Lattice A) (instB : @BoundedOrder A instL.toPreorder.toLE) (instC : Compl A),
        @IsComplementation A instL instB (@Compl.compl A instC) ∧
          @IsDuallyWeaklyOrthomodularLattice A instL instC ∧
          @instStructureBoundedComplLattice A instL instB instC = A.str := by
  rcases A with ⟨M, str⟩
  change Bundled.mk M str ∈ modelsFinEquations duallyWeaklyOrthomodularEquations ↔
    ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toPreorder.toLE) (instC : Compl M),
      @IsComplementation M instL instB (@Compl.compl M instC) ∧
        @IsDuallyWeaklyOrthomodularLattice M instL instC ∧
        @instStructureBoundedComplLattice M instL instB instC = str
  refine ⟨fun h ↦ ?_, fun ⟨instL, instB, instC, hComp, hD, hstr⟩ ↦ ?_⟩
  · have hcl : Bundled.mk M str ∈ modelsFinEquations complementedLatticeEquations :=
      modelsFinEquations_anti
        complementedLatticeEquations_subset_duallyWeaklyOrthomodularEquations h
    have hcl' : ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toPreorder.toLE)
        (instC : Compl M),
        @IsComplementation M instL instB (@Compl.compl M instC) ∧
          @instStructureBoundedComplLattice M instL instB instC = str :=
      (mem_models_complementedLatticeEquations_iff (A := Bundled.mk M str)).mp hcl
    obtain ⟨instL, instB, instC, hComp, hstr⟩ := hcl'
    subst hstr
    have hd := mem_modelsFinEquations_iff.mp h duallyWeaklyOrthomodularFinEquation
      duallyWeaklyOrthomodularFinEquation_mem_duallyWeaklyOrthomodularEquations
    exact ⟨instL, instB, instC, hComp,
      (@satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff M instL instB instC).mp hd, rfl⟩
  · subst hstr
    rw [duallyWeaklyOrthomodularEquations_def, mem_modelsFinEquations_iff]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff M instL instB instC).mpr hD
    · exact mem_modelsFinEquations_iff.mp
        (@mem_modelsFinEquations_complementedLatticeEquations M instL instB instC hComp) e he

/-- Characterization of `Bundled.of L ∈ modelsFinEquations complementedLatticeEquations` on a
pre-equipped `[Lattice L] [BoundedOrder L] [Compl L]`. -/
@[grind =]
theorem bundled_mem_models_complementedLatticeEquations_iff (L : Type w) [instL₀ : Lattice L]
    [instB₀ : BoundedOrder L] [instC₀ : Compl L] :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) L ∈
      modelsFinEquations complementedLatticeEquations ↔
      IsComplementation (Compl.compl : L → L) := by
  rw [mem_models_complementedLatticeEquations_iff]
  refine ⟨fun ⟨instL, instB, instC, hComp, hstr⟩ ↦ ?_, fun hComp ↦
    ⟨instL₀, instB₀, instC₀, hComp, rfl⟩⟩
  obtain ⟨hL, hC⟩ := lattice_and_compl_eq_of_instStructure_eq hstr
  clear hstr
  subst instL
  subst instC
  have hB : instB = instB₀ := boundedOrder_eq_of_lattice_eq instB instB₀
  subst instB
  exact hComp

/-- Characterization of `Bundled.of L ∈ modelsFinEquations weaklyOrthomodularEquations` on a
pre-equipped `[Lattice L] [BoundedOrder L] [Compl L]`. -/
@[grind =]
theorem bundled_mem_models_weaklyOrthomodularEquations_iff (L : Type w) [Lattice L]
    [BoundedOrder L] [Compl L] :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) L ∈
      modelsFinEquations weaklyOrthomodularEquations ↔
      IsComplementation (Compl.compl : L → L) ∧ IsWeaklyOrthomodularLattice L := by
  rw [weaklyOrthomodularEquations_def, mem_modelsFinEquations_iff]
  refine ⟨fun h ↦ ⟨(bundled_mem_models_complementedLatticeEquations_iff L).mp
      (mem_modelsFinEquations_iff.mpr fun e he ↦ h e (Or.inr he)),
      (satisfiesEquation_weaklyOrthomodularFinEquation_iff (L := L)).mp
        (h _ (Or.inl rfl))⟩, ?_⟩
  rintro ⟨hComp, hW⟩ e (rfl | he)
  · exact (satisfiesEquation_weaklyOrthomodularFinEquation_iff (L := L)).mpr hW
  · exact mem_modelsFinEquations_iff.mp
      ((bundled_mem_models_complementedLatticeEquations_iff L).mpr hComp) e he

/-- Characterization of `Bundled.of L ∈ modelsFinEquations duallyWeaklyOrthomodularEquations` on a
pre-equipped `[Lattice L] [BoundedOrder L] [Compl L]`. -/
@[grind =]
theorem bundled_mem_models_duallyWeaklyOrthomodularEquations_iff (L : Type w) [Lattice L]
    [BoundedOrder L] [Compl L] :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) L ∈
      modelsFinEquations duallyWeaklyOrthomodularEquations ↔
      IsComplementation (Compl.compl : L → L) ∧ IsDuallyWeaklyOrthomodularLattice L := by
  rw [duallyWeaklyOrthomodularEquations_def, mem_modelsFinEquations_iff]
  refine ⟨fun h ↦ ⟨(bundled_mem_models_complementedLatticeEquations_iff L).mp
      (mem_modelsFinEquations_iff.mpr fun e he ↦ h e (Or.inr he)),
      (satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff (L := L)).mp
        (h _ (Or.inl rfl))⟩, ?_⟩
  rintro ⟨hComp, hD⟩ e (rfl | he)
  · exact (satisfiesEquation_duallyWeaklyOrthomodularFinEquation_iff (L := L)).mpr hD
  · exact mem_modelsFinEquations_iff.mp
      ((bundled_mem_models_complementedLatticeEquations_iff L).mpr hComp) e he

/-! ### Equational Varieties, Non-Variety Class, and Concrete Separation Witnesses -/

/-- `modelsFinEquations complementedLatticeEquations` is an equational variety. -/
theorem isEquationalVariety_complementedLatticeModels :
    IsEquationalVariety (modelsFinEquations.{0, 0, w} complementedLatticeEquations) :=
  isEquationalVariety_modelsFinEquations _

/-- `modelsFinEquations weaklyOrthomodularEquations` is an equational variety. -/
theorem isEquationalVariety_weaklyOrthomodularModels :
    IsEquationalVariety (modelsFinEquations.{0, 0, w} weaklyOrthomodularEquations) :=
  isEquationalVariety_modelsFinEquations _

/-- `modelsFinEquations duallyWeaklyOrthomodularEquations` is an equational variety. -/
theorem isEquationalVariety_duallyWeaklyOrthomodularModels :
    IsEquationalVariety (modelsFinEquations.{0, 0, w} duallyWeaklyOrthomodularEquations) :=
  isEquationalVariety_modelsFinEquations _

/-- Class of nontrivial (`0 ≠ 1`) bounded lattices with complementation in universe `w`. -/
def nontrivialComplementedLatticeClass :
    Set (Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure) :=
  {A | A ∈ modelsFinEquations complementedLatticeEquations ∧
    closedBotTerm.realize (Empty.elim : Empty → A) ≠
      closedTopTerm.realize (Empty.elim : Empty → A)}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.nontrivialComplementedLatticeClass`. -/
theorem nontrivialComplementedLatticeClass_def :
    nontrivialComplementedLatticeClass.{w} =
      {A | A ∈ modelsFinEquations complementedLatticeEquations ∧
        closedBotTerm.realize (Empty.elim : Empty → A) ≠
          closedTopTerm.realize (Empty.elim : Empty → A)} := by rfl

/-- Membership characterization for `nontrivialComplementedLatticeClass`. -/
@[grind =]
theorem mem_nontrivialComplementedLatticeClass_iff
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure} :
    A ∈ nontrivialComplementedLatticeClass.{w} ↔
      A ∈ modelsFinEquations complementedLatticeEquations ∧
        closedBotTerm.realize (Empty.elim : Empty → A) ≠
          closedTopTerm.realize (Empty.elim : Empty → A) := Iff.rfl

/-- Every structure in `nontrivialComplementedLatticeClass` models
`complementedLatticeEquations`. -/
theorem mem_models_of_mem_nontrivialComplementedLatticeClass
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure}
    (hA : A ∈ nontrivialComplementedLatticeClass.{w}) :
    A ∈ modelsFinEquations complementedLatticeEquations :=
  hA.1

/-- In every structure in `nontrivialComplementedLatticeClass`, the closed terms `0` and `1` have
distinct realizations. -/
theorem closedBotTerm_ne_closedTopTerm_of_mem_nontrivialComplementedLatticeClass
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure}
    (hA : A ∈ nontrivialComplementedLatticeClass.{w}) :
    closedBotTerm.realize (Empty.elim : Empty → A) ≠
      closedTopTerm.realize (Empty.elim : Empty → A) :=
  hA.2

/-- Every structure in `nontrivialComplementedLatticeClass` has a nontrivial underlying carrier. -/
theorem nontrivial_of_mem_nontrivialComplementedLatticeClass
    {A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure}
    (hA : A ∈ nontrivialComplementedLatticeClass.{w}) :
    Nontrivial A :=
  ⟨⟨_, _, hA.2⟩⟩

/-- The class `nontrivialComplementedLatticeClass` is not an equational variety because any
equational variety contains the empty-product one-element structure `PUnit`, where `0 = 1`. -/
theorem not_isEquationalVariety_nontrivialComplementedLatticeClass :
    ¬ IsEquationalVariety nontrivialComplementedLatticeClass.{w} := by
  intro hvar
  have hpunit :
      @Bundled.of PaperLib.FirstOrder.Language.boundedComplLattice.Structure PUnit.{w + 1}
        punitStructure ∈ nontrivialComplementedLatticeClass.{w} :=
    (isEquationalVariety_iff_closed.mp hvar).2.2 (punit_mem_classP _)
  exact hpunit.2 (@Subsingleton.elim PUnit.{w + 1} inferInstance _ _)

/-- Concrete model witness: the two-element Boolean algebra `Bool` models
`complementedLatticeEquations`. -/
theorem bool_mem_models_complementedLatticeEquations :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) Bool ∈
      modelsFinEquations complementedLatticeEquations := by
  rw [bundled_mem_models_complementedLatticeEquations_iff]
  exact IsWeaklyOrthomodularLattice.isComplementation_compl

/-- Concrete model witness: the two-element Boolean algebra `Bool` models
`weaklyOrthomodularEquations`. -/
theorem bool_mem_models_weaklyOrthomodularEquations :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) Bool ∈
      modelsFinEquations weaklyOrthomodularEquations := by
  rw [bundled_mem_models_weaklyOrthomodularEquations_iff]
  exact ⟨IsWeaklyOrthomodularLattice.isComplementation_compl, inferInstance⟩

/-- Concrete model witness: the two-element Boolean algebra `Bool` models
`duallyWeaklyOrthomodularEquations`. -/
theorem bool_mem_models_duallyWeaklyOrthomodularEquations :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) Bool ∈
      modelsFinEquations duallyWeaklyOrthomodularEquations := by
  rw [bundled_mem_models_duallyWeaklyOrthomodularEquations_iff]
  exact ⟨IsWeaklyOrthomodularLattice.isComplementation_compl, inferInstance⟩

/-- Concrete non-vacuity witness: `Bool` belongs to `nontrivialComplementedLatticeClass`. -/
theorem bool_mem_nontrivialComplementedLatticeClass :
    Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) Bool ∈
      nontrivialComplementedLatticeClass.{0} :=
  ⟨bool_mem_models_complementedLatticeEquations, Bool.false_ne_true⟩

/-- Strict subvariety separation: in any universe `w`, there exists a nontrivial six-element
model of `complementedLatticeEquations` that models neither `weaklyOrthomodularEquations` nor
`duallyWeaklyOrthomodularEquations`. -/
theorem exists_mem_complementedLatticeModels_not_weakly_not_duallyWeakly :
    ∃ A : Bundled.{w} PaperLib.FirstOrder.Language.boundedComplLattice.Structure,
      Nontrivial A ∧ Nat.card A = 6 ∧
        A ∈ modelsFinEquations complementedLatticeEquations ∧
        A ∉ modelsFinEquations weaklyOrthomodularEquations ∧
        A ∉ modelsFinEquations duallyWeaklyOrthomodularEquations := by
  let L : Type w := ULift.{w} HexagonOrtholattice
  let instC : Compl L := ⟨fun x ↦ ⟨HexagonOrtholattice.inv x.down⟩⟩
  have hComp : IsComplementation (Compl.compl : L → L) := by
    refine isComplementation_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · apply ULift.ext
      rcases x with ⟨d⟩
      cases d <;> rfl
    · apply ULift.ext
      rcases x with ⟨d⟩
      cases d <;> rfl
  have hNontriv : Nontrivial L := inferInstance
  have hCard : Nat.card L = 6 := by
    let e : L ≃ Fin 6 := Equiv.ulift.trans
      { toFun := fun
          | .bot => 0 | .a => 1 | .b => 2 | .invB => 3 | .invA => 4 | .top => 5
        invFun := fun
          | 0 => .bot | 1 => .a | 2 => .b | 3 => .invB | 4 => .invA | 5 => .top
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    simpa using Nat.card_congr e
  refine ⟨Bundled.of (c := PaperLib.FirstOrder.Language.boundedComplLattice.Structure) L,
      hNontriv, hCard,
      mem_modelsFinEquations_complementedLatticeEquations L hComp, ?_, ?_⟩
  · intro hw
    have hW := (bundled_mem_models_weaklyOrthomodularEquations_iff L).mp hw |>.2
    have hab : (ULift.up HexagonOrtholattice.a : L) ≤ ULift.up .b :=
      show (.a : HexagonOrtholattice) ≤ .b by decide
    have heq := congrArg ULift.down (@IsWeaklyOrthomodularLattice.orthomodular L _ instC hW _ _ hab)
    exact absurd heq (by decide)
  · intro hd
    have hD := (bundled_mem_models_duallyWeaklyOrthomodularEquations_iff L).mp hd |>.2
    have hab : (ULift.up HexagonOrtholattice.a : L) ≤ ULift.up .b :=
      show (.a : HexagonOrtholattice) ≤ .b by decide
    have heq := congrArg ULift.down
      (@IsDuallyWeaklyOrthomodularLattice.duallyOrthomodular L _ instC hD _ _ hab)
    exact absurd heq (by decide)

/-! ### Congruence Order Isomorphisms, Simplicity, and Monolith Criteria -/

section BoundedComplConSet

variable {L : Type w} [Lattice L] [Compl L]

variable (L) in
/-- Predicate characterizing subsets `Θ ⊆ L × L` that form equivalence relations closed under
componentwise `⊔`, `⊓`, and `ᶜ`. -/
def IsBoundedComplConSet (Θ : Set (L × L)) : Prop :=
  Equivalence (fun x y ↦ (x, y) ∈ Θ) ∧
    (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊔ y, x ⊔ z) ∈ Θ) ∧
    (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊓ y, x ⊓ z) ∈ Θ) ∧
    (∀ ⦃x y : L⦄, (x, y) ∈ Θ → (xᶜ, yᶜ) ∈ Θ)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsBoundedComplConSet`. -/
theorem isBoundedComplConSet_def (Θ : Set (L × L)) :
    IsBoundedComplConSet L Θ =
      (Equivalence (fun x y ↦ (x, y) ∈ Θ) ∧
        (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊔ y, x ⊔ z) ∈ Θ) ∧
        (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊓ y, x ⊓ z) ∈ Θ) ∧
        (∀ ⦃x y : L⦄, (x, y) ∈ Θ → (xᶜ, yᶜ) ∈ Θ)) := by rfl

/-- Logical characterization of `PaperLib.FirstOrder.Language.IsBoundedComplConSet`. -/
@[grind =]
theorem isBoundedComplConSet_iff {Θ : Set (L × L)} :
    IsBoundedComplConSet L Θ ↔
      Equivalence (fun x y ↦ (x, y) ∈ Θ) ∧
        (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊔ y, x ⊔ z) ∈ Θ) ∧
        (∀ ⦃w x y z : L⦄, (w, x) ∈ Θ → (y, z) ∈ Θ → (w ⊓ y, x ⊓ z) ∈ Θ) ∧
        (∀ ⦃x y : L⦄, (x, y) ∈ Θ → (xᶜ, yᶜ) ∈ Θ) := Iff.rfl

/-- A bounded-complemented congruence pair-set induces an equivalence relation on `L`. -/
theorem IsBoundedComplConSet.equivalence {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ) :
    Equivalence (fun x y ↦ (x, y) ∈ Θ) :=
  hΘ.1

/-- Reflexivity of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.refl {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ) (x : L) :
    (x, x) ∈ Θ :=
  hΘ.1.refl x

/-- Symmetry of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.symm {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ) {x y : L}
    (hxy : (x, y) ∈ Θ) : (y, x) ∈ Θ :=
  hΘ.1.symm hxy

/-- Transitivity of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.trans {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ) {x y z : L}
    (hxy : (x, y) ∈ Θ) (hyz : (y, z) ∈ Θ) : (x, z) ∈ Θ :=
  hΘ.1.trans hxy hyz

/-- Join compatibility of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.sup_mem {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ)
    {w x y z : L} (h₁ : (w, x) ∈ Θ) (h₂ : (y, z) ∈ Θ) : (w ⊔ y, x ⊔ z) ∈ Θ :=
  hΘ.2.1 h₁ h₂

/-- Meet compatibility of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.inf_mem {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ)
    {w x y z : L} (h₁ : (w, x) ∈ Θ) (h₂ : (y, z) ∈ Θ) : (w ⊓ y, x ⊓ z) ∈ Θ :=
  hΘ.2.2.1 h₁ h₂

/-- Complementation compatibility of a bounded-complemented congruence pair-set. -/
theorem IsBoundedComplConSet.compl_mem {Θ : Set (L × L)} (hΘ : IsBoundedComplConSet L Θ) {x y : L}
    (hxy : (x, y) ∈ Θ) : (xᶜ, yᶜ) ∈ Θ :=
  hΘ.2.2.2 hxy

/-- The diagonal `{p : L × L | p.1 = p.2}` is a bounded-complemented congruence pair-set. -/
theorem isBoundedComplConSet_diagonal :
    IsBoundedComplConSet L {p : L × L | p.1 = p.2} :=
  ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩,
    fun {_ _ _ _} h₁ h₂ ↦ congrArg₂ (· ⊔ ·) h₁ h₂,
    fun {_ _ _ _} h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂,
    fun {_ _} h ↦ congrArg Compl.compl h⟩

/-- The universal relation `Set.univ : Set (L × L)` is a bounded-complemented congruence
pair-set. -/
theorem isBoundedComplConSet_univ :
    IsBoundedComplConSet L (Set.univ : Set (L × L)) :=
  ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
    fun {_ _ _ _} _ _ ↦ trivial, fun {_ _ _ _} _ _ ↦ trivial, fun {_ _} _ ↦ trivial⟩

end BoundedComplConSet

section Congruences

variable {L : Type w} [Lattice L] [BoundedOrder L] [Compl L]

/-- Canonical order isomorphism identifying `boundedComplLattice.Congruence L` with the
poset of lattice congruences `c : LatticeCon L` closed under the unary operation `ᶜ`. -/
def boundedComplConOrderIso :
    PaperLib.FirstOrder.Language.boundedComplLattice.Congruence L ≃o
      {c : LatticeCon L // ∀ ⦃x y : L⦄, c x y → c xᶜ yᶜ} where
  toFun θ :=
    ⟨{ toSetoid := θ.toSetoid
       inf := fun {w x y z} h₁ h₂ ↦ θ.fun_equiv .inf (x := ![w, y]) (y := ![x, z])
         fun i ↦ by fin_cases i; exacts [h₁, h₂]
       sup := fun {w x y z} h₁ h₂ ↦ θ.fun_equiv .sup (x := ![w, y]) (y := ![x, z])
         fun i ↦ by fin_cases i; exacts [h₁, h₂] },
     fun {x y} hxy ↦ θ.fun_equiv .compl (x := ![x]) (y := ![y]) fun i ↦ by
       fin_cases i; exact hxy⟩
  invFun c :=
    { toSetoid := c.val.toSetoid
      fun_equiv' := fun {_} f {_ _} h ↦ by
        cases f with
        | bot => exact c.val.refl ⊥
        | top => exact c.val.refl ⊤
        | compl => exact c.property (h 0)
        | sup => exact c.val.sup (h 0) (h 1)
        | inf => exact c.val.inf (h 0) (h 1) }
  left_inv _ := Congruence.ext fun _ _ ↦ Iff.rfl
  right_inv _ := Subtype.ext (LatticeCon.ext fun _ _ ↦ Iff.rfl)
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem boundedComplConOrderIso_apply_rel
    (θ : PaperLib.FirstOrder.Language.boundedComplLattice.Congruence L) (x y : L) :
    (boundedComplConOrderIso θ).val x y ↔ θ x y := Iff.rfl

@[simp, grind =]
theorem boundedComplConOrderIso_symm_apply_rel
    (c : {c : LatticeCon L // ∀ ⦃x y : L⦄, c x y → c xᶜ yᶜ}) (x y : L) :
    (boundedComplConOrderIso.symm c) x y ↔ c.val x y := Iff.rfl

/-- Canonical order isomorphism identifying `boundedComplLattice.Congruence L` with the
poset `{Θ : Set (L × L) // IsBoundedComplConSet L Θ}` of congruence pair-sets ordered by `⊆`. -/
def boundedComplConSetOrderIso :
    PaperLib.FirstOrder.Language.boundedComplLattice.Congruence L ≃o
      {Θ : Set (L × L) // IsBoundedComplConSet L Θ} where
  toFun θ :=
    ⟨{p : L × L | θ p.1 p.2},
     ⟨⟨θ.refl, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩,
      fun {_ _ _ _} h₁ h₂ ↦ (boundedComplConOrderIso θ).val.sup h₁ h₂,
      fun {_ _ _ _} h₁ h₂ ↦ (boundedComplConOrderIso θ).val.inf h₁ h₂,
      fun {_ _} h ↦ (boundedComplConOrderIso θ).property h⟩⟩
  invFun Θ := boundedComplConOrderIso.symm
    ⟨{ r := fun x y ↦ (x, y) ∈ Θ.val
       iseqv := Θ.property.equivalence
       inf := fun h₁ h₂ ↦ Θ.property.inf_mem h₁ h₂
       sup := fun h₁ h₂ ↦ Θ.property.sup_mem h₁ h₂ },
     fun {_ _} h ↦ Θ.property.compl_mem h⟩
  left_inv _ := Congruence.ext fun _ _ ↦ Iff.rfl
  right_inv _ := Subtype.ext (Set.ext fun ⟨_, _⟩ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h x y hxy ↦ @h (x, y) hxy, fun h _ hp ↦ h hp⟩

@[simp, grind =]
theorem mem_boundedComplConSetOrderIso_iff
    (θ : PaperLib.FirstOrder.Language.boundedComplLattice.Congruence L) (x y : L) :
    (x, y) ∈ (boundedComplConSetOrderIso θ).val ↔ θ x y := Iff.rfl

@[simp, grind =]
theorem boundedComplConSetOrderIso_symm_rel
    (Θ : {Θ : Set (L × L) // IsBoundedComplConSet L Θ}) (x y : L) :
    (boundedComplConSetOrderIso.symm Θ) x y ↔ (x, y) ∈ Θ.val := Iff.rfl

/-- Every nontrivial bounded lattice with a unary operation whose underlying lattice is simple
(`IsSimpleLattice L`) is a simple `boundedComplLattice`-structure. -/
theorem isSimpleStructure_boundedComplLattice_of_isSimpleLattice [Nontrivial L]
    (hL : IsSimpleLattice L) :
    IsSimpleStructure PaperLib.FirstOrder.Language.boundedComplLattice L := by
  refine ⟨inferInstance, fun θ ↦ ?_⟩
  rcases hL (boundedComplConOrderIso θ).val with hbot | htop
  · left
    ext x y
    rw [← boundedComplConOrderIso_apply_rel, hbot, LatticeCon.bot_apply, Congruence.bot_rel]
  · right
    ext x y
    rw [← boundedComplConOrderIso_apply_rel, htop, LatticeCon.top_apply]
    exact iff_of_true trivial (Congruence.top_rel x y)

/-- Every nontrivial bounded lattice with a unary operation whose underlying lattice is simple is
subdirectly irreducible over `boundedComplLattice`. -/
theorem isSubdirectlyIrreducible_boundedComplLattice_of_isSimpleLattice [Nontrivial L]
    (hL : IsSimpleLattice L) :
    IsSubdirectlyIrreducible PaperLib.FirstOrder.Language.boundedComplLattice L :=
  (isSimpleStructure_boundedComplLattice_of_isSimpleLattice hL).isSubdirectlyIrreducible

end Congruences

section UniqueNontrivialCongruence

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- **Three-element congruence chain monolith criterion**: if `μ : L.Congruence M` satisfies
`μ ≠ ⊥` and every congruence on `M` equals `⊥`, `μ`, or `⊤`, then `μ` is the monolith of `M`. -/
theorem isMonolith_of_unique_nontrivial_congruence {μ : L.Congruence M} (hbot : μ ≠ ⊥)
    (hall : ∀ c : L.Congruence M, c = ⊥ ∨ c = μ ∨ c = ⊤) : μ.IsMonolith := by
  refine ⟨hbot, fun c hc ↦ ?_⟩
  rcases hall c with rfl | rfl | rfl
  · exact absurd rfl hc
  · exact le_rfl
  · exact le_top

/-- **Subdirect irreducibility from a three-element congruence chain**: if `μ : L.Congruence M`
satisfies `μ ≠ ⊥` and every congruence on `M` equals `⊥`, `μ`, or `⊤`, then `M` is subdirectly
irreducible over `L`. -/
theorem isSubdirectlyIrreducible_of_unique_nontrivial_congruence {μ : L.Congruence M}
    (hbot : μ ≠ ⊥) (hall : ∀ c : L.Congruence M, c = ⊥ ∨ c = μ ∨ c = ⊤) :
    IsSubdirectlyIrreducible L M :=
  isSubdirectlyIrreducible_iff_exists_monolith.mpr
    ⟨μ, isMonolith_of_unique_nontrivial_congruence hbot hall⟩

/-- **Subdirect irreducibility and non-simplicity from a unique proper nontrivial congruence**: if
`μ : L.Congruence M` satisfies `μ ≠ ⊥` and `μ ≠ ⊤` and every congruence on `M` equals `⊥`, `μ`,
or `⊤`, then `μ` is the monolith of `M`, `M` is subdirectly irreducible over `L`, and `M` is not
a simple `L`-structure. -/
theorem isSubdirectlyIrreducible_and_not_simple_of_unique_nontrivial_congruence
    {μ : L.Congruence M} (hbot : μ ≠ ⊥) (htop : μ ≠ ⊤)
    (hall : ∀ c : L.Congruence M, c = ⊥ ∨ c = μ ∨ c = ⊤) :
    μ.IsMonolith ∧ IsSubdirectlyIrreducible L M ∧ ¬ IsSimpleStructure L M :=
  ⟨isMonolith_of_unique_nontrivial_congruence hbot hall,
   isSubdirectlyIrreducible_of_unique_nontrivial_congruence hbot hall,
   fun h ↦ (h.eq_bot_or_eq_top μ).elim hbot htop⟩

end UniqueNontrivialCongruence

end PaperLib.FirstOrder.Language
