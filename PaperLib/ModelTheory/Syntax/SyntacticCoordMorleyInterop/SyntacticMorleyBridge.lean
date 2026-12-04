module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.FullMorleyization
public import PaperLib.ModelTheory.Interpretation.InterpretationComposition
public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.FinCases

/-!
# Syntactic, Coordinate Interpretation, and Full Morleyization Interoperability

This module unifies syntactic interpretations (`FirstOrder.Language.SyntacticInterpretation`,
`FirstOrder.Language.SyntacticInterpretationD`), parameterized and coordinate interpretations
(`FirstOrder.Language.CoordinateInterpretation`,
`FirstOrder.Language.SyntacticInterpretationD.toCoordinateInterpretation`), and full first-order
Morleyization (`FirstOrder.Language.fullMorleyize`, `FirstOrder.Language.foMorleyStructure`,
`FirstOrder.Language.Equiv.foMorleyEquiv`, `FirstOrder.Language.funGraphBoundedFormula`), together
with pullback theories and deductive closure under valid interpretations.

## Main declarations

- `ModelTheory.InterpMorleyMSInterop.toEmptyBoundFormula`,
  `ModelTheory.InterpMorleyMSInterop.foMorleyAtomicOfFormula`,
  `ModelTheory.InterpMorleyMSInterop.foMorleyAtomicAlong`,
  `ModelTheory.InterpMorleyMSInterop.foMorleyEquivAtom`,
  `ModelTheory.InterpMorleyMSInterop.foMorleyFunGraphAtom`: quantifier-free atomic definitions
  in `foMorleyStructure M` for arbitrary bounded formulas, equivalence kernels, and function graphs.
- `ModelTheory.InterpMorleyMSInterop.fullMorleyForwardInterp`,
  `ModelTheory.InterpMorleyMSInterop.fullMorleyBackwardInterp`,
  `ModelTheory.InterpMorleyMSInterop.IsSyntacticBiInterpretation`,
  `ModelTheory.InterpMorleyMSInterop.fullMorleyize_syntacticQF_biInterpretation`: quantifier-free
  syntactic bi-interpretation between any first-order structure and its full Morleyization.
- `ModelTheory.InterpMorleyMSInterop.syntacticInterpDToFullMorleyQF`,
  `ModelTheory.InterpMorleyMSInterop.syntacticInterpToFullMorleyQF`,
  `ModelTheory.InterpMorleyMSInterop.toCoordinateInterpretation_syntacticFullMorleyQF_compat`:
  quantifier-free lifts of syntactic interpretations commuting with `toCoordinateInterpretation`.
- `ModelTheory.InterpMorleyMSInterop.foMorleyEquiv_preserves_elemEquiv_simp`,
  `ModelTheory.InterpMorleyMSInterop.elementaryEmbedding_foMorleyStructure_iff`: preservation and
  reflection of isomorphism, elementarity, and elementary equivalence under `foMorleyEquiv`.
- `ModelTheory.InterpMorleyMSInterop.pullbackTheory`,
  `ModelTheory.InterpMorleyMSInterop.IsTheoryValidInterp`,
  `ModelTheory.InterpMorleyMSInterop.exists_quotient_interprets_of_isValidIn`,
  `ModelTheory.InterpMorleyMSInterop.syntacticInterp_pullbackTheory_deductiveClosed`: pullback
  theories and deductive closure under valid interpretations, with positive and negative witnesses.
-/

public section

namespace ModelTheory.InterpMorleyMSInterop

open FirstOrder FirstOrder.Language

universe u v u' v' u₁ v₁ u₂ v₂ u₃ v₃ w w' w'' w₁ w₂

/-! ### 1. Atomic Morley Naming for Equivalence Formulas and Function Graphs -/

section AtomicMorleyNaming

variable {L : Language.{u, v}}

/-- Converts a parameter-free `L`-formula on `Fin k` free variables into an `L`-bounded formula
with `Empty` free variables and `k` bound variables. -/
@[expose] def toEmptyBoundFormula {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    L.BoundedFormula Empty k :=
  (φ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k))).castLE (by omega)

/-- Definitional unfolding of `toEmptyBoundFormula`. -/
theorem toEmptyBoundFormula_def {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    toEmptyBoundFormula φ =
      (φ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k))).castLE (by omega) := rfl

/-- Realization of `toEmptyBoundFormula φ` under `(e, xs)` equals `φ.Realize xs default`. -/
@[simp, grind =]
theorem realize_toEmptyBoundFormula {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula (Fin k) 0) (e : Empty → M) (xs : Fin k → M) :
    (toEmptyBoundFormula φ).Realize e xs ↔ φ.Realize xs default := by
  rw [toEmptyBoundFormula_def,
    BoundedFormula.realize_castLE_of_eq (n := k) (m := k + 0) (by omega),
    BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) rfl (Subsingleton.elim _ _))

/-- Atomic `(fullMorleyize L)`-formula on `Fin k` representing `φ : L.BoundedFormula (Fin k) 0`. -/
@[expose] def foMorleyAtomicOfFormula {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    (fullMorleyize L).BoundedFormula (Fin k) 0 :=
  BoundedFormula.rel (toEmptyBoundFormula φ) (fun i : Fin k ↦ Term.var (Sum.inl i))

/-- Definitional unfolding of `foMorleyAtomicOfFormula`. -/
theorem foMorleyAtomicOfFormula_def {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    foMorleyAtomicOfFormula φ =
      BoundedFormula.rel (toEmptyBoundFormula φ) (fun i : Fin k ↦ Term.var (Sum.inl i)) := rfl

/-- `foMorleyAtomicOfFormula φ` is an atomic `(fullMorleyize L)`-formula. -/
theorem foMorleyAtomicOfFormula_isAtomic {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    (foMorleyAtomicOfFormula φ).IsAtomic :=
  BoundedFormula.IsAtomic.rel _ _

/-- `foMorleyAtomicOfFormula φ` is a quantifier-free `(fullMorleyize L)`-formula. -/
theorem foMorleyAtomicOfFormula_isQF {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) :
    (foMorleyAtomicOfFormula φ).IsQF :=
  (foMorleyAtomicOfFormula_isAtomic φ).isQF

/-- Realization of `foMorleyAtomicOfFormula φ` in `foMorleyStructure L M` agrees with `φ`. -/
@[grind =]
theorem realize_foMorleyAtomicOfFormula {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula (Fin k) 0) (xs : Fin k → M) :
    @BoundedFormula.Realize (fullMorleyize L) M (foMorleyStructure L M) (Fin k) 0
        (foMorleyAtomicOfFormula φ) xs default ↔
      φ.Realize xs default := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  simp only [foMorleyAtomicOfFormula_def, BoundedFormula.Realize, foMorleyStructure_relMap,
    Term.realize_var, Sum.elim_inl, realize_toEmptyBoundFormula]

/-- Atomic `(fullMorleyize L)`-formula over an arbitrary finite free-variable type `α` indexed via
`e : α ≃ Fin k`. -/
@[expose] def foMorleyAtomicAlong {α : Type*} {k : ℕ} (e : α ≃ Fin k)
    (φ : L.BoundedFormula α 0) : (fullMorleyize L).BoundedFormula α 0 :=
  BoundedFormula.rel (toEmptyBoundFormula (BoundedFormula.relabelEquiv e φ))
    (fun i : Fin k ↦ Term.var (Sum.inl (e.symm i)))

/-- Definitional unfolding of `foMorleyAtomicAlong`. -/
theorem foMorleyAtomicAlong_def {α : Type*} {k : ℕ} (e : α ≃ Fin k)
    (φ : L.BoundedFormula α 0) :
    foMorleyAtomicAlong e φ =
      BoundedFormula.rel (toEmptyBoundFormula (BoundedFormula.relabelEquiv e φ))
        (fun i : Fin k ↦ Term.var (Sum.inl (e.symm i))) := rfl

/-- `foMorleyAtomicAlong e φ` is an atomic `(fullMorleyize L)`-formula. -/
theorem foMorleyAtomicAlong_isAtomic {α : Type*} {k : ℕ} (e : α ≃ Fin k)
    (φ : L.BoundedFormula α 0) : (foMorleyAtomicAlong e φ).IsAtomic :=
  BoundedFormula.IsAtomic.rel _ _

/-- `foMorleyAtomicAlong e φ` is a quantifier-free `(fullMorleyize L)`-formula. -/
theorem foMorleyAtomicAlong_isQF {α : Type*} {k : ℕ} (e : α ≃ Fin k)
    (φ : L.BoundedFormula α 0) : (foMorleyAtomicAlong e φ).IsQF :=
  (foMorleyAtomicAlong_isAtomic e φ).isQF

/-- Realization of `foMorleyAtomicAlong e φ` in `foMorleyStructure L M` agrees with `φ`. -/
@[grind =]
theorem realize_foMorleyAtomicAlong {M : Type w} [L.Structure M] {α : Type*} {k : ℕ}
    (e : α ≃ Fin k) (φ : L.BoundedFormula α 0) (v : α → M) :
    @BoundedFormula.Realize (fullMorleyize L) M (foMorleyStructure L M) α 0
        (foMorleyAtomicAlong e φ) v default ↔
      φ.Realize v default := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  simp only [foMorleyAtomicAlong_def, BoundedFormula.Realize, foMorleyStructure_relMap,
    Term.realize_var, Sum.elim_inl, realize_toEmptyBoundFormula,
    BoundedFormula.realize_relabelEquiv]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; simp) (Subsingleton.elim _ _))

/-- Quantifier-free atomic `(fullMorleyize L)`-formula on `Fin d ⊕ Fin d` defining any first-order
equivalence formula `eqF : L.Formula (Fin d ⊕ Fin d)` in `foMorleyStructure L M`. -/
@[expose] def foMorleyEquivAtom (d : ℕ) (eqF : L.Formula (Fin d ⊕ Fin d)) :
    (fullMorleyize L).Formula (Fin d ⊕ Fin d) :=
  foMorleyAtomicAlong finSumFinEquiv eqF

/-- `foMorleyEquivAtom d eqF` is an atomic `(fullMorleyize L)`-formula. -/
theorem foMorleyEquivAtom_isAtomic (d : ℕ) (eqF : L.Formula (Fin d ⊕ Fin d)) :
    (foMorleyEquivAtom d eqF).IsAtomic :=
  foMorleyAtomicAlong_isAtomic finSumFinEquiv eqF

/-- `foMorleyEquivAtom d eqF` is a quantifier-free `(fullMorleyize L)`-formula. -/
theorem foMorleyEquivAtom_isQF (d : ℕ) (eqF : L.Formula (Fin d ⊕ Fin d)) :
    (foMorleyEquivAtom d eqF).IsQF :=
  foMorleyAtomicAlong_isQF finSumFinEquiv eqF

/-- Realization of `foMorleyEquivAtom d eqF` in `foMorleyStructure L M` agrees with `eqF`. -/
@[simp, grind =]
theorem realize_foMorleyEquivAtom {M : Type w} [L.Structure M] {d : ℕ}
    (eqF : L.Formula (Fin d ⊕ Fin d)) (v : Fin d ⊕ Fin d → M) :
    @Formula.Realize (fullMorleyize L) M (foMorleyStructure L M) (Fin d ⊕ Fin d)
        (foMorleyEquivAtom d eqF) v ↔
      eqF.Realize v :=
  realize_foMorleyAtomicAlong finSumFinEquiv eqF v

/-- Quantifier-free atomic `(fullMorleyize L)`-formula on `(Fin l × Fin d) ⊕ Fin d` defining any
first-order $d$-dimensional function-graph formula in `foMorleyStructure L M`. -/
@[expose] def foMorleyFunGraphAtom (d l : ℕ) (funF : L.Formula ((Fin l × Fin d) ⊕ Fin d)) :
    (fullMorleyize L).Formula ((Fin l × Fin d) ⊕ Fin d) :=
  foMorleyAtomicAlong
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin d))).trans finSumFinEquiv) funF

/-- `foMorleyFunGraphAtom d l funF` is an atomic `(fullMorleyize L)`-formula. -/
theorem foMorleyFunGraphAtom_isAtomic (d l : ℕ)
    (funF : L.Formula ((Fin l × Fin d) ⊕ Fin d)) :
    (foMorleyFunGraphAtom d l funF).IsAtomic :=
  foMorleyAtomicAlong_isAtomic _ funF

/-- `foMorleyFunGraphAtom d l funF` is a quantifier-free `(fullMorleyize L)`-formula. -/
theorem foMorleyFunGraphAtom_isQF (d l : ℕ)
    (funF : L.Formula ((Fin l × Fin d) ⊕ Fin d)) :
    (foMorleyFunGraphAtom d l funF).IsQF :=
  foMorleyAtomicAlong_isQF _ funF

/-- Realization of `foMorleyFunGraphAtom d l funF` in `foMorleyStructure L M` agrees with
`funF`. -/
@[simp, grind =]
theorem realize_foMorleyFunGraphAtom {M : Type w} [L.Structure M] {d l : ℕ}
    (funF : L.Formula ((Fin l × Fin d) ⊕ Fin d)) (v : (Fin l × Fin d) ⊕ Fin d → M) :
    @Formula.Realize (fullMorleyize L) M (foMorleyStructure L M) ((Fin l × Fin d) ⊕ Fin d)
        (foMorleyFunGraphAtom d l funF) v ↔
      funF.Realize v :=
  realize_foMorleyAtomicAlong _ funF v

end AtomicMorleyNaming

/-! ### 2. Quantifier-Free Syntactic Bi-Interpretation with Full Morleyization -/

section FullMorleyBiInterpretation

/-- Quantifier-free syntactic interpretation of `L` in `fullMorleyize L`, defining each function
symbol via `funGraphBoundedFormula` and each relation symbol via `relAtomicBoundedFormula`. -/
@[expose] def fullMorleyForwardInterp (L : Language.{u, v}) :
    (fullMorleyize L).SyntacticInterpretation L where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f :=
    BoundedFormula.rel (funGraphBoundedFormula f)
      (Fin.snoc (fun j : Fin m ↦ Term.var (Sum.inl (Sum.inl j))) (Term.var (Sum.inl (Sum.inr 0))))
  relFormula {m} R :=
    BoundedFormula.rel (relAtomicBoundedFormula R) (fun i : Fin m ↦ Term.var (Sum.inl i))

/-- Domain formula of `fullMorleyForwardInterp L` (`⊤`). -/
@[simp, grind =]
theorem fullMorleyForwardInterp_domFormula (L : Language.{u, v}) :
    (fullMorleyForwardInterp L).domFormula = ⊤ := rfl

/-- Equality formula of `fullMorleyForwardInterp L`. -/
@[simp, grind =]
theorem fullMorleyForwardInterp_eqFormula (L : Language.{u, v}) :
    (fullMorleyForwardInterp L).eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := rfl

/-- Function-graph formula of `fullMorleyForwardInterp L` at symbol `f`. -/
@[simp, grind =]
theorem fullMorleyForwardInterp_funFormula (L : Language.{u, v}) {m : ℕ} (f : L.Functions m) :
    (fullMorleyForwardInterp L).funFormula f =
      BoundedFormula.rel (funGraphBoundedFormula f)
        (Fin.snoc (fun j : Fin m ↦ Term.var (Sum.inl (Sum.inl j)))
          (Term.var (Sum.inl (Sum.inr 0)))) := rfl

/-- Relation formula of `fullMorleyForwardInterp L` at symbol `R`. -/
@[simp, grind =]
theorem fullMorleyForwardInterp_relFormula (L : Language.{u, v}) {m : ℕ} (R : L.Relations m) :
    (fullMorleyForwardInterp L).relFormula R =
      BoundedFormula.rel (relAtomicBoundedFormula R) (fun i : Fin m ↦ Term.var (Sum.inl i)) :=
  rfl

/-- `fullMorleyForwardInterp L` consists entirely of quantifier-free formulas. -/
theorem fullMorleyForwardInterp_isQF (L : Language.{u, v}) :
    (fullMorleyForwardInterp L).IsQF := by
  rw [SyntacticInterpretation.isQF_iff]
  exact ⟨BoundedFormula.IsQF.falsum.not,
    BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _),
    fun _ ↦ BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _),
    fun _ ↦ BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)⟩

/-- The interpreted domain of `fullMorleyForwardInterp L` in `foMorleyStructure L M` is
`Set.univ`. -/
@[simp, grind =]
theorem fullMorleyForwardInterp_domSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @SyntacticInterpretation.domSet (fullMorleyize L) L (fullMorleyForwardInterp L) M
        (foMorleyStructure L M) =
      Set.univ := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  ext x
  simp only [SyntacticInterpretation.mem_domSet_iff, fullMorleyForwardInterp_domFormula,
    BoundedFormula.realize_top, Set.mem_univ]

/-- `fullMorleyForwardInterp L` interprets `M` inside `foMorleyStructure L M` along `_root_.id`. -/
theorem fullMorleyForwardInterp_interprets (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @SyntacticInterpretation.Interprets (fullMorleyize L) L (fullMorleyForwardInterp L) M
        (foMorleyStructure L M) M _ _root_.id := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by rw [fullMorleyForwardInterp_domSet]; trivial, rfl⟩,
    fun _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun {m} R zs _ ↦ ?_⟩
  · simp only [fullMorleyForwardInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Fin.cases_zero, id_eq]
    rfl
  · simp only [fullMorleyForwardInterp_funFormula, BoundedFormula.Realize,
      foMorleyStructure_relMap]
    let ts : Fin (m + 1) → (fullMorleyize L).Term ((Fin m ⊕ Fin 1) ⊕ Fin 0) :=
      Fin.snoc (fun j : Fin m ↦ Term.var (Sum.inl (Sum.inl j)))
        (Term.var (Sum.inl (Sum.inr 0)))
    have hsnoc : (fun i : Fin (m + 1) ↦
        Term.realize (Sum.elim (Sum.elim zs (fun _ ↦ y)) default) (ts i)) = Fin.snoc zs y := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ts]
    change (funGraphBoundedFormula f).Realize Empty.elim
        (fun i ↦ Term.realize (Sum.elim (Sum.elim zs (fun _ ↦ y)) default) (ts i)) ↔
      Structure.funMap f zs = y
    rw [hsnoc, realize_funGraphBoundedFormula]
  · simp only [fullMorleyForwardInterp_relFormula, BoundedFormula.Realize,
      foMorleyStructure_relMap, Term.realize_var, Sum.elim_inl, realize_relAtomicBoundedFormula]
    rfl

/-- Backward syntactic interpretation of `fullMorleyize L` in `L`, interpreting each Morley
relation symbol `φ : L.BoundedFormula Empty m` via `BoundedFormula.relabelEmpty Sum.inl φ`. -/
@[expose] def fullMorleyBackwardInterp (L : Language.{u, v}) :
    L.SyntacticInterpretation (fullMorleyize L) where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula f := Empty.elim f
  relFormula φ := BoundedFormula.relabelEmpty Sum.inl φ

/-- Domain formula of `fullMorleyBackwardInterp L` (`⊤`). -/
@[simp, grind =]
theorem fullMorleyBackwardInterp_domFormula (L : Language.{u, v}) :
    (fullMorleyBackwardInterp L).domFormula = ⊤ := rfl

/-- Equality formula of `fullMorleyBackwardInterp L`. -/
@[simp, grind =]
theorem fullMorleyBackwardInterp_eqFormula (L : Language.{u, v}) :
    (fullMorleyBackwardInterp L).eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) :=
  rfl

/-- Relation formula of `fullMorleyBackwardInterp L` at Morley symbol `φ`. -/
@[simp, grind =]
theorem fullMorleyBackwardInterp_relFormula (L : Language.{u, v}) {m : ℕ}
    (φ : L.BoundedFormula Empty m) :
    (fullMorleyBackwardInterp L).relFormula φ = BoundedFormula.relabelEmpty Sum.inl φ := rfl

/-- The interpreted domain of `fullMorleyBackwardInterp L` in `M` is `Set.univ`. -/
@[simp, grind =]
theorem fullMorleyBackwardInterp_domSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (fullMorleyBackwardInterp L).domSet M = Set.univ := by
  ext x
  simp only [SyntacticInterpretation.mem_domSet_iff, fullMorleyBackwardInterp_domFormula,
    BoundedFormula.realize_top, Set.mem_univ]

/-- `fullMorleyBackwardInterp L` interprets `foMorleyStructure L M` inside `M` along
`_root_.id`. -/
theorem fullMorleyBackwardInterp_interprets (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @SyntacticInterpretation.Interprets L (fullMorleyize L) (fullMorleyBackwardInterp L) M _
        M (foMorleyStructure L M) _root_.id := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by rw [fullMorleyBackwardInterp_domSet]; trivial, rfl⟩,
    fun _ _ ↦ ?_, fun f ↦ Empty.elim f, fun {m} φ zs _ ↦ ?_⟩
  · simp only [fullMorleyBackwardInterp_eqFormula, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl, Fin.cases_zero, id_eq]
    rfl
  · let ψ : L.BoundedFormula Empty m := φ
    change (BoundedFormula.relabelEmpty Sum.inl ψ).Realize zs default ↔
      ψ.Realize Empty.elim (_root_.id ∘ zs)
    rw [BoundedFormula.realize_relabelEmpty]
    rfl

/-- Syntactic bi-interpretation between `(L₁, M₁)` and `(L₂, M₂)`: a pair of semantic syntactic
interpretations `(I, J)` along `(π₁, π₂)` such that both round-trip composite maps are definable
on their respective composite interpreted domains. -/
@[expose] def IsSyntacticBiInterpretation {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (I : L₁.SyntacticInterpretation L₂) (J : L₂.SyntacticInterpretation L₁)
    (M₁ : Type w₁) (M₂ : Type w₂) [L₁.Structure M₁] [L₂.Structure M₂]
    (π₁ : M₁ → M₂) (π₂ : M₂ → M₁) : Prop :=
  I.Interprets M₁ M₂ π₁ ∧ J.Interprets M₂ M₁ π₂ ∧
    (∃ θ₁ : L₁.BoundedFormula (Fin 2) 0,
      ∀ x ∈ (J.comp I).domSet M₁, ∀ y : M₁,
        (θ₁.Realize (Fin.cases x (fun _ ↦ y)) default ↔ π₂ (π₁ x) = y)) ∧
    (∃ θ₂ : L₂.BoundedFormula (Fin 2) 0,
      ∀ u ∈ (I.comp J).domSet M₂, ∀ v : M₂,
        (θ₂.Realize (Fin.cases u (fun _ ↦ v)) default ↔ π₁ (π₂ u) = v))

/-- Unfolding characterization of `IsSyntacticBiInterpretation`. -/
theorem isSyntacticBiInterpretation_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (I : L₁.SyntacticInterpretation L₂) (J : L₂.SyntacticInterpretation L₁)
    (M₁ : Type w₁) (M₂ : Type w₂) [L₁.Structure M₁] [L₂.Structure M₂]
    (π₁ : M₁ → M₂) (π₂ : M₂ → M₁) :
    IsSyntacticBiInterpretation I J M₁ M₂ π₁ π₂ ↔
      I.Interprets M₁ M₂ π₁ ∧ J.Interprets M₂ M₁ π₂ ∧
        (∃ θ₁ : L₁.BoundedFormula (Fin 2) 0,
          ∀ x ∈ (J.comp I).domSet M₁, ∀ y : M₁,
            (θ₁.Realize (Fin.cases x (fun _ ↦ y)) default ↔ π₂ (π₁ x) = y)) ∧
        (∃ θ₂ : L₂.BoundedFormula (Fin 2) 0,
          ∀ u ∈ (I.comp J).domSet M₂, ∀ v : M₂,
            (θ₂.Realize (Fin.cases u (fun _ ↦ v)) default ↔ π₁ (π₂ u) = v)) := Iff.rfl

/-- Symmetry of `IsSyntacticBiInterpretation`. -/
theorem IsSyntacticBiInterpretation.symm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {I : L₁.SyntacticInterpretation L₂} {J : L₂.SyntacticInterpretation L₁}
    {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    {π₁ : M₁ → M₂} {π₂ : M₂ → M₁}
    (h : IsSyntacticBiInterpretation I J M₁ M₂ π₁ π₂) :
    IsSyntacticBiInterpretation J I M₂ M₁ π₂ π₁ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Every `L`-structure `M` and its canonical Morleyization `foMorleyStructure L M` are
syntactically bi-interpretable via the quantifier-free forward interpretation
`fullMorleyForwardInterp L` and backward interpretation `fullMorleyBackwardInterp L`. -/
theorem fullMorleyize_syntacticQF_biInterpretation (L : Language.{u, v}) (M : Type w)
    [L.Structure M] :
    (fullMorleyForwardInterp L).IsQF ∧
      @IsSyntacticBiInterpretation (fullMorleyize L) L
        (fullMorleyForwardInterp L) (fullMorleyBackwardInterp L)
        M M (foMorleyStructure L M) _ _root_.id _root_.id ∧
      (∀ σ : L.Sentence,
        @Sentence.Realize (fullMorleyize L) M (foMorleyStructure L M)
            ((fullMorleyForwardInterp L).translateSentence σ) ↔
          σ.Realize M) ∧
      (∀ τ : (fullMorleyize L).Sentence,
        ((fullMorleyBackwardInterp L).translateSentence τ).Realize M ↔
          @Sentence.Realize (fullMorleyize L) M (foMorleyStructure L M) τ) := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  have hF := fullMorleyForwardInterp_interprets L M
  have hB := fullMorleyBackwardInterp_interprets L M
  refine ⟨fullMorleyForwardInterp_isQF L, ⟨hF, hB, ?_, ?_⟩, fun σ ↦ ?_, fun τ ↦ ?_⟩
  · refine ⟨Term.var (Sum.inl 0) =' Term.var (Sum.inl 1), fun x _ y ↦ ?_⟩
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Fin.cases_zero,
      id_eq]
    rfl
  · refine ⟨Term.var (Sum.inl 0) =' Term.var (Sum.inl 1), fun u _ v ↦ ?_⟩
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Fin.cases_zero,
      id_eq]
    rfl
  · exact (fullMorleyForwardInterp L).realize_translateSentence_iff hF σ
  · exact (fullMorleyBackwardInterp L).realize_translateSentence_iff hB τ

end FullMorleyBiInterpretation

/-! ### 3. Quantifier-Free Lift of Syntactic Interpretations & Coordinate Commutation -/

section SyntacticLiftAndCoordinateCommutation

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Converts any $d$-dimensional syntactic interpretation `S : L₂.SyntacticInterpretationD L₁ d`
into a quantifier-free $d$-dimensional syntactic interpretation over `fullMorleyize L₂`. -/
@[expose] def syntacticInterpDToFullMorleyQF {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d) :
    (fullMorleyize L₂).SyntacticInterpretationD L₁ d where
  domFormula := foMorleyAtomicOfFormula S.domFormula
  eqFormula := foMorleyAtomicAlong finProdFinEquiv S.eqFormula
  funFormula f :=
    foMorleyAtomicAlong
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d))).trans finProdFinEquiv)
      (S.funFormula f)
  relFormula R := foMorleyAtomicAlong finProdFinEquiv (S.relFormula R)

/-- Domain formula of `syntacticInterpDToFullMorleyQF S`. -/
@[simp, grind =]
theorem syntacticInterpDToFullMorleyQF_domFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) :
    (syntacticInterpDToFullMorleyQF S).domFormula = foMorleyAtomicOfFormula S.domFormula := rfl

/-- Equality formula of `syntacticInterpDToFullMorleyQF S`. -/
@[simp, grind =]
theorem syntacticInterpDToFullMorleyQF_eqFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) :
    (syntacticInterpDToFullMorleyQF S).eqFormula =
      foMorleyAtomicAlong finProdFinEquiv S.eqFormula := rfl

/-- Function-graph formula of `syntacticInterpDToFullMorleyQF S` at `f`. -/
@[simp, grind =]
theorem syntacticInterpDToFullMorleyQF_funFormula {d m : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (f : L₁.Functions m) :
    (syntacticInterpDToFullMorleyQF S).funFormula f =
      foMorleyAtomicAlong
        ((Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d))).trans finProdFinEquiv)
        (S.funFormula f) := rfl

/-- Relation formula of `syntacticInterpDToFullMorleyQF S` at `R`. -/
@[simp, grind =]
theorem syntacticInterpDToFullMorleyQF_relFormula {d m : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (R : L₁.Relations m) :
    (syntacticInterpDToFullMorleyQF S).relFormula R =
      foMorleyAtomicAlong finProdFinEquiv (S.relFormula R) := rfl

/-- Every defining formula of `syntacticInterpDToFullMorleyQF S` is quantifier-free. -/
theorem syntacticInterpDToFullMorleyQF_isQF {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) :
    (syntacticInterpDToFullMorleyQF S).domFormula.IsQF ∧
      (syntacticInterpDToFullMorleyQF S).eqFormula.IsQF ∧
      (∀ {m : ℕ} (f : L₁.Functions m),
        ((syntacticInterpDToFullMorleyQF S).funFormula f).IsQF) ∧
      (∀ {m : ℕ} (R : L₁.Relations m),
        ((syntacticInterpDToFullMorleyQF S).relFormula R).IsQF) :=
  ⟨foMorleyAtomicOfFormula_isQF _, foMorleyAtomicAlong_isQF _ _,
    fun _ ↦ foMorleyAtomicAlong_isQF _ _, fun _ ↦ foMorleyAtomicAlong_isQF _ _⟩

/-- The interpreted domain of `syntacticInterpDToFullMorleyQF S` in `foMorleyStructure L₂ M`
coincides with `S.domSet M`. -/
@[simp, grind =]
theorem syntacticInterpDToFullMorleyQF_domSet {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (M : Type w) [L₂.Structure M] :
    @SyntacticInterpretationD.domSet (fullMorleyize L₂) L₁ d
        (syntacticInterpDToFullMorleyQF S) M (foMorleyStructure L₂ M) =
      S.domSet M := by
  let _ : (fullMorleyize L₂).Structure M := foMorleyStructure L₂ M
  ext x
  simp only [SyntacticInterpretationD.mem_domSet_iff, syntacticInterpDToFullMorleyQF_domFormula,
    realize_foMorleyAtomicOfFormula]

/-- `syntacticInterpDToFullMorleyQF S` interprets `N` inside `foMorleyStructure L₂ M` along `π`
if and only if `S` interprets `N` inside `M` along `π`. -/
theorem syntacticInterpDToFullMorleyQF_interprets_iff {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {M : Type w} {N : Type w'}
    [L₂.Structure M] [L₁.Structure N] (π : (Fin d → M) → N) :
    @SyntacticInterpretationD.Interprets (fullMorleyize L₂) L₁ d
        (syntacticInterpDToFullMorleyQF S) M (foMorleyStructure L₂ M) N _ π ↔
      S.Interprets M N π := by
  let _ : (fullMorleyize L₂).Structure M := foMorleyStructure L₂ M
  simp only [SyntacticInterpretationD.interprets_iff, syntacticInterpDToFullMorleyQF_domSet,
    syntacticInterpDToFullMorleyQF_eqFormula, syntacticInterpDToFullMorleyQF_funFormula,
    syntacticInterpDToFullMorleyQF_relFormula, realize_foMorleyAtomicAlong]

/-- Converts any $1$-dimensional syntactic interpretation `S : L₂.SyntacticInterpretation L₁`
into a quantifier-free $1$-dimensional syntactic interpretation over `fullMorleyize L₂`. -/
@[expose] def syntacticInterpToFullMorleyQF (S : L₂.SyntacticInterpretation L₁) :
    (fullMorleyize L₂).SyntacticInterpretation L₁ where
  domFormula := foMorleyAtomicOfFormula S.domFormula
  eqFormula := foMorleyAtomicOfFormula S.eqFormula
  funFormula f := foMorleyAtomicAlong finSumFinEquiv (S.funFormula f)
  relFormula R := foMorleyAtomicOfFormula (S.relFormula R)

/-- Domain formula of `syntacticInterpToFullMorleyQF S`. -/
@[simp, grind =]
theorem syntacticInterpToFullMorleyQF_domFormula (S : L₂.SyntacticInterpretation L₁) :
    (syntacticInterpToFullMorleyQF S).domFormula = foMorleyAtomicOfFormula S.domFormula := rfl

/-- Equality formula of `syntacticInterpToFullMorleyQF S`. -/
@[simp, grind =]
theorem syntacticInterpToFullMorleyQF_eqFormula (S : L₂.SyntacticInterpretation L₁) :
    (syntacticInterpToFullMorleyQF S).eqFormula = foMorleyAtomicOfFormula S.eqFormula := rfl

/-- Function-graph formula of `syntacticInterpToFullMorleyQF S` at `f`. -/
@[simp, grind =]
theorem syntacticInterpToFullMorleyQF_funFormula (S : L₂.SyntacticInterpretation L₁) {m : ℕ}
    (f : L₁.Functions m) :
    (syntacticInterpToFullMorleyQF S).funFormula f =
      foMorleyAtomicAlong finSumFinEquiv (S.funFormula f) := rfl

/-- Relation formula of `syntacticInterpToFullMorleyQF S` at `R`. -/
@[simp, grind =]
theorem syntacticInterpToFullMorleyQF_relFormula (S : L₂.SyntacticInterpretation L₁) {m : ℕ}
    (R : L₁.Relations m) :
    (syntacticInterpToFullMorleyQF S).relFormula R =
      foMorleyAtomicOfFormula (S.relFormula R) := rfl

/-- `syntacticInterpToFullMorleyQF S` consists entirely of quantifier-free formulas. -/
theorem syntacticInterpToFullMorleyQF_isQF (S : L₂.SyntacticInterpretation L₁) :
    (syntacticInterpToFullMorleyQF S).IsQF := by
  rw [SyntacticInterpretation.isQF_iff]
  exact ⟨foMorleyAtomicOfFormula_isQF _, foMorleyAtomicOfFormula_isQF _,
    fun _ ↦ foMorleyAtomicAlong_isQF _ _, fun _ ↦ foMorleyAtomicOfFormula_isQF _⟩

/-- The interpreted domain of `syntacticInterpToFullMorleyQF S` in `foMorleyStructure L₂ M`
coincides with `S.domSet M`. -/
@[simp, grind =]
theorem syntacticInterpToFullMorleyQF_domSet (S : L₂.SyntacticInterpretation L₁)
    (M : Type w) [L₂.Structure M] :
    @SyntacticInterpretation.domSet (fullMorleyize L₂) L₁
        (syntacticInterpToFullMorleyQF S) M (foMorleyStructure L₂ M) =
      S.domSet M := by
  let _ : (fullMorleyize L₂).Structure M := foMorleyStructure L₂ M
  ext x
  simp only [SyntacticInterpretation.mem_domSet_iff, syntacticInterpToFullMorleyQF_domFormula,
    realize_foMorleyAtomicOfFormula]

/-- `syntacticInterpToFullMorleyQF S` interprets `N` inside `foMorleyStructure L₂ M` along `π`
if and only if `S` interprets `N` inside `M` along `π`. -/
theorem syntacticInterpToFullMorleyQF_interprets_iff (S : L₂.SyntacticInterpretation L₁)
    {M : Type w} {N : Type w'} [L₂.Structure M] [L₁.Structure N] (π : M → N) :
    @SyntacticInterpretation.Interprets (fullMorleyize L₂) L₁
        (syntacticInterpToFullMorleyQF S) M (foMorleyStructure L₂ M) N _ π ↔
      S.Interprets M N π := by
  let _ : (fullMorleyize L₂).Structure M := foMorleyStructure L₂ M
  simp only [SyntacticInterpretation.interprets_iff, syntacticInterpToFullMorleyQF_domSet,
    syntacticInterpToFullMorleyQF_eqFormula, syntacticInterpToFullMorleyQF_funFormula,
    syntacticInterpToFullMorleyQF_relFormula, realize_foMorleyAtomicOfFormula,
    realize_foMorleyAtomicAlong]

/-- Commutation of `toCoordinateInterpretation` with `syntacticInterpDToFullMorleyQF` on the
domain and coordinate projection map. -/
theorem toCoordinateInterpretation_syntacticFullMorleyQF_compat {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {M : Type w} {N : Type w'}
    [L₂.Structure M] (π : (Fin d → M) → N) :
    (@SyntacticInterpretationD.toCoordinateInterpretation (fullMorleyize L₂) L₁ d N
        (syntacticInterpDToFullMorleyQF S) M (foMorleyStructure L₂ M) π).domain =
      (S.toCoordinateInterpretation M π).domain ∧
    (@SyntacticInterpretationD.toCoordinateInterpretation (fullMorleyize L₂) L₁ d N
        (syntacticInterpDToFullMorleyQF S) M (foMorleyStructure L₂ M) π).interpFun =
      (S.toCoordinateInterpretation M π).interpFun := by
  let _ : (fullMorleyize L₂).Structure M := foMorleyStructure L₂ M
  exact ⟨by simp only [SyntacticInterpretationD.toCoordinateInterpretation_domain,
    syntacticInterpDToFullMorleyQF_domSet], rfl⟩

end SyntacticLiftAndCoordinateCommutation

/-! ### 4. Isomorphism and Elementary Equivalence Preservation via `foMorleyEquiv` -/

section MorleyEquivAndElementarity

variable {L : Language.{u, v}}

/-- `foMorleyEquiv` preserves the identity isomorphism `Language.Equiv.refl`. -/
@[simp]
theorem foMorleyEquiv_refl (M : Type w) [L.Structure M] :
    (Language.Equiv.refl L M).foMorleyEquiv =
      @Language.Equiv.refl (fullMorleyize L) M (foMorleyStructure L M) := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  exact Language.Equiv.ext fun _ ↦ rfl

/-- `foMorleyEquiv` commutes with inversion `Language.Equiv.symm`. -/
@[simp]
theorem foMorleyEquiv_symm {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) :
    e.symm.foMorleyEquiv =
      @Language.Equiv.symm (fullMorleyize L) M N (foMorleyStructure L M)
        (foMorleyStructure L N) e.foMorleyEquiv := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  exact Language.Equiv.ext fun _ ↦ rfl

/-- `foMorleyEquiv` preserves composition `Language.Equiv.comp`. -/
@[simp]
theorem foMorleyEquiv_comp {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] (g : N ≃[L] P) (f : M ≃[L] N) :
    (g.comp f).foMorleyEquiv =
      @Language.Equiv.comp (fullMorleyize L) M N (foMorleyStructure L M)
        (foMorleyStructure L N) P (foMorleyStructure L P) g.foMorleyEquiv f.foMorleyEquiv := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  let _ : (fullMorleyize L).Structure P := foMorleyStructure L P
  exact Language.Equiv.ext fun _ ↦ rfl

/-- Any `L`-isomorphism `e : M ≃[L] N` induces elementary equivalence of `foMorleyStructure L M`
and `foMorleyStructure L N`. -/
theorem foMorleyEquiv_elementarilyEquivalent {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    @Language.ElementarilyEquivalent (fullMorleyize L) M N
      (foMorleyStructure L M) (foMorleyStructure L N) := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  exact StrongHomClass.elementarilyEquivalent e.foMorleyEquiv

/-- Canonical full Morleyizations `foMorleyStructure L M` and `foMorleyStructure L N` are
elementarily equivalent as `(fullMorleyize L)`-structures if and only if `M ≅[L] N`. -/
@[simp]
theorem foMorleyEquiv_preserves_elemEquiv_simp (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    @Language.ElementarilyEquivalent (fullMorleyize L) M N
        (foMorleyStructure L M) (foMorleyStructure L N) ↔
      (M ≅[L] N) := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  rw [elementarilyEquivalent_iff, elementarilyEquivalent_iff]
  refine ⟨fun h σ ↦ ?_, fun h τ ↦ ?_⟩
  · let τσ : (fullMorleyize L).Sentence := BoundedFormula.rel σ finZeroElim
    have hM : @Sentence.Realize (fullMorleyize L) M (foMorleyStructure L M) τσ ↔
        σ.Realize M := by
      simp only [τσ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize,
        foMorleyStructure_relMap]
      exact iff_of_eq (congrArg₂ (BoundedFormula.Realize σ)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    have hN : @Sentence.Realize (fullMorleyize L) N (foMorleyStructure L N) τσ ↔
        σ.Realize N := by
      simp only [τσ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize,
        foMorleyStructure_relMap]
      exact iff_of_eq (congrArg₂ (BoundedFormula.Realize σ)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    exact hM.symm.trans ((h τσ).trans hN)
  · rw [Sentence.realize_foMorleyUnfold, Sentence.realize_foMorleyUnfold]
    exact h (BoundedFormula.foMorleyUnfold τ)

/-- An `L`-embedding `f : M ↪[L] N` extends to a `(fullMorleyize L)`-embedding between the
canonical Morleyizations `foMorleyStructure L M` and `foMorleyStructure L N` if and only if `f` is
the underlying embedding of an elementary embedding `M ↪ₑ[L] N`. -/
theorem elementaryEmbedding_foMorleyStructure_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (∃ g : @Language.Embedding (fullMorleyize L) M N
        (foMorleyStructure L M) (foMorleyStructure L N), ⇑g = ⇑f) ↔
      ∃ e : M ↪ₑ[L] N, e.toEmbedding = f := by
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  let _ : (fullMorleyize L).Structure N := foMorleyStructure L N
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · refine ⟨{
      toFun := ⇑f
      map_formula' := fun {n} φ v ↦ by
        have hrel := g.map_rel' (toEmptyBoundFormula φ) v
        simp only [foMorleyStructure_relMap, realize_toEmptyBoundFormula] at hrel
        change φ.Realize (⇑g ∘ v) ↔ φ.Realize v at hrel
        rwa [hg] at hrel
    }, by ext x; rfl⟩
  · refine ⟨{
      toEmbedding := f.toEmbedding
      map_fun' := fun sym _ ↦ Empty.elim sym
      map_rel' := fun {n} φ xs ↦ by
        change φ.Realize Empty.elim (f ∘ xs) ↔ φ.Realize Empty.elim xs
        have hcomp : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun e' ↦ Empty.elim e'
        have hf : (f ∘ xs : Fin n → N) = e ∘ xs := by ext i; rw [← he]; rfl
        rw [hf]
        simpa only [hcomp] using e.map_boundedFormula φ Empty.elim xs
    }, rfl⟩

/-- Elementary equivalence transfer along a syntactic interpretation combined with
`foMorleyStructure`. -/
theorem syntacticInterp_foMorley_elementarilyEquivalent {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {M₁ : Type w} {M₁' : Type w'} {M₂ : Type*} {M₂' : Type*}
    [L₁.Structure M₁] [L₁.Structure M₁'] [L₂.Structure M₂] [L₂.Structure M₂']
    {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂} {π' : M₁' → M₂'}
    (hI : I.Interprets M₁ M₂ π) (hI' : I.Interprets M₁' M₂' π')
    (hM : @Language.ElementarilyEquivalent (fullMorleyize L₁) M₁ M₁'
      (foMorleyStructure L₁ M₁) (foMorleyStructure L₁ M₁')) :
    @Language.ElementarilyEquivalent (fullMorleyize L₂) M₂ M₂'
      (foMorleyStructure L₂ M₂) (foMorleyStructure L₂ M₂') := by
  rw [foMorleyEquiv_preserves_elemEquiv_simp] at hM ⊢
  exact hI.elementarilyEquivalent hI' hM

end MorleyEquivAndElementarity

/-! ### 5. Pullback Theories and Deductive Closure Under Valid Interpretations -/

section PullbackTheoryAndDeductiveClosure

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- Pullback `L'`-theory along a syntactic interpretation `I : L.SyntacticInterpretation L'`: the
set of `L'`-sentences whose `I.translateSentence` image belongs to `T : L.Theory`. -/
@[expose] def pullbackTheory (I : L.SyntacticInterpretation L') (T : L.Theory) : L'.Theory :=
  I.translateSentence ⁻¹' T

/-- Definitional unfolding of `pullbackTheory`. -/
theorem pullbackTheory_def (I : L.SyntacticInterpretation L') (T : L.Theory) :
    pullbackTheory I T = I.translateSentence ⁻¹' T := rfl

/-- Membership characterization of `pullbackTheory I T`. -/
@[simp, grind =]
theorem mem_pullbackTheory {I : L.SyntacticInterpretation L'} {T : L.Theory} {σ : L'.Sentence} :
    σ ∈ pullbackTheory I T ↔ I.translateSentence σ ∈ T := Iff.rfl

/-- Monotonicity of `pullbackTheory I` with respect to theory inclusion. -/
theorem pullbackTheory_mono {I : L.SyntacticInterpretation L'} {T₁ T₂ : L.Theory}
    (h : T₁ ⊆ T₂) : pullbackTheory I T₁ ⊆ pullbackTheory I T₂ :=
  fun _ hσ ↦ h hσ

/-- Relocates `I.domFormula` to variable slot `i : Fin k` in `k` bound variables. -/
@[expose] def domFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k : ℕ} (i : Fin k) : L.BoundedFormula Empty k :=
  BoundedFormula.relabelVars (fun _ ↦ Sum.inr i) I.domFormula

/-- Definitional unfolding of `domFormulaAt`. -/
theorem domFormulaAt_def {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k : ℕ} (i : Fin k) :
    domFormulaAt I i = BoundedFormula.relabelVars (fun _ ↦ Sum.inr i) I.domFormula := rfl

/-- Realization of `domFormulaAt I i` at `(e, xs)` holds iff `xs i ∈ I.domSet M`. -/
@[simp, grind =]
theorem realize_domFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {M : Type w} [L.Structure M] {k : ℕ} (i : Fin k)
    (e : Empty → M) (xs : Fin k → M) :
    (domFormulaAt I i).Realize e xs ↔ xs i ∈ I.domSet M := by
  rw [domFormulaAt_def, BoundedFormula.realize_relabelVars, SyntacticInterpretation.mem_domSet_iff]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize I.domFormula) rfl (Subsingleton.elim _ _))

/-- Relocates `I.eqFormula` to variable slots `i₁, i₂ : Fin k` in `k` bound variables. -/
@[expose] def eqFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k : ℕ} (i₁ i₂ : Fin k) : L.BoundedFormula Empty k :=
  BoundedFormula.relabelVars (Fin.cases (Sum.inr i₁) (fun _ ↦ Sum.inr i₂)) I.eqFormula

/-- Definitional unfolding of `eqFormulaAt`. -/
theorem eqFormulaAt_def {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k : ℕ} (i₁ i₂ : Fin k) :
    eqFormulaAt I i₁ i₂ =
      BoundedFormula.relabelVars (Fin.cases (Sum.inr i₁) (fun _ ↦ Sum.inr i₂)) I.eqFormula :=
  rfl

/-- Realization of `eqFormulaAt I i₁ i₂` at `(e, xs)` agrees with `I.eqFormula` at
`(xs i₁, xs i₂)`. -/
@[simp, grind =]
theorem realize_eqFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {M : Type w} [L.Structure M] {k : ℕ} (i₁ i₂ : Fin k)
    (e : Empty → M) (xs : Fin k → M) :
    (eqFormulaAt I i₁ i₂).Realize e xs ↔
      I.eqFormula.Realize (Fin.cases (xs i₁) (fun _ ↦ xs i₂)) default := by
  rw [eqFormulaAt_def, BoundedFormula.realize_relabelVars]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize I.eqFormula) ?_ (Subsingleton.elim _ _))
  ext r
  exact Fin.cases rfl (fun j ↦ by cases Subsingleton.elim j 0; rfl) r

/-- Relocates `I.relFormula R` to argument slots `ι : Fin m → Fin k` in `k` bound variables. -/
@[expose] def relFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k m : ℕ} (R : L'.Relations m) (ι : Fin m → Fin k) :
    L.BoundedFormula Empty k :=
  BoundedFormula.relabelVars (fun i ↦ Sum.inr (ι i)) (I.relFormula R)

/-- Definitional unfolding of `relFormulaAt`. -/
theorem relFormulaAt_def {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k m : ℕ} (R : L'.Relations m) (ι : Fin m → Fin k) :
    relFormulaAt I R ι =
      BoundedFormula.relabelVars (fun i ↦ Sum.inr (ι i)) (I.relFormula R) := rfl

/-- Realization of `relFormulaAt I R ι` at `(e, xs)` agrees with `I.relFormula R` at `xs ∘ ι`. -/
@[simp, grind =]
theorem realize_relFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {M : Type w} [L.Structure M] {k m : ℕ}
    (R : L'.Relations m) (ι : Fin m → Fin k) (e : Empty → M) (xs : Fin k → M) :
    (relFormulaAt I R ι).Realize e xs ↔ (I.relFormula R).Realize (xs ∘ ι) default := by
  rw [relFormulaAt_def, BoundedFormula.realize_relabelVars]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (I.relFormula R)) rfl (Subsingleton.elim _ _))

/-- Relocates `I.funFormula f` to input slots `ι : Fin m → Fin k` and output slot `j : Fin k`. -/
@[expose] def funFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k m : ℕ} (f : L'.Functions m) (ι : Fin m → Fin k)
    (j : Fin k) : L.BoundedFormula Empty k :=
  BoundedFormula.relabelVars (Sum.elim (fun i ↦ Sum.inr (ι i)) (fun _ ↦ Sum.inr j))
    (I.funFormula f)

/-- Definitional unfolding of `funFormulaAt`. -/
theorem funFormulaAt_def {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {k m : ℕ} (f : L'.Functions m) (ι : Fin m → Fin k)
    (j : Fin k) :
    funFormulaAt I f ι j =
      BoundedFormula.relabelVars (Sum.elim (fun i ↦ Sum.inr (ι i)) (fun _ ↦ Sum.inr j))
        (I.funFormula f) := rfl

/-- Realization of `funFormulaAt I f ι j` at `(e, xs)` agrees with `I.funFormula f` on
`(xs ∘ ι, xs j)`. -/
@[simp, grind =]
theorem realize_funFormulaAt {L : Language.{u, v}} {L' : Language.{u', v'}}
    (I : L.SyntacticInterpretation L') {M : Type w} [L.Structure M] {k m : ℕ}
    (f : L'.Functions m) (ι : Fin m → Fin k) (j : Fin k) (e : Empty → M) (xs : Fin k → M) :
    (funFormulaAt I f ι j).Realize e xs ↔
      (I.funFormula f).Realize (Sum.elim (xs ∘ ι) (fun _ ↦ xs j)) default := by
  rw [funFormulaAt_def, BoundedFormula.realize_relabelVars]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize (I.funFormula f)) ?_
    (Subsingleton.elim _ _))
  ext (i | _) <;> rfl

/-- Syntactic validity typeclass asserting that `T : L.Theory` semantically entails all Hodges
interpretation axioms for `I : L.SyntacticInterpretation L'`: domain nonemptiness, equivalence of
`eqFormula` on `domFormula`, totality/uniqueness/congruence of `funFormula`, and congruence of
`relFormula`. -/
class IsTheoryValidInterp (I : L.SyntacticInterpretation L') (T : L.Theory) : Prop where
  /-- The interpreted domain formula is satisfiable in every model of `T`. -/
  dom_nonempty : T ⊨ᵇ (domFormulaAt I (0 : Fin 1)).ex
  /-- `eqFormula` is reflexive on the interpreted domain in every model of `T`. -/
  eq_refl : T ⊨ᵇ ((domFormulaAt I (0 : Fin 1)).imp (eqFormulaAt I 0 0)).alls
  /-- `eqFormula` is symmetric on the interpreted domain in every model of `T`. -/
  eq_symm : T ⊨ᵇ (((domFormulaAt I (0 : Fin 2) ⊓ domFormulaAt I 1) ⊓ eqFormulaAt I 0 1).imp
    (eqFormulaAt I 1 0)).alls
  /-- `eqFormula` is transitive on the interpreted domain in every model of `T`. -/
  eq_trans : T ⊨ᵇ ((((domFormulaAt I (0 : Fin 3) ⊓ domFormulaAt I 1) ⊓ domFormulaAt I 2) ⊓
    (eqFormulaAt I 0 1 ⊓ eqFormulaAt I 1 2)).imp (eqFormulaAt I 0 2)).alls
  /-- Every interpreted function symbol is total on the interpreted domain in every model of
  `T`. -/
  fun_total : ∀ {m : ℕ} (f : L'.Functions m),
    T ⊨ᵇ ((BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I i)).imp
      (domFormulaAt I (Fin.last m) ⊓
        funFormulaAt I f Fin.castSucc (Fin.last m)).ex).alls
  /-- Every interpreted function symbol has a unique output modulo `eqFormula` in every model of
  `T`. -/
  fun_unique : ∀ {m : ℕ} (f : L'.Functions m),
    T ⊨ᵇ (((BoundedFormula.iInf (fun i : Fin m ↦
          domFormulaAt I (i.castSucc.castSucc))) ⊓
        domFormulaAt I (Fin.last m).castSucc ⊓
        domFormulaAt I (Fin.last (m + 1)) ⊓
        funFormulaAt I f (fun i ↦ i.castSucc.castSucc) (Fin.last m).castSucc ⊓
        funFormulaAt I f (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))).imp
      (eqFormulaAt I (Fin.last m).castSucc (Fin.last (m + 1)))).alls
  /-- Every interpreted function symbol respects `eqFormula`-congruence in every model of `T`. -/
  fun_congr : ∀ {m : ℕ} (f : L'.Functions m),
    T ⊨ᵇ (((BoundedFormula.iInf (fun i : Fin m ↦
          domFormulaAt I (i.castAdd (m + 2)))) ⊓
        (BoundedFormula.iInf (fun i : Fin m ↦
          domFormulaAt I ((Fin.natAdd m i).castAdd 2))) ⊓
        domFormulaAt I (Fin.last (m + m)).castSucc ⊓
        domFormulaAt I (Fin.last (m + m + 1)) ⊓
        (BoundedFormula.iInf (fun i : Fin m ↦
          eqFormulaAt I (i.castAdd (m + 2)) ((Fin.natAdd m i).castAdd 2))) ⊓
        eqFormulaAt I (Fin.last (m + m)).castSucc (Fin.last (m + m + 1))).imp
      ((funFormulaAt I f (fun i ↦ i.castAdd (m + 2)) (Fin.last (m + m)).castSucc).iff
        (funFormulaAt I f (fun i ↦ (Fin.natAdd m i).castAdd 2)
          (Fin.last (m + m + 1))))).alls
  /-- Every interpreted relation symbol respects `eqFormula`-congruence in every model of `T`. -/
  rel_congr : ∀ {m : ℕ} (R : L'.Relations m),
    T ⊨ᵇ (((BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I (i.castAdd m))) ⊓
        (BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I (Fin.natAdd m i))) ⊓
        (BoundedFormula.iInf (fun i : Fin m ↦
          eqFormulaAt I (i.castAdd m) (Fin.natAdd m i)))).imp
      ((relFormulaAt I R (fun i ↦ i.castAdd m)).iff
        (relFormulaAt I R (Fin.natAdd m)))).alls

private lemma dom_nonempty_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) : Nonempty (I.InterpretedDomain M) := by
  obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.mp (hval.dom_nonempty.realize_sentence M)
  rw [realize_domFormulaAt] at ha
  exact ⟨⟨a, by simpa only [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using ha⟩⟩

private lemma equivalence_equivRel_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) : Equivalence (I.EquivRel M) where
  refl x := by
    have h := (BoundedFormula.realize_alls.mp (hval.eq_refl.realize_sentence M)) ![x.1]
    simp only [BoundedFormula.realize_imp, realize_domFormulaAt, realize_eqFormulaAt] at h
    exact h x.2
  symm {x y} hxy := by
    have h := (BoundedFormula.realize_alls.mp (hval.eq_symm.realize_sentence M)) ![x.1, y.1]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_domFormulaAt,
      realize_eqFormulaAt] at h
    exact h ⟨⟨x.2, y.2⟩, hxy⟩
  trans {x y z} hxy hyz := by
    have h := (BoundedFormula.realize_alls.mp (hval.eq_trans.realize_sentence M)) ![x.1, y.1, z.1]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_domFormulaAt,
      realize_eqFormulaAt] at h
    exact h ⟨⟨⟨x.2, y.2⟩, z.2⟩, ⟨hxy, hyz⟩⟩

private lemma fun_totality_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) {m : ℕ} (f : L'.Functions m) (xs : Fin m → I.InterpretedDomain M) :
    ∃ y : I.InterpretedDomain M,
      (I.funFormula f).Realize (Sum.elim (fun i ↦ (xs i).1) (fun _ ↦ y.1)) default := by
  have hreal := (BoundedFormula.realize_alls.mp ((hval.fun_total f).realize_sentence M))
    (fun i ↦ (xs i).1)
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iInf, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_domFormulaAt, realize_funFormulaAt] at hreal
  obtain ⟨y, hy⟩ := hreal fun i ↦ (xs i).2
  refine ⟨⟨y, by simpa only [Fin.snoc_last] using hy.1⟩, ?_⟩
  have h1 : (Fin.snoc (fun i ↦ (xs i).1) y ∘ Fin.castSucc) = fun i ↦ (xs i).1 := by ext i; simp
  simpa only [h1, Fin.snoc_last] using hy.2

private lemma fun_unique_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) {m : ℕ} (f : L'.Functions m) (xs : Fin m → I.InterpretedDomain M)
    {y₁ y₂ : I.InterpretedDomain M}
    (h₁ : (I.funFormula f).Realize (Sum.elim (fun i ↦ (xs i).1) (fun _ ↦ y₁.1)) default)
    (h₂ : (I.funFormula f).Realize (Sum.elim (fun i ↦ (xs i).1) (fun _ ↦ y₂.1)) default) :
    I.EquivRel M y₁ y₂ := by
  let tup : Fin (m + 2) → M := Fin.snoc (Fin.snoc (fun i ↦ (xs i).1) y₁.1) y₂.1
  have hreal := (BoundedFormula.realize_alls.mp ((hval.fun_unique f).realize_sentence M)) tup
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    realize_domFormulaAt, realize_funFormulaAt, realize_eqFormulaAt] at hreal
  have hcast : (tup ∘ fun i : Fin m ↦ i.castSucc.castSucc) = fun i ↦ (xs i).1 := by
    ext i; simp [tup]
  have hy1 : tup (Fin.last m).castSucc = y₁.1 := by simp [tup]
  have hy2 : tup (Fin.last (m + 1)) = y₂.1 := by simp [tup]
  have hc := hreal ⟨⟨⟨⟨fun i ↦ by simp [tup, (xs i).2], by rw [hy1]; exact y₁.2⟩,
    by rw [hy2]; exact y₂.2⟩, by rw [hcast, hy1]; exact h₁⟩, by rw [hcast, hy2]; exact h₂⟩
  rwa [hy1, hy2] at hc

private lemma fun_congr_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) {m : ℕ} (f : L'.Functions m)
    {xs xs' : Fin m → I.InterpretedDomain M} {y y' : I.InterpretedDomain M}
    (hxs : ∀ i, I.EquivRel M (xs i) (xs' i)) (hy : I.EquivRel M y y') :
    (I.funFormula f).Realize (Sum.elim (fun i ↦ (xs i).1) (fun _ ↦ y.1)) default ↔
      (I.funFormula f).Realize (Sum.elim (fun i ↦ (xs' i).1) (fun _ ↦ y'.1)) default := by
  let tup : Fin (m + m + 2) → M :=
    Fin.snoc (Fin.snoc (Fin.append (fun i ↦ (xs i).1) (fun i ↦ (xs' i).1)) y.1) y'.1
  have hreal := (BoundedFormula.realize_alls.mp ((hval.fun_congr f).realize_sentence M)) tup
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    realize_domFormulaAt, realize_eqFormulaAt, BoundedFormula.realize_iff,
    realize_funFormulaAt] at hreal
  have ht1 (i : Fin m) : tup (i.castAdd (m + 2)) = (xs i).1 := by
    rw [show i.castAdd (m + 2) = (i.castAdd m).castSucc.castSucc from rfl]
    simp [tup]
  have ht2 (i : Fin m) : tup ((Fin.natAdd m i).castAdd 2) = (xs' i).1 := by
    simp only [tup]
    rw [show (Fin.natAdd m i).castAdd 2 = (Fin.natAdd m i).castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
  have h1 : (tup ∘ fun i : Fin m ↦ i.castAdd (m + 2)) = fun i ↦ (xs i).1 := funext ht1
  have h2 : (tup ∘ fun i : Fin m ↦ (Fin.natAdd m i).castAdd 2) = fun i ↦ (xs' i).1 :=
    funext ht2
  have hy1 : tup (Fin.last (m + m)).castSucc = y.1 := by simp [tup]
  have hy2 : tup (Fin.last (m + m + 1)) = y'.1 := by simp [tup]
  have hc := hreal ⟨⟨⟨⟨⟨fun i ↦ by rw [ht1 i]; exact (xs i).2,
    fun i ↦ by rw [ht2 i]; exact (xs' i).2⟩, by rw [hy1]; exact y.2⟩,
    by rw [hy2]; exact y'.2⟩, fun i ↦ by rw [ht1 i, ht2 i]; exact hxs i⟩,
    by rw [hy1, hy2]; exact hy⟩
  rwa [h1, h2, hy1, hy2] at hc

private lemma rel_congr_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) {M : Type w} [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) {m : ℕ} (R : L'.Relations m)
    {xs xs' : Fin m → I.InterpretedDomain M} (hxs : ∀ i, I.EquivRel M (xs i) (xs' i)) :
    (I.relFormula R).Realize (fun i ↦ (xs i).1) default ↔
      (I.relFormula R).Realize (fun i ↦ (xs' i).1) default := by
  let tup : Fin (m + m) → M := Fin.append (fun i ↦ (xs i).1) (fun i ↦ (xs' i).1)
  have hreal := (BoundedFormula.realize_alls.mp ((hval.rel_congr R).realize_sentence M)) tup
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    realize_domFormulaAt, realize_eqFormulaAt, BoundedFormula.realize_iff,
    realize_relFormulaAt] at hreal
  have ht1 (i : Fin m) : tup (i.castAdd m) = (xs i).1 := Fin.append_left _ _ i
  have ht2 (i : Fin m) : tup (Fin.natAdd m i) = (xs' i).1 := Fin.append_right _ _ i
  have h1 : (tup ∘ fun i : Fin m ↦ i.castAdd m) = fun i ↦ (xs i).1 := funext ht1
  have h2 : (tup ∘ Fin.natAdd m) = fun i ↦ (xs' i).1 := funext ht2
  have hc := hreal ⟨⟨fun i ↦ by rw [ht1 i]; exact (xs i).2,
    fun i ↦ by rw [ht2 i]; exact (xs' i).2⟩,
    fun i ↦ by rw [ht1 i, ht2 i]; exact hxs i⟩
  rwa [h1, h2] at hc

/-- Fundamental Quotient Model Theorem: whenever `I : L.SyntacticInterpretation L'` is valid in
`T : L.Theory`, every nonempty model `M ⊨ T` interprets a nonempty quotient `L'`-structure `N`
along a coordinate projection `π : M → N`. -/
theorem exists_quotient_interprets_of_isValidIn {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hval : IsTheoryValidInterp I T) (M : Type w) [Nonempty M] [L.Structure M]
    (hM : M ⊨ T) :
    ∃ (N : Type w) (_ : Nonempty N) (_ : L'.Structure N) (π : M → N),
      I.Interprets M N π := by
  classical
  have hne_dom : Nonempty (I.InterpretedDomain M) := dom_nonempty_of_isValidIn hval hM
  have heq : Equivalence (I.EquivRel M) := equivalence_equivRel_of_isValidIn hval hM
  let N : Type w := I.InterpretedQuotient M heq
  let instN : L'.Structure N := {
    funMap := fun {m} f qs ↦
      I.quotientMk heq (fun_totality_of_isValidIn hval hM f (fun i ↦ Quotient.out (qs i))).choose
    RelMap := fun {m} R qs ↦
      (I.relFormula R).Realize (fun i ↦ (Quotient.out (qs i)).1) default
  }
  let π : M → N := fun a ↦
    if ha : a ∈ I.domSet M then I.quotientMk heq ⟨a, ha⟩
    else I.quotientMk heq (Classical.arbitrary _)
  have hπ (a : M) (ha : a ∈ I.domSet M) : π a = I.quotientMk heq ⟨a, ha⟩ := by
    dsimp only [π]
    split_ifs
    rfl
  refine ⟨N, ⟨I.quotientMk heq (Classical.arbitrary _)⟩, instN, π, ?_⟩
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun q ↦ ?_, fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun {m} f zs y hzs hy ↦ ?_,
    fun {m} R zs hzs ↦ ?_⟩
  · exact Quotient.inductionOn (motive := fun q : N ↦ ∃ a ∈ I.domSet M, π a = q) q
      fun x ↦ ⟨x.1, x.2, hπ x.1 x.2⟩
  · rw [hπ a₁ ha₁, hπ a₂ ha₂, SyntacticInterpretation.quotientMk_eq_iff,
      SyntacticInterpretation.equivRel_iff]
  · let zs' : Fin m → I.InterpretedDomain M := fun i ↦ ⟨zs i, hzs i⟩
    let out_zs : Fin m → I.InterpretedDomain M := fun i ↦ Quotient.out (π (zs i))
    have hπzs : ∀ i, I.EquivRel M (out_zs i) (zs' i) := fun i ↦
      (SyntacticInterpretation.quotientMk_eq_iff I heq).mp <| by
        change Quotient.mk (I.interpretedSetoid M heq) (Quotient.out (π (zs i))) =
          I.quotientMk heq (zs' i)
        rw [Quotient.out_eq, hπ (zs i) (hzs i)]
    have hspec := (fun_totality_of_isValidIn hval hM f out_zs).choose_spec
    let yc := (fun_totality_of_isValidIn hval hM f out_zs).choose
    have hspec_zs := (fun_congr_of_isValidIn hval hM f hπzs (heq.refl yc)).mp hspec
    have hπy : π y = I.quotientMk heq ⟨y, hy⟩ := hπ y hy
    change (I.funFormula f).Realize (Sum.elim (fun i ↦ (zs' i).1) (fun _ ↦ y)) default ↔
      I.quotientMk heq yc = π y
    rw [hπy, SyntacticInterpretation.quotientMk_eq_iff]
    exact ⟨fun hfz ↦ heq.symm (fun_unique_of_isValidIn hval hM f zs' hfz hspec_zs),
      fun hyceq ↦ (fun_congr_of_isValidIn hval hM f (fun i ↦ heq.refl (zs' i)) hyceq).mp hspec_zs⟩
  · let zs' : Fin m → I.InterpretedDomain M := fun i ↦ ⟨zs i, hzs i⟩
    let out_zs : Fin m → I.InterpretedDomain M := fun i ↦ Quotient.out (π (zs i))
    have hπzs : ∀ i, I.EquivRel M (out_zs i) (zs' i) := fun i ↦
      (SyntacticInterpretation.quotientMk_eq_iff I heq).mp <| by
        change Quotient.mk (I.interpretedSetoid M heq) (Quotient.out (π (zs i))) =
          I.quotientMk heq (zs' i)
        rw [Quotient.out_eq, hπ (zs i) (hzs i)]
    exact (rel_congr_of_isValidIn hval hM R hπzs).symm

private lemma realizes_validAxioms_of_interprets {I : L.SyntacticInterpretation L'}
    {M : Type w} {N : Type w'} [Nonempty N] [L.Structure M] [L'.Structure N]
    {π : M → N} (hI : I.Interprets M N π) :
    (M ⊨ (domFormulaAt I (0 : Fin 1)).ex) ∧
    (M ⊨ ((domFormulaAt I (0 : Fin 1)).imp (eqFormulaAt I 0 0)).alls) ∧
    (M ⊨ (((domFormulaAt I (0 : Fin 2) ⊓ domFormulaAt I 1) ⊓ eqFormulaAt I 0 1).imp
      (eqFormulaAt I 1 0)).alls) ∧
    (M ⊨ ((((domFormulaAt I (0 : Fin 3) ⊓ domFormulaAt I 1) ⊓ domFormulaAt I 2) ⊓
      (eqFormulaAt I 0 1 ⊓ eqFormulaAt I 1 2)).imp (eqFormulaAt I 0 2)).alls) ∧
    (∀ {m : ℕ} (f : L'.Functions m),
      (M ⊨ ((BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I i)).imp
        (domFormulaAt I (Fin.last m) ⊓
          funFormulaAt I f Fin.castSucc (Fin.last m)).ex).alls) ∧
      (M ⊨ (((BoundedFormula.iInf (fun i : Fin m ↦
            domFormulaAt I (i.castSucc.castSucc))) ⊓
          domFormulaAt I (Fin.last m).castSucc ⊓
          domFormulaAt I (Fin.last (m + 1)) ⊓
          funFormulaAt I f (fun i ↦ i.castSucc.castSucc) (Fin.last m).castSucc ⊓
          funFormulaAt I f (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))).imp
        (eqFormulaAt I (Fin.last m).castSucc (Fin.last (m + 1)))).alls) ∧
      (M ⊨ (((BoundedFormula.iInf (fun i : Fin m ↦
            domFormulaAt I (i.castAdd (m + 2)))) ⊓
          (BoundedFormula.iInf (fun i : Fin m ↦
            domFormulaAt I ((Fin.natAdd m i).castAdd 2))) ⊓
          domFormulaAt I (Fin.last (m + m)).castSucc ⊓
          domFormulaAt I (Fin.last (m + m + 1)) ⊓
          (BoundedFormula.iInf (fun i : Fin m ↦
            eqFormulaAt I (i.castAdd (m + 2)) ((Fin.natAdd m i).castAdd 2))) ⊓
          eqFormulaAt I (Fin.last (m + m)).castSucc (Fin.last (m + m + 1))).imp
        ((funFormulaAt I f (fun i ↦ i.castAdd (m + 2)) (Fin.last (m + m)).castSucc).iff
          (funFormulaAt I f (fun i ↦ (Fin.natAdd m i).castAdd 2)
            (Fin.last (m + m + 1))))).alls)) ∧
    (∀ {m : ℕ} (R : L'.Relations m),
      M ⊨ (((BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I (i.castAdd m))) ⊓
          (BoundedFormula.iInf (fun i : Fin m ↦ domFormulaAt I (Fin.natAdd m i))) ⊓
          (BoundedFormula.iInf (fun i : Fin m ↦
            eqFormulaAt I (i.castAdd m) (Fin.natAdd m i)))).imp
        ((relFormulaAt I R (fun i ↦ i.castAdd m)).iff
          (relFormulaAt I R (Fin.natAdd m)))).alls) := by
  obtain ⟨b₀⟩ := ‹Nonempty N›
  refine ⟨?_, ?_, ?_, ?_, fun {m} f ↦ ⟨?_, ?_, ?_⟩, fun {m} R ↦ ?_⟩
  · obtain ⟨a, ha, _⟩ := hI.surjOn_dom b₀
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨a, (realize_domFormulaAt I 0 _ _).mpr
      (by simpa only [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using ha)⟩
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      realize_domFormulaAt, realize_eqFormulaAt]
    exact fun xs hx ↦ (hI.eqFormula_iff hx hx).mpr rfl
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_domFormulaAt, realize_eqFormulaAt]
    exact fun xs ⟨⟨hx0, hx1⟩, heq⟩ ↦
      (hI.eqFormula_iff hx1 hx0).mpr ((hI.eqFormula_iff hx0 hx1).mp heq).symm
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_domFormulaAt, realize_eqFormulaAt]
    exact fun xs ⟨⟨⟨hx0, hx1⟩, hx2⟩, h01, h12⟩ ↦
      (hI.eqFormula_iff hx0 hx2).mpr
        (((hI.eqFormula_iff hx0 hx1).mp h01).trans ((hI.eqFormula_iff hx1 hx2).mp h12))
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_iInf, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_domFormulaAt, realize_funFormulaAt]
    intro xs hxs
    obtain ⟨y, hy, hy_eq⟩ := hI.surjOn_dom (Structure.funMap f (π ∘ xs))
    refine ⟨y, by simpa only [Fin.snoc_last] using hy, ?_⟩
    have h1 : (Fin.snoc xs y ∘ Fin.castSucc) = xs := by ext i; simp
    rw [h1, Fin.snoc_last]
    exact (hI.funFormula_iff f xs y hxs hy).mpr hy_eq.symm
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_domFormulaAt,
      realize_funFormulaAt, realize_eqFormulaAt]
    intro xs ⟨⟨⟨⟨hxs, hy1⟩, hy2⟩, hf1⟩, hf2⟩
    exact (hI.eqFormula_iff hy1 hy2).mpr
      (((hI.funFormula_iff f _ _ hxs hy1).mp hf1).symm.trans
        ((hI.funFormula_iff f _ _ hxs hy2).mp hf2))
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_domFormulaAt,
      realize_eqFormulaAt, BoundedFormula.realize_iff, realize_funFormulaAt]
    intro xs ⟨⟨⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩, heqx⟩, heqy⟩
    have hpx : (π ∘ (xs ∘ fun i : Fin m ↦ i.castAdd (m + 2))) =
        (π ∘ (xs ∘ fun i : Fin m ↦ (Fin.natAdd m i).castAdd 2)) :=
      funext fun i ↦ (hI.eqFormula_iff (hx1 i) (hx2 i)).mp (heqx i)
    have hpy : π (xs (Fin.last (m + m)).castSucc) = π (xs (Fin.last (m + m + 1))) :=
      (hI.eqFormula_iff hy1 hy2).mp heqy
    rw [hI.funFormula_iff f (xs ∘ fun i ↦ i.castAdd (m + 2)) _ hx1 hy1,
      hI.funFormula_iff f (xs ∘ fun i ↦ (Fin.natAdd m i).castAdd 2) _ hx2 hy2, hpx, hpy]
  · simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_domFormulaAt,
      realize_eqFormulaAt, BoundedFormula.realize_iff, realize_relFormulaAt]
    intro xs ⟨⟨hx1, hx2⟩, heqx⟩
    have hpx : (π ∘ (xs ∘ fun i : Fin m ↦ i.castAdd m)) = (π ∘ (xs ∘ Fin.natAdd m)) :=
      funext fun i ↦ (hI.eqFormula_iff (hx1 i) (hx2 i)).mp (heqx i)
    rw [hI.relFormula_iff R (xs ∘ fun i ↦ i.castAdd m) hx1,
      hI.relFormula_iff R (xs ∘ Fin.natAdd m) hx2, hpx]

/-- Converse of `exists_quotient_interprets_of_isValidIn`: if every nonempty model of `T`
interprets a nonempty `L'`-structure via `I`, then `IsTheoryValidInterp I T`. -/
theorem isValidIn_of_forall_interprets {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hall : ∀ (M : Theory.ModelType.{u, v, max u v} T),
      ∃ (N : Type w) (_ : Nonempty N) (_ : L'.Structure N) (π : M → N), I.Interprets M N π) :
    IsTheoryValidInterp I T := by
  have mod_of : ∀ {σ : L.Sentence},
      (∀ (M : Theory.ModelType.{u, v, max u v} T) (N : Type w) [Nonempty N] [L'.Structure N]
        (π : M → N), I.Interprets M N π → M ⊨ σ) → T ⊨ᵇ σ := fun h ↦ by
    rw [Theory.models_sentence_iff]
    intro M
    obtain ⟨N, hne, instN, π, hI⟩ := hall M
    have _ := hne
    let _ := instN
    exact h M N π hI
  exact ⟨
    mod_of fun _ N _ _ _ hI ↦ (realizes_validAxioms_of_interprets hI).1,
    mod_of fun _ N _ _ _ hI ↦ (realizes_validAxioms_of_interprets hI).2.1,
    mod_of fun _ N _ _ _ hI ↦ (realizes_validAxioms_of_interprets hI).2.2.1,
    mod_of fun _ N _ _ _ hI ↦ (realizes_validAxioms_of_interprets hI).2.2.2.1,
    fun f ↦ mod_of fun _ N _ _ _ hI ↦ ((realizes_validAxioms_of_interprets hI).2.2.2.2.1 f).1,
    fun f ↦ mod_of fun _ N _ _ _ hI ↦ ((realizes_validAxioms_of_interprets hI).2.2.2.2.1 f).2.1,
    fun f ↦ mod_of fun _ N _ _ _ hI ↦ ((realizes_validAxioms_of_interprets hI).2.2.2.2.1 f).2.2,
    fun R ↦ mod_of fun _ N _ _ _ hI ↦ (realizes_validAxioms_of_interprets hI).2.2.2.2.2 R⟩

/-- Any semantic interpretation `hI : I.Interprets M N π` into a nonempty structure `N` renders
`I` valid in `L.completeTheory M`. -/
theorem isValidIn_completeTheory_of_interprets {I : L.SyntacticInterpretation L'}
    {M : Type w} {N : Type w'} [Nonempty N] [L.Structure M] [L'.Structure N]
    {π : M → N} (hI : I.Interprets M N π) :
    IsTheoryValidInterp I (L.completeTheory M) := by
  have mod_mem : ∀ σ : L.Sentence, M ⊨ σ → L.completeTheory M ⊨ᵇ σ :=
    fun σ hσ ↦ Theory.models_sentence_of_mem (Language.mem_completeTheory.mpr hσ)
  have hax := realizes_validAxioms_of_interprets hI
  exact ⟨mod_mem _ hax.1, mod_mem _ hax.2.1, mod_mem _ hax.2.2.1, mod_mem _ hax.2.2.2.1,
    fun f ↦ mod_mem _ (hax.2.2.2.2.1 f).1, fun f ↦ mod_mem _ (hax.2.2.2.2.1 f).2.1,
    fun f ↦ mod_mem _ (hax.2.2.2.2.1 f).2.2, fun R ↦ mod_mem _ (hax.2.2.2.2.2 R)⟩

/-- Pullback of any deductively closed theory `T : L.Theory` along a valid syntactic interpretation
`I : L.SyntacticInterpretation L'` is deductively closed. -/
theorem syntacticInterp_pullbackTheory_deductiveClosed
    {I : L.SyntacticInterpretation L'} {T : L.Theory}
    (hcl : T.IsDeductivelyClosed) (hval : IsTheoryValidInterp I T) :
    (pullbackTheory I T).IsDeductivelyClosed := by
  intro σ hσ
  rw [mem_pullbackTheory]
  refine hcl (I.translateSentence σ) ?_
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨N, hneN, instN, π, hI⟩ := exists_quotient_interprets_of_isValidIn hval M M.is_model
  have _ := hneN
  let _ := instN
  have hNT : N ⊨ pullbackTheory I T := (Theory.model_iff _).mpr fun τ hτ ↦
    (I.realize_translateSentence_iff hI τ).mp (M.is_model.realize_of_mem _ hτ)
  exact (I.realize_translateSentence_iff hI σ).mpr (hσ.realize_sentence N)

/-- Pulling back `L.completeTheory M` along a semantic interpretation `I.Interprets M N π`
recovers `L'.completeTheory N`. -/
theorem pullbackTheory_completeTheory {I : L.SyntacticInterpretation L'}
    {M : Type w} {N : Type w'} [L.Structure M] [L'.Structure N] {π : M → N}
    (hI : I.Interprets M N π) :
    pullbackTheory I (L.completeTheory M) = L'.completeTheory N :=
  (SyntacticInterpretation.Interprets.completeTheory_eq_preimage hI).symm

/-- Composition law for pullback theories under valid composable syntactic interpretations and a
deductively closed ambient theory `T`. -/
theorem pullbackTheory_comp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} {I₂ : L₂.SyntacticInterpretation L₃}
    {I₁ : L₁.SyntacticInterpretation L₂} {T : L₁.Theory}
    (hcl : T.IsDeductivelyClosed)
    (hval₁ : IsTheoryValidInterp I₁ T)
    (hval₂ : IsTheoryValidInterp I₂ (pullbackTheory I₁ T)) :
    pullbackTheory (I₂.comp I₁) T = pullbackTheory I₂ (pullbackTheory I₁ T) := by
  ext σ
  simp only [mem_pullbackTheory]
  rw [← hcl.models_iff_mem ((I₂.comp I₁).translateSentence σ),
    ← hcl.models_iff_mem (I₁.translateSentence (I₂.translateSentence σ)),
    Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine forall_congr' fun M ↦ ?_
  obtain ⟨N₁, hneN₁, instN₁, π₁, hI₁⟩ := exists_quotient_interprets_of_isValidIn hval₁ M M.is_model
  have _ := hneN₁
  let _ := instN₁
  have hN₁T : N₁ ⊨ pullbackTheory I₁ T := (Theory.model_iff _).mpr fun τ hτ ↦
    (I₁.realize_translateSentence_iff hI₁ τ).mp (M.is_model.realize_of_mem _ hτ)
  obtain ⟨N₂, hneN₂, instN₂, π₂, hI₂⟩ :=
    exists_quotient_interprets_of_isValidIn hval₂ N₁ hN₁T
  have _ := hneN₂
  let _ := instN₂
  exact Iff.of_eq (propext (I₂.realize_comp_translateSentence_iff I₁ hI₂ hI₁ σ))

/-- Pulling back `T.foMorleyTheory` along `fullMorleyForwardInterp L` recovers `T` whenever `T` is
deductively closed. -/
theorem pullbackTheory_foMorleyTheory {T : L.Theory} (hcl : T.IsDeductivelyClosed) :
    pullbackTheory (fullMorleyForwardInterp L) T.foMorleyTheory = T := by
  ext σ
  rw [mem_pullbackTheory, Theory.mem_foMorleyTheory, ← hcl.models_iff_mem σ,
    Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine forall_congr' fun M ↦ ?_
  let _ : (fullMorleyize L).Structure M := foMorleyStructure L M
  rw [← Sentence.realize_foMorleyUnfold,
    (fullMorleyForwardInterp L).realize_translateSentence_iff
      (fullMorleyForwardInterp_interprets L M) σ]

end PullbackTheoryAndDeductiveClosure

/-! ### 6. Non-Degenerate Witnesses -/

section NonDegenerateWitnesses

attribute [local instance] _root_.FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] Language.orderStructure

/-- Positive non-vacuity witness on `(ZMod 9, ZMod 3)` over `Language.ring`: lifts
`mulNatRingInterp 3` to a quantifier-free interpretation over `fullMorleyize Language.ring` with
non-injective projection and shows `pullbackTheory` of `completeTheory (ZMod 9)` is deductively
closed and equals `completeTheory (ZMod 3)`. -/
theorem witness_zmod_fullMorleyQF_pullback_deductiveClosed :
    let I := SyntacticInterpretation.mulNatRingInterp 3
    let Iq := syntacticInterpToFullMorleyQF I
    Iq.IsQF ∧
      @SyntacticInterpretation.Interprets (fullMorleyize Language.ring) Language.ring Iq
        (ZMod 9) (foMorleyStructure Language.ring (ZMod 9)) (ZMod 3) _
        (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)) ∧
      (pullbackTheory I (Language.ring.completeTheory (ZMod 9))).IsDeductivelyClosed ∧
      pullbackTheory I (Language.ring.completeTheory (ZMod 9)) =
        Language.ring.completeTheory (ZMod 3) := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have : Fact (1 < 3) := ⟨by decide⟩
  let I := SyntacticInterpretation.mulNatRingInterp 3
  have hI := SyntacticInterpretation.interprets_mulNatRingInterp_zmod_nine_three
  have hval := isValidIn_completeTheory_of_interprets hI
  refine ⟨syntacticInterpToFullMorleyQF_isQF I,
    (syntacticInterpToFullMorleyQF_interprets_iff I _).mpr hI,
    syntacticInterp_pullbackTheory_deductiveClosed
      (Theory.completeTheory_isDeductivelyClosed (ZMod 9)) hval,
    pullbackTheory_completeTheory hI⟩

/-- Positive and negative witness for `foMorleyEquiv_preserves_elemEquiv_simp` on `(ℕ, ≤)` and
`(Fin 2, ≤)` over `Language.order`. -/
theorem witness_order_foMorley_elemEquiv_separation :
    (@Language.ElementarilyEquivalent (fullMorleyize Language.order) ℕ ℕ
      (foMorleyStructure Language.order ℕ) (foMorleyStructure Language.order ℕ)) ∧
    ¬ (@Language.ElementarilyEquivalent (fullMorleyize Language.order) (Fin 2) ℕ
      (foMorleyStructure Language.order (Fin 2)) (foMorleyStructure Language.order ℕ)) := by
  refine ⟨(foMorleyEquiv_preserves_elemEquiv_simp Language.order ℕ ℕ).mpr rfl, ?_⟩
  rw [foMorleyEquiv_preserves_elemEquiv_simp]
  intro hEE
  exact not_infinite_iff_finite.mpr (inferInstance : Finite (Fin 2)) hEE.symm.infinite

/-- Sharpness counterexample showing that `IsTheoryValidInterp` cannot be dropped from
`syntacticInterp_pullbackTheory_deductiveClosed`: `completeTheory ℕ` is deductively closed, yet
its pullback along an empty-domain syntactic interpretation fails to be deductively closed. -/
theorem witness_not_isDeductivelyClosed_pullbackTheory_bot :
    let I_bot : Language.order.SyntacticInterpretation Language.order :=
      ⟨⊥, ⊥, fun f ↦ Empty.elim f, fun _ ↦ ⊥⟩
    let T := Language.order.completeTheory ℕ
    T.IsDeductivelyClosed ∧ ¬ (pullbackTheory I_bot T).IsDeductivelyClosed := by
  intro I_bot T
  refine ⟨Theory.completeTheory_isDeductivelyClosed ℕ, fun hcl ↦ ?_⟩
  let σ_all : Language.order.Sentence := (⊥ : Language.order.BoundedFormula Empty 1).all
  have hmem_all : σ_all ∈ pullbackTheory I_bot T := by
    rw [mem_pullbackTheory, Language.mem_completeTheory,
      SyntacticInterpretation.translateSentence_def, SyntacticInterpretation.translateFormula_all,
      Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
    intro _
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_relabelVars]
    exact False.elim
  have hentails_bot : pullbackTheory I_bot T ⊨ᵇ (⊥ : Language.order.Sentence) := by
    rw [Theory.models_sentence_iff]
    intro N
    have hN := N.is_model.realize_of_mem σ_all hmem_all
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hN
    exact hN (Classical.arbitrary N)
  have hbot_mem := hcl ⊥ hentails_bot
  rw [mem_pullbackTheory, SyntacticInterpretation.translateSentence_bot,
    Language.mem_completeTheory] at hbot_mem
  exact hbot_mem

end NonDegenerateWitnesses

end ModelTheory.InterpMorleyMSInterop
