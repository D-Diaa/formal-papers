module

public import PaperLib.Logic.TeamSemantics.FirstOrder
public import PaperLib.ModelTheory.Semantics.Locality

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.FinCases

/-!
# Hodges–Väänänen Dependence Logic, Flatness, Locality, and Armstrong's Axioms

This module formalizes core structural metatheory of Hodges–Väänänen dependence logic and
conditional independence logic over arbitrary variable carriers `V`, structure domains `M`, and
first-order signatures `L`, together with Armstrong's soundness and completeness theorem for
functional dependencies over teams. All results are proved under standard Lean axioms.

## Main declarations

- **Team atoms and logics**: `Logic.KripkeTemporalTeam.DependenceAtom`,
  `Logic.KripkeTemporalTeam.DependenceAtom.Satisfies`,
  `Logic.KripkeTemporalTeam.condIndep_nil_iff_modelsIndep`,
  `Logic.KripkeTemporalTeam.DependenceFormula`,
  `Logic.KripkeTemporalTeam.DependenceFormula.Satisfies`,
  `Logic.KripkeTemporalTeam.DependenceFormula.toTeamFormula`,
  `Logic.KripkeTemporalTeam.DependenceFormula.satisfies_iff_teamModels`,
  `Logic.KripkeTemporalTeam.IndependenceFormula`,
  `Logic.KripkeTemporalTeam.IndependenceFormula.Satisfies`.
- **Free variables, locality, empty-team property, and downward closure**:
  `Logic.KripkeTemporalTeam.TeamAgreeOn`,
  `Logic.KripkeTemporalTeam.DependenceFormula.freeVars`,
  `Logic.KripkeTemporalTeam.IndependenceFormula.freeVars`,
  `Logic.KripkeTemporalTeam.dependenceLogic_emptyTeam_property`,
  `Logic.KripkeTemporalTeam.dependenceLogic_downwardClosure_locality`,
  `Logic.KripkeTemporalTeam.condIndep_locality_and_emptyTeam`,
  `Logic.KripkeTemporalTeam.condIndep_not_downwardClosed`.
- **Flatness characterization of first-order formulas**:
  `Logic.KripkeTemporalTeam.DependenceFormula.IsFirstOrder`,
  `Logic.KripkeTemporalTeam.DependenceFormula.IsFirstOrder.flatness_iff`,
  `Logic.KripkeTemporalTeam.foFormula_flatness_iff`,
  `Logic.KripkeTemporalTeam.dep_not_flat`,
  `Logic.KripkeTemporalTeam.const_not_flat`.
- **Armstrong's axioms soundness and completeness**:
  `Logic.KripkeTemporalTeam.FunctionalDep`,
  `Logic.KripkeTemporalTeam.FunctionalDep.Satisfies`,
  `Logic.KripkeTemporalTeam.FDImplication`,
  `Logic.KripkeTemporalTeam.ArmstrongDerives`,
  `Logic.KripkeTemporalTeam.attrClosure`,
  `Logic.KripkeTemporalTeam.armstrongAxioms_functionalDependence_complete`,
  `Logic.KripkeTemporalTeam.finAttrClosure`,
  `Logic.KripkeTemporalTeam.mem_finAttrClosure_iff_armstrongDerives`.
-/

public section

universe u v w₁ w₂

namespace Logic.KripkeTemporalTeam

/-! ### Section 1: Dependence, Constancy, and Conditional Independence Atoms -/

/-- Atomic team-semantic constraints over a variable type `V`: functional dependence `=(xs; y)`,
constancy `=(y)`, and conditional independence `x ⊥_z y`. -/
inductive DependenceAtom (V : Type u) : Type u where
  /-- Functional dependence atom `=(xs; y)`. -/
  | dep (xs : List V) (y : V) : DependenceAtom V
  /-- Constancy atom `=(y)`. -/
  | const (y : V) : DependenceAtom V
  /-- Conditional independence atom `x ⊥_z y`. -/
  | condIndep (x z y : List V) : DependenceAtom V

namespace DependenceAtom

variable {V : Type u} {M : Type v}

/-- Team satisfaction of a `DependenceAtom` over a team `X : FirstOrder.Team V M`. -/
@[expose] def Satisfies : DependenceAtom V → FirstOrder.Team V M → Prop
  | .dep xs y, X =>
      ∀ s ∈ X, ∀ s' ∈ X,
        FirstOrder.evalTuple s xs = FirstOrder.evalTuple s' xs → s y = s' y
  | .const y, X => ∀ s ∈ X, ∀ s' ∈ X, s y = s' y
  | .condIndep x z y, X =>
      ∀ s ∈ X, ∀ s' ∈ X,
        FirstOrder.evalTuple s z = FirstOrder.evalTuple s' z →
        ∃ s'' ∈ X,
          FirstOrder.evalTuple s'' z = FirstOrder.evalTuple s z ∧
          FirstOrder.evalTuple s'' x = FirstOrder.evalTuple s x ∧
          FirstOrder.evalTuple s'' y = FirstOrder.evalTuple s' y

/-- Unfolding characterization of `DependenceAtom.Satisfies` for `.dep`. -/
@[simp] theorem satisfies_dep (xs : List V) (y : V) (X : FirstOrder.Team V M) :
    (DependenceAtom.dep xs y).Satisfies X ↔
      ∀ s ∈ X, ∀ s' ∈ X,
        FirstOrder.evalTuple s xs = FirstOrder.evalTuple s' xs → s y = s' y := Iff.rfl

/-- Unfolding characterization of `DependenceAtom.Satisfies` for `.const`. -/
@[simp] theorem satisfies_const (y : V) (X : FirstOrder.Team V M) :
    (DependenceAtom.const y).Satisfies X ↔ ∀ s ∈ X, ∀ s' ∈ X, s y = s' y := Iff.rfl

/-- Unfolding characterization of `DependenceAtom.Satisfies` for `.condIndep`. -/
@[simp] theorem satisfies_condIndep (x z y : List V) (X : FirstOrder.Team V M) :
    (DependenceAtom.condIndep x z y).Satisfies X ↔
      ∀ s ∈ X, ∀ s' ∈ X,
        FirstOrder.evalTuple s z = FirstOrder.evalTuple s' z →
        ∃ s'' ∈ X,
          FirstOrder.evalTuple s'' z = FirstOrder.evalTuple s z ∧
          FirstOrder.evalTuple s'' x = FirstOrder.evalTuple s x ∧
          FirstOrder.evalTuple s'' y = FirstOrder.evalTuple s' y := Iff.rfl

/-- Free variables occurring in a `DependenceAtom`. -/
@[expose] def freeVars : DependenceAtom V → Set V
  | .dep xs y => {v | v ∈ xs} ∪ {y}
  | .const y => {y}
  | .condIndep x z y => {v | v ∈ x} ∪ {v | v ∈ z} ∪ {v | v ∈ y}

/-- Free variables of `.dep xs y`. -/
@[simp] theorem freeVars_dep (xs : List V) (y : V) :
    (DependenceAtom.dep xs y).freeVars = {v | v ∈ xs} ∪ {y} := rfl

/-- Free variables of `.const y`. -/
@[simp] theorem freeVars_const (y : V) :
    (DependenceAtom.const y).freeVars = {y} := rfl

/-- Free variables of `.condIndep x z y`. -/
@[simp] theorem freeVars_condIndep (x z y : List V) :
    (DependenceAtom.condIndep x z y).freeVars = {v | v ∈ x} ∪ {v | v ∈ z} ∪ {v | v ∈ y} := rfl

/-- Bridge between `.dep xs y` and `FirstOrder.Team.ModelsDep X xs [y]`. -/
theorem satisfies_dep_iff_modelsDep (xs : List V) (y : V) (X : FirstOrder.Team V M) :
    (DependenceAtom.dep xs y).Satisfies X ↔ X.ModelsDep xs [y] :=
  ⟨fun h s hs s' hs' hEq ↦ congrArg (fun a ↦ [a]) (h s hs s' hs' hEq),
   fun h s hs s' hs' hEq ↦ (List.cons.inj (h s hs s' hs' hEq)).1⟩

/-- Bridge between `.const y` and `FirstOrder.Team.ModelsDep X [] [y]`. -/
theorem satisfies_const_iff_modelsDep (y : V) (X : FirstOrder.Team V M) :
    (DependenceAtom.const y).Satisfies X ↔ X.ModelsDep [] [y] :=
  ⟨fun h s hs s' hs' _ ↦ congrArg (fun a ↦ [a]) (h s hs s' hs'),
   fun h s hs s' hs' ↦ (List.cons.inj (h s hs s' hs' rfl)).1⟩

/-- Constancy `=(y)` coincides with nullary functional dependence `=([]; y)`. -/
theorem satisfies_const_iff_dep_nil (y : V) (X : FirstOrder.Team V M) :
    (DependenceAtom.const y).Satisfies X ↔ (DependenceAtom.dep [] y).Satisfies X := by simp

/-- Every `DependenceAtom` holds on the empty team. -/
theorem satisfies_empty (a : DependenceAtom V) : a.Satisfies (∅ : FirstOrder.Team V M) := by
  cases a <;> intro s hs <;> exact False.elim hs

/-- Functional dependence atoms are downward closed under team inclusion. -/
theorem satisfies_dep_anti {xs : List V} {y : V} {X Y : FirstOrder.Team V M}
    (hYX : Y ⊆ X) (h : (DependenceAtom.dep xs y).Satisfies X) :
    (DependenceAtom.dep xs y).Satisfies Y :=
  fun s hs s' hs' hEq ↦ h s (hYX hs) s' (hYX hs') hEq

/-- Constancy atoms are downward closed under team inclusion. -/
theorem satisfies_const_anti {y : V} {X Y : FirstOrder.Team V M}
    (hYX : Y ⊆ X) (h : (DependenceAtom.const y).Satisfies X) :
    (DependenceAtom.const y).Satisfies Y :=
  fun s hs s' hs' ↦ h s (hYX hs) s' (hYX hs')

end DependenceAtom

/-- Unconditional independence `x ⊥_[] y` coincides with `FirstOrder.Team.ModelsIndep X x y`. -/
theorem condIndep_nil_iff_modelsIndep {V : Type u} {M : Type v}
    (x y : List V) (X : FirstOrder.Team V M) :
    (DependenceAtom.condIndep x [] y).Satisfies X ↔ X.ModelsIndep x y := by
  constructor
  · intro h s hs s' hs'
    rcases h s hs s' hs' rfl with ⟨s'', hs'', _, hx, hy⟩
    exact ⟨s'', hs'', hx, hy⟩
  · intro h s hs s' hs' _
    rcases h s hs s' hs' with ⟨s'', hs'', hx, hy⟩
    exact ⟨s'', hs'', rfl, hx, hy⟩

/-! ### Section 2: Hodges–Väänänen Dependence Logic and Independence Logic -/

/-- Syntax of Hodges–Väänänen dependence logic over a first-order language `L` and variable
type `V`. -/
inductive DependenceFormula (L : FirstOrder.Language.{w₁, w₂}) (V : Type u) :
    Type max w₁ w₂ u where
  /-- Classical first-order formula evaluated flatly across a team. -/
  | fo (φ : L.Formula V) : DependenceFormula L V
  /-- Dependence atom `=(xs; y)`. -/
  | dep (xs : List V) (y : V) : DependenceFormula L V
  /-- Constancy atom `=(y)`. -/
  | const (y : V) : DependenceFormula L V
  /-- Team falsum `⊥` (satisfied only by the empty team). -/
  | bot : DependenceFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DependenceFormula L V) : DependenceFormula L V
  /-- Tensor (split) disjunction `φ ∨ ψ`. -/
  | tensor (φ ψ : DependenceFormula L V) : DependenceFormula L V
  /-- Lax existential quantification `∃ v φ`. -/
  | ex (v : V) (φ : DependenceFormula L V) : DependenceFormula L V
  /-- Universal quantification `∀ v φ`. -/
  | all (v : V) (φ : DependenceFormula L V) : DependenceFormula L V

/-- Syntax of dependence–independence logic extending `DependenceFormula` with conditional
independence atoms `x ⊥_z y`. -/
inductive IndependenceFormula (L : FirstOrder.Language.{w₁, w₂}) (V : Type u) :
    Type max w₁ w₂ u where
  /-- Classical first-order formula evaluated flatly across a team. -/
  | fo (φ : L.Formula V) : IndependenceFormula L V
  /-- Dependence atom `=(xs; y)`. -/
  | dep (xs : List V) (y : V) : IndependenceFormula L V
  /-- Constancy atom `=(y)`. -/
  | const (y : V) : IndependenceFormula L V
  /-- Conditional independence atom `x ⊥_z y`. -/
  | condIndep (x z y : List V) : IndependenceFormula L V
  /-- Team falsum `⊥` (satisfied only by the empty team). -/
  | bot : IndependenceFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : IndependenceFormula L V) : IndependenceFormula L V
  /-- Tensor (split) disjunction `φ ∨ ψ`. -/
  | tensor (φ ψ : IndependenceFormula L V) : IndependenceFormula L V
  /-- Lax existential quantification `∃ v φ`. -/
  | ex (v : V) (φ : IndependenceFormula L V) : IndependenceFormula L V
  /-- Universal quantification `∀ v φ`. -/
  | all (v : V) (φ : IndependenceFormula L V) : IndependenceFormula L V

namespace DependenceFormula

variable {L : FirstOrder.Language.{w₁, w₂}} {V : Type u} {M : Type v} [L.Structure M]

/-- Hodges–Väänänen team satisfaction `M ⊨_X φ` for dependence logic formulas. -/
@[expose] def Satisfies : DependenceFormula L V → FirstOrder.Team V M → Prop
  | .fo φ, X => ∀ s ∈ X, φ.Realize s
  | .dep xs y, X => (DependenceAtom.dep xs y).Satisfies X
  | .const y, X => (DependenceAtom.const y).Satisfies X
  | .bot, X => X = ∅
  | .and φ ψ, X => φ.Satisfies X ∧ ψ.Satisfies X
  | .tensor φ ψ, X =>
      ∃ X₁ X₂ : FirstOrder.Team V M, X₁ ∪ X₂ = X ∧ φ.Satisfies X₁ ∧ ψ.Satisfies X₂
  | .ex v φ, X =>
      ∃ F : FirstOrder.Assignment V M → Set M, (∀ s ∈ X, (F s).Nonempty) ∧
        φ.Satisfies
          { t : FirstOrder.Assignment V M |
              ∃ s ∈ X, ∃ a ∈ F s, t v = a ∧ ∀ w, w ≠ v → t w = s w }
  | .all v φ, X =>
      φ.Satisfies
        { t : FirstOrder.Assignment V M |
            ∃ s ∈ X, ∃ a : M, t v = a ∧ ∀ w, w ≠ v → t w = s w }

/-- Unfolding lemma for `.fo` satisfaction. -/
@[simp] theorem satisfies_fo (φ : L.Formula V) (X : FirstOrder.Team V M) :
    (DependenceFormula.fo φ).Satisfies X ↔ ∀ s ∈ X, φ.Realize s := Iff.rfl

/-- Unfolding lemma for `.dep` satisfaction. -/
@[simp] theorem satisfies_dep (xs : List V) (y : V) (X : FirstOrder.Team V M) :
    (DependenceFormula.dep (L := L) xs y).Satisfies X ↔
      (DependenceAtom.dep xs y).Satisfies X := Iff.rfl

/-- Unfolding lemma for `.const` satisfaction. -/
@[simp] theorem satisfies_const (y : V) (X : FirstOrder.Team V M) :
    (DependenceFormula.const (L := L) y).Satisfies X ↔
      (DependenceAtom.const y).Satisfies X := Iff.rfl

/-- Unfolding lemma for `.bot` satisfaction. -/
@[simp] theorem satisfies_bot (X : FirstOrder.Team V M) :
    (DependenceFormula.bot : DependenceFormula L V).Satisfies X ↔ X = ∅ := Iff.rfl

/-- Unfolding lemma for `.and` satisfaction. -/
@[simp] theorem satisfies_and (φ ψ : DependenceFormula L V) (X : FirstOrder.Team V M) :
    (DependenceFormula.and φ ψ).Satisfies X ↔ φ.Satisfies X ∧ ψ.Satisfies X := Iff.rfl

/-- Unfolding lemma for `.tensor` satisfaction. -/
@[simp] theorem satisfies_tensor (φ ψ : DependenceFormula L V) (X : FirstOrder.Team V M) :
    (DependenceFormula.tensor φ ψ).Satisfies X ↔
      ∃ X₁ X₂ : FirstOrder.Team V M, X₁ ∪ X₂ = X ∧ φ.Satisfies X₁ ∧ ψ.Satisfies X₂ := Iff.rfl

/-- Unfolding lemma for `.ex` satisfaction. -/
@[simp] theorem satisfies_ex (v : V) (φ : DependenceFormula L V) (X : FirstOrder.Team V M) :
    (DependenceFormula.ex v φ).Satisfies X ↔
      ∃ F : FirstOrder.Assignment V M → Set M, (∀ s ∈ X, (F s).Nonempty) ∧
        φ.Satisfies
          { t : FirstOrder.Assignment V M |
              ∃ s ∈ X, ∃ a ∈ F s, t v = a ∧ ∀ w, w ≠ v → t w = s w } := Iff.rfl

/-- Unfolding lemma for `.all` satisfaction. -/
@[simp] theorem satisfies_all (v : V) (φ : DependenceFormula L V) (X : FirstOrder.Team V M) :
    (DependenceFormula.all v φ).Satisfies X ↔
      φ.Satisfies
        { t : FirstOrder.Assignment V M |
            ∃ s ∈ X, ∃ a : M, t v = a ∧ ∀ w, w ≠ v → t w = s w } := Iff.rfl

/-- Faithful translation from `DependenceFormula` into `FirstOrder.Language.TeamFormula`. -/
@[expose] def toTeamFormula : DependenceFormula L V → L.TeamFormula V
  | .fo φ => .fo φ
  | .dep xs y => .dep xs [y]
  | .const y => .dep [] [y]
  | .bot => .bot
  | .and φ ψ => .and φ.toTeamFormula ψ.toTeamFormula
  | .tensor φ ψ => .tensor φ.toTeamFormula ψ.toTeamFormula
  | .ex v φ => .ex v φ.toTeamFormula
  | .all v φ => .all v φ.toTeamFormula

/-- The embedding `toTeamFormula` preserves team satisfaction identically. -/
theorem satisfies_iff_teamModels (φ : DependenceFormula L V) (X : FirstOrder.Team V M) :
    φ.Satisfies X ↔ FirstOrder.Language.TeamFormula.TeamModels X φ.toTeamFormula := by
  induction φ generalizing X with
  | fo _ | bot => rfl
  | dep xs y =>
    simpa only [satisfies_dep, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_dep]
      using DependenceAtom.satisfies_dep_iff_modelsDep xs y X
  | const y =>
    simpa only [satisfies_const, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_dep]
      using DependenceAtom.satisfies_const_iff_modelsDep y X
  | and _ _ ih₁ ih₂ =>
    simp only [satisfies_and, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_and,
      ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ =>
    simp only [satisfies_tensor, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_tensor]
    exact exists_congr fun X₁ ↦ exists_congr fun X₂ ↦
      and_congr_right fun _ ↦ and_congr (ih₁ X₁) (ih₂ X₂)
  | ex _ _ ih =>
    simp only [satisfies_ex, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_ex]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ih _
  | all _ _ ih =>
    simp only [satisfies_all, toTeamFormula, FirstOrder.Language.TeamFormula.teamModels_all]
    exact ih _

/-- Free-variable set of a `DependenceFormula`, built from `Formula.freeVarSet`. -/
@[expose] def freeVars : DependenceFormula L V → Set V
  | .fo φ => φ.freeVarSet
  | .dep xs y => (DependenceAtom.dep xs y).freeVars
  | .const y => (DependenceAtom.const y).freeVars
  | .bot => ∅
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .tensor φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex v φ => φ.freeVars \ {v}
  | .all v φ => φ.freeVars \ {v}

/-- Free variables of `.fo φ`. -/
@[simp] theorem freeVars_fo (φ : L.Formula V) :
    (DependenceFormula.fo φ).freeVars = φ.freeVarSet := rfl

/-- Free variables of `.dep xs y`. -/
@[simp] theorem freeVars_dep (xs : List V) (y : V) :
    (DependenceFormula.dep (L := L) xs y).freeVars = {v | v ∈ xs} ∪ {y} := rfl

/-- Free variables of `.const y`. -/
@[simp] theorem freeVars_const (y : V) :
    (DependenceFormula.const (L := L) y).freeVars = {y} := rfl

/-- Free variables of `.bot`. -/
@[simp] theorem freeVars_bot :
    (DependenceFormula.bot : DependenceFormula L V).freeVars = ∅ := rfl

/-- Free variables of `.and φ ψ`. -/
@[simp] theorem freeVars_and (φ ψ : DependenceFormula L V) :
    (DependenceFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl

/-- Free variables of `.tensor φ ψ`. -/
@[simp] theorem freeVars_tensor (φ ψ : DependenceFormula L V) :
    (DependenceFormula.tensor φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl

/-- Free variables of `.ex v φ`. -/
@[simp] theorem freeVars_ex (v : V) (φ : DependenceFormula L V) :
    (DependenceFormula.ex v φ).freeVars = φ.freeVars \ {v} := rfl

/-- Free variables of `.all v φ`. -/
@[simp] theorem freeVars_all (v : V) (φ : DependenceFormula L V) :
    (DependenceFormula.all v φ).freeVars = φ.freeVars \ {v} := rfl

/-- Canonical inclusion of `DependenceFormula` into `IndependenceFormula`. -/
@[expose] def toIndependenceFormula : DependenceFormula L V → IndependenceFormula L V
  | .fo φ => .fo φ
  | .dep xs y => .dep xs y
  | .const y => .const y
  | .bot => .bot
  | .and φ ψ => .and φ.toIndependenceFormula ψ.toIndependenceFormula
  | .tensor φ ψ => .tensor φ.toIndependenceFormula ψ.toIndependenceFormula
  | .ex v φ => .ex v φ.toIndependenceFormula
  | .all v φ => .all v φ.toIndependenceFormula

end DependenceFormula

namespace IndependenceFormula

variable {L : FirstOrder.Language.{w₁, w₂}} {V : Type u} {M : Type v} [L.Structure M]

/-- Team satisfaction for dependence–independence logic formulas. -/
@[expose] def Satisfies : IndependenceFormula L V → FirstOrder.Team V M → Prop
  | .fo φ, X => ∀ s ∈ X, φ.Realize s
  | .dep xs y, X => (DependenceAtom.dep xs y).Satisfies X
  | .const y, X => (DependenceAtom.const y).Satisfies X
  | .condIndep x z y, X => (DependenceAtom.condIndep x z y).Satisfies X
  | .bot, X => X = ∅
  | .and φ ψ, X => φ.Satisfies X ∧ ψ.Satisfies X
  | .tensor φ ψ, X =>
      ∃ X₁ X₂ : FirstOrder.Team V M, X₁ ∪ X₂ = X ∧ φ.Satisfies X₁ ∧ ψ.Satisfies X₂
  | .ex v φ, X =>
      ∃ F : FirstOrder.Assignment V M → Set M, (∀ s ∈ X, (F s).Nonempty) ∧
        φ.Satisfies
          { t : FirstOrder.Assignment V M |
              ∃ s ∈ X, ∃ a ∈ F s, t v = a ∧ ∀ w, w ≠ v → t w = s w }
  | .all v φ, X =>
      φ.Satisfies
        { t : FirstOrder.Assignment V M |
            ∃ s ∈ X, ∃ a : M, t v = a ∧ ∀ w, w ≠ v → t w = s w }

/-- Unfolding lemma for `.condIndep` satisfaction in `IndependenceFormula`. -/
@[simp] theorem satisfies_condIndep (x z y : List V) (X : FirstOrder.Team V M) :
    (IndependenceFormula.condIndep (L := L) x z y).Satisfies X ↔
      (DependenceAtom.condIndep x z y).Satisfies X := Iff.rfl

/-- Free-variable set of an `IndependenceFormula`. -/
@[expose] def freeVars : IndependenceFormula L V → Set V
  | .fo φ => φ.freeVarSet
  | .dep xs y => (DependenceAtom.dep xs y).freeVars
  | .const y => (DependenceAtom.const y).freeVars
  | .condIndep x z y => (DependenceAtom.condIndep x z y).freeVars
  | .bot => ∅
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .tensor φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex v φ => φ.freeVars \ {v}
  | .all v φ => φ.freeVars \ {v}

/-- Free variables of `.condIndep x z y` in `IndependenceFormula`. -/
@[simp] theorem freeVars_condIndep (x z y : List V) :
    (IndependenceFormula.condIndep (L := L) x z y).freeVars =
      {v | v ∈ x} ∪ {v | v ∈ z} ∪ {v | v ∈ y} := rfl

end IndependenceFormula

namespace DependenceFormula

variable {L : FirstOrder.Language.{w₁, w₂}} {V : Type u} {M : Type v} [L.Structure M]

/-- The inclusion `toIndependenceFormula` preserves free-variable sets. -/
@[simp] theorem freeVars_toIndependenceFormula (φ : DependenceFormula L V) :
    φ.toIndependenceFormula.freeVars = φ.freeVars := by
  induction φ with
  | fo _ | dep _ _ | const _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [toIndependenceFormula, IndependenceFormula.freeVars, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp [toIndependenceFormula, IndependenceFormula.freeVars, ih₁, ih₂]
  | ex _ _ ih => simp [toIndependenceFormula, IndependenceFormula.freeVars, ih]
  | all _ _ ih => simp [toIndependenceFormula, IndependenceFormula.freeVars, ih]

/-- The inclusion `toIndependenceFormula` preserves team satisfaction. -/
@[simp] theorem satisfies_toIndependenceFormula_iff (φ : DependenceFormula L V)
    (X : FirstOrder.Team V M) :
    φ.toIndependenceFormula.Satisfies X ↔ φ.Satisfies X := by
  induction φ generalizing X with
  | fo _ | dep _ _ | const _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [toIndependenceFormula, IndependenceFormula.Satisfies, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ =>
    simp only [toIndependenceFormula, IndependenceFormula.Satisfies, satisfies_tensor]
    exact exists_congr fun X₁ ↦ exists_congr fun X₂ ↦
      and_congr_right fun _ ↦ and_congr (ih₁ X₁) (ih₂ X₂)
  | ex _ _ ih =>
    simp only [toIndependenceFormula, IndependenceFormula.Satisfies, satisfies_ex]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ih _
  | all _ _ ih =>
    simp only [toIndependenceFormula, IndependenceFormula.Satisfies, satisfies_all]
    exact ih _

end DependenceFormula

/-! ### Section 3: Team Agreement, Empty-Team Property, Locality, and Downward Closure -/

section StructuralProperties

variable {L : FirstOrder.Language.{w₁, w₂}} {V : Type u} {M : Type v}

/-- Two teams `X` and `Y` agree on a variable set `S : Set V` when every assignment in `X`
matches some assignment in `Y` on `S`, and vice versa. -/
@[expose] def TeamAgreeOn (S : Set V) (X Y : FirstOrder.Team V M) : Prop :=
  (∀ s ∈ X, ∃ t ∈ Y, Set.EqOn s t S) ∧ (∀ t ∈ Y, ∃ s ∈ X, Set.EqOn t s S)

/-- Unfolding equivalence for `TeamAgreeOn`. -/
theorem teamAgreeOn_iff (S : Set V) (X Y : FirstOrder.Team V M) :
    TeamAgreeOn S X Y ↔
      (∀ s ∈ X, ∃ t ∈ Y, Set.EqOn s t S) ∧ (∀ t ∈ Y, ∃ s ∈ X, Set.EqOn t s S) := Iff.rfl

/-- Reflexivity of `TeamAgreeOn`. -/
theorem TeamAgreeOn.refl (S : Set V) (X : FirstOrder.Team V M) : TeamAgreeOn S X X :=
  ⟨fun s hs ↦ ⟨s, hs, Set.eqOn_refl s S⟩, fun t ht ↦ ⟨t, ht, Set.eqOn_refl t S⟩⟩

/-- Symmetry of `TeamAgreeOn`. -/
theorem TeamAgreeOn.symm {S : Set V} {X Y : FirstOrder.Team V M} (h : TeamAgreeOn S X Y) :
    TeamAgreeOn S Y X := ⟨h.2, h.1⟩

/-- Transitivity of `TeamAgreeOn`. -/
theorem TeamAgreeOn.trans {S : Set V} {X Y Z : FirstOrder.Team V M}
    (hXY : TeamAgreeOn S X Y) (hYZ : TeamAgreeOn S Y Z) : TeamAgreeOn S X Z := by
  refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hXY.1 s hs with ⟨t, ht, hst⟩
    rcases hYZ.1 t ht with ⟨u, hu, htu⟩
    exact ⟨u, hu, hst.trans htu⟩
  · rcases hYZ.2 u hu with ⟨t, ht, hut⟩
    rcases hXY.2 t ht with ⟨s, hs, hts⟩
    exact ⟨s, hs, hut.trans hts⟩

/-- Monotonicity of `TeamAgreeOn` under shrinking the variable set `S`. -/
theorem TeamAgreeOn.mono {S S' : Set V} {X Y : FirstOrder.Team V M}
    (hsub : S' ⊆ S) (h : TeamAgreeOn S X Y) : TeamAgreeOn S' X Y :=
  ⟨fun s hs ↦ let ⟨t, ht, hst⟩ := h.1 s hs; ⟨t, ht, hst.mono hsub⟩,
   fun t ht ↦ let ⟨s, hs, hts⟩ := h.2 t ht; ⟨s, hs, hts.mono hsub⟩⟩

/-- Two teams agreeing on any set `S` are simultaneously empty or simultaneously nonempty. -/
theorem TeamAgreeOn.eq_empty_iff {S : Set V} {X Y : FirstOrder.Team V M}
    (h : TeamAgreeOn S X Y) : X = ∅ ↔ Y = ∅ := by
  constructor
  · intro hX; apply Set.eq_empty_of_forall_notMem; intro t ht
    rcases h.2 t ht with ⟨s, hs, _⟩; rw [hX] at hs; exact hs
  · intro hY; apply Set.eq_empty_of_forall_notMem; intro s hs
    rcases h.1 s hs with ⟨t, ht, _⟩; rw [hY] at ht; exact ht

private lemma evalTuple_eq_of_eqOn {s t : FirstOrder.Assignment V M} {xs : List V} {S : Set V}
    (hsub : {v | v ∈ xs} ⊆ S) (h : Set.EqOn s t S) :
    FirstOrder.evalTuple s xs = FirstOrder.evalTuple t xs :=
  FirstOrder.evalTuple_congr fun _ hv ↦ h (hsub hv)

/-- Locality of functional dependence atoms. -/
theorem DependenceAtom.satisfies_dep_congr_teamAgreeOn {xs : List V} {y : V}
    {X Y : FirstOrder.Team V M}
    (hXY : TeamAgreeOn (DependenceAtom.dep xs y).freeVars X Y) :
    (DependenceAtom.dep xs y).Satisfies X ↔ (DependenceAtom.dep xs y).Satisfies Y := by
  have forward : ∀ {A B : FirstOrder.Team V M},
      TeamAgreeOn (DependenceAtom.dep xs y).freeVars A B →
      (DependenceAtom.dep xs y).Satisfies A → (DependenceAtom.dep xs y).Satisfies B := by
    intro A B hAB hA t₁ ht₁ t₂ ht₂ hEq
    rcases hAB.2 t₁ ht₁ with ⟨s₁, hs₁, ht₁s₁⟩
    rcases hAB.2 t₂ ht₂ with ⟨s₂, hs₂, ht₂s₂⟩
    have hxs₁ := evalTuple_eq_of_eqOn Set.subset_union_left ht₁s₁
    have hxs₂ := evalTuple_eq_of_eqOn Set.subset_union_left ht₂s₂
    have hsEq := hA s₁ hs₁ s₂ hs₂ (hxs₁.symm.trans (hEq.trans hxs₂))
    exact (ht₁s₁ (Set.mem_union_right _ rfl)).trans
      (hsEq.trans (ht₂s₂ (Set.mem_union_right _ rfl)).symm)
  exact ⟨forward hXY, forward hXY.symm⟩

/-- Locality of constancy atoms. -/
theorem DependenceAtom.satisfies_const_congr_teamAgreeOn {y : V} {X Y : FirstOrder.Team V M}
    (hXY : TeamAgreeOn (DependenceAtom.const y).freeVars X Y) :
    (DependenceAtom.const y).Satisfies X ↔ (DependenceAtom.const y).Satisfies Y := by
  have forward : ∀ {A B : FirstOrder.Team V M},
      TeamAgreeOn (DependenceAtom.const y).freeVars A B →
      (DependenceAtom.const y).Satisfies A → (DependenceAtom.const y).Satisfies B := by
    intro A B hAB hA t₁ ht₁ t₂ ht₂
    rcases hAB.2 t₁ ht₁ with ⟨s₁, hs₁, ht₁s₁⟩
    rcases hAB.2 t₂ ht₂ with ⟨s₂, hs₂, ht₂s₂⟩
    exact (ht₁s₁ rfl).trans ((hA s₁ hs₁ s₂ hs₂).trans (ht₂s₂ rfl).symm)
  exact ⟨forward hXY, forward hXY.symm⟩

/-- Locality of conditional independence atoms `x ⊥_z y`. -/
theorem DependenceAtom.satisfies_condIndep_congr_teamAgreeOn {x z y : List V}
    {X Y : FirstOrder.Team V M}
    (hXY : TeamAgreeOn (DependenceAtom.condIndep x z y).freeVars X Y) :
    (DependenceAtom.condIndep x z y).Satisfies X ↔
      (DependenceAtom.condIndep x z y).Satisfies Y := by
  have forward : ∀ {A B : FirstOrder.Team V M},
      TeamAgreeOn (DependenceAtom.condIndep x z y).freeVars A B →
      (DependenceAtom.condIndep x z y).Satisfies A →
      (DependenceAtom.condIndep x z y).Satisfies B := by
    intro A B hAB hA t₁ ht₁ t₂ ht₂ hEqz
    rcases hAB.2 t₁ ht₁ with ⟨s₁, hs₁, ht₁s₁⟩
    rcases hAB.2 t₂ ht₂ with ⟨s₂, hs₂, ht₂s₂⟩
    have hxSub : {v | v ∈ x} ⊆ (DependenceAtom.condIndep x z y).freeVars :=
      Set.Subset.trans Set.subset_union_left Set.subset_union_left
    have hzSub : {v | v ∈ z} ⊆ (DependenceAtom.condIndep x z y).freeVars :=
      Set.Subset.trans Set.subset_union_right Set.subset_union_left
    have hySub : {v | v ∈ y} ⊆ (DependenceAtom.condIndep x z y).freeVars :=
      Set.subset_union_right
    have hz₁ := evalTuple_eq_of_eqOn hzSub ht₁s₁
    have hz₂ := evalTuple_eq_of_eqOn hzSub ht₂s₂
    rcases hA s₁ hs₁ s₂ hs₂ (hz₁.symm.trans (hEqz.trans hz₂)) with
      ⟨s₃, hs₃, hs₃z, hs₃x, hs₃y⟩
    rcases hAB.1 s₃ hs₃ with ⟨t₃, ht₃, hs₃t₃⟩
    refine ⟨t₃, ht₃, ?_, ?_, ?_⟩
    · exact (evalTuple_eq_of_eqOn hzSub hs₃t₃).symm.trans (hs₃z.trans hz₁.symm)
    · exact (evalTuple_eq_of_eqOn hxSub hs₃t₃).symm.trans
        (hs₃x.trans (evalTuple_eq_of_eqOn hxSub ht₁s₁).symm)
    · exact (evalTuple_eq_of_eqOn hySub hs₃t₃).symm.trans
        (hs₃y.trans (evalTuple_eq_of_eqOn hySub ht₂s₂).symm)
  exact ⟨forward hXY, forward hXY.symm⟩

/-- Empty-team property for dependence–independence logic. -/
theorem independenceLogic_emptyTeam_property [L.Structure M]
    (φ : IndependenceFormula L V) :
    φ.Satisfies (∅ : FirstOrder.Team V M) := by
  induction φ with
  | fo _ => intro _ hs; exact False.elim hs
  | dep xs y => exact (DependenceAtom.dep xs y).satisfies_empty
  | const y => exact (DependenceAtom.const y).satisfies_empty
  | condIndep x z y => exact (DependenceAtom.condIndep x z y).satisfies_empty
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, ∅, Set.union_empty ∅, ih₁, ih₂⟩
  | ex v _ ih =>
    refine ⟨fun _ ↦ ∅, fun _ hs ↦ False.elim hs, ?_⟩
    have hempty :
        { t : FirstOrder.Assignment V M |
            ∃ s ∈ (∅ : FirstOrder.Team V M), ∃ a ∈ (∅ : Set M),
              t v = a ∧ ∀ w, w ≠ v → t w = s w } = ∅ := by ext t; simp
    rw [hempty]; exact ih
  | all v _ ih =>
    have hempty :
        { t : FirstOrder.Assignment V M |
            ∃ s ∈ (∅ : FirstOrder.Team V M), ∃ a : M,
              t v = a ∧ ∀ w, w ≠ v → t w = s w } = ∅ := by ext t; simp
    rw [IndependenceFormula.Satisfies, hempty]; exact ih

/-- Empty-team property for Hodges–Väänänen dependence logic. -/
theorem dependenceLogic_emptyTeam_property [L.Structure M]
    (φ : DependenceFormula L V) :
    φ.Satisfies (∅ : FirstOrder.Team V M) :=
  (φ.satisfies_toIndependenceFormula_iff ∅).mp (independenceLogic_emptyTeam_property _)

private lemma independenceLogic_locality_mp [L.Structure M] (φ : IndependenceFormula L V) :
    ∀ {X Y : FirstOrder.Team V M},
      TeamAgreeOn φ.freeVars X Y → φ.Satisfies X → φ.Satisfies Y := by
  classical
  induction φ with
  | fo _ =>
    intro _ _ hXY hX t ht
    rcases hXY.2 t ht with ⟨s, hs, hts⟩
    exact (FirstOrder.Language.Formula.realize_congr_freeVarSet hts).mpr (hX s hs)
  | dep _ _ =>
    intro _ _ hXY hX; exact (DependenceAtom.satisfies_dep_congr_teamAgreeOn hXY).mp hX
  | const _ =>
    intro _ _ hXY hX; exact (DependenceAtom.satisfies_const_congr_teamAgreeOn hXY).mp hX
  | condIndep _ _ _ =>
    intro _ _ hXY hX; exact (DependenceAtom.satisfies_condIndep_congr_teamAgreeOn hXY).mp hX
  | bot => intro _ _ hXY hX; exact hXY.eq_empty_iff.mp hX
  | and _ _ ih₁ ih₂ =>
    intro _ _ hXY hX
    exact ⟨ih₁ (hXY.mono Set.subset_union_left) hX.1,
      ih₂ (hXY.mono Set.subset_union_right) hX.2⟩
  | tensor φ ψ ih₁ ih₂ =>
    intro X Y hXY hX
    rcases hX with ⟨X₁, X₂, hU, hX₁, hX₂⟩
    let Y₁ : FirstOrder.Team V M := { t ∈ Y | ∃ s ∈ X₁, Set.EqOn t s φ.freeVars }
    let Y₂ : FirstOrder.Team V M := { t ∈ Y | ∃ s ∈ X₂, Set.EqOn t s ψ.freeVars }
    have hYU : Y₁ ∪ Y₂ = Y := by
      ext t
      constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht
        rcases hXY.2 t ht with ⟨s, hs, hts⟩
        rw [← hU] at hs
        rcases hs with hs₁ | hs₂
        · exact Or.inl ⟨ht, s, hs₁, hts.mono Set.subset_union_left⟩
        · exact Or.inr ⟨ht, s, hs₂, hts.mono Set.subset_union_right⟩
    have hAgree₁ : TeamAgreeOn φ.freeVars X₁ Y₁ := by
      refine ⟨fun s hs₁ ↦ ?_, fun _ ht₁ ↦ ht₁.2⟩
      rcases hXY.1 s (hU ▸ Or.inl hs₁) with ⟨t, ht, hst⟩
      have hst₁ := hst.mono Set.subset_union_left
      exact ⟨t, ⟨ht, s, hs₁, hst₁.symm⟩, hst₁⟩
    have hAgree₂ : TeamAgreeOn ψ.freeVars X₂ Y₂ := by
      refine ⟨fun s hs₂ ↦ ?_, fun _ ht₂ ↦ ht₂.2⟩
      rcases hXY.1 s (hU ▸ Or.inr hs₂) with ⟨t, ht, hst⟩
      have hst₂ := hst.mono Set.subset_union_right
      exact ⟨t, ⟨ht, s, hs₂, hst₂.symm⟩, hst₂⟩
    exact ⟨Y₁, Y₂, hYU, ih₁ hAgree₁ hX₁, ih₂ hAgree₂ hX₂⟩
  | ex v φ ih =>
    intro X Y hXY hX
    rcases hX with ⟨F, hFne, hφ⟩
    let G : FirstOrder.Assignment V M → Set M := fun t ↦
      { a : M | ∃ s ∈ X, Set.EqOn t s (φ.freeVars \ {v}) ∧ a ∈ F s }
    refine ⟨G, ?_, ih ⟨?_, ?_⟩ hφ⟩
    · intro t ht
      rcases hXY.2 t ht with ⟨s, hs, hts⟩
      rcases hFne s hs with ⟨a, ha⟩
      exact ⟨a, s, hs, hts, ha⟩
    · rintro u ⟨s, hs, a, ha, huv, huw⟩
      rcases hXY.1 s hs with ⟨t, ht, hst⟩
      refine ⟨Function.update t v a,
        ⟨t, ht, a, ⟨s, hs, hst.symm, ha⟩, Function.update_self v a t,
          fun w hw ↦ Function.update_of_ne hw a t⟩, fun w hw ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [huv, Function.update_self]
      · rw [huw w hwv, Function.update_of_ne hwv a t]; exact hst ⟨hw, hwv⟩
    · rintro u' ⟨t, ht, a, ⟨s, hs, hts, ha⟩, hu'v, hu'w⟩
      refine ⟨Function.update s v a,
        ⟨s, hs, a, ha, Function.update_self v a s,
          fun w hw ↦ Function.update_of_ne hw a s⟩, fun w hw ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [hu'v, Function.update_self]
      · rw [hu'w w hwv, Function.update_of_ne hwv a s]; exact hts ⟨hw, hwv⟩
  | all v _ ih =>
    intro _ _ hXY hX
    refine ih ⟨?_, ?_⟩ hX
    · rintro u ⟨s, hs, a, huv, huw⟩
      rcases hXY.1 s hs with ⟨t, ht, hst⟩
      refine ⟨Function.update t v a,
        ⟨t, ht, a, Function.update_self v a t,
          fun w hw ↦ Function.update_of_ne hw a t⟩, fun w hw ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [huv, Function.update_self]
      · rw [huw w hwv, Function.update_of_ne hwv a t]; exact hst ⟨hw, hwv⟩
    · rintro u' ⟨t, ht, a, hu'v, hu'w⟩
      rcases hXY.2 t ht with ⟨s, hs, hts⟩
      refine ⟨Function.update s v a,
        ⟨s, hs, a, Function.update_self v a s,
          fun w hw ↦ Function.update_of_ne hw a s⟩, fun w hw ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [hu'v, Function.update_self]
      · rw [hu'w w hwv, Function.update_of_ne hwv a s]; exact hts ⟨hw, hwv⟩

/-- Locality theorem for dependence–independence logic. -/
theorem independenceLogic_locality [L.Structure M]
    {X Y : FirstOrder.Team V M} {φ : IndependenceFormula L V}
    (hXY : TeamAgreeOn φ.freeVars X Y) :
    φ.Satisfies X ↔ φ.Satisfies Y :=
  ⟨independenceLogic_locality_mp φ hXY, independenceLogic_locality_mp φ hXY.symm⟩

/-- Locality theorem for Hodges–Väänänen dependence logic. -/
theorem dependenceLogic_locality [L.Structure M]
    {X Y : FirstOrder.Team V M} {φ : DependenceFormula L V}
    (hXY : TeamAgreeOn φ.freeVars X Y) :
    φ.Satisfies X ↔ φ.Satisfies Y := by
  rw [← φ.satisfies_toIndependenceFormula_iff X, ← φ.satisfies_toIndependenceFormula_iff Y]
  refine independenceLogic_locality ?_
  simpa only [DependenceFormula.freeVars_toIndependenceFormula] using hXY

/-- Downward closure theorem for Hodges–Väänänen dependence logic. -/
theorem dependenceLogic_downwardClosure [L.Structure M]
    {X Y : FirstOrder.Team V M} {φ : DependenceFormula L V}
    (hYX : Y ⊆ X) (hX : φ.Satisfies X) : φ.Satisfies Y := by
  induction φ generalizing X Y with
  | fo _ => exact fun s hs ↦ hX s (hYX hs)
  | dep _ _ => exact DependenceAtom.satisfies_dep_anti hYX hX
  | const _ => exact DependenceAtom.satisfies_const_anti hYX hX
  | bot => exact Set.subset_empty_iff.mp (hX ▸ hYX)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hYX hX.1, ih₂ hYX hX.2⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases hX with ⟨X₁, X₂, hU, hX₁, hX₂⟩
    refine ⟨Y ∩ X₁, Y ∩ X₂, ?_, ih₁ Set.inter_subset_right hX₁, ih₂ Set.inter_subset_right hX₂⟩
    rw [← Set.inter_union_distrib_left, hU, Set.inter_eq_left.mpr hYX]
  | ex _ _ ih =>
    rcases hX with ⟨F, hFne, hφ⟩
    refine ⟨F, fun s hs ↦ hFne s (hYX hs), ih ?_ hφ⟩
    rintro t ⟨s, hs, a, ha, htv, htw⟩
    exact ⟨s, hYX hs, a, ha, htv, htw⟩
  | all _ _ ih =>
    refine ih ?_ hX
    rintro t ⟨s, hs, a, htv, htw⟩
    exact ⟨s, hYX hs, a, htv, htw⟩

/-- Combined Hodges–Väänänen structural theorem for dependence logic: downward closure,
free-variable locality, and the empty-team property. -/
theorem dependenceLogic_downwardClosure_locality [L.Structure M] :
    (∀ {X Y : FirstOrder.Team V M} {φ : DependenceFormula L V},
        Y ⊆ X → φ.Satisfies X → φ.Satisfies Y) ∧
    (∀ {X Y : FirstOrder.Team V M} {φ : DependenceFormula L V},
        TeamAgreeOn φ.freeVars X Y → (φ.Satisfies X ↔ φ.Satisfies Y)) ∧
    (∀ φ : DependenceFormula L V, φ.Satisfies (∅ : FirstOrder.Team V M)) :=
  ⟨fun hYX hX ↦ dependenceLogic_downwardClosure hYX hX,
   fun hXY ↦ dependenceLogic_locality hXY,
   fun φ ↦ dependenceLogic_emptyTeam_property φ⟩

/-- Conditional independence atoms satisfy free-variable locality, the empty-team property, and
reduce to `FirstOrder.Team.ModelsIndep` when the conditioning tuple is empty. -/
theorem condIndep_locality_and_emptyTeam (x z y : List V) :
    (∀ {X Y : FirstOrder.Team V M},
        TeamAgreeOn (DependenceAtom.condIndep x z y).freeVars X Y →
        ((DependenceAtom.condIndep x z y).Satisfies X ↔
          (DependenceAtom.condIndep x z y).Satisfies Y)) ∧
    (DependenceAtom.condIndep x z y).Satisfies (∅ : FirstOrder.Team V M) ∧
    (∀ X : FirstOrder.Team V M,
        (DependenceAtom.condIndep x [] y).Satisfies X ↔ X.ModelsIndep x y) :=
  ⟨fun hXY ↦ DependenceAtom.satisfies_condIndep_congr_teamAgreeOn hXY,
   (DependenceAtom.condIndep x z y).satisfies_empty,
   fun X ↦ condIndep_nil_iff_modelsIndep x y X⟩

/-- Explicit separation witness showing that conditional independence `x ⊥_z y` is not downward
closed on `V = Fin 3`, `M = Bool`. -/
theorem condIndep_not_downwardClosed :
    ∃ (X Y : FirstOrder.Team (Fin 3) Bool) (x z y : List (Fin 3)),
      Y ⊆ X ∧
      (DependenceAtom.condIndep x z y).Satisfies X ∧
      ¬ (DependenceAtom.condIndep x z y).Satisfies Y := by
  let s₀₀ : FirstOrder.Assignment (Fin 3) Bool := fun _ ↦ false
  let s₀₁ : FirstOrder.Assignment (Fin 3) Bool := fun i ↦ decide (i = 1)
  let s₁₀ : FirstOrder.Assignment (Fin 3) Bool := fun i ↦ decide (i = 0)
  let s₁₁ : FirstOrder.Assignment (Fin 3) Bool := fun i ↦ decide (i = 0 ∨ i = 1)
  let X : FirstOrder.Team (Fin 3) Bool := {s₀₀, s₀₁, s₁₀, s₁₁}
  let Y : FirstOrder.Team (Fin 3) Bool := {s₀₀, s₁₁}
  refine ⟨X, Y, [0], [2], [1], ?_, ?_, ?_⟩
  · rintro s (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro s hs s' hs' _
    let pick : Bool → Bool → FirstOrder.Assignment (Fin 3) Bool
      | false, false => s₀₀
      | false, true => s₀₁
      | true, false => s₁₀
      | true, true => s₁₁
    refine ⟨pick (s 0) (s' 1), ?_, ?_, ?_, ?_⟩
    · cases s 0 <;> cases s' 1 <;> simp [pick, X]
    · rcases hs with rfl | rfl | rfl | rfl <;> cases s' 1 <;> decide
    · rcases hs with rfl | rfl | rfl | rfl <;> cases s' 1 <;> decide
    · rcases hs' with rfl | rfl | rfl | rfl <;> cases s 0 <;> decide
  · intro hY
    rcases hY s₀₀ (Or.inl rfl) s₁₁ (Or.inr rfl) (by decide) with ⟨s'', hs'', _, hx, hy⟩
    rcases hs'' with rfl | rfl
    · exact absurd hy (by decide)
    · exact absurd hx (by decide)

end StructuralProperties

/-! ### Section 4: Flatness Characterization of Classical First-Order Formulas -/

section Flatness

variable {L : FirstOrder.Language.{w₁, w₂}} {V : Type u} {M : Type v} [L.Structure M]

/-- Syntactic fragment of dependence-atom-free formulas in `DependenceFormula`. -/
@[expose] def DependenceFormula.IsFirstOrder : DependenceFormula L V → Prop
  | .fo _ => True
  | .dep _ _ => False
  | .const _ => False
  | .bot => True
  | .and φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | .tensor φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | .ex _ φ => φ.IsFirstOrder
  | .all _ φ => φ.IsFirstOrder

/-- First-order formulas `.fo ψ` belong to the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_fo (ψ : L.Formula V) :
    (DependenceFormula.fo ψ).IsFirstOrder := trivial

/-- Dependence atoms do not belong to the first-order fragment. -/
@[simp] theorem DependenceFormula.not_isFirstOrder_dep (xs : List V) (y : V) :
    ¬ (DependenceFormula.dep (L := L) xs y).IsFirstOrder := not_false

/-- Constancy atoms do not belong to the first-order fragment. -/
@[simp] theorem DependenceFormula.not_isFirstOrder_const (y : V) :
    ¬ (DependenceFormula.const (L := L) y).IsFirstOrder := not_false

/-- Team falsum `.bot` belongs to the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_bot :
    (DependenceFormula.bot : DependenceFormula L V).IsFirstOrder := trivial

/-- Conjunction preserves membership in the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_and (φ ψ : DependenceFormula L V) :
    (DependenceFormula.and φ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl

/-- Tensor disjunction preserves membership in the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_tensor (φ ψ : DependenceFormula L V) :
    (DependenceFormula.tensor φ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl

/-- Existential quantification preserves membership in the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_ex (v : V) (φ : DependenceFormula L V) :
    (DependenceFormula.ex v φ).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl

/-- Universal quantification preserves membership in the first-order fragment. -/
@[simp] theorem DependenceFormula.isFirstOrder_all (v : V) (φ : DependenceFormula L V) :
    (DependenceFormula.all v φ).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl

/-- Singleton satisfaction of a tensor disjunction reduces to ordinary disjunction. -/
theorem DependenceFormula.satisfies_tensor_singleton (φ ψ : DependenceFormula L V)
    (s : FirstOrder.Assignment V M) :
    (DependenceFormula.tensor φ ψ).Satisfies ({s} : FirstOrder.Team V M) ↔
      φ.Satisfies {s} ∨ ψ.Satisfies {s} := by
  constructor
  · rintro ⟨X₁, X₂, hU, h₁, h₂⟩
    have hs : s ∈ X₁ ∪ X₂ := hU.symm ▸ Set.mem_singleton s
    rcases hs with hs₁ | hs₂
    · exact Or.inl (dependenceLogic_downwardClosure (Set.singleton_subset_iff.mpr hs₁) h₁)
    · exact Or.inr (dependenceLogic_downwardClosure (Set.singleton_subset_iff.mpr hs₂) h₂)
  · rintro (h₁ | h₂)
    · exact ⟨{s}, ∅, Set.union_empty _, h₁, dependenceLogic_emptyTeam_property ψ⟩
    · exact ⟨∅, {s}, Set.empty_union _, dependenceLogic_emptyTeam_property φ, h₂⟩

/-- Hodges–Väänänen Flatness Theorem: every dependence-atom-free formula `φ` holds on a team `X`
if and only if it holds on every singleton `{s}` for `s ∈ X`. -/
theorem DependenceFormula.IsFirstOrder.flatness_iff {φ : DependenceFormula L V}
    (hfo : φ.IsFirstOrder) (X : FirstOrder.Team V M) :
    φ.Satisfies X ↔ ∀ s ∈ X, φ.Satisfies {s} := by
  classical
  refine ⟨fun hX s hs ↦ dependenceLogic_downwardClosure (Set.singleton_subset_iff.mpr hs) hX, ?_⟩
  induction φ generalizing X with
  | fo _ => intro h s hs; exact h s hs s (Set.mem_singleton s)
  | dep _ _ => exact False.elim hfo
  | const _ => exact False.elim hfo
  | bot =>
    intro h; apply Set.eq_empty_of_forall_notMem; intro s hs
    exact Set.singleton_ne_empty s (h s hs)
  | and _ _ ih₁ ih₂ =>
    intro h; exact ⟨ih₁ hfo.1 X fun s hs ↦ (h s hs).1, ih₂ hfo.2 X fun s hs ↦ (h s hs).2⟩
  | tensor φ ψ ih₁ ih₂ =>
    intro h
    let X₁ : FirstOrder.Team V M := { s ∈ X | φ.Satisfies {s} }
    let X₂ : FirstOrder.Team V M := { s ∈ X | ψ.Satisfies {s} }
    have hU : X₁ ∪ X₂ = X := by
      ext s
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      · intro hs
        rcases (DependenceFormula.satisfies_tensor_singleton φ ψ s).mp (h s hs) with h₁ | h₂
        · exact Or.inl ⟨hs, h₁⟩
        · exact Or.inr ⟨hs, h₂⟩
    exact ⟨X₁, X₂, hU, ih₁ hfo.1 X₁ fun _ hs ↦ hs.2, ih₂ hfo.2 X₂ fun _ hs ↦ hs.2⟩
  | ex v φ ih =>
    intro h
    let F : FirstOrder.Assignment V M → Set M := fun s ↦
      { a : M | φ.Satisfies {Function.update s v a} }
    refine ⟨F, ?_, ih hfo _ ?_⟩
    · intro s hs
      rcases h s hs with ⟨F₀, hF₀ne, hφ₀⟩
      rcases hF₀ne s (Set.mem_singleton s) with ⟨a, ha⟩
      refine ⟨a, dependenceLogic_downwardClosure ?_ hφ₀⟩
      rw [Set.singleton_subset_iff]
      exact ⟨s, Set.mem_singleton s, a, ha, Function.update_self v a s,
        fun w hw ↦ Function.update_of_ne hw a s⟩
    · rintro t ⟨s, _, a, ha, htv, htw⟩
      have htEq : t = Function.update s v a := by
        funext w
        by_cases hwv : w = v
        · subst hwv; rw [htv, Function.update_self]
        · rw [htw w hwv, Function.update_of_ne hwv a s]
      rw [htEq]; exact ha
  | all _ _ ih =>
    intro h
    refine ih hfo _ ?_
    rintro t ⟨s, hs, a, htv, htw⟩
    refine dependenceLogic_downwardClosure ?_ (h s hs)
    rw [Set.singleton_subset_iff]
    exact ⟨s, Set.mem_singleton s, a, htv, htw⟩

/-- Singleton satisfaction of `.fo ψ` coincides with classical realization `ψ.Realize`. -/
theorem foFormula_singleton_satisfies_iff (ψ : L.Formula V) (s : FirstOrder.Assignment V M) :
    (DependenceFormula.fo ψ).Satisfies ({s} : FirstOrder.Team V M) ↔ ψ.Realize s := by simp

/-- Flatness characterization of classical first-order formulas in team semantics. -/
theorem foFormula_flatness_iff (ψ : L.Formula V) (X : FirstOrder.Team V M) :
    (DependenceFormula.fo ψ).Satisfies X ↔
      ∀ s ∈ X, (DependenceFormula.fo ψ).Satisfies {s} :=
  (DependenceFormula.isFirstOrder_fo ψ).flatness_iff X

/-- Classical first-order formulas `.fo ψ` hold on a team `X` iff every assignment realizes `ψ`. -/
theorem foFormula_satisfies_iff_forall_realize (ψ : L.Formula V) (X : FirstOrder.Team V M) :
    (DependenceFormula.fo ψ).Satisfies X ↔ ∀ s ∈ X, ψ.Realize s := Iff.rfl

/-- Every singleton team satisfies every dependence atom `=(xs; y)`. -/
theorem DependenceFormula.satisfies_dep_singleton (xs : List V) (y : V)
    (s : FirstOrder.Assignment V M) :
    (DependenceFormula.dep (L := L) xs y).Satisfies ({s} : FirstOrder.Team V M) := by
  intro t₁ ht₁ t₂ ht₂ _
  rw [Set.mem_singleton_iff] at ht₁ ht₂
  rw [ht₁, ht₂]

/-- Every singleton team satisfies every constancy atom `=(y)`. -/
theorem DependenceFormula.satisfies_const_singleton (y : V) (s : FirstOrder.Assignment V M) :
    (DependenceFormula.const (L := L) y).Satisfies ({s} : FirstOrder.Team V M) := by
  intro t₁ ht₁ t₂ ht₂
  rw [Set.mem_singleton_iff] at ht₁ ht₂
  rw [ht₁, ht₂]

/-- Explicit non-flatness witness for dependence atoms `=(x; y)` over any `L`-structure on
`Bool`. -/
theorem dep_not_flat {L : FirstOrder.Language.{w₁, w₂}} [L.Structure Bool] :
    ∃ (X : FirstOrder.Team (Fin 2) Bool),
      (∀ s ∈ X, (DependenceFormula.dep (L := L) [0] 1).Satisfies {s}) ∧
      ¬ (DependenceFormula.dep (L := L) [0] 1).Satisfies X := by
  let s₀ : FirstOrder.Assignment (Fin 2) Bool := fun _ ↦ false
  let s₁ : FirstOrder.Assignment (Fin 2) Bool := fun i ↦ decide (i = 1)
  refine ⟨{s₀, s₁}, fun s _ ↦ DependenceFormula.satisfies_dep_singleton [0] 1 s, ?_⟩
  intro h
  exact absurd (h s₀ (Or.inl rfl) s₁ (Or.inr rfl) (by decide)) (by decide)

/-- Explicit non-flatness witness for constancy atoms `=(y)` over any `L`-structure on `Bool`. -/
theorem const_not_flat {L : FirstOrder.Language.{w₁, w₂}} [L.Structure Bool] :
    ∃ (X : FirstOrder.Team (Fin 2) Bool),
      (∀ s ∈ X, (DependenceFormula.const (L := L) 1).Satisfies {s}) ∧
      ¬ (DependenceFormula.const (L := L) 1).Satisfies X := by
  let s₀ : FirstOrder.Assignment (Fin 2) Bool := fun _ ↦ false
  let s₁ : FirstOrder.Assignment (Fin 2) Bool := fun i ↦ decide (i = 1)
  refine ⟨{s₀, s₁}, fun s _ ↦ DependenceFormula.satisfies_const_singleton 1 s, ?_⟩
  intro h
  exact absurd (h s₀ (Or.inl rfl) s₁ (Or.inr rfl)) (by decide)

end Flatness

/-! ### Section 5: Armstrong's Axioms Soundness and Completeness -/

section ArmstrongAxioms

/-- A functional dependency `lhs → rhs` over a variable type `V`, with finite determinant set
`lhs : Finset V` and dependent variable `rhs : V`. -/
@[ext]
structure FunctionalDep (V : Type u) where
  /-- Determinant set of variables (left-hand side). -/
  lhs : Finset V
  /-- Dependent variable (right-hand side). -/
  rhs : V
deriving DecidableEq

namespace FunctionalDep

variable {V : Type u} {M : Type v}

/-- Team satisfaction of a functional dependency `fd = (X → y)` on a team `T`. -/
@[expose] def Satisfies (fd : FunctionalDep V) (T : FirstOrder.Team V M) : Prop :=
  ∀ s ∈ T, ∀ s' ∈ T, (∀ x ∈ fd.lhs, s x = s' x) → s fd.rhs = s' fd.rhs

/-- Unfolding lemma for `FunctionalDep.Satisfies`. -/
@[simp] theorem satisfies_iff (fd : FunctionalDep V) (T : FirstOrder.Team V M) :
    fd.Satisfies T ↔
      ∀ s ∈ T, ∀ s' ∈ T, (∀ x ∈ fd.lhs, s x = s' x) → s fd.rhs = s' fd.rhs := Iff.rfl

/-- Bridge between `FunctionalDep.Satisfies` and `DependenceAtom.dep`. -/
theorem satisfies_iff_dep_toList (fd : FunctionalDep V) (T : FirstOrder.Team V M) :
    fd.Satisfies T ↔ (DependenceAtom.dep fd.lhs.toList fd.rhs).Satisfies T := by simp

/-- Bridge between `FunctionalDep.Satisfies` and `FirstOrder.Team.ModelsDep`. -/
theorem satisfies_iff_modelsDep_toList (fd : FunctionalDep V) (T : FirstOrder.Team V M) :
    fd.Satisfies T ↔ T.ModelsDep fd.lhs.toList [fd.rhs] :=
  (fd.satisfies_iff_dep_toList T).trans
    (DependenceAtom.satisfies_dep_iff_modelsDep fd.lhs.toList fd.rhs T)

/-- Bridge from list-indexed dependence atoms `=(xs; y)` to `FunctionalDep`. -/
theorem satisfies_of_list_iff [DecidableEq V] (xs : List V) (y : V) (T : FirstOrder.Team V M) :
    (DependenceAtom.dep xs y).Satisfies T ↔ (FunctionalDep.mk xs.toFinset y).Satisfies T := by
  simp

/-- Every functional dependency holds on the empty team. -/
theorem satisfies_empty (fd : FunctionalDep V) : fd.Satisfies (∅ : FirstOrder.Team V M) :=
  fun _ hs ↦ False.elim hs

/-- Functional dependency satisfaction is downward closed under team inclusion. -/
theorem satisfies_anti {fd : FunctionalDep V} {T₁ T₂ : FirstOrder.Team V M}
    (hsub : T₂ ⊆ T₁) (h : fd.Satisfies T₁) : fd.Satisfies T₂ :=
  fun s hs s' hs' hEq ↦ h s (hsub hs) s' (hsub hs') hEq

end FunctionalDep

/-- Semantic implication `Γ ⊨ fd` of functional dependencies over all teams with carrier in
universe `v`. -/
@[expose] def FDImplication {V : Type u} (Γ : Set (FunctionalDep V))
    (fd : FunctionalDep V) : Prop :=
  ∀ (M : Type v) (T : FirstOrder.Team V M), (∀ d ∈ Γ, d.Satisfies T) → fd.Satisfies T

/-- Unfolding lemma for `FDImplication`. -/
theorem fdImplication_iff {V : Type u} (Γ : Set (FunctionalDep V))
    (fd : FunctionalDep V) :
    FDImplication.{u, v} Γ fd ↔
      ∀ (M : Type v) (T : FirstOrder.Team V M), (∀ d ∈ Γ, d.Satisfies T) → fd.Satisfies T :=
  Iff.rfl

/-- Armstrong's proof system `Γ ⊢ fd` for functional dependencies (hypothesis, reflexivity,
augmentation, and transitivity). -/
inductive ArmstrongDerives {V : Type u} [DecidableEq V] (Γ : Set (FunctionalDep V)) :
    FunctionalDep V → Prop where
  /-- Premise introduction from `Γ`. -/
  | hyp {d : FunctionalDep V} : d ∈ Γ → ArmstrongDerives Γ d
  /-- Reflexivity: `y ∈ X ⇒ X → y`. -/
  | refl {X : Finset V} {y : V} : y ∈ X → ArmstrongDerives Γ ⟨X, y⟩
  /-- Augmentation: `X → y ⇒ X ∪ Z → y`. -/
  | aug {X Z : Finset V} {y : V} :
      ArmstrongDerives Γ ⟨X, y⟩ → ArmstrongDerives Γ ⟨X ∪ Z, y⟩
  /-- Transitivity: `(∀ y ∈ Y, X → y) ∧ (Y → z) ⇒ X → z`. -/
  | trans {X Y : Finset V} {z : V} :
      (∀ y ∈ Y, ArmstrongDerives Γ ⟨X, y⟩) →
      ArmstrongDerives Γ ⟨Y, z⟩ →
      ArmstrongDerives Γ ⟨X, z⟩

namespace ArmstrongDerives

variable {V : Type u} [DecidableEq V] {Γ Γ₁ Γ₂ : Set (FunctionalDep V)}

/-- Monotonicity in the determinant set: if `X ⊆ X'` and `Γ ⊢ X → y`, then `Γ ⊢ X' → y`. -/
theorem mono_lhs {X X' : Finset V} {y : V} (hsub : X ⊆ X')
    (h : ArmstrongDerives Γ ⟨X, y⟩) : ArmstrongDerives Γ ⟨X', y⟩ := by
  rw [← Finset.union_eq_right.mpr hsub]
  exact ArmstrongDerives.aug h

/-- Monotonicity in the set of hypotheses `Γ`. -/
theorem mono_set {d : FunctionalDep V} (hsub : Γ₁ ⊆ Γ₂)
    (h : ArmstrongDerives Γ₁ d) : ArmstrongDerives Γ₂ d := by
  induction h with
  | hyp hd => exact ArmstrongDerives.hyp (hsub hd)
  | refl hy => exact ArmstrongDerives.refl hy
  | aug _ ih => exact ArmstrongDerives.aug ih
  | trans _ _ ih₁ ih₂ => exact ArmstrongDerives.trans ih₁ ih₂

/-- General set-augmentation rule: `X → Y ⊢ X ∪ Z → Y ∪ Z`. -/
theorem setAug {X Y Z : Finset V} (h : ∀ y ∈ Y, ArmstrongDerives Γ ⟨X, y⟩) :
    ∀ w ∈ Y ∪ Z, ArmstrongDerives Γ ⟨X ∪ Z, w⟩ := by
  intro w hw
  rcases Finset.mem_union.mp hw with hwY | hwZ
  · exact ArmstrongDerives.aug (h w hwY)
  · exact ArmstrongDerives.refl (Finset.mem_union_right X hwZ)

/-- Union rule: from `X → Y` and `X → Z`, derive `X → Y ∪ Z`. -/
theorem union {X Y Z : Finset V}
    (h₁ : ∀ y ∈ Y, ArmstrongDerives Γ ⟨X, y⟩)
    (h₂ : ∀ z ∈ Z, ArmstrongDerives Γ ⟨X, z⟩) :
    ∀ w ∈ Y ∪ Z, ArmstrongDerives Γ ⟨X, w⟩ := by
  intro w hw
  rcases Finset.mem_union.mp hw with hwY | hwZ
  · exact h₁ w hwY
  · exact h₂ w hwZ

/-- Decomposition rule: from `X → Y` and `y ∈ Y`, derive `X → y`. -/
theorem decomposition {X Y : Finset V} {y : V}
    (h : ∀ w ∈ Y, ArmstrongDerives Γ ⟨X, w⟩) (hy : y ∈ Y) :
    ArmstrongDerives Γ ⟨X, y⟩ := h y hy

/-- Pseudotransitivity rule: from `X → Y` and `Y ∪ W → z`, derive `X ∪ W → z`. -/
theorem pseudotrans {X Y W : Finset V} {z : V}
    (h₁ : ∀ y ∈ Y, ArmstrongDerives Γ ⟨X, y⟩)
    (h₂ : ArmstrongDerives Γ ⟨Y ∪ W, z⟩) :
    ArmstrongDerives Γ ⟨X ∪ W, z⟩ :=
  ArmstrongDerives.trans (setAug h₁) h₂

end ArmstrongDerives

/-- The Armstrong attribute closure `X⁺ = { z : V | Γ ⊢ X → z }` of a finite set `X`. -/
@[expose] def attrClosure {V : Type u} [DecidableEq V]
    (Γ : Set (FunctionalDep V)) (X : Finset V) : Set V :=
  { z : V | ArmstrongDerives Γ ⟨X, z⟩ }

/-- Membership characterization of `attrClosure`. -/
@[simp] theorem mem_attrClosure_iff {V : Type u} [DecidableEq V]
    (Γ : Set (FunctionalDep V)) (X : Finset V) (z : V) :
    z ∈ attrClosure Γ X ↔ ArmstrongDerives Γ ⟨X, z⟩ := Iff.rfl

/-- Every determinant attribute belongs to its own Armstrong attribute closure `X ⊆ X⁺`. -/
theorem subset_attrClosure {V : Type u} [DecidableEq V]
    (Γ : Set (FunctionalDep V)) (X : Finset V) :
    (X : Set V) ⊆ attrClosure Γ X :=
  fun _ hx ↦ ArmstrongDerives.refl hx

/-- Closure property of `X⁺`: whenever `⟨A, b⟩ ∈ Γ` has `A ⊆ X⁺`, we have `b ∈ X⁺`. -/
theorem attrClosure_closed {V : Type u} [DecidableEq V]
    {Γ : Set (FunctionalDep V)} {X : Finset V} {d : FunctionalDep V}
    (hd : d ∈ Γ) (hsub : (d.lhs : Set V) ⊆ attrClosure Γ X) :
    d.rhs ∈ attrClosure Γ X :=
  ArmstrongDerives.trans (fun _ hy ↦ hsub hy) (ArmstrongDerives.hyp hd)

/-- Soundness of Armstrong's axioms over teams in every universe `v`. -/
theorem armstrongDerives_sound {V : Type u} [DecidableEq V]
    {Γ : Set (FunctionalDep V)} {fd : FunctionalDep V}
    (h : ArmstrongDerives Γ fd) : FDImplication.{u, v} Γ fd := by
  induction h with
  | hyp hd => intro _ _ hT; exact hT _ hd
  | refl hy => intro _ _ _ _ _ _ _ hEq; exact hEq _ hy
  | aug _ ih =>
    intro M T hT s hs s' hs' hEq
    exact ih M T hT s hs s' hs' fun x hx ↦ hEq x (Finset.mem_union_left _ hx)
  | trans _ _ ih₁ ih₂ =>
    intro M T hT s hs s' hs' hEq
    exact ih₂ M T hT s hs s' hs' fun y hy ↦ ih₁ y hy M T hT s hs s' hs' hEq

/-- Completeness of Armstrong's axioms via the two-element-team countermodel on `ULift.{v} Bool`. -/
theorem armstrongDerives_complete {V : Type u} [DecidableEq V]
    {Γ : Set (FunctionalDep V)} {fd : FunctionalDep V}
    (himp : FDImplication.{u, v} Γ fd) : ArmstrongDerives Γ fd := by
  classical
  by_contra hnd
  let C : Set V := attrClosure Γ fd.lhs
  let s₀ : FirstOrder.Assignment V (ULift.{v} Bool) := fun _ ↦ ULift.up false
  let s₁ : FirstOrder.Assignment V (ULift.{v} Bool) :=
    fun w ↦ if w ∈ C then ULift.up false else ULift.up true
  let T : FirstOrder.Team V (ULift.{v} Bool) := {s₀, s₁}
  have hT : ∀ d ∈ Γ, d.Satisfies T := by
    intro d hd s hs s' hs' hEq
    have hPair : (∀ x ∈ d.lhs, s₀ x = s₁ x) → s₀ d.rhs = s₁ d.rhs := by
      intro hAgree
      have hsub : (d.lhs : Set V) ⊆ C := by
        intro x hx
        have hxEq : s₀ x = s₁ x := hAgree x hx
        by_contra hxNot
        simp only [s₀, s₁, hxNot, ite_false] at hxEq
        exact Bool.false_ne_true (congrArg ULift.down hxEq)
      have hrhs : d.rhs ∈ C := attrClosure_closed hd hsub
      simp only [s₀, s₁, hrhs, ite_true]
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · rfl
    · exact hPair hEq
    · exact (hPair fun x hx ↦ (hEq x hx).symm).symm
    · rfl
  have hfd : fd.Satisfies T := himp (ULift.{v} Bool) T hT
  have hAgreeLhs : ∀ x ∈ fd.lhs, s₀ x = s₁ x := by
    intro x hx
    have hxC : x ∈ C := subset_attrClosure Γ fd.lhs hx
    simp only [s₀, s₁, hxC, ite_true]
  have hrhsEq : s₀ fd.rhs = s₁ fd.rhs := hfd s₀ (Or.inl rfl) s₁ (Or.inr rfl) hAgreeLhs
  have hrhsNotC : fd.rhs ∉ C := hnd
  simp only [s₀, s₁, hrhsNotC, ite_false] at hrhsEq
  exact Bool.false_ne_true (congrArg ULift.down hrhsEq)

/-- Armstrong's Soundness and Completeness Theorem: derivability under Armstrong's axioms is
equivalent to semantic implication across teams in any universe `v`. -/
theorem armstrongAxioms_functionalDependence_complete {V : Type u} [DecidableEq V]
    (Γ : Set (FunctionalDep V)) (fd : FunctionalDep V) :
    ArmstrongDerives Γ fd ↔ FDImplication.{u, v} Γ fd :=
  ⟨armstrongDerives_sound, armstrongDerives_complete⟩

/-! ### Section 6: Finitary Computable Attribute Closure and Separation Witnesses -/

/-- One step of the forward-chaining attribute closure operator for a finite set `Γ`. -/
@[expose] def fdClosureStep {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (A : Finset V) : Finset V :=
  A ∪ (Γ.filter fun d ↦ d.lhs ⊆ A).image FunctionalDep.rhs

/-- Unfolding lemma for `fdClosureStep`. -/
theorem fdClosureStep_def {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (A : Finset V) :
    fdClosureStep Γ A = A ∪ (Γ.filter fun d ↦ d.lhs ⊆ A).image FunctionalDep.rhs := rfl

/-- Membership characterization of `fdClosureStep`. -/
@[simp] theorem mem_fdClosureStep_iff {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (A : Finset V) (z : V) :
    z ∈ fdClosureStep Γ A ↔ z ∈ A ∨ ∃ d ∈ Γ, d.lhs ⊆ A ∧ d.rhs = z := by
  simp [fdClosureStep, and_assoc]

/-- Finitary attribute closure computed by iterating `fdClosureStep Γ` `Γ.card` times. -/
@[expose] def finAttrClosure {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) : Finset V :=
  (fdClosureStep Γ)^[Γ.card] X

private lemma subset_fdClosureStep {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (A : Finset V) : A ⊆ fdClosureStep Γ A :=
  Finset.subset_union_left

private lemma fdClosureStep_subset_union_image {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (A : Finset V) :
    fdClosureStep Γ A ⊆ A ∪ Γ.image FunctionalDep.rhs := by
  intro z hz
  rcases (mem_fdClosureStep_iff Γ A z).mp hz with hzA | ⟨d, hd, _, rfl⟩
  · exact Finset.mem_union_left _ hzA
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)

private lemma iterate_fdClosureStep_mono {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) :
    ∀ {m n : ℕ}, m ≤ n → (fdClosureStep Γ)^[m] X ⊆ (fdClosureStep Γ)^[n] X := by
  intro m n hmn
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (subset_fdClosureStep Γ _)

private lemma iterate_fdClosureStep_sdiff_subset {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) :
    ∀ n : ℕ, (fdClosureStep Γ)^[n] X \ X ⊆ Γ.image FunctionalDep.rhs := by
  intro n
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    rw [Finset.mem_sdiff] at hz
    rcases (mem_fdClosureStep_iff Γ _ z).mp hz.1 with hzA | ⟨d, hd, _, rfl⟩
    · exact ih (Finset.mem_sdiff.mpr ⟨hzA, hz.2⟩)
    · exact Finset.mem_image_of_mem _ hd

private lemma iterate_fdClosureStep_fixpoint {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) {k : ℕ}
    (hfix : fdClosureStep Γ ((fdClosureStep Γ)^[k] X) = (fdClosureStep Γ)^[k] X) :
    ∀ m : ℕ, (fdClosureStep Γ)^[k + m] X = (fdClosureStep Γ)^[k] X := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]

private lemma finAttrClosure_is_fixpoint {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) :
    fdClosureStep Γ (finAttrClosure Γ X) = finAttrClosure Γ X := by
  by_cases hex : ∃ k ≤ Γ.card,
      fdClosureStep Γ ((fdClosureStep Γ)^[k] X) = (fdClosureStep Γ)^[k] X
  · rcases hex with ⟨k, hk, hfix⟩
    have hEq : (fdClosureStep Γ)^[Γ.card] X = (fdClosureStep Γ)^[k] X := by
      rw [← Nat.add_sub_of_le hk]
      exact iterate_fdClosureStep_fixpoint Γ X hfix (Γ.card - k)
    rw [finAttrClosure, hEq, hfix]
  · push Not at hex
    have hcard : ∀ n ≤ Γ.card, n ≤ ((fdClosureStep Γ)^[n] X \ X).card := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : k ≤ Γ.card := Nat.le_of_succ_le hk
        have hne := hex k hlt
        have hsub : (fdClosureStep Γ)^[k] X ⊆ (fdClosureStep Γ)^[k + 1] X := by
          rw [Function.iterate_succ_apply']; exact subset_fdClosureStep Γ _
        have hssub : (fdClosureStep Γ)^[k] X ⊂ (fdClosureStep Γ)^[k + 1] X := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hne ?_⟩
          simpa only [Function.iterate_succ_apply'] using hEq.symm
        rcases Finset.exists_of_ssubset hssub with ⟨z, hz1, hz0⟩
        have hzNotX : z ∉ X := fun hzX ↦
          hz0 (iterate_fdClosureStep_mono Γ X (Nat.zero_le k) hzX)
        have hssubSdiff :
            (fdClosureStep Γ)^[k] X \ X ⊂ (fdClosureStep Γ)^[k + 1] X \ X := by
          refine (Finset.ssubset_iff_of_subset
            (Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl X))).mpr ?_
          exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hzNotX⟩,
            fun hmem ↦ hz0 (Finset.mem_sdiff.mp hmem).1⟩
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hlt) (Finset.card_lt_card hssubSdiff))
    have hfull : Γ.image FunctionalDep.rhs ⊆ finAttrClosure Γ X := by
      have hsubIm := iterate_fdClosureStep_sdiff_subset Γ X Γ.card
      have hle1 := hcard Γ.card (Nat.le_refl _)
      have hle3 : (Γ.image FunctionalDep.rhs).card ≤ Γ.card := Finset.card_image_le
      have hEqIm : finAttrClosure Γ X \ X = Γ.image FunctionalDep.rhs :=
        Finset.eq_of_subset_of_card_le hsubIm (Nat.le_trans hle3 hle1)
      rw [← hEqIm]; exact Finset.sdiff_subset
    apply Finset.Subset.antisymm
    · exact Finset.Subset.trans (fdClosureStep_subset_union_image Γ _)
        (Finset.union_subset (Finset.Subset.refl _) hfull)
    · exact subset_fdClosureStep Γ _

private lemma armstrongDerives_of_mem_iterate_fdClosureStep {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) :
    ∀ n z, z ∈ (fdClosureStep Γ)^[n] X →
      ArmstrongDerives (Γ : Set (FunctionalDep V)) ⟨X, z⟩ := by
  intro n
  induction n with
  | zero => intro _ hz; exact ArmstrongDerives.refl hz
  | succ _ ih =>
    intro z hz
    rw [Function.iterate_succ_apply'] at hz
    rcases (mem_fdClosureStep_iff Γ _ z).mp hz with hzA | ⟨d, hd, hdsub, rfl⟩
    · exact ih z hzA
    · exact ArmstrongDerives.trans (fun w hw ↦ ih w (hdsub hw)) (ArmstrongDerives.hyp hd)

/-- Finitary decidable characterization of Armstrong derivability: for a finite set `Γ` of
functional dependencies, `Γ ⊢ X → z` holds iff `z ∈ finAttrClosure Γ X`. -/
theorem mem_finAttrClosure_iff_armstrongDerives {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) (z : V) :
    z ∈ finAttrClosure Γ X ↔ ArmstrongDerives (Γ : Set (FunctionalDep V)) ⟨X, z⟩ := by
  constructor
  · exact armstrongDerives_of_mem_iterate_fdClosureStep Γ X Γ.card z
  · intro hder
    have hclosed : ∀ d : FunctionalDep V,
        ArmstrongDerives (Γ : Set (FunctionalDep V)) d →
        d.lhs ⊆ finAttrClosure Γ X → d.rhs ∈ finAttrClosure Γ X := by
      intro d hd
      induction hd with
      | hyp hmem =>
        intro hsub
        rw [← finAttrClosure_is_fixpoint Γ X]
        exact (mem_fdClosureStep_iff Γ _ _).mpr (Or.inr ⟨_, hmem, hsub, rfl⟩)
      | refl hy => intro hsub; exact hsub hy
      | aug _ ih => intro hsub; exact ih (Finset.Subset.trans Finset.subset_union_left hsub)
      | trans _ _ ih₁ ih₂ => intro hsub; exact ih₂ fun y hy ↦ ih₁ y hy hsub
    exact hclosed ⟨X, z⟩ hder (iterate_fdClosureStep_mono Γ X (Nat.zero_le Γ.card))

/-- Finitary characterization of semantic functional-dependency implication via
`finAttrClosure`. -/
theorem mem_finAttrClosure_iff_fdImplication {V : Type u} [DecidableEq V]
    (Γ : Finset (FunctionalDep V)) (X : Finset V) (z : V) :
    z ∈ finAttrClosure Γ X ↔ FDImplication.{u, v} (Γ : Set (FunctionalDep V)) ⟨X, z⟩ :=
  (mem_finAttrClosure_iff_armstrongDerives Γ X z).trans
    (armstrongAxioms_functionalDependence_complete.{u, v} (Γ : Set (FunctionalDep V)) ⟨X, z⟩)

/-- Non-vacuity and separation witness for Armstrong's axioms on `V = Fin 3`: the chain
`{0 → 1, 1 → 2}` derives and semantically implies `0 → 2`, but does not imply `2 → 0`. -/
theorem armstrongAxioms_separation_witness :
    let Γ : Set (FunctionalDep (Fin 3)) := {⟨{0}, 1⟩, ⟨{1}, 2⟩}
    ArmstrongDerives Γ ⟨{0}, 2⟩ ∧
    FDImplication.{0, 0} Γ ⟨{0}, 2⟩ ∧
    ¬ ArmstrongDerives Γ ⟨{2}, 0⟩ ∧
    ¬ FDImplication.{0, 0} Γ ⟨{2}, 0⟩ := by
  intro Γ
  have h01 : ArmstrongDerives Γ ⟨{0}, 1⟩ := ArmstrongDerives.hyp (Or.inl rfl)
  have h12 : ArmstrongDerives Γ ⟨{1}, 2⟩ := ArmstrongDerives.hyp (Or.inr rfl)
  have h02 : ArmstrongDerives Γ ⟨{0}, 2⟩ :=
    ArmstrongDerives.trans (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact h01) h12
  have h02Sem : FDImplication.{0, 0} Γ ⟨{0}, 2⟩ := armstrongDerives_sound h02
  have hnot20Sem : ¬ FDImplication.{0, 0} Γ ⟨{2}, 0⟩ := by
    intro himp
    let s₀ : FirstOrder.Assignment (Fin 3) Bool := fun _ ↦ false
    let s₁ : FirstOrder.Assignment (Fin 3) Bool := fun i ↦ decide (i ≠ 2)
    let T : FirstOrder.Team (Fin 3) Bool := {s₀, s₁}
    have hT : ∀ d ∈ Γ, d.Satisfies T := by
      rintro d (rfl | rfl) s hs s' hs' hEq
      · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
        · rfl
        · exact absurd (hEq 0 (Finset.mem_singleton_self 0)) (by decide)
        · exact absurd (hEq 0 (Finset.mem_singleton_self 0)) (by decide)
        · rfl
      · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
        · rfl
        · exact absurd (hEq 1 (Finset.mem_singleton_self 1)) (by decide)
        · exact absurd (hEq 1 (Finset.mem_singleton_self 1)) (by decide)
        · rfl
    have h20 : (FunctionalDep.mk {2} 0).Satisfies T := himp Bool T hT
    have hContra : s₀ 0 = s₁ 0 :=
      h20 s₀ (Or.inl rfl) s₁ (Or.inr rfl) fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; decide
    exact absurd hContra (by decide)
  exact ⟨h02, h02Sem, fun h ↦ hnot20Sem (armstrongDerives_sound h), hnot20Sem⟩

end ArmstrongAxioms

end Logic.KripkeTemporalTeam
