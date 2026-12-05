module

public import PaperLib.Logic.NonClassical.Subintuitionistic.Syntax

/-!
# Subintuitionistic Neighborhood Semantics, Weak Calculus $\mathsf{WF}$, and Correspondence

Formalizes general subintuitionistic neighborhood frames $\langle W, g, \mathcal{A}, NB \rangle$
(`GeneralNbFrame`) and standard neighborhood frames $\langle W, g, NB \rangle$ (`NbFrame`) with
an omniscient root `g`, admissible truth sets (`IntFormula.nbTruthSet`,
`Subintuitionistic.ImpFormula.nbTruthSet`, `Subintuitionistic.ImpConjFormula.nbTruthSet`), the nine
canonical neighborhood closure conditions (`IsClosedInter`, `IsClosedUnion`, `IsNbTrans`,
`IsClosedUpset`, `IsClosedDownset`, `IsClosedEquiv`, `IsClosedSupersetEquiv`, `SatisfiesNb`,
`IsClosedWeakInter`), the weak subintuitionistic Hilbert calculus $\mathsf{WF}$ and its extensions
(`WFTheorem`, `WFProvable`), soundness, bidirectional neighborhood correspondence, and rule
derivations for $(\widehat{C})$ (`wfTheorem_iL_of_cHat`) and $(\widehat{D})$
(`wfTheorem_iR_of_dHat`).

## Main declarations

- `Subintuitionistic.GeneralNbFrame`, `Subintuitionistic.NbFrame`,
  `Subintuitionistic.NbFrame.toGeneralNbFrame`, `Subintuitionistic.GeneralNbFrame.IsStandard`,
  `Subintuitionistic.GeneralNbFrame.IsImpClosed`, `Subintuitionistic.GeneralNbFrame.IsAndClosed`,
  `Subintuitionistic.GeneralNbFrame.IsFullAdmissible`,
  `Subintuitionistic.GeneralNbFrame.IsAdmissibleVal`.
- `Subintuitionistic.GeneralNbFrame.IsClosedInter`,
  `Subintuitionistic.GeneralNbFrame.IsClosedUnion`,
  `Subintuitionistic.GeneralNbFrame.IsNbTrans`,
  `Subintuitionistic.GeneralNbFrame.IsClosedUpset`,
  `Subintuitionistic.GeneralNbFrame.IsClosedDownset`,
  `Subintuitionistic.GeneralNbFrame.IsClosedEquiv`,
  `Subintuitionistic.GeneralNbFrame.IsClosedSupersetEquiv`,
  `Subintuitionistic.GeneralNbFrame.SatisfiesNb`,
  `Subintuitionistic.GeneralNbFrame.IsClosedWeakInter`.
- `IntFormula.nbTruthSet`, `IntFormula.NbForces`, `Subintuitionistic.ImpFormula.nbTruthSet`,
  `Subintuitionistic.ImpFormula.NbForces`, `Subintuitionistic.ImpConjFormula.nbTruthSet`,
  `Subintuitionistic.ImpConjFormula.NbForces`, `IntFormula.NbTrueIn`, `IntFormula.NbEntails`.
- `Subintuitionistic.WFExt`, `Subintuitionistic.WFTheorem`, `Subintuitionistic.WFProvable`,
  `Subintuitionistic.WFTheorem.nbTrueIn`, `Subintuitionistic.WFProvable.nbEntails`,
  `Subintuitionistic.wfTheorem_iL_of_cHat`, `Subintuitionistic.wfTheorem_iR_of_dHat`.
-/

@[expose] public section

universe u v w

namespace Subintuitionistic

/-! ### General and Standard Subintuitionistic Neighborhood Frames -/

/-- A general subintuitionistic neighborhood frame $\langle W, g, \mathcal{A}, NB \rangle$ with
omniscient root `root : W` and admissible proposition collection `admissible : Set (Set W)`. -/
@[ext]
structure GeneralNbFrame (W : Type w) where
  /-- Designated omniscient root world `g : W`. -/
  root : W
  /-- Collection $\mathcal{A} \subseteq \mathcal{P}(W)$ of admissible propositions. -/
  admissible : Set (Set W)
  /-- Binary neighborhood function `NB : W → Set (Set W × Set W)`. -/
  nb : W → Set (Set W × Set W)
  /-- Inclusion condition: `X ⊆ Y` implies `(X, Y) ∈ nb w` for admissible `X, Y`. -/
  subset_nb : ∀ (w : W) {X Y : Set W},
    X ∈ admissible → Y ∈ admissible → X ⊆ Y → (X, Y) ∈ nb w
  /-- Omniscience at the root: `(X, Y) ∈ nb root ↔ X ⊆ Y` for admissible `X, Y`. -/
  nb_root_iff : ∀ {X Y : Set W},
    X ∈ admissible → Y ∈ admissible → ((X, Y) ∈ nb root ↔ X ⊆ Y)

/-- A standard subintuitionistic neighborhood frame $\langle W, g, NB \rangle$ with all subsets
of `W` admissible. -/
@[ext]
structure NbFrame (W : Type w) where
  /-- Designated omniscient root world `g : W`. -/
  root : W
  /-- Binary neighborhood function `NB : W → Set (Set W × Set W)`. -/
  nb : W → Set (Set W × Set W)
  /-- Inclusion condition: `X ⊆ Y` implies `(X, Y) ∈ nb w`. -/
  subset_nb : ∀ (w : W) {X Y : Set W}, X ⊆ Y → (X, Y) ∈ nb w
  /-- Omniscience at the root: `(X, Y) ∈ nb root ↔ X ⊆ Y`. -/
  nb_root_iff : ∀ {X Y : Set W}, (X, Y) ∈ nb root ↔ X ⊆ Y

namespace NbFrame

variable {W : Type w}

/-- Canonical embedding of a standard `NbFrame W` into `GeneralNbFrame W` with
`admissible = Set.univ`. -/
def toGeneralNbFrame (F : NbFrame W) : GeneralNbFrame W where
  root := F.root
  admissible := Set.univ
  nb := F.nb
  subset_nb w _ _ _ _ h := F.subset_nb w h
  nb_root_iff {_ _} _ _ := F.nb_root_iff

/-- Root of `F.toGeneralNbFrame` equals `F.root`. -/
@[simp, grind =] lemma toGeneralNbFrame_root (F : NbFrame W) :
    F.toGeneralNbFrame.root = F.root := rfl

/-- Admissible family of `F.toGeneralNbFrame` is `Set.univ`. -/
@[simp, grind =] lemma toGeneralNbFrame_admissible (F : NbFrame W) :
    F.toGeneralNbFrame.admissible = Set.univ := rfl

/-- Neighborhood map of `F.toGeneralNbFrame` equals `F.nb`. -/
@[simp, grind =] lemma toGeneralNbFrame_nb (F : NbFrame W) :
    F.toGeneralNbFrame.nb = F.nb := rfl

/-- Default standard neighborhood frame on an inhabited world type `W`. -/
instance instInhabited [Inhabited W] : Inhabited (NbFrame W) :=
  ⟨⟨default, fun _ ↦ {p | p.1 ⊆ p.2}, fun _ _ _ h ↦ h, fun {_ _} ↦ Iff.rfl⟩⟩

end NbFrame

namespace GeneralNbFrame

section Admissibility

variable {P : Type u} {W : Type w}

/-- Default general neighborhood frame on an inhabited world type `W`. -/
instance instInhabited [Inhabited W] : Inhabited (GeneralNbFrame W) :=
  ⟨(default : NbFrame W).toGeneralNbFrame⟩

/-- A general neighborhood frame is standard when every subset of `W` is admissible. -/
def IsStandard (F : GeneralNbFrame W) : Prop := F.admissible = Set.univ

/-- Definitional unfolding of `GeneralNbFrame.IsStandard`. -/
lemma isStandard_def (F : GeneralNbFrame W) : F.IsStandard = (F.admissible = Set.univ) := rfl

/-- Characterization of `GeneralNbFrame.IsStandard`. -/
@[simp, grind =]
theorem isStandard_iff {F : GeneralNbFrame W} : F.IsStandard ↔ F.admissible = Set.univ := Iff.rfl

/-- Every embedded standard `NbFrame` satisfies `IsStandard`. -/
theorem isStandard_toGeneralNbFrame (F : NbFrame W) : F.toGeneralNbFrame.IsStandard := rfl

/-- Implication closure of `F.admissible`: `{w | (X, Y) ∈ F.nb w} ∈ F.admissible`. -/
def IsImpClosed (F : GeneralNbFrame W) : Prop :=
  ∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible → {w : W | (X, Y) ∈ F.nb w} ∈ F.admissible

/-- Definitional unfolding of `GeneralNbFrame.IsImpClosed`. -/
lemma isImpClosed_def (F : GeneralNbFrame W) :
    F.IsImpClosed = ∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible →
      {w : W | (X, Y) ∈ F.nb w} ∈ F.admissible := rfl

/-- Conjunction closure of `F.admissible`: `X ∩ Y ∈ F.admissible`. -/
def IsAndClosed (F : GeneralNbFrame W) : Prop :=
  ∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible → X ∩ Y ∈ F.admissible

/-- Definitional unfolding of `GeneralNbFrame.IsAndClosed`. -/
lemma isAndClosed_def (F : GeneralNbFrame W) :
    F.IsAndClosed = ∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible →
      X ∩ Y ∈ F.admissible := rfl

/-- Full admissibility of `F.admissible`: contains `∅` and is closed under `∪`, `∩`, and `→`. -/
def IsFullAdmissible (F : GeneralNbFrame W) : Prop :=
  ∅ ∈ F.admissible ∧
    (∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible → X ∪ Y ∈ F.admissible) ∧
    F.IsAndClosed ∧ F.IsImpClosed

/-- Definitional unfolding of `GeneralNbFrame.IsFullAdmissible`. -/
lemma isFullAdmissible_def (F : GeneralNbFrame W) :
    F.IsFullAdmissible = (∅ ∈ F.admissible ∧
      (∀ ⦃X Y : Set W⦄, X ∈ F.admissible → Y ∈ F.admissible → X ∪ Y ∈ F.admissible) ∧
      F.IsAndClosed ∧ F.IsImpClosed) := rfl

/-- Every standard frame `F` with `F.IsStandard` is full admissible. -/
theorem IsStandard.isFullAdmissible {F : GeneralNbFrame W} (h : F.IsStandard) :
    F.IsFullAdmissible := by
  refine ⟨?_, fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩ <;>
    exact h ▸ Set.mem_univ _

/-- Every embedded standard `NbFrame` is full admissible. -/
theorem isFullAdmissible_toGeneralNbFrame (F : NbFrame W) :
    F.toGeneralNbFrame.IsFullAdmissible :=
  (isStandard_toGeneralNbFrame F).isFullAdmissible

/-- A valuation `V : P → Set W` is admissible on `F` if `V p ∈ F.admissible` for all `p`. -/
def IsAdmissibleVal (F : GeneralNbFrame W) (V : P → Set W) : Prop :=
  ∀ p : P, V p ∈ F.admissible

/-- Definitional unfolding of `GeneralNbFrame.IsAdmissibleVal`. -/
lemma isAdmissibleVal_def (F : GeneralNbFrame W) (V : P → Set W) :
    F.IsAdmissibleVal V = ∀ p : P, V p ∈ F.admissible := rfl

/-- Every valuation is admissible on a standard frame. -/
theorem isAdmissibleVal_of_isStandard {F : GeneralNbFrame W} (h : F.IsStandard)
    (V : P → Set W) : F.IsAdmissibleVal V := fun _ ↦ h ▸ Set.mem_univ _

end Admissibility

section ClosureConditions

variable {W : Type w}

/-- Closure under intersection `(C)`. -/
def IsClosedInter (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → (X, Z) ∈ F.nb w → (X, Y ∩ Z) ∈ F.nb w

/-- Closure under union `(D)`. -/
def IsClosedUnion (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → (Z, Y) ∈ F.nb w → (X ∪ Z, Y) ∈ F.nb w

/-- Neighborhood transitivity `(I)`. -/
def IsNbTrans (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → (Y, Z) ∈ F.nb w → (X, Z) ∈ F.nb w

/-- Closure under upset `(\widehat{C})`. -/
def IsClosedUpset (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → Y ⊆ Z → (X, Z) ∈ F.nb w

/-- Closure under downset `(\widehat{D})`. -/
def IsClosedDownset (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → Z ⊆ X → (Z, Y) ∈ F.nb w

/-- Closure under material-implication equivalence `(N)`. -/
def IsClosedEquiv (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y X' Y' : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
    X' ∈ F.admissible → Y' ∈ F.admissible →
    (X, Y) ∈ F.nb w → Xᶜ ∪ Y = X'ᶜ ∪ Y' → (X', Y') ∈ F.nb w

/-- Closure under superset equivalence `(N_2)`. -/
def IsClosedSupersetEquiv (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y X' Y' : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
    X' ∈ F.admissible → Y' ∈ F.admissible →
    (X, Y) ∈ F.nb w → Xᶜ ∪ Y ⊆ X'ᶜ ∪ Y' → (X', Y') ∈ F.nb w

/-- The `(N_b)`-condition: `(X, Y) ∈ nb w ↔ (X, X ∩ Y) ∈ nb w`. -/
def SatisfiesNb (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
    ((X, Y) ∈ F.nb w ↔ (X, X ∩ Y) ∈ F.nb w)

/-- Closure under weak intersection `(C_W)`. -/
def IsClosedWeakInter (F : GeneralNbFrame W) : Prop :=
  ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible → Z ∈ F.admissible →
    (X, Y) ∈ F.nb w → (X ∩ Z, Y ∩ Z) ∈ F.nb w

/-- Definitional unfolding of `GeneralNbFrame.IsClosedInter`. -/
lemma isClosedInter_def (F : GeneralNbFrame W) :
    F.IsClosedInter = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → (X, Z) ∈ F.nb w → (X, Y ∩ Z) ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedUnion`. -/
lemma isClosedUnion_def (F : GeneralNbFrame W) :
    F.IsClosedUnion = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → (Z, Y) ∈ F.nb w → (X ∪ Z, Y) ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsNbTrans`. -/
lemma isNbTrans_def (F : GeneralNbFrame W) :
    F.IsNbTrans = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → (Y, Z) ∈ F.nb w → (X, Z) ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedUpset`. -/
lemma isClosedUpset_def (F : GeneralNbFrame W) :
    F.IsClosedUpset = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → Y ⊆ Z → (X, Z) ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedDownset`. -/
lemma isClosedDownset_def (F : GeneralNbFrame W) :
    F.IsClosedDownset = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → Z ⊆ X → (Z, Y) ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedEquiv`. -/
lemma isClosedEquiv_def (F : GeneralNbFrame W) :
    F.IsClosedEquiv = ∀ (w : W) {X Y X' Y' : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      X' ∈ F.admissible → Y' ∈ F.admissible →
      (X, Y) ∈ F.nb w → Xᶜ ∪ Y = X'ᶜ ∪ Y' → (X', Y') ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedSupersetEquiv`. -/
lemma isClosedSupersetEquiv_def (F : GeneralNbFrame W) :
    F.IsClosedSupersetEquiv = ∀ (w : W) {X Y X' Y' : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      X' ∈ F.admissible → Y' ∈ F.admissible →
      (X, Y) ∈ F.nb w → Xᶜ ∪ Y ⊆ X'ᶜ ∪ Y' → (X', Y') ∈ F.nb w := rfl

/-- Definitional unfolding of `GeneralNbFrame.SatisfiesNb`. -/
lemma satisfiesNb_def (F : GeneralNbFrame W) :
    F.SatisfiesNb = ∀ (w : W) {X Y : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      ((X, Y) ∈ F.nb w ↔ (X, X ∩ Y) ∈ F.nb w) := rfl

/-- Definitional unfolding of `GeneralNbFrame.IsClosedWeakInter`. -/
lemma isClosedWeakInter_def (F : GeneralNbFrame W) :
    F.IsClosedWeakInter = ∀ (w : W) {X Y Z : Set W}, X ∈ F.admissible → Y ∈ F.admissible →
      Z ∈ F.admissible → (X, Y) ∈ F.nb w → (X ∩ Z, Y ∩ Z) ∈ F.nb w := rfl

end ClosureConditions

end GeneralNbFrame

end Subintuitionistic

/-! ### Neighborhood Truth Sets and Forcing -/

namespace IntFormula

section NeighborhoodSemantics

variable {P : Type u} {W : Type w}

/-- Truth set $\varphi^{\mathfrak{F}, V} \subseteq W$ of `φ : IntFormula P` in a general
neighborhood frame `F` under valuation `V : P → Set W`. -/
def nbTruthSet (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) :
    IntFormula P → Set W
  | var p => V p
  | bot => ∅
  | and φ ψ => nbTruthSet F V φ ∩ nbTruthSet F V ψ
  | or φ ψ => nbTruthSet F V φ ∪ nbTruthSet F V ψ
  | imp φ ψ => {w : W | (nbTruthSet F V φ, nbTruthSet F V ψ) ∈ F.nb w}

/-- Definitional unfolding of `IntFormula.nbTruthSet`. -/
lemma nbTruthSet_def (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (φ : IntFormula P) :
    nbTruthSet F V φ = match φ with
      | var p => V p
      | bot => ∅
      | and a b => nbTruthSet F V a ∩ nbTruthSet F V b
      | or a b => nbTruthSet F V a ∪ nbTruthSet F V b
      | imp a b => {w : W | (nbTruthSet F V a, nbTruthSet F V b) ∈ F.nb w} := by
  cases φ <;> rfl

/-- Truth set of an atomic variable. -/
@[simp, grind =] lemma nbTruthSet_var (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (p : P) : nbTruthSet F V (var p) = V p := rfl

/-- Truth set of falsum `bot` is empty. -/
@[simp, grind =] lemma nbTruthSet_bot (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) :
    nbTruthSet F V (bot : IntFormula P) = ∅ := rfl

/-- Truth set of conjunction is intersection of truth sets. -/
@[simp, grind =] lemma nbTruthSet_and (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (φ ψ : IntFormula P) :
    nbTruthSet F V (φ.and ψ) = nbTruthSet F V φ ∩ nbTruthSet F V ψ := rfl

/-- Truth set of disjunction is union of truth sets. -/
@[simp, grind =] lemma nbTruthSet_or (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (φ ψ : IntFormula P) :
    nbTruthSet F V (φ.or ψ) = nbTruthSet F V φ ∪ nbTruthSet F V ψ := rfl

/-- Truth set of implication is `{w | (φ^M, ψ^M) ∈ F.nb w}`. -/
@[simp, grind =] lemma nbTruthSet_imp (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (φ ψ : IntFormula P) :
    nbTruthSet F V (φ.imp ψ) = {w : W | (nbTruthSet F V φ, nbTruthSet F V ψ) ∈ F.nb w} := rfl

/-- In a full admissible frame with an admissible valuation, every formula's truth set is
admissible. -/
theorem nbTruthSet_mem_admissible {F : Subintuitionistic.GeneralNbFrame W}
    (hfull : F.IsFullAdmissible) {V : P → Set W} (hV : F.IsAdmissibleVal V) (φ : IntFormula P) :
    nbTruthSet F V φ ∈ F.admissible := by
  induction φ with
  | var p => exact hV p
  | bot => exact hfull.1
  | and _ _ ih₁ ih₂ => exact hfull.2.2.1 ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact hfull.2.1 ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact hfull.2.2.2 ih₁ ih₂

/-- Neighborhood forcing `NbForces F V w φ`: world `w` belongs to `nbTruthSet F V φ`. -/
def NbForces (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : IntFormula P) : Prop :=
  w ∈ nbTruthSet F V φ

/-- Definitional unfolding of `IntFormula.NbForces`. -/
lemma nbForces_def (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : IntFormula P) : NbForces F V w φ = (w ∈ nbTruthSet F V φ) := rfl

/-- Atomic clause of `NbForces`. -/
@[simp, grind =] lemma nbForces_var (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (w : W) (p : P) : NbForces F V w (var p) ↔ w ∈ V p := Iff.rfl

/-- Falsum `bot` is never forced in a neighborhood frame. -/
@[simp] lemma nbForces_bot (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) (w : W) :
    ¬ NbForces F V w (bot : IntFormula P) := id

/-- Conjunction clause of `NbForces`. -/
@[simp, grind =] lemma nbForces_and (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    NbForces F V w (φ.and ψ) ↔ NbForces F V w φ ∧ NbForces F V w ψ := Iff.rfl

/-- Disjunction clause of `NbForces`. -/
@[simp, grind =] lemma nbForces_or (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    NbForces F V w (φ.or ψ) ↔ NbForces F V w φ ∨ NbForces F V w ψ := Iff.rfl

/-- Implication clause of `NbForces`. -/
@[simp, grind =] lemma nbForces_imp (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    NbForces F V w (φ.imp ψ) ↔ (nbTruthSet F V φ, nbTruthSet F V ψ) ∈ F.nb w := Iff.rfl

/-- Bi-implication clause of `NbForces`. -/
@[simp, grind =] theorem nbForces_biimp (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (w : W) (φ ψ : IntFormula P) :
    NbForces F V w (φ.biimp ψ) ↔ NbForces F V w (φ.imp ψ) ∧ NbForces F V w (ψ.imp φ) := Iff.rfl

/-- Model truth `(F, V) ⊩ φ` in a neighborhood model: `nbTruthSet F V φ = Set.univ`. -/
def NbTrueIn (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W)
    (φ : IntFormula P) : Prop :=
  ∀ w : W, NbForces F V w φ

/-- Definitional unfolding of `IntFormula.NbTrueIn`. -/
lemma nbTrueIn_def (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W) (φ : IntFormula P) :
    NbTrueIn F V φ = ∀ w : W, NbForces F V w φ := rfl

/-- Characterization of `IntFormula.NbTrueIn`. -/
theorem nbTrueIn_iff {F : Subintuitionistic.GeneralNbFrame W} {V : P → Set W}
    {φ : IntFormula P} : NbTrueIn F V φ ↔ ∀ w : W, NbForces F V w φ := Iff.rfl

/-- Truth of `φ.imp ψ` at all worlds of `(F, V)` forces truth-set inclusion (via omniscience at
`F.root`). -/
theorem nbTruthSet_subset_of_nbTrueIn_imp {F : Subintuitionistic.GeneralNbFrame W}
    (hfull : F.IsFullAdmissible) {V : P → Set W} (hV : F.IsAdmissibleVal V)
    {φ ψ : IntFormula P} (h : NbTrueIn F V (φ.imp ψ)) :
    nbTruthSet F V φ ⊆ nbTruthSet F V ψ :=
  (F.nb_root_iff (nbTruthSet_mem_admissible hfull hV φ)
    (nbTruthSet_mem_admissible hfull hV ψ)).mp (h F.root)

/-- Truth-set inclusion implies `NbTrueIn F V (φ.imp ψ)` under admissibility. -/
theorem nbTrueIn_imp_of_nbTruthSet_subset {F : Subintuitionistic.GeneralNbFrame W}
    (hfull : F.IsFullAdmissible) {V : P → Set W} (hV : F.IsAdmissibleVal V)
    {φ ψ : IntFormula P} (hsub : nbTruthSet F V φ ⊆ nbTruthSet F V ψ) :
    NbTrueIn F V (φ.imp ψ) :=
  fun w ↦ F.subset_nb w (nbTruthSet_mem_admissible hfull hV φ)
    (nbTruthSet_mem_admissible hfull hV ψ) hsub

/-- Local neighborhood semantic consequence `Γ ⊩_K φ` over a class `K` of general neighborhood
models. -/
def NbEntails (K : ∀ {W : Type w}, Subintuitionistic.GeneralNbFrame W → (P → Set W) → Prop)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ {W : Type w} (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, NbForces F V w ψ) → NbForces F V w φ

/-- Definitional unfolding of `IntFormula.NbEntails`. -/
lemma nbEntails_def
    (K : ∀ {W : Type w}, Subintuitionistic.GeneralNbFrame W → (P → Set W) → Prop)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    NbEntails K Γ φ = ∀ {W : Type w} (F : Subintuitionistic.GeneralNbFrame W) (V : P → Set W),
      K F V → ∀ w : W, (∀ ψ ∈ Γ, NbForces F V w ψ) → NbForces F V w φ := rfl

end NeighborhoodSemantics

end IntFormula

namespace Subintuitionistic

namespace ImpFormula

section NeighborhoodSemantics

variable {P : Type u} {W : Type w}

/-- Truth set of `φ : ImpFormula P` in a general neighborhood frame `F` under `V`. -/
def nbTruthSet (F : GeneralNbFrame W) (V : P → Set W) :
    PaperLib.Subintuitionistic.ImpFormula P → Set W
  | .var p => V p
  | .imp φ ψ => {w : W | (nbTruthSet F V φ, nbTruthSet F V ψ) ∈ F.nb w}

/-- Neighborhood forcing on `ImpFormula P`. -/
def NbForces (F : GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) : Prop :=
  w ∈ nbTruthSet F V φ

/-- Truth set of `φ : ImpFormula P` equals `φ.toInt.nbTruthSet F V`. -/
@[simp, grind =]
theorem nbTruthSet_toInt (F : GeneralNbFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    φ.toInt.nbTruthSet F V = nbTruthSet F V φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [nbTruthSet, ih₁, ih₂]

/-- Neighborhood forcing of `φ : ImpFormula P` coincides with `φ.toInt`. -/
@[simp, grind =]
theorem nbForces_toInt (F : GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    IntFormula.NbForces F V w φ.toInt ↔ NbForces F V w φ := by
  simp [IntFormula.nbForces_def, NbForces]

/-- Under implication closure and an admissible valuation, `φ.nbTruthSet F V ∈ F.admissible`. -/
theorem nbTruthSet_mem_admissible {F : GeneralNbFrame W}
    (himp : F.IsImpClosed) {V : P → Set W} (hV : F.IsAdmissibleVal V)
    (φ : PaperLib.Subintuitionistic.ImpFormula P) :
    nbTruthSet F V φ ∈ F.admissible := by
  induction φ with
  | var p => exact hV p
  | imp _ _ ih₁ ih₂ => exact himp ih₁ ih₂

/-- Local neighborhood semantic consequence on `ImpFormula P`. -/
def NbEntails (K : ∀ {W : Type w}, GeneralNbFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpFormula P))
    (φ : PaperLib.Subintuitionistic.ImpFormula P) : Prop :=
  ∀ {W : Type w} (F : GeneralNbFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, NbForces F V w ψ) → NbForces F V w φ

/-- Neighborhood consequence for `ImpFormula P` agrees with `IntFormula.NbEntails` via `toInt`. -/
@[simp, grind =]
theorem nbEntails_toInt_iff
    {K : ∀ {W : Type w}, GeneralNbFrame W → (P → Set W) → Prop}
    {Γ : Set (PaperLib.Subintuitionistic.ImpFormula P)}
    {φ : PaperLib.Subintuitionistic.ImpFormula P} :
    IntFormula.NbEntails K (PaperLib.Subintuitionistic.ImpFormula.toInt '' Γ) φ.toInt ↔
      NbEntails K Γ φ := by
  refine ⟨fun h W F V hK w hΓ ↦ ?_, fun h W F V hK w hΓ ↦ ?_⟩
  · exact (nbForces_toInt F V w φ).mp (h F V hK w fun _ ⟨ψ, hψ, heq⟩ ↦
      heq ▸ (nbForces_toInt F V w ψ).mpr (hΓ ψ hψ))
  · exact (nbForces_toInt F V w φ).mpr (h F V hK w fun ψ hψ ↦
      (nbForces_toInt F V w ψ).mp
        (hΓ ψ.toInt (Set.mem_image_of_mem PaperLib.Subintuitionistic.ImpFormula.toInt hψ)))

end NeighborhoodSemantics

end ImpFormula

namespace ImpConjFormula

section NeighborhoodSemantics

variable {P : Type u} {W : Type w}

/-- Truth set of `φ : ImpConjFormula P` in a general neighborhood frame `F` under `V`. -/
def nbTruthSet (F : GeneralNbFrame W) (V : P → Set W) :
    PaperLib.Subintuitionistic.ImpConjFormula P → Set W
  | .var p => V p
  | .and φ ψ => nbTruthSet F V φ ∩ nbTruthSet F V ψ
  | .imp φ ψ => {w : W | (nbTruthSet F V φ, nbTruthSet F V ψ) ∈ F.nb w}

/-- Neighborhood forcing on `ImpConjFormula P`. -/
def NbForces (F : GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) : Prop :=
  w ∈ nbTruthSet F V φ

/-- Truth set of `φ : ImpConjFormula P` equals `φ.toInt.nbTruthSet F V`. -/
@[simp, grind =]
theorem nbTruthSet_toInt (F : GeneralNbFrame W) (V : P → Set W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    φ.toInt.nbTruthSet F V = nbTruthSet F V φ := by
  induction φ with
  | var _ => rfl
  | and _ _ ih₁ ih₂ => simp [nbTruthSet, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [nbTruthSet, ih₁, ih₂]

/-- Neighborhood forcing of `φ : ImpConjFormula P` coincides with `φ.toInt`. -/
@[simp, grind =]
theorem nbForces_toInt (F : GeneralNbFrame W) (V : P → Set W) (w : W)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    IntFormula.NbForces F V w φ.toInt ↔ NbForces F V w φ := by
  simp [IntFormula.nbForces_def, NbForces]

/-- Under `IsAndClosed` and `IsImpClosed`, `φ.nbTruthSet F V ∈ F.admissible`. -/
theorem nbTruthSet_mem_admissible {F : GeneralNbFrame W}
    (hand : F.IsAndClosed) (himp : F.IsImpClosed) {V : P → Set W} (hV : F.IsAdmissibleVal V)
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) :
    nbTruthSet F V φ ∈ F.admissible := by
  induction φ with
  | var p => exact hV p
  | and _ _ ih₁ ih₂ => exact hand ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact himp ih₁ ih₂

/-- Local neighborhood semantic consequence on `ImpConjFormula P`. -/
def NbEntails (K : ∀ {W : Type w}, GeneralNbFrame W → (P → Set W) → Prop)
    (Γ : Set (PaperLib.Subintuitionistic.ImpConjFormula P))
    (φ : PaperLib.Subintuitionistic.ImpConjFormula P) : Prop :=
  ∀ {W : Type w} (F : GeneralNbFrame W) (V : P → Set W), K F V →
    ∀ w : W, (∀ ψ ∈ Γ, NbForces F V w ψ) → NbForces F V w φ

/-- Neighborhood consequence for `ImpConjFormula P` agrees with `IntFormula.NbEntails` via `toInt`.
-/
@[simp, grind =]
theorem nbEntails_toInt_iff
    {K : ∀ {W : Type w}, GeneralNbFrame W → (P → Set W) → Prop}
    {Γ : Set (PaperLib.Subintuitionistic.ImpConjFormula P)}
    {φ : PaperLib.Subintuitionistic.ImpConjFormula P} :
    IntFormula.NbEntails K
        (PaperLib.Subintuitionistic.ImpConjFormula.toInt '' Γ) φ.toInt ↔
      NbEntails K Γ φ := by
  refine ⟨fun h W F V hK w hΓ ↦ ?_, fun h W F V hK w hΓ ↦ ?_⟩
  · exact (nbForces_toInt F V w φ).mp (h F V hK w fun _ ⟨ψ, hψ, heq⟩ ↦
      heq ▸ (nbForces_toInt F V w ψ).mpr (hΓ ψ hψ))
  · exact (nbForces_toInt F V w φ).mpr (h F V hK w fun ψ hψ ↦
      (nbForces_toInt F V w ψ).mp
        (hΓ ψ.toInt (Set.mem_image_of_mem PaperLib.Subintuitionistic.ImpConjFormula.toInt hψ)))

end NeighborhoodSemantics

end ImpConjFormula

/-! ### The Weak Subintuitionistic Calculus $\mathsf{WF}$ and Extensions -/

/-- Standard axiom and rule extensions of the weak subintuitionistic logic $\mathsf{WF}$. -/
inductive WFExt : Type where
  /-- Transitivity `(I): (A → B) ∧ (B → C) → (A → C)`. -/
  | I
  /-- Intersection `(C): (A → B) ∧ (A → C) → (A → B ∧ C)`. -/
  | C
  /-- Union `(D): (A → C) ∧ (B → C) → (A ∨ B → C)`. -/
  | D
  /-- Upset `(\widehat{C}): (A → B ∧ C) → (A → B) ∧ (A → C)`. -/
  | cHat
  /-- Downset `(\widehat{D}): (A ∨ B → C) → (A → C) ∧ (B → C)`. -/
  | dHat
  /-- Equivalence rule `(N)`. -/
  | N
  /-- Superset equivalence rule `(N_2)`. -/
  | N2
  /-- Axiom `(N_b): (A → B) ↔ (A → A ∧ B)`. -/
  | Nb
  /-- Weak intersection `(C_W): (A → B) → (C ∧ A → C ∧ B)`. -/
  | CW
  deriving DecidableEq

/-- Semantic frame property corresponding to each `WFExt` extension. -/
def GeneralNbFrame.SatisfiesExt {W : Type w} (F : GeneralNbFrame W) : WFExt → Prop
  | .I => F.IsNbTrans
  | .C => F.IsClosedInter
  | .D => F.IsClosedUnion
  | .cHat => F.IsClosedUpset
  | .dHat => F.IsClosedDownset
  | .N => F.IsClosedEquiv
  | .N2 => F.IsClosedSupersetEquiv
  | .Nb => F.SatisfiesNb
  | .CW => F.IsClosedWeakInter

/-- Definitional unfolding of `GeneralNbFrame.SatisfiesExt`. -/
lemma GeneralNbFrame.satisfiesExt_def {W : Type w} (F : GeneralNbFrame W) (e : WFExt) :
    F.SatisfiesExt e = match e with
      | .I => F.IsNbTrans | .C => F.IsClosedInter | .D => F.IsClosedUnion
      | .cHat => F.IsClosedUpset | .dHat => F.IsClosedDownset | .N => F.IsClosedEquiv
      | .N2 => F.IsClosedSupersetEquiv | .Nb => F.SatisfiesNb | .CW => F.IsClosedWeakInter := by
  cases e <;> rfl

/-- Theoremhood `∅ ⊢_{WF+E} φ` in $\mathsf{WF}$ extended by a set `E : Set WFExt`. -/
inductive WFTheorem {P : Type u} (E : Set WFExt) : IntFormula P → Prop where
  | axD1 (a b : IntFormula P) : WFTheorem E (a.imp (a.or b))
  | axD2 (a b : IntFormula P) : WFTheorem E (b.imp (a.or b))
  | axC1 (a b : IntFormula P) : WFTheorem E ((a.and b).imp a)
  | axC2 (a b : IntFormula P) : WFTheorem E ((a.and b).imp b)
  | axDist (a b c : IntFormula P) :
      WFTheorem E ((a.and (b.or c)).imp ((a.and b).or (a.and c)))
  | axEFQ (a : IntFormula P) : WFTheorem E (IntFormula.bot.imp a)
  | axId (a : IntFormula P) : WFTheorem E (a.imp a)
  | andIntro {a b : IntFormula P} : WFTheorem E a → WFTheorem E b → WFTheorem E (a.and b)
  | mp {a b : IntFormula P} : WFTheorem E a → WFTheorem E (a.imp b) → WFTheorem E b
  | weakening {a : IntFormula P} (b : IntFormula P) : WFTheorem E a → WFTheorem E (b.imp a)
  | impConj {a b c : IntFormula P} :
      WFTheorem E (a.imp b) → WFTheorem E (a.imp c) → WFTheorem E (a.imp (b.and c))
  | disjImp {a b c : IntFormula P} :
      WFTheorem E (a.imp c) → WFTheorem E (b.imp c) → WFTheorem E ((a.or b).imp c)
  | impTrans {a b c : IntFormula P} :
      WFTheorem E (a.imp b) → WFTheorem E (b.imp c) → WFTheorem E (a.imp c)
  | impCongr {a b c d : IntFormula P} :
      WFTheorem E (a.biimp b) → WFTheorem E (c.biimp d) →
        WFTheorem E ((a.imp c).biimp (b.imp d))
  | axI (h : WFExt.I ∈ E) (a b c : IntFormula P) :
      WFTheorem E (((a.imp b).and (b.imp c)).imp (a.imp c))
  | axC (h : WFExt.C ∈ E) (a b c : IntFormula P) :
      WFTheorem E (((a.imp b).and (a.imp c)).imp (a.imp (b.and c)))
  | axD (h : WFExt.D ∈ E) (a b c : IntFormula P) :
      WFTheorem E (((a.imp c).and (b.imp c)).imp ((a.or b).imp c))
  | axCHat (h : WFExt.cHat ∈ E) (a b c : IntFormula P) :
      WFTheorem E ((a.imp (b.and c)).imp ((a.imp b).and (a.imp c)))
  | axDHat (h : WFExt.dHat ∈ E) (a b c : IntFormula P) :
      WFTheorem E (((a.or b).imp c).imp ((a.imp c).and (b.imp c)))
  | axNb (h : WFExt.Nb ∈ E) (a b : IntFormula P) :
      WFTheorem E ((a.imp b).biimp (a.imp (a.and b)))
  | axCW (h : WFExt.CW ∈ E) (a b c : IntFormula P) :
      WFTheorem E ((a.imp b).imp ((c.and a).imp (c.and b)))
  | ruleN (h : WFExt.N ∈ E) {a b c d : IntFormula P} :
      WFTheorem E (a.imp (b.or c)) → WFTheorem E (c.imp (a.or d)) →
        WFTheorem E ((a.and (c.and d)).imp b) → WFTheorem E ((a.and (c.and b)).imp d) →
        WFTheorem E ((a.imp b).biimp (c.imp d))
  | ruleN2 (h : WFExt.N2 ∈ E) {a b c d : IntFormula P} :
      WFTheorem E (c.imp (a.or d)) → WFTheorem E ((a.and (c.and b)).imp d) →
        WFTheorem E ((a.imp b).imp (c.imp d))

/-- Consequence relation `Γ ⊢_{WF+E} φ` in $\mathsf{WF} + E$. -/
inductive WFProvable {P : Type u} (E : Set WFExt) (Γ : Set (IntFormula P)) :
    IntFormula P → Prop where
  | hyp {φ : IntFormula P} : φ ∈ Γ → WFProvable E Γ φ
  | thm {φ : IntFormula P} : WFTheorem E φ → WFProvable E Γ φ
  | andIntro {a b : IntFormula P} :
      WFProvable E Γ a → WFProvable E Γ b → WFProvable E Γ (a.and b)
  | weakMP {a b : IntFormula P} :
      WFProvable E Γ a → WFTheorem E (a.imp b) → WFProvable E Γ b

private lemma eq_compl_union_of_N {W : Type w} {A B C D : Set W}
    (s1 : A ⊆ B ∪ C) (s2 : C ⊆ A ∪ D) (s3 : A ∩ (C ∩ D) ⊆ B) (s4 : A ∩ (C ∩ B) ⊆ D) :
    Aᶜ ∪ B = Cᶜ ∪ D := by
  ext w; simp only [Set.mem_union, Set.mem_compl_iff]
  constructor
  · intro h
    by_cases hc : w ∈ C
    · rcases s2 hc with ha | hd
      · rcases h with hna | hb
        · exact absurd ha hna
        · exact Or.inr (s4 ⟨ha, hc, hb⟩)
      · exact Or.inr hd
    · exact Or.inl hc
  · intro h
    by_cases ha : w ∈ A
    · rcases s1 ha with hb | hc
      · exact Or.inr hb
      · rcases h with hnc | hd
        · exact absurd hc hnc
        · exact Or.inr (s3 ⟨ha, hc, hd⟩)
    · exact Or.inl ha

private lemma subset_compl_union_of_N2 {W : Type w} {A B C D : Set W}
    (s1 : C ⊆ A ∪ D) (s2 : A ∩ (C ∩ B) ⊆ D) : Aᶜ ∪ B ⊆ Cᶜ ∪ D := by
  intro w h
  by_cases hc : w ∈ C
  · rcases s1 hc with ha | hd
    · rcases h with hna | hb
      · exact absurd ha hna
      · exact Or.inr (s2 ⟨ha, hc, hb⟩)
    · exact Or.inr hd
  · exact Or.inl hc

namespace WFTheorem

variable {P : Type u} {E E' : Set WFExt} {a b c d : IntFormula P}

/-- Monotonicity of `WFTheorem` under extension inclusion `E ⊆ E'`. -/
theorem mono (hsub : E ⊆ E') (h : WFTheorem E a) : WFTheorem E' a := by
  induction h with
  | axD1 x y => exact .axD1 x y
  | axD2 x y => exact .axD2 x y
  | axC1 x y => exact .axC1 x y
  | axC2 x y => exact .axC2 x y
  | axDist x y z => exact .axDist x y z
  | axEFQ x => exact .axEFQ x
  | axId x => exact .axId x
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | weakening y _ ih => exact .weakening y ih
  | impConj _ _ ih₁ ih₂ => exact .impConj ih₁ ih₂
  | disjImp _ _ ih₁ ih₂ => exact .disjImp ih₁ ih₂
  | impTrans _ _ ih₁ ih₂ => exact .impTrans ih₁ ih₂
  | impCongr _ _ ih₁ ih₂ => exact .impCongr ih₁ ih₂
  | axI hm x y z => exact .axI (hsub hm) x y z
  | axC hm x y z => exact .axC (hsub hm) x y z
  | axD hm x y z => exact .axD (hsub hm) x y z
  | axCHat hm x y z => exact .axCHat (hsub hm) x y z
  | axDHat hm x y z => exact .axDHat (hsub hm) x y z
  | axNb hm x y => exact .axNb (hsub hm) x y
  | axCW hm x y z => exact .axCW (hsub hm) x y z
  | ruleN hm _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .ruleN (hsub hm) ih₁ ih₂ ih₃ ih₄
  | ruleN2 hm _ _ ih₁ ih₂ => exact .ruleN2 (hsub hm) ih₁ ih₂

/-- Verum `IntFormula.top` is a theorem of `WFTheorem E`. -/
theorem top (P : Type u) : WFTheorem E (IntFormula.top : IntFormula P) := .axId IntFormula.bot

/-- Left conjunction elimination on `WFTheorem`. -/
theorem and_elim_left (h : WFTheorem E (a.and b)) : WFTheorem E a := .mp h (.axC1 a b)

/-- Right conjunction elimination on `WFTheorem`. -/
theorem and_elim_right (h : WFTheorem E (a.and b)) : WFTheorem E b := .mp h (.axC2 a b)

/-- Theorem soundness of `WFTheorem E` on full admissible general neighborhood models validating
`E`. -/
theorem nbTrueIn {W : Type w} {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible)
    {V : P → Set W} (hV : F.IsAdmissibleVal V) (hE : ∀ e ∈ E, F.SatisfiesExt e)
    (h : WFTheorem E a) : a.NbTrueIn F V := by
  induction h with
  | axD1 x y =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hx ↦ Or.inl hx
  | axD2 x y =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hy ↦ Or.inr hy
  | axC1 x y =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hx ↦ hx.1
  | axC2 x y =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hx ↦ hx.2
  | axDist x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ ⟨hx, hyz⟩ ↦
      hyz.imp (fun hy ↦ ⟨hx, hy⟩) (fun hz ↦ ⟨hx, hz⟩)
  | axEFQ x =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hf ↦ hf.elim
  | axId x =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun _ hx ↦ hx
  | andIntro _ _ ih₁ ih₂ => intro w; exact ⟨ih₁ w, ih₂ w⟩
  | mp _ _ ih₁ ih₂ =>
    intro w
    exact IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂ (ih₁ w)
  | weakening y _ ih =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w _ ↦ ih w
  | impConj _ _ ih₁ ih₂ =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hw ↦
      ⟨IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₁ hw,
       IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂ hw⟩
  | disjImp _ _ ih₁ ih₂ =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hw ↦
      hw.elim (fun h1 ↦ IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₁ h1)
        (fun h2 ↦ IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂ h2)
  | impTrans _ _ ih₁ ih₂ =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hw ↦
      IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂
        (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₁ hw)
  | @impCongr x y z u _ _ ih₁ ih₂ =>
    have h1 := (F.nb_root_iff (IntFormula.nbTruthSet_mem_admissible hfull hV x)
      (IntFormula.nbTruthSet_mem_admissible hfull hV y)).mp
      ((IntFormula.nbForces_biimp F V F.root x y).mp (ih₁ F.root)).1
    have h2 := (F.nb_root_iff (IntFormula.nbTruthSet_mem_admissible hfull hV y)
      (IntFormula.nbTruthSet_mem_admissible hfull hV x)).mp
      ((IntFormula.nbForces_biimp F V F.root x y).mp (ih₁ F.root)).2
    have h3 := (F.nb_root_iff (IntFormula.nbTruthSet_mem_admissible hfull hV z)
      (IntFormula.nbTruthSet_mem_admissible hfull hV u)).mp
      ((IntFormula.nbForces_biimp F V F.root z u).mp (ih₂ F.root)).1
    have h4 := (F.nb_root_iff (IntFormula.nbTruthSet_mem_admissible hfull hV u)
      (IntFormula.nbTruthSet_mem_admissible hfull hV z)).mp
      ((IntFormula.nbForces_biimp F V F.root z u).mp (ih₂ F.root)).2
    have hxy := Set.Subset.antisymm h1 h2
    have hzu := Set.Subset.antisymm h3 h4
    have hl := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV (φ := x.imp z) (ψ := y.imp u)
      fun w hw ↦ by simpa only [IntFormula.nbTruthSet_imp, Set.mem_ofPred_eq, hxy, hzu] using hw
    have hr := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV (φ := y.imp u) (ψ := x.imp z)
      fun w hw ↦ by simpa only [IntFormula.nbTruthSet_imp, Set.mem_ofPred_eq, hxy, hzu] using hw
    intro w
    exact (IntFormula.nbForces_biimp F V w (x.imp z) (y.imp u)).mpr ⟨hl w, hr w⟩
  | axI hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w ⟨hxy, hyz⟩ ↦
      hE .I hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y)
        (IntFormula.nbTruthSet_mem_admissible hfull hV z) hxy hyz
  | axC hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w ⟨hxy, hxz⟩ ↦
      hE .C hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y)
        (IntFormula.nbTruthSet_mem_admissible hfull hV z) hxy hxz
  | axD hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w ⟨hxz, hyz⟩ ↦
      hE .D hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV z)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y) hxz hyz
  | axCHat hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hxyz ↦
      ⟨hE .cHat hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV (y.and z))
        (IntFormula.nbTruthSet_mem_admissible hfull hV y) hxyz Set.inter_subset_left,
       hE .cHat hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV (y.and z))
        (IntFormula.nbTruthSet_mem_admissible hfull hV z) hxyz Set.inter_subset_right⟩
  | axDHat hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hxyz ↦
      ⟨hE .dHat hm w (IntFormula.nbTruthSet_mem_admissible hfull hV (x.or y))
        (IntFormula.nbTruthSet_mem_admissible hfull hV z)
        (IntFormula.nbTruthSet_mem_admissible hfull hV x) hxyz Set.subset_union_left,
       hE .dHat hm w (IntFormula.nbTruthSet_mem_admissible hfull hV (x.or y))
        (IntFormula.nbTruthSet_mem_admissible hfull hV z)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y) hxyz Set.subset_union_right⟩
  | axNb hm x y =>
    have hl := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := x.imp y) (ψ := x.imp (x.and y)) fun w hxy ↦
        (hE .Nb hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
          (IntFormula.nbTruthSet_mem_admissible hfull hV y)).mp hxy
    have hr := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := x.imp (x.and y)) (ψ := x.imp y) fun w hxy ↦
        (hE .Nb hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
          (IntFormula.nbTruthSet_mem_admissible hfull hV y)).mpr hxy
    intro w
    exact (IntFormula.nbForces_biimp F V w (x.imp y) (x.imp (x.and y))).mpr ⟨hl w, hr w⟩
  | axCW hm x y z =>
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hxy ↦ by
      have hcw := hE .CW hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y)
        (IntFormula.nbTruthSet_mem_admissible hfull hV z) hxy
      simpa only [IntFormula.nbForces_def, IntFormula.nbTruthSet_imp, IntFormula.nbTruthSet_and,
        Set.mem_ofPred_eq, Set.inter_comm] using hcw
  | @ruleN hm x y z u _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    have heq := eq_compl_union_of_N
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₁)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₃)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₄)
    have hl := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := x.imp y) (ψ := z.imp u) fun w hab ↦
        hE .N hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
          (IntFormula.nbTruthSet_mem_admissible hfull hV y)
          (IntFormula.nbTruthSet_mem_admissible hfull hV z)
          (IntFormula.nbTruthSet_mem_admissible hfull hV u) hab heq
    have hr := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := z.imp u) (ψ := x.imp y) fun w hcd ↦
        hE .N hm w (IntFormula.nbTruthSet_mem_admissible hfull hV z)
          (IntFormula.nbTruthSet_mem_admissible hfull hV u)
          (IntFormula.nbTruthSet_mem_admissible hfull hV x)
          (IntFormula.nbTruthSet_mem_admissible hfull hV y) hcd heq.symm
    intro w
    exact (IntFormula.nbForces_biimp F V w (x.imp y) (z.imp u)).mpr ⟨hl w, hr w⟩
  | @ruleN2 hm x y z u _ _ ih₁ ih₂ =>
    have hsub := subset_compl_union_of_N2
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₁)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV ih₂)
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hab ↦
      hE .N2 hm w (IntFormula.nbTruthSet_mem_admissible hfull hV x)
        (IntFormula.nbTruthSet_mem_admissible hfull hV y)
        (IntFormula.nbTruthSet_mem_admissible hfull hV z)
        (IntFormula.nbTruthSet_mem_admissible hfull hV u) hab hsub

end WFTheorem

namespace WFProvable

variable {P : Type u} {E E' : Set WFExt} {Γ Δ : Set (IntFormula P)} {φ : IntFormula P}

/-- Monotonicity of `WFProvable` under extension inclusion and hypothesis inclusion. -/
theorem mono (hE : E ⊆ E') (hΓ : Γ ⊆ Δ) (h : WFProvable E Γ φ) : WFProvable E' Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hΓ hm)
  | thm ht => exact .thm (ht.mono hE)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | weakMP _ ht ih => exact .weakMP ih (ht.mono hE)

/-- `WFProvable E ∅ φ` holds if and only if `WFTheorem E φ`. -/
theorem empty_iff : WFProvable E ∅ φ ↔ WFTheorem E φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ .thm h⟩
  induction h with
  | hyp hm => exact hm.elim
  | thm ht => exact ht
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | weakMP _ ht ih => exact .mp ih ht

/-- Semantic soundness of `WFProvable E` on full admissible general neighborhood models validating
`E`. -/
theorem nbEntails {W : Type w} {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible)
    {V : P → Set W} (hV : F.IsAdmissibleVal V) (hE : ∀ e ∈ E, F.SatisfiesExt e)
    (h : WFProvable E Γ φ) (w : W) (hΓ : ∀ ψ ∈ Γ, IntFormula.NbForces F V w ψ) :
    IntFormula.NbForces F V w φ := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | thm ht => exact ht.nbTrueIn hfull hV hE w
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | weakMP _ ht ih =>
    exact IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV (ht.nbTrueIn hfull hV hE) ih

end WFProvable

section RuleEquivalences

variable {P : Type u} {E : Set WFExt}

/-- Left covariant lifting rule in `WFTheorem`: from `⊢ A → B` infer `⊢ (C → A) → (C → B)` under
`(\widehat{C})`. -/
theorem wfTheorem_iL_of_cHat (hc : WFExt.cHat ∈ E) {a b : IntFormula P} (c : IntFormula P)
    (hab : WFTheorem E (a.imp b)) : WFTheorem E ((c.imp a).imp (c.imp b)) := by
  have ha1 : WFTheorem E (a.biimp (a.and b)) :=
    .andIntro (.impConj (.axId a) hab) (.axC1 a b)
  have hcc : WFTheorem E (c.biimp c) := .andIntro (.axId c) (.axId c)
  have h1 : WFTheorem E ((c.imp a).imp (c.imp (a.and b))) :=
    (WFTheorem.impCongr hcc ha1).and_elim_left
  have h2 : WFTheorem E ((c.imp (a.and b)).imp (c.imp b)) :=
    .impTrans (.axCHat hc c a b) (.axC2 (c.imp a) (c.imp b))
  exact .impTrans h1 h2

/-- Right contravariant lifting rule in `WFTheorem`: from `⊢ A → B` infer `⊢ (B → C) → (A → C)`
under `(\widehat{D})`. -/
theorem wfTheorem_iR_of_dHat (hd : WFExt.dHat ∈ E) {a b : IntFormula P} (c : IntFormula P)
    (hab : WFTheorem E (a.imp b)) : WFTheorem E ((b.imp c).imp (a.imp c)) := by
  have hb1 : WFTheorem E (b.biimp (a.or b)) :=
    .andIntro (.axD2 a b) (.disjImp hab (.axId b))
  have hcc : WFTheorem E (c.biimp c) := .andIntro (.axId c) (.axId c)
  have h1 : WFTheorem E ((b.imp c).imp ((a.or b).imp c)) :=
    (WFTheorem.impCongr hb1 hcc).and_elim_left
  have h2 : WFTheorem E (((a.or b).imp c).imp (a.imp c)) :=
    .impTrans (.axDHat hd a b c) (.axC1 (a.imp c) (b.imp c))
  exact .impTrans h1 h2

end RuleEquivalences

section NeighborhoodCorrespondence

variable {P : Type u} {W : Type w}

private noncomputable def threeVal (p q : P) (X Y Z : Set W) (s : P) : Set W :=
  let _ := Classical.propDecidable (s = p)
  let _ := Classical.propDecidable (s = q)
  if s = p then X else if s = q then Y else Z

private lemma threeVal_admissible {F : GeneralNbFrame W} (p q : P) {X Y Z : Set W}
    (hX : X ∈ F.admissible) (hY : Y ∈ F.admissible) (hZ : Z ∈ F.admissible) :
    F.IsAdmissibleVal (threeVal p q X Y Z) := by
  intro s; dsimp [threeVal]; split_ifs <;> assumption

private lemma threeVal_fst (p q : P) (X Y Z : Set W) : threeVal p q X Y Z p = X := by
  simp [threeVal]

private lemma threeVal_snd {p q : P} (hpq : p ≠ q) (X Y Z : Set W) :
    threeVal p q X Y Z q = Y := by
  simp [threeVal, hpq.symm]

private lemma threeVal_thd {p q r : P} (hpr : p ≠ r) (hqr : q ≠ r) (X Y Z : Set W) :
    threeVal p q X Y Z r = Z := by
  simp [threeVal, hpr.symm, hqr.symm]

/-- Under full admissibility, `(C)` holds on `F` iff axiom `(C)` is valid on admissible models
(assuming 3 distinct variables). -/
theorem isClosedInter_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedInter ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, (((a.imp b).and (a.imp c)).imp (a.imp (b.and c))).NbTrueIn F V := by
  refine ⟨fun hc V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.C})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hc)
    (.axC (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy hxz ↦ ?_⟩
  let V := threeVal p q X Y Z
  have hV := threeVal_admissible p q hX hY hZ
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hmem : w ∈ IntFormula.nbTruthSet F V
      (((IntFormula.var p).imp (.var q)).and ((IntFormula.var p).imp (.var r))) := by
    simp [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, hxy, hxz]
  simpa [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr] using hv hmem

/-- Under full admissibility, `(D)` holds on `F` iff axiom `(D)` is valid on admissible models. -/
theorem isClosedUnion_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedUnion ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, (((a.imp c).and (b.imp c)).imp ((a.or b).imp c)).NbTrueIn F V := by
  refine ⟨fun hd V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.D})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hd)
    (.axD (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy hzy ↦ ?_⟩
  let V := threeVal p q X Z Y
  have hV := threeVal_admissible p q hX hZ hY
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hmem : w ∈ IntFormula.nbTruthSet F V
      (((IntFormula.var p).imp (.var r)).and ((IntFormula.var q).imp (.var r))) := by
    simp [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, hxy, hzy]
  simpa [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr] using hv hmem

/-- Under full admissibility, `(I)` holds on `F` iff axiom `(I)` is valid on admissible models. -/
theorem isNbTrans_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsNbTrans ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, (((a.imp b).and (b.imp c)).imp (a.imp c)).NbTrueIn F V := by
  refine ⟨fun hi V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.I})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hi)
    (.axI (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy hyz ↦ ?_⟩
  let V := threeVal p q X Y Z
  have hV := threeVal_admissible p q hX hY hZ
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hmem : w ∈ IntFormula.nbTruthSet F V
      (((IntFormula.var p).imp (.var q)).and ((IntFormula.var q).imp (.var r))) := by
    simp [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, hxy, hyz]
  simpa [V, threeVal_fst, threeVal_thd hpr hqr] using hv hmem

/-- Under full admissibility, `(\widehat{C})` holds on `F` iff axiom `(\widehat{C})` is valid. -/
theorem isClosedUpset_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedUpset ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, ((a.imp (b.and c)).imp ((a.imp b).and (a.imp c))).NbTrueIn F V := by
  refine ⟨fun hc V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.cHat})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hc)
    (.axCHat (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy hyz ↦ ?_⟩
  let V := threeVal p q X Y Z
  have hV := threeVal_admissible p q hX hY hZ
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hy_eq : Y ∩ Z = Y := Set.inter_eq_left.mpr hyz
  have hmem : w ∈ IntFormula.nbTruthSet F V
      ((IntFormula.var p).imp ((IntFormula.var q).and (IntFormula.var r))) := by
    simp [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, hy_eq, hxy]
  have hres := hv hmem
  simpa [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr] using hres.2

/-- Under full admissibility, `(\widehat{D})` holds on `F` iff axiom `(\widehat{D})` is valid. -/
theorem isClosedDownset_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedDownset ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, (((a.or b).imp c).imp ((a.imp c).and (b.imp c))).NbTrueIn F V := by
  refine ⟨fun hd V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.dHat})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hd)
    (.axDHat (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy hzx ↦ ?_⟩
  let V := threeVal p q Z X Y
  have hV := threeVal_admissible p q hZ hX hY
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hx_eq : Z ∪ X = X := Set.union_eq_right.mpr hzx
  have hmem : w ∈ IntFormula.nbTruthSet F V
      (((IntFormula.var p).or (IntFormula.var q)).imp (IntFormula.var r)) := by
    simp [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, hx_eq, hxy]
  have hres := hv hmem
  simpa [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr] using hres.1

/-- Under full admissibility, `(N_b)` holds on `F` iff axiom `(N_b)` is valid. -/
theorem satisfiesNb_iff_valid (p q : P) (hpq : p ≠ q) {F : GeneralNbFrame W}
    (hfull : F.IsFullAdmissible) :
    F.SatisfiesNb ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b : IntFormula P, ((a.imp b).biimp (a.imp (a.and b))).NbTrueIn F V := by
  classical
  refine ⟨fun hnb V hV a b ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.Nb})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hnb)
    (.axNb (Set.mem_singleton _) a b), fun h w X Y hX hY ↦ ?_⟩
  let V : P → Set W := fun s ↦ if s = p then X else Y
  have hV : F.IsAdmissibleVal V := fun s ↦ by dsimp [V]; split_ifs <;> assumption
  have hp : V p = X := by simp [V]
  have hq : V q = Y := by simp [V, hpq.symm]
  have hv := (IntFormula.nbForces_biimp F V F.root
    ((IntFormula.var p).imp (.var q))
    ((IntFormula.var p).imp ((IntFormula.var p).and (.var q)))).mp
    (h V hV (.var p) (.var q) F.root)
  have h1 := (F.nb_root_iff
    (IntFormula.nbTruthSet_mem_admissible hfull hV ((IntFormula.var p).imp (.var q)))
    (IntFormula.nbTruthSet_mem_admissible hfull hV
      ((IntFormula.var p).imp ((IntFormula.var p).and (.var q))))).mp hv.1
  have h2 := (F.nb_root_iff
    (IntFormula.nbTruthSet_mem_admissible hfull hV
      ((IntFormula.var p).imp ((IntFormula.var p).and (.var q))))
    (IntFormula.nbTruthSet_mem_admissible hfull hV ((IntFormula.var p).imp (.var q)))).mp hv.2
  constructor
  · intro hxy; exact by simpa [hp, hq] using h1 (by simpa [hp, hq] using hxy)
  · intro hxy; exact by simpa [hp, hq] using h2 (by simpa [hp, hq] using hxy)

/-- Under full admissibility, `(C_W)` holds on `F` iff axiom `(C_W)` is valid. -/
theorem isClosedWeakInter_iff_valid (p q r : P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedWeakInter ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c : IntFormula P, ((a.imp b).imp ((c.and a).imp (c.and b))).NbTrueIn F V := by
  refine ⟨fun hcw V hV a b c ↦ WFTheorem.nbTrueIn hfull hV (E := {WFExt.CW})
    (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; exact he ▸ hcw)
    (.axCW (Set.mem_singleton _) a b c), fun h w X Y Z hX hY hZ hxy ↦ ?_⟩
  let V := threeVal p q X Y Z
  have hV := threeVal_admissible p q hX hY hZ
  have hv := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
    (h V hV (.var p) (.var q) (.var r))
  have hmem : w ∈ IntFormula.nbTruthSet F V ((IntFormula.var p).imp (IntFormula.var q)) := by
    simp [V, threeVal_fst, threeVal_snd hpq, hxy]
  have hres := hv hmem
  simpa [V, threeVal_fst, threeVal_snd hpq, threeVal_thd hpr hqr, Set.inter_comm] using hres

/-- Under full admissibility, `(N)` holds on `F` iff rule `(N)` is sound on admissible models. -/
theorem isClosedEquiv_iff_ruleValid (p q r s : P)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedEquiv ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c d : IntFormula P,
          (a.imp (b.or c)).NbTrueIn F V → (c.imp (a.or d)).NbTrueIn F V →
            ((a.and (c.and d)).imp b).NbTrueIn F V → ((a.and (c.and b)).imp d).NbTrueIn F V →
            ((a.imp b).biimp (c.imp d)).NbTrueIn F V := by
  classical
  refine ⟨fun hn V hV a b c d h1 h2 h3 h4 ↦ ?_, fun h w X Y X' Y' hX hY hX' hY' hxy heq ↦ ?_⟩
  · have he := eq_compl_union_of_N
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h1)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h2)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h3)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h4)
    have hl := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := a.imp b) (ψ := c.imp d) fun w hab ↦
        hn w (IntFormula.nbTruthSet_mem_admissible hfull hV a)
          (IntFormula.nbTruthSet_mem_admissible hfull hV b)
          (IntFormula.nbTruthSet_mem_admissible hfull hV c)
          (IntFormula.nbTruthSet_mem_admissible hfull hV d) hab he
    have hr := IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV
      (φ := c.imp d) (ψ := a.imp b) fun w hcd ↦
        hn w (IntFormula.nbTruthSet_mem_admissible hfull hV c)
          (IntFormula.nbTruthSet_mem_admissible hfull hV d)
          (IntFormula.nbTruthSet_mem_admissible hfull hV a)
          (IntFormula.nbTruthSet_mem_admissible hfull hV b) hcd he.symm
    intro w
    exact (IntFormula.nbForces_biimp F V w (a.imp b) (c.imp d)).mpr ⟨hl w, hr w⟩
  · let V : P → Set W := fun t ↦ if t = p then X else if t = q then Y else if t = r then X' else Y'
    have hV : F.IsAdmissibleVal V := fun t ↦ by dsimp [V]; split_ifs <;> assumption
    have hp : V p = X := by simp [V]
    have hq : V q = Y := by simp [V, hpq.symm]
    have hr : V r = X' := by simp [V, hpr.symm, hqr.symm]
    have hs : V s = Y' := by simp [V, hps.symm, hqs.symm, hrs.symm]
    have h1 : ((IntFormula.var p).imp ((IntFormula.var q).or (IntFormula.var r))).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x hx ↦ by
        simp only [IntFormula.nbTruthSet_var, IntFormula.nbTruthSet_or, hp, hq, hr] at hx ⊢
        by_cases hx' : x ∈ X'
        · exact Or.inr hx'
        · rcases (Set.ext_iff.mp heq x).mpr (Or.inl hx') with hnx | hy
          · exact absurd hx hnx
          · exact Or.inl hy
    have h2 : ((IntFormula.var r).imp ((IntFormula.var p).or (IntFormula.var s))).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x hx' ↦ by
        simp only [IntFormula.nbTruthSet_var, IntFormula.nbTruthSet_or, hp, hr, hs] at hx' ⊢
        by_cases hx : x ∈ X
        · exact Or.inl hx
        · rcases (Set.ext_iff.mp heq x).mp (Or.inl hx) with hnx' | hy'
          · exact absurd hx' hnx'
          · exact Or.inr hy'
    have h3 : (((IntFormula.var p).and ((IntFormula.var r).and (IntFormula.var s))).imp
        (IntFormula.var q)).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x ⟨hx, hx', hy'⟩ ↦ by
        simp only [IntFormula.nbTruthSet_var, hp, hq, hr, hs] at hx hx' hy' ⊢
        rcases (Set.ext_iff.mp heq x).mpr (Or.inr hy') with hnx | hy
        · exact absurd hx hnx
        · exact hy
    have h4 : (((IntFormula.var p).and ((IntFormula.var r).and (IntFormula.var q))).imp
        (IntFormula.var s)).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x ⟨hx, hx', hy⟩ ↦ by
        simp only [IntFormula.nbTruthSet_var, hp, hq, hr, hs] at hx hx' hy ⊢
        rcases (Set.ext_iff.mp heq x).mp (Or.inr hy) with hnx' | hy'
        · exact absurd hx' hnx'
        · exact hy'
    have hbi := (IntFormula.nbForces_biimp F V F.root
      ((IntFormula.var p).imp (.var q)) ((IntFormula.var r).imp (.var s))).mp
      (h V hV (.var p) (.var q) (.var r) (.var s) h1 h2 h3 h4 F.root)
    have hsub := (F.nb_root_iff
      (IntFormula.nbTruthSet_mem_admissible hfull hV ((IntFormula.var p).imp (.var q)))
      (IntFormula.nbTruthSet_mem_admissible hfull hV ((IntFormula.var r).imp (.var s)))).mp hbi.1
    exact by simpa [hp, hq, hr, hs] using hsub (by simpa [hp, hq] using hxy)

/-- Under full admissibility, `(N_2)` holds on `F` iff rule `(N_2)` is sound on admissible
models. -/
theorem isClosedSupersetEquiv_iff_ruleValid (p q r s : P)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {F : GeneralNbFrame W} (hfull : F.IsFullAdmissible) :
    F.IsClosedSupersetEquiv ↔
      ∀ (V : P → Set W), F.IsAdmissibleVal V →
        ∀ a b c d : IntFormula P,
          (c.imp (a.or d)).NbTrueIn F V → ((a.and (c.and b)).imp d).NbTrueIn F V →
            ((a.imp b).imp (c.imp d)).NbTrueIn F V := by
  classical
  refine ⟨fun hn2 V hV a b c d h1 h2 ↦ ?_, fun h w X Y X' Y' hX hY hX' hY' hxy hsub ↦ ?_⟩
  · have hsub := subset_compl_union_of_N2
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h1)
      (IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV h2)
    exact IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun w hab ↦
      hn2 w (IntFormula.nbTruthSet_mem_admissible hfull hV a)
        (IntFormula.nbTruthSet_mem_admissible hfull hV b)
        (IntFormula.nbTruthSet_mem_admissible hfull hV c)
        (IntFormula.nbTruthSet_mem_admissible hfull hV d) hab hsub
  · let V : P → Set W := fun t ↦ if t = p then X else if t = q then Y else if t = r then X' else Y'
    have hV : F.IsAdmissibleVal V := fun t ↦ by dsimp [V]; split_ifs <;> assumption
    have hp : V p = X := by simp [V]
    have hq : V q = Y := by simp [V, hpq.symm]
    have hr : V r = X' := by simp [V, hpr.symm, hqr.symm]
    have hs : V s = Y' := by simp [V, hps.symm, hqs.symm, hrs.symm]
    have h1 : ((IntFormula.var r).imp ((IntFormula.var p).or (IntFormula.var s))).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x hx' ↦ by
        simp only [IntFormula.nbTruthSet_var, IntFormula.nbTruthSet_or, hp, hr, hs] at hx' ⊢
        by_cases hx : x ∈ X
        · exact Or.inl hx
        · rcases hsub (Or.inl hx) with hnx' | hy'
          · exact absurd hx' hnx'
          · exact Or.inr hy'
    have h2 : (((IntFormula.var p).and ((IntFormula.var r).and (IntFormula.var q))).imp
        (IntFormula.var s)).NbTrueIn F V :=
      IntFormula.nbTrueIn_imp_of_nbTruthSet_subset hfull hV fun x ⟨hx, hx', hy⟩ ↦ by
        simp only [IntFormula.nbTruthSet_var, hp, hq, hr, hs] at hx hx' hy ⊢
        rcases hsub (Or.inr hy) with hnx' | hy'
        · exact absurd hx' hnx'
        · exact hy'
    have res := IntFormula.nbTruthSet_subset_of_nbTrueIn_imp hfull hV
      (h V hV (.var p) (.var q) (.var r) (.var s) h1 h2)
    exact by simpa [hp, hq, hr, hs] using res (by simpa [hp, hq] using hxy)

end NeighborhoodCorrespondence

section Witnesses

/-- Concrete two-world standard neighborhood frame validating all subsets `X ⊆ Y`. -/
def subsetTwoNbFrame : NbFrame Bool where
  root := false
  nb _ := {p | p.1 ⊆ p.2}
  subset_nb _ _ _ h := h
  nb_root_iff := Iff.rfl

/-- `subsetTwoNbFrame.toGeneralNbFrame` satisfies all nine closure properties, demonstrating joint
consistency. -/
theorem subsetTwoNbFrame_satisfiesExt (e : WFExt) :
    subsetTwoNbFrame.toGeneralNbFrame.SatisfiesExt e := by
  cases e <;> dsimp [GeneralNbFrame.SatisfiesExt, subsetTwoNbFrame,
    GeneralNbFrame.IsNbTrans, GeneralNbFrame.IsClosedInter, GeneralNbFrame.IsClosedUnion,
    GeneralNbFrame.IsClosedUpset, GeneralNbFrame.IsClosedDownset, GeneralNbFrame.IsClosedEquiv,
    GeneralNbFrame.IsClosedSupersetEquiv, GeneralNbFrame.SatisfiesNb,
    GeneralNbFrame.IsClosedWeakInter, NbFrame.toGeneralNbFrame]
  · intro _ _ _ _ _ _ _ h1 h2; exact h1.trans h2
  · intro _ _ _ _ _ _ _ h1 h2; exact Set.subset_inter h1 h2
  · intro _ _ _ _ _ _ _ h1 h2; exact Set.union_subset h1 h2
  · intro _ _ _ _ _ _ _ h1 h2; exact h1.trans h2
  · intro _ _ _ _ _ _ _ h1 h2; exact h2.trans h1
  · intro _ X Y X' Y' _ _ _ _ hxy heq x hx'
    by_contra hny'
    have hx : x ∈ X := by
      by_contra hnx
      rcases (Set.ext_iff.mp heq x).mp (Or.inl hnx) with hnx' | hy'
      exacts [hnx' hx', hny' hy']
    rcases (Set.ext_iff.mp heq x).mp (Or.inr (hxy hx)) with hnx' | hy'
    exacts [hnx' hx', hny' hy']
  · intro _ X Y X' Y' _ _ _ _ hxy hsub x hx'
    by_contra hny'
    have hx : x ∈ X := by
      by_contra hnx
      rcases hsub (Or.inl hnx) with hnx' | hy'
      exacts [hnx' hx', hny' hy']
    rcases hsub (Or.inr (hxy hx)) with hnx' | hy'
    exacts [hnx' hx', hny' hy']
  · intro _ X Y _ _; exact ⟨fun h x hx ↦ ⟨hx, h hx⟩, fun h ↦ h.trans Set.inter_subset_right⟩
  · intro _ X Y Z _ _ _ hxy; exact Set.inter_subset_inter_left Z hxy

end Witnesses

end Subintuitionistic

