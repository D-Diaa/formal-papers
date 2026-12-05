module

public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.SetTheory.Descriptive.KunenMartin
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Cantor Powersets and Characteristic Product Topologies

For any type `X`, the characteristic bijection identifying each subset `A : Set X` with its
characteristic function `X → Bool` transports the Tychonoff product topology of discrete `Bool`
onto the powerset, modelled here as `TopologicalSpace.cantorPowerset X` and its canonical type
synonym `TopologicalSpace.CantorPowerset X`. Under this topology, membership evaluation at any
point `x : X` is clopen, filter and sequential convergence reduce to eventual pointwise
stabilization of membership, the Boolean algebra operations and symmetric-difference group law are
continuous on a compact zero-dimensional Hausdorff space, and countable base types yield Polish and
standard Borel spaces (homeomorphic to `ℕ → Bool` when `X` is countably infinite).

## Main declarations

- `TopologicalSpace.cantorPowerset`, `TopologicalSpace.CantorPowerset`,
  `TopologicalSpace.CantorPowerset.charIndicator`, `TopologicalSpace.CantorPowerset.charHomeomorph`,
  `TopologicalSpace.CantorPowerset.complHomeomorph`, `TopologicalSpace.CantorPowerset.posEval`,
  `TopologicalSpace.CantorPowerset.negEval`, `TopologicalSpace.CantorPowerset.elemCylinder`:
  Cantor powerset topology, complete Boolean algebra carrier, characteristic and complementation
  homeomorphisms, evaluation sets, and elementary cylinders.
- `TopologicalSpace.CantorPowerset.eq_generateFrom_posEval_negEval`,
  `TopologicalSpace.CantorPowerset.isTopologicalBasis_elemCylinder`,
  `TopologicalSpace.CantorPowerset.continuous_iff_forall_isClopen`,
  `TopologicalSpace.CantorPowerset.tendsto_iff_forall_eventually_mem_iff`,
  `TopologicalSpace.CantorPowerset.tendsto_atTop_iff_forall_eventually_mem_iff`,
  `TopologicalSpace.CantorPowerset.instPolishSpace`,
  `TopologicalSpace.CantorPowerset.measurableEquivSet`,
  `TopologicalSpace.CantorPowerset.homeomorphCantorOfEquiv`,
  `TopologicalSpace.CantorPowerset.not_isOpen_singleton`: subbasis, clopen cylinder basis,
  pointwise continuity and convergence criteria, compactness, zero-dimensionality, Baire property,
  Polish and standard Borel structure for countable `X`, and Cantor homeomorphism for countably
  infinite `X`.
- `TopologicalSpace.CantorPowerset.continuous_sup`,
  `TopologicalSpace.CantorPowerset.continuous_inf`,
  `TopologicalSpace.CantorPowerset.continuous_sdiff`,
  `TopologicalSpace.CantorPowerset.continuous_symmDiff`, `TopologicalSpace.SymmDiffPowerset`,
  `TopologicalSpace.CantorPowerset.preimageMap`,
  `TopologicalSpace.CantorPowerset.preimageCompleteLatticeHom`,
  `TopologicalSpace.CantorPowerset.isQuotientMap_preimageMap`,
  `TopologicalSpace.CantorPowerset.isClosedEmbedding_preimageMap`: continuity of binary Boolean
  operations, compact Hausdorff exponent-`2` symmetric-difference group, and contravariant pullback
  morphisms.
-/

@[expose] public section

open Filter Function MeasureTheory Order Set Topology
open scoped symmDiff

namespace TopologicalSpace

/-! ### Carrier, Boolean Algebra, and Characteristic Homeomorphism -/

/-- The Cantor powerset topology on `Set X`, defined as the initial topology induced from the
Tychonoff product `X → Bool` (with discrete `Bool`) along the classical characteristic map. -/
@[instance_reducible]
noncomputable def cantorPowerset (X : Type*) : TopologicalSpace (Set X) :=
  TopologicalSpace.induced
    (fun (A : Set X) (x : X) ↦ @decide (x ∈ A) (Classical.propDecidable (x ∈ A)))
    Pi.topologicalSpace

/-- Definitional formula for `TopologicalSpace.cantorPowerset`. -/
theorem cantorPowerset_def (X : Type*) :
    cantorPowerset X =
      TopologicalSpace.induced
        (fun (A : Set X) (x : X) ↦ @decide (x ∈ A) (Classical.propDecidable (x ∈ A)))
        Pi.topologicalSpace :=
  rfl

/-- Type synonym for `Set X` equipped with the Cantor powerset topology `cantorPowerset X` and its
Borel `σ`-algebra. -/
def CantorPowerset (X : Type*) : Type _ := Set X

namespace CantorPowerset

section CarrierAndBooleanAlgebra

variable {X : Type*}

/-- Canonical equivalence from `Set X` to `CantorPowerset X`. -/
def ofSet : Set X ≃ CantorPowerset X := Equiv.refl _

/-- Canonical equivalence from `CantorPowerset X` to `Set X`. -/
def toSet : CantorPowerset X ≃ Set X := Equiv.refl _

/-- Membership and subset coercion on `CantorPowerset X` viewing elements as subsets of `X`. -/
instance instSetLike : SetLike (CantorPowerset X) X where
  coe := toSet
  coe_injective := toSet.injective

@[simp] theorem toSet_eq_coe (A : CantorPowerset X) : toSet A = (A : Set X) := rfl

@[simp] theorem ofSet_symm : (ofSet (X := X)).symm = toSet := rfl

@[simp] theorem toSet_symm : (toSet (X := X)).symm = ofSet := rfl

@[simp, grind =] theorem coe_ofSet (s : Set X) : ((ofSet s : CantorPowerset X) : Set X) = s := rfl

@[simp, grind =] theorem ofSet_coe (A : CantorPowerset X) : ofSet (A : Set X) = A := rfl

@[simp, grind =] theorem mem_ofSet {s : Set X} {x : X} : x ∈ ofSet s ↔ x ∈ s := Iff.rfl

/-- Extensionality for elements of `CantorPowerset X`. -/
@[ext]
theorem ext {A B : CantorPowerset X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Complete Boolean algebra structure on `CantorPowerset X` transported from `Set X`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (CantorPowerset X) :=
  inferInstanceAs (CompleteBooleanAlgebra (Set X))

/-- Order-inclusion compatibility on `CantorPowerset X`. -/
instance instIsConcreteLE : IsConcreteLE (CantorPowerset X) X where le_iff := Iff.rfl

/-- Order isomorphism between `Set X` and `CantorPowerset X`. -/
def ofSetOrderIso : Set X ≃o CantorPowerset X where
  toEquiv := ofSet
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_ofSetOrderIso (s : Set X) : (ofSetOrderIso s : CantorPowerset X) = ofSet s :=
  rfl

@[simp] theorem ofSetOrderIso_symm_apply (A : CantorPowerset X) :
    ofSetOrderIso.symm A = (A : Set X) := rfl

@[simp, grind =] theorem coe_bot : SetLike.coe (⊥ : CantorPowerset X) = (∅ : Set X) := rfl

@[simp, grind =] theorem coe_top : SetLike.coe (⊤ : CantorPowerset X) = (univ : Set X) := rfl

@[simp, grind =] theorem coe_sup (A B : CantorPowerset X) :
    SetLike.coe (A ⊔ B) = SetLike.coe A ∪ SetLike.coe B := rfl

@[simp, grind =] theorem coe_inf (A B : CantorPowerset X) :
    SetLike.coe (A ⊓ B) = SetLike.coe A ∩ SetLike.coe B := rfl

@[simp, grind =] theorem coe_compl (A : CantorPowerset X) :
    SetLike.coe (Aᶜ) = (SetLike.coe A)ᶜ := rfl

@[simp, grind =] theorem coe_sdiff (A B : CantorPowerset X) :
    SetLike.coe (A \ B) = SetLike.coe A \ SetLike.coe B := rfl

@[simp, grind =] theorem coe_himp (A B : CantorPowerset X) :
    SetLike.coe (A ⇨ B) = SetLike.coe A ⇨ SetLike.coe B := rfl

@[simp, grind =] theorem coe_symmDiff (A B : CantorPowerset X) :
    SetLike.coe (A ∆ B) = SetLike.coe A ∆ SetLike.coe B := rfl

@[simp, grind =] theorem coe_sSup (S : Set (CantorPowerset X)) :
    SetLike.coe (sSup S) = ⋃ A ∈ S, SetLike.coe A := sUnion_eq_biUnion

@[simp, grind =] theorem coe_sInf (S : Set (CantorPowerset X)) :
    SetLike.coe (sInf S) = ⋂ A ∈ S, SetLike.coe A := sInter_eq_biInter

@[simp, grind =] theorem coe_iSup {ι : Sort*} (f : ι → CantorPowerset X) :
    SetLike.coe (⨆ i, f i) = ⋃ i, SetLike.coe (f i) := rfl

@[simp, grind =] theorem coe_iInf {ι : Sort*} (f : ι → CantorPowerset X) :
    SetLike.coe (⨅ i, f i) = ⋂ i, SetLike.coe (f i) := rfl

@[simp, grind =] theorem mem_bot {x : X} : x ∈ (⊥ : CantorPowerset X) ↔ False := Iff.rfl

@[simp, grind =] theorem mem_top {x : X} : x ∈ (⊤ : CantorPowerset X) ↔ True := Iff.rfl

@[simp, grind =] theorem mem_sup {A B : CantorPowerset X} {x : X} :
    x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

@[simp, grind =] theorem mem_inf {A B : CantorPowerset X} {x : X} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

@[simp, grind =] theorem mem_compl_iff {A : CantorPowerset X} {x : X} : x ∈ Aᶜ ↔ x ∉ A := Iff.rfl

@[simp, grind =] theorem mem_sdiff {A B : CantorPowerset X} {x : X} :
    x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := Iff.rfl

@[simp, grind =] theorem mem_symmDiff {A B : CantorPowerset X} {x : X} :
    x ∈ A ∆ B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := Set.mem_symmDiff

@[simp, grind =] theorem mem_sSup {S : Set (CantorPowerset X)} {x : X} :
    x ∈ sSup S ↔ ∃ A ∈ S, x ∈ A := by
  change x ∈ ⋃₀ (S : Set (Set X)) ↔ ∃ A ∈ S, x ∈ A; exact Set.mem_sUnion

@[simp, grind =] theorem mem_sInf {S : Set (CantorPowerset X)} {x : X} :
    x ∈ sInf S ↔ ∀ A ∈ S, x ∈ A := by
  change x ∈ ⋂₀ (S : Set (Set X)) ↔ ∀ A ∈ S, x ∈ A; exact Set.mem_sInter

@[simp, grind =] theorem mem_iSup {ι : Sort*} {f : ι → CantorPowerset X} {x : X} :
    x ∈ ⨆ i, f i ↔ ∃ i, x ∈ f i := by
  change x ∈ ⋃ i, SetLike.coe (f i) ↔ ∃ i, x ∈ f i; exact Set.mem_iUnion

@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → CantorPowerset X} {x : X} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  change x ∈ ⋂ i, SetLike.coe (f i) ↔ ∀ i, x ∈ f i; exact Set.mem_iInter

end CarrierAndBooleanAlgebra

section TopologyAndHomeomorphisms

/-- Cantor powerset topology on `CantorPowerset X`. -/
noncomputable instance instTopologicalSpace (X : Type*) : TopologicalSpace (CantorPowerset X) :=
  cantorPowerset X

/-- Borel `σ`-algebra on `CantorPowerset X` generated by its Cantor powerset topology. -/
noncomputable instance instMeasurableSpace (X : Type*) : MeasurableSpace (CantorPowerset X) :=
  borel (CantorPowerset X)

/-- `CantorPowerset X` carries the Borel `σ`-algebra of its Cantor powerset topology. -/
instance instBorelSpace (X : Type*) : BorelSpace (CantorPowerset X) := ⟨rfl⟩

/-- Classical Boolean characteristic function `X → Bool` of `A : CantorPowerset X`. -/
noncomputable def charIndicator {X : Type*} (A : CantorPowerset X) (x : X) : Bool :=
  @decide (x ∈ A) (Classical.propDecidable (x ∈ A))

/-- Definitional formula for `charIndicator`. -/
theorem charIndicator_def {X : Type*} (A : CantorPowerset X) (x : X) :
    charIndicator A x = @decide (x ∈ A) (Classical.propDecidable (x ∈ A)) := rfl

@[simp, grind =] theorem charIndicator_eq_true_iff {X : Type*} {A : CantorPowerset X} {x : X} :
    charIndicator A x = true ↔ x ∈ A := by simp [charIndicator]

@[simp, grind =] theorem charIndicator_eq_false_iff {X : Type*} {A : CantorPowerset X} {x : X} :
    charIndicator A x = false ↔ x ∉ A := by simp [charIndicator]

/-- Characteristic equivalence between `CantorPowerset X` and `X → Bool`. -/
noncomputable def charEquiv (X : Type*) : CantorPowerset X ≃ (X → Bool) where
  toFun := charIndicator
  invFun φ := ofSet {x : X | φ x = true}
  left_inv A := by ext x; rw [mem_ofSet, Set.mem_ofPred_eq, charIndicator_eq_true_iff]
  right_inv φ := by
    funext x; cases h : φ x
    · rw [charIndicator_eq_false_iff, mem_ofSet, Set.mem_ofPred_eq, h]; exact Bool.false_ne_true
    · rw [charIndicator_eq_true_iff, mem_ofSet, Set.mem_ofPred_eq, h]

/-- The characteristic bijection `CantorPowerset X ≃ₜ (X → Bool)` is a homeomorphism onto the
Tychonoff product of discrete `Bool`. -/
noncomputable def charHomeomorph (X : Type*) : CantorPowerset X ≃ₜ (X → Bool) :=
  (charEquiv X).toHomeomorphOfIsInducing <| by refine ⟨?_⟩; ext U; rfl

@[simp, grind =] theorem charHomeomorph_apply {X : Type*} (A : CantorPowerset X) (x : X) :
    charHomeomorph X A x = charIndicator A x := rfl

@[simp] theorem charHomeomorph_symm_apply {X : Type*} (φ : X → Bool) :
    (charHomeomorph X).symm φ = ofSet {x : X | φ x = true} := rfl

@[grind =] theorem mem_charHomeomorph_symm {X : Type*} {φ : X → Bool} {x : X} :
    x ∈ (charHomeomorph X).symm φ ↔ φ x = true := Iff.rfl

theorem coe_charHomeomorph_symm {X : Type*} (φ : X → Bool) :
    SetLike.coe ((charHomeomorph X).symm φ) = {x : X | φ x = true} := rfl

/-- Complementation `A ↦ Aᶜ` on `CantorPowerset X` is continuous. -/
theorem continuous_compl (X : Type*) : Continuous (fun A : CantorPowerset X ↦ Aᶜ) := by
  rw [(charHomeomorph X).isInducing.continuous_iff]
  have hcomp : charHomeomorph X ∘ (fun A : CantorPowerset X ↦ Aᶜ) =
      (fun (φ : X → Bool) (x : X) ↦ !(φ x)) ∘ charHomeomorph X := by
    ext A x; simp only [comp_apply, charHomeomorph_apply]
    by_cases hx : x ∈ A
    · rw [charIndicator_eq_true_iff.mpr hx, charIndicator_eq_false_iff.mpr (by simp [hx])]
      rfl
    · rw [charIndicator_eq_false_iff.mpr hx, charIndicator_eq_true_iff.mpr (by simp [hx])]
      rfl
  rw [hcomp]
  exact (continuous_pi fun x ↦ continuous_bot.comp (continuous_apply x)).comp
    (charHomeomorph X).continuous

/-- Complementation `A ↦ Aᶜ` on `CantorPowerset X` as an involutive self-homeomorphism. -/
def complHomeomorph (X : Type*) : CantorPowerset X ≃ₜ CantorPowerset X where
  toFun A := Aᶜ
  invFun A := Aᶜ
  left_inv := compl_compl
  right_inv := compl_compl
  continuous_toFun := continuous_compl X
  continuous_invFun := continuous_compl X

@[simp, grind =] theorem complHomeomorph_apply {X : Type*} (A : CantorPowerset X) :
    complHomeomorph X A = Aᶜ := rfl

@[simp] theorem complHomeomorph_symm (X : Type*) : (complHomeomorph X).symm = complHomeomorph X :=
  rfl

/-- Complementation on `CantorPowerset X` is involutive. -/
theorem involutive_complHomeomorph (X : Type*) : Involutive (complHomeomorph X) := compl_compl

end TopologyAndHomeomorphisms

section EvaluationAndCylinders

variable {X : Type*}

/-- Positive evaluation set `{A | x ∈ A}` in `CantorPowerset X` at `x : X`. -/
def posEval (x : X) : Set (CantorPowerset X) := {A | x ∈ A}

/-- Definitional formula for `posEval`. -/
theorem posEval_def (x : X) : posEval x = {A : CantorPowerset X | x ∈ A} := rfl

/-- Negative evaluation set `{A | x ∉ A}` in `CantorPowerset X` at `x : X`. -/
def negEval (x : X) : Set (CantorPowerset X) := {A | x ∉ A}

/-- Definitional formula for `negEval`. -/
theorem negEval_def (x : X) : negEval x = {A : CantorPowerset X | x ∉ A} := rfl

@[simp, grind =] theorem mem_posEval {x : X} {A : CantorPowerset X} : A ∈ posEval x ↔ x ∈ A :=
  Iff.rfl

@[simp, grind =] theorem mem_negEval {x : X} {A : CantorPowerset X} : A ∈ negEval x ↔ x ∉ A :=
  Iff.rfl

@[simp, grind =] theorem compl_posEval (x : X) : (posEval x)ᶜ = negEval x := rfl

@[simp, grind =] theorem compl_negEval (x : X) : (negEval x)ᶜ = posEval x := by ext A; simp

/-- Every positive evaluation set `posEval x` is clopen in `CantorPowerset X`. -/
theorem isClopen_posEval (x : X) : IsClopen (posEval x) := by
  have hpre : posEval x =
      (fun A : CantorPowerset X ↦ charHomeomorph X A x) ⁻¹' ({true} : Set Bool) := by
    ext A; simp
  rw [hpre]
  exact (isClopen_discrete _).preimage ((continuous_apply x).comp (charHomeomorph X).continuous)

/-- Every negative evaluation set `negEval x` is clopen in `CantorPowerset X`. -/
theorem isClopen_negEval (x : X) : IsClopen (negEval x) := by
  rw [← compl_posEval]; exact (isClopen_posEval x).compl

/-- Positive evaluation sets are open in `CantorPowerset X`. -/
theorem isOpen_posEval (x : X) : IsOpen (posEval x) := (isClopen_posEval x).isOpen

/-- Positive evaluation sets are closed in `CantorPowerset X`. -/
theorem isClosed_posEval (x : X) : IsClosed (posEval x) := (isClopen_posEval x).isClosed

/-- Negative evaluation sets are open in `CantorPowerset X`. -/
theorem isOpen_negEval (x : X) : IsOpen (negEval x) := (isClopen_negEval x).isOpen

/-- Negative evaluation sets are closed in `CantorPowerset X`. -/
theorem isClosed_negEval (x : X) : IsClosed (negEval x) := (isClopen_negEval x).isClosed

/-- Elementary cylinder in `CantorPowerset X` prescribing membership on `Fpos` and non-membership
on `Fneg`. -/
def elemCylinder (Fpos Fneg : Finset X) : Set (CantorPowerset X) :=
  {A | (↑Fpos : Set X) ⊆ SetLike.coe A ∧ Disjoint (↑Fneg : Set X) (SetLike.coe A)}

/-- Definitional formula for `elemCylinder`. -/
theorem elemCylinder_def (Fpos Fneg : Finset X) :
    elemCylinder Fpos Fneg =
      {A : CantorPowerset X |
        (↑Fpos : Set X) ⊆ SetLike.coe A ∧ Disjoint (↑Fneg : Set X) (SetLike.coe A)} := rfl

@[simp, grind =] theorem mem_elemCylinder {Fpos Fneg : Finset X} {A : CantorPowerset X} :
    A ∈ elemCylinder Fpos Fneg ↔ (∀ x ∈ Fpos, x ∈ A) ∧ ∀ y ∈ Fneg, y ∉ A := by
  rw [elemCylinder, Set.mem_ofPred_eq, Set.subset_def, Set.disjoint_left]
  simp only [SetLike.mem_coe]

/-- Decomposition of an elementary cylinder as a finite intersection of positive and negative
evaluation sets. -/
theorem elemCylinder_eq_inter_posEval_negEval (Fpos Fneg : Finset X) :
    elemCylinder Fpos Fneg = (⋂ x ∈ Fpos, posEval x) ∩ ⋂ y ∈ Fneg, negEval y := by ext A; simp

/-- Every elementary cylinder is clopen in `CantorPowerset X`. -/
theorem isClopen_elemCylinder (Fpos Fneg : Finset X) : IsClopen (elemCylinder Fpos Fneg) := by
  rw [elemCylinder_eq_inter_posEval_negEval]
  exact (isClopen_biInter_finset fun x _ ↦ isClopen_posEval x).inter
    (isClopen_biInter_finset fun y _ ↦ isClopen_negEval y)

/-- An elementary cylinder with overlapping positive and negative constraints is empty. -/
theorem elemCylinder_eq_empty_of_not_disjoint {Fpos Fneg : Finset X} (h : ¬ Disjoint Fpos Fneg) :
    elemCylinder Fpos Fneg = ∅ := by
  obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h
  ext A; simp only [mem_elemCylinder, mem_empty_iff_false, iff_false, not_and]
  exact fun hpos hneg ↦ hneg x hx2 (hpos x hx1)

/-- `elemCylinder Fpos Fneg` is nonempty if and only if `Fpos` and `Fneg` are disjoint. -/
@[simp, grind =] theorem elemCylinder_nonempty_iff_disjoint {Fpos Fneg : Finset X} :
    (elemCylinder Fpos Fneg).Nonempty ↔ Disjoint Fpos Fneg where
  mp := fun ⟨_, hA⟩ ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (mem_elemCylinder.mp hA).2 x hx2 ((mem_elemCylinder.mp hA).1 x hx1)
  mpr h := ⟨ofSet (↑Fpos : Set X), mem_elemCylinder.mpr
    ⟨fun _ hx ↦ hx, fun _ hy hx ↦ Finset.disjoint_left.mp h hx hy⟩⟩

@[simp] theorem elemCylinder_empty_empty : elemCylinder (∅ : Finset X) ∅ = univ := by ext A; simp

end EvaluationAndCylinders

/-! ### Subbasis, Clopen Basis, Continuity, Convergence, and Polish Structure -/

section SubbasisBasisAndConvergence

/-- Positive and negative evaluation sets form a subbasis generating the Cantor powerset topology
on `CantorPowerset X`. -/
theorem eq_generateFrom_posEval_negEval (X : Type*) :
    instTopologicalSpace X =
      generateFrom (range (posEval (X := X)) ∪ range (negEval (X := X))) := by
  apply le_antisymm
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro U (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact isOpen_posEval x
    · exact isOpen_negEval x
  · rw [show instTopologicalSpace X =
        TopologicalSpace.induced (charHomeomorph X) Pi.topologicalSpace from
          (charHomeomorph X).isInducing.eq_induced,
      induced_to_pi]
    refine le_iInf fun x ↦ ?_
    rintro U ⟨V, _, rfl⟩
    by_cases htrue : true ∈ V <;> by_cases hfalse : false ∈ V
    · have hV : V = univ := by ext b; cases b <;> simp [htrue, hfalse]
      rw [hV, preimage_univ]; exact GenerateOpen.univ
    · have hV : V = {true} := by ext b; cases b <;> simp [htrue, hfalse]
      have hpre : (fun A : CantorPowerset X ↦ charHomeomorph X A x) ⁻¹' V = posEval x := by
        ext A; simp [hV]
      rw [hpre]; exact GenerateOpen.basic _ (Or.inl ⟨x, rfl⟩)
    · have hV : V = {false} := by ext b; cases b <;> simp [htrue, hfalse]
      have hpre : (fun A : CantorPowerset X ↦ charHomeomorph X A x) ⁻¹' V = negEval x := by
        ext A; simp [hV]
      rw [hpre]; exact GenerateOpen.basic _ (Or.inr ⟨x, rfl⟩)
    · have hV : V = ∅ := by ext b; cases b <;> simp [htrue, hfalse]
      rw [hV, preimage_empty]; exact @isOpen_empty _ (generateFrom _)

/-- Elementary cylinders indexed by disjoint pairs of finite subsets of `X` form a clopen
topological basis of `CantorPowerset X`. -/
theorem isTopologicalBasis_elemCylinder (X : Type*) :
    IsTopologicalBasis
      {U : Set (CantorPowerset X) |
        ∃ Fpos Fneg : Finset X, Disjoint Fpos Fneg ∧ U = elemCylinder Fpos Fneg} := by
  classical
  refine (isTopologicalBasis_of_subbasis
      (eq_generateFrom_posEval_negEval X)).isTopologicalBasis_of_exists_subset
    (by rintro U ⟨Fpos, Fneg, _, rfl⟩; exact (isClopen_elemCylinder Fpos Fneg).isOpen) ?_
  rintro W ⟨T, ⟨hTfin, hTsub⟩, rfl⟩ A hA
  let Fpos : Finset X := Finset.biUnion hTfin.toFinset fun S ↦
    if h : ∃ x : X, S = posEval x ∧ x ∈ A then {Classical.choose h} else ∅
  let Fneg : Finset X := Finset.biUnion hTfin.toFinset fun S ↦
    if h : ∃ y : X, S = negEval y ∧ y ∉ A then {Classical.choose h} else ∅
  have hmem_cyl : A ∈ elemCylinder Fpos Fneg := by
    rw [mem_elemCylinder]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨S, _, hxS⟩ := Finset.mem_biUnion.mp hx
      split_ifs at hxS with h
      · exact Finset.mem_singleton.mp hxS ▸ (Classical.choose_spec h).2
      · simp at hxS
    · obtain ⟨S, _, hyS⟩ := Finset.mem_biUnion.mp hy
      split_ifs at hyS with h
      · exact Finset.mem_singleton.mp hyS ▸ (Classical.choose_spec h).2
      · simp at hyS
  refine ⟨elemCylinder Fpos Fneg,
    ⟨Fpos, Fneg, elemCylinder_nonempty_iff_disjoint.mp ⟨A, hmem_cyl⟩, rfl⟩, hmem_cyl, ?_⟩
  intro B hB
  rw [mem_sInter] at hA ⊢; rw [mem_elemCylinder] at hB
  intro S hST
  rcases hTsub hST with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hex : ∃ z : X, posEval x = posEval z ∧ z ∈ A :=
      ⟨x, rfl, mem_posEval.mp (hA (posEval x) hST)⟩
    have hspec := Classical.choose_spec hex
    have hzB : Classical.choose hex ∈ B := hB.1 _ <|
      Finset.mem_biUnion.mpr ⟨posEval x, hTfin.mem_toFinset.mpr hST, by simp [hex]⟩
    by_cases hxz : x = Classical.choose hex
    · rwa [mem_posEval, hxz]
    · have htest : ofSet ({x} : Set X) ∈ posEval x :=
        mem_posEval.mpr (mem_ofSet.mpr (mem_singleton x))
      rw [hspec.1] at htest
      exact absurd (mem_singleton_iff.mp (mem_ofSet.mp (mem_posEval.mp htest))).symm hxz
  · have hex : ∃ z : X, negEval y = negEval z ∧ z ∉ A :=
      ⟨y, rfl, mem_negEval.mp (hA (negEval y) hST)⟩
    have hspec := Classical.choose_spec hex
    have hzB : Classical.choose hex ∉ B := hB.2 _ <|
      Finset.mem_biUnion.mpr ⟨negEval y, hTfin.mem_toFinset.mpr hST, by simp [hex]⟩
    by_cases hyz : y = Classical.choose hex
    · rwa [mem_negEval, hyz]
    · have htest : ofSet ({y}ᶜ : Set X) ∈ negEval y := by
        rw [mem_negEval, mem_ofSet, Set.mem_compl_iff, mem_singleton_iff, not_not]
      rw [hspec.1] at htest
      rw [mem_negEval, mem_ofSet, Set.mem_compl_iff, mem_singleton_iff, not_not] at htest
      exact absurd htest.symm hyz

/-- A map `f : Y → CantorPowerset X` is continuous if and only if every pointwise membership locus
`{y : Y | x ∈ f y}` is clopen in `Y`. -/
theorem continuous_iff_forall_isClopen {X Y : Type*} [TopologicalSpace Y]
    {f : Y → CantorPowerset X} :
    Continuous f ↔ ∀ x : X, IsClopen {y : Y | x ∈ f y} where
  mp hf x := (isClopen_posEval x).preimage hf
  mpr h := by
    rw [eq_generateFrom_posEval_negEval X, continuous_generateFrom_iff]
    rintro U (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact (h x).isOpen
    · exact (h x).compl.isOpen

/-- Filter convergence in `CantorPowerset X` reduces to eventual pointwise stabilization of
membership at every element `x : X`. -/
theorem tendsto_iff_forall_eventually_mem_iff {X ι : Type*} {l : Filter ι}
    {A : ι → CantorPowerset X} {B : CantorPowerset X} :
    Tendsto A l (𝓝 B) ↔ ∀ x : X, ∀ᶠ i in l, x ∈ A i ↔ x ∈ B := by
  rw [(charHomeomorph X).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun x ↦ ?_
  rw [nhds_discrete, tendsto_pure]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  simp only [comp_apply, charHomeomorph_apply]
  by_cases hx : x ∈ B
  · rw [charIndicator_eq_true_iff.mpr hx, charIndicator_eq_true_iff]
    exact ⟨fun h ↦ ⟨fun _ ↦ hx, fun _ ↦ h⟩, fun h ↦ h.mpr hx⟩
  · rw [charIndicator_eq_false_iff.mpr hx, charIndicator_eq_false_iff]
    exact ⟨fun h ↦ ⟨fun hA ↦ absurd hA h, fun hB ↦ absurd hB hx⟩, fun h hA ↦ hx (h.mp hA)⟩

/-- Sequential convergence in `CantorPowerset X` holds if and only if membership at every `x : X`
stabilizes for all sufficiently large indices. -/
theorem tendsto_atTop_iff_forall_eventually_mem_iff {X : Type*}
    {A : ℕ → CantorPowerset X} {B : CantorPowerset X} :
    Tendsto A atTop (𝓝 B) ↔ ∀ x : X, ∃ N : ℕ, ∀ n ≥ N, x ∈ A n ↔ x ∈ B :=
  tendsto_iff_forall_eventually_mem_iff.trans <| forall_congr' fun _ ↦ eventually_atTop

end SubbasisBasisAndConvergence

section CompactPolishAndCantor

/-- `CantorPowerset X` is compact for arbitrary `X` by Tychonoff's theorem along
`charHomeomorph X`. -/
instance instCompactSpace (X : Type*) : CompactSpace (CantorPowerset X) :=
  (charHomeomorph X).symm.compactSpace

/-- `CantorPowerset X` is Hausdorff for arbitrary `X`. -/
instance instT2Space (X : Type*) : T2Space (CantorPowerset X) :=
  (charHomeomorph X).symm.t2Space

/-- `CantorPowerset X` is totally disconnected for arbitrary `X`. -/
instance instTotallyDisconnectedSpace (X : Type*) :
    TotallyDisconnectedSpace (CantorPowerset X) := by
  rw [← (charHomeomorph X).isEmbedding.isTotallyDisconnected_range]
  exact isTotallyDisconnected_of_totallyDisconnectedSpace _

/-- `CantorPowerset X` is zero-dimensional for arbitrary `X`. -/
instance instZeroDimensionalSpace (X : Type*) : ZeroDimensionalSpace (CantorPowerset X) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro U ⟨Fpos, Fneg, _, rfl⟩; exact isClopen_elemCylinder Fpos Fneg)
    (isTopologicalBasis_elemCylinder X)

/-- `CantorPowerset X` is a Baire space for arbitrary `X`. -/
instance instBaireSpace (X : Type*) : BaireSpace (CantorPowerset X) :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-- When `X` is finite, `CantorPowerset X` carries the discrete topology. -/
instance instDiscreteTopology (X : Type*) [Finite X] : DiscreteTopology (CantorPowerset X) := by
  classical
  cases nonempty_fintype X
  refine discreteTopology_iff_isOpen_singleton.mpr fun A ↦ ?_
  have hsing : ({A} : Set (CantorPowerset X)) =
      elemCylinder (Finset.univ.filter (· ∈ A)) (Finset.univ.filter (· ∉ A)) := by
    ext B
    simp only [mem_singleton_iff, mem_elemCylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hy ↦ hy⟩,
      fun h ↦ ext fun x ↦ ⟨fun hxB ↦ by_contra fun hxA ↦ h.2 x hxA hxB, fun hxA ↦ h.1 x hxA⟩⟩
  rw [hsing]; exact (isClopen_elemCylinder _ _).isOpen

/-- When `X` is countable, `CantorPowerset X` is second-countable. -/
instance instSecondCountableTopology (X : Type*) [Countable X] :
    SecondCountableTopology (CantorPowerset X) :=
  (charHomeomorph X).secondCountableTopology

/-- When `X` is countable, `CantorPowerset X` is metrizable. -/
instance instMetrizableSpace (X : Type*) [Countable X] :
    MetrizableSpace (CantorPowerset X) :=
  (charHomeomorph X).isEmbedding.metrizableSpace

/-- When `X` is countable, `CantorPowerset X` is a Polish space. -/
instance instPolishSpace (X : Type*) [Countable X] : PolishSpace (CantorPowerset X) :=
  CompactSpace.polishSpace_of_metrizableSpace

/-- When `X` is countable, `CantorPowerset X` is a standard Borel space under its Borel
`σ`-algebra. -/
instance instStandardBorelSpace (X : Type*) [Countable X] :
    StandardBorelSpace (CantorPowerset X) := inferInstance

/-- When `X` is countable, the Borel `σ`-algebra on `CantorPowerset X` coincides with Mathlib's
coordinatewise `Set.instMeasurableSpace` on `Set X`. -/
noncomputable def measurableEquivSet (X : Type*) [Countable X] :
    CantorPowerset X ≃ᵐ Set X where
  toEquiv := toSet
  measurable_toFun := by
    rw [measurable_set_iff]; intro x
    have hcomp : (fun A : CantorPowerset X ↦ x ∈ toSet A) =
        (fun b : Bool ↦ b = true) ∘ (fun φ : X → Bool ↦ φ x) ∘ charHomeomorph X :=
      funext fun _ ↦ propext charIndicator_eq_true_iff.symm
    rw [hcomp]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp
      (((continuous_apply x).comp (charHomeomorph X).continuous).measurable)
  measurable_invFun := by
    have hgen : instMeasurableSpace X =
        MeasurableSpace.generateFrom (range (posEval (X := X)) ∪ range (negEval (X := X))) :=
      borel_eq_generateFrom_of_subbasis (eq_generateFrom_posEval_negEval X)
    change @Measurable (Set X) (CantorPowerset X) Set.instMeasurableSpace
      (instMeasurableSpace X) ofSet
    rw [hgen]; apply measurable_generateFrom
    rintro U (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact measurableSet_mem x
    · exact measurableSet_notMem x

@[simp, grind =] theorem measurableEquivSet_apply {X : Type*} [Countable X]
    (A : CantorPowerset X) : measurableEquivSet X A = SetLike.coe A := rfl

@[simp, grind =] theorem measurableEquivSet_symm_apply {X : Type*} [Countable X] (s : Set X) :
    (measurableEquivSet X).symm s = ofSet s := rfl

/-- Explicit homeomorphism `CantorPowerset X ≃ₜ (ℕ → Bool)` induced by a bijection `e : ℕ ≃ X`. -/
noncomputable def homeomorphCantorOfEquiv {X : Type*} (e : ℕ ≃ X) :
    CantorPowerset X ≃ₜ (ℕ → Bool) :=
  (charHomeomorph X).trans (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e).symm

@[simp, grind =] theorem homeomorphCantorOfEquiv_apply {X : Type*} (e : ℕ ≃ X)
    (A : CantorPowerset X) (n : ℕ) : homeomorphCantorOfEquiv e A n = charIndicator A (e n) := rfl

@[simp, grind =] theorem mem_homeomorphCantorOfEquiv_symm {X : Type*} (e : ℕ ≃ X) {φ : ℕ → Bool}
    {x : X} : x ∈ (homeomorphCantorOfEquiv e).symm φ ↔ φ (e.symm x) = true := by
  change (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e) φ x = true ↔ φ (e.symm x) = true
  conv_lhs => rw [(e.apply_symm_apply x).symm]
  rw [Homeomorph.piCongrLeft_apply_apply]

/-- When `X` is countably infinite, `CantorPowerset X` is homeomorphic to Cantor space
`ℕ → Bool`. -/
theorem nonempty_homeomorph_cantor (X : Type*) [Countable X] [Infinite X] :
    Nonempty (CantorPowerset X ≃ₜ (ℕ → Bool)) :=
  let ⟨_⟩ := nonempty_denumerable X; ⟨homeomorphCantorOfEquiv (Denumerable.eqv X).symm⟩

/-- When `X` is infinite, `CantorPowerset X` has no isolated points: no singleton `{A}` is open. -/
theorem not_isOpen_singleton {X : Type*} [Infinite X] (A : CantorPowerset X) :
    ¬ IsOpen ({A} : Set (CantorPowerset X)) := by
  classical
  intro hopen
  obtain ⟨U, ⟨Fpos, Fneg, _, rfl⟩, hAU, hUsub⟩ :=
    (isTopologicalBasis_elemCylinder X).exists_subset_of_mem_open (mem_singleton A) hopen
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (Fpos ∪ Fneg)
  rw [Finset.mem_union, not_or] at hx₀
  let B : CantorPowerset X := A ∆ ofSet {x₀}
  have hB_mem : B ∈ elemCylinder Fpos Fneg := by
    rw [mem_elemCylinder] at hAU ⊢
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hne : x ≠ x₀ := fun h ↦ hx₀.1 (h ▸ hx)
      exact mem_symmDiff.mpr <|
        Or.inl ⟨hAU.1 x hx, fun h ↦ hne (mem_singleton_iff.mp (mem_ofSet.mp h))⟩
    · have hne : y ≠ x₀ := fun h ↦ hx₀.2 (h ▸ hy)
      rw [mem_symmDiff]
      rintro (⟨hyA, _⟩ | ⟨hyx₀, _⟩)
      · exact hAU.2 y hy hyA
      · exact hne (mem_singleton_iff.mp (mem_ofSet.mp hyx₀))
  have hBA : B = A := mem_singleton_iff.mp (hUsub hB_mem)
  have hmem : x₀ ∈ B ↔ x₀ ∈ A := by rw [hBA]
  have hx0_mem : x₀ ∈ ofSet ({x₀} : Set X) := mem_ofSet.mpr (mem_singleton x₀)
  rw [mem_symmDiff] at hmem
  by_cases hxA : x₀ ∈ A
  · exact (hmem.mpr hxA).elim (fun h ↦ h.2 hx0_mem) (fun h ↦ h.2 hxA)
  · exact hxA (hmem.mp (Or.inr ⟨hx0_mem, hxA⟩))

end CompactPolishAndCantor

/-! ### Continuity of Boolean Operations, Pullbacks, and Symmetric-Difference Group -/

section BooleanContinuityAndPullbacks

variable {W X : Type*}

/-- Binary union `(A, B) ↦ A ⊔ B` on `CantorPowerset X` is continuous. -/
theorem continuous_sup :
    Continuous (fun p : CantorPowerset X × CantorPowerset X ↦ p.1 ⊔ p.2) :=
  continuous_iff_forall_isClopen.mpr fun x ↦
    ((isClopen_posEval x).preimage continuous_fst).union
      ((isClopen_posEval x).preimage continuous_snd)

/-- Binary intersection `(A, B) ↦ A ⊓ B` on `CantorPowerset X` is continuous. -/
theorem continuous_inf :
    Continuous (fun p : CantorPowerset X × CantorPowerset X ↦ p.1 ⊓ p.2) :=
  continuous_iff_forall_isClopen.mpr fun x ↦
    ((isClopen_posEval x).preimage continuous_fst).inter
      ((isClopen_posEval x).preimage continuous_snd)

/-- Set difference `(A, B) ↦ A \ B` on `CantorPowerset X` is continuous. -/
theorem continuous_sdiff :
    Continuous (fun p : CantorPowerset X × CantorPowerset X ↦ p.1 \ p.2) :=
  continuous_iff_forall_isClopen.mpr fun x ↦
    ((isClopen_posEval x).preimage continuous_fst).inter
      ((isClopen_posEval x).preimage continuous_snd).compl

/-- Symmetric difference `(A, B) ↦ A ∆ B` on `CantorPowerset X` is continuous. -/
theorem continuous_symmDiff :
    Continuous (fun p : CantorPowerset X × CantorPowerset X ↦ p.1 ∆ p.2) := by
  have heq : (fun p : CantorPowerset X × CantorPowerset X ↦ p.1 ∆ p.2) =
      fun p ↦ (p.1 \ p.2) ⊔ (p.2 \ p.1) := funext fun p ↦ symmDiff_def p.1 p.2
  rw [heq]
  exact continuous_sup.comp (continuous_sdiff.prodMk (continuous_sdiff.comp continuous_swap))

/-- Contravariant inverse-image pullback `g* : CantorPowerset X → CantorPowerset W` sending
`A ↦ g ⁻¹' A`. -/
def preimageMap (g : W → X) (A : CantorPowerset X) : CantorPowerset W :=
  ofSet (g ⁻¹' SetLike.coe A)

/-- Definitional formula for `preimageMap`. -/
theorem preimageMap_def (g : W → X) (A : CantorPowerset X) :
    preimageMap g A = ofSet (g ⁻¹' SetLike.coe A) := rfl

@[simp, grind =] theorem coe_preimageMap (g : W → X) (A : CantorPowerset X) :
    SetLike.coe (preimageMap g A) = g ⁻¹' SetLike.coe A := rfl

@[simp, grind =] theorem mem_preimageMap {g : W → X} {A : CantorPowerset X} {w : W} :
    w ∈ preimageMap g A ↔ g w ∈ A := Iff.rfl

/-- Inverse-image pullback `preimageMap g` is continuous for every map `g : W → X`. -/
theorem continuous_preimageMap (g : W → X) : Continuous (preimageMap g) :=
  continuous_iff_forall_isClopen.mpr fun w ↦ isClopen_posEval (g w)

@[simp, grind =] theorem preimageMap_bot (g : W → X) : preimageMap g ⊥ = ⊥ := rfl

@[simp, grind =] theorem preimageMap_top (g : W → X) : preimageMap g ⊤ = ⊤ := rfl

@[simp, grind =] theorem preimageMap_sup (g : W → X) (A B : CantorPowerset X) :
    preimageMap g (A ⊔ B) = preimageMap g A ⊔ preimageMap g B := rfl

@[simp, grind =] theorem preimageMap_inf (g : W → X) (A B : CantorPowerset X) :
    preimageMap g (A ⊓ B) = preimageMap g A ⊓ preimageMap g B := rfl

@[simp, grind =] theorem preimageMap_compl (g : W → X) (A : CantorPowerset X) :
    preimageMap g Aᶜ = (preimageMap g A)ᶜ := rfl

@[simp, grind =] theorem preimageMap_sdiff (g : W → X) (A B : CantorPowerset X) :
    preimageMap g (A \ B) = preimageMap g A \ preimageMap g B := rfl

@[simp, grind =] theorem preimageMap_symmDiff (g : W → X) (A B : CantorPowerset X) :
    preimageMap g (A ∆ B) = preimageMap g A ∆ preimageMap g B := by ext w; simp [mem_symmDiff]

@[simp, grind =] theorem preimageMap_sSup (g : W → X) (S : Set (CantorPowerset X)) :
    preimageMap g (sSup S) = sSup (preimageMap g '' S) := by ext w; simp

@[simp, grind =] theorem preimageMap_sInf (g : W → X) (S : Set (CantorPowerset X)) :
    preimageMap g (sInf S) = sInf (preimageMap g '' S) := by ext w; simp

@[simp, grind =] theorem preimageMap_iSup {ι : Sort*} (g : W → X) (f : ι → CantorPowerset X) :
    preimageMap g (⨆ i, f i) = ⨆ i, preimageMap g (f i) := by ext w; simp

@[simp, grind =] theorem preimageMap_iInf {ι : Sort*} (g : W → X) (f : ι → CantorPowerset X) :
    preimageMap g (⨅ i, f i) = ⨅ i, preimageMap g (f i) := by ext w; simp

/-- Inverse-image pullback `preimageMap g` bundled as a `CompleteLatticeHom`. -/
def preimageCompleteLatticeHom (g : W → X) :
    CompleteLatticeHom (CantorPowerset X) (CantorPowerset W) where
  toFun := preimageMap g
  map_sInf' := preimageMap_sInf g
  map_sSup' := preimageMap_sSup g

@[simp, grind =] theorem preimageCompleteLatticeHom_apply (g : W → X) (A : CantorPowerset X) :
    preimageCompleteLatticeHom g A = preimageMap g A := rfl

/-- When `g : W → X` is injective, `preimageMap g` is surjective. -/
theorem surjective_preimageMap {g : W → X} (hg : Injective g) : Surjective (preimageMap g) :=
  fun B ↦ ⟨ofSet (g '' SetLike.coe B), ext fun w ↦ by
    rw [mem_preimageMap, mem_ofSet, mem_image]
    exact ⟨fun ⟨w', hw', hgw⟩ ↦ hg hgw ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩⟩

/-- For every map `g : W → X`, `preimageMap g` is a closed map because `CantorPowerset X` is
compact and `CantorPowerset W` is Hausdorff. -/
theorem isClosedMap_preimageMap (g : W → X) : IsClosedMap (preimageMap g) :=
  (continuous_preimageMap g).isClosedMap

/-- When `g : W → X` is injective, `preimageMap g` is a topological quotient map. -/
theorem isQuotientMap_preimageMap {g : W → X} (hg : Injective g) :
    IsQuotientMap (preimageMap g) :=
  (isClosedMap_preimageMap g).isQuotientMap (continuous_preimageMap g) (surjective_preimageMap hg)

/-- When `g : W → X` is surjective, `preimageMap g` is injective. -/
theorem injective_preimageMap {g : W → X} (hg : Surjective g) : Injective (preimageMap g) :=
  fun _ _ hAB ↦ ext fun x ↦ let ⟨w, hw⟩ := hg x; hw ▸ by simpa using congrArg (w ∈ ·) hAB

/-- When `g : W → X` is surjective, `preimageMap g` is a closed embedding. -/
theorem isClosedEmbedding_preimageMap {g : W → X} (hg : Surjective g) :
    IsClosedEmbedding (preimageMap g) :=
  (continuous_preimageMap g).isClosedEmbedding (injective_preimageMap hg)

end BooleanContinuityAndPullbacks

end CantorPowerset

/-! ### Compact Hausdorff Exponent-2 Symmetric-Difference Topological Group -/

/-- Type synonym for `CantorPowerset X` equipped with the additive abelian group structure given by
symmetric difference `∆` and empty set `⊥`. -/
def SymmDiffPowerset (X : Type*) : Type _ := CantorPowerset X

namespace SymmDiffPowerset

variable {X : Type*}

/-- Canonical equivalence from `CantorPowerset X` to `SymmDiffPowerset X`. -/
def ofCantor : CantorPowerset X ≃ SymmDiffPowerset X := Equiv.refl _

/-- Canonical equivalence from `SymmDiffPowerset X` to `CantorPowerset X`. -/
def toCantor : SymmDiffPowerset X ≃ CantorPowerset X := Equiv.refl _

@[simp, grind =] theorem toCantor_ofCantor (A : CantorPowerset X) : toCantor (ofCantor A) = A :=
  rfl

@[simp, grind =] theorem ofCantor_toCantor (A : SymmDiffPowerset X) : ofCantor (toCantor A) = A :=
  rfl

/-- Cantor powerset topology on `SymmDiffPowerset X`. -/
noncomputable instance instTopologicalSpace (X : Type*) :
    TopologicalSpace (SymmDiffPowerset X) := CantorPowerset.instTopologicalSpace X

/-- Compactness of `SymmDiffPowerset X`. -/
instance instCompactSpace (X : Type*) : CompactSpace (SymmDiffPowerset X) :=
  CantorPowerset.instCompactSpace X

/-- Hausdorff separation on `SymmDiffPowerset X`. -/
instance instT2Space (X : Type*) : T2Space (SymmDiffPowerset X) :=
  CantorPowerset.instT2Space X

/-- Zero element of `SymmDiffPowerset X` given by the empty subset `⊥`. -/
instance instZero (X : Type*) : Zero (SymmDiffPowerset X) where zero := ofCantor ⊥

/-- Addition on `SymmDiffPowerset X` given by symmetric difference `∆`. -/
instance instAdd (X : Type*) : Add (SymmDiffPowerset X) where
  add A B := ofCantor (toCantor A ∆ toCantor B)

/-- Negation on `SymmDiffPowerset X` given by the identity map. -/
instance instNeg (X : Type*) : Neg (SymmDiffPowerset X) where neg A := A

/-- Subtraction on `SymmDiffPowerset X` given by symmetric difference `∆`. -/
instance instSub (X : Type*) : Sub (SymmDiffPowerset X) where
  sub A B := ofCantor (toCantor A ∆ toCantor B)

/-- Abelian group structure on `SymmDiffPowerset X` with addition given by symmetric difference and
zero given by the empty set. -/
instance instAddCommGroup (X : Type*) : AddCommGroup (SymmDiffPowerset X) where
  add_assoc A B C := symmDiff_assoc (toCantor A) (toCantor B) (toCantor C)
  zero_add A := bot_symmDiff (toCantor A)
  add_zero A := symmDiff_bot (toCantor A)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel A := symmDiff_self (toCantor A)
  add_comm A B := symmDiff_comm (toCantor A) (toCantor B)

@[simp, grind =] theorem toCantor_zero : toCantor (0 : SymmDiffPowerset X) = ⊥ := rfl

@[simp, grind =] theorem toCantor_add (A B : SymmDiffPowerset X) :
    toCantor (A + B) = toCantor A ∆ toCantor B := rfl

@[simp, grind =] theorem neg_eq_self (A : SymmDiffPowerset X) : -A = A := rfl

/-- Every element of `SymmDiffPowerset X` has exponent `2` (`A + A = 0`). -/
@[simp, grind =] theorem add_self (A : SymmDiffPowerset X) : A + A = 0 :=
  symmDiff_self (toCantor A)

/-- `SymmDiffPowerset X` is a topological additive group under symmetric difference. -/
instance instIsTopologicalAddGroup (X : Type*) :
    IsTopologicalAddGroup (SymmDiffPowerset X) where
  continuous_add := CantorPowerset.continuous_symmDiff
  continuous_neg := continuous_id

end SymmDiffPowerset

/-! ### Concrete Positive and Negative Benchmarks on `CantorPowerset ℕ` and `CantorPowerset Bool` -/

namespace CantorPowerset

/-- `CantorPowerset ℕ` is a Polish space. -/
theorem polishSpace_nat : PolishSpace (CantorPowerset ℕ) := inferInstance

/-- `CantorPowerset Bool` carries the discrete topology. -/
theorem discreteTopology_bool : DiscreteTopology (CantorPowerset Bool) := inferInstance

/-- Every singleton in `CantorPowerset Bool` is open. -/
theorem isOpen_singleton_bool (A : CantorPowerset Bool) :
    IsOpen ({A} : Set (CantorPowerset Bool)) := isOpen_discrete {A}

/-- No singleton in `CantorPowerset ℕ` is open. -/
theorem not_isOpen_singleton_nat (A : CantorPowerset ℕ) :
    ¬ IsOpen ({A} : Set (CantorPowerset ℕ)) := not_isOpen_singleton A

/-- `CantorPowerset ℕ` is not discrete. -/
theorem not_discreteTopology_nat : ¬ DiscreteTopology (CantorPowerset ℕ) := fun h ↦
  not_isOpen_singleton_nat ⊥ (@isOpen_discrete _ _ h {⊥})

/-- The initial-segment sequence `n ↦ {k : ℕ | k ≤ n}` converges to `⊤` in `CantorPowerset ℕ`. -/
theorem tendsto_atTop_iic_nat :
    Tendsto (fun n : ℕ ↦ ofSet (Iic n)) atTop (𝓝 (⊤ : CantorPowerset ℕ)) :=
  tendsto_atTop_iff_forall_eventually_mem_iff.mpr fun k ↦
    ⟨k, fun _ hn ↦ ⟨fun _ ↦ mem_top.mpr trivial, fun _ ↦ mem_ofSet.mpr (mem_Iic.mpr hn)⟩⟩

/-- The alternating sequence `n ↦ if Even n then ⊤ else ⊥` does not converge to `⊥` in
`CantorPowerset Bool`. -/
theorem not_tendsto_atTop_alternating_bool :
    ¬ Tendsto (fun n : ℕ ↦ if Even n then (⊤ : CantorPowerset Bool) else ⊥)
      atTop (𝓝 (⊥ : CantorPowerset Bool)) := by
  rw [tendsto_atTop_iff_forall_eventually_mem_iff]
  push Not
  exact ⟨true, fun N ↦ ⟨2 * N, by omega, by simp⟩⟩

/-- Pulling back along injective `Nat.succ : ℕ → ℕ` gives a quotient map on `CantorPowerset ℕ`. -/
theorem isQuotientMap_preimageMap_nat_succ : IsQuotientMap (preimageMap Nat.succ) :=
  isQuotientMap_preimageMap Nat.succ_injective

/-- Pulling back along non-surjective `Nat.succ : ℕ → ℕ` is not injective on `CantorPowerset ℕ`. -/
theorem not_injective_preimageMap_nat_succ : ¬ Injective (preimageMap Nat.succ) := by
  intro hinj
  have heq : preimageMap Nat.succ (ofSet {0}) = preimageMap Nat.succ ⊥ := ext fun n ↦ by
    rw [mem_preimageMap, mem_ofSet, mem_singleton_iff, mem_preimageMap, mem_bot]
    exact ⟨Nat.succ_ne_zero n, False.elim⟩
  have h0 : 0 ∈ ofSet ({0} : Set ℕ) ↔ 0 ∈ (⊥ : CantorPowerset ℕ) := by rw [hinj heq]
  exact mem_bot.mp (h0.mp (mem_ofSet.mpr (mem_singleton 0)))

/-- Pulling back along surjective `Nat.pred : ℕ → ℕ` gives a closed embedding on
`CantorPowerset ℕ`. -/
theorem isClosedEmbedding_preimageMap_nat_pred : IsClosedEmbedding (preimageMap Nat.pred) :=
  isClosedEmbedding_preimageMap fun n ↦ ⟨n + 1, rfl⟩

/-- Pulling back along non-injective `Nat.pred : ℕ → ℕ` is not surjective on
`CantorPowerset ℕ`. -/
theorem not_surjective_preimageMap_nat_pred : ¬ Surjective (preimageMap Nat.pred) := by
  intro hsurj
  obtain ⟨A, hA⟩ := hsurj (ofSet {0})
  have h0 : 0 ∈ preimageMap Nat.pred A ↔ 0 ∈ ofSet ({0} : Set ℕ) := by rw [hA]
  have h1 : 1 ∈ preimageMap Nat.pred A ↔ 1 ∈ ofSet ({0} : Set ℕ) := by rw [hA]
  have h0A : 0 ∈ A := mem_preimageMap.mp (h0.mpr (mem_ofSet.mpr (mem_singleton 0)))
  exact Nat.one_ne_zero (mem_singleton_iff.mp (mem_ofSet.mp (h1.mp (mem_preimageMap.mpr h0A))))

end CantorPowerset

end TopologicalSpace
