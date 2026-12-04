/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import PaperLib.AlgebraicTopology.PersistentHomology.InterleavingPoset

/-!
# Homotopy Interleavings and Localization Hierarchies

This module develops Blumberg–Lesnick homotopical interleaving relations and extended distances
over arbitrary preordered additive commutative monoids equipped with a monotone shift ray
`σ : ℝ≥0 →+ P`, all proved unconditionally under standard Lean axioms: objectwise
weak-equivalence zigzags (`PaperLib.CategoryTheory.ObjectwiseZigzag`), `v`-homotopy interleaving
(`PaperLib.CategoryTheory.AreHomotopyInterleaved`), `v`-homotopy-commutative interleaving
(`PaperLib.CategoryTheory.AreHomotopyCommInterleaved`), and `v`-interleaving in the homotopy
category (`PaperLib.CategoryTheory.AreHomotopyCatInterleaved`), together with their
`ℝ≥0∞`-valued extended distances, pseudometric laws, the four-term localization comparison
hierarchy, exact agreement with strict interleaving distance on `MorphismProperty.isomorphisms C`,
and infinite strict separation (`0` vs `⊤`) on the three-element poset `Fin 3`.

## Main definitions

* `PaperLib.CategoryTheory.ObjectwiseZigzag`: equivalence closure of objectwise `W`-weak
  equivalences in `J ⥤ C`.
* `PaperLib.CategoryTheory.Interleaving.congrIso`: transport of a strict `v`-interleaving across
  natural isomorphisms.
* `PaperLib.CategoryTheory.AreHomotopyInterleaved`,
  `PaperLib.CategoryTheory.AreHomotopyCommInterleaved`,
  `PaperLib.CategoryTheory.AreHomotopyCatInterleaved`: the three homotopical interleaving
  relations over a preordered additive commutative monoid `P`.
* `PaperLib.CategoryTheory.homotopyInterleavingDist`,
  `PaperLib.CategoryTheory.homotopyCommInterleavingDist`,
  `PaperLib.CategoryTheory.homotopyCatInterleavingDist`,
  `PaperLib.CategoryTheory.realHomotopyInterleavingDist`,
  `PaperLib.CategoryTheory.realHomotopyCommInterleavingDist`,
  `PaperLib.CategoryTheory.realHomotopyCatInterleavingDist`: the `ℝ≥0∞`-valued extended
  homotopical interleaving distances along `σ : ℝ≥0 →+ P` and on `ℝ`.
* `PaperLib.CategoryTheory.finThreeZeroSepProperty`,
  `PaperLib.CategoryTheory.finThreeStepDiagram`, `PaperLib.CategoryTheory.finThreeStepOneToTwo`:
  the three-element poset separation construction on `Fin 3`.

## Main results

* `PaperLib.CategoryTheory.MorphismProperty.IsInvertedBy.whiskeringRight`,
  `PaperLib.CategoryTheory.ObjectwiseZigzag.symm`, `PaperLib.CategoryTheory.ObjectwiseZigzag.mono`,
  `PaperLib.CategoryTheory.ObjectwiseZigzag.inverts`: inversion under right whiskering and
  basic structural properties of objectwise `W`-zigzags.
* `PaperLib.CategoryTheory.homotopyCommInterleavingDist_eq_interleavingDist`,
  `PaperLib.CategoryTheory.AreHomotopyCatInterleaved.toAreHomotopyCommInterleaved`,
  `PaperLib.CategoryTheory.AreHomotopyInterleaved.toAreHomotopyCatInterleaved`,
  `PaperLib.CategoryTheory.homotopyInterleavingDist_localization_chain`,
  `PaperLib.CategoryTheory.realHomotopyInterleavingDist_localization_chain`: pseudometric laws,
  zigzag invariance, and the four-term localization comparison hierarchy.
* `PaperLib.CategoryTheory.areHomotopyInterleaved_isomorphisms_iff`,
  `PaperLib.CategoryTheory.homotopyInterleavingDist_isomorphisms`,
  `PaperLib.CategoryTheory.realHomotopyInterleavingDist_isomorphisms`,
  `PaperLib.CategoryTheory.realHomotopyInterleavingDist_stepDiagram`,
  `PaperLib.CategoryTheory.realHomotopyInterleavingDist_finThreeStepDiagram_one_two`,
  `PaperLib.CategoryTheory.realInterleavingDist_finThreeStepDiagram_one_two`: exact agreement with
  strict interleaving on `MorphismProperty.isomorphisms` and infinite separation (`0` vs `⊤`) on
  `Fin 3`.

## References

* A. J. Blumberg and M. Lesnick, *Universality of the homotopy interleaving distance*,
  Transactions of the American Mathematical Society (2022), doi:10.1090/tran/8738.
* P. Bubenik, V. de Silva, and J. A. Scott, *Metrics for Generalized Persistence Modules*,
  Foundations of Computational Mathematics (2014), doi:10.1007/s10208-014-9229-5.
-/

public section

open scoped NNReal ENNReal
open CategoryTheory

namespace PaperLib.CategoryTheory
section ObjectwiseZigzag

variable {J C D : Type*} [Category* J] [Category* C] [Category* D]

/-- If `L : C ⥤ D` inverts `W : MorphismProperty C`, then right whiskering
`(Functor.whiskeringRight J C D).obj L` inverts `W.functorCategory J`. -/
theorem MorphismProperty.IsInvertedBy.whiskeringRight {W : MorphismProperty C} {L : C ⥤ D}
    (hL : W.IsInvertedBy L) :
    (W.functorCategory J).IsInvertedBy ((Functor.whiskeringRight J C D).obj L) := by
  intro F G α hα
  have : ∀ j : J, IsIso ((Functor.whiskeringRight J C D |>.obj L |>.map α).app j) :=
    fun j ↦ hL (α.app j) (hα j)
  exact NatIso.isIso_of_isIso_app _

/-- Equivalence closure of `W.functorCategory J` on `J ⥤ C`: two diagrams `X, X' : J ⥤ C` are
connected by an objectwise `W`-zigzag if they are linked by a finite zigzag of natural
transformations whose components all belong to `W`. -/
inductive ObjectwiseZigzag (W : MorphismProperty C) : (J ⥤ C) → (J ⥤ C) → Prop
  /-- Reflexive zero-step objectwise `W`-zigzag. -/
  | refl (X : J ⥤ C) : ObjectwiseZigzag W X X
  /-- Single forward natural transformation in `W.functorCategory J`. -/
  | of_hom {X Y : J ⥤ C} (α : X ⟶ Y) (hα : W.functorCategory J α) : ObjectwiseZigzag W X Y
  /-- Single backward natural transformation in `W.functorCategory J`. -/
  | of_inv {X Y : J ⥤ C} (α : Y ⟶ X) (hα : W.functorCategory J α) : ObjectwiseZigzag W X Y
  /-- Transitive concatenation of objectwise `W`-zigzags. -/
  | trans {X Y Z : J ⥤ C} :
      ObjectwiseZigzag W X Y → ObjectwiseZigzag W Y Z → ObjectwiseZigzag W X Z

/-- Symmetry of `ObjectwiseZigzag W`. -/
theorem ObjectwiseZigzag.symm {W : MorphismProperty C} {X Y : J ⥤ C}
    (h : ObjectwiseZigzag W X Y) : ObjectwiseZigzag W Y X := by
  induction h with
  | refl F => exact .refl F
  | of_hom α hα => exact .of_inv α hα
  | of_inv α hα => exact .of_hom α hα
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- Enlargement monotonicity of `ObjectwiseZigzag`: if `W ≤ W'`, every objectwise `W`-zigzag is an
objectwise `W'`-zigzag. -/
theorem ObjectwiseZigzag.mono {W W' : MorphismProperty C} (hWW' : W ≤ W') {X Y : J ⥤ C}
    (h : ObjectwiseZigzag W X Y) : ObjectwiseZigzag W' X Y := by
  induction h with
  | refl F => exact .refl F
  | of_hom α hα => exact .of_hom α fun j ↦ hWW' (α.app j) (hα j)
  | of_inv α hα => exact .of_inv α fun j ↦ hWW' (α.app j) (hα j)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- If `H : (J ⥤ C) ⥤ D` inverts `W.functorCategory J`, any objectwise `W`-zigzag between `X` and
`X'` induces an isomorphism `H.obj X ≅ H.obj X'` in `D`. -/
theorem ObjectwiseZigzag.inverts {W : MorphismProperty C} {H : (J ⥤ C) ⥤ D}
    (hH : (W.functorCategory J).IsInvertedBy H) {X X' : J ⥤ C}
    (h : ObjectwiseZigzag W X X') : Nonempty (H.obj X ≅ H.obj X') := by
  induction h with
  | refl F => exact ⟨Iso.refl (H.obj F)⟩
  | of_hom α hα =>
    have : IsIso (H.map α) := hH α hα
    exact ⟨asIso (H.map α)⟩
  | of_inv α hα =>
    have : IsIso (H.map α) := hH α hα
    exact ⟨(asIso (H.map α)).symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁ ≪≫ e₂⟩
end ObjectwiseZigzag
section HomotopyInterleavingDefs

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C D : Type*} [Category* C] [Category* D]

/-- Transport of a strict `v`-interleaving across natural isomorphisms `eF : F ≅ F'` and
`eG : G ≅ G'`. -/
def Interleaving.congrIso {F F' G G' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (eF : F ≅ F') (eG : G ≅ G') (I : Interleaving F G hv) : Interleaving F' G' hv where
  φ p := eF.inv.app p ≫ I.φ p ≫ eG.hom.app (p + v)
  ψ p := eG.inv.app p ≫ I.ψ p ≫ eF.hom.app (p + v)
  naturality_φ {p q} h := by
    rw [← Category.assoc, eF.inv.naturality (homOfLE h), Category.assoc,
      I.naturality_φ_assoc h, eG.hom.naturality (homOfLE (add_le_add_left h v)),
      Category.assoc, Category.assoc]
  naturality_ψ {p q} h := by
    rw [← Category.assoc, eG.inv.naturality (homOfLE h), Category.assoc,
      I.naturality_ψ_assoc h, eF.hom.naturality (homOfLE (add_le_add_left h v)),
      Category.assoc, Category.assoc]
  φ_ψ p := by
    have hle : p ≤ (p + v) + v :=
      (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)
    simp only [Category.assoc]
    rw [← Category.assoc (eG.hom.app _), eG.hom_inv_id_app, Category.id_comp,
      I.φ_ψ_assoc p, eF.hom.naturality (homOfLE hle), ← Category.assoc,
      eF.inv_hom_id_app, Category.id_comp]
  ψ_φ p := by
    have hle : p ≤ (p + v) + v :=
      (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)
    simp only [Category.assoc]
    rw [← Category.assoc (eF.hom.app _), eF.hom_inv_id_app, Category.id_comp,
      I.ψ_φ_assoc p, eG.hom.naturality (homOfLE hle), ← Category.assoc,
      eG.inv_hom_id_app, Category.id_comp]

/-- Forward component formula for `Interleaving.congrIso`. -/
@[simp, grind =]
lemma Interleaving.congrIso_phi {F F' G G' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (eF : F ≅ F') (eG : G ≅ G') (I : Interleaving F G hv) (p : P) :
    (Interleaving.congrIso eF eG I).φ p = eF.inv.app p ≫ I.φ p ≫ eG.hom.app (p + v) := by rfl

/-- Backward component formula for `Interleaving.congrIso`. -/
@[simp, grind =]
lemma Interleaving.congrIso_psi {F F' G G' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (eF : F ≅ F') (eG : G ≅ G') (I : Interleaving F G hv) (p : P) :
    (Interleaving.congrIso eF eG I).ψ p = eG.inv.app p ≫ I.ψ p ≫ eF.hom.app (p + v) := by rfl

/-- Two persistence diagrams `X, Y : Preorder.Diagram P C` are `v`-homotopy interleaved (`0 ≤ v`)
with respect to `W : MorphismProperty C` if they are connected by objectwise `W`-zigzags to
diagrams `X', Y'` admitting a strict `v`-interleaving. -/
def AreHomotopyInterleaved (W : MorphismProperty C) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) : Prop :=
  ∃ X' Y' : Preorder.Diagram P C,
    ObjectwiseZigzag W X X' ∧ ObjectwiseZigzag W Y Y' ∧ Nonempty (Interleaving X' Y' hv)

/-- Definitional unfolding of `AreHomotopyInterleaved`. -/
lemma areHomotopyInterleaved_def (W : MorphismProperty C) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) :
    AreHomotopyInterleaved W X Y hv =
      (∃ X' Y' : Preorder.Diagram P C,
        ObjectwiseZigzag W X X' ∧ ObjectwiseZigzag W Y Y' ∧ Nonempty (Interleaving X' Y' hv)) := by
  rfl

/-- Logical unfolding characterization of `AreHomotopyInterleaved`. -/
@[grind =]
lemma areHomotopyInterleaved_iff (W : MorphismProperty C) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) :
    AreHomotopyInterleaved W X Y hv ↔
      ∃ X' Y' : Preorder.Diagram P C,
        ObjectwiseZigzag W X X' ∧ ObjectwiseZigzag W Y Y' ∧ Nonempty (Interleaving X' Y' hv) :=
  Iff.rfl

/-- Two persistence diagrams `X, Y : Preorder.Diagram P C` are `v`-homotopy-commutative
interleaved (`0 ≤ v`) along `γ : C ⥤ D` if `X ⋙ γ` and `Y ⋙ γ` admit a strict `v`-interleaving in
`Preorder.Diagram P D`. -/
def AreHomotopyCommInterleaved (γ : C ⥤ D) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) : Prop :=
  Nonempty (Interleaving (X ⋙ γ) (Y ⋙ γ) hv)

/-- Definitional unfolding of `AreHomotopyCommInterleaved`. -/
lemma areHomotopyCommInterleaved_def (γ : C ⥤ D) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) :
    AreHomotopyCommInterleaved γ X Y hv = Nonempty (Interleaving (X ⋙ γ) (Y ⋙ γ) hv) := by rfl

/-- Logical unfolding characterization of `AreHomotopyCommInterleaved`. -/
@[simp, grind =]
lemma areHomotopyCommInterleaved_iff (γ : C ⥤ D) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) :
    AreHomotopyCommInterleaved γ X Y hv ↔ Nonempty (Interleaving (X ⋙ γ) (Y ⋙ γ) hv) := Iff.rfl

/-- Two persistence diagrams `X, Y : Preorder.Diagram P C` are `v`-interleaved in the homotopy
category (`0 ≤ v`) along `H : Preorder.Diagram P C ⥤ D` if there exist replacement diagrams
`X', Y'` with `H.obj X' ≅ H.obj X` and `H.obj Y' ≅ H.obj Y` and `v`-shifted natural transformations
`φ : X' ⟶ Y'[v]` and `ψ : Y' ⟶ X'[v]` whose two-step composites agree with the `(v + v)`-shift
transitions in `D` under `H.map`. -/
def AreHomotopyCatInterleaved (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) : Prop :=
  ∃ X' Y' : Preorder.Diagram P C,
    Nonempty (H.obj X' ≅ H.obj X) ∧ Nonempty (H.obj Y' ≅ H.obj Y) ∧
      ∃ (φ : X' ⟶ (Preorder.shiftDiagramFunctor v).obj Y')
        (ψ : Y' ⟶ (Preorder.shiftDiagramFunctor v).obj X'),
        H.map (φ ≫ (Preorder.shiftDiagramFunctor v).map ψ ≫
            (Preorder.shiftDiagramAddIso C v v).hom.app X') =
          H.map (Preorder.diagramShiftNatTrans X' (add_nonneg hv hv)) ∧
        H.map (ψ ≫ (Preorder.shiftDiagramFunctor v).map φ ≫
            (Preorder.shiftDiagramAddIso C v v).hom.app Y') =
          H.map (Preorder.diagramShiftNatTrans Y' (add_nonneg hv hv))

/-- Definitional unfolding of `AreHomotopyCatInterleaved`. -/
lemma areHomotopyCatInterleaved_def (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C)
    {v : P} (hv : 0 ≤ v) :
    AreHomotopyCatInterleaved H X Y hv =
      (∃ X' Y' : Preorder.Diagram P C,
        Nonempty (H.obj X' ≅ H.obj X) ∧ Nonempty (H.obj Y' ≅ H.obj Y) ∧
          ∃ (φ : X' ⟶ (Preorder.shiftDiagramFunctor v).obj Y')
            (ψ : Y' ⟶ (Preorder.shiftDiagramFunctor v).obj X'),
            H.map (φ ≫ (Preorder.shiftDiagramFunctor v).map ψ ≫
                (Preorder.shiftDiagramAddIso C v v).hom.app X') =
              H.map (Preorder.diagramShiftNatTrans X' (add_nonneg hv hv)) ∧
            H.map (ψ ≫ (Preorder.shiftDiagramFunctor v).map φ ≫
                (Preorder.shiftDiagramAddIso C v v).hom.app Y') =
              H.map (Preorder.diagramShiftNatTrans Y' (add_nonneg hv hv))) := by rfl

/-- Logical unfolding characterization of `AreHomotopyCatInterleaved`. -/
@[grind =]
lemma areHomotopyCatInterleaved_iff (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C)
    {v : P} (hv : 0 ≤ v) :
    AreHomotopyCatInterleaved H X Y hv ↔
      ∃ X' Y' : Preorder.Diagram P C,
        Nonempty (H.obj X' ≅ H.obj X) ∧ Nonempty (H.obj Y' ≅ H.obj Y) ∧
          ∃ (φ : X' ⟶ (Preorder.shiftDiagramFunctor v).obj Y')
            (ψ : Y' ⟶ (Preorder.shiftDiagramFunctor v).obj X'),
            H.map (φ ≫ (Preorder.shiftDiagramFunctor v).map ψ ≫
                (Preorder.shiftDiagramAddIso C v v).hom.app X') =
              H.map (Preorder.diagramShiftNatTrans X' (add_nonneg hv hv)) ∧
            H.map (ψ ≫ (Preorder.shiftDiagramFunctor v).map φ ≫
                (Preorder.shiftDiagramAddIso C v v).hom.app Y') =
              H.map (Preorder.diagramShiftNatTrans Y' (add_nonneg hv hv)) := Iff.rfl

/-- Extended homotopy interleaving distance `d_HI^σ(W; X, Y)` in `ℝ≥0∞` along a monotone additive
shift ray `σ : ℝ≥0 →+ P`. -/
noncomputable def homotopyInterleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (W : MorphismProperty C) (X Y : Preorder.Diagram P C) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ δ)})

/-- Definitional unfolding of `homotopyInterleavingDist`. -/
lemma homotopyInterleavingDist_def {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (W : MorphismProperty C)
    (X Y : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ W X Y =
      sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ δ)}) := by rfl

/-- Extended homotopy-commutative interleaving distance `d_HC^σ(γ; X, Y)` in `ℝ≥0∞` along a
monotone additive shift ray `σ : ℝ≥0 →+ P`. -/
noncomputable def homotopyCommInterleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    (X Y : Preorder.Diagram P C) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | AreHomotopyCommInterleaved γ X Y (monotone_shift_nonneg hσ δ)})

/-- Definitional unfolding of `homotopyCommInterleavingDist`. -/
lemma homotopyCommInterleavingDist_def {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Y =
      sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | AreHomotopyCommInterleaved γ X Y (monotone_shift_nonneg hσ δ)}) := by rfl

/-- Extended homotopy-category interleaving distance `d_IHC^σ(H; X, Y)` in `ℝ≥0∞` along a monotone
additive shift ray `σ : ℝ≥0 →+ P`. -/
noncomputable def homotopyCatInterleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
    {δ : ℝ≥0 | AreHomotopyCatInterleaved H X Y (monotone_shift_nonneg hσ δ)})

/-- Definitional unfolding of `homotopyCatInterleavingDist`. -/
lemma homotopyCatInterleavingDist_def {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ H X Y =
      sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
        {δ : ℝ≥0 | AreHomotopyCatInterleaved H X Y (monotone_shift_nonneg hσ δ)}) := by rfl
end HomotopyInterleavingDefs
section RealHomotopyInterleavingDefs

variable {C D : Type*} [Category* C] [Category* D]

/-- Standard 1-parameter homotopy interleaving distance `d_HI(W; X, Y)` in `ℝ≥0∞` on
`Preorder.Diagram ℝ C` along `Preorder.realShiftRay`. -/
noncomputable def realHomotopyInterleavingDist (W : MorphismProperty C)
    (X Y : Preorder.Diagram ℝ C) : ℝ≥0∞ :=
  homotopyInterleavingDist Preorder.monotone_realShiftRay W X Y

/-- Definitional unfolding of `realHomotopyInterleavingDist`. -/
lemma realHomotopyInterleavingDist_def (W : MorphismProperty C) (X Y : Preorder.Diagram ℝ C) :
    realHomotopyInterleavingDist W X Y =
      homotopyInterleavingDist Preorder.monotone_realShiftRay W X Y := by rfl

/-- Standard 1-parameter homotopy-commutative interleaving distance `d_HC(γ; X, Y)` in `ℝ≥0∞` on
`Preorder.Diagram ℝ C` along `Preorder.realShiftRay`. -/
noncomputable def realHomotopyCommInterleavingDist (γ : C ⥤ D)
    (X Y : Preorder.Diagram ℝ C) : ℝ≥0∞ :=
  homotopyCommInterleavingDist Preorder.monotone_realShiftRay γ X Y

/-- Definitional unfolding of `realHomotopyCommInterleavingDist`. -/
lemma realHomotopyCommInterleavingDist_def (γ : C ⥤ D) (X Y : Preorder.Diagram ℝ C) :
    realHomotopyCommInterleavingDist γ X Y =
      homotopyCommInterleavingDist Preorder.monotone_realShiftRay γ X Y := by rfl

/-- Standard 1-parameter homotopy-category interleaving distance `d_IHC(H; X, Y)` in `ℝ≥0∞` on
`Preorder.Diagram ℝ C` along `Preorder.realShiftRay`. -/
noncomputable def realHomotopyCatInterleavingDist (H : Preorder.Diagram ℝ C ⥤ D)
    (X Y : Preorder.Diagram ℝ C) : ℝ≥0∞ :=
  homotopyCatInterleavingDist Preorder.monotone_realShiftRay H X Y

/-- Definitional unfolding of `realHomotopyCatInterleavingDist`. -/
lemma realHomotopyCatInterleavingDist_def (H : Preorder.Diagram ℝ C ⥤ D)
    (X Y : Preorder.Diagram ℝ C) :
    realHomotopyCatInterleavingDist H X Y =
      homotopyCatInterleavingDist Preorder.monotone_realShiftRay H X Y := by rfl
end RealHomotopyInterleavingDefs
section HomotopyInterleavingHierarchy

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C D : Type*} [Category* C] [Category* D]

/-- Any `σ δ`-homotopy interleaving bounds `homotopyInterleavingDist hσ W X Y` above by `δ`. -/
theorem homotopyInterleavingDist_le_of_areHomotopyInterleaved {σ : ℝ≥0 →+ P} {hσ : Monotone σ}
    {W : MorphismProperty C} {X Y : Preorder.Diagram P C} {δ : ℝ≥0}
    (h : AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ δ)) :
    homotopyInterleavingDist hσ W X Y ≤ (δ : ℝ≥0∞) :=
  sInf_le ⟨δ, h, rfl⟩

/-- Any `σ δ`-homotopy-commutative interleaving bounds `homotopyCommInterleavingDist hσ γ X Y`
above by `δ`. -/
theorem homotopyCommInterleavingDist_le_of_areHomotopyCommInterleaved {σ : ℝ≥0 →+ P}
    {hσ : Monotone σ} {γ : C ⥤ D} {X Y : Preorder.Diagram P C} {δ : ℝ≥0}
    (h : AreHomotopyCommInterleaved γ X Y (monotone_shift_nonneg hσ δ)) :
    homotopyCommInterleavingDist hσ γ X Y ≤ (δ : ℝ≥0∞) :=
  sInf_le ⟨δ, h, rfl⟩

/-- Any `σ δ`-interleaving in the homotopy category bounds `homotopyCatInterleavingDist hσ H X Y`
above by `δ`. -/
theorem homotopyCatInterleavingDist_le_of_areHomotopyCatInterleaved {σ : ℝ≥0 →+ P}
    {hσ : Monotone σ} {H : Preorder.Diagram P C ⥤ D} {X Y : Preorder.Diagram P C} {δ : ℝ≥0}
    (h : AreHomotopyCatInterleaved H X Y (monotone_shift_nonneg hσ δ)) :
    homotopyCatInterleavingDist hσ H X Y ≤ (δ : ℝ≥0∞) :=
  sInf_le ⟨δ, h, rfl⟩

/-- Shift monotonicity of `AreHomotopyInterleaved` in `0 ≤ v ≤ w`. -/
theorem AreHomotopyInterleaved.mono {W : MorphismProperty C} {X Y : Preorder.Diagram P C}
    {v w : P} {hv : 0 ≤ v} (hvw : v ≤ w) (h : AreHomotopyInterleaved W X Y hv) :
    AreHomotopyInterleaved W X Y (hv.trans hvw) := by
  rcases h with ⟨X', Y', hX, hY, ⟨I⟩⟩
  exact ⟨X', Y', hX, hY, ⟨I.mono hvw⟩⟩

/-- Shift monotonicity of `AreHomotopyCommInterleaved` in `0 ≤ v ≤ w`. -/
theorem AreHomotopyCommInterleaved.mono {γ : C ⥤ D} {X Y : Preorder.Diagram P C} {v w : P}
    {hv : 0 ≤ v} (hvw : v ≤ w) (h : AreHomotopyCommInterleaved γ X Y hv) :
    AreHomotopyCommInterleaved γ X Y (hv.trans hvw) := by
  rcases h with ⟨I⟩
  exact ⟨I.mono hvw⟩

/-- Enlarging `W ≤ W'` preserves `AreHomotopyInterleaved`. -/
theorem AreHomotopyInterleaved.mono_morphismProperty {W W' : MorphismProperty C} (hWW' : W ≤ W')
    {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v} (h : AreHomotopyInterleaved W X Y hv) :
    AreHomotopyInterleaved W' X Y hv := by
  rcases h with ⟨X', Y', hX, hY, hI⟩
  exact ⟨X', Y', hX.mono hWW', hY.mono hWW', hI⟩

/-- Antitonicity of `homotopyInterleavingDist` with respect to `W ≤ W'`. -/
theorem homotopyInterleavingDist_anti {σ : ℝ≥0 →+ P} (hσ : Monotone σ) {W W' : MorphismProperty C}
    (hWW' : W ≤ W') (X Y : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ W' X Y ≤ homotopyInterleavingDist hσ W X Y := by
  rw [homotopyInterleavingDist_def hσ W X Y, le_sInf_iff]
  rintro _ ⟨δ, h, rfl⟩
  exact homotopyInterleavingDist_le_of_areHomotopyInterleaved (h.mono_morphismProperty hWW')

/-- Exact identification `homotopyCommInterleavingDist hσ γ X Y = interleavingDist σ hσ (X ⋙ γ)
(Y ⋙ γ)`. -/
theorem homotopyCommInterleavingDist_eq_interleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (γ : C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Y = interleavingDist σ hσ (X ⋙ γ) (Y ⋙ γ) := by rfl

/-- Self-vanishing of `homotopyCommInterleavingDist`. -/
@[simp]
theorem homotopyCommInterleavingDist_self {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    (X : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X X = 0 :=
  interleavingDist_self σ hσ (X ⋙ γ)

/-- Symmetry of `homotopyCommInterleavingDist`. -/
theorem homotopyCommInterleavingDist_comm {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Y = homotopyCommInterleavingDist hσ γ Y X :=
  interleavingDist_comm σ hσ (X ⋙ γ) (Y ⋙ γ)

/-- Triangle inequality for `homotopyCommInterleavingDist`. -/
theorem homotopyCommInterleavingDist_triangle {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    (X Y Z : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Z ≤
      homotopyCommInterleavingDist hσ γ X Y + homotopyCommInterleavingDist hσ γ Y Z :=
  interleavingDist_triangle σ hσ (X ⋙ γ) (Y ⋙ γ) (Z ⋙ γ)

/-- Natural isomorphism `X ≅ Y` implies `homotopyCommInterleavingDist hσ γ X Y = 0`. -/
theorem homotopyCommInterleavingDist_eq_zero_of_iso {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    {X Y : Preorder.Diagram P C} (e : X ≅ Y) :
    homotopyCommInterleavingDist hσ γ X Y = 0 :=
  interleavingDist_eq_zero_of_iso σ hσ (Functor.isoWhiskerRight e γ)

/-- Natural-isomorphism invariance of `homotopyCommInterleavingDist`. -/
theorem homotopyCommInterleavingDist_congr_iso {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (γ : C ⥤ D)
    {X X' Y Y' : Preorder.Diagram P C} (eX : X ≅ X') (eY : Y ≅ Y') :
    homotopyCommInterleavingDist hσ γ X Y = homotopyCommInterleavingDist hσ γ X' Y' := by
  refine le_antisymm ?_ ?_
  · calc homotopyCommInterleavingDist hσ γ X Y
        ≤ homotopyCommInterleavingDist hσ γ X X' + homotopyCommInterleavingDist hσ γ X' Y :=
          homotopyCommInterleavingDist_triangle hσ γ X X' Y
      _ = homotopyCommInterleavingDist hσ γ X' Y := by
          rw [homotopyCommInterleavingDist_eq_zero_of_iso hσ γ eX, zero_add]
      _ ≤ homotopyCommInterleavingDist hσ γ X' Y' + homotopyCommInterleavingDist hσ γ Y' Y :=
          homotopyCommInterleavingDist_triangle hσ γ X' Y' Y
      _ = homotopyCommInterleavingDist hσ γ X' Y' := by
          rw [homotopyCommInterleavingDist_eq_zero_of_iso hσ γ eY.symm, add_zero]
  · calc homotopyCommInterleavingDist hσ γ X' Y'
        ≤ homotopyCommInterleavingDist hσ γ X' X + homotopyCommInterleavingDist hσ γ X Y' :=
          homotopyCommInterleavingDist_triangle hσ γ X' X Y'
      _ = homotopyCommInterleavingDist hσ γ X Y' := by
          rw [homotopyCommInterleavingDist_eq_zero_of_iso hσ γ eX.symm, zero_add]
      _ ≤ homotopyCommInterleavingDist hσ γ X Y + homotopyCommInterleavingDist hσ γ Y Y' :=
          homotopyCommInterleavingDist_triangle hσ γ X Y Y'
      _ = homotopyCommInterleavingDist hσ γ X Y := by
          rw [homotopyCommInterleavingDist_eq_zero_of_iso hσ γ eY, add_zero]

/-- `homotopyCommInterleavingDist` is bounded above by the strict interleaving distance. -/
theorem homotopyCommInterleavingDist_le_interleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (γ : C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Y ≤ interleavingDist σ hσ X Y :=
  interleavingDist_whiskerRight_le σ hσ X Y γ

/-- For any strict `v`-interleaving `I : Interleaving X Y hv`, the diagram-level two-step shift
composite `φ ≫ ψ[v] ≫ μ_{v, v, X}` equals `Preorder.diagramShiftNatTrans X (add_nonneg hv hv)` in
`Preorder.Diagram P C`. -/
theorem Interleaving.comp_shiftDiagramFunctor_map_psi {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (I : Interleaving X Y hv) :
    ((AsymmetricInterleaving.symmShiftEquiv X Y hv).symm I).φNatTrans ≫
        (Preorder.shiftDiagramFunctor v).map
          ((AsymmetricInterleaving.symmShiftEquiv X Y hv).symm I).ψNatTrans ≫
        (Preorder.shiftDiagramAddIso C v v).hom.app X =
      Preorder.diagramShiftNatTrans X (add_nonneg hv hv) := by
  ext p
  exact (Category.assoc (I.φ p) (I.ψ (p + v)) (X.map (homOfLE (add_assoc p v v).le))).symm.trans
    ((congrArg (fun k ↦ k ≫ X.map (homOfLE (add_assoc p v v).le)) (I.φ_ψ p)).trans
      ((X.map_comp _ _).symm.trans (congrArg X.map (Subsingleton.elim _ _))))

/-- Every strict `v`-interleaving induces a `v`-homotopy interleaving for any `W`. -/
theorem Interleaving.areHomotopyInterleaved {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving X Y hv) (W : MorphismProperty C) :
    AreHomotopyInterleaved W X Y hv :=
  ⟨X, Y, .refl X, .refl Y, ⟨I⟩⟩

/-- Every strict `v`-interleaving induces a `v`-interleaving in the homotopy category along any
functor `H : Preorder.Diagram P C ⥤ D`. -/
theorem Interleaving.areHomotopyCatInterleaved {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving X Y hv) (H : Preorder.Diagram P C ⥤ D) :
    AreHomotopyCatInterleaved H X Y hv :=
  ⟨X, Y, ⟨Iso.refl (H.obj X)⟩, ⟨Iso.refl (H.obj Y)⟩,
    ((AsymmetricInterleaving.symmShiftEquiv X Y hv).symm I).φNatTrans,
    ((AsymmetricInterleaving.symmShiftEquiv X Y hv).symm I).ψNatTrans,
    congrArg H.map (Interleaving.comp_shiftDiagramFunctor_map_psi I),
    congrArg H.map (Interleaving.comp_shiftDiagramFunctor_map_psi I.symm)⟩

/-- Symmetry of `AreHomotopyInterleaved`. -/
theorem AreHomotopyInterleaved.symm {W : MorphismProperty C} {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (h : AreHomotopyInterleaved W X Y hv) :
    AreHomotopyInterleaved W Y X hv := by
  rcases h with ⟨X', Y', hX, hY, ⟨I⟩⟩
  exact ⟨Y', X', hY, hX, ⟨I.symm⟩⟩

/-- Symmetry of `AreHomotopyCommInterleaved`. -/
theorem AreHomotopyCommInterleaved.symm {γ : C ⥤ D} {X Y : Preorder.Diagram P C} {v : P}
    {hv : 0 ≤ v} (h : AreHomotopyCommInterleaved γ X Y hv) :
    AreHomotopyCommInterleaved γ Y X hv := by
  rcases h with ⟨I⟩
  exact ⟨I.symm⟩

/-- Symmetry of `AreHomotopyCatInterleaved`. -/
theorem AreHomotopyCatInterleaved.symm {H : Preorder.Diagram P C ⥤ D} {X Y : Preorder.Diagram P C}
    {v : P} {hv : 0 ≤ v} (h : AreHomotopyCatInterleaved H X Y hv) :
    AreHomotopyCatInterleaved H Y X hv := by
  rcases h with ⟨X', Y', hX, hY, φ, ψ, hφψ, hψφ⟩
  exact ⟨Y', X', hY, hX, ψ, φ, hψφ, hφψ⟩

/-- Symmetry of `homotopyInterleavingDist`. -/
theorem homotopyInterleavingDist_comm {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (W : MorphismProperty C)
    (X Y : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ W X Y = homotopyInterleavingDist hσ W Y X := by
  have hset :
      {δ : ℝ≥0 | AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ δ)} =
        {δ : ℝ≥0 | AreHomotopyInterleaved W Y X (monotone_shift_nonneg hσ δ)} :=
    Set.ext fun _ ↦ ⟨AreHomotopyInterleaved.symm, AreHomotopyInterleaved.symm⟩
  rw [homotopyInterleavingDist_def, homotopyInterleavingDist_def, hset]

/-- Symmetry of `homotopyCatInterleavingDist`. -/
theorem homotopyCatInterleavingDist_comm {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ H X Y = homotopyCatInterleavingDist hσ H Y X := by
  have hset :
      {δ : ℝ≥0 | AreHomotopyCatInterleaved H X Y (monotone_shift_nonneg hσ δ)} =
        {δ : ℝ≥0 | AreHomotopyCatInterleaved H Y X (monotone_shift_nonneg hσ δ)} :=
    Set.ext fun δ ↦ ⟨AreHomotopyCatInterleaved.symm (hv := monotone_shift_nonneg hσ δ),
      AreHomotopyCatInterleaved.symm (hv := monotone_shift_nonneg hσ δ)⟩
  rw [homotopyCatInterleavingDist_def, homotopyCatInterleavingDist_def, hset]

/-- Left invariance of `AreHomotopyInterleaved` under `ObjectwiseZigzag W`. -/
theorem AreHomotopyInterleaved.of_zigzag_left {W : MorphismProperty C}
    {X₁ X₂ Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v} (hX : ObjectwiseZigzag W X₁ X₂)
    (h : AreHomotopyInterleaved W X₂ Y hv) :
    AreHomotopyInterleaved W X₁ Y hv := by
  rcases h with ⟨X', Y', hX₂, hY, hI⟩
  exact ⟨X', Y', hX.trans hX₂, hY, hI⟩

/-- Right invariance of `AreHomotopyInterleaved` under `ObjectwiseZigzag W`. -/
theorem AreHomotopyInterleaved.of_zigzag_right {W : MorphismProperty C}
    {X Y₁ Y₂ : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v} (hY : ObjectwiseZigzag W Y₁ Y₂)
    (h : AreHomotopyInterleaved W X Y₂ hv) :
    AreHomotopyInterleaved W X Y₁ hv := by
  rcases h with ⟨X', Y', hX, hY₂, hI⟩
  exact ⟨X', Y', hX, hY.trans hY₂, hI⟩

/-- Invariance of `AreHomotopyInterleaved` across objectwise `W`-zigzags in both arguments. -/
theorem areHomotopyInterleaved_congr_zigzag {W : MorphismProperty C}
    {X X' Y Y' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (hX : ObjectwiseZigzag W X X') (hY : ObjectwiseZigzag W Y Y') :
    AreHomotopyInterleaved W X Y hv ↔ AreHomotopyInterleaved W X' Y' hv :=
  ⟨fun h ↦ (h.of_zigzag_left hX.symm).of_zigzag_right hY.symm,
    fun h ↦ (h.of_zigzag_left hX).of_zigzag_right hY⟩

/-- Invariance of `homotopyInterleavingDist` under objectwise `W`-zigzags in both arguments. -/
theorem homotopyInterleavingDist_congr_zigzag {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    {W : MorphismProperty C} {X X' Y Y' : Preorder.Diagram P C}
    (hX : ObjectwiseZigzag W X X') (hY : ObjectwiseZigzag W Y Y') :
    homotopyInterleavingDist hσ W X Y = homotopyInterleavingDist hσ W X' Y' := by
  have hset :
      {δ : ℝ≥0 | AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ δ)} =
        {δ : ℝ≥0 | AreHomotopyInterleaved W X' Y' (monotone_shift_nonneg hσ δ)} :=
    Set.ext fun _ ↦ areHomotopyInterleaved_congr_zigzag hX hY
  rw [homotopyInterleavingDist_def, homotopyInterleavingDist_def, hset]

/-- `homotopyInterleavingDist` vanishes whenever `X` and `Y` are connected by an objectwise
`W`-zigzag. -/
theorem homotopyInterleavingDist_eq_zero_of_zigzag {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    {W : MorphismProperty C} {X Y : Preorder.Diagram P C} (hXY : ObjectwiseZigzag W X Y) :
    homotopyInterleavingDist hσ W X Y = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have h0 : AreHomotopyInterleaved W X Y (monotone_shift_nonneg hσ 0) :=
    ⟨Y, Y, hXY, .refl Y, ⟨(Interleaving.refl Y).mono (map_zero σ).symm.le⟩⟩
  simpa only [ENNReal.coe_zero] using homotopyInterleavingDist_le_of_areHomotopyInterleaved h0

/-- Self-vanishing of `homotopyInterleavingDist`. -/
@[simp]
theorem homotopyInterleavingDist_self {σ : ℝ≥0 →+ P} (hσ : Monotone σ) (W : MorphismProperty C)
    (X : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ W X X = 0 :=
  homotopyInterleavingDist_eq_zero_of_zigzag hσ (.refl X)

/-- Self-vanishing of `homotopyCatInterleavingDist`. -/
@[simp]
theorem homotopyCatInterleavingDist_self {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (H : Preorder.Diagram P C ⥤ D) (X : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ H X X = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have h0 : AreHomotopyCatInterleaved H X X (monotone_shift_nonneg hσ 0) :=
    Interleaving.areHomotopyCatInterleaved ((Interleaving.refl X).mono (map_zero σ).symm.le) H
  simpa only [ENNReal.coe_zero] using homotopyCatInterleavingDist_le_of_areHomotopyCatInterleaved h0

/-- `homotopyInterleavingDist` is bounded above by the strict interleaving distance. -/
theorem homotopyInterleavingDist_le_interleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (W : MorphismProperty C) (X Y : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ W X Y ≤ interleavingDist σ hσ X Y := by
  rw [interleavingDist_def σ hσ X Y, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact homotopyInterleavingDist_le_of_areHomotopyInterleaved
    (Interleaving.areHomotopyInterleaved I W)

/-- `homotopyCatInterleavingDist` is bounded above by the strict interleaving distance. -/
theorem homotopyCatInterleavingDist_le_interleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (H : Preorder.Diagram P C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ H X Y ≤ interleavingDist σ hσ X Y := by
  rw [interleavingDist_def σ hσ X Y, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact homotopyCatInterleavingDist_le_of_areHomotopyCatInterleaved
    (Interleaving.areHomotopyCatInterleaved I H)

private lemma whiskeringRight_shift_triangle {X' Y' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    {γ : C ⥤ D} (φ : X' ⟶ (Preorder.shiftDiagramFunctor v).obj Y')
    (ψ : Y' ⟶ (Preorder.shiftDiagramFunctor v).obj X')
    (h : ((Functor.whiskeringRight P C D).obj γ).map
        (φ ≫ (Preorder.shiftDiagramFunctor v).map ψ ≫
          (Preorder.shiftDiagramAddIso C v v).hom.app X') =
      ((Functor.whiskeringRight P C D).obj γ).map
        (Preorder.diagramShiftNatTrans X' (add_nonneg hv hv)))
    (p : P) :
    γ.map (φ.app p) ≫ γ.map (ψ.app (p + v)) =
      (X' ⋙ γ).map
        (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) := by
  have hp :
      γ.map (φ.app p ≫ ψ.app (p + v) ≫ X'.map (homOfLE (add_assoc p v v).le)) =
        γ.map (X'.map (homOfLE (le_add_of_nonneg_right (add_nonneg hv hv)))) :=
    congrArg (fun α ↦ α.app p) h
  let ule : ((Preorder.shiftDiagramFunctor v).obj X').obj (p + v) ⟶ X'.obj (p + (v + v)) :=
    X'.map (homOfLE (add_assoc p v v).le)
  let uge : X'.obj (p + (v + v)) ⟶ ((Preorder.shiftDiagramFunctor v).obj X').obj (p + v) :=
    X'.map (homOfLE (add_assoc p v v).ge)
  have hid : γ.map ule ≫ γ.map uge =
      𝟙 (γ.obj (((Preorder.shiftDiagramFunctor v).obj X').obj (p + v))) :=
    (γ.map_comp ule uge).symm.trans ((congrArg γ.map
      ((X'.map_comp _ _).symm.trans ((congrArg X'.map (Subsingleton.elim _ _)).trans
        (X'.map_id _)))).trans (γ.map_id _))
  have hcomp : (γ.map (φ.app p) ≫ γ.map (ψ.app (p + v))) ≫ (γ.map ule ≫ γ.map uge) =
      γ.map (φ.app p ≫ ψ.app (p + v) ≫ ule) ≫ γ.map uge :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ γ.map (φ.app p) ≫ k)
        ((Category.assoc (γ.map (ψ.app (p + v))) (γ.map ule) (γ.map uge)).symm.trans
          (congrArg (fun k ↦ k ≫ γ.map uge) (γ.map_comp (ψ.app (p + v)) ule).symm))).trans
        ((Category.assoc (γ.map (φ.app p)) _ (γ.map uge)).symm.trans
          (congrArg (fun k ↦ k ≫ γ.map uge) (γ.map_comp (φ.app p) _).symm)))
  have htail : γ.map (X'.map (homOfLE (le_add_of_nonneg_right (add_nonneg hv hv)))) ≫ γ.map uge =
      (X' ⋙ γ).map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) :=
    (γ.map_comp _ uge).symm.trans (congrArg γ.map
      ((X'.map_comp _ _).symm.trans (congrArg X'.map (Subsingleton.elim _ _))))
  exact (Category.comp_id _).symm.trans
    ((congrArg (fun k ↦ (γ.map (φ.app p) ≫ γ.map (ψ.app (p + v))) ≫ k) hid.symm).trans
      (hcomp.trans ((congrArg (fun k ↦ k ≫ γ.map uge) hp).trans htail)))

/-- Every `v`-interleaving in the homotopy category along `(Functor.whiskeringRight P C D).obj γ`
induces a `v`-homotopy-commutative interleaving along `γ`. -/
theorem AreHomotopyCatInterleaved.toAreHomotopyCommInterleaved {γ : C ⥤ D}
    {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (h : AreHomotopyCatInterleaved ((Functor.whiskeringRight P C D).obj γ) X Y hv) :
    AreHomotopyCommInterleaved γ X Y hv := by
  rcases h with ⟨X', Y', ⟨eX⟩, ⟨eY⟩, φ, ψ, hφψ, hψφ⟩
  let I' : Interleaving (X' ⋙ γ) (Y' ⋙ γ) hv :=
    { φ := fun p ↦ γ.map (φ.app p)
      ψ := fun p ↦ γ.map (ψ.app p)
      naturality_φ := fun hle ↦
        (γ.map_comp _ _).symm.trans
          ((congrArg γ.map (φ.naturality (homOfLE hle))).trans (γ.map_comp _ _))
      naturality_ψ := fun hle ↦
        (γ.map_comp _ _).symm.trans
          ((congrArg γ.map (ψ.naturality (homOfLE hle))).trans (γ.map_comp _ _))
      φ_ψ := whiskeringRight_shift_triangle (hv := hv) φ ψ hφψ
      ψ_φ := whiskeringRight_shift_triangle (hv := hv) ψ φ hψφ }
  exact ⟨Interleaving.congrIso eX eY I'⟩

/-- Comparison inequality `d_HC^σ(γ; X, Y) ≤ d_IHC^σ(γ_*; X, Y)`. -/
theorem homotopyCommInterleavingDist_le_homotopyCatInterleavingDist {σ : ℝ≥0 →+ P}
    (hσ : Monotone σ) (γ : C ⥤ D) (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ γ X Y ≤
      homotopyCatInterleavingDist hσ ((Functor.whiskeringRight P C D).obj γ) X Y := by
  rw [homotopyCatInterleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, h, rfl⟩
  exact homotopyCommInterleavingDist_le_of_areHomotopyCommInterleaved
    h.toAreHomotopyCommInterleaved

/-- If `H : Preorder.Diagram P C ⥤ D` inverts `W.functorCategory P`, every `v`-homotopy
interleaving induces a `v`-interleaving in the homotopy category along `H`. -/
theorem AreHomotopyInterleaved.toAreHomotopyCatInterleaved {W : MorphismProperty C}
    {H : Preorder.Diagram P C ⥤ D} (hH : (W.functorCategory P).IsInvertedBy H)
    {X Y : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v} (h : AreHomotopyInterleaved W X Y hv) :
    AreHomotopyCatInterleaved H X Y hv := by
  rcases h with ⟨X', Y', hX, hY, ⟨I⟩⟩
  obtain ⟨eX⟩ := hX.symm.inverts hH
  obtain ⟨eY⟩ := hY.symm.inverts hH
  exact ⟨X', Y', ⟨eX⟩, ⟨eY⟩,
    ((AsymmetricInterleaving.symmShiftEquiv X' Y' hv).symm I).φNatTrans,
    ((AsymmetricInterleaving.symmShiftEquiv X' Y' hv).symm I).ψNatTrans,
    congrArg H.map (Interleaving.comp_shiftDiagramFunctor_map_psi I),
    congrArg H.map (Interleaving.comp_shiftDiagramFunctor_map_psi I.symm)⟩

/-- If `H : Preorder.Diagram P C ⥤ D` inverts `W.functorCategory P`, then
`d_IHC^σ(H; X, Y) ≤ d_HI^σ(W; X, Y)`. -/
theorem homotopyCatInterleavingDist_le_homotopyInterleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    {W : MorphismProperty C} {H : Preorder.Diagram P C ⥤ D}
    (hH : (W.functorCategory P).IsInvertedBy H) (X Y : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ H X Y ≤ homotopyInterleavingDist hσ W X Y := by
  rw [homotopyInterleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, h, rfl⟩
  exact homotopyCatInterleavingDist_le_of_areHomotopyCatInterleaved
    (h.toAreHomotopyCatInterleaved hH)

/-- If `L : C ⥤ D` inverts `W`, then `d_IHC^σ(L_*; X, Y) ≤ d_HI^σ(W; X, Y)`. -/
theorem homotopyCatInterleavingDist_whiskeringRight_le_homotopyInterleavingDist {σ : ℝ≥0 →+ P}
    (hσ : Monotone σ) {W : MorphismProperty C} {L : C ⥤ D} (hL : W.IsInvertedBy L)
    (X Y : Preorder.Diagram P C) :
    homotopyCatInterleavingDist hσ ((Functor.whiskeringRight P C D).obj L) X Y ≤
      homotopyInterleavingDist hσ W X Y :=
  homotopyCatInterleavingDist_le_homotopyInterleavingDist hσ
    (MorphismProperty.IsInvertedBy.whiskeringRight hL) X Y

/-- If `L : C ⥤ D` inverts `W`, then `d_HC^σ(L; X, Y) ≤ d_HI^σ(W; X, Y)`. -/
theorem homotopyCommInterleavingDist_le_homotopyInterleavingDist {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    {W : MorphismProperty C} {L : C ⥤ D} (hL : W.IsInvertedBy L) (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ L X Y ≤ homotopyInterleavingDist hσ W X Y :=
  (homotopyCommInterleavingDist_le_homotopyCatInterleavingDist hσ L X Y).trans
    (homotopyCatInterleavingDist_whiskeringRight_le_homotopyInterleavingDist hσ hL X Y)

/-- Full four-term localization comparison hierarchy when `L : C ⥤ D` inverts `W`:
`d_HC^σ(L; X, Y) ≤ d_IHC^σ(L_*; X, Y) ≤ d_HI^σ(W; X, Y) ≤ d_I^σ(X, Y)`. -/
theorem homotopyInterleavingDist_localization_chain {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    {W : MorphismProperty C} {L : C ⥤ D} (hL : W.IsInvertedBy L) (X Y : Preorder.Diagram P C) :
    homotopyCommInterleavingDist hσ L X Y ≤
        homotopyCatInterleavingDist hσ ((Functor.whiskeringRight P C D).obj L) X Y ∧
      homotopyCatInterleavingDist hσ ((Functor.whiskeringRight P C D).obj L) X Y ≤
        homotopyInterleavingDist hσ W X Y ∧
      homotopyInterleavingDist hσ W X Y ≤ interleavingDist σ hσ X Y :=
  ⟨homotopyCommInterleavingDist_le_homotopyCatInterleavingDist hσ L X Y,
    homotopyCatInterleavingDist_whiskeringRight_le_homotopyInterleavingDist hσ hL X Y,
    homotopyInterleavingDist_le_interleavingDist hσ W X Y⟩
end HomotopyInterleavingHierarchy
section RealHomotopyInterleavingHierarchy

variable {C D : Type*} [Category* C] [Category* D]

/-- 1-parameter comparison `d_HC(γ; X, Y) ≤ d_IHC(γ_*; X, Y)`. -/
theorem realHomotopyCommInterleavingDist_le_realHomotopyCatInterleavingDist (γ : C ⥤ D)
    (X Y : Preorder.Diagram ℝ C) :
    realHomotopyCommInterleavingDist γ X Y ≤
      realHomotopyCatInterleavingDist ((Functor.whiskeringRight ℝ C D).obj γ) X Y :=
  homotopyCommInterleavingDist_le_homotopyCatInterleavingDist Preorder.monotone_realShiftRay γ X Y

/-- 1-parameter localization comparison `d_IHC(L_*; X, Y) ≤ d_HI(W; X, Y)` when `L` inverts `W`. -/
theorem realHomotopyCatInterleavingDist_whiskeringRight_le_realHomotopyInterleavingDist
    {W : MorphismProperty C} {L : C ⥤ D} (hL : W.IsInvertedBy L) (X Y : Preorder.Diagram ℝ C) :
    realHomotopyCatInterleavingDist ((Functor.whiskeringRight ℝ C D).obj L) X Y ≤
      realHomotopyInterleavingDist W X Y :=
  homotopyCatInterleavingDist_whiskeringRight_le_homotopyInterleavingDist
    Preorder.monotone_realShiftRay hL X Y

/-- 1-parameter comparison `d_HI(W; X, Y) ≤ d_I(X, Y)`. -/
theorem realHomotopyInterleavingDist_le_realInterleavingDist (W : MorphismProperty C)
    (X Y : Preorder.Diagram ℝ C) :
    realHomotopyInterleavingDist W X Y ≤ realInterleavingDist X Y :=
  homotopyInterleavingDist_le_interleavingDist Preorder.monotone_realShiftRay W X Y

/-- 1-parameter four-term localization comparison chain when `L : C ⥤ D` inverts `W`:
`d_HC(L; X, Y) ≤ d_IHC(L_*; X, Y) ≤ d_HI(W; X, Y) ≤ d_I(X, Y)`. -/
theorem realHomotopyInterleavingDist_localization_chain {W : MorphismProperty C} {L : C ⥤ D}
    (hL : W.IsInvertedBy L) (X Y : Preorder.Diagram ℝ C) :
    realHomotopyCommInterleavingDist L X Y ≤
        realHomotopyCatInterleavingDist ((Functor.whiskeringRight ℝ C D).obj L) X Y ∧
      realHomotopyCatInterleavingDist ((Functor.whiskeringRight ℝ C D).obj L) X Y ≤
        realHomotopyInterleavingDist W X Y ∧
      realHomotopyInterleavingDist W X Y ≤ realInterleavingDist X Y :=
  homotopyInterleavingDist_localization_chain Preorder.monotone_realShiftRay hL X Y
end RealHomotopyInterleavingHierarchy
section IsoAgreementAndSeparation

/-- With respect to `MorphismProperty.isomorphisms C`, `v`-homotopy interleaving is equivalent to
strict `v`-interleaving over any preordered additive commutative monoid `P`. -/
theorem areHomotopyInterleaved_isomorphisms_iff {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] (X Y : Preorder.Diagram P C) {v : P}
    (hv : 0 ≤ v) :
    AreHomotopyInterleaved (MorphismProperty.isomorphisms C) X Y hv ↔
      Nonempty (Interleaving X Y hv) := by
  refine ⟨fun h ↦ ?_, fun ⟨I⟩ ↦
    Interleaving.areHomotopyInterleaved I (MorphismProperty.isomorphisms C)⟩
  have hId : ((MorphismProperty.isomorphisms C).functorCategory P).IsInvertedBy
      (𝟭 (Preorder.Diagram P C)) := by
    intro F G α hα
    have : ∀ p : P, IsIso (α.app p) := fun p ↦ hα p
    exact NatIso.isIso_of_isIso_app α
  rcases h with ⟨X', Y', hX, hY, ⟨I⟩⟩
  obtain ⟨eX⟩ := hX.inverts hId
  obtain ⟨eY⟩ := hY.inverts hId
  exact ⟨Interleaving.congrIso eX.symm eY.symm I⟩

/-- Exact agreement `homotopyInterleavingDist hσ (MorphismProperty.isomorphisms C) X Y =
interleavingDist σ hσ X Y` over any preordered additive commutative monoid `P`. -/
@[simp]
theorem homotopyInterleavingDist_isomorphisms {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] {σ : ℝ≥0 →+ P} (hσ : Monotone σ)
    (X Y : Preorder.Diagram P C) :
    homotopyInterleavingDist hσ (MorphismProperty.isomorphisms C) X Y =
      interleavingDist σ hσ X Y := by
  have hset :
      {δ : ℝ≥0 |
          AreHomotopyInterleaved (MorphismProperty.isomorphisms C) X Y
            (monotone_shift_nonneg hσ δ)} =
        {δ : ℝ≥0 | Nonempty (Interleaving X Y (monotone_shift_nonneg hσ δ))} :=
    Set.ext fun δ ↦ areHomotopyInterleaved_isomorphisms_iff X Y (monotone_shift_nonneg hσ δ)
  rw [homotopyInterleavingDist_def, interleavingDist_def, hset]

/-- Exact 1-parameter agreement `realHomotopyInterleavingDist (MorphismProperty.isomorphisms C) X Y
= realInterleavingDist X Y`. -/
@[simp]
theorem realHomotopyInterleavingDist_isomorphisms {C : Type*} [Category* C]
    (X Y : Preorder.Diagram ℝ C) :
    realHomotopyInterleavingDist (MorphismProperty.isomorphisms C) X Y =
      realInterleavingDist X Y :=
  homotopyInterleavingDist_isomorphisms Preorder.monotone_realShiftRay X Y

/-- On 1-parameter step diagrams in `Fin 2`, `realHomotopyInterleavingDist` with respect to
isomorphisms evaluates to `ENNReal.ofReal |a - b|`. -/
theorem realHomotopyInterleavingDist_stepDiagram (a b : ℝ) :
    realHomotopyInterleavingDist (MorphismProperty.isomorphisms (Fin 2))
        (stepDiagram a) (stepDiagram b) =
      ENNReal.ofReal |a - b| := by
  rw [realHomotopyInterleavingDist_isomorphisms, realInterleavingDist_stepDiagram]

/-- Weak-equivalence class on the three-element poset `Fin 3` consisting of morphisms `u ⟶ w`
satisfying `u = 0 ↔ w = 0` (collapsing `{1, 2}` while keeping `0` separate). -/
def finThreeZeroSepProperty : MorphismProperty (Fin 3) :=
  fun u w _ ↦ u = 0 ↔ w = 0

/-- Definitional unfolding of `finThreeZeroSepProperty`. -/
lemma finThreeZeroSepProperty_def {u w : Fin 3} (f : u ⟶ w) :
    finThreeZeroSepProperty f = (u = 0 ↔ w = 0) := by rfl

/-- Membership characterization for `finThreeZeroSepProperty`. -/
@[simp, grind =]
lemma finThreeZeroSepProperty_iff {u w : Fin 3} (f : u ⟶ w) :
    finThreeZeroSepProperty f ↔ (u = 0 ↔ w = 0) := Iff.rfl

/-- 1-parameter threshold persistence diagram `ℝ ⥤ Fin 3` taking value `0` for `r < 0` and `k` for
`0 ≤ r`. -/
noncomputable def finThreeStepDiagram (k : Fin 3) : Preorder.Diagram ℝ (Fin 3) where
  obj r :=
    have := Classical.propDecidable (0 ≤ r)
    if 0 ≤ r then k else 0
  map {r _} f :=
    homOfLE <| by
      classical
      by_cases hr : 0 ≤ r
      · rw [ite_eq_left hr, ite_eq_left (hr.trans f.le)]
      · rw [ite_eq_right hr]; exact Fin.zero_le _

/-- Definitional object unfolding of `finThreeStepDiagram`. -/
lemma finThreeStepDiagram_def (k : Fin 3) (r : ℝ) :
    (finThreeStepDiagram k).obj r =
      (have := Classical.propDecidable (0 ≤ r); if 0 ≤ r then k else 0) := by rfl

/-- Value of `finThreeStepDiagram k` at nonnegative parameters `0 ≤ r`. -/
lemma finThreeStepDiagram_obj_of_nonneg (k : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    (finThreeStepDiagram k).obj r = k :=
  ite_eq_left hr

/-- Value of `finThreeStepDiagram k` at negative parameters `r < 0`. -/
lemma finThreeStepDiagram_obj_of_neg (k : Fin 3) {r : ℝ} (hr : r < 0) :
    (finThreeStepDiagram k).obj r = 0 :=
  ite_eq_right hr.not_ge

/-- Distinctness of the two `Fin 3` threshold diagrams `finThreeStepDiagram 1` and
`finThreeStepDiagram 2`. -/
theorem finThreeStepDiagram_one_ne_two :
    finThreeStepDiagram 1 ≠ finThreeStepDiagram 2 := by
  intro h
  have h0 : (finThreeStepDiagram 1).obj 0 = (finThreeStepDiagram 2).obj 0 :=
    congrArg (fun F ↦ F.obj 0) h
  rw [finThreeStepDiagram_obj_of_nonneg 1 le_rfl,
    finThreeStepDiagram_obj_of_nonneg 2 le_rfl] at h0
  exact absurd h0 (by decide)

/-- Canonical natural transformation `finThreeStepDiagram 1 ⟶ finThreeStepDiagram 2` in
`Preorder.Diagram ℝ (Fin 3)`. -/
noncomputable def finThreeStepOneToTwo :
    finThreeStepDiagram 1 ⟶ finThreeStepDiagram 2 where
  app r :=
    homOfLE <| by
      by_cases hr : 0 ≤ r
      · rw [finThreeStepDiagram_obj_of_nonneg 1 hr, finThreeStepDiagram_obj_of_nonneg 2 hr]
        decide
      · rw [finThreeStepDiagram_obj_of_neg 1 (lt_of_not_ge hr),
          finThreeStepDiagram_obj_of_neg 2 (lt_of_not_ge hr)]
  naturality _ _ _ := Subsingleton.elim _ _

/-- Component formula for `finThreeStepOneToTwo` at `r : ℝ`. -/
lemma finThreeStepOneToTwo_app (r : ℝ) :
    finThreeStepOneToTwo.app r =
      homOfLE (finThreeStepOneToTwo.app r).le := by rfl

/-- `finThreeStepDiagram 1` and `finThreeStepDiagram 2` are connected by a single-step
`finThreeZeroSepProperty`-zigzag. -/
theorem objectwiseZigzag_finThreeStepDiagram_one_two :
    ObjectwiseZigzag finThreeZeroSepProperty (finThreeStepDiagram 1) (finThreeStepDiagram 2) := by
  refine .of_hom finThreeStepOneToTwo fun r ↦ ?_
  rw [finThreeZeroSepProperty_iff]
  by_cases hr : 0 ≤ r
  · rw [finThreeStepDiagram_obj_of_nonneg 1 hr, finThreeStepDiagram_obj_of_nonneg 2 hr]
    decide
  · rw [finThreeStepDiagram_obj_of_neg 1 (lt_of_not_ge hr),
      finThreeStepDiagram_obj_of_neg 2 (lt_of_not_ge hr)]

/-- Vanishing homotopy interleaving distance (`= 0`) between `finThreeStepDiagram 1` and
`finThreeStepDiagram 2` with respect to `finThreeZeroSepProperty`. -/
@[simp]
theorem realHomotopyInterleavingDist_finThreeStepDiagram_one_two :
    realHomotopyInterleavingDist finThreeZeroSepProperty
        (finThreeStepDiagram 1) (finThreeStepDiagram 2) = 0 :=
  homotopyInterleavingDist_eq_zero_of_zigzag Preorder.monotone_realShiftRay
    objectwiseZigzag_finThreeStepDiagram_one_two

/-- Infinite strict interleaving distance (`= ⊤`) between `finThreeStepDiagram 1` and
`finThreeStepDiagram 2`, exhibiting infinite separation (`0` vs `⊤`) from
`realHomotopyInterleavingDist`. -/
@[simp]
theorem realInterleavingDist_finThreeStepDiagram_one_two :
    realInterleavingDist (finThreeStepDiagram 1) (finThreeStepDiagram 2) = ⊤ := by
  rw [realInterleavingDist_def, interleavingDist_eq_top_iff]
  intro δ
  refine ⟨fun I ↦ ?_⟩
  have hψ : (finThreeStepDiagram 2).obj 0 ≤
      (finThreeStepDiagram 1).obj (0 + Preorder.realShiftRay δ) :=
    (I.ψ 0).le
  rw [finThreeStepDiagram_obj_of_nonneg 2 le_rfl, Preorder.realShiftRay_apply,
    finThreeStepDiagram_obj_of_nonneg 1 (add_nonneg le_rfl δ.coe_nonneg)] at hψ
  exact absurd hψ (by decide)
end IsoAgreementAndSeparation
end PaperLib.CategoryTheory
