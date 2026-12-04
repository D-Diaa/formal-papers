module

public import PaperLib.CategoryTheory.Exact.AlmostSplit.MinimalMorphism
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Covers, Envelopes, and Wakamatsu's Lemma in Exact and Abelian Categories

This module develops Auslander–Smalø and Enochs minimal approximations — $\mathcal{P}$-covers
(minimal right $\mathcal{P}$-approximations) and $\mathcal{P}$-envelopes (minimal left
$\mathcal{P}$-approximations) — together with Wakamatsu's Lemma in Quillen exact categories and
abelian categories. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.ObjectProperty.IsCover`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.lift`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.desc`: minimal right and left
  `P`-approximations and their chosen factorization morphisms.
- `PaperLib.CategoryTheory.ObjectProperty.coverObj`,
  `PaperLib.CategoryTheory.ObjectProperty.coverMor`,
  `PaperLib.CategoryTheory.ObjectProperty.envelopeObj`,
  `PaperLib.CategoryTheory.ObjectProperty.envelopeMor`: chosen Krull–Schmidt `P`-covers and
  `P`-envelopes.

## Main results

- `PaperLib.CategoryTheory.ObjectProperty.isEnvelope_op_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.isCover_op_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.isCover_map_iff_of_equivalence`,
  `PaperLib.CategoryTheory.ObjectProperty.isEnvelope_map_iff_of_equivalence`,
  `PaperLib.CategoryTheory.ObjectProperty.isCover_id_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.isEnvelope_id_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.isIso_of_comp_eq`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.exists_iso`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.exists_isSplitEpi_of_isRightApproximation`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.isIso_of_comp_eq`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.exists_iso`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.exists_isSplitMono_of_isLeftApproximation`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_isCover_iff_exists_isRightApproximation`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_isEnvelope_iff_exists_isLeftApproximation`:
  duality, invariance, identity criterion, rigidity, uniqueness, retract splitting, and
  Krull–Schmidt existence of covers and envelopes.
- `PaperLib.CategoryTheory.ExactStructure.IsExtensionClosed.op`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.isSplitMono_extension_f`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.nonempty_splitting_of_conflation`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCover.ext1_eq_zero`,
  `PaperLib.CategoryTheory.ObjectProperty.subsingleton_ext1_of_isCover`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.isSplitEpi_extension_g`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.nonempty_splitting_of_conflation`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.ext1_eq_zero`,
  `PaperLib.CategoryTheory.ObjectProperty.subsingleton_ext1_of_isEnvelope`: Wakamatsu's Lemma in
  Quillen exact categories.
- `PaperLib.CategoryTheory.ObjectProperty.IsCover.nonempty_splitting_of_shortExact`,
  `PaperLib.CategoryTheory.ObjectProperty.ext_one_eq_zero_of_isCover`,
  `PaperLib.CategoryTheory.ObjectProperty.subsingleton_ext_one_of_isCover`,
  `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope.nonempty_splitting_of_shortExact`,
  `PaperLib.CategoryTheory.ObjectProperty.ext_one_eq_zero_of_isEnvelope`,
  `PaperLib.CategoryTheory.ObjectProperty.subsingleton_ext_one_of_isEnvelope`,
  `PaperLib.CategoryTheory.ObjectProperty.extLeftOrthogonal_one_of_isEnvelope`: Wakamatsu's Lemma
  in abelian categories for Yoneda `Ext1` and derived `Ext` in degree `1` without resolution
  hypotheses, plus `ModuleCat ℚ` witnesses.

## References

- M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, J. Algebra **69**
  (1981), 426–454, `doi:10.1016/0021-8693(81)90214-3`.
- T. Wakamatsu, *On modules with trivial self-extensions*, J. Algebra **114** (1988), 106–114,
  `doi:10.1016/0021-8693(88)90215-3`.
- H. Krause and M. Saorín, *On minimal approximations of modules*, Contemp. Math. **229** (1998),
  227–236, `doi:10.1090/conm/229/03321`.
- E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, De Gruyter Expositions in
  Mathematics **30**, Walter de Gruyter, 2000, `doi:10.1515/9783110803662`.
- T. Bühler, *Exact categories*, Expo. Math. **28** (2010), 1–69,
  `doi:10.1016/j.exmath.2010.01.006`.

## Tags

minimal approximation, cover, envelope, Wakamatsu lemma, exact category, abelian category
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
  CategoryTheory.Pretriangulated ZeroObject Opposite

universe w v v' u u'

namespace PaperLib.CategoryTheory.ObjectProperty

open PaperLib.CategoryTheory

/-! ### Covers and envelopes (minimal right and left approximations) -/

section CoversAndEnvelopes
variable {C : Type u} [Category.{v} C]

/-- Given an object property `P` on `C`, a morphism `f : A ⟶ X` is a **`P`-cover** (or minimal
right `P`-approximation) of `X` if `f` is right minimal and a right `P`-approximation of `X`. -/
@[expose]
def IsCover (P : ObjectProperty C) {A X : C} (f : A ⟶ X) : Prop :=
  IsRightMinimal f ∧ IsRightApproximation P f

/-- Propositional unfolding of `P.IsCover f` into right minimality and right `P`-approximation. -/
theorem isCover_def (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    IsCover P f = (IsRightMinimal f ∧ IsRightApproximation P f) := rfl

/-- Characterization of `P.IsCover f` as right minimality together with right `P`-approximation. -/
@[grind =] theorem isCover_iff (P : ObjectProperty C) {A X : C} {f : A ⟶ X} :
    IsCover P f ↔ IsRightMinimal f ∧ IsRightApproximation P f := Iff.rfl

/-- Every `P`-cover is right minimal. -/
theorem IsCover.isRightMinimal {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f) :
    IsRightMinimal f := hf.1

/-- Every `P`-cover is a right `P`-approximation. -/
theorem IsCover.isRightApproximation {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsCover P f) : IsRightApproximation P f := hf.2

/-- The source object of a `P`-cover satisfies `P`. -/
theorem IsCover.prop {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f) : P A :=
  hf.isRightApproximation.prop

/-- Every morphism `g : A' ⟶ X` from an object satisfying `P A'` factors through a `P`-cover `f`. -/
theorem IsCover.exists_comp_eq {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f)
    {A' : C} (hA' : P A') (g : A' ⟶ X) : ∃ h : A' ⟶ A, h ≫ f = g :=
  hf.isRightApproximation.exists_comp_eq hA' g

/-- Chosen lift of `g : A' ⟶ X` (`P A'`) along a `P`-cover `f : A ⟶ X`. -/
@[expose]
noncomputable def IsCover.lift {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f)
    {A' : C} (hA' : P A') (g : A' ⟶ X) : A' ⟶ A :=
  hf.isRightApproximation.lift hA' g

/-- Definitional characterization of `hf.lift hA' g` via the underlying right `P`-approximation. -/
theorem IsCover.lift_def {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f)
    {A' : C} (hA' : P A') (g : A' ⟶ X) :
    hf.lift hA' g = hf.isRightApproximation.lift hA' g := rfl

/-- Composing the chosen lift `hf.lift hA' g` with a `P`-cover `f : A ⟶ X` recovers `g`. -/
@[reassoc (attr := simp), simp, grind =]
theorem IsCover.lift_comp {P : ObjectProperty C} {A X : C} {f : A ⟶ X} (hf : IsCover P f)
    {A' : C} (hA' : P A') (g : A' ⟶ X) : hf.lift hA' g ≫ f = g :=
  hf.isRightApproximation.lift_comp hA' g

/-- Given an object property `P` on `C`, a morphism `f : X ⟶ B` is a **`P`-envelope** (or minimal
left `P`-approximation) of `X` if `f` is left minimal and a left `P`-approximation of `X`. -/
@[expose]
def IsEnvelope (P : ObjectProperty C) {X B : C} (f : X ⟶ B) : Prop :=
  IsLeftMinimal f ∧ IsLeftApproximation P f

/-- Propositional unfolding of `P.IsEnvelope f` into left minimality and left `P`-approximation. -/
theorem isEnvelope_def (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    IsEnvelope P f = (IsLeftMinimal f ∧ IsLeftApproximation P f) := rfl

/-- Characterization of `P.IsEnvelope f` as left minimality together with left `P`-approximation. -/
@[grind =] theorem isEnvelope_iff (P : ObjectProperty C) {X B : C} {f : X ⟶ B} :
    IsEnvelope P f ↔ IsLeftMinimal f ∧ IsLeftApproximation P f := Iff.rfl

/-- Every `P`-envelope is left minimal. -/
theorem IsEnvelope.isLeftMinimal {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsEnvelope P f) : IsLeftMinimal f := hf.1

/-- Every `P`-envelope is a left `P`-approximation. -/
theorem IsEnvelope.isLeftApproximation {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsEnvelope P f) : IsLeftApproximation P f := hf.2

/-- The target object of a `P`-envelope satisfies `P`. -/
theorem IsEnvelope.prop {P : ObjectProperty C} {X B : C} {f : X ⟶ B} (hf : IsEnvelope P f) : P B :=
  hf.isLeftApproximation.prop

/-- Every morphism `g : X ⟶ B'` into an object satisfying `P B'` factors through a `P`-envelope
`f`. -/
theorem IsEnvelope.exists_comp_eq {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsEnvelope P f) {B' : C} (hB' : P B') (g : X ⟶ B') : ∃ h : B ⟶ B', f ≫ h = g :=
  hf.isLeftApproximation.exists_comp_eq hB' g

/-- Chosen descent of `g : X ⟶ B'` (`P B'`) along a `P`-envelope `f : X ⟶ B`. -/
@[expose]
noncomputable def IsEnvelope.desc {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsEnvelope P f) {B' : C} (hB' : P B') (g : X ⟶ B') : B ⟶ B' :=
  hf.isLeftApproximation.desc hB' g

/-- Definitional characterization of `hf.desc hB' g` via the underlying left `P`-approximation. -/
theorem IsEnvelope.desc_def {P : ObjectProperty C} {X B : C} {f : X ⟶ B} (hf : IsEnvelope P f)
    {B' : C} (hB' : P B') (g : X ⟶ B') :
    hf.desc hB' g = hf.isLeftApproximation.desc hB' g := rfl

/-- Precomposing the chosen descent `hf.desc hB' g` with a `P`-envelope `f : X ⟶ B` recovers `g`. -/
@[reassoc (attr := simp), simp, grind =]
theorem IsEnvelope.comp_desc {P : ObjectProperty C} {X B : C} {f : X ⟶ B} (hf : IsEnvelope P f)
    {B' : C} (hB' : P B') (g : X ⟶ B') : f ≫ hf.desc hB' g = g :=
  hf.isLeftApproximation.comp_desc hB' g

/-! ### Duality, invariance, rigidity, uniqueness, and retract splitting -/

/-- Opposite duality: `f.op` is a `P.op`-envelope in `Cᵒᵖ` iff `f` is a `P`-cover in `C`. -/
@[simp, grind =] theorem isEnvelope_op_iff (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    IsEnvelope P.op f.op ↔ IsCover P f := by
  rw [isEnvelope_iff, isCover_iff, isLeftMinimal_op_iff, isLeftApproximation_op_iff]

/-- Opposite duality: `f.op` is a `P.op`-cover in `Cᵒᵖ` iff `f` is a `P`-envelope in `C`. -/
@[simp, grind =] theorem isCover_op_iff (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    IsCover P.op f.op ↔ IsEnvelope P f := by
  rw [isCover_iff, isEnvelope_iff, isRightMinimal_op_iff, isRightApproximation_op_iff]

/-- Opposite duality: `f.unop` is a `P.unop`-envelope in `C` iff `f` is a `P`-cover in `Cᵒᵖ`. -/
@[simp, grind =] theorem isEnvelope_unop_iff (P : ObjectProperty Cᵒᵖ) {X B : Cᵒᵖ} (f : X ⟶ B) :
    IsEnvelope P.unop f.unop ↔ IsCover P f := by
  rw [← isCover_op_iff]
  simp only [_root_.CategoryTheory.ObjectProperty.op_unop, Quiver.Hom.op_unop]

/-- Opposite duality: `f.unop` is a `P.unop`-cover in `C` iff `f` is a `P`-envelope in `Cᵒᵖ`. -/
@[simp, grind =] theorem isCover_unop_iff (P : ObjectProperty Cᵒᵖ) {A X : Cᵒᵖ} (f : A ⟶ X) :
    IsCover P.unop f.unop ↔ IsEnvelope P f := by
  rw [← isEnvelope_op_iff]
  simp only [_root_.CategoryTheory.ObjectProperty.op_unop, Quiver.Hom.op_unop]

/-- Stability of `P`-covers along source and target isomorphisms when `P` is isomorphism-closed. -/
theorem IsCover.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂} (hf₁ : IsCover P f₁)
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    IsCover P f₂ := by
  refine ⟨?_, hf₁.isRightApproximation.of_iso eA eX comm⟩
  have hf₂eq : f₂ = eA.inv ≫ f₁ ≫ eX.hom := by rw [← comm, Iso.inv_hom_id_assoc]
  rw [hf₂eq]
  exact (hf₁.isRightMinimal.comp_iso eX.hom).iso_comp eA.inv

/-- Isomorphism invariance of `P.IsCover` when `P` is closed under isomorphisms. -/
theorem isCover_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂}
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    IsCover P f₁ ↔ IsCover P f₂ := by
  refine ⟨fun hf₁ ↦ hf₁.of_iso eA eX comm, fun hf₂ ↦ hf₂.of_iso eA.symm eX.symm ?_⟩
  simp only [Iso.symm_hom]
  rw [← cancel_epi eA.hom, ← assoc, eA.hom_inv_id, id_comp, ← cancel_mono eX.hom, assoc, assoc,
    eX.inv_hom_id, comp_id, comm]

/-- Precomposing a `P`-cover with an isomorphism of the source yields a `P`-cover when `P` is
closed under isomorphisms. -/
theorem IsCover.iso_comp {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A' A X : C} {f : A ⟶ X} (hf : IsCover P f) (g : A' ⟶ A) [IsIso g] :
    IsCover P (g ≫ f) :=
  hf.of_iso (asIso g).symm (Iso.refl X) (by simp)

/-- Postcomposing a `P`-cover with an isomorphism of the target yields a `P`-cover when `P` is
closed under isomorphisms. -/
theorem IsCover.comp_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A X X' : C} {f : A ⟶ X} (hf : IsCover P f) (g : X ⟶ X') [IsIso g] :
    IsCover P (f ≫ g) :=
  hf.of_iso (Iso.refl A) (asIso g) (by simp)

/-- Precomposing with a source isomorphism preserves and reflects `P`-covers when `P` is closed
under isomorphisms. -/
@[simp, grind =] theorem isCover_iso_comp_iff {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A' A X : C} {f : A ⟶ X} (g : A' ⟶ A) [IsIso g] :
    IsCover P (g ≫ f) ↔ IsCover P f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- Postcomposing with a target isomorphism preserves and reflects `P`-covers when `P` is closed
under isomorphisms. -/
@[simp, grind =] theorem isCover_comp_iso_iff {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A X X' : C} {f : A ⟶ X} (g : X ⟶ X') [IsIso g] :
    IsCover P (f ≫ g) ↔ IsCover P f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Stability of `P`-envelopes along source and target isomorphisms when `P` is
isomorphism-closed. -/
theorem IsEnvelope.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂} (hf₁ : IsEnvelope P f₁)
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    IsEnvelope P f₂ := by
  refine ⟨?_, hf₁.isLeftApproximation.of_iso eX eB comm⟩
  have hf₂eq : f₂ = eX.inv ≫ f₁ ≫ eB.hom := by rw [← comm, Iso.inv_hom_id_assoc]
  rw [hf₂eq]
  exact (hf₁.isLeftMinimal.comp_iso eB.hom).iso_comp eX.inv

/-- Isomorphism invariance of `P.IsEnvelope` when `P` is closed under isomorphisms. -/
theorem isEnvelope_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    IsEnvelope P f₁ ↔ IsEnvelope P f₂ := by
  refine ⟨fun hf₁ ↦ hf₁.of_iso eX eB comm, fun hf₂ ↦ hf₂.of_iso eX.symm eB.symm ?_⟩
  simp only [Iso.symm_hom]
  rw [← cancel_epi eX.hom, ← assoc, eX.hom_inv_id, id_comp, ← cancel_mono eB.hom, assoc, assoc,
    eB.inv_hom_id, comp_id, comm]

/-- Precomposing a `P`-envelope with an isomorphism of the source yields a `P`-envelope when `P` is
closed under isomorphisms. -/
theorem IsEnvelope.iso_comp {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X' X B : C} {f : X ⟶ B} (hf : IsEnvelope P f) (g : X' ⟶ X) [IsIso g] :
    IsEnvelope P (g ≫ f) :=
  hf.of_iso (asIso g).symm (Iso.refl B) (by simp)

/-- Postcomposing a `P`-envelope with an isomorphism of the target yields a `P`-envelope when `P`
is closed under isomorphisms. -/
theorem IsEnvelope.comp_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X B B' : C} {f : X ⟶ B} (hf : IsEnvelope P f) (g : B ⟶ B') [IsIso g] :
    IsEnvelope P (f ≫ g) :=
  hf.of_iso (Iso.refl X) (asIso g) (by simp)

/-- Precomposing with a source isomorphism preserves and reflects `P`-envelopes when `P` is closed
under isomorphisms. -/
@[simp, grind =] theorem isEnvelope_iso_comp_iff {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] {X' X B : C} {f : X ⟶ B} (g : X' ⟶ X) [IsIso g] :
    IsEnvelope P (g ≫ f) ↔ IsEnvelope P f :=
  ⟨fun hf ↦ by simpa using hf.iso_comp (inv g), fun hf ↦ hf.iso_comp g⟩

/-- Postcomposing with a target isomorphism preserves and reflects `P`-envelopes when `P` is closed
under isomorphisms. -/
@[simp, grind =] theorem isEnvelope_comp_iso_iff {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] {X B B' : C} {f : X ⟶ B} (g : B ⟶ B') [IsIso g] :
    IsEnvelope P (f ≫ g) ↔ IsEnvelope P f :=
  ⟨fun hf ↦ by simpa using hf.comp_iso (inv g), fun hf ↦ hf.comp_iso g⟩

/-- Identity criterion for covers: `𝟙 X` is a `P`-cover if and only if `P X` holds. -/
@[simp, grind =] theorem isCover_id_iff (P : ObjectProperty C) (X : C) :
    IsCover P (𝟙 X) ↔ P X :=
  ⟨fun h ↦ h.prop, fun hX ↦ ⟨isRightMinimal_id X, isRightApproximation_id hX⟩⟩

/-- Identity criterion for envelopes: `𝟙 X` is a `P`-envelope if and only if `P X` holds. -/
@[simp, grind =] theorem isEnvelope_id_iff (P : ObjectProperty C) (X : C) :
    IsEnvelope P (𝟙 X) ↔ P X :=
  ⟨fun h ↦ h.prop, fun hX ↦ ⟨isLeftMinimal_id X, isLeftApproximation_id hX⟩⟩

/-- **Comparison rigidity of `P`-covers**: any comparison morphism `u : A ⟶ A'` between two
`P`-covers `f : A ⟶ X` and `f' : A' ⟶ X` satisfying `u ≫ f' = f` is an isomorphism. -/
theorem IsCover.isIso_of_comp_eq {P : ObjectProperty C} {A A' X : C} {f : A ⟶ X} {f' : A' ⟶ X}
    (hf : IsCover P f) (hf' : IsCover P f') {u : A ⟶ A'} (hu : u ≫ f' = f) : IsIso u := by
  obtain ⟨v, hv⟩ := hf.exists_comp_eq hf'.prop f'
  have : IsIso (u ≫ v) := hf.isRightMinimal (by rw [assoc, hv, hu])
  have : IsIso (v ≫ u) := hf'.isRightMinimal (by rw [assoc, hu, hv])
  have : Mono u := mono_of_mono u v
  have : IsSplitEpi u := .mk' ⟨inv (v ≫ u) ≫ v, by simp [assoc]⟩
  exact isIso_of_mono_of_isSplitEpi u

/-- **Uniqueness of `P`-covers**: any two `P`-covers of `X` are isomorphic over `X`. -/
theorem IsCover.exists_iso {P : ObjectProperty C} {A A' X : C} {f : A ⟶ X} {f' : A' ⟶ X}
    (hf : IsCover P f) (hf' : IsCover P f') : ∃ e : A ≅ A', e.hom ≫ f' = f := by
  obtain ⟨u, hu⟩ := hf'.exists_comp_eq hf.prop f
  have := hf.isIso_of_comp_eq hf' hu
  exact ⟨asIso u, hu⟩

/-- **Comparison rigidity of `P`-envelopes**: any comparison morphism `u : B ⟶ B'` between two
`P`-envelopes `f : X ⟶ B` and `f' : X ⟶ B'` satisfying `f ≫ u = f'` is an isomorphism. -/
theorem IsEnvelope.isIso_of_comp_eq {P : ObjectProperty C} {X B B' : C} {f : X ⟶ B} {f' : X ⟶ B'}
    (hf : IsEnvelope P f) (hf' : IsEnvelope P f') {u : B ⟶ B'} (hu : f ≫ u = f') : IsIso u := by
  have : IsIso u.op :=
    ((isCover_op_iff P f').mpr hf').isIso_of_comp_eq ((isCover_op_iff P f).mpr hf)
      (Quiver.Hom.unop_inj (by simpa using hu))
  exact isIso_of_op u

/-- **Uniqueness of `P`-envelopes**: any two `P`-envelopes of `X` are isomorphic under `X`. -/
theorem IsEnvelope.exists_iso {P : ObjectProperty C} {X B B' : C} {f : X ⟶ B} {f' : X ⟶ B'}
    (hf : IsEnvelope P f) (hf' : IsEnvelope P f') : ∃ e : B ≅ B', f ≫ e.hom = f' := by
  obtain ⟨e, he⟩ := ((isCover_op_iff P f').mpr hf').exists_iso ((isCover_op_iff P f).mpr hf)
  exact ⟨e.unop, Quiver.Hom.op_inj (by simpa using he)⟩

/-- **Retract splitting for `P`-covers**: if `f : A ⟶ X` is a `P`-cover and `g : A' ⟶ X` is any
right `P`-approximation of `X`, there exists a split epimorphism `p : A' ⟶ A` with `p ≫ f = g`. -/
theorem IsCover.exists_isSplitEpi_of_isRightApproximation {P : ObjectProperty C} {A X : C}
    {f : A ⟶ X} (hf : IsCover P f) {A' : C} {g : A' ⟶ X} (hg : IsRightApproximation P g) :
    ∃ p : A' ⟶ A, IsSplitEpi p ∧ p ≫ f = g := by
  obtain ⟨s, hs⟩ := hg.exists_comp_eq hf.prop f
  obtain ⟨p, hp⟩ := hf.exists_comp_eq hg.prop g
  have : IsIso (s ≫ p) := hf.isRightMinimal (by rw [assoc, hp, hs])
  exact ⟨p, .mk' ⟨inv (s ≫ p) ≫ s, by simp [assoc]⟩, hp⟩

/-- **Retract splitting for `P`-envelopes**: if `f : X ⟶ B` is a `P`-envelope and `g : X ⟶ B'` is
any left `P`-approximation of `X`, there exists a split monomorphism `i : B ⟶ B'` with
`f ≫ i = g`. -/
theorem IsEnvelope.exists_isSplitMono_of_isLeftApproximation {P : ObjectProperty C} {X B : C}
    {f : X ⟶ B} (hf : IsEnvelope P f) {B' : C} {g : X ⟶ B'} (hg : IsLeftApproximation P g) :
    ∃ i : B ⟶ B', IsSplitMono i ∧ f ≫ i = g := by
  obtain ⟨p, hp, hpcomp⟩ :=
    ((isCover_op_iff P f).mpr hf).exists_isSplitEpi_of_isRightApproximation
      ((isRightApproximation_op_iff P g).mpr hg)
  exact ⟨p.unop, .mk' ⟨(section_ p).unop, Quiver.Hom.op_inj (by simp)⟩,
    Quiver.Hom.op_inj (by simpa using hpcomp)⟩

end CoversAndEnvelopes

/-! ### Equivalence invariance of covers and envelopes -/

section EquivalenceInvariance
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An equivalence of categories `F : C ⥤ D` preserves and reflects covers for an
isomorphism-closed property `Q` on `D` and its inverse image `Q.inverseImage F` on `C`. -/
@[simp, grind =] theorem isCover_inverseImage_iff (F : C ⥤ D) [F.IsEquivalence]
    (Q : ObjectProperty D) [Q.IsClosedUnderIsomorphisms] {A X : C} (f : A ⟶ X) :
    IsCover (Q.inverseImage F) f ↔ IsCover Q (F.map f) := by
  rw [isCover_iff, isCover_iff, ← PaperLib.CategoryTheory.Functor.isRightMinimal_map_iff F]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hQA, hf⟩ ↦ ⟨hQA, fun B' hB' g ↦ ?_⟩,
    fun ⟨hQA, hf⟩ ↦ ⟨hQA, fun A' hA' g ↦ ?_⟩⟩
  · let eB := F.objObjPreimageIso B'
    have hpre : Q (F.obj (F.objPreimage B')) := Q.prop_of_iso eB.symm hB'
    obtain ⟨h, hh⟩ := hf (A' := F.objPreimage B') hpre (F.preimage (eB.hom ≫ g))
    exact ⟨eB.inv ≫ F.map h, by rw [assoc, ← F.map_comp, hh, F.map_preimage, Iso.inv_hom_id_assoc]⟩
  · obtain ⟨h, hh⟩ := hf hA' (F.map g)
    exact ⟨F.preimage h, F.map_injective (by simpa using hh)⟩

/-- An equivalence of categories `F : C ⥤ D` preserves and reflects envelopes for an
isomorphism-closed property `Q` on `D` and its inverse image `Q.inverseImage F` on `C`. -/
@[simp, grind =] theorem isEnvelope_inverseImage_iff (F : C ⥤ D) [F.IsEquivalence]
    (Q : ObjectProperty D) [Q.IsClosedUnderIsomorphisms] {X B : C} (f : X ⟶ B) :
    IsEnvelope (Q.inverseImage F) f ↔ IsEnvelope Q (F.map f) := by
  rw [← isCover_op_iff, ← isCover_op_iff]
  exact isCover_inverseImage_iff F.op Q.op f.op

/-- Any equivalence `F : C ⥤ D` preserves and reflects covers along the essential image `P.map F`
of an isomorphism-closed object property `P` on `C`. -/
@[simp, grind =] theorem isCover_map_map_iff (F : C ⥤ D) [F.IsEquivalence]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] {A X : C} (f : A ⟶ X) :
    IsCover (P.map F) (F.map f) ↔ IsCover P f := by
  have hEq : (P.map F).inverseImage F = P := by
    ext U
    exact ⟨fun ⟨V, hV, ⟨e⟩⟩ ↦ P.prop_of_iso (F.preimageIso e) hV, fun hU ↦ ⟨U, hU, ⟨Iso.refl _⟩⟩⟩
  rw [← isCover_inverseImage_iff F (P.map F) f, hEq]

/-- Any equivalence `F : C ⥤ D` preserves and reflects envelopes along the essential image
`P.map F` of an isomorphism-closed object property `P` on `C`. -/
@[simp, grind =] theorem isEnvelope_map_map_iff (F : C ⥤ D) [F.IsEquivalence]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] {X B : C} (f : X ⟶ B) :
    IsEnvelope (P.map F) (F.map f) ↔ IsEnvelope P f := by
  have hEq : (P.map F).inverseImage F = P := by
    ext U
    exact ⟨fun ⟨V, hV, ⟨e⟩⟩ ↦ P.prop_of_iso (F.preimageIso e) hV, fun hU ↦ ⟨U, hU, ⟨Iso.refl _⟩⟩⟩
  rw [← isEnvelope_inverseImage_iff F (P.map F) f, hEq]

/-- Any equivalence `F : C ⥤ D` mapping `P` onto `Q` (`∀ U, P U ↔ Q (F.obj U)` with every object in
`Q` isomorphic to `F.obj U` for some `U` in `P`) preserves and reflects covers without requiring
isomorphism closure on `Q`. -/
theorem isCover_map_iff_of_equivalence_of_surj (F : C ⥤ D) [F.IsEquivalence]
    {P : ObjectProperty C} {Q : ObjectProperty D} (hPQ : ∀ U, P U ↔ Q (F.obj U))
    (hQ : ∀ B, Q B → ∃ U, P U ∧ Nonempty (F.obj U ≅ B)) {A X : C} (f : A ⟶ X) :
    IsCover Q (F.map f) ↔ IsCover P f := by
  rw [isCover_iff, isCover_iff, PaperLib.CategoryTheory.Functor.isRightMinimal_map_iff F]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hQA, hf⟩ ↦ ⟨(hPQ A).mpr hQA, fun A' hA' g ↦ ?_⟩,
    fun ⟨hPA, hf⟩ ↦ ⟨(hPQ A).mp hPA, fun B' hB' g ↦ ?_⟩⟩
  · obtain ⟨h, hh⟩ := hf ((hPQ A').mp hA') (F.map g)
    exact ⟨F.preimage h, F.map_injective (by simpa using hh)⟩
  · obtain ⟨U, hU, ⟨eB⟩⟩ := hQ B' hB'
    obtain ⟨h, hh⟩ := hf hU (F.preimage (eB.hom ≫ g))
    exact ⟨eB.inv ≫ F.map h, by rw [assoc, ← F.map_comp, hh, F.map_preimage, Iso.inv_hom_id_assoc]⟩

/-- Any equivalence `F : C ⥤ D` mapping `P` onto `Q` (`∀ U, P U ↔ Q (F.obj U)` with every object in
`Q` isomorphic to `F.obj U` for some `U` in `P`) preserves and reflects envelopes without requiring
isomorphism closure on `Q`. -/
theorem isEnvelope_map_iff_of_equivalence_of_surj (F : C ⥤ D) [F.IsEquivalence]
    {P : ObjectProperty C} {Q : ObjectProperty D} (hPQ : ∀ U, P U ↔ Q (F.obj U))
    (hQ : ∀ B, Q B → ∃ U, P U ∧ Nonempty (F.obj U ≅ B)) {X B : C} (f : X ⟶ B) :
    IsEnvelope Q (F.map f) ↔ IsEnvelope P f := by
  rw [← isCover_op_iff, ← isCover_op_iff]
  exact isCover_map_iff_of_equivalence_of_surj F.op (fun U ↦ hPQ U.unop)
    (fun B hB ↦ let ⟨U, hU, ⟨e⟩⟩ := hQ B.unop hB; ⟨op U, hU, ⟨e.op.symm⟩⟩) f.op

/-- Any equivalence `F : C ⥤ D` identifying `P` with an isomorphism-closed `Q` via
`∀ U, P U ↔ Q (F.obj U)` preserves and reflects covers. -/
theorem isCover_map_iff_of_equivalence (F : C ⥤ D) [F.IsEquivalence]
    {P : ObjectProperty C} {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms]
    (hPQ : ∀ U, P U ↔ Q (F.obj U)) {A X : C} (f : A ⟶ X) :
    IsCover Q (F.map f) ↔ IsCover P f :=
  isCover_map_iff_of_equivalence_of_surj F hPQ (fun B hB ↦
    ⟨F.objPreimage B, (hPQ _).mpr (Q.prop_of_iso (F.objObjPreimageIso B).symm hB),
      ⟨F.objObjPreimageIso B⟩⟩) f

/-- Any equivalence `F : C ⥤ D` identifying `P` with an isomorphism-closed `Q` via
`∀ U, P U ↔ Q (F.obj U)` preserves and reflects envelopes. -/
theorem isEnvelope_map_iff_of_equivalence (F : C ⥤ D) [F.IsEquivalence]
    {P : ObjectProperty C} {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms]
    (hPQ : ∀ U, P U ↔ Q (F.obj U)) {X B : C} (f : X ⟶ B) :
    IsEnvelope Q (F.map f) ↔ IsEnvelope P f :=
  isEnvelope_map_iff_of_equivalence_of_surj F hPQ (fun B hB ↦
    ⟨F.objPreimage B, (hPQ _).mpr (Q.prop_of_iso (F.objObjPreimageIso B).symm hB),
      ⟨F.objObjPreimageIso B⟩⟩) f
end EquivalenceInvariance

/-! ### Krull–Schmidt existence of covers and envelopes -/
section KrullSchmidtExistence
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [TauCeti.IsKrullSchmidt C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **Krull–Schmidt existence of covers**: when `C` is Krull–Schmidt and `P` is retract-closed, an
object `X : C` admits a `P`-cover if and only if it admits a right `P`-approximation. -/
theorem exists_isCover_iff_exists_isRightApproximation (P : ObjectProperty C)
    [P.IsStableUnderRetracts] (X : C) :
    (∃ (A : C) (f : A ⟶ X), IsCover P f) ↔
      ∃ (A : C) (f : A ⟶ X), IsRightApproximation P f := by
  refine ⟨fun ⟨A, f, hf⟩ ↦ ⟨A, f, hf.isRightApproximation⟩, fun ⟨A', g, hg⟩ ↦ ?_⟩
  obtain ⟨A₁, A₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isRightMinimal g
  let r : Retract A₁ A' := ⟨biprod.inl ≫ e.hom, e.inv ≫ biprod.fst, by simp⟩
  refine ⟨A₁, f₁, hf₁, P.prop_of_retract r hg.prop, fun P₀ hP₀ h ↦ ?_⟩
  obtain ⟨t, ht⟩ := hg.exists_comp_eq hP₀ h
  refine ⟨t ≫ e.inv ≫ biprod.fst, ?_⟩
  calc (t ≫ e.inv ≫ biprod.fst) ≫ f₁
      = t ≫ e.inv ≫ (biprod.fst ≫ f₁) := by simp
    _ = t ≫ e.inv ≫ e.hom ≫ g := by rw [← he]
    _ = h := by rw [Iso.inv_hom_id_assoc, ht]

/-- **Krull–Schmidt existence of envelopes**: when `C` is Krull–Schmidt and `P` is retract-closed,
an object `X : C` admits a `P`-envelope if and only if it admits a left `P`-approximation. -/
theorem exists_isEnvelope_iff_exists_isLeftApproximation (P : ObjectProperty C)
    [P.IsStableUnderRetracts] (X : C) :
    (∃ (B : C) (f : X ⟶ B), IsEnvelope P f) ↔
      ∃ (B : C) (f : X ⟶ B), IsLeftApproximation P f := by
  refine ⟨fun ⟨B, f, hf⟩ ↦ ⟨B, f, hf.isLeftApproximation⟩, fun ⟨B', g, hg⟩ ↦ ?_⟩
  obtain ⟨B₁, B₀, f₁, e, hf₁, he⟩ := exists_iso_biprod_isLeftMinimal g
  let r : Retract B₁ B' := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  refine ⟨B₁, f₁, hf₁, P.prop_of_retract r hg.prop, fun P₀ hP₀ h ↦ ?_⟩
  obtain ⟨t, ht⟩ := hg.exists_comp_eq hP₀ h
  refine ⟨biprod.inl ≫ e.inv ≫ t, ?_⟩
  calc f₁ ≫ biprod.inl ≫ e.inv ≫ t
      = (f₁ ≫ biprod.inl) ≫ e.inv ≫ t := by simp
    _ = (g ≫ e.hom) ≫ e.inv ≫ t := by rw [← he]
    _ = h := by simp [ht]

/-- In a Krull–Schmidt category, every object `X : C` admits a `P`-cover when `P` is retract-closed
and contravariantly finite. -/
theorem exists_isCover (P : ObjectProperty C) [P.IsStableUnderRetracts]
    [IsContravariantlyFinite P] (X : C) : ∃ (A : C) (f : A ⟶ X), IsCover P f :=
  (exists_isCover_iff_exists_isRightApproximation P X).mpr (exists_isRightApproximation P X)

section ChosenCover
variable (P : ObjectProperty C) [P.IsStableUnderRetracts] [IsContravariantlyFinite P] (X : C)

/-- Chosen `P`-cover source object of `X` in a Krull–Schmidt category. -/
@[expose]
noncomputable def coverObj : C := (exists_isCover P X).choose

/-- Definitional characterization of `P.coverObj X` via `P.exists_isCover X`. -/
theorem coverObj_def : coverObj P X = (exists_isCover P X).choose := rfl

/-- Chosen `P`-cover morphism `P.coverObj X ⟶ X` in a Krull–Schmidt category. -/
@[expose]
noncomputable def coverMor : coverObj P X ⟶ X := (exists_isCover P X).choose_spec.choose

/-- Definitional characterization of `P.coverMor X` via `P.exists_isCover X`. -/
theorem coverMor_def : coverMor P X = (exists_isCover P X).choose_spec.choose := rfl

/-- The chosen morphism `P.coverMor X` is a `P`-cover of `X`. -/
theorem isCover_coverMor : IsCover P (coverMor P X) := (exists_isCover P X).choose_spec.choose_spec

/-- The chosen cover object `P.coverObj X` satisfies `P`. -/
theorem prop_coverObj : P (coverObj P X) := (isCover_coverMor P X).prop
end ChosenCover

/-- In a Krull–Schmidt category, every object `X : C` admits a `P`-envelope when `P` is
retract-closed and covariantly finite. -/
theorem exists_isEnvelope (P : ObjectProperty C) [P.IsStableUnderRetracts]
    [IsCovariantlyFinite P] (X : C) : ∃ (B : C) (f : X ⟶ B), IsEnvelope P f :=
  (exists_isEnvelope_iff_exists_isLeftApproximation P X).mpr (exists_isLeftApproximation P X)

section ChosenEnvelope
variable (P : ObjectProperty C) [P.IsStableUnderRetracts] [IsCovariantlyFinite P] (X : C)

/-- Chosen `P`-envelope target object of `X` in a Krull–Schmidt category. -/
@[expose]
noncomputable def envelopeObj : C := (exists_isEnvelope P X).choose

/-- Definitional characterization of `P.envelopeObj X` via `P.exists_isEnvelope X`. -/
theorem envelopeObj_def : envelopeObj P X = (exists_isEnvelope P X).choose := rfl

/-- Chosen `P`-envelope morphism `X ⟶ P.envelopeObj X` in a Krull–Schmidt category. -/
@[expose]
noncomputable def envelopeMor : X ⟶ envelopeObj P X := (exists_isEnvelope P X).choose_spec.choose

/-- Definitional characterization of `P.envelopeMor X` via `P.exists_isEnvelope X`. -/
theorem envelopeMor_def : envelopeMor P X = (exists_isEnvelope P X).choose_spec.choose := rfl

/-- The chosen morphism `P.envelopeMor X` is a `P`-envelope of `X`. -/
theorem isEnvelope_envelopeMor : IsEnvelope P (envelopeMor P X) :=
  (exists_isEnvelope P X).choose_spec.choose_spec

/-- The chosen envelope object `P.envelopeObj X` satisfies `P`. -/
theorem prop_envelopeObj : P (envelopeObj P X) := (isEnvelope_envelopeMor P X).prop
end ChosenEnvelope
end KrullSchmidtExistence
end PaperLib.CategoryTheory.ObjectProperty

/-! ### Opposite duality for extension-closed object properties -/

namespace PaperLib.CategoryTheory.ExactStructure.IsExtensionClosed
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- If `P` is extension-closed for a Quillen exact structure `E` on `C`, then `P.op` is
extension-closed for the opposite Quillen exact structure `E.op` on `Cᵒᵖ`. -/
theorem op {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) : E.op.IsExtensionClosed P.op where
  prop_X₂ {S} hS h₁ h₃ := hP.prop_X₂ ((E.op_conflation S).mp hS) h₃ h₁

end PaperLib.CategoryTheory.ExactStructure.IsExtensionClosed

/-! ### Wakamatsu's Lemma in Quillen exact categories -/
namespace PaperLib.CategoryTheory.ObjectProperty
section WakamatsuExact
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Wakamatsu's Lemma in Quillen exact categories (cover inflation splitting)**: if
`S : ShortComplex C` is an `E`-conflation whose deflation `S.g` is a `P`-cover for an
`E`-extension-closed object property `P`, then for every `P'` satisfying `P P'` and every
`E`-extension `e : E.Extension P' S.X₁`, the inflation `e.f` is a split monomorphism. -/
theorem IsCover.isSplitMono_extension_f {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {P' : C} (hP' : P P') (e : E.Extension P' S.X₁) :
    IsSplitMono e.f := by
  let e' : E.Extension P' S.X₂ := e.pushout S.f
  have hM : P e'.obj := hP.prop_X₂ e'.conflation hf.prop hP'
  let sq := e.isPushout S.f
  let f' : e'.obj ⟶ S.X₃ := sq.desc 0 S.g (by simp [S.zero])
  have hf'_inr : e'.f ≫ f' = S.g := sq.inr_desc 0 S.g _
  have hf'_inl : e.pushoutInl S.f ≫ f' = 0 := sq.inl_desc 0 S.g _
  let h : e'.obj ⟶ S.X₂ := hf.lift hM f'
  have hhf : h ≫ S.g = f' := hf.lift_comp hM f'
  let u : S.X₂ ⟶ S.X₂ := e'.f ≫ h
  have huf : u ≫ S.g = S.g := by rw [assoc, hhf, hf'_inr]
  have hu : IsIso u := hf.isRightMinimal huf
  have huinv : inv u ≫ S.g = S.g := (IsIso.inv_comp_eq u).mpr huf.symm
  let r : e'.obj ⟶ S.X₂ := h ≫ inv u
  have hj'r : e'.f ≫ r = 𝟙 S.X₂ := by rw [← assoc]; exact IsIso.hom_inv_id u
  have hrf : r ≫ S.g = f' := by rw [assoc, huinv, hhf]
  have hi'rf : (e.pushoutInl S.f ≫ r) ≫ S.g = 0 := by rw [assoc, hrf, hf'_inl]
  let hK := E.isKernelCokernelPair S hS
  let s : e.obj ⟶ S.X₁ := hK.lift (e.pushoutInl S.f ≫ r) hi'rf
  have hsi : s ≫ S.f = e.pushoutInl S.f ≫ r := hK.lift_f _ hi'rf
  have hmono : Mono S.f := hK.mono_f
  refine IsSplitMono.mk' ⟨s, (cancel_mono S.f).mp ?_⟩
  rw [assoc, hsi, ← assoc, e.f_pushoutInl S.f, assoc, hj'r, comp_id, id_comp]

/-- Under the hypotheses of Wakamatsu's Lemma for a `P`-cover `S.g`, the deflation `e.g` of every
`E`-extension `e : E.Extension P' S.X₁` (`P P'`) is a split epimorphism. -/
theorem IsCover.isSplitEpi_extension_g {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {P' : C} (hP' : P P') (e : E.Extension P' S.X₁) :
    IsSplitEpi e.g :=
  (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi e).mp
    ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono e).mpr
      (hf.isSplitMono_extension_f hP hS hP' e))

/-- Under the hypotheses of Wakamatsu's Lemma for a `P`-cover `S.g`, every `E`-extension
`e : E.Extension P' S.X₁` (`P P'`) admits a splitting of its underlying short complex. -/
theorem IsCover.nonempty_splitting_extension {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {P' : C} (hP' : P P') (e : E.Extension P' S.X₁) :
    Nonempty e.shortComplex.Splitting := by
  have := hf.isSplitEpi_extension_g hP hS hP' e
  exact ⟨e.isKernelCokernelPair.splittingOfSection (section_ e.g) (IsSplitEpi.id e.g)⟩

/-- **Wakamatsu's Lemma in Quillen exact categories (conflation splitting up to isomorphism)**: if
`S` is an `E`-conflation whose deflation `S.g` is a `P`-cover (`E.IsExtensionClosed P`), then every
`E`-conflation `T` with `P T.X₃` and `T.X₁ ≅ S.X₁` splits. -/
theorem IsCover.nonempty_splitting_of_conflation_of_iso {E : TauCeti.ExactStructure C}
    {P : ObjectProperty C} (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {T : ShortComplex C} (hT : E.Conflation T) (hT₃ : P T.X₃)
    (e₁ : T.X₁ ≅ S.X₁) : Nonempty T.Splitting := by
  let T' : ShortComplex C := ShortComplex.mk (e₁.inv ≫ T.f) T.g (by simp [T.zero])
  let isoT : T ≅ T' := ShortComplex.isoMk e₁ (Iso.refl T.X₂) (Iso.refl T.X₃) (by simp [T'])
    (by simp [T'])
  let ext : E.Extension T.X₃ S.X₁ := ⟨T.X₂, e₁.inv ≫ T.f, T.g, by simp [T.zero],
    E.conflation_of_iso isoT hT⟩
  obtain ⟨sp⟩ := hf.nonempty_splitting_extension hP hS hT₃ ext
  exact ⟨sp.ofIso isoT.symm⟩

/-- **Wakamatsu's Lemma in Quillen exact categories (conflation splitting)**: if `S` is an
`E`-conflation whose deflation `S.g` is a `P`-cover (`E.IsExtensionClosed P`), then every
`E`-conflation `T` with `P T.X₃` and `T.X₁ = S.X₁` splits. -/
theorem IsCover.nonempty_splitting_of_conflation {E : TauCeti.ExactStructure C}
    {P : ObjectProperty C} (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {T : ShortComplex C} (hT : E.Conflation T) (hT₃ : P T.X₃)
    (hX₁ : T.X₁ = S.X₁) : Nonempty T.Splitting :=
  hf.nonempty_splitting_of_conflation_of_iso hP hS hT hT₃ (eqToIso hX₁)

/-- **Wakamatsu's Lemma in Quillen exact categories (`Ext1` vanishing for covers)**: if `S` is an
`E`-conflation whose deflation `S.g` is a `P`-cover (`E.IsExtensionClosed P`), then every Yoneda
extension class `ξ : E.Ext1 P' S.X₁` with `P P'` vanishes. -/
theorem IsCover.ext1_eq_zero {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {P' : C} (hP' : P P') (ξ : E.Ext1 P' S.X₁) : ξ = 0 := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    exact (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono e).mpr
      (hf.isSplitMono_extension_f hP hS hP' e)

/-- Under the hypotheses of Wakamatsu's Lemma for a `P`-cover `S.g`, `E.Ext1 P' S.X₁` is a
subsingleton for every `P'` satisfying `P P'`. -/
theorem subsingleton_ext1_of_isCover {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsCover P S.g) {P' : C} (hP' : P P') : Subsingleton (E.Ext1 P' S.X₁) :=
  subsingleton_of_forall_eq 0 (hf.ext1_eq_zero hP hS hP')

/-- **Dual Wakamatsu's Lemma in Quillen exact categories (envelope deflation splitting)**: if
`S : ShortComplex C` is an `E`-conflation whose inflation `S.f` is a `P`-envelope for an
`E`-extension-closed object property `P`, then for every `P'` satisfying `P P'` and every
`E`-extension `e : E.Extension S.X₃ P'`, the deflation `e.g` is a split epimorphism. -/
theorem IsEnvelope.isSplitEpi_extension_g {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {P' : C} (hP' : P P') (e : E.Extension S.X₃ P') :
    IsSplitEpi e.g := by
  have hSop : E.op.Conflation S.op := (E.op_conflation_op_iff S).mpr hS
  have hfop : IsCover P.op S.op.g := (isCover_op_iff P S.f).mpr hf
  let eop : E.op.Extension (op P') (op S.X₃) :=
    { obj := op e.obj
      f := e.g.op
      g := e.f.op
      zero := Quiver.Hom.unop_inj (by simp [e.zero])
      conflation := (E.op_conflation_op_iff e.shortComplex).mpr e.conflation }
  have hsplit : IsSplitMono eop.f :=
    hfop.isSplitMono_extension_f (PaperLib.CategoryTheory.ExactStructure.IsExtensionClosed.op hP)
      hSop hP' eop
  refine IsSplitEpi.mk' ⟨(retraction eop.f).unop, ?_⟩
  exact Quiver.Hom.op_inj (by rw [op_comp, op_id, Quiver.Hom.op_unop]; exact IsSplitMono.id eop.f)

/-- Under the hypotheses of dual Wakamatsu's Lemma for a `P`-envelope `S.f`, the inflation `e.f` of
every `E`-extension `e : E.Extension S.X₃ P'` (`P P'`) is a split monomorphism. -/
theorem IsEnvelope.isSplitMono_extension_f {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {P' : C} (hP' : P P') (e : E.Extension S.X₃ P') :
    IsSplitMono e.f :=
  (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono e).mp
    ((TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi e).mpr
      (hf.isSplitEpi_extension_g hP hS hP' e))

/-- Under the hypotheses of dual Wakamatsu's Lemma for a `P`-envelope `S.f`, every `E`-extension
`e : E.Extension S.X₃ P'` (`P P'`) admits a splitting of its underlying short complex. -/
theorem IsEnvelope.nonempty_splitting_extension {E : TauCeti.ExactStructure C}
    {P : ObjectProperty C} (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {P' : C} (hP' : P P') (e : E.Extension S.X₃ P') :
    Nonempty e.shortComplex.Splitting := by
  have := hf.isSplitEpi_extension_g hP hS hP' e
  exact ⟨e.isKernelCokernelPair.splittingOfSection (section_ e.g) (IsSplitEpi.id e.g)⟩

/-- **Dual Wakamatsu's Lemma in Quillen exact categories (conflation splitting up to
isomorphism)**: if `S` is an `E`-conflation whose inflation `S.f` is a `P`-envelope
(`E.IsExtensionClosed P`), then every `E`-conflation `T` with `P T.X₁` and `T.X₃ ≅ S.X₃` splits. -/
theorem IsEnvelope.nonempty_splitting_of_conflation_of_iso {E : TauCeti.ExactStructure C}
    {P : ObjectProperty C} (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {T : ShortComplex C} (hT : E.Conflation T) (hT₁ : P T.X₁)
    (e₃ : T.X₃ ≅ S.X₃) : Nonempty T.Splitting := by
  let T' : ShortComplex C := ShortComplex.mk T.f (T.g ≫ e₃.hom) (by simp [reassoc_of% T.zero])
  let isoT : T ≅ T' := ShortComplex.isoMk (Iso.refl T.X₁) (Iso.refl T.X₂) e₃ (by simp [T'])
    (by simp [T'])
  let ext : E.Extension S.X₃ T.X₁ := ⟨T.X₂, T.f, T.g ≫ e₃.hom, by simp [reassoc_of% T.zero],
    E.conflation_of_iso isoT hT⟩
  obtain ⟨sp⟩ := hf.nonempty_splitting_extension hP hS hT₁ ext
  exact ⟨sp.ofIso isoT.symm⟩

/-- **Dual Wakamatsu's Lemma in Quillen exact categories (conflation splitting)**: if `S` is an
`E`-conflation whose inflation `S.f` is a `P`-envelope (`E.IsExtensionClosed P`), then every
`E`-conflation `T` with `P T.X₁` and `T.X₃ = S.X₃` splits. -/
theorem IsEnvelope.nonempty_splitting_of_conflation {E : TauCeti.ExactStructure C}
    {P : ObjectProperty C} (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {T : ShortComplex C} (hT : E.Conflation T) (hT₁ : P T.X₁)
    (hX₃ : T.X₃ = S.X₃) : Nonempty T.Splitting :=
  hf.nonempty_splitting_of_conflation_of_iso hP hS hT hT₁ (eqToIso hX₃)

/-- **Dual Wakamatsu's Lemma in Quillen exact categories (`Ext1` vanishing for envelopes)**: if `S`
is an `E`-conflation whose inflation `S.f` is a `P`-envelope (`E.IsExtensionClosed P`), then every
Yoneda extension class `ξ : E.Ext1 S.X₃ P'` with `P P'` vanishes. -/
theorem IsEnvelope.ext1_eq_zero {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {P' : C} (hP' : P P') (ξ : E.Ext1 S.X₃ P') : ξ = 0 := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    exact (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi e).mpr
      (hf.isSplitEpi_extension_g hP hS hP' e)

/-- Under the hypotheses of dual Wakamatsu's Lemma for a `P`-envelope `S.f`, `E.Ext1 S.X₃ P'` is a
subsingleton for every `P'` satisfying `P P'`. -/
theorem subsingleton_ext1_of_isEnvelope {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : E.IsExtensionClosed P) {S : ShortComplex C} (hS : E.Conflation S)
    (hf : IsEnvelope P S.f) {P' : C} (hP' : P P') : Subsingleton (E.Ext1 S.X₃ P') :=
  subsingleton_of_forall_eq 0 (hf.ext1_eq_zero hP hS hP')

end WakamatsuExact

/-! ### Wakamatsu's Lemma in abelian categories -/

section WakamatsuAbelian
variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem exists_shortExact_of_ext_one [HasExt.{w} A] {X Z : A} (α : Ext.{w} Z X 1) :
    ∃ (E₁ : A) (j : X ⟶ E₁) (q : E₁ ⟶ Z) (hjq : j ≫ q = 0),
      (ShortComplex.mk j q hjq).ShortExact ∧ (IsSplitMono j → α = 0) := by
  let := HasDerivedCategory.standard A
  let F₀ := DerivedCategory.singleFunctor A 0
  obtain ⟨Q, a, b, hT⟩ := distinguished_cocone_triangle₂ α.hom
  have hGE : Q.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (DerivedCategory.HomologySequence.exact₂ _ hT i).isZero_of_both_zeros
      ((DerivedCategory.isZero_of_isGE (F₀.obj X) 0 i hi).eq_of_src _ _)
      ((DerivedCategory.isZero_of_isGE (F₀.obj Z) 0 i hi).eq_of_tgt _ _)
  have hLE : Q.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (DerivedCategory.HomologySequence.exact₂ _ hT i).isZero_of_both_zeros
      ((DerivedCategory.isZero_of_isLE (F₀.obj X) 0 i hi).eq_of_src _ _)
      ((DerivedCategory.isZero_of_isLE (F₀.obj Z) 0 i hi).eq_of_tgt _ _)
  obtain ⟨E₁, ⟨eE⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Q 0
  let j : X ⟶ E₁ := F₀.preimage (a ≫ eE.hom)
  let q : E₁ ⟶ Z := F₀.preimage (eE.inv ≫ b)
  let T' : Triangle (DerivedCategory A) := Triangle.mk (F₀.map j) (F₀.map q) α.hom
  have hT' : T' ∈ distTriang (DerivedCategory A) := by
    refine isomorphic_distinguished _ hT _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) eE.symm (Iso.refl _) ?_ ?_ ?_
    · dsimp [T', F₀, j]; simp
    · dsimp [T', F₀, q]; simp
    · dsimp [T']; simp
  have hjq : j ≫ q = 0 := F₀.map_injective (by
    rw [Functor.map_comp, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ T' hT')
  have hSE : (ShortComplex.mk j q hjq).ShortExact := by
    let eH := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    have hδ_neg : DerivedCategory.HomologySequence.δ T' (-1) 0 (by lia) = 0 :=
      (DerivedCategory.isZero_of_isGE (F₀.obj Z) 0 (-1) (by lia)).eq_of_src _ _
    have hδ_pos : DerivedCategory.HomologySequence.δ T' 0 1 (by lia) = 0 :=
      (DerivedCategory.isZero_of_isLE (F₀.obj X) 0 1 (by lia)).eq_of_tgt _ _
    have hmonoH : Mono ((DerivedCategory.homologyFunctor A 0).map T'.mor₁) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' (-1) 0 (by lia)).2 hδ_neg
    have hepiH : Epi ((DerivedCategory.homologyFunctor A 0).map T'.mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T' hT' 0 1 (by lia)).2 hδ_pos
    have hexH := DerivedCategory.HomologySequence.exact₂ T' hT' 0
    have hSH := ShortComplex.ShortExact.mk' hexH hmonoH hepiH
    refine ShortComplex.shortExact_of_iso ?_ hSH
    exact ShortComplex.isoMk (eH.app X) (eH.app E₁) (eH.app Z)
      (by simpa [T', F₀] using (eH.hom.naturality j).symm)
      (by simpa [T', F₀] using (eH.hom.naturality q).symm)
  refine ⟨E₁, j, q, hjq, hSE, fun hj ↦ ?_⟩
  have hmono : Mono T'.mor₁ := by dsimp [T']; infer_instance
  have hmor₃ : T'.mor₃ = 0 := (T'.mor₃_eq_zero_iff_mono₁ hT').2 hmono
  ext
  simpa [T'] using hmor₃

/-- **Wakamatsu's Lemma in abelian categories (short exact splitting up to isomorphism)**: if `P`
is closed under extensions and `S` is short exact with `S.g` a `P`-cover, then every short exact
sequence `T` with `P T.X₃` and `T.X₁ ≅ S.X₁` splits. -/
theorem IsCover.nonempty_splitting_of_shortExact_of_iso {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g)
    {T : ShortComplex A} (hT : T.ShortExact) (hT₃ : P T.X₃) (e₁ : T.X₁ ≅ S.X₁) :
    Nonempty T.Splitting :=
  hf.nonempty_splitting_of_conflation_of_iso
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance)
    ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)
    ((TauCeti.ExactStructure.abelian_conflation T).mpr hT) hT₃ e₁

/-- **Wakamatsu's Lemma in abelian categories (short exact splitting)**: if `P` is closed under
extensions and `S` is short exact with `S.g` a `P`-cover, then every short exact sequence `T` with
`P T.X₃` and `T.X₁ = S.X₁` splits. -/
theorem IsCover.nonempty_splitting_of_shortExact {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g)
    {T : ShortComplex A} (hT : T.ShortExact) (hT₃ : P T.X₃) (hX₁ : T.X₁ = S.X₁) :
    Nonempty T.Splitting :=
  hf.nonempty_splitting_of_shortExact_of_iso hS hT hT₃ (eqToIso hX₁)

/-- **Wakamatsu's Lemma in abelian categories (Yoneda `Ext1` vanishing for covers)**: if `P` is
closed under extensions and `S` is short exact with `S.g` a `P`-cover, then every Yoneda extension
`ξ : (TauCeti.ExactStructure.abelian A).Ext1 P' S.X₁` with `P P'` vanishes. -/
theorem ext1_abelian_eq_zero_of_isCover {P : ObjectProperty A} [P.IsClosedUnderExtensions]
    {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g) {P' : A} (hP' : P P')
    (ξ : (TauCeti.ExactStructure.abelian A).Ext1 P' S.X₁) : ξ = 0 :=
  hf.ext1_eq_zero ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance)
    ((TauCeti.ExactStructure.abelian_conflation S).mpr hS) hP' ξ

/-- Under the hypotheses of abelian Wakamatsu's Lemma for a `P`-cover `S.g`, the Yoneda extension
type `(TauCeti.ExactStructure.abelian A).Ext1 P' S.X₁` is a subsingleton for every `P'` satisfying
`P P'`. -/
theorem subsingleton_ext1_abelian_of_isCover {P : ObjectProperty A} [P.IsClosedUnderExtensions]
    {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g) {P' : A} (hP' : P P') :
    Subsingleton ((TauCeti.ExactStructure.abelian A).Ext1 P' S.X₁) :=
  subsingleton_of_forall_eq 0 (ext1_abelian_eq_zero_of_isCover hS hf hP')

/-- **Wakamatsu's Lemma in abelian categories (derived `Ext` vanishing for covers)**: if `P` is
closed under extensions and `S` is short exact with `S.g` a `P`-cover, then for every `P'`
satisfying `P P'`, every derived extension class `α : Ext.{w} P' S.X₁ 1` vanishes (without any
`EnoughProjectives` or `EnoughInjectives` hypothesis). -/
theorem ext_one_eq_zero_of_isCover [HasExt.{w} A] {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g)
    {P' : A} (hP' : P P') (α : Ext.{w} P' S.X₁ 1) : α = 0 := by
  obtain ⟨E₁, j, q, hjq, hSE, hsplit⟩ := exists_shortExact_of_ext_one α
  obtain ⟨sp⟩ := hf.nonempty_splitting_of_shortExact hS hSE hP' rfl
  exact hsplit sp.isSplitMono_f

/-- Under the hypotheses of abelian Wakamatsu's Lemma for a `P`-cover `S.g`, `Ext.{w} P' S.X₁ 1`
is a subsingleton for every `P'` satisfying `P P'`. -/
theorem subsingleton_ext_one_of_isCover [HasExt.{w} A] {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsCover P S.g)
    {P' : A} (hP' : P P') : Subsingleton (Ext.{w} P' S.X₁ 1) :=
  subsingleton_of_forall_eq 0 (ext_one_eq_zero_of_isCover hS hf hP')

/-- **Dual Wakamatsu's Lemma in abelian categories (short exact splitting up to isomorphism)**: if
`P` is closed under extensions and `S` is short exact with `S.f` a `P`-envelope, then every short
exact sequence `T` with `P T.X₁` and `T.X₃ ≅ S.X₃` splits. -/
theorem IsEnvelope.nonempty_splitting_of_shortExact_of_iso {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f)
    {T : ShortComplex A} (hT : T.ShortExact) (hT₁ : P T.X₁) (e₃ : T.X₃ ≅ S.X₃) :
    Nonempty T.Splitting :=
  hf.nonempty_splitting_of_conflation_of_iso
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance)
    ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)
    ((TauCeti.ExactStructure.abelian_conflation T).mpr hT) hT₁ e₃

/-- **Dual Wakamatsu's Lemma in abelian categories (short exact splitting)**: if `P` is closed
under extensions and `S` is short exact with `S.f` a `P`-envelope, then every short exact sequence
`T` with `P T.X₁` and `T.X₃ = S.X₃` splits. -/
theorem IsEnvelope.nonempty_splitting_of_shortExact {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f)
    {T : ShortComplex A} (hT : T.ShortExact) (hT₁ : P T.X₁) (hX₃ : T.X₃ = S.X₃) :
    Nonempty T.Splitting :=
  hf.nonempty_splitting_of_shortExact_of_iso hS hT hT₁ (eqToIso hX₃)

/-- **Dual Wakamatsu's Lemma in abelian categories (Yoneda `Ext1` vanishing for envelopes)**: if
`P` is closed under extensions and `S` is short exact with `S.f` a `P`-envelope, then every Yoneda
extension `ξ : (TauCeti.ExactStructure.abelian A).Ext1 S.X₃ P'` with `P P'` vanishes. -/
theorem ext1_abelian_eq_zero_of_isEnvelope {P : ObjectProperty A} [P.IsClosedUnderExtensions]
    {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f) {P' : A} (hP' : P P')
    (ξ : (TauCeti.ExactStructure.abelian A).Ext1 S.X₃ P') : ξ = 0 :=
  hf.ext1_eq_zero ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance)
    ((TauCeti.ExactStructure.abelian_conflation S).mpr hS) hP' ξ

/-- Under the hypotheses of dual abelian Wakamatsu's Lemma for a `P`-envelope `S.f`, the Yoneda
extension type `(TauCeti.ExactStructure.abelian A).Ext1 S.X₃ P'` is a subsingleton for every `P'`
satisfying `P P'`. -/
theorem subsingleton_ext1_abelian_of_isEnvelope {P : ObjectProperty A} [P.IsClosedUnderExtensions]
    {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f) {P' : A} (hP' : P P') :
    Subsingleton ((TauCeti.ExactStructure.abelian A).Ext1 S.X₃ P') :=
  subsingleton_of_forall_eq 0 (ext1_abelian_eq_zero_of_isEnvelope hS hf hP')

/-- **Dual Wakamatsu's Lemma in abelian categories (derived `Ext` vanishing for envelopes)**: if
`P` is closed under extensions and `S` is short exact with `S.f` a `P`-envelope, then for every
`P'` satisfying `P P'`, every derived extension class `α : Ext.{w} S.X₃ P' 1` vanishes (without any
`EnoughProjectives` or `EnoughInjectives` hypothesis). -/
theorem ext_one_eq_zero_of_isEnvelope [HasExt.{w} A] {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f)
    {P' : A} (hP' : P P') (α : Ext.{w} S.X₃ P' 1) : α = 0 := by
  obtain ⟨E₁, j, q, hjq, hSE, hsplit⟩ := exists_shortExact_of_ext_one α
  obtain ⟨sp⟩ := hf.nonempty_splitting_of_shortExact hS hSE hP' rfl
  exact hsplit sp.isSplitMono_f

/-- Under the hypotheses of dual abelian Wakamatsu's Lemma for a `P`-envelope `S.f`,
`Ext.{w} S.X₃ P' 1` is a subsingleton for every `P'` satisfying `P P'`. -/
theorem subsingleton_ext_one_of_isEnvelope [HasExt.{w} A] {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f)
    {P' : A} (hP' : P P') : Subsingleton (Ext.{w} S.X₃ P' 1) :=
  subsingleton_of_forall_eq 0 (ext_one_eq_zero_of_isEnvelope hS hf hP')

/-- **Dual Wakamatsu's Lemma (`extLeftOrthogonal` membership)**: if `P` is closed under extensions
and `S` is short exact with `S.f` a `P`-envelope, then the cokernel `S.X₃` belongs to
`P.extLeftOrthogonal 1`. -/
theorem extLeftOrthogonal_one_of_isEnvelope [HasExt.{w} A] {P : ObjectProperty A}
    [P.IsClosedUnderExtensions] {S : ShortComplex A} (hS : S.ShortExact) (hf : IsEnvelope P S.f) :
    P.extLeftOrthogonal 1 S.X₃ :=
  _root_.CategoryTheory.ObjectProperty.extLeftOrthogonal_iff.mpr fun _ hP' α ↦
    ext_one_eq_zero_of_isEnvelope hS hf hP' α
end WakamatsuAbelian

/-! ### Domain-authentic non-vacuity and non-tautology witnesses on `ModuleCat ℚ` -/
section Witnesses
/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.ObjectProperty.IsCover` on
`ModuleCat ℚ`. -/
theorem exists_isCover_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ, IsCover (⊤ : ObjectProperty (ModuleCat ℚ)) f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), (isCover_id_iff ⊤ _).mpr trivial⟩

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.ObjectProperty.IsCover` on
`ModuleCat ℚ`. -/
theorem exists_not_isCover_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ,
      ¬ IsCover (⊤ : ObjectProperty (ModuleCat ℚ)) f :=
  let ⟨f, hf⟩ := exists_not_isRightMinimal_moduleRat
  ⟨f, fun h ↦ hf h.isRightMinimal⟩

/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope` on
`ModuleCat ℚ`. -/
theorem exists_isEnvelope_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ,
      IsEnvelope (⊤ : ObjectProperty (ModuleCat ℚ)) f :=
  ⟨𝟙 (ModuleCat.of ℚ ℚ), (isEnvelope_id_iff ⊤ _).mpr trivial⟩

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.ObjectProperty.IsEnvelope` on
`ModuleCat ℚ`. -/
theorem exists_not_isEnvelope_moduleRat :
    ∃ f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ,
      ¬ IsEnvelope (⊤ : ObjectProperty (ModuleCat ℚ)) f :=
  let ⟨f, hf⟩ := exists_not_isLeftMinimal_moduleRat
  ⟨f, fun h ↦ hf h.isLeftMinimal⟩
end Witnesses
end PaperLib.CategoryTheory.ObjectProperty
