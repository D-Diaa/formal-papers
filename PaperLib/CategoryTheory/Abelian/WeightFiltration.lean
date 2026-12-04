/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Pure Weight Filtrations and Strict Compatibility in Abelian Categories

This module develops finite increasing `ℤ`-indexed weight filtrations relative to upward
weight-orthogonal Serre families in an arbitrary abelian category, abstracting Deligne's canonical
weight filtration on mixed Hodge structures and mixed perverse sheaves. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Abelian.WeightFiltration`: finite increasing `ℤ`-indexed weight
  filtration `W_• P` on `P : A` with monomorphisms `ι w : W w ⟶ P`, steps `step w`, and short
  exact sequences `0 ⟶ W (w - 1) ⟶ W w ⟶ gr w ⟶ 0`, vanishing below `wMin` and exhausting `P`
  from `wMax` upward.
* `PaperLib.CategoryTheory.Abelian.IsUpwardWeightOrthogonal`: upward weight orthogonality
  (`Hom(X, Y) = 0` for `w₁ < w₂`, `Φ w₁ X`, and `Φ w₂ Y`).
* `PaperLib.CategoryTheory.Abelian.IsWeightOrthogonalSerreFamily`: upward weight-orthogonal family
  of object properties closed under zero objects, subobjects, and quotients in every weight
  (extension closure is intentionally omitted, making the main theorems strictly more general than
  for classical Serre subcategories).
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.IsPure`: purity of a weight filtration
  relative to `Φ` (`Φ w (F.gr w)` for all `w : ℤ`).
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.IsStrictlyCompatible`: strict compatibility of
  a morphism `f : P ⟶ P'` with weight filtrations `(F, F')`.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.mapHom`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.grMap`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.isoW`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.isoGr`: canonical functorial filtered and
  graded morphisms and uniqueness isomorphisms between pure weight filtrations.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.pullback`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.pushforward`: induced weight filtrations along
  monomorphisms and epimorphisms.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.concentrated`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.twoStep`,
  `PaperLib.CategoryTheory.Abelian.pureGradedModFamily`,
  `PaperLib.CategoryTheory.Abelian.singleGradedMod`,
  `PaperLib.CategoryTheory.Abelian.gradedBiprodFiltration`: concentrated and `2`-step filtrations
  and graded `R`-module realizations in `Discrete ℤ ⥤ ModuleCat.{u} R`.

## Main results

* `PaperLib.CategoryTheory.Abelian.WeightFiltration.isStrictlyCompatible_iff_imageSubobject_eq_inf`:
  equivalence of strict compatibility with the subobject-lattice identity
  `imageSubobject (F.ι w ≫ f) = imageSubobject f ⊓ Subobject.mk (F'.ι w)`.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.hom_eq_zero_of_isPure`: upward propagation of
  Hom-vanishing across pure weight-filtered pieces.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.existsUnique_mapHom`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.existsUnique_grMap`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.existsUnique_isoW_hom`: existence, uniqueness,
  additivity, and functoriality of induced filtered and graded morphisms between pure filtrations.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.isPure_pullback`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.isPure_pushforward`: preservation of purity
  under pullback along monomorphisms and pushforward along epimorphisms.
* `PaperLib.CategoryTheory.Abelian.WeightFiltration.isStrictlyCompatible_of_isPure`,
  `PaperLib.CategoryTheory.Abelian.WeightFiltration.imageSubobject_comp_eq_inf_of_isPure`: every
  morphism between pure weight-filtered objects is strictly compatible.
* `PaperLib.CategoryTheory.Abelian.isWeightOrthogonalSerreFamily_pureGradedModFamily`,
  `PaperLib.CategoryTheory.Abelian.isPure_gradedBiprodFiltration`,
  `PaperLib.CategoryTheory.Abelian.isStrictlyCompatible_gradedBiprodFiltration`,
  `PaperLib.CategoryTheory.Abelian.not_pureGradedModFamily_biprod`,
  `PaperLib.CategoryTheory.Abelian.not_isPure_concentrated_singleGradedMod`, and
  `WeightFiltration.not_isStrictlyCompatible_concentrated_id_of_not_isZero`: nontrivial
  graded-module realizations and sharpness counterexamples.

## References

* [P. Deligne, *Théorie de Hodge : II*][deligne_hodge2] (1971), Publications Mathématiques de
  l'I.H.É.S 40, 5--57, §§1.1--1.2, §2.3, doi:10.1007/bf02684692.
* [A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Analyse et topologie sur les espaces
  singuliers. I : Faisceaux pervers*][bbd-1982] (1982), Astérisque 100, 172, §5.3, Théorème 5.3.5,
  MR751965.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 8, doi:10.1007/3-540-27950-4.

## Tags

abelian category, weight filtration, Serre family, strict compatibility, Deligne weight filtration
-/

public section

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open scoped _root_.ZeroObject

namespace CategoryTheory.Abelian

open _root_.CategoryTheory.Abelian

universe v u

/-! ### Section 1: Weight Filtrations, Purity, Orthogonality, and Strict Compatibility -/

/-- A finite increasing `ℤ`-indexed weight filtration `W_• P` on `P : A`, with `wMin - 1 ≤ wMax`,
monomorphisms `ι w : W w ⟶ P`, steps `step w : W (w - 1) ⟶ W w`, and short exact sequences
`0 ⟶ W (w - 1) ⟶ W w ⟶ gr w ⟶ 0`, vanishing below `wMin` and exhausting `P` from `wMax` upward. -/
structure WeightFiltration {A : Type u} [Category.{v} A] [Abelian A] (P : A) where
  /-- Lower weight bound below which all filtered pieces vanish. -/
  wMin : ℤ
  /-- Upper weight bound at and above which the filtration exhausts `P`. -/
  wMax : ℤ
  /-- Filtered piece `W_w P` in weight `w`. -/
  W : ℤ → A
  /-- Monomorphic inclusion `W_w P ⟶ P` in weight `w`. -/
  ι : ∀ w : ℤ, W w ⟶ P
  /-- Step inclusion `W_{w - 1} P ⟶ W_w P` from weight `w - 1` to weight `w`. -/
  step : ∀ w : ℤ, W (w - 1) ⟶ W w
  /-- Graded quotient object `Gr^W_w(P)` in weight `w`. -/
  gr : ℤ → A
  /-- Projection `W_w P ⟶ Gr^W_w(P)` onto the weight-`w` graded piece. -/
  π : ∀ w : ℤ, W w ⟶ gr w
  /-- Compatibility of lower and upper weight bounds (`wMin - 1 ≤ wMax`). -/
  wMin_sub_one_le : wMin - 1 ≤ wMax
  /-- Each inclusion `ι w : W w ⟶ P` is a monomorphism. -/
  mono_ι : ∀ w : ℤ, Mono (ι w) := by infer_instance
  /-- Compatibility `step w ≫ ι w = ι (w - 1)` of step morphisms with the ambient inclusions. -/
  step_ι : ∀ w : ℤ, step w ≫ ι w = ι (w - 1)
  /-- Vanishing of the composite `step w ≫ π w = 0`. -/
  step_π : ∀ w : ℤ, step w ≫ π w = 0
  /-- Vanishing `IsZero (W w)` for all weights `w < wMin`. -/
  isZero_of_lt : ∀ w : ℤ, w < wMin → IsZero (W w)
  /-- Exhaustion: `ι w : W w ⟶ P` is an isomorphism for all weights `w ≥ wMax`. -/
  isIso_of_ge : ∀ w : ℤ, wMax ≤ w → IsIso (ι w)
  /-- Short exactness of `0 ⟶ W (w - 1) ⟶ W w ⟶ gr w ⟶ 0` in every weight `w : ℤ`. -/
  shortExact : ∀ w : ℤ, (ShortComplex.mk (step w) (π w) (step_π w)).ShortExact

attribute [instance] WeightFiltration.mono_ι
attribute [reassoc (attr := simp)] WeightFiltration.step_ι WeightFiltration.step_π

section OrthogonalityDefs

/-- Upward weight orthogonality of `Φ : ℤ → ObjectProperty A`: `Hom(X, Y) = 0` whenever
`w₁ < w₂`, `Φ w₁ X`, and `Φ w₂ Y`. -/
def IsUpwardWeightOrthogonal {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    (Φ : ℤ → ObjectProperty A) : Prop :=
  ∀ ⦃w₁ w₂ : ℤ⦄, w₁ < w₂ → ∀ ⦃X Y : A⦄, Φ w₁ X → Φ w₂ Y → ∀ f : X ⟶ Y, f = 0

/-- `Φ` is upward weight-orthogonal iff `Hom(X, Y) = 0` for `w₁ < w₂`, `Φ w₁ X`, and `Φ w₂ Y`. -/
@[grind =] theorem isUpwardWeightOrthogonal_iff {A : Type u} [Category.{v} A]
    [HasZeroMorphisms A] (Φ : ℤ → ObjectProperty A) : IsUpwardWeightOrthogonal Φ ↔
      ∀ ⦃w₁ w₂ : ℤ⦄, w₁ < w₂ → ∀ ⦃X Y : A⦄, Φ w₁ X → Φ w₂ Y → ∀ f : X ⟶ Y, f = 0 := Iff.rfl

section AbelianSerreFamily
variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A `ℤ`-indexed family `Φ` of object properties in an abelian category is a weight-orthogonal
Serre family if it satisfies upward weight orthogonality and each `Φ w` contains all zero objects
and is closed under subobjects and quotients.

Note that closure under extensions is intentionally omitted (unlike classical Serre subcategories),
making the purity and strict compatibility theorems strictly more general. -/
def IsWeightOrthogonalSerreFamily (Φ : ℤ → ObjectProperty A) : Prop :=
  IsUpwardWeightOrthogonal Φ ∧
    ∀ w : ℤ, (IsZero ≤ Φ w) ∧ (Φ w).IsClosedUnderSubobjects ∧ (Φ w).IsClosedUnderQuotients

/-- Characterization of `IsWeightOrthogonalSerreFamily Φ` as upward weight orthogonality plus
zero, subobject, and quotient closure in each weight. -/
@[grind =] theorem isWeightOrthogonalSerreFamily_iff (Φ : ℤ → ObjectProperty A) :
    IsWeightOrthogonalSerreFamily Φ ↔ IsUpwardWeightOrthogonal Φ ∧ ∀ w : ℤ,
      (IsZero ≤ Φ w) ∧ (Φ w).IsClosedUnderSubobjects ∧ (Φ w).IsClosedUnderQuotients := Iff.rfl

/-- A weight-orthogonal Serre family satisfies upward weight orthogonality. -/
theorem IsWeightOrthogonalSerreFamily.upwardWeightOrthogonal {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) : IsUpwardWeightOrthogonal Φ := hΦ.1

/-- Every weight class `Φ w` of a weight-orthogonal Serre family contains all zero objects. -/
theorem IsWeightOrthogonalSerreFamily.isZero_le {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) (w : ℤ) : IsZero ≤ Φ w := (hΦ.2 w).1

/-- Every weight class `Φ w` of a weight-orthogonal Serre family is closed under subobjects. -/
theorem IsWeightOrthogonalSerreFamily.isClosedUnderSubobjects {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) (w : ℤ) : (Φ w).IsClosedUnderSubobjects := (hΦ.2 w).2.1

/-- Every weight class `Φ w` of a weight-orthogonal Serre family is closed under quotients. -/
theorem IsWeightOrthogonalSerreFamily.isClosedUnderQuotients {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) (w : ℤ) : (Φ w).IsClosedUnderQuotients := (hΦ.2 w).2.2

end AbelianSerreFamily
end OrthogonalityDefs

namespace WeightFiltration

section BasicAPI
variable {A : Type u} [Category.{v} A] [Abelian A] {P P' : A}

/-- Each step morphism `F.step w : F.W (w - 1) ⟶ F.W w` of a weight filtration is a monomorphism. -/
instance mono_step (F : WeightFiltration P) (w : ℤ) : Mono (F.step w) := (F.shortExact w).mono_f

/-- Each graded projection `F.π w : F.W w ⟶ F.gr w` of a weight filtration is an epimorphism. -/
instance epi_π (F : WeightFiltration P) (w : ℤ) : Epi (F.π w) := (F.shortExact w).epi_g

/-- In a weight filtration `F`, `F.step w` is the kernel of `F.π w`. -/
noncomputable def stepIsKernel (F : WeightFiltration P) (w : ℤ) :
    IsLimit (KernelFork.ofι (F.step w) (F.step_π w)) := (F.shortExact w).fIsKernel

/-- In a weight filtration `F`, `F.π w` is the cokernel of `F.step w`. -/
noncomputable def πIsCokernel (F : WeightFiltration P) (w : ℤ) :
    IsColimit (CokernelCofork.ofπ (F.π w) (F.step_π w)) := (F.shortExact w).gIsCokernel

/-- Purity of `F` relative to `Φ : ℤ → ObjectProperty A`: `Φ w (F.gr w)` for every `w : ℤ`. -/
def IsPure (Φ : ℤ → ObjectProperty A) (F : WeightFiltration P) : Prop := ∀ w : ℤ, Φ w (F.gr w)

/-- `F` is pure relative to `Φ` iff `Φ w (F.gr w)` holds for every weight `w : ℤ`. -/
@[grind =] theorem isPure_iff (Φ : ℤ → ObjectProperty A) (F : WeightFiltration P) :
    F.IsPure Φ ↔ ∀ w : ℤ, Φ w (F.gr w) := Iff.rfl

/-- Strict compatibility of `f : P ⟶ P'` with `(F, F')`: in every weight `w : ℤ`, `f` maps `F.W w`
into `F'.W w` over `P'` and `imageSubobject (F.ι w ≫ f) ≅ imageSubobject f ×_{P'} F'.W w`
over `P'`. -/
def IsStrictlyCompatible (F : WeightFiltration P) (F' : WeightFiltration P') (f : P ⟶ P') : Prop :=
  ∀ w : ℤ, (∃ fw : F.W w ⟶ F'.W w, fw ≫ F'.ι w = F.ι w ≫ f) ∧
    ∃ e : (imageSubobject (F.ι w ≫ f) : A) ≅ Limits.pullback (imageSubobject f).arrow (F'.ι w),
      e.hom ≫ Limits.pullback.fst _ _ ≫ (imageSubobject f).arrow =
        (imageSubobject (F.ι w ≫ f)).arrow

/-- Characterization of `F.IsStrictlyCompatible F' f` by weightwise filtration compatibility and
image-pullback isomorphism. -/
@[grind =]
theorem isStrictlyCompatible_iff (F : WeightFiltration P) (F' : WeightFiltration P') (f : P ⟶ P') :
    F.IsStrictlyCompatible F' f ↔ ∀ w : ℤ, (∃ fw : F.W w ⟶ F'.W w, fw ≫ F'.ι w = F.ι w ≫ f) ∧
      ∃ e : (imageSubobject (F.ι w ≫ f) : A) ≅ Limits.pullback (imageSubobject f).arrow (F'.ι w),
        e.hom ≫ Limits.pullback.fst _ _ ≫ (imageSubobject f).arrow =
          (imageSubobject (F.ι w ≫ f)).arrow := Iff.rfl

private lemma subobject_eq_inf_imageSubobject_iff (f : P ⟶ P') {X : A} (ι' : X ⟶ P') [Mono ι']
    (S : Subobject P') : S = imageSubobject f ⊓ Subobject.mk ι' ↔
      ∃ e : (S : A) ≅ Limits.pullback (imageSubobject f).arrow ι',
        e.hom ≫ Limits.pullback.fst _ _ ≫ (imageSubobject f).arrow = S.arrow := by
  constructor
  · rintro rfl
    have hp : IsPullback (Subobject.ofLE _ _ inf_le_left)
        (Subobject.ofLE _ _ inf_le_right ≫ (Subobject.underlyingIso ι').hom)
        (imageSubobject f).arrow ι' :=
      (Subobject.inf_isPullback (imageSubobject f) (Subobject.mk ι')).of_iso
        (Iso.refl _) (Iso.refl _) (Subobject.underlyingIso ι') (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    exact ⟨hp.isoPullback, by simp [hp.isoPullback_hom_fst_assoc]⟩
  · rintro ⟨e, he⟩
    have : Mono (Limits.pullback.fst (imageSubobject f).arrow ι' ≫ (imageSubobject f).arrow) :=
      mono_comp _ _
    rw [Subobject.eq_mk_of_comm _ e he]
    exact le_antisymm
      (le_inf (Subobject.mk_le_of_comm (Limits.pullback.fst _ _) rfl)
        (Subobject.mk_le_mk_of_comm (Limits.pullback.snd _ _) Limits.pullback.condition.symm))
      (Subobject.le_mk_of_comm (Limits.pullback.lift (Subobject.ofLE _ _ inf_le_left)
        (Subobject.ofLE _ _ inf_le_right ≫ (Subobject.underlyingIso ι').hom) (by simp)) (by simp))

/-- Strict compatibility of `f : P ⟶ P'` with `(F, F')` is equivalent to the subobject-lattice
identity `imageSubobject (F.ι w ≫ f) = imageSubobject f ⊓ Subobject.mk (F'.ι w)` for all `w : ℤ`. -/
theorem isStrictlyCompatible_iff_imageSubobject_eq_inf
    (F : WeightFiltration P) (F' : WeightFiltration P') (f : P ⟶ P') :
    F.IsStrictlyCompatible F' f ↔
      ∀ w : ℤ, imageSubobject (F.ι w ≫ f) = imageSubobject f ⊓ Subobject.mk (F'.ι w) := by
  rw [isStrictlyCompatible_iff]; refine forall_congr' fun w ↦ ?_
  rw [← subobject_eq_inf_imageSubobject_iff f (F'.ι w) (imageSubobject (F.ι w ≫ f))]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have hself : (imageSubobject (F.ι w ≫ f)).Factors (F.ι w ≫ f) := by
    simpa using imageSubobject_factors_comp_self (F.ι w ≫ f) (𝟙 (F.W w))
  rw [h, Subobject.inf_factors] at hself
  exact (Subobject.mk_factors_iff (F'.ι w) (F.ι w ≫ f)).1 hself.2

end BasicAPI

/-! ### Section 2: Functoriality and Canonical Uniqueness of Pure Weight Filtrations -/

section Uniqueness
variable {A : Type u} [Category.{v} A] [Abelian A] {P P' P'' : A}

/-- If `F` is pure relative to `Φ` and `Hom(X, B) = 0` for all `u ≤ w` and `Φ u X`, then
`Hom(F.W u, B) = 0` for all `u ≤ w`. -/
theorem hom_eq_zero_of_isPure {Φ : ℤ → ObjectProperty A} {F : WeightFiltration P}
    (hF : F.IsPure Φ) {B : A} {w : ℤ} (hB : ∀ u ≤ w, ∀ ⦃X : A⦄, Φ u X → ∀ g : X ⟶ B, g = 0) :
    ∀ u ≤ w, ∀ g : F.W u ⟶ B, g = 0 := by
  have haux : ∀ k : ℕ, ∀ u : ℤ, u ≤ w → u < F.wMin + k → ∀ g : F.W u ⟶ B, g = 0 := fun k ↦ by
    induction k with
    | zero => exact fun u _ hlt g ↦ (F.isZero_of_lt u (by omega)).eq_of_src g 0
    | succ k ih =>
      intro u huw hlt g
      by_cases hprev : u < F.wMin + k
      · exact ih u huw hprev g
      · obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' (F.πIsCokernel u) g
          (ih (u - 1) (by omega) (by omega) (F.step u ≫ g))
        dsimp at hd
        rw [← hd, hB u huw (hF u) d, comp_zero]
  exact fun u huw g ↦ haux (u - F.wMin + 1).toNat u huw (by omega) g

private lemma cast_ι_eq (F : WeightFiltration P) {w₁ w₂ : ℤ} (h : w₁ = w₂) :
    eqToHom (congrArg F.W h) ≫ F.ι w₂ = F.ι w₁ := by subst h; simp

/-- Under upward weight orthogonality, any `f : P ⟶ P'` between pure weight-filtered objects
restricts uniquely in every weight `w` to `fw : F.W w ⟶ F'.W w` with `fw ≫ F'.ι w = F.ι w ≫ f`. -/
theorem existsUnique_mapHom {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ)
    {F : WeightFiltration P} {F' : WeightFiltration P'} (hF : F.IsPure Φ) (hF' : F'.IsPure Φ)
    (f : P ⟶ P') (w : ℤ) : ∃! fw : F.W w ⟶ F'.W w, fw ≫ F'.ι w = F.ι w ≫ f := by
  -- Step 1: Uniqueness follows immediately from monomorphicity of `F'.ι w`.
  refine existsUnique_of_exists_of_unique ?_
    (fun g₁ g₂ h₁ h₂ ↦ (cancel_mono (F'.ι w)).1 (h₁.trans h₂.symm))
  -- Step 2: Factor `F.ι w ≫ f` through `F'.ι m` by downward induction from `m ≥ F'.wMax`.
  have hdesc : ∀ n : ℕ, ∀ m : ℤ, w ≤ m → F'.wMax ≤ m + n →
      ∃ g : F.W w ⟶ F'.W m, g ≫ F'.ι m = F.ι w ≫ f := fun n ↦ by
    induction n with
    | zero =>
      intro m _ hm; have := F'.isIso_of_ge m (by omega)
      exact ⟨F.ι w ≫ f ≫ inv (F'.ι m), by simp⟩
    | succ n ih =>
      intro m hwm hm; obtain ⟨g, hg⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (F'.stepIsKernel (m + 1)) g
        (hom_eq_zero_of_isPure hF (fun u huw X hX h ↦ hΦ (by omega) hX (hF' (m + 1)) h)
          w (le_refl w) (g ≫ F'.π (m + 1)))
      dsimp at hl; have heq : m + 1 - 1 = m := by omega
      exact ⟨l ≫ eqToHom (congrArg F'.W heq), by
        rw [Category.assoc, cast_ι_eq F' heq, ← F'.step_ι, ← Category.assoc, hl, hg]⟩
  exact hdesc (F'.wMax - w).toNat w (le_refl w) (by omega)

section MorphismPairAPI
variable (F : WeightFiltration P) (F' : WeightFiltration P') {Φ : ℤ → ObjectProperty A}
  (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ) (hF' : F'.IsPure Φ)

/-- The canonical weight-`w` morphism `F.W w ⟶ F'.W w` induced by `f : P ⟶ P'` between pure weight
filtrations under upward weight orthogonality. -/
noncomputable def mapHom (f : P ⟶ P') (w : ℤ) : F.W w ⟶ F'.W w :=
  (existsUnique_mapHom hΦ hF hF' f w).choose

/-- Compatibility `mapHom f w ≫ F'.ι w = F.ι w ≫ f` with ambient inclusions. -/
@[reassoc (attr := simp)] theorem mapHom_ι (f : P ⟶ P') (w : ℤ) :
    F.mapHom F' hΦ hF hF' f w ≫ F'.ι w = F.ι w ≫ f :=
  (existsUnique_mapHom hΦ hF hF' f w).choose_spec.1

/-- The induced filtration morphisms `mapHom` commute with the step inclusions `step w`. -/
@[reassoc (attr := simp)] theorem step_mapHom (f : P ⟶ P') (w : ℤ) :
    F.step w ≫ F.mapHom F' hΦ hF hF' f w = F.mapHom F' hΦ hF hF' f (w - 1) ≫ F'.step w := by
  rw [← cancel_mono (F'.ι w)]; simp

/-- `mapHom` sends the zero morphism `0 : P ⟶ P'` to `0`. -/
@[simp, grind =] theorem mapHom_zero (w : ℤ) : F.mapHom F' hΦ hF hF' (0 : P ⟶ P') w = 0 :=
  ((existsUnique_mapHom hΦ hF hF' (0 : P ⟶ P') w).choose_spec.2 0 (by simp)).symm

/-- `mapHom` is additive in the morphism argument. -/
@[simp, grind =] theorem mapHom_add (f g : P ⟶ P') (w : ℤ) :
    F.mapHom F' hΦ hF hF' (f + g) w = F.mapHom F' hΦ hF hF' f w + F.mapHom F' hΦ hF hF' g w :=
  ((existsUnique_mapHom hΦ hF hF' (f + g) w).choose_spec.2 _
    (by simp [Preadditive.add_comp, Preadditive.comp_add])).symm

/-- `mapHom` preserves subtraction in the morphism argument. -/
@[simp, grind =] theorem mapHom_sub (f g : P ⟶ P') (w : ℤ) :
    F.mapHom F' hΦ hF hF' (f - g) w = F.mapHom F' hΦ hF hF' f w - F.mapHom F' hΦ hF hF' g w :=
  ((existsUnique_mapHom hΦ hF hF' (f - g) w).choose_spec.2 _
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub])).symm

end MorphismPairAPI

/-- Uniqueness criterion for `mapHom`: any `g : F.W w ⟶ F'.W w` with `g ≫ F'.ι w = F.ι w ≫ f`
equals `F.mapHom F' hΦ hF hF' f w`. -/
theorem eq_mapHom_of_comp_ι {F : WeightFiltration P} {F' : WeightFiltration P'}
    {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ)
    (hF' : F'.IsPure Φ) {f : P ⟶ P'} {w : ℤ} {g : F.W w ⟶ F'.W w}
    (hg : g ≫ F'.ι w = F.ι w ≫ f) : g = F.mapHom F' hΦ hF hF' f w :=
  (existsUnique_mapHom hΦ hF hF' f w).choose_spec.2 g hg

/-- `mapHom` sends `𝟙 P` to `𝟙 (F.W w)`. -/
@[simp, grind =] theorem mapHom_id (F : WeightFiltration P) {Φ : ℤ → ObjectProperty A}
    (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ) (w : ℤ) :
    F.mapHom F hΦ hF hF (𝟙 P) w = 𝟙 (F.W w) := (eq_mapHom_of_comp_ι hΦ hF hF (by simp)).symm

/-- Functoriality of `mapHom` with respect to composition `f ≫ g`. -/
@[reassoc] theorem mapHom_comp (F : WeightFiltration P) (F' : WeightFiltration P')
    (F'' : WeightFiltration P'') {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ)
    (hF : F.IsPure Φ) (hF' : F'.IsPure Φ) (hF'' : F''.IsPure Φ) (f : P ⟶ P') (g : P' ⟶ P'')
    (w : ℤ) : F.mapHom F'' hΦ hF hF'' (f ≫ g) w =
      F.mapHom F' hΦ hF hF' f w ≫ F'.mapHom F'' hΦ hF' hF'' g w :=
  (eq_mapHom_of_comp_ι hΦ hF hF'' (by simp)).symm

/-- Existence and uniqueness of the induced graded morphism `F.gr w ⟶ F'.gr w` in weight `w`. -/
theorem existsUnique_grMap {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ)
    {F : WeightFiltration P} {F' : WeightFiltration P'} (hF : F.IsPure Φ) (hF' : F'.IsPure Φ)
    (f : P ⟶ P') (w : ℤ) :
    ∃! gw : F.gr w ⟶ F'.gr w, F.π w ≫ gw = F.mapHom F' hΦ hF hF' f w ≫ F'.π w := by
  refine existsUnique_of_exists_of_unique ?_
    (fun g₁ g₂ h₁ h₂ ↦ (cancel_epi (F.π w)).1 (h₁.trans h₂.symm))
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' (F.πIsCokernel w)
    (F.mapHom F' hΦ hF hF' f w ≫ F'.π w) (by simp)
  exact ⟨d, hd⟩

section GradedPairAPI
variable (F : WeightFiltration P) (F' : WeightFiltration P') {Φ : ℤ → ObjectProperty A}
  (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ) (hF' : F'.IsPure Φ)

/-- The canonical weight-`w` graded morphism `F.gr w ⟶ F'.gr w` induced by `f : P ⟶ P'` between
pure weight filtrations under upward weight orthogonality. -/
noncomputable def grMap (f : P ⟶ P') (w : ℤ) : F.gr w ⟶ F'.gr w :=
  (existsUnique_grMap hΦ hF hF' f w).choose

/-- Compatibility `F.π w ≫ grMap f w = mapHom f w ≫ F'.π w` with graded projections. -/
@[reassoc (attr := simp)] theorem π_grMap (f : P ⟶ P') (w : ℤ) :
    F.π w ≫ F.grMap F' hΦ hF hF' f w = F.mapHom F' hΦ hF hF' f w ≫ F'.π w :=
  (existsUnique_grMap hΦ hF hF' f w).choose_spec.1

/-- `grMap` sends the zero morphism `0 : P ⟶ P'` to `0`. -/
@[simp, grind =] theorem grMap_zero (w : ℤ) : F.grMap F' hΦ hF hF' (0 : P ⟶ P') w = 0 :=
  ((existsUnique_grMap hΦ hF hF' (0 : P ⟶ P') w).choose_spec.2 0 (by simp)).symm

/-- `grMap` is additive in the morphism argument. -/
@[simp, grind =] theorem grMap_add (f g : P ⟶ P') (w : ℤ) :
    F.grMap F' hΦ hF hF' (f + g) w = F.grMap F' hΦ hF hF' f w + F.grMap F' hΦ hF hF' g w :=
  ((existsUnique_grMap hΦ hF hF' (f + g) w).choose_spec.2 _
    (by simp [Preadditive.add_comp, Preadditive.comp_add])).symm

/-- `grMap` preserves subtraction in the morphism argument. -/
@[simp, grind =] theorem grMap_sub (f g : P ⟶ P') (w : ℤ) :
    F.grMap F' hΦ hF hF' (f - g) w = F.grMap F' hΦ hF hF' f w - F.grMap F' hΦ hF hF' g w :=
  ((existsUnique_grMap hΦ hF hF' (f - g) w).choose_spec.2 _
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub])).symm

end GradedPairAPI

/-- Uniqueness criterion for `grMap`: any `g : F.gr w ⟶ F'.gr w` satisfying
`F.π w ≫ g = F.mapHom F' hΦ hF hF' f w ≫ F'.π w` equals `F.grMap F' hΦ hF hF' f w`. -/
theorem eq_grMap_of_π_comp {F : WeightFiltration P} {F' : WeightFiltration P'}
    {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ)
    (hF' : F'.IsPure Φ) {f : P ⟶ P'} {w : ℤ} {g : F.gr w ⟶ F'.gr w}
    (hg : F.π w ≫ g = F.mapHom F' hΦ hF hF' f w ≫ F'.π w) : g = F.grMap F' hΦ hF hF' f w :=
  (existsUnique_grMap hΦ hF hF' f w).choose_spec.2 g hg

/-- `grMap` sends `𝟙 P` to `𝟙 (F.gr w)`. -/
@[simp, grind =] theorem grMap_id (F : WeightFiltration P) {Φ : ℤ → ObjectProperty A}
    (hΦ : IsUpwardWeightOrthogonal Φ) (hF : F.IsPure Φ) (w : ℤ) :
    F.grMap F hΦ hF hF (𝟙 P) w = 𝟙 (F.gr w) := (eq_grMap_of_π_comp hΦ hF hF (by simp)).symm

/-- Functoriality of `grMap` with respect to composition `f ≫ g`. -/
@[reassoc] theorem grMap_comp (F : WeightFiltration P) (F' : WeightFiltration P')
    (F'' : WeightFiltration P'') {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ)
    (hF : F.IsPure Φ) (hF' : F'.IsPure Φ) (hF'' : F''.IsPure Φ) (f : P ⟶ P') (g : P' ⟶ P'')
    (w : ℤ) : F.grMap F'' hΦ hF hF'' (f ≫ g) w =
      F.grMap F' hΦ hF hF' f w ≫ F'.grMap F'' hΦ hF' hF'' g w :=
  (eq_grMap_of_π_comp hΦ hF hF'' (by rw [π_grMap_assoc, π_grMap, mapHom_comp_assoc])).symm

section SameObjectIso
variable (F F' : WeightFiltration P) {Φ : ℤ → ObjectProperty A} (hΦ : IsUpwardWeightOrthogonal Φ)
  (hF : F.IsPure Φ) (hF' : F'.IsPure Φ)

/-- Canonical isomorphism `F.W w ≅ F'.W w` over `P` between two pure filtrations on `P`. -/
@[expose] noncomputable def isoW (w : ℤ) : F.W w ≅ F'.W w where
  hom := F.mapHom F' hΦ hF hF' (𝟙 P) w
  inv := F'.mapHom F hΦ hF' hF (𝟙 P) w
  hom_inv_id := by rw [← mapHom_comp, Category.comp_id, mapHom_id]
  inv_hom_id := by rw [← mapHom_comp, Category.comp_id, mapHom_id]

/-- Forward morphism of `F.isoW` is `F.mapHom F' hΦ hF hF' (𝟙 P) w`. -/
@[simp, grind =] theorem isoW_hom (w : ℤ) :
    (F.isoW F' hΦ hF hF' w).hom = F.mapHom F' hΦ hF hF' (𝟙 P) w := rfl

/-- Inverse morphism of `F.isoW` is `F'.mapHom F hΦ hF' hF (𝟙 P) w`. -/
@[simp, grind =] theorem isoW_inv (w : ℤ) :
    (F.isoW F' hΦ hF hF' w).inv = F'.mapHom F hΦ hF' hF (𝟙 P) w := rfl

/-- Compatibility `(F.isoW F' hΦ hF hF' w).hom ≫ F'.ι w = F.ι w`. -/
@[reassoc] theorem isoW_hom_ι (w : ℤ) : (F.isoW F' hΦ hF hF' w).hom ≫ F'.ι w = F.ι w := by simp

include hΦ hF hF' in
/-- Uniqueness of the subobject comparison morphism `F.W w ⟶ F'.W w` over `P` between two pure
weight filtrations on `P`. -/
theorem existsUnique_isoW_hom (w : ℤ) : ∃! φ : F.W w ⟶ F'.W w, φ ≫ F'.ι w = F.ι w := by
  simpa only [Category.comp_id] using existsUnique_mapHom hΦ hF hF' (𝟙 P) w

/-- Canonical graded isomorphism `F.gr w ≅ F'.gr w` between two pure filtrations on `P`. -/
@[expose] noncomputable def isoGr (w : ℤ) : F.gr w ≅ F'.gr w where
  hom := F.grMap F' hΦ hF hF' (𝟙 P) w
  inv := F'.grMap F hΦ hF' hF (𝟙 P) w
  hom_inv_id := by rw [← grMap_comp, Category.comp_id, grMap_id]
  inv_hom_id := by rw [← grMap_comp, Category.comp_id, grMap_id]

/-- Forward morphism of `F.isoGr` is `F.grMap F' hΦ hF hF' (𝟙 P) w`. -/
@[simp, grind =] theorem isoGr_hom (w : ℤ) :
    (F.isoGr F' hΦ hF hF' w).hom = F.grMap F' hΦ hF hF' (𝟙 P) w := rfl

/-- Inverse morphism of `F.isoGr` is `F'.grMap F hΦ hF' hF (𝟙 P) w`. -/
@[simp, grind =] theorem isoGr_inv (w : ℤ) :
    (F.isoGr F' hΦ hF hF' w).inv = F'.grMap F hΦ hF' hF (𝟙 P) w := rfl

end SameObjectIso
end Uniqueness

/-! ### Section 3: Pullback, Pushforward, and Strict Compatibility of Morphisms -/

section PullbackPushforward
variable {A : Type u} [Category.{v} A] [Abelian A] {P P' I : A}

/-- Pullback weight filtration `i^* F'` on a subobject `i : I ⟶ P'` (`[Mono i]`), with weight-`w`
piece `pullback i (F'.ι w)` and cokernel graded pieces. -/
@[expose] noncomputable def pullback (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] :
    WeightFiltration I where
  wMin := F'.wMin
  wMax := F'.wMax
  W w := Limits.pullback i (F'.ι w)
  ι w := Limits.pullback.fst i (F'.ι w)
  step w := Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ F'.step w)
    (by rw [Category.assoc, F'.step_ι, Limits.pullback.condition])
  gr w := cokernel (Limits.pullback.lift (Limits.pullback.fst i (F'.ι (w - 1)))
    (Limits.pullback.snd i (F'.ι (w - 1)) ≫ F'.step w)
    (by rw [Category.assoc, F'.step_ι, Limits.pullback.condition]))
  π w := cokernel.π _
  wMin_sub_one_le := F'.wMin_sub_one_le
  step_ι w := Limits.pullback.lift_fst _ _ _
  step_π w := cokernel.condition _
  isZero_of_lt w hw := by
    have hsnd : Limits.pullback.snd i (F'.ι w) = 0 := (F'.isZero_of_lt w hw).eq_of_tgt _ 0
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (Limits.pullback.fst i (F'.ι w)), ← cancel_mono i,
      Category.id_comp, Category.assoc, Limits.pullback.condition, hsnd, zero_comp, zero_comp]
  isIso_of_ge w hw := by have := F'.isIso_of_ge w hw; infer_instance
  shortExact w := ShortComplex.ShortExact.mk'
    ((ShortComplex.mk _ _ (cokernel.condition _)).exact_of_g_is_cokernel (cokernelIsCokernel _))
    (mono_of_mono_fac (Limits.pullback.lift_fst _ _ _)) inferInstance

/-- Lower weight bound of `F'.pullback i` equals `F'.wMin`. -/
@[simp, grind =] theorem pullback_wMin (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] :
    (F'.pullback i).wMin = F'.wMin := rfl

/-- Upper weight bound of `F'.pullback i` equals `F'.wMax`. -/
@[simp, grind =] theorem pullback_wMax (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] :
    (F'.pullback i).wMax = F'.wMax := rfl

/-- Weight-`w` piece of `F'.pullback i` is `Limits.pullback i (F'.ι w)`. -/
@[simp, grind =] theorem pullback_W (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] (w : ℤ) :
    (F'.pullback i).W w = Limits.pullback i (F'.ι w) := rfl

/-- Ambient inclusion of `F'.pullback i` in weight `w` is `Limits.pullback.fst i (F'.ι w)`. -/
@[simp, grind =] theorem pullback_ι (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] (w : ℤ) :
    (F'.pullback i).ι w = Limits.pullback.fst i (F'.ι w) := rfl

/-- Graded piece of `F'.pullback i` in weight `w` is `cokernel ((F'.pullback i).step w)`. -/
@[simp, grind =] theorem pullback_gr (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] (w : ℤ) :
    (F'.pullback i).gr w = cokernel ((F'.pullback i).step w) := rfl

/-- Graded projection of `F'.pullback i` in weight `w` is `cokernel.π ((F'.pullback i).step w)`. -/
@[simp, grind =] theorem pullback_π (F' : WeightFiltration P') (i : I ⟶ P') [Mono i] (w : ℤ) :
    (F'.pullback i).π w = cokernel.π ((F'.pullback i).step w) := rfl

/-- Pulling back a pure weight filtration along a monomorphism `i : I ⟶ P'` preserves purity
whenever `Φ` is a weight-orthogonal Serre family. -/
theorem isPure_pullback {Φ : ℤ → ObjectProperty A} (hΦ : IsWeightOrthogonalSerreFamily Φ)
    {F' : WeightFiltration P'} (hF' : F'.IsPure Φ) (i : I ⟶ P') [Mono i] :
    (F'.pullback i).IsPure Φ := by
  intro w; dsimp [pullback]
  let st : Limits.pullback i (F'.ι (w - 1)) ⟶ Limits.pullback i (F'.ι w) :=
    Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ F'.step w)
      (by rw [Category.assoc, F'.step_ι, Limits.pullback.condition])
  change Φ w (cokernel st)
  -- Step 1: Descend `pullback.snd ≫ F'.π w` to a morphism `desc : cokernel st ⟶ F'.gr w`.
  have hsnd : st ≫ Limits.pullback.snd i (F'.ι w) =
      Limits.pullback.snd i (F'.ι (w - 1)) ≫ F'.step w := Limits.pullback.lift_snd _ _ _
  let desc : cokernel st ⟶ F'.gr w := cokernel.desc st (Limits.pullback.snd i (F'.ι w) ≫ F'.π w)
    (by rw [← Category.assoc, hsnd, Category.assoc, F'.step_π, comp_zero])
  -- Step 2: Show `desc` is monomorphic via epimorphism refinements and pullback lifts.
  have hmono : Mono desc := by
    rw [Preadditive.mono_iff_cancel_zero]; intro T t ht
    obtain ⟨T', q, hq, u, hu⟩ := surjective_up_to_refinements_of_epi (cokernel.π st) t
    have hu0 : (u ≫ Limits.pullback.snd i (F'.ι w)) ≫ F'.π w = 0 := by
      have hdesc : cokernel.π st ≫ desc = Limits.pullback.snd i (F'.ι w) ≫ F'.π w :=
        cokernel.π_desc _ _ _
      rw [Category.assoc, ← hdesc, ← Category.assoc, ← hu, Category.assoc, ht, comp_zero]
    obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' (F'.stepIsKernel w)
      (u ≫ Limits.pullback.snd i (F'.ι w)) hu0
    dsimp at hv
    let liftPb : T' ⟶ Limits.pullback i (F'.ι (w - 1)) :=
      Limits.pullback.lift (u ≫ Limits.pullback.fst i (F'.ι w)) v (by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, ← hv,
          Category.assoc, F'.step_ι w])
    have hufac : u = liftPb ≫ st := by apply Limits.pullback.hom_ext <;> simp [st, liftPb, hv]
    rw [← cancel_epi q, hu, hufac, Category.assoc, cokernel.condition, comp_zero, comp_zero]
  -- Step 3: Conclude by subobject closure of `Φ w`.
  exact @ObjectProperty.prop_of_mono _ _ (Φ w) (hΦ.isClosedUnderSubobjects w) _ _ desc hmono (hF' w)

/-- Pushforward weight filtration `p_* F` along an epimorphism `p : P ⟶ I` (`[Epi p]`), with
weight-`w` piece `(imageSubobject (F.ι w ≫ p) : A)` and cokernel graded pieces. -/
@[expose] noncomputable def pushforward (F : WeightFiltration P) (p : P ⟶ I) [Epi p] :
    WeightFiltration I where
  wMin := F.wMin
  wMax := F.wMax
  W w := (imageSubobject (F.ι w ≫ p) : A)
  ι w := (imageSubobject (F.ι w ≫ p)).arrow
  step w := Subobject.ofLE _ _ (by
    rw [← F.step_ι w, Category.assoc]; exact imageSubobject_comp_le (F.step w) (F.ι w ≫ p))
  gr w := cokernel (Subobject.ofLE (imageSubobject (F.ι (w - 1) ≫ p)) (imageSubobject (F.ι w ≫ p))
    (by rw [← F.step_ι w, Category.assoc]; exact imageSubobject_comp_le (F.step w) (F.ι w ≫ p)))
  π w := cokernel.π _
  wMin_sub_one_le := F.wMin_sub_one_le
  step_ι w := Subobject.ofLE_arrow _
  step_π w := cokernel.condition _
  isZero_of_lt w hw := IsZero.of_epi (factorThruImageSubobject (F.ι w ≫ p)) (F.isZero_of_lt w hw)
  isIso_of_ge w hw := by
    have := F.isIso_of_ge w hw; have : Epi (F.ι w ≫ p) := epi_comp _ _
    have : Epi (imageSubobject (F.ι w ≫ p)).arrow :=
      epi_of_epi_fac (imageSubobject_arrow_comp (F.ι w ≫ p))
    exact isIso_of_mono_of_epi _
  shortExact w := ShortComplex.ShortExact.mk'
    ((ShortComplex.mk _ _ (cokernel.condition _)).exact_of_g_is_cokernel (cokernelIsCokernel _))
    inferInstance inferInstance

/-- Lower weight bound of `F.pushforward p` equals `F.wMin`. -/
@[simp, grind =] theorem pushforward_wMin (F : WeightFiltration P) (p : P ⟶ I) [Epi p] :
    (F.pushforward p).wMin = F.wMin := rfl

/-- Upper weight bound of `F.pushforward p` equals `F.wMax`. -/
@[simp, grind =] theorem pushforward_wMax (F : WeightFiltration P) (p : P ⟶ I) [Epi p] :
    (F.pushforward p).wMax = F.wMax := rfl

/-- Weight-`w` piece of `F.pushforward p` is `(imageSubobject (F.ι w ≫ p) : A)`. -/
@[simp, grind =] theorem pushforward_W (F : WeightFiltration P) (p : P ⟶ I) [Epi p] (w : ℤ) :
    (F.pushforward p).W w = (imageSubobject (F.ι w ≫ p) : A) := rfl

/-- Ambient inclusion of `F.pushforward p` in weight `w` is `(imageSubobject (F.ι w ≫ p)).arrow`. -/
@[simp, grind =] theorem pushforward_ι (F : WeightFiltration P) (p : P ⟶ I) [Epi p] (w : ℤ) :
    (F.pushforward p).ι w = (imageSubobject (F.ι w ≫ p)).arrow := rfl

/-- Graded piece of `F.pushforward p` in weight `w` is `cokernel ((F.pushforward p).step w)`. -/
@[simp, grind =] theorem pushforward_gr (F : WeightFiltration P) (p : P ⟶ I) [Epi p] (w : ℤ) :
    (F.pushforward p).gr w = cokernel ((F.pushforward p).step w) := rfl

/-- Graded projection of `F.pushforward p` in weight `w` is
`cokernel.π ((F.pushforward p).step w)`. -/
@[simp, grind =] theorem pushforward_π (F : WeightFiltration P) (p : P ⟶ I) [Epi p] (w : ℤ) :
    (F.pushforward p).π w = cokernel.π ((F.pushforward p).step w) := rfl

/-- Pushing forward a pure weight filtration along an epimorphism `p : P ⟶ I` preserves purity
whenever `Φ` is a weight-orthogonal Serre family. -/
theorem isPure_pushforward {Φ : ℤ → ObjectProperty A} (hΦ : IsWeightOrthogonalSerreFamily Φ)
    {F : WeightFiltration P} (hF : F.IsPure Φ) (p : P ⟶ I) [Epi p] :
    (F.pushforward p).IsPure Φ := by
  intro w; dsimp [pushforward]
  let st : (imageSubobject (F.ι (w - 1) ≫ p) : A) ⟶ (imageSubobject (F.ι w ≫ p) : A) :=
    Subobject.ofLE _ _ (by
      rw [← F.step_ι w, Category.assoc]; exact imageSubobject_comp_le (F.step w) (F.ι w ≫ p))
  change Φ w (cokernel st)
  have hcomm : F.step w ≫ factorThruImageSubobject (F.ι w ≫ p) =
      factorThruImageSubobject (F.ι (w - 1) ≫ p) ≫ st := by
    rw [← cancel_mono (imageSubobject (F.ι w ≫ p)).arrow]; simp [st]
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' (F.πIsCokernel w)
    (factorThruImageSubobject (F.ι w ≫ p) ≫ cokernel.π st)
    (by rw [← Category.assoc, hcomm, Category.assoc, cokernel.condition, comp_zero])
  dsimp at hd; have : Epi (F.π w ≫ d) := hd.symm ▸ epi_comp _ _
  exact @ObjectProperty.prop_of_epi _ _ (Φ w) (hΦ.isClosedUnderQuotients w) _ _ d
    (epi_of_epi (F.π w) d) (hF w)

/-- Relative to a weight-orthogonal Serre family `Φ`, every morphism `f : P ⟶ P'` between objects
carrying pure weight filtrations `F` and `F'` is strictly compatible with `(F, F')`. -/
theorem isStrictlyCompatible_of_isPure {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) {F : WeightFiltration P} {F' : WeightFiltration P'}
    (hF : F.IsPure Φ) (hF' : F'.IsPure Φ) (f : P ⟶ P') : F.IsStrictlyCompatible F' f := by
  rw [isStrictlyCompatible_iff]; intro w
  -- Step 1: Filtration compatibility comes directly from `F.mapHom`.
  refine ⟨⟨F.mapHom F' hΦ.1 hF hF' f w, F.mapHom_ι F' hΦ.1 hF hF' f w⟩, ?_⟩
  -- Step 2: Compare pushforward along `P ↠ im(f)` with pullback along `im(f) ↣ P'`.
  have hpush := isPure_pushforward hΦ hF (factorThruImageSubobject f)
  have hpull := isPure_pullback hΦ hF' (imageSubobject f).arrow
  let e₁ : (imageSubobject (F.ι w ≫ factorThruImageSubobject f) : A) ≅
      Limits.pullback (imageSubobject f).arrow (F'.ι w) :=
    (F.pushforward (factorThruImageSubobject f)).isoW
      (F'.pullback (imageSubobject f).arrow) hΦ.1 hpush hpull w
  have he₁ : e₁.hom ≫ Limits.pullback.fst (imageSubobject f).arrow (F'.ι w) =
      (imageSubobject (F.ι w ≫ factorThruImageSubobject f)).arrow :=
    (F.pushforward (factorThruImageSubobject f)).isoW_hom_ι
      (F'.pullback (imageSubobject f).arrow) hΦ.1 hpush hpull w
  -- Step 3: Identify `imageSubobject (F.ι w ≫ f)` with the image of `F.ι w ≫ p` inside `P'`.
  have : Mono ((imageSubobject (F.ι w ≫ factorThruImageSubobject f)).arrow ≫
      (imageSubobject f).arrow) := mono_comp _ _
  have := strongEpi_of_epi (factorThruImageSubobject (F.ι w ≫ factorThruImageSubobject f))
  have hsub : imageSubobject (F.ι w ≫ f) =
      Subobject.mk ((imageSubobject (F.ι w ≫ factorThruImageSubobject f)).arrow ≫
        (imageSubobject f).arrow) := (Subobject.mk_eq_imageSubobject_of_mono _ _ (by
      rw [← Category.assoc, imageSubobject_arrow_comp, Category.assoc,
        imageSubobject_arrow_comp])).symm
  let e₀ := Subobject.isoOfEq _ _ hsub ≪≫ Subobject.underlyingIso _
  exact ⟨e₀ ≪≫ e₁, by rw [Iso.trans_hom, Category.assoc, reassoc_of% he₁]; simp [e₀]⟩

/-- Subobject-lattice form of strict compatibility: for pure weight filtrations `F` and `F'`
relative to a weight-orthogonal Serre family `Φ`, every `f : P ⟶ P'` and `w : ℤ` satisfy
`imageSubobject (F.ι w ≫ f) = imageSubobject f ⊓ Subobject.mk (F'.ι w)`. -/
theorem imageSubobject_comp_eq_inf_of_isPure {Φ : ℤ → ObjectProperty A}
    (hΦ : IsWeightOrthogonalSerreFamily Φ) {F : WeightFiltration P} {F' : WeightFiltration P'}
    (hF : F.IsPure Φ) (hF' : F'.IsPure Φ) (f : P ⟶ P') (w : ℤ) :
    imageSubobject (F.ι w ≫ f) = imageSubobject f ⊓ Subobject.mk (F'.ι w) :=
  (isStrictlyCompatible_iff_imageSubobject_eq_inf F F' f).1
    (isStrictlyCompatible_of_isPure hΦ hF hF' f) w

end PullbackPushforward

/-! ### Section 4: Concentrated Filtrations and Two-Weight Biproducts -/

section ConcentratedAndTwoStep
variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The `1`-step weight filtration on `P : A` concentrated in weight `w₀ : ℤ` (`0` for `w < w₀`
and `P` for `w ≥ w₀`, with graded piece `P` in weight `w₀` and `0` elsewhere). -/
noncomputable def concentrated (w₀ : ℤ) (P : A) : WeightFiltration P where
  wMin := w₀
  wMax := w₀
  W w := if w < w₀ then 0 else P
  ι w := if h : w < w₀ then 0 else eqToHom (ite_eq_right h)
  step w := if h₁ : w - 1 < w₀ then 0
    else eqToHom (ite_eq_right h₁) ≫ eqToHom (ite_eq_right (by omega : ¬ w < w₀)).symm
  gr w := if w = w₀ then P else 0
  π w := if hw : w = w₀ then
      eqToHom (ite_eq_right (by omega : ¬ w < w₀)) ≫ eqToHom (ite_eq_left hw).symm
    else 0
  wMin_sub_one_le := by omega
  mono_ι w := by
    by_cases h : w < w₀
    · rw [dite_eq_left h]
      exact ⟨fun _ _ _ ↦ (by rw [ite_eq_left h]; exact isZero_zero A : IsZero _).eq_of_tgt _ _⟩
    · rw [dite_eq_right h]; infer_instance
  step_ι w := by
    by_cases h₁ : w - 1 < w₀
    · rw [dite_eq_left h₁, dite_eq_left h₁, zero_comp]
    · rw [dite_eq_right h₁, dite_eq_right (by omega : ¬ w < w₀), dite_eq_right h₁]; simp
  step_π w := by
    by_cases h₁ : w - 1 < w₀
    · rw [dite_eq_left h₁, zero_comp]
    · rw [dite_eq_right (by omega : w ≠ w₀), comp_zero]
  isZero_of_lt w hw := by rw [ite_eq_left hw]; exact isZero_zero A
  isIso_of_ge w hw := by rw [dite_eq_right (by omega : ¬ w < w₀)]; infer_instance
  shortExact w := by
    by_cases hlt : w < w₀
    · exact (ShortComplex.Splitting.ofIsZero _
        (by dsimp only; rw [ite_eq_left (by omega)]; exact isZero_zero A)
        (by dsimp only; rw [ite_eq_left hlt]; exact isZero_zero A)
        (by dsimp only; rw [ite_eq_right (by omega)]; exact isZero_zero A)).shortExact
    · by_cases heq : w = w₀
      · exact (ShortComplex.Splitting.ofIsZeroOfIsIso _
          (by dsimp only; rw [ite_eq_left (by omega)]; exact isZero_zero A)
          (by dsimp only; rw [dite_eq_left heq]; infer_instance)).shortExact
      · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _
          (by dsimp only; rw [dite_eq_right (by omega)]; infer_instance)
          (by dsimp only; rw [ite_eq_right heq]; exact isZero_zero A)).shortExact

/-- Lower weight bound of `concentrated w₀ P` is `w₀`. -/
@[simp, grind =] theorem concentrated_wMin (w₀ : ℤ) (P : A) :
    (concentrated w₀ P).wMin = w₀ := by rfl

/-- Upper weight bound of `concentrated w₀ P` is `w₀`. -/
@[simp, grind =] theorem concentrated_wMax (w₀ : ℤ) (P : A) :
    (concentrated w₀ P).wMax = w₀ := by rfl

/-- For `w < w₀`, the weight-`w` piece of `concentrated w₀ P` is `0`. -/
@[simp, grind =] theorem concentrated_W_of_lt {w₀ w : ℤ} (h : w < w₀) (P : A) :
    (concentrated w₀ P).W w = 0 := by
  dsimp [concentrated]; exact ite_eq_left h

/-- For `w₀ ≤ w`, the weight-`w` piece of `concentrated w₀ P` is `P`. -/
@[simp, grind =] theorem concentrated_W_of_ge {w₀ w : ℤ} (h : w₀ ≤ w) (P : A) :
    (concentrated w₀ P).W w = P := by
  dsimp [concentrated]; exact ite_eq_right (not_lt.mpr h)

/-- In weight `w₀`, the graded piece of `concentrated w₀ P` is `P`. -/
@[simp, grind =] theorem concentrated_gr_self (w₀ : ℤ) (P : A) :
    (concentrated w₀ P).gr w₀ = P := by
  dsimp [concentrated]; exact ite_eq_left rfl

/-- For `w ≠ w₀`, the graded piece of `concentrated w₀ P` is `0`. -/
@[simp, grind =] theorem concentrated_gr_of_ne {w₀ w : ℤ} (h : w ≠ w₀) (P : A) :
    (concentrated w₀ P).gr w = 0 := by
  dsimp [concentrated]; exact ite_eq_right h

/-- If every `Φ w` contains all zero objects and `P` belongs to `Φ w₀`, then `concentrated w₀ P`
is pure relative to `Φ`. -/
theorem isPure_concentrated {Φ : ℤ → ObjectProperty A} (hZero : ∀ w : ℤ, IsZero ≤ Φ w) (w₀ : ℤ)
    {P : A} (hP : Φ w₀ P) : (concentrated w₀ P).IsPure Φ := fun w ↦ by
  by_cases hw : w = w₀ <;> [subst hw; rw [concentrated_gr_of_ne hw]]
  · rwa [concentrated_gr_self]
  · exact hZero w _ (isZero_zero A)

/-- The `2`-step weight filtration on a binary biproduct `X ⊞ Y` at weights `w₁ < w₂` (`0` for
`w < w₁`, `X` for `w₁ ≤ w < w₂`, and `X ⊞ Y` for `w ≥ w₂`, with graded pieces `X` at `w₁`, `Y` at
`w₂`, and `0` elsewhere). -/
noncomputable def twoStep {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) : WeightFiltration (X ⊞ Y) where
  wMin := w₁
  wMax := w₂
  W w := if w < w₁ then 0 else if w < w₂ then X else (X ⊞ Y)
  ι w := if h₁ : w < w₁ then 0
    else if h₂ : w < w₂ then eqToHom ((ite_eq_right h₁).trans (ite_eq_left h₂)) ≫ biprod.inl
    else eqToHom ((ite_eq_right h₁).trans (ite_eq_right h₂))
  step w := if h₁ : w - 1 < w₁ then 0
    else if h₂ : w < w₂ then
      eqToHom ((ite_eq_right h₁).trans (ite_eq_left (by omega : w - 1 < w₂))) ≫
        eqToHom ((ite_eq_right (by omega : ¬ w < w₁)).trans (ite_eq_left h₂)).symm
    else if h₂' : w - 1 < w₂ then
      eqToHom ((ite_eq_right h₁).trans (ite_eq_left h₂')) ≫ biprod.inl ≫
        eqToHom ((ite_eq_right (by omega : ¬ w < w₁)).trans (ite_eq_right h₂)).symm
    else eqToHom ((ite_eq_right h₁).trans (ite_eq_right h₂')) ≫
      eqToHom ((ite_eq_right (by omega : ¬ w < w₁)).trans (ite_eq_right h₂)).symm
  gr w := if w = w₁ then X else if w = w₂ then Y else 0
  π w := if hw₁ : w = w₁ then
      eqToHom ((ite_eq_right (by omega : ¬ w < w₁)).trans (ite_eq_left (by omega : w < w₂))) ≫
        eqToHom (ite_eq_left hw₁).symm
    else if hw₂ : w = w₂ then
      eqToHom ((ite_eq_right (by omega : ¬ w < w₁)).trans (ite_eq_right (by omega : ¬ w < w₂))) ≫
        biprod.snd ≫ eqToHom ((ite_eq_right hw₁).trans (ite_eq_left hw₂)).symm
    else 0
  wMin_sub_one_le := by omega
  mono_ι w := by
    by_cases h₁ : w < w₁
    · rw [dite_eq_left h₁]
      exact ⟨fun _ _ _ ↦ (by rw [ite_eq_left h₁]; exact isZero_zero A : IsZero _).eq_of_tgt _ _⟩
    · rw [dite_eq_right h₁]; by_cases h₂ : w < w₂
      · rw [dite_eq_left h₂]; exact mono_comp _ _
      · rw [dite_eq_right h₂]; infer_instance
  step_ι w := by
    by_cases h₁ : w - 1 < w₁
    · rw [dite_eq_left h₁, dite_eq_left h₁, zero_comp]
    · rw [dite_eq_right h₁, dite_eq_right h₁, dite_eq_right (by omega : ¬ w < w₁)]
      by_cases h₂ : w < w₂
      · rw [dite_eq_left h₂, dite_eq_left h₂, dite_eq_left (by omega : w - 1 < w₂)]; simp
      · rw [dite_eq_right h₂, dite_eq_right h₂]
        by_cases h₂' : w - 1 < w₂ <;> [rw [dite_eq_left h₂', dite_eq_left h₂'];
          rw [dite_eq_right h₂', dite_eq_right h₂']] <;> simp
  step_π w := by
    by_cases h₁ : w - 1 < w₁
    · rw [dite_eq_left h₁, zero_comp]
    · rw [dite_eq_right h₁, dite_eq_right (by omega : w ≠ w₁)]
      by_cases h₂ : w < w₂
      · rw [dite_eq_right (by omega : w ≠ w₂), comp_zero]
      · rw [dite_eq_right h₂]; by_cases hw₂ : w = w₂
        · rw [dite_eq_left hw₂, dite_eq_left (by omega : w - 1 < w₂)]; simp
        · rw [dite_eq_right hw₂, comp_zero]
  isZero_of_lt w hw := by rw [ite_eq_left hw]; exact isZero_zero A
  isIso_of_ge w hw := by
    rw [dite_eq_right (by omega : ¬ w < w₁), dite_eq_right (by omega : ¬ w < w₂)]; infer_instance
  shortExact w := by
    by_cases hlt₁ : w < w₁
    · exact (ShortComplex.Splitting.ofIsZero _
        (by dsimp only; rw [ite_eq_left (by omega)]; exact isZero_zero A)
        (by dsimp only; rw [ite_eq_left hlt₁]; exact isZero_zero A)
        (by dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            exact isZero_zero A)).shortExact
    · by_cases heq₁ : w = w₁
      · exact (ShortComplex.Splitting.ofIsZeroOfIsIso _
          (by dsimp only; rw [ite_eq_left (by omega)]; exact isZero_zero A)
          (by dsimp only; rw [dite_eq_left heq₁]; infer_instance)).shortExact
      · by_cases hlt₂ : w < w₂
        · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _
            (by dsimp only; rw [dite_eq_right (by omega), dite_eq_left hlt₂]; infer_instance)
            (by dsimp only; rw [ite_eq_right heq₁, ite_eq_right (by omega)]
                exact isZero_zero A)).shortExact
        · by_cases heq₂ : w = w₂
          · have h1 : ¬ w - 1 < w₁ := by omega
            have h3 : w - 1 < w₂ := by omega
            refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
              (eqToIso ((ite_eq_right h1).trans (ite_eq_left h3)).symm)
              (eqToIso ((ite_eq_right hlt₁).trans (ite_eq_right hlt₂)).symm)
              (eqToIso ((ite_eq_right heq₁).trans (ite_eq_left heq₂)).symm)
              (by dsimp only; rw [dite_eq_right h1, dite_eq_right hlt₂, dite_eq_left h3]; simp)
              (by dsimp only; rw [dite_eq_right heq₁, dite_eq_left heq₂]; simp))
              (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
          · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _
              (by dsimp only; rw [dite_eq_right (by omega), dite_eq_right hlt₂,
                    dite_eq_right (by omega)]; infer_instance)
              (by dsimp only; rw [ite_eq_right heq₁, ite_eq_right heq₂]
                  exact isZero_zero A)).shortExact

/-- Lower weight bound of `twoStep hlt X Y` is `w₁`. -/
@[simp, grind =] theorem twoStep_wMin {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).wMin = w₁ := by rfl

/-- Upper weight bound of `twoStep hlt X Y` is `w₂`. -/
@[simp, grind =] theorem twoStep_wMax {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).wMax = w₂ := by rfl

/-- For `w < w₁`, the weight-`w` piece of `twoStep hlt X Y` is `0`. -/
@[simp, grind =] theorem twoStep_W_of_lt {w₁ w₂ w : ℤ} (hlt : w₁ < w₂) (h : w < w₁) (X Y : A) :
    (twoStep hlt X Y).W w = 0 := by
  dsimp [twoStep]; exact ite_eq_left h

/-- For `w₁ ≤ w < w₂`, the weight-`w` piece of `twoStep hlt X Y` is `X`. -/
@[simp, grind =] theorem twoStep_W_of_mem {w₁ w₂ w : ℤ} (hlt : w₁ < w₂) (h₁ : w₁ ≤ w)
    (h₂ : w < w₂) (X Y : A) : (twoStep hlt X Y).W w = X := by
  dsimp [twoStep]; exact (ite_eq_right (not_lt.mpr h₁)).trans (ite_eq_left h₂)

/-- For `w₂ ≤ w`, the weight-`w` piece of `twoStep hlt X Y` is `X ⊞ Y`. -/
@[simp, grind =] theorem twoStep_W_of_ge {w₁ w₂ w : ℤ} (hlt : w₁ < w₂) (h : w₂ ≤ w) (X Y : A) :
    (twoStep hlt X Y).W w = (X ⊞ Y) := by
  dsimp [twoStep]
  exact (ite_eq_right (not_lt.mpr (le_of_lt (lt_of_lt_of_le hlt h)))).trans
    (ite_eq_right (not_lt.mpr h))

/-- In weight `w₁`, the graded piece of `twoStep hlt X Y` is `X`. -/
@[simp, grind =] theorem twoStep_gr_left {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).gr w₁ = X := by
  dsimp [twoStep]; exact ite_eq_left rfl

/-- In weight `w₂`, the graded piece of `twoStep hlt X Y` is `Y`. -/
@[simp, grind =] theorem twoStep_gr_right {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).gr w₂ = Y := by
  dsimp [twoStep]; exact (ite_eq_right (ne_of_gt hlt)).trans (ite_eq_left rfl)

/-- Outside weights `w₁` and `w₂`, the graded piece of `twoStep hlt X Y` is `0`. -/
@[simp, grind =] theorem twoStep_gr_of_ne {w₁ w₂ w : ℤ} (hlt : w₁ < w₂) (h₁ : w ≠ w₁)
    (h₂ : w ≠ w₂) (X Y : A) : (twoStep hlt X Y).gr w = 0 := by
  dsimp [twoStep]; exact (ite_eq_right h₁).trans (ite_eq_right h₂)

/-- Canonical isomorphism `(twoStep hlt X Y).gr w₁ ≅ X`. -/
noncomputable def twoStepGrIsoLeft {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).gr w₁ ≅ X := eqToIso (twoStep_gr_left hlt X Y)

/-- Canonical isomorphism `(twoStep hlt X Y).gr w₂ ≅ Y`. -/
noncomputable def twoStepGrIsoRight {w₁ w₂ : ℤ} (hlt : w₁ < w₂) (X Y : A) :
    (twoStep hlt X Y).gr w₂ ≅ Y := eqToIso (twoStep_gr_right hlt X Y)

/-- Outside weights `w₁` and `w₂`, the graded pieces of `twoStep hlt X Y` are zero objects. -/
theorem isZero_twoStep_gr_of_ne {w₁ w₂ w : ℤ} (hlt : w₁ < w₂) (h₁ : w ≠ w₁) (h₂ : w ≠ w₂)
    (X Y : A) : IsZero ((twoStep hlt X Y).gr w) :=
  (twoStep_gr_of_ne hlt h₁ h₂ X Y).symm ▸ isZero_zero A

/-- If every `Φ w` contains all zero objects, `Φ w₁ X`, and `Φ w₂ Y`, then `twoStep hlt X Y` is a
pure weight filtration on `X ⊞ Y`. -/
theorem isPure_twoStep {Φ : ℤ → ObjectProperty A} (hZero : ∀ w : ℤ, IsZero ≤ Φ w) {w₁ w₂ : ℤ}
    (hlt : w₁ < w₂) {X Y : A} (hX : Φ w₁ X) (hY : Φ w₂ Y) : (twoStep hlt X Y).IsPure Φ := fun w ↦ by
  by_cases hw₁ : w = w₁
  · subst hw₁; rwa [twoStep_gr_left]
  · by_cases hw₂ : w = w₂ <;>
      [(subst hw₂; rwa [twoStep_gr_right]);
        exact hZero w _ (isZero_twoStep_gr_of_ne hlt hw₁ hw₂ X Y)]

/-- If `P` is not a zero object and `w₀ < w₁`, the identity morphism `𝟙 P` is not strictly
compatible with `(concentrated w₀ P, concentrated w₁ P)`, showing that strict compatibility fails
without purity. -/
theorem not_isStrictlyCompatible_concentrated_id_of_not_isZero {w₀ w₁ : ℤ} (hlt : w₀ < w₁) {P : A}
    (hP : ¬ IsZero P) : ¬ (concentrated w₀ P).IsStrictlyCompatible (concentrated w₁ P) (𝟙 P) := by
  intro hsc; rw [isStrictlyCompatible_iff] at hsc; obtain ⟨fw, hfw⟩ := (hsc w₀).1
  have hι₀ : (concentrated w₀ P).ι w₀ = eqToHom (concentrated_W_of_ge (le_refl w₀) P) := by
    dsimp [concentrated]; exact dite_eq_right (lt_irrefl w₀)
  have hι₁ : (concentrated w₁ P).ι w₀ = 0 := by
    dsimp [concentrated]; exact dite_eq_left hlt
  rw [hι₀, hι₁, comp_zero, Category.comp_id] at hfw
  have hid : (𝟙 P : P ⟶ P) = 0 := by
    simpa using (eqToHom (concentrated_W_of_ge (le_refl w₀) P).symm ≫= hfw).symm
  exact hP ((IsZero.iff_id_eq_zero P).2 hid)

end ConcentratedAndTwoStep
end WeightFiltration

/-! ### Section 5: Graded Module Witnesses in `Discrete ℤ ⥤ ModuleCat.{u} R` -/

section GradedModules
variable (R : Type u) [Ring R]

/-- The `ℤ`-indexed family of object properties on `Discrete ℤ ⥤ ModuleCat.{u} R` whose weight-`w`
class consists of `ℤ`-graded `R`-modules vanishing in all degrees `k ≠ w`. -/
def pureGradedModFamily : ℤ → ObjectProperty (Discrete ℤ ⥤ ModuleCat.{u} R) :=
  fun w M ↦ ∀ k : ℤ, k ≠ w → IsZero (M.obj ⟨k⟩)

/-- A `ℤ`-graded `R`-module `M` belongs to `pureGradedModFamily R w` iff `M.obj ⟨k⟩` is zero for
every `k ≠ w`. -/
@[grind =] theorem pureGradedModFamily_iff (w : ℤ) (M : Discrete ℤ ⥤ ModuleCat.{u} R) :
    pureGradedModFamily R w M ↔ ∀ k : ℤ, k ≠ w → IsZero (M.obj ⟨k⟩) := Iff.rfl

/-- In `Discrete ℤ ⥤ ModuleCat.{u} R` over any ring `R`, `pureGradedModFamily R` is a
weight-orthogonal Serre family. -/
theorem isWeightOrthogonalSerreFamily_pureGradedModFamily :
    IsWeightOrthogonalSerreFamily (pureGradedModFamily R) := by
  refine ⟨fun w₁ w₂ hlt X Y hX hY f ↦ ?_, fun w ↦ ⟨fun M hM k _ ↦
    ((evaluation (Discrete ℤ) (ModuleCat.{u} R)).obj ⟨k⟩).map_isZero hM,
    ⟨fun f _ hY k hk ↦ IsZero.of_mono (f.app ⟨k⟩) (hY k hk)⟩,
    ⟨fun f _ hX k hk ↦ IsZero.of_epi (f.app ⟨k⟩) (hX k hk)⟩⟩⟩
  apply NatTrans.ext; funext ⟨k⟩; by_cases hk : k = w₁
  · exact (hY k (by omega)).eq_of_tgt _ _
  · exact (hX k hk).eq_of_src _ _

/-- Over a nontrivial ring `R`, the constant top family on `ModuleCat.{u} R` fails upward weight
orthogonality. -/
theorem not_isUpwardWeightOrthogonal_top [Nontrivial R] :
    ¬ IsUpwardWeightOrthogonal (fun _ : ℤ ↦ (⊤ : ObjectProperty (ModuleCat.{u} R))) := fun h ↦
  one_ne_zero (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (h (by omega : (0 : ℤ) < 1) trivial trivial (𝟙 (ModuleCat.of R R)))) 1)

/-- Over a nontrivial ring `R`, the constant top family on `ModuleCat.{u} R` fails to be a
weight-orthogonal Serre family. -/
theorem not_isWeightOrthogonalSerreFamily_top [Nontrivial R] :
    ¬ IsWeightOrthogonalSerreFamily (fun _ : ℤ ↦ (⊤ : ObjectProperty (ModuleCat.{u} R))) :=
  fun h ↦ not_isUpwardWeightOrthogonal_top R h.1

/-- The `ℤ`-graded `R`-module `M[n]` placing `M : ModuleCat.{u} R` in degree `n` and `0` in all
degrees `k ≠ n`. -/
noncomputable def singleGradedMod (n : ℤ) (M : ModuleCat.{u} R) : Discrete ℤ ⥤ ModuleCat.{u} R :=
  Discrete.functor fun k ↦ if k = n then M else 0

/-- Degree-`n` component of `singleGradedMod R n M` is `M`. -/
@[simp, grind =] theorem singleGradedMod_obj_self (n : ℤ) (M : ModuleCat.{u} R) :
    (singleGradedMod R n M).obj ⟨n⟩ = M := by
  dsimp [singleGradedMod]; exact ite_eq_left rfl

/-- For `k ≠ n`, the degree-`k` component of `singleGradedMod R n M` is `0`. -/
@[simp, grind =] theorem singleGradedMod_obj_of_ne {n k : ℤ} (h : k ≠ n) (M : ModuleCat.{u} R) :
    (singleGradedMod R n M).obj ⟨k⟩ = 0 := by
  dsimp [singleGradedMod]; exact ite_eq_right h

/-- Every single-degree graded `R`-module `singleGradedMod R n M` belongs to
`pureGradedModFamily R n`. -/
theorem pureGradedModFamily_singleGradedMod (n : ℤ) (M : ModuleCat.{u} R) :
    pureGradedModFamily R n (singleGradedMod R n M) := fun _ hk ↦
  (singleGradedMod_obj_of_ne R hk M).symm ▸ isZero_zero _

private lemma not_isZero_singleGradedMod_eval_self [Nontrivial R] (n : ℤ) :
    ¬ IsZero ((singleGradedMod R n (ModuleCat.of R R)).obj ⟨n⟩) := by
  rw [singleGradedMod_obj_self, ModuleCat.isZero_of_iff_subsingleton]
  exact not_subsingleton R

/-- Over a nontrivial ring `R`, `singleGradedMod R n (ModuleCat.of R R)` is not a zero object in
`Discrete ℤ ⥤ ModuleCat.{u} R`. -/
theorem not_isZero_singleGradedMod [Nontrivial R] (n : ℤ) :
    ¬ IsZero (singleGradedMod R n (ModuleCat.of R R)) := fun hZ ↦
  not_isZero_singleGradedMod_eval_self R n
    (((evaluation (Discrete ℤ) (ModuleCat.{u} R)).obj ⟨n⟩).map_isZero hZ)

/-- Over a nontrivial ring `R`, the mixed graded module `R[0] ⊞ R[2]` belongs to no single pure
class `pureGradedModFamily R w`. -/
theorem not_pureGradedModFamily_biprod [Nontrivial R] (w : ℤ) : ¬ pureGradedModFamily R w
    (singleGradedMod R 0 (ModuleCat.of R R) ⊞ singleGradedMod R 2 (ModuleCat.of R R)) := by
  let M0 := singleGradedMod R 0 (ModuleCat.of R R)
  let M2 := singleGradedMod R 2 (ModuleCat.of R R)
  intro hw; by_cases hw0 : w = 0
  · subst hw0; exact not_isZero_singleGradedMod_eval_self R 2
      (IsZero.of_mono ((biprod.inr : M2 ⟶ M0 ⊞ M2).app ⟨2⟩) (hw 2 (by omega)))
  · exact not_isZero_singleGradedMod_eval_self R 0
      (IsZero.of_mono ((biprod.inl : M0 ⟶ M0 ⊞ M2).app ⟨0⟩) (hw 0 (Ne.symm hw0)))

/-- The canonical `2`-step weight filtration on `R[0] ⊞ R[2]` in weights `0 < 2`. -/
noncomputable def gradedBiprodFiltration : WeightFiltration
    (singleGradedMod R 0 (ModuleCat.of R R) ⊞ singleGradedMod R 2 (ModuleCat.of R R)) :=
  WeightFiltration.twoStep (by omega : (0 : ℤ) < 2)
    (singleGradedMod R 0 (ModuleCat.of R R)) (singleGradedMod R 2 (ModuleCat.of R R))

/-- The `2`-step weight filtration `gradedBiprodFiltration R` on `R[0] ⊞ R[2]` is pure relative to
`pureGradedModFamily R`. -/
theorem isPure_gradedBiprodFiltration :
    (gradedBiprodFiltration R).IsPure (pureGradedModFamily R) :=
  WeightFiltration.isPure_twoStep
    (isWeightOrthogonalSerreFamily_pureGradedModFamily R).isZero_le (by omega : (0 : ℤ) < 2)
    (pureGradedModFamily_singleGradedMod R 0 _) (pureGradedModFamily_singleGradedMod R 2 _)

/-- Every endomorphism `f` of `R[0] ⊞ R[2]` is strictly compatible with
`gradedBiprodFiltration R`. -/
theorem isStrictlyCompatible_gradedBiprodFiltration
    (f : (singleGradedMod R 0 (ModuleCat.of R R) ⊞ singleGradedMod R 2 (ModuleCat.of R R)) ⟶
      (singleGradedMod R 0 (ModuleCat.of R R) ⊞ singleGradedMod R 2 (ModuleCat.of R R))) :
    (gradedBiprodFiltration R).IsStrictlyCompatible (gradedBiprodFiltration R) f :=
  WeightFiltration.isStrictlyCompatible_of_isPure
    (isWeightOrthogonalSerreFamily_pureGradedModFamily R)
    (isPure_gradedBiprodFiltration R) (isPure_gradedBiprodFiltration R) f

/-- Over a nontrivial ring `R`, placing `R[0]` in concentrated weight `1` yields a valid
`WeightFiltration` that fails `IsPure (pureGradedModFamily R)`. -/
theorem not_isPure_concentrated_singleGradedMod [Nontrivial R] :
    ¬ (WeightFiltration.concentrated 1 (singleGradedMod R 0 (ModuleCat.of R R))).IsPure
      (pureGradedModFamily R) := fun hpure ↦ by
  have h1 := hpure 1; rw [WeightFiltration.concentrated_gr_self] at h1
  exact not_isZero_singleGradedMod_eval_self R 0 (h1 0 (by omega))

/-- Over a nontrivial ring `R`, the identity morphism on `R[0]` is not strictly compatible between
its pure concentrated weight-`0` filtration and its impure concentrated weight-`1` filtration. -/
theorem not_isStrictlyCompatible_concentrated_singleGradedMod [Nontrivial R] :
    ¬ (WeightFiltration.concentrated 0
        (singleGradedMod R 0 (ModuleCat.of R R))).IsStrictlyCompatible
      (WeightFiltration.concentrated 1 (singleGradedMod R 0 (ModuleCat.of R R)))
      (𝟙 (singleGradedMod R 0 (ModuleCat.of R R))) :=
  WeightFiltration.not_isStrictlyCompatible_concentrated_id_of_not_isZero
    (by omega : (0 : ℤ) < 1) (not_isZero_singleGradedMod R 0)

end GradedModules
end CategoryTheory.Abelian
end PaperLib
