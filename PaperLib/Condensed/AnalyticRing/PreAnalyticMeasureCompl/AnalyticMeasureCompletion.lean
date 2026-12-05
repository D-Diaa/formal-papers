module

public import PaperLib.Condensed.Solid.Stability.NullSequence
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection

import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.FinallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.Coherent.Basic
import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Category.Stonean.Limits
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ExtremallyDisconnected

/-!
# Pre-Analytic Rings, Complete Modules, Reflective Localization, and Solid Witnesses

Develops pre-analytic and analytic rings (Clausen–Scholze condensed mathematics) over a commutative
ring `R` under standard Lean axioms.

## Main definitions and results

* `Condensed.AbelianHuberAnalytic.PreAnalyticRingPkg`, `IsAnalyticComplete`, `analyticLift`:
  packages a finite-coproduct-preserving measure functor `Stonean.{u} ⥤ CondensedMod.{u} R` with
  unit `R[-] ⟶ ℳ[-]` and characterizes `P`-complete modules via universal lifting.
* **Categorical closure**: closure under isomorphisms, retracts, zero, limits, products,
  biproducts, kernels, equalizers, pullbacks, and images, plus extensions and cokernels under
  `HasCompleteExtensionLifting`.
* `Condensed.AbelianHuberAnalytic.AnalyticRingPkg` and
  `Condensed.AbelianHuberAnalytic.analyticCompleteModule_reflectiveLocalization`: left-adjoint
  completion `M ↦ M ⊗_R (R, ℳ)` via a two-step Stonean presentation (`Reflective`).
* **Day's Reflection Theorem** (`reflectiveMonoidalClosedOfIhomClosed`, instantiated on
  `LightCondMod.{u} R`): induced monoidal closed structure and `L(X ⊗ Y) ≅ L(L X ⊗ L Y)`.
* **Trivial vs. Solid comparison** (`discreteVsSolidInt_analyticRing_witness`): compares `(R, R)`
  and `(ℤ, ℤ_■)`, verifying solid completeness of `ℤ`, `ℤ_2`, `∏_ℕ ℤ`, `ℤ[S]^■`, agreement on
  `PUnit`, and strict separation via `ℤ[Ultrafilter ℕ]`.
-/

public section

universe u v w v' u'

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open scoped ZeroObject

namespace Condensed.AbelianHuberAnalytic

noncomputable section

section PreAnalyticRing

/-- A pre-analytic ring structure over `R` consists of a finite-coproduct-preserving measure
functor `Stonean.{u} ⥤ CondensedMod.{u} R` with a natural unit `R[S] ⟶ ℳ[S]`. -/
structure PreAnalyticRingPkg (R : Type (u + 1)) [CommRing R] where
  /-- The functor assigning the module of measures `ℳ[S]` to each Stonean space `S`. -/
  measureFunctor : Stonean.{u} ⥤ CondensedMod.{u} R
  /-- Finite coproducts of Stonean spaces are preserved by the measure functor. -/
  preservesFiniteCoproducts : PreservesFiniteCoproducts measureFunctor
  /-- The unit natural transformation `R[S] ⟶ ℳ[S]`. -/
  unit : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R) ⟶ measureFunctor

variable {R : Type (u + 1)} [CommRing R]

scoped instance instPreservesFiniteCoproductsMeasureFunctor (P : PreAnalyticRingPkg R) :
    PreservesFiniteCoproducts P.measureFunctor := P.preservesFiniteCoproducts

/-- A condensed `R`-module `M` is `P`-complete if precomposition with `P.unit.app S` is a bijection
`(P.measureFunctor.obj S ⟶ M) → (R[S] ⟶ M)` for every `S : Stonean.{u}`. -/
def IsAnalyticComplete (P : PreAnalyticRingPkg R) (M : CondensedMod.{u} R) : Prop :=
  ∀ S : Stonean.{u}, Function.Bijective (fun f : P.measureFunctor.obj S ⟶ M ↦ P.unit.app S ≫ f)

/-- `M` is `P`-complete iff `(yoneda.obj M).map (P.unit.app S).op` is an isomorphism for all `S`. -/
theorem isAnalyticComplete_iff_isIso (P : PreAnalyticRingPkg R) (M : CondensedMod.{u} R) :
    IsAnalyticComplete P M ↔ ∀ S : Stonean.{u}, IsIso ((yoneda.obj M).map (P.unit.app S).op) :=
  ⟨fun h S ↦ (isIso_iff_bijective _).mpr (h S), fun h S ↦ (isIso_iff_bijective _).mp (h S)⟩

/-- `M` is `P`-complete iff every morphism `R[S] ⟶ M` extends uniquely along `P.unit.app S`. -/
theorem isAnalyticComplete_iff_existsUnique (P : PreAnalyticRingPkg R) (M : CondensedMod.{u} R) :
    IsAnalyticComplete P M ↔
      ∀ (S : Stonean.{u})
        (g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M),
        ∃! f : P.measureFunctor.obj S ⟶ M, P.unit.app S ≫ f = g := by
  refine ⟨fun h S g ↦ ?_, fun h S ↦ ⟨fun f₁ f₂ heq ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := (h S).2 g; exact ⟨f, hf, fun f' hf' ↦ (h S).1 (hf'.trans hf.symm)⟩
  · obtain ⟨_, _, huniq⟩ := h S (P.unit.app S ≫ f₁)
    exact (huniq f₁ rfl).trans (huniq f₂ heq.symm).symm
  · obtain ⟨f, hf, _⟩ := h S g; exact ⟨f, hf⟩

section AnalyticLiftAPI

variable (P : PreAnalyticRingPkg R) {M : CondensedMod.{u} R} (hM : IsAnalyticComplete P M)
include hM

/-- Unique extension of `g : R[S] ⟶ M` along `P.unit.app S` when `M` is `P`-complete. -/
def analyticLift (S : Stonean.{u})
    (g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M) :
    P.measureFunctor.obj S ⟶ M :=
  ((isAnalyticComplete_iff_existsUnique P M).mp hM S g).choose

@[simp] lemma unit_comp_analyticLift (S : Stonean.{u})
    (g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M) :
    P.unit.app S ≫ analyticLift P hM S g = g :=
  ((isAnalyticComplete_iff_existsUnique P M).mp hM S g).choose_spec.1

lemma analyticLift_unique (S : Stonean.{u}) {f : P.measureFunctor.obj S ⟶ M}
    {g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M}
    (hf : P.unit.app S ≫ f = g) : f = analyticLift P hM S g :=
  ((isAnalyticComplete_iff_existsUnique P M).mp hM S g).choose_spec.2 f hf

@[simp] lemma analyticLift_unit_comp (S : Stonean.{u}) (f : P.measureFunctor.obj S ⟶ M) :
    analyticLift P hM S (P.unit.app S ≫ f) = f := (analyticLift_unique P hM S rfl).symm

/-- Morphisms `ℳ[S] ⟶ M` into a `P`-complete module agree if their unit restrictions agree. -/
lemma analyticExt_of_unit_eq {S : Stonean.{u}} {f₁ f₂ : P.measureFunctor.obj S ⟶ M}
    (h : P.unit.app S ≫ f₁ = P.unit.app S ≫ f₂) : f₁ = f₂ := (hM S).1 h

@[simp] lemma analyticLift_zero (S : Stonean.{u}) : analyticLift P hM S 0 = 0 :=
  (analyticLift_unique P hM S (by simp)).symm

@[simp] lemma analyticLift_add (S : Stonean.{u})
    (g₁ g₂ : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M) :
    analyticLift P hM S (g₁ + g₂) = analyticLift P hM S g₁ + analyticLift P hM S g₂ :=
  (analyticLift_unique P hM S (by
    rw [Preadditive.comp_add, unit_comp_analyticLift, unit_comp_analyticLift])).symm

lemma analyticLift_comp_right {N : CondensedMod.{u} R} (hN : IsAnalyticComplete P N)
    (S : Stonean.{u})
    (g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj S ⟶ M)
    (φ : M ⟶ N) : analyticLift P hN S (g ≫ φ) = analyticLift P hM S g ≫ φ :=
  (analyticLift_unique P hN S (by rw [← Category.assoc, unit_comp_analyticLift])).symm

lemma analyticLift_comp_left {S T : Stonean.{u}} (φ : S ⟶ T)
    (g : (Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R).obj T ⟶ M) :
    analyticLift P hM S
        ((Condensed.free R).map (compHausToCondensed.map (Stonean.toCompHaus.map φ)) ≫ g) =
      P.measureFunctor.map φ ≫ analyticLift P hM T g :=
  (analyticLift_unique P hM S (by
    rw [← Category.assoc]; have hnat := (P.unit.naturality φ).symm
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [hnat, Category.assoc, unit_comp_analyticLift])).symm

/-- The canonical bijection `Hom(ℳ[S], M) ≃ Hom(R[S], M)` for a `P`-complete module `M`. -/
def analyticLiftEquiv (S : Stonean.{u}) :
    (P.measureFunctor.obj S ⟶ M) ≃
      ((Condensed.free R).obj (compHausToCondensed.obj (Stonean.toCompHaus.obj S)) ⟶ M) where
  toFun f := P.unit.app S ≫ f; invFun g := analyticLift P hM S g
  left_inv f := analyticLift_unit_comp P hM S f; right_inv g := unit_comp_analyticLift P hM S g

@[simp] lemma analyticLiftEquiv_apply (S : Stonean.{u}) (f : P.measureFunctor.obj S ⟶ M) :
    analyticLiftEquiv P hM S f = P.unit.app S ≫ f := by rfl

@[simp] lemma analyticLiftEquiv_symm_apply (S : Stonean.{u})
    (g : (Condensed.free R).obj (compHausToCondensed.obj (Stonean.toCompHaus.obj S)) ⟶ M) :
    (analyticLiftEquiv P hM S).symm g = analyticLift P hM S g := by rfl

/-- Additive isomorphism `Hom(ℳ[S], M) ≃+ Hom(R[S], M)` for `P`-complete `M`. -/
def analyticLiftAddEquiv (S : Stonean.{u}) :
    (P.measureFunctor.obj S ⟶ M) ≃+
      ((Condensed.free R).obj (compHausToCondensed.obj (Stonean.toCompHaus.obj S)) ⟶ M) where
  toEquiv := analyticLiftEquiv P hM S
  map_add' _ _ := by
    change P.unit.app S ≫ (_ + _) = P.unit.app S ≫ _ + P.unit.app S ≫ _; rw [Preadditive.comp_add]

@[simp] lemma analyticLiftAddEquiv_apply (S : Stonean.{u}) (f : P.measureFunctor.obj S ⟶ M) :
    analyticLiftAddEquiv P hM S f = P.unit.app S ≫ f := by rfl

@[simp] lemma analyticLiftAddEquiv_symm_apply (S : Stonean.{u})
    (g : (Condensed.free R).obj (compHausToCondensed.obj (Stonean.toCompHaus.obj S)) ⟶ M) :
    (analyticLiftAddEquiv P hM S).symm g = analyticLift P hM S g := by rfl

/-- For a `P`-complete module `M` and `S : Stonean.{u}`, `Hom(ℳ[S], M) ≃ M(S)`. -/
def analyticSectionEquiv (S : Stonean.{u}) :
    (P.measureFunctor.obj S ⟶ M) ≃ M.obj.obj ⟨S.compHaus⟩ :=
  (analyticLiftEquiv P hM S).trans (freeCondensedModAdjunctionHomEquiv R S.compHaus M)

@[simp] lemma analyticSectionEquiv_apply (S : Stonean.{u}) (f : P.measureFunctor.obj S ⟶ M) :
    analyticSectionEquiv P hM S f =
      freeCondensedModAdjunctionHomEquiv R S.compHaus M (P.unit.app S ≫ f) := by rfl

@[simp] lemma analyticSectionEquiv_symm_apply (S : Stonean.{u}) (x : M.obj.obj ⟨S.compHaus⟩) :
    (analyticSectionEquiv P hM S).symm x =
      analyticLift P hM S ((freeCondensedModAdjunctionHomEquiv R S.compHaus M).symm x) := by rfl

lemma analyticSectionEquiv_comp_right {N : CondensedMod.{u} R} (hN : IsAnalyticComplete P N)
    (S : Stonean.{u}) (f : P.measureFunctor.obj S ⟶ M) (φ : M ⟶ N) :
    analyticSectionEquiv P hN S (f ≫ φ) =
      φ.hom.app ⟨S.compHaus⟩ (analyticSectionEquiv P hM S f) := by
  change freeCondensedModAdjunctionHomEquiv R S.compHaus N (P.unit.app S ≫ f ≫ φ) = _
  rw [← Category.assoc]
  exact freeCondensedModAdjunctionHomEquiv_comp_right R S.compHaus (P.unit.app S ≫ f) φ

lemma analyticSectionEquiv_zero (S : Stonean.{u}) : analyticSectionEquiv P hM S 0 = 0 := by
  change freeCondensedModAdjunctionHomEquiv R S.compHaus M (P.unit.app S ≫ 0) = 0
  rw [comp_zero]; exact freeCondensedModAdjunctionHomEquiv_zero R S.compHaus M

lemma analyticSectionEquiv_add (S : Stonean.{u}) (f g : P.measureFunctor.obj S ⟶ M) :
    analyticSectionEquiv P hM S (f + g) =
      analyticSectionEquiv P hM S f + analyticSectionEquiv P hM S g := by
  change freeCondensedModAdjunctionHomEquiv R S.compHaus M (P.unit.app S ≫ (f + g)) = _
  rw [Preadditive.comp_add]; exact freeCondensedModAdjunctionHomEquiv_add R S.compHaus M _ _
end AnalyticLiftAPI

/-- The full subcategory of `P`-complete condensed `R`-modules. -/
abbrev AnalyticCompleteSubcat (P : PreAnalyticRingPkg R) :=
  ObjectProperty.FullSubcategory (IsAnalyticComplete P)

/-- The canonical inclusion of `P`-complete modules into `CondensedMod.{u} R`. -/
abbrev analyticCompleteIncl (P : PreAnalyticRingPkg R) :
    AnalyticCompleteSubcat P ⥤ CondensedMod.{u} R := ObjectProperty.ι (IsAnalyticComplete P)
end PreAnalyticRing

section CategoricalClosure
private abbrev freeSt (R : Type (u + 1)) [CommRing R] : Stonean.{u} ⥤ CondensedMod.{u} R :=
  Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R
variable {R : Type (u + 1)} [CommRing R]

private lemma freeStonean_factors (S : Stonean.{u}) {E X : CondensedMod.{u} R}
    (f : (freeSt R).obj S ⟶ X) (e : E ⟶ X) [Epi e] :
    ∃ g : (freeSt R).obj S ⟶ E, g ≫ e = f :=
  have : Projective ((freeSt R).obj S) := projective_free_stonean R S
  Projective.factors f e

variable (P : PreAnalyticRingPkg R)

/-- `P`-completeness is invariant under isomorphism of condensed `R`-modules. -/
theorem isAnalyticComplete_of_iso {A B : CondensedMod.{u} R} (e : A ≅ B)
    (hA : IsAnalyticComplete P A) : IsAnalyticComplete P B := fun S ↦
  ⟨fun f₁ f₂ hf ↦ by
    have h2 : f₁ ≫ e.inv = f₂ ≫ e.inv :=
      (hA S).1 (by dsimp only at hf ⊢; simp [← Category.assoc, hf])
    simpa [Category.assoc] using congr_arg (· ≫ e.hom) h2,
   fun g ↦ by
    obtain ⟨f, hf⟩ := (hA S).2 (g ≫ e.inv); refine ⟨f ≫ e.hom, ?_⟩
    dsimp only at hf ⊢; rw [← Category.assoc, hf, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- `P`-completeness is preserved and reflected by isomorphisms. -/
theorem isAnalyticComplete_iff_of_iso {A B : CondensedMod.{u} R} (e : A ≅ B) :
    IsAnalyticComplete P A ↔ IsAnalyticComplete P B :=
  ⟨isAnalyticComplete_of_iso P e, isAnalyticComplete_of_iso P e.symm⟩

/-- Retracts of `P`-complete condensed `R`-modules are `P`-complete. -/
theorem isAnalyticComplete_retract {A B : CondensedMod.{u} R} (r : Retract B A)
    (hA : IsAnalyticComplete P A) : IsAnalyticComplete P B := fun S ↦
  ⟨fun f₁ f₂ hf ↦ by
    have h2 : f₁ ≫ r.i = f₂ ≫ r.i := (hA S).1 (by dsimp only at hf ⊢; simp [← Category.assoc, hf])
    simpa [Category.assoc, r.retract] using congr_arg (· ≫ r.r) h2,
   fun g ↦ by
    obtain ⟨f, hf⟩ := (hA S).2 (g ≫ r.i); refine ⟨f ≫ r.r, ?_⟩
    dsimp only at hf ⊢; rw [← Category.assoc, hf, Category.assoc, r.retract, Category.comp_id]⟩

/-- Every zero object in `CondensedMod.{u} R` is `P`-complete. -/
theorem isAnalyticComplete_of_isZero {A : CondensedMod.{u} R} (hA : IsZero A) :
    IsAnalyticComplete P A := fun _ ↦ ⟨fun _ _ _ ↦ hA.eq_of_tgt _ _, fun g ↦ ⟨0, hA.eq_of_tgt _ g⟩⟩

/-- The canonical zero object `0 : CondensedMod.{u} R` is `P`-complete. -/
theorem isAnalyticComplete_zero : IsAnalyticComplete P (0 : CondensedMod.{u} R) :=
  isAnalyticComplete_of_isZero P (Limits.isZero_zero _)

/-- Any limit of `P`-complete condensed `R`-modules is `P`-complete. -/
theorem isAnalyticComplete_of_isLimit {J : Type w} [Category.{v} J]
    {F : J ⥤ CondensedMod.{u} R} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j : J, IsAnalyticComplete P (F.obj j)) : IsAnalyticComplete P c.pt := fun S ↦
  ⟨fun _ _ hf ↦ hc.hom_ext fun j ↦ analyticExt_of_unit_eq P (hF j)
    (by dsimp only at hf; rw [← Category.assoc, ← Category.assoc, hf]),
   fun g ↦ by
    let coneS : Cone F :=
      { pt := P.measureFunctor.obj S
        π := { app := fun j ↦ analyticLift P (hF j) S (g ≫ c.π.app j)
               naturality := fun {j k} φ ↦ by
                 dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; rw [Category.id_comp]
                 apply analyticExt_of_unit_eq P (hF k)
                 rw [← Category.assoc, unit_comp_analyticLift, unit_comp_analyticLift,
                   Category.assoc, c.w φ] } }
    refine ⟨hc.lift coneS, hc.hom_ext fun j ↦ ?_⟩
    dsimp only; rw [Category.assoc, hc.fac coneS j]; exact unit_comp_analyticLift P (hF j) S _⟩

/-- Small limits of diagrams of `P`-complete modules are `P`-complete. -/
theorem isAnalyticComplete_limit {J : Type w} [Category.{v} J] (F : J ⥤ CondensedMod.{u} R)
    [HasLimit F] (hF : ∀ j : J, IsAnalyticComplete P (F.obj j)) : IsAnalyticComplete P (limit F) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit F) hF

/-- Arbitrary products of `P`-complete condensed `R`-modules are `P`-complete. -/
theorem isAnalyticComplete_prod {ι : Type w} (f : ι → CondensedMod.{u} R) [HasProduct f]
    (hf : ∀ i : ι, IsAnalyticComplete P (f i)) : IsAnalyticComplete P (∏ᶜ f) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit (Discrete.functor f)) fun j ↦ hf j.as

/-- Binary products of `P`-complete condensed `R`-modules are `P`-complete. -/
theorem isAnalyticComplete_binProd {A B : CondensedMod.{u} R} (hA : IsAnalyticComplete P A)
    (hB : IsAnalyticComplete P B) : IsAnalyticComplete P (A ⨯ B) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit (pair A B)) fun ⟨p⟩ ↦ by cases p <;> assumption

/-- Binary biproducts of `P`-complete condensed `R`-modules are `P`-complete. -/
theorem isAnalyticComplete_biprod {A B : CondensedMod.{u} R} (hA : IsAnalyticComplete P A)
    (hB : IsAnalyticComplete P B) : IsAnalyticComplete P (A ⊞ B) :=
  isAnalyticComplete_of_iso P (biprod.isoProd A B).symm (isAnalyticComplete_binProd P hA hB)

/-- Kernels of morphisms between `P`-complete condensed `R`-modules are `P`-complete. -/
theorem isAnalyticComplete_kernel {A B : CondensedMod.{u} R} (f : A ⟶ B)
    (hA : IsAnalyticComplete P A)
    (hB : IsAnalyticComplete P B) : IsAnalyticComplete P (kernel f) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit (parallelPair f 0)) fun j ↦ by
    cases j <;> assumption

/-- Equalizers of parallel morphisms between `P`-complete modules are `P`-complete. -/
theorem isAnalyticComplete_equalizer {A B : CondensedMod.{u} R} (f g : A ⟶ B)
    (hA : IsAnalyticComplete P A) (hB : IsAnalyticComplete P B) :
    IsAnalyticComplete P (equalizer f g) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit (parallelPair f g)) fun j ↦ by
    cases j <;> assumption

/-- Pullbacks of `P`-complete modules over a `P`-complete base are `P`-complete. -/
theorem isAnalyticComplete_pullback {A B C : CondensedMod.{u} R} (f : A ⟶ C) (g : B ⟶ C)
    (hA : IsAnalyticComplete P A) (hB : IsAnalyticComplete P B) (hC : IsAnalyticComplete P C) :
    IsAnalyticComplete P (pullback f g) :=
  isAnalyticComplete_of_isLimit P (limit.isLimit (cospan f g)) fun j ↦ by
    cases j with | none => exact hC | some p => cases p <;> assumption

/-- The categorical image `image f` of a morphism between `P`-complete modules is `P`-complete. -/
theorem isAnalyticComplete_image {A B : CondensedMod.{u} R} (f : A ⟶ B)
    (hA : IsAnalyticComplete P A) (hB : IsAnalyticComplete P B) :
    IsAnalyticComplete P (Limits.image f) := fun S ↦
  ⟨fun _ _ hg ↦ (cancel_mono (Limits.image.ι f)).mp (analyticExt_of_unit_eq P hB (by
    dsimp only at hg; rw [← Category.assoc, ← Category.assoc, hg])),
   fun h ↦ by
    obtain ⟨a₀, ha₀⟩ := freeStonean_factors S h (Limits.factorThruImage f)
    refine ⟨analyticLift P hA S a₀ ≫ Limits.factorThruImage f, ?_⟩
    dsimp only; rw [← Category.assoc, unit_comp_analyticLift, ha₀]⟩

/-- Exactness axiom: for every short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁`
`P`-complete, every morphism `ℳ[S] ⟶ X₃` lifts across `X₂ ⟶ X₃`. -/
def HasCompleteExtensionLifting : Prop :=
  ∀ (C : ShortComplex (CondensedMod.{u} R)), C.ShortExact → IsAnalyticComplete P C.X₁ →
    ∀ S : Stonean.{u}, Function.Surjective (fun f : P.measureFunctor.obj S ⟶ C.X₂ ↦ f ≫ C.g)

/-- Under `HasCompleteExtensionLifting P`, `P`-complete modules are closed under extensions. -/
theorem isAnalyticComplete_extension (hLift : HasCompleteExtensionLifting P)
    (C : ShortComplex (CondensedMod.{u} R)) (hC : C.ShortExact)
    (h1 : IsAnalyticComplete P C.X₁) (h3 : IsAnalyticComplete P C.X₃) :
    IsAnalyticComplete P C.X₂ := by
  have := hC.mono_f; have hk := hC.fIsKernel; intro S; refine ⟨fun u₁ u₂ hu ↦ ?_, fun u ↦ ?_⟩
  · dsimp only at hu; rw [← sub_eq_zero]; let u := u₁ - u₂
    have hu0 : P.unit.app S ≫ u = 0 := by dsimp only [u]; rw [Preadditive.comp_sub, hu, sub_self]
    obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' hk u
      (analyticExt_of_unit_eq P h3 (by rw [← Category.assoc, hu0, zero_comp, comp_zero]))
    have hvz : v = 0 := analyticExt_of_unit_eq P h1 (by
      rw [comp_zero]; exact (cancel_mono C.f).mp (by
        rw [Category.assoc]; dsimp only [KernelFork.ι_ofι] at hv; rw [hv, hu0, zero_comp]))
    change u = 0; dsimp only [KernelFork.ι_ofι] at hv; rw [← hv, hvz, zero_comp]
  · obtain ⟨z, hz⟩ := (h3 S).2 (u ≫ C.g); obtain ⟨w₀, hw₀⟩ := hLift C hC h1 S z
    dsimp only at hz hw₀
    obtain ⟨v₀, hv₀⟩ := KernelFork.IsLimit.lift' hk (u - P.unit.app S ≫ w₀)
      (by rw [Preadditive.sub_comp, Category.assoc, hw₀, hz, sub_self])
    refine ⟨w₀ + analyticLift P h1 S v₀ ≫ C.f, ?_⟩
    dsimp only [KernelFork.ι_ofι] at hv₀ ⊢
    rw [Preadditive.comp_add, ← Category.assoc, unit_comp_analyticLift, hv₀, add_sub_cancel]

/-- Under `HasCompleteExtensionLifting P`, if `C.X₁` and `C.X₂` are `P`-complete, so is `C.X₃`. -/
theorem isAnalyticComplete_cokernel_of_shortExact (hLift : HasCompleteExtensionLifting P)
    (C : ShortComplex (CondensedMod.{u} R)) (hC : C.ShortExact)
    (h1 : IsAnalyticComplete P C.X₁) (h2 : IsAnalyticComplete P C.X₂) :
    IsAnalyticComplete P C.X₃ := by
  have := hC.epi_g; have hk := hC.fIsKernel; intro S; refine ⟨fun q₁ q₂ hq ↦ ?_, fun h ↦ ?_⟩
  · dsimp only at hq; rw [← sub_eq_zero]; let q := q₁ - q₂
    have hq0 : P.unit.app S ≫ q = 0 := by dsimp only [q]; rw [Preadditive.comp_sub, hq, sub_self]
    obtain ⟨b, hb⟩ := hLift C hC h1 S q; dsimp only at hb
    obtain ⟨a₀, ha₀⟩ := KernelFork.IsLimit.lift' hk (P.unit.app S ≫ b)
      (by rw [Category.assoc, hb, hq0])
    have hba : b = analyticLift P h1 S a₀ ≫ C.f := by
      rw [← sub_eq_zero]; apply analyticExt_of_unit_eq P h2
      dsimp only [KernelFork.ι_ofι] at ha₀
      rw [comp_zero, Preadditive.comp_sub, ← Category.assoc, unit_comp_analyticLift, ha₀, sub_self]
    change q = 0; rw [← hb, hba, Category.assoc, C.zero, comp_zero]
  · obtain ⟨b₀, hb₀⟩ := freeStonean_factors S h C.g
    refine ⟨analyticLift P h2 S b₀ ≫ C.g, ?_⟩; dsimp only
    rw [← Category.assoc, unit_comp_analyticLift, hb₀]

/-- Under `HasCompleteExtensionLifting P`, cokernels between `P`-complete modules are complete. -/
theorem isAnalyticComplete_cokernel (hLift : HasCompleteExtensionLifting P)
    {A B : CondensedMod.{u} R} (f : A ⟶ B) (hA : IsAnalyticComplete P A)
    (hB : IsAnalyticComplete P B) : IsAnalyticComplete P (cokernel f) := by
  have := strongEpi_of_epi (Abelian.factorThruImage f)
  let e := Limits.image.isoStrongEpiMono (Abelian.factorThruImage f) (Abelian.image.ι f)
    (Abelian.image.fac f)
  let C := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition (cokernel.π f))
  exact isAnalyticComplete_cokernel_of_shortExact P hLift C
    { exact := ShortComplex.exact_of_f_is_kernel C (kernelIsKernel (cokernel.π f))
      mono_f := inferInstance, epi_g := inferInstance }
    (isAnalyticComplete_of_iso P e.symm (isAnalyticComplete_image P f hA hB)) hB
end CategoricalClosure

section AnalyticRingLocalization
/-- An analytic ring over `R`: a pre-analytic ring `(R, ℳ)` whose measure objects `ℳ[S]` are
complete, satisfying extension lifting and closure under `Type (u + 1)` coproducts. -/
structure AnalyticRingPkg (R : Type (u + 1)) [CommRing R] extends PreAnalyticRingPkg R where
  /-- Every measure module `ℳ[S]` is complete. -/
  complete_measure :
    ∀ S : Stonean.{u}, IsAnalyticComplete toPreAnalyticRingPkg (measureFunctor.obj S)
  /-- Short exact sequences with complete kernel lift against `ℳ[S]`. -/
  hasExtensionLifting : HasCompleteExtensionLifting toPreAnalyticRingPkg
  /-- Complete modules are closed under coproducts indexed by `Type (u + 1)`. -/
  hasCompleteCoproducts : ∀ (ι : Type (u + 1)) (F : ι → CondensedMod.{u} R),
    (∀ i, IsAnalyticComplete toPreAnalyticRingPkg (F i)) →
    IsAnalyticComplete toPreAnalyticRingPkg (∐ F)

private abbrev PresIdx {R : Type (u + 1)} [CommRing R] (M : CondensedMod.{u} R) : Type (u + 1) :=
  (S : Stonean.{u}) × M.obj.obj ⟨S.compHaus⟩

section FreePresentation
variable (R : Type (u + 1)) [CommRing R]
private abbrev freeCover (M : CondensedMod.{u} R) : CondensedMod.{u} R :=
  ∐ fun i : PresIdx M ↦ (freeSt R).obj i.1

private abbrev counitCover (M : CondensedMod.{u} R) : freeCover R M ⟶ M :=
  Sigma.desc fun i ↦ (freeCondensedModAdjunctionHomEquiv R i.1.compHaus M).symm i.2

private lemma epi_counitCover (M : CondensedMod.{u} R) : Epi (counitCover R M) := by
  rw [CondensedMod.epi_iff_surjective_on_stonean]; intro S x; let i : PresIdx M := ⟨S, x⟩
  let ιi : (freeSt R).obj S ⟶ freeCover R M := Sigma.ι (fun j : PresIdx M ↦ (freeSt R).obj j.1) i
  let idm : (Condensed.free R).obj S.compHaus.toCondensed ⟶
      (Condensed.free R).obj S.compHaus.toCondensed := 𝟙 _
  let idSec := freeCondensedModAdjunctionHomEquiv R S.compHaus _ idm
  refine ⟨ιi.hom.app ⟨S.compHaus⟩ idSec, ?_⟩
  have h1 : (counitCover R M).hom.app ⟨S.compHaus⟩ (ιi.hom.app ⟨S.compHaus⟩ idSec) =
      (ιi ≫ counitCover R M).hom.app ⟨S.compHaus⟩ idSec := rfl
  have hcomp : ιi ≫ counitCover R M =
      (freeCondensedModAdjunctionHomEquiv R S.compHaus M).symm x := Sigma.ι_comp_desc _ i
  have hr := freeCondensedModAdjunctionHomEquiv_comp_right R S.compHaus idm
    ((freeCondensedModAdjunctionHomEquiv R S.compHaus M).symm x)
  dsimp only [idm] at hr; rw [Category.id_comp, Equiv.apply_symm_apply] at hr
  rw [h1, hcomp]; exact hr.symm

private abbrev presentationRel (M : CondensedMod.{u} R) :
    freeCover R (kernel (counitCover R M)) ⟶ freeCover R M :=
  counitCover R (kernel (counitCover R M)) ≫ kernel.ι (counitCover R M)

private lemma presentationRel_comp_counit (M : CondensedMod.{u} R) :
    presentationRel R M ≫ counitCover R M = 0 := by simp [presentationRel]

private def presentationIsColimit (M : CondensedMod.{u} R) :
    IsColimit (CokernelCofork.ofπ (counitCover R M) (presentationRel_comp_counit R M)) := by
  have := epi_counitCover R M; have := epi_counitCover R (kernel (counitCover R M))
  let C := ShortComplex.mk (kernel.ι (counitCover R M)) (counitCover R M) (kernel.condition _)
  have hcok := (ShortComplex.exact_of_f_is_kernel C (kernelIsKernel _)).gIsCokernel
  let descCone {Z : CondensedMod.{u} R} (s : freeCover R M ⟶ Z)
      (hs : presentationRel R M ≫ s = 0) : CokernelCofork (kernel.ι (counitCover R M)) :=
    CokernelCofork.ofπ s ((cancel_epi (counitCover R _)).mp (by
      have hs' : counitCover R _ ≫ kernel.ι (counitCover R M) ≫ s = 0 := by
        simpa [presentationRel, Category.assoc] using hs
      exact hs'.trans comp_zero.symm))
  refine CokernelCofork.IsColimit.ofπ _ _ (fun s hs ↦ hcok.desc (descCone s hs))
    (fun s hs ↦ hcok.fac (descCone s hs) WalkingParallelPair.one)
    (fun s hs m hm ↦ hcok.hom_ext fun j ↦ by
      cases j with | zero => simp | one =>
        exact hm.trans (hcok.fac (descCone s hs) WalkingParallelPair.one).symm)
end FreePresentation
variable {R : Type (u + 1)} [CommRing R] (A : AnalyticRingPkg R)
private abbrev measureCover (M : CondensedMod.{u} R) : CondensedMod.{u} R :=
  ∐ fun i : PresIdx M ↦ A.measureFunctor.obj i.1

private lemma isAnalyticComplete_measureCover (M : CondensedMod.{u} R) :
    IsAnalyticComplete A.toPreAnalyticRingPkg (measureCover A M) :=
  A.hasCompleteCoproducts (PresIdx M) _ fun i ↦ A.complete_measure i.1

private abbrev unitCover (M : CondensedMod.{u} R) : freeCover R M ⟶ measureCover A M :=
  Sigma.desc fun i ↦ A.unit.app i.1 ≫ Sigma.ι (fun j : PresIdx M ↦ A.measureFunctor.obj j.1) i

private lemma unitCover_ι (M : CondensedMod.{u} R) (i : PresIdx M) :
    Sigma.ι (fun j : PresIdx M ↦ (freeSt R).obj j.1) i ≫ unitCover A M =
      A.unit.app i.1 ≫ Sigma.ι (fun j : PresIdx M ↦ A.measureFunctor.obj j.1) i :=
  Sigma.ι_comp_desc _ i

private abbrev measureRel (M : CondensedMod.{u} R) :
    measureCover A (kernel (counitCover R M)) ⟶ measureCover A M :=
  Sigma.desc fun j ↦ analyticLift A.toPreAnalyticRingPkg (isAnalyticComplete_measureCover A M) j.1
    (Sigma.ι (fun k : PresIdx (kernel (counitCover R M)) ↦ (freeSt R).obj k.1) j ≫
      presentationRel R M ≫ unitCover A M)

private lemma unitCover_comp_measureRel (M : CondensedMod.{u} R) :
    unitCover A (kernel (counitCover R M)) ≫ measureRel A M =
      presentationRel R M ≫ unitCover A M := by
  apply Sigma.hom_ext; intro j; rw [← Category.assoc, unitCover_ι, Category.assoc]
  rw [show Sigma.ι (fun k : PresIdx (kernel (counitCover R M)) ↦ A.measureFunctor.obj k.1) j ≫
    measureRel A M = _ from Sigma.ι_comp_desc _ j]
  exact unit_comp_analyticLift A.toPreAnalyticRingPkg (isAnalyticComplete_measureCover A M) j.1 _

/-- The `A`-analytic completion `M ⊗_R (R, ℳ)` constructed as the cokernel of `ℳ₁(M) ⟶ ℳ₀(M)`. -/
def analyticCompletionObj (M : CondensedMod.{u} R) : CondensedMod.{u} R := cokernel (measureRel A M)

/-- The analytic completion `analyticCompletionObj A M` is always `A`-complete. -/
theorem isAnalyticComplete_analyticCompletionObj (M : CondensedMod.{u} R) :
    IsAnalyticComplete A.toPreAnalyticRingPkg (analyticCompletionObj A M) :=
  isAnalyticComplete_cokernel A.toPreAnalyticRingPkg A.hasExtensionLifting (measureRel A M)
    (isAnalyticComplete_measureCover A _) (isAnalyticComplete_measureCover A M)

/-- The canonical completion unit morphism `M ⟶ analyticCompletionObj A M`. -/
def analyticCompletionUnit (M : CondensedMod.{u} R) : M ⟶ analyticCompletionObj A M :=
  (presentationIsColimit R M).desc
    (CokernelCofork.ofπ (unitCover A M ≫ cokernel.π (measureRel A M)) (by
      rw [← Category.assoc, ← unitCover_comp_measureRel, Category.assoc, cokernel.condition,
        comp_zero]))

private lemma counitCover_comp_analyticCompletionUnit (M : CondensedMod.{u} R) :
    counitCover R M ≫ analyticCompletionUnit A M = unitCover A M ≫ cokernel.π (measureRel A M) :=
  (presentationIsColimit R M).fac _ WalkingParallelPair.one

private def measureDesc (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) (g : M ⟶ N) : measureCover A M ⟶ N :=
  Sigma.desc fun i ↦ analyticLift A.toPreAnalyticRingPkg hN i.1
    (Sigma.ι (fun j : PresIdx M ↦ (freeSt R).obj j.1) i ≫ counitCover R M ≫ g)

private lemma unitCover_comp_measureDesc (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) (g : M ⟶ N) :
    unitCover A M ≫ measureDesc A M hN g = counitCover R M ≫ g := by
  apply Sigma.hom_ext; intro i; rw [← Category.assoc, unitCover_ι, Category.assoc]
  rw [show Sigma.ι (fun k : PresIdx M ↦ A.measureFunctor.obj k.1) i ≫ measureDesc A M hN g = _ from
    Sigma.ι_comp_desc _ i]; exact unit_comp_analyticLift A.toPreAnalyticRingPkg hN i.1 _

/-- Universal extension `analyticCompletionObj A M ⟶ N` induced by `g : M ⟶ N` (`N` complete). -/
def analyticCompletionDesc (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) (g : M ⟶ N) :
    analyticCompletionObj A M ⟶ N :=
  cokernel.desc (measureRel A M) (measureDesc A M hN g) (by
    apply Sigma.hom_ext; intro j; rw [comp_zero]; apply analyticExt_of_unit_eq _ hN
    rw [comp_zero, ← Category.assoc, ← unitCover_ι, Category.assoc,
      ← Category.assoc (unitCover A _), unitCover_comp_measureRel, Category.assoc,
      unitCover_comp_measureDesc, ← Category.assoc (presentationRel R M),
      presentationRel_comp_counit, zero_comp, comp_zero])

@[simp, reassoc]
lemma analyticCompletionUnit_comp_desc (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) (g : M ⟶ N) :
    analyticCompletionUnit A M ≫ analyticCompletionDesc A M hN g = g := by
  have := epi_counitCover R M
  rw [← cancel_epi (counitCover R M), ← Category.assoc, counitCover_comp_analyticCompletionUnit]
  dsimp only [analyticCompletionObj, analyticCompletionDesc]
  rw [Category.assoc, cokernel.π_desc, unitCover_comp_measureDesc]

lemma analyticCompletionExt_of_unit_eq (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) {f₁ f₂ : analyticCompletionObj A M ⟶ N}
    (h : analyticCompletionUnit A M ≫ f₁ = analyticCompletionUnit A M ≫ f₂) : f₁ = f₂ := by
  dsimp only [analyticCompletionObj] at f₁ f₂ h ⊢
  let π := cokernel.π (measureRel A M); have : Epi π := inferInstance
  have h_ι (f : cokernel (measureRel A M) ⟶ N) (i : PresIdx M) :
      A.unit.app i.1 ≫ Sigma.ι (fun j : PresIdx M ↦ A.measureFunctor.obj j.1) i ≫ π ≫ f =
      Sigma.ι (fun j : PresIdx M ↦ (freeSt R).obj j.1) i ≫ counitCover R M ≫
        analyticCompletionUnit A M ≫ f := by
    have hc := counitCover_comp_analyticCompletionUnit A M
    erw [← Category.assoc, ← unitCover_ι, Category.assoc, ← Category.assoc (unitCover A M), ← hc,
      Category.assoc]
  rw [← cancel_epi π]; apply Sigma.hom_ext; intro i; apply analyticExt_of_unit_eq _ hN
  exact (h_ι f₁ i).trans ((congrArg (fun k ↦
    Sigma.ι (fun j : PresIdx M ↦ (freeSt R).obj j.1) i ≫ counitCover R M ≫ k) h).trans
    (h_ι f₂ i).symm)

lemma analyticCompletionDesc_unique (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
    (hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) {f : analyticCompletionObj A M ⟶ N}
    {g : M ⟶ N} (hf : analyticCompletionUnit A M ≫ f = g) :
    f = analyticCompletionDesc A M hN g :=
  analyticCompletionExt_of_unit_eq A M hN (by rw [hf, analyticCompletionUnit_comp_desc])

@[simp] lemma analyticCompletionDesc_unit (M : CondensedMod.{u} R) :
    analyticCompletionDesc A M (isAnalyticComplete_analyticCompletionObj A M)
      (analyticCompletionUnit A M) = 𝟙 _ :=
  (analyticCompletionDesc_unique A M (isAnalyticComplete_analyticCompletionObj A M)
    (Category.comp_id _)).symm

/-- Left-adjoint analytic completion functor `M ↦ M ⊗_R (R, ℳ)` into `A`-complete modules. -/
@[expose] def analyticCompletionFunctor :
    CondensedMod.{u} R ⥤ AnalyticCompleteSubcat A.toPreAnalyticRingPkg where
  obj M := ⟨analyticCompletionObj A M, isAnalyticComplete_analyticCompletionObj A M⟩
  map {M N} f := ObjectProperty.homMk (analyticCompletionDesc A M
    (isAnalyticComplete_analyticCompletionObj A N) (f ≫ analyticCompletionUnit A N))
  map_id M := by apply ObjectProperty.hom_ext; dsimp; rw [Category.id_comp,
    analyticCompletionDesc_unit]
  map_comp {M N P} f g := by
    apply ObjectProperty.hom_ext; dsimp
    apply analyticCompletionExt_of_unit_eq A M (isAnalyticComplete_analyticCompletionObj A P)
    simp only [analyticCompletionUnit_comp_desc, analyticCompletionUnit_comp_desc_assoc,
      Category.assoc]

/-- The reflective localization adjunction `analyticCompletionFunctor A ⊣ analyticCompleteIncl`. -/
def analyticCompletionAdjunction :
    analyticCompletionFunctor A ⊣ analyticCompleteIncl A.toPreAnalyticRingPkg :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N :=
        { toFun f := analyticCompletionUnit A M ≫ f.hom
          invFun g := ObjectProperty.homMk (analyticCompletionDesc A M N.2 g)
          left_inv f := by
            apply ObjectProperty.hom_ext; exact (analyticCompletionDesc_unique A M N.2 rfl).symm
          right_inv g := analyticCompletionUnit_comp_desc A M N.2 g }
      homEquiv_naturality_left_symm {M M' N} f g := by
        apply ObjectProperty.hom_ext
        change analyticCompletionDesc A M N.2 (f ≫ g) =
          analyticCompletionDesc A M (isAnalyticComplete_analyticCompletionObj A M')
            (f ≫ analyticCompletionUnit A M') ≫ analyticCompletionDesc A M' N.2 g
        apply analyticCompletionExt_of_unit_eq A M N.2
        simp only [analyticCompletionUnit_comp_desc, analyticCompletionUnit_comp_desc_assoc,
          Category.assoc]
      homEquiv_naturality_right {M N N'} f g := by
        dsimp [analyticCompletionFunctor, analyticCompleteIncl]
        exact (Category.assoc (analyticCompletionUnit A M) f.hom g.hom).symm }

lemma analyticCompletionAdjunction_unit_app (M : CondensedMod.{u} R) :
    (analyticCompletionAdjunction A).unit.app M = analyticCompletionUnit A M := by
  change analyticCompletionUnit A M ≫ 𝟙 (analyticCompletionObj A M) = analyticCompletionUnit A M
  exact Category.comp_id _

/-- When `M` is already `A`-complete, `analyticCompletionUnit A M` is an isomorphism. -/
theorem isIso_analyticCompletionUnit_of_isAnalyticComplete {M : CondensedMod.{u} R}
    (hM : IsAnalyticComplete A.toPreAnalyticRingPkg M) : IsIso (analyticCompletionUnit A M) :=
  ⟨analyticCompletionDesc A M hM (𝟙 M), analyticCompletionUnit_comp_desc A M hM (𝟙 M),
    analyticCompletionExt_of_unit_eq A M (isAnalyticComplete_analyticCompletionObj A M) (by
      rw [← Category.assoc, analyticCompletionUnit_comp_desc, Category.id_comp, Category.comp_id])⟩

/-- The completion unit `analyticCompletionUnit A M` is an isomorphism iff `M` is `A`-complete. -/
theorem isIso_analyticCompletionUnit_iff_isAnalyticComplete (M : CondensedMod.{u} R) :
    IsIso (analyticCompletionUnit A M) ↔ IsAnalyticComplete A.toPreAnalyticRingPkg M :=
  ⟨fun _ ↦ isAnalyticComplete_of_iso A.toPreAnalyticRingPkg
      (asIso (analyticCompletionUnit A M)).symm (isAnalyticComplete_analyticCompletionObj A M),
   isIso_analyticCompletionUnit_of_isAnalyticComplete A⟩

/-- **Reflective Localization of Complete Modules**: for every analytic ring `A`, the full
subcategory `AnalyticCompleteSubcat A.toPreAnalyticRingPkg` of `A`-complete condensed `R`-modules is
reflective in `CondensedMod.{u} R`, with explicit reflector `analyticCompletionFunctor A`. -/
@[instance_reducible, expose]
def analyticCompleteReflectiveLocalization :
    Reflective (analyticCompleteIncl A.toPreAnalyticRingPkg) where
  L := analyticCompletionFunctor A; adj := analyticCompletionAdjunction A

lemma analyticCompleteReflectiveLocalization_L :
    (analyticCompleteReflectiveLocalization A).L = analyticCompletionFunctor A := rfl

lemma analyticCompleteReflectiveLocalization_adj :
    (analyticCompleteReflectiveLocalization A).adj = analyticCompletionAdjunction A := rfl

/-- Theorem package for reflective localization of `A`-complete condensed `R`-modules. -/
theorem analyticCompleteModule_reflectiveLocalization :
    Nonempty (Reflective (analyticCompleteIncl A.toPreAnalyticRingPkg)) ∧
    (∀ M : CondensedMod.{u} R, IsAnalyticComplete A.toPreAnalyticRingPkg
      (analyticCompletionObj A M)) ∧
    (∀ (M : CondensedMod.{u} R) {N : CondensedMod.{u} R}
      (_hN : IsAnalyticComplete A.toPreAnalyticRingPkg N) (g : M ⟶ N),
      ∃! f : analyticCompletionObj A M ⟶ N, analyticCompletionUnit A M ≫ f = g) ∧
    (∀ M : CondensedMod.{u} R,
      IsIso (analyticCompletionUnit A M) ↔ IsAnalyticComplete A.toPreAnalyticRingPkg M) :=
  ⟨⟨analyticCompleteReflectiveLocalization A⟩, isAnalyticComplete_analyticCompletionObj A,
   fun M _ hN g ↦ ⟨analyticCompletionDesc A M hN g, analyticCompletionUnit_comp_desc A M hN g,
     fun _ hf ↦ analyticCompletionDesc_unique A M hN hf⟩,
   isIso_analyticCompletionUnit_iff_isAnalyticComplete A⟩

end AnalyticRingLocalization

section DayReflection

open MonoidalCategory MonoidalClosed BraidedCategory

section GeneralDayReflection

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  (i : D ⥤ C) [Reflective i]
  (hClosed : ∀ (c : D) (d : C), IsIso ((reflectorAdjunction i).unit.app ((ihom d).obj (i.obj c))))
include hClosed

private lemma reflective_isIso_whiskerLeft_unit (X Y : C) :
    IsIso ((reflector i).map (X ◁ (reflectorAdjunction i).unit.app Y)) := by
  have hR : ∀ d d' : C, IsIso ((reflector i).map ((reflectorAdjunction i).unit.app d ▷ d')) :=
    ((CategoryTheory.Monoidal.Reflective.isIso_tfae (reflectorAdjunction i)).out 1 3 :).mp hClosed
  have hnat := braiding_naturality (𝟙 X) ((reflectorAdjunction i).unit.app Y)
  rw [← Iso.eq_comp_inv, id_tensorHom] at hnat
  rw [hnat, Functor.map_comp, Functor.map_comp, tensorHom_id]; have := hR Y X; infer_instance

/-- The class `W` of morphisms inverted by `reflector i` is monoidal whenever the essential image
of `i : D ⥤ C` is closed under internal Hom `(ihom d).obj (i.obj c)`. -/
theorem reflectiveMorphismPropertyIsMonoidal :
    ((MorphismProperty.isomorphisms D).inverseImage (reflector i)).IsMonoidal where
  whiskerLeft X Y₁ Y₂ g hg := by
    have : IsIso ((reflector i).map g) := hg; change IsIso ((reflector i).map (X ◁ g))
    have hnat : X ◁ (reflectorAdjunction i).unit.app Y₁ ≫ X ◁ i.map ((reflector i).map g) =
        X ◁ g ≫ X ◁ (reflectorAdjunction i).unit.app Y₂ := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      congr 1; exact ((reflectorAdjunction i).unit.naturality g).symm
    have := reflective_isIso_whiskerLeft_unit i hClosed X Y₁
    have := reflective_isIso_whiskerLeft_unit i hClosed X Y₂
    have : IsIso ((reflector i).map (X ◁ g) ≫
        (reflector i).map (X ◁ (reflectorAdjunction i).unit.app Y₂)) := by
      rw [← Functor.map_comp, ← hnat, Functor.map_comp]; infer_instance
    exact IsIso.of_isIso_comp_right _ ((reflector i).map (X ◁ (reflectorAdjunction i).unit.app Y₂))
  whiskerRight {X₁ X₂} f hf Y := by
    have : IsIso ((reflector i).map f) := hf; change IsIso ((reflector i).map (f ▷ Y))
    have hR : ∀ d d' : C, IsIso ((reflector i).map ((reflectorAdjunction i).unit.app d ▷ d')) :=
      ((CategoryTheory.Monoidal.Reflective.isIso_tfae (reflectorAdjunction i)).out 1 3 :).mp hClosed
    have hnat : (reflectorAdjunction i).unit.app X₁ ▷ Y ≫ i.map ((reflector i).map f) ▷ Y =
        f ▷ Y ≫ (reflectorAdjunction i).unit.app X₂ ▷ Y := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
      congr 1; exact ((reflectorAdjunction i).unit.naturality f).symm
    have := hR X₁ Y; have := hR X₂ Y
    have : IsIso ((reflector i).map (f ▷ Y) ≫
        (reflector i).map ((reflectorAdjunction i).unit.app X₂ ▷ Y)) := by
      rw [← Functor.map_comp, ← hnat, Functor.map_comp]; infer_instance
    exact IsIso.of_isIso_comp_right _
      ((reflector i).map ((reflectorAdjunction i).unit.app X₂ ▷ Y))

/-- Localized monoidal structure on a reflective subcategory `D` closed under internal Hom. -/
@[instance_reducible] def reflectiveInducedMonoidal : MonoidalCategory D :=
  let := reflectiveMorphismPropertyIsMonoidal i hClosed
  let := (reflectorAdjunction i).isLocalization
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (reflector i)
    ((MorphismProperty.isomorphisms D).inverseImage (reflector i)) (Iso.refl _)))

/-- The induced symmetric structure on `D` from `reflectiveInducedMonoidal`. -/
@[instance_reducible] def reflectiveInducedSymmetric :
    let := reflectiveInducedMonoidal i hClosed; SymmetricCategory D :=
  let := reflectiveMorphismPropertyIsMonoidal i hClosed
  let := (reflectorAdjunction i).isLocalization
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (reflector i)
    ((MorphismProperty.isomorphisms D).inverseImage (reflector i)) (Iso.refl _)))

/-- With the localized monoidal structure on `D`, `reflector i` is strong monoidal. -/
@[instance_reducible] def reflectiveInducedMonoidalFunctor :
    let := reflectiveInducedMonoidal i hClosed; (reflector i).Monoidal :=
  let := reflectiveMorphismPropertyIsMonoidal i hClosed
  let := (reflectorAdjunction i).isLocalization
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory (reflector i)
    ((MorphismProperty.isomorphisms D).inverseImage (reflector i)) (Iso.refl _)).Monoidal)

/-- **Day's Reflection Theorem**: for a symmetric monoidal closed category `C` and reflective
subcategory `i : D ⥤ C` closed under `(ihom d).obj (i.obj c)`, `D` is `MonoidalClosed`. -/
@[instance_reducible] def reflectiveMonoidalClosedOfIhomClosed :
    let := reflectiveInducedMonoidal i hClosed; MonoidalClosed D :=
  let := reflectiveInducedMonoidal i hClosed; let := reflectiveInducedMonoidalFunctor i hClosed
  CategoryTheory.Monoidal.Reflective.monoidalClosed (reflectorAdjunction i)

/-- Under Day's internal-Hom closure condition, `L(X ⊗ Y) ≅ L(L X ⊗ L Y)`. -/
def reflectiveCompletionTensorUnitIso (X Y : C) :
    (reflector i).obj (X ⊗ Y) ≅
      (reflector i).obj (i.obj ((reflector i).obj X) ⊗ i.obj ((reflector i).obj Y)) :=
  have hIso : ∀ d d' : C, IsIso ((reflector i).map
      ((reflectorAdjunction i).unit.app d ⊗ₘ (reflectorAdjunction i).unit.app d')) := by
    intro d d'; revert d d'
    rw [← ((CategoryTheory.Monoidal.Reflective.isIso_tfae (reflectorAdjunction i)).out 1 4 :)]
    exact hClosed
  have := hIso X Y
  asIso ((reflector i).map
    ((reflectorAdjunction i).unit.app X ⊗ₘ (reflectorAdjunction i).unit.app Y))

end GeneralDayReflection

section LightCondModDayReflection
variable {R : Type u} [CommRing R] {D : Type u'} [Category.{v'} D] (i : D ⥤ LightCondMod.{u} R)
  [Reflective i] (hClosed : ∀ (c : D) (d : LightCondMod.{u} R),
    IsIso ((reflectorAdjunction i).unit.app ((ihom d).obj (i.obj c))))
include hClosed

/-- Specialization of Day's Reflection Theorem to `LightCondMod.{u} R`. -/
@[instance_reducible] def lightCondModReflectiveMonoidalClosed :
    let := reflectiveInducedMonoidal i hClosed; MonoidalClosed D :=
  reflectiveMonoidalClosedOfIhomClosed i hClosed

/-- On `LightCondMod.{u} R`, internal-Hom closure yields `L(X ⊗ Y) ≅ L(i(L X) ⊗ i(L Y))`. -/
def lightCondModCompletionTensorIso (X Y : LightCondMod.{u} R) :
    (reflector i).obj (X ⊗ Y) ≅
      (reflector i).obj (i.obj ((reflector i).obj X) ⊗ i.obj ((reflector i).obj Y)) :=
  reflectiveCompletionTensorUnitIso i hClosed X Y
end LightCondModDayReflection

section LightCondModTopWitness
variable (R : Type u) [CommRing R]

/-- The full subcategory `(⊤ : ObjectProperty (LightCondMod.{u} R)).ι` is reflective. -/
@[instance_reducible] def lightCondModTopReflective :
    Reflective (⊤ : ObjectProperty (LightCondMod.{u} R)).ι where
  L := (⊤ : ObjectProperty (LightCondMod.{u} R)).lift (𝟭 _) (fun _ ↦ trivial)
  adj := Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.hom, invFun g := ObjectProperty.homMk g, left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl, homEquiv_naturality_right _ _ := rfl }

/-- Non-vacuity instantiation of `lightCondModReflectiveMonoidalClosed` on
`(⊤ : ObjectProperty (LightCondMod.{u} R)).ι`. -/
@[instance_reducible] def lightCondModTopMonoidalClosedWitness :
    let := lightCondModTopReflective R
    let hC : ∀ (c : (⊤ : ObjectProperty (LightCondMod.{u} R)).FullSubcategory)
        (d : LightCondMod.{u} R),
        IsIso ((reflectorAdjunction (⊤ : ObjectProperty (LightCondMod.{u} R)).ι).unit.app
          ((ihom d).obj ((⊤ : ObjectProperty (LightCondMod.{u} R)).ι.obj c))) :=
      fun c d ↦ inferInstanceAs
        (IsIso (𝟙 ((ihom d).obj ((⊤ : ObjectProperty (LightCondMod.{u} R)).ι.obj c))))
    let := reflectiveInducedMonoidal (⊤ : ObjectProperty (LightCondMod.{u} R)).ι hC
    MonoidalClosed (⊤ : ObjectProperty (LightCondMod.{u} R)).FullSubcategory :=
  let := lightCondModTopReflective R
  lightCondModReflectiveMonoidalClosed (⊤ : ObjectProperty (LightCondMod.{u} R)).ι fun c d ↦
    inferInstanceAs (IsIso (𝟙 ((ihom d).obj ((⊤ : ObjectProperty (LightCondMod.{u} R)).ι.obj c))))

end LightCondModTopWitness
end DayReflection

section TrivialVsSolid

section TrivialAnalyticRing

variable (R : Type (u + 1)) [CommRing R]

private lemma presFiniteCoproducts_freeStonean : PreservesFiniteCoproducts (freeSt R) :=
  have : PreservesColimitsOfSize.{0, 0} (Condensed.free R) :=
    (Condensed.freeForgetAdjunction R).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteCoproducts (Condensed.free R) := inferInstance; inferInstance

/-- The trivial pre-analytic ring `(R, R)` whose measure functor is `S ↦ R[S]` with unit `𝟙`. -/
def trivialPreAnalyticRing : PreAnalyticRingPkg R where
  measureFunctor := Stonean.toCompHaus ⋙ compHausToCondensed ⋙ Condensed.free R
  preservesFiniteCoproducts := presFiniteCoproducts_freeStonean R; unit := 𝟙 _

/-- Every condensed `R`-module is complete for the trivial pre-analytic ring `(R, R)`. -/
theorem isAnalyticComplete_trivial (M : CondensedMod.{u} R) :
    IsAnalyticComplete (trivialPreAnalyticRing R) M := fun S ↦
  ⟨fun f₁ f₂ h ↦ by
    have h' : 𝟙 ((freeSt R).obj S) ≫ f₁ = 𝟙 _ ≫ f₂ := h
    exact (Category.id_comp f₁).symm.trans (h'.trans (Category.id_comp f₂)),
   fun g ↦ ⟨g, by change 𝟙 _ ≫ g = g; exact Category.id_comp g⟩⟩

/-- The trivial analytic ring `(R, R)` on `CondensedMod.{u} R`. -/
def trivialAnalyticRing : AnalyticRingPkg R where
  toPreAnalyticRingPkg := trivialPreAnalyticRing R
  complete_measure _ := isAnalyticComplete_trivial R _
  hasExtensionLifting C hC _ S f := by have := hC.epi_g; exact freeStonean_factors S f C.g
  hasCompleteCoproducts _ F _ := isAnalyticComplete_trivial R (∐ F)
end TrivialAnalyticRing

section SolidPreAnalyticRing
variable (R : Type (u + 1)) [CommRing R]

private lemma presFiniteCoproducts_profiniteSolidStonean :
    PreservesFiniteCoproducts (Stonean.toProfinite ⋙ Condensed.profiniteSolid R) := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let Free : Stonean.{u} ⥤ CondensedMod.{u} R := Stonean.toProfinite ⋙ Condensed.profiniteFree R
  have : PreservesFiniteCoproducts Free := presFiniteCoproducts_freeStonean R
  have hcFree := isColimitOfPreserves Free hc
  let η (S : Stonean.{u}) := (Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S)
  have hnat_η {X Y : Stonean.{u}} (φ : X ⟶ Y) :
      Free.map φ ≫ η Y = η X ≫ (Condensed.profiniteSolid R).map (Stonean.toProfinite.map φ) :=
    (Condensed.profiniteSolidification R).naturality (Stonean.toProfinite.map φ)
  have hSolid (S : Stonean.{u}) := isSolid_profiniteSolid R (Stonean.toProfinite.obj S)
  let gCocone (j : Discrete (Fin n)) : Cocone (K ⋙ Free) :=
    ⟨_, { app := fun k ↦ if h : k = j then eqToHom (by subst h; rfl) ≫ η (K.obj j) else 0,
          naturality := fun {k₁ k₂} φ ↦ by cases Discrete.ext (Discrete.eq_of_hom φ); simp }⟩
  let p (j : Discrete (Fin n)) :=
    solidLift _ (Stonean.toProfinite.obj c.pt) (hcFree.desc (gCocone j))
  have hp_inj (j k : Discrete (Fin n)) :
      (Condensed.profiniteSolid R).map (Stonean.toProfinite.map (c.ι.app j)) ≫ p k =
        if h : j = k then eqToHom (by subst h; rfl) else 0 := by
    have := hSolid (K.obj k); apply solidExt_of_solidification_eq
    change η (K.obj j) ≫ _ = _; rw [← Category.assoc, ← hnat_η, Category.assoc]
    change Free.map (c.ι.app j) ≫
      ((Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) ≫ p k) = _
    rw [solidification_comp_solidLift]
    have hfac := hcFree.fac (gCocone k) j; dsimp only [Functor.mapCocone_ι_app] at hfac
    rw [hfac]; dsimp only [gCocone]; by_cases hjk : j = k <;> simp [hjk, η]
  have hp_id : ∑ j : Discrete (Fin n),
      p j ≫ (Stonean.toProfinite ⋙ Condensed.profiniteSolid R).map (c.ι.app j) =
      𝟙 ((Condensed.profiniteSolid R).obj (Stonean.toProfinite.obj c.pt)) := by
    have : CondensedMod.IsSolid R ((Stonean.toProfinite ⋙ Condensed.profiniteSolid R).obj c.pt) :=
      hSolid c.pt
    apply solidExt_of_solidification_eq; rw [Preadditive.comp_sum, Category.comp_id]
    apply hcFree.hom_ext; intro k; rw [Preadditive.comp_sum]
    have hterm (j : Discrete (Fin n)) : (Free.mapCocone c).ι.app k ≫
        ((profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) ≫ p j ≫
          (Stonean.toProfinite ⋙ Condensed.profiniteSolid R).map (c.ι.app j)) =
        if j = k then (Free.mapCocone c).ι.app k ≫
          (profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) else 0 := by
      have h1 : (Free.mapCocone c).ι.app k ≫
          (profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) =
          η (K.obj k) ≫ (Condensed.profiniteSolid R).map (Stonean.toProfinite.map (c.ι.app k)) :=
        hnat_η (c.ι.app k)
      have h2 : (Free.mapCocone c).ι.app k ≫
          ((profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) ≫ p j ≫
            (Stonean.toProfinite ⋙ Condensed.profiniteSolid R).map (c.ι.app j)) =
          η (K.obj k) ≫ ((Condensed.profiniteSolid R).map (Stonean.toProfinite.map (c.ι.app k)) ≫
            p j) ≫ (Condensed.profiniteSolid R).map (Stonean.toProfinite.map (c.ι.app j)) := by
        rw [← Category.assoc, h1, Category.assoc, Category.assoc]; rfl
      rw [h2, hp_inj k j]; by_cases hkj : k = j
      · subst hkj; rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp, ← h1]; simp
      · simp [hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
  exact
    { desc := fun s ↦ ∑ j : Discrete (Fin n), p j ≫ s.ι.app j
      fac := fun s k ↦ by
        dsimp only [Functor.mapCocone_ι_app]; rw [Preadditive.comp_sum]
        have hterm (j : Discrete (Fin n)) : (Stonean.toProfinite ⋙ Condensed.profiniteSolid R).map
            (c.ι.app k) ≫ p j ≫ s.ι.app j = if j = k then s.ι.app k else 0 := by
          rw [← Category.assoc]
          change ((Condensed.profiniteSolid R).map (Stonean.toProfinite.map (c.ι.app k)) ≫ p j) ≫
            s.ι.app j = _
          rw [hp_inj k j]; by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, Ne.symm hkj]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
      uniq := fun s m hm ↦ by
        dsimp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, Functor.comp_obj] at hm ⊢
        refine (Category.id_comp m).symm.trans ?_
        change (𝟙 ((Condensed.profiniteSolid R).obj (Stonean.toProfinite.obj c.pt))) ≫ m = _
        rw [← hp_id, Preadditive.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Category.assoc, hm j] }

/-- The solid pre-analytic ring `(R, R[-]^■)` on `CondensedMod.{u} R`. -/
def solidPreAnalyticRing : PreAnalyticRingPkg R where
  measureFunctor := Stonean.toProfinite ⋙ Condensed.profiniteSolid R
  preservesFiniteCoproducts := presFiniteCoproducts_profiniteSolidStonean R
  unit := { app := fun S ↦ (Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S)
            naturality := fun {_ _} f ↦
              (Condensed.profiniteSolidification R).naturality (Stonean.toProfinite.map f) }

/-- The solid pre-analytic ring `(ℤ, ℤ_■)` on `CondensedAb.{u}`. -/
abbrev solidIntPreAnalyticRing : PreAnalyticRingPkg (ULift.{u + 1} ℤ) :=
  solidPreAnalyticRing (ULift.{u + 1} ℤ)

/-- Every solid condensed `R`-module is `solidPreAnalyticRing R`-complete. -/
theorem isAnalyticComplete_solid_of_isSolid {M : CondensedMod.{u} R} (hM : CondensedMod.IsSolid R M)
    :
    IsAnalyticComplete (solidPreAnalyticRing R) M := fun S ↦
  (isSolid_iff_bijective M).mp hM (Stonean.toProfinite.obj S)

/-- Discrete condensed `ℤ` is `solidIntPreAnalyticRing`-complete. -/
theorem isAnalyticComplete_solidInt_discreteInt :
    IsAnalyticComplete solidIntPreAnalyticRing.{u} discreteInt.{u} :=
  isAnalyticComplete_solid_of_isSolid (ULift.{u + 1} ℤ) isSolid_discreteInt

/-- The condensed `p`-adic integers `ℤ_p` are `solidIntPreAnalyticRing`-complete. -/
theorem isAnalyticComplete_solidInt_pAdicCondensedInt (p : ℕ) :
    IsAnalyticComplete solidIntPreAnalyticRing.{u} (pAdicCondensedInt.{u} p) :=
  isAnalyticComplete_solid_of_isSolid (ULift.{u + 1} ℤ) (isSolid_pAdicCondensedInt p)

/-- The countable product `∏_ℕ ℤ` is `solidIntPreAnalyticRing`-complete. -/
theorem isAnalyticComplete_solidInt_prodNatDiscreteInt :
    IsAnalyticComplete solidIntPreAnalyticRing.{u} prodNatDiscreteInt.{u} :=
  isAnalyticComplete_solid_of_isSolid (ULift.{u + 1} ℤ) isSolid_prodNatDiscreteInt

/-- Every solidified free module `R[S]^■` is `solidPreAnalyticRing R`-complete. -/
theorem isAnalyticComplete_solid_profiniteSolid (S : Stonean.{u}) :
    IsAnalyticComplete (solidPreAnalyticRing R) ((solidPreAnalyticRing R).measureFunctor.obj S) :=
  isAnalyticComplete_solid_of_isSolid R (isSolid_profiniteSolid R (Stonean.toProfinite.obj S))

/-- On any finite set `S : FintypeCat.{u}`, solidification is an isomorphism. -/
theorem isIso_solidification_fintype (S : FintypeCat.{u}) :
    IsIso ((Condensed.profiniteSolidification R).app (FintypeCat.toProfinite.obj S)) := by
  let X := FintypeCat.toProfinite.obj S; have := isSolid_profiniteSolid R X
  have hfac : (Condensed.profiniteSolidification R).app X ≫
      (Condensed.profiniteSolidCounit R).app S = 𝟙 ((finFree R).obj S) :=
    Functor.liftOfIsRightKanExtension_fac_app _ _ _ _ S
  refine ⟨⟨(Condensed.profiniteSolidCounit R).app S, hfac, ?_⟩⟩
  apply solidExt_of_solidification_eq; rw [← Category.assoc, hfac]
  dsimp only [finFree, profiniteFree]; exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Agreement on finite sets: the solid pre-analytic unit is an iso on `Stonean.of PUnit`. -/
theorem isIso_solidUnit_pUnit :
    IsIso (solidIntPreAnalyticRing.{u}.unit.app (Stonean.of PUnit.{u + 1})) := by
  let e : Stonean.toProfinite.obj (Stonean.of PUnit.{u + 1}) ≅
      FintypeCat.toProfinite.obj (FintypeCat.of PUnit.{u + 1}) :=
    CompHausLike.isoOfBijective (CompHausLike.ofHom _ ⟨fun x ↦ x, continuous_of_discreteTopology⟩)
      Function.bijective_id
  have hnat := (Condensed.profiniteSolidification (ULift.{u + 1} ℤ)).naturality e.hom
  have := isIso_solidification_fintype (ULift.{u + 1} ℤ) (FintypeCat.of PUnit.{u + 1})
  have : IsIso ((Condensed.profiniteSolidification (ULift.{u + 1} ℤ)).app
      (Stonean.toProfinite.obj (Stonean.of PUnit.{u + 1})) ≫
      (Condensed.profiniteSolid (ULift.{u + 1} ℤ)).map e.hom) := by rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_right ((Condensed.profiniteSolidification (ULift.{u + 1} ℤ)).app _)
    ((Condensed.profiniteSolid (ULift.{u + 1} ℤ)).map e.hom)
end SolidPreAnalyticRing

section StrictSeparation

private lemma ultrafilter_extremallyDisconnected (α : Type*) :
    ExtremallyDisconnected (Ultrafilter α) where
  open_closure U hU := by
    let s : Set α := { a : α | pure a ∈ U }
    have h1 : U ⊆ { u : Ultrafilter α | s ∈ u } := fun u hu ↦ by
      obtain ⟨_, ⟨t, rfl⟩, htu, htU⟩ := ultrafilterBasis_is_basis.isOpen_iff.mp hU u hu
      exact Filter.mem_of_superset htu fun a ha ↦ htU (Filter.mem_pure.mpr ha)
    have h2 : { u : Ultrafilter α | s ∈ u } ⊆ closure U := fun u hsu ↦ by
      rw [mem_closure_iff]; intro W hW huW
      obtain ⟨_, ⟨t, rfl⟩, htu, htW⟩ := ultrafilterBasis_is_basis.isOpen_iff.mp hW u huW
      obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (Filter.inter_mem hsu htu)
      exact ⟨pure a, htW (Filter.mem_pure.mpr ha.2), ha.1⟩
    rw [Set.Subset.antisymm (closure_minimal h1 (ultrafilter_isClosed_basic s)) h2]
    exact ultrafilter_isOpen_basic s

private abbrev ptCompHaus0 : CompHaus.{0} := CompHaus.of PUnit.{1}

private abbrev ptFiberFunctor : CompHaus.{0} ⥤ Type 0 := coyoneda.obj (op ptCompHaus0)

private def ptElementsInitial : IsInitial (ptFiberFunctor.elementsMk ptCompHaus0 (𝟙 ptCompHaus0)) :=
  IsInitial.ofUniqueHom (fun Y ↦ ⟨Y.2, Category.id_comp Y.2⟩)
    fun _ f ↦ Functor.Elements.Hom.ext ((Category.id_comp f.hom).symm.trans f.map_val)

private lemma ptFiber_jointly_surjective {X : CompHaus.{0}} (R : Sieve X)
    (hR : R ∈ coherentTopology CompHaus.{0} X) (x : ptFiberFunctor.obj X) :
    ∃ (Y : CompHaus.{0}) (f : Y ⟶ X) (_ : R f) (y : ptFiberFunctor.obj Y),
      ptFiberFunctor.map f y = x := by
  change Coverage.Saturate (coherentCoverage CompHaus.{0}) X R at hR; induction hR with
  | of X S hS =>
    obtain ⟨α, _, Y, π, rfl, hfam⟩ := hS; let x' : ptCompHaus0 ⟶ X := x
    obtain ⟨a, y₀, hy₀⟩ :=
      ((CompHaus.effectiveEpiFamily_tfae Y π).out 1 3 :).mp hfam (x' PUnit.unit)
    refine ⟨Y a, π a, ⟨Y a, 𝟙 (Y a), π a, Presieve.ofArrows.mk a, Category.id_comp _⟩,
      CompHausLike.ofHom _ ⟨fun _ ↦ y₀, continuous_const⟩, ?_⟩
    change (CompHausLike.ofHom _ ⟨fun _ ↦ y₀, continuous_const⟩ : ptCompHaus0 ⟶ Y a) ≫ π a = x'
    ext ⟨⟩; exact hy₀
  | top X => exact ⟨X, 𝟙 X, trivial, x, Category.comp_id x⟩
  | transitive X R₁ R₂ _ h₂ ih₁ ih₂ =>
    obtain ⟨Y₁, f₁, hf₁, y₁, hy₁⟩ := ih₁ x; obtain ⟨Y₂, f₂, hf₂, y₂, hy₂⟩ := ih₂ hf₁ y₁
    refine ⟨Y₂, f₂ ≫ f₁, hf₂, y₂, ?_⟩
    change (y₂ : ptCompHaus0 ⟶ Y₂) ≫ f₂ ≫ f₁ = x
    rw [← Category.assoc, show (y₂ : ptCompHaus0 ⟶ Y₂) ≫ f₂ = y₁ from hy₂]; exact hy₁

private abbrev ptSitePoint : GrothendieckTopology.Point.{0} (coherentTopology CompHaus.{0}) where
  fiber := ptFiberFunctor
  isCofiltered := IsCofiltered.of_isInitial ptFiberFunctor.Elements ptElementsInitial
  initiallySmall := have := ptElementsInitial.hasInitial; inferInstance
  jointly_surjective := ptFiber_jointly_surjective

private lemma presheafFiber_toPresheafFiber_isIso
    {A : Type 2} [Category.{1} A] [HasColimitsOfSize.{0, 0} A] (P : CompHaus.{0}ᵒᵖ ⥤ A) :
    IsIso (ptSitePoint.toPresheafFiber ptCompHaus0 (𝟙 ptCompHaus0) P) := by
  let φ (X : CompHaus.{0}) (x : ptSitePoint.fiber.obj X) : P.obj (op X) ⟶ P.obj (op ptCompHaus0) :=
    P.map (x : ptCompHaus0 ⟶ X).op
  have hφ : ∀ ⦃X Y : CompHaus.{0}⦄ (f : X ⟶ Y) (x : ptSitePoint.fiber.obj X),
      P.map f.op ≫ φ X x = φ Y (ptSitePoint.fiber.map f x) := fun {X Y} f x ↦ by
    change P.map f.op ≫ P.map (x : ptCompHaus0 ⟶ X).op = P.map ((x : ptCompHaus0 ⟶ X) ≫ f).op
    rw [← P.map_comp]; rfl
  refine ⟨⟨ptSitePoint.presheafFiberDesc φ hφ,
    (ptSitePoint.toPresheafFiber_presheafFiberDesc φ hφ ptCompHaus0 (𝟙 ptCompHaus0)).trans
      (P.map_id _),
    ptSitePoint.presheafFiber_hom_ext fun X x ↦ ?_⟩⟩
  rw [← Category.assoc, ptSitePoint.toPresheafFiber_presheafFiberDesc φ hφ X x, Category.comp_id]
  have hw := ptSitePoint.toPresheafFiber_w (x : ptCompHaus0 ⟶ X) (𝟙 ptCompHaus0) P
  rwa [show ptSitePoint.fiber.map (x : ptCompHaus0 ⟶ X) (𝟙 ptCompHaus0) = x from Category.id_comp x]
    at hw

private def lcVal {T : CompHaus.{0}} (x : (discreteRingMod (ULift.{1} ℤ)).obj.obj ⟨T⟩) (t : T) :
    ℤ := (x : LocallyConstant T (ModuleCat.of.{1} (ULift.{1} ℤ) (ULift.{1} ℤ))).toFun t |>.down

private def lcValHom (T : CompHaus.{0}) (t : T) :
    (discreteRingMod (ULift.{1} ℤ)).obj.obj ⟨T⟩ →+ ℤ where
  toFun x := lcVal x t; map_zero' := rfl; map_add' _ _ := rfl

private lemma lcVal_ext {T : CompHaus.{0}} {x y : (discreteRingMod (ULift.{1} ℤ)).obj.obj ⟨T⟩}
    (h : ∀ t : T, lcVal x t = lcVal y t) : x = y := LocallyConstant.ext fun t ↦ ULift.ext (h t)

private lemma lcValHom_zsmul (T : CompHaus.{0}) (t : T) (k : ℤ)
    (x : (discreteRingMod (ULift.{1} ℤ)).obj.obj ⟨T⟩) :
    lcValHom T t (k • x) = k * lcValHom T t x := map_zsmul (lcValHom T t) k x

private lemma freeStonean_pt_generated (S : Stonean.{0})
    (z : ((Condensed.free (ULift.{1} ℤ)).obj S.compHaus.toCondensed).obj.obj ⟨ptCompHaus0⟩) :
    ∃ F : Finset S, ∀ (f : (Condensed.free (ULift.{1} ℤ)).obj S.compHaus.toCondensed ⟶
        discreteRingMod (ULift.{1} ℤ)),
      (∀ s ∈ F, lcVal (freeCondensedModAdjunctionHomEquiv (ULift.{1} ℤ) S.compHaus
        (discreteRingMod (ULift.{1} ℤ)) f) s = 0) → f.hom.app ⟨ptCompHaus0⟩ z = 0 := by
  classical
  let R := ULift.{1} ℤ; let Zdisc := discreteRingMod R
  have : HasColimitsOfSize.{0, 0} (ModuleCat.{1} R) := hasColimitsOfSizeShrink.{0, 0, 1, 1} _
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} R) := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.free R) :=
    (ModuleCat.adj R).leftAdjoint_preservesColimits.{0, 0}
  let X := S.compHaus.toCondensed; let P := X.obj ⋙ ModuleCat.free R
  let sMap : P ⟶ ((Condensed.free R).obj X).obj := CategoryTheory.toSheafify _ P
  have : IsIso (ptSitePoint.presheafFiber.map sMap) := by
    change IsIso (ptSitePoint.presheafFiber.map (CategoryTheory.toSheafify _ P)); infer_instance
  have := presheafFiber_toPresheafFiber_isIso P
  have := presheafFiber_toPresheafFiber_isIso ((Condensed.free R).obj X).obj
  have : IsIso (sMap.app ⟨ptCompHaus0⟩ ≫
      ptSitePoint.toPresheafFiber ptCompHaus0 (𝟙 ptCompHaus0) ((Condensed.free R).obj X).obj) := by
    rw [← ptSitePoint.toPresheafFiber_naturality sMap ptCompHaus0 (𝟙 ptCompHaus0)]; infer_instance
  have : IsIso (sMap.app ⟨ptCompHaus0⟩) := IsIso.of_isIso_comp_right (sMap.app ⟨ptCompHaus0⟩)
    (ptSitePoint.toPresheafFiber ptCompHaus0 (𝟙 ptCompHaus0) ((Condensed.free R).obj X).obj)
  let w : X.obj.obj ⟨ptCompHaus0⟩ →₀ R := (inv (sMap.app ⟨ptCompHaus0⟩)) z
  have hw_eq : (sMap.app ⟨ptCompHaus0⟩) w = z := by
    change (inv (sMap.app ⟨ptCompHaus0⟩) ≫ sMap.app ⟨ptCompHaus0⟩) z = z; rw [IsIso.inv_hom_id]; rfl
  have hw_sum : w = ∑ t ∈ w.support, (w t) • ModuleCat.freeMk t := by
    change w = ∑ t ∈ w.support, (w t) • Finsupp.single t (1 : R)
    conv_lhs => rw [← Finsupp.sum_single w]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨w.support.image (fun t ↦ (t.down : ptCompHaus0 ⟶ S.compHaus) PUnit.unit), fun f hf ↦ ?_⟩
  rw [← hw_eq, hw_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  change (f.hom.app ⟨ptCompHaus0⟩).hom ((sMap.app ⟨ptCompHaus0⟩).hom (w t • ModuleCat.freeMk t)) = 0
  erw [LinearMap.map_smul, LinearMap.map_smul]
  change w t • f.hom.app ⟨ptCompHaus0⟩ (sMap.app ⟨ptCompHaus0⟩ (ModuleCat.freeMk t)) = 0
  have hunit : ((Condensed.freeForgetAdjunction R).unit.app X).hom.app ⟨ptCompHaus0⟩ t =
      sMap.app ⟨ptCompHaus0⟩ (ModuleCat.freeMk t) :=
    (congr_arg (fun η ↦ η.app ⟨ptCompHaus0⟩ t)
      (Sheaf.adjunction_unit_app_hom (coherentTopology CompHaus.{0}) (ModuleCat.adj R) X)).trans rfl
  have heq : f.hom.app ⟨ptCompHaus0⟩
      (((Condensed.freeForgetAdjunction R).unit.app X).hom.app ⟨ptCompHaus0⟩ t) =
      (((Condensed.freeForgetAdjunction R).homEquiv X Zdisc f).hom.app ⟨ptCompHaus0⟩) t := by
    rw [Adjunction.homEquiv_unit]; rfl
  have hApp : (((Condensed.freeForgetAdjunction R).homEquiv X Zdisc f).hom.app ⟨ptCompHaus0⟩) t =
      Zdisc.obj.map (t.down : ptCompHaus0 ⟶ S.compHaus).op
        (freeCondensedModAdjunctionHomEquiv R S.compHaus Zdisc f) := by
    let ψ := ((Condensed.freeForgetAdjunction R).homEquiv X Zdisc f).hom
    let tHom : ptCompHaus0 ⟶ S.compHaus := t.down
    have hnat := ConcreteCategory.congr_hom (ψ.naturality tHom.op)
      (⟨𝟙 S.compHaus⟩ : X.obj.obj (op S.compHaus))
    have ht1 : X.obj.map tHom.op ⟨𝟙 S.compHaus⟩ = t := by
      change (⟨tHom ≫ 𝟙 S.compHaus⟩ : X.obj.obj ⟨ptCompHaus0⟩) = t; rw [Category.comp_id]; rfl
    have hnat' : (ψ.app (op ptCompHaus0)) t =
        (((Condensed.forget R).obj Zdisc).obj.map tHom.op)
          (ψ.app (op S.compHaus) ⟨𝟙 S.compHaus⟩) := by
      rw [← ht1]; exact hnat
    refine hnat'.trans ?_
    dsimp only [Condensed.forget, sheafCompose, Functor.comp_map]
    rw [freeCondensedModAdjunctionHomEquiv_apply]; rfl
  have hz0 : Zdisc.obj.map (t.down : ptCompHaus0 ⟶ S.compHaus).op
      (freeCondensedModAdjunctionHomEquiv R S.compHaus Zdisc f) = 0 :=
    lcVal_ext fun ⟨⟩ ↦ hf _ (Finset.mem_image_of_mem _ ht)
  rw [← hunit, heq, hApp, hz0, smul_zero]

private lemma hom_to_discreteRingMod_eq_zero_of_star {Y : CondensedAb.{0}}
    (f : Y ⟶ discreteRingMod (ULift.{1} ℤ))
    (hstar : ∀ x : Y.obj.obj ⟨ptCompHaus0⟩, lcVal (f.hom.app ⟨ptCompHaus0⟩ x) PUnit.unit = 0) :
    f = 0 := by
  apply Condensed.hom_ext; intro T; ext y; apply lcVal_ext; intro t
  let ptT : ptCompHaus0 ⟶ T.unop := CompHausLike.ofHom _ ⟨fun _ ↦ t, continuous_const⟩
  exact (congr_arg (fun g ↦ lcVal g PUnit.unit) (CondensedMod.hom_naturality_apply
    (ULift.{1} ℤ) f ptT.op y)).symm.trans (hstar (Y.obj.map ptT.op y))

private lemma algebra_linearIndependent_finsupp_witness {I : Type*}
    (c : ℕ → I →₀ ℤ) (hc : LinearIndependent ℤ c) :
    ∃ a : I → ℤ, ∀ N : ℕ, ∃ n ≥ N, ∑ i ∈ (c n).support, a i * c n i ≠ 0 := by
  classical
  have hInf : (⋃ n : ℕ, ((c n).support : Set I)).Infinite := by
    intro hFin; let F₀ := hFin.toFinset; let m := Fintype.card F₀
    let e : F₀ ≃ Fin m := Fintype.equivFin F₀
    have hv : LinearIndependent ℤ (fun (k : Fin (m + 1)) (j : Fin m) ↦ c k.1 (e.symm j).1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have hg0 : ∑ l : Fin (m + 1), g l • c l.1 = 0 := by
        ext i; change (Finsupp.applyAddHom (M := ℤ) i) (∑ l : Fin (m + 1), g l • c l.1) = 0
        rw [map_sum]; simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ F₀
        · simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hg (e ⟨i, hi⟩)
        · exact Finset.sum_eq_zero fun l _ ↦ by rw [Finsupp.notMem_support_iff.mp fun hm ↦
            hi (hFin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨l.1, hm⟩)), mul_zero]
      exact Fintype.linearIndependent_iff.mp (hc.comp Fin.val Fin.val_injective) g hg0 k
    have hle := Basis.card_le_card_of_linearIndependent_aux m _ hv; omega
  have hStep : ∀ (F : Finset I) (k : ℕ), ∃ n ≥ k, ∃ i ∈ (c n).support, i ∉ F := fun F k ↦ by
    let F' := F ∪ (Finset.range k).biUnion fun j ↦ (c j).support
    obtain ⟨i, hiU, hiF'⟩ := (hInf.sdiff F'.finite_toSet).nonempty
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hiU
    refine ⟨n, ?_, i, hn, fun hiF ↦ hiF' (Finset.mem_union_left _ hiF)⟩
    by_contra hlt; exact hiF' (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_of_not_le hlt), hn⟩))
  let stepFun (k : ℕ) (prev : Finset I × (I → ℤ)) : ℕ × Finset I × (I → ℤ) :=
    let h := hStep prev.1 k; let n := h.choose; let i₀ := h.choose_spec.2.choose
    let s : ℤ := ∑ j ∈ (c n).support, (if j ∈ prev.1 then prev.2 j else 0) * c n j
    (n, prev.1 ∪ (c n).support, fun j ↦
      if j ∈ prev.1 then prev.2 j else if j = i₀ then (if s = 0 then 1 else 0) else 0)
  let seq : ℕ → ℕ × Finset I × (I → ℤ) := Nat.rec (motive := fun _ ↦ ℕ × Finset I × (I → ℤ))
    (stepFun 0 (∅, fun _ ↦ 0)) fun k prev ↦ stepFun (k + 1) prev.2
  have hseq_ge : ∀ k, (seq k).1 ≥ k
    | 0 => (hStep ∅ 0).choose_spec.1 | k + 1 => (hStep (seq k).2.1 (k + 1)).choose_spec.1
  have hseq_sub : ∀ k, (c (seq k).1).support ⊆ (seq k).2.1
    | 0 => Finset.subset_union_right | _ + 1 => Finset.subset_union_right
  have hseq_mono {k m : ℕ} (hkm : k ≤ m) : (seq k).2.1 ⊆ (seq m).2.1 := by
    induction hkm with | refl => exact Finset.Subset.rfl | step _ ih =>
      exact ih.trans Finset.subset_union_left
  have hseq_agree {k m : ℕ} (hkm : k ≤ m) (j : I) (hj : j ∈ (seq k).2.1) :
      (seq m).2.2 j = (seq k).2.2 j := by
    induction hkm with | refl => rfl | step hkm' ih =>
      have hj' := hseq_mono hkm' hj; change (stepFun _ (seq _).2).2.2 j = _
      dsimp only [stepFun]; simp [hj', ih]
  have hcalc (F_p : Finset I) (a_p : I → ℤ) (k' : ℕ) :
      ∑ j ∈ (c (stepFun k' (F_p, a_p)).1).support,
        (stepFun k' (F_p, a_p)).2.2 j * c (stepFun k' (F_p, a_p)).1 j ≠ 0 := by
    dsimp only [stepFun]; set h := hStep F_p k'; set n := h.choose; set i₀ := h.choose_spec.2.choose
    have hi₀_supp : i₀ ∈ (c n).support := h.choose_spec.2.choose_spec.1
    have hi₀_not : i₀ ∉ F_p := h.choose_spec.2.choose_spec.2
    set s : ℤ := ∑ j ∈ (c n).support, (if j ∈ F_p then a_p j else 0) * c n j
    have hdiff : ∀ j ∈ (c n).support,
        (if j ∈ F_p then a_p j else if j = i₀ then (if s = 0 then 1 else 0) else 0) * c n j =
          (if j ∈ F_p then a_p j else 0) * c n j +
          (if j = i₀ then (if s = 0 then 1 else 0) * c n i₀ else 0) := fun j _ ↦ by
      by_cases hjF : j ∈ F_p
      · have hne : j ≠ i₀ := fun hji ↦ hi₀_not (hji ▸ hjF); simp [hjF, hne]
      · by_cases hji : j = i₀
        · subst hji; simp [hjF]
        · simp [hjF, hji]
    have hsum : ∑ j ∈ (c n).support, (if j ∈ F_p then a_p j else 0) * c n j = s := rfl
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq' (c n).support i₀,
      ite_eq_left_iff.mpr fun h ↦ absurd hi₀_supp h, hsum]
    by_cases hs : s = 0
    · rw [hs, zero_add, ite_eq_left rfl, one_mul]; exact Finsupp.mem_support_iff.mp hi₀_supp
    · rw [ite_eq_right hs, zero_mul, add_zero]; exact hs
  refine ⟨fun j ↦ if hj : ∃ k, j ∈ (seq k).2.1 then (seq (Nat.find hj)).2.2 j else 0,
    fun N ↦ ⟨(seq N).1, hseq_ge N, ?_⟩⟩
  have hmatch : ∀ j ∈ (c (seq N).1).support,
      (if hj : ∃ k, j ∈ (seq k).2.1 then (seq (Nat.find hj)).2.2 j else 0) =
        (seq N).2.2 j := fun j hj ↦ by
    have hex : ∃ k, j ∈ (seq k).2.1 := ⟨N, hseq_sub N hj⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (hseq_agree (Nat.find_min' hex (hseq_sub N hj)) j (Nat.find_spec hex)).symm
  rw [Finset.sum_congr rfl fun j hj ↦ congrArg (· * c (seq N).1 j) (hmatch j hj)]
  cases N with | zero => exact hcalc ∅ (fun _ ↦ 0) 0 | succ k => exact hcalc _ _ (k + 1)

private lemma ultrafilter_singleton_locallyConstant (n : ℕ)
    [∀ u : Ultrafilter ℕ, Decidable (({n} : Set ℕ) ∈ u)] :
    IsLocallyConstant (fun u : Ultrafilter ℕ ↦
      (⟨if ({n} : Set ℕ) ∈ u then (1 : ℤ) else 0⟩ :
        ModuleCat.of.{1} (ULift.{1} ℤ) (ULift.{1} ℤ))) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]; rintro ⟨v⟩
  by_cases hv1 : v = 1
  · subst hv1; convert ultrafilter_isOpen_basic {n} using 1; ext u; simp [Set.mem_preimage]
  · by_cases hv0 : v = 0
    · subst hv0; convert (ultrafilter_isClosed_basic {n}).isOpen_compl using 1; ext u; simp
    · convert isOpen_empty using 1; ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]; intro h; split_ifs at h <;> simp_all

private lemma uLiftZ_down_finset_sum {ι : Type*} (F : Finset ι)
    (f : ι → ModuleCat.of.{1} (ULift.{1} ℤ) (ULift.{1} ℤ)) :
    (∑ i ∈ F, f i).down = ∑ i ∈ F, (f i).down := by
  classical
  induction F using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; change (f a).down + (∑ i ∈ s, f i).down = _
    rw [ih]

/-- **Strict Separation Witness**: `ℤ[Ultrafilter ℕ]` is complete for the trivial analytic ring
`(ℤ, ℤ)` yet is not complete for the solid pre-analytic ring `(ℤ, ℤ_■)`. -/
theorem exists_trivial_complete_not_solidInt_complete :
    ∃ M : CondensedAb.{0}, IsAnalyticComplete (trivialPreAnalyticRing (ULift.{1} ℤ)) M ∧
        ¬ IsAnalyticComplete solidIntPreAnalyticRing.{0} M := by
  classical
  let Z1 := ULift.{1} ℤ; let Zdisc : CondensedAb.{0} := discreteRingMod Z1
  have : ExtremallyDisconnected (Ultrafilter ℕ) := ultrafilter_extremallyDisconnected ℕ
  let S : Stonean.{0} := Stonean.of (Ultrafilter ℕ)
  let M : CondensedAb.{0} := (Condensed.free Z1).obj S.compHaus.toCondensed
  refine ⟨M, isAnalyticComplete_trivial Z1 M, fun hComplete ↦ ?_⟩
  let σS := solidIntPreAnalyticRing.{0}.unit.app S; obtain ⟨r, hr⟩ := (hComplete S).2 (𝟙 M)
  have : CondensedMod.IsSolid Z1 (solidIntPreAnalyticRing.{0}.measureFunctor.obj S) :=
    isSolid_profiniteSolid Z1 (Stonean.toProfinite.obj S)
  have hrs : r ≫ σS = 𝟙 (solidIntPreAnalyticRing.{0}.measureFunctor.obj S) := by
    apply solidExt_of_solidification_eq; have hr' : σS ≫ r = 𝟙 M := hr
    change σS ≫ r ≫ σS = σS ≫ 𝟙 _
    rw [← Category.assoc, hr']; exact (Category.id_comp _).trans (Category.comp_id _).symm
  let I := Module.Free.ChooseBasisIndex ℤ (LocallyConstant (Stonean.toProfinite.obj S) ℤ)
  let piMod : CondensedAb.{0} := ∏ᶜ (fun _ : ULift.{1} I ↦ Zdisc)
  let πI (i : I) : piMod ⟶ Zdisc := Pi.π (fun _ : ULift.{1} I ↦ Zdisc) ⟨i⟩
  let isoM : M ≅ piMod := { hom := σS, inv := r, hom_inv_id := hr, inv_hom_id := hrs } ≪≫
    profiniteSolidIsoPiDiscrete Z1 (Stonean.toProfinite.obj S)
  let e_n (n : ℕ) : Zdisc.obj.obj ⟨S.compHaus⟩ := (⟨_, ultrafilter_singleton_locallyConstant n⟩
    : LocallyConstant S.compHaus (ModuleCat.of.{1} Z1 Z1))
  let g_n (n : ℕ) : M ⟶ Zdisc :=
    (freeCondensedModAdjunctionHomEquiv Z1 S.compHaus Zdisc).symm (e_n n)
  let ψ_n (n : ℕ) : piMod ⟶ Zdisc := isoM.inv ≫ g_n n
  let δ (i : I) : Zdisc ⟶ piMod := Pi.lift fun j ↦ if j.down = i then 𝟙 Zdisc else 0
  let oneSec : Zdisc.obj.obj ⟨ptCompHaus0⟩ :=
    LocallyConstant.const ptCompHaus0 (ULift.up (1 : ℤ) : ModuleCat.of.{1} Z1 Z1)
  let coeff (φ : piMod ⟶ Zdisc) (i : I) := lcVal ((δ i ≫ φ).hom.app ⟨ptCompHaus0⟩ oneSec) PUnit.unit
  have hcoeff_finsupp (φ : piMod ⟶ Zdisc) : ∃ F : Finset I, (∀ i, i ∉ F → coeff φ i = 0) ∧
      ∀ x : piMod.obj.obj ⟨ptCompHaus0⟩, lcVal (φ.hom.app ⟨ptCompHaus0⟩ x) PUnit.unit =
        ∑ i ∈ F, lcVal ((πI i).hom.app ⟨ptCompHaus0⟩ x) PUnit.unit * coeff φ i := by
    obtain ⟨F, m, hm⟩ := hom_pi_discrete_star_eq_sum_finset Z1 (ModuleCat.of.{1} Z1 Z1) φ
    have hm_pt (x : piMod.obj.obj ⟨ptCompHaus0⟩) : lcVal (φ.hom.app ⟨ptCompHaus0⟩ x) PUnit.unit =
        ∑ i ∈ F, lcVal ((πI i).hom.app ⟨ptCompHaus0⟩ x) PUnit.unit * (m i).down := by
      have hmx := congr_arg ULift.down (hm x); rwa [uLiftZ_down_finset_sum] at hmx
    have hcoeff_eq (i : I) : coeff φ i = if i ∈ F then (m i).down else 0 := by
      change lcVal (φ.hom.app ⟨ptCompHaus0⟩ ((δ i).hom.app ⟨ptCompHaus0⟩ oneSec)) PUnit.unit = _
      rw [hm_pt ((δ i).hom.app ⟨ptCompHaus0⟩ oneSec)]
      have hcoord (j : I) : lcVal ((πI j).hom.app ⟨ptCompHaus0⟩
          ((δ i).hom.app ⟨ptCompHaus0⟩ oneSec)) PUnit.unit = if j = i then 1 else 0 := by
        have hcomp : δ i ≫ πI j = if j = i then 𝟙 Zdisc else 0 :=
          limit.lift_π _ (Discrete.mk (ULift.up j))
        change lcVal ((δ i ≫ πI j).hom.app ⟨ptCompHaus0⟩ oneSec) PUnit.unit = _; rw [hcomp]
        by_cases hji : j = i
        · subst hji; simp [lcVal, oneSec]; rfl
        · simp [hji, lcVal]; rfl
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]]
      by_cases hi : i ∈ F
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Finset.sum_eq_single i]
        · simp
        · exact fun j _ hji ↦ by simp [hji]
        · exact fun h ↦ absurd hi h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, Finset.sum_eq_zero]
        exact fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
    refine ⟨F, fun i hi ↦ by rw [hcoeff_eq i, ite_eq_right_iff.mpr fun h ↦ absurd h hi], fun x ↦ ?_⟩
    rw [hm_pt x]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hcoeff_eq i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  let toFinsuppHom : (piMod ⟶ Zdisc) →+ (I →₀ ℤ) :=
    { toFun := fun φ ↦ Finsupp.onFinset (hcoeff_finsupp φ).choose (coeff φ) fun i hi ↦
        by_contra fun hnin ↦ hi ((hcoeff_finsupp φ).choose_spec.1 i hnin)
      map_zero' := by ext i; change lcVal ((δ i ≫ 0).hom.app ⟨ptCompHaus0⟩ oneSec) PUnit.unit = 0
                      rw [comp_zero]; rfl
      map_add' := fun φ₁ φ₂ ↦ by
        ext i; change lcValHom ptCompHaus0 PUnit.unit
          ((δ i ≫ (φ₁ + φ₂)).hom.app ⟨ptCompHaus0⟩ oneSec) = _; rw [Preadditive.comp_add]; rfl }
  have htoFinsupp_inj (φ₁ φ₂ : piMod ⟶ Zdisc) (h : toFinsuppHom φ₁ = toFinsuppHom φ₂) :
      φ₁ = φ₂ := by
    rw [← sub_eq_zero]; apply hom_to_discreteRingMod_eq_zero_of_star; intro x
    obtain ⟨F, _, hF⟩ := hcoeff_finsupp (φ₁ - φ₂)
    have hcoeff_sub (i : I) : coeff (φ₁ - φ₂) i = 0 := by
      have hi := congr_arg (fun f : I →₀ ℤ ↦ f i) h
      have hc : (δ i ≫ (φ₁ - φ₂)).hom.app ⟨ptCompHaus0⟩ oneSec =
          (δ i ≫ φ₁).hom.app ⟨ptCompHaus0⟩ oneSec - (δ i ≫ φ₂).hom.app ⟨ptCompHaus0⟩ oneSec := by
        rw [Preadditive.comp_sub]; rfl
      exact ((congr_arg (lcValHom ptCompHaus0 PUnit.unit) hc).trans (map_sub _ _ _)).trans
        (sub_eq_zero.mpr hi)
    have hx := hF x; simp_rw [hcoeff_sub, mul_zero, Finset.sum_const_zero] at hx; exact hx
  let c : ℕ → I →₀ ℤ := fun n ↦ toFinsuppHom (ψ_n n)
  have hc_li : LinearIndependent ℤ c := by
    rw [linearIndependent_iff']; intro t k hk n hn; let sumψ : piMod ⟶ Zdisc := ∑ m ∈ t, k m • ψ_n m
    have hsum0 : sumψ = 0 := htoFinsupp_inj sumψ 0 (by
      have heq : toFinsuppHom sumψ = ∑ m ∈ t, k m • c m := by
        dsimp only [sumψ]; rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_zsmul _ _ _
      rw [heq, hk, map_zero])
    have hg0 : ∑ m ∈ t, k m • g_n m = 0 := by
      have hc : isoM.hom ≫ sumψ = 0 := by rw [hsum0, comp_zero]
      dsimp only [sumψ, ψ_n] at hc; rw [Preadditive.comp_sum] at hc
      have ht (m : ℕ) : isoM.hom ≫ (k m • (isoM.inv ≫ g_n m)) = k m • g_n m := by
        rw [Preadditive.comp_zsmul, ← Category.assoc, isoM.hom_inv_id, Category.id_comp]
      rwa [Finset.sum_congr rfl fun m _ ↦ ht m] at hc
    have hsec : ∑ m ∈ t, k m • e_n m = 0 := by
      have h0 : freeCondensedModAdjunctionAddEquiv Z1 S.compHaus Zdisc (∑ m ∈ t, k m • g_n m) =
        0 := by rw [hg0, map_zero]
      rw [map_sum] at h0
      have heq (m : ℕ) : freeCondensedModAdjunctionAddEquiv Z1 S.compHaus Zdisc (k m • g_n m) =
          k m • e_n m := by
        rw [map_zsmul, freeCondensedModAdjunctionAddEquiv_apply]; dsimp only [g_n]
        rw [Equiv.apply_symm_apply]
      rwa [Finset.sum_congr rfl fun m _ ↦ heq m] at h0
    let un : S.compHaus := (pure n : Ultrafilter ℕ)
    have heval := congr_arg (fun f : Zdisc.obj.obj ⟨S.compHaus⟩ ↦ lcValHom S.compHaus un f) hsec
    rw [map_sum, map_zero] at heval
    have hsingle (m : ℕ) : lcValHom S.compHaus un (k m • e_n m) = if m = n then k n else 0 := by
      rw [lcValHom_zsmul]
      change k m * (if ({m} : Set ℕ) ∈ (pure n : Ultrafilter ℕ) then 1 else 0) = _
      by_cases hmn : m = n
      · subst hmn; simp
      · have hnot : ¬ ({m} : Set ℕ) ∈ (pure n : Ultrafilter ℕ) := by simp [Ne.symm hmn]
        simp [hmn, hnot]
    simp_rw [hsingle] at heval
    rw [Finset.sum_eq_single n (fun m _ hmn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hmn)
      (fun h ↦ absurd hn h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at heval; exact heval
  obtain ⟨a, ha⟩ := algebra_linearIndependent_finsupp_witness c hc_li
  let y : Zdisc ⟶ piMod := Pi.lift fun i ↦ a i.down • 𝟙 Zdisc; let ptS := Stonean.of PUnit.{1}
  let modHom : ModuleCat.of.{1} Z1 Z1 ⟶ (ModuleCat.free Z1).obj (ULift.{1, 0} PUnit.{1}) :=
    ModuleCat.ofHom
      { toFun := fun r ↦ r • ModuleCat.freeMk (R := Z1) (ULift.up.{1, 0} PUnit.unit)
        map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ mul_smul _ _ _ }
  let modInv : (ModuleCat.free Z1).obj (ULift.{1, 0} PUnit.{1}) ⟶ ModuleCat.of.{1} Z1 Z1 :=
    ModuleCat.freeDesc (R := Z1) (↾fun _ ↦ (1 : ModuleCat.of.{1} Z1 Z1))
  let modIso : ModuleCat.of.{1} Z1 Z1 ≅ (ModuleCat.free Z1).obj (ULift.{1, 0} PUnit.{1}) :=
    { hom := modHom, inv := modInv
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext_ring <| by
        have hm : modHom (1 : Z1) = ModuleCat.freeMk (R := Z1) (ULift.up.{1, 0} PUnit.unit) :=
          one_smul _ _
        change modInv (modHom 1) = 1; rw [hm]; exact ModuleCat.freeDesc_apply _ _
      inv_hom_id := ModuleCat.free_hom_ext fun ⟨⟨⟩⟩ ↦ by
        change modHom (modInv (ModuleCat.freeMk (R := Z1) (ULift.up.{1, 0} PUnit.unit))) = _
        have hv : modInv (ModuleCat.freeMk (R := Z1) (ULift.up.{1, 0} PUnit.unit)) = (1 : Z1) :=
          ModuleCat.freeDesc_apply _ _
        rw [hv]; exact one_smul _ _ }
  let ePt : Zdisc ≅ (Condensed.free Z1).obj ptS.compHaus.toCondensed :=
    (CondensedMod.LocallyConstant.functor Z1).mapIso modIso ≪≫
      ((finFreeIsoDiscrete Z1).app (FintypeCat.of PUnit.{1})).symm
  obtain ⟨F_x, hF_x⟩ := freeStonean_pt_generated S
    ((freeCondensedModAdjunctionHomEquiv Z1 ptS.compHaus M) (ePt.inv ≫ y ≫ isoM.inv))
  let F_n : Finset ℕ := F_x.preimage pure Ultrafilter.pure_injective.injOn
  obtain ⟨n, _, hn_nz⟩ := ha (F_n.sup id + 1)
  have hn_not : (pure n : S.compHaus) ∉ F_x := fun hmem ↦ by
    have hle : n ≤ F_n.sup id := Finset.le_sup (f := id) (Finset.mem_preimage.mpr hmem : n ∈ F_n)
    omega
  have hvanish : ∀ s ∈ F_x,
      lcVal (freeCondensedModAdjunctionHomEquiv Z1 S.compHaus Zdisc (g_n n)) s = 0 := fun s hs ↦ by
    dsimp only [g_n]; rw [Equiv.apply_symm_apply]
    have hne : (s : Ultrafilter ℕ) ≠ pure n := fun h ↦ hn_not (h ▸ hs)
    have hnot : ¬ ({n} : Set ℕ) ∈ (s : Ultrafilter ℕ) := fun hmem ↦ hne <|
      Ultrafilter.coe_injective <| Ultrafilter.unique (pure n) fun t ht ↦
        Filter.mem_of_superset hmem fun m hm ↦ by
          rw [Set.mem_singleton_iff] at hm; subst hm; exact Filter.mem_pure.mp ht
    change (if ({n} : Set ℕ) ∈ (s : Ultrafilter ℕ) then (1 : ℤ) else 0) = 0; simp [hnot]
  have hcomp_zero : y ≫ ψ_n n = 0 := by
    have h1 : (ePt.inv ≫ y ≫ isoM.inv) ≫ g_n n = 0 := by
      apply (freeCondensedModAdjunctionHomEquiv Z1 ptS.compHaus Zdisc).injective
      rw [freeCondensedModAdjunctionHomEquiv_comp_right, freeCondensedModAdjunctionHomEquiv_zero]
      exact hF_x (g_n n) hvanish
    refine (cancel_epi ePt.inv).mp ?_; simpa only [ψ_n,
      Category.assoc] using h1.trans comp_zero.symm
  obtain ⟨Fψ, hFψ_zero, hFψ_sum⟩ := hcoeff_finsupp (ψ_n n)
  have hval := hFψ_sum (y.hom.app ⟨ptCompHaus0⟩ oneSec)
  have h_lhs :
      lcVal ((ψ_n n).hom.app ⟨ptCompHaus0⟩ (y.hom.app ⟨ptCompHaus0⟩ oneSec)) PUnit.unit = 0 := by
    change lcVal ((y ≫ ψ_n n).hom.app ⟨ptCompHaus0⟩ oneSec) PUnit.unit = 0; rw [hcomp_zero]; rfl
  have h_coord (i : I) :
      lcVal ((πI i).hom.app ⟨ptCompHaus0⟩ (y.hom.app ⟨ptCompHaus0⟩ oneSec)) PUnit.unit = a i := by
    have hpi : y ≫ πI i = a i • 𝟙 Zdisc := limit.lift_π _ (Discrete.mk (ULift.up i))
    have hev : (πI i).hom.app ⟨ptCompHaus0⟩ (y.hom.app ⟨ptCompHaus0⟩ oneSec) = a i • oneSec := by
      change (y ≫ πI i).hom.app ⟨ptCompHaus0⟩ oneSec = _; rw [hpi]; rfl
    rw [hev]; exact (lcValHom_zsmul ptCompHaus0 PUnit.unit (a i) oneSec).trans (mul_one _)
  rw [h_lhs] at hval; simp_rw [h_coord] at hval
  have hsum_eq : ∑ i ∈ Fψ, a i * coeff (ψ_n n) i = ∑ i ∈ (c n).support, a i * c n i := by
    have hsub : (c n).support ⊆ Fψ := fun i hi ↦
      by_contra fun hnin ↦ Finsupp.mem_support_iff.mp hi (hFψ_zero i hnin)
    rw [← Finset.sum_subset hsub fun i _ hni ↦ by
      have hc0 : coeff (ψ_n n) i = 0 := by
        by_contra hnz
        exact hni (Finsupp.mem_support_iff.mpr (by simpa [c, toFinsuppHom] using hnz))
      rw [hc0, mul_zero]]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  exact hn_nz (hsum_eq.symm.trans hval.symm)

/-- **Trivial vs. Solid Analytic Rings Witness**: bundles universal completeness for `(ℤ, ℤ)`,
solid completeness of `ℤ`, `ℤ_2`, `∏_ℕ ℤ`, and `ℤ[S]^■`, finite-set agreement on `PUnit`, and
strict separation via `ℤ[Ultrafilter ℕ]`. -/
theorem discreteVsSolidInt_analyticRing_witness :
    (∀ M : CondensedAb.{0},
      IsAnalyticComplete (trivialAnalyticRing (ULift.{1} ℤ)).toPreAnalyticRingPkg M) ∧
    (IsAnalyticComplete solidIntPreAnalyticRing.{0} discreteInt.{0} ∧
      IsAnalyticComplete solidIntPreAnalyticRing.{0} (pAdicCondensedInt.{0} 2) ∧
      IsAnalyticComplete solidIntPreAnalyticRing.{0} prodNatDiscreteInt.{0} ∧
      ∀ S : Stonean.{0},
        IsAnalyticComplete solidIntPreAnalyticRing.{0}
          (solidIntPreAnalyticRing.{0}.measureFunctor.obj S)) ∧
    IsIso (solidIntPreAnalyticRing.{0}.unit.app (Stonean.of PUnit.{1})) ∧
    (∃ M : CondensedAb.{0},
      IsAnalyticComplete (trivialPreAnalyticRing (ULift.{1} ℤ)) M ∧
        ¬ IsAnalyticComplete solidIntPreAnalyticRing.{0} M) :=
  ⟨fun M ↦ isAnalyticComplete_trivial (ULift.{1} ℤ) M,
   ⟨isAnalyticComplete_solidInt_discreteInt, isAnalyticComplete_solidInt_pAdicCondensedInt 2,
    isAnalyticComplete_solidInt_prodNatDiscreteInt,
    fun S ↦ isAnalyticComplete_solid_profiniteSolid (ULift.{1} ℤ) S⟩,
   isIso_solidUnit_pUnit, exists_trivial_complete_not_solidInt_complete⟩

end StrictSeparation
end TrivialVsSolid
end
end Condensed.AbelianHuberAnalytic
