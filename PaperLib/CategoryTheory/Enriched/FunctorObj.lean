module

public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

import Mathlib.CategoryTheory.Generator.Type
import Mathlib.Data.Fintype.Perm
import TauCeti.CategoryTheory.Enriched.EnrichedCat

/-!
# The Enriched End of Natural Transformations and Enriched Functor Categories

Given a braided monoidal closed category `V` and `V`-enriched categories `C` and `D`, the presheaf
`enrichedNatTransYoneda F G` of `A`-graded natural transformations between two `V`-functors
`F G : EnrichedFunctor V C D` is represented whenever `V` admits the multiequalizer (enriched end)
of the multicospan sending `X : C` on the left to `F.obj X ⟶[V] G.obj X` and `(X, Y) : C × C` on
the right to `(ihom (X ⟶[V] Y)).obj (F.obj X ⟶[V] G.obj Y)`.

This module resolves the explicit `TODO` in `Mathlib.CategoryTheory.Enriched.Basic` by constructing
the `V`-object of enriched natural transformations `EnrichedFunctor.natTransObj V F G`, proving its
universal graded naturality and Yoneda representation, defining enriched identities and enriched
composition unconditionally on `EnrichedFunctor V C D` to form `EnrichedCategory V
(EnrichedFunctor V C D)`, reconciling the enrichment with Mathlib's underlying category
`EnrichedFunctor.category` to form `EnrichedOrdinaryCategory V (EnrichedFunctor V C D)` whenever
`V` is well-pointed (`[(coyoneda.obj (op (𝟙_ V))).Faithful]`), establishing precomposition
functoriality, and exhibiting nontrivial and center-trivial concrete witnesses over `Type 0`.

## Main declarations

* `CategoryTheory.EnrichedFunctor.enrichedEndShape`, `CategoryTheory.EnrichedFunctor.natTransIndex`,
  `CategoryTheory.EnrichedFunctor.natTransIndex_condition_iff`: the enriched-end multicospan shape,
  the natural-transformation multicospan index, and equivalence with braided graded naturality.
* `CategoryTheory.EnrichedFunctor.HasNatTransObj`, `CategoryTheory.EnrichedFunctor.natTransObj`,
  `CategoryTheory.EnrichedFunctor.natTransπ`, `CategoryTheory.EnrichedFunctor.natTransLift`,
  `CategoryTheory.EnrichedFunctor.natTransUniversalGraded`,
  `CategoryTheory.EnrichedFunctor.gradedNatTransEquiv`,
  `CategoryTheory.EnrichedFunctor.enrichedNatTransYonedaIso`: the enriched end `[F, G]`, component
  projections, universal lift, universal graded transformation, and Yoneda representation.
* `CategoryTheory.EnrichedFunctor.unitGradedToHom`,
  `CategoryTheory.EnrichedFunctor.unitGradedNatTransEquiv`,
  `CategoryTheory.EnrichedFunctor.unitGradedNatTransObjEquiv`,
  `CategoryTheory.EnrichedFunctor.natTransHomEquiv`: faithful comparison to `F ⟶ G` and full
  equivalences under well-pointedness `[(coyoneda.obj (op (𝟙_ V))).Faithful]`.
* `CategoryTheory.EnrichedFunctor.natTransId`, `CategoryTheory.EnrichedFunctor.natTransComp`,
  `CategoryTheory.EnrichedFunctor.natTrans_id_comp`,
  `CategoryTheory.EnrichedFunctor.natTrans_comp_id`,
  `CategoryTheory.EnrichedFunctor.natTrans_assoc`,
  `CategoryTheory.EnrichedFunctor.enrichedCategory`,
  `CategoryTheory.EnrichedFunctor.enrichedOrdinaryCategory`: enriched identity and composition,
  category laws, and `EnrichedCategory` / `EnrichedOrdinaryCategory` structures.
* `CategoryTheory.EnrichedFunctor.precompNatTransObj`,
  `CategoryTheory.EnrichedFunctor.natTransObjTypeEquiv`,
  `CategoryTheory.EnrichedFunctor.nontrivial_natTransObj_id_singleObj_int`,
  `CategoryTheory.EnrichedFunctor.not_nontrivial_natTransObj_id_singleObj_perm_fin_three`:
  precomposition functoriality, `Type v` evaluation, and concrete `[Nontrivial]` witnesses.
-/

public section

universe w v u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

open Category MonoidalCategory BraidedCategory Limits Opposite

/-! ### Enriched End Multicospan and Object of Enriched Natural Transformations -/

section EndShape

/-- The multicospan shape indexing an enriched end over `C`, with `L := C` and `R := C × C`. -/
@[expose, implicit_reducible, simps]
def enrichedEndShape (C : Type u₁) : MulticospanShape where
  L := C
  R := C × C
  fst p := p.1
  snd p := p.2

/-- `enrichedEndShape C` coincides with `MulticospanShape.prod C`. -/
lemma enrichedEndShape_def (C : Type u₁) : enrichedEndShape C = MulticospanShape.prod C := rfl

end EndShape

section NatTransObj

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- The multicospan index in `V` whose multiequalizer is the `V`-object of enriched natural
transformations from `F` to `G`. -/
@[expose, implicit_reducible, simps]
noncomputable def natTransIndex (F G : EnrichedFunctor V C D) :
    MulticospanIndex (enrichedEndShape C) V where
  left X := F.obj X ⟶[V] G.obj X
  right p := (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)
  fst p := MonoidalClosed.curry
    ((β_ (F.obj p.1 ⟶[V] G.obj p.1) (p.1 ⟶[V] p.2)).inv ≫
      ((F.obj p.1 ⟶[V] G.obj p.1) ◁ G.map p.1 p.2) ≫ eComp V (F.obj p.1) (G.obj p.1) (G.obj p.2))
  snd p := MonoidalClosed.curry
    ((F.map p.1 p.2 ▷ (F.obj p.2 ⟶[V] G.obj p.2)) ≫ eComp V (F.obj p.1) (F.obj p.2) (G.obj p.2))

/-- Definitional unfolding of `natTransIndex`. -/
lemma natTransIndex_def (F G : EnrichedFunctor V C D) :
    natTransIndex V F G =
      { left := fun X ↦ F.obj X ⟶[V] G.obj X
        right := fun p ↦ (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)
        fst := fun p ↦ MonoidalClosed.curry ((β_ (F.obj p.1 ⟶[V] G.obj p.1) (p.1 ⟶[V] p.2)).inv ≫
          ((F.obj p.1 ⟶[V] G.obj p.1) ◁ G.map p.1 p.2) ≫
            eComp V (F.obj p.1) (G.obj p.1) (G.obj p.2))
        snd := fun p ↦ MonoidalClosed.curry ((F.map p.1 p.2 ▷ (F.obj p.2 ⟶[V] G.obj p.2)) ≫
          eComp V (F.obj p.1) (F.obj p.2) (G.obj p.2)) } := rfl

/-- Equalizing the legs of `natTransIndex V F G` at `(X, Y)` is equivalent to the braided
`A`-graded naturality equation from `F` to `G`. -/
theorem natTransIndex_condition_iff {F G : EnrichedFunctor V C D} {A : V}
    (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X)) (X Y : C) :
    α X ≫ (natTransIndex V F G).fst (X, Y) = α Y ≫ (natTransIndex V F G).snd (X, Y) ↔
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y) := by
  constructor
  · intro h
    have hu := congrArg MonoidalClosed.uncurry h
    rw [natTransIndex_fst, natTransIndex_snd, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, braiding_inv_naturality_right_assoc,
      ← tensorHom_def_assoc, ← tensorHom_def'_assoc, Iso.inv_comp_eq] at hu
    exact hu.symm
  · intro h
    apply MonoidalClosed.uncurry_injective
    rw [natTransIndex_fst, natTransIndex_snd, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, braiding_inv_naturality_right_assoc,
      ← tensorHom_def_assoc, ← tensorHom_def'_assoc, Iso.inv_comp_eq]
    exact h.symm

/-- Existence of the multiequalizer defining `[F, G]` in `V`. -/
abbrev HasNatTransObj (F G : EnrichedFunctor V C D) : Prop :=
  HasMultiequalizer (natTransIndex V F G)

/-- Whenever `V` has limits of size `u₁`, `[F, G]` exists for all `F G : EnrichedFunctor V C D`. -/
instance instHasNatTransObjOfHasLimitsOfSize (F G : EnrichedFunctor V C D)
    [HasLimitsOfSize.{u₁, u₁} V] : HasNatTransObj V F G := inferInstance

/-- The `V`-object `[F, G]` of enriched natural transformations from `F` to `G`. -/
@[expose]
noncomputable def natTransObj (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] : V :=
  multiequalizer (natTransIndex V F G)

/-- Definitional formula for `natTransObj V F G` as `multiequalizer (natTransIndex V F G)`. -/
lemma natTransObj_def (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] :
    natTransObj V F G = multiequalizer (natTransIndex V F G) := rfl

/-- The `X`-component projection `natTransObj V F G ⟶ (F.obj X ⟶[V] G.obj X)`. -/
noncomputable def natTransπ (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X : C) :
    natTransObj V F G ⟶ (F.obj X ⟶[V] G.obj X) :=
  Multiequalizer.ι (natTransIndex V F G) X

/-- Definitional formula for `natTransπ V F G X`. -/
lemma natTransπ_def (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X : C) :
    natTransπ V F G X = Multiequalizer.ι (natTransIndex V F G) X := by rfl

/-- Morphisms into `natTransObj V F G` are uniquely determined by their components `natTransπ`. -/
@[ext]
lemma natTransObj_hom_ext {F G : EnrichedFunctor V C D} [HasNatTransObj V F G]
    {A : V} {f g : A ⟶ natTransObj V F G}
    (h : ∀ X : C, f ≫ natTransπ V F G X = g ≫ natTransπ V F G X) : f = g :=
  Multiequalizer.hom_ext (natTransIndex V F G) f g h

/-- Raw multiequalizer condition satisfied by `natTransπ V F G`. -/
@[reassoc]
lemma natTransπ_condition (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X Y : C) :
    natTransπ V F G X ≫ (natTransIndex V F G).fst (X, Y) =
      natTransπ V F G Y ≫ (natTransIndex V F G).snd (X, Y) :=
  Multiequalizer.condition (natTransIndex V F G) (X, Y)

/-- Universal graded naturality of `natTransπ V F G`. -/
@[reassoc]
theorem natTransπ_naturality (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X Y : C) :
    (β_ (natTransObj V F G) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ natTransπ V F G Y) ≫
        eComp V (F.obj X) (F.obj Y) (G.obj Y) =
      (natTransπ V F G X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y) :=
  (natTransIndex_condition_iff V (natTransπ V F G) X Y).mp (natTransπ_condition V F G X Y)

/-- The universal `(natTransObj V F G)`-graded natural transformation from `F` to `G`. -/
noncomputable def natTransUniversalGraded (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] :
    GradedNatTrans ((Center.ofBraided V).obj (natTransObj V F G)) F G where
  app := natTransπ V F G
  naturality := natTransπ_naturality V F G

/-- Definitional formula for `natTransUniversalGraded V F G`. -/
lemma natTransUniversalGraded_def (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] :
    natTransUniversalGraded V F G =
      { app := natTransπ V F G, naturality := natTransπ_naturality V F G } := by rfl

/-- The `X`-component of `natTransUniversalGraded V F G` is `natTransπ V F G X`. -/
@[simp, grind =]
lemma natTransUniversalGraded_app (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X : C) :
    (natTransUniversalGraded V F G).app X = natTransπ V F G X := by rfl

/-- Universal lift of an `A`-graded natural family `α` to a morphism `A ⟶ natTransObj V F G`. -/
noncomputable def natTransLift {F G : EnrichedFunctor V C D} [HasNatTransObj V F G]
    {A : V} (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X))
    (h : ∀ X Y : C,
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) :
    A ⟶ natTransObj V F G :=
  Multiequalizer.lift (natTransIndex V F G) A α fun p ↦
    (natTransIndex_condition_iff V α p.1 p.2).mpr (h p.1 p.2)

/-- Definitional formula for `natTransLift V α h`. -/
lemma natTransLift_def {F G : EnrichedFunctor V C D} [HasNatTransObj V F G]
    {A : V} (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X))
    (h : ∀ X Y : C,
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) :
    natTransLift V α h = Multiequalizer.lift (natTransIndex V F G) A α
      (fun p ↦ (natTransIndex_condition_iff V α p.1 p.2).mpr (h p.1 p.2)) := by rfl

/-- Post-composing `natTransLift V α h` with the projection `natTransπ V F G X` recovers `α X`. -/
@[reassoc (attr := simp), grind =]
lemma natTransLift_π {F G : EnrichedFunctor V C D} [HasNatTransObj V F G]
    {A : V} (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X))
    (h : ∀ X Y : C,
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) (X : C) :
    natTransLift V α h ≫ natTransπ V F G X = α X :=
  Multiequalizer.lift_ι (natTransIndex V F G) A α _ X

/-- Uniqueness of the universal lift into `natTransObj V F G`. -/
lemma hom_eq_natTransLift {F G : EnrichedFunctor V C D} [HasNatTransObj V F G]
    {A : V} (f : A ⟶ natTransObj V F G) (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X))
    (h : ∀ X Y : C,
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y))
    (hf : ∀ X : C, f ≫ natTransπ V F G X = α X) : f = natTransLift V α h :=
  natTransObj_hom_ext V fun X ↦ (hf X).trans (natTransLift_π V α h X).symm

/-- Representation bijection between morphisms `A ⟶ natTransObj V F G` in `V` and `A`-graded
natural transformations from `F` to `G`. -/
noncomputable def gradedNatTransEquiv (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A : V} : (A ⟶ natTransObj V F G) ≃ GradedNatTrans ((Center.ofBraided V).obj A) F G where
  toFun f := (enrichedNatTransYoneda F G).map f.op (natTransUniversalGraded V F G)
  invFun σ := natTransLift V σ.app σ.naturality
  left_inv f := natTransObj_hom_ext V fun X ↦
    (natTransLift_π V _ _ X).trans (congrArg (f ≫ ·) (natTransUniversalGraded_app V F G X))
  right_inv σ := GradedNatTrans.ext (funext fun X ↦ natTransLift_π V σ.app σ.naturality X)

/-- The `X`-component of `gradedNatTransEquiv V F G f` is `f ≫ natTransπ V F G X`. -/
@[simp, grind =]
lemma gradedNatTransEquiv_apply_app (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A : V} (f : A ⟶ natTransObj V F G) (X : C) :
    (gradedNatTransEquiv V F G f).app X = f ≫ natTransπ V F G X := by rfl

/-- The inverse of `gradedNatTransEquiv V F G` lifts `σ` via `natTransLift`. -/
lemma gradedNatTransEquiv_symm_apply (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A : V} (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) :
    (gradedNatTransEquiv V F G).symm σ = natTransLift V σ.app σ.naturality := by rfl

/-- Post-composing `(gradedNatTransEquiv V F G).symm σ` with `natTransπ V F G X` recovers
`σ.app X`. -/
@[reassoc (attr := simp), grind =]
lemma gradedNatTransEquiv_symm_apply_π (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A : V} (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) (X : C) :
    (gradedNatTransEquiv V F G).symm σ ≫ natTransπ V F G X = σ.app X := by
  rw [gradedNatTransEquiv_symm_apply]; exact natTransLift_π V σ.app σ.naturality X

/-- `gradedNatTransEquiv V F G` sends `𝟙 (natTransObj V F G)` to `natTransUniversalGraded V F G`. -/
@[simp]
lemma gradedNatTransEquiv_id (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] :
    gradedNatTransEquiv V F G (𝟙 (natTransObj V F G)) = natTransUniversalGraded V F G :=
  GradedNatTrans.ext (funext fun X ↦ (gradedNatTransEquiv_apply_app V F G _ X).trans
    ((Category.id_comp (natTransπ V F G X)).trans (natTransUniversalGraded_app V F G X).symm))

/-- Naturality of `gradedNatTransEquiv` in the grading object `A : V`. -/
lemma gradedNatTransEquiv_comp (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A B : V} (g : B ⟶ A) (f : A ⟶ natTransObj V F G) :
    gradedNatTransEquiv V F G (g ≫ f) =
      (enrichedNatTransYoneda F G).map g.op (gradedNatTransEquiv V F G f) :=
  GradedNatTrans.ext (funext fun X ↦ assoc g f (natTransπ V F G X))

/-- Naturality of `(gradedNatTransEquiv V F G).symm` in the grading object `A : V`. -/
@[reassoc]
lemma gradedNatTransEquiv_symm_map (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    {A B : V} (g : B ⟶ A) (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) :
    (gradedNatTransEquiv V F G).symm ((enrichedNatTransYoneda F G).map g.op σ) =
      g ≫ (gradedNatTransEquiv V F G).symm σ :=
  (gradedNatTransEquiv V F G).symm_apply_eq.mpr
    ((gradedNatTransEquiv_comp V F G g ((gradedNatTransEquiv V F G).symm σ)).trans
      (congrArg ((enrichedNatTransYoneda F G).map g.op)
        ((gradedNatTransEquiv V F G).apply_symm_apply σ))).symm

/-- The presheaf `enrichedNatTransYoneda F G` is naturally isomorphic to the universe-lifted
Yoneda presheaf of `natTransObj V F G`. -/
noncomputable def enrichedNatTransYonedaIso (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] :
    yoneda.obj (natTransObj V F G) ⋙ uliftFunctor.{u₁} ≅ enrichedNatTransYoneda F G :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (Equiv.ulift.trans (gradedNatTransEquiv V F G (A := unop A))))
    (fun g ↦ by ext ⟨f⟩; exact gradedNatTransEquiv_comp V F G g.unop f)

/-- Forward component of `enrichedNatTransYonedaIso V F G` at `A` and `X`. -/
@[grind =]
lemma enrichedNatTransYonedaIso_hom_app_apply_app (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] (A : Vᵒᵖ) (f : ULift.{u₁} (unop A ⟶ natTransObj V F G)) (X : C) :
    ((enrichedNatTransYonedaIso V F G).hom.app A f).app X = f.down ≫ natTransπ V F G X :=
  gradedNatTransEquiv_apply_app V F G f.down X

/-- Inverse component of `enrichedNatTransYonedaIso V F G` at `A`. -/
@[grind =]
lemma enrichedNatTransYonedaIso_inv_app_apply_down (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] (A : Vᵒᵖ)
    (σ : GradedNatTrans ((Center.ofBraided V).obj (unop A)) F G) :
    ((enrichedNatTransYonedaIso V F G).inv.app A σ).down =
      (gradedNatTransEquiv V F G).symm σ := by rfl

end NatTransObj

/-! ### Unit-Graded Bridge and Underlying Morphism Equivalence -/

section ForgetNaturality

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

private lemma forget_naturality_homTo (F G : EnrichedFunctor V C D) (X Y : C)
    (τ : F ⟶ G) (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    f ≫ F.map X Y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj X))
        (ForgetEnrichment.homOf (C := D) V
          (ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V Y)))) =
      f ≫ G.map X Y ≫ eHomWhiskerRight V
        (ForgetEnrichment.homOf (C := D) V
          (ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X))))
        (ForgetEnrichment.of V (G.obj Y)) := by
  have hnat := congrArg (ForgetEnrichment.homTo V)
    (τ.out.naturality (ForgetEnrichment.homOf (C := C) V f))
  simp only [ForgetEnrichment.homTo_comp, EnrichedFunctor.forget_obj,
    EnrichedFunctor.forget_map, ForgetEnrichment.to_of, ForgetEnrichment.homTo_homOf, assoc] at hnat
  let aX := ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X))
  let aY := ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V Y))
  change f ≫ F.map X Y ≫ (ρ_ (F.obj X ⟶[V] F.obj Y)).inv ≫
        (F.obj X ⟶[V] F.obj Y) ◁ aY ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
      f ≫ G.map X Y ≫ (λ_ (G.obj X ⟶[V] G.obj Y)).inv ≫
        aX ▷ (G.obj X ⟶[V] G.obj Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)
  have hL : (λ_ (𝟙_ V)).inv ≫ ((f ≫ F.map X Y) ⊗ₘ aY) =
      f ≫ F.map X Y ≫ (ρ_ (F.obj X ⟶[V] F.obj Y)).inv ≫ (F.obj X ⟶[V] F.obj Y) ◁ aY := by
    rw [unitors_inv_equal, rightUnitor_inv_comp_tensorHom, assoc]
  have hR : (λ_ (𝟙_ V)).inv ≫ (aX ⊗ₘ (f ≫ G.map X Y)) =
      f ≫ G.map X Y ≫ (λ_ (G.obj X ⟶[V] G.obj Y)).inv ≫ aX ▷ (G.obj X ⟶[V] G.obj Y) := by
    rw [leftUnitor_inv_comp_tensorHom, assoc]
  calc
    _ = ((λ_ (𝟙_ V)).inv ≫ ((f ≫ F.map X Y) ⊗ₘ aY)) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) := by
      simpa only [assoc] using
        congrArg (fun q ↦ q ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y)) hL.symm
    _ = ((λ_ (𝟙_ V)).inv ≫ (aX ⊗ₘ (f ≫ G.map X Y))) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y) := by
      simpa only [assoc] using hnat
    _ = _ := by
      simpa only [assoc] using
        congrArg (fun q ↦ q ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) hR

end ForgetNaturality

/-- In `Type v`, the monoidal unit `𝟙_ (Type v)` is a separator, so `coyoneda.obj (op (𝟙_ _))` is
faithful. -/
scoped instance instFaithfulCoyonedaTensorUnitType :
    (coyoneda.obj (op (𝟙_ (Type v)))).Faithful :=
  (isSeparator_iff_faithful_coyoneda_obj (𝟙_ (Type v))).mp Types.isSeparator_punit

section UnitBridge

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Canonical forgetful map sending a `𝟙_ V`-graded natural transformation between `F` and `G` to
its underlying morphism `F ⟶ G` (`F.forget ⟶ G.forget`). -/
noncomputable def unitGradedToHom {F G : EnrichedFunctor V C D}
    (α : TauCeti.UnitGradedNatTrans F G) : F ⟶ G :=
  ⟨TauCeti.UnitGradedNatTrans.toOrdinary α⟩

/-- Definitional formula for `unitGradedToHom V α`. -/
lemma unitGradedToHom_def {F G : EnrichedFunctor V C D} (α : TauCeti.UnitGradedNatTrans F G) :
    unitGradedToHom V α = ⟨TauCeti.UnitGradedNatTrans.toOrdinary α⟩ := by rfl

/-- Component of `(unitGradedToHom V α).out` at `ForgetEnrichment.of V X`. -/
@[simp, grind =]
lemma unitGradedToHom_out_app {F G : EnrichedFunctor V C D}
    (α : TauCeti.UnitGradedNatTrans F G) (X : C) :
    (unitGradedToHom V α).out.app (ForgetEnrichment.of V X) =
      ForgetEnrichment.homOf V (α.app X) :=
  TauCeti.UnitGradedNatTrans.toOrdinary_app α X

/-- `unitGradedToHom` is unconditionally injective for every braided monoidal category `V`. -/
theorem unitGradedToHom_injective (F G : EnrichedFunctor V C D) :
    Function.Injective (unitGradedToHom V (F := F) (G := G)) := by
  intro α β h
  refine GradedNatTrans.ext (funext fun X ↦ ?_)
  have hX := congrArg (fun τ : F ⟶ G ↦ ForgetEnrichment.homTo V
    (τ.out.app (ForgetEnrichment.of V X))) h
  have hα := (congrArg (ForgetEnrichment.homTo V) (unitGradedToHom_out_app V α X)).trans
    (ForgetEnrichment.homTo_homOf V (α.app X))
  have hβ := (congrArg (ForgetEnrichment.homTo V) (unitGradedToHom_out_app V β X)).trans
    (ForgetEnrichment.homTo_homOf V (β.app X))
  exact hα.symm.trans (hX.trans hβ)

/-- `unitGradedToHom` preserves the identity `𝟙_ V`-graded natural transformation. -/
@[simp]
lemma unitGradedToHom_id (F : EnrichedFunctor V C D) :
    unitGradedToHom V (TauCeti.UnitGradedNatTrans.id F) = 𝟙 F := by
  refine EnrichedFunctor.hom_ext_of_out_eq (NatTrans.ext (funext fun X ↦ ?_))
  change (TauCeti.UnitGradedNatTrans.toOrdinary (TauCeti.UnitGradedNatTrans.id F)).app
      (ForgetEnrichment.of V (ForgetEnrichment.to V X)) = 𝟙 (F.forget.obj X)
  rw [TauCeti.UnitGradedNatTrans.toOrdinary_app, TauCeti.UnitGradedNatTrans.id_app,
    ForgetEnrichment.homOf_eId]
  rfl

/-- `unitGradedToHom` preserves composition of `𝟙_ V`-graded natural transformations. -/
@[simp]
lemma unitGradedToHom_unitComp {F G H : EnrichedFunctor V C D}
    (α : TauCeti.UnitGradedNatTrans F G) (γ : TauCeti.UnitGradedNatTrans G H) :
    unitGradedToHom V (TauCeti.UnitGradedNatTrans.comp α γ) =
      unitGradedToHom V α ≫ unitGradedToHom V γ := by
  refine EnrichedFunctor.hom_ext_of_out_eq (NatTrans.ext (funext fun X ↦ ?_))
  let X' := ForgetEnrichment.of V (ForgetEnrichment.to V X)
  change (TauCeti.UnitGradedNatTrans.toOrdinary (TauCeti.UnitGradedNatTrans.comp α γ)).app X' =
    (TauCeti.UnitGradedNatTrans.toOrdinary α).app X' ≫
      (TauCeti.UnitGradedNatTrans.toOrdinary γ).app X'
  rw [TauCeti.UnitGradedNatTrans.toOrdinary_app, TauCeti.UnitGradedNatTrans.toOrdinary_app,
    TauCeti.UnitGradedNatTrans.toOrdinary_app, TauCeti.UnitGradedNatTrans.comp_app_homOf]

/-- When `V` is well-pointed (`[(coyoneda.obj (op (𝟙_ V))).Faithful]`), `𝟙_ V`-graded natural
transformations coincide bijectively with underlying enriched natural transformations `F ⟶ G`. -/
noncomputable def unitGradedNatTransEquiv (F G : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] : TauCeti.UnitGradedNatTrans F G ≃ (F ⟶ G) where
  toFun := unitGradedToHom V
  invFun τ :=
    { app X := ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X))
      naturality X Y := by
        refine (TauCeti.unitGradedNaturality_iff F G X Y _ _).mpr ?_
        refine (coyoneda.obj (op (𝟙_ V))).map_injective ?_
        ext f; exact forget_naturality_homTo V F G X Y τ f }
  left_inv α := GradedNatTrans.ext <| funext fun X ↦
    (congrArg (ForgetEnrichment.homTo V) (unitGradedToHom_out_app V α X)).trans
      (ForgetEnrichment.homTo_homOf V (α.app X))
  right_inv τ := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun X ↦
    (unitGradedToHom_out_app V _ (ForgetEnrichment.to V X)).trans
      (ForgetEnrichment.homOf_homTo V (τ.out.app X))

/-- Forward evaluation of `unitGradedNatTransEquiv V F G` equals `unitGradedToHom V`. -/
lemma unitGradedNatTransEquiv_apply (F G : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (α : TauCeti.UnitGradedNatTrans F G) :
    unitGradedNatTransEquiv V F G α = unitGradedToHom V α := by rfl

/-- Component of `(unitGradedNatTransEquiv V F G α).out` at `ForgetEnrichment.of V X`. -/
@[simp, grind =]
lemma unitGradedNatTransEquiv_apply_out_app (F G : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (α : TauCeti.UnitGradedNatTrans F G) (X : C) :
    (unitGradedNatTransEquiv V F G α).out.app (ForgetEnrichment.of V X) =
      ForgetEnrichment.homOf V (α.app X) := by
  rw [unitGradedNatTransEquiv_apply, unitGradedToHom_out_app]

/-- Component of `(unitGradedNatTransEquiv V F G).symm τ` at `X`. -/
@[simp, grind =]
lemma unitGradedNatTransEquiv_symm_apply_app (F G : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (τ : F ⟶ G) (X : C) :
    ((unitGradedNatTransEquiv V F G).symm τ).app X =
      ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X)) := by rfl

/-- `unitGradedNatTransEquiv` sends `UnitGradedNatTrans.id F` to `𝟙 F`. -/
@[simp]
lemma unitGradedNatTransEquiv_id (F : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] :
    unitGradedNatTransEquiv V F F (TauCeti.UnitGradedNatTrans.id F) = 𝟙 F := by
  rw [unitGradedNatTransEquiv_apply, unitGradedToHom_id]

/-- `(unitGradedNatTransEquiv V F F).symm` sends `𝟙 F` to `UnitGradedNatTrans.id F`. -/
@[simp]
lemma unitGradedNatTransEquiv_symm_id (F : EnrichedFunctor V C D)
    [(coyoneda.obj (op (𝟙_ V))).Faithful] :
    (unitGradedNatTransEquiv V F F).symm (𝟙 F) = TauCeti.UnitGradedNatTrans.id F :=
  (unitGradedNatTransEquiv V F F).symm_apply_eq.mpr (unitGradedNatTransEquiv_id V F).symm

/-- `unitGradedNatTransEquiv` intertwines `unitComp` with composition of enriched natural
transformations. -/
@[simp]
lemma unitGradedNatTransEquiv_unitComp {F G H : EnrichedFunctor V C D}
    [(coyoneda.obj (op (𝟙_ V))).Faithful]
    (α : TauCeti.UnitGradedNatTrans F G) (γ : TauCeti.UnitGradedNatTrans G H) :
    unitGradedNatTransEquiv V F H (TauCeti.UnitGradedNatTrans.comp α γ) =
      unitGradedNatTransEquiv V F G α ≫ unitGradedNatTransEquiv V G H γ := by
  rw [unitGradedNatTransEquiv_apply, unitGradedNatTransEquiv_apply,
    unitGradedNatTransEquiv_apply, unitGradedToHom_unitComp]

/-- `(unitGradedNatTransEquiv V F H).symm` intertwines composition with `unitComp`. -/
lemma unitGradedNatTransEquiv_symm_comp {F G H : EnrichedFunctor V C D}
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (f : F ⟶ G) (g : G ⟶ H) :
    (unitGradedNatTransEquiv V F H).symm (f ≫ g) =
      TauCeti.UnitGradedNatTrans.comp
        ((unitGradedNatTransEquiv V F G).symm f)
        ((unitGradedNatTransEquiv V G H).symm g) := by
  apply (unitGradedNatTransEquiv V F H).injective; simp

end UnitBridge

/-! ### Enriched Identity, Enriched Composition, and the Enriched Functor Category -/

section EnrichedCompHelper

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Tensoring an `A`-graded natural family `α` from `F` to `G` with a `B`-graded natural family
`γ` from `G` to `H` and composing in `D` yields an `(A ⊗ B)`-graded natural family from `F` to
`H`. -/
theorem graded_comp_naturality {F G H : EnrichedFunctor V C D} {A B : V}
    (α : ∀ X : C, A ⟶ (F.obj X ⟶[V] G.obj X))
    (hα : ∀ X Y : C,
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y))
    (γ : ∀ X : C, B ⟶ (G.obj X ⟶[V] H.obj X))
    (hγ : ∀ X Y : C,
      (β_ B (X ⟶[V] Y)).hom ≫ (G.map X Y ⊗ₘ γ Y) ≫ eComp V (G.obj X) (G.obj Y) (H.obj Y) =
        (γ X ⊗ₘ H.map X Y) ≫ eComp V (G.obj X) (H.obj X) (H.obj Y)) (X Y : C) :
    (β_ (A ⊗ B) (X ⟶[V] Y)).hom ≫
        (F.map X Y ⊗ₘ ((α Y ⊗ₘ γ Y) ≫ eComp V (F.obj Y) (G.obj Y) (H.obj Y))) ≫
        eComp V (F.obj X) (F.obj Y) (H.obj Y) =
      (((α X ⊗ₘ γ X) ≫ eComp V (F.obj X) (G.obj X) (H.obj X)) ⊗ₘ H.map X Y) ≫
        eComp V (F.obj X) (H.obj X) (H.obj Y) := by
  have h1 : F.map X Y ⊗ₘ ((α Y ⊗ₘ γ Y) ≫ eComp V (F.obj Y) (G.obj Y) (H.obj Y)) =
      (F.map X Y ⊗ₘ (α Y ⊗ₘ γ Y)) ≫
        (F.obj X ⟶[V] F.obj Y) ◁ eComp V (F.obj Y) (G.obj Y) (H.obj Y) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : (β_ A (X ⟶[V] Y)).hom ▷ B ≫ ((F.map X Y ⊗ₘ α Y) ⊗ₘ γ Y) ≫
        eComp V (F.obj X) (F.obj Y) (G.obj Y) ▷ (G.obj Y ⟶[V] H.obj Y) =
      (((β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ α Y) ≫
        eComp V (F.obj X) (F.obj Y) (G.obj Y)) ⊗ₘ γ Y) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, assoc]
  have h3 : (((α X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) ⊗ₘ γ Y) =
      ((α X ⊗ₘ G.map X Y) ⊗ₘ γ Y) ≫
        eComp V (F.obj X) (G.obj X) (G.obj Y) ▷ (G.obj Y ⟶[V] H.obj Y) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h4 : A ◁ (β_ B (X ⟶[V] Y)).hom ≫ (α X ⊗ₘ (G.map X Y ⊗ₘ γ Y)) ≫
        (F.obj X ⟶[V] G.obj X) ◁ eComp V (G.obj X) (G.obj Y) (H.obj Y) =
      α X ⊗ₘ ((β_ B (X ⟶[V] Y)).hom ≫ (G.map X Y ⊗ₘ γ Y) ≫
        eComp V (G.obj X) (G.obj Y) (H.obj Y)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, assoc]
  have h5 : α X ⊗ₘ ((γ X ⊗ₘ H.map X Y) ≫ eComp V (G.obj X) (H.obj X) (H.obj Y)) =
      (α X ⊗ₘ (γ X ⊗ₘ H.map X Y)) ≫
        (F.obj X ⟶[V] G.obj X) ◁ eComp V (G.obj X) (H.obj X) (H.obj Y) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h6 : ((α X ⊗ₘ γ X) ⊗ₘ H.map X Y) ≫
        eComp V (F.obj X) (G.obj X) (H.obj X) ▷ (H.obj X ⟶[V] H.obj Y) =
      (((α X ⊗ₘ γ X) ≫ eComp V (F.obj X) (G.obj X) (H.obj X)) ⊗ₘ H.map X Y) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have hmid : (α_ A (X ⟶[V] Y) B).inv ≫ ((α X ⊗ₘ G.map X Y) ⊗ₘ γ Y) ≫
        (α_ (F.obj X ⟶[V] G.obj X) (G.obj X ⟶[V] G.obj Y) (G.obj Y ⟶[V] H.obj Y)).hom =
      α X ⊗ₘ (G.map X Y ⊗ₘ γ Y) := by rw [associator_naturality, Iso.inv_hom_id_assoc]
  rw [h1, assoc, ← e_assoc, braiding_tensor_left_hom_assoc]
  simp only [← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h2, hα X Y, reassoc_of% h3, ← e_assoc', reassoc_of% hmid,
    reassoc_of% h4, hγ X Y, h5, assoc, ← associator_naturality_assoc, e_assoc', reassoc_of% h6]

end EnrichedCompHelper

section EnrichedFunctorCategory

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Unconditional equivalence between global elements `𝟙_ V ⟶ natTransObj V F G` and `𝟙_ V`-graded
natural transformations `TauCeti.UnitGradedNatTrans F G`. -/
noncomputable def unitGradedNatTransObjEquiv (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] : (𝟙_ V ⟶ natTransObj V F G) ≃ TauCeti.UnitGradedNatTrans F G :=
  gradedNatTransEquiv V F G

/-- Definitional formula for `unitGradedNatTransObjEquiv V F G`. -/
lemma unitGradedNatTransObjEquiv_def (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] :
    unitGradedNatTransObjEquiv V F G = gradedNatTransEquiv V F G (A := 𝟙_ V) := by rfl

/-- The `X`-component of `unitGradedNatTransObjEquiv V F G g` is `g ≫ natTransπ V F G X`. -/
@[simp, grind =]
lemma unitGradedNatTransObjEquiv_apply_app (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] (g : 𝟙_ V ⟶ natTransObj V F G) (X : C) :
    (unitGradedNatTransObjEquiv V F G g).app X = g ≫ natTransπ V F G X := by
  rw [unitGradedNatTransObjEquiv_def, gradedNatTransEquiv_apply_app]

/-- Post-composing `(unitGradedNatTransObjEquiv V F G).symm α` with `natTransπ V F G X` recovers
`α.app X`. -/
@[reassoc (attr := simp), grind =]
lemma unitGradedNatTransObjEquiv_symm_apply_π (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] (α : TauCeti.UnitGradedNatTrans F G) (X : C) :
    (unitGradedNatTransObjEquiv V F G).symm α ≫ natTransπ V F G X = α.app X := by
  rw [unitGradedNatTransObjEquiv_def, gradedNatTransEquiv_symm_apply_π]

/-- When `V` is well-pointed (`[(coyoneda.obj (op (𝟙_ V))).Faithful]`), morphisms `F ⟶ G` in
`EnrichedFunctor V C D` correspond bijectively to global elements `𝟙_ V ⟶ natTransObj V F G`. -/
noncomputable def natTransHomEquiv (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    [(coyoneda.obj (op (𝟙_ V))).Faithful] : (F ⟶ G) ≃ (𝟙_ V ⟶ natTransObj V F G) :=
  (unitGradedNatTransEquiv V F G).symm.trans (unitGradedNatTransObjEquiv V F G).symm

/-- Definitional formula for `natTransHomEquiv V F G`. -/
lemma natTransHomEquiv_def (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    [(coyoneda.obj (op (𝟙_ V))).Faithful] :
    natTransHomEquiv V F G =
      (unitGradedNatTransEquiv V F G).symm.trans (unitGradedNatTransObjEquiv V F G).symm := by rfl

/-- Post-composing `natTransHomEquiv V F G τ` with `natTransπ V F G X` extracts the `V`-global
element corresponding to `τ.out.app (ForgetEnrichment.of V X)`. -/
@[reassoc (attr := simp), grind =]
lemma natTransHomEquiv_apply_π (F G : EnrichedFunctor V C D) [HasNatTransObj V F G]
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (τ : F ⟶ G) (X : C) :
    natTransHomEquiv V F G τ ≫ natTransπ V F G X =
      ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X)) := by
  rw [natTransHomEquiv_def, Equiv.trans_apply, unitGradedNatTransObjEquiv_symm_apply_π,
    unitGradedNatTransEquiv_symm_apply_app]

/-- Underlying component of `(natTransHomEquiv V F G).symm g` at `ForgetEnrichment.of V X`. -/
@[simp, grind =]
lemma natTransHomEquiv_symm_apply_out_app (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [(coyoneda.obj (op (𝟙_ V))).Faithful]
    (g : 𝟙_ V ⟶ natTransObj V F G) (X : C) :
    ((natTransHomEquiv V F G).symm g).out.app (ForgetEnrichment.of V X) =
      ForgetEnrichment.homOf V (g ≫ natTransπ V F G X) := by
  rw [natTransHomEquiv_def]
  exact (unitGradedNatTransEquiv_apply_out_app V F G _ X).trans
    (congrArg (ForgetEnrichment.homOf V) (unitGradedNatTransObjEquiv_apply_app V F G g X))

/-- The enriched identity morphism `𝟙_ V ⟶ natTransObj V F F`, lifting `eId V (F.obj X)`. -/
noncomputable def natTransId (F : EnrichedFunctor V C D) [HasNatTransObj V F F] :
    𝟙_ V ⟶ natTransObj V F F :=
  (unitGradedNatTransObjEquiv V F F).symm (TauCeti.UnitGradedNatTrans.id F)

/-- Definitional formula for `natTransId V F`. -/
lemma natTransId_def (F : EnrichedFunctor V C D) [HasNatTransObj V F F] :
    natTransId V F =
      (unitGradedNatTransObjEquiv V F F).symm (TauCeti.UnitGradedNatTrans.id F) := by rfl

/-- Post-composing `natTransId V F` with `natTransπ V F F X` yields `eId V (F.obj X)`. -/
@[reassoc (attr := simp), grind =]
lemma natTransId_π (F : EnrichedFunctor V C D) [HasNatTransObj V F F] (X : C) :
    natTransId V F ≫ natTransπ V F F X = eId V (F.obj X) := by
  rw [natTransId_def, unitGradedNatTransObjEquiv_symm_apply_π, TauCeti.UnitGradedNatTrans.id_app]

/-- `natTransHomEquiv V F F` sends the identity natural transformation `𝟙 F` to `natTransId V F`. -/
@[simp]
lemma natTransHomEquiv_id (F : EnrichedFunctor V C D) [HasNatTransObj V F F]
    [(coyoneda.obj (op (𝟙_ V))).Faithful] :
    natTransHomEquiv V F F (𝟙 F) = natTransId V F := by ext X; simp

/-- Enriched composition `natTransObj V F G ⊗ natTransObj V G H ⟶ natTransObj V F H`. -/
noncomputable def natTransComp (F G H : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H] :
    natTransObj V F G ⊗ natTransObj V G H ⟶ natTransObj V F H :=
  natTransLift V
    (fun X ↦ (natTransπ V F G X ⊗ₘ natTransπ V G H X) ≫ eComp V (F.obj X) (G.obj X) (H.obj X))
    (graded_comp_naturality V (natTransπ V F G) (natTransπ_naturality V F G)
      (natTransπ V G H) (natTransπ_naturality V G H))

/-- Definitional formula for `natTransComp V F G H`. -/
lemma natTransComp_def (F G H : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H] :
    natTransComp V F G H = natTransLift V
      (fun X ↦ (natTransπ V F G X ⊗ₘ natTransπ V G H X) ≫ eComp V (F.obj X) (G.obj X) (H.obj X))
      (graded_comp_naturality V (natTransπ V F G) (natTransπ_naturality V F G)
        (natTransπ V G H) (natTransπ_naturality V G H)) := by rfl

/-- Post-composing `natTransComp V F G H` with `natTransπ V F H X` yields componentwise enriched
composition in `D`. -/
@[reassoc (attr := simp), grind =]
lemma natTransComp_π (F G H : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H] (X : C) :
    natTransComp V F G H ≫ natTransπ V F H X =
      (natTransπ V F G X ⊗ₘ natTransπ V G H X) ≫ eComp V (F.obj X) (G.obj X) (H.obj X) := by
  rw [natTransComp_def, natTransLift_π]

/-- Left unitality of enriched composition on `natTransObj`. -/
@[reassoc (attr := simp)]
theorem natTrans_id_comp (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F F] [HasNatTransObj V F G] :
    (λ_ (natTransObj V F G)).inv ≫ natTransId V F ▷ natTransObj V F G ≫
        natTransComp V F F G = 𝟙 (natTransObj V F G) := by
  ext X
  rw [assoc, assoc, natTransComp_π, Category.id_comp, tensorHom_def, assoc,
    ← comp_whiskerRight_assoc, natTransId_π, ← whisker_exchange_assoc,
    id_whiskerLeft, assoc, assoc, Iso.inv_hom_id_assoc, e_id_comp, Category.comp_id]

/-- Right unitality of enriched composition on `natTransObj`. -/
@[reassoc (attr := simp)]
theorem natTrans_comp_id (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G G] :
    (ρ_ (natTransObj V F G)).inv ≫ natTransObj V F G ◁ natTransId V G ≫
        natTransComp V F G G = 𝟙 (natTransObj V F G) := by
  ext X
  rw [assoc, assoc, natTransComp_π, Category.id_comp, tensorHom_def', assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, natTransId_π,
    whisker_exchange_assoc, MonoidalCategory.whiskerRight_id, assoc, assoc,
    Iso.inv_hom_id_assoc, e_comp_id, Category.comp_id]

/-- Associativity of enriched composition on `natTransObj`. -/
@[reassoc]
theorem natTrans_assoc (F G H K : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V H K]
    [HasNatTransObj V F H] [HasNatTransObj V G K] [HasNatTransObj V F K] :
    (α_ (natTransObj V F G) (natTransObj V G H) (natTransObj V H K)).inv ≫
        natTransComp V F G H ▷ natTransObj V H K ≫ natTransComp V F H K =
      natTransObj V F G ◁ natTransComp V G H K ≫ natTransComp V F G K := by
  ext X
  conv_lhs =>
    rw [assoc, assoc, natTransComp_π, tensorHom_def_assoc, ← comp_whiskerRight_assoc,
      natTransComp_π, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← tensorHom_def'_assoc, ← associator_inv_naturality_assoc, e_assoc]
  conv_rhs =>
    rw [assoc, natTransComp_π, tensorHom_def'_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      natTransComp_π, MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, ← tensorHom_def_assoc]

/-- Unconditional compatibility of `unitGradedNatTransObjEquiv.symm` with `unitComp`. -/
@[reassoc]
theorem unitGradedNatTransObjEquiv_symm_unitComp {F G H : EnrichedFunctor V C D}
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H]
    (α : TauCeti.UnitGradedNatTrans F G) (γ : TauCeti.UnitGradedNatTrans G H) :
    (unitGradedNatTransObjEquiv V F H).symm (TauCeti.UnitGradedNatTrans.comp α γ) =
      (λ_ (𝟙_ V)).inv ≫
        ((unitGradedNatTransObjEquiv V F G).symm α ⊗ₘ
          (unitGradedNatTransObjEquiv V G H).symm γ) ≫ natTransComp V F G H := by
  ext X
  rw [unitGradedNatTransObjEquiv_symm_apply_π, TauCeti.UnitGradedNatTrans.comp_app,
    eHomEquiv_comp, assoc, assoc, natTransComp_π, tensorHom_comp_tensorHom_assoc,
    unitGradedNatTransObjEquiv_symm_apply_π, unitGradedNatTransObjEquiv_symm_apply_π]
  rfl

/-- Compatibility of `natTransHomEquiv` with composition of enriched natural transformations. -/
@[reassoc]
theorem natTransHomEquiv_comp {F G H : EnrichedFunctor V C D}
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H]
    [(coyoneda.obj (op (𝟙_ V))).Faithful] (f : F ⟶ G) (g : G ⟶ H) :
    natTransHomEquiv V F H (f ≫ g) =
      (λ_ (𝟙_ V)).inv ≫ (natTransHomEquiv V F G f ⊗ₘ natTransHomEquiv V G H g) ≫
        natTransComp V F G H := by
  rw [natTransHomEquiv_def, Equiv.trans_apply, unitGradedNatTransEquiv_symm_comp,
    unitGradedNatTransObjEquiv_symm_unitComp]
  rfl

section CategoryInstances

variable (C D)

/-- Whenever `HasNatTransObj V F G` holds for all `F G : EnrichedFunctor V C D`, enriched functors
from `C` to `D` form a `V`-enriched category with hom-objects `natTransObj V F G`. -/
@[expose, instance_reducible]
noncomputable def enrichedCategory [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G] :
    EnrichedCategory V (EnrichedFunctor V C D) where
  Hom F G := natTransObj V F G
  id F := natTransId V F
  comp F G H := natTransComp V F G H
  id_comp F G := natTrans_id_comp V F G
  comp_id F G := natTrans_comp_id V F G
  assoc F G H K := natTrans_assoc V F G H K

attribute [scoped instance] enrichedCategory

/-- Hom-objects in `enrichedCategory V C D` are given by `natTransObj V F G`. -/
lemma enrichedCategory_hom [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G]
    (F G : EnrichedFunctor V C D) : (F ⟶[V] G) = natTransObj V F G := rfl

/-- Enriched identities in `enrichedCategory V C D` are given by `natTransId V F`. -/
lemma enrichedCategory_id [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G]
    (F : EnrichedFunctor V C D) : eId V F = natTransId V F := rfl

/-- Enriched composition in `enrichedCategory V C D` is given by `natTransComp V F G H`. -/
lemma enrichedCategory_comp [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G]
    (F G H : EnrichedFunctor V C D) : eComp V F G H = natTransComp V F G H := rfl

/-- Whenever `V` is well-pointed and `HasNatTransObj V F G` holds for all `F G`, `EnrichedFunctor
V C D` is a `V`-enriched ordinary category. -/
@[expose, instance_reducible]
noncomputable def enrichedOrdinaryCategory [(coyoneda.obj (op (𝟙_ V))).Faithful]
    [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G] :
    EnrichedOrdinaryCategory V (EnrichedFunctor V C D) where
  toEnrichedCategory := enrichedCategory V C D
  homEquiv := natTransHomEquiv V _ _
  homEquiv_id F := natTransHomEquiv_id V F
  homEquiv_comp f g := natTransHomEquiv_comp V f g

attribute [scoped instance] enrichedOrdinaryCategory

/-- Underlying-hom identification `eHomEquiv` in `enrichedOrdinaryCategory V C D` equals
`natTransHomEquiv`. -/
lemma enrichedOrdinaryCategory_eHomEquiv [(coyoneda.obj (op (𝟙_ V))).Faithful]
    [∀ F G : EnrichedFunctor V C D, HasNatTransObj V F G]
    {F G : EnrichedFunctor V C D} (f : F ⟶ G) : eHomEquiv V f = natTransHomEquiv V F G f := rfl

end CategoryInstances

end EnrichedFunctorCategory

/-! ### Precomposition Functoriality on Enriched Natural Transformation Objects -/

section Precomposition

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
variable {C' : Type u₃} [EnrichedCategory V C']

private lemma precomp_graded_naturality (K : EnrichedFunctor V C' C)
    (F G : EnrichedFunctor V C D) [HasNatTransObj V F G] (X Y : C') :
    (β_ (natTransObj V F G) (X ⟶[V] Y)).hom ≫
        ((K.comp V F).map X Y ⊗ₘ natTransπ V F G (K.obj Y)) ≫
        eComp V ((K.comp V F).obj X) ((K.comp V F).obj Y) ((K.comp V G).obj Y) =
      (natTransπ V F G (K.obj X) ⊗ₘ (K.comp V G).map X Y) ≫
        eComp V ((K.comp V F).obj X) ((K.comp V G).obj X) ((K.comp V G).obj Y) := by
  change (β_ (natTransObj V F G) (X ⟶[V] Y)).hom ≫
        ((K.map X Y ≫ F.map (K.obj X) (K.obj Y)) ⊗ₘ natTransπ V F G (K.obj Y)) ≫
        eComp V (F.obj (K.obj X)) (F.obj (K.obj Y)) (G.obj (K.obj Y)) =
      (natTransπ V F G (K.obj X) ⊗ₘ (K.map X Y ≫ G.map (K.obj X) (K.obj Y))) ≫
        eComp V (F.obj (K.obj X)) (G.obj (K.obj X)) (G.obj (K.obj Y))
  have hK := natTransπ_naturality V F G (K.obj X) (K.obj Y)
  have hL : (β_ (natTransObj V F G) (X ⟶[V] Y)).hom ≫
        ((K.map X Y ≫ F.map (K.obj X) (K.obj Y)) ⊗ₘ natTransπ V F G (K.obj Y)) =
      (natTransObj V F G ◁ K.map X Y) ≫
        (β_ (natTransObj V F G) (K.obj X ⟶[V] K.obj Y)).hom ≫
        (F.map (K.obj X) (K.obj Y) ⊗ₘ natTransπ V F G (K.obj Y)) := by
    conv_lhs =>
      rw [← Category.id_comp (natTransπ V F G (K.obj Y)), ← tensorHom_comp_tensorHom,
        tensorHom_id, ← braiding_naturality_right_assoc]
  have hR : (natTransObj V F G ◁ K.map X Y) ≫
        (natTransπ V F G (K.obj X) ⊗ₘ G.map (K.obj X) (K.obj Y)) =
      natTransπ V F G (K.obj X) ⊗ₘ (K.map X Y ≫ G.map (K.obj X) (K.obj Y)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% hL, hK, ← reassoc_of% hR]

/-- Precomposition with `K : EnrichedFunctor V C' C` induces a canonical `V`-morphism
`natTransObj V F G ⟶ natTransObj V (K.comp V F) (K.comp V G)` restricting components along
`K.obj`. -/
noncomputable def precompNatTransObj (K : EnrichedFunctor V C' C) (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V (K.comp V F) (K.comp V G)] :
    natTransObj V F G ⟶ natTransObj V (K.comp V F) (K.comp V G) :=
  natTransLift V (fun X ↦ natTransπ V F G (K.obj X)) (precomp_graded_naturality V K F G)

/-- Post-composing `precompNatTransObj V K F G` with the `X`-projection recovers
`natTransπ V F G (K.obj X)`. -/
@[reassoc (attr := simp), grind =]
lemma precompNatTransObj_π (K : EnrichedFunctor V C' C) (F G : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V (K.comp V F) (K.comp V G)] (X : C') :
    precompNatTransObj V K F G ≫ natTransπ V (K.comp V F) (K.comp V G) X =
      natTransπ V F G (K.obj X) :=
  natTransLift_π V _ _ X

/-- Precomposition along `K` preserves enriched identities `natTransId`. -/
@[reassoc (attr := simp)]
lemma precompNatTransObj_id (K : EnrichedFunctor V C' C) (F : EnrichedFunctor V C D)
    [HasNatTransObj V F F] [HasNatTransObj V (K.comp V F) (K.comp V F)] :
    natTransId V F ≫ precompNatTransObj V K F F = natTransId V (K.comp V F) := by
  ext X; rw [assoc, precompNatTransObj_π, natTransId_π]; exact natTransId_π V F (K.obj X)

/-- Precomposition along `K` preserves enriched composition `natTransComp`. -/
@[reassoc (attr := simp)]
lemma precompNatTransObj_comp (K : EnrichedFunctor V C' C) (F G H : EnrichedFunctor V C D)
    [HasNatTransObj V F G] [HasNatTransObj V G H] [HasNatTransObj V F H]
    [HasNatTransObj V (K.comp V F) (K.comp V G)]
    [HasNatTransObj V (K.comp V G) (K.comp V H)]
    [HasNatTransObj V (K.comp V F) (K.comp V H)] :
    (precompNatTransObj V K F G ⊗ₘ precompNatTransObj V K G H) ≫
        natTransComp V (K.comp V F) (K.comp V G) (K.comp V H) =
      natTransComp V F G H ≫ precompNatTransObj V K F H := by
  ext X
  rw [assoc, natTransComp_π, tensorHom_comp_tensorHom_assoc,
    precompNatTransObj_π, precompNatTransObj_π, assoc, precompNatTransObj_π]
  exact (natTransComp_π V F G H (K.obj X)).symm

end Precomposition

/-! ### Evaluation Over `Type` and Concrete Nontriviality Witnesses -/

section TypeEvaluation

variable {C : Type u₁} [EnrichedCategory (Type v) C] {D : Type u₂} [EnrichedCategory (Type v) D]

/-- Over `Type v`, elements of `natTransObj (Type v) F G` correspond bijectively to enriched
natural transformations `F ⟶ G` via evaluation of global elements at `PUnit.unit`. -/
noncomputable def natTransObjTypeEquiv (F G : EnrichedFunctor (Type v) C D)
    [HasNatTransObj (Type v) F G] : natTransObj (Type v) F G ≃ (F ⟶ G) where
  toFun x := (natTransHomEquiv (Type v) F G).symm (↾fun _ ↦ x)
  invFun τ := (natTransHomEquiv (Type v) F G τ) PUnit.unit
  left_inv x := by
    have h : (↾fun _ : 𝟙_ (Type v) ↦
        (natTransHomEquiv (Type v) F G
          ((natTransHomEquiv (Type v) F G).symm (↾fun _ ↦ x))) PUnit.unit) =
        (↾fun _ : 𝟙_ (Type v) ↦ x) := by rw [Equiv.apply_symm_apply]
    exact congrArg (fun f : 𝟙_ (Type v) ⟶ natTransObj (Type v) F G ↦ f PUnit.unit) h
  right_inv τ := by
    apply (natTransHomEquiv (Type v) F G).injective
    rw [Equiv.apply_symm_apply]
    exact ConcreteCategory.hom_ext _ _ fun u ↦
      congrArg (natTransHomEquiv (Type v) F G τ) (Subsingleton.elim PUnit.unit u)

/-- Component of `(natTransObjTypeEquiv F G x).out` at `ForgetEnrichment.of (Type v) X`. -/
@[simp]
lemma natTransObjTypeEquiv_apply_out_app (F G : EnrichedFunctor (Type v) C D)
    [HasNatTransObj (Type v) F G] (x : natTransObj (Type v) F G) (X : C) :
    (natTransObjTypeEquiv F G x).out.app (ForgetEnrichment.of (Type v) X) =
      ForgetEnrichment.homOf (Type v) (↾fun _ ↦ natTransπ (Type v) F G X x) :=
  natTransHomEquiv_symm_apply_out_app (Type v) F G (↾fun _ ↦ x) X

/-- Evaluating `natTransπ (Type v) F G X` on `(natTransObjTypeEquiv F G).symm τ` extracts the
component of `τ` at `X`. -/
@[simp]
lemma natTransObjTypeEquiv_symm_apply_π (F G : EnrichedFunctor (Type v) C D)
    [HasNatTransObj (Type v) F G] (τ : F ⟶ G) (X : C) :
    natTransπ (Type v) F G X ((natTransObjTypeEquiv F G).symm τ) =
      ForgetEnrichment.homTo (Type v) (τ.out.app (ForgetEnrichment.of (Type v) X)) PUnit.unit :=
  congrArg (fun f : 𝟙_ (Type v) ⟶ (F.obj X ⟶[Type v] G.obj X) ↦ f PUnit.unit)
    (natTransHomEquiv_apply_π (Type v) F G τ X)

/-- Whenever `F ⟶ G` is nontrivial for `Type 0`-enriched functors over a small domain `C`, the
enriched natural transformation object `natTransObj (Type 0) F G` is nontrivial. -/
theorem nontrivial_natTransObj_type_of_nontrivial
    {C : Type} [EnrichedCategory (Type 0) C] {D : Type u₂} [EnrichedCategory (Type 0) D]
    (F G : EnrichedFunctor (Type 0) C D) [Nontrivial (F ⟶ G)] :
    Nontrivial (natTransObj (Type 0) F G) :=
  (natTransObjTypeEquiv F G).nontrivial

end TypeEvaluation

section ConcreteWitnesses

attribute [local instance] enrichedCategoryTypeOfCategory

/-- For any nontrivial commutative monoid `M`, the `Type 0`-object of enriched endomorphisms of the
identity `Type 0`-functor on `SingleObj M` is nontrivial, since every element of `M` defines a
central natural endomorphism. -/
theorem nontrivial_natTransObj_id_singleObj_of_commMonoid
    (M : Type) [CommMonoid M] [Nontrivial M] :
    Nontrivial (natTransObj (Type 0)
      (EnrichedFunctor.id (Type 0) (SingleObj M))
      (EnrichedFunctor.id (Type 0) (SingleObj M))) := by
  obtain ⟨m₁, m₂, hm⟩ := exists_pair_ne M
  let idM := EnrichedFunctor.id (Type 0) (SingleObj M)
  let star := SingleObj.star M
  let mkHom (m : M) : 𝟙_ (Type 0) ⟶ natTransObj (Type 0) idM idM :=
    natTransLift (Type 0) (fun _ ↦ ↾fun _ ↦ (m : star ⟶ star))
      (fun _ _ ↦ by ext ⟨⟨⟩, g⟩; exact mul_comm m g)
  refine ⟨mkHom m₁ PUnit.unit, mkHom m₂ PUnit.unit, fun h ↦ hm ?_⟩
  have hπ : (mkHom m₁ ≫ natTransπ (Type 0) idM idM star) PUnit.unit =
      (mkHom m₂ ≫ natTransπ (Type 0) idM idM star) PUnit.unit :=
    congrArg (natTransπ (Type 0) idM idM star) h
  rw [natTransLift_π, natTransLift_π] at hπ
  exact hπ

/-- Concrete `[Nontrivial]` witness over `Multiplicative ℤ`: the `Type 0`-object of enriched
endomorphisms of `EnrichedFunctor.id (Type 0) (SingleObj (Multiplicative ℤ))` is nontrivial. -/
theorem nontrivial_natTransObj_id_singleObj_int :
    Nontrivial (natTransObj (Type 0)
      (EnrichedFunctor.id (Type 0) (SingleObj (Multiplicative ℤ)))
      (EnrichedFunctor.id (Type 0) (SingleObj (Multiplicative ℤ)))) :=
  nontrivial_natTransObj_id_singleObj_of_commMonoid (Multiplicative ℤ)

private lemma center_perm_fin_three_eq_one (σ : Equiv.Perm (Fin 3))
    (h01 : σ * Equiv.swap 0 1 = Equiv.swap 0 1 * σ)
    (h02 : σ * Equiv.swap 0 2 = Equiv.swap 0 2 * σ) : σ = 1 := by
  revert σ h01 h02; decide

/-- Contrast witness over the non-abelian group `Equiv.Perm (Fin 3)`: despite `Equiv.Perm (Fin 3)`
being nontrivial, its trivial center forces the enriched endomorphism object of the identity
functor on `SingleObj (Equiv.Perm (Fin 3))` to be a subsingleton (`¬ Nontrivial`). -/
theorem not_nontrivial_natTransObj_id_singleObj_perm_fin_three :
    ¬ Nontrivial (natTransObj (Type 0)
      (EnrichedFunctor.id (Type 0) (SingleObj (Equiv.Perm (Fin 3))))
      (EnrichedFunctor.id (Type 0) (SingleObj (Equiv.Perm (Fin 3))))) := by
  rw [nontrivial_iff]; push Not; intro x y
  let idS := EnrichedFunctor.id (Type 0) (SingleObj (Equiv.Perm (Fin 3)))
  let star := SingleObj.star (Equiv.Perm (Fin 3))
  let evalStar (z : natTransObj (Type 0) idS idS) : Equiv.Perm (Fin 3) :=
    natTransπ (Type 0) idS idS star z
  have hcenter : ∀ z : natTransObj (Type 0) idS idS, evalStar z = 1 := fun z ↦
    center_perm_fin_three_eq_one (evalStar z)
      (congrArg (fun f ↦ f (z, (Equiv.swap 0 1 : star ⟶ star)))
        (natTransπ_naturality (Type 0) idS idS star star))
      (congrArg (fun f ↦ f (z, (Equiv.swap 0 2 : star ⟶ star)))
        (natTransπ_naturality (Type 0) idS idS star star))
  have hxy : (↾fun _ : 𝟙_ (Type 0) ↦ x) = (↾fun _ : 𝟙_ (Type 0) ↦ y) :=
    natTransObj_hom_ext (Type 0) fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      (hcenter x).trans (hcenter y).symm
  exact congrArg (fun f : 𝟙_ (Type 0) ⟶ _ ↦ f PUnit.unit) hxy

end ConcreteWitnesses

end CategoryTheory.EnrichedFunctor
