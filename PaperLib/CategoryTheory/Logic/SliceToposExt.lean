module

public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import PaperLib.CategoryTheory.Logic.ElementaryTopos

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Partial Map Classifiers, Slice Subobject Classifiers, and the Fundamental Theorem of Topos Theory

This module develops partial map classifiers in categories with finite limits, constructs partial
map classifiers in any Lawvere–Tierney elementary topos via single-valued subobjects of power
objects, constructs the canonical subobject classifier on any slice category `Over P`, establishes
exponentiability of all morphisms and local Cartesian closure of any elementary topos, and proves
the Fundamental Theorem of Topos Theory: every slice `Over P` of an elementary topos is again an
elementary topos.

## Main declarations

- `CategoryTheory.PartialMapClassifier`: universal classifier `classifier` ($\widetilde{B}$) with
  monomorphism `eta : B ⟶ classifier` classifying partial maps `(m : U ⟶ R, f : U ⟶ B)` via
  unique pullback extensions `ext m f : R ⟶ classifier`, together with comparison morphisms `hom`
  and canonical uniqueness `uniqueUpToIso`.
- `CategoryTheory.Subobject.Classifier.partialMapClassifier`,
  `CategoryTheory.Subobject.Classifier.partialMapClassifier_classifier_mono_to_powerObject`,
  `CategoryTheory.IsElementaryTopos.partialMapClassifier`: construction of partial map classifiers
  in an elementary topos as the equalizer in `Ω^B` cutting out single-valued predicates.
- `CategoryTheory.Subobject.Classifier.over`, `CategoryTheory.Over.subobjectClassifier`,
  `CategoryTheory.Over.subobjectClassifierΩIsoStar`,
  `CategoryTheory.Over.hasSubobjectClassifier`: canonical subobject classifier on `Over P` with
  truth-value object `Limits.prod.fst : Limits.prod P Ω ⟶ P` (isomorphic to `(Over.star P).obj Ω`).
- `CategoryTheory.IsElementaryTopos.chosenPullbacksAlong`,
  `CategoryTheory.IsElementaryTopos.exponentiableMorphism`,
  `CategoryTheory.IsElementaryTopos.isLocallyCartesianClosed`: exponentiability of every morphism
  via partial map classifiers and local Cartesian closure of every elementary topos.
- `CategoryTheory.IsElementaryTopos.over`, `CategoryTheory.Over.instIsElementaryTopos`,
  `CategoryTheory.Over.isElementaryTopos_bool_witness`: the Fundamental Theorem of Topos Theory for
  slice categories `Over P`, together with the nontrivial slice witness `Over (Bool : Type 0)`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits

universe v u

/-! ### 1. Partial Map Classifiers -/

section PartialMapClassifier

variable {C : Type u} [Category.{v} C]

/-- A partial map classifier of an object `B : C` consists of a classifying object `classifier`
($\widetilde{B}$) and a monomorphism `eta : B ⟶ classifier` ($\eta_B$) such that every partial
map `(m : U ⟶ R, f : U ⟶ B)` with `Mono m` admits a unique classifying extension
`ext m f : R ⟶ classifier` realizing `f` as the pullback of `eta` along `ext m f`. -/
structure PartialMapClassifier (B : C) where
  /-- The partial map classifier object $\widetilde{B}$. -/
  classifier : C
  /-- The canonical inclusion $\eta_B : B \rightarrowtail \widetilde{B}$. -/
  eta : B ⟶ classifier
  /-- Monicity of `eta`. -/
  [mono_eta : Mono eta]
  /-- Universal classifying morphism $R \to \widetilde{B}$ for a partial map
  $(m : U \rightarrowtail R, f : U \to B)$. -/
  ext : ∀ {U R : C} (m : U ⟶ R) [Mono m], (U ⟶ B) → (R ⟶ classifier)
  /-- Universal pullback square exhibiting `f` as the pullback of `eta` along `ext m f`. -/
  isPullback : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B),
    IsPullback m f (ext m f) eta
  /-- Uniqueness of the classifying extension `ext m f`. -/
  uniq : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B) {ext' : R ⟶ classifier},
    IsPullback m f ext' eta → ext' = ext m f

attribute [instance] PartialMapClassifier.mono_eta

namespace PartialMapClassifier

/-- Commutativity `m ≫ P.ext m f = f ≫ P.eta` of the classifying square. -/
@[reassoc (attr := simp), grind =]
theorem comm {B : C} (P : PartialMapClassifier B) {U R : C}
    (m : U ⟶ R) [Mono m] (f : U ⟶ B) :
    m ≫ P.ext m f = f ≫ P.eta :=
  (P.isPullback m f).w

/-- Classifying the partial map `(P.eta, 𝟙 B)` yields the identity `𝟙 P.classifier`. -/
@[simp, grind =]
theorem ext_id_eta {B : C} (P : PartialMapClassifier B) :
    P.ext P.eta (𝟙 B) = 𝟙 P.classifier :=
  (P.uniq P.eta (𝟙 B) IsPullback.of_id_snd).symm

/-- Classifying the total identity partial map `(𝟙 B, 𝟙 B)` yields `P.eta`. -/
@[simp, grind =]
theorem ext_eta_id {B : C} (P : PartialMapClassifier B) :
    P.ext (𝟙 B) (𝟙 B) = P.eta :=
  (P.uniq (𝟙 B) (𝟙 B) (IsPullback.of_horiz_isIso_mono ⟨by simp⟩)).symm

/-- Canonical comparison morphism `P₁.classifier ⟶ P₂.classifier` between two partial map
classifiers of `B`. -/
def hom {B : C} (P₁ P₂ : PartialMapClassifier B) : P₁.classifier ⟶ P₂.classifier :=
  P₂.ext P₁.eta (𝟙 B)

/-- Definitional unfolding of `P₁.hom P₂`. -/
theorem hom_def {B : C} (P₁ P₂ : PartialMapClassifier B) :
    P₁.hom P₂ = P₂.ext P₁.eta (𝟙 B) := by rfl

/-- The comparison morphism intertwines the canonical inclusions `eta`. -/
@[reassoc (attr := simp), grind =]
theorem eta_comp_hom {B : C} (P₁ P₂ : PartialMapClassifier B) :
    P₁.eta ≫ P₁.hom P₂ = P₂.eta := by
  rw [hom_def, P₂.comm P₁.eta (𝟙 B), Category.id_comp]

/-- The comparison morphism from a partial map classifier to itself is `𝟙`. -/
@[simp, grind =]
theorem hom_refl {B : C} (P : PartialMapClassifier B) : P.hom P = 𝟙 P.classifier := by
  rw [hom_def, ext_id_eta]

/-- Postcomposing `P₁.ext m f` with `P₁.hom P₂` yields `P₂.ext m f`. -/
@[reassoc (attr := simp), grind =]
theorem ext_comp_hom {B : C} (P₁ P₂ : PartialMapClassifier B) {U R : C}
    (m : U ⟶ R) [Mono m] (f : U ⟶ B) :
    P₁.ext m f ≫ P₁.hom P₂ = P₂.ext m f := by
  refine P₂.uniq m f ?_
  have hsq : IsPullback m (f ≫ 𝟙 B) (P₁.ext m f ≫ P₁.hom P₂) P₂.eta :=
    (P₁.isPullback m f).paste_vert (P₂.isPullback P₁.eta (𝟙 B))
  rwa [Category.comp_id] at hsq

/-- Composition of canonical comparison morphisms between partial map classifiers of `B`. -/
@[reassoc (attr := simp), grind =]
theorem hom_comp_hom {B : C} (P₁ P₂ P₃ : PartialMapClassifier B) :
    P₁.hom P₂ ≫ P₂.hom P₃ = P₁.hom P₃ := by
  rw [hom_def, ext_comp_hom, hom_def]

/-- Any two partial map classifiers of `B` have canonically isomorphic classifying objects. -/
def uniqueUpToIso {B : C} (P₁ P₂ : PartialMapClassifier B) : P₁.classifier ≅ P₂.classifier where
  hom := P₁.hom P₂
  inv := P₂.hom P₁
  hom_inv_id := by rw [hom_comp_hom, hom_refl]
  inv_hom_id := by rw [hom_comp_hom, hom_refl]

/-- Forward morphism of `P₁.uniqueUpToIso P₂`. -/
@[simp, grind =]
theorem uniqueUpToIso_hom {B : C} (P₁ P₂ : PartialMapClassifier B) :
    (P₁.uniqueUpToIso P₂).hom = P₁.hom P₂ := by rfl

/-- Inverse morphism of `P₁.uniqueUpToIso P₂`. -/
@[simp, grind =]
theorem uniqueUpToIso_inv {B : C} (P₁ P₂ : PartialMapClassifier B) :
    (P₁.uniqueUpToIso P₂).inv = P₂.hom P₁ := by rfl

end PartialMapClassifier

end PartialMapClassifier

/-! ### 2. Partial Map Classifiers in an Elementary Topos -/

section ElementaryToposPartialMap

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

private lemma mk_factors_iff_exists {C : Type u} [Category.{v} C] {U X W : C}
    (m : U ⟶ X) [Mono m] (g : W ⟶ X) :
    (Subobject.mk m).Factors g ↔ ∃ k : W ⟶ U, k ≫ m = g := Iff.rfl

private lemma le_pullback_iff {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) (S : Subobject X) (y : Subobject Y) :
    S ≤ (Subobject.pullback f).obj y ↔ y.Factors (S.arrow ≫ f) :=
  ⟨fun h ↦ (pullback_factors_iff f y S.arrow).mp
    (Subobject.factors_of_le S.arrow h (Subobject.factors_self S)),
   fun h ↦ Subobject.le_of_factors ((pullback_factors_iff f y S.arrow).mpr h)⟩

private lemma prod_functor_map_eq {X A A' : C} (f : A ⟶ A') :
    (Limits.prod.functor.obj X).map f = Limits.prod.map (𝟙 X) f := by
  apply Limits.prod.hom_ext <;> simp

private def powerObjectEv (𝒞 : Subobject.Classifier C) (B : C)
    [(Limits.prod.functor.obj B).IsLeftAdjoint] :
    Limits.prod B (𝒞.powerObject B).obj ⟶ 𝒞.Ω :=
  (Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)).counit.app 𝒞.Ω

private lemma adj_prod_homEquiv_counit {X A Y : C}
    [(Limits.prod.functor.obj X).IsLeftAdjoint] (φ : Limits.prod X A ⟶ Y) :
    Limits.prod.map (𝟙 X)
        ((Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj X)).homEquiv A Y φ) ≫
      (Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj X)).counit.app Y = φ := by
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj X)
  have h := (adj.homEquiv_counit A Y ((adj.homEquiv A Y) φ)).symm
  rwa [Equiv.symm_apply_apply, prod_functor_map_eq] at h

private lemma powerObject_relEquiv_eq_predEquiv (𝒞 : Subobject.Classifier C) (B : C)
    [(Limits.prod.functor.obj B).IsLeftAdjoint] {A : C}
    (g : A ⟶ (𝒞.powerObject B).obj) :
    (𝒞.powerObject B).relEquiv A g =
      𝒞.predEquiv (Limits.prod B A) (Limits.prod.map (𝟙 B) g ≫ powerObjectEv 𝒞 B) := by
  let P := 𝒞.powerObject B
  let ev : Limits.prod B P.obj ⟶ 𝒞.Ω := powerObjectEv 𝒞 B
  have hmem : P.memSubobject = 𝒞.predEquiv (Limits.prod B P.obj) ev := by
    rw [PowerObject.memSubobject_def, 𝒞.predEquiv_apply]
    change Subobject.mk (Limits.pullback.fst ev 𝒞.truth) =
      (Subobject.pullback ev).obj (Subobject.mk 𝒞.truth)
    exact (Subobject.pullback_obj_mk (IsPullback.of_hasPullback ev 𝒞.truth).flip).symm
  rw [P.relEquiv_apply, hmem, ← 𝒞.predEquiv_comp]

private lemma powerObject_singleton_comp_ev (𝒞 : Subobject.Classifier C) (B : C)
    [(Limits.prod.functor.obj B).IsLeftAdjoint] :
    Limits.prod.map (𝟙 B) (𝒞.powerObject B).singleton ≫ powerObjectEv 𝒞 B = 𝒞.eqPred B := by
  apply (𝒞.predEquiv (Limits.prod B B)).injective
  rw [← powerObject_relEquiv_eq_predEquiv 𝒞 B, PowerObject.relEquiv_singleton,
    Subobject.Classifier.eqPred_def, 𝒞.predEquiv_χ]

/-- Explicit construction of a partial map classifier for `B : C` from a subobject classifier `𝒞`
and right adjoints to binary product functors, obtained as the equalizer in `Ω^B` cutting out
single-valued relations `(b₁ ∈ S ∧ b₂ ∈ S) ⇒ (b₁ = b₂)`. -/
def Subobject.Classifier.partialMapClassifier (𝒞 : Subobject.Classifier C)
    [∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint] (B : C) :
    PartialMapClassifier B :=
  let P := 𝒞.powerObject B
  let adjB := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  let ev : Limits.prod B P.obj ⟶ 𝒞.Ω := powerObjectEv 𝒞 B
  let BB := Limits.prod B B
  let adjBB := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj BB)
  let BBP := Limits.prod BB P.obj
  let π₁ : BBP ⟶ B := Limits.prod.fst ≫ Limits.prod.fst
  let π₂ : BBP ⟶ B := Limits.prod.fst ≫ Limits.prod.snd
  let πP : BBP ⟶ P.obj := Limits.prod.snd
  let mem₁ : BBP ⟶ 𝒞.Ω := Limits.prod.lift π₁ πP ≫ ev
  let mem₂ : BBP ⟶ 𝒞.Ω := Limits.prod.lift π₂ πP ≫ ev
  let eq₁₂ : BBP ⟶ 𝒞.Ω := Limits.prod.fst ≫ 𝒞.eqPred B
  let singleVal : BBP ⟶ 𝒞.Ω :=
    Limits.prod.lift (Limits.prod.lift mem₁ mem₂ ≫ 𝒞.conjHom) eq₁₂ ≫ 𝒞.impHom
  let f₁ : P.obj ⟶ (Limits.prod.functor.obj BB).rightAdjoint.obj 𝒞.Ω :=
    adjBB.homEquiv P.obj 𝒞.Ω singleVal
  let f₂ : P.obj ⟶ (Limits.prod.functor.obj BB).rightAdjoint.obj 𝒞.Ω :=
    adjBB.homEquiv P.obj 𝒞.Ω (𝒞.trueConst BBP)
  let E := equalizer f₁ f₂
  let ι : E ⟶ P.obj := equalizer.ι f₁ f₂
  have hsing : Limits.prod.map (𝟙 B) P.singleton ≫ ev = 𝒞.eqPred B :=
    powerObject_singleton_comp_ev 𝒞 B
  have hsingle_iff : ∀ {A : C} (g : A ⟶ P.obj),
      g ≫ f₁ = g ≫ f₂ ↔
        Limits.prod.map (𝟙 BB) g ≫ singleVal = 𝒞.trueConst (Limits.prod BB A) := by
    intro A g
    rw [← prod_functor_map_eq, ← adjBB.homEquiv_naturality_left,
      ← adjBB.homEquiv_naturality_left, (adjBB.homEquiv A 𝒞.Ω).apply_eq_iff_eq,
      prod_functor_map_eq]
    have hcomp_true := 𝒞.comp_trueConst (Limits.prod.map (𝟙 BB) g)
    dsimp only [BBP] at hcomp_true ⊢
    rw [hcomp_true]
  have hsingle_le_iff : ∀ {A : C} (g : A ⟶ P.obj),
      g ≫ f₁ = g ≫ f₂ ↔
        let BBA := Limits.prod BB A
        let p₁ : BBA ⟶ B := Limits.prod.fst ≫ Limits.prod.fst
        let p₂ : BBA ⟶ B := Limits.prod.fst ≫ Limits.prod.snd
        let pA : BBA ⟶ A := Limits.prod.snd
        𝒞.predEquiv BBA (Limits.prod.lift p₁ (pA ≫ g) ≫ ev) ⊓
            𝒞.predEquiv BBA (Limits.prod.lift p₂ (pA ≫ g) ≫ ev) ≤
          𝒞.predEquiv BBA (Limits.prod.fst ≫ 𝒞.eqPred B) := by
    intro A g
    rw [hsingle_iff g]
    let BBA := Limits.prod BB A
    have hcomp : Limits.prod.map (𝟙 BB) g ≫ singleVal =
        Limits.prod.lift
          (Limits.prod.lift
            (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ g) ≫ ev)
            (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ g) ≫ ev) ≫
            𝒞.conjHom)
          (Limits.prod.fst ≫ 𝒞.eqPred B) ≫ 𝒞.impHom := by
      dsimp only [singleVal, mem₁, mem₂, eq₁₂, π₁, π₂, πP]
      rw [← Category.assoc]
      have hinner : Limits.prod.map (𝟙 BB) g ≫
          Limits.prod.lift
            (Limits.prod.lift
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ ev)
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫ ev) ≫
              𝒞.conjHom)
            (Limits.prod.fst ≫ 𝒞.eqPred B) =
          Limits.prod.lift
            (Limits.prod.lift
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ g) ≫ ev)
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ g) ≫ ev) ≫
              𝒞.conjHom)
            (Limits.prod.fst ≫ 𝒞.eqPred B) := by
        apply Limits.prod.hom_ext
        · simp only [Limits.prod.comp_lift, Limits.prod.lift_fst]
          have hconj : Limits.prod.map (𝟙 BB) g ≫
              Limits.prod.lift
                (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ ev)
                (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫ ev) =
              Limits.prod.lift
                (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (Limits.prod.snd ≫ g) ≫
                  ev)
                (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ g) ≫
                  ev) := by
            apply Limits.prod.hom_ext
            · simp only [Limits.prod.comp_lift, Limits.prod.lift_fst, ← Category.assoc,
                Limits.prod.map_fst, Limits.prod.map_snd, Category.comp_id]
              rfl
            · simp only [Limits.prod.comp_lift, Limits.prod.lift_snd, ← Category.assoc,
                Limits.prod.map_fst, Limits.prod.map_snd, Category.comp_id]
              rfl
          rw [← Category.assoc, hconj]
        · simp only [Limits.prod.comp_lift, Limits.prod.lift_snd]
          rw [← Category.assoc, Limits.prod.map_fst, Category.comp_id]
      rw [hinner]
    rw [hcomp, ← 𝒞.predEquiv_le_iff_impHom, 𝒞.predEquiv_conjHom]
  have hsing_eq : P.singleton ≫ f₁ = P.singleton ≫ f₂ := by
    rw [hsingle_le_iff]
    intro BBA p₁ p₂ pA
    let T := 𝒞.predEquiv BBA (Limits.prod.lift p₁ (pA ≫ P.singleton) ≫ ev) ⊓
      𝒞.predEquiv BBA (Limits.prod.lift p₂ (pA ≫ P.singleton) ≫ ev)
    rw [𝒞.le_predEquiv_iff]
    have hmem : ∀ (q : BBA ⟶ B),
        T ≤ 𝒞.predEquiv BBA (Limits.prod.lift q (pA ≫ P.singleton) ≫ ev) →
          T.arrow ≫ q = T.arrow ≫ pA := by
      intro q hTq
      rw [𝒞.le_predEquiv_iff] at hTq
      have hcomp : Limits.prod.lift (T.arrow ≫ q) ((T.arrow ≫ pA) ≫ P.singleton) =
          Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA) ≫ Limits.prod.map (𝟙 B) P.singleton := by
        apply Limits.prod.hom_ext <;> simp
      have hl : Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA) ≫ 𝒞.eqPred B =
          𝒞.trueConst (T : C) := by
        rw [← hsing, ← Category.assoc, ← hcomp]
        simpa only [← Category.assoc, Limits.prod.comp_lift] using hTq
      exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp hl
    have hp1 : T.arrow ≫ p₁ = T.arrow ≫ pA := hmem p₁ _root_.inf_le_left
    have hp2 : T.arrow ≫ p₂ = T.arrow ≫ pA := hmem p₂ _root_.inf_le_right
    have heq : Limits.prod.lift (T.arrow ≫ p₁) (T.arrow ≫ p₂) ≫ 𝒞.eqPred B =
        𝒞.trueConst (T : C) :=
      (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr (hp1.trans hp2.symm)
    have hdiag_bb : T.arrow ≫ Limits.prod.fst =
        Limits.prod.lift (T.arrow ≫ p₁) (T.arrow ≫ p₂) := by
      apply Limits.prod.hom_ext <;> simp [p₁, p₂]
    rw [← Category.assoc, hdiag_bb]
    exact heq
  let eta : B ⟶ E := equalizer.lift P.singleton hsing_eq
  have heta_ι : eta ≫ ι = P.singleton := equalizer.lift_ι _ _
  have hmono_eta : Mono eta := mono_of_mono_fac heta_ι
  have hext_eq : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B),
      P.transpose (Limits.prod.lift f m) ≫ f₁ =
        P.transpose (Limits.prod.lift f m) ≫ f₂ := by
    intro U R m hm f
    have hmono_fm : Mono (Limits.prod.lift f m) :=
      mono_of_mono_fac (Limits.prod.lift_snd f m)
    rw [hsingle_le_iff]
    intro BBA p₁ p₂ pA
    let t := P.transpose (Limits.prod.lift f m)
    have htev : Limits.prod.map (𝟙 B) t ≫ ev = 𝒞.χ (Limits.prod.lift f m) := by
      change Limits.prod.map (𝟙 B) (adjB.homEquiv R 𝒞.Ω (𝒞.χ (Limits.prod.lift f m))) ≫
        adjB.counit.app 𝒞.Ω = _
      exact adj_prod_homEquiv_counit _
    let T := 𝒞.predEquiv BBA (Limits.prod.lift p₁ (pA ≫ t) ≫ ev) ⊓
      𝒞.predEquiv BBA (Limits.prod.lift p₂ (pA ≫ t) ≫ ev)
    rw [𝒞.le_predEquiv_iff]
    have hfac : ∀ (q : BBA ⟶ B),
        T ≤ 𝒞.predEquiv BBA (Limits.prod.lift q (pA ≫ t) ≫ ev) →
          ∃ u : (T : C) ⟶ U, u ≫ f = T.arrow ≫ q ∧ u ≫ m = T.arrow ≫ pA := by
      intro q hTq
      rw [𝒞.le_predEquiv_iff] at hTq
      have hcomp : Limits.prod.lift (T.arrow ≫ q) ((T.arrow ≫ pA) ≫ t) =
          Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA) ≫ Limits.prod.map (𝟙 B) t := by
        apply Limits.prod.hom_ext <;> simp
      have hχ : Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA) ≫ 𝒞.χ (Limits.prod.lift f m) =
          𝒞.χ₀ (T : C) ≫ 𝒞.truth := by
        rw [← htev, ← Category.assoc, ← hcomp]
        have hTq' : Limits.prod.lift (T.arrow ≫ q) ((T.arrow ≫ pA) ≫ t) ≫ ev =
            𝒞.trueConst (T : C) := by
          simpa only [← Category.assoc, Limits.prod.comp_lift] using hTq
        exact hTq'.trans (Subobject.Classifier.trueConst_def 𝒞 _)
      let u : (T : C) ⟶ U :=
        (𝒞.isPullback (Limits.prod.lift f m)).lift
          (Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA)) (𝒞.χ₀ (T : C)) hχ
      have hu : u ≫ Limits.prod.lift f m = Limits.prod.lift (T.arrow ≫ q) (T.arrow ≫ pA) :=
        (𝒞.isPullback (Limits.prod.lift f m)).lift_fst _ _ _
      exact ⟨u, by simpa [Category.assoc] using hu =≫ Limits.prod.fst,
        by simpa [Category.assoc] using hu =≫ Limits.prod.snd⟩
    obtain ⟨u₁, hu1f, hu1m⟩ := hfac p₁ _root_.inf_le_left
    obtain ⟨u₂, hu2f, hu2m⟩ := hfac p₂ _root_.inf_le_right
    have hu_eq : u₁ = u₂ := (cancel_mono m).mp (hu1m.trans hu2m.symm)
    have hp12 : T.arrow ≫ p₁ = T.arrow ≫ p₂ :=
      hu1f.symm.trans ((congrArg (· ≫ f) hu_eq).trans hu2f)
    have heq : Limits.prod.lift (T.arrow ≫ p₁) (T.arrow ≫ p₂) ≫ 𝒞.eqPred B =
        𝒞.trueConst (T : C) :=
      (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr hp12
    have hdiag_bb : T.arrow ≫ Limits.prod.fst =
        Limits.prod.lift (T.arrow ≫ p₁) (T.arrow ≫ p₂) := by
      apply Limits.prod.hom_ext <;> simp [p₁, p₂]
    rw [← Category.assoc, hdiag_bb]
    exact heq
  let extFn : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B), R ⟶ E :=
    fun {U R} m _ f ↦ equalizer.lift (P.transpose (Limits.prod.lift f m)) (hext_eq m f)
  have hext_ι : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B),
      extFn m f ≫ ι = P.transpose (Limits.prod.lift f m) :=
    fun _ _ _ ↦ equalizer.lift_ι _ _
  have hcomm : ∀ {U R : C} (m : U ⟶ R) [Mono m] (f : U ⟶ B),
      m ≫ extFn m f = f ≫ eta := by
    intro U R m hm f
    have hmono_fm : Mono (Limits.prod.lift f m) :=
      mono_of_mono_fac (Limits.prod.lift_snd f m)
    rw [← cancel_mono ι, Category.assoc, Category.assoc, hext_ι, heta_ι]
    apply (P.relEquiv U).injective
    rw [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_transpose, P.relEquiv_singleton]
    refine le_antisymm ?_ ?_
    · rw [le_pullback_iff, mk_factors_iff_exists]
      let S := (Subobject.pullback (Limits.prod.map (𝟙 B) m)).obj
        (Subobject.mk (Limits.prod.lift f m))
      let u : (S : C) ⟶ U :=
        Subobject.pullbackπ (Limits.prod.map (𝟙 B) m) (Subobject.mk (Limits.prod.lift f m)) ≫
          (Subobject.underlyingIso (Limits.prod.lift f m)).hom
      have hS : u ≫ Limits.prod.lift f m = S.arrow ≫ Limits.prod.map (𝟙 B) m := by
        rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
        exact (Subobject.isPullback _ _).w
      have h1 : u ≫ f = S.arrow ≫ Limits.prod.fst := by
        simpa using hS =≫ Limits.prod.fst
      have h2 : u ≫ m = S.arrow ≫ Limits.prod.snd ≫ m := by
        simpa [Category.assoc] using hS =≫ Limits.prod.snd
      have h2' : u = S.arrow ≫ Limits.prod.snd :=
        (cancel_mono m).mp (by simpa [Category.assoc] using h2)
      refine ⟨u ≫ f, ?_⟩
      apply Limits.prod.hom_ext
      · simp only [Category.assoc, Limits.diag, Limits.prod.lift_fst, Limits.prod.map_fst,
          Category.comp_id]
        exact h1
      · simp only [Category.assoc, Limits.diag, Limits.prod.lift_snd, Limits.prod.map_snd,
          Category.comp_id]
        exact (congrArg (· ≫ f) h2').trans (Category.assoc _ _ _)
    · rw [le_pullback_iff, mk_factors_iff_exists]
      let S := (Subobject.pullback (Limits.prod.map (𝟙 B) f)).obj (Subobject.mk (Limits.diag B))
      let d : (S : C) ⟶ B :=
        Subobject.pullbackπ (Limits.prod.map (𝟙 B) f) (Subobject.mk (Limits.diag B)) ≫
          (Subobject.underlyingIso (Limits.diag B)).hom
      have hS : d ≫ Limits.diag B = S.arrow ≫ Limits.prod.map (𝟙 B) f := by
        rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
        exact (Subobject.isPullback _ _).w
      have h1 : d = S.arrow ≫ Limits.prod.fst := by
        simpa using hS =≫ Limits.prod.fst
      have h2 : d = S.arrow ≫ Limits.prod.snd ≫ f := by
        simpa [Category.assoc] using hS =≫ Limits.prod.snd
      refine ⟨S.arrow ≫ Limits.prod.snd, ?_⟩
      apply Limits.prod.hom_ext
      · simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.map_fst, Category.comp_id]
        exact h2.symm.trans h1
      · simp only [Category.assoc, Limits.prod.lift_snd, Limits.prod.map_snd]
        rfl
  { classifier := E
    eta := eta
    mono_eta := hmono_eta
    ext := @extFn
    isPullback := fun {U R} m _ f ↦ by
      have hmono_fm : Mono (Limits.prod.lift f m) :=
        mono_of_mono_fac (Limits.prod.lift_snd f m)
      have hcone_fac : ∀ (c : PullbackCone (extFn m f) eta),
          ∃ k : c.pt ⟶ U, k ≫ m = c.fst ∧ k ≫ f = c.snd := by
        intro c
        have hcι : c.fst ≫ P.transpose (Limits.prod.lift f m) = c.snd ≫ P.singleton := by
          have hc := c.condition =≫ ι
          simpa only [Category.assoc, hext_ι, heta_ι] using hc
        have hrel : (Subobject.pullback (Limits.prod.map (𝟙 B) c.fst)).obj
            (Subobject.mk (Limits.prod.lift f m)) =
            (Subobject.pullback (Limits.prod.map (𝟙 B) c.snd)).obj
              (Subobject.mk (Limits.diag B)) := by
          have h1 := congrArg (P.relEquiv c.pt) hcι
          rwa [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_transpose,
            P.relEquiv_singleton] at h1
        have hfac_snd : ((Subobject.pullback (Limits.prod.map (𝟙 B) c.snd)).obj
            (Subobject.mk (Limits.diag B))).Factors (Limits.prod.lift c.snd (𝟙 c.pt)) := by
          rw [pullback_factors_iff, mk_factors_iff_exists]
          exact ⟨c.snd, by apply Limits.prod.hom_ext <;> simp⟩
        rw [← hrel, pullback_factors_iff, mk_factors_iff_exists] at hfac_snd
        obtain ⟨k, hk⟩ := hfac_snd
        exact ⟨k, by simpa [Category.assoc] using hk =≫ Limits.prod.snd,
          by simpa [Category.assoc] using hk =≫ Limits.prod.fst⟩
      refine IsPullback.of_isLimit' ⟨hcomm m f⟩ ?_
      refine PullbackCone.IsLimit.mk _
        (fun c ↦ Classical.choose (hcone_fac c))
        (fun c ↦ (Classical.choose_spec (hcone_fac c)).1)
        (fun c ↦ (Classical.choose_spec (hcone_fac c)).2)
        (fun c k hk1 _ ↦ (cancel_mono m).mp
          (hk1.trans (Classical.choose_spec (hcone_fac c)).1.symm))
    uniq := fun {U R} m _ f ext' hext' ↦ by
      have hmono_fm : Mono (Limits.prod.lift f m) :=
        mono_of_mono_fac (Limits.prod.lift_snd f m)
      rw [← cancel_mono ι, hext_ι]
      apply (P.relEquiv R).injective
      rw [P.relEquiv_transpose]
      let S := P.relEquiv R (ext' ≫ ι)
      change S = Subobject.mk (Limits.prod.lift f m)
      refine le_antisymm ?_ ?_
      · let b : (S : C) ⟶ B := S.arrow ≫ Limits.prod.fst
        let r : (S : C) ⟶ R := S.arrow ≫ Limits.prod.snd
        have hS_arrow : S.arrow = Limits.prod.lift b r := by
          apply Limits.prod.hom_ext <;> simp [b, r]
        have hmem_S : Limits.prod.lift b (r ≫ ext' ≫ ι) ≫ ev = 𝒞.trueConst (S : C) := by
          have hle : S ≤ 𝒞.predEquiv (Limits.prod B R)
              (Limits.prod.map (𝟙 B) (ext' ≫ ι) ≫ ev) := by
            rw [← powerObject_relEquiv_eq_predEquiv 𝒞 B]
          rw [𝒞.le_predEquiv_iff] at hle
          have hbr : Limits.prod.lift b (r ≫ ext' ≫ ι) =
              S.arrow ≫ Limits.prod.map (𝟙 B) (ext' ≫ ι) := by
            rw [hS_arrow]
            apply Limits.prod.hom_ext <;> simp
          rw [hbr, Category.assoc, hle]
        have hsingle_g : (r ≫ ext' ≫ ι) ≫ f₁ = (r ≫ ext' ≫ ι) ≫ f₂ := calc
          (r ≫ ext' ≫ ι) ≫ f₁ = r ≫ ext' ≫ (ι ≫ f₁) := by simp only [Category.assoc]
          _ = r ≫ ext' ≫ (ι ≫ f₂) := by rw [equalizer.condition]
          _ = (r ≫ ext' ≫ ι) ≫ f₂ := by simp only [Category.assoc]
        have hsingle_val :
            Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι) ≫ singleVal =
              𝒞.trueConst (Limits.prod BB (S : C)) :=
          (hsingle_iff (r ≫ ext' ≫ ι)).mp hsingle_g
        have hg_sing : r ≫ ext' ≫ ι = b ≫ P.singleton := by
          apply (P.relEquiv (S : C)).injective
          rw [powerObject_relEquiv_eq_predEquiv 𝒞 B, powerObject_relEquiv_eq_predEquiv 𝒞 B]
          have h1 : Limits.prod.map (𝟙 B) (b ≫ P.singleton) ≫ ev =
              Limits.prod.map (𝟙 B) b ≫ 𝒞.eqPred B := by
            have hm : Limits.prod.map (𝟙 B) (b ≫ P.singleton) =
                Limits.prod.map (𝟙 B) b ≫ Limits.prod.map (𝟙 B) P.singleton := by
              apply Limits.prod.hom_ext <;> simp
            rw [hm, Category.assoc, hsing]
          rw [h1]
          let T₁ := 𝒞.predEquiv (Limits.prod B (S : C))
            (Limits.prod.map (𝟙 B) (r ≫ ext' ≫ ι) ≫ ev)
          let T₂ := 𝒞.predEquiv (Limits.prod B (S : C))
            (Limits.prod.map (𝟙 B) b ≫ 𝒞.eqPred B)
          change T₁ = T₂
          refine le_antisymm ?_ ?_
          · let a₁ : (T₁ : C) ⟶ B := T₁.arrow ≫ Limits.prod.fst
            let s₁ : (T₁ : C) ⟶ (S : C) := T₁.arrow ≫ Limits.prod.snd
            have hT1 : Limits.prod.lift a₁ (s₁ ≫ r ≫ ext' ≫ ι) ≫ ev = 𝒞.trueConst (T₁ : C) := by
              have hle : T₁ ≤ T₁ := le_rfl
              rw [𝒞.le_predEquiv_iff] at hle
              have ha : T₁.arrow = Limits.prod.lift a₁ s₁ := by
                apply Limits.prod.hom_ext <;> simp [a₁, s₁]
              have hcomp : Limits.prod.lift a₁ (s₁ ≫ r ≫ ext' ≫ ι) =
                  T₁.arrow ≫ Limits.prod.map (𝟙 B) (r ≫ ext' ≫ ι) := by
                rw [ha]
                apply Limits.prod.hom_ext <;> simp
              rw [hcomp, Category.assoc, hle]
            let k : (T₁ : C) ⟶ Limits.prod BB (S : C) :=
              Limits.prod.lift (Limits.prod.lift a₁ (s₁ ≫ b)) s₁
            have hk_sing := congrArg (k ≫ ·) hsingle_val
            have hk_true : k ≫ 𝒞.trueConst (Limits.prod BB (S : C)) = 𝒞.trueConst (T₁ : C) :=
              𝒞.comp_trueConst k
            rw [hk_true] at hk_sing
            have hsub1 : k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι) ≫
                Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd =
                Limits.prod.lift a₁ (s₁ ≫ r ≫ ext' ≫ ι) := by
              apply Limits.prod.hom_ext <;> simp [k]
            have hsub2 : k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι) ≫
                Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd =
                s₁ ≫ Limits.prod.lift b (r ≫ ext' ≫ ι) := by
              apply Limits.prod.hom_ext <;> simp [k]
            have hsub3 : k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι) ≫ Limits.prod.fst =
                Limits.prod.lift a₁ (s₁ ≫ b) := by
              apply Limits.prod.hom_ext <;> simp [k]
            have hk_eq : k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι) ≫ singleVal =
                Limits.prod.lift
                  (Limits.prod.lift (𝒞.trueConst (T₁ : C)) (𝒞.trueConst (T₁ : C)) ≫ 𝒞.conjHom)
                  (Limits.prod.lift a₁ (s₁ ≫ b) ≫ 𝒞.eqPred B) ≫ 𝒞.impHom := by
              dsimp only [singleVal, mem₁, mem₂, eq₁₂, π₁, π₂, πP]
              rw [← Category.assoc, ← Category.assoc]
              have hinner : (k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι)) ≫
                  Limits.prod.lift
                    (Limits.prod.lift
                      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ ev)
                      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫ ev) ≫
                      𝒞.conjHom)
                    (Limits.prod.fst ≫ 𝒞.eqPred B) =
                  Limits.prod.lift
                    (Limits.prod.lift (𝒞.trueConst (T₁ : C)) (𝒞.trueConst (T₁ : C)) ≫ 𝒞.conjHom)
                    (Limits.prod.lift a₁ (s₁ ≫ b) ≫ 𝒞.eqPred B) := by
                apply Limits.prod.hom_ext
                · simp only [Limits.prod.comp_lift, Limits.prod.lift_fst]
                  have hconj : (k ≫ Limits.prod.map (𝟙 BB) (r ≫ ext' ≫ ι)) ≫
                      Limits.prod.lift
                        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ ev)
                        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫
                          ev) =
                      Limits.prod.lift (𝒞.trueConst (T₁ : C)) (𝒞.trueConst (T₁ : C)) := by
                    apply Limits.prod.hom_ext
                    · simp only [Limits.prod.comp_lift, Limits.prod.lift_fst]
                      rw [← Category.assoc, Category.assoc k, hsub1, hT1]
                    · simp only [Limits.prod.comp_lift, Limits.prod.lift_snd]
                      rw [← Category.assoc, Category.assoc k, hsub2, Category.assoc, hmem_S,
                        𝒞.comp_trueConst]
                  rw [← Category.assoc, hconj]
                · simp only [Limits.prod.comp_lift, Limits.prod.lift_snd]
                  rw [← Category.assoc, Category.assoc k, hsub3]
              rw [hinner]
            rw [hk_eq, 𝒞.conjHom_idem, ← 𝒞.predEquiv_le_iff_impHom, 𝒞.predEquiv_trueConst,
              top_le_iff] at hk_sing
            have heq_a1 : Limits.prod.lift a₁ (s₁ ≫ b) ≫ 𝒞.eqPred B = 𝒞.trueConst (T₁ : C) :=
              (𝒞.predEquiv (T₁ : C)).injective (hk_sing.trans (𝒞.predEquiv_trueConst _).symm)
            have ha1_sb : a₁ = s₁ ≫ b := (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp heq_a1
            rw [𝒞.le_predEquiv_iff]
            have ha : T₁.arrow = Limits.prod.lift a₁ s₁ := by
              apply Limits.prod.hom_ext <;> simp [a₁, s₁]
            rw [ha, ← Category.assoc, Limits.prod.lift_map, Category.comp_id, ← ha1_sb]
            have hdiag : Limits.prod.lift a₁ a₁ = a₁ ≫ Limits.diag B := by
              apply Limits.prod.hom_ext <;> simp
            rw [hdiag, Category.assoc, Subobject.Classifier.eqPred_def,
              (𝒞.isPullback (Limits.diag B)).w, ← Category.assoc,
              Subsingleton.elim (a₁ ≫ 𝒞.χ₀ B) (𝒞.χ₀ (T₁ : C)),
              Subobject.Classifier.trueConst_def]
          · let a₂ : (T₂ : C) ⟶ B := T₂.arrow ≫ Limits.prod.fst
            let s₂ : (T₂ : C) ⟶ (S : C) := T₂.arrow ≫ Limits.prod.snd
            have hT2 : T₂ ≤ T₂ := le_rfl
            rw [𝒞.le_predEquiv_iff] at hT2
            have ha : T₂.arrow = Limits.prod.lift a₂ s₂ := by
              apply Limits.prod.hom_ext <;> simp [a₂, s₂]
            have heq_a2 : Limits.prod.lift a₂ (s₂ ≫ b) ≫ 𝒞.eqPred B = 𝒞.trueConst (T₂ : C) := by
              simpa [ha, Category.assoc, Limits.prod.lift_map, Category.comp_id] using hT2
            have ha2_sb : a₂ = s₂ ≫ b := (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp heq_a2
            rw [𝒞.le_predEquiv_iff, ha, ← Category.assoc, Limits.prod.lift_map, Category.comp_id,
              ha2_sb]
            have hcomp : Limits.prod.lift (s₂ ≫ b) (s₂ ≫ r ≫ ext' ≫ ι) =
                s₂ ≫ Limits.prod.lift b (r ≫ ext' ≫ ι) := by
              apply Limits.prod.hom_ext <;> simp
            rw [hcomp, Category.assoc, hmem_S, 𝒞.comp_trueConst]
        have hr_ext : r ≫ ext' = b ≫ eta := by
          rw [← cancel_mono ι]
          calc
            (r ≫ ext') ≫ ι = r ≫ ext' ≫ ι := Category.assoc _ _ _
            _ = b ≫ P.singleton := hg_sing
            _ = b ≫ (eta ≫ ι) := by rw [heta_ι]
            _ = (b ≫ eta) ≫ ι := (Category.assoc _ _ _).symm
        let u : (S : C) ⟶ U := hext'.lift r b hr_ext
        refine Subobject.le_mk_of_comm u ?_
        apply Limits.prod.hom_ext
        · simp [u, b]
        · simp [u, r]
      · rw [show S = 𝒞.predEquiv (Limits.prod B R) (Limits.prod.map (𝟙 B) (ext' ≫ ι) ≫ ev) from
          powerObject_relEquiv_eq_predEquiv 𝒞 B (ext' ≫ ι)]
        rw [𝒞.mk_le_predEquiv_iff]
        have hcomp : Limits.prod.lift f m ≫ Limits.prod.map (𝟙 B) (ext' ≫ ι) =
            (f ≫ Limits.diag B) ≫ Limits.prod.map (𝟙 B) P.singleton := by
          have hm_eq : m ≫ ext' ≫ ι = f ≫ P.singleton := by
            rw [← Category.assoc, hext'.w, Category.assoc, heta_ι]
          apply Limits.prod.hom_ext <;> simp [hm_eq]
        rw [← Category.assoc, hcomp, Category.assoc, Category.assoc, hsing,
          Subobject.Classifier.eqPred_def, (𝒞.isPullback (Limits.diag B)).w, ← Category.assoc,
          Subsingleton.elim (f ≫ 𝒞.χ₀ B) (𝒞.χ₀ U), Subobject.Classifier.trueConst_def] }

/-- Classifier object of `𝒞.partialMapClassifier B` is an equalizer inside `(𝒞.powerObject B).obj`.
-/
theorem Subobject.Classifier.partialMapClassifier_classifier_mono_to_powerObject
    (𝒞 : Subobject.Classifier C) [∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint]
    (B : C) :
    ∃ ι : (𝒞.partialMapClassifier B).classifier ⟶ (𝒞.powerObject B).obj, Mono ι := by
  dsimp only [Subobject.Classifier.partialMapClassifier]
  exact ⟨equalizer.ι _ _, inferInstance⟩

/-- In any elementary topos `C`, every object `B : C` admits a partial map classifier. -/
theorem IsElementaryTopos.partialMapClassifier {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] (B : C) : Nonempty (PartialMapClassifier B) :=
  ⟨HasSubobjectClassifier.exists_classifier.some.partialMapClassifier B⟩

end ElementaryToposPartialMap

/-! ### 3. Subobject Classifiers on Slice Categories -/

section SliceSubobjectClassifier

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Given a subobject classifier `𝒞 : Subobject.Classifier C` and base object `P : C`, the slice
category `Over P` admits a canonical subobject classifier with terminal domain `Over.mk (𝟙 P)`,
truth-value object `Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P` (isomorphic to `(Over.star P).obj
𝒞.Ω`), and truth arrow `⟨𝟙 P, 𝒞.trueConst P⟩`. -/
@[expose]
def Subobject.Classifier.over (𝒞 : Subobject.Classifier C) (P : C) :
    Subobject.Classifier (Over P) :=
  let Ωover : Over P := Over.mk (Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P)
  let truthOver : Over.mk (𝟙 P) ⟶ Ωover :=
    Over.homMk (Limits.prod.lift (𝟙 P) (𝒞.χ₀ P ≫ 𝒞.truth)) (by simp [Ωover])
  Subobject.Classifier.mkOfTerminalΩ₀
    (Over.mk (𝟙 P))
    Over.mkIdTerminal
    Ωover
    truthOver
    (fun {U X} m _ ↦
      (Over.homMk (Limits.prod.lift X.hom (𝒞.χ m.left)) (by simp [Ωover]) : X ⟶ Ωover))
    (fun {U X} m _ ↦ by
      have hw : m ≫ (Over.homMk (Limits.prod.lift X.hom (𝒞.χ m.left))
            (by simp [Ωover]) : X ⟶ Ωover) =
          Over.mkIdTerminal.from U ≫ truthOver := by
        ext
        apply Limits.prod.hom_ext
        · simp [truthOver, Over.w m]
        · simp only [truthOver, Over.comp_left, Over.homMk_left, Category.assoc,
            Limits.prod.lift_snd, Over.mkIdTerminal_from_left, (𝒞.isPullback m.left).w]
          rw [← Category.assoc, Subsingleton.elim (U.hom ≫ 𝒞.χ₀ P) (𝒞.χ₀ U.left)]
      refine IsPullback.of_isLimit' ⟨hw⟩ ?_
      refine Limits.isLimitOfIsLimitPullbackConeMap (Over.forget P) _ ?_
      refine PullbackCone.IsLimit.mk _
        (fun c ↦ (𝒞.isPullback m.left).lift c.fst (𝒞.χ₀ c.pt) (by
          have hc2 := c.condition =≫ Limits.prod.snd
          simp only [Over.forget_map, Over.homMk_left, truthOver, Category.assoc,
            Limits.prod.lift_snd] at hc2
          rw [hc2, ← Category.assoc, Subsingleton.elim (c.snd ≫ 𝒞.χ₀ P) (𝒞.χ₀ c.pt)]))
        (fun c ↦ (𝒞.isPullback m.left).lift_fst _ _ _)
        (fun c ↦ by
          have hc1 := c.condition =≫ Limits.prod.fst
          simp only [Over.forget_map, Over.homMk_left, truthOver, Category.assoc,
            Limits.prod.lift_fst] at hc1
          have hm_eq : (Over.forget P).map (Over.mkIdTerminal.from U) = U.hom := by simp
          rw [hm_eq, ← Over.w m, ← Category.assoc, (𝒞.isPullback m.left).lift_fst, hc1]
          simp)
        (fun c k hk1 _ ↦ (cancel_mono m.left).mp
          (hk1.trans ((𝒞.isPullback m.left).lift_fst _ _ _).symm)))
    (fun {U X} m _ χ' hχ' ↦ by
      have hfor := (Over.forget P).map_isPullback hχ'
      ext
      apply Limits.prod.hom_ext
      · simp only [Over.homMk_left, Limits.prod.lift_fst]
        exact Over.w χ'
      · simp only [Over.homMk_left, Limits.prod.lift_snd]
        refine 𝒞.uniq m.left (χ₀' := 𝒞.χ₀ U.left) ?_
        have hw : m.left ≫ χ'.left ≫ Limits.prod.snd = 𝒞.χ₀ U.left ≫ 𝒞.truth := by
          have h1 := hfor.w =≫ Limits.prod.snd
          simp only [Over.forget_map, truthOver, Over.homMk_left, Category.assoc,
            Limits.prod.lift_snd, Over.mkIdTerminal_from_left] at h1
          rw [h1, ← Category.assoc, Subsingleton.elim (U.hom ≫ 𝒞.χ₀ P) (𝒞.χ₀ U.left)]
        refine IsPullback.of_isLimit' ⟨hw⟩ ?_
        refine PullbackCone.IsLimit.mk _
          (fun c ↦ hfor.lift c.fst (c.fst ≫ X.hom) (by
            apply Limits.prod.hom_ext
            · simp only [truthOver, Over.forget_map, Over.homMk_left, Category.assoc,
                Limits.prod.lift_fst]
              rw [show χ'.left ≫ Limits.prod.fst = X.hom from Over.w χ']
              simp
            · have hc := c.condition
              simp only [truthOver, Over.forget_map, Over.homMk_left, Category.assoc,
                Limits.prod.lift_snd] at hc ⊢
              rw [hc, ← Category.assoc, Subsingleton.elim c.snd ((c.fst ≫ X.hom) ≫ 𝒞.χ₀ P),
                Category.assoc]))
          (fun c ↦ hfor.lift_fst _ _ _)
          (fun c ↦ Subsingleton.elim _ _)
          (fun c k hk1 _ ↦ (cancel_mono m.left).mp
            (hk1.trans (hfor.lift_fst _ _ _).symm)))

/-- Terminal domain `Ω₀` of `𝒞.over P` is `Over.mk (𝟙 P)`. -/
@[simp, grind =]
theorem Subobject.Classifier.over_Ω₀ (𝒞 : Subobject.Classifier C) (P : C) :
    (𝒞.over P).Ω₀ = Over.mk (𝟙 P) := by rfl

/-- Truth-value object `Ω` of `𝒞.over P` is `Over.mk (Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P)`. -/
@[simp, grind =]
theorem Subobject.Classifier.over_Ω (𝒞 : Subobject.Classifier C) (P : C) :
    (𝒞.over P).Ω = Over.mk (Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P) := by rfl

/-- Truth morphism of `𝒞.over P`. -/
@[simp, grind =]
theorem Subobject.Classifier.over_truth (𝒞 : Subobject.Classifier C) (P : C) :
    (𝒞.over P).truth =
      (Over.homMk (Limits.prod.lift (𝟙 P) (𝒞.χ₀ P ≫ 𝒞.truth)) (by simp) :
        Over.mk (𝟙 P) ⟶ Over.mk (Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P)) := by rfl

/-- Terminal morphism `χ₀` of `𝒞.over P`. -/
@[simp, grind =]
theorem Subobject.Classifier.over_χ₀ (𝒞 : Subobject.Classifier C) (P : C) (U : Over P) :
    (𝒞.over P).χ₀ U = Over.mkIdTerminal.from U := by rfl

/-- Characteristic morphism of `m : U ⟶ X` in `𝒞.over P`. -/
@[simp, grind =]
theorem Subobject.Classifier.over_χ (𝒞 : Subobject.Classifier C) (P : C)
    {U X : Over P} (m : U ⟶ X) [Mono m] :
    (𝒞.over P).χ m =
      (Over.homMk (Limits.prod.lift X.hom (𝒞.χ m.left)) (by simp) :
        X ⟶ Over.mk (Limits.prod.fst : Limits.prod P 𝒞.Ω ⟶ P)) := by rfl

/-- Canonical subobject classifier on the slice category `Over P` induced by
`[HasSubobjectClassifier C]`. -/
def Over.subobjectClassifier [HasSubobjectClassifier C] (P : C) : Subobject.Classifier (Over P) :=
  HasSubobjectClassifier.exists_classifier.some.over P

/-- Definitional unfolding of `Over.subobjectClassifier P`. -/
theorem Over.subobjectClassifier_def [HasSubobjectClassifier C] (P : C) :
    Over.subobjectClassifier P = HasSubobjectClassifier.exists_classifier.some.over P := by rfl

/-- Truth-value object `(Over.subobjectClassifier P).Ω` is canonically isomorphic to
`(Over.star P).obj (HasSubobjectClassifier.Ω C)`. -/
def Over.subobjectClassifierΩIsoStar [HasSubobjectClassifier C] (P : C) :
    (Over.subobjectClassifier P).Ω ≅ (Over.star P).obj (HasSubobjectClassifier.Ω C) :=
  eqToIso (by rw [Over.subobjectClassifier_def, Subobject.Classifier.over_Ω]) ≪≫
    (Over.isoMk (Iso.refl _) (by
      change 𝟙 ((Over.star P).obj (HasSubobjectClassifier.Ω C)).left ≫
          ((Over.star P).obj (HasSubobjectClassifier.Ω C)).hom = Limits.prod.fst
      exact (Category.id_comp _).trans (Over.star_obj_hom P _)) :
      Over.mk (Limits.prod.fst : Limits.prod P (HasSubobjectClassifier.Ω C) ⟶ P) ≅
        (Over.star P).obj (HasSubobjectClassifier.Ω C))

/-- Any slice category `Over P` of a category with finite limits and a subobject classifier admits a
subobject classifier. -/
theorem Over.hasSubobjectClassifier [HasSubobjectClassifier C] (P : C) :
    HasSubobjectClassifier (Over P) :=
  ⟨⟨Over.subobjectClassifier P⟩⟩

end SliceSubobjectClassifier

/-! ### 4. Exponentiable Morphisms and Local Cartesian Closure -/

section ExponentiableAndLCC

variable {C : Type u} [Category.{v} C]

/-- Chosen pullbacks along any morphism `f : Y ⟶ X` in a category with finite limits. -/
@[instance_reducible]
def IsElementaryTopos.chosenPullbacksAlong [HasFiniteLimits C] {Y X : C} (f : Y ⟶ X) :
    ChosenPullbacksAlong f :=
  ChosenPullbacksAlong.ofHasPullbacksAlong f

/-- Definitional unfolding of `IsElementaryTopos.chosenPullbacksAlong f`. -/
theorem IsElementaryTopos.chosenPullbacksAlong_def [HasFiniteLimits C] {Y X : C} (f : Y ⟶ X) :
    IsElementaryTopos.chosenPullbacksAlong f = ChosenPullbacksAlong.ofHasPullbacksAlong f := by
  rfl

private lemma pullback_map_comp_fst {Y X : C} {p : Y ⟶ X} [ChosenPullbacksAlong p]
    {A' A : Over X} (f : A' ⟶ A) :
    ((ChosenPullbacksAlong.pullback p).map f).left ≫ ChosenPullbacksAlong.fst A.hom p =
      ChosenPullbacksAlong.fst A'.hom p ≫ f.left := by
  have h := congrArg Over.Hom.left
    ((ChosenPullbacksAlong.mapPullbackAdj p).counit.naturality f)
  exact h

/-- Every morphism `p : Y ⟶ X` with chosen pullbacks in an elementary topos `C` is exponentiable:
for each `B : Over Y`, the pushforward `B^p` is constructed as a pullback inside `Over X` of
`R_Y(qtilde) : R_Y(B̃) ⟶ R_Y(Ỹ)` along the exponential transpose of the partial map
`(⟨𝟙 Y, p⟩, 𝟙 Y) : Y ⟶ Y × X`. -/
@[instance_reducible]
def IsElementaryTopos.exponentiableMorphism [IsElementaryTopos C] {Y X : C}
    (p : Y ⟶ X) [ChosenPullbacksAlong p] : ExponentiableMorphism p :=
  let PY : PartialMapClassifier Y := (IsElementaryTopos.partialMapClassifier Y).some
  let adjY := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj Y)
  let RY := (Limits.prod.functor.obj Y).rightAdjoint
  let gp : Y ⟶ Limits.prod Y X := Limits.prod.lift (𝟙 Y) p
  have hmono_gp : Mono gp := mono_of_mono_fac (Limits.prod.lift_fst (𝟙 Y) p)
  let σ : Limits.prod Y X ⟶ PY.classifier := PY.ext gp (𝟙 Y)
  let σsharp : X ⟶ RY.obj PY.classifier := adjY.homEquiv X PY.classifier σ
  let pushObj : Over Y → Over X := fun B ↦
    let PB : PartialMapClassifier B.left := (IsElementaryTopos.partialMapClassifier B.left).some
    let qtilde : PB.classifier ⟶ PY.classifier := PY.ext PB.eta B.hom
    Over.mk (Limits.pullback.snd (RY.map qtilde) σsharp)
  let embedA : ∀ (A : Over X),
      ChosenPullbacksAlong.pullbackObj A.hom p ⟶ Limits.prod Y A.left :=
    fun A ↦ Limits.prod.lift (ChosenPullbacksAlong.snd A.hom p)
      (ChosenPullbacksAlong.fst A.hom p)
  have hmono_embedA : ∀ (A : Over X), Mono (embedA A) := fun A ↦
    ⟨fun {W} u v huv ↦ ChosenPullbacksAlong.hom_ext A.hom p
      (by simpa [embedA] using huv =≫ Limits.prod.snd)
      (by simpa [embedA] using huv =≫ Limits.prod.fst)⟩
  have hpb_gp : ∀ (A : Over X),
      IsPullback (embedA A) (ChosenPullbacksAlong.snd A.hom p)
        (Limits.prod.map (𝟙 Y) A.hom) gp := fun A ↦ by
    have hw : embedA A ≫ Limits.prod.map (𝟙 Y) A.hom =
        ChosenPullbacksAlong.snd A.hom p ≫ gp := by
      apply Limits.prod.hom_ext
      · simp [embedA, gp]
      · simp [embedA, gp, ChosenPullbacksAlong.condition]
    refine IsPullback.of_isLimit' ⟨hw⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ ChosenPullbacksAlong.lift (f := A.hom) (g := p)
        (c.fst ≫ Limits.prod.snd) (c.fst ≫ Limits.prod.fst)
        (by
          have hc1 := c.condition =≫ Limits.prod.fst
          have hc2 := c.condition =≫ Limits.prod.snd
          simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id, Limits.prod.map_snd,
            gp, Limits.prod.lift_fst, Limits.prod.lift_snd] at hc1 hc2
          rw [Category.assoc, hc2, ← hc1, Category.assoc]))
      (fun c ↦ by
        apply Limits.prod.hom_ext <;> simp [embedA])
      (fun c ↦ by
        have hc1 := c.condition =≫ Limits.prod.fst
        simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id, gp,
          Limits.prod.lift_fst] at hc1
        rw [ChosenPullbacksAlong.lift_snd (f := A.hom) (g := p) _ _ _, hc1])
      (fun c k hk1 _ ↦ by
        have _ := hmono_embedA A
        refine (cancel_mono (embedA A)).mp (hk1.trans ?_)
        apply Limits.prod.hom_ext <;> simp [embedA])
  have hpb_σ : ∀ (A : Over X),
      IsPullback (embedA A) (ChosenPullbacksAlong.snd A.hom p)
        (Limits.prod.map (𝟙 Y) A.hom ≫ σ) PY.eta := fun A ↦ by
    have hpaste := (hpb_gp A).paste_vert (PY.isPullback gp (𝟙 Y))
    rwa [Category.comp_id] at hpaste
  have hpb_map : ∀ {A' A : Over X} (f : A' ⟶ A),
      IsPullback (embedA A') ((ChosenPullbacksAlong.pullback p).map f).left
        (Limits.prod.map (𝟙 Y) f.left) (embedA A) := fun {A' A} f ↦ by
    have hw : embedA A' ≫ Limits.prod.map (𝟙 Y) f.left =
        ((ChosenPullbacksAlong.pullback p).map f).left ≫ embedA A := by
      apply Limits.prod.hom_ext
      · dsimp only [embedA]
        simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.map_fst, Category.comp_id]
        exact (Over.w ((ChosenPullbacksAlong.pullback p).map f)).symm
      · simp [embedA, pullback_map_comp_fst f]
    refine IsPullback.of_isLimit' ⟨hw⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ ChosenPullbacksAlong.lift (f := A'.hom) (g := p)
        (c.fst ≫ Limits.prod.snd) (c.fst ≫ Limits.prod.fst)
        (by
          have hc1 := c.condition =≫ Limits.prod.fst
          have hc2 := c.condition =≫ Limits.prod.snd
          simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id,
            Limits.prod.map_snd, embedA, Limits.prod.lift_fst, Limits.prod.lift_snd] at hc1 hc2
          calc
            (c.fst ≫ Limits.prod.snd) ≫ A'.hom
              = (c.fst ≫ Limits.prod.snd) ≫ f.left ≫ A.hom := by rw [← Over.w f]
            _ = (c.fst ≫ Limits.prod.snd ≫ f.left) ≫ A.hom := by simp only [Category.assoc]
            _ = (c.snd ≫ ChosenPullbacksAlong.fst A.hom p) ≫ A.hom := by rw [hc2]
            _ = c.snd ≫ ChosenPullbacksAlong.snd A.hom p ≫ p := by
                rw [Category.assoc, ChosenPullbacksAlong.condition]
            _ = (c.fst ≫ Limits.prod.fst) ≫ p := by rw [← Category.assoc, ← hc1]))
      (fun c ↦ by apply Limits.prod.hom_ext <;> simp [embedA])
      (fun c ↦ by
        apply ChosenPullbacksAlong.hom_ext A.hom p
        · rw [Category.assoc, pullback_map_comp_fst f, ← Category.assoc]
          have hc2 := c.condition =≫ Limits.prod.snd
          simpa [embedA, Category.assoc] using hc2
        · have hw_map : ((ChosenPullbacksAlong.pullback p).map f).left ≫
              ChosenPullbacksAlong.snd A.hom p = ChosenPullbacksAlong.snd A'.hom p :=
            Over.w ((ChosenPullbacksAlong.pullback p).map f)
          rw [Category.assoc, hw_map, ChosenPullbacksAlong.lift_snd (f := A'.hom) (g := p) _ _ _]
          have hc1 := c.condition =≫ Limits.prod.fst
          simpa [embedA, Category.assoc] using hc1)
      (fun c k hk1 _ ↦ by
        have _ := hmono_embedA A'
        refine (cancel_mono (embedA A')).mp (hk1.trans ?_)
        apply Limits.prod.hom_ext <;> simp [embedA])
  let toF : ∀ (A : Over X) (B : Over Y),
      ((ChosenPullbacksAlong.pullback p).obj A ⟶ B) → (A ⟶ pushObj B) := fun A B g ↦
    let PB : PartialMapClassifier B.left := (IsElementaryTopos.partialMapClassifier B.left).some
    let qtilde : PB.classifier ⟶ PY.classifier := PY.ext PB.eta B.hom
    let _ := hmono_embedA A
    let h : Limits.prod Y A.left ⟶ PB.classifier := PB.ext (embedA A) g.left
    let hsharp : A.left ⟶ RY.obj PB.classifier := adjY.homEquiv A.left PB.classifier h
    have hsq_p : IsPullback (embedA A) (g.left ≫ B.hom) (h ≫ qtilde) PY.eta :=
      (PB.isPullback (embedA A) g.left).paste_vert (PY.isPullback PB.eta B.hom)
    have hsq_p' : IsPullback (embedA A) (ChosenPullbacksAlong.snd A.hom p)
        (h ≫ qtilde) PY.eta := by
      rwa [Over.w g] at hsq_p
    have hq : h ≫ qtilde = Limits.prod.map (𝟙 Y) A.hom ≫ σ :=
      (PY.uniq (embedA A) (ChosenPullbacksAlong.snd A.hom p) hsq_p').trans
        (PY.uniq (embedA A) (ChosenPullbacksAlong.snd A.hom p) (hpb_σ A)).symm
    have hsharp_sq : hsharp ≫ RY.map qtilde = A.hom ≫ σsharp := by
      dsimp only [hsharp, σsharp]
      rw [← adjY.homEquiv_naturality_right, hq, ← prod_functor_map_eq,
        adjY.homEquiv_naturality_left]
    Over.homMk (Limits.pullback.lift hsharp A.hom hsharp_sq) (by simp [pushObj])
  let e : ∀ (A : Over X) (B : Over Y),
      ((ChosenPullbacksAlong.pullback p).obj A ⟶ B) ≃ (A ⟶ pushObj B) := fun A B ↦
    let PB : PartialMapClassifier B.left := (IsElementaryTopos.partialMapClassifier B.left).some
    let qtilde : PB.classifier ⟶ PY.classifier := PY.ext PB.eta B.hom
    let _ := hmono_embedA A
    let invF : (A ⟶ pushObj B) → ((ChosenPullbacksAlong.pullback p).obj A ⟶ B) := fun φ ↦
      let hsharp : A.left ⟶ RY.obj PB.classifier :=
        φ.left ≫ Limits.pullback.fst (RY.map qtilde) σsharp
      let h : Limits.prod Y A.left ⟶ PB.classifier :=
        (adjY.homEquiv A.left PB.classifier).symm hsharp
      have hsharp_sq : hsharp ≫ RY.map qtilde = A.hom ≫ σsharp := by
        dsimp only [hsharp]
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
          show φ.left ≫ Limits.pullback.snd (RY.map qtilde) σsharp = A.hom from Over.w φ]
      have hq : h ≫ qtilde = Limits.prod.map (𝟙 Y) A.hom ≫ σ := by
        dsimp only [h]
        rw [← adjY.homEquiv_naturality_right_symm, hsharp_sq,
          adjY.homEquiv_naturality_left_symm, prod_functor_map_eq]
        simp [σsharp]
      have hmhq : (embedA A ≫ h) ≫ qtilde = ChosenPullbacksAlong.snd A.hom p ≫ PY.eta := by
        rw [Category.assoc, hq, (hpb_σ A).w]
      let g0 : ChosenPullbacksAlong.pullbackObj A.hom p ⟶ B.left :=
        (PY.isPullback PB.eta B.hom).lift (embedA A ≫ h)
          (ChosenPullbacksAlong.snd A.hom p) hmhq
      Over.homMk g0 ((PY.isPullback PB.eta B.hom).lift_snd _ _ _)
    { toFun := toF A B
      invFun := invF
      left_inv := fun g ↦ by
        ext
        dsimp only [invF, toF]
        change (PY.isPullback PB.eta B.hom).lift _ _ _ = g.left
        refine (PY.isPullback PB.eta B.hom).hom_ext ?_ ?_
        · rw [(PY.isPullback PB.eta B.hom).lift_fst]
          change embedA A ≫ (adjY.homEquiv A.left PB.classifier).symm
              (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst (RY.map qtilde) σsharp) =
            g.left ≫ PB.eta
          rw [Limits.pullback.lift_fst, Equiv.symm_apply_apply, PB.comm]
        · rw [(PY.isPullback PB.eta B.hom).lift_snd]
          exact (Over.w g).symm
      right_inv := fun φ ↦ by
        let hsharp : A.left ⟶ RY.obj PB.classifier :=
          φ.left ≫ Limits.pullback.fst (RY.map qtilde) σsharp
        let h : Limits.prod Y A.left ⟶ PB.classifier :=
          (adjY.homEquiv A.left PB.classifier).symm hsharp
        have hsharp_sq : hsharp ≫ RY.map qtilde = A.hom ≫ σsharp := by
          dsimp only [hsharp]
          rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
            show φ.left ≫ Limits.pullback.snd (RY.map qtilde) σsharp = A.hom from Over.w φ]
        have hq : h ≫ qtilde = Limits.prod.map (𝟙 Y) A.hom ≫ σ := by
          dsimp only [h]
          rw [← adjY.homEquiv_naturality_right_symm, hsharp_sq,
            adjY.homEquiv_naturality_left_symm, prod_functor_map_eq]
          simp [σsharp]
        have hmhq : (embedA A ≫ h) ≫ qtilde = ChosenPullbacksAlong.snd A.hom p ≫ PY.eta := by
          rw [Category.assoc, hq, (hpb_σ A).w]
        let g0 : ChosenPullbacksAlong.pullbackObj A.hom p ⟶ B.left :=
          (PY.isPullback PB.eta B.hom).lift (embedA A ≫ h)
            (ChosenPullbacksAlong.snd A.hom p) hmhq
        have hsq_outer : IsPullback (embedA A) (g0 ≫ B.hom) (h ≫ qtilde) PY.eta := by
          rw [(PY.isPullback PB.eta B.hom).lift_snd _ _ hmhq, hq]
          exact hpb_σ A
        have hsq_top : IsPullback (embedA A) g0 h PB.eta :=
          hsq_outer.of_bot ((PY.isPullback PB.eta B.hom).lift_fst _ _ _).symm
            (PY.isPullback PB.eta B.hom)
        have hext_eq_h : PB.ext (embedA A) g0 = h :=
          (PB.uniq (embedA A) g0 hsq_top).symm
        ext
        apply Limits.pullback.hom_ext
        · dsimp only [toF, invF]
          change Limits.pullback.lift _ A.hom _ ≫
              Limits.pullback.fst (RY.map qtilde) σsharp =
            φ.left ≫ Limits.pullback.fst (RY.map qtilde) σsharp
          rw [Limits.pullback.lift_fst]
          change adjY.homEquiv A.left PB.classifier (PB.ext (embedA A) g0) = hsharp
          rw [hext_eq_h, Equiv.apply_symm_apply]
        · dsimp only [toF, invF]
          change Limits.pullback.lift _ A.hom _ ≫
              Limits.pullback.snd (RY.map qtilde) σsharp =
            φ.left ≫ Limits.pullback.snd (RY.map qtilde) σsharp
          rw [Limits.pullback.lift_snd]
          exact (Over.w φ).symm }
  have he : ∀ (A' A : Over X) (B : Over Y) (f : A' ⟶ A)
      (g : (ChosenPullbacksAlong.pullback p).obj A ⟶ B),
      e A' B ((ChosenPullbacksAlong.pullback p).map f ≫ g) = f ≫ e A B g := by
    intro A' A B f g
    let PB : PartialMapClassifier B.left := (IsElementaryTopos.partialMapClassifier B.left).some
    let _ := hmono_embedA A'
    let _ := hmono_embedA A
    have hpb_comp : PB.ext (embedA A') (((ChosenPullbacksAlong.pullback p).map f).left ≫ g.left) =
        Limits.prod.map (𝟙 Y) f.left ≫ PB.ext (embedA A) g.left := by
      symm
      exact PB.uniq (embedA A') (((ChosenPullbacksAlong.pullback p).map f).left ≫ g.left)
        ((hpb_map f).paste_vert (PB.isPullback (embedA A) g.left))
    dsimp only [e, Equiv.coe_fn_mk, toF]
    ext
    apply Limits.pullback.hom_ext
    · change Limits.pullback.lift _ A'.hom _ ≫ Limits.pullback.fst (RY.map _) σsharp =
        (f.left ≫ Limits.pullback.lift _ A.hom _) ≫ Limits.pullback.fst (RY.map _) σsharp
      rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst, Over.comp_left]
      dsimp only [PB] at hpb_comp
      rw [hpb_comp, ← prod_functor_map_eq, adjY.homEquiv_naturality_left]
    · change Limits.pullback.lift _ A'.hom _ ≫ Limits.pullback.snd (RY.map _) σsharp =
        (f.left ≫ Limits.pullback.lift _ A.hom _) ≫ Limits.pullback.snd (RY.map _) σsharp
      rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
      exact (Over.w f).symm
  { pushforward := Adjunction.rightAdjointOfEquiv (e := e) he
    pullbackPushforwardAdj := Adjunction.adjunctionOfEquivRight (e := e) he }

/-- Every elementary topos with chosen pullbacks is locally Cartesian closed. -/
theorem IsElementaryTopos.isLocallyCartesianClosed [IsElementaryTopos C] [ChosenPullbacks C] :
    PaperLib.CategoryTheory.IsLocallyCartesianClosed C :=
  PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mpr fun {_ _} f ↦
    (IsElementaryTopos.exponentiableMorphism f).pullbackPushforwardAdj.isLeftAdjoint

end ExponentiableAndLCC

/-! ### 5. The Fundamental Theorem of Topos Theory and Nontrivial Slice Witness -/

section FundamentalTheorem

variable {C : Type u} [Category.{v} C]

/-- **Fundamental Theorem of Topos Theory**: for every elementary topos `C` and every object
`P : C`, the slice category `Over P` is again an elementary topos. -/
theorem IsElementaryTopos.over [IsElementaryTopos C] (P : C) :
    IsElementaryTopos (Over P) := by
  let instCP : ChosenPullbacks C := fun {_ _} f ↦ IsElementaryTopos.chosenPullbacksAlong f
  let instCMC : CartesianMonoidalCategory (Over P) :=
    @ChosenPullbacksAlong.cartesianMonoidalCategoryOver C _ instCP P
  let instExp : ∀ {A : C} (p : A ⟶ P), ExponentiableMorphism p :=
    fun {_} p ↦ @IsElementaryTopos.exponentiableMorphism C _ _ _ _ p (@instCP _ _ p)
  let instMC : MonoidalClosed (Over P) :=
    @PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver C _ instCP P instExp
  exact @IsElementaryTopos.ofCartesianClosed (Over P) _ _ instCMC instMC
    (Over.hasSubobjectClassifier P)

/-- `IsElementaryTopos` instance on every slice category `Over P` of an elementary topos `C`. -/
instance Over.instIsElementaryTopos [IsElementaryTopos C] (P : C) :
    IsElementaryTopos (Over P) :=
  IsElementaryTopos.over P

/-- Nontrivial witness: the slice category `Over (Bool : Type 0)` of sets over the two-element type
`Bool` is an elementary topos. -/
theorem Over.isElementaryTopos_bool_witness : IsElementaryTopos (Over (Bool : Type 0)) :=
  inferInstance

end FundamentalTheorem

end CategoryTheory
