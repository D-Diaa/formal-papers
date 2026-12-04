module

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Order.Heyting.Hom

import Mathlib.CategoryTheory.Subobject.Types

/-!
# Elementary Toposes, Internal Heyting Algebras, and Lawvere–Tierney Topologies

This module develops the foundational categorical logic of subobject classifiers, regular
monomorphisms, Cartesian closure, impredicative internal Heyting algebras on the subobject
classifier `Ω`, and Lawvere–Tierney topologies in elementary toposes, built directly on canonical
`Mathlib` and `PaperLib` interfaces under standard Lean axioms:

1. **Subobject classifiers and subobject classification**:
   `SubobjectClassifier`, `characteristicMorphism_unique`, `characteristicMorphism_iff_isPullback`,
   `characteristicMorphism_eq_iff_subobject_eq`, the classification bijection
   `subobjectEquivHomOmega : Subobject X ≃ (X ⟶ 𝒞.Ω)`, and canonical uniqueness up to isomorphism
   `subobjectClassifierUniqueUpToIso`.
2. **Regular monomorphisms and balancedness**:
   `monoIsEqualizerCharacteristic` (exhibiting every monomorphism `m` as the equalizer of `𝒞.χ m`
   and `𝒞.trueConst X`), `isRegularMono_of_mono_of_hasSubobjectClassifier`,
   `balanced_of_hasSubobjectClassifier`, `topos_mono_isRegular_balanced`, and
   `isIso_of_mono_epi_of_topos`.
3. **Elementary toposes, Cartesian closure, and power objects**:
   `isElementaryTopos_of_cartesianClosed_classifier`, `powerObjectOfClassifier`,
   `powerObjectObjIsoExp : (𝒞.powerObject X).obj ≅ (X ⟹ 𝒞.Ω)`,
   `expOmegaRelEquiv : (A ⟶ (B ⟹ 𝒞.Ω)) ≃ Subobject (B ⊗ A)`, and `powerObjectUniqueUpToIso`.
4. **Impredicative internal Heyting algebra on `Ω`**:
   coproduct-free impredicative bottom `impredicativeBot` and join `impredicativeSup` in any
   elementary topos, the value-coupled structure `InternalHeytingAlgebra 𝒞`, the canonical
   instance `internalHeytingAlgebra_on_omega`, induced Heyting algebra structures
   `H.heytingAlgebraSubobject` and `H.heytingAlgebraHomOmega`, order isomorphism
   `H.subobjectEquivHomOmegaOrderIso`, pullback/precomposition Heyting homomorphisms
   `H.pullbackHeytingHom` and `H.precompHeytingHom`, and internal algebraic laws on `Ω`.
5. **Lawvere–Tierney topologies and universal closure operators**:
   `LawvereTierneyTopology`, `UniversalClosureOperator`, the canonical order isomorphism
   `lawvereTierney_universalClosure_bijection`, `LawvereTierneyTopology.IsDenseSubobject`,
   `LawvereTierneyTopology.IsClosedSubobject`, and `doubleNegTopology`.
6. **Non-vacuity and sharpness witnesses**:
   explicit realizations in `Type u` and the Sierpiński presheaf topos `(Fin 2)ᵒᵖ ⥤ Type 0`
   (including failure of excluded middle), non-topology endomorphisms of `Ω`, and failure of both
   balancedness and subobject classification in `Fin 2`.
-/

public section

universe v u

namespace CategoryTheory
namespace AccessibleTopos

open Category Limits MonoidalCategory CartesianMonoidalCategory CartesianClosed
open scoped MonoidalCategory

/-! ### 1. Subobject Classifiers and Subobject Classification -/

section SubobjectClassification

/-- A subobject classifier in a category `C`, re-exporting `CategoryTheory.Subobject.Classifier`. -/
abbrev SubobjectClassifier (C : Type u) [Category.{v} C] :=
  CategoryTheory.Subobject.Classifier C

/-- Uniqueness of the characteristic morphism: any morphism `χ' : X ⟶ 𝒞.Ω` fitting into a pullback
square with `m : U ⟶ X` and `𝒞.truth` equals `𝒞.χ m`. -/
theorem characteristicMorphism_unique {C : Type u} [Category.{v} C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m]
    {χ₀' : U ⟶ 𝒞.Ω₀} {χ' : X ⟶ 𝒞.Ω}
    (h : IsPullback m χ₀' χ' 𝒞.truth) : χ' = 𝒞.χ m :=
  𝒞.uniq m h

/-- A morphism `φ : X ⟶ 𝒞.Ω` equals the characteristic morphism `𝒞.χ m` if and only if `m`,
`𝒞.χ₀ U`, `φ`, and `𝒞.truth` form a pullback square. -/
theorem characteristicMorphism_iff_isPullback {C : Type u} [Category.{v} C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m] (φ : X ⟶ 𝒞.Ω) :
    φ = 𝒞.χ m ↔ IsPullback m (𝒞.χ₀ U) φ 𝒞.truth :=
  ⟨fun h ↦ h ▸ 𝒞.isPullback m, fun h ↦ 𝒞.uniq m h⟩

/-- The characteristic morphism of `𝒞.truth : 𝒞.Ω₀ ⟶ 𝒞.Ω` is `𝟙 𝒞.Ω`. -/
theorem χ_truth {C : Type u} [Category.{v} C] (𝒞 : SubobjectClassifier C) :
    𝒞.χ 𝒞.truth = 𝟙 𝒞.Ω := by
  symm
  refine 𝒞.uniq 𝒞.truth (χ₀' := 𝟙 𝒞.Ω₀) ?_
  simpa only [Category.id_comp, Category.comp_id] using IsPullback.of_id_snd

/-- Two monomorphisms into `X` have equal characteristic morphisms if and only if they represent
the same subobject of `X`. -/
theorem characteristicMorphism_eq_iff_subobject_eq {C : Type u} [Category.{v} C]
    [HasPullbacks C] (𝒞 : SubobjectClassifier C) {U₁ U₂ X : C}
    (m₁ : U₁ ⟶ X) [Mono m₁] (m₂ : U₂ ⟶ X) [Mono m₂] :
    𝒞.χ m₁ = 𝒞.χ m₂ ↔ Subobject.mk m₁ = Subobject.mk m₂ := by
  rw [← (𝒞.predEquiv X).apply_eq_iff_eq, 𝒞.predEquiv_χ, 𝒞.predEquiv_χ]

/-- Canonical classification bijection `Subobject X ≃ (X ⟶ 𝒞.Ω)` sending a subobject `P` to its
characteristic morphism `𝒞.χ P.arrow` and a predicate `φ : X ⟶ 𝒞.Ω` to the pullback of
`𝒞.truth_as_subobject` along `φ`. -/
@[expose]
noncomputable def subobjectEquivHomOmega {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) : Subobject X ≃ (X ⟶ 𝒞.Ω) :=
  (𝒞.predEquiv X).symm

/-- Definitional unfolding of `subobjectEquivHomOmega 𝒞 X`. -/
theorem subobjectEquivHomOmega_def {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) :
    subobjectEquivHomOmega 𝒞 X = (𝒞.predEquiv X).symm := rfl

/-- Evaluation of `subobjectEquivHomOmega 𝒞 X` on a subobject `P : Subobject X`. -/
theorem subobjectEquivHomOmega_apply {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) (P : Subobject X) :
    subobjectEquivHomOmega 𝒞 X P = 𝒞.χ P.arrow := rfl

/-- Evaluation of `(subobjectEquivHomOmega 𝒞 X).symm` on a predicate `φ : X ⟶ 𝒞.Ω`. -/
theorem subobjectEquivHomOmega_symm_apply {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) (φ : X ⟶ 𝒞.Ω) :
    (subobjectEquivHomOmega 𝒞 X).symm φ = (Subobject.pullback φ).obj 𝒞.truth_as_subobject := rfl

/-- Evaluating `subobjectEquivHomOmega 𝒞 X` on `Subobject.mk m` recovers `𝒞.χ m`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_mk {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m] :
    subobjectEquivHomOmega 𝒞 X (Subobject.mk m) = 𝒞.χ m :=
  (𝒞.predEquiv X).injective <| by rw [subobjectEquivHomOmega, Equiv.apply_symm_apply, 𝒞.predEquiv_χ]

/-- Evaluating `subobjectEquivHomOmega 𝒞 X` on `⊤ : Subobject X` recovers `𝒞.trueConst X`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_top {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) :
    subobjectEquivHomOmega 𝒞 X ⊤ = 𝒞.trueConst X :=
  𝒞.predEquiv_symm_top X

/-- Contravariant naturality of `subobjectEquivHomOmega` under subobject pullback along
`f : W ⟶ X`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_pullback {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) {W X : C} (f : W ⟶ X) (P : Subobject X) :
    subobjectEquivHomOmega 𝒞 W ((Subobject.pullback f).obj P) =
      f ≫ subobjectEquivHomOmega 𝒞 X P :=
  (𝒞.predEquiv W).injective <| by
    rw [subobjectEquivHomOmega, subobjectEquivHomOmega, Equiv.apply_symm_apply,
      𝒞.predEquiv_comp, Equiv.apply_symm_apply]

/-- Contravariant naturality of `(subobjectEquivHomOmega 𝒞 _).symm` under precomposition with
`f : W ⟶ X`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_symm_comp {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) {W X : C} (f : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    (subobjectEquivHomOmega 𝒞 W).symm (f ≫ φ) =
      (Subobject.pullback f).obj ((subobjectEquivHomOmega 𝒞 X).symm φ) :=
  𝒞.predEquiv_comp f φ

/-- `(subobjectEquivHomOmega 𝒞 𝒞.Ω₀).symm` maps `𝒞.truth` to `⊤ : Subobject 𝒞.Ω₀`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_symm_truth {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) :
    (subobjectEquivHomOmega 𝒞 𝒞.Ω₀).symm 𝒞.truth = ⊤ :=
  𝒞.predEquiv_truth

/-- `(subobjectEquivHomOmega 𝒞 X).symm` maps `𝒞.trueConst X` to `⊤ : Subobject X`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_symm_trueConst {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) (X : C) :
    (subobjectEquivHomOmega 𝒞 X).symm (𝒞.trueConst X) = ⊤ :=
  𝒞.predEquiv_trueConst X

/-- `(subobjectEquivHomOmega 𝒞 𝒞.Ω).symm` maps `𝟙 𝒞.Ω` to `𝒞.truth_as_subobject`. -/
@[simp, grind =]
theorem subobjectEquivHomOmega_symm_id {C : Type u} [Category.{v} C] [HasPullbacks C]
    (𝒞 : SubobjectClassifier C) :
    (subobjectEquivHomOmega 𝒞 𝒞.Ω).symm (𝟙 𝒞.Ω) = 𝒞.truth_as_subobject :=
  𝒞.predEquiv_id

/-- Canonical isomorphism `𝒞₁.Ω ≅ 𝒞₂.Ω` between any two subobject classifiers on `C`, intertwining
`truth` and characteristic morphisms `χ`. -/
@[expose]
noncomputable def subobjectClassifierUniqueUpToIso {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) : 𝒞₁.Ω ≅ 𝒞₂.Ω :=
  𝒞₁.uniqueUpToIso 𝒞₂

/-- Definitional unfolding of `subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂`. -/
theorem subobjectClassifierUniqueUpToIso_def {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) :
    subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂ = 𝒞₁.uniqueUpToIso 𝒞₂ := rfl

/-- The forward morphism of `subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂` is `𝒞₁.hom 𝒞₂`. -/
theorem subobjectClassifierUniqueUpToIso_hom {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) :
    (subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).hom = 𝒞₁.hom 𝒞₂ := rfl

/-- The inverse morphism of `subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂` is `𝒞₂.hom 𝒞₁`. -/
theorem subobjectClassifierUniqueUpToIso_inv {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) :
    (subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).inv = 𝒞₂.hom 𝒞₁ := rfl

/-- `subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂` intertwines characteristic morphisms `𝒞₁.χ` and
`𝒞₂.χ`. -/
@[reassoc (attr := simp), grind =]
theorem χ_comp_subobjectClassifierUniqueUpToIso_hom {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) {X Y : C} (m : X ⟶ Y) [Mono m] :
    𝒞₁.χ m ≫ (subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).hom = 𝒞₂.χ m :=
  𝒞₁.χ_comp_hom m

/-- `subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂` intertwines `𝒞₁.truth` and `𝒞₂.truth`. -/
@[reassoc (attr := simp), grind =]
theorem truth_comp_subobjectClassifierUniqueUpToIso_hom {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) :
    𝒞₁.truth ≫ (subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).hom = 𝒞₂.χ₀ 𝒞₁.Ω₀ ≫ 𝒞₂.truth :=
  𝒞₁.truth_comp_hom

/-- Uniqueness of the comparison isomorphism between two subobject classifiers: any morphism
intertwining all characteristic morphisms equals `(subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).hom`. -/
theorem subobjectClassifierUniqueUpToIso_unique {C : Type u} [Category.{v} C]
    (𝒞₁ 𝒞₂ : SubobjectClassifier C) {h : 𝒞₁.Ω ⟶ 𝒞₂.Ω}
    (hh : ∀ {X Y : C} (m : X ⟶ Y) [Mono m], 𝒞₁.χ m ≫ h = 𝒞₂.χ m) :
    h = (subobjectClassifierUniqueUpToIso 𝒞₁ 𝒞₂).hom := by
  have h1 : 𝒞₁.χ 𝒞₁.truth ≫ h = 𝒞₂.χ 𝒞₁.truth := hh 𝒞₁.truth
  rw [χ_truth, Category.id_comp] at h1
  exact h1

end SubobjectClassification

/-! ### 2. Regular Monomorphisms and Balancedness -/

section RegularMonosAndBalancedness

/-- Every monomorphism `m : U ⟶ X` equalizes its characteristic morphism `𝒞.χ m` and the truth
constant `𝒞.trueConst X`. -/
theorem comp_χ_eq_comp_trueConst {C : Type u} [Category.{v} C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m] :
    m ≫ 𝒞.χ m = m ≫ 𝒞.trueConst X := by
  rw [(𝒞.isPullback m).w, 𝒞.comp_trueConst m, 𝒞.trueConst_def]

/-- Explicit equalizer limit cone exhibiting any monomorphism `m : U ⟶ X` as the equalizer of
`𝒞.χ m` and `𝒞.trueConst X`. -/
noncomputable def isLimitForkCharacteristic {C : Type u} [Category.{v} C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m] :
    IsLimit (Fork.ofι m (comp_χ_eq_comp_trueConst 𝒞 m)) :=
  Fork.IsLimit.mk _
    (fun s ↦ (𝒞.isPullback m).lift s.ι (𝒞.χ₀ s.pt) <| by
      have h := s.condition
      rw [𝒞.comp_trueConst] at h
      exact h.trans (𝒞.trueConst_def s.pt))
    (fun s ↦ (𝒞.isPullback m).lift_fst _ _ _)
    (fun s k hk ↦ (cancel_mono m).mp (hk.trans ((𝒞.isPullback m).lift_fst _ _ _).symm))

/-- Every monomorphism `m : U ⟶ X` in a category with a subobject classifier `𝒞` is a regular
monomorphism, explicitly realized as the equalizer of `𝒞.χ m` and `𝒞.trueConst X`. -/
noncomputable def monoIsEqualizerCharacteristic {C : Type u} [Category.{v} C]
    (𝒞 : SubobjectClassifier C) {U X : C} (m : U ⟶ X) [Mono m] : RegularMono m :=
  Fork.IsLimit.regularMono (isLimitForkCharacteristic 𝒞 m)

/-- In any category admitting a subobject classifier, every monomorphism is a regular
monomorphism. -/
theorem isRegularMono_of_mono_of_hasSubobjectClassifier {C : Type u} [Category.{v} C]
    [HasSubobjectClassifier C] {X Y : C} (m : X ⟶ Y) [Mono m] : IsRegularMono m := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  exact ⟨⟨monoIsEqualizerCharacteristic 𝒞 m⟩⟩

/-- Any morphism that is both a regular monomorphism and an epimorphism is an isomorphism. -/
theorem isIso_of_regularMono_of_epi {C : Type u} [Category.{v} C]
    {X Y : C} (f : X ⟶ Y) (hf : RegularMono f) [Epi f] : IsIso f := by
  have hparallel : hf.left = hf.right := (cancel_epi f).mp hf.w
  have hcond : 𝟙 Y ≫ hf.left = 𝟙 Y ≫ hf.right := by rw [hparallel]
  let c : Fork hf.left hf.right := Fork.ofι (𝟙 Y) hcond
  let g : Y ⟶ X := hf.isLimit.lift c
  have hgf : g ≫ f = 𝟙 Y := hf.isLimit.fac c WalkingParallelPair.zero
  have hfg : f ≫ g = 𝟙 X := by
    have _ : Mono f := hf.mono
    exact (cancel_mono f).mp (by rw [Category.assoc, hgf, Category.comp_id, Category.id_comp])
  exact ⟨⟨g, hfg, hgf⟩⟩

/-- Every category admitting a subobject classifier is balanced: every bimorphism is an
isomorphism. -/
theorem balanced_of_hasSubobjectClassifier {C : Type u} [Category.{v} C]
    [HasSubobjectClassifier C] : Balanced C where
  isIso_of_mono_of_epi {X Y} f _ _ := by
    obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
    exact isIso_of_regularMono_of_epi f (monoIsEqualizerCharacteristic 𝒞 f)

/-- In any category admitting a subobject classifier, every monomorphism is regular and the category
is balanced. -/
theorem topos_mono_isRegular_balanced {C : Type u} [Category.{v} C]
    [HasSubobjectClassifier C] :
    (∀ {X Y : C} (m : X ⟶ Y) [Mono m], IsRegularMono m) ∧ Balanced C :=
  ⟨fun m _ ↦ isRegularMono_of_mono_of_hasSubobjectClassifier m,
    balanced_of_hasSubobjectClassifier⟩

/-- In any elementary topos, every monomorphism is regular and the category is balanced. -/
theorem elementaryTopos_mono_isRegular_balanced {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] :
    (∀ {X Y : C} (m : X ⟶ Y) [Mono m], IsRegularMono m) ∧ Balanced C :=
  topos_mono_isRegular_balanced

/-- Every bimorphism (morphism that is both monic and epic) in an elementary topos is an
isomorphism. -/
theorem isIso_of_mono_epi_of_topos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := by
  let _ := balanced_of_hasSubobjectClassifier (C := C)
  exact isIso_of_mono_of_epi f

end RegularMonosAndBalancedness

/-! ### 3. Elementary Toposes, Cartesian Closure, and Power Objects -/

section PowerObjectsAndExponentials

/-- Any Cartesian closed category with finite limits and a subobject classifier is an elementary
topos. -/
theorem isElementaryTopos_of_cartesianClosed_classifier {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasSubobjectClassifier C] : IsElementaryTopos C :=
  IsElementaryTopos.ofCartesianClosed

/-- Given a subobject classifier `𝒞` and an object `X : C` whose binary product functor
`Limits.prod.functor.obj X` admits a right adjoint, the exponential object
`((Limits.prod.functor.obj X).rightAdjoint).obj 𝒞.Ω` carries a canonical `PowerObject X`. -/
@[expose]
noncomputable def powerObjectOfClassifier {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) (X : C)
    [(Limits.prod.functor.obj X).IsLeftAdjoint] : PowerObject X :=
  𝒞.powerObject X

/-- Definitional unfolding of `powerObjectOfClassifier 𝒞 X`. -/
theorem powerObjectOfClassifier_def {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (𝒞 : SubobjectClassifier C) (X : C) [(Limits.prod.functor.obj X).IsLeftAdjoint] :
    powerObjectOfClassifier 𝒞 X = 𝒞.powerObject X := rfl

/-- The underlying object of `powerObjectOfClassifier 𝒞 X` is
`((Limits.prod.functor.obj X).rightAdjoint).obj 𝒞.Ω`. -/
@[simp, grind =]
theorem powerObjectOfClassifier_obj {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (𝒞 : SubobjectClassifier C) (X : C) [(Limits.prod.functor.obj X).IsLeftAdjoint] :
    (powerObjectOfClassifier 𝒞 X).obj = ((Limits.prod.functor.obj X).rightAdjoint).obj 𝒞.Ω := rfl

/-- Canonical isomorphism `(𝒞.powerObject X).obj ≅ (X ⟹ 𝒞.Ω)` identifying the power object of
`X` with the internal exponential `X ⟹ 𝒞.Ω` in any Cartesian closed category with finite limits
and a subobject classifier `𝒞`. -/
@[expose]
noncomputable def powerObjectObjIsoExp {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (X : C) :
    (𝒞.powerObject X).obj ≅ (X ⟹ 𝒞.Ω) :=
  let adjProd : Limits.prod.functor.obj X ⊣ (Limits.prod.functor.obj X).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj X)
  ((adjProd.ofNatIsoLeft (CartesianMonoidalCategory.tensorLeftIsoProd X).symm).rightAdjointUniq
    (ihom.adjunction X)).app 𝒞.Ω

/-- Explicit relation bijection `(A ⟶ (B ⟹ 𝒞.Ω)) ≃ Subobject (B ⊗ A)` in a Cartesian closed
category with finite limits and a subobject classifier `𝒞`, sending `g` to the subobject of
`B ⊗ A` classified by `MonoidalClosed.uncurry g` and `S` to `MonoidalClosed.curry (𝒞.χ S.arrow)`. -/
@[expose]
noncomputable def expOmegaRelEquiv {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) :
    (A ⟶ (B ⟹ 𝒞.Ω)) ≃ Subobject (B ⊗ A) where
  toFun g := 𝒞.predEquiv (B ⊗ A) (MonoidalClosed.uncurry g)
  invFun S := MonoidalClosed.curry ((𝒞.predEquiv (B ⊗ A)).symm S)
  left_inv g := by simp
  right_inv S := by simp

/-- Definitional unfolding of `expOmegaRelEquiv 𝒞 B A`. -/
theorem expOmegaRelEquiv_def {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) :
    (expOmegaRelEquiv 𝒞 B A : (A ⟶ (B ⟹ 𝒞.Ω)) → Subobject (B ⊗ A)) =
      fun g ↦ 𝒞.predEquiv (B ⊗ A) (MonoidalClosed.uncurry g) := rfl

/-- Forward evaluation of `expOmegaRelEquiv 𝒞 B A` on `g : A ⟶ (B ⟹ 𝒞.Ω)`. -/
theorem expOmegaRelEquiv_apply {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) (g : A ⟶ (B ⟹ 𝒞.Ω)) :
    expOmegaRelEquiv 𝒞 B A g = 𝒞.predEquiv (B ⊗ A) (MonoidalClosed.uncurry g) := rfl

/-- Inverse evaluation of `(expOmegaRelEquiv 𝒞 B A).symm` on `S : Subobject (B ⊗ A)`. -/
theorem expOmegaRelEquiv_symm_apply {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) (S : Subobject (B ⊗ A)) :
    (expOmegaRelEquiv 𝒞 B A).symm S = MonoidalClosed.curry (𝒞.χ S.arrow) := rfl

/-- Contravariant naturality of `expOmegaRelEquiv` under precomposition with `h : A' ⟶ A`. -/
@[simp, grind =]
theorem expOmegaRelEquiv_comp {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B : C) {A' A : C} (h : A' ⟶ A) (g : A ⟶ (B ⟹ 𝒞.Ω)) :
    expOmegaRelEquiv 𝒞 B A' (h ≫ g) =
      (Subobject.pullback (B ◁ h)).obj (expOmegaRelEquiv 𝒞 B A g) := by
  rw [expOmegaRelEquiv_apply, MonoidalClosed.uncurry_natural_left, 𝒞.predEquiv_comp,
    expOmegaRelEquiv_apply]

/-- `(expOmegaRelEquiv 𝒞 B A).symm` maps `Subobject.mk m` to `MonoidalClosed.curry (𝒞.χ m)`. -/
@[simp, grind =]
theorem expOmegaRelEquiv_symm_mk {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) {R : C} (m : R ⟶ B ⊗ A) [Mono m] :
    (expOmegaRelEquiv 𝒞 B A).symm (Subobject.mk m) = MonoidalClosed.curry (𝒞.χ m) :=
  (expOmegaRelEquiv 𝒞 B A).injective <| by
    rw [Equiv.apply_symm_apply, expOmegaRelEquiv_apply, MonoidalClosed.uncurry_curry, 𝒞.predEquiv_χ]

/-- Compatibility between `expOmegaRelEquiv 𝒞 B A`, `(𝒞.powerObject B).relEquiv A`, and
`powerObjectObjIsoExp 𝒞 B`. -/
theorem expOmegaRelEquiv_comp_powerObjectObjIsoExp {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (𝒞 : SubobjectClassifier C) (B A : C) (g : A ⟶ (𝒞.powerObject B).obj) :
    expOmegaRelEquiv 𝒞 B A (g ≫ (powerObjectObjIsoExp 𝒞 B).hom) =
      (Subobject.pullback ((CartesianMonoidalCategory.tensorLeftIsoProd B).app A).hom).obj
        ((𝒞.powerObject B).relEquiv A g) := by
  let adjProd : Limits.prod.functor.obj B ⊣ (Limits.prod.functor.obj B).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  let adjLeft : MonoidalCategory.tensorLeft B ⊣ (Limits.prod.functor.obj B).rightAdjoint :=
    adjProd.ofNatIsoLeft (CartesianMonoidalCategory.tensorLeftIsoProd B).symm
  let iso := adjLeft.rightAdjointUniq (ihom.adjunction B)
  let g' : A ⟶ (Limits.prod.functor.obj B).rightAdjoint.obj 𝒞.Ω := g
  have hnat : (B ◁ g') ≫ (CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app _ =
      (CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app A ≫
        (Limits.prod.functor.obj B).map g' :=
    (CartesianMonoidalCategory.tensorLeftIsoProd B).hom.naturality g'
  have hcounit : (B ◁ iso.hom.app 𝒞.Ω) ≫ (ihom.adjunction B).counit.app 𝒞.Ω =
      adjLeft.counit.app 𝒞.Ω :=
    Adjunction.rightAdjointUniq_hom_app_counit adjLeft (ihom.adjunction B) 𝒞.Ω
  have huncurry :
      MonoidalClosed.uncurry (g ≫ (powerObjectObjIsoExp 𝒞 B).hom) =
        ((CartesianMonoidalCategory.tensorLeftIsoProd B).app A).hom ≫
          (adjProd.homEquiv A 𝒞.Ω).symm g' := by
    calc
      MonoidalClosed.uncurry (g ≫ (powerObjectObjIsoExp 𝒞 B).hom)
        = (B ◁ (g' ≫ iso.hom.app 𝒞.Ω)) ≫ (ihom.ev B).app 𝒞.Ω :=
          MonoidalClosed.uncurry_eq _
      _ = (B ◁ g') ≫ (B ◁ iso.hom.app 𝒞.Ω) ≫ (ihom.adjunction B).counit.app 𝒞.Ω := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]; rfl
      _ = (B ◁ g') ≫ adjLeft.counit.app 𝒞.Ω := by rw [hcounit]
      _ = (B ◁ g') ≫ ((CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app
            ((Limits.prod.functor.obj B).rightAdjoint.obj 𝒞.Ω) ≫ adjProd.counit.app 𝒞.Ω) := rfl
      _ = ((B ◁ g') ≫ (CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app _) ≫
            adjProd.counit.app 𝒞.Ω := (Category.assoc _ _ _).symm
      _ = ((CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app A ≫
            (Limits.prod.functor.obj B).map g') ≫ adjProd.counit.app 𝒞.Ω := by
          rw [hnat]
      _ = (CartesianMonoidalCategory.tensorLeftIsoProd B).hom.app A ≫
            (adjProd.homEquiv A 𝒞.Ω).symm g' := by
          rw [Category.assoc, ← adjProd.homEquiv_counit A 𝒞.Ω g']
  rw [expOmegaRelEquiv_apply, huncurry, 𝒞.predEquiv_comp]
  congr 1
  let r := ((𝒞.powerObject B).relEquiv A g).arrow
  have ht : (𝒞.powerObject B).transpose r = g := PowerObject.transpose_relEquiv_arrow _ g
  have hpb1 : IsPullback r ((𝒞.powerObject B).transposeLift r)
      (Limits.prod.map (𝟙 B) g) (𝒞.powerObject B).mem := by
    simpa only [ht] using (𝒞.powerObject B).isPullback r
  have hpb2 : IsPullback r
      ((𝒞.powerObject B).transposeLift r ≫
        Limits.pullback.snd (adjProd.counit.app 𝒞.Ω) 𝒞.truth)
      (Limits.prod.map (𝟙 B) g ≫ adjProd.counit.app 𝒞.Ω) 𝒞.truth :=
    hpb1.paste_vert (IsPullback.of_hasPullback (adjProd.counit.app 𝒞.Ω) 𝒞.truth)
  have hχ : (adjProd.homEquiv A 𝒞.Ω).symm g' = 𝒞.χ r := by
    refine 𝒞.uniq r (χ₀' := (𝒞.powerObject B).transposeLift r ≫
      Limits.pullback.snd (adjProd.counit.app 𝒞.Ω) 𝒞.truth) ?_
    have h_eq : Limits.prod.map (𝟙 B) g ≫ adjProd.counit.app 𝒞.Ω =
        (adjProd.homEquiv A 𝒞.Ω).symm g' :=
      (adjProd.homEquiv_counit A 𝒞.Ω g').symm
    exact h_eq ▸ hpb2
  rw [hχ, 𝒞.predEquiv_χ, Subobject.mk_arrow]

/-- Canonical isomorphism `P₁.obj ≅ P₂.obj` between any two power objects of `B`. -/
@[expose]
noncomputable def powerObjectUniqueUpToIso {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] {B : C} (P₁ P₂ : PowerObject B) : P₁.obj ≅ P₂.obj :=
  P₁.uniqueUpToIso P₂

end PowerObjectsAndExponentials

/-! ### 4. Impredicative Internal Heyting Algebra on `Ω` -/

section InternalHeytingAlgebra

/-- Impredicative bottom subobject `⊥ : Subobject X` in an elementary topos, defined without
initial objects or colimits via universal quantification along `Limits.prod.fst : X ⨯ 𝒞.Ω ⟶ X`. -/
@[expose]
noncomputable def impredicativeBot {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) (X : C) : Subobject X :=
  (Subobject.forall (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)).obj
    ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)

/-- Definitional unfolding of `impredicativeBot 𝒞 X`. -/
theorem impredicativeBot_def {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) (X : C) :
    impredicativeBot 𝒞 X =
      (Subobject.forall (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)).obj
        ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) := rfl

/-- Universal bottom property of `impredicativeBot 𝒞 X`: `impredicativeBot 𝒞 X ≤ P` for every
`P : Subobject X`. -/
theorem impredicativeBot_le {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} (P : Subobject X) :
    impredicativeBot 𝒞 X ≤ P := by
  let g : X ⟶ Limits.prod X 𝒞.Ω := Limits.prod.lift (𝟙 X) (𝒞.χ P.arrow)
  have hle := (Subobject.pullback g).monotone
    (Subobject.pullback_forall_le (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)
      ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
  rw [← Subobject.pullback_comp, ← Subobject.pullback_comp] at hle
  have hfst : g ≫ (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X) = 𝟙 X := Limits.prod.lift_fst _ _
  have hsnd : g ≫ (Limits.prod.snd : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω) = 𝒞.χ P.arrow :=
    Limits.prod.lift_snd _ _
  rw [hfst, hsnd, Subobject.pullback_id, 𝒞.pullback_χ_obj_mk_truth, Subobject.mk_arrow] at hle
  exact hle

/-- Pullback along any morphism `f : X ⟶ Y` preserves `impredicativeBot`. -/
theorem pullback_impredicativeBot {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X Y : C} (f : X ⟶ Y) :
    (Subobject.pullback f).obj (impredicativeBot 𝒞 Y) = impredicativeBot 𝒞 X := by
  refine le_antisymm ?_ (impredicativeBot_le 𝒞 _)
  dsimp only [impredicativeBot]
  rw [Subobject.le_forall_iff, ← Subobject.pullback_comp]
  have hcomm : (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X) ≫ f =
      Limits.prod.map f (𝟙 𝒞.Ω) ≫ Limits.prod.fst := by simp
  rw [hcomm, Subobject.pullback_comp]
  have hle := (Subobject.pullback (Limits.prod.map f (𝟙 𝒞.Ω))).monotone
    (Subobject.pullback_forall_le (Limits.prod.fst : Limits.prod Y 𝒞.Ω ⟶ Y)
      ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
  rw [← Subobject.pullback_comp, ← Subobject.pullback_comp, Limits.prod.map_snd,
    Category.comp_id] at hle
  rw [Subobject.pullback_comp] at hle
  exact hle

/-- Impredicative binary join `P ⊔ Q : Subobject X` in an elementary topos, defined without
binary coproducts or images via universal quantification and Heyting implication over `Ω`. -/
@[expose]
noncomputable def impredicativeSup {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} (P Q : Subobject X) : Subobject X :=
  (Subobject.forall (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)).obj
    (𝒞.subobjectHimp
      (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj P)
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
        𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj Q)
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
      ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))

/-- Definitional unfolding of `impredicativeSup 𝒞 P Q`. -/
theorem impredicativeSup_def {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} (P Q : Subobject X) :
    impredicativeSup 𝒞 P Q =
      (Subobject.forall (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)).obj
        (𝒞.subobjectHimp
          (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj P)
              ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
            𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj Q)
              ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
          ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)) := rfl

/-- Left injection `P ≤ impredicativeSup 𝒞 P Q`. -/
theorem le_impredicativeSup_left {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} (P Q : Subobject X) :
    P ≤ impredicativeSup 𝒞 P Q := by
  rw [impredicativeSup, Subobject.le_forall_iff, 𝒞.le_subobjectHimp_iff]
  refine le_trans (_root_.inf_le_inf_left _ _root_.inf_le_left) ?_
  rw [inf_comm]
  exact (𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl

/-- Right injection `Q ≤ impredicativeSup 𝒞 P Q`. -/
theorem le_impredicativeSup_right {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} (P Q : Subobject X) :
    Q ≤ impredicativeSup 𝒞 P Q := by
  rw [impredicativeSup, Subobject.le_forall_iff, 𝒞.le_subobjectHimp_iff]
  refine le_trans (_root_.inf_le_inf_left _ _root_.inf_le_right) ?_
  rw [inf_comm]
  exact (𝒞.le_subobjectHimp_iff _ _ _).mp le_rfl

/-- Universal join property `P ≤ R → Q ≤ R → impredicativeSup 𝒞 P Q ≤ R`. -/
theorem impredicativeSup_le {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X : C} {P Q R : Subobject X}
    (hPR : P ≤ R) (hQR : Q ≤ R) :
    impredicativeSup 𝒞 P Q ≤ R := by
  let g : X ⟶ Limits.prod X 𝒞.Ω := Limits.prod.lift (𝟙 X) (𝒞.χ R.arrow)
  have hle := (Subobject.pullback g).monotone
    (Subobject.pullback_forall_le (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X)
      (𝒞.subobjectHimp
        (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj P)
            ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
          𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj Q)
            ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
        ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)))
  have hfst : g ≫ (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X) = 𝟙 X := Limits.prod.lift_fst _ _
  have hsnd : g ≫ (Limits.prod.snd : Limits.prod X 𝒞.Ω ⟶ 𝒞.Ω) = 𝒞.χ R.arrow :=
    Limits.prod.lift_snd _ _
  simp only [𝒞.pullback_subobjectHimp, Subobject.inf_pullback, ← Subobject.pullback_comp,
    hfst, hsnd, Subobject.pullback_id, 𝒞.pullback_χ_obj_mk_truth, Subobject.mk_arrow] at hle
  have htopP : ⊤ ≤ 𝒞.subobjectHimp P R := (𝒞.le_subobjectHimp_iff ⊤ P R).mpr (by simpa using hPR)
  have htopQ : ⊤ ≤ 𝒞.subobjectHimp Q R := (𝒞.le_subobjectHimp_iff ⊤ Q R).mpr (by simpa using hQR)
  have htop : ⊤ ≤ 𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R := _root_.le_inf htopP htopQ
  calc
    impredicativeSup 𝒞 P Q
      ≤ 𝒞.subobjectHimp (𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R) R := hle
    _ = 𝒞.subobjectHimp (𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R) R ⊓ ⊤ :=
        (inf_top_eq _).symm
    _ ≤ 𝒞.subobjectHimp (𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R) R ⊓
          (𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R) :=
        _root_.inf_le_inf_left _ htop
    _ ≤ R := (𝒞.le_subobjectHimp_iff _ (𝒞.subobjectHimp P R ⊓ 𝒞.subobjectHimp Q R) R).mp le_rfl

/-- Pullback along any morphism `f : X ⟶ Y` preserves `impredicativeSup`. -/
theorem pullback_impredicativeSup {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasUniversalSubobject C]
    (𝒞 : SubobjectClassifier C) {X Y : C} (f : X ⟶ Y) (P Q : Subobject Y) :
    (Subobject.pullback f).obj (impredicativeSup 𝒞 P Q) =
      impredicativeSup 𝒞 ((Subobject.pullback f).obj P) ((Subobject.pullback f).obj Q) := by
  refine le_antisymm ?_
    (impredicativeSup_le 𝒞
      ((Subobject.pullback f).monotone (le_impredicativeSup_left 𝒞 P Q))
      ((Subobject.pullback f).monotone (le_impredicativeSup_right 𝒞 P Q)))
  dsimp only [impredicativeSup]
  rw [Subobject.le_forall_iff, ← Subobject.pullback_comp]
  have hcomm : (Limits.prod.fst : Limits.prod X 𝒞.Ω ⟶ X) ≫ f =
      Limits.prod.map f (𝟙 𝒞.Ω) ≫ Limits.prod.fst := by simp
  rw [hcomm, Subobject.pullback_comp]
  have hle := (Subobject.pullback (Limits.prod.map f (𝟙 𝒞.Ω))).monotone
    (Subobject.pullback_forall_le (Limits.prod.fst : Limits.prod Y 𝒞.Ω ⟶ Y)
      (𝒞.subobjectHimp
        (𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj P)
            ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject) ⊓
          𝒞.subobjectHimp ((Subobject.pullback Limits.prod.fst).obj Q)
            ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject))
        ((Subobject.pullback Limits.prod.snd).obj 𝒞.truth_as_subobject)))
  simp only [𝒞.pullback_subobjectHimp, Subobject.inf_pullback, ← Subobject.pullback_comp,
    Limits.prod.map_fst, Limits.prod.map_snd, Category.comp_id] at hle
  simp only [← Subobject.pullback_comp, Limits.prod.map_fst]
  exact hle

/-- Value-coupled internal Heyting algebra structure `(⊤, ⊥, ∧, ∨, ⇒, ¬)` on the truth-value
object `𝒞.Ω` of a subobject classifier `𝒞`. -/
structure InternalHeytingAlgebra {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (𝒞 : SubobjectClassifier C) where
  /-- Internal truth morphism `𝒞.Ω₀ ⟶ 𝒞.Ω`. -/
  topHom : 𝒞.Ω₀ ⟶ 𝒞.Ω
  /-- Internal falsehood morphism `𝒞.Ω₀ ⟶ 𝒞.Ω`. -/
  botHom : 𝒞.Ω₀ ⟶ 𝒞.Ω
  /-- Internal conjunction morphism `𝒞.Ω ⨯ 𝒞.Ω ⟶ 𝒞.Ω`. -/
  conjHom : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω
  /-- Internal disjunction morphism `𝒞.Ω ⨯ 𝒞.Ω ⟶ 𝒞.Ω`. -/
  disjHom : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω
  /-- Internal Heyting implication morphism `𝒞.Ω ⨯ 𝒞.Ω ⟶ 𝒞.Ω`. -/
  impHom : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω
  /-- Internal Heyting negation morphism `𝒞.Ω ⟶ 𝒞.Ω`. -/
  negHom : 𝒞.Ω ⟶ 𝒞.Ω
  /-- Compatibility of `topHom` with `𝒞.truth`. -/
  topHom_eq : topHom = 𝒞.truth
  /-- Universal bottom property of `𝒞.χ₀ X ≫ botHom` in `Subobject X`. -/
  predEquiv_botConst_le : ∀ {X : C} (P : Subobject X), 𝒞.predEquiv X (𝒞.χ₀ X ≫ botHom) ≤ P
  /-- Compatibility of `conjHom` with binary meets of subobjects. -/
  predEquiv_conjHom : ∀ {X : C} (φ ψ : X ⟶ 𝒞.Ω),
    𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ conjHom) = 𝒞.predEquiv X φ ⊓ 𝒞.predEquiv X ψ
  /-- Left injection law for `disjHom` in `Subobject X`. -/
  le_predEquiv_disjHom_left : ∀ {X : C} (φ ψ : X ⟶ 𝒞.Ω),
    𝒞.predEquiv X φ ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ disjHom)
  /-- Right injection law for `disjHom` in `Subobject X`. -/
  le_predEquiv_disjHom_right : ∀ {X : C} (φ ψ : X ⟶ 𝒞.Ω),
    𝒞.predEquiv X ψ ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ disjHom)
  /-- Universal join property for `disjHom` in `Subobject X`. -/
  predEquiv_disjHom_le : ∀ {X : C} (φ ψ : X ⟶ 𝒞.Ω) (R : Subobject X),
    𝒞.predEquiv X φ ≤ R → 𝒞.predEquiv X ψ ≤ R →
      𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ disjHom) ≤ R
  /-- Heyting residuation law for `impHom` in `Subobject X`. -/
  le_predEquiv_impHom_iff : ∀ {X : C} (R : Subobject X) (φ ψ : X ⟶ 𝒞.Ω),
    R ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ impHom) ↔
      R ⊓ 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ
  /-- Definition of `negHom` as implication into falsehood `φ ↦ (φ ⇒ ⊥)`. -/
  negHom_eq : negHom = Limits.prod.lift (𝟙 𝒞.Ω) (𝒞.χ₀ 𝒞.Ω ≫ botHom) ≫ impHom

/-- Every elementary topos equips the truth-value object `𝒞.Ω` of any subobject classifier `𝒞`
with a canonical internal Heyting algebra structure `(⊤, ⊥, ∧, ∨, ⇒, ¬)` constructed via
impredicative quantification over `Ω`. -/
@[nolint defsWithUnderscore]
noncomputable def internalHeytingAlgebra_on_omega {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] (𝒞 : SubobjectClassifier C) : InternalHeytingAlgebra 𝒞 where
  topHom := 𝒞.truth
  botHom := (𝒞.predEquiv 𝒞.Ω₀).symm (impredicativeBot 𝒞 𝒞.Ω₀)
  conjHom := 𝒞.conjHom
  disjHom := (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).symm
    (impredicativeSup 𝒞
      (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω) Limits.prod.fst)
      (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω) Limits.prod.snd))
  impHom := 𝒞.impHom
  negHom := Limits.prod.lift (𝟙 𝒞.Ω)
    (𝒞.χ₀ 𝒞.Ω ≫ (𝒞.predEquiv 𝒞.Ω₀).symm (impredicativeBot 𝒞 𝒞.Ω₀)) ≫ 𝒞.impHom
  topHom_eq := rfl
  predEquiv_botConst_le {X} P := by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, pullback_impredicativeBot]
    exact impredicativeBot_le 𝒞 P
  predEquiv_conjHom := 𝒞.predEquiv_conjHom
  le_predEquiv_disjHom_left {X} φ ψ := by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, pullback_impredicativeSup,
      ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp, Limits.prod.lift_fst, Limits.prod.lift_snd]
    exact le_impredicativeSup_left 𝒞 _ _
  le_predEquiv_disjHom_right {X} φ ψ := by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, pullback_impredicativeSup,
      ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp, Limits.prod.lift_fst, Limits.prod.lift_snd]
    exact le_impredicativeSup_right 𝒞 _ _
  predEquiv_disjHom_le {X} φ ψ R hφ hψ := by
    rw [𝒞.predEquiv_comp, Equiv.apply_symm_apply, pullback_impredicativeSup,
      ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp, Limits.prod.lift_fst, Limits.prod.lift_snd]
    exact impredicativeSup_le 𝒞 hφ hψ
  le_predEquiv_impHom_iff R φ ψ := (𝒞.inf_le_iff_le_predEquiv_impHom R φ ψ).symm
  negHom_eq := rfl

namespace InternalHeytingAlgebra

section API

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] {𝒞 : SubobjectClassifier C}
  (H : InternalHeytingAlgebra 𝒞)

/-- The falsehood constant `X ⟶ 𝒞.Ω` on an object `X`, defined as `𝒞.χ₀ X ≫ H.botHom`. -/
@[expose]
def botConst (X : C) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ H.botHom

/-- Definitional unfolding of `H.botConst X` as `𝒞.χ₀ X ≫ H.botHom`. -/
theorem botConst_def (X : C) : H.botConst X = 𝒞.χ₀ X ≫ H.botHom := rfl

/-- Precomposing `H.botConst X` with any morphism `f : W ⟶ X` yields `H.botConst W`. -/
@[reassoc (attr := simp), grind =]
theorem comp_botConst {W X : C} (f : W ⟶ X) : f ≫ H.botConst X = H.botConst W := by
  simp only [botConst, ← Category.assoc, Subsingleton.elim (f ≫ 𝒞.χ₀ X) (𝒞.χ₀ W)]

/-- On the terminal object `𝒞.Ω₀`, `H.botConst 𝒞.Ω₀` coincides with `H.botHom`. -/
@[simp, grind =]
theorem botConst_Ω₀ : H.botConst 𝒞.Ω₀ = H.botHom := by
  simp only [botConst, Subsingleton.elim (𝒞.χ₀ 𝒞.Ω₀) (𝟙 𝒞.Ω₀), Category.id_comp]

/-- `H.conjHom` coincides with `𝒞.conjHom`. -/
theorem conjHom_eq : H.conjHom = 𝒞.conjHom := by
  apply (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective
  have h1 : H.conjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ H.conjHom := by simp
  have h2 : 𝒞.conjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ 𝒞.conjHom := by simp
  conv_lhs => rw [h1, H.predEquiv_conjHom]
  conv_rhs => rw [h2, 𝒞.predEquiv_conjHom]

/-- `H.impHom` coincides with `𝒞.impHom`. -/
theorem impHom_eq : H.impHom = 𝒞.impHom := by
  apply (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective
  refine eq_of_forall_le_iff fun R ↦ ?_
  have h1 : H.impHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ H.impHom := by simp
  have h2 : 𝒞.impHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ 𝒞.impHom := by simp
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [H.le_predEquiv_impHom_iff, ← 𝒞.inf_le_iff_le_predEquiv_impHom]

/-- Extensionality for `InternalHeytingAlgebra 𝒞`: any two internal Heyting algebra structures on
`𝒞` are equal. -/
@[ext]
theorem ext (H₁ H₂ : InternalHeytingAlgebra 𝒞) : H₁ = H₂ := by
  have htop : H₁.topHom = H₂.topHom := H₁.topHom_eq.trans H₂.topHom_eq.symm
  have hconj : H₁.conjHom = H₂.conjHom := H₁.conjHom_eq.trans H₂.conjHom_eq.symm
  have himp : H₁.impHom = H₂.impHom := H₁.impHom_eq.trans H₂.impHom_eq.symm
  have hbot : H₁.botHom = H₂.botHom := by
    apply (𝒞.predEquiv 𝒞.Ω₀).injective
    have hid : 𝒞.χ₀ 𝒞.Ω₀ = 𝟙 𝒞.Ω₀ := Subsingleton.elim _ _
    refine le_antisymm ?_ ?_
    · simpa [hid] using H₁.predEquiv_botConst_le (𝒞.predEquiv 𝒞.Ω₀ H₂.botHom)
    · simpa [hid] using H₂.predEquiv_botConst_le (𝒞.predEquiv 𝒞.Ω₀ H₁.botHom)
  have hdisj : H₁.disjHom = H₂.disjHom := by
    apply (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective
    have h1 : H₁.disjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ H₁.disjHom := by simp
    have h2 : H₂.disjHom = Limits.prod.lift Limits.prod.fst Limits.prod.snd ≫ H₂.disjHom := by simp
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [h1]
      exact H₁.predEquiv_disjHom_le _ _ _
        (by rw [h2]; exact H₂.le_predEquiv_disjHom_left _ _)
        (by rw [h2]; exact H₂.le_predEquiv_disjHom_right _ _)
    · conv_lhs => rw [h2]
      exact H₂.predEquiv_disjHom_le _ _ _
        (by rw [h1]; exact H₁.le_predEquiv_disjHom_left _ _)
        (by rw [h1]; exact H₁.le_predEquiv_disjHom_right _ _)
  have hneg : H₁.negHom = H₂.negHom := by rw [H₁.negHom_eq, H₂.negHom_eq, hbot, himp]
  cases H₁; cases H₂; simp_all

/-- The internal Heyting algebra structure on a subobject classifier `𝒞` is unique. -/
instance instSubsingleton : Subsingleton (InternalHeytingAlgebra 𝒞) :=
  ⟨ext⟩

/-- Explicit `HeytingAlgebra (Subobject X)` induced by `H : InternalHeytingAlgebra 𝒞`, requiring no
binary coproducts, initial objects, or image factorizations in `C`. -/
@[instance_reducible, expose]
noncomputable def heytingAlgebraSubobject (X : C) : HeytingAlgebra (Subobject X) where
  __ := (inferInstance : SemilatticeInf (Subobject X))
  __ := (inferInstance : OrderTop (Subobject X))
  bot := 𝒞.predEquiv X (H.botConst X)
  bot_le P := H.predEquiv_botConst_le P
  sup P Q := 𝒞.predEquiv X
    (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ H.disjHom)
  le_sup_left P Q := by
    have h := H.le_predEquiv_disjHom_left ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q)
    rwa [Equiv.apply_symm_apply] at h
  le_sup_right P Q := by
    have h := H.le_predEquiv_disjHom_right ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q)
    rwa [Equiv.apply_symm_apply] at h
  sup_le P Q R hPR hQR := by
    refine H.predEquiv_disjHom_le ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) R ?_ ?_
    · rwa [Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply]
  himp P Q := 𝒞.predEquiv X
    (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ H.impHom)
  le_himp_iff R P Q := by
    have h := H.le_predEquiv_impHom_iff R ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  compl P := 𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ H.negHom)
  himp_bot P := by
    rw [Equiv.symm_apply_apply, H.negHom_eq, ← Category.assoc]
    congr 2
    apply Limits.prod.hom_ext
    · simp
    · simp only [botConst, Limits.prod.lift_snd, Category.assoc]
      rw [← Category.assoc]
      exact congrArg (· ≫ H.botHom)
        (Subsingleton.elim (𝒞.χ₀ X) ((𝒞.predEquiv X).symm P ≫ 𝒞.χ₀ 𝒞.Ω))

/-- Bottom element of `H.heytingAlgebraSubobject X`. -/
@[simp]
theorem heytingAlgebraSubobject_bot (X : C) :
    (@Bot.bot _ (H.heytingAlgebraSubobject X).toBot) = 𝒞.predEquiv X (H.botConst X) := rfl

/-- Binary join in `H.heytingAlgebraSubobject X`. -/
@[simp]
theorem heytingAlgebraSubobject_sup {X : C} (P Q : Subobject X) :
    (@Max.max _ (H.heytingAlgebraSubobject X).toMax P Q) =
      𝒞.predEquiv X
        (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ H.disjHom) := rfl

/-- Heyting implication in `H.heytingAlgebraSubobject X`. -/
@[simp]
theorem heytingAlgebraSubobject_himp {X : C} (P Q : Subobject X) :
    (@HImp.himp _ (H.heytingAlgebraSubobject X).toHImp P Q) =
      𝒞.predEquiv X
        (Limits.prod.lift ((𝒞.predEquiv X).symm P) ((𝒞.predEquiv X).symm Q) ≫ H.impHom) := rfl

/-- Heyting pseudocomplement in `H.heytingAlgebraSubobject X`. -/
@[simp]
theorem heytingAlgebraSubobject_compl {X : C} (P : Subobject X) :
    (@Compl.compl _ (H.heytingAlgebraSubobject X).toCompl P) =
      𝒞.predEquiv X ((𝒞.predEquiv X).symm P ≫ H.negHom) := rfl

private theorem heytingAlgebra_eq_of_le_eq {α : Type*} (h₁ h₂ : HeytingAlgebra α)
    (hle : h₁.toLE = h₂.toLE) : h₁ = h₂ := by
  have hlt : (@LT.lt α h₁.toLT) = (@LT.lt α h₂.toLT) := by
    have hle' : (@LE.le α h₁.toLE) = (@LE.le α h₂.toLE) := congrArg (@LE.le α) hle
    funext a b
    exact propext ((h₁.lt_iff_le_not_ge a b).trans
      ((iff_of_eq (congrArg₂ (· ∧ ¬ ·) (congrFun (congrFun hle' a) b)
        (congrFun (congrFun hle' b) a))).trans (h₂.lt_iff_le_not_ge a b).symm))
  have hmax : (@Max.max α h₁.toMax) = (@Max.max α h₂.toMax) := funext fun a ↦ funext fun b ↦
    @le_antisymm _ h₁.toPartialOrder _ _
      (@SemilatticeSup.sup_le _ h₁.toSemilatticeSup a b _
        (hle ▸ @SemilatticeSup.le_sup_left _ h₂.toSemilatticeSup a b)
        (hle ▸ @SemilatticeSup.le_sup_right _ h₂.toSemilatticeSup a b))
      (hle ▸ @SemilatticeSup.sup_le _ h₂.toSemilatticeSup a b _
        (hle.symm ▸ @SemilatticeSup.le_sup_left _ h₁.toSemilatticeSup a b)
        (hle.symm ▸ @SemilatticeSup.le_sup_right _ h₁.toSemilatticeSup a b))
  have hmin : (@Min.min α h₁.toMin) = (@Min.min α h₂.toMin) := funext fun a ↦ funext fun b ↦
    @le_antisymm _ h₁.toPartialOrder _ _
      (hle ▸ @SemilatticeInf.le_inf _ h₂.toSemilatticeInf _ a b
        (hle.symm ▸ @SemilatticeInf.inf_le_left _ h₁.toSemilatticeInf a b)
        (hle.symm ▸ @SemilatticeInf.inf_le_right _ h₁.toSemilatticeInf a b))
      (@SemilatticeInf.le_inf _ h₁.toSemilatticeInf _ a b
        (hle ▸ @SemilatticeInf.inf_le_left _ h₂.toSemilatticeInf a b)
        (hle ▸ @SemilatticeInf.inf_le_right _ h₂.toSemilatticeInf a b))
  have htop : (@Top.top α h₁.toTop) = (@Top.top α h₂.toTop) :=
    @le_antisymm _ h₁.toPartialOrder _ _
      ((congrFun (congrFun (congrArg (@LE.le α) hle) (@Top.top α h₁.toTop))
        (@Top.top α h₂.toTop)).mpr (@OrderTop.le_top _ h₂.toLE h₂.toOrderTop (@Top.top α h₁.toTop)))
      (@OrderTop.le_top _ h₁.toLE h₁.toOrderTop _)
  have hbot : (@Bot.bot α h₁.toBot) = (@Bot.bot α h₂.toBot) :=
    @le_antisymm _ h₁.toPartialOrder _ _
      (@OrderBot.bot_le _ h₁.toLE h₁.toOrderBot _)
      ((congrFun (congrFun (congrArg (@LE.le α) hle) (@Bot.bot α h₂.toBot))
        (@Bot.bot α h₁.toBot)).mpr
        (@OrderBot.bot_le _ h₂.toLE h₂.toOrderBot (@Bot.bot α h₁.toBot)))
  have hhimp : (@HImp.himp α h₁.toHImp) = (@HImp.himp α h₂.toHImp) := funext fun a ↦ funext fun b ↦
    @eq_of_forall_le_iff _ h₁.toPartialOrder _ _ fun r ↦ by
      have h1 := @GeneralizedHeytingAlgebra.le_himp_iff _ h₁.toGeneralizedHeytingAlgebra r a b
      have h2 := @GeneralizedHeytingAlgebra.le_himp_iff _ h₂.toGeneralizedHeytingAlgebra r a b
      have hmin' : @Min.min α h₁.toMin r a = @Min.min α h₂.toMin r a :=
        congrFun (congrFun hmin r) a
      have hle1 : (@LE.le α h₁.toLE (@Min.min α h₁.toMin r a) b) ↔
          (@LE.le α h₂.toLE (@Min.min α h₂.toMin r a) b) := by
        rw [hmin']
        exact iff_of_eq (congrFun (congrFun (congrArg (@LE.le α) hle) _) b)
      have hle2 : (@LE.le α h₂.toLE r (@HImp.himp α h₂.toHImp a b)) ↔
          (@LE.le α h₁.toLE r (@HImp.himp α h₂.toHImp a b)) :=
        iff_of_eq (congrFun (congrFun (congrArg (@LE.le α) hle.symm) r) _)
      exact h1.trans (hle1.trans (h2.symm.trans hle2))
  have hcompl : (@Compl.compl α h₁.toCompl) = (@Compl.compl α h₂.toCompl) := funext fun a ↦ by
    rw [← @HeytingAlgebra.himp_bot _ h₁ a, ← @HeytingAlgebra.himp_bot _ h₂ a,
      show h₁.toHImp = h₂.toHImp from congrArg (@HImp.mk α) hhimp,
      show h₁.toBot = h₂.toBot from congrArg (@Bot.mk α) hbot]
  rcases h₁ with @⟨g₁, b₁, c₁, hb₁⟩
  rcases h₂ with @⟨g₂, b₂, c₂, hb₂⟩
  rcases g₁ with @⟨lat₁, top₁, himp₁, lhi₁⟩
  rcases g₂ with @⟨lat₂, top₂, himp₂, lhi₂⟩
  rcases lat₁ with @⟨sup₁, min₁, il₁, ir₁, li₁⟩
  rcases lat₂ with @⟨sup₂, min₂, il₂, ir₂, li₂⟩
  rcases sup₁ with @⟨po₁, max₁, lsl₁, lsr₁, sl₁⟩
  rcases sup₂ with @⟨po₂, max₂, lsl₂, lsr₂, sl₂⟩
  rcases po₁ with @⟨pre₁, la₁⟩
  rcases po₂ with @⟨pre₂, la₂⟩
  rcases pre₁ with @⟨le₁, lt₁, lr₁, ltr₁, lti₁⟩
  rcases pre₂ with @⟨le₂, lt₂, lr₂, ltr₂, lti₂⟩
  rcases le₁ with @⟨le₁⟩; rcases le₂ with @⟨le₂⟩
  rcases lt₁ with @⟨lt₁⟩; rcases lt₂ with @⟨lt₂⟩
  rcases top₁ with @⟨top₁, lt_top₁⟩; rcases top₂ with @⟨top₂, lt_top₂⟩
  rcases top₁ with @⟨top₁⟩; rcases top₂ with @⟨top₂⟩
  rcases b₁ with @⟨bot₁, bl₁⟩; rcases b₂ with @⟨bot₂, bl₂⟩
  rcases bot₁ with @⟨bot₁⟩; rcases bot₂ with @⟨bot₂⟩
  rcases himp₁ with @⟨himp₁⟩; rcases himp₂ with @⟨himp₂⟩
  rcases c₁ with @⟨compl₁⟩; rcases c₂ with @⟨compl₂⟩
  have hle0 : le₁ = le₂ := congrArg (@LE.le α) hle
  change lt₁ = lt₂ at hlt
  change max₁ = max₂ at hmax
  change min₁ = min₂ at hmin
  change top₁ = top₂ at htop
  change bot₁ = bot₂ at hbot
  change himp₁ = himp₂ at hhimp
  change compl₁ = compl₂ at hcompl
  subst hle0 hlt hmax hmin htop hbot hhimp hcompl
  rfl

/-- Explicit `HeytingAlgebra (X ⟶ 𝒞.Ω)` induced by `H : InternalHeytingAlgebra 𝒞`, with operations
computed directly by postcomposition with `H.conjHom`, `H.disjHom`, `H.impHom`, and `H.negHom`. -/
@[instance_reducible, expose]
noncomputable def heytingAlgebraHomOmega (X : C) : HeytingAlgebra (X ⟶ 𝒞.Ω) where
  le φ ψ := 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ
  lt φ ψ := 𝒞.predEquiv X φ < 𝒞.predEquiv X ψ
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := (𝒞.predEquiv X).injective (h₁.antisymm h₂)
  inf φ ψ := Limits.prod.lift φ ψ ≫ H.conjHom
  inf_le_left φ ψ := by rw [H.predEquiv_conjHom]; exact _root_.inf_le_left
  inf_le_right φ ψ := by rw [H.predEquiv_conjHom]; exact _root_.inf_le_right
  le_inf _ φ ψ h₁ h₂ := by rw [H.predEquiv_conjHom]; exact _root_.le_inf h₁ h₂
  sup φ ψ := Limits.prod.lift φ ψ ≫ H.disjHom
  le_sup_left := H.le_predEquiv_disjHom_left
  le_sup_right := H.le_predEquiv_disjHom_right
  sup_le φ ψ _ h₁ h₂ := H.predEquiv_disjHom_le φ ψ _ h₁ h₂
  top := 𝒞.trueConst X
  le_top φ := (𝒞.predEquiv_trueConst X).symm ▸ le_top
  bot := H.botConst X
  bot_le φ := H.predEquiv_botConst_le (𝒞.predEquiv X φ)
  himp φ ψ := Limits.prod.lift φ ψ ≫ H.impHom
  le_himp_iff θ φ ψ := by
    change 𝒞.predEquiv X θ ≤ 𝒞.predEquiv X (Limits.prod.lift φ ψ ≫ H.impHom) ↔
      𝒞.predEquiv X (Limits.prod.lift θ φ ≫ H.conjHom) ≤ 𝒞.predEquiv X ψ
    rw [H.predEquiv_conjHom]
    exact H.le_predEquiv_impHom_iff (𝒞.predEquiv X θ) φ ψ
  compl φ := φ ≫ H.negHom
  himp_bot φ := by
    rw [H.negHom_eq, ← Category.assoc]
    congr 1
    apply Limits.prod.hom_ext
    · simp
    · simp only [botConst, Limits.prod.lift_snd, Category.assoc]
      rw [← Category.assoc]
      exact congrArg (· ≫ H.botHom) (Subsingleton.elim (𝒞.χ₀ X) (φ ≫ 𝒞.χ₀ 𝒞.Ω))

/-- Characterization of the partial order in `H.heytingAlgebraHomOmega X` via `𝒞.predEquiv X`. -/
theorem heytingAlgebraHomOmega_le_iff {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    (@LE.le _ (H.heytingAlgebraHomOmega X).toLE φ ψ) ↔
      𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ :=
  Iff.rfl

/-- Top element of `H.heytingAlgebraHomOmega X` is `𝒞.trueConst X`. -/
@[simp]
theorem heytingAlgebraHomOmega_top (X : C) :
    (@Top.top _ (H.heytingAlgebraHomOmega X).toTop) = 𝒞.trueConst X := rfl

/-- Bottom element of `H.heytingAlgebraHomOmega X` is `H.botConst X`. -/
@[simp]
theorem heytingAlgebraHomOmega_bot (X : C) :
    (@Bot.bot _ (H.heytingAlgebraHomOmega X).toBot) = H.botConst X := rfl

/-- Binary meet in `H.heytingAlgebraHomOmega X` is `Limits.prod.lift φ ψ ≫ H.conjHom`. -/
@[simp]
theorem heytingAlgebraHomOmega_inf {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    (@Min.min _ (H.heytingAlgebraHomOmega X).toMin φ ψ) =
      Limits.prod.lift φ ψ ≫ H.conjHom := rfl

/-- Binary join in `H.heytingAlgebraHomOmega X` is `Limits.prod.lift φ ψ ≫ H.disjHom`. -/
@[simp]
theorem heytingAlgebraHomOmega_sup {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    (@Max.max _ (H.heytingAlgebraHomOmega X).toMax φ ψ) =
      Limits.prod.lift φ ψ ≫ H.disjHom := rfl

/-- Heyting implication in `H.heytingAlgebraHomOmega X` is `Limits.prod.lift φ ψ ≫ H.impHom`. -/
@[simp]
theorem heytingAlgebraHomOmega_himp {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    (@HImp.himp _ (H.heytingAlgebraHomOmega X).toHImp φ ψ) =
      Limits.prod.lift φ ψ ≫ H.impHom := rfl

/-- Heyting pseudocomplement in `H.heytingAlgebraHomOmega X` is `φ ≫ H.negHom`. -/
@[simp]
theorem heytingAlgebraHomOmega_compl {X : C} (φ : X ⟶ 𝒞.Ω) :
    (@Compl.compl _ (H.heytingAlgebraHomOmega X).toCompl φ) = φ ≫ H.negHom := rfl

/-- Order isomorphism `Subobject X ≃o (X ⟶ 𝒞.Ω)` intertwining the Heyting algebra orders on
`Subobject X` and `X ⟶ 𝒞.Ω`. -/
@[expose]
noncomputable def subobjectEquivHomOmegaOrderIso (X : C) :
    @OrderIso (Subobject X) (X ⟶ 𝒞.Ω) _ (H.heytingAlgebraHomOmega X).toLE where
  toEquiv := subobjectEquivHomOmega 𝒞 X
  map_rel_iff' {P Q} := by
    change 𝒞.predEquiv X ((𝒞.predEquiv X).symm P) ≤
      𝒞.predEquiv X ((𝒞.predEquiv X).symm Q) ↔ P ≤ Q
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Definitional unfolding of `H.subobjectEquivHomOmegaOrderIso X`. -/
theorem subobjectEquivHomOmegaOrderIso_def (X : C) :
    (H.subobjectEquivHomOmegaOrderIso X).toEquiv = subobjectEquivHomOmega 𝒞 X := rfl

/-- Pullback along any morphism `f : W ⟶ X` defines a Heyting algebra homomorphism
`H.pullbackHeytingHom f : Subobject X → H.heytingAlgebraSubobject W` without requiring colimits or
regularity in `C`. -/
@[expose]
noncomputable def pullbackHeytingHom {W X : C} (f : W ⟶ X) :
    @HeytingHom (Subobject X) (Subobject W)
      (H.heytingAlgebraSubobject X) (H.heytingAlgebraSubobject W) :=
  let _ := H.heytingAlgebraSubobject X
  let _ := H.heytingAlgebraSubobject W
  have hsymm : ∀ R : Subobject X,
      (𝒞.predEquiv W).symm ((Subobject.pullback f).obj R) = f ≫ (𝒞.predEquiv X).symm R :=
    fun R ↦ (𝒞.predEquiv W).injective <| by
      rw [Equiv.apply_symm_apply, 𝒞.predEquiv_comp, Equiv.apply_symm_apply]
  { toFun := (Subobject.pullback f).obj
    map_sup' := fun P Q ↦ by
      simp only [heytingAlgebraSubobject_sup, ← 𝒞.predEquiv_comp, ← Category.assoc, hsymm]
      congr 2; ext <;> simp
    map_inf' := Subobject.inf_pullback f
    map_bot' := by
      simp only [heytingAlgebraSubobject_bot, ← 𝒞.predEquiv_comp, H.comp_botConst]
    map_himp' := fun P Q ↦ by
      simp only [heytingAlgebraSubobject_himp, ← 𝒞.predEquiv_comp, ← Category.assoc, hsymm]
      congr 2; ext <;> simp }

/-- Evaluation of `H.pullbackHeytingHom f` on `P : Subobject X`. -/
@[simp]
theorem pullbackHeytingHom_apply {W X : C} (f : W ⟶ X) (P : Subobject X) :
    H.pullbackHeytingHom f P = (Subobject.pullback f).obj P := rfl

/-- Precomposition with any morphism `f : W ⟶ X` defines a Heyting algebra homomorphism
`H.precompHeytingHom f` from `H.heytingAlgebraHomOmega X` to `H.heytingAlgebraHomOmega W`. -/
@[expose]
noncomputable def precompHeytingHom {W X : C} (f : W ⟶ X) :
    @HeytingHom (X ⟶ 𝒞.Ω) (W ⟶ 𝒞.Ω)
      (H.heytingAlgebraHomOmega X) (H.heytingAlgebraHomOmega W) :=
  let _ := H.heytingAlgebraHomOmega X
  let _ := H.heytingAlgebraHomOmega W
  { toFun := fun φ ↦ f ≫ φ
    map_sup' := fun φ ψ ↦ by
      simp only [heytingAlgebraHomOmega_sup, ← Category.assoc]; congr 1; ext <;> simp
    map_inf' := fun φ ψ ↦ by
      simp only [heytingAlgebraHomOmega_inf, ← Category.assoc]; congr 1; ext <;> simp
    map_bot' := H.comp_botConst f
    map_himp' := fun φ ψ ↦ by
      simp only [heytingAlgebraHomOmega_himp, ← Category.assoc]; congr 1; ext <;> simp }

/-- Evaluation of `H.precompHeytingHom f` on `φ : X ⟶ 𝒞.Ω`. -/
@[simp]
theorem precompHeytingHom_apply {W X : C} (f : W ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    H.precompHeytingHom f φ = f ≫ φ := rfl

/-- Internal commutativity of `H.disjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem disjHom_comm {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ ψ ≫ H.disjHom = Limits.prod.lift ψ φ ≫ H.disjHom := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_comm φ ψ

/-- Internal associativity of `H.disjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem disjHom_assoc {X : C} (φ ψ θ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (Limits.prod.lift φ ψ ≫ H.disjHom) θ ≫ H.disjHom =
      Limits.prod.lift φ (Limits.prod.lift ψ θ ≫ H.disjHom) ≫ H.disjHom := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_assoc φ ψ θ

/-- Internal idempotence of `H.disjHom` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem disjHom_idem {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ φ ≫ H.disjHom = φ := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_idem φ

/-- Internal distributivity of `H.conjHom` over `H.disjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem conjHom_disjHom_distrib {X : C} (φ ψ θ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (Limits.prod.lift ψ θ ≫ H.disjHom) ≫ H.conjHom =
      Limits.prod.lift (Limits.prod.lift φ ψ ≫ H.conjHom)
        (Limits.prod.lift φ θ ≫ H.conjHom) ≫ H.disjHom := by
  let _ := H.heytingAlgebraHomOmega X; exact inf_sup_left φ ψ θ

/-- Internal distributivity of `H.disjHom` over `H.conjHom` on `(X ⟶ 𝒞.Ω)`. -/
theorem disjHom_conjHom_distrib {X : C} (φ ψ θ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (Limits.prod.lift ψ θ ≫ H.conjHom) ≫ H.disjHom =
      Limits.prod.lift (Limits.prod.lift φ ψ ≫ H.disjHom)
        (Limits.prod.lift φ θ ≫ H.disjHom) ≫ H.conjHom := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_inf_left φ ψ θ

/-- Left unit law of `H.botConst X` for `H.disjHom`. -/
@[simp, grind =]
theorem botConst_disjHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (H.botConst X) φ ≫ H.disjHom = φ := by
  let _ := H.heytingAlgebraHomOmega X; exact bot_sup_eq φ

/-- Right unit law of `H.botConst X` for `H.disjHom`. -/
@[simp, grind =]
theorem disjHom_botConst {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (H.botConst X) ≫ H.disjHom = φ := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_bot_eq φ

/-- Right absorption law of `𝒞.trueConst X` for `H.disjHom`. -/
@[simp, grind =]
theorem disjHom_trueConst {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (𝒞.trueConst X) ≫ H.disjHom = 𝒞.trueConst X := by
  let _ := H.heytingAlgebraHomOmega X; exact sup_top_eq φ

/-- Left absorption law of `𝒞.trueConst X` for `H.disjHom`. -/
@[simp, grind =]
theorem trueConst_disjHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (𝒞.trueConst X) φ ≫ H.disjHom = 𝒞.trueConst X := by
  let _ := H.heytingAlgebraHomOmega X; exact top_sup_eq φ

/-- Right absorption law of `H.botConst X` for `H.conjHom`. -/
@[simp, grind =]
theorem conjHom_botConst {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (H.botConst X) ≫ H.conjHom = H.botConst X := by
  let _ := H.heytingAlgebraHomOmega X; exact inf_bot_eq φ

/-- Left absorption law of `H.botConst X` for `H.conjHom`. -/
@[simp, grind =]
theorem botConst_conjHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (H.botConst X) φ ≫ H.conjHom = H.botConst X := by
  let _ := H.heytingAlgebraHomOmega X; exact bot_inf_eq φ

/-- Internal non-contradiction law `φ ∧ ¬φ = ⊥` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem negHom_law {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ (φ ≫ H.negHom) ≫ H.conjHom = H.botConst X :=
  @inf_compl_eq_bot _ (H.heytingAlgebraHomOmega X) φ

/-- Ex falso quodlibet `(⊥ ⇒ φ) = ⊤` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem botConst_impHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (H.botConst X) φ ≫ H.impHom = 𝒞.trueConst X :=
  @bot_himp _ (H.heytingAlgebraHomOmega X) φ

/-- Truth implication `(⊤ ⇒ φ) = φ` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem trueConst_impHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift (𝒞.trueConst X) φ ≫ H.impHom = φ :=
  @top_himp _ (H.heytingAlgebraHomOmega X).toGeneralizedHeytingAlgebra φ

/-- Self-implication `(φ ⇒ φ) = ⊤` on `(X ⟶ 𝒞.Ω)`. -/
@[simp, grind =]
theorem impHom_self {X : C} (φ : X ⟶ 𝒞.Ω) :
    Limits.prod.lift φ φ ≫ H.impHom = 𝒞.trueConst X :=
  @himp_self _ (H.heytingAlgebraHomOmega X).toGeneralizedHeytingAlgebra φ

/-- Intuitionistic double-negation introduction `φ ≤ ¬¬φ` on `(X ⟶ 𝒞.Ω)`. -/
theorem le_negHom_negHom {X : C} (φ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X φ ≤ 𝒞.predEquiv X (φ ≫ H.negHom ≫ H.negHom) := by
  have h : @LE.le _ (H.heytingAlgebraHomOmega X).toLE φ
      (@Compl.compl _ (H.heytingAlgebraHomOmega X).toCompl
        (@Compl.compl _ (H.heytingAlgebraHomOmega X).toCompl φ)) :=
    @le_compl_compl _ (H.heytingAlgebraHomOmega X) φ
  change 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ((φ ≫ H.negHom) ≫ H.negHom) at h
  rwa [Category.assoc] at h

/-- Universal commutativity of `H.disjHom` on `𝒞.Ω ⨯ 𝒞.Ω`. -/
@[reassoc (attr := simp), grind =]
theorem swap_comp_disjHom :
    Limits.prod.lift (Limits.prod.snd : Limits.prod 𝒞.Ω 𝒞.Ω ⟶ 𝒞.Ω) Limits.prod.fst ≫ H.disjHom =
      H.disjHom :=
  (H.disjHom_comm Limits.prod.snd Limits.prod.fst).trans (by simp)

/-- Universal idempotence of `H.disjHom` on `𝒞.Ω`. -/
@[reassoc, grind =]
theorem diag_comp_disjHom :
    Limits.diag 𝒞.Ω ≫ H.disjHom = 𝟙 𝒞.Ω :=
  H.disjHom_idem (𝟙 𝒞.Ω)

end API

/-- In any Heyting category, `H.heytingAlgebraSubobject X` agrees with the canonical
`Subobject.heytingAlgebra X`. -/
theorem heytingAlgebraSubobject_eq_canonical {C : Type u} [Category.{v} C]
    [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C] [IsHeytingCategory C]
    {𝒞 : SubobjectClassifier C} (H : InternalHeytingAlgebra 𝒞) (X : C) :
    H.heytingAlgebraSubobject X = Subobject.heytingAlgebra X :=
  heytingAlgebra_eq_of_le_eq (H.heytingAlgebraSubobject X) (Subobject.heytingAlgebra X) rfl

end InternalHeytingAlgebra

end InternalHeytingAlgebra

/-! ### 5. Lawvere–Tierney Topologies and Universal Closure Operators -/

section LawvereTierneyTopologies

/-- An internal Lawvere–Tierney topology (local operator) on a subobject classifier `𝒞`. -/
abbrev LawvereTierneyTopology {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (𝒞 : SubobjectClassifier C) :=
  CategoryTheory.Subobject.LawvereTierneyModality 𝒞

/-- A universal subobject closure operator on a category `C` with pullbacks. -/
abbrev UniversalClosureOperator (C : Type u) [Category.{v} C] [HasPullbacks C] :=
  CategoryTheory.Subobject.UniversalSubobjectClosure C

/-- Canonical order isomorphism `LawvereTierneyTopology 𝒞 ≃o UniversalClosureOperator C` between
internal Lawvere–Tierney topologies on `𝒞` and universal subobject closure operators on `C`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lawvereTierney_universalClosure_bijection {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) :
    LawvereTierneyTopology 𝒞 ≃o UniversalClosureOperator C :=
  CategoryTheory.Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞

/-- Definitional unfolding of `lawvereTierney_universalClosure_bijection 𝒞`. -/
theorem lawvereTierney_universalClosure_bijection_def {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) :
    lawvereTierney_universalClosure_bijection 𝒞 =
      CategoryTheory.Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞 := rfl

/-- Forward evaluation of `lawvereTierney_universalClosure_bijection 𝒞` on `j`. -/
@[simp, grind =]
theorem lawvereTierney_universalClosure_bijection_apply {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) (j : LawvereTierneyTopology 𝒞) :
    lawvereTierney_universalClosure_bijection 𝒞 j = j.toUniversalClosure := rfl

/-- Inverse evaluation of `(lawvereTierney_universalClosure_bijection 𝒞).symm` on `c`. -/
@[simp, grind =]
theorem lawvereTierney_universalClosure_bijection_symm_apply {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) (c : UniversalClosureOperator C) :
    (lawvereTierney_universalClosure_bijection 𝒞).symm c =
      CategoryTheory.Subobject.LawvereTierneyModality.ofUniversalClosure 𝒞 c := rfl

/-- Evaluation of the universal closure operator associated to `j` on `P : Subobject X`. -/
theorem lawvereTierney_universalClosure_cl_apply {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) (j : LawvereTierneyTopology 𝒞)
    (X : C) (P : Subobject X) :
    (lawvereTierney_universalClosure_bijection 𝒞 j).cl X P = j.eval X P := rfl

/-- Underlying endomorphism of `𝒞.Ω` reconstructed from a universal closure operator `c`. -/
theorem lawvereTierney_universalClosure_symm_hom {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (𝒞 : SubobjectClassifier C) (c : UniversalClosureOperator C) :
    ((lawvereTierney_universalClosure_bijection 𝒞).symm c).hom =
      (𝒞.predEquiv 𝒞.Ω).symm (c.cl 𝒞.Ω 𝒞.truth_as_subobject) := rfl

namespace LawvereTierneyTopology

section DenseAndClosed

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] {𝒞 : SubobjectClassifier C}

/-- A subobject `P : Subobject X` is `j`-dense for a Lawvere–Tierney topology `j` if its
`j`-closure `j.eval X P` is `⊤ : Subobject X`. -/
@[expose]
def IsDenseSubobject (j : LawvereTierneyTopology 𝒞) {X : C} (P : Subobject X) : Prop :=
  j.eval X P = ⊤

/-- Definitional characterization of `j.IsDenseSubobject P` as `j.eval X P = ⊤`. -/
theorem isDenseSubobject_def (j : LawvereTierneyTopology 𝒞) {X : C} (P : Subobject X) :
    j.IsDenseSubobject P ↔ j.eval X P = ⊤ :=
  Iff.rfl

/-- The top subobject `⊤ : Subobject X` is `j`-dense for every Lawvere–Tierney topology `j`. -/
@[simp]
theorem isDenseSubobject_top (j : LawvereTierneyTopology 𝒞) (X : C) :
    j.IsDenseSubobject (⊤ : Subobject X) :=
  j.eval_top X

/-- Binary meets of `j`-dense subobjects are `j`-dense. -/
theorem isDenseSubobject_inf (j : LawvereTierneyTopology 𝒞) {X : C} {P Q : Subobject X}
    (hP : j.IsDenseSubobject P) (hQ : j.IsDenseSubobject Q) :
    j.IsDenseSubobject (P ⊓ Q) := by
  rw [IsDenseSubobject, j.eval_inf, hP, hQ, top_inf_eq]

/-- Pullbacks of `j`-dense subobjects along any morphism `f : W ⟶ X` are `j`-dense. -/
theorem isDenseSubobject_pullback (j : LawvereTierneyTopology 𝒞) {W X : C} (f : W ⟶ X)
    {P : Subobject X} (hP : j.IsDenseSubobject P) :
    j.IsDenseSubobject ((Subobject.pullback f).obj P) := by
  rw [IsDenseSubobject, ← j.pullback_eval, hP, Subobject.pullback_top]

/-- Upward closure of `j`-density: if `P ≤ Q` and `P` is `j`-dense, then `Q` is `j`-dense. -/
theorem isDenseSubobject_of_le (j : LawvereTierneyTopology 𝒞) {X : C} {P Q : Subobject X}
    (hPQ : P ≤ Q) (hP : j.IsDenseSubobject P) :
    j.IsDenseSubobject Q :=
  top_unique (hP ▸ j.monotone_eval X hPQ)

/-- Characteristic-morphism criterion for `j`-density: `P : Subobject X` is `j`-dense if and only
if `𝒞.χ P.arrow ≫ j.hom = 𝒞.trueConst X`. -/
theorem isDenseSubobject_iff_comp_eq_trueConst (j : LawvereTierneyTopology 𝒞) {X : C}
    (P : Subobject X) :
    j.IsDenseSubobject P ↔ 𝒞.χ P.arrow ≫ j.hom = 𝒞.trueConst X := by
  rw [IsDenseSubobject, j.eval_def, 𝒞.predEquiv_symm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, 𝒞.predEquiv_trueConst]⟩
  have h1 := congrArg (𝒞.predEquiv X).symm h
  rwa [Equiv.symm_apply_apply, 𝒞.predEquiv_symm_top] at h1

/-- A subobject `P : Subobject X` is `j`-closed for a Lawvere–Tierney topology `j` if it is fixed
by `j.eval X`, i.e., `j.eval X P = P`. -/
@[expose]
def IsClosedSubobject (j : LawvereTierneyTopology 𝒞) {X : C} (P : Subobject X) : Prop :=
  j.eval X P = P

/-- Definitional characterization of `j.IsClosedSubobject P` as `j.eval X P = P`. -/
theorem isClosedSubobject_def (j : LawvereTierneyTopology 𝒞) {X : C} (P : Subobject X) :
    j.IsClosedSubobject P ↔ j.eval X P = P :=
  Iff.rfl

/-- The top subobject `⊤ : Subobject X` is `j`-closed for every Lawvere–Tierney topology `j`. -/
@[simp]
theorem isClosedSubobject_top (j : LawvereTierneyTopology 𝒞) (X : C) :
    j.IsClosedSubobject (⊤ : Subobject X) :=
  j.eval_top X

/-- Binary meets of `j`-closed subobjects are `j`-closed. -/
theorem isClosedSubobject_inf (j : LawvereTierneyTopology 𝒞) {X : C} {P Q : Subobject X}
    (hP : j.IsClosedSubobject P) (hQ : j.IsClosedSubobject Q) :
    j.IsClosedSubobject (P ⊓ Q) := by
  rw [IsClosedSubobject, j.eval_inf, hP, hQ]

/-- Pullbacks of `j`-closed subobjects along any morphism `f : W ⟶ X` are `j`-closed. -/
theorem isClosedSubobject_pullback (j : LawvereTierneyTopology 𝒞) {W X : C} (f : W ⟶ X)
    {P : Subobject X} (hP : j.IsClosedSubobject P) :
    j.IsClosedSubobject ((Subobject.pullback f).obj P) := by
  rw [IsClosedSubobject, ← j.pullback_eval, hP]

/-- For every subobject `P : Subobject X`, its closure `j.eval X P` is `j`-closed. -/
@[simp]
theorem isClosedSubobject_eval (j : LawvereTierneyTopology 𝒞) (X : C) (P : Subobject X) :
    j.IsClosedSubobject (j.eval X P) :=
  j.eval_idem X P

/-- Heyting implication into a `j`-closed subobject is `j`-closed: if `Q` is `j`-closed, then
`𝒞.subobjectHimp P Q` is `j`-closed for every `P : Subobject X`. -/
theorem isClosedSubobject_subobjectHimp (j : LawvereTierneyTopology 𝒞) {X : C}
    (P : Subobject X) {Q : Subobject X} (hQ : j.IsClosedSubobject Q) :
    j.IsClosedSubobject (𝒞.subobjectHimp P Q) := by
  refine le_antisymm ?_ (j.le_eval X _)
  rw [𝒞.le_subobjectHimp_iff]
  calc
    j.eval X (𝒞.subobjectHimp P Q) ⊓ P
      ≤ j.eval X (𝒞.subobjectHimp P Q) ⊓ j.eval X P :=
        _root_.inf_le_inf_left _ (j.le_eval X P)
    _ = j.eval X (𝒞.subobjectHimp P Q ⊓ P) := (j.eval_inf X _ _).symm
    _ ≤ j.eval X Q := j.monotone_eval X ((𝒞.le_subobjectHimp_iff _ P Q).mp le_rfl)
    _ = Q := hQ

/-- Characteristic-morphism criterion for `j`-closedness: `P : Subobject X` is `j`-closed if and
only if `𝒞.χ P.arrow ≫ j.hom = 𝒞.χ P.arrow`. -/
theorem isClosedSubobject_iff_comp_eq_chi (j : LawvereTierneyTopology 𝒞) {X : C}
    (P : Subobject X) :
    j.IsClosedSubobject P ↔ 𝒞.χ P.arrow ≫ j.hom = 𝒞.χ P.arrow := by
  rw [IsClosedSubobject, j.eval_def, 𝒞.predEquiv_symm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, 𝒞.predEquiv_χ, Subobject.mk_arrow]⟩
  have h1 := congrArg (𝒞.predEquiv X).symm h
  rwa [Equiv.symm_apply_apply, 𝒞.predEquiv_symm_apply] at h1

/-- A subobject is simultaneously `j`-dense and `j`-closed if and only if it equals `⊤`. -/
theorem isDenseSubobject_and_isClosedSubobject_iff (j : LawvereTierneyTopology 𝒞) {X : C}
    (P : Subobject X) :
    j.IsDenseSubobject P ∧ j.IsClosedSubobject P ↔ P = ⊤ :=
  ⟨fun ⟨hd, hc⟩ ↦ hc.symm.trans hd,
    fun h ↦ h ▸ ⟨j.isDenseSubobject_top X, j.isClosedSubobject_top X⟩⟩

end DenseAndClosed

end LawvereTierneyTopology

/-- The double-negation Lawvere–Tierney topology `¬¬` on a subobject classifier `𝒞` in a category
with finite limits and strict initial objects. -/
@[expose]
noncomputable def doubleNegTopology {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasInitial C] [HasStrictInitialObjects C] (𝒞 : SubobjectClassifier C) :
    LawvereTierneyTopology 𝒞 :=
  CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞

/-- Definitional unfolding of `doubleNegTopology 𝒞`. -/
theorem doubleNegTopology_def {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasInitial C] [HasStrictInitialObjects C] (𝒞 : SubobjectClassifier C) :
    doubleNegTopology 𝒞 = CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞 := rfl

/-- The underlying endomorphism of `doubleNegTopology 𝒞` is `𝒞.negHom ≫ 𝒞.negHom`. -/
@[simp, grind =]
theorem doubleNegTopology_hom {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasInitial C] [HasStrictInitialObjects C] (𝒞 : SubobjectClassifier C) :
    (doubleNegTopology 𝒞).hom = 𝒞.negHom ≫ 𝒞.negHom := rfl

/-- Evaluation of `doubleNegTopology 𝒞` on a subobject `P : Subobject X` is the double
pseudocomplement `𝒞.subobjectCompl (𝒞.subobjectCompl P)`. -/
@[simp, grind =]
theorem doubleNegTopology_eval {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [HasInitial C] [HasStrictInitialObjects C] (𝒞 : SubobjectClassifier C)
    (X : C) (P : Subobject X) :
    (doubleNegTopology 𝒞).eval X P = 𝒞.subobjectCompl (𝒞.subobjectCompl P) :=
  CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg_eval 𝒞 X P

end LawvereTierneyTopologies

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Canonical internal Heyting algebra structure on `Types.classifier.{u}` in `Type u`. -/
noncomputable def typesInternalHeytingAlgebra :
    InternalHeytingAlgebra Types.classifier.{u} :=
  internalHeytingAlgebra_on_omega Types.classifier.{u}

/-- In `Type u`, every monomorphism is regular and `Type u` is balanced. -/
theorem types_mono_isRegular_balanced :
    (∀ {X Y : Type u} (m : X ⟶ Y) [Mono m], IsRegularMono m) ∧ Balanced (Type u) :=
  topos_mono_isRegular_balanced (C := Type u)

/-- Strict separation `⊥ < ⊤` in the lattice of Lawvere–Tierney topologies on `Types.classifier`. -/
theorem types_bot_lt_top_lawvereTierneyTopology :
    (⊥ : LawvereTierneyTopology Types.classifier.{u}) < ⊤ :=
  Types.bot_lt_top_lawvereTierneyModality.{u}

/-- Non-triviality witness for Lawvere–Tierney topologies on `Types.classifier.{u}`. -/
theorem types_nontrivial_lawvereTierneyTopology :
    Nontrivial (LawvereTierneyTopology Types.classifier.{u}) :=
  inferInstance

/-- Sharpness witness: there exists an endomorphism of `Types.classifier.{u}.Ω` that is not the
underlying morphism of any Lawvere–Tierney topology. -/
theorem exists_end_not_lawvereTierneyTopology :
    ∃ f : Types.classifier.{u}.Ω ⟶ Types.classifier.{u}.Ω,
      ¬ ∃ j : LawvereTierneyTopology Types.classifier.{u}, j.hom = f :=
  Types.exists_end_not_lawvereTierneyModality.{u}

/-- Intuitionistic (non-Boolean) elementary topos witness: the Sierpiński presheaf topos
`(Fin 2)ᵒᵖ ⥤ Type 0` admits a subobject classifier `𝒞` carrying an internal Heyting algebra
`internalHeytingAlgebra_on_omega 𝒞` whose subobject lattice `Subobject (⊤_ _)` fails the law
of excluded middle. -/
theorem sierpinski_internalHeytingAlgebra_and_not_boolean :
    ∃ (𝒞 : SubobjectClassifier ((Fin 2)ᵒᵖ ⥤ Type 0)),
      Nonempty (InternalHeytingAlgebra 𝒞) ∧
        ∃ P : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)), P ⊔ Pᶜ ≠ ⊤ := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := (Fin 2)ᵒᵖ ⥤ Type 0)
  exact ⟨𝒞, ⟨internalHeytingAlgebra_on_omega 𝒞⟩, exists_subobject_sup_compl_ne_top_sierpinski⟩

/-- Non-Boolean witness directly in the impredicative subobject Heyting algebra
`H.heytingAlgebraSubobject` of the Sierpiński presheaf topos `(Fin 2)ᵒᵖ ⥤ Type 0`. -/
theorem sierpinski_impredicativeHeyting_not_boolean :
    ∃ (𝒞 : SubobjectClassifier ((Fin 2)ᵒᵖ ⥤ Type 0)) (H : InternalHeytingAlgebra 𝒞),
      let _ := H.heytingAlgebraSubobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0))
      ∃ P : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)), P ⊔ Pᶜ ≠ ⊤ := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := (Fin 2)ᵒᵖ ⥤ Type 0)
  let H := internalHeytingAlgebra_on_omega 𝒞
  refine ⟨𝒞, H, ?_⟩
  dsimp only
  rw [H.heytingAlgebraSubobject_eq_canonical]
  exact exists_subobject_sup_compl_ne_top_sierpinski

/-- Negative witness: the thin poset category `Fin 2` is not balanced, since `0 ≤ 1` is both
monic and epic yet not an isomorphism. -/
theorem not_balanced_fin2 : ¬ Balanced (Fin 2) := by
  intro hBal
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have _ : Mono f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have _ : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have _ : IsIso f := isIso_of_mono_of_epi f
  have hle : (1 : Fin 2) ≤ 0 := leOfHom (inv f)
  exact absurd hle (by decide)

/-- Negative witness: the thin poset category `Fin 2` does not admit a subobject classifier. -/
theorem not_hasSubobjectClassifier_fin2 : ¬ HasSubobjectClassifier (Fin 2) := fun _ ↦
  not_balanced_fin2 (balanced_of_hasSubobjectClassifier (C := Fin 2))

end Witnesses

end AccessibleTopos
end CategoryTheory
