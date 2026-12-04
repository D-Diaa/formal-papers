module

public import PaperLib.CategoryTheory.Limits.CategoricalQuotient.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Opposites

import Mathlib.Algebra.Ring.Prod

/-!
# Commuting Actions, Iterated Categorical Quotients, and Invariant Subalgebras

This module develops the descent of commuting endomorphism families across universal categorical
quotients (`PaperLib.CategoryTheory.IsCategoricalQuotient`), the iterated Fubini law identifying
sequential quotients by commuting actions with the product-action quotient, and the affine
invariant-ring realization of categorical quotients in `(CommAlgCat R)ᵒᵖ`.

## Main definitions

- `PaperLib.CategoryTheory.ActionsCommute`, `PaperLib.CategoryTheory.sumAction`,
  `PaperLib.CategoryTheory.prodAction`: pointwise commutativity of two endomorphism families
  `actG : G → (X ⟶ X)` and `actA : A → (X ⟶ X)`, their disjoint-sum action `G ⊕ A → (X ⟶ X)`,
  and their combined product action `G × A → (X ⟶ X)`.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingEnd`: descent of a commuting action
  `actA` across a categorical quotient `π : X ⟶ Y` of `actG`.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingSquareDesc`: canonical comparison arrow
  `XA ⟶ YA` in the commuting quotient square `X ⟶ XA ⟶ YA = X ⟶ Y ⟶ YA`.
- `PaperLib.CommAlgCat.invariantSubalgebra`, `PaperLib.CommAlgCat.opEndOfAlgEquiv`: invariant
  subalgebra `A^G` of a commutative `R`-algebra under `G → (A ≃ₐ[R] A)` and the induced
  contravariant endomorphism family in `(CommAlgCat R)ᵒᵖ`.
- `PaperLib.CommAlgCat.prodSwapAlgEquiv`, `PaperLib.CommAlgCat.diagonalToProdInvariantAlgEquiv`:
  coordinate transposition on `R × R` and diagonal identification of its invariant subalgebra
  with `R`.

## Main results

- `PaperLib.CategoryTheory.isGInvariantHom_sumAction_iff`,
  `PaperLib.CategoryTheory.isGInvariantHom_prodAction_iff_of_hasId`: characterizations of invariance
  under disjoint-sum and unital product actions.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.fac_commutingEnd`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingEnd_eq_of_fac`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.existsUnique_commutingEnd`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingEnd_id_of_eq_id`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingEnd_comp_of_eq_comp`: existence,
  uniqueness, and functoriality of the descended commuting action.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.comp_of_commuting`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.fac_commutingSquareDesc`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.isCategoricalQuotient_commutingSquareDesc`:
  iterated categorical quotients and the categorical Fubini quotient square.
- `PaperLib.CommAlgCat.isGInvariantHom_op_iff`,
  `PaperLib.CommAlgCat.isCategoricalQuotient_op_invariantSubalgebraVal`: proof that
  `op (val) : op A ⟶ op (A^G)` is a universal categorical quotient in `(CommAlgCat R)ᵒᵖ`.
- `PaperLib.CommAlgCat.isCategoricalQuotient_op_prodSwap`: nontrivial categorical quotient witness
  on `R × R` under coordinate transposition.

## References

- David Mumford, John Fogarty, and Frances Kirwan, *Geometric Invariant Theory*, 3rd ed.,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 34, Springer-Verlag, Berlin, 1994,
  doi:10.1007/978-3-642-57916-5.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.
-/

public section

universe v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

section CommutingDescent

variable {C : Type u} [Category.{v} C] {G A : Type*} {X Y : C}

/-- Two families of endomorphisms `actG : G → (X ⟶ X)` and `actA : A → (X ⟶ X)` commute pointwise
if `actG g ≫ actA a = actA a ≫ actG g` for every `g : G` and `a : A`. -/
def ActionsCommute (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) : Prop :=
  ∀ (g : G) (a : A), actG g ≫ actA a = actA a ≫ actG g

lemma actionsCommute_def (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) :
    ActionsCommute actG actA = ∀ (g : G) (a : A), actG g ≫ actA a = actA a ≫ actG g :=
  (rfl)

@[grind =]
lemma actionsCommute_iff (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) :
    ActionsCommute actG actA ↔ ∀ (g : G) (a : A), actG g ≫ actA a = actA a ≫ actG g :=
  (Iff.rfl)

/-- Symmetry of pointwise commutativity between two endomorphism families on `X`. -/
theorem ActionsCommute.symm {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    (h : ActionsCommute actG actA) : ActionsCommute actA actG :=
  fun a g ↦ (h g a).symm

/-- Combined disjoint-sum endomorphism family `G ⊕ A → (X ⟶ X)` indexing both `actG` and `actA`
without requiring identity elements. -/
def sumAction (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) : G ⊕ A → (X ⟶ X)
  | Sum.inl g => actG g
  | Sum.inr a => actA a

/-- Definitional equation for `PaperLib.CategoryTheory.sumAction`. -/
lemma sumAction_def (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) :
    sumAction actG actA = Sum.elim actG actA := by
  funext s
  cases s <;> rfl

@[simp]
lemma sumAction_inl (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) (g : G) :
    sumAction actG actA (Sum.inl g) = actG g :=
  (rfl)

@[simp]
lemma sumAction_inr (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) (a : A) :
    sumAction actG actA (Sum.inr a) = actA a :=
  (rfl)

/-- Combined product action `G × A → (X ⟶ X)` sending `(g, a)` to `actG g ≫ actA a`. -/
def prodAction (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) : G × A → (X ⟶ X) :=
  fun p ↦ actG p.1 ≫ actA p.2

@[simp, grind =]
lemma prodAction_apply (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) (p : G × A) :
    prodAction actG actA p = actG p.1 ≫ actA p.2 :=
  (rfl)

/-- A morphism `f : X ⟶ Z` is invariant under `sumAction actG actA` iff it is invariant under both
`actG` and `actA`. -/
@[grind =]
theorem isGInvariantHom_sumAction_iff (actG : G → (X ⟶ X)) (actA : A → (X ⟶ X)) {Z : C}
    (f : X ⟶ Z) :
    IsGInvariantHom (sumAction actG actA) f ↔
      IsGInvariantHom actG f ∧ IsGInvariantHom actA f := by
  rw [isGInvariantHom_iff, isGInvariantHom_iff, isGInvariantHom_iff]
  exact ⟨fun h ↦ ⟨fun g ↦ h (Sum.inl g), fun a ↦ h (Sum.inr a)⟩,
    fun ⟨hG, hA⟩ s ↦ Sum.casesOn s hG hA⟩

/-- When both `actG` and `actA` contain an element acting as `𝟙 X`, invariance under `prodAction`
is equivalent to joint invariance under `actG` and `actA`. -/
theorem isGInvariantHom_prodAction_iff_of_hasId {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    (g₀ : G) (hg₀ : actG g₀ = 𝟙 X) (a₀ : A) (ha₀ : actA a₀ = 𝟙 X) {Z : C} (f : X ⟶ Z) :
    IsGInvariantHom (prodAction actG actA) f ↔
      IsGInvariantHom actG f ∧ IsGInvariantHom actA f := by
  rw [isGInvariantHom_iff, isGInvariantHom_iff, isGInvariantHom_iff]
  refine ⟨fun h ↦ ⟨fun g ↦ ?_, fun a ↦ ?_⟩, fun ⟨hG, hA⟩ ⟨g, a⟩ ↦ ?_⟩
  · have hga := h (g, a₀)
    simpa [prodAction_apply, ha₀] using hga
  · have hga := h (g₀, a)
    simpa [prodAction_apply, hg₀] using hga
  · rw [prodAction_apply, Category.assoc, hA a, hG g]

namespace IsCategoricalQuotient

/-- If `actA` commutes pointwise with `actG`, then for each `a : A` the composite `actA a ≫ π` is
`G`-invariant along `π : X ⟶ Y`. -/
lemma isGInvariantHom_commuting_comp {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) {actA : A → (X ⟶ X)} (hcomm : ActionsCommute actG actA)
    (a : A) : IsGInvariantHom actG (actA a ≫ π) :=
  (isGInvariantHom_iff actG (actA a ≫ π)).mpr fun g ↦ by
    rw [← Category.assoc, hcomm g a, Category.assoc,
      (isGInvariantHom_iff actG π).mp hπ.isGInvariantHom g]

/-- **Descent of a commuting action to a categorical quotient**: when `actA` commutes pointwise
with `actG`, each `actA a` descends uniquely across a categorical quotient `π : X ⟶ Y` of `actG`
to an endomorphism `hπ.commutingEnd actA hcomm a : Y ⟶ Y`. -/
noncomputable def commutingEnd {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) (actA : A → (X ⟶ X)) (hcomm : ActionsCommute actG actA) :
    A → (Y ⟶ Y) :=
  fun a ↦ hπ.desc (hπ.isGInvariantHom_commuting_comp hcomm a)

/-- Intertwining equation `π ≫ hπ.commutingEnd actA hcomm a = actA a ≫ π`. -/
@[simp, reassoc]
theorem fac_commutingEnd {actG : G → (X ⟶ X)} {π : X ⟶ Y} (hπ : IsCategoricalQuotient actG π)
    (actA : A → (X ⟶ X)) (hcomm : ActionsCommute actG actA) (a : A) :
    π ≫ hπ.commutingEnd actA hcomm a = actA a ≫ π :=
  hπ.fac (hπ.isGInvariantHom_commuting_comp hcomm a)

/-- Uniqueness of the descended endomorphism `Y ⟶ Y` intertwining `actA a` across `π`. -/
theorem commutingEnd_eq_of_fac {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) {actA : A → (X ⟶ X)} (hcomm : ActionsCommute actG actA)
    {a : A} {u : Y ⟶ Y} (hu : π ≫ u = actA a ≫ π) :
    u = hπ.commutingEnd actA hcomm a :=
  hπ.desc_eq_of_fac (hπ.isGInvariantHom_commuting_comp hcomm a) hu

/-- Existence and uniqueness of the descended endomorphism on `Y` for each `a : A`. -/
theorem existsUnique_commutingEnd {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) {actA : A → (X ⟶ X)} (hcomm : ActionsCommute actG actA)
    (a : A) : ∃! u : Y ⟶ Y, π ≫ u = actA a ≫ π :=
  hπ.existsUnique_desc (hπ.isGInvariantHom_commuting_comp hcomm a)

/-- An element `a : A` acting as `𝟙 X` descends to `𝟙 Y`. -/
theorem commutingEnd_id_of_eq_id {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) {actA : A → (X ⟶ X)} (hcomm : ActionsCommute actG actA)
    {a : A} (ha : actA a = 𝟙 X) : hπ.commutingEnd actA hcomm a = 𝟙 Y :=
  (hπ.commutingEnd_eq_of_fac hcomm (by rw [ha, Category.comp_id, Category.id_comp])).symm

/-- Composition compatibility of `commutingEnd` when `actA c = actA a ≫ actA b`. -/
theorem commutingEnd_comp_of_eq_comp {actG : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient actG π) {actA : A → (X ⟶ X)} (hcomm : ActionsCommute actG actA)
    {a b c : A} (hab : actA c = actA a ≫ actA b) :
    hπ.commutingEnd actA hcomm c =
      hπ.commutingEnd actA hcomm a ≫ hπ.commutingEnd actA hcomm b := by
  symm
  apply hπ.commutingEnd_eq_of_fac hcomm
  rw [← Category.assoc, hπ.fac_commutingEnd, Category.assoc, hπ.fac_commutingEnd,
    ← Category.assoc, ← hab]

/-- **Iterated categorical quotient theorem**: if `πG : X ⟶ Y` is a categorical quotient for
`actG`, `actA` commutes pointwise with `actG`, and `qA : Y ⟶ YA` is a categorical quotient for
`hπG.commutingEnd actA hcomm`, then `πG ≫ qA : X ⟶ YA` is a categorical quotient for
`sumAction actG actA`. -/
theorem comp_of_commuting {YA : C} {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    {πG : X ⟶ Y} (hπG : IsCategoricalQuotient actG πG) (hcomm : ActionsCommute actG actA)
    {qA : Y ⟶ YA} (hqA : IsCategoricalQuotient (hπG.commutingEnd actA hcomm) qA) :
    IsCategoricalQuotient (sumAction actG actA) (πG ≫ qA) := by
  rw [isCategoricalQuotient_iff]
  refine ⟨(isGInvariantHom_sumAction_iff actG actA (πG ≫ qA)).mpr ⟨?_, ?_⟩, fun Z f hf ↦ ?_⟩
  · exact hπG.isGInvariantHom.comp qA
  · rw [isGInvariantHom_iff]
    intro a
    rw [← Category.assoc, ← hπG.fac_commutingEnd actA hcomm a, Category.assoc,
      (isGInvariantHom_iff _ _).mp hqA.isGInvariantHom a]
  · obtain ⟨hfG, hfA⟩ := (isGInvariantHom_sumAction_iff actG actA f).mp hf
    have hdescA : IsGInvariantHom (hπG.commutingEnd actA hcomm) (hπG.desc hfG) :=
      (isGInvariantHom_iff _ _).mpr fun a ↦
        hπG.hom_ext <| by
          rw [← Category.assoc, hπG.fac_commutingEnd, Category.assoc, hπG.fac,
            (isGInvariantHom_iff _ _).mp hfA a]
    refine ⟨hqA.desc hdescA, ?_, fun u hu ↦ ?_⟩
    · change (πG ≫ qA) ≫ hqA.desc hdescA = f
      rw [Category.assoc, hqA.fac, hπG.fac]
    · apply hqA.desc_eq_of_fac hdescA
      exact hπG.desc_eq_of_fac hfG (by simpa [Category.assoc] using hu)

/-- **Fubini commuting quotient morphism**: given categorical quotients `πG : X ⟶ Y` (for `actG`),
`πA : X ⟶ XA` (for `actA`), and `qA : Y ⟶ YA` (for `hπG.commutingEnd actA hcomm`), `πG ≫ qA`
factors uniquely through `πA : X ⟶ XA` via `commutingSquareDesc : XA ⟶ YA`. -/
noncomputable def commutingSquareDesc {XA YA : C} {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    {πG : X ⟶ Y} (hπG : IsCategoricalQuotient actG πG) (hcomm : ActionsCommute actG actA)
    {πA : X ⟶ XA} (hπA : IsCategoricalQuotient actA πA)
    {qA : Y ⟶ YA} (hqA : IsCategoricalQuotient (hπG.commutingEnd actA hcomm) qA) :
    XA ⟶ YA :=
  hπA.desc ((isGInvariantHom_sumAction_iff actG actA (πG ≫ qA)).mp
    (hπG.comp_of_commuting hcomm hqA).isGInvariantHom).2

/-- Definitional equation for `PaperLib.CategoryTheory.IsCategoricalQuotient.commutingSquareDesc`.
-/
lemma commutingSquareDesc_def {XA YA : C} {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    {πG : X ⟶ Y} (hπG : IsCategoricalQuotient actG πG) (hcomm : ActionsCommute actG actA)
    {πA : X ⟶ XA} (hπA : IsCategoricalQuotient actA πA)
    {qA : Y ⟶ YA} (hqA : IsCategoricalQuotient (hπG.commutingEnd actA hcomm) qA) :
    hπG.commutingSquareDesc hcomm hπA hqA =
      hπA.desc ((isGInvariantHom_sumAction_iff actG actA (πG ≫ qA)).mp
        (hπG.comp_of_commuting hcomm hqA).isGInvariantHom).2 :=
  (rfl)

/-- Commutativity of the quotient square `πA ≫ commutingSquareDesc = πG ≫ qA`. -/
@[simp, reassoc]
theorem fac_commutingSquareDesc {XA YA : C} {actG : G → (X ⟶ X)} {actA : A → (X ⟶ X)}
    {πG : X ⟶ Y} (hπG : IsCategoricalQuotient actG πG) (hcomm : ActionsCommute actG actA)
    {πA : X ⟶ XA} (hπA : IsCategoricalQuotient actA πA)
    {qA : Y ⟶ YA} (hqA : IsCategoricalQuotient (hπG.commutingEnd actA hcomm) qA) :
    πA ≫ hπG.commutingSquareDesc hcomm hπA hqA = πG ≫ qA :=
  hπA.fac _

/-- The vertical comparison arrow `commutingSquareDesc : XA ⟶ YA` is itself the categorical
quotient of `XA` by the descended `G`-action `hπA.commutingEnd actG hcomm.symm`. -/
theorem isCategoricalQuotient_commutingSquareDesc {XA YA : C} {actG : G → (X ⟶ X)}
    {actA : A → (X ⟶ X)} {πG : X ⟶ Y} (hπG : IsCategoricalQuotient actG πG)
    (hcomm : ActionsCommute actG actA) {πA : X ⟶ XA} (hπA : IsCategoricalQuotient actA πA)
    {qA : Y ⟶ YA} (hqA : IsCategoricalQuotient (hπG.commutingEnd actA hcomm) qA) :
    IsCategoricalQuotient (hπA.commutingEnd actG hcomm.symm)
      (hπG.commutingSquareDesc hcomm hπA hqA) := by
  have hcomp := hπG.comp_of_commuting hcomm hqA
  rw [isCategoricalQuotient_iff]
  refine ⟨(isGInvariantHom_iff _ _).mpr fun g ↦ hπA.hom_ext ?_, fun Z f hf ↦ ?_⟩
  · rw [← Category.assoc, hπA.fac_commutingEnd, Category.assoc, fac_commutingSquareDesc,
      ← Category.assoc, (isGInvariantHom_iff _ _).mp hπG.isGInvariantHom g]
  · have hfX : IsGInvariantHom (sumAction actG actA) (πA ≫ f) :=
      (isGInvariantHom_sumAction_iff actG actA (πA ≫ f)).mpr
        ⟨(isGInvariantHom_iff _ _).mpr fun g ↦ by
          rw [← Category.assoc, ← hπA.fac_commutingEnd actG hcomm.symm g,
            Category.assoc, (isGInvariantHom_iff _ _).mp hf g],
          hπA.isGInvariantHom.comp f⟩
    refine ⟨hcomp.desc hfX, hπA.hom_ext ?_, fun u hu ↦ ?_⟩
    · rw [← Category.assoc, fac_commutingSquareDesc, hcomp.fac]
    · apply hcomp.desc_eq_of_fac hfX
      rw [← fac_commutingSquareDesc hπG hcomm hπA hqA, Category.assoc, hu]

end IsCategoricalQuotient

end CommutingDescent

end CategoryTheory

/-! ### Invariant subalgebras and affine categorical quotients in `(CommAlgCat R)ᵒᵖ` -/

namespace CommAlgCat

open _root_.CategoryTheory Opposite PaperLib.CategoryTheory

section InvariantQuotient

variable {R : Type u} [CommRing R] {G : Type*} {A : Type v} [CommRing A] [Algebra R A]

variable (R) in
/-- The **invariant `R`-subalgebra** `A^G = {a ∈ A | ∀ g, ρ g a = a}` of a commutative `R`-algebra
`A` under a family of `R`-algebra automorphisms `ρ : G → (A ≃ₐ[R] A)`. -/
def invariantSubalgebra (ρ : G → (A ≃ₐ[R] A)) : Subalgebra R A where
  carrier := {a : A | ∀ g : G, ρ g a = a}
  mul_mem' {x y} hx hy g := by rw [map_mul, hx g, hy g]
  one_mem' g := map_one (ρ g)
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero (ρ g)
  algebraMap_mem' r g := AlgEquiv.commutes (ρ g) r

@[grind =]
theorem mem_invariantSubalgebra_iff {ρ : G → (A ≃ₐ[R] A)} {a : A} :
    a ∈ invariantSubalgebra R ρ ↔ ∀ g : G, ρ g a = a :=
  (Iff.rfl)

variable (R) in
/-- Contravariant endomorphism family on `op (CommAlgCat.of R A)` in `(CommAlgCat R)ᵒᵖ` induced by
`ρ : G → (A ≃ₐ[R] A)`. -/
def opEndOfAlgEquiv (ρ : G → (A ≃ₐ[R] A)) :
    G → (op (_root_.CommAlgCat.of R A) ⟶ op (_root_.CommAlgCat.of R A)) :=
  fun g ↦ (_root_.CommAlgCat.ofHom (ρ g).toAlgHom).op

@[simp]
theorem opEndOfAlgEquiv_apply (ρ : G → (A ≃ₐ[R] A)) (g : G) :
    opEndOfAlgEquiv R ρ g = (_root_.CommAlgCat.ofHom (ρ g).toAlgHom).op :=
  (rfl)

/-- In `(CommAlgCat R)ᵒᵖ`, an arrow `f : op (of R A) ⟶ Z` is `G`-invariant under
`opEndOfAlgEquiv R ρ` iff every element in the image of `f.unop.hom : Z.unop →ₐ[R] A` lies in
`invariantSubalgebra R ρ`. -/
theorem isGInvariantHom_op_iff (ρ : G → (A ≃ₐ[R] A)) {Z : (_root_.CommAlgCat.{v} R)ᵒᵖ}
    (f : op (_root_.CommAlgCat.of R A) ⟶ Z) :
    IsGInvariantHom (opEndOfAlgEquiv R ρ) f ↔
      ∀ z : Z.unop, f.unop.hom z ∈ invariantSubalgebra R ρ := by
  rw [isGInvariantHom_iff]
  refine ⟨fun h z g ↦ ?_, fun h g ↦ ?_⟩
  · have hg := congrArg Quiver.Hom.unop (h g)
    exact DFunLike.congr_fun (congrArg _root_.CommAlgCat.Hom.hom hg) z
  · apply Quiver.Hom.unop_inj
    exact _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ h z g)

variable (R) in
/-- **Affine categorical quotient theorem**: for any commutative `R`-algebra `A` and any family of
`R`-algebra automorphisms `ρ : G → (A ≃ₐ[R] A)`, the opposite inclusion morphism
`op (ofHom (invariantSubalgebra R ρ).val) : op (of R A) ⟶ op (of R (invariantSubalgebra R ρ))` is
a universal categorical quotient for `opEndOfAlgEquiv R ρ` in `(CommAlgCat R)ᵒᵖ`. -/
theorem isCategoricalQuotient_op_invariantSubalgebraVal (ρ : G → (A ≃ₐ[R] A)) :
    IsCategoricalQuotient (opEndOfAlgEquiv R ρ)
      (_root_.CommAlgCat.ofHom (invariantSubalgebra R ρ).val).op := by
  rw [isCategoricalQuotient_iff]
  refine ⟨(isGInvariantHom_op_iff ρ _).mpr fun x ↦ x.2, fun Z f hf ↦ ?_⟩
  have hmem := (isGInvariantHom_op_iff ρ f).mp hf
  let fBarAlg : Z.unop →ₐ[R] invariantSubalgebra R ρ := f.unop.hom.codRestrict _ hmem
  refine ⟨(_root_.CommAlgCat.ofHom fBarAlg).op, ?_, fun u hu ↦ ?_⟩
  · exact Quiver.Hom.unop_inj (_root_.CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))
  · apply Quiver.Hom.unop_inj
    refine _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ Subtype.ext ?_)
    have hval : ((u.unop.hom z : invariantSubalgebra R ρ) : A) = f.unop.hom z :=
      DFunLike.congr_fun
        (congrArg _root_.CommAlgCat.Hom.hom (congrArg Quiver.Hom.unop hu)) z
    exact hval

end InvariantQuotient

section ProdSwapWitness

/-- Coordinate-transposition `R`-algebra automorphism `(a, b) ↦ (b, a)` on `R × R`. -/
def prodSwapAlgEquiv (R : Type u) [CommRing R] : (R × R) ≃ₐ[R] (R × R) :=
  { AddEquiv.prodComm, MulEquiv.prodComm with
    commutes' _ := rfl }

@[simp]
theorem prodSwapAlgEquiv_apply (R : Type u) [CommRing R] (p : R × R) :
    prodSwapAlgEquiv R p = p.swap :=
  (rfl)

/-- Diagonal isomorphism `R ≃ₐ[R] invariantSubalgebra R (fun b : Bool ↦ if b then swap else id)`
identifying the swap-invariant subalgebra of `R × R` with `R`. -/
def diagonalToProdInvariantAlgEquiv (R : Type u) [CommRing R] :
    R ≃ₐ[R] invariantSubalgebra R
      (fun b : Bool ↦ if b then prodSwapAlgEquiv R else AlgEquiv.refl) where
  toFun r := ⟨(r, r), fun b ↦ by cases b <;> rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    have hswap : (x.1.2, x.1.1) = (x.1.1, x.1.2) := x.2 true
    exact Prod.ext rfl (congrArg Prod.fst hswap).symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation of `PaperLib.CommAlgCat.diagonalToProdInvariantAlgEquiv` sends `r` to `(r, r)`. -/
@[simp]
theorem diagonalToProdInvariantAlgEquiv_apply (R : Type u) [CommRing R] (r : R) :
    (diagonalToProdInvariantAlgEquiv R r : R × R) = (r, r) :=
  (rfl)

/-- The inverse of `PaperLib.CommAlgCat.diagonalToProdInvariantAlgEquiv` projects onto the first
coordinate. -/
@[simp]
theorem diagonalToProdInvariantAlgEquiv_symm_apply (R : Type u) [CommRing R]
    (x : invariantSubalgebra R
      (fun b : Bool ↦ if b then prodSwapAlgEquiv R else AlgEquiv.refl)) :
    (diagonalToProdInvariantAlgEquiv R).symm x = x.1.1 :=
  (rfl)

/-- The diagonal map `R →ₐ[R] R × R` gives a nontrivial universal categorical quotient in
`(CommAlgCat R)ᵒᵖ` for the `Bool`-action swapping coordinates of `R × R`. -/
theorem isCategoricalQuotient_op_prodSwap (R : Type u) [CommRing R] :
    IsCategoricalQuotient
      (opEndOfAlgEquiv R (fun b : Bool ↦ if b then prodSwapAlgEquiv R else AlgEquiv.refl))
      (_root_.CommAlgCat.ofHom (Algebra.ofId R (R × R))).op := by
  let ρ : Bool → ((R × R) ≃ₐ[R] (R × R)) :=
    fun b ↦ if b then prodSwapAlgEquiv R else AlgEquiv.refl
  have hq := isCategoricalQuotient_op_invariantSubalgebraVal R ρ
  let e : _root_.CommAlgCat.of R R ≅ _root_.CommAlgCat.of R (invariantSubalgebra R ρ) :=
    { hom := _root_.CommAlgCat.ofHom (diagonalToProdInvariantAlgEquiv R).toAlgHom
      inv := _root_.CommAlgCat.ofHom (diagonalToProdInvariantAlgEquiv R).symm.toAlgHom
      hom_inv_id := _root_.CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
      inv_hom_id := _root_.CommAlgCat.hom_ext
        (AlgHom.ext fun x ↦ (diagonalToProdInvariantAlgEquiv R).right_inv x) }
  have hcomp :
      (_root_.CommAlgCat.ofHom (invariantSubalgebra R ρ).val).op ≫ e.op.hom =
        (_root_.CommAlgCat.ofHom (Algebra.ofId R (R × R))).op :=
    Quiver.Hom.unop_inj (_root_.CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))
  rw [← hcomp]
  exact hq.of_iso e.op

end ProdSwapWitness

end CommAlgCat

end PaperLib
