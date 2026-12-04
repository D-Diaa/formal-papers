/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.Trivial
public import Mathlib.Data.ZMod.Defs

/-!
# Crossed $G$-Sets and the Freyd--Yetter Braided Monoidal Category

For a group $G$, a *crossed $G$-set* (also called a Yetter--Drinfeld set over $G$) is a left
$G$-set $X$ equipped with a $G$-valued weight map $|-| : X \to G$ that is equivariant with
respect to left conjugation on $G$:
$$|g \cdot x| = g |x| g^{-1} \qquad \text{for all } g \in G \text{ and } x \in X.$$
Morphisms of crossed $G$-sets are $G$-equivariant maps preserving weights ($|f(x)| = |x|$).

Crossed $G$-sets form a monoidal category under the Cartesian product $X \times Y$ with diagonal
$G$-action and multiplicative weight $|(x, y)| = |x| |y|$ (and unit $\ast$ with trivial action
and weight $1$). Unlike ordinary $G$-sets, crossed $G$-sets carry a genuinely non-symmetric
Freyd--Yetter braiding $\beta_{X, Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ given by
$$\beta_{X, Y}(x, y) = \bigl(y,\, |y|^{-1} \cdot x\bigr), \qquad
  \beta_{X, Y}^{-1}(y, x) = \bigl(|y| \cdot x,\, y\bigr).$$
Within PaperLib, all definitions and theorems in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.CrossedGSet`, `CategoryTheory.CrossedGSet.Hom`,
  `CategoryTheory.CrossedGSet.instCategory`, `CategoryTheory.CrossedGSet.instConcreteCategory`,
  `CategoryTheory.CrossedGSet.forget`, `CategoryTheory.CrossedGSet.isoMk`,
  `CategoryTheory.CrossedGSet.isoMkOfEquiv`: bundled crossed $G$-sets, weight-preserving
  equivariant morphisms, category structure (`Category.{u}` on `Type (u + 1)` objects with
  `Type u` morphisms), forgetful functor to `Action (Type u) G`, and isomorphism constructors.
* `CategoryTheory.CrossedGSet.trivial`, `CategoryTheory.CrossedGSet.trivialFunctor`,
  `CategoryTheory.CrossedGSet.ofCentral`, `CategoryTheory.CrossedGSet.conjSelf`,
  `CategoryTheory.CrossedGSet.leftRegularTrivial`, `CategoryTheory.CrossedGSet.weightHom`:
  canonical crossed $G$-sets (weight-$1$ actions, central-valued weights on trivial actions,
  self-conjugation on $G$, and weight-$1$ left regular action) and the universal weight morphism
  into `CrossedGSet.conjSelf G`.
* `CategoryTheory.CrossedGSet.instMonoidalCategory`,
  `CategoryTheory.CrossedGSet.instMonoidalForget`, `CategoryTheory.CrossedGSet.braiding`,
  `CategoryTheory.CrossedGSet.instBraidedCategory`: monoidal and Freyd--Yetter braided monoidal
  structures on `CrossedGSet G`, with strict monoidal forgetful functor.

## Main results

* `CategoryTheory.CrossedGSet.isIso_iff_bijective`,
  `CategoryTheory.CrossedGSet.instReflectsIsomorphismsForget`: detection of isomorphisms in
  `CrossedGSet G` via bijectivity and reflection of isomorphisms by `CrossedGSet.forget`.
* `CategoryTheory.CrossedGSet.trivialFunctorFullyFaithful`,
  `CategoryTheory.CrossedGSet.trivialFunctor_comp_forget`: full-and-faithful embedding of
  `Action (Type u) G` into `CrossedGSet G` with strict left inverse `CrossedGSet.forget`.
* `CategoryTheory.CrossedGSet.braiding_conjSelf_perm3_ne_swap`,
  `CategoryTheory.CrossedGSet.braiding_sq_conjSelf_perm3_ne_id`,
  `CategoryTheory.CrossedGSet.not_weight_eq_of_uninverted_braiding`,
  `CategoryTheory.CrossedGSet.weight_uninverted_braiding_of_commGroup`,
  `CategoryTheory.CrossedGSet.weight_uninverted_braiding_conjSelf_zmod3`: separation witnesses
  showing non-triviality and non-symmetry of the braiding on `Equiv.Perm (Fin 3)`, failure of
  weight preservation for the uninverted map $(x, y) \mapsto (y, |y| \cdot x)$ on
  `Equiv.Perm (Fin 3)`, and abelian collapse on `Multiplicative (ZMod 3)`.

## References

* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, Chapters IX,
  XI, and XIII, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015), American
  Mathematical Society (AMS), Providence, RI, Chapters 2 and 8, ISBN 978-1-4704-3441-0.

## Tags

crossed G-set, Yetter-Drinfeld module, Freyd-Yetter braiding, braided monoidal category, group
action
-/

public section

universe u

namespace CategoryTheory

open scoped PaperLib.Action
open MonoidalCategory BraidedCategory

/-! ### 1. Crossed G-Sets and Morphisms -/

/-- A *crossed $G$-set* (Yetter--Drinfeld set over $G$) is a left $G$-set `toAction` equipped
with a $G$-valued weight map `weight` satisfying conjugation equivariance
`weight (g • x) = g * weight x * g⁻¹`. -/
@[ext]
structure CrossedGSet (G : Type u) [Group G] : Type (u + 1) where
  /-- The underlying left `G`-set in `Action (Type u) G`. -/
  toAction : Action (Type u) G
  /-- The `G`-valued weight map on the underlying carrier. -/
  weight : toAction.V → G
  /-- Conjugation equivariance of the weight map. -/
  weight_smul : ∀ (g : G) (x : toAction.V), weight (toAction.ρ g x) = g * weight x * g⁻¹

namespace CrossedGSet

section Basic

variable {G : Type u} [Group G]

/-- Conjugation equivariance of `weight` expressed in terms of `toAction.ρ`. -/
@[simp, grind =]
theorem weight_ρ (X : CrossedGSet G) (g : G) (x : X.toAction.V) :
    X.weight (X.toAction.ρ g x) = g * X.weight x * g⁻¹ :=
  X.weight_smul g x

/-- Conjugation equivariance of `weight` expressed in terms of scalar multiplication `•`. -/
theorem weight_smul_eq (X : CrossedGSet G) (g : G) (x : X.toAction.V) :
    X.weight (g • x) = g * X.weight x * g⁻¹ :=
  X.weight_smul g x

/-- Weight of an inverse-translated element: `|g⁻¹ • x| = g⁻¹ * |x| * g`. -/
@[simp, grind =]
theorem weight_inv_smul (X : CrossedGSet G) (g : G) (x : X.toAction.V) :
    X.weight (g⁻¹ • x) = g⁻¹ * X.weight x * g := by
  rw [weight_smul_eq, inv_inv]

/-- Every element of a crossed $G$-set has weight fixed by its own weight action:
`||x| • x| = |x|`. -/
@[simp, grind =]
theorem weight_self_smul (X : CrossedGSet G) (x : X.toAction.V) :
    X.weight (X.weight x • x) = X.weight x := by
  rw [weight_smul_eq, mul_inv_cancel_right]

/-- Every element of a crossed $G$-set has weight fixed by its inverse weight action:
`||x|⁻¹ • x| = |x|`. -/
@[grind =]
theorem weight_inv_self_smul (X : CrossedGSet G) (x : X.toAction.V) :
    X.weight ((X.weight x)⁻¹ • x) = X.weight x := by
  rw [weight_inv_smul, inv_mul_cancel, one_mul]

/-- A morphism of crossed $G$-sets is a $G$-equivariant map preserving weights. -/
@[ext]
structure Hom (X Y : CrossedGSet G) extends Action.Hom X.toAction Y.toAction where
  /-- Preservation of weights along `hom`. -/
  weight_comp : ∀ x : X.toAction.V, Y.weight (hom x) = X.weight x

namespace Hom

/-- The identity morphism on a crossed $G$-set. -/
@[expose] def id (X : CrossedGSet G) : Hom X X where
  toHom := Action.Hom.id X.toAction
  weight_comp := fun _ ↦ rfl

/-- Composition of morphisms of crossed $G$-sets. -/
@[expose] def comp {X Y Z : CrossedGSet G} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toHom := Action.Hom.comp f.toHom g.toHom
  weight_comp := fun x ↦ Eq.trans (g.weight_comp (f.hom x)) (f.weight_comp x)

end Hom

/-- Extensionality for `CrossedGSet.Hom` via underlying morphisms in `Action (Type u) G`. -/
theorem ext_toHom {X Y : CrossedGSet G} {f g : Hom X Y} (h : f.toHom = g.toHom) : f = g :=
  Hom.ext (congrArg Action.Hom.hom h)

/-- `FunLike` coercion of `CrossedGSet.Hom X Y` to functions `X.toAction.V → Y.toAction.V`. -/
instance instFunLikeHom (X Y : CrossedGSet G) :
    FunLike (Hom X Y) X.toAction.V Y.toAction.V where
  coe f x := f.hom x
  coe_injective _ _ h := Hom.ext (ConcreteCategory.ext_apply (congrFun h))

/-- Category structure on `CrossedGSet G` (`Category.{u}` on `Type (u + 1)` objects). -/
@[reducible]
instance instCategory : Category.{u} (CrossedGSet G) where
  Hom X Y := Hom X Y
  id X := Hom.id X
  comp f g := Hom.comp f g
  id_comp := @fun _ _ f ↦ ext_toHom (Action.instCategory.id_comp f.toHom)
  comp_id := @fun _ _ f ↦ ext_toHom (Action.instCategory.comp_id f.toHom)
  assoc := @fun _ _ _ _ f g h ↦ ext_toHom (Action.instCategory.assoc f.toHom g.toHom h.toHom)

/-- Concrete category structure on `CrossedGSet G` with morphism type `CrossedGSet.Hom`. -/
instance instConcreteCategory : ConcreteCategory (CrossedGSet G) Hom where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extensionality for morphisms in `CrossedGSet G` via underlying morphisms in `Type u`. -/
@[ext]
theorem hom_ext {X Y : CrossedGSet G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Pointwise extensionality for morphisms in `CrossedGSet G`. -/
theorem ext_apply {X Y : CrossedGSet G} {f g : X ⟶ Y}
    (h : ∀ x : X.toAction.V, f x = g x) : f = g :=
  hom_ext (ConcreteCategory.ext_apply h)

/-- The underlying `Action (Type u) G` morphism of the identity `𝟙 X` is `𝟙 X.toAction`. -/
@[simp, grind =]
theorem id_toHom (X : CrossedGSet G) : (𝟙 X : X ⟶ X).toHom = 𝟙 X.toAction := rfl

/-- The underlying `Type u` map of the identity `𝟙 X` is `𝟙 X.toAction.V`. -/
@[simp, grind =]
theorem id_hom (X : CrossedGSet G) : (𝟙 X : X ⟶ X).hom = 𝟙 X.toAction.V := rfl

/-- Pointwise evaluation of the identity morphism `𝟙 X` on `X.toAction.V`. -/
theorem id_apply (X : CrossedGSet G) (x : X.toAction.V) : (𝟙 X : X ⟶ X) x = x := rfl

/-- The underlying `Action (Type u) G` morphism of `f ≫ g` is `Action.Hom.comp f.toHom g.toHom`. -/
@[simp, grind =]
theorem comp_toHom {X Y Z : CrossedGSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = Action.Hom.comp f.toHom g.toHom := rfl

/-- The underlying `Type u` map of `f ≫ g` is `f.hom ≫ g.hom`. -/
@[grind =]
theorem comp_hom {X Y Z : CrossedGSet G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Pointwise evaluation of the composite morphism `f ≫ g`. -/
theorem comp_apply {X Y Z : CrossedGSet G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.toAction.V) :
    (f ≫ g) x = g (f x) :=
  ConcreteCategory.comp_apply f g x

/-- Weight preservation along the underlying map `f.hom` of a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
theorem hom_weight {X Y : CrossedGSet G} (f : X ⟶ Y) (x : X.toAction.V) :
    Y.weight (f.hom x) = X.weight x :=
  f.weight_comp x

/-- Weight preservation along a coerced morphism `f : X ⟶ Y`. -/
@[simp, grind =]
theorem coe_weight {X Y : CrossedGSet G} (f : X ⟶ Y) (x : X.toAction.V) :
    Y.weight (f x) = X.weight x :=
  f.weight_comp x

/-- Equivariance of `f.hom` expressed in terms of `toAction.ρ`. -/
@[simp, grind =]
theorem hom_comm_apply {X Y : CrossedGSet G} (f : X ⟶ Y) (g : G) (x : X.toAction.V) :
    f.hom (X.toAction.ρ g x) = Y.toAction.ρ g (f.hom x) :=
  ConcreteCategory.congr_hom (f.comm g) x

/-- Equivariance of a coerced morphism `f : X ⟶ Y` expressed in terms of `•`. -/
@[simp, grind =]
theorem map_smul {X Y : CrossedGSet G} (f : X ⟶ Y) (g : G) (x : X.toAction.V) :
    f (g • x) = g • f x :=
  hom_comm_apply f g x

/-- The forgetful functor from crossed $G$-sets to left $G$-sets, forgetting the weight map. -/
@[expose, simps!]
def forget : CrossedGSet G ⥤ Action (Type u) G where
  obj X := X.toAction
  map f := f.toHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `CrossedGSet.forget` is faithful. -/
instance instFaithfulForget : (forget (G := G)).Faithful where
  map_injective h := ext_toHom h

/-- Construct an isomorphism in `CrossedGSet G` from an isomorphism of underlying `G`-actions
preserving weights. -/
@[expose] def isoMk {X Y : CrossedGSet G} (e : X.toAction ≅ Y.toAction)
    (hweight : ∀ x : X.toAction.V, Y.weight (e.hom.hom x) = X.weight x) : X ≅ Y where
  hom :=
    { toHom := e.hom
      weight_comp := hweight }
  inv :=
    { toHom := e.inv
      weight_comp := fun y ↦ by
        have hy := (hweight (e.inv.hom y)).symm
        have hxy : e.hom.hom (e.inv.hom y) = y :=
          ConcreteCategory.congr_hom (congrArg Action.Hom.hom e.inv_hom_id) y
        rwa [hxy] at hy }
  hom_inv_id := ext_toHom e.hom_inv_id
  inv_hom_id := ext_toHom e.inv_hom_id

/-- The underlying `Action (Type u) G` morphism of `(isoMk e hweight).hom` is `e.hom`. -/
@[simp, grind =]
theorem isoMk_hom_toHom {X Y : CrossedGSet G} (e : X.toAction ≅ Y.toAction)
    (hweight : ∀ x : X.toAction.V, Y.weight (e.hom.hom x) = X.weight x) :
    (isoMk e hweight).hom.toHom = e.hom := rfl

/-- The underlying `Action (Type u) G` morphism of `(isoMk e hweight).inv` is `e.inv`. -/
@[simp, grind =]
theorem isoMk_inv_toHom {X Y : CrossedGSet G} (e : X.toAction ≅ Y.toAction)
    (hweight : ∀ x : X.toAction.V, Y.weight (e.hom.hom x) = X.weight x) :
    (isoMk e hweight).inv.toHom = e.inv := rfl

/-- The underlying `Type u` map of `(isoMk e hweight).hom` is `e.hom.hom`. -/
@[simp, grind =]
theorem isoMk_hom_hom {X Y : CrossedGSet G} (e : X.toAction ≅ Y.toAction)
    (hweight : ∀ x : X.toAction.V, Y.weight (e.hom.hom x) = X.weight x) :
    (isoMk e hweight).hom.hom = e.hom.hom := rfl

/-- The underlying `Type u` map of `(isoMk e hweight).inv` is `e.inv.hom`. -/
@[simp, grind =]
theorem isoMk_inv_hom {X Y : CrossedGSet G} (e : X.toAction ≅ Y.toAction)
    (hweight : ∀ x : X.toAction.V, Y.weight (e.hom.hom x) = X.weight x) :
    (isoMk e hweight).inv.hom = e.inv.hom := rfl

/-- Construct an isomorphism in `CrossedGSet G` from a bijection between underlying carriers
that is $G$-equivariant and weight-preserving. -/
@[expose] def isoMkOfEquiv {X Y : CrossedGSet G} (e : X.toAction.V ≃ Y.toAction.V)
    (hsmul : ∀ (g : G) (x : X.toAction.V), e (X.toAction.ρ g x) = Y.toAction.ρ g (e x))
    (hweight : ∀ x : X.toAction.V, Y.weight (e x) = X.weight x) : X ≅ Y :=
  isoMk (Action.mkIso e.toIso fun g ↦ ConcreteCategory.ext_apply (hsmul g)) hweight

/-- A morphism in `CrossedGSet G` is an isomorphism if and only if its underlying function is
bijective. -/
theorem isIso_iff_bijective {X Y : CrossedGSet G} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom := by
  constructor
  · intro _
    have hact : IsIso ((forget (G := G)).map f) := inferInstance
    have htype : IsIso f.hom :=
      inferInstanceAs (IsIso ((Action.forget (Type u) G).map ((forget (G := G)).map f)))
    exact (CategoryTheory.isIso_iff_bijective f.hom).mp htype
  · intro hf
    let fAct : X.toAction ⟶ Y.toAction := f.toHom
    have htype : IsIso fAct.hom := (CategoryTheory.isIso_iff_bijective f.hom).mpr hf
    have hact : IsIso fAct := Action.isIso_of_hom_isIso fAct
    exact (isoMk (asIso fAct) f.weight_comp).isIso_hom

/-- `CrossedGSet.forget` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget (G := G)).ReflectsIsomorphisms where
  reflects f _ := by
    rw [isIso_iff_bijective]
    have htype : IsIso f.hom :=
      inferInstanceAs (IsIso ((Action.forget (Type u) G).map ((forget (G := G)).map f)))
    exact (CategoryTheory.isIso_iff_bijective f.hom).mp htype

end Basic

/-! ### 2. Canonical Crossed G-Sets -/

section CanonicalExamples

variable {G : Type u} [Group G]

/-- Equip any left `G`-set `X` with the constant trivial weight `x ↦ 1`. -/
@[expose] def trivial (X : Action (Type u) G) : CrossedGSet G where
  toAction := X
  weight := fun _ ↦ 1
  weight_smul := fun _ _ ↦ by simp

/-- The underlying `G`-action of `CrossedGSet.trivial X` is `X`. -/
@[simp, grind =]
theorem trivial_toAction (X : Action (Type u) G) : (trivial X).toAction = X := rfl

/-- Every element of `CrossedGSet.trivial X` has weight `1`. -/
@[simp, grind =]
theorem trivial_weight (X : Action (Type u) G) (x : X.V) : (trivial X).weight x = 1 := rfl

variable (G) in
/-- Full embedding of `Action (Type u) G` into `CrossedGSet G` via the constant weight `1`. -/
@[expose, simps! map_toHom]
def trivialFunctor : Action (Type u) G ⥤ CrossedGSet G where
  obj := trivial
  map f :=
    { toHom := f
      weight_comp := fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Full faithfulness of `CrossedGSet.trivialFunctor`. -/
@[expose] def trivialFunctorFullyFaithful : (trivialFunctor G).FullyFaithful where
  preimage f := f.toHom

/-- `CrossedGSet.trivialFunctor G` is faithful. -/
instance instFaithfulTrivialFunctor : (trivialFunctor G).Faithful :=
  (trivialFunctorFullyFaithful (G := G)).faithful

/-- `CrossedGSet.trivialFunctor G` is full. -/
instance instFullTrivialFunctor : (trivialFunctor G).Full :=
  (trivialFunctorFullyFaithful (G := G)).full

/-- Forgetting weights strictly inverts `CrossedGSet.trivialFunctor`. -/
theorem trivialFunctor_comp_forget :
    trivialFunctor G ⋙ forget = 𝟭 (Action (Type u) G) :=
  Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Any trivial `G`-set `X` equipped with a weight map taking values in the center
`Subgroup.center G` forms a crossed `G`-set. -/
@[expose] def ofCentral {X : Action (Type u) G} [PaperLib.Action.IsTrivial X]
    (f : X.V → Subgroup.center G) : CrossedGSet G where
  toAction := X
  weight := fun x ↦ (f x : G)
  weight_smul := fun g x ↦ by
    rw [PaperLib.Action.ρ_eq_one X g]
    change (f x : G) = g * (f x : G) * g⁻¹
    rw [← (f x).2.comm g, mul_inv_cancel_right]

/-- The underlying `G`-action of `CrossedGSet.ofCentral f` is `X`. -/
@[simp, grind =]
theorem ofCentral_toAction {X : Action (Type u) G} [PaperLib.Action.IsTrivial X]
    (f : X.V → Subgroup.center G) : (ofCentral f).toAction = X := rfl

/-- The weight at `x` in `CrossedGSet.ofCentral f` is `(f x : G)`. -/
@[simp, grind =]
theorem ofCentral_weight {X : Action (Type u) G} [PaperLib.Action.IsTrivial X]
    (f : X.V → Subgroup.center G) (x : X.V) : (ofCentral f).weight x = (f x : G) := rfl

variable (G) in
/-- The group `G` acting on itself by conjugation `g • x = g * x * g⁻¹` with identity weight
`weight x = x`. -/
@[expose] def conjSelf : CrossedGSet G where
  toAction :=
    { V := G
      ρ :=
        { toFun := fun g ↦ End.of (TypeCat.ofHom (fun x : G ↦ g * x * g⁻¹))
          map_one' := by
            ext x
            simp
          map_mul' := fun g h ↦ by
            ext x
            simp [mul_assoc] } }
  weight := fun x ↦ x
  weight_smul := fun _ _ ↦ rfl

/-- The underlying carrier of `CrossedGSet.conjSelf G` is `G`. -/
@[grind =]
theorem conjSelf_V : (conjSelf G).toAction.V = G := rfl

/-- The action of `g : G` on `x : G` in `CrossedGSet.conjSelf G` is conjugation `g * x * g⁻¹`. -/
@[simp, grind =]
theorem conjSelf_ρ_apply (g x : G) : (conjSelf G).toAction.ρ g x = g * x * g⁻¹ := rfl

/-- The weight of `x : G` in `CrossedGSet.conjSelf G` is `x`. -/
@[simp, grind =]
theorem conjSelf_weight (x : G) : (conjSelf G).weight x = x := rfl

/-- The weight map of any crossed $G$-set `X` is a canonical morphism `X ⟶ conjSelf G`. -/
@[expose] def weightHom (X : CrossedGSet G) : X ⟶ conjSelf G where
  hom := TypeCat.ofHom X.weight
  comm := fun g ↦ ConcreteCategory.ext_apply fun x ↦ X.weight_smul g x
  weight_comp := fun _ ↦ rfl

/-- Evaluating `CrossedGSet.weightHom X` at `x` yields `X.weight x`. -/
@[simp, grind =]
theorem weightHom_apply (X : CrossedGSet G) (x : X.toAction.V) :
    weightHom X x = X.weight x := rfl

variable (G) in
/-- The left regular `G`-set `Action.leftRegular G` equipped with the constant weight `1`. -/
@[expose] def leftRegularTrivial : CrossedGSet G :=
  trivial (Action.leftRegular G)

/-- The underlying `G`-action of `CrossedGSet.leftRegularTrivial G` is `Action.leftRegular G`. -/
@[simp, grind =]
theorem leftRegularTrivial_toAction :
    (leftRegularTrivial G).toAction = Action.leftRegular G := rfl

/-- Every element of `CrossedGSet.leftRegularTrivial G` has weight `1`. -/
@[simp, grind =]
theorem leftRegularTrivial_weight (x : G) : (leftRegularTrivial G).weight x = 1 := rfl

end CanonicalExamples

/-! ### 3. Monoidal Category Structure -/

section Monoidal

variable {G : Type u} [Group G]

private lemma action_tensor_ρ_apply (A B : Action (Type u) G) (g : G) (p : (A ⊗ B).V) :
    (A ⊗ B).ρ g p = (A.ρ g p.1, B.ρ g p.2) := by
  rw [Action.tensor_ρ, CategoryTheory.tensor_apply]

/-- Monoidal category structure on `CrossedGSet G` with Cartesian product carrier, diagonal
`G`-action, and multiplicative weight `|(x, y)| = |x| * |y|`. -/
@[reducible]
instance instMonoidalCategory : MonoidalCategory (CrossedGSet G) where
  tensorObj X Y :=
    { toAction := X.toAction ⊗ Y.toAction
      weight := fun p ↦ X.weight p.1 * Y.weight p.2
      weight_smul := fun g p ↦ by
        rw [action_tensor_ρ_apply, X.weight_smul, Y.weight_smul]
        simp only [mul_assoc, inv_mul_cancel_left] }
  whiskerLeft X {Y₁ Y₂} f :=
    { toHom := @MonoidalCategory.whiskerLeft (Action (Type u) G) _ _
        X.toAction Y₁.toAction Y₂.toAction f.toHom
      weight_comp := fun p ↦ by
        change X.weight p.1 * Y₂.weight (f.hom p.2) = X.weight p.1 * Y₁.weight p.2
        rw [f.weight_comp] }
  whiskerRight {X₁ X₂} f Y :=
    { toHom := @MonoidalCategory.whiskerRight (Action (Type u) G) _ _
        X₁.toAction X₂.toAction f.toHom Y.toAction
      weight_comp := fun p ↦ by
        change X₂.weight (f.hom p.1) * Y.weight p.2 = X₁.weight p.1 * Y.weight p.2
        rw [f.weight_comp] }
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    { toHom := @MonoidalCategory.tensorHom (Action (Type u) G) _ _
        X₁.toAction Y₁.toAction X₂.toAction Y₂.toAction f.toHom g.toHom
      weight_comp := fun p ↦ by
        change Y₁.weight (f.hom p.1) * Y₂.weight (g.hom p.2) = X₁.weight p.1 * X₂.weight p.2
        rw [f.weight_comp, g.weight_comp] }
  tensorUnit :=
    { toAction := 𝟙_ (Action (Type u) G)
      weight := fun _ ↦ 1
      weight_smul := fun _ _ ↦ by simp }
  associator X Y Z :=
    isoMk (α_ X.toAction Y.toAction Z.toAction) fun p ↦ by
      change X.weight p.1.1 * (Y.weight p.1.2 * Z.weight p.2) =
        (X.weight p.1.1 * Y.weight p.1.2) * Z.weight p.2
      rw [mul_assoc]
  leftUnitor X :=
    isoMk (λ_ X.toAction) fun p ↦ by
      change X.weight p.2 = 1 * X.weight p.2
      rw [one_mul]
  rightUnitor X :=
    isoMk (ρ_ X.toAction) fun p ↦ by
      change X.weight p.1 = X.weight p.1 * 1
      rw [mul_one]
  tensorHom_def _ _ := by
    apply ext_toHom
    exact MonoidalCategory.tensorHom_def _ _
  id_tensorHom_id _ _ := by
    apply ext_toHom
    exact MonoidalCategory.id_tensorHom_id _ _
  tensorHom_comp_tensorHom _ _ _ _ := by
    apply ext_toHom
    exact @MonoidalCategory.tensorHom_comp_tensorHom (Action (Type u) G) _ _ _ _ _ _ _ _ _ _ _ _
  whiskerLeft_id _ _ := by
    apply ext_toHom
    exact MonoidalCategory.whiskerLeft_id _ _
  id_whiskerRight _ _ := by
    apply ext_toHom
    exact MonoidalCategory.id_whiskerRight _ _
  associator_naturality := @fun X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃ ↦ by
    apply ext_toHom
    exact @MonoidalCategory.associator_naturality (Action (Type u) G) _ _
      X₁.toAction X₂.toAction X₃.toAction Y₁.toAction Y₂.toAction Y₃.toAction
      f₁.toHom f₂.toHom f₃.toHom
  leftUnitor_naturality _ := by
    apply ext_toHom
    exact @MonoidalCategory.leftUnitor_naturality (Action (Type u) G) _ _ _ _ _
  rightUnitor_naturality _ := by
    apply ext_toHom
    exact @MonoidalCategory.rightUnitor_naturality (Action (Type u) G) _ _ _ _ _
  pentagon _ _ _ _ := by
    apply ext_toHom
    exact @MonoidalCategory.pentagon (Action (Type u) G) _ _ _ _ _ _
  triangle _ _ := by
    apply ext_toHom
    exact @MonoidalCategory.triangle (Action (Type u) G) _ _ _ _

/-- The underlying `G`-action of `X ⊗ Y` is `X.toAction ⊗ Y.toAction`. -/
@[grind =]
theorem tensorObj_toAction (X Y : CrossedGSet G) :
    (X ⊗ Y).toAction = X.toAction ⊗ Y.toAction := rfl

/-- The weight of `(x, y)` in `X ⊗ Y` is `X.weight x * Y.weight y`. -/
@[simp, grind =]
theorem tensorObj_weight (X Y : CrossedGSet G) (p : (X ⊗ Y).toAction.V) :
    (X ⊗ Y).weight p = X.weight p.1 * Y.weight p.2 := rfl

/-- The underlying `G`-action of `𝟙_ (CrossedGSet G)` is `𝟙_ (Action (Type u) G)`. -/
@[grind =]
theorem tensorUnit_toAction :
    (𝟙_ (CrossedGSet G)).toAction = 𝟙_ (Action (Type u) G) := rfl

/-- Every element of the monoidal unit `𝟙_ (CrossedGSet G)` has weight `1`. -/
@[simp, grind =]
theorem tensorUnit_weight (x : (𝟙_ (CrossedGSet G)).toAction.V) :
    (𝟙_ (CrossedGSet G)).weight x = 1 := rfl

/-- The underlying `Action (Type u) G` morphism of `X ◁ f` is `X.toAction ◁ f.toHom`. -/
@[simp, grind =]
theorem whiskerLeft_toHom (X : CrossedGSet G) {Y₁ Y₂ : CrossedGSet G} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).toHom = X.toAction ◁ f.toHom := rfl

/-- Pointwise evaluation of left whiskering `X ◁ f` on `(X ⊗ Y₁).toAction.V`. -/
@[simp, grind =]
theorem whiskerLeft_apply (X : CrossedGSet G) {Y₁ Y₂ : CrossedGSet G} (f : Y₁ ⟶ Y₂)
    (p : (X ⊗ Y₁).toAction.V) : (X ◁ f) p = (p.1, f p.2) := rfl

/-- The underlying `Action (Type u) G` morphism of `f ▷ Y` is `f.toHom ▷ Y.toAction`. -/
@[simp, grind =]
theorem whiskerRight_toHom {X₁ X₂ : CrossedGSet G} (f : X₁ ⟶ X₂) (Y : CrossedGSet G) :
    (f ▷ Y).toHom = f.toHom ▷ Y.toAction := rfl

/-- Pointwise evaluation of right whiskering `f ▷ Y` on `(X₁ ⊗ Y).toAction.V`. -/
@[simp, grind =]
theorem whiskerRight_apply {X₁ X₂ : CrossedGSet G} (f : X₁ ⟶ X₂) (Y : CrossedGSet G)
    (p : (X₁ ⊗ Y).toAction.V) : (f ▷ Y) p = (f p.1, p.2) := rfl

/-- The underlying `Action (Type u) G` morphism of `f ⊗ₘ g` is `f.toHom ⊗ₘ g.toHom`. -/
@[simp, grind =]
theorem tensorHom_toHom {X₁ Y₁ X₂ Y₂ : CrossedGSet G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toHom =
      @MonoidalCategory.tensorHom (Action (Type u) G) _ _
        X₁.toAction Y₁.toAction X₂.toAction Y₂.toAction f.toHom g.toHom := rfl

/-- Pointwise evaluation of `f ⊗ₘ g` on `(X₁ ⊗ X₂).toAction.V`. -/
@[simp, grind =]
theorem tensorHom_apply {X₁ Y₁ X₂ Y₂ : CrossedGSet G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : (X₁ ⊗ X₂).toAction.V) : (f ⊗ₘ g) p = (f p.1, g p.2) := rfl

/-- The underlying `Action (Type u) G` morphism of `(α_ X Y Z).hom`. -/
@[simp, grind =]
theorem associator_hom_toHom (X Y Z : CrossedGSet G) :
    (α_ X Y Z).hom.toHom = (α_ X.toAction Y.toAction Z.toAction).hom := rfl

/-- The underlying `Action (Type u) G` morphism of `(α_ X Y Z).inv`. -/
@[simp, grind =]
theorem associator_inv_toHom (X Y Z : CrossedGSet G) :
    (α_ X Y Z).inv.toHom = (α_ X.toAction Y.toAction Z.toAction).inv := rfl

/-- Pointwise evaluation of `(α_ X Y Z).hom`. -/
@[simp, grind =]
theorem associator_hom_apply (X Y Z : CrossedGSet G)
    (p : ((X ⊗ Y) ⊗ Z).toAction.V) :
    (α_ X Y Z).hom p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Pointwise evaluation of `(α_ X Y Z).inv`. -/
@[simp, grind =]
theorem associator_inv_apply (X Y Z : CrossedGSet G)
    (p : (X ⊗ (Y ⊗ Z)).toAction.V) :
    (α_ X Y Z).inv p = ((p.1, p.2.1), p.2.2) := rfl

/-- The underlying `Action (Type u) G` morphism of `(λ_ X).hom`. -/
@[simp, grind =]
theorem leftUnitor_hom_toHom (X : CrossedGSet G) :
    (λ_ X).hom.toHom = (λ_ X.toAction).hom := rfl

/-- The underlying `Action (Type u) G` morphism of `(λ_ X).inv`. -/
@[simp, grind =]
theorem leftUnitor_inv_toHom (X : CrossedGSet G) :
    (λ_ X).inv.toHom = (λ_ X.toAction).inv := rfl

/-- Pointwise evaluation of `(λ_ X).hom`. -/
@[simp, grind =]
theorem leftUnitor_hom_apply (X : CrossedGSet G)
    (p : (𝟙_ (CrossedGSet G) ⊗ X).toAction.V) :
    (λ_ X).hom p = p.2 := rfl

/-- Pointwise evaluation of `(λ_ X).inv`. -/
@[simp, grind =]
theorem leftUnitor_inv_apply (X : CrossedGSet G) (x : X.toAction.V) :
    (λ_ X).inv x = (PUnit.unit, x) := rfl

/-- The underlying `Action (Type u) G` morphism of `(ρ_ X).hom`. -/
@[simp, grind =]
theorem rightUnitor_hom_toHom (X : CrossedGSet G) :
    (ρ_ X).hom.toHom = (ρ_ X.toAction).hom := rfl

/-- The underlying `Action (Type u) G` morphism of `(ρ_ X).inv`. -/
@[simp, grind =]
theorem rightUnitor_inv_toHom (X : CrossedGSet G) :
    (ρ_ X).inv.toHom = (ρ_ X.toAction).inv := rfl

/-- Pointwise evaluation of `(ρ_ X).hom`. -/
@[simp, grind =]
theorem rightUnitor_hom_apply (X : CrossedGSet G)
    (p : (X ⊗ 𝟙_ (CrossedGSet G)).toAction.V) :
    (ρ_ X).hom p = p.1 := rfl

/-- Pointwise evaluation of `(ρ_ X).inv`. -/
@[simp, grind =]
theorem rightUnitor_inv_apply (X : CrossedGSet G) (x : X.toAction.V) :
    (ρ_ X).inv x = (x, PUnit.unit) := rfl

/-- The forgetful functor `CrossedGSet.forget` is strict monoidal. -/
instance instMonoidalForget : (forget (G := G)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

end Monoidal

/-! ### 4. Freyd--Yetter Braided Monoidal Structure -/

section Braided

variable {G : Type u} [Group G]

private lemma conj_smul_cancel {A : Action (Type u) G} (g w : G) (x : A.V) :
    (g * w * g⁻¹) • (g • x) = g • (w • x) := by
  rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- The Freyd--Yetter braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` sending `(x, y) ↦ (y, |y|⁻¹ • x)`
and `(y, x) ↦ (|y| • x, y)`. -/
@[expose] def braiding (X Y : CrossedGSet G) : X ⊗ Y ≅ Y ⊗ X where
  hom :=
    { hom := TypeCat.ofHom fun p ↦ (p.2, (Y.weight p.2)⁻¹ • p.1)
      comm := fun g ↦ ConcreteCategory.ext_apply fun p ↦ by
        change (Y.toAction.ρ g p.2, (Y.weight (Y.toAction.ρ g p.2))⁻¹ • (X.toAction.ρ g p.1)) =
          (Y.toAction.ρ g p.2, X.toAction.ρ g ((Y.weight p.2)⁻¹ • p.1))
        congr 1
        rw [Y.weight_smul, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
        exact conj_smul_cancel g (Y.weight p.2)⁻¹ p.1
      weight_comp := fun p ↦ by
        change Y.weight p.2 * X.weight ((Y.weight p.2)⁻¹ • p.1) = X.weight p.1 * Y.weight p.2
        rw [weight_inv_smul, mul_assoc, mul_inv_cancel_left] }
  inv :=
    { hom := TypeCat.ofHom fun p ↦ (Y.weight p.1 • p.2, p.1)
      comm := fun g ↦ ConcreteCategory.ext_apply fun p ↦ by
        change (Y.weight (Y.toAction.ρ g p.1) • (X.toAction.ρ g p.2), Y.toAction.ρ g p.1) =
          (X.toAction.ρ g (Y.weight p.1 • p.2), Y.toAction.ρ g p.1)
        congr 1
        rw [Y.weight_smul]
        exact conj_smul_cancel g (Y.weight p.1) p.2
      weight_comp := fun p ↦ by
        change X.weight (Y.weight p.1 • p.2) * Y.weight p.1 = Y.weight p.1 * X.weight p.2
        rw [weight_smul_eq, inv_mul_cancel_right] }
  hom_inv_id := ext_apply fun p ↦ Prod.ext (smul_inv_smul (Y.weight p.2) p.1) rfl
  inv_hom_id := ext_apply fun p ↦ Prod.ext rfl (inv_smul_smul (Y.weight p.1) p.2)

/-- Braided monoidal category structure on `CrossedGSet G` via the Freyd--Yetter braiding. -/
instance instBraidedCategory : BraidedCategory (CrossedGSet G) where
  braiding := braiding
  braiding_naturality_right := fun X {Y Z} f ↦ ext_apply fun p ↦ by
    change (f p.2, (Z.weight (f p.2))⁻¹ • p.1) = (f p.2, (Y.weight p.2)⁻¹ • p.1)
    rw [coe_weight]
  braiding_naturality_left := fun {_ _} f Z ↦ ext_apply fun p ↦ by
    change (p.2, (Z.weight p.2)⁻¹ • f p.1) = (p.2, f ((Z.weight p.2)⁻¹ • p.1))
    rw [map_smul]
  hexagon_forward := fun X Y Z ↦ ext_apply fun p ↦ by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ((Y ⊗ Z).weight (p.1.2, p.2))⁻¹ • p.1.1 =
      (Z.weight p.2)⁻¹ • ((Y.weight p.1.2)⁻¹ • p.1.1)
    rw [tensorObj_weight, mul_inv_rev, mul_smul]
  hexagon_reverse := fun X Y Z ↦ ext_apply fun p ↦ by
    have hact : ((Z.weight p.2.2)⁻¹ • (p.1, p.2.1) : (X.toAction ⊗ Y.toAction).V) =
        ((Z.weight p.2.2)⁻¹ • p.1, (Z.weight p.2.2)⁻¹ • p.2.1) :=
      action_tensor_ρ_apply X.toAction Y.toAction (Z.weight p.2.2)⁻¹ (p.1, p.2.1)
    change ((p.2.2, ((Z.weight p.2.2)⁻¹ • (p.1, p.2.1) : (X.toAction ⊗ Y.toAction).V).1),
        ((Z.weight p.2.2)⁻¹ • (p.1, p.2.1) : (X.toAction ⊗ Y.toAction).V).2) =
      ((p.2.2, (Z.weight p.2.2)⁻¹ • p.1), (Z.weight p.2.2)⁻¹ • p.2.1)
    rw [hact]

/-- Pointwise evaluation of the forward Freyd--Yetter braiding `(β_ X Y).hom`. -/
@[simp, grind =]
theorem braiding_hom_apply (X Y : CrossedGSet G) (p : (X ⊗ Y).toAction.V) :
    (β_ X Y).hom p = (p.2, (Y.weight p.2)⁻¹ • p.1) := rfl

/-- Pointwise evaluation of the inverse Freyd--Yetter braiding `(β_ X Y).inv`. -/
@[simp, grind =]
theorem braiding_inv_apply (X Y : CrossedGSet G) (p : (Y ⊗ X).toAction.V) :
    (β_ X Y).inv p = (Y.weight p.1 • p.2, p.1) := rfl

/-- Evaluation of `(β_ (conjSelf G) (conjSelf G)).hom` at `(x, y)`. -/
@[grind =]
theorem braiding_conjSelf_hom_apply (x y : G) :
    (β_ (conjSelf G) (conjSelf G)).hom ((x : (conjSelf G).toAction.V), y) =
      ((y : (conjSelf G).toAction.V), (y⁻¹ * x * y : G)) := by
  change (y, y⁻¹ * x * (y⁻¹)⁻¹) = (y, y⁻¹ * x * y)
  rw [inv_inv]

/-- Evaluation of `(β_ (conjSelf G) (conjSelf G)).inv` at `(y, x)`. -/
@[grind =]
theorem braiding_conjSelf_inv_apply (y x : G) :
    (β_ (conjSelf G) (conjSelf G)).inv ((y : (conjSelf G).toAction.V), x) =
      (((y * x * y⁻¹ : G) : (conjSelf G).toAction.V), y) :=
  rfl

end Braided

/-! ### 5. Separation Witnesses and Abelian Collapse -/

section Witnesses

/-- On `CrossedGSet.conjSelf (Equiv.Perm (Fin 3))`, the Freyd--Yetter braiding is non-trivial:
`(β_ X X).hom (x, y) ≠ (y, x)` for `x = Equiv.swap 0 1` and `y = Equiv.swap 1 2`. -/
theorem braiding_conjSelf_perm3_ne_swap :
    let X := conjSelf (Equiv.Perm (Fin 3))
    let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (β_ X X).hom ((x : X.toAction.V), y) ≠ ((y : X.toAction.V), x) := by
  intro X x y h
  rw [braiding_conjSelf_hom_apply] at h
  have h2 : y⁻¹ * x * y = x :=
    congrArg (fun p : X.toAction.V × X.toAction.V ↦ p.2) h
  exact absurd (DFunLike.congr_fun h2 0) (by decide)

/-- On `CrossedGSet.conjSelf (Equiv.Perm (Fin 3))`, the double braiding
`(β_ X X).hom ≫ (β_ X X).hom` is not the identity, so `CrossedGSet (Equiv.Perm (Fin 3))` is
not symmetric. -/
theorem braiding_sq_conjSelf_perm3_ne_id :
    let X := conjSelf (Equiv.Perm (Fin 3))
    (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X) := by
  intro X h
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp := DFunLike.congr_fun (congrArg ConcreteCategory.hom h) ((x : X.toAction.V), y)
  have h1 : (((β_ X X).hom ≫ (β_ X X).hom) ((x : X.toAction.V), y)).1 = x :=
    congrArg (fun p : X.toAction.V × X.toAction.V ↦ p.1) hp
  change y⁻¹ * x * y = x at h1
  exact absurd (DFunLike.congr_fun h1 0) (by decide)

/-- On `CrossedGSet.conjSelf (Equiv.Perm (Fin 3))`, the uninverted candidate braiding
`(x, y) ↦ (y, Y.weight y • x)` fails weight preservation on `X ⊗ X`. -/
theorem not_weight_eq_of_uninverted_braiding :
    let X := conjSelf (Equiv.Perm (Fin 3))
    ¬ ∀ (x y : X.toAction.V),
      (X ⊗ X).weight ((y, (X.weight y • x : X.toAction.V)) : (X ⊗ X).toAction.V) =
        (X ⊗ X).weight ((x, y) : (X ⊗ X).toAction.V) := by
  intro X h
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hxy := h x y
  change y * (y * x * y⁻¹) = x * y at hxy
  exact absurd (DFunLike.congr_fun hxy 0) (by decide)

/-- Over any commutative group `G`, conjugation equivariance forces weights to be `G`-invariant,
so `(x, y) ↦ (y, Y.weight y • x)` preserves weights identically. -/
theorem weight_uninverted_braiding_of_commGroup {G : Type u} [CommGroup G]
    (X Y : CrossedGSet G) (x : X.toAction.V) (y : Y.toAction.V) :
    (Y ⊗ X).weight ((y, (Y.weight y • x : X.toAction.V)) : (Y ⊗ X).toAction.V) =
      (X ⊗ Y).weight ((x, y) : (X ⊗ Y).toAction.V) := by
  change Y.weight y * X.weight (Y.weight y • x) = X.weight x * Y.weight y
  rw [weight_smul_eq, mul_comm (Y.weight y) (X.weight x), mul_inv_cancel_right, mul_comm]

/-- On `CrossedGSet.conjSelf (Multiplicative (ZMod 3))`, the group is abelian so the conjugation
action is trivial and `(x, y) ↦ (y, X.weight y • x)` preserves weights identically. -/
theorem weight_uninverted_braiding_conjSelf_zmod3
    (x y : (conjSelf (Multiplicative (ZMod 3))).toAction.V) :
    (conjSelf (Multiplicative (ZMod 3)) ⊗ conjSelf (Multiplicative (ZMod 3))).weight
      ((y, ((conjSelf (Multiplicative (ZMod 3))).weight y • x :
        (conjSelf (Multiplicative (ZMod 3))).toAction.V)) :
        (conjSelf (Multiplicative (ZMod 3)) ⊗ conjSelf (Multiplicative (ZMod 3))).toAction.V) =
    (conjSelf (Multiplicative (ZMod 3)) ⊗ conjSelf (Multiplicative (ZMod 3))).weight
      ((x, y) :
        (conjSelf (Multiplicative (ZMod 3)) ⊗ conjSelf (Multiplicative (ZMod 3))).toAction.V) :=
  weight_uninverted_braiding_of_commGroup
    (conjSelf (Multiplicative (ZMod 3))) (conjSelf (Multiplicative (ZMod 3))) x y

end Witnesses

end CrossedGSet

end CategoryTheory
