module

public import PaperLib.CategoryTheory.Monoidal.Convolution
public import PaperLib.CategoryTheory.Monoidal.Prekosmos.Galois
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Galois Objects, Internal Representations, and Co-fpqc Torsors

This module develops co-fpqc coverings, Galois objects (cocommutative Hopf monoids whose left tensor
functor preserves reflexive coequalizers), their covariant morphisms and conjugating 2-isomorphisms,
internal left representations (`GaloisRep`) with an equivalence to `CategoryTheory.Mod`, and co-fpqc
right and left torsors inside a Galois prekosmos.

It also provides positive and negative sharpness witnesses in the canonical Galois prekosmos
`GaloisPrekosmos.ofType`, including the construction of a Galois object from any group (and its
non-abelian instantiation on `ULift (Equiv.Perm (Fin 3))`), a cocommutative comonoid (`PEmpty`)
failing the co-fpqc covering condition, and a trivial action on a co-fpqc covering (`ULift Bool`)
failing the shear-isomorphism axiom.

All definitions are universe-polymorphic and proved under standard Lean axioms.

## Main Definitions

* `CategoryTheory.IsCoFpqcCovering`: a cocommutative comonoid object whose left tensor functor
  reflects isomorphisms and preserves all reflexive coequalizers.
* `CategoryTheory.GaloisObject`: a cocommutative Hopf monoid in a Galois prekosmos whose left
  tensor functor preserves reflexive coequalizers, together with covariant morphisms
  `GaloisObject.Hom` and conjugating 2-isomorphisms `GaloisObject.TwoIso`.
* `CategoryTheory.GaloisRep`: internal left representations (modules) over a Galois object, their
  category, forgetful and trivial-representation functors, diagonal tensor product, symmetry
  braiding, and equivalence `GaloisRep.equivMod` with `CategoryTheory.Mod`.
* `CategoryTheory.CoFpqcRightTorsor` and `CategoryTheory.CoFpqcLeftTorsor`: co-fpqc right and left
  torsors under a Galois object, their shear and division morphisms, trivial torsors, and the
  antipode-induced right-to-left correspondence `CoFpqcRightTorsor.toLeftTorsor`.
* `CategoryTheory.GaloisObject.ofGroup`: the Galois object in `GaloisPrekosmos.ofType` associated
  to any group `G`.
-/

public section

universe u v

namespace CategoryTheory

open MonoidalCategory
open scoped MonObj ComonObj HopfObj ModObj

/-! ### Internal comonoid-homomorphism and unit Hopf helpers -/

attribute [local instance] ComonObj.instTensorUnit in
private theorem isComonHom_one {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (H : C) [BimonObj H] : IsComonHom η[H] where
  hom_counit := BimonObj.one_counit H
  hom_comul := by rw [Bimon.one_comul]; rfl

private theorem isComonHom_mul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (H : C) [BimonObj H] : IsComonHom μ[H] where
  hom_counit := BimonObj.mul_counit H
  hom_comul := by rw [BimonObj.mul_comul, Comon.tensorObj_comul, Category.assoc]

private theorem isComonHom_antipode_aux {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (H : C) [HopfObj H] [IsCommComonObj H] : IsComonHom 𝒮[H] where
  hom_counit := HopfObj.antipode_counit H
  hom_comul := by rw [HopfObj.antipode_comul, ← Category.assoc, IsCommComonObj.comul_comm]

private theorem isComonHom_tensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X₁ Y₁ X₂ Y₂ : C} [ComonObj X₁] [ComonObj Y₁] [ComonObj X₂] [ComonObj Y₂]
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsComonHom f] [IsComonHom g] :
    IsComonHom (f ⊗ₘ g) where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, ← Category.assoc,
      tensorHom_comp_tensorHom, IsComonHom.hom_counit, IsComonHom.hom_counit]
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc,
      tensorHom_comp_tensorHom, IsComonHom.hom_comul, IsComonHom.hom_comul,
      ← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural, Category.assoc]

private theorem isComonHom_whiskerRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : C} (Z : C) [ComonObj X] [ComonObj Y] [ComonObj Z]
    (f : X ⟶ Y) [IsComonHom f] : IsComonHom (f ▷ Z) := by
  rw [← tensorHom_id]; exact isComonHom_tensorHom f (𝟙 Z)

private theorem tensorμ_tensorμ_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A B C' D : C) :
    tensorμ A B C' D ≫ tensorμ A C' B D = 𝟙 ((A ⊗ B) ⊗ (C' ⊗ D)) := by
  dsimp only [tensorμ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Iso.hom_inv_id]

private theorem braiding_tensor_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A B C' D : C) :
    (β_ (A ⊗ B) (C' ⊗ D)).hom =
      tensorμ A B C' D ≫ ((β_ A C').hom ⊗ₘ (β_ B D).hom) ≫ tensorμ C' A D B := by
  dsimp only [tensorμ]
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (β_ B C').hom ▷ D ⊗≫
        ((A ⊗ C') ◁ (β_ B D).hom ≫ (β_ A C').hom ▷ (D ⊗ B)) ⊗≫
        C' ◁ (β_ A D).hom ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem tensorμ_braid_swap_gen {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y Z W : C) :
    tensorμ X Y Z W ≫ (β_ (X ⊗ Z) (Y ⊗ W)).hom =
      ((β_ X Y).hom ⊗ₘ (β_ Z W).hom) ≫ tensorμ Y X W Z := by
  rw [braiding_tensor_tensor, ← Category.assoc, tensorμ_tensorμ_symm, Category.id_comp]

private theorem isComonHom_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y : C) [ComonObj X] [ComonObj Y] :
    IsComonHom (β_ X Y).hom where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc, braiding_tensorUnit_left]
    monoidal
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc, Category.assoc]
    congr 1
    rw [braiding_tensor_tensor, Category.assoc, Category.assoc, tensorμ_tensorμ_symm,
      Category.comp_id]

attribute [local instance] ComonObj.instTensorUnit in
private theorem isComonHom_leftUnitor_inv_unit (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    IsComonHom (λ_ (𝟙_ C)).inv where
  hom_counit := by
    rw [Comon.tensorObj_counit]
    change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    simp
  hom_comul := by
    rw [Comon.tensorObj_comul]
    change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) =
      (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv)
    have hμ : tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) = 𝟙 ((𝟙_ C ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ 𝟙_ C)) := by
      dsimp only [tensorμ]; rw [braiding_tensorUnit_left]; monoidal
    rw [hμ, Category.comp_id]

/-- The canonical Hopf monoid structure on the monoidal unit `𝟙_ C` in any braided monoidal
category `C`. -/
@[expose, instance_reducible]
def tensorUnitHopfObj (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : HopfObj (𝟙_ C) where
  toMonObj := inferInstance
  toComonObj := ComonObj.instTensorUnit C
  mul_comul := by
    change (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv =
      ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
        ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ (𝟙_ C)).hom)
    have hμ : tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) = 𝟙 ((𝟙_ C ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ 𝟙_ C)) := by
      dsimp only [tensorμ]
      rw [braiding_tensorUnit_left]
      monoidal
    rw [hμ, Category.id_comp, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.hom_inv_id,
      tensorHom_id, id_whiskerRight]
  one_comul := by
    change 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))
    simp
  mul_counit := by
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
    simp
  one_counit := by
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  antipode := 𝟙 (𝟙_ C)
  antipode_left := by
    change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  antipode_right := by
    change (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp

/-! ### Co-fpqc coverings -/

/-- A cocommutative comonoid object `c` in a Galois prekosmos `S` is a co-fpqc covering if
tensoring on the left with `c.X` reflects isomorphisms and preserves all reflexive
coequalizers. -/
@[expose]
def IsCoFpqcCovering {S : GaloisPrekosmos.{u, v}} (c : CommComon S.obj) : Prop :=
  (MonoidalCategory.tensorLeft c.X).ReflectsIsomorphisms ∧
    ∀ ⦃A B : S.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
      Limits.PreservesColimit (Limits.parallelPair u v) (MonoidalCategory.tensorLeft c.X)

theorem isCoFpqcCovering_def {S : GaloisPrekosmos.{u, v}} (c : CommComon S.obj) :
    IsCoFpqcCovering c =
      ((MonoidalCategory.tensorLeft c.X).ReflectsIsomorphisms ∧
        ∀ ⦃A B : S.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
          Limits.PreservesColimit (Limits.parallelPair u v)
            (MonoidalCategory.tensorLeft c.X)) := rfl

@[simp]
theorem isCoFpqcCovering_iff {S : GaloisPrekosmos.{u, v}} (c : CommComon S.obj) :
    IsCoFpqcCovering c ↔
      (MonoidalCategory.tensorLeft c.X).ReflectsIsomorphisms ∧
        ∀ ⦃A B : S.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
          Limits.PreservesColimit (Limits.parallelPair u v)
            (MonoidalCategory.tensorLeft c.X) := Iff.rfl

theorem IsCoFpqcCovering.reflectsIsomorphisms {S : GaloisPrekosmos.{u, v}}
    {c : CommComon S.obj} (hc : IsCoFpqcCovering c) :
    (MonoidalCategory.tensorLeft c.X).ReflectsIsomorphisms := hc.1

theorem IsCoFpqcCovering.preservesReflexive {S : GaloisPrekosmos.{u, v}}
    {c : CommComon S.obj} (hc : IsCoFpqcCovering c) ⦃A B : S.obj⦄ (u v : A ⟶ B)
    [IsReflexivePair u v] :
    Limits.PreservesColimit (Limits.parallelPair u v) (MonoidalCategory.tensorLeft c.X) :=
  hc.2 u v

/-- The trivial cocommutative comonoid object `𝟙_ S.obj` is a co-fpqc covering. -/
theorem isCoFpqcCovering_trivial (S : GaloisPrekosmos.{u, v}) :
    IsCoFpqcCovering (CommComon.trivial S.obj) := by
  have e : MonoidalCategory.tensorLeft (𝟙_ S.obj) ≅ 𝟭 S.obj :=
    NatIso.ofComponents (fun X => λ_ X) (fun f => by simp)
  refine ⟨reflectsIsomorphisms_of_iso e.symm,
    fun A B u v _ => Limits.preservesColimit_of_natIso _ e.symm⟩

/-! ### Galois objects -/

/-- A Galois object in a Galois prekosmos `S` is a cocommutative Hopf monoid in `S` whose left
tensor functor preserves all reflexive coequalizers. -/
structure GaloisObject (S : GaloisPrekosmos.{u, v}) : Type (max u v) where
  /-- The underlying object in `S`. -/
  carrier : S.obj
  /-- The Hopf monoid structure on `carrier`. -/
  [instHopf : HopfObj carrier]
  /-- Cocommutativity of the comonoid comultiplication on `carrier`. -/
  [instCommComon : IsCommComonObj carrier]
  /-- Tensoring on the left with `carrier` preserves reflexive coequalizers. -/
  preservesReflexive : ∀ ⦃A B : S.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
    Limits.PreservesColimit (Limits.parallelPair u v) (MonoidalCategory.tensorLeft carrier)

attribute [instance] GaloisObject.instHopf GaloisObject.instCommComon

namespace GaloisObject

variable {S : GaloisPrekosmos.{u, v}}

/-- The underlying cocommutative comonoid object of a Galois object. -/
@[expose]
def toCommComon (π : GaloisObject S) : CommComon S.obj :=
  CommComon.mk π.carrier

theorem toCommComon_def (π : GaloisObject S) :
    π.toCommComon = CommComon.mk π.carrier := rfl

@[simp]
theorem toCommComon_X (π : GaloisObject S) : π.toCommComon.X = π.carrier := rfl

/-- The antipode of a Galois object is an involution, by cocommutativity and uniqueness of
convolution inverses in `Conv π.carrier π.carrier`. -/
theorem antipode_antipode (π : GaloisObject S) :
    𝒮[π.carrier] ≫ 𝒮[π.carrier] = 𝟙 π.carrier :=
  HopfObj.antipode_antipode_of_isCommComonObj π.carrier

/-- The antipode of a Galois object is an isomorphism. -/
theorem isIso_antipode (π : GaloisObject S) : IsIso 𝒮[π.carrier] :=
  ⟨⟨𝒮[π.carrier], π.antipode_antipode, π.antipode_antipode⟩⟩

/-- The antipode of a Galois object is a comonoid homomorphism. -/
theorem isComonHom_antipode (π : GaloisObject S) : IsComonHom 𝒮[π.carrier] :=
  isComonHom_antipode_aux π.carrier

/-- Tensoring on the left with a Galois object reflects isomorphisms, because `X` is a natural
retract of `π.carrier ⊗ X` via `η[π.carrier] ▷ X` and `ε[π.carrier] ▷ X`. -/
theorem reflectsIsomorphisms_tensorLeft (π : GaloisObject S) :
    (MonoidalCategory.tensorLeft π.carrier).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have _ : IsIso (π.carrier ◁ f) := hf
    let s : ∀ Z : S.obj, Z ⟶ π.carrier ⊗ Z := fun Z => (λ_ Z).inv ≫ (η[π.carrier] ▷ Z)
    let r : ∀ Z : S.obj, π.carrier ⊗ Z ⟶ Z := fun Z => (ε[π.carrier] ▷ Z) ≫ (λ_ Z).hom
    have hsr : ∀ Z : S.obj, s Z ≫ r Z = 𝟙 Z := fun Z => by
      dsimp [s, r]
      rw [Category.assoc, ← Category.assoc (η[π.carrier] ▷ Z), ← comp_whiskerRight,
        BimonObj.one_counit, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    have hnat_s : f ≫ s Y = s X ≫ (π.carrier ◁ f) := by
      dsimp [s]
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange,
        ← Category.assoc]
    have hnat_r : (π.carrier ◁ f) ≫ r Y = r X ≫ f := by
      dsimp [r]
      rw [← Category.assoc, whisker_exchange, Category.assoc, leftUnitor_naturality,
        ← Category.assoc]
    refine ⟨⟨s Y ≫ inv (π.carrier ◁ f) ≫ r X, ?_, ?_⟩⟩
    · rw [← Category.assoc, hnat_s, Category.assoc, ← Category.assoc (π.carrier ◁ f),
        IsIso.hom_inv_id, Category.id_comp, hsr]
    · simp only [Category.assoc]
      rw [← hnat_r, IsIso.inv_hom_id_assoc, hsr]

/-- Every Galois object defines a co-fpqc covering. -/
theorem isCoFpqcCovering_toCommComon (π : GaloisObject S) :
    IsCoFpqcCovering π.toCommComon :=
  ⟨π.reflectsIsomorphisms_tensorLeft, π.preservesReflexive⟩

/-- The trivial Galois object on the monoidal unit `𝟙_ S.obj`. -/
@[expose]
def trivial (S : GaloisPrekosmos.{u, v}) : GaloisObject S where
  carrier := 𝟙_ S.obj
  instHopf := tensorUnitHopfObj S.obj
  instCommComon := CommComon.instCommComonObjUnit
  preservesReflexive := (isCoFpqcCovering_trivial S).preservesReflexive

theorem trivial_def (S : GaloisPrekosmos.{u, v}) :
    trivial S =
      { carrier := 𝟙_ S.obj
        instHopf := tensorUnitHopfObj S.obj
        instCommComon := CommComon.instCommComonObjUnit
        preservesReflexive := (isCoFpqcCovering_trivial S).preservesReflexive } := rfl

@[simp]
theorem trivial_carrier (S : GaloisPrekosmos.{u, v}) :
    (trivial S).carrier = 𝟙_ S.obj := rfl

@[simp]
theorem trivial_antipode (S : GaloisPrekosmos.{u, v}) :
    𝒮[(trivial S).carrier] = 𝟙 (𝟙_ S.obj) := rfl

/-- A covariant morphism `π' ⟶ π` of Galois objects is a bimonoid morphism
`π'.carrier ⟶ π.carrier`. -/
structure Hom (π' π : GaloisObject S) : Type v where
  /-- The underlying covariant bimonoid morphism. -/
  hom : π'.carrier ⟶ π.carrier
  /-- Preservation of both the monoid and comonoid structures. -/
  [instIsBimonHom : IsBimonHom hom]

attribute [instance] Hom.instIsBimonHom

@[ext]
theorem Hom.ext {π' π : GaloisObject S} {f g : Hom π' π}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (GaloisObject S) where
  Hom π' π := Hom π' π
  id π :=
    { hom := 𝟙 π.carrier
      instIsBimonHom := { toIsMonHom := inferInstance, toIsComonHom := inferInstance } }
  comp f g :=
    { hom := f.hom ≫ g.hom
      instIsBimonHom :=
        { toIsMonHom :=
            { one_hom := by rw [← Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
              mul_hom := by
                rw [← Category.assoc, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
                  ← Category.assoc, tensorHom_comp_tensorHom] }
          toIsComonHom := inferInstance } }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom (π : GaloisObject S) : (𝟙 π : π ⟶ π).hom = 𝟙 π.carrier := rfl

@[simp]
theorem comp_hom {π'' π' π : GaloisObject S} (f : π'' ⟶ π') (g : π' ⟶ π) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Morphisms of Galois objects intertwine antipodes. -/
theorem Hom.hom_antipode {π' π : GaloisObject S} (f : π' ⟶ π) :
    f.hom ≫ 𝒮[π.carrier] = 𝒮[π'.carrier] ≫ f.hom :=
  HopfObj.hom_antipode f.hom

/-! ### 2-isomorphisms between morphisms of Galois objects -/

private def ptMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H : C} [MonObj H] (p q : 𝟙_ C ⟶ H) : 𝟙_ C ⟶ H :=
  (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ μ[H]

private def leftMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (p : 𝟙_ C ⟶ H) (k : A ⟶ H) : A ⟶ H :=
  (λ_ A).inv ≫ (p ⊗ₘ k) ≫ μ[H]

private def rightMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (k : A ⟶ H) (p : 𝟙_ C ⟶ H) : A ⟶ H :=
  (ρ_ A).inv ≫ (k ⊗ₘ p) ≫ μ[H]

private theorem leftMul_one {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (k : A ⟶ H) : leftMul η[H] k = k := by
  simp only [leftMul, tensorHom_def', Category.assoc, MonObj.one_mul]
  rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rightMul_one {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (k : A ⟶ H) : rightMul k η[H] = k := by
  simp only [rightMul, tensorHom_def, Category.assoc, MonObj.mul_one]
  rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem leftMul_ptMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (p q : 𝟙_ C ⟶ H) (k : A ⟶ H) :
    leftMul (ptMul p q) k = leftMul p (leftMul q k) := by
  dsimp only [leftMul, ptMul]
  have hL : (((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ μ[H]) ⊗ₘ k) =
      ((λ_ (𝟙_ C)).inv ▷ A) ≫ ((p ⊗ₘ q) ⊗ₘ k) ≫ (μ[H] ▷ H) := by
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange]
  have hR : (p ⊗ₘ ((λ_ A).inv ≫ (q ⊗ₘ k) ≫ μ[H])) =
      (𝟙_ C ◁ (λ_ A).inv) ≫ (p ⊗ₘ (q ⊗ₘ k)) ≫ (H ◁ μ[H]) := by
    simp only [tensorHom_def', whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange]
  rw [hL, hR]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc]
  slice_lhs 3 4 => rw [associator_naturality]
  have hcoh : (λ_ A).inv ≫ ((λ_ (𝟙_ C)).inv ▷ A) ≫ (α_ (𝟙_ C) (𝟙_ C) A).hom =
      (λ_ A).inv ≫ (𝟙_ C ◁ (λ_ A).inv) := by monoidal
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]

private theorem rightMul_ptMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (k : A ⟶ H) (p q : 𝟙_ C ⟶ H) :
    rightMul k (ptMul p q) = rightMul (rightMul k p) q := by
  dsimp only [rightMul, ptMul]
  have hL : (k ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ μ[H])) =
      (A ◁ (λ_ (𝟙_ C)).inv) ≫ (k ⊗ₘ (p ⊗ₘ q)) ≫ (H ◁ μ[H]) := by
    simp only [tensorHom_def', whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange]
  have hR : (((ρ_ A).inv ≫ (k ⊗ₘ p) ≫ μ[H]) ⊗ₘ q) =
      ((ρ_ A).inv ▷ 𝟙_ C) ≫ ((k ⊗ₘ p) ⊗ₘ q) ≫ (μ[H] ▷ H) := by
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange]
  rw [hL, hR]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc_flip]
  slice_lhs 3 4 => rw [associator_inv_naturality]
  have hcoh : (ρ_ A).inv ≫ (A ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv =
      (ρ_ A).inv ≫ ((ρ_ A).inv ▷ 𝟙_ C) := by monoidal
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]

private theorem leftMul_rightMul {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A H : C} [MonObj H] (p : 𝟙_ C ⟶ H) (k : A ⟶ H) (q : 𝟙_ C ⟶ H) :
    leftMul p (rightMul k q) = rightMul (leftMul p k) q := by
  dsimp only [leftMul, rightMul]
  have hL : (p ⊗ₘ ((ρ_ A).inv ≫ (k ⊗ₘ q) ≫ μ[H])) =
      (𝟙_ C ◁ (ρ_ A).inv) ≫ (p ⊗ₘ (k ⊗ₘ q)) ≫ (H ◁ μ[H]) := by
    simp only [tensorHom_def', whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange]
  have hR : (((λ_ A).inv ≫ (p ⊗ₘ k) ≫ μ[H]) ⊗ₘ q) =
      ((λ_ A).inv ▷ 𝟙_ C) ≫ ((p ⊗ₘ k) ⊗ₘ q) ≫ (μ[H] ▷ H) := by
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange]
  rw [hL, hR]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc_flip]
  slice_lhs 3 4 => rw [associator_inv_naturality]
  have hcoh : (λ_ A).inv ≫ (𝟙_ C ◁ (ρ_ A).inv) ≫ (α_ (𝟙_ C) A (𝟙_ C)).inv =
      (ρ_ A).inv ≫ ((λ_ A).inv ▷ 𝟙_ C) := by monoidal
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]

attribute [local instance] ComonObj.instTensorUnit in
private theorem ptMul_symm_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {H : C} [HopfObj H] (p : 𝟙_ C ⟶ H) [IsComonHom p] :
    ptMul (p ≫ 𝒮[H]) p = η[H] := by
  dsimp only [ptMul]
  have h1 : (p ≫ 𝒮[H]) ⊗ₘ p = (p ⊗ₘ p) ≫ (𝒮[H] ▷ H) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have hcom : (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p) = p ≫ Δ[H] := (IsComonHom.hom_comul p).symm
  have hcounit : p ≫ ε[H] = 𝟙 (𝟙_ C) := IsComonHom.hom_counit p
  rw [h1, ← Category.assoc, ← Category.assoc, hcom, Category.assoc, Category.assoc,
    HopfObj.antipode_left, ← Category.assoc, hcounit, Category.id_comp]

attribute [local instance] ComonObj.instTensorUnit in
private theorem ptMul_symm_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {H : C} [HopfObj H] (p : 𝟙_ C ⟶ H) [IsComonHom p] :
    ptMul p (p ≫ 𝒮[H]) = η[H] := by
  dsimp only [ptMul]
  have h1 : p ⊗ₘ (p ≫ 𝒮[H]) = (p ⊗ₘ p) ≫ (H ◁ 𝒮[H]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hcom : (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p) = p ≫ Δ[H] := (IsComonHom.hom_comul p).symm
  have hcounit : p ≫ ε[H] = 𝟙 (𝟙_ C) := IsComonHom.hom_counit p
  rw [h1, ← Category.assoc, ← Category.assoc, hcom, Category.assoc, Category.assoc,
    HopfObj.antipode_right, ← Category.assoc, hcounit, Category.id_comp]

attribute [local instance] ComonObj.instTensorUnit in
/-- A 2-isomorphism `f ⇒ g` between morphisms `f, g : π' ⟶ π` of Galois objects is a
group-like element (comonoid homomorphism `θ : 𝟙_ S.obj ⟶ π.carrier`) conjugating `f` into `g`. -/
structure TwoIso {π' π : GaloisObject S} (f g : π' ⟶ π) : Type v where
  /-- The conjugating group-like point `𝟙_ S.obj ⟶ π.carrier`. -/
  hom : 𝟙_ S.obj ⟶ π.carrier
  /-- Preservation of the comonoid structure. -/
  [instIsComonHom : IsComonHom hom]
  /-- The conjugation identity `θ * f = g * θ`. -/
  conj_eq : (λ_ π'.carrier).inv ≫ (hom ⊗ₘ f.hom) ≫ μ[π.carrier] =
    (ρ_ π'.carrier).inv ≫ (g.hom ⊗ₘ hom) ≫ μ[π.carrier]

attribute [instance] TwoIso.instIsComonHom

namespace TwoIso

@[ext]
theorem ext {π' π : GaloisObject S} {f g : π' ⟶ π} {θ₁ θ₂ : TwoIso f g}
    (h : θ₁.hom = θ₂.hom) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr

/-- The identity 2-isomorphism, given by the unit `η[π.carrier]`. -/
@[expose]
def id {π' π : GaloisObject S} (f : π' ⟶ π) : TwoIso f f where
  hom := η[π.carrier]
  instIsComonHom := by exact isComonHom_one π.carrier
  conj_eq := by
    change leftMul η[π.carrier] f.hom = rightMul f.hom η[π.carrier]
    rw [leftMul_one, rightMul_one]

@[simp]
theorem id_hom {π' π : GaloisObject S} (f : π' ⟶ π) :
    (TwoIso.id f).hom = η[π.carrier] := rfl

attribute [local instance] ComonObj.instTensorUnit in
/-- Vertical composition of 2-isomorphisms via the convolution product
`(λ_ (𝟙_ S.obj)).inv ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ μ[π.carrier]`. -/
@[expose]
def comp {π' π : GaloisObject S} {f g h : π' ⟶ π}
    (θ₁ : TwoIso f g) (θ₂ : TwoIso g h) : TwoIso f h where
  hom := (λ_ (𝟙_ S.obj)).inv ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ μ[π.carrier]
  instIsComonHom := by
    let _ : IsComonHom (λ_ (𝟙_ S.obj)).inv := isComonHom_leftUnitor_inv_unit S.obj
    let _ : IsComonHom (θ₂.hom ⊗ₘ θ₁.hom) := isComonHom_tensorHom θ₂.hom θ₁.hom
    let _ : IsComonHom μ[π.carrier] := isComonHom_mul π.carrier
    infer_instance
  conj_eq := by
    have h₁ : leftMul θ₁.hom f.hom = rightMul g.hom θ₁.hom := θ₁.conj_eq
    have h₂ : leftMul θ₂.hom g.hom = rightMul h.hom θ₂.hom := θ₂.conj_eq
    change leftMul (ptMul θ₂.hom θ₁.hom) f.hom = rightMul h.hom (ptMul θ₂.hom θ₁.hom)
    rw [leftMul_ptMul, h₁, leftMul_rightMul, h₂, ← rightMul_ptMul]

@[simp]
theorem comp_hom {π' π : GaloisObject S} {f g h : π' ⟶ π}
    (θ₁ : TwoIso f g) (θ₂ : TwoIso g h) :
    (θ₁.comp θ₂).hom = (λ_ (𝟙_ S.obj)).inv ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ μ[π.carrier] := rfl

attribute [local instance] ComonObj.instTensorUnit in
/-- The inverse of a 2-isomorphism, given by postcomposing with the antipode `𝒮[π.carrier]`. -/
@[expose]
def symm {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) : TwoIso g f where
  hom := θ.hom ≫ 𝒮[π.carrier]
  instIsComonHom := by
    let _ : IsComonHom 𝒮[π.carrier] := π.isComonHom_antipode
    infer_instance
  conj_eq := by
    have hθ : leftMul θ.hom f.hom = rightMul g.hom θ.hom := θ.conj_eq
    change leftMul (θ.hom ≫ 𝒮[π.carrier]) g.hom = rightMul f.hom (θ.hom ≫ 𝒮[π.carrier])
    rw [← rightMul_one g.hom, ← ptMul_symm_right θ.hom, rightMul_ptMul, ← hθ, leftMul_rightMul,
      ← leftMul_ptMul, ptMul_symm_left, leftMul_one]

@[simp]
theorem symm_hom {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) :
    θ.symm.hom = θ.hom ≫ 𝒮[π.carrier] := rfl

@[simp]
theorem comp_symm {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) :
    θ.comp θ.symm = TwoIso.id f := by
  ext
  exact ptMul_symm_left θ.hom

@[simp]
theorem symm_comp {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) :
    θ.symm.comp θ = TwoIso.id g := by
  ext
  exact ptMul_symm_right θ.hom

@[simp]
theorem id_comp {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) :
    (TwoIso.id f).comp θ = θ := by
  ext
  change (λ_ (𝟙_ S.obj)).inv ≫ (θ.hom ⊗ₘ η[π.carrier]) ≫ μ[π.carrier] = θ.hom
  rw [unitors_inv_equal]
  exact rightMul_one θ.hom

@[simp]
theorem comp_id {π' π : GaloisObject S} {f g : π' ⟶ π} (θ : TwoIso f g) :
    θ.comp (TwoIso.id g) = θ := by
  ext
  exact leftMul_one θ.hom

end TwoIso

end GaloisObject

/-! ### Internal representations (`GaloisRep`) and equivalence with `Mod` -/

/-- An internal left representation of a Galois object `π` in a Galois prekosmos `S` is an object
of `S` equipped with a left action of the underlying monoid `π.carrier`. -/
structure GaloisRep {S : GaloisPrekosmos.{u, v}} (π : GaloisObject S) : Type (max u v) where
  /-- The underlying object in `S`. -/
  carrier : S.obj
  /-- The left action morphism `π.carrier ⊗ carrier ⟶ carrier`. -/
  act : π.carrier ⊗ carrier ⟶ carrier
  /-- Unitality of the left action. -/
  one_act : (η[π.carrier] ▷ carrier) ≫ act = (λ_ carrier).hom
  /-- Associativity of the left action. -/
  mul_act : (μ[π.carrier] ▷ carrier) ≫ act =
    (α_ π.carrier π.carrier carrier).hom ≫ (π.carrier ◁ act) ≫ act

namespace GaloisRep

variable {S : GaloisPrekosmos.{u, v}}

/-- A morphism of internal left representations of a Galois object `π`. -/
structure Hom {π : GaloisObject S} (M N : GaloisRep π) : Type v where
  /-- The underlying morphism in `S`. -/
  hom : M.carrier ⟶ N.carrier
  /-- Equivariance with respect to the left `π`-actions. -/
  comm : M.act ≫ hom = (π.carrier ◁ hom) ≫ N.act

@[ext]
theorem Hom.ext {π : GaloisObject S} {M N : GaloisRep π} {f g : Hom M N}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory {π : GaloisObject S} : Category.{v} (GaloisRep π) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.carrier, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [whiskerLeft_comp, Category.assoc, ← g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom {π : GaloisObject S} (M : GaloisRep π) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
theorem comp_hom {π : GaloisObject S} {M N P : GaloisRep π} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The forgetful functor from internal `π`-representations to `S.obj`. -/
@[expose]
def forget (π : GaloisObject S) : GaloisRep π ⥤ S.obj where
  obj M := M.carrier
  map f := f.hom

theorem forget_def (π : GaloisObject S) :
    forget π = { obj := fun M => M.carrier, map := fun f => f.hom } := rfl

@[simp]
theorem forget_obj {π : GaloisObject S} (M : GaloisRep π) :
    (forget π).obj M = M.carrier := rfl

@[simp]
theorem forget_map {π : GaloisObject S} {M N : GaloisRep π} (f : M ⟶ N) :
    (forget π).map f = f.hom := rfl

/-- The trivial `π`-representation functor, equipping an object `X` with the counit action
`(ε[π.carrier] ▷ X) ≫ (λ_ X).hom`. -/
@[expose]
def trivialRep (π : GaloisObject S) : S.obj ⥤ GaloisRep π where
  obj X :=
    { carrier := X
      act := (ε[π.carrier] ▷ X) ≫ (λ_ X).hom
      one_act := by
        rw [← Category.assoc, ← comp_whiskerRight, BimonObj.one_counit, id_whiskerRight,
          Category.id_comp]
      mul_act := by
        rw [← Category.assoc, ← comp_whiskerRight, Bimon.mul_counit, comp_whiskerRight,
          Category.assoc]
        have h1 : ((λ_ (𝟙_ S.obj)).hom ▷ X) ≫ (λ_ X).hom =
            (α_ (𝟙_ S.obj) (𝟙_ S.obj) X).hom ≫ (𝟙_ S.obj ◁ (λ_ X).hom) ≫ (λ_ X).hom := by
          monoidal
        rw [h1, ← Category.assoc, ← tensorHom_id, associator_naturality, Category.assoc]
        congr 1
        rw [tensorHom_id, tensorHom_def', Category.assoc]
        slice_lhs 2 3 => rw [← whisker_exchange]
        simp only [whiskerLeft_comp, Category.assoc] }
  map f :=
    { hom := f
      comm := by
        dsimp only
        rw [Category.assoc, ← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange,
          Category.assoc] }

theorem trivialRep_def (π : GaloisObject S) (X : S.obj) :
    ((trivialRep π).obj X).act = (ε[π.carrier] ▷ X) ≫ (λ_ X).hom := rfl

@[simp]
theorem trivialRep_obj_carrier (π : GaloisObject S) (X : S.obj) :
    ((trivialRep π).obj X).carrier = X := rfl

@[simp]
theorem trivialRep_obj_act (π : GaloisObject S) (X : S.obj) :
    ((trivialRep π).obj X).act = (ε[π.carrier] ▷ X) ≫ (λ_ X).hom := rfl

@[simp]
theorem trivialRep_map_hom (π : GaloisObject S) {X Y : S.obj} (f : X ⟶ Y) :
    ((trivialRep π).map f).hom = f := rfl

/-- The monoidal unit representation of `π` on `𝟙_ S.obj`. -/
@[expose]
def tensorUnit (π : GaloisObject S) : GaloisRep π :=
  (trivialRep π).obj (𝟙_ S.obj)

theorem tensorUnit_def (π : GaloisObject S) :
    tensorUnit π = (trivialRep π).obj (𝟙_ S.obj) := rfl

@[simp]
theorem tensorUnit_carrier (π : GaloisObject S) :
    (tensorUnit π).carrier = 𝟙_ S.obj := rfl

@[simp]
theorem tensorUnit_act (π : GaloisObject S) :
    (tensorUnit π).act = (ε[π.carrier] ▷ 𝟙_ S.obj) ≫ (λ_ (𝟙_ S.obj)).hom := rfl

/-- The diagonal tensor product of two internal `π`-representations. -/
@[expose]
def tensorObj {π : GaloisObject S} (M N : GaloisRep π) : GaloisRep π where
  carrier := M.carrier ⊗ N.carrier
  act := (Δ[π.carrier] ▷ (M.carrier ⊗ N.carrier)) ≫
    tensorμ π.carrier π.carrier M.carrier N.carrier ≫ (M.act ⊗ₘ N.act)
  one_act := by
    rw [← Category.assoc, ← comp_whiskerRight, Bimon.one_comul, comp_whiskerRight,
      Category.assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
      M.one_act, N.one_act, ← tensor_left_unitality]
  mul_act := by
    rw [← Category.assoc, ← comp_whiskerRight, BimonObj.mul_comul,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, M.mul_act, N.mul_act,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
      tensor_associativity_assoc,
      ← Category.assoc ((Δ[π.carrier] ⊗ₘ Δ[π.carrier]) ▷ _),
      ← tensorHom_id, associator_naturality, Category.assoc]
    congr 1
    rw [tensorHom_id, tensorHom_def', Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    slice_lhs 4 5 => rw [← tensorμ_natural_right]
    slice_lhs 3 4 => rw [← whisker_exchange]
    simp only [Category.assoc, whiskerLeft_comp]

theorem tensorObj_def {π : GaloisObject S} (M N : GaloisRep π) :
    (tensorObj M N).act =
      (Δ[π.carrier] ▷ (M.carrier ⊗ N.carrier)) ≫
        tensorμ π.carrier π.carrier M.carrier N.carrier ≫ (M.act ⊗ₘ N.act) := rfl

@[simp]
theorem tensorObj_carrier {π : GaloisObject S} (M N : GaloisRep π) :
    (tensorObj M N).carrier = M.carrier ⊗ N.carrier := rfl

@[simp]
theorem tensorObj_act {π : GaloisObject S} (M N : GaloisRep π) :
    (tensorObj M N).act =
      (Δ[π.carrier] ▷ (M.carrier ⊗ N.carrier)) ≫
        tensorμ π.carrier π.carrier M.carrier N.carrier ≫ (M.act ⊗ₘ N.act) := rfl

private theorem braiding_comm_aux {π : GaloisObject S} (M N : GaloisRep π) :
    (tensorObj M N).act ≫ (β_ M.carrier N.carrier).hom =
      (π.carrier ◁ (β_ M.carrier N.carrier).hom) ≫ (tensorObj N M).act := by
  dsimp only [tensorObj]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality, ← Category.assoc (tensorμ _ _ _ _),
    tensorμ_braid_swap_gen, Category.assoc, ← Category.assoc (Δ[π.carrier] ▷ _)]
  have h1 : (Δ[π.carrier] ▷ (M.carrier ⊗ N.carrier)) ≫
      ((β_ π.carrier π.carrier).hom ⊗ₘ (β_ M.carrier N.carrier).hom) =
      (π.carrier ◁ (β_ M.carrier N.carrier).hom) ≫
        ((Δ[π.carrier] ≫ (β_ π.carrier π.carrier).hom) ▷ (N.carrier ⊗ M.carrier)) := by
    rw [tensorHom_def', comp_whiskerRight, ← Category.assoc, ← whisker_exchange,
      Category.assoc]
  rw [h1, IsCommComonObj.comul_comm, Category.assoc]

/-- The symmetry isomorphism `M ⊗ N ≅ N ⊗ M` of internal `π`-representations, using
cocommutativity of `π`. -/
@[expose]
def braiding {π : GaloisObject S} (M N : GaloisRep π) :
    tensorObj M N ≅ tensorObj N M where
  hom := { hom := (β_ M.carrier N.carrier).hom, comm := by exact braiding_comm_aux M N }
  inv := { hom := (β_ N.carrier M.carrier).hom, comm := by exact braiding_comm_aux N M }
  hom_inv_id := Hom.ext (SymmetricCategory.symmetry M.carrier N.carrier)
  inv_hom_id := Hom.ext (SymmetricCategory.symmetry N.carrier M.carrier)

@[simp]
theorem braiding_hom_hom {π : GaloisObject S} (M N : GaloisRep π) :
    (braiding M N).hom.hom = (β_ M.carrier N.carrier).hom := rfl

@[simp]
theorem braiding_inv_hom {π : GaloisObject S} (M N : GaloisRep π) :
    (braiding M N).inv.hom = (β_ N.carrier M.carrier).hom := rfl

/-- The canonical functor `GaloisRep π ⥤ Mod S.obj π.carrier` to Mathlib's category of left
modules over `π.carrier`. -/
@[expose]
def toMod (π : GaloisObject S) : GaloisRep π ⥤ Mod S.obj π.carrier where
  obj M :=
    let _ : ModObj π.carrier M.carrier :=
      { smul := M.act
        one_smul := M.one_act
        mul_smul := M.mul_act }
    { X := M.carrier }
  map {M N} f :=
    let _ : ModObj π.carrier M.carrier :=
      { smul := M.act, one_smul := M.one_act, mul_smul := M.mul_act }
    let _ : ModObj π.carrier N.carrier :=
      { smul := N.act, one_smul := N.one_act, mul_smul := N.mul_act }
    Mod.Hom.mk' f.hom f.comm
  map_id _ := Mod.hom_ext _ _ rfl
  map_comp _ _ := Mod.hom_ext _ _ rfl

/-- The canonical functor `Mod S.obj π.carrier ⥤ GaloisRep π`. -/
@[expose]
def ofMod (π : GaloisObject S) : Mod S.obj π.carrier ⥤ GaloisRep π where
  obj M :=
    { carrier := M.X
      act := γ[π.carrier, M.X]
      one_act := ModObj.one_smul_self π.carrier M.X
      mul_act := ModObj.mul_smul_self π.carrier M.X }
  map f :=
    { hom := f.hom
      comm := f.isModHom.smul_hom }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The explicit equivalence `GaloisRep π ≌ Mod S.obj π.carrier` linking internal representations
of a Galois object directly to Mathlib's canonical `Mod`. -/
@[expose]
def equivMod (π : GaloisObject S) : GaloisRep π ≌ Mod S.obj π.carrier where
  functor := toMod π
  inverse := ofMod π
  unitIso := NatIso.ofComponents
    (fun M =>
      { hom := { hom := 𝟙 M.carrier, comm := by simp [toMod, ofMod]; rfl }
        inv := { hom := 𝟙 M.carrier, comm := by simp [toMod, ofMod]; rfl }
        hom_inv_id := Hom.ext (Category.id_comp _)
        inv_hom_id := Hom.ext (Category.id_comp _) })
    (fun f => Hom.ext (by simp [toMod, ofMod]))
  counitIso := NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (by simp [toMod, ofMod]; rfl)
        inv := Mod.Hom.mk' (𝟙 M.X) (by simp [toMod, ofMod]; rfl)
        hom_inv_id := Mod.hom_ext _ _ (Category.id_comp _)
        inv_hom_id := Mod.hom_ext _ _ (Category.id_comp _) })
    (fun f => Mod.hom_ext _ _ (by simp [toMod, ofMod, Mod.Hom.mk']))
  functor_unitIso_comp M := Mod.hom_ext _ _ (Category.id_comp _)

theorem equivMod_def (π : GaloisObject S) :
    (equivMod π).functor = toMod π ∧ (equivMod π).inverse = ofMod π :=
  ⟨rfl, rfl⟩

@[simp]
theorem equivMod_functor (π : GaloisObject S) :
    (equivMod π).functor = toMod π := rfl

@[simp]
theorem equivMod_inverse (π : GaloisObject S) :
    (equivMod π).inverse = ofMod π := rfl

@[simp]
theorem toMod_obj_X {π : GaloisObject S} (M : GaloisRep π) :
    ((toMod π).obj M).X = M.carrier := rfl

@[simp]
theorem ofMod_obj_carrier {π : GaloisObject S} (M : Mod S.obj π.carrier) :
    ((ofMod π).obj M).carrier = M.X := rfl

end GaloisRep

/-! ### Co-fpqc right and left torsors -/

/-- A co-fpqc right torsor under a Galois object `π` is a co-fpqc covering cocommutative comonoid
`base` equipped with a right `π`-action that is a comonoid homomorphism and whose shear morphism is
an isomorphism. -/
structure CoFpqcRightTorsor {S : GaloisPrekosmos.{u, v}}
    (π : GaloisObject S) : Type (max u v) where
  /-- The underlying cocommutative comonoid object of the torsor. -/
  base : CommComon S.obj
  /-- The underlying object is a co-fpqc covering. -/
  isCoFpqc : IsCoFpqcCovering base
  /-- The right action `base.X ⊗ π.carrier ⟶ base.X`. -/
  act : base.X ⊗ π.carrier ⟶ base.X
  /-- The action is a comonoid homomorphism. -/
  [instIsComonHomAct : IsComonHom act]
  /-- Unitality of the right action. -/
  act_one : (base.X ◁ η[π.carrier]) ≫ act = (ρ_ base.X).hom
  /-- Associativity of the right action. -/
  act_mul : (base.X ◁ μ[π.carrier]) ≫ act =
    (α_ base.X π.carrier π.carrier).inv ≫ (act ▷ π.carrier) ≫ act
  /-- The right shear morphism is an isomorphism. -/
  isIso_shear : IsIso ((Δ[base.X] ▷ π.carrier) ≫ (α_ base.X base.X π.carrier).hom ≫
    (base.X ◁ act))

attribute [instance] CoFpqcRightTorsor.instIsComonHomAct

namespace CoFpqcRightTorsor

variable {S : GaloisPrekosmos.{u, v}} {π : GaloisObject S}

/-- The shear morphism `P ⊗ π ⟶ P ⊗ P` of a co-fpqc right `π`-torsor. -/
@[expose]
def shear (P : CoFpqcRightTorsor π) : P.base.X ⊗ π.carrier ⟶ P.base.X ⊗ P.base.X :=
  (Δ[P.base.X] ▷ π.carrier) ≫ (α_ P.base.X P.base.X π.carrier).hom ≫ (P.base.X ◁ P.act)

theorem shear_def (P : CoFpqcRightTorsor π) :
    P.shear = (Δ[P.base.X] ▷ π.carrier) ≫ (α_ P.base.X P.base.X π.carrier).hom ≫
      (P.base.X ◁ P.act) := rfl

instance instIsIsoShear (P : CoFpqcRightTorsor π) : IsIso P.shear := P.isIso_shear

/-- The division morphism `P ⊗ P ⟶ π` of a co-fpqc right `π`-torsor. -/
@[expose]
noncomputable def div (P : CoFpqcRightTorsor π) : P.base.X ⊗ P.base.X ⟶ π.carrier :=
  inv P.shear ≫ (ε[P.base.X] ▷ π.carrier) ≫ (λ_ π.carrier).hom

theorem div_def (P : CoFpqcRightTorsor π) :
    P.div = inv P.shear ≫ (ε[P.base.X] ▷ π.carrier) ≫ (λ_ π.carrier).hom := rfl

@[simp]
theorem shear_comp_div (P : CoFpqcRightTorsor π) :
    P.shear ≫ P.div = (ε[P.base.X] ▷ π.carrier) ≫ (λ_ π.carrier).hom := by
  simp [div_def]

/-- A morphism `P ⟶ Q` of co-fpqc right `π`-torsors is a covariant equivariant morphism
`P.base ⟶ Q.base` of cocommutative comonoids. -/
structure Hom (P Q : CoFpqcRightTorsor π) : Type v where
  /-- The underlying covariant morphism of cocommutative comonoids. -/
  hom : P.base ⟶ Q.base
  /-- Equivariance with respect to the right `π`-actions. -/
  comm : P.act ≫ hom.hom.hom = (hom.hom.hom ▷ π.carrier) ≫ Q.act

@[ext]
theorem Hom.ext {P Q : CoFpqcRightTorsor π} {f g : Hom P Q}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (CoFpqcRightTorsor π) where
  Hom P Q := Hom P Q
  id P := ⟨𝟙 P.base, by
    change P.act ≫ 𝟙 P.base.X = (𝟙 P.base.X ▷ π.carrier) ≫ P.act
    simp⟩
  comp {P Q R} f g := ⟨f.hom ≫ g.hom, by
    let f' : P.base.X ⟶ Q.base.X := f.hom.hom.hom
    let g' : Q.base.X ⟶ R.base.X := g.hom.hom.hom
    have hf : P.act ≫ f' = (f' ▷ π.carrier) ≫ Q.act := f.comm
    have hg : Q.act ≫ g' = (g' ▷ π.carrier) ≫ R.act := g.comm
    change P.act ≫ (f' ≫ g') = ((f' ≫ g') ▷ π.carrier) ≫ R.act
    rw [comp_whiskerRight, Category.assoc, ← hg, ← Category.assoc, hf, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom (P : CoFpqcRightTorsor π) : (𝟙 P : P ⟶ P).hom = 𝟙 P.base := rfl

@[simp]
theorem comp_hom {P Q R : CoFpqcRightTorsor π} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private theorem trivial_shear_finish {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (H : C) [ComonObj H] :
    (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((ε[H] ▷ H) ≫ (λ_ H).hom)) = 𝟙 (H ⊗ H) := by
  rw [whiskerLeft_comp, ← Category.assoc (α_ H H H).hom, ← associator_naturality_middle]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ComonObj.comul_counit]
  monoidal

private theorem trivial_shear_comp_inv {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (H : C) [HopfObj H] :
    ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ[H])) ≫
      ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (𝒮[H] ▷ H)) ≫ (H ◁ μ[H])) = 𝟙 (H ⊗ H) := by
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  slice_lhs 1 2 =>
    rw [← comp_whiskerRight, ComonObj.comul_assoc_flip, comp_whiskerRight, comp_whiskerRight]
  slice_lhs 5 6 => rw [associator_naturality_right]
  have hassoc : ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (α_ H H (H ⊗ H)).hom =
      (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) := by monoidal
  slice_lhs 3 5 => rw [hassoc]
  slice_lhs 2 3 => rw [associator_naturality_middle]
  simp only [Category.assoc]
  have hmid : (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫ (H ◁ (H ◁ μ[H])) ≫
      (H ◁ (𝒮[H] ▷ H)) ≫ (H ◁ μ[H]) = H ◁ ((ε[H] ▷ H) ≫ (λ_ H).hom) := by
    simp only [← whiskerLeft_comp]; congr 1
    slice_lhs 3 4 => rw [whisker_exchange]
    slice_lhs 2 3 => rw [← associator_naturality_left]
    simp only [Category.assoc]
    rw [← MonObj.mul_assoc, ← Category.assoc (Δ[H] ▷ H),
      ← Category.assoc ((Δ[H] ▷ H) ≫ _), ← comp_whiskerRight, ← comp_whiskerRight,
      Category.assoc Δ[H], HopfObj.antipode_left, comp_whiskerRight, Category.assoc,
      MonObj.one_mul]
  rw [hmid]
  exact trivial_shear_finish H

private theorem trivial_inv_comp_shear {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (H : C) [HopfObj H] :
    ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (𝒮[H] ▷ H)) ≫ (H ◁ μ[H])) ≫
      ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ[H])) = 𝟙 (H ⊗ H) := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc (f := 𝒮[H] ▷ H) (g := μ[H])]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  slice_lhs 1 2 =>
    rw [← comp_whiskerRight, ComonObj.comul_assoc_flip, comp_whiskerRight, comp_whiskerRight]
  slice_lhs 5 6 => rw [associator_naturality_right]
  have hassoc : ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (α_ H H (H ⊗ H)).hom =
      (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) := by monoidal
  slice_lhs 3 5 => rw [hassoc]
  slice_lhs 2 3 => rw [associator_naturality_middle]
  simp only [Category.assoc]
  have hmid : (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫
      (H ◁ (H ◁ ((𝒮[H] ▷ H) ≫ μ[H]))) ≫ (H ◁ μ[H]) = H ◁ ((ε[H] ▷ H) ≫ (λ_ H).hom) := by
    simp only [← whiskerLeft_comp]; congr 1
    rw [whiskerLeft_comp_assoc]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    simp only [Category.assoc]
    rw [← MonObj.mul_assoc, ← Category.assoc (Δ[H] ▷ H),
      ← Category.assoc ((Δ[H] ▷ H) ≫ _), ← comp_whiskerRight, ← comp_whiskerRight,
      Category.assoc Δ[H], HopfObj.antipode_right, comp_whiskerRight, Category.assoc,
      MonObj.one_mul]
  rw [hmid]
  exact trivial_shear_finish H

/-- The trivial co-fpqc right `π`-torsor on `π.toCommComon` with right action `μ[π.carrier]`. -/
@[expose]
def trivial (π : GaloisObject S) : CoFpqcRightTorsor π where
  base := π.toCommComon
  isCoFpqc := π.isCoFpqcCovering_toCommComon
  act := μ[π.carrier]
  instIsComonHomAct := by exact isComonHom_mul π.carrier
  act_one := MonObj.mul_one π.carrier
  act_mul := MonObj.mul_assoc_flip π.carrier
  isIso_shear := by
    let invS : π.carrier ⊗ π.carrier ⟶ π.carrier ⊗ π.carrier :=
      (Δ[π.carrier] ▷ π.carrier) ≫ (α_ π.carrier π.carrier π.carrier).hom ≫
        (π.carrier ◁ (𝒮[π.carrier] ▷ π.carrier)) ≫ (π.carrier ◁ μ[π.carrier])
    exact ⟨⟨invS, trivial_shear_comp_inv π.carrier, trivial_inv_comp_shear π.carrier⟩⟩

@[simp]
theorem trivial_base (π : GaloisObject S) :
    (trivial π).base = π.toCommComon := rfl

@[simp]
theorem trivial_act (π : GaloisObject S) :
    (trivial π).act = μ[π.carrier] := rfl

end CoFpqcRightTorsor

/-- A co-fpqc left torsor under a Galois object `π` is a co-fpqc covering cocommutative comonoid
`base` equipped with a left `π`-action that is a comonoid homomorphism and whose left shear
morphism is an isomorphism. -/
structure CoFpqcLeftTorsor {S : GaloisPrekosmos.{u, v}}
    (π : GaloisObject S) : Type (max u v) where
  /-- The underlying cocommutative comonoid object of the torsor. -/
  base : CommComon S.obj
  /-- The underlying object is a co-fpqc covering. -/
  isCoFpqc : IsCoFpqcCovering base
  /-- The left action `π.carrier ⊗ base.X ⟶ base.X`. -/
  act : π.carrier ⊗ base.X ⟶ base.X
  /-- The action is a comonoid homomorphism. -/
  [instIsComonHomAct : IsComonHom act]
  /-- Unitality of the left action. -/
  one_act : (η[π.carrier] ▷ base.X) ≫ act = (λ_ base.X).hom
  /-- Associativity of the left action. -/
  mul_act : (μ[π.carrier] ▷ base.X) ≫ act =
    (α_ π.carrier π.carrier base.X).hom ≫ (π.carrier ◁ act) ≫ act
  /-- The left shear morphism is an isomorphism. -/
  isIso_shear : IsIso ((π.carrier ◁ Δ[base.X]) ≫ (α_ π.carrier base.X base.X).inv ≫
    (act ▷ base.X))

attribute [instance] CoFpqcLeftTorsor.instIsComonHomAct

namespace CoFpqcLeftTorsor

variable {S : GaloisPrekosmos.{u, v}} {π : GaloisObject S}

/-- The left shear morphism `π ⊗ P ⟶ P ⊗ P` of a co-fpqc left `π`-torsor. -/
@[expose]
def shear (P : CoFpqcLeftTorsor π) : π.carrier ⊗ P.base.X ⟶ P.base.X ⊗ P.base.X :=
  (π.carrier ◁ Δ[P.base.X]) ≫ (α_ π.carrier P.base.X P.base.X).inv ≫ (P.act ▷ P.base.X)

theorem shear_def (P : CoFpqcLeftTorsor π) :
    P.shear = (π.carrier ◁ Δ[P.base.X]) ≫ (α_ π.carrier P.base.X P.base.X).inv ≫
      (P.act ▷ P.base.X) := rfl

instance instIsIsoShear (P : CoFpqcLeftTorsor π) : IsIso P.shear := P.isIso_shear

/-- The division morphism `P ⊗ P ⟶ π` of a co-fpqc left `π`-torsor. -/
@[expose]
noncomputable def div (P : CoFpqcLeftTorsor π) : P.base.X ⊗ P.base.X ⟶ π.carrier :=
  inv P.shear ≫ (π.carrier ◁ ε[P.base.X]) ≫ (ρ_ π.carrier).hom

theorem div_def (P : CoFpqcLeftTorsor π) :
    P.div = inv P.shear ≫ (π.carrier ◁ ε[P.base.X]) ≫ (ρ_ π.carrier).hom := rfl

@[simp]
theorem shear_comp_div (P : CoFpqcLeftTorsor π) :
    P.shear ≫ P.div = (π.carrier ◁ ε[P.base.X]) ≫ (ρ_ π.carrier).hom := by
  simp [div_def]

/-- The underlying internal left `π`-representation of a co-fpqc left `π`-torsor. -/
@[expose]
def toGaloisRep (P : CoFpqcLeftTorsor π) : GaloisRep π where
  carrier := P.base.X
  act := P.act
  one_act := P.one_act
  mul_act := P.mul_act

@[simp]
theorem toGaloisRep_carrier (P : CoFpqcLeftTorsor π) :
    P.toGaloisRep.carrier = P.base.X := rfl

@[simp]
theorem toGaloisRep_act (P : CoFpqcLeftTorsor π) :
    P.toGaloisRep.act = P.act := rfl

/-- A morphism `P ⟶ Q` of co-fpqc left `π`-torsors is a covariant equivariant morphism
`P.base ⟶ Q.base` of cocommutative comonoids. -/
structure Hom (P Q : CoFpqcLeftTorsor π) : Type v where
  /-- The underlying covariant morphism of cocommutative comonoids. -/
  hom : P.base ⟶ Q.base
  /-- Equivariance with respect to the left `π`-actions. -/
  comm : P.act ≫ hom.hom.hom = (π.carrier ◁ hom.hom.hom) ≫ Q.act

@[ext]
theorem Hom.ext {P Q : CoFpqcLeftTorsor π} {f g : Hom P Q}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (CoFpqcLeftTorsor π) where
  Hom P Q := Hom P Q
  id P := ⟨𝟙 P.base, by
    change P.act ≫ 𝟙 P.base.X = (π.carrier ◁ 𝟙 P.base.X) ≫ P.act
    simp⟩
  comp {P Q R} f g := ⟨f.hom ≫ g.hom, by
    let f' : P.base.X ⟶ Q.base.X := f.hom.hom.hom
    let g' : Q.base.X ⟶ R.base.X := g.hom.hom.hom
    have hf : P.act ≫ f' = (π.carrier ◁ f') ≫ Q.act := f.comm
    have hg : Q.act ≫ g' = (π.carrier ◁ g') ≫ R.act := g.comm
    change P.act ≫ (f' ≫ g') = (π.carrier ◁ (f' ≫ g')) ≫ R.act
    rw [whiskerLeft_comp, Category.assoc, ← hg, ← Category.assoc, hf, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom (P : CoFpqcLeftTorsor π) : (𝟙 P : P ⟶ P).hom = 𝟙 P.base := rfl

@[simp]
theorem comp_hom {P Q R : CoFpqcLeftTorsor π} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

end CoFpqcLeftTorsor

/-- Turning a co-fpqc right `π`-torsor into a co-fpqc left `π`-torsor via the antipode and
braiding `P.act ∘ β_{π, P} ∘ (𝒮[π] ▷ P)`. -/
@[expose]
def CoFpqcRightTorsor.toLeftTorsor {S : GaloisPrekosmos.{u, v}}
    {π : GaloisObject S} (P : CoFpqcRightTorsor π) : CoFpqcLeftTorsor π where
  base := P.base
  isCoFpqc := P.isCoFpqc
  act := (𝒮[π.carrier] ▷ P.base.X) ≫ (β_ π.carrier P.base.X).hom ≫ P.act
  instIsComonHomAct := by
    let _ : IsComonHom 𝒮[π.carrier] := π.isComonHom_antipode
    let _ : IsComonHom (𝒮[π.carrier] ▷ P.base.X) := isComonHom_whiskerRight P.base.X 𝒮[π.carrier]
    let _ : IsComonHom (β_ π.carrier P.base.X).hom := isComonHom_braiding π.carrier P.base.X
    infer_instance
  one_act := by
    rw [← Category.assoc, ← comp_whiskerRight, HopfObj.one_antipode,
      BraidedCategory.braiding_naturality_left_assoc, P.act_one]
    simp [braiding_tensorUnit_left]
  mul_act := by
    rw [← Category.assoc, ← comp_whiskerRight, HopfObj.mul_antipode, comp_whiskerRight,
      comp_whiskerRight, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc, P.act_mul]
    have hbraid : ((β_ π.carrier π.carrier).hom ▷ P.base.X) ≫
        (β_ (π.carrier ⊗ π.carrier) P.base.X).hom ≫ (α_ P.base.X π.carrier π.carrier).inv =
        (α_ π.carrier π.carrier P.base.X).hom ≫ (π.carrier ◁ (β_ π.carrier P.base.X).hom) ≫
          (β_ π.carrier (P.base.X ⊗ π.carrier)).hom := by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      simp only [Category.assoc]
    slice_lhs 2 4 => rw [hbraid]
    simp only [Category.assoc]
    rw [← Category.assoc ((𝒮[π.carrier] ⊗ₘ 𝒮[π.carrier]) ▷ _), ← tensorHom_id,
      associator_naturality, Category.assoc]
    congr 1
    rw [tensorHom_id, tensorHom_def', Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    slice_lhs 4 5 => rw [← BraidedCategory.braiding_naturality_right]
    slice_lhs 3 4 => rw [← whisker_exchange]
    simp only [whiskerLeft_comp, Category.assoc]
  isIso_shear := by
    have hshear : (π.carrier ◁ Δ[P.base.X]) ≫ (α_ π.carrier P.base.X P.base.X).inv ≫
        (((𝒮[π.carrier] ▷ P.base.X) ≫ (β_ π.carrier P.base.X).hom ≫ P.act) ▷ P.base.X) =
      (𝒮[π.carrier] ▷ P.base.X) ≫ (β_ π.carrier P.base.X).hom ≫ P.shear ≫
        (β_ P.base.X P.base.X).hom := by
      rw [CoFpqcRightTorsor.shear_def]
      simp only [Category.assoc, comp_whiskerRight]
      rw [← BraidedCategory.braiding_naturality_right_assoc (f := Δ[P.base.X])]
      slice_rhs 5 6 => rw [BraidedCategory.braiding_naturality_right]
      slice_lhs 2 3 => rw [← associator_inv_naturality_left]
      slice_lhs 1 2 => rw [whisker_exchange]
      simp only [Category.assoc]; congr 1
      have hmid : (π.carrier ◁ Δ[P.base.X]) ≫ (α_ π.carrier P.base.X P.base.X).inv ≫
          ((β_ π.carrier P.base.X).hom ▷ P.base.X) =
          (π.carrier ◁ Δ[P.base.X]) ≫ (β_ π.carrier (P.base.X ⊗ P.base.X)).hom ≫
            (α_ P.base.X P.base.X π.carrier).hom ≫
            (β_ P.base.X (P.base.X ⊗ π.carrier)).hom := by
        have hstep : (β_ π.carrier (P.base.X ⊗ P.base.X)).hom ≫
            (α_ P.base.X P.base.X π.carrier).hom ≫
            (β_ P.base.X (P.base.X ⊗ π.carrier)).hom =
            (π.carrier ◁ (β_ P.base.X P.base.X).hom) ≫
              (α_ π.carrier P.base.X P.base.X).inv ≫
              ((β_ π.carrier P.base.X).hom ▷ P.base.X) := by
          have hhex : (α_ P.base.X P.base.X π.carrier).hom ≫
              (β_ P.base.X (P.base.X ⊗ π.carrier)).hom =
              ((β_ P.base.X P.base.X).hom ▷ π.carrier) ≫
                (α_ P.base.X P.base.X π.carrier).hom ≫
                (P.base.X ◁ (β_ P.base.X π.carrier).hom) ≫
                (α_ P.base.X π.carrier P.base.X).inv := by
            rw [← cancel_mono (α_ P.base.X π.carrier P.base.X).hom]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            exact BraidedCategory.hexagon_forward P.base.X P.base.X π.carrier
          rw [hhex, ← BraidedCategory.braiding_naturality_right_assoc,
            BraidedCategory.braiding_tensor_right_hom]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
            SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
            Category.comp_id]
        rw [hstep, ← whiskerLeft_comp_assoc, IsCommComonObj.comul_comm]
      slice_lhs 1 3 => rw [hmid]
      simp only [Category.assoc]
    rw [hshear]
    let _ : IsIso 𝒮[π.carrier] := π.isIso_antipode
    infer_instance

@[simp]
theorem CoFpqcRightTorsor.toLeftTorsor_base {S : GaloisPrekosmos.{u, v}}
    {π : GaloisObject S} (P : CoFpqcRightTorsor π) :
    P.toLeftTorsor.base = P.base := rfl

@[simp]
theorem CoFpqcRightTorsor.toLeftTorsor_act {S : GaloisPrekosmos.{u, v}}
    {π : GaloisObject S} (P : CoFpqcRightTorsor π) :
    P.toLeftTorsor.act =
      (𝒮[π.carrier] ▷ P.base.X) ≫ (β_ π.carrier P.base.X).hom ≫ P.act := rfl

/-- The trivial co-fpqc left `π`-torsor, obtained from the trivial right torsor via the
antipode. -/
@[expose]
def CoFpqcLeftTorsor.trivial {S : GaloisPrekosmos.{u, v}}
    (π : GaloisObject S) : CoFpqcLeftTorsor π :=
  (CoFpqcRightTorsor.trivial π).toLeftTorsor

@[simp]
theorem CoFpqcLeftTorsor.trivial_base {S : GaloisPrekosmos.{u, v}}
    (π : GaloisObject S) :
    (CoFpqcLeftTorsor.trivial π).base = π.toCommComon := rfl

@[simp]
theorem CoFpqcLeftTorsor.trivial_act {S : GaloisPrekosmos.{u, v}}
    (π : GaloisObject S) :
    (CoFpqcLeftTorsor.trivial π).act =
      (𝒮[π.carrier] ▷ π.carrier) ≫ (β_ π.carrier π.carrier).hom ≫ μ[π.carrier] := rfl

/-! ### Positive witness: Galois object from any group in `GaloisPrekosmos.ofType` -/

private theorem preservesColimit_tensorLeft_ofType (X : Type u)
    ⦃A B : GaloisPrekosmos.ofType.{u}.obj⦄ (u v : A ⟶ B) :
    Limits.PreservesColimit (Limits.parallelPair u v)
      (MonoidalCategory.tensorLeft (C := GaloisPrekosmos.ofType.{u}.obj) X) :=
  ((Types.tensorProductAdjunction X).leftAdjoint_preservesColimits.{0, 0}.preservesColimitsOfShape
    (J := Limits.WalkingParallelPair)).preservesColimit

/-- Every group `G : Type u` yields a Galois object in the canonical Galois prekosmos
`GaloisPrekosmos.ofType.{u}` with diagonal comultiplication, constant counit, and antipode given by
group inversion. -/
@[expose]
noncomputable def GaloisObject.ofGroup (G : Type u) [Group G] :
    GaloisObject GaloisPrekosmos.ofType.{u} :=
  let instGrp : GrpObj (G : GaloisPrekosmos.ofType.{u}.obj) :=
    { one := ↾fun _ => (1 : G)
      mul := ↾fun p => p.1 * p.2
      one_mul := by ext ⟨⟨⟩, x⟩; exact one_mul x
      mul_one := by ext ⟨x, ⟨⟩⟩; exact mul_one x
      mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z
      inv := ↾fun x => x⁻¹
      left_inv := by ext x; exact inv_mul_cancel x
      right_inv := by ext x; exact mul_inv_cancel x }
  let instH : HopfObj (G : GaloisPrekosmos.ofType.{u}.obj) :=
    @GrpObj.cartesianHopfObj (Type u) _ _ _ G instGrp
  let instCC : @IsCommComonObj (Type u) _ _ _ G instH.toComonObj :=
    { comul_comm := by
        change CartesianMonoidalCategory.lift (𝟙 G) (𝟙 G) ≫ (β_ G G).hom =
          CartesianMonoidalCategory.lift (𝟙 G) (𝟙 G)
        ext <;> simp }
  { carrier := G
    instHopf := instH
    instCommComon := instCC
    preservesReflexive := fun _ _ u v _ => by exact preservesColimit_tensorLeft_ofType G u v }

@[simp]
theorem GaloisObject.ofGroup_carrier (G : Type u) [Group G] :
    (GaloisObject.ofGroup G).carrier = G := rfl

@[simp]
theorem GaloisObject.ofGroup_one (G : Type u) [Group G] :
    (η[(GaloisObject.ofGroup G).carrier] :
      (𝟙_ (Type u) : Type u) ⟶ G) = ↾fun _ => (1 : G) := rfl

@[simp]
theorem GaloisObject.ofGroup_mul (G : Type u) [Group G] :
    (μ[(GaloisObject.ofGroup G).carrier] : (G × G : Type u) ⟶ G) =
      ↾fun p : G × G => p.1 * p.2 := rfl

@[simp]
theorem GaloisObject.ofGroup_counit (G : Type u) [Group G] :
    (ε[(GaloisObject.ofGroup G).carrier] : G ⟶ (𝟙_ (Type u) : Type u)) =
      CartesianMonoidalCategory.toUnit G := rfl

@[simp]
theorem GaloisObject.ofGroup_comul (G : Type u) [Group G] :
    (Δ[(GaloisObject.ofGroup G).carrier] : G ⟶ (G × G : Type u)) =
      CartesianMonoidalCategory.lift (𝟙 G) (𝟙 G) := rfl

@[simp]
theorem GaloisObject.ofGroup_antipode (G : Type u) [Group G] :
    (𝒮[(GaloisObject.ofGroup G).carrier] : G ⟶ G) = ↾fun x : G => x⁻¹ := rfl

/-- Non-abelian positive witness in `GaloisPrekosmos.ofType.{u}`: the Galois object associated to
`ULift.{u} (Equiv.Perm (Fin 3))` is nontrivial and has non-commutative multiplication. -/
@[expose]
noncomputable def GaloisObject.symThree : GaloisObject GaloisPrekosmos.ofType.{u} :=
  GaloisObject.ofGroup (ULift.{u} (Equiv.Perm (Fin 3)))

theorem GaloisObject.symThree_def :
    GaloisObject.symThree.{u} = GaloisObject.ofGroup (ULift.{u} (Equiv.Perm (Fin 3))) := rfl

@[simp]
theorem GaloisObject.symThree_carrier :
    (GaloisObject.symThree.{u}).carrier = ULift.{u} (Equiv.Perm (Fin 3)) := rfl

theorem GaloisObject.symThree_nonabelian :
    μ[(GaloisObject.symThree.{u}).carrier] ≠
      (β_ (GaloisObject.symThree.{u}).carrier (GaloisObject.symThree.{u}).carrier).hom ≫
        μ[(GaloisObject.symThree.{u}).carrier] := by
  intro h
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h' : (↾fun p : ULift.{u} (Equiv.Perm (Fin 3)) × ULift.{u} (Equiv.Perm (Fin 3)) =>
        p.1 * p.2) =
      (↾fun p : ULift.{u} (Equiv.Perm (Fin 3)) × ULift.{u} (Equiv.Perm (Fin 3)) =>
        p.2 * p.1) := h
  have heq : (ULift.up σ * ULift.up τ : ULift.{u} (Equiv.Perm (Fin 3))) =
      ULift.up τ * ULift.up σ :=
    congrArg (fun k : (ULift.{u} (Equiv.Perm (Fin 3)) × ULift.{u} (Equiv.Perm (Fin 3)) : Type u) ⟶
      ULift.{u} (Equiv.Perm (Fin 3)) => k (ULift.up σ, ULift.up τ)) h'
  have hval : (σ * τ) (0 : Fin 3) = (τ * σ) (0 : Fin 3) :=
    congrArg (fun e : Equiv.Perm (Fin 3) => e 0) (congrArg ULift.down heq)
  exact (by decide : (σ * τ) (0 : Fin 3) ≠ (τ * σ) (0 : Fin 3)) hval

/-! ### Negative sharpness witnesses in `GaloisPrekosmos.ofType` -/

/-- The empty cocommutative comonoid `PEmpty.{u + 1}` in `GaloisPrekosmos.ofType.{u}`. -/
@[expose]
noncomputable def emptyCommComon : CommComon GaloisPrekosmos.ofType.{u}.obj :=
  let instC : ComonObj (PEmpty.{u + 1} : Type u) :=
    ((cartesianComon (Type u)).obj PEmpty.{u + 1}).comon
  let instCC : @IsCommComonObj (Type u) _ _ _ PEmpty.{u + 1} instC :=
    { comul_comm := by
        have _ : ComonObj (PEmpty.{u + 1} : Type u) := instC
        rw [comul_eq_lift]; ext <;> simp }
  @CommComon.mk (Type u) _ _ _ PEmpty.{u + 1} instC instCC

@[simp]
theorem emptyCommComon_X :
    (emptyCommComon.{u}).X = PEmpty.{u + 1} := rfl

/-- Negative sharpness witness: `PEmpty.{u + 1}` is a cocommutative comonoid in
`GaloisPrekosmos.ofType.{u}` that is NOT a co-fpqc covering, because `tensorLeft PEmpty` turns the
non-bijection `ULift Bool ⟶ ULift PUnit` into an isomorphism. -/
theorem not_isCoFpqcCovering_emptyCommComon :
    ¬ IsCoFpqcCovering emptyCommComon.{u} := by
  intro hcov
  have hrefl : (MonoidalCategory.tensorLeft (PEmpty.{u + 1} : Type u)).ReflectsIsomorphisms :=
    hcov.reflectsIsomorphisms
  let f : (ULift.{u} Bool : Type u) ⟶ (ULift.{u} PUnit.{1} : Type u) :=
    ↾fun _ => ULift.up PUnit.unit
  have htf : IsIso ((MonoidalCategory.tensorLeft (PEmpty.{u + 1} : Type u)).map f) := by
    refine ⟨⟨↾fun p => PEmpty.elim p.1, ?_, ?_⟩⟩
    · ext ⟨e, _⟩; exact PEmpty.elim e
    · ext ⟨e, _⟩; exact PEmpty.elim e
  have hf : IsIso f :=
    isIso_of_reflects_iso f (MonoidalCategory.tensorLeft (PEmpty.{u + 1} : Type u))
  have htrue : inv f (f (ULift.up true)) = ULift.up true :=
    congrArg (fun k : (ULift.{u} Bool : Type u) ⟶ ULift.{u} Bool => k (ULift.up true))
      (IsIso.hom_inv_id f)
  have hfalse : inv f (f (ULift.up false)) = ULift.up false :=
    congrArg (fun k : (ULift.{u} Bool : Type u) ⟶ ULift.{u} Bool => k (ULift.up false))
      (IsIso.hom_inv_id f)
  have heq : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    htrue.symm.trans (by exact hfalse)
  cases congrArg ULift.down heq

/-- The cocommutative comonoid `ULift.{u} Bool` in `GaloisPrekosmos.ofType.{u}`. -/
@[expose]
noncomputable def boolCommComon : CommComon GaloisPrekosmos.ofType.{u}.obj :=
  let instC : ComonObj (ULift.{u} Bool : Type u) :=
    ((cartesianComon (Type u)).obj (ULift.{u} Bool)).comon
  let instCC : @IsCommComonObj (Type u) _ _ _ (ULift.{u} Bool) instC :=
    { comul_comm := by
        have _ : ComonObj (ULift.{u} Bool : Type u) := instC
        rw [comul_eq_lift]; ext <;> simp }
  @CommComon.mk (Type u) _ _ _ (ULift.{u} Bool) instC instCC

@[simp]
theorem boolCommComon_X :
    (boolCommComon.{u}).X = ULift.{u} Bool := rfl

private theorem reflectsIsomorphisms_tensorLeft_bool :
    (MonoidalCategory.tensorLeft (C := Type u) (ULift.{u} Bool)).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have _ : IsIso (ULift.{u} Bool ◁ f) := hf
    let s : ∀ Z : Type u, Z ⟶ (ULift.{u} Bool ⊗ Z : Type u) :=
      fun Z => ↾fun z => (ULift.up true, z)
    let r : ∀ Z : Type u, (ULift.{u} Bool ⊗ Z : Type u) ⟶ Z := fun Z => ↾fun p => p.2
    have hsr : ∀ Z : Type u, s Z ≫ r Z = 𝟙 Z := fun Z => by ext z; rfl
    have hnat_s : f ≫ s Y = s X ≫ (ULift.{u} Bool ◁ f) := by ext x <;> rfl
    have hnat_r : (ULift.{u} Bool ◁ f) ≫ r Y = r X ≫ f := by ext ⟨b, x⟩; rfl
    refine ⟨⟨s Y ≫ inv (ULift.{u} Bool ◁ f) ≫ r X, ?_, ?_⟩⟩
    · rw [← Category.assoc, hnat_s, Category.assoc, ← Category.assoc (ULift.{u} Bool ◁ f),
        IsIso.hom_inv_id, Category.id_comp, hsr]
    · rw [Category.assoc, Category.assoc, ← hnat_r, ← Category.assoc (inv _),
        IsIso.inv_hom_id, Category.id_comp, hsr]

/-- `boolCommComon` is a co-fpqc covering in `GaloisPrekosmos.ofType.{u}`. -/
theorem isCoFpqcCovering_boolCommComon : IsCoFpqcCovering boolCommComon.{u} :=
  ⟨reflectsIsomorphisms_tensorLeft_bool,
   fun _ _ u v _ => preservesColimit_tensorLeft_ofType (ULift.{u} Bool) u v⟩

attribute [local instance] ComonObj.instTensorUnit in
/-- Negative sharpness witness: the trivial right action of `GaloisObject.trivial ofType.{u}` on
the co-fpqc covering `boolCommComon.{u}` satisfies the comonoid-homomorphism, unit, and
associativity axioms, yet its shear morphism is not an isomorphism. -/
theorem not_isIso_shear_boolCommComon :
    let π := GaloisObject.trivial GaloisPrekosmos.ofType.{u}
    let B := boolCommComon.{u}
    let act : B.X ⊗ π.carrier ⟶ B.X := (ρ_ B.X).hom
    IsComonHom act ∧
      (B.X ◁ η[π.carrier]) ≫ act = (ρ_ B.X).hom ∧
      (B.X ◁ μ[π.carrier]) ≫ act =
        (α_ B.X π.carrier π.carrier).inv ≫ (act ▷ π.carrier) ≫ act ∧
      ¬ IsIso ((Δ[B.X] ▷ π.carrier) ≫ (α_ B.X B.X π.carrier).hom ≫ (B.X ◁ act)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · let _ : ComonObj (ULift.{u} Bool : Type u) := boolCommComon.comon
      change (ρ_ (ULift.{u} Bool)).hom ≫ ε[ULift.{u} Bool] = ε[ULift.{u} Bool ⊗ 𝟙_ (Type u)]
      rw [counit_eq_toUnit, counit_eq_toUnit]
      exact CartesianMonoidalCategory.toUnit_unique _ _
    · let _ : ComonObj (ULift.{u} Bool : Type u) := boolCommComon.comon
      change (ρ_ (ULift.{u} Bool)).hom ≫ Δ[ULift.{u} Bool] =
        Δ[ULift.{u} Bool ⊗ 𝟙_ (Type u)] ≫ ((ρ_ (ULift.{u} Bool)).hom ⊗ₘ (ρ_ (ULift.{u} Bool)).hom)
      rw [comul_eq_lift, comul_eq_lift]
      ext ⟨b, ⟨⟩⟩ <;> rfl
  · change (ULift.{u} Bool ◁ 𝟙 (𝟙_ (Type u))) ≫ (ρ_ (ULift.{u} Bool)).hom =
      (ρ_ (ULift.{u} Bool)).hom
    simp
  · change (ULift.{u} Bool ◁ (λ_ (𝟙_ (Type u))).hom) ≫ (ρ_ (ULift.{u} Bool)).hom =
      (α_ (ULift.{u} Bool) (𝟙_ (Type u)) (𝟙_ (Type u))).inv ≫
        ((ρ_ (ULift.{u} Bool)).hom ▷ 𝟙_ (Type u)) ≫ (ρ_ (ULift.{u} Bool)).hom
    monoidal
  · intro hIso
    let sh : (ULift.{u} Bool ⊗ 𝟙_ (Type u) : Type u) ⟶
        (ULift.{u} Bool ⊗ ULift.{u} Bool : Type u) :=
      ↾fun p => (p.1, p.1)
    have hsh_eq : sh =
        (Δ[boolCommComon.{u}.X] ▷ (GaloisObject.trivial GaloisPrekosmos.ofType.{u}).carrier) ≫
        (α_ boolCommComon.{u}.X boolCommComon.{u}.X
          (GaloisObject.trivial GaloisPrekosmos.ofType.{u}).carrier).hom ≫
        (boolCommComon.{u}.X ◁ (ρ_ boolCommComon.{u}.X).hom) := by
      ext ⟨b, ⟨⟩⟩ <;> rfl
    have _ : IsIso sh := hsh_eq ▸ hIso
    have hinv : inv sh ≫ sh = 𝟙 (ULift.{u} Bool ⊗ ULift.{u} Bool : Type u) := IsIso.inv_hom_id sh
    let pair : ULift.{u} Bool ⊗ ULift.{u} Bool := (ULift.up true, ULift.up false)
    have heval : sh (inv sh pair) = pair :=
      congrArg (fun k : (ULift.{u} Bool ⊗ ULift.{u} Bool : Type u) ⟶
        (ULift.{u} Bool ⊗ ULift.{u} Bool : Type u) => k pair) hinv
    have h1 : (sh (inv sh pair)).1 = ULift.up true :=
      congrArg (fun p : ULift.{u} Bool × ULift.{u} Bool => p.1) heval
    have h2 : (sh (inv sh pair)).2 = ULift.up false :=
      congrArg (fun p : ULift.{u} Bool × ULift.{u} Bool => p.2) heval
    cases congrArg ULift.down (h1.symm.trans h2)

end CategoryTheory
