module

public import PaperLib.CategoryTheory.Monoidal.Prekosmos.Grothendieck
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Grothendieck Objects, Comodules, and Fpqc Torsors

This module develops internal affine schemes, fpqc coverings, Grothendieck objects (commutative
Hopf monoids whose right tensor functor preserves coreflexive equalizers), their morphisms and
2-isomorphisms, right comodules (representations), and fpqc left and right torsors inside a
Grothendieck prekosmos.

All definitions are universe-polymorphic and proved under standard Lean axioms.

## Main Definitions

* `CategoryTheory.AffineScheme` and `CategoryTheory.AffineScheme.spec`: the opposite category of
  commutative monoid objects in a symmetric monoidal category.
* `CategoryTheory.IsFpqcCovering`: a commutative monoid object whose right tensor functor reflects
  isomorphisms and preserves coreflexive equalizers.
* `CategoryTheory.GrothendieckObject`: a commutative Hopf monoid in a Grothendieck prekosmos whose
  right tensor functor preserves coreflexive equalizers, together with contravariant morphisms
  `GrothendieckObject.Hom` and conjugating 2-isomorphisms `GrothendieckObject.TwoIso`.
* `CategoryTheory.RightComodule` and `CategoryTheory.GrothendieckRep`: internal right comodules
  over a comonoid, their category, forgetful and trivial-comodule functors, and monoidal tensor
  product and braiding over a commutative bimonoid.
* `CategoryTheory.FpqcLeftTorsor` and `CategoryTheory.FpqcRightTorsor`: fpqc left and right
  torsors under a Grothendieck object, their shear and division morphisms, trivial torsors,
  and the antipode-induced left-to-right torsor correspondence `FpqcLeftTorsor.toRightTorsor`.
-/

public section

universe u v

namespace CategoryTheory

open MonoidalCategory
open scoped MonObj ComonObj HopfObj

/-! ### Internal monoid-homomorphism and convolution helpers -/

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem isMonHom_comul [BraidedCategory C] (H : C) [BimonObj H] : IsMonHom Δ[H] where
  one_hom := BimonObj.one_comul H
  mul_hom := BimonObj.mul_comul H

private theorem isMonHom_antipode_aux [BraidedCategory C] (H : C) [HopfObj H] [IsCommMonObj H] :
    IsMonHom 𝒮[H] where
  one_hom := HopfObj.one_antipode H
  mul_hom := by rw [HopfObj.mul_antipode, IsCommMonObj.mul_comm]

private theorem isMonHom_comp {X Y Z : C} [MonObj X] [MonObj Y] [MonObj Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsMonHom f] [IsMonHom g] : IsMonHom (f ≫ g) where
  one_hom := by rw [← Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
  mul_hom := by
    rw [← Category.assoc, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

private theorem isMonHom_leftUnitor_inv [BraidedCategory C] (X : C) [MonObj X] :
    IsMonHom (λ_ X).inv where
  one_hom := by
    rw [← cancel_mono (λ_ X).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono (λ_ X).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.tensorHom_id, id_whiskerRight, Category.id_comp]

private theorem tensorHom_comp3_left {A B D E F G : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : F ⟶ G) :
    ((f ≫ g ≫ h) ⊗ₘ k) = (f ▷ F) ≫ (g ⊗ₘ k) ≫ (h ▷ G) := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

private theorem tensorHom_comp3_right {A B D E F G : C}
    (k : F ⟶ G) (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) :
    (k ⊗ₘ (f ≫ g ≫ h)) = (F ◁ f) ≫ (k ⊗ₘ g) ≫ (G ◁ h) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

private theorem conv_assoc_ll {H X : C} [ComonObj H] (a b : H ⟶ 𝟙_ C) (c : H ⟶ X) :
    Δ[H] ≫ ((Δ[H] ≫ (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ c) ≫ (λ_ X).hom =
      Δ[H] ≫ (a ⊗ₘ (Δ[H] ≫ (b ⊗ₘ c) ≫ (λ_ X).hom)) ≫ (λ_ X).hom := by
  rw [tensorHom_comp3_left, tensorHom_comp3_right]
  have hcoh : ((λ_ (𝟙_ C)).hom ▷ X) ≫ (λ_ X).hom =
      (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ (𝟙_ C ◁ (λ_ X).hom) ≫ (λ_ X).hom := by monoidal_coherence
  rw [Category.assoc, Category.assoc, hcoh]
  slice_lhs 3 4 => rw [associator_naturality]
  slice_lhs 1 3 => rw [← ComonObj.comul_assoc]
  simp only [Category.assoc]

private theorem conv_assoc_lr {H X : C} [ComonObj H]
    (a : H ⟶ 𝟙_ C) (b : H ⟶ X) (c : H ⟶ 𝟙_ C) :
    Δ[H] ≫ (a ⊗ₘ (Δ[H] ≫ (b ⊗ₘ c) ≫ (ρ_ X).hom)) ≫ (λ_ X).hom =
      Δ[H] ≫ ((Δ[H] ≫ (a ⊗ₘ b) ≫ (λ_ X).hom) ⊗ₘ c) ≫ (ρ_ X).hom := by
  rw [tensorHom_comp3_right, tensorHom_comp3_left]
  have hcoh : (𝟙_ C ◁ (ρ_ X).hom) ≫ (λ_ X).hom =
      (α_ (𝟙_ C) X (𝟙_ C)).inv ≫ ((λ_ X).hom ▷ 𝟙_ C) ≫ (ρ_ X).hom := by monoidal_coherence
  rw [Category.assoc, Category.assoc, hcoh]
  slice_lhs 3 4 => rw [associator_inv_naturality]
  slice_lhs 1 3 => rw [← ComonObj.comul_assoc_flip]
  simp only [Category.assoc]

private theorem conv_assoc_rr {H X : C} [ComonObj H] (a : H ⟶ X) (b c : H ⟶ 𝟙_ C) :
    Δ[H] ≫ ((Δ[H] ≫ (a ⊗ₘ b) ≫ (ρ_ X).hom) ⊗ₘ c) ≫ (ρ_ X).hom =
      Δ[H] ≫ (a ⊗ₘ (Δ[H] ≫ (b ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ X).hom := by
  rw [tensorHom_comp3_left, tensorHom_comp3_right]
  have hcoh : ((ρ_ X).hom ▷ 𝟙_ C) ≫ (ρ_ X).hom =
      (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (X ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ X).hom := by monoidal_coherence
  rw [Category.assoc, Category.assoc, hcoh]
  slice_lhs 3 4 => rw [associator_naturality]
  slice_lhs 1 3 => rw [← ComonObj.comul_assoc]
  simp only [Category.assoc]

private theorem conv_right_inv_aux [BraidedCategory C] {H : C} [HopfObj H]
    (θ : H ⟶ 𝟙_ C) [IsMonHom θ] :
    Δ[H] ≫ (θ ⊗ₘ (𝒮[H] ≫ θ)) ≫ (λ_ (𝟙_ C)).hom = ε[H] := by
  have hfac : (θ ⊗ₘ (𝒮[H] ≫ θ)) = (H ◁ 𝒮[H]) ≫ (θ ⊗ₘ θ) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp]
  have hmul : (θ ⊗ₘ θ) ≫ (λ_ (𝟙_ C)).hom = μ[H] ≫ θ := by simp [MonObj.mul]
  rw [hfac, Category.assoc, hmul, HopfObj.antipode_right_assoc]
  simp [MonObj.one]

private theorem conv_left_inv_aux [BraidedCategory C] {H : C} [HopfObj H]
    (θ : H ⟶ 𝟙_ C) [IsMonHom θ] :
    Δ[H] ≫ ((𝒮[H] ≫ θ) ⊗ₘ θ) ≫ (λ_ (𝟙_ C)).hom = ε[H] := by
  have hfac : ((𝒮[H] ≫ θ) ⊗ₘ θ) = (𝒮[H] ▷ H) ≫ (θ ⊗ₘ θ) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp]
  have hmul : (θ ⊗ₘ θ) ≫ (λ_ (𝟙_ C)).hom = μ[H] ≫ θ := by simp [MonObj.mul]
  rw [hfac, Category.assoc, hmul, HopfObj.antipode_left_assoc]
  simp [MonObj.one]

private theorem tensorμ_braid_symm [SymmetricCategory C] (M H N : C) :
    tensorμ M H N H ≫ ((β_ M N).hom ⊗ₘ (β_ H H).hom) =
      (β_ (M ⊗ H) (N ⊗ H)).hom ≫ tensorμ N H M H := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding H M,
    SymmetricCategory.braiding_swap_eq_inv_braiding N M, tensorHom_def]

end Helpers

/-! ### Affine schemes and fpqc coverings -/

/-- The category of affine schemes internal to a symmetric monoidal category `C`, defined as
the opposite of the category of commutative monoid objects in `C`. -/
abbrev AffineScheme (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] := (CommMon C)ᵒᵖ

/-- The spectrum functor on objects, viewing a commutative monoid object `b` as an internal
affine scheme. -/
abbrev AffineScheme.spec {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (b : CommMon C) : AffineScheme C :=
  Opposite.op b

theorem AffineScheme.spec_def {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (b : CommMon C) : AffineScheme.spec b = Opposite.op b := rfl

@[simp]
theorem AffineScheme.unop_spec {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (b : CommMon C) : (AffineScheme.spec b).unop = b := rfl

/-- A commutative monoid object `b` in a Grothendieck prekosmos `K` is an fpqc covering if
tensoring on the right with `b.X` reflects isomorphisms and preserves all coreflexive
equalizers. -/
@[expose]
def IsFpqcCovering {K : GrothendieckPrekosmos.{u, v}} (b : CommMon K.obj) : Prop :=
  (MonoidalCategory.tensorRight b.X).ReflectsIsomorphisms ∧
    ∀ ⦃A B : K.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
      Limits.PreservesLimit (Limits.parallelPair u v) (MonoidalCategory.tensorRight b.X)

theorem isFpqcCovering_def {K : GrothendieckPrekosmos.{u, v}} (b : CommMon K.obj) :
    IsFpqcCovering b =
      ((MonoidalCategory.tensorRight b.X).ReflectsIsomorphisms ∧
        ∀ ⦃A B : K.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
          Limits.PreservesLimit (Limits.parallelPair u v)
            (MonoidalCategory.tensorRight b.X)) := rfl

theorem isFpqcCovering_iff {K : GrothendieckPrekosmos.{u, v}} (b : CommMon K.obj) :
    IsFpqcCovering b ↔
      (MonoidalCategory.tensorRight b.X).ReflectsIsomorphisms ∧
        ∀ ⦃A B : K.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
          Limits.PreservesLimit (Limits.parallelPair u v)
            (MonoidalCategory.tensorRight b.X) := Iff.rfl

theorem IsFpqcCovering.reflectsIsomorphisms {K : GrothendieckPrekosmos.{u, v}}
    {b : CommMon K.obj} (hb : IsFpqcCovering b) :
    (MonoidalCategory.tensorRight b.X).ReflectsIsomorphisms := hb.1

theorem IsFpqcCovering.preservesCoreflexive {K : GrothendieckPrekosmos.{u, v}}
    {b : CommMon K.obj} (hb : IsFpqcCovering b) ⦃A B : K.obj⦄ (u v : A ⟶ B)
    [IsCoreflexivePair u v] :
    Limits.PreservesLimit (Limits.parallelPair u v) (MonoidalCategory.tensorRight b.X) :=
  hb.2 u v

/-- The trivial commutative monoid object `𝟙_ K.obj` is an fpqc covering. -/
theorem isFpqcCovering_trivial (K : GrothendieckPrekosmos.{u, v}) :
    IsFpqcCovering (CommMon.trivial K.obj) := by
  let e : MonoidalCategory.tensorRight (𝟙_ K.obj) ≅ 𝟭 K.obj :=
    NatIso.ofComponents (fun X => ρ_ X) (fun f => by simp)
  refine ⟨⟨fun {X Y} f hf => ?_⟩, fun A B u v _ => Limits.preservesLimit_of_natIso _ e.symm⟩
  have : IsIso ((MonoidalCategory.tensorRight (𝟙_ K.obj)).map f) := hf
  have h : f = e.inv.app X ≫ (MonoidalCategory.tensorRight (𝟙_ K.obj)).map f ≫ e.hom.app Y := by
    simp [e]
  rw [h]; infer_instance

/-! ### Grothendieck objects -/

/-- A Grothendieck object in a Grothendieck prekosmos `K` is a commutative Hopf monoid in `K`
whose right tensor functor preserves all coreflexive equalizers. -/
structure GrothendieckObject (K : GrothendieckPrekosmos.{u, v}) : Type (max u v) where
  /-- The underlying object in `K`. -/
  carrier : K.obj
  /-- The Hopf monoid structure on `carrier`. -/
  [instHopf : HopfObj carrier]
  /-- Commutativity of the monoid multiplication on `carrier`. -/
  [instComm : IsCommMonObj carrier]
  /-- Tensoring on the right with `carrier` preserves coreflexive equalizers. -/
  preservesCoreflexive : ∀ ⦃A B : K.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
    Limits.PreservesLimit (Limits.parallelPair u v) (MonoidalCategory.tensorRight carrier)

attribute [instance] GrothendieckObject.instHopf GrothendieckObject.instComm

namespace GrothendieckObject

variable {K : GrothendieckPrekosmos.{u, v}}

/-- The underlying commutative monoid object of a Grothendieck object. -/
@[expose]
def toCommMon (π : GrothendieckObject K) : CommMon K.obj := CommMon.mk π.carrier

theorem toCommMon_def (π : GrothendieckObject K) : π.toCommMon = CommMon.mk π.carrier := rfl

@[simp]
theorem toCommMon_X (π : GrothendieckObject K) : π.toCommMon.X = π.carrier := rfl

/-- The antipode of a Grothendieck object is an involution. -/
@[simp]
theorem antipode_antipode (π : GrothendieckObject K) :
    𝒮[π.carrier] ≫ 𝒮[π.carrier] = 𝟙 π.carrier :=
  HopfObj.antipode_antipode π.carrier (IsCommMonObj.mul_comm π.carrier)

/-- The antipode of a Grothendieck object is an isomorphism. -/
theorem isIso_antipode (π : GrothendieckObject K) : IsIso 𝒮[π.carrier] :=
  ⟨⟨𝒮[π.carrier], π.antipode_antipode, π.antipode_antipode⟩⟩

/-- The antipode of a Grothendieck object is a monoid homomorphism. -/
theorem isMonHom_antipode (π : GrothendieckObject K) : IsMonHom 𝒮[π.carrier] :=
  isMonHom_antipode_aux π.carrier

/-- Tensoring on the right with a Grothendieck object reflects isomorphisms, because `𝟙_ K.obj`
is a retract of `π.carrier` via the unit and counit. -/
theorem reflectsIsomorphisms_tensorRight (π : GrothendieckObject K) :
    (MonoidalCategory.tensorRight π.carrier).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso (f ▷ π.carrier) := hf
    let s : ∀ Z : K.obj, Z ⟶ Z ⊗ π.carrier := fun Z => (ρ_ Z).inv ≫ (Z ◁ η[π.carrier])
    let r : ∀ Z : K.obj, Z ⊗ π.carrier ⟶ Z := fun Z => (Z ◁ ε[π.carrier]) ≫ (ρ_ Z).hom
    have hsr : ∀ Z : K.obj, s Z ≫ r Z = 𝟙 Z := fun Z => by
      dsimp [s, r]
      rw [Category.assoc, ← Category.assoc (Z ◁ η[π.carrier]), ← whiskerLeft_comp,
        BimonObj.one_counit, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    have hnat_s : f ≫ s Y = s X ≫ (f ▷ π.carrier) := by
      dsimp [s]
      rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← whisker_exchange,
        ← Category.assoc]
    have hnat_r : (f ▷ π.carrier) ≫ r Y = r X ≫ f := by
      dsimp [r]
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, rightUnitor_naturality,
        ← Category.assoc]
    refine ⟨⟨s Y ≫ inv (f ▷ π.carrier) ≫ r X, ?_, ?_⟩⟩
    · rw [← Category.assoc, hnat_s, Category.assoc, ← Category.assoc (f ▷ π.carrier),
        IsIso.hom_inv_id, Category.id_comp, hsr]
    · simp only [Category.assoc]; rw [← hnat_r, IsIso.inv_hom_id_assoc, hsr]

/-- Every Grothendieck object defines an fpqc covering. -/
theorem isFpqcCovering_toCommMon (π : GrothendieckObject K) : IsFpqcCovering π.toCommMon :=
  ⟨π.reflectsIsomorphisms_tensorRight, π.preservesCoreflexive⟩

/-- The trivial Grothendieck object on the monoidal unit `𝟙_ K.obj`. -/
@[expose]
def trivial (K : GrothendieckPrekosmos.{u, v}) : GrothendieckObject K where
  carrier := 𝟙_ K.obj
  instHopf :=
    { toMonObj := inferInstance
      toComonObj := ComonObj.instTensorUnit K.obj
      mul_comul := by
        change (λ_ (𝟙_ K.obj)).hom ≫ (λ_ (𝟙_ K.obj)).inv =
          ((λ_ (𝟙_ K.obj)).inv ⊗ₘ (λ_ (𝟙_ K.obj)).inv) ≫
            tensorμ (𝟙_ K.obj) (𝟙_ K.obj) (𝟙_ K.obj) (𝟙_ K.obj) ≫
            ((λ_ (𝟙_ K.obj)).hom ⊗ₘ (λ_ (𝟙_ K.obj)).hom)
        rw [Iso.hom_inv_id]
        have hμ : tensorμ (𝟙_ K.obj) (𝟙_ K.obj) (𝟙_ K.obj) (𝟙_ K.obj) ≫
            ((λ_ (𝟙_ K.obj)).hom ⊗ₘ (λ_ (𝟙_ K.obj)).hom) =
            ((λ_ (𝟙_ K.obj)).hom ⊗ₘ (λ_ (𝟙_ K.obj)).hom) := by
          simp only [tensorμ, braiding_tensorUnit_left, Category.assoc]; monoidal_coherence
        rw [hμ, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
          MonoidalCategory.tensorHom_id, id_whiskerRight]
      one_comul := by
        change 𝟙 (𝟙_ K.obj) ≫ (λ_ (𝟙_ K.obj)).inv =
          (λ_ (𝟙_ K.obj)).inv ≫ (𝟙 (𝟙_ K.obj) ⊗ₘ 𝟙 (𝟙_ K.obj)); simp
      mul_counit := by
        change (λ_ (𝟙_ K.obj)).hom ≫ 𝟙 (𝟙_ K.obj) =
          (𝟙 (𝟙_ K.obj) ⊗ₘ 𝟙 (𝟙_ K.obj)) ≫ (λ_ (𝟙_ K.obj)).hom; simp
      one_counit := by change 𝟙 (𝟙_ K.obj) ≫ 𝟙 (𝟙_ K.obj) = 𝟙 (𝟙_ K.obj); simp
      antipode := 𝟙 (𝟙_ K.obj)
      antipode_left := by
        change (λ_ (𝟙_ K.obj)).inv ≫ (𝟙 (𝟙_ K.obj) ▷ 𝟙_ K.obj) ≫ (λ_ (𝟙_ K.obj)).hom =
          𝟙 (𝟙_ K.obj) ≫ 𝟙 (𝟙_ K.obj); simp
      antipode_right := by
        change (λ_ (𝟙_ K.obj)).inv ≫ (𝟙_ K.obj ◁ 𝟙 (𝟙_ K.obj)) ≫ (λ_ (𝟙_ K.obj)).hom =
          𝟙 (𝟙_ K.obj) ≫ 𝟙 (𝟙_ K.obj); simp }
  instComm := inferInstance
  preservesCoreflexive := (isFpqcCovering_trivial K).preservesCoreflexive

@[simp]
theorem trivial_carrier (K : GrothendieckPrekosmos.{u, v}) :
    (trivial K).carrier = 𝟙_ K.obj := rfl

@[simp]
theorem trivial_antipode (K : GrothendieckPrekosmos.{u, v}) :
    𝒮[(trivial K).carrier] = 𝟙 (𝟙_ K.obj) := rfl

/-- A morphism of Grothendieck objects `π' ⟶ π` is a bimonoid morphism `π.carrier ⟶ π'.carrier`
in the opposite direction, matching morphisms of affine group schemes `Spec(π') → Spec(π)`. -/
structure Hom (π' π : GrothendieckObject K) : Type v where
  /-- The underlying contravariant bimonoid morphism. -/
  hom : π.carrier ⟶ π'.carrier
  /-- Preservation of both the monoid and comonoid structures. -/
  [instIsBimonHom : IsBimonHom hom]

attribute [instance] Hom.instIsBimonHom

@[ext]
theorem Hom.ext {π' π : GrothendieckObject K} {f g : Hom π' π} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (GrothendieckObject K) where
  Hom π' π := Hom π' π
  id π := { hom := 𝟙 π.carrier, instIsBimonHom := {} }
  comp f g :=
    { hom := g.hom ≫ f.hom
      instIsBimonHom :=
        { one_hom := by rw [← Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom]
          mul_hom := by
            rw [← Category.assoc, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
              ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom] } }
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

@[simp]
theorem id_hom (π : GrothendieckObject K) : (𝟙 π : π ⟶ π).hom = 𝟙 π.carrier := rfl

@[simp]
theorem comp_hom {π'' π' π : GrothendieckObject K} (f : π'' ⟶ π') (g : π' ⟶ π) :
    (f ≫ g).hom = g.hom ≫ f.hom := rfl

/-- Morphisms of Grothendieck objects intertwine antipodes. -/
theorem Hom.hom_antipode {π' π : GrothendieckObject K} (f : π' ⟶ π) :
    f.hom ≫ 𝒮[π'.carrier] = 𝒮[π.carrier] ≫ f.hom :=
  HopfObj.hom_antipode f.hom

/-- A 2-isomorphism `f ⇒ g` between morphisms `f, g : π' ⟶ π` of Grothendieck objects is a
monoid homomorphism `θ : π.carrier ⟶ 𝟙_ K.obj` conjugating `f` into `g`. -/
structure TwoIso {π' π : GrothendieckObject K} (f g : π' ⟶ π) : Type v where
  /-- The conjugating point `π.carrier ⟶ 𝟙_ K.obj`. -/
  hom : π.carrier ⟶ 𝟙_ K.obj
  /-- Preservation of the monoid structure. -/
  [instIsMonHom : IsMonHom hom]
  /-- The conjugation identity `θ * f = g * θ`. -/
  conj_eq : Δ[π.carrier] ≫ (hom ⊗ₘ f.hom) ≫ (λ_ π'.carrier).hom =
    Δ[π.carrier] ≫ (g.hom ⊗ₘ hom) ≫ (ρ_ π'.carrier).hom

attribute [instance] TwoIso.instIsMonHom

namespace TwoIso

variable {π' π : GrothendieckObject K}

@[ext]
theorem ext {f g : π' ⟶ π} {θ₁ θ₂ : TwoIso f g} (h : θ₁.hom = θ₂.hom) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr

/-- The identity 2-isomorphism, given by the counit `ε[π.carrier]`. -/
@[expose]
def id (f : π' ⟶ π) : TwoIso f f where
  hom := ε[π.carrier]
  instIsMonHom := { one_hom := BimonObj.one_counit _, mul_hom := BimonObj.mul_counit _ }
  conj_eq := by
    rw [← Category.assoc, ComonObj.counit_comul_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ComonObj.comul_counit_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem id_hom (f : π' ⟶ π) : (TwoIso.id f).hom = ε[π.carrier] := rfl

/-- Vertical composition of 2-isomorphisms via the convolution product. -/
@[expose]
def comp {f g h : π' ⟶ π} (θ₁ : TwoIso f g) (θ₂ : TwoIso g h) : TwoIso f h where
  hom := Δ[π.carrier] ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ (λ_ (𝟙_ K.obj)).hom
  instIsMonHom := by
    let _ : IsMonHom Δ[π.carrier] := isMonHom_comul π.carrier
    exact isMonHom_comp Δ[π.carrier] ((θ₂.hom ⊗ₘ θ₁.hom) ≫ (λ_ (𝟙_ K.obj)).hom)
  conj_eq := by
    calc Δ[π.carrier] ≫
            ((Δ[π.carrier] ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ (λ_ (𝟙_ K.obj)).hom) ⊗ₘ f.hom) ≫
            (λ_ π'.carrier).hom
        = Δ[π.carrier] ≫
            (θ₂.hom ⊗ₘ (Δ[π.carrier] ≫ (θ₁.hom ⊗ₘ f.hom) ≫ (λ_ π'.carrier).hom)) ≫
            (λ_ π'.carrier).hom := conv_assoc_ll θ₂.hom θ₁.hom f.hom
      _ = Δ[π.carrier] ≫
            (θ₂.hom ⊗ₘ (Δ[π.carrier] ≫ (g.hom ⊗ₘ θ₁.hom) ≫ (ρ_ π'.carrier).hom)) ≫
            (λ_ π'.carrier).hom := by rw [θ₁.conj_eq]
      _ = Δ[π.carrier] ≫
            ((Δ[π.carrier] ≫ (θ₂.hom ⊗ₘ g.hom) ≫ (λ_ π'.carrier).hom) ⊗ₘ θ₁.hom) ≫
            (ρ_ π'.carrier).hom := conv_assoc_lr θ₂.hom g.hom θ₁.hom
      _ = Δ[π.carrier] ≫
            ((Δ[π.carrier] ≫ (h.hom ⊗ₘ θ₂.hom) ≫ (ρ_ π'.carrier).hom) ⊗ₘ θ₁.hom) ≫
            (ρ_ π'.carrier).hom := by rw [θ₂.conj_eq]
      _ = Δ[π.carrier] ≫
            (h.hom ⊗ₘ (Δ[π.carrier] ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ (λ_ (𝟙_ K.obj)).hom)) ≫
            (ρ_ π'.carrier).hom := conv_assoc_rr h.hom θ₂.hom θ₁.hom

@[simp]
theorem comp_hom {f g h : π' ⟶ π} (θ₁ : TwoIso f g) (θ₂ : TwoIso g h) :
    (θ₁.comp θ₂).hom = Δ[π.carrier] ≫ (θ₂.hom ⊗ₘ θ₁.hom) ≫ (λ_ (𝟙_ K.obj)).hom := rfl

/-- The inverse of a 2-isomorphism, given by precomposing with the antipode `𝒮[π.carrier]`. -/
@[expose]
def symm {f g : π' ⟶ π} (θ : TwoIso f g) : TwoIso g f where
  hom := 𝒮[π.carrier] ≫ θ.hom
  instIsMonHom := by
    let _ : IsMonHom 𝒮[π.carrier] := π.isMonHom_antipode
    exact isMonHom_comp 𝒮[π.carrier] θ.hom
  conj_eq := by
    let sθ : π.carrier ⟶ 𝟙_ K.obj := 𝒮[π.carrier] ≫ θ.hom
    have hL : ∀ k : π.carrier ⟶ π'.carrier,
        Δ[π.carrier] ≫ (ε[π.carrier] ⊗ₘ k) ≫ (λ_ π'.carrier).hom = k := fun k => by
      rw [← Category.assoc, ComonObj.counit_comul_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hR : ∀ k : π.carrier ⟶ π'.carrier,
        Δ[π.carrier] ≫ (k ⊗ₘ ε[π.carrier]) ≫ (ρ_ π'.carrier).hom = k := fun k => by
      rw [← Category.assoc, ComonObj.comul_counit_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    calc Δ[π.carrier] ≫ (sθ ⊗ₘ g.hom) ≫ (λ_ π'.carrier).hom
        = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ g.hom) ≫ (λ_ π'.carrier).hom) ⊗ₘ
            ε[π.carrier]) ≫ (ρ_ π'.carrier).hom := (hR _).symm
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ g.hom) ≫ (λ_ π'.carrier).hom) ⊗ₘ
            (Δ[π.carrier] ≫ (θ.hom ⊗ₘ sθ) ≫ (λ_ (𝟙_ K.obj)).hom)) ≫
            (ρ_ π'.carrier).hom := by rw [conv_right_inv_aux θ.hom]
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ g.hom) ≫
            (λ_ π'.carrier).hom) ⊗ₘ θ.hom) ≫ (ρ_ π'.carrier).hom) ⊗ₘ sθ) ≫
            (ρ_ π'.carrier).hom := (conv_assoc_rr _ θ.hom sθ).symm
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ (Δ[π.carrier] ≫ (g.hom ⊗ₘ θ.hom) ≫
            (ρ_ π'.carrier).hom)) ≫ (λ_ π'.carrier).hom) ⊗ₘ sθ) ≫
            (ρ_ π'.carrier).hom := by rw [← conv_assoc_lr sθ g.hom θ.hom]
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ (Δ[π.carrier] ≫ (θ.hom ⊗ₘ f.hom) ≫
            (λ_ π'.carrier).hom)) ≫ (λ_ π'.carrier).hom) ⊗ₘ sθ) ≫
            (ρ_ π'.carrier).hom := by rw [← θ.conj_eq]
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (sθ ⊗ₘ θ.hom) ≫
            (λ_ (𝟙_ K.obj)).hom) ⊗ₘ f.hom) ≫ (λ_ π'.carrier).hom) ⊗ₘ sθ) ≫
            (ρ_ π'.carrier).hom := by rw [← conv_assoc_ll sθ θ.hom f.hom]
      _ = Δ[π.carrier] ≫ ((Δ[π.carrier] ≫ (ε[π.carrier] ⊗ₘ f.hom) ≫
            (λ_ π'.carrier).hom) ⊗ₘ sθ) ≫ (ρ_ π'.carrier).hom := by
              rw [conv_left_inv_aux θ.hom]
      _ = Δ[π.carrier] ≫ (f.hom ⊗ₘ sθ) ≫ (ρ_ π'.carrier).hom := by rw [hL]

@[simp]
theorem symm_hom {f g : π' ⟶ π} (θ : TwoIso f g) : θ.symm.hom = 𝒮[π.carrier] ≫ θ.hom := rfl

@[simp]
theorem comp_symm {f g : π' ⟶ π} (θ : TwoIso f g) : θ.comp θ.symm = TwoIso.id f := by
  ext; exact conv_left_inv_aux θ.hom

@[simp]
theorem symm_comp {f g : π' ⟶ π} (θ : TwoIso f g) : θ.symm.comp θ = TwoIso.id g := by
  ext; exact conv_right_inv_aux θ.hom

end TwoIso

end GrothendieckObject

/-! ### Right comodules and representations -/

/-- A right comodule over a comonoid object `H` in a monoidal category `C`. -/
structure RightComodule {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (H : C) [ComonObj H] : Type (max u v) where
  /-- The underlying object in `C`. -/
  carrier : C
  /-- The right coaction morphism `carrier ⟶ carrier ⊗ H`. -/
  coact : carrier ⟶ carrier ⊗ H
  /-- Compatibility of the coaction with the counit. -/
  counit_coact : coact ≫ (carrier ◁ ε[H]) = (ρ_ carrier).inv
  /-- Coassociativity of the coaction. -/
  coassoc : coact ≫ (coact ▷ H) ≫ (α_ carrier H H).hom = coact ≫ (carrier ◁ Δ[H])

namespace RightComodule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of right `H`-comodules. -/
structure Hom {H : C} [ComonObj H] (M N : RightComodule H) : Type v where
  /-- The underlying morphism in `C`. -/
  hom : M.carrier ⟶ N.carrier
  /-- Equivariance with respect to the right coactions. -/
  comm : M.coact ≫ (hom ▷ H) = hom ≫ N.coact

@[ext]
theorem Hom.ext {H : C} [ComonObj H] {M N : RightComodule H} {f g : Hom M N}
    (h : f.hom = g.hom) : f = g := by cases f; cases g; congr

instance instCategory {H : C} [ComonObj H] : Category.{v} (RightComodule H) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.carrier, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [comp_whiskerRight, ← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_hom {H : C} [ComonObj H] (M : RightComodule H) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
theorem comp_hom {H : C} [ComonObj H] {M N P : RightComodule H} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The forgetful functor from right `H`-comodules to `C`. -/
@[expose]
def forget (H : C) [ComonObj H] : RightComodule H ⥤ C where
  obj M := M.carrier
  map f := f.hom

theorem forget_def (H : C) [ComonObj H] :
    forget H = { obj := fun M => M.carrier, map := fun f => f.hom } := rfl

@[simp]
theorem forget_obj {H : C} [ComonObj H] (M : RightComodule H) :
    (forget H).obj M = M.carrier := rfl

@[simp]
theorem forget_map {H : C} [ComonObj H] {M N : RightComodule H} (f : M ⟶ N) :
    (forget H).map f = f.hom := rfl

/-- The trivial right `H`-comodule functor, equipping an object `X` with the coaction
`(ρ_ X).inv ≫ (X ◁ η[H])`. -/
@[expose]
def trivialComodule (H : C) [BraidedCategory C] [BimonObj H] : C ⥤ RightComodule H where
  obj X :=
    { carrier := X
      coact := (ρ_ X).inv ≫ (X ◁ η[H])
      counit_coact := by
        rw [Category.assoc, ← whiskerLeft_comp, BimonObj.one_counit, whiskerLeft_id,
          Category.comp_id]
      coassoc := by
        simp only [Category.assoc]
        rw [← whiskerLeft_comp, Bimon.one_comul, whiskerLeft_comp]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 2 3 => rw [whisker_exchange]
        slice_lhs 3 4 => rw [whisker_exchange]
        slice_lhs 4 5 => rw [associator_naturality_right]
        slice_lhs 3 4 => rw [associator_naturality_middle]
        have hcoh : (ρ_ X).inv ≫ ((ρ_ X).inv ▷ 𝟙_ C) ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom =
            (ρ_ X).inv ≫ (X ◁ (λ_ (𝟙_ C)).inv) := by monoidal_coherence
        slice_lhs 1 3 => rw [hcoh]
        simp only [Category.assoc, ← whiskerLeft_comp, tensorHom_def] }
  map f :=
    { hom := f
      comm := by
        dsimp
        rw [Category.assoc, whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality,
          Category.assoc] }

theorem trivialComodule_def (H : C) [BraidedCategory C] [BimonObj H] (X : C) :
    ((trivialComodule H).obj X).coact = (ρ_ X).inv ≫ (X ◁ η[H]) := rfl

@[simp]
theorem trivialComodule_obj_carrier (H : C) [BraidedCategory C] [BimonObj H] (X : C) :
    ((trivialComodule H).obj X).carrier = X := rfl

@[simp]
theorem trivialComodule_obj_coact (H : C) [BraidedCategory C] [BimonObj H] (X : C) :
    ((trivialComodule H).obj X).coact = (ρ_ X).inv ≫ (X ◁ η[H]) := rfl

@[simp]
theorem trivialComodule_map_hom (H : C) [BraidedCategory C] [BimonObj H] {X Y : C} (f : X ⟶ Y) :
    ((trivialComodule H).map f).hom = f := rfl

/-- The monoidal unit right `H`-comodule on `𝟙_ C`. -/
@[expose]
def tensorUnit (H : C) [BraidedCategory C] [BimonObj H] : RightComodule H :=
  (trivialComodule H).obj (𝟙_ C)

theorem tensorUnit_def (H : C) [BraidedCategory C] [BimonObj H] :
    tensorUnit H = (trivialComodule H).obj (𝟙_ C) := rfl

@[simp]
theorem tensorUnit_carrier (H : C) [BraidedCategory C] [BimonObj H] :
    (tensorUnit H).carrier = 𝟙_ C := rfl

@[simp]
theorem tensorUnit_coact (H : C) [BraidedCategory C] [BimonObj H] :
    (tensorUnit H).coact = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η[H]) := rfl

/-- The tensor product of two right `H`-comodules over a bimonoid `H` in a braided monoidal
category. -/
@[expose]
def tensorObj {H : C} [BraidedCategory C] [BimonObj H]
    (M N : RightComodule H) : RightComodule H where
  carrier := M.carrier ⊗ N.carrier
  coact := (M.coact ⊗ₘ N.coact) ≫ tensorμ M.carrier H N.carrier H ≫
    ((M.carrier ⊗ N.carrier) ◁ μ[H])
  counit_coact := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, Bimon.mul_counit,
      whiskerLeft_comp, ← Category.assoc (tensorμ _ _ _ _)]
    have hnat : tensorμ M.carrier H N.carrier H ≫ ((M.carrier ⊗ N.carrier) ◁ (ε[H] ⊗ₘ ε[H])) =
        ((M.carrier ◁ ε[H]) ⊗ₘ (N.carrier ◁ ε[H])) ≫ tensorμ M.carrier (𝟙_ C) N.carrier (𝟙_ C) := by
      simpa [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
        (tensorμ_natural (𝟙 M.carrier) ε[H] (𝟙 N.carrier) ε[H]).symm
    rw [hnat]
    simp only [Category.assoc]
    slice_lhs 1 2 =>
      rw [MonoidalCategory.tensorHom_comp_tensorHom, M.counit_coact, N.counit_coact]
    rw [← cancel_mono (ρ_ (M.carrier ⊗ N.carrier)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, ← MonoidalCategory.rightUnitor_monoidal,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      MonoidalCategory.tensorHom_id, id_whiskerRight]
  coassoc := by
    simp only [Category.assoc]
    rw [← whiskerLeft_comp, BimonObj.mul_comul]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    slice_lhs 3 4 => rw [whisker_exchange]
    slice_lhs 4 5 => rw [whisker_exchange]
    slice_lhs 5 6 => rw [whisker_exchange]
    slice_lhs 6 7 => rw [associator_naturality_right]
    slice_lhs 5 6 => rw [associator_naturality_middle]
    have hnatL : tensorμ M.carrier H N.carrier H ≫ ((M.coact ⊗ₘ N.coact) ▷ (H ⊗ H)) =
        ((M.coact ▷ H) ⊗ₘ (N.coact ▷ H)) ≫
          tensorμ (M.carrier ⊗ H) H (N.carrier ⊗ H) H := by
      simpa [MonoidalCategory.tensorHom_id] using
        (tensorμ_natural M.coact (𝟙 H) N.coact (𝟙 H)).symm
    slice_lhs 2 3 => rw [hnatL]
    slice_lhs 3 5 => rw [MonoidalCategory.associator_monoidal]
    have hMN : (M.coact ⊗ₘ N.coact) ≫ ((M.coact ▷ H) ⊗ₘ (N.coact ▷ H)) ≫
        ((α_ M.carrier H H).hom ⊗ₘ (α_ N.carrier H H).hom) =
        (M.coact ⊗ₘ N.coact) ≫ ((M.carrier ◁ Δ[H]) ⊗ₘ (N.carrier ◁ Δ[H])) := by
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        M.coassoc, N.coassoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
    slice_lhs 1 3 => rw [hMN]
    have hnatR : ((M.carrier ◁ Δ[H]) ⊗ₘ (N.carrier ◁ Δ[H])) ≫
        tensorμ M.carrier (H ⊗ H) N.carrier (H ⊗ H) =
        tensorμ M.carrier H N.carrier H ≫ ((M.carrier ⊗ N.carrier) ◁ (Δ[H] ⊗ₘ Δ[H])) := by
      simpa [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
        tensorμ_natural (𝟙 M.carrier) Δ[H] (𝟙 N.carrier) Δ[H]
    slice_lhs 2 3 => rw [hnatR]
    simp only [Category.assoc, ← whiskerLeft_comp]
    congr 2; rw [← tensorHom_def]

@[simp]
theorem tensorObj_carrier {H : C} [BraidedCategory C] [BimonObj H] (M N : RightComodule H) :
    (tensorObj M N).carrier = M.carrier ⊗ N.carrier := rfl

@[simp]
theorem tensorObj_coact {H : C} [BraidedCategory C] [BimonObj H] (M N : RightComodule H) :
    (tensorObj M N).coact = (M.coact ⊗ₘ N.coact) ≫ tensorμ M.carrier H N.carrier H ≫
      ((M.carrier ⊗ N.carrier) ◁ μ[H]) := rfl

private theorem braiding_comm {H : C} [SymmetricCategory C] [BimonObj H] [IsCommMonObj H]
    (M N : RightComodule H) :
    (tensorObj M N).coact ≫ ((β_ M.carrier N.carrier).hom ▷ H) =
      (β_ M.carrier N.carrier).hom ≫ (tensorObj N M).coact := by
  dsimp [tensorObj]
  have h1 : ((M.carrier ⊗ N.carrier) ◁ μ[H]) ≫ ((β_ M.carrier N.carrier).hom ▷ H) =
      ((β_ M.carrier N.carrier).hom ⊗ₘ (β_ H H).hom) ≫
      ((N.carrier ⊗ M.carrier) ◁ μ[H]) := by
    conv_lhs => rw [← IsCommMonObj.mul_comm H]
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange, ← Category.assoc, ← tensorHom_def']
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc (tensorμ _ _ _ _),
    tensorμ_braid_symm, ← Category.assoc (M.coact ⊗ₘ N.coact),
    ← Category.assoc (M.coact ⊗ₘ N.coact), BraidedCategory.braiding_naturality,
    Category.assoc, Category.assoc]

/-- The symmetry isomorphism `M ⊗ N ≅ N ⊗ M` of right comodules over a commutative bimonoid
in a symmetric monoidal category. -/
@[expose]
def braiding {H : C} [SymmetricCategory C] [BimonObj H] [IsCommMonObj H]
    (M N : RightComodule H) : tensorObj M N ≅ tensorObj N M where
  hom := { hom := (β_ M.carrier N.carrier).hom, comm := by exact braiding_comm M N }
  inv := { hom := (β_ N.carrier M.carrier).hom, comm := by exact braiding_comm N M }
  hom_inv_id := Hom.ext (SymmetricCategory.symmetry M.carrier N.carrier)
  inv_hom_id := Hom.ext (SymmetricCategory.symmetry N.carrier M.carrier)

@[simp]
theorem braiding_hom_hom {H : C} [SymmetricCategory C] [BimonObj H] [IsCommMonObj H]
    (M N : RightComodule H) :
    (braiding M N).hom.hom = (β_ M.carrier N.carrier).hom := rfl

@[simp]
theorem braiding_inv_hom {H : C} [SymmetricCategory C] [BimonObj H] [IsCommMonObj H]
    (M N : RightComodule H) :
    (braiding M N).inv.hom = (β_ N.carrier M.carrier).hom := rfl

end RightComodule

/-- Representations of a Grothendieck object `π` are right comodules over its coordinate Hopf
monoid `π.carrier`. -/
abbrev GrothendieckRep {K : GrothendieckPrekosmos.{u, v}} (π : GrothendieckObject K) :=
  RightComodule π.carrier

/-! ### Fpqc left and right torsors -/

/-- An fpqc left torsor under a Grothendieck object `π` is an fpqc covering commutative monoid
`coord` equipped with a left `π`-coaction that is a monoid homomorphism and whose shear map is
an isomorphism. -/
structure FpqcLeftTorsor {K : GrothendieckPrekosmos.{u, v}}
    (π : GrothendieckObject K) : Type (max u v) where
  /-- The coordinate commutative monoid object of the torsor. -/
  coord : CommMon K.obj
  /-- The coordinate object is an fpqc covering. -/
  isFpqc : IsFpqcCovering coord
  /-- The left coaction `coord.X ⟶ π.carrier ⊗ coord.X`. -/
  coact : coord.X ⟶ π.carrier ⊗ coord.X
  /-- The coaction is a monoid homomorphism. -/
  [instIsMonHomCoact : IsMonHom coact]
  /-- Counitality of the left coaction. -/
  counit_coact : coact ≫ (ε[π.carrier] ▷ coord.X) = (λ_ coord.X).inv
  /-- Coassociativity of the left coaction. -/
  coassoc : coact ≫ (π.carrier ◁ coact) =
    coact ≫ (Δ[π.carrier] ▷ coord.X) ≫ (α_ π.carrier π.carrier coord.X).hom
  /-- The shear morphism is an isomorphism. -/
  isIso_shear : IsIso ((coact ▷ coord.X) ≫ (α_ π.carrier coord.X coord.X).hom ≫
    (π.carrier ◁ μ[coord.X]))

attribute [instance] FpqcLeftTorsor.instIsMonHomCoact

namespace FpqcLeftTorsor

variable {K : GrothendieckPrekosmos.{u, v}} {π : GrothendieckObject K}

/-- The shear morphism `P ⊗ P ⟶ π ⊗ P` of an fpqc left `π`-torsor. -/
@[expose]
def shear (P : FpqcLeftTorsor π) : P.coord.X ⊗ P.coord.X ⟶ π.carrier ⊗ P.coord.X :=
  (P.coact ▷ P.coord.X) ≫ (α_ π.carrier P.coord.X P.coord.X).hom ≫
    (π.carrier ◁ μ[P.coord.X])

theorem shear_def (P : FpqcLeftTorsor π) :
    P.shear = (P.coact ▷ P.coord.X) ≫ (α_ π.carrier P.coord.X P.coord.X).hom ≫
      (π.carrier ◁ μ[P.coord.X]) := rfl

instance instIsIsoShear (P : FpqcLeftTorsor π) : IsIso P.shear := P.isIso_shear

/-- The division morphism `π ⟶ P ⊗ P` of an fpqc left `π`-torsor, obtained by inserting the
unit of `P` into the inverse of the shear isomorphism. -/
@[expose]
noncomputable def div (P : FpqcLeftTorsor π) : π.carrier ⟶ P.coord.X ⊗ P.coord.X :=
  (ρ_ π.carrier).inv ≫ (π.carrier ◁ η[P.coord.X]) ≫ inv P.shear

theorem div_def (P : FpqcLeftTorsor π) :
    P.div = (ρ_ π.carrier).inv ≫ (π.carrier ◁ η[P.coord.X]) ≫ inv P.shear := rfl

@[simp]
theorem div_comp_shear (P : FpqcLeftTorsor π) :
    P.div ≫ P.shear = (ρ_ π.carrier).inv ≫ (π.carrier ◁ η[P.coord.X]) := by simp [div_def]

/-- A morphism `Q ⟶ P` of fpqc left `π`-torsors is a contravariant equivariant morphism
`P.coord ⟶ Q.coord` of commutative monoids. -/
structure Hom (Q P : FpqcLeftTorsor π) : Type v where
  /-- The underlying contravariant morphism of commutative monoids. -/
  hom : P.coord ⟶ Q.coord
  /-- Equivariance with respect to the left `π`-coactions. -/
  comm : P.coact ≫ (π.carrier ◁ hom.hom.hom) = hom.hom.hom ≫ Q.coact

@[ext]
theorem Hom.ext {Q P : FpqcLeftTorsor π} {f g : Hom Q P} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (FpqcLeftTorsor π) where
  Hom Q P := Hom Q P
  id P := ⟨𝟙 P.coord, by change P.coact ≫ (π.carrier ◁ 𝟙 P.coord.X) = 𝟙 P.coord.X ≫ P.coact; simp⟩
  comp {R Q P} f g := ⟨g.hom ≫ f.hom, by
    let gX : P.coord.X ⟶ Q.coord.X := g.hom.hom.hom
    let fX : Q.coord.X ⟶ R.coord.X := f.hom.hom.hom
    have hg : P.coact ≫ (π.carrier ◁ gX) = gX ≫ Q.coact := g.comm
    have hf : Q.coact ≫ (π.carrier ◁ fX) = fX ≫ R.coact := f.comm
    change P.coact ≫ (π.carrier ◁ (gX ≫ fX)) = (gX ≫ fX) ≫ R.coact
    rw [whiskerLeft_comp, ← Category.assoc, hg, Category.assoc, hf, ← Category.assoc]⟩
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

@[simp]
theorem id_hom (P : FpqcLeftTorsor π) : (𝟙 P : P ⟶ P).hom = 𝟙 P.coord := rfl

@[simp]
theorem comp_hom {R Q P : FpqcLeftTorsor π} (f : R ⟶ Q) (g : Q ⟶ P) :
    (f ≫ g).hom = g.hom ≫ f.hom := rfl

/-- The trivial fpqc left `π`-torsor on `π.toCommMon` with left coaction `Δ[π.carrier]`. -/
@[expose]
def trivial (π : GrothendieckObject K) : FpqcLeftTorsor π where
  coord := π.toCommMon
  isFpqc := π.isFpqcCovering_toCommMon
  coact := Δ[π.carrier]
  instIsMonHomCoact :=
    { one_hom := BimonObj.one_comul π.carrier, mul_hom := BimonObj.mul_comul π.carrier }
  counit_coact := ComonObj.counit_comul π.carrier
  coassoc := ComonObj.comul_assoc π.carrier
  isIso_shear := by
    let H := π.carrier
    change IsIso ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ[H]))
    let invS : H ⊗ H ⟶ H ⊗ H :=
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (𝒮[H] ▷ H)) ≫ (H ◁ μ[H])
    have hmul_flip : (H ◁ μ[H]) ≫ μ[H] = (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
      rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    have hp : ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (α_ H H (H ⊗ H)).hom ≫
        (H ◁ (α_ H H H).inv) = (α_ H (H ⊗ H) H).hom := by monoidal_coherence
    refine ⟨⟨invS, ?_, ?_⟩⟩
    · dsimp [invS]; simp only [Category.assoc]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← associator_naturality_left]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_assoc_flip,
        comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
      slice_lhs 5 6 => rw [associator_naturality_right]
      slice_lhs 6 7 => rw [← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp]
      slice_lhs 7 8 => rw [← whiskerLeft_comp, hmul_flip, whiskerLeft_comp, whiskerLeft_comp]
      have hpent : ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (α_ H H (H ⊗ H)).hom ≫
          (H ◁ (𝒮[H] ▷ (H ⊗ H))) ≫ (H ◁ (α_ H H H).inv) =
          (α_ H (H ⊗ H) H).hom ≫ (H ◁ ((𝒮[H] ▷ H) ▷ H)) := by
        slice_lhs 4 5 => rw [← whiskerLeft_comp, associator_inv_naturality_left, whiskerLeft_comp]
        slice_lhs 1 4 => rw [hp]
      slice_lhs 3 7 => rw [hpent]
      slice_lhs 2 3 => rw [associator_naturality_middle]
      have hmid : (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ ((𝒮[H] ▷ H) ▷ H)) ≫ (H ◁ (μ[H] ▷ H)) ≫
          (H ◁ μ[H]) = (H ◁ (ε[H] ▷ H)) ≫ (H ◁ (λ_ H).hom) := by
        simp only [← whiskerLeft_comp]; congr 1
        rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, ← comp_whiskerRight,
          Category.assoc Δ[H], HopfObj.antipode_left, comp_whiskerRight, Category.assoc,
          MonObj.one_mul]
      slice_lhs 3 6 => rw [hmid]
      slice_lhs 2 3 => rw [← associator_naturality_middle]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_counit]
      monoidal_coherence
    · dsimp [invS]; simp only [Category.assoc]
      slice_lhs 4 5 => rw [whisker_exchange]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← associator_naturality_left]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_assoc_flip,
        comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
      slice_lhs 6 7 => rw [associator_naturality_right]
      slice_lhs 5 6 => rw [associator_naturality_right]
      slice_lhs 7 8 => rw [← whiskerLeft_comp, hmul_flip, whiskerLeft_comp, whiskerLeft_comp]
      have hpent : ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (α_ H H (H ⊗ H)).hom ≫
          (H ◁ (H ◁ (𝒮[H] ▷ H))) ≫ (H ◁ (α_ H H H).inv) =
          (α_ H (H ⊗ H) H).hom ≫ (H ◁ ((H ◁ 𝒮[H]) ▷ H)) := by
        slice_lhs 4 5 => rw [← whiskerLeft_comp, associator_inv_naturality_middle,
          whiskerLeft_comp]
        slice_lhs 1 4 => rw [hp]
      slice_lhs 3 7 => rw [hpent]
      slice_lhs 2 3 => rw [associator_naturality_middle]
      have hmid : (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ ((H ◁ 𝒮[H]) ▷ H)) ≫ (H ◁ (μ[H] ▷ H)) ≫
          (H ◁ μ[H]) = (H ◁ (ε[H] ▷ H)) ≫ (H ◁ (λ_ H).hom) := by
        simp only [← whiskerLeft_comp]; congr 1
        rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, ← comp_whiskerRight,
          Category.assoc Δ[H], HopfObj.antipode_right, comp_whiskerRight, Category.assoc,
          MonObj.one_mul]
      slice_lhs 3 6 => rw [hmid]
      slice_lhs 2 3 => rw [← associator_naturality_middle]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_counit]
      monoidal_coherence

@[simp]
theorem trivial_coord (π : GrothendieckObject K) : (trivial π).coord = π.toCommMon := rfl

@[simp]
theorem trivial_coact (π : GrothendieckObject K) : (trivial π).coact = Δ[π.carrier] := rfl

end FpqcLeftTorsor

/-- An fpqc right torsor under a Grothendieck object `π` is an fpqc covering commutative monoid
`coord` equipped with a right `π`-coaction that is a monoid homomorphism and whose shear map is
an isomorphism. -/
structure FpqcRightTorsor {K : GrothendieckPrekosmos.{u, v}}
    (π : GrothendieckObject K) : Type (max u v) where
  /-- The coordinate commutative monoid object of the torsor. -/
  coord : CommMon K.obj
  /-- The coordinate object is an fpqc covering. -/
  isFpqc : IsFpqcCovering coord
  /-- The right coaction `coord.X ⟶ coord.X ⊗ π.carrier`. -/
  coact : coord.X ⟶ coord.X ⊗ π.carrier
  /-- The coaction is a monoid homomorphism. -/
  [instIsMonHomCoact : IsMonHom coact]
  /-- Counitality of the right coaction. -/
  counit_coact : coact ≫ (coord.X ◁ ε[π.carrier]) = (ρ_ coord.X).inv
  /-- Coassociativity of the right coaction. -/
  coassoc : coact ≫ (coact ▷ π.carrier) ≫ (α_ coord.X π.carrier π.carrier).hom =
    coact ≫ (coord.X ◁ Δ[π.carrier])
  /-- The right shear morphism is an isomorphism. -/
  isIso_shear : IsIso ((coord.X ◁ coact) ≫ (α_ coord.X coord.X π.carrier).inv ≫
    (μ[coord.X] ▷ π.carrier))

attribute [instance] FpqcRightTorsor.instIsMonHomCoact

namespace FpqcRightTorsor

variable {K : GrothendieckPrekosmos.{u, v}} {π : GrothendieckObject K}

/-- The shear morphism `P ⊗ P ⟶ P ⊗ π` of an fpqc right `π`-torsor. -/
@[expose]
def shear (P : FpqcRightTorsor π) : P.coord.X ⊗ P.coord.X ⟶ P.coord.X ⊗ π.carrier :=
  (P.coord.X ◁ P.coact) ≫ (α_ P.coord.X P.coord.X π.carrier).inv ≫
    (μ[P.coord.X] ▷ π.carrier)

theorem shear_def (P : FpqcRightTorsor π) :
    P.shear = (P.coord.X ◁ P.coact) ≫ (α_ P.coord.X P.coord.X π.carrier).inv ≫
      (μ[P.coord.X] ▷ π.carrier) := rfl

instance instIsIsoShear (P : FpqcRightTorsor π) : IsIso P.shear := P.isIso_shear

/-- The division morphism `π ⟶ P ⊗ P` of an fpqc right `π`-torsor. -/
@[expose]
noncomputable def div (P : FpqcRightTorsor π) : π.carrier ⟶ P.coord.X ⊗ P.coord.X :=
  (λ_ π.carrier).inv ≫ (η[P.coord.X] ▷ π.carrier) ≫ inv P.shear

theorem div_def (P : FpqcRightTorsor π) :
    P.div = (λ_ π.carrier).inv ≫ (η[P.coord.X] ▷ π.carrier) ≫ inv P.shear := rfl

@[simp]
theorem div_comp_shear (P : FpqcRightTorsor π) :
    P.div ≫ P.shear = (λ_ π.carrier).inv ≫ (η[P.coord.X] ▷ π.carrier) := by simp [div_def]

/-- The underlying right `π`-comodule of an fpqc right `π`-torsor. -/
@[expose]
def toRightComodule (P : FpqcRightTorsor π) : RightComodule π.carrier where
  carrier := P.coord.X
  coact := P.coact
  counit_coact := P.counit_coact
  coassoc := P.coassoc

@[simp]
theorem toRightComodule_carrier (P : FpqcRightTorsor π) :
    P.toRightComodule.carrier = P.coord.X := rfl

@[simp]
theorem toRightComodule_coact (P : FpqcRightTorsor π) :
    P.toRightComodule.coact = P.coact := rfl

/-- A morphism `Q ⟶ P` of fpqc right `π`-torsors is a contravariant equivariant morphism
`P.coord ⟶ Q.coord` of commutative monoids. -/
structure Hom (Q P : FpqcRightTorsor π) : Type v where
  /-- The underlying contravariant morphism of commutative monoids. -/
  hom : P.coord ⟶ Q.coord
  /-- Equivariance with respect to the right `π`-coactions. -/
  comm : P.coact ≫ (hom.hom.hom ▷ π.carrier) = hom.hom.hom ≫ Q.coact

@[ext]
theorem Hom.ext {Q P : FpqcRightTorsor π} {f g : Hom Q P} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance instCategory : Category.{v} (FpqcRightTorsor π) where
  Hom Q P := Hom Q P
  id P := ⟨𝟙 P.coord, by change P.coact ≫ (𝟙 P.coord.X ▷ π.carrier) = 𝟙 P.coord.X ≫ P.coact; simp⟩
  comp {R Q P} f g := ⟨g.hom ≫ f.hom, by
    let gX : P.coord.X ⟶ Q.coord.X := g.hom.hom.hom
    let fX : Q.coord.X ⟶ R.coord.X := f.hom.hom.hom
    have hg : P.coact ≫ (gX ▷ π.carrier) = gX ≫ Q.coact := g.comm
    have hf : Q.coact ≫ (fX ▷ π.carrier) = fX ≫ R.coact := f.comm
    change P.coact ≫ ((gX ≫ fX) ▷ π.carrier) = (gX ≫ fX) ≫ R.coact
    rw [comp_whiskerRight, ← Category.assoc, hg, Category.assoc, hf, ← Category.assoc]⟩
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

@[simp]
theorem id_hom (P : FpqcRightTorsor π) : (𝟙 P : P ⟶ P).hom = 𝟙 P.coord := rfl

@[simp]
theorem comp_hom {R Q P : FpqcRightTorsor π} (f : R ⟶ Q) (g : Q ⟶ P) :
    (f ≫ g).hom = g.hom ≫ f.hom := rfl

end FpqcRightTorsor

/-- Turning an fpqc left `π`-torsor into an fpqc right `π`-torsor via the braiding and
antipode `(P ◁ 𝒮[π]) ∘ β_{π, P} ∘ coact`. -/
@[expose]
def FpqcLeftTorsor.toRightTorsor {K : GrothendieckPrekosmos.{u, v}}
    {π : GrothendieckObject K} (P : FpqcLeftTorsor π) : FpqcRightTorsor π where
  coord := P.coord
  isFpqc := P.isFpqc
  coact := P.coact ≫ (β_ π.carrier P.coord.X).hom ≫ (P.coord.X ◁ 𝒮[π.carrier])
  instIsMonHomCoact := by
    let _ : IsMonHom 𝒮[π.carrier] := π.isMonHom_antipode
    exact isMonHom_comp P.coact ((β_ π.carrier P.coord.X).hom ≫ (P.coord.X ◁ 𝒮[π.carrier]))
  counit_coact := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, HopfObj.antipode_counit,
      ← BraidedCategory.braiding_naturality_left, ← Category.assoc, P.counit_coact,
      leftUnitor_inv_braiding]
  coassoc := by
    let H := π.carrier; let X := P.coord.X
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [whisker_exchange]
    slice_lhs 2 3 => rw [← BraidedCategory.braiding_naturality_right]
    slice_lhs 1 2 => rw [P.coassoc]
    slice_rhs 3 4 => rw [← whiskerLeft_comp, HopfObj.antipode_comul, whiskerLeft_comp,
      whiskerLeft_comp]
    slice_rhs 2 3 => rw [← BraidedCategory.braiding_naturality_left]
    simp only [Category.assoc]; congr 1; congr 1
    slice_lhs 3 4 => rw [whisker_exchange]
    slice_lhs 4 5 => rw [whisker_exchange]
    slice_lhs 5 6 => rw [associator_naturality_right]
    slice_lhs 4 5 => rw [associator_naturality_middle]
    have hS : (X ◁ (𝒮[H] ▷ H)) ≫ (X ◁ (H ◁ 𝒮[H])) = X ◁ (𝒮[H] ⊗ₘ 𝒮[H]) := by
      rw [← whiskerLeft_comp, ← tensorHom_def]
    slice_lhs 5 6 => rw [hS]
    have hbraid : (α_ H H X).hom ≫ (β_ H (H ⊗ X)).hom ≫ ((β_ H X).hom ▷ H) ≫
        (α_ X H H).hom = (β_ (H ⊗ H) X).hom ≫ (X ◁ (β_ H H).hom) := by
      rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
        congrArg (fun k => (α_ H H X).hom ≫ k) (BraidedCategory.yang_baxter H H X)
    slice_lhs 1 4 => rw [hbraid]
    simp only [Category.assoc]; rfl
  isIso_shear := by
    have hshear : (P.coord.X ◁ (P.coact ≫ (β_ π.carrier P.coord.X).hom ≫
        (P.coord.X ◁ 𝒮[π.carrier]))) ≫ (α_ P.coord.X P.coord.X π.carrier).inv ≫
        (μ[P.coord.X] ▷ π.carrier) =
      (β_ P.coord.X P.coord.X).hom ≫ P.shear ≫ (β_ π.carrier P.coord.X).hom ≫
        (P.coord.X ◁ 𝒮[π.carrier]) := by
      let H := π.carrier; let X := P.coord.X
      dsimp [FpqcLeftTorsor.shear]; simp only [whiskerLeft_comp, Category.assoc]
      slice_rhs 1 2 => rw [← BraidedCategory.braiding_naturality_right]
      slice_rhs 4 5 => rw [BraidedCategory.braiding_naturality_right]
      slice_rhs 5 6 => rw [← IsCommMonObj.mul_comm X, comp_whiskerRight]
      slice_lhs 3 4 => rw [associator_inv_naturality_right]
      slice_lhs 4 5 => rw [whisker_exchange]
      congr 1
      have hmid : (X ◁ (β_ H X).hom) ≫ (α_ X X H).inv =
          (β_ X (H ⊗ X)).hom ≫ (α_ H X X).hom ≫ (β_ H (X ⊗ X)).hom ≫
          ((β_ X X).hom ▷ H) := by
        slice_rhs 3 4 => rw [← BraidedCategory.braiding_naturality_right]
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        slice_rhs 4 5 => rw [← whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id]
        simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
        slice_rhs 2 3 => rw [← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight]
        simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc]
      slice_lhs 1 2 => rw [hmid]
      simp only [Category.assoc]; rfl
    rw [hshear]
    let _ : IsIso 𝒮[π.carrier] := π.isIso_antipode
    infer_instance

@[simp]
theorem FpqcLeftTorsor.toRightTorsor_coord {K : GrothendieckPrekosmos.{u, v}}
    {π : GrothendieckObject K} (P : FpqcLeftTorsor π) :
    P.toRightTorsor.coord = P.coord := rfl

@[simp]
theorem FpqcLeftTorsor.toRightTorsor_coact {K : GrothendieckPrekosmos.{u, v}}
    {π : GrothendieckObject K} (P : FpqcLeftTorsor π) :
    P.toRightTorsor.coact =
      P.coact ≫ (β_ π.carrier P.coord.X).hom ≫ (P.coord.X ◁ 𝒮[π.carrier]) := rfl

/-- The trivial fpqc right `π`-torsor, obtained from the trivial left torsor via the antipode. -/
@[expose]
def FpqcRightTorsor.trivial {K : GrothendieckPrekosmos.{u, v}}
    (π : GrothendieckObject K) : FpqcRightTorsor π :=
  (FpqcLeftTorsor.trivial π).toRightTorsor

@[simp]
theorem FpqcRightTorsor.trivial_coord {K : GrothendieckPrekosmos.{u, v}}
    (π : GrothendieckObject K) : (FpqcRightTorsor.trivial π).coord = π.toCommMon := rfl

/-! ### Example: a non-torsor fpqc covering -/

/-- The commutative monoid `ULift.{u} Bool` with unit `true` and multiplication `&&` inside
`GrothendieckPrekosmos.ofType.{u}`. -/
@[expose]
def boolAndCommMon : CommMon GrothendieckPrekosmos.ofType.{u}.obj :=
  let m : MonObj (ULift.{u} Bool : Type u) :=
    { one := TypeCat.ofHom (fun _ => ULift.up true)
      mul := TypeCat.ofHom (fun p => ULift.up (p.1.down && p.2.down))
      one_mul := by ext ⟨⟨⟩, ⟨b⟩⟩; cases b <;> rfl
      mul_one := by ext ⟨⟨b⟩, ⟨⟩⟩; cases b <;> rfl
      mul_assoc := by ext ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩; cases a <;> cases b <;> cases c <;> rfl }
  let c : @IsCommMonObj (Type u) _ _ _ (ULift.{u} Bool) m :=
    { mul_comm := by ext ⟨⟨a⟩, ⟨b⟩⟩; cases a <;> cases b <;> rfl }
  { X := ULift.{u} Bool, mon := m, comm := c }

@[simp]
theorem boolAndCommMon_X :
    (boolAndCommMon.{u}).X = (ULift.{u} Bool : GrothendieckPrekosmos.ofType.{u}.obj) := rfl

private theorem reflectsIsomorphisms_tensorRight_type (B : Type u) (b₀ : B) :
    (MonoidalCategory.tensorRight B).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso (f ▷ B) := hf
    let s : ∀ Z : Type u, Z ⟶ Z ⊗ B := fun Z => TypeCat.ofHom (fun z => (z, b₀))
    let r : ∀ Z : Type u, Z ⊗ B ⟶ Z := fun Z => TypeCat.ofHom (fun p => p.1)
    have hsr : ∀ Z : Type u, s Z ≫ r Z = 𝟙 Z := fun Z => by ext z; rfl
    have hnat_s : f ≫ s Y = s X ≫ (f ▷ B) := by ext x <;> rfl
    have hnat_r : (f ▷ B) ≫ r Y = r X ≫ f := by ext ⟨x, b⟩; rfl
    refine ⟨⟨s Y ≫ inv (f ▷ B) ≫ r X, ?_, ?_⟩⟩
    · rw [← Category.assoc, hnat_s, Category.assoc, ← Category.assoc (f ▷ B),
        IsIso.hom_inv_id, Category.id_comp, hsr]
    · simp only [Category.assoc]; rw [← hnat_r, IsIso.inv_hom_id_assoc, hsr]

private theorem preservesLimit_parallelPair_tensorRight_type (B : Type u)
    {A B' : Type u} (u v : A ⟶ B') :
    Limits.PreservesLimit (Limits.parallelPair u v) (MonoidalCategory.tensorRight B) := by
  refine ⟨fun {c} hc => ?_⟩
  have hwr_fst : ∀ {X Y : Type u} (f : X ⟶ Y) (p : X ⊗ B), ((f ▷ B) p).1 = f p.1 :=
    fun _ _ => rfl
  have hwr_snd : ∀ {X Y : Type u} (f : X ⟶ Y) (p : X ⊗ B), ((f ▷ B) p).2 = p.2 :=
    fun _ _ => rfl
  let fstMap : ∀ Z : Type u, (Z ⊗ B) ⟶ Z := fun _ => TypeCat.ofHom (fun p => p.1)
  let projCone : Limits.Cone (Limits.parallelPair u v ⋙ MonoidalCategory.tensorRight B) →
      Limits.Cone (Limits.parallelPair u v) := fun s =>
    { pt := s.pt
      π :=
        { app := fun j => s.π.app j ≫ fstMap ((Limits.parallelPair u v).obj j)
          naturality := fun i j g => by
            ext z; have hz := congrArg (fun k : s.pt ⟶ _ => (k z).1) (s.w g)
            simpa [fstMap, hwr_fst] using hz.symm } }
  refine ⟨{
    lift := fun s =>
      TypeCat.ofHom (fun z =>
        (hc.lift (projCone s) z, (s.π.app Limits.WalkingParallelPair.zero z).2))
    fac := fun s j => by
      ext z; apply Prod.ext
      · exact congrArg (fun m : s.pt ⟶ _ => m z) (hc.fac (projCone s) j)
      · cases j with
        | zero => rfl
        | one =>
          have hz := congrArg (fun m : s.pt ⟶ _ => (m z).2)
            (s.w Limits.WalkingParallelPairHom.left)
          simpa [hwr_snd] using hz
    uniq := fun s m hm => by
      have hm₁ : m ≫ fstMap c.pt = hc.lift (projCone s) :=
        hc.uniq (projCone s) (m ≫ fstMap c.pt) (fun j => by
          ext z; have hj := congrArg (fun f : s.pt ⟶ _ => (f z).1) (hm j)
          simpa [projCone, fstMap, hwr_fst] using hj)
      ext z; apply Prod.ext
      · have h1 := congrArg (fun f : s.pt ⟶ c.pt => f z) hm₁; simpa [fstMap] using h1
      · have h2 := congrArg (fun f : s.pt ⟶ _ => (f z).2)
          (hm Limits.WalkingParallelPair.zero)
        simpa [hwr_snd] using h2 }⟩

/-- `boolAndCommMon` is an fpqc covering in `GrothendieckPrekosmos.ofType.{u}`. -/
theorem isFpqcCovering_boolAndCommMon : IsFpqcCovering boolAndCommMon.{u} :=
  ⟨reflectsIsomorphisms_tensorRight_type (ULift.{u} Bool) (ULift.up true),
   fun _ _ u v _ => preservesLimit_parallelPair_tensorRight_type (ULift.{u} Bool) u v⟩

/-- The trivial left coaction of `GrothendieckObject.trivial ofType.{u}` on `boolAndCommMon`
satisfies the monoid-homomorphism, counit, and coassociativity axioms, yet its shear map is not
an isomorphism: the shear-isomorphism axiom genuinely excludes non-torsors. -/
theorem not_isIso_shear_boolAndCommMon :
    let π := GrothendieckObject.trivial GrothendieckPrekosmos.ofType.{u}
    let B := boolAndCommMon.{u}
    let coact : B.X ⟶ π.carrier ⊗ B.X := (λ_ B.X).inv
    IsMonHom coact ∧
      coact ≫ (ε[π.carrier] ▷ B.X) = (λ_ B.X).inv ∧
      coact ≫ (π.carrier ◁ coact) =
        coact ≫ (Δ[π.carrier] ▷ B.X) ≫ (α_ π.carrier π.carrier B.X).hom ∧
      ¬ IsIso ((coact ▷ B.X) ≫ (α_ π.carrier B.X B.X).hom ≫ (π.carrier ◁ μ[B.X])) := by
  dsimp only
  refine ⟨isMonHom_leftUnitor_inv boolAndCommMon.{u}.X, ?_, ?_, ?_⟩
  · change (λ_ (ULift.{u} Bool)).inv ≫ (𝟙 (𝟙_ (Type u)) ▷ ULift.{u} Bool) =
      (λ_ (ULift.{u} Bool)).inv
    simp only [id_whiskerRight, Category.comp_id]
  · change (λ_ (ULift.{u} Bool)).inv ≫ (𝟙_ (Type u) ◁ (λ_ (ULift.{u} Bool)).inv) =
      (λ_ (ULift.{u} Bool)).inv ≫ ((λ_ (𝟙_ (Type u))).inv ▷ ULift.{u} Bool) ≫
      (α_ (𝟙_ (Type u)) (𝟙_ (Type u)) (ULift.{u} Bool)).hom
    monoidal_coherence
  · intro hIso
    let sh : (ULift.{u} Bool × ULift.{u} Bool) ⟶ (PUnit.{u + 1} × ULift.{u} Bool) :=
      ((λ_ boolAndCommMon.{u}.X).inv ▷ boolAndCommMon.{u}.X) ≫
      (α_ (𝟙_ (Type u)) boolAndCommMon.{u}.X boolAndCommMon.{u}.X).hom ≫
      (𝟙_ (Type u) ◁ μ[boolAndCommMon.{u}.X])
    have hBij := (isIso_iff_bijective sh).mp hIso
    have heq : sh (ULift.up true, ULift.up false) = sh (ULift.up false, ULift.up false) := rfl
    exact Bool.noConfusion (congrArg (fun p => p.1.down) (hBij.1 heq))

end CategoryTheory
