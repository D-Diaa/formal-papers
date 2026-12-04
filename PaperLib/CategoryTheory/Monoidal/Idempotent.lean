module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.Data.ZMod.Defs
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Idempotent Monoidal Units, Solid Idempotent Monoids and Comonoids, and Module Localization

An internal monoid `A` in a monoidal category `C` is **idempotent** (or **solid**) if its
multiplication `μ[A] : A ⊗ A ⟶ A` is an isomorphism in `C`. Following Boyarchenko–Drinfeld and
Rickard, this module develops the structure, opposite duality, and module-localization theory of
idempotent monoids, idempotent unit arrows, idempotent comonoids, and idempotent counit arrows at
full universe generality (`{C : Type u} [Category.{v} C] [MonoidalCategory C]`):

1. **Idempotent monoids, unit-whiskering coherence, rigidity, and braided commutativity**:
   `CategoryTheory.IsIdempotentMonObj` and `CategoryTheory.IsIdempotentUnit`, isomorphism and
   strong-monoidal transport, `(λ_ A).inv ≫ (η[A] ▷ A) = inv μ[A] = (ρ_ A).inv ≫ (A ◁ η[A])`,
   morphism rigidity, and braided commutativity
   (`CategoryTheory.IsIdempotentMonObj.instIsCommMonObj`).
2. **Boyarchenko–Drinfeld / Rickard promotion and categorical equivalence**:
   left-right unit coherence (`CategoryTheory.IsIdempotentUnit.leftUnitor_inv_whiskerRight_eq`),
   unique promotion (`CategoryTheory.IsIdempotentUnit.monObj`), bundled categories
   `CategoryTheory.IdempotentUnit` and `CategoryTheory.IdempotentMon`, and
   `CategoryTheory.idempotentMonEquivIdempotentUnit`.
3. **Dual idempotent comonoids and counit arrows**:
   `CategoryTheory.IsIdempotentComonObj` and `CategoryTheory.IsIdempotentCounit`, counit-whiskering
   identities, comonoid morphism rigidity, braided cocommutativity, and unique counit promotion
   (`CategoryTheory.IsIdempotentCounit.comonObj`).
4. **Modules over idempotent monoids and `ModuleCat ℤ` separation**:
   left `A`-local objects (`CategoryTheory.MonObj.IsLeftLocal`), unique module correspondence,
   automatic `A`-linearity (`CategoryTheory.instIsModHomOfIdempotent`), full faithfulness and
   essential image of `Mod.forget A`, reflection via `TauCeti.freeModAdjunction`, and `[Nontrivial]`
   separation witnesses `ModuleCat.of ℤ (ZMod 2)` and `ModuleCat.of ℤ (ℤ × ℤ)`.

## Main declarations

- `CategoryTheory.IsIdempotentMonObj`, `CategoryTheory.IsIdempotentUnit`,
  `CategoryTheory.MonObj.isMonHom_iff_one_comp`, `CategoryTheory.MonObj.mon_hom_eq`,
  `CategoryTheory.Mon.instSubsingletonHom`, `CategoryTheory.IsIdempotentMonObj.instIsCommMonObj`,
  `CategoryTheory.Functor.isIdempotentMonObj`.
- `CategoryTheory.IsIdempotentUnit.leftUnitor_inv_whiskerRight_eq`,
  `CategoryTheory.IsIdempotentUnit.monObj`, `CategoryTheory.IdempotentUnit`,
  `CategoryTheory.IdempotentMon`, `CategoryTheory.idempotentMonEquivIdempotentUnit`.
- `CategoryTheory.IsIdempotentComonObj`, `CategoryTheory.IsIdempotentCounit`,
  `CategoryTheory.ComonObj.isComonHom_iff_comp_counit`, `CategoryTheory.Comon.instSubsingletonHom`,
  `CategoryTheory.IsIdempotentComonObj.instIsCommComonObj`,
  `CategoryTheory.IsIdempotentCounit.comonObj`.
- `CategoryTheory.MonObj.IsLeftLocal`, `CategoryTheory.ModObj.isLeftLocal`,
  `CategoryTheory.MonObj.IsLeftLocal.modObj`, `CategoryTheory.instIsModHomOfIdempotent`,
  `CategoryTheory.Mod.fullyFaithfulForgetOfIdempotent`,
  `CategoryTheory.Mod.essImage_forget_of_isIdempotentMonObj`,
  `CategoryTheory.Mod.equivLeftLocalSubcategory`,
  `CategoryTheory.MonObj.leftLocalReflectorAdjunction`.
- `ModuleCat.zmodTwoMonObj`, `ModuleCat.isIdempotentMonObj_zmodTwo`,
  `ModuleCat.isEmpty_zmodTwo_iso_unit`, `ModuleCat.intProdMonObj`,
  `ModuleCat.not_isIdempotentMonObj_intProd`.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj Opposite
open scoped MonObj ModObj ComonObj MonoidalLeftAction

/-! ### 1. Idempotent monoids, unit-whiskering coherence, rigidity, and commutativity -/

section IdempotentMonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An internal monoid `A` in `C` is idempotent (or solid) if `μ[A] : A ⊗ A ⟶ A` is an
isomorphism. -/
class IsIdempotentMonObj (A : C) [MonObj A] : Prop where
  /-- Multiplication `μ[A] : A ⊗ A ⟶ A` is an isomorphism. -/
  isIso_mul : IsIso μ[A]

attribute [instance] IsIdempotentMonObj.isIso_mul

/-- A monoid object `A` is idempotent if and only if its multiplication `μ[A]` is an isomorphism. -/
@[simp, grind =]
theorem isIdempotentMonObj_iff (A : C) [MonObj A] : IsIdempotentMonObj A ↔ IsIso μ[A] :=
  ⟨fun h ↦ h.isIso_mul, fun h ↦ ⟨h⟩⟩

/-- The monoidal unit `𝟙_ C` with its canonical monoid structure is idempotent. -/
instance instIsIdempotentMonObjUnit : IsIdempotentMonObj (𝟙_ C) :=
  ⟨inferInstanceAs (IsIso (λ_ (𝟙_ C)).hom)⟩

/-- Idempotence of internal monoids is invariant along any monoid isomorphism `e : A ≅ B`. -/
theorem IsIdempotentMonObj.of_iso {A B : C} [MonObj A] [MonObj B] [IsIdempotentMonObj A]
    (e : A ≅ B) [IsMonHom e.hom] : IsIdempotentMonObj B where
  isIso_mul := by
    have hmul : μ[B] = (e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom := by
      rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, e.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    rw [hmul]; infer_instance

/-- A morphism `e : 𝟙_ C ⟶ E` is an idempotent unit arrow if both `e ▷ E` and `E ◁ e` are
isomorphisms in `C`. -/
class IsIdempotentUnit {E : C} (e : 𝟙_ C ⟶ E) : Prop where
  /-- Right whiskering `e ▷ E` is an isomorphism. -/
  isIso_whiskerRight : IsIso (e ▷ E)
  /-- Left whiskering `E ◁ e` is an isomorphism. -/
  isIso_whiskerLeft : IsIso (E ◁ e)

attribute [instance] IsIdempotentUnit.isIso_whiskerRight IsIdempotentUnit.isIso_whiskerLeft

/-- A morphism `e : 𝟙_ C ⟶ E` is an idempotent unit arrow if and only if both `e ▷ E` and `E ◁ e`
are isomorphisms. -/
@[simp, grind =]
theorem isIdempotentUnit_iff {E : C} (e : 𝟙_ C ⟶ E) :
    IsIdempotentUnit e ↔ IsIso (e ▷ E) ∧ IsIso (E ◁ e) :=
  ⟨fun h ↦ ⟨h.isIso_whiskerRight, h.isIso_whiskerLeft⟩, fun ⟨hr, hl⟩ ↦ ⟨hr, hl⟩⟩

/-- The identity arrow `𝟙 (𝟙_ C)` on the monoidal unit is an idempotent unit arrow. -/
instance instIsIdempotentUnitId : IsIdempotentUnit (𝟙 (𝟙_ C)) where
  isIso_whiskerRight := by rw [id_whiskerRight]; infer_instance
  isIso_whiskerLeft := by rw [whiskerLeft_id]; infer_instance

/-- Strong monoidal functors map idempotent monoids in `C` to idempotent monoids in `D`. -/
theorem Functor.isIdempotentMonObj {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A] [IsIdempotentMonObj A] :
    IsIdempotentMonObj (F.mapMon.obj (.mk A)).X where
  isIso_mul := by change IsIso (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]); infer_instance

namespace MonObj

/-- Right whiskering `η[A] ▷ A` of the unit of an idempotent monoid `A` is an isomorphism. -/
instance instIsIsoOneWhiskerRight (A : C) [MonObj A] [IsIdempotentMonObj A] : IsIso (η[A] ▷ A) := by
  have h : η[A] ▷ A = (λ_ A).hom ≫ inv μ[A] := by
    rw [← cancel_mono μ[A], Category.assoc, IsIso.inv_hom_id, Category.comp_id, one_mul]
  rw [h]; infer_instance

/-- Left whiskering `A ◁ η[A]` of the unit of an idempotent monoid `A` is an isomorphism. -/
instance instIsIsoWhiskerLeftOne (A : C) [MonObj A] [IsIdempotentMonObj A] : IsIso (A ◁ η[A]) := by
  have h : A ◁ η[A] = (ρ_ A).hom ≫ inv μ[A] := by
    rw [← cancel_mono μ[A], Category.assoc, IsIso.inv_hom_id, Category.comp_id, mul_one]
  rw [h]; infer_instance

/-- The unit `η[A]` of an idempotent monoid object `A` is an idempotent unit arrow. -/
instance instIsIdempotentUnitOne (A : C) [MonObj A] [IsIdempotentMonObj A] :
    IsIdempotentUnit η[A] := ⟨inferInstance, inferInstance⟩

/-- A monoid `A` is idempotent if and only if `η[A]` is an idempotent unit arrow. -/
theorem isIdempotentMonObj_iff_isIdempotentUnit_one (A : C) [MonObj A] :
    IsIdempotentMonObj A ↔ IsIdempotentUnit η[A] where
  mp _ := inferInstance
  mpr h := by
    have : IsIso (η[A] ▷ A) := h.isIso_whiskerRight
    have hmul : μ[A] = inv (η[A] ▷ A) ≫ (λ_ A).hom := by
      rw [← cancel_epi (η[A] ▷ A), IsIso.hom_inv_id_assoc, one_mul]
    exact ⟨by rw [hmul]; infer_instance⟩

/-- For an idempotent monoid `A`, `(λ_ A).inv ≫ (η[A] ▷ A) = inv μ[A]`. -/
@[reassoc]
theorem leftUnitor_inv_one_whiskerRight (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (λ_ A).inv ≫ (η[A] ▷ A) = inv μ[A] := by
  rw [← cancel_mono μ[A], Category.assoc, one_mul, Iso.inv_hom_id, IsIso.inv_hom_id]

/-- For an idempotent monoid `A`, `(ρ_ A).inv ≫ (A ◁ η[A]) = inv μ[A]`. -/
@[reassoc]
theorem rightUnitor_inv_whiskerLeft_one (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (ρ_ A).inv ≫ (A ◁ η[A]) = inv μ[A] := by
  rw [← cancel_mono μ[A], Category.assoc, mul_one, Iso.inv_hom_id, IsIso.inv_hom_id]

/-- Left and right unit-insertion maps coincide on any idempotent monoid `A`. -/
theorem leftUnitor_inv_one_whiskerRight_eq (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (λ_ A).inv ≫ (η[A] ▷ A) = (ρ_ A).inv ≫ (A ◁ η[A]) :=
  (leftUnitor_inv_one_whiskerRight A).trans (rightUnitor_inv_whiskerLeft_one A).symm

/-- A morphism `f : A ⟶ B` from an idempotent monoid `A` to any monoid `B` is a monoid morphism if
and only if `η[A] ≫ f = η[B]`. -/
theorem isMonHom_iff_one_comp {A B : C} [MonObj A] [IsIdempotentMonObj A] [MonObj B]
    (f : A ⟶ B) : IsMonHom f ↔ η[A] ≫ f = η[B] where
  mp h := h.one_hom
  mpr hf :=
    { one_hom := hf
      mul_hom := by
        rw [← cancel_epi (inv μ[A]), ← leftUnitor_inv_one_whiskerRight A]
        have h1 : (η[A] ▷ A) ≫ (f ⊗ₘ f) = η[B] ⊗ₘ f := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hf]
        rw [Category.assoc, Category.assoc, one_mul_assoc, Iso.inv_hom_id_assoc,
          reassoc_of% h1, one_mul_hom, Iso.inv_hom_id_assoc] }

/-- Morphism rigidity: between an idempotent monoid `A` and any monoid `B`, there exists at most one
monoid morphism `A ⟶ B`. -/
theorem mon_hom_eq {A B : C} [MonObj A] [IsIdempotentMonObj A] [MonObj B]
    (f g : A ⟶ B) [IsMonHom f] [IsMonHom g] : f = g := by
  have h1 : ((λ_ A).inv ≫ (η[A] ▷ A)) ≫ (f ⊗ₘ g) ≫ μ[B] = g := by
    have hfg : (η[A] ▷ A) ≫ (f ⊗ₘ g) = η[B] ⊗ₘ g := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, IsMonHom.one_hom]
    rw [Category.assoc, reassoc_of% hfg, one_mul_hom, Iso.inv_hom_id_assoc]
  have h2 : ((ρ_ A).inv ≫ (A ◁ η[A])) ≫ (f ⊗ₘ g) ≫ μ[B] = f := by
    have hfg : (A ◁ η[A]) ≫ (f ⊗ₘ g) = f ⊗ₘ η[B] := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, IsMonHom.one_hom]
    rw [Category.assoc, reassoc_of% hfg, mul_one_hom, Iso.inv_hom_id_assoc]
  rw [← h2, ← leftUnitor_inv_one_whiskerRight_eq A, h1]

end MonObj

namespace Mon

/-- For any idempotent monoid `M : Mon C` (e.g. `Mon.mk A`) and any `N : Mon C`, `M ⟶ N` is a
subsingleton. -/
instance instSubsingletonHom {M N : Mon C} [IsIdempotentMonObj M.X] : Subsingleton (M ⟶ N) :=
  ⟨fun f g ↦ Mon.Hom.ext (MonObj.mon_hom_eq f.hom g.hom)⟩

end Mon

namespace IsIdempotentMonObj

/-- In a braided monoidal category, every idempotent monoid object is automatically commutative. -/
instance instIsCommMonObj [BraidedCategory C] (A : C) [MonObj A]
    [IsIdempotentMonObj A] : IsCommMonObj A where
  mul_comm := by
    rw [← cancel_epi (inv μ[A]), ← MonObj.leftUnitor_inv_one_whiskerRight A, Category.assoc,
      Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
    have hbr : (λ_ A).inv ≫ (β_ (𝟙_ C) A).hom = (ρ_ A).inv := by
      rw [← cancel_mono (ρ_ A).hom, Category.assoc, braiding_rightUnitor,
        Iso.inv_hom_id, Iso.inv_hom_id]
    rw [reassoc_of% hbr, MonObj.rightUnitor_inv_whiskerLeft_one_assoc A, IsIso.inv_hom_id,
      MonObj.leftUnitor_inv_one_whiskerRight_assoc A, IsIso.inv_hom_id]

end IsIdempotentMonObj

end IdempotentMonObj

/-! ### 2. Boyarchenko–Drinfeld / Rickard promotion and categorical equivalence -/

section IdempotentUnitPromotion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace IsIdempotentUnit

/-- Automatic left-right unit coherence for an idempotent unit arrow `e : 𝟙_ C ⟶ E`:
`(λ_ E).inv ≫ (e ▷ E) = (ρ_ E).inv ≫ (E ◁ e)`. -/
theorem leftUnitor_inv_whiskerRight_eq {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] :
    (λ_ E).inv ≫ (e ▷ E) = (ρ_ E).inv ≫ (E ◁ e) := by
  let u₁ : E ⟶ E ⊗ E := (λ_ E).inv ≫ (e ▷ E)
  let u₂ : E ⟶ E ⊗ E := (ρ_ E).inv ≫ (E ◁ e)
  have he : e ≫ u₁ = e ≫ u₂ := by
    dsimp [u₁, u₂]
    rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← tensorHom_def', ← tensorHom_def, unitors_inv_equal]
  have hu : u₁ ▷ E = u₂ ▷ E := by
    rw [← cancel_epi (e ▷ E), ← comp_whiskerRight, ← comp_whiskerRight, he]
  have hnat : ∀ {Z : C} (h : E ⟶ Z), h ≫ (ρ_ Z).inv ≫ (Z ◁ e) = u₂ ≫ (h ▷ E) := fun h ↦ by
    dsimp [u₂]; rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, Category.assoc]
  have hEE : IsIso ((E ⊗ E) ◁ e) := by
    have h_eq : (E ⊗ E) ◁ e = (α_ E E (𝟙_ C)).hom ≫ (E ◁ (E ◁ e)) ≫ (α_ E E E).inv := by simp
    rw [h_eq]; infer_instance
  rw [← cancel_mono ((ρ_ (E ⊗ E)).inv ≫ ((E ⊗ E) ◁ e)), hnat u₁, hnat u₂, hu]

/-- Promotion of an idempotent unit arrow `e : 𝟙_ C ⟶ E` to an internal monoid structure on `E`
with unit `e` and multiplication `inv (e ▷ E) ≫ (λ_ E).hom`. -/
@[instance_reducible]
noncomputable def monObj {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] : MonObj E where
  one := e
  mul := inv (e ▷ E) ≫ (λ_ E).hom
  one_mul := IsIso.hom_inv_id_assoc _ _
  mul_one := by
    have hlr : inv (e ▷ E) ≫ (λ_ E).hom = inv (E ◁ e) ≫ (ρ_ E).hom := by
      rw [← cancel_epi ((λ_ E).inv ≫ (e ▷ E)), Category.assoc, IsIso.hom_inv_id_assoc,
        Iso.inv_hom_id, leftUnitor_inv_whiskerRight_eq e, Category.assoc, IsIso.hom_inv_id_assoc,
        Iso.inv_hom_id]
    rw [hlr, IsIso.hom_inv_id_assoc]
  mul_assoc := by
    let u₁ : E ⟶ E ⊗ E := (λ_ E).inv ≫ (e ▷ E)
    let m : E ⊗ E ⟶ E := inv (e ▷ E) ≫ (λ_ E).hom
    have hm_left : u₁ ≫ m = 𝟙 E := by simp [u₁, m]
    have h_tri : (u₁ ▷ E) ≫ (α_ E E E).hom = E ◁ u₁ := by
      change (((λ_ E).inv ≫ (e ▷ E)) ▷ E) ≫ (α_ E E E).hom = E ◁ ((λ_ E).inv ≫ (e ▷ E))
      nth_rw 1 [leftUnitor_inv_whiskerRight_eq e]
      rw [comp_whiskerRight_assoc, associator_naturality_middle, whiskerLeft_comp]
      have htr : ((ρ_ E).inv ▷ E) ≫ (α_ E (𝟙_ C) E).hom = E ◁ (λ_ E).inv := by
        rw [← cancel_mono (E ◁ (λ_ E).hom), Category.assoc, triangle, ← whiskerLeft_comp,
          Iso.inv_hom_id, whiskerLeft_id, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
      rw [reassoc_of% htr]
    have h_inv : m ▷ E = (α_ E E E).hom ≫ (E ◁ m) := by
      have : IsIso u₁ := by dsimp [u₁]; infer_instance
      rw [← cancel_epi (u₁ ▷ E), ← comp_whiskerRight, hm_left, id_whiskerRight,
        reassoc_of% h_tri, ← whiskerLeft_comp, hm_left, whiskerLeft_id]
    change (m ▷ E) ≫ m = (α_ E E E).hom ≫ (E ◁ m) ≫ m
    rw [h_inv, Category.assoc]

/-- The unit morphism of `IsIdempotentUnit.monObj e` is `e`. -/
@[simp]
theorem monObj_one {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] : (monObj e).one = e := rfl

/-- The multiplication morphism of `IsIdempotentUnit.monObj e` is `inv (e ▷ E) ≫ (λ_ E).hom`. -/
@[simp]
theorem monObj_mul {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] :
    (monObj e).mul = inv (e ▷ E) ≫ (λ_ E).hom := rfl

/-- The promoted monoid structure `IsIdempotentUnit.monObj e` is idempotent. -/
theorem isIdempotentMonObj {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] :
    @IsIdempotentMonObj C _ _ E (monObj e) :=
  let _ : MonObj E := monObj e; ⟨by change IsIso (inv (e ▷ E) ≫ (λ_ E).hom); infer_instance⟩

/-- Uniqueness of promotion: any monoid structure `m` on `E` with `m.one = e` equals
`IsIdempotentUnit.monObj e`. -/
theorem eq_monObj {E : C} (e : 𝟙_ C ⟶ E) [IsIdempotentUnit e] (m : MonObj E)
    (hone : m.one = e) : m = monObj e :=
  MonObj.ext m (monObj e) <| by
    rw [monObj_mul, ← cancel_epi (e ▷ E), IsIso.hom_inv_id_assoc, ← hone, m.one_mul]

end IsIdempotentUnit

variable (C) in
/-- Bundled object of the category `IdempotentUnit C` of idempotent unit arrows `e : 𝟙_ C ⟶ obj`. -/
structure IdempotentUnit where
  /-- The target object in `C`. -/
  obj : C
  /-- The idempotent unit morphism `𝟙_ C ⟶ obj`. -/
  unit : 𝟙_ C ⟶ obj
  /-- Both left and right whiskerings of `unit` by `obj` are isomorphisms. -/
  [isIdempotentUnit : IsIdempotentUnit unit]

attribute [instance] IdempotentUnit.isIdempotentUnit

namespace IdempotentUnit

/-- A morphism `(E, e) ⟶ (E', e')` in `IdempotentUnit C` is `f : E ⟶ E'` with `e ≫ f = e'`. -/
@[ext]
structure Hom (U V : IdempotentUnit C) where
  /-- The underlying morphism `U.obj ⟶ V.obj` in `C`. -/
  hom : U.obj ⟶ V.obj
  /-- Compatibility with the unit arrows (`U.unit ≫ hom = V.unit`). -/
  unit_hom : U.unit ≫ hom = V.unit := by cat_disch

attribute [reassoc (attr := simp)] Hom.unit_hom

/-- Identity morphism on an idempotent unit arrow. -/
@[simps]
def id (U : IdempotentUnit C) : Hom U U := ⟨𝟙 U.obj, Category.comp_id _⟩

/-- Composition of morphisms of idempotent unit arrows. -/
@[simps]
def comp {U V W : IdempotentUnit C} (f : Hom U V) (g : Hom V W) : Hom U W :=
  ⟨f.hom ≫ g.hom, by simp⟩

/-- Category structure on `IdempotentUnit C`. -/
instance instCategory : Category (IdempotentUnit C) where
  Hom := Hom
  id := id
  comp := comp

/-- Two morphisms in `IdempotentUnit C` are equal if their underlying morphisms in `C` agree. -/
@[ext]
theorem hom_ext {U V : IdempotentUnit C} {f g : U ⟶ V} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The underlying morphism of the identity `𝟙 U` in `IdempotentUnit C` is `𝟙 U.obj`. -/
@[simp]
theorem id_hom' (U : IdempotentUnit C) : (𝟙 U : U ⟶ U).hom = 𝟙 U.obj := rfl

/-- The underlying morphism of a composite `f ≫ g` in `IdempotentUnit C` is `f.hom ≫ g.hom`. -/
@[simp, reassoc]
theorem comp_hom' {U V W : IdempotentUnit C} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- `IdempotentUnit C` is inhabited by the identity arrow on the monoidal unit `𝟙_ C`. -/
instance instInhabited : Inhabited (IdempotentUnit C) := ⟨⟨𝟙_ C, 𝟙 (𝟙_ C)⟩⟩

/-- Construct an isomorphism in `IdempotentUnit C` from a unit-preserving isomorphism in `C`. -/
@[simps]
def isoMk {U V : IdempotentUnit C} (e : U.obj ≅ V.obj)
    (he : U.unit ≫ e.hom = V.unit := by cat_disch) : U ≅ V where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

/-- Morphisms in `IdempotentUnit C` form a subsingleton between any two objects. -/
instance instSubsingletonHom (U V : IdempotentUnit C) : Subsingleton (U ⟶ V) where
  allEq f g := by
    let _ : MonObj U.obj := IsIdempotentUnit.monObj U.unit
    let _ : IsIdempotentMonObj U.obj := IsIdempotentUnit.isIdempotentMonObj U.unit
    let _ : MonObj V.obj := IsIdempotentUnit.monObj V.unit
    have hf : IsMonHom f.hom := (MonObj.isMonHom_iff_one_comp f.hom).mpr f.unit_hom
    have hg : IsMonHom g.hom := (MonObj.isMonHom_iff_one_comp g.hom).mpr g.unit_hom
    exact hom_ext (MonObj.mon_hom_eq f.hom g.hom)

end IdempotentUnit

variable (C) in
/-- The full subcategory `Mon_idem(C) ⊆ Mon C` spanned by idempotent internal monoid objects. -/
abbrev IdempotentMon := ObjectProperty.FullSubcategory (fun M : Mon C ↦ IsIdempotentMonObj M.X)

/-- Every object `M : IdempotentMon C` carries `IsIdempotentMonObj M.obj.X`. -/
instance instIsIdempotentMonObjIdempotentMon (M : IdempotentMon C) :
    IsIdempotentMonObj M.obj.X := M.property

/-- Morphisms in `IdempotentMon C` form a subsingleton between any two objects. -/
instance instSubsingletonHomIdempotentMon (M N : IdempotentMon C) : Subsingleton (M ⟶ N) :=
  ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

variable (C) in
/-- Equivalence of categories `IdempotentMon C ≌ IdempotentUnit C` between idempotent internal
monoid objects in `C` and idempotent unit arrows `𝟙_ C ⟶ E`. -/
@[simps functor inverse]
noncomputable def idempotentMonEquivIdempotentUnit : IdempotentMon C ≌ IdempotentUnit C where
  functor :=
    { obj M := ⟨M.obj.X, η[M.obj.X]⟩
      map f := ⟨f.hom.hom, IsMonHom.one_hom f.hom.hom⟩ }
  inverse :=
    { obj U := ⟨@Mon.mk C _ _ U.obj (IsIdempotentUnit.monObj U.unit),
        IsIdempotentUnit.isIdempotentMonObj U.unit⟩
      map {U V} f :=
        let _ : MonObj U.obj := IsIdempotentUnit.monObj U.unit
        let _ : IsIdempotentMonObj U.obj := IsIdempotentUnit.isIdempotentMonObj U.unit
        let _ : MonObj V.obj := IsIdempotentUnit.monObj V.unit
        have : IsMonHom f.hom := (MonObj.isMonHom_iff_one_comp f.hom).mpr f.unit_hom
        ObjectProperty.homMk (Mon.Hom.mk f.hom) }
  unitIso := NatIso.ofComponents
    (fun M ↦ by
      refine ObjectProperty.isoMk (fun N : Mon C ↦ IsIdempotentMonObj N.X) ?_
      let target : Mon C := @Mon.mk C _ _ M.obj.X (IsIdempotentUnit.monObj η[M.obj.X])
      have hid : @IsMonHom C _ _ M.obj.X target.X M.obj.mon target.mon (𝟙 M.obj.X) :=
        (@MonObj.isMonHom_iff_one_comp C _ _ M.obj.X M.obj.X M.obj.mon M.property target.mon
          (𝟙 M.obj.X)).mpr (Category.comp_id η[M.obj.X])
      exact @Mon.mkIso C _ _ M.obj target (Iso.refl M.obj.X) hid.one_hom hid.mul_hom)
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun U ↦ IdempotentUnit.isoMk (Iso.refl U.obj) (Category.comp_id _))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end IdempotentUnitPromotion

/-! ### 3. Dual idempotent comonoids and counit arrows -/

section IdempotentComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An internal comonoid `L` in `C` is idempotent if `Δ[L] : L ⟶ L ⊗ L` is an isomorphism. -/
class IsIdempotentComonObj (L : C) [ComonObj L] : Prop where
  /-- Comultiplication `Δ[L] : L ⟶ L ⊗ L` is an isomorphism. -/
  isIso_comul : IsIso Δ[L]

attribute [instance] IsIdempotentComonObj.isIso_comul

/-- A comonoid object `L` is idempotent if and only if its comultiplication `Δ[L]` is an
isomorphism. -/
@[simp, grind =]
theorem isIdempotentComonObj_iff (L : C) [ComonObj L] : IsIdempotentComonObj L ↔ IsIso Δ[L] :=
  ⟨fun h ↦ h.isIso_comul, fun h ↦ ⟨h⟩⟩

/-- A morphism `c : L ⟶ 𝟙_ C` is an idempotent counit arrow if both `c ▷ L` and `L ◁ c` are
isomorphisms in `C`. -/
class IsIdempotentCounit {L : C} (c : L ⟶ 𝟙_ C) : Prop where
  /-- Right whiskering `c ▷ L` is an isomorphism. -/
  isIso_whiskerRight : IsIso (c ▷ L)
  /-- Left whiskering `L ◁ c` is an isomorphism. -/
  isIso_whiskerLeft : IsIso (L ◁ c)

attribute [instance] IsIdempotentCounit.isIso_whiskerRight IsIdempotentCounit.isIso_whiskerLeft

/-- A morphism `c : L ⟶ 𝟙_ C` is an idempotent counit arrow if and only if both `c ▷ L` and
`L ◁ c` are isomorphisms. -/
@[simp, grind =]
theorem isIdempotentCounit_iff {L : C} (c : L ⟶ 𝟙_ C) :
    IsIdempotentCounit c ↔ IsIso (c ▷ L) ∧ IsIso (L ◁ c) :=
  ⟨fun h ↦ ⟨h.isIso_whiskerRight, h.isIso_whiskerLeft⟩, fun ⟨hr, hl⟩ ↦ ⟨hr, hl⟩⟩

/-- Duality between idempotent counit arrows in `C` and idempotent unit arrows in `Cᵒᵖ`. -/
theorem isIdempotentUnit_op_iff_isIdempotentCounit {L : C} (c : L ⟶ 𝟙_ C) :
    IsIdempotentUnit c.op ↔ IsIdempotentCounit c := by
  rw [isIdempotentUnit_iff, isIdempotentCounit_iff, ← op_whiskerRight, ← op_whiskerLeft]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨isIso_of_op (c ▷ L), isIso_of_op (L ◁ c)⟩,
    fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- Duality between idempotent comonoids in `C` and idempotent monoids in `Cᵒᵖ`. -/
theorem Comon.isIdempotentMonObj_comonToMonOpOpObj_iff (A : Comon C) :
    IsIdempotentMonObj (Comon.ComonToMonOpOpObj A).X ↔ IsIdempotentComonObj A.X := by
  rw [isIdempotentMonObj_iff, isIdempotentComonObj_iff]
  change IsIso Δ[A.X].op ↔ IsIso Δ[A.X]
  exact ⟨fun _ ↦ isIso_of_op Δ[A.X], fun _ ↦ inferInstance⟩

/-- Idempotence of internal comonoids is invariant along any comonoid isomorphism. -/
theorem IsIdempotentComonObj.of_iso {L M : C} [ComonObj L] [ComonObj M] [IsIdempotentComonObj L]
    (e : L ≅ M) [IsComonHom e.hom] : IsIdempotentComonObj M where
  isIso_comul := by
    have hcomul : Δ[M] = e.inv ≫ Δ[L] ≫ (e.hom ⊗ₘ e.hom) := by
      rw [← IsComonHom.hom_comul, Iso.inv_hom_id_assoc]
    rw [hcomul]; infer_instance

namespace ComonObj

/-- Two comonoid structures on `X` with equal comultiplication are equal. -/
@[ext]
theorem ext {X : C} (h₁ h₂ : ComonObj X) (H : h₁.comul = h₂.comul) : h₁ = h₂ := by
  suffices h₁.counit = h₂.counit by cases h₁; cases h₂; subst H this; rfl
  have hOp := MonObj.ext (Comon.ComonToMonOpOpObjMon (@Comon.mk C _ _ X h₁))
    (Comon.ComonToMonOpOpObjMon (@Comon.mk C _ _ X h₂)) (congrArg Quiver.Hom.op H)
  exact Quiver.Hom.op_inj (congrArg (@MonObj.one Cᵒᵖ _ _ (op X)) hOp)

/-- Right whiskering `ε[L] ▷ L` on an idempotent comonoid `L` is an isomorphism. -/
instance instIsIsoCounitWhiskerRight (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    IsIso (ε[L] ▷ L) := by
  have h : ε[L] ▷ L = inv Δ[L] ≫ (λ_ L).inv := by
    rw [← cancel_epi Δ[L], IsIso.hom_inv_id_assoc, counit_comul]
  rw [h]; infer_instance

/-- Left whiskering `L ◁ ε[L]` on an idempotent comonoid `L` is an isomorphism. -/
instance instIsIsoWhiskerLeftCounit (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    IsIso (L ◁ ε[L]) := by
  have h : L ◁ ε[L] = inv Δ[L] ≫ (ρ_ L).inv := by
    rw [← cancel_epi Δ[L], IsIso.hom_inv_id_assoc, comul_counit]
  rw [h]; infer_instance

/-- The counit `ε[L]` of an idempotent comonoid `L` is an idempotent counit arrow. -/
instance instIsIdempotentCounitCounit (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    IsIdempotentCounit ε[L] := ⟨inferInstance, inferInstance⟩

/-- For an idempotent comonoid `L`, `(ε[L] ▷ L) ≫ (λ_ L).hom = inv Δ[L]`. -/
@[reassoc]
theorem counit_whiskerRight_leftUnitor_hom (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    (ε[L] ▷ L) ≫ (λ_ L).hom = inv Δ[L] := by
  rw [← cancel_epi Δ[L], counit_comul_assoc, Iso.inv_hom_id, IsIso.hom_inv_id]

/-- For an idempotent comonoid `L`, `(L ◁ ε[L]) ≫ (ρ_ L).hom = inv Δ[L]`. -/
@[reassoc]
theorem whiskerLeft_counit_rightUnitor_hom (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    (L ◁ ε[L]) ≫ (ρ_ L).hom = inv Δ[L] := by
  rw [← cancel_epi Δ[L], comul_counit_assoc, Iso.inv_hom_id, IsIso.hom_inv_id]

/-- Left and right counit-elimination maps coincide on any idempotent comonoid `L`. -/
theorem counit_whiskerRight_leftUnitor_hom_eq (L : C) [ComonObj L] [IsIdempotentComonObj L] :
    (ε[L] ▷ L) ≫ (λ_ L).hom = (L ◁ ε[L]) ≫ (ρ_ L).hom :=
  (counit_whiskerRight_leftUnitor_hom L).trans (whiskerLeft_counit_rightUnitor_hom L).symm

/-- A morphism `g : N ⟶ L` from any comonoid `N` into an idempotent comonoid `L` is a comonoid
morphism if and only if `g ≫ ε[L] = ε[N]`. -/
theorem isComonHom_iff_comp_counit {N L : C} [ComonObj N] [ComonObj L] [IsIdempotentComonObj L]
    (g : N ⟶ L) : IsComonHom g ↔ g ≫ ε[L] = ε[N] where
  mp h := h.hom_counit
  mpr hg := by
    let _ : MonObj (op L) := Comon.ComonToMonOpOpObjMon (.mk L)
    let _ : MonObj (op N) := Comon.ComonToMonOpOpObjMon (.mk N)
    have : IsIdempotentMonObj (op L) :=
      (Comon.isIdempotentMonObj_comonToMonOpOpObj_iff (.mk L)).mpr inferInstance
    have hOp : IsMonHom g.op := (MonObj.isMonHom_iff_one_comp g.op).mpr (congrArg Quiver.Hom.op hg)
    exact ⟨hg, Quiver.Hom.op_inj hOp.mul_hom⟩

/-- Morphism rigidity: between any comonoid `N` and an idempotent comonoid `L`, there exists at most
one comonoid morphism `N ⟶ L`. -/
theorem comon_hom_eq {N L : C} [ComonObj N] [ComonObj L] [IsIdempotentComonObj L]
    (f g : N ⟶ L) [IsComonHom f] [IsComonHom g] : f = g := by
  let _ : MonObj (op L) := Comon.ComonToMonOpOpObjMon (.mk L)
  let _ : MonObj (op N) := Comon.ComonToMonOpOpObjMon (.mk N)
  have : IsIdempotentMonObj (op L) :=
    (Comon.isIdempotentMonObj_comonToMonOpOpObj_iff (.mk L)).mpr inferInstance
  have hf : IsMonHom f.op := (MonObj.isMonHom_iff_one_comp f.op).mpr
    (congrArg Quiver.Hom.op (IsComonHom.hom_counit f))
  have hg : IsMonHom g.op := (MonObj.isMonHom_iff_one_comp g.op).mpr
    (congrArg Quiver.Hom.op (IsComonHom.hom_counit g))
  exact Quiver.Hom.op_inj (MonObj.mon_hom_eq f.op g.op)

end ComonObj

namespace Comon

/-- For any `N : Comon C` and any idempotent comonoid `M : Comon C` (e.g. `Comon.mk L`), `N ⟶ M` is
a subsingleton. -/
instance instSubsingletonHom {N M : Comon C} [IsIdempotentComonObj M.X] :
    Subsingleton (N ⟶ M) :=
  ⟨fun f g ↦ Comon.ext (ComonObj.comon_hom_eq f.hom g.hom)⟩

end Comon

namespace IsIdempotentComonObj

/-- In a braided monoidal category, every idempotent comonoid object is cocommutative. -/
instance instIsCommComonObj [BraidedCategory C] (L : C) [ComonObj L]
    [IsIdempotentComonObj L] : IsCommComonObj L where
  comul_comm := by
    let _ : MonObj (op L) := Comon.ComonToMonOpOpObjMon (.mk L)
    have : IsIdempotentMonObj (op L) :=
      (Comon.isIdempotentMonObj_comonToMonOpOpObj_iff (.mk L)).mpr inferInstance
    exact Quiver.Hom.op_inj (IsCommMonObj.mul_comm (X := op L))

end IsIdempotentComonObj

namespace IsIdempotentCounit

/-- Automatic left-right counit coherence for an idempotent counit arrow `c : L ⟶ 𝟙_ C`:
`(c ▷ L) ≫ (λ_ L).hom = (L ◁ c) ≫ (ρ_ L).hom`. -/
theorem whiskerRight_leftUnitor_hom_eq {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] :
    (c ▷ L) ≫ (λ_ L).hom = (L ◁ c) ≫ (ρ_ L).hom := by
  have : IsIdempotentUnit c.op := (isIdempotentUnit_op_iff_isIdempotentCounit c).mpr inferInstance
  exact Quiver.Hom.op_inj (IsIdempotentUnit.leftUnitor_inv_whiskerRight_eq (C := Cᵒᵖ) c.op)

/-- Promotion of an idempotent counit arrow `c : L ⟶ 𝟙_ C` to an internal comonoid structure on `L`
with counit `c` and comultiplication `(λ_ L).inv ≫ inv (c ▷ L)`. -/
@[instance_reducible]
noncomputable def comonObj {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] : ComonObj L where
  counit := c
  comul := (λ_ L).inv ≫ inv (c ▷ L)
  counit_comul := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  comul_counit := by
    have hlr : (λ_ L).inv ≫ inv (c ▷ L) = (ρ_ L).inv ≫ inv (L ◁ c) := by
      rw [← cancel_mono ((c ▷ L) ≫ (λ_ L).hom), Category.assoc, IsIso.inv_hom_id_assoc,
        Iso.inv_hom_id, whiskerRight_leftUnitor_hom_eq c, Category.assoc, IsIso.inv_hom_id_assoc,
        Iso.inv_hom_id]
    rw [hlr, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  comul_assoc := by
    have : IsIdempotentUnit c.op := (isIdempotentUnit_op_iff_isIdempotentCounit c).mpr inferInstance
    let cOp : ComonObj L :=
      Comon.MonOpOpToComonObjComon (@Mon.mk Cᵒᵖ _ _ (op L) (IsIdempotentUnit.monObj c.op))
    have hcomul : (λ_ L).inv ≫ inv (c ▷ L) = cOp.comul := by
      rw [← cancel_mono (c ▷ L), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact cOp.counit_comul.symm
    rw [hcomul]; exact cOp.comul_assoc

/-- The counit morphism of `IsIdempotentCounit.comonObj c` is `c`. -/
@[simp]
theorem comonObj_counit {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] :
    (comonObj c).counit = c := rfl

/-- The comultiplication morphism of `IsIdempotentCounit.comonObj c` is
`(λ_ L).inv ≫ inv (c ▷ L)`. -/
@[simp]
theorem comonObj_comul {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] :
    (comonObj c).comul = (λ_ L).inv ≫ inv (c ▷ L) := rfl

/-- The promoted comonoid structure `IsIdempotentCounit.comonObj c` is idempotent. -/
theorem isIdempotentComonObj {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] :
    @IsIdempotentComonObj C _ _ L (comonObj c) :=
  let _ : ComonObj L := comonObj c; ⟨by change IsIso ((λ_ L).inv ≫ inv (c ▷ L)); infer_instance⟩

/-- Uniqueness of promotion: any comonoid structure `m` on `L` with `m.counit = c` equals
`IsIdempotentCounit.comonObj c`. -/
theorem eq_comonObj {L : C} (c : L ⟶ 𝟙_ C) [IsIdempotentCounit c] (m : ComonObj L)
    (hcounit : m.counit = c) : m = comonObj c :=
  ComonObj.ext m (comonObj c) <| by
    rw [comonObj_comul, ← cancel_mono (c ▷ L), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← hcounit, m.counit_comul]

end IsIdempotentCounit

end IdempotentComonObj

/-! ### 4. Modules over idempotent monoids and localization -/

section ModulesOverIdempotentMonoids

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonObj

/-- Given an internal monoid `A` in `C`, `M : C` is left `A`-local if `η[A] ▷ M : 𝟙_ C ⊗ M ⟶ A ⊗ M`
is an isomorphism in `C`. -/
def IsLeftLocal (A : C) [MonObj A] : ObjectProperty C := fun M ↦ IsIso (η[A] ▷ M)

/-- Definitional unfolding of `MonObj.IsLeftLocal A M` as `IsIso (η[A] ▷ M)`. -/
theorem isLeftLocal_def (A : C) [MonObj A] (M : C) : IsLeftLocal A M = IsIso (η[A] ▷ M) := rfl

/-- `M` is left `A`-local if and only if `η[A] ▷ M` is an isomorphism. -/
@[simp, grind =]
theorem isLeftLocal_iff (A : C) [MonObj A] (M : C) : IsLeftLocal A M ↔ IsIso (η[A] ▷ M) := Iff.rfl

/-- Left `A`-locality is invariant under isomorphism in `C`. -/
theorem IsLeftLocal.of_iso {A : C} [MonObj A] {M N : C} (hM : IsLeftLocal A M) (e : M ≅ N) :
    IsLeftLocal A N := by
  rw [isLeftLocal_iff] at hM ⊢
  have heq : η[A] ▷ N = (𝟙_ C ◁ e.inv) ≫ (η[A] ▷ M) ≫ (A ◁ e.hom) := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rw [heq]; infer_instance

end MonObj

namespace ModObj

/-- For an idempotent monoid `A` and any left `A`-module `M`, `η[A] ▷ M` is an isomorphism with
two-sided inverse `γ[A, M] ≫ (λ_ M).inv`. -/
instance instIsIsoOneWhiskerRightOfModObj (A M : C) [MonObj A] [IsIdempotentMonObj A]
    [ModObj A M] : IsIso (η[A] ▷ M) :=
  ⟨⟨γ[A, M] ≫ (λ_ M).inv, by rw [one_smul_self_assoc, Iso.hom_inv_id], by
    calc
      (γ[A, M] ≫ (λ_ M).inv) ≫ (η[A] ▷ M)
        = (λ_ (A ⊗ M)).inv ≫ ((𝟙_ C) ◁ γ[A, M]) ≫ (η[A] ▷ M) := by
            rw [Category.assoc, leftUnitor_inv_naturality_assoc]; rfl
      _ = (λ_ (A ⊗ M)).inv ≫ (η[A] ▷ (A ⊗ M)) ≫ (A ◁ γ[A, M]) := by rw [whisker_exchange]
      _ = (((λ_ A).inv ≫ (η[A] ▷ A)) ▷ M) ≫ (α_ A A M).hom ≫ (A ◁ γ[A, M]) := by
            rw [leftUnitor_tensor_inv_assoc, ← associator_naturality_left_assoc,
              comp_whiskerRight_assoc]
      _ = (((ρ_ A).inv ≫ (A ◁ η[A])) ▷ M) ≫ (α_ A A M).hom ≫ (A ◁ γ[A, M]) := by
            rw [MonObj.leftUnitor_inv_one_whiskerRight_eq A]
      _ = ((ρ_ A).inv ▷ M) ≫ (α_ A (𝟙_ C) M).hom ≫ (A ◁ ((η[A] ▷ M) ≫ γ[A, M])) := by
            rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, whiskerLeft_comp]
      _ = 𝟙 (A ⊗ M) := by
            rw [one_smul_self, triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]⟩⟩

/-- Every left `A`-module `M` in `C` over an idempotent monoid `A` is left `A`-local. -/
theorem isLeftLocal (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    MonObj.IsLeftLocal A M := inferInstanceAs (IsIso (η[A] ▷ M))

/-- On any left `A`-module `M` over an idempotent monoid `A`,
`inv (η[A] ▷ M) = γ[A, M] ≫ (λ_ M).inv`. -/
theorem inv_one_whiskerRight_eq (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    inv (η[A] ▷ M) = γ[A, M] ≫ (λ_ M).inv :=
  (IsIso.eq_inv_of_hom_inv_id (by rw [one_smul_self_assoc, Iso.hom_inv_id])).symm

/-- On any left `A`-module `M` over an idempotent monoid `A`,
`γ[A, M] = inv (η[A] ▷ M) ≫ (λ_ M).hom`. -/
theorem smul_eq_inv_one_whiskerRight (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    γ[A, M] = inv (η[A] ▷ M) ≫ (λ_ M).hom := by
  rw [inv_one_whiskerRight_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Over an idempotent monoid `A`, the action map `γ[A, M] : A ⊗ M ⟶ M` is an isomorphism. -/
instance instIsIsoSmulOfIsIdempotentMonObj (A M : C) [MonObj A] [IsIdempotentMonObj A]
    [ModObj A M] : IsIso γ[A, M] := by rw [smul_eq_inv_one_whiskerRight A M]; infer_instance

/-- Over an idempotent monoid `A`, an object `M : C` admits at most one left `A`-module
structure. -/
instance instSubsingletonOfIdempotent (A M : C) [MonObj A] [IsIdempotentMonObj A] :
    Subsingleton (ModObj A M) where
  allEq m₁ m₂ := by
    apply ModObj.ext
    have h₁ := @smul_eq_inv_one_whiskerRight C _ _ A M _ _ m₁
    have h₂ := @smul_eq_inv_one_whiskerRight C _ _ A M _ _ m₂
    have hinv : @inv C _ _ _ (η[A] ▷ M) (@instIsIsoOneWhiskerRightOfModObj C _ _ A M _ _ m₁) =
        @inv C _ _ _ (η[A] ▷ M) (@instIsIsoOneWhiskerRightOfModObj C _ _ A M _ _ m₂) := by congr 1
    rw [h₁, h₂, hinv]

end ModObj

/-- Conversely, every left `A`-local object `M : C` over an idempotent monoid `A` carries a
canonical left `A`-module structure `smul = inv (η[A] ▷ M) ≫ (λ_ M).hom`. -/
@[instance_reducible]
noncomputable def MonObj.IsLeftLocal.modObj {A M : C} [MonObj A] [IsIdempotentMonObj A]
    (hM : MonObj.IsLeftLocal A M) : ModObj A M where
  smul := @inv C _ _ _ (η[A] ▷ M) hM ≫ (λ_ M).hom
  one_smul := by have : IsIso (η[A] ▷ M) := hM; exact IsIso.hom_inv_id_assoc _ _
  mul_smul := by
    have : IsIso (η[A] ▷ M) := hM
    let g : A ⊗ M ⟶ M := inv (η[A] ▷ M) ≫ (λ_ M).hom
    have hg : (η[A] ▷ M) ≫ g = (λ_ M).hom := IsIso.hom_inv_id_assoc _ _
    change (μ[A] ▷ M) ≫ g = (α_ A A M).hom ≫ (A ◁ g) ≫ g
    rw [← cancel_epi (inv μ[A] ▷ M), ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp, ← MonObj.leftUnitor_inv_one_whiskerRight A, comp_whiskerRight_assoc,
      associator_naturality_left_assoc, ← leftUnitor_tensor_inv_assoc,
      ← whisker_exchange_assoc, hg, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The action map of `hM.modObj` is `inv (η[A] ▷ M) ≫ (λ_ M).hom`. -/
theorem MonObj.IsLeftLocal.modObj_smul {A M : C} [MonObj A] [IsIdempotentMonObj A]
    (hM : MonObj.IsLeftLocal A M) :
    (hM.modObj).smul = @inv C _ _ _ (η[A] ▷ M) hM ≫ (λ_ M).hom := rfl

/-- Over an idempotent monoid `A`, every morphism `f : M ⟶ N` in `C` between left `A`-modules is
automatically an `A`-module morphism. -/
instance instIsModHomOfIdempotent {A M N : C} [MonObj A] [IsIdempotentMonObj A]
    [ModObj A M] [ModObj A N] (f : M ⟶ N) : IsModHom A f where
  smul_hom := by
    change γ[A, M] ≫ f = (A ◁ f) ≫ γ[A, N]
    rw [← cancel_epi (η[A] ▷ M), ModObj.one_smul_self_assoc, ← whisker_exchange_assoc,
      ModObj.one_smul_self, leftUnitor_naturality]

namespace Mod

/-- For an idempotent monoid `A`, `Mod.forget A : Mod C A ⥤ C` is fully faithful. -/
def fullyFaithfulForgetOfIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (Mod.forget (D := C) A).FullyFaithful where
  preimage {M N} f :=
    Hom.mk' f (instIsModHomOfIdempotent (A := A) (M := M.X) (N := N.X) f).smul_hom

/-- The underlying morphism of `(fullyFaithfulForgetOfIdempotent A).preimage f` is `f`. -/
@[simp]
theorem fullyFaithfulForgetOfIdempotent_preimage_hom (A : C) [MonObj A] [IsIdempotentMonObj A]
    {M N : Mod C A} (f : (Mod.forget (D := C) A).obj M ⟶ (Mod.forget (D := C) A).obj N) :
    ((fullyFaithfulForgetOfIdempotent A).preimage f).hom = f := rfl

/-- For an idempotent monoid `A`, `Mod.forget A : Mod C A ⥤ C` is full. -/
instance instFullForgetOfIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (Mod.forget (D := C) A).Full := (fullyFaithfulForgetOfIdempotent A).full

/-- For an idempotent monoid `A`, `Mod.forget A : Mod C A ⥤ C` is faithful. -/
instance instFaithfulForgetOfIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (Mod.forget (D := C) A).Faithful := (fullyFaithfulForgetOfIdempotent A).faithful

/-- For an idempotent monoid `A`, the essential image of `Mod.forget A : Mod C A ⥤ C` is
`MonObj.IsLeftLocal A`. -/
@[simp]
theorem essImage_forget_of_isIdempotentMonObj (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (Mod.forget (D := C) A).essImage = MonObj.IsLeftLocal A := by
  ext M
  refine ⟨fun ⟨N, ⟨e⟩⟩ ↦ (ModObj.isLeftLocal A N.X).of_iso e, fun hM ↦ ?_⟩
  let _ : ModObj A M := hM.modObj
  exact ⟨⟨M⟩, ⟨Iso.refl M⟩⟩

/-- Categorical equivalence `Mod C A ≌ (MonObj.IsLeftLocal A).FullSubcategory`. -/
noncomputable def equivLeftLocalSubcategory (A : C) [MonObj A] [IsIdempotentMonObj A] :
    Mod C A ≌ (MonObj.IsLeftLocal A).FullSubcategory where
  functor := { obj M := ⟨M.X, ModObj.isLeftLocal A M.X⟩, map f := ObjectProperty.homMk f.hom }
  inverse :=
    { obj X := let _ : ModObj A X.obj := X.property.modObj; ⟨X.obj⟩
      map {X Y} f :=
        let _ : ModObj A X.obj := X.property.modObj
        let _ : ModObj A Y.obj := Y.property.modObj
        ⟨f.hom⟩ }
  unitIso := NatIso.ofComponents
    (fun M ↦
      let _ : ModObj A M.X := (ModObj.isLeftLocal A M.X).modObj
      { hom := ⟨𝟙 M.X⟩, inv := ⟨𝟙 M.X⟩, hom_inv_id := by ext; simp
        inv_hom_id := by apply Mod.hom_ext; change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X; simp })
    (by intro M N f; ext; simp)
  counitIso := NatIso.ofComponents
    (fun X ↦ (MonObj.IsLeftLocal A).isoMk (Iso.refl X.obj)) (by intro X Y f; ext; simp)

end Mod

/-- Adjunction exhibiting `(MonObj.IsLeftLocal A).FullSubcategory` as a reflective subcategory of
`C` via `TauCeti.freeModAdjunction A`. -/
noncomputable def MonObj.leftLocalReflectorAdjunction (A : C) [MonObj A] [IsIdempotentMonObj A] :
    (TauCeti.freeMod A ⋙ (Mod.equivLeftLocalSubcategory A).functor) ⊣ (MonObj.IsLeftLocal A).ι :=
  (TauCeti.freeModAdjunction A).comp (Mod.equivLeftLocalSubcategory A).toAdjunction

end ModulesOverIdempotentMonoids

end CategoryTheory

/-! ### 5. Separation witnesses in `ModuleCat ℤ` -/

namespace ModuleCat

open CategoryTheory MonoidalCategory MonObj
open scoped MonObj TensorProduct

/-- Internal monoid structure on `ModuleCat.of ℤ (ZMod 2)` induced by the quotient ring `ℤ/2ℤ`. -/
@[instance_reducible]
noncomputable def zmodTwoMonObj : MonObj (ModuleCat.of ℤ (ZMod 2)) :=
  MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (ZMod 2))

/-- Nontriviality of the underlying carrier `ModuleCat.of ℤ (ZMod 2)`. -/
scoped instance instNontrivialZModTwo : Nontrivial (ModuleCat.of ℤ (ZMod 2)) :=
  inferInstanceAs (Nontrivial (ZMod 2))

attribute [local instance] zmodTwoMonObj in
/-- `ModuleCat.of ℤ (ZMod 2)` is an idempotent internal monoid in `ModuleCat ℤ`. -/
theorem isIdempotentMonObj_zmodTwo : IsIdempotentMonObj (ModuleCat.of ℤ (ZMod 2)) := by
  let Z2 := ModuleCat.of ℤ (ZMod 2)
  refine ⟨⟨⟨(λ_ Z2).inv ≫ (η[Z2] ▷ Z2), ?_,
    by rw [Category.assoc, MonObj.one_mul, Iso.inv_hom_id]⟩⟩⟩
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x : ZMod 2) (y : ZMod 2)
  change ((1 : ZMod 2) ⊗ₜ[ℤ] (x * y) : ZMod 2 ⊗[ℤ] ZMod 2) = x ⊗ₜ[ℤ] y
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  · rw [zero_mul, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  · rw [_root_.one_mul]

/-- `ModuleCat.of ℤ (ZMod 2)` is not isomorphic in `ModuleCat ℤ` to `𝟙_ (ModuleCat ℤ)`. -/
theorem isEmpty_zmodTwo_iso_unit : IsEmpty (ModuleCat.of ℤ (ZMod 2) ≅ 𝟙_ (ModuleCat ℤ)) := by
  refine ⟨fun e ↦ ?_⟩
  have h2 : (e.inv ≫ e.hom) (2 : ℤ) = (2 : ℤ) := by simp
  have hz : e.inv (2 : ℤ) = 0 := by
    have hsplit : (2 : ℤ) = 1 + 1 := rfl
    rw [hsplit, map_add]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (e.inv (1 : ℤ))
  rw [ModuleCat.comp_apply, hz, map_zero] at h2
  change (0 : ℤ) = 2 at h2; omega

/-- Internal monoid structure on `ModuleCat.of ℤ (ℤ × ℤ)` induced by coordinatewise multiplication
on `ℤ × ℤ`. -/
@[instance_reducible]
noncomputable def intProdMonObj : MonObj (ModuleCat.of ℤ (ℤ × ℤ)) :=
  MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (ℤ × ℤ))

/-- Nontriviality of the underlying carrier `ModuleCat.of ℤ (ℤ × ℤ)`. -/
scoped instance instNontrivialIntProd : Nontrivial (ModuleCat.of ℤ (ℤ × ℤ)) :=
  inferInstanceAs (Nontrivial (ℤ × ℤ))

attribute [local instance] intProdMonObj in
/-- `ModuleCat.of ℤ (ℤ × ℤ)` with coordinatewise multiplication is not an idempotent internal
monoid in `ModuleCat ℤ`. -/
theorem not_isIdempotentMonObj_intProd : ¬ IsIdempotentMonObj (ModuleCat.of ℤ (ℤ × ℤ)) := by
  intro ⟨hIso⟩
  let P := ModuleCat.of ℤ (ℤ × ℤ)
  let t : (P ⊗ P : ModuleCat ℤ) := ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ)
  have hmul : μ[P] t = 0 := by change ((1, 0) : ℤ × ℤ) * (0, 1) = (0, 0); ext <;> simp
  have ht0 : t = 0 := by
    have hid := congr(($((asIso μ[P]).hom_inv_id)) t)
    change inv μ[P] (μ[P] t) = t at hid
    rw [hmul, map_zero] at hid; exact hid.symm
  let bil : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun a b ↦ a.1 * b.2)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ _root_.mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)
  have h1 : TensorProduct.lift bil t = 1 := by simp [t, bil]
  rw [ht0, map_zero] at h1; omega

end ModuleCat
