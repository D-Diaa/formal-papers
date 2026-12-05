module

public import PaperLib.CategoryTheory.Bicategory.WalkingMonad
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.FiniteBijection

/-!
# Strict Monoidal Functors and Free Strict Symmetric Monoidal Categories

This module develops strict monoidal functors (`CategoryTheory.Functor.StrictMonoidal`), proves
strictness of `TauCeti.FiniteBijection`, constructs the free strict symmetric monoidal category
`CategoryTheory.FreeSymMonCat C` on a generating type `C` together with its braided strict monoidal
equivalence to `TauCeti.FiniteBijection` when `C` is a singleton, and establishes covariant
functoriality `CategoryTheory.FreeSymMonCat.map` along functions `C → D` together with concrete
nontriviality and separation witnesses.

## Main declarations

* `CategoryTheory.Functor.StrictMonoidal`,
  `CategoryTheory.Functor.StrictMonoidal.coreMonoidalOfEq`: strict monoidal functors preserving
  tensor products and the unit strictly on objects with equality-transport structure maps.
* `CategoryTheory.finiteBijection_strict`,
  `CategoryTheory.FreeSymMonCat.instStrictFiniteBijection`: strictness of
  `TauCeti.FiniteBijection`.
* `CategoryTheory.FreeSymMonCat`, `CategoryTheory.FreeSymMonCat.Hom`,
  `CategoryTheory.FreeSymMonCat.of`, `CategoryTheory.FreeSymMonCat.braiding`: the free strict
  symmetric monoidal category on a type `C`, with `Groupoid`, `MonoidalCategory`,
  `MonoidalCategory.Strict`, and `SymmetricCategory` instances.
* `CategoryTheory.FreeSymMonCat.toFiniteBijectionFunctor`,
  `CategoryTheory.FreeSymMonCat.ofFiniteBijectionFunctor`,
  `CategoryTheory.FreeSymMonCat.equivFiniteBijectionOfUnique`,
  `CategoryTheory.FreeSymMonCat.equivFiniteBijection`: braided strict monoidal equivalence between
  `FreeSymMonCat α` (`[Unique α]`, in particular `PUnit.{1}`) and `TauCeti.FiniteBijection`.
* `CategoryTheory.FreeSymMonCat.map`, `CategoryTheory.FreeSymMonCat.map_id`,
  `CategoryTheory.FreeSymMonCat.map_comp`: strict symmetric monoidal functoriality in `C`.
* `CategoryTheory.FreeSymMonCat.swapBoolIso`,
  `CategoryTheory.FreeSymMonCat.exists_ne_id_end_pair`,
  `CategoryTheory.FreeSymMonCat.isEmpty_hom_of_ne`: concrete non-degeneracy and separation
  witnesses.

## References

* A. Joyal and R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), 20–78.
-/

public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory

universe v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Strict Monoidal Functors and Strictness of `TauCeti.FiniteBijection` -/

section StrictMonoidalFunctor

/-- A monoidal functor `F : C ⥤ D` is strict monoidal if it preserves the monoidal unit and
tensor products strictly on objects, and its unit and tensor comparison morphisms `ε` and `μ` are
canonical equality-transport morphisms. -/
class Functor.StrictMonoidal {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] : Prop where
  /-- `F` preserves the monoidal unit strictly on objects. -/
  map_tensorUnit : F.obj (𝟙_ C) = 𝟙_ D
  /-- `F` preserves tensor products strictly on objects. -/
  map_tensorObj : ∀ X Y : C, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- The unit laxator `ε F` is equality transport along `map_tensorUnit.symm`. -/
  ε_eqToHom : Functor.LaxMonoidal.ε F = eqToHom map_tensorUnit.symm
  /-- The tensorator `μ F X Y` is equality transport along `(map_tensorObj X Y).symm`. -/
  μ_eqToHom : ∀ X Y : C, Functor.LaxMonoidal.μ F X Y = eqToHom (map_tensorObj X Y).symm

namespace Functor.StrictMonoidal

section Lemmas

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- For a strict monoidal functor `F`, the oplax unit map `η F` is `eqToHom map_tensorUnit`. -/
@[reassoc]
theorem η_eqToHom (F : C ⥤ D) [F.Monoidal] [F.StrictMonoidal] :
    Functor.OplaxMonoidal.η F = eqToHom (map_tensorUnit (F := F)) := by
  rw [← Category.id_comp (eqToHom (map_tensorUnit (F := F))), ← Functor.Monoidal.η_ε (F := F),
    Category.assoc, ε_eqToHom, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- For a strict monoidal functor `F`, `δ F X Y` is `eqToHom (map_tensorObj X Y)`. -/
@[reassoc]
theorem δ_eqToHom (F : C ⥤ D) [F.Monoidal] [F.StrictMonoidal] (X Y : C) :
    Functor.OplaxMonoidal.δ F X Y = eqToHom (map_tensorObj (F := F) X Y) := by
  rw [← Category.id_comp (eqToHom (map_tensorObj (F := F) X Y)),
    ← Functor.Monoidal.δ_μ (F := F) X Y, Category.assoc, μ_eqToHom, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- Strict monoidal functors send `f ⊗ₘ g` to `F.map f ⊗ₘ F.map g` conjugated by `eqToHom`. -/
theorem map_tensor_eq (F : C ⥤ D) [F.Monoidal] [F.StrictMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⊗ₘ g) = eqToHom (map_tensorObj (F := F) X₁ X₂) ≫ (F.map f ⊗ₘ F.map g) ≫
      eqToHom (map_tensorObj (F := F) Y₁ Y₂).symm := by
  rw [Functor.Monoidal.map_tensor, δ_eqToHom, μ_eqToHom]

/-- Strict monoidal functors send `X ◁ g` to `F.obj X ◁ F.map g` conjugated by `eqToHom`. -/
theorem map_whiskerLeft_eq (F : C ⥤ D) [F.Monoidal] [F.StrictMonoidal]
    (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    F.map (X ◁ g) = eqToHom (map_tensorObj (F := F) X Y₁) ≫ (F.obj X ◁ F.map g) ≫
      eqToHom (map_tensorObj (F := F) X Y₂).symm := by
  rw [Functor.Monoidal.map_whiskerLeft, δ_eqToHom, μ_eqToHom]

/-- Strict monoidal functors send `f ▷ Y` to `F.map f ▷ F.obj Y` conjugated by `eqToHom`. -/
theorem map_whiskerRight_eq (F : C ⥤ D) [F.Monoidal] [F.StrictMonoidal]
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    F.map (f ▷ Y) = eqToHom (map_tensorObj (F := F) X₁ Y) ≫ (F.map f ▷ F.obj Y) ≫
      eqToHom (map_tensorObj (F := F) X₂ Y).symm := by
  rw [Functor.Monoidal.map_whiskerRight, δ_eqToHom, μ_eqToHom]

/-- Strict braided monoidal functors send `(β_ X Y).hom` to `(β_ (F.obj X) (F.obj Y)).hom`
conjugated by `eqToHom`. -/
theorem map_braiding_eq {C' : Type u₁} {D' : Type u₂}
    [Category.{v₁} C'] [Category.{v₂} D'] [MonoidalCategory C'] [MonoidalCategory D']
    [BraidedCategory C'] [BraidedCategory D']
    (F : C' ⥤ D') [F.Braided] [F.StrictMonoidal] (X Y : C') :
    F.map (β_ X Y).hom = eqToHom (map_tensorObj (F := F) X Y) ≫
      (β_ (F.obj X) (F.obj Y)).hom ≫ eqToHom (map_tensorObj (F := F) Y X).symm := by
  rw [Functor.map_braiding, δ_eqToHom, μ_eqToHom]

/-- The identity functor `𝟭 C` is strict monoidal. -/
instance id : (𝟭 C).StrictMonoidal where
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

/-- The composition of two strict monoidal functors is strict monoidal. -/
instance comp (F : C ⥤ D) (G : D ⥤ E)
    [F.Monoidal] [G.Monoidal] [F.StrictMonoidal] [G.StrictMonoidal] :
    (F ⋙ G).StrictMonoidal where
  map_tensorUnit := (congrArg G.obj (map_tensorUnit (F := F))).trans (map_tensorUnit (F := G))
  map_tensorObj X Y := (congrArg G.obj (map_tensorObj (F := F) X Y)).trans
    (map_tensorObj (F := G) (F.obj X) (F.obj Y))
  ε_eqToHom := by
    change Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F) = _
    rw [ε_eqToHom (F := G), ε_eqToHom (F := F), eqToHom_map, eqToHom_trans]
  μ_eqToHom X Y := by
    change Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y) ≫ G.map (Functor.LaxMonoidal.μ F X Y) = _
    rw [μ_eqToHom (F := G), μ_eqToHom (F := F), eqToHom_map, eqToHom_trans]

/-- Two `Functor.Monoidal` structures on `F` that are both `StrictMonoidal` are equal. -/
theorem ext (F : C ⥤ D) {m₁ m₂ : F.Monoidal}
    (h₁ : @StrictMonoidal _ _ _ _ _ _ F m₁) (h₂ : @StrictMonoidal _ _ _ _ _ _ F m₂) :
    m₁ = m₂ := by
  apply Functor.Monoidal.toLaxMonoidal_injective; apply Functor.LaxMonoidal.ext
  · rw [@ε_eqToHom _ _ _ _ _ _ F m₁ h₁, @ε_eqToHom _ _ _ _ _ _ F m₂ h₂]
  · ext X Y; rw [@μ_eqToHom _ _ _ _ _ _ F m₁ h₁ X Y, @μ_eqToHom _ _ _ _ _ _ F m₂ h₂ X Y]

/-- Construct `F.CoreMonoidal` for a functor `F : C ⥤ D` between strict monoidal categories that
preserves the unit and tensor product strictly on objects and commutes with whiskers via
`eqToHom`. -/
@[expose] def coreMonoidalOfEq [MonoidalCategory.Strict C] [MonoidalCategory.Strict D]
    (F : C ⥤ D) (hUnit : F.obj (𝟙_ C) = 𝟙_ D)
    (hTensor : ∀ X Y : C, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y)
    (hLeft : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
      F.map f ▷ F.obj Z ≫ eqToHom (hTensor Y Z).symm =
        eqToHom (hTensor X Z).symm ≫ F.map (f ▷ Z))
    (hRight : ∀ {X Y : C} (Z : C) (f : X ⟶ Y),
      F.obj Z ◁ F.map f ≫ eqToHom (hTensor Z Y).symm =
        eqToHom (hTensor Z X).symm ≫ F.map (Z ◁ f)) : F.CoreMonoidal where
  εIso := eqToIso hUnit.symm
  μIso X Y := eqToIso (hTensor X Y).symm
  μIso_hom_natural_left f X' := hLeft f X'
  μIso_hom_natural_right X' f := hRight X' f
  associativity X Y Z := by
    simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom]
    rw [congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso X Y Z),
      congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso (F.obj X) (F.obj Y) (F.obj Z)),
      eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans,
      eqToHom_trans]
  left_unitality X := by
    simp only [eqToIso.hom, eqToHom_whiskerRight]
    rw [congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso X),
      congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso (F.obj X)),
      eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_trans, eqToHom_trans]
  right_unitality X := by
    simp only [eqToIso.hom, whiskerLeft_eqToHom]
    rw [congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso X),
      congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso (F.obj X)),
      eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_trans, eqToHom_trans]

end Lemmas

end Functor.StrictMonoidal

private lemma finiteBijection_eqToHom_toEquiv {n m : TauCeti.FiniteBijection} (h : n = m) :
    (eqToHom h).toEquiv = finCongr (congrArg TauCeti.FiniteBijection.len h) := by subst h; rfl

/-- `TauCeti.FiniteBijection` is a strict monoidal category under block sum. -/
theorem finiteBijection_strict : MonoidalCategory.Strict TauCeti.FiniteBijection where
  tensorUnit_tensorObj X := TauCeti.FiniteBijection.ext (Nat.zero_add X.len)
  tensorObj_tensorUnit X := TauCeti.FiniteBijection.ext (Nat.add_zero X.len)
  tensorObj_assoc X Y Z := TauCeti.FiniteBijection.ext (Nat.add_assoc X.len Y.len Z.len)
  leftUnitor_eqToIso X := Iso.ext <| TauCeti.FiniteBijection.Hom.ext <| by
    rw [TauCeti.FiniteBijection.toEquiv_leftUnitor_hom, eqToIso.hom,
      finiteBijection_eqToHom_toEquiv]
  rightUnitor_eqToIso X := Iso.ext <| TauCeti.FiniteBijection.Hom.ext <| by
    rw [TauCeti.FiniteBijection.toEquiv_rightUnitor_hom, eqToIso.hom,
      finiteBijection_eqToHom_toEquiv]
  associator_eqToIso X Y Z := Iso.ext <| TauCeti.FiniteBijection.Hom.ext <| by
    rw [TauCeti.FiniteBijection.toEquiv_associator_hom, eqToIso.hom,
      finiteBijection_eqToHom_toEquiv]

end StrictMonoidalFunctor

/-! ### 2. The Free Strict Symmetric Monoidal Category `FreeSymMonCat` -/

/-- Objects of the free strict symmetric monoidal category on a type `C`, represented as finite
lists of elements of `C`. -/
@[ext]
structure FreeSymMonCat (C : Type u) : Type u where
  /-- Construct an object of `FreeSymMonCat C` from a list of elements of `C`. -/
  mk ::
  /-- The underlying list of objects in `C`. -/
  toList : List C

namespace FreeSymMonCat

/-- Scoped strict monoidal instance for `TauCeti.FiniteBijection`. -/
scoped instance instStrictFiniteBijection :
    MonoidalCategory.Strict TauCeti.FiniteBijection := finiteBijection_strict

section Basic

variable {C : Type u}

@[simp] theorem mk_toList (xs : FreeSymMonCat C) : mk xs.toList = xs := rfl

/-- The generating object `[c]` in `FreeSymMonCat C` associated to `c : C`. -/
@[expose] def of (c : C) : FreeSymMonCat C := mk [c]

/-- Definitional unfolding of `FreeSymMonCat.of`. -/
theorem of_def (c : C) : of c = mk [c] := rfl

@[simp] theorem of_toList (c : C) : (of c).toList = [c] := rfl

/-- The unit object `[]` in `FreeSymMonCat C`. -/
@[expose] def unit : FreeSymMonCat C := mk []

/-- Definitional unfolding of `FreeSymMonCat.unit`. -/
theorem unit_def : (unit : FreeSymMonCat C) = mk [] := rfl

@[simp] theorem unit_toList : (unit : FreeSymMonCat C).toList = [] := rfl

instance : Inhabited (FreeSymMonCat C) := ⟨unit⟩

/-- A morphism `xs ⟶ ys` in `FreeSymMonCat C` is a bijection between position indices
`Fin xs.toList.length ≃ Fin ys.toList.length` preserving the labels in `C`. -/
@[ext]
structure Hom (xs ys : FreeSymMonCat C) : Type where
  /-- Construct a morphism from an index bijection preserving list entries. -/
  mk ::
  /-- The underlying bijection of finite index sets. -/
  toEquiv : Fin xs.toList.length ≃ Fin ys.toList.length
  /-- The bijection preserves the underlying elements of `C`. -/
  map_get : ∀ i : Fin xs.toList.length, ys.toList[toEquiv i] = xs.toList[i]

instance : Groupoid (FreeSymMonCat C) where
  Hom := Hom
  id _ := ⟨Equiv.refl _, fun _ ↦ rfl⟩
  comp f g := ⟨f.toEquiv.trans g.toEquiv, fun i ↦ (g.map_get (f.toEquiv i)).trans (f.map_get i)⟩
  inv f := ⟨f.toEquiv.symm, fun i ↦ by simpa using (f.map_get (f.toEquiv.symm i)).symm⟩
  inv_comp f := Hom.ext f.toEquiv.symm_trans_self
  comp_inv f := Hom.ext f.toEquiv.self_trans_symm

@[ext] theorem hom_ext {xs ys : FreeSymMonCat C} {f g : xs ⟶ ys}
    (h : ∀ i : Fin xs.toList.length, f.toEquiv i = g.toEquiv i) : f = g := Hom.ext (Equiv.ext h)

@[simp] theorem toEquiv_id (xs : FreeSymMonCat C) : (𝟙 xs : xs ⟶ xs).toEquiv = Equiv.refl _ := rfl

@[simp] theorem toEquiv_comp {xs ys zs : FreeSymMonCat C} (f : xs ⟶ ys) (g : ys ⟶ zs) :
    (f ≫ g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

@[simp] theorem toEquiv_inv {xs ys : FreeSymMonCat C} (f : xs ⟶ ys) :
    (inv f).toEquiv = f.toEquiv.symm := by rw [← Groupoid.inv_eq_inv]; rfl

/-- Construct an isomorphism in `FreeSymMonCat C` from a label-preserving index bijection. -/
@[expose]
def isoMk {xs ys : FreeSymMonCat C} (e : Fin xs.toList.length ≃ Fin ys.toList.length)
    (he : ∀ i : Fin xs.toList.length, ys.toList[e i] = xs.toList[i]) : xs ≅ ys where
  hom := ⟨e, he⟩
  inv := ⟨e.symm, fun i ↦ by simpa using (he (e.symm i)).symm⟩
  hom_inv_id := Hom.ext e.self_trans_symm
  inv_hom_id := Hom.ext e.symm_trans_self

@[simp] theorem isoMk_hom_toEquiv {xs ys : FreeSymMonCat C}
    (e : Fin xs.toList.length ≃ Fin ys.toList.length)
    (he : ∀ i : Fin xs.toList.length, ys.toList[e i] = xs.toList[i]) :
    (isoMk e he).hom.toEquiv = e := rfl

@[simp] theorem isoMk_inv_toEquiv {xs ys : FreeSymMonCat C}
    (e : Fin xs.toList.length ≃ Fin ys.toList.length)
    (he : ∀ i : Fin xs.toList.length, ys.toList[e i] = xs.toList[i]) :
    (isoMk e he).inv.toEquiv = e.symm := rfl

/-- Isomorphisms in `FreeSymMonCat C` correspond bijectively to morphisms. -/
def isoEquiv (xs ys : FreeSymMonCat C) : (xs ≅ ys) ≃ (xs ⟶ ys) := Groupoid.isoEquivHom xs ys

/-- Any morphism in `FreeSymMonCat C` forces equality of list lengths. -/
theorem length_eq_of_hom {xs ys : FreeSymMonCat C} (f : xs ⟶ ys) :
    xs.toList.length = ys.toList.length := Fin.equiv_iff_eq.mp ⟨f.toEquiv⟩

instance (xs : FreeSymMonCat C) : Subsingleton (unit ⟶ xs) :=
  ⟨fun _ _ ↦ hom_ext fun i ↦ Fin.elim0 (Fin.cast (congrArg List.length unit_toList) i)⟩

instance (c : C) (cs : List C) : IsEmpty (unit ⟶ mk (c :: cs)) :=
  ⟨fun f ↦ Nat.zero_ne_add_one cs.length (by simpa [unit_toList] using length_eq_of_hom f)⟩

end Basic

/-! #### Monoidal and symmetric structure on `FreeSymMonCat C` -/

section Monoidal

variable {C : Type u}

private lemma listAddCases {xs ys : List C} {motive : Fin (xs ++ ys).length → Prop}
    (left : ∀ i : Fin xs.length,
      motive (Fin.cast List.length_append.symm (Fin.castAdd ys.length i)))
    (right : ∀ j : Fin ys.length,
      motive (Fin.cast List.length_append.symm (Fin.natAdd xs.length j)))
    (k : Fin (xs ++ ys).length) : motive k := by
  obtain ⟨s, rfl⟩ := ((finCongr List.length_append).trans finSumFinEquiv.symm).symm.surjective k
  rcases s with i | j <;> [exact left i; exact right j]

private lemma tensorHom_map_get {xs xs' ys ys' : FreeSymMonCat C}
    (e₁ : Fin xs.toList.length ≃ Fin xs'.toList.length)
    (h₁ : ∀ i : Fin xs.toList.length, xs'.toList[e₁ i] = xs.toList[i])
    (e₂ : Fin ys.toList.length ≃ Fin ys'.toList.length)
    (h₂ : ∀ j : Fin ys.toList.length, ys'.toList[e₂ j] = ys.toList[j])
    (i : Fin (xs.toList ++ ys.toList).length) :
    (xs'.toList ++ ys'.toList)[(((finCongr List.length_append).trans finSumFinEquiv.symm).trans
      ((e₁.sumCongr e₂).trans (finSumFinEquiv.trans (finCongr List.length_append.symm)))) i] =
      (xs.toList ++ ys.toList)[i] := by
  induction i using listAddCases with
  | left a => simpa [List.getElem_append_left a.isLt, List.getElem_append_left (e₁ a).isLt]
      using h₁ a
  | right b => simpa [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)] using h₂ b

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FreeSymMonCat C) where
  tensorObj xs ys := mk (xs.toList ++ ys.toList)
  tensorHom {xs xs' ys ys'} f g :=
    ⟨((finCongr List.length_append).trans finSumFinEquiv.symm).trans
      ((f.toEquiv.sumCongr g.toEquiv).trans
        (finSumFinEquiv.trans (finCongr List.length_append.symm))),
      fun i ↦ by exact tensorHom_map_get f.toEquiv f.map_get g.toEquiv g.map_get i⟩
  whiskerLeft xs _ _ g :=
    ⟨((finCongr List.length_append).trans finSumFinEquiv.symm).trans
      (((Equiv.refl (Fin xs.toList.length)).sumCongr g.toEquiv).trans
        (finSumFinEquiv.trans (finCongr List.length_append.symm))),
      fun i ↦ by
        exact tensorHom_map_get (Equiv.refl _) (fun _ ↦ rfl) g.toEquiv g.map_get i⟩
  whiskerRight f ys :=
    ⟨((finCongr List.length_append).trans finSumFinEquiv.symm).trans
      ((f.toEquiv.sumCongr (Equiv.refl (Fin ys.toList.length))).trans
        (finSumFinEquiv.trans (finCongr List.length_append.symm))),
      fun i ↦ by
        exact tensorHom_map_get f.toEquiv f.map_get (Equiv.refl _) (fun _ ↦ rfl) i⟩
  tensorUnit := mk []
  associator xs ys zs := eqToIso (FreeSymMonCat.ext (List.append_assoc _ _ _))
  leftUnitor xs := eqToIso (FreeSymMonCat.ext (List.nil_append _))
  rightUnitor xs := eqToIso (FreeSymMonCat.ext (List.append_nil _))

theorem tensorObj_def (xs ys : FreeSymMonCat C) : xs ⊗ ys = mk (xs.toList ++ ys.toList) := rfl

theorem tensorUnit_def : (𝟙_ (FreeSymMonCat C) : FreeSymMonCat C) = mk [] := rfl

theorem unit_eq_tensorUnit : (unit : FreeSymMonCat C) = 𝟙_ (FreeSymMonCat C) := rfl

theorem tensorObj_toList (xs ys : FreeSymMonCat C) : (xs ⊗ ys).toList = xs.toList ++ ys.toList :=
  rfl

theorem tensorUnit_toList : (𝟙_ (FreeSymMonCat C) : FreeSymMonCat C).toList = [] := rfl

/- Not `@[simp]`: rewriting `(xs ⊗ ys).toList.length` changes the index type of `toEquiv`. -/
theorem tensorObj_length (xs ys : FreeSymMonCat C) :
    (xs ⊗ ys).toList.length = xs.toList.length + ys.toList.length := List.length_append

theorem tensorUnit_length : (𝟙_ (FreeSymMonCat C) : FreeSymMonCat C).toList.length = 0 := rfl

private lemma toEquiv_eqToHom_val {xs ys : FreeSymMonCat C} (h : xs = ys)
    (i : Fin xs.toList.length) : ((eqToHom h).toEquiv i : ℕ) = i := by subst h; rfl

@[simp] theorem toEquiv_eqToHom {xs ys : FreeSymMonCat C} (h : xs = ys)
    (i : Fin xs.toList.length) :
    (eqToHom h).toEquiv i = Fin.cast (congrArg (fun z ↦ z.toList.length) h) i := by subst h; rfl

@[simp] theorem toEquiv_tensorHom_castAdd {xs xs' ys ys' : FreeSymMonCat C}
    (f : xs ⟶ xs') (g : ys ⟶ ys') (i : Fin xs.toList.length) :
    (f ⊗ₘ g).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)) =
      Fin.cast (tensorObj_length xs' ys').symm (Fin.castAdd ys'.toList.length (f.toEquiv i)) := by
  change ((finCongr _).trans (finSumFinEquiv.symm.trans ((f.toEquiv.sumCongr g.toEquiv).trans
    (finSumFinEquiv.trans (finCongr _))))) _ = _; simp

@[simp] theorem toEquiv_tensorHom_natAdd {xs xs' ys ys' : FreeSymMonCat C}
    (f : xs ⟶ xs') (g : ys ⟶ ys') (j : Fin ys.toList.length) :
    (f ⊗ₘ g).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)) =
      Fin.cast (tensorObj_length xs' ys').symm (Fin.natAdd xs'.toList.length (g.toEquiv j)) := by
  change ((finCongr _).trans (finSumFinEquiv.symm.trans ((f.toEquiv.sumCongr g.toEquiv).trans
    (finSumFinEquiv.trans (finCongr _))))) _ = _; simp

@[simp] theorem toEquiv_whiskerLeft_castAdd (xs : FreeSymMonCat C) {ys ys' : FreeSymMonCat C}
    (g : ys ⟶ ys') (i : Fin xs.toList.length) :
    (xs ◁ g).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)) =
      Fin.cast (tensorObj_length xs ys').symm (Fin.castAdd ys'.toList.length i) :=
  toEquiv_tensorHom_castAdd (𝟙 xs) g i

@[simp] theorem toEquiv_whiskerLeft_natAdd (xs : FreeSymMonCat C) {ys ys' : FreeSymMonCat C}
    (g : ys ⟶ ys') (j : Fin ys.toList.length) :
    (xs ◁ g).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)) =
      Fin.cast (tensorObj_length xs ys').symm (Fin.natAdd xs.toList.length (g.toEquiv j)) :=
  toEquiv_tensorHom_natAdd (𝟙 xs) g j

@[simp] theorem toEquiv_whiskerRight_castAdd {xs xs' : FreeSymMonCat C} (f : xs ⟶ xs')
    (ys : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (f ▷ ys).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)) =
      Fin.cast (tensorObj_length xs' ys).symm (Fin.castAdd ys.toList.length (f.toEquiv i)) :=
  toEquiv_tensorHom_castAdd f (𝟙 ys) i

@[simp] theorem toEquiv_whiskerRight_natAdd {xs xs' : FreeSymMonCat C} (f : xs ⟶ xs')
    (ys : FreeSymMonCat C) (j : Fin ys.toList.length) :
    (f ▷ ys).toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)) =
      Fin.cast (tensorObj_length xs' ys).symm (Fin.natAdd xs'.toList.length j) :=
  toEquiv_tensorHom_natAdd f (𝟙 ys) j

@[simp] theorem tensorHom_inj {xs xs' ys ys' : FreeSymMonCat C}
    {f f' : xs ⟶ xs'} {g g' : ys ⟶ ys'} :
    f ⊗ₘ g = f' ⊗ₘ g' ↔ f = f' ∧ g = g' := by
  refine ⟨fun h ↦ ⟨hom_ext fun i ↦ ?_, hom_ext fun j ↦ ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · have hi := congrArg (fun φ : xs ⊗ ys ⟶ xs' ⊗ ys' ↦
      φ.toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i))) h
    simp only [toEquiv_tensorHom_castAdd] at hi
    exact Fin.castAdd_injective _ _ (Fin.cast_injective _ hi)
  · have hj := congrArg (fun φ : xs ⊗ ys ⟶ xs' ⊗ ys' ↦
      φ.toEquiv (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j))) h
    simp only [toEquiv_tensorHom_natAdd] at hj
    exact Fin.natAdd_injective _ _ (Fin.cast_injective _ hj)

private lemma tensorAddCases {xs ys : FreeSymMonCat C}
    {motive : Fin (xs ⊗ ys).toList.length → Prop}
    (left : ∀ i : Fin xs.toList.length,
      motive (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)))
    (right : ∀ j : Fin ys.toList.length,
      motive (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)))
    (k : Fin (xs ⊗ ys).toList.length) : motive k := listAddCases left right k

private lemma toEquiv_assoc_hom_val (xs ys zs : FreeSymMonCat C)
    (i : Fin ((xs ⊗ ys) ⊗ zs).toList.length) : ((α_ xs ys zs).hom.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_assoc _ _ _)) i

private lemma toEquiv_assoc_inv_val (xs ys zs : FreeSymMonCat C)
    (i : Fin (xs ⊗ (ys ⊗ zs)).toList.length) : ((α_ xs ys zs).inv.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_assoc _ _ _)).symm i

private lemma toEquiv_lUnit_hom_val (xs : FreeSymMonCat C)
    (i : Fin (𝟙_ (FreeSymMonCat C) ⊗ xs).toList.length) : ((λ_ xs).hom.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.nil_append _)) i

private lemma toEquiv_lUnit_inv_val (xs : FreeSymMonCat C)
    (i : Fin xs.toList.length) : ((λ_ xs).inv.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.nil_append _)).symm i

private lemma toEquiv_rUnit_hom_val (xs : FreeSymMonCat C)
    (i : Fin (xs ⊗ 𝟙_ (FreeSymMonCat C)).toList.length) : ((ρ_ xs).hom.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_nil _)) i

private lemma toEquiv_rUnit_inv_val (xs : FreeSymMonCat C)
    (i : Fin xs.toList.length) : ((ρ_ xs).inv.toEquiv i : ℕ) = i :=
  toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_nil _)).symm i

@[simp] theorem toEquiv_associator_hom_castAdd_castAdd (xs ys zs : FreeSymMonCat C)
    (i : Fin xs.toList.length) :
    (α_ xs ys zs).hom.toEquiv (Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm
      (Fin.castAdd zs.toList.length (Fin.cast (tensorObj_length xs ys).symm
        (Fin.castAdd ys.toList.length i)))) =
      Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm (Fin.castAdd (ys ⊗ zs).toList.length i) :=
  Fin.ext <| by rw [toEquiv_assoc_hom_val]; simp

@[simp] theorem toEquiv_associator_hom_castAdd_natAdd (xs ys zs : FreeSymMonCat C)
    (j : Fin ys.toList.length) :
    (α_ xs ys zs).hom.toEquiv (Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm
      (Fin.castAdd zs.toList.length (Fin.cast (tensorObj_length xs ys).symm
        (Fin.natAdd xs.toList.length j)))) =
      Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm (Fin.natAdd xs.toList.length
        (Fin.cast (tensorObj_length ys zs).symm (Fin.castAdd zs.toList.length j))) :=
  Fin.ext <| by rw [toEquiv_assoc_hom_val]; simp

@[simp] theorem toEquiv_associator_hom_natAdd (xs ys zs : FreeSymMonCat C)
    (k : Fin zs.toList.length) :
    (α_ xs ys zs).hom.toEquiv (Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm
      (Fin.natAdd (xs ⊗ ys).toList.length k)) =
      Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm (Fin.natAdd xs.toList.length
        (Fin.cast (tensorObj_length ys zs).symm (Fin.natAdd ys.toList.length k))) :=
  Fin.ext <| by rw [toEquiv_assoc_hom_val]; simp [tensorObj_length, Nat.add_assoc]

@[simp] theorem toEquiv_associator_inv_castAdd (xs ys zs : FreeSymMonCat C)
    (i : Fin xs.toList.length) :
    (α_ xs ys zs).inv.toEquiv (Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm
      (Fin.castAdd (ys ⊗ zs).toList.length i)) =
      Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm (Fin.castAdd zs.toList.length
        (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i))) :=
  Fin.ext <| by rw [toEquiv_assoc_inv_val]; simp

@[simp] theorem toEquiv_associator_inv_natAdd_castAdd (xs ys zs : FreeSymMonCat C)
    (j : Fin ys.toList.length) :
    (α_ xs ys zs).inv.toEquiv (Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm
      (Fin.natAdd xs.toList.length (Fin.cast (tensorObj_length ys zs).symm
        (Fin.castAdd zs.toList.length j)))) =
      Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm (Fin.castAdd zs.toList.length
        (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j))) :=
  Fin.ext <| by rw [toEquiv_assoc_inv_val]; simp

@[simp] theorem toEquiv_associator_inv_natAdd_natAdd (xs ys zs : FreeSymMonCat C)
    (k : Fin zs.toList.length) :
    (α_ xs ys zs).inv.toEquiv (Fin.cast (tensorObj_length xs (ys ⊗ zs)).symm
      (Fin.natAdd xs.toList.length (Fin.cast (tensorObj_length ys zs).symm
        (Fin.natAdd ys.toList.length k)))) =
      Fin.cast (tensorObj_length (xs ⊗ ys) zs).symm
        (Fin.natAdd (xs ⊗ ys).toList.length k) :=
  Fin.ext <| by rw [toEquiv_assoc_inv_val]; simp [tensorObj_length, Nat.add_assoc]

theorem toEquiv_leftUnitor_hom_natAdd (xs : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (λ_ xs).hom.toEquiv (Fin.cast (tensorObj_length (𝟙_ (FreeSymMonCat C)) xs).symm
      (Fin.natAdd (𝟙_ (FreeSymMonCat C)).toList.length i)) = i :=
  Fin.ext <| by rw [toEquiv_lUnit_hom_val]; simp [tensorUnit_length]

@[simp] theorem toEquiv_leftUnitor_hom_addNat (xs : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (λ_ xs).hom.toEquiv (i.addNat (𝟙_ (FreeSymMonCat C)).toList.length) = i :=
  Fin.ext <| by rw [toEquiv_lUnit_hom_val]; simp [tensorUnit_length]

@[simp] theorem toEquiv_leftUnitor_inv_apply (xs : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (λ_ xs).inv.toEquiv i = Fin.cast (tensorObj_length (𝟙_ (FreeSymMonCat C)) xs).symm
      (Fin.natAdd (𝟙_ (FreeSymMonCat C)).toList.length i) :=
  Fin.ext <| by rw [toEquiv_lUnit_inv_val]; simp [tensorUnit_length]

@[simp] theorem toEquiv_rightUnitor_hom_castAdd (xs : FreeSymMonCat C)
    (i : Fin xs.toList.length) :
    (ρ_ xs).hom.toEquiv (Fin.cast (tensorObj_length xs (𝟙_ (FreeSymMonCat C))).symm
      (Fin.castAdd (𝟙_ (FreeSymMonCat C)).toList.length i)) = i :=
  Fin.ext <| by rw [toEquiv_rUnit_hom_val]; simp

@[simp] theorem toEquiv_rightUnitor_inv_apply (xs : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (ρ_ xs).inv.toEquiv i = Fin.cast (tensorObj_length xs (𝟙_ (FreeSymMonCat C))).symm
      (Fin.castAdd (𝟙_ (FreeSymMonCat C)).toList.length i) :=
  Fin.ext <| by rw [toEquiv_rUnit_inv_val]; simp

instance : MonoidalCategory (FreeSymMonCat C) where
  tensorHom_def _ _ := by ext k; induction k using tensorAddCases <;> simp
  id_tensorHom_id _ _ := by ext k; induction k using tensorAddCases <;> simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext k; induction k using tensorAddCases <;> simp
  whiskerLeft_id _ _ := by ext k; induction k using tensorAddCases <;> simp
  id_whiskerRight _ _ := by ext k; induction k using tensorAddCases <;> simp
  associator_naturality _ _ _ := by
    ext k; induction k using tensorAddCases with
    | left k => induction k using tensorAddCases <;> simp
    | right _ => simp
  leftUnitor_naturality _ := by
    ext k; induction k using tensorAddCases with
    | left i => exact Fin.elim0 (Fin.cast tensorUnit_length i)
    | right _ => simp [-Fin.cast_natAdd, toEquiv_leftUnitor_hom_natAdd]
  rightUnitor_naturality _ := by
    ext k; induction k using tensorAddCases with
    | left _ => simp
    | right j => exact Fin.elim0 (Fin.cast tensorUnit_length j)
  pentagon _ _ _ _ := by
    ext k; induction k using tensorAddCases with
    | left k => induction k using tensorAddCases with
      | left k => induction k using tensorAddCases <;> simp
      | right _ => simp
    | right _ => simp
  triangle _ _ := by
    ext k; induction k using tensorAddCases with
    | left k => induction k using tensorAddCases with
      | left _ => simp
      | right j => exact Fin.elim0 (Fin.cast tensorUnit_length j)
    | right _ => simp

instance : MonoidalCategory.Strict (FreeSymMonCat C) where
  tensorUnit_tensorObj _ := FreeSymMonCat.ext (List.nil_append _)
  tensorObj_tensorUnit _ := FreeSymMonCat.ext (List.append_nil _)
  tensorObj_assoc _ _ _ := FreeSymMonCat.ext (List.append_assoc _ _ _)
  leftUnitor_eqToIso xs := Iso.ext <| hom_ext fun i ↦ Fin.ext <|
    (toEquiv_lUnit_hom_val xs i).trans
      (toEquiv_eqToHom_val (FreeSymMonCat.ext (List.nil_append _)) i).symm
  rightUnitor_eqToIso xs := Iso.ext <| hom_ext fun i ↦ Fin.ext <|
    (toEquiv_rUnit_hom_val xs i).trans
      (toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_nil _)) i).symm
  associator_eqToIso xs ys zs := Iso.ext <| hom_ext fun i ↦ Fin.ext <|
    (toEquiv_assoc_hom_val xs ys zs i).trans
      (toEquiv_eqToHom_val (FreeSymMonCat.ext (List.append_assoc _ _ _)) i).symm

private lemma braiding_map_get (xs ys : FreeSymMonCat C) (i : Fin (xs ⊗ ys).toList.length) :
    (ys ⊗ xs).toList[((finCongr (tensorObj_length xs ys)).trans
      (finAddFlip.trans (finCongr (tensorObj_length ys xs).symm))) i] = (xs ⊗ ys).toList[i] := by
  induction i using tensorAddCases with
  | left a => simp [tensorObj_toList, List.getElem_append_left a.isLt,
      List.getElem_append_right (Nat.le_add_right _ _)]
  | right b => simp [tensorObj_toList, List.getElem_append_left b.isLt,
      List.getElem_append_right (Nat.le_add_right _ _)]

/-- The block swap isomorphism `xs ⊗ ys ≅ ys ⊗ xs` in `FreeSymMonCat C`, induced by `finAddFlip`.
This is the braiding `β_ xs ys` of the symmetric monoidal structure. -/
def braiding (xs ys : FreeSymMonCat C) : xs ⊗ ys ≅ ys ⊗ xs :=
  isoMk ((finCongr (tensorObj_length xs ys)).trans
    (finAddFlip.trans (finCongr (tensorObj_length ys xs).symm)))
    (braiding_map_get xs ys)

@[simp]
private lemma toEquiv_braiding_hom_castAdd' (xs ys : FreeSymMonCat C) (i : Fin xs.toList.length) :
    (braiding xs ys).hom.toEquiv
      (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)) =
      Fin.cast (tensorObj_length ys xs).symm (Fin.natAdd ys.toList.length i) := by
  change ((finCongr _).trans (finAddFlip.trans (finCongr _))) _ = _; simp

@[simp]
private lemma toEquiv_braiding_hom_natAdd' (xs ys : FreeSymMonCat C) (j : Fin ys.toList.length) :
    (braiding xs ys).hom.toEquiv
      (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)) =
      Fin.cast (tensorObj_length ys xs).symm (Fin.castAdd xs.toList.length j) := by
  change ((finCongr _).trans (finAddFlip.trans (finCongr _))) _ = _; simp

instance : SymmetricCategory (FreeSymMonCat C) where
  braiding := braiding
  braiding_naturality_right _ _ := by intros; ext k; induction k using tensorAddCases <;> simp
  braiding_naturality_left _ _ := by ext k; induction k using tensorAddCases <;> simp
  hexagon_forward _ _ _ := by
    ext k; induction k using tensorAddCases with
    | left k => induction k using tensorAddCases <;> simp
    | right _ => simp
  hexagon_reverse _ _ _ := by
    ext k; induction k using tensorAddCases with
    | left _ => simp
    | right k => induction k using tensorAddCases <;> simp
  symmetry _ _ := by ext k; induction k using tensorAddCases <;> simp

theorem braiding_def (xs ys : FreeSymMonCat C) : (β_ xs ys) = braiding xs ys := rfl

@[simp] theorem toEquiv_braiding_hom_castAdd (xs ys : FreeSymMonCat C)
    (i : Fin xs.toList.length) :
    (β_ xs ys).hom.toEquiv
      (Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length i)) =
      Fin.cast (tensorObj_length ys xs).symm (Fin.natAdd ys.toList.length i) :=
  toEquiv_braiding_hom_castAdd' xs ys i

@[simp] theorem toEquiv_braiding_hom_natAdd (xs ys : FreeSymMonCat C)
    (j : Fin ys.toList.length) :
    (β_ xs ys).hom.toEquiv
      (Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length j)) =
      Fin.cast (tensorObj_length ys xs).symm (Fin.castAdd xs.toList.length j) :=
  toEquiv_braiding_hom_natAdd' xs ys j

@[simp] theorem toEquiv_braiding_inv_castAdd (xs ys : FreeSymMonCat C)
    (i : Fin ys.toList.length) :
    (β_ xs ys).inv.toEquiv
      (Fin.cast (tensorObj_length ys xs).symm (Fin.castAdd xs.toList.length i)) =
      Fin.cast (tensorObj_length xs ys).symm (Fin.natAdd xs.toList.length i) := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding xs ys]
  exact toEquiv_braiding_hom_castAdd ys xs i

@[simp] theorem toEquiv_braiding_inv_natAdd (xs ys : FreeSymMonCat C)
    (j : Fin xs.toList.length) :
    (β_ xs ys).inv.toEquiv
      (Fin.cast (tensorObj_length ys xs).symm (Fin.natAdd ys.toList.length j)) =
      Fin.cast (tensorObj_length xs ys).symm (Fin.castAdd ys.toList.length j) := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding xs ys]
  exact toEquiv_braiding_hom_natAdd ys xs j

end Monoidal

/-! ### 3. Equivalence with `TauCeti.FiniteBijection` -/

section FiniteBijectionEquiv

private lemma fs_hom_ext_val {α : Type u} {xs ys : FreeSymMonCat α} {f g : xs ⟶ ys}
    (h : ∀ i : Fin xs.toList.length, (f.toEquiv i : ℕ) = (g.toEquiv i : ℕ)) : f = g :=
  hom_ext fun i ↦ Fin.ext (h i)

private lemma fb_hom_ext_val {n m : TauCeti.FiniteBijection} {f g : n ⟶ m}
    (h : ∀ i : Fin n.len, (f.toEquiv i : ℕ) = (g.toEquiv i : ℕ)) : f = g :=
  TauCeti.FiniteBijection.hom_ext fun i ↦ Fin.ext (h i)

private lemma fs_comp_eqToHom_val {α : Type u} {xs ys zs : FreeSymMonCat α}
    (f : xs ⟶ ys) (h : ys = zs) (i : Fin xs.toList.length) :
    ((f ≫ eqToHom h).toEquiv i : ℕ) = (f.toEquiv i : ℕ) := by subst h; simp

private lemma fb_comp_eqToHom_val {n m k : TauCeti.FiniteBijection}
    (f : n ⟶ m) (h : m = k) (i : Fin n.len) :
    ((f ≫ eqToHom h).toEquiv i : ℕ) = (f.toEquiv i : ℕ) := by subst h; simp

private lemma fs_eqToHom_comp_val {α : Type u} {a b c : FreeSymMonCat α}
    (h : a = b) (f : b ⟶ c) (i : Fin a.toList.length) :
    ((eqToHom h ≫ f).toEquiv i : ℕ) =
      (f.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt (congrArg (fun z ↦ z.toList.length) h)⟩ : ℕ) := by
  subst h; simp

private lemma fb_eqToHom_comp_val {a b c : TauCeti.FiniteBijection}
    (h : a = b) (f : b ⟶ c) (i : Fin a.len) :
    ((eqToHom h ≫ f).toEquiv i : ℕ) =
      (f.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt (congrArg TauCeti.FiniteBijection.len h)⟩ : ℕ) := by
  subst h; simp

private lemma fb_whiskerRight_val {n m : TauCeti.FiniteBijection} (f : n ⟶ m)
    (k : TauCeti.FiniteBijection) (i : Fin (n ⊗ k).len) :
    ((f ▷ k).toEquiv i : ℕ) = if h : (i : ℕ) < n.len then (f.toEquiv ⟨i, h⟩ : ℕ) else i := by
  induction i using Fin.addCases with
  | left _ => simp
  | right _ => simp [congrArg TauCeti.FiniteBijection.len (TauCeti.FiniteBijection.eq_of_hom f)]

private lemma fb_whiskerLeft_val (k : TauCeti.FiniteBijection) {n m : TauCeti.FiniteBijection}
    (f : n ⟶ m) (i : Fin (k ⊗ n).len) :
    ((k ◁ f).toEquiv i : ℕ) = if h : (i : ℕ) < k.len then (i : ℕ) else
      k.len + (f.toEquiv ⟨i - k.len, by
        have hlt := Nat.lt_of_lt_of_eq i.isLt (TauCeti.FiniteBijection.tensorObj_len k n)
        omega⟩ : ℕ) := by induction i using Fin.addCases <;> simp

private lemma fb_braiding_val (n m : TauCeti.FiniteBijection) (i : Fin (n ⊗ m).len) :
    ((β_ n m).hom.toEquiv i : ℕ) =
      if (i : ℕ) < n.len then (i : ℕ) + m.len else (i : ℕ) - n.len := by
  induction i using Fin.addCases <;> simp [Nat.add_comm]

private lemma fs_whiskerRight_val {α : Type u} {xs ys : FreeSymMonCat α} (f : xs ⟶ ys)
    (zs : FreeSymMonCat α) (i : Fin (xs ⊗ zs).toList.length) :
    ((f ▷ zs).toEquiv i : ℕ) =
      if h : (i : ℕ) < xs.toList.length then (f.toEquiv ⟨i, h⟩ : ℕ) else i := by
  induction i using tensorAddCases with
  | left a => simp [a.isLt]
  | right _ => simp [length_eq_of_hom f, Nat.not_lt.mpr (Nat.le_add_right _ _)]

private lemma fs_whiskerLeft_val {α : Type u} (zs : FreeSymMonCat α) {xs ys : FreeSymMonCat α}
    (f : xs ⟶ ys) (i : Fin (zs ⊗ xs).toList.length) :
    ((zs ◁ f).toEquiv i : ℕ) = if h : (i : ℕ) < zs.toList.length then (i : ℕ) else
      zs.toList.length + (f.toEquiv ⟨i - zs.toList.length, by
        have hlt := Nat.lt_of_lt_of_eq i.isLt (tensorObj_length zs xs); omega⟩ : ℕ) := by
  induction i using tensorAddCases with
  | left _ => simp
  | right _ => simp [Nat.not_lt.mpr (Nat.le_add_right _ _)]

private lemma fs_braiding_val {α : Type u} (xs ys : FreeSymMonCat α)
    (i : Fin (xs ⊗ ys).toList.length) :
    ((β_ xs ys).hom.toEquiv i : ℕ) = if (i : ℕ) < xs.toList.length
      then (i : ℕ) + ys.toList.length else (i : ℕ) - xs.toList.length := by
  induction i using tensorAddCases <;> simp [Nat.add_comm]

/-- The forgetful functor `FreeSymMonCat α ⥤ TauCeti.FiniteBijection` sending a list of labels to
its length and a label-preserving bijection to the underlying finite bijection. -/
@[expose] def toFiniteBijectionFunctor (α : Type u) :
    FreeSymMonCat α ⥤ TauCeti.FiniteBijection where
  obj xs := TauCeti.FiniteBijection.mk xs.toList.length
  map f := ⟨f.toEquiv⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem toFiniteBijectionFunctor_obj (α : Type u) (xs : FreeSymMonCat α) :
    (toFiniteBijectionFunctor α).obj xs = TauCeti.FiniteBijection.mk xs.toList.length := rfl

theorem toFiniteBijectionFunctor_tensorUnit (α : Type u) :
    (toFiniteBijectionFunctor α).obj (𝟙_ (FreeSymMonCat α)) = 𝟙_ TauCeti.FiniteBijection := rfl

theorem toFiniteBijectionFunctor_tensorObj (α : Type u) (xs ys : FreeSymMonCat α) :
    (toFiniteBijectionFunctor α).obj (xs ⊗ ys) =
      (toFiniteBijectionFunctor α).obj xs ⊗ (toFiniteBijectionFunctor α).obj ys :=
  TauCeti.FiniteBijection.ext (tensorObj_length xs ys)

private lemma toFiniteBijectionFunctor_obj_len (α : Type u) (xs : FreeSymMonCat α) :
    ((toFiniteBijectionFunctor α).obj xs).len = xs.toList.length := rfl

private lemma toFiniteBijectionFunctor_map_val {α : Type u} {xs ys : FreeSymMonCat α}
    (f : xs ⟶ ys) (i : Fin ((toFiniteBijectionFunctor α).obj xs).len) :
    (((toFiniteBijectionFunctor α).map f).toEquiv i : ℕ) =
      (f.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt (toFiniteBijectionFunctor_obj_len α xs)⟩ : ℕ) :=
  rfl

instance (α : Type u) : (toFiniteBijectionFunctor α).Monoidal :=
  (Functor.StrictMonoidal.coreMonoidalOfEq (toFiniteBijectionFunctor α)
    (toFiniteBijectionFunctor_tensorUnit α) (toFiniteBijectionFunctor_tensorObj α)
    (fun {xs ys} f zs ↦ by
      apply fb_hom_ext_val; intro i
      rw [fb_comp_eqToHom_val, fb_whiskerRight_val, fb_eqToHom_comp_val,
        toFiniteBijectionFunctor_map_val, fs_whiskerRight_val]
      by_cases h : (i : ℕ) < xs.toList.length
      · have h' : (i : ℕ) < ((toFiniteBijectionFunctor α).obj xs).len := h
        simp only [h, h', ↓reduceDIte, toFiniteBijectionFunctor_map_val]
      · have h' : ¬ (i : ℕ) < ((toFiniteBijectionFunctor α).obj xs).len := h
        simp only [h, h', ↓reduceDIte])
    (fun {xs ys} zs f ↦ by
      apply fb_hom_ext_val; intro i
      rw [fb_comp_eqToHom_val, fb_whiskerLeft_val, fb_eqToHom_comp_val,
        toFiniteBijectionFunctor_map_val, fs_whiskerLeft_val]
      by_cases h : (i : ℕ) < zs.toList.length
      · have h' : (i : ℕ) < ((toFiniteBijectionFunctor α).obj zs).len := h
        simp only [h, h', ↓reduceDIte]
      · have h' : ¬ (i : ℕ) < ((toFiniteBijectionFunctor α).obj zs).len := h
        simp only [h, h', ↓reduceDIte, toFiniteBijectionFunctor_map_val]; rfl)).toMonoidal

instance (α : Type u) : (toFiniteBijectionFunctor α).StrictMonoidal where
  map_tensorUnit := toFiniteBijectionFunctor_tensorUnit α
  map_tensorObj := toFiniteBijectionFunctor_tensorObj α
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

instance (α : Type u) : (toFiniteBijectionFunctor α).Braided where
  braided xs ys := by
    apply fb_hom_ext_val; intro i
    rw [Functor.StrictMonoidal.μ_eqToHom, Functor.StrictMonoidal.μ_eqToHom, fb_comp_eqToHom_val,
      fb_braiding_val, fb_eqToHom_comp_val, toFiniteBijectionFunctor_map_val, fs_braiding_val]
    rfl

/-- The functor `TauCeti.FiniteBijection ⥤ FreeSymMonCat α` for `[Unique α]`, sending `mk n` to
`mk (List.replicate n default)`. -/
@[expose] def ofFiniteBijectionFunctor (α : Type u) [Unique α] :
    TauCeti.FiniteBijection ⥤ FreeSymMonCat α where
  obj n := mk (List.replicate n.len default)
  map f := ⟨(finCongr List.length_replicate).trans
    (f.toEquiv.trans (finCongr List.length_replicate.symm)), fun _ ↦ Subsingleton.elim _ _⟩
  map_id _ := by ext i; rfl
  map_comp _ _ := by ext i; rfl

@[simp] theorem ofFiniteBijectionFunctor_obj (α : Type u) [Unique α]
    (n : TauCeti.FiniteBijection) :
    (ofFiniteBijectionFunctor α).obj n = mk (List.replicate n.len default) := rfl

theorem ofFiniteBijectionFunctor_tensorUnit (α : Type u) [Unique α] :
    (ofFiniteBijectionFunctor α).obj (𝟙_ TauCeti.FiniteBijection) = 𝟙_ (FreeSymMonCat α) := rfl

theorem ofFiniteBijectionFunctor_tensorObj (α : Type u) [Unique α]
    (n m : TauCeti.FiniteBijection) :
    (ofFiniteBijectionFunctor α).obj (n ⊗ m) =
      (ofFiniteBijectionFunctor α).obj n ⊗ (ofFiniteBijectionFunctor α).obj m :=
  FreeSymMonCat.ext (List.replicate_add _ _ _)

private lemma ofFiniteBijectionFunctor_map_val {α : Type u} [Unique α]
    {n m : TauCeti.FiniteBijection} (f : n ⟶ m)
    (i : Fin ((ofFiniteBijectionFunctor α).obj n).toList.length) :
    (((ofFiniteBijectionFunctor α).map f).toEquiv i : ℕ) =
      (f.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt List.length_replicate⟩ : ℕ) := rfl

instance (α : Type u) [Unique α] : (ofFiniteBijectionFunctor α).Monoidal :=
  (Functor.StrictMonoidal.coreMonoidalOfEq (ofFiniteBijectionFunctor α)
    (ofFiniteBijectionFunctor_tensorUnit α) (ofFiniteBijectionFunctor_tensorObj α)
    (fun {n m} f k ↦ by
      apply fs_hom_ext_val; intro i
      rw [fs_comp_eqToHom_val, fs_whiskerRight_val, fs_eqToHom_comp_val,
        ofFiniteBijectionFunctor_map_val, fb_whiskerRight_val]
      by_cases h : (i : ℕ) < n.len
      · have h' : (i : ℕ) < ((ofFiniteBijectionFunctor α).obj n).toList.length := by
          simpa [ofFiniteBijectionFunctor_obj] using h
        simp only [h, h', ↓reduceDIte, ofFiniteBijectionFunctor_map_val]
      · have h' : ¬ (i : ℕ) < ((ofFiniteBijectionFunctor α).obj n).toList.length := by
          simpa [ofFiniteBijectionFunctor_obj] using h
        simp only [h, h', ↓reduceDIte])
    (fun {n m} k f ↦ by
      apply fs_hom_ext_val; intro i
      rw [fs_comp_eqToHom_val, fs_whiskerLeft_val, fs_eqToHom_comp_val,
        ofFiniteBijectionFunctor_map_val, fb_whiskerLeft_val]
      by_cases h : (i : ℕ) < k.len
      · have h' : (i : ℕ) < ((ofFiniteBijectionFunctor α).obj k).toList.length := by
          simpa [ofFiniteBijectionFunctor_obj] using h
        simp only [h, h', ↓reduceDIte]
      · have h' : ¬ (i : ℕ) < ((ofFiniteBijectionFunctor α).obj k).toList.length := by
          simpa [ofFiniteBijectionFunctor_obj] using h
        simp only [h, h', ↓reduceDIte]; rw [ofFiniteBijectionFunctor_map_val]
        simp only [ofFiniteBijectionFunctor_obj, List.length_replicate])).toMonoidal

instance (α : Type u) [Unique α] : (ofFiniteBijectionFunctor α).StrictMonoidal where
  map_tensorUnit := ofFiniteBijectionFunctor_tensorUnit α
  map_tensorObj := ofFiniteBijectionFunctor_tensorObj α
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

instance (α : Type u) [Unique α] : (ofFiniteBijectionFunctor α).Braided where
  braided n m := by
    apply fs_hom_ext_val; intro i
    rw [Functor.StrictMonoidal.μ_eqToHom, Functor.StrictMonoidal.μ_eqToHom, fs_comp_eqToHom_val,
      fs_braiding_val, fs_eqToHom_comp_val, ofFiniteBijectionFunctor_map_val, fb_braiding_val]
    simp only [ofFiniteBijectionFunctor_obj, List.length_replicate]

/-- Braided monoidal equivalence between `FreeSymMonCat α` (for any singleton type `[Unique α]`)
and `TauCeti.FiniteBijection`. -/
@[expose] def equivFiniteBijectionOfUnique (α : Type u) [Unique α] :
    FreeSymMonCat α ≌ TauCeti.FiniteBijection where
  functor := toFiniteBijectionFunctor α
  inverse := ofFiniteBijectionFunctor α
  unitIso := NatIso.ofComponents
    (fun _ ↦ isoMk (finCongr List.length_replicate.symm) fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ hom_ext fun _ ↦ Fin.ext rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦ TauCeti.FiniteBijection.isoMk (finCongr List.length_replicate))
    (fun _ ↦ TauCeti.FiniteBijection.hom_ext fun _ ↦ Fin.ext rfl)
  functor_unitIso_comp _ := TauCeti.FiniteBijection.hom_ext fun _ ↦ Fin.ext rfl

@[simp] theorem equivFiniteBijectionOfUnique_functor_obj (α : Type u) [Unique α]
    (xs : FreeSymMonCat α) :
    (equivFiniteBijectionOfUnique α).functor.obj xs =
      TauCeti.FiniteBijection.mk xs.toList.length := rfl

@[simp] theorem equivFiniteBijectionOfUnique_inverse_obj (α : Type u) [Unique α]
    (n : TauCeti.FiniteBijection) :
    (equivFiniteBijectionOfUnique α).inverse.obj n = mk (List.replicate n.len default) := rfl

instance (α : Type u) [Unique α] : (equivFiniteBijectionOfUnique α).functor.Braided :=
  inferInstanceAs (toFiniteBijectionFunctor α).Braided

instance (α : Type u) [Unique α] : (equivFiniteBijectionOfUnique α).functor.StrictMonoidal :=
  inferInstanceAs (toFiniteBijectionFunctor α).StrictMonoidal

instance (α : Type u) [Unique α] : (equivFiniteBijectionOfUnique α).inverse.Braided :=
  inferInstanceAs (ofFiniteBijectionFunctor α).Braided

instance (α : Type u) [Unique α] : (equivFiniteBijectionOfUnique α).inverse.StrictMonoidal :=
  inferInstanceAs (ofFiniteBijectionFunctor α).StrictMonoidal

private lemma equivInv_map_val (α : Type u) [Unique α] {n m : TauCeti.FiniteBijection}
    (f : n ⟶ m) (i : Fin ((equivFiniteBijectionOfUnique α).inverse.obj n).toList.length) :
    (((equivFiniteBijectionOfUnique α).inverse.map f).toEquiv i : ℕ) =
      (f.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt List.length_replicate⟩ : ℕ) := rfl

private lemma equivUnit_val (α : Type u) [Unique α] (xs : FreeSymMonCat α)
    (i : Fin xs.toList.length) :
    (((equivFiniteBijectionOfUnique α).toAdjunction.unit.app xs).toEquiv i : ℕ) = i := rfl

private lemma equivCounit_tensor_val (α : Type u) [Unique α] (n m : TauCeti.FiniteBijection)
    (j : Fin (((equivFiniteBijectionOfUnique α).inverse ⋙
        (equivFiniteBijectionOfUnique α).functor).obj n ⊗
      ((equivFiniteBijectionOfUnique α).inverse ⋙
        (equivFiniteBijectionOfUnique α).functor).obj m).len) :
    (((equivFiniteBijectionOfUnique α).toAdjunction.counit.app n ⊗ₘ
      (equivFiniteBijectionOfUnique α).toAdjunction.counit.app m).toEquiv j : ℕ) = j := by
  induction j using Fin.addCases with
  | left _ => rw [TauCeti.FiniteBijection.toEquiv_tensorHom_castAdd]; rfl
  | right b =>
    rw [TauCeti.FiniteBijection.toEquiv_tensorHom_natAdd, Fin.val_natAdd, Fin.val_natAdd]
    have hc : (((equivFiniteBijectionOfUnique α).toAdjunction.counit.app m).toEquiv b : ℕ) = b :=
      rfl
    change n.len + _ = (((equivFiniteBijectionOfUnique α).inverse ⋙
      (equivFiniteBijectionOfUnique α).functor).obj n).len + _
    rw [hc]; simp only [Functor.comp_obj, equivFiniteBijectionOfUnique_functor_obj,
      equivFiniteBijectionOfUnique_inverse_obj, List.length_replicate]

instance (α : Type u) [Unique α] : (equivFiniteBijectionOfUnique α).IsMonoidal where
  leftAdjoint_ε := by
    have : Subsingleton (𝟙_ (FreeSymMonCat α) ⟶
        (equivFiniteBijectionOfUnique α).inverse.obj (𝟙_ TauCeti.FiniteBijection)) := by
      rw [← unit_eq_tensorUnit]; infer_instance
    exact Subsingleton.elim _ _
  leftAdjoint_μ n m := by
    apply fs_hom_ext_val; intro i
    rw [Functor.StrictMonoidal.μ_eqToHom (F := (equivFiniteBijectionOfUnique α).inverse),
      toEquiv_eqToHom_val, toEquiv_comp, Equiv.trans_apply, equivInv_map_val,
      TauCeti.FiniteBijection.toEquiv_comp, Equiv.trans_apply,
      Functor.StrictMonoidal.δ_eqToHom (F := (equivFiniteBijectionOfUnique α).functor),
      finiteBijection_eqToHom_toEquiv, equivCounit_tensor_val, finCongr_apply, Fin.val_cast,
      equivUnit_val]

/-- Braided monoidal equivalence between `FreeSymMonCat PUnit.{1}` and
`TauCeti.FiniteBijection`. -/
@[expose] def equivFiniteBijection : FreeSymMonCat PUnit.{1} ≌ TauCeti.FiniteBijection :=
  equivFiniteBijectionOfUnique PUnit.{1}

@[simp] theorem equivFiniteBijection_functor_obj (xs : FreeSymMonCat PUnit.{1}) :
    equivFiniteBijection.functor.obj xs = TauCeti.FiniteBijection.mk xs.toList.length := rfl

@[simp] theorem equivFiniteBijection_inverse_obj (n : TauCeti.FiniteBijection) :
    equivFiniteBijection.inverse.obj n = mk (List.replicate n.len .unit) := rfl

instance : equivFiniteBijection.functor.Braided :=
  inferInstanceAs (equivFiniteBijectionOfUnique PUnit.{1}).functor.Braided

instance : equivFiniteBijection.functor.StrictMonoidal :=
  inferInstanceAs (equivFiniteBijectionOfUnique PUnit.{1}).functor.StrictMonoidal

instance : equivFiniteBijection.inverse.Braided :=
  inferInstanceAs (equivFiniteBijectionOfUnique PUnit.{1}).inverse.Braided

instance : equivFiniteBijection.inverse.StrictMonoidal :=
  inferInstanceAs (equivFiniteBijectionOfUnique PUnit.{1}).inverse.StrictMonoidal

instance : equivFiniteBijection.IsMonoidal :=
  inferInstanceAs (equivFiniteBijectionOfUnique PUnit.{1}).IsMonoidal

end FiniteBijectionEquiv

/-! ### 4. Functoriality and Universal Property -/

section Functoriality

/-- Functoriality of `FreeSymMonCat` on a map `f : C → D` between generating types. -/
@[expose] def map {C : Type u₁} {D : Type u₂} (f : C → D) :
    FreeSymMonCat C ⥤ FreeSymMonCat D where
  obj xs := mk (xs.toList.map f)
  map {xs ys} φ :=
    ⟨(finCongr (List.length_map f)).trans (φ.toEquiv.trans (finCongr (List.length_map f).symm)),
      fun i ↦ by
        simp only [Equiv.trans_apply, finCongr_apply, Fin.getElem_fin, Fin.val_cast,
          List.getElem_map]
        exact congrArg f (φ.map_get (Fin.cast (List.length_map f) i))⟩
  map_id _ := hom_ext fun _ ↦ Fin.ext rfl
  map_comp _ _ := hom_ext fun _ ↦ Fin.ext rfl

@[simp] theorem map_obj {C : Type u₁} {D : Type u₂} (f : C → D) (xs : FreeSymMonCat C) :
    (map f).obj xs = mk (xs.toList.map f) := rfl

theorem map_of {C : Type u₁} {D : Type u₂} (f : C → D) (c : C) :
    (map f).obj (of c) = of (f c) := rfl

theorem map_tensorUnit {C : Type u₁} {D : Type u₂} (f : C → D) :
    (map f).obj (𝟙_ (FreeSymMonCat C)) = 𝟙_ (FreeSymMonCat D) := rfl

theorem map_tensorObj {C : Type u₁} {D : Type u₂} (f : C → D) (xs ys : FreeSymMonCat C) :
    (map f).obj (xs ⊗ ys) = (map f).obj xs ⊗ (map f).obj ys := FreeSymMonCat.ext List.map_append

private lemma map_map_val {C : Type u₁} {D : Type u₂} (f : C → D) {xs ys : FreeSymMonCat C}
    (φ : xs ⟶ ys) (i : Fin ((map f).obj xs).toList.length) :
    (((map f).map φ).toEquiv i : ℕ) =
      (φ.toEquiv ⟨i, Nat.lt_of_lt_of_eq i.isLt (List.length_map f)⟩ : ℕ) := rfl

instance {C : Type u₁} {D : Type u₂} (f : C → D) : (map f).Monoidal :=
  (Functor.StrictMonoidal.coreMonoidalOfEq (map f) (map_tensorUnit f) (map_tensorObj f)
    (fun {xs ys} φ zs ↦ by
      apply fs_hom_ext_val; intro i
      rw [fs_comp_eqToHom_val, fs_whiskerRight_val, fs_eqToHom_comp_val, map_map_val,
        fs_whiskerRight_val]
      by_cases h : (i : ℕ) < xs.toList.length
      · have h' : (i : ℕ) < ((map f).obj xs).toList.length := by simpa [map_obj] using h
        simp only [h, h', ↓reduceDIte, map_map_val]
      · have h' : ¬ (i : ℕ) < ((map f).obj xs).toList.length := by simpa [map_obj] using h
        simp only [h, h', ↓reduceDIte])
    (fun {xs ys} zs φ ↦ by
      apply fs_hom_ext_val; intro i
      rw [fs_comp_eqToHom_val, fs_whiskerLeft_val, fs_eqToHom_comp_val, map_map_val,
        fs_whiskerLeft_val]
      by_cases h : (i : ℕ) < zs.toList.length
      · have h' : (i : ℕ) < ((map f).obj zs).toList.length := by simpa [map_obj] using h
        simp only [h, h', ↓reduceDIte]
      · have h' : ¬ (i : ℕ) < ((map f).obj zs).toList.length := by simpa [map_obj] using h
        simp only [h, h', ↓reduceDIte]; rw [map_map_val]
        simp only [map_obj, List.length_map])).toMonoidal

instance {C : Type u₁} {D : Type u₂} (f : C → D) : (map f).StrictMonoidal where
  map_tensorUnit := map_tensorUnit f
  map_tensorObj := map_tensorObj f
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

instance {C : Type u₁} {D : Type u₂} (f : C → D) : (map f).Braided where
  braided xs ys := by
    apply fs_hom_ext_val; intro i
    rw [Functor.StrictMonoidal.μ_eqToHom, Functor.StrictMonoidal.μ_eqToHom, fs_comp_eqToHom_val,
      fs_braiding_val, fs_eqToHom_comp_val, map_map_val, fs_braiding_val]
    simp only [map_obj, List.length_map]

theorem map_id (C : Type u) : map (id : C → C) = 𝟭 (FreeSymMonCat C) := by
  refine Functor.ext (fun xs ↦ FreeSymMonCat.ext (by simp [map_obj])) fun {xs ys} φ ↦ ?_
  apply fs_hom_ext_val; intro i
  rw [fs_eqToHom_comp_val, fs_comp_eqToHom_val, map_map_val]
  rfl

theorem map_comp {C : Type u₁} {D : Type u₂} {E : Type u₃} (f : C → D) (g : D → E) :
    map (g ∘ f) = map f ⋙ map g := by
  refine Functor.ext (fun xs ↦ FreeSymMonCat.ext (by simp [map_obj])) fun {xs ys} φ ↦ ?_
  apply fs_hom_ext_val; intro i
  rw [fs_eqToHom_comp_val, fs_comp_eqToHom_val, map_map_val, Functor.comp_map, map_map_val,
    map_map_val]

end Functoriality


/-! ### 5. Concrete Non-Degeneracy and Separation Witnesses -/

section Witnesses

/-- Explicit swap isomorphism `[true, false] ≅ [false, true]` in `FreeSymMonCat Bool`. -/
def swapBoolIso : (of true ⊗ of false : FreeSymMonCat Bool) ≅ of false ⊗ of true :=
  β_ (of true) (of false)

/-- For any element `c : C`, the object `of c ⊗ of c` in `FreeSymMonCat C` admits a non-identity
automorphism given by the symmetry braiding `β_ (of c) (of c)`. -/
theorem exists_ne_id_end_pair {C : Type u} (c : C) :
    ∃ f : (of c ⊗ of c : FreeSymMonCat C) ⟶ of c ⊗ of c, f ≠ 𝟙 _ := by
  refine ⟨(β_ (of c) (of c)).hom, fun h ↦ ?_⟩
  let i0 : Fin (of c ⊗ of c).toList.length := ⟨0, Nat.zero_lt_two⟩
  have hval := congrArg (fun g : (of c ⊗ of c : FreeSymMonCat C) ⟶ of c ⊗ of c ↦
    (g.toEquiv i0 : ℕ)) h
  rw [fs_braiding_val, toEquiv_id, Equiv.refl_apply] at hval
  change (if 0 < (of c).toList.length then 0 + (of c).toList.length else 0 - (of c).toList.length) =
    0 at hval
  simp [of_toList] at hval

/-- Distinct generators `c₁ ≠ c₂` have an empty morphism type `of c₁ ⟶ of c₂` in
`FreeSymMonCat C`. -/
theorem isEmpty_hom_of_ne {C : Type u} {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    IsEmpty (of c₁ ⟶ of c₂) :=
  ⟨fun f ↦ by
    let i0 : Fin (of c₁).toList.length := ⟨0, Nat.zero_lt_one⟩
    have h := congrArg Option.some (f.map_get i0)
    rw [Fin.getElem_fin, Fin.getElem_fin, ← List.getElem?_eq_getElem,
      ← List.getElem?_eq_getElem] at h
    have h0 : (f.toEquiv i0 : ℕ) = 0 := Nat.lt_one_iff.mp (f.toEquiv i0).2
    have hi0 : (i0 : ℕ) = 0 := rfl
    rw [h0, hi0, of_toList, of_toList] at h
    exact hne (Option.some.inj h).symm⟩

end Witnesses

end FreeSymMonCat

end CategoryTheory
