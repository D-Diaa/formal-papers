module

public import PaperLib.CategoryTheory.Monoidal.Parameterized
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct

/-!
# Direct Sums of Linear Categories, Strict Linear Endofunctors, and Group Tower Representations

This module develops three foundational constructions used in categorical representation theory
for towers of groups:

1. **Direct sum of categories (`DirectSumCat`)**: Given a family of categories `C : ι → Type u`,
   the objects of `DirectSumCat ι C` are finitely supported families `(Xᵢ)_{i ∈ ι}` whose
   components are zero objects outside a finite set, and morphisms are componentwise families.
   We equip `DirectSumCat ι C` with `Category`, `Preadditive`, `CategoryTheory.Linear R`,
   `HasZeroObject`, `HasBinaryBiproducts`, and `HasFiniteBiproducts` instances, together with
   canonical inclusion functors `incl i` (full, faithful, additive, `R`-linear) and projection
   functors `proj i` (additive, `R`-linear) satisfying `incl i ⋙ proj i ≅ 𝟭 (C i)`.
2. **Strict `R`-linear monoidal category of `R`-linear endofunctors (`LinearEndCat`)**: Objects
   are `R`-linear endofunctors on an `R`-linear category `C` and morphisms are natural
   transformations. The tensor product is given by representation-theoretic composition order
   `(F ⊗ G)(X) = F(G(X))`, making `LinearEndCat R C` a `MonoidalPreadditive`,
   `MonoidalLinear R`, and `IsStrictMonoidal` category whose associator and unitors are
   definitional identities.
3. **Group towers and finite-dimensional representations (`GroupTower`, `TowerFDRepCat`)**:
   A `GroupTower` consists of a sequence of groups `G₀ ↪ G₁ ↪ G₂ ↪ ⋯` with injective transition
   homomorphisms. We define the tower representation category `TowerFDRepCat R T`, construct the
   canonical symmetric group tower `symmetricGroupTower` and wreath product tower
   `wreathProductTower H`, and exhibit non-zero trivial representation objects in each degree.
-/

public section

universe w v u r

namespace CategoryTheory.TowerRep

open CategoryTheory
open CategoryTheory.Limits
open scoped MonoidalCategory ZeroObject

/-! ### 1. Direct sum of categories -/

/-- The direct sum category `⨁_{i ∈ ι} C i` whose objects are families of objects `component i`
that are zero objects for all but finitely many indices `i : ι`. -/
structure DirectSumCat (ι : Type w) (C : ι → Type u) [∀ i, Category.{v} (C i)] :
    Type (max w u) where
  /-- The component object at index `i`. -/
  component : ∀ i, C i
  /-- Only finitely many components fail to be zero objects. -/
  finite_support : {i : ι | ¬ IsZero (component i)}.Finite

namespace DirectSumCat

section Category

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- Morphisms in `DirectSumCat ι C` are componentwise families of morphisms. -/
@[ext]
structure Hom (X Y : DirectSumCat ι C) : Type (max w v) where
  /-- The component morphism at index `i`. -/
  app : ∀ i, X.component i ⟶ Y.component i

/-- Category structure on `DirectSumCat ι C` with componentwise identity and composition. -/
instance instCategory : Category.{max w v} (DirectSumCat ι C) where
  Hom := Hom
  id X := ⟨fun i ↦ 𝟙 (X.component i)⟩
  comp f g := ⟨fun i ↦ f.app i ≫ g.app i⟩
  id_comp f := by
    ext i
    exact Category.id_comp (f.app i)
  comp_id f := by
    ext i
    exact Category.comp_id (f.app i)
  assoc f g h := by
    ext i
    exact Category.assoc (f.app i) (g.app i) (h.app i)

/-- Extensionality for morphisms in `DirectSumCat ι C`. -/
@[ext]
theorem hom_ext {X Y : DirectSumCat ι C} {f g : X ⟶ Y} (h : ∀ i, f.app i = g.app i) :
    f = g :=
  Hom.ext (funext h)

/-- Component evaluation of the identity morphism in `DirectSumCat ι C`. -/
@[simp]
theorem id_app (X : DirectSumCat ι C) (i : ι) :
    (𝟙 X : X ⟶ X).app i = 𝟙 (X.component i) :=
  rfl

/-- Component evaluation of a composition in `DirectSumCat ι C`. -/
@[simp]
theorem comp_app {X Y Z : DirectSumCat ι C} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    (f ≫ g).app i = f.app i ≫ g.app i :=
  rfl

/-- The canonical projection functor `proj C i : DirectSumCat ι C ⥤ C i` onto index `i`. -/
@[expose] def proj (C : ι → Type u) [∀ j, Category.{v} (C j)] (i : ι) :
    DirectSumCat ι C ⥤ C i where
  obj X := X.component i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unfolding lemma for `proj`. -/
theorem proj_def (C : ι → Type u) [∀ j, Category.{v} (C j)] (i : ι) :
    proj C i =
      { obj := fun X ↦ X.component i
        map := fun f ↦ f.app i
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } :=
  rfl

/-- Action of `proj C i` on objects. -/
@[simp]
theorem proj_obj (i : ι) (X : DirectSumCat ι C) :
    (proj C i).obj X = X.component i :=
  rfl

/-- Action of `proj C i` on morphisms. -/
@[simp]
theorem proj_map (i : ι) {X Y : DirectSumCat ι C} (f : X ⟶ Y) :
    (proj C i).map f = f.app i :=
  rfl

end Category

section Preadditive

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]

/-- Preadditive structure on `DirectSumCat ι C` with componentwise addition of morphisms. -/
instance instPreadditive : Preadditive (DirectSumCat ι C) where
  homGroup X Y :=
    { zero := ⟨fun _ ↦ 0⟩
      add := fun f g ↦ ⟨fun i ↦ f.app i + g.app i⟩
      neg := fun f ↦ ⟨fun i ↦ -f.app i⟩
      sub := fun f g ↦ ⟨fun i ↦ f.app i - g.app i⟩
      nsmul := fun n f ↦ ⟨fun i ↦ n • f.app i⟩
      zsmul := fun n f ↦ ⟨fun i ↦ n • f.app i⟩
      add_assoc := fun _ _ _ ↦ by ext i; exact add_assoc _ _ _
      zero_add := fun _ ↦ by ext i; exact zero_add _
      add_zero := fun _ ↦ by ext i; exact add_zero _
      nsmul_zero := fun f ↦ by ext i; exact AddMonoid.nsmul_zero (f.app i)
      nsmul_succ := fun n f ↦ by ext i; exact AddMonoid.nsmul_succ n (f.app i)
      zsmul_zero' := fun f ↦ by ext i; exact SubNegMonoid.zsmul_zero' (f.app i)
      zsmul_succ' := fun n f ↦ by ext i; exact SubNegMonoid.zsmul_succ' n (f.app i)
      zsmul_neg' := fun n f ↦ by ext i; exact SubNegMonoid.zsmul_neg' n (f.app i)
      neg_add_cancel := fun _ ↦ by ext i; exact neg_add_cancel _
      sub_eq_add_neg := fun _ _ ↦ by ext i; exact sub_eq_add_neg _ _
      add_comm := fun _ _ ↦ by ext i; exact add_comm _ _ }
  add_comp _ _ _ f f' g := by
    ext i
    exact Preadditive.add_comp _ _ _ (f.app i) (f'.app i) (g.app i)
  comp_add _ _ _ f g g' := by
    ext i
    exact Preadditive.comp_add _ _ _ (f.app i) (g.app i) (g'.app i)

/-- Component evaluation of the zero morphism in `DirectSumCat ι C`. -/
@[simp]
theorem zero_app (X Y : DirectSumCat ι C) (i : ι) :
    (0 : X ⟶ Y).app i = 0 :=
  rfl

/-- Component evaluation of a sum of morphisms in `DirectSumCat ι C`. -/
@[simp]
theorem add_app {X Y : DirectSumCat ι C} (f g : X ⟶ Y) (i : ι) :
    (f + g).app i = f.app i + g.app i :=
  rfl

/-- Component evaluation of the negation of a morphism in `DirectSumCat ι C`. -/
@[simp]
theorem neg_app {X Y : DirectSumCat ι C} (f : X ⟶ Y) (i : ι) :
    (-f).app i = -f.app i :=
  rfl

/-- Component evaluation of a difference of morphisms in `DirectSumCat ι C`. -/
@[simp]
theorem sub_app {X Y : DirectSumCat ι C} (f g : X ⟶ Y) (i : ι) :
    (f - g).app i = f.app i - g.app i :=
  rfl

/-- The projection functor `proj C i` is additive. -/
instance instProjAdditive (i : ι) : (proj C i).Additive where
  map_add := rfl

/-- The projection functor `proj C i` preserves binary biproducts. -/
noncomputable instance instProjPreservesBinaryBiproducts (i : ι) :
    Limits.PreservesBinaryBiproducts (proj C i) :=
  Limits.preservesBinaryBiproducts_of_preservesBiproducts (proj C i)

end Preadditive

section Linear

variable {R : Type r} [Semiring R]
variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]
variable [∀ i, Preadditive (C i)] [∀ i, CategoryTheory.Linear R (C i)]

/-- `R`-linear category structure on `DirectSumCat ι C` with componentwise scalar action. -/
instance instLinear : CategoryTheory.Linear R (DirectSumCat ι C) where
  homModule X Y :=
    { smul := fun c f ↦ ⟨fun i ↦ c • f.app i⟩
      one_smul := fun f ↦ by ext i; exact one_smul R (f.app i)
      mul_smul := fun c d f ↦ by ext i; exact mul_smul c d (f.app i)
      smul_zero := fun c ↦ by ext i; exact smul_zero c
      smul_add := fun c f g ↦ by ext i; exact smul_add c (f.app i) (g.app i)
      add_smul := fun c d f ↦ by ext i; exact add_smul c d (f.app i)
      zero_smul := fun f ↦ by ext i; exact zero_smul R (f.app i) }
  smul_comp _ _ _ c f g := by
    ext i
    exact CategoryTheory.Linear.smul_comp _ _ _ c (f.app i) (g.app i)
  comp_smul _ _ _ f c g := by
    ext i
    exact CategoryTheory.Linear.comp_smul _ _ _ (f.app i) c (g.app i)

/-- Component evaluation of scalar multiplication on morphisms in `DirectSumCat ι C`. -/
@[simp]
theorem smul_app {X Y : DirectSumCat ι C} (c : R) (f : X ⟶ Y) (i : ι) :
    (c • f).app i = c • f.app i :=
  rfl

/-- The projection functor `proj C i` is `R`-linear. -/
instance instProjLinear (i : ι) : (proj C i).Linear R where
  map_smul _ _ := rfl

end Linear

section ZeroObject

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- An object in `DirectSumCat ι C` is a zero object iff every component is a zero object. -/
theorem isZero_iff [∀ i, HasZeroObject (C i)] (X : DirectSumCat ι C) :
    IsZero X ↔ ∀ i, IsZero (X.component i) := by
  constructor
  · intro hX i
    refine ⟨fun Y ↦ ?_, fun Y ↦ ?_⟩
    · classical
      let Z : DirectSumCat ι C :=
        { component := fun j ↦ if h : j = i then h ▸ Y else 0
          finite_support := by
            refine (Set.finite_singleton i).subset ?_
            intro j hj
            by_contra hji
            have h0 : (if h : j = i then h ▸ Y else (0 : C j)) = 0 := dite_eq_right hji
            apply hj
            rw [h0]
            exact isZero_zero (C j) }
      have hZi : Z.component i = Y := dite_eq_left rfl
      have h1 : ∀ f g : X.component i ⟶ Y, f = g := by
        intro f g
        let φ₁ : X ⟶ Z :=
          ⟨fun j ↦ if h : j = i then by subst h; exact f ≫ eqToHom hZi.symm
            else
              have hZj : Z.component j = 0 := dite_eq_right h
              (isZero_zero (C j)).from_ (X.component j) ≫ eqToHom hZj.symm⟩
        let φ₂ : X ⟶ Z :=
          ⟨fun j ↦ if h : j = i then by subst h; exact g ≫ eqToHom hZi.symm
            else
              have hZj : Z.component j = 0 := dite_eq_right h
              (isZero_zero (C j)).from_ (X.component j) ≫ eqToHom hZj.symm⟩
        have heq : φ₁ = φ₂ := hX.eq_of_src φ₁ φ₂
        have happ := congrArg (fun u : X ⟶ Z ↦ u.app i) heq
        simp only [φ₁, φ₂] at happ
        exact (cancel_mono (eqToHom hZi.symm)).mp happ
      let u : X.component i ⟶ Y := (hX.to_ Z).app i ≫ eqToHom hZi
      exact ⟨⟨u⟩, fun f ↦ h1 f u⟩
    · classical
      let Z : DirectSumCat ι C :=
        { component := fun j ↦ if h : j = i then h ▸ Y else 0
          finite_support := by
            refine (Set.finite_singleton i).subset ?_
            intro j hj
            by_contra hji
            have h0 : (if h : j = i then h ▸ Y else (0 : C j)) = 0 := dite_eq_right hji
            apply hj
            rw [h0]
            exact isZero_zero (C j) }
      have hZi : Z.component i = Y := dite_eq_left rfl
      have h1 : ∀ f g : Y ⟶ X.component i, f = g := by
        intro f g
        let φ₁ : Z ⟶ X :=
          ⟨fun j ↦ if h : j = i then by subst h; exact eqToHom hZi ≫ f
            else
              have hZj : Z.component j = 0 := dite_eq_right h
              eqToHom hZj ≫ (isZero_zero (C j)).to_ (X.component j)⟩
        let φ₂ : Z ⟶ X :=
          ⟨fun j ↦ if h : j = i then by subst h; exact eqToHom hZi ≫ g
            else
              have hZj : Z.component j = 0 := dite_eq_right h
              eqToHom hZj ≫ (isZero_zero (C j)).to_ (X.component j)⟩
        have heq : φ₁ = φ₂ := hX.eq_of_tgt φ₁ φ₂
        have happ := congrArg (fun u : Z ⟶ X ↦ u.app i) heq
        simp only [φ₁, φ₂] at happ
        exact (cancel_epi (eqToHom hZi)).mp happ
      let u : Y ⟶ X.component i := eqToHom hZi.symm ≫ (hX.from_ Z).app i
      exact ⟨⟨u⟩, fun f ↦ h1 f u⟩
  · intro hX
    refine ⟨fun Y ↦ ?_, fun Y ↦ ?_⟩
    · refine ⟨⟨⟨fun i ↦ (hX i).to_ (Y.component i)⟩⟩, fun f ↦ ?_⟩
      ext i
      exact (hX i).eq_of_src _ _
    · refine ⟨⟨⟨fun i ↦ (hX i).from_ (Y.component i)⟩⟩, fun f ↦ ?_⟩
      ext i
      exact (hX i).eq_of_tgt _ _

/-- The canonical componentwise zero object in `DirectSumCat ι C`. -/
noncomputable def zeroObj (ι : Type w) (C : ι → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, HasZeroObject (C i)] : DirectSumCat ι C where
  component i := 0
  finite_support := by
    have hempty : {i : ι | ¬ IsZero (0 : C i)} = ∅ := by
      ext i
      simp [isZero_zero]
    rw [hempty]
    exact Set.finite_empty

/-- Component evaluation of `zeroObj`. -/
@[simp]
theorem zeroObj_component [∀ i, HasZeroObject (C i)] (i : ι) :
    (zeroObj ι C).component i = 0 := by
  rfl

/-- `zeroObj ι C` is a zero object in `DirectSumCat ι C`. -/
theorem isZero_zeroObj [∀ i, HasZeroObject (C i)] : IsZero (zeroObj ι C) :=
  (isZero_iff (zeroObj ι C)).mpr fun i ↦ by
    rw [zeroObj_component]
    exact isZero_zero (C i)

/-- `DirectSumCat ι C` has a zero object whenever each `C i` does. -/
instance instHasZeroObject [∀ i, HasZeroObject (C i)] : HasZeroObject (DirectSumCat ι C) :=
  isZero_zeroObj.hasZeroObject

/-- Every component of the zero object in `DirectSumCat ι C` is a zero object. -/
@[simp]
theorem isZero_zero_component [∀ i, HasZeroObject (C i)] (i : ι) :
    IsZero ((0 : DirectSumCat ι C).component i) :=
  (isZero_iff (0 : DirectSumCat ι C)).mp (isZero_zero _) i

end ZeroObject

section Biproducts

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]

private theorem isZero_biprod_of_isZero {D : Type u} [Category.{v} D] [Preadditive D]
    {X Y : D} [HasBinaryBiproduct X Y] (hX : IsZero X) (hY : IsZero Y) :
    IsZero (X ⊞ Y) := by
  rw [IsZero.iff_id_eq_zero, ← biprod.total]
  have h1 : (biprod.inl : X ⟶ X ⊞ Y) = 0 := hX.eq_of_src _ _
  have h2 : (biprod.inr : Y ⟶ X ⊞ Y) = 0 := hY.eq_of_src _ _
  simp [h1, h2]

/-- The componentwise binary biproduct object in `DirectSumCat ι C`. -/
noncomputable def biprodObj [∀ i, HasBinaryBiproducts (C i)]
    (X Y : DirectSumCat ι C) : DirectSumCat ι C where
  component i := X.component i ⊞ Y.component i
  finite_support := by
    refine (X.finite_support.union Y.finite_support).subset ?_
    intro i hi
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hi (isZero_biprod_of_isZero hnot.1 hnot.2)

/-- Component evaluation of `biprodObj`. -/
@[simp]
theorem biprodObj_component [∀ i, HasBinaryBiproducts (C i)]
    (X Y : DirectSumCat ι C) (i : ι) :
    (biprodObj X Y).component i = (X.component i ⊞ Y.component i) := by
  rfl

/-- `DirectSumCat ι C` has binary biproducts whenever each `C i` is preadditive and has binary
biproducts. -/
instance instHasBinaryBiproducts [∀ i, HasBinaryBiproducts (C i)] :
    HasBinaryBiproducts (DirectSumCat ι C) where
  has_binary_biproduct X Y := by
    let b : BinaryBicone X Y :=
      { pt := biprodObj X Y
        fst := ⟨fun i ↦ biprod.fst⟩
        snd := ⟨fun i ↦ biprod.snd⟩
        inl := ⟨fun i ↦ biprod.inl⟩
        inr := ⟨fun i ↦ biprod.inr⟩
        inl_fst := by ext i; exact biprod.inl_fst
        inl_snd := by ext i; exact biprod.inl_snd
        inr_fst := by ext i; exact biprod.inr_fst
        inr_snd := by ext i; exact biprod.inr_snd }
    refine HasBinaryBiproduct.mk
      { bicone := b
        isBilimit := isBinaryBilimitOfTotal b (by ext i; exact biprod.total) }

/-- `DirectSumCat ι C` has all finite biproducts whenever each `C i` is preadditive with a zero
object and binary biproducts. -/
instance instHasFiniteBiproducts [∀ i, HasZeroObject (C i)] [∀ i, HasBinaryBiproducts (C i)] :
    HasFiniteBiproducts (DirectSumCat ι C) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

end Biproducts

section InclusionObj

variable {ι : Type w} [DecidableEq ι] (C : ι → Type u) [∀ j, Category.{v} (C j)]
variable [∀ j, HasZeroObject (C j)]

/-- Object map for the canonical inclusion functor `C i ⥤ DirectSumCat ι C`. -/
@[expose] noncomputable def inclObj (i : ι) (M : C i) : DirectSumCat ι C where
  component j := if h : j = i then h ▸ M else 0
  finite_support := by
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    by_contra hji
    have h0 : (if h : j = i then h ▸ M else (0 : C j)) = 0 := dite_eq_right hji
    apply hj
    rw [h0]
    exact isZero_zero (C j)

/-- Unfolding lemma for `inclObj` at the matching index. -/
@[simp]
theorem inclObj_component_self (i : ι) (M : C i) :
    (inclObj C i M).component i = M := by
  change (if h : i = i then h ▸ M else 0) = M
  exact dite_eq_left rfl

/-- Unfolding lemma for `inclObj` at a distinct index. -/
@[simp]
theorem inclObj_component_ne (i : ι) (M : C i) {j : ι} (h : j ≠ i) :
    (inclObj C i M).component j = 0 := by
  change (if h' : j = i then h' ▸ M else 0) = 0
  exact dite_eq_right h

end InclusionObj

section Inclusion

variable {ι : Type w} [DecidableEq ι] (C : ι → Type u) [∀ j, Category.{v} (C j)]
variable [∀ j, HasZeroMorphisms (C j)] [∀ j, HasZeroObject (C j)]

/-- Morphism map for the canonical inclusion functor `C i ⥤ DirectSumCat ι C`. -/
@[expose] noncomputable def inclMap (i : ι) {M N : C i} (f : M ⟶ N) :
    inclObj C i M ⟶ inclObj C i N where
  app j :=
    if h : j = i then
      by
        subst h
        exact eqToHom (inclObj_component_self C j M) ≫ f ≫
          eqToHom (inclObj_component_self C j N).symm
    else
      0

/-- Component evaluation of `inclMap` at the matching index. -/
@[simp]
theorem inclMap_app_self (i : ι) {M N : C i} (f : M ⟶ N) :
    (inclMap C i f).app i =
      eqToHom (inclObj_component_self C i M) ≫ f ≫ eqToHom (inclObj_component_self C i N).symm :=
  dite_eq_left rfl

/-- Component evaluation of `inclMap` at a distinct index. -/
@[simp]
theorem inclMap_app_ne (i : ι) {M N : C i} (f : M ⟶ N) {j : ι} (h : j ≠ i) :
    (inclMap C i f).app j = 0 :=
  dite_eq_right h

/-- The canonical inclusion functor `incl C i : C i ⥤ DirectSumCat ι C` sending an object `M`
to the family supported at index `i` with value `M`. -/
@[expose] noncomputable def incl (i : ι) : C i ⥤ DirectSumCat ι C where
  obj M := inclObj C i M
  map f := inclMap C i f
  map_id M := by
    ext j
    by_cases h : j = i
    · subst h
      simp
    · rw [inclMap_app_ne C i (𝟙 M) h, id_app]
      have hz : IsZero ((inclObj C i M).component j) := by
        rw [inclObj_component_ne C i M h]
        exact isZero_zero (C j)
      exact hz.eq_of_src _ _
  map_comp f g := by
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [inclMap_app_ne C i _ h]

/-- Unfolding lemma for `incl`. -/
theorem incl_def (i : ι) :
    incl C i =
      { obj := inclObj C i
        map := inclMap C i
        map_id := (incl C i).map_id
        map_comp := (incl C i).map_comp } :=
  rfl

/-- Action of `incl C i` on objects. -/
@[simp]
theorem incl_obj (i : ι) (M : C i) :
    (incl C i).obj M = inclObj C i M :=
  rfl

/-- Action of `incl C i` on morphisms. -/
@[simp]
theorem incl_map (i : ι) {M N : C i} (f : M ⟶ N) :
    (incl C i).map f = inclMap C i f :=
  rfl

/-- The inclusion functor `incl C i` is faithful. -/
instance instInclFaithful (i : ι) : (incl C i).Faithful where
  map_injective {M N} f g hfg := by
    have happ := congrArg (fun u : (incl C i).obj M ⟶ (incl C i).obj N ↦ u.app i) hfg
    simp only [incl_map, inclMap_app_self] at happ
    exact (cancel_mono (eqToHom (inclObj_component_self C i N).symm)).mp
      ((cancel_epi (eqToHom (inclObj_component_self C i M))).mp happ)

/-- The inclusion functor `incl C i` is full. -/
noncomputable instance instInclFull (i : ι) : (incl C i).Full where
  map_surjective {M N} φ := by
    refine ⟨eqToHom (inclObj_component_self C i M).symm ≫ φ.app i ≫
      eqToHom (inclObj_component_self C i N), ?_⟩
    ext j
    by_cases h : j = i
    · subst h
      simp
    · rw [incl_map, inclMap_app_ne C i _ h]
      have hz : IsZero ((inclObj C i M).component j) := by
        rw [inclObj_component_ne C i M h]
        exact isZero_zero (C j)
      exact hz.eq_of_src _ _

/-- The composite `incl C i ⋙ proj C i` is naturally isomorphic to the identity functor on `C i`. -/
noncomputable def projCompInclSelf (i : ι) : incl C i ⋙ proj C i ≅ 𝟭 (C i) :=
  NatIso.ofComponents
    (fun M ↦ eqToIso (inclObj_component_self C i M))
    (fun {M N} f ↦ by simp)

/-- Component of `projCompInclSelf` at an object `M`. -/
@[simp]
theorem projCompInclSelf_hom_app (i : ι) (M : C i) :
    (projCompInclSelf C i).hom.app M = eqToHom (inclObj_component_self C i M) := by
  rfl

/-- Inverse component of `projCompInclSelf` at an object `M`. -/
@[simp]
theorem projCompInclSelf_inv_app (i : ι) (M : C i) :
    (projCompInclSelf C i).inv.app M = eqToHom (inclObj_component_self C i M).symm := by
  rfl

/-- Projecting an object included at index `i` onto a distinct index `j ≠ i` yields a zero
object. -/
theorem isZero_proj_comp_incl_of_ne {i j : ι} (hij : i ≠ j) (M : C i) :
    IsZero ((proj C j).obj ((incl C i).obj M)) := by
  simp only [proj_obj, incl_obj, inclObj_component_ne C i M hij.symm]
  exact isZero_zero (C j)

end Inclusion

section InclusionLinear

variable {ι : Type w} [DecidableEq ι] (C : ι → Type u) [∀ j, Category.{v} (C j)]
variable [∀ j, Preadditive (C j)] [∀ j, HasZeroObject (C j)]

/-- The inclusion functor `incl C i` is additive. -/
instance instInclAdditive (i : ι) : (incl C i).Additive where
  map_add {M N} f g := by
    ext j
    rw [add_app]
    by_cases h : j = i
    · subst h
      simp [Preadditive.comp_add, Preadditive.add_comp]
      rfl
    · simp only [incl_map, inclMap_app_ne C i _ h]
      exact (add_zero (0 : (inclObj C i M).component j ⟶ (inclObj C i N).component j)).symm

/-- The inclusion functor `incl C i` preserves binary biproducts. -/
noncomputable instance instInclPreservesBinaryBiproducts (i : ι) :
    Limits.PreservesBinaryBiproducts (incl C i) :=
  Limits.preservesBinaryBiproducts_of_preservesBiproducts (incl C i)

/-- The inclusion functor `incl C i` is `R`-linear. -/
instance instInclLinear {R : Type r} [Semiring R] [∀ j, CategoryTheory.Linear R (C j)] (i : ι) :
    (incl C i).Linear R where
  map_smul {M N} f c := by
    ext j
    rw [smul_app]
    by_cases h : j = i
    · subst h
      simp
      rfl
    · simp only [incl_map, inclMap_app_ne C i _ h]
      exact (smul_zero c : c • (0 : (inclObj C i M).component j ⟶
        (inclObj C i N).component j) = 0).symm

end InclusionLinear

end DirectSumCat

/-! ### 2. Strict `R`-linear monoidal category of `R`-linear endofunctors -/

/-- The category of `R`-linear endofunctors on an `R`-linear category `C`. -/
structure LinearEndCat (R : Type w) [Semiring R] (C : Type u) [Category.{v} C]
    [Preadditive C] [CategoryTheory.Linear R C] : Type (max u v) where
  /-- The underlying endofunctor `C ⥤ C`. -/
  functor : C ⥤ C
  /-- Additivity of the underlying endofunctor. -/
  additive : functor.Additive := by infer_instance
  /-- `R`-linearity of the underlying endofunctor. -/
  linear : functor.Linear R := by infer_instance

attribute [instance] LinearEndCat.additive LinearEndCat.linear

namespace LinearEndCat

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C]
variable [Preadditive C] [CategoryTheory.Linear R C]

/-- Morphisms in `LinearEndCat R C` are natural transformations between the underlying
endofunctors. -/
@[ext]
structure Hom (F G : LinearEndCat R C) : Type (max u v) where
  /-- The component morphism at each object `X : C`. -/
  app : ∀ X : C, F.functor.obj X ⟶ G.functor.obj X
  /-- Naturality of the components. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y),
    F.functor.map f ≫ app Y = app X ≫ G.functor.map f := by cat_disch

/-- Convert a morphism in `LinearEndCat R C` to a Mathlib natural transformation. -/
def Hom.toNatTrans {F G : LinearEndCat R C} (η : Hom F G) : F.functor ⟶ G.functor where
  app := η.app
  naturality := @η.naturality

/-- Convert a Mathlib natural transformation into a morphism in `LinearEndCat R C`. -/
def Hom.ofNatTrans {F G : LinearEndCat R C} (η : F.functor ⟶ G.functor) : Hom F G where
  app := η.app
  naturality := @η.naturality

/-- Component evaluation of `Hom.toNatTrans`. -/
@[simp]
theorem Hom.toNatTrans_app {F G : LinearEndCat R C} (η : Hom F G) (X : C) :
    η.toNatTrans.app X = η.app X := by
  rfl

/-- Component evaluation of `Hom.ofNatTrans`. -/
@[simp]
theorem Hom.ofNatTrans_app {F G : LinearEndCat R C} (η : F.functor ⟶ G.functor) (X : C) :
    (Hom.ofNatTrans η).app X = η.app X := by
  rfl

/-- Converting a `NatTrans` via `Hom.ofNatTrans` and back recovers the original `NatTrans`. -/
@[simp]
theorem Hom.toNatTrans_ofNatTrans {F G : LinearEndCat R C} (η : F.functor ⟶ G.functor) :
    (Hom.ofNatTrans η).toNatTrans = η := by
  rfl

/-- Converting a morphism in `LinearEndCat R C` to a `NatTrans` and back recovers it. -/
@[simp]
theorem Hom.ofNatTrans_toNatTrans {F G : LinearEndCat R C} (η : Hom F G) :
    Hom.ofNatTrans η.toNatTrans = η := by
  rfl

/-- Category structure on `LinearEndCat R C` via vertical composition of natural transformations. -/
instance instCategory : Category.{max u v} (LinearEndCat R C) where
  Hom := Hom
  id F := ⟨fun X ↦ 𝟙 (F.functor.obj X), fun f ↦ by simp⟩
  comp η θ :=
    ⟨fun X ↦ η.app X ≫ θ.app X,
     fun f ↦ by rw [← Category.assoc, η.naturality f, Category.assoc, θ.naturality f,
       Category.assoc]⟩
  id_comp η := by ext X; exact Category.id_comp (η.app X)
  comp_id η := by ext X; exact Category.comp_id (η.app X)
  assoc η θ ξ := by ext X; exact Category.assoc (η.app X) (θ.app X) (ξ.app X)

/-- `Hom.toNatTrans` preserves the identity morphism. -/
@[simp]
theorem Hom.toNatTrans_id (F : LinearEndCat R C) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.functor := by
  rfl

/-- `Hom.toNatTrans` preserves composition of morphisms. -/
@[simp]
theorem Hom.toNatTrans_comp {F G H : LinearEndCat R C} (η : F ⟶ G) (θ : G ⟶ H) :
    (η ≫ θ).toNatTrans = η.toNatTrans ≫ θ.toNatTrans := by
  rfl

/-- Extensionality for morphisms in `LinearEndCat R C`. -/
@[ext]
theorem hom_ext {F G : LinearEndCat R C} {η θ : F ⟶ G} (h : ∀ X, η.app X = θ.app X) :
    η = θ :=
  Hom.ext (funext h)

/-- Component evaluation of the identity morphism in `LinearEndCat R C`. -/
@[simp]
theorem id_app (F : LinearEndCat R C) (X : C) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- Component evaluation of vertical composition in `LinearEndCat R C`. -/
@[simp]
theorem comp_app {F G H : LinearEndCat R C} (η : F ⟶ G) (θ : G ⟶ H) (X : C) :
    (η ≫ θ).app X = η.app X ≫ θ.app X :=
  rfl

/-- Preadditive structure on `LinearEndCat R C` with componentwise addition of natural
transformations. -/
instance instPreadditive : Preadditive (LinearEndCat R C) where
  homGroup F G :=
    { zero := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
      add := fun η θ ↦
        ⟨fun X ↦ η.app X + θ.app X,
         fun f ↦ by simp [Preadditive.comp_add, Preadditive.add_comp, η.naturality, θ.naturality]⟩
      neg := fun η ↦
        ⟨fun X ↦ -η.app X,
         fun f ↦ by simp [η.naturality]⟩
      sub := fun η θ ↦
        ⟨fun X ↦ η.app X - θ.app X,
         fun f ↦ by simp [Preadditive.comp_sub, Preadditive.sub_comp, η.naturality, θ.naturality]⟩
      nsmul := fun n η ↦
        ⟨fun X ↦ n • η.app X,
         fun f ↦ by simp [η.naturality]⟩
      zsmul := fun n η ↦
        ⟨fun X ↦ n • η.app X,
         fun f ↦ by simp [η.naturality]⟩
      add_assoc := fun _ _ _ ↦ by ext X; exact add_assoc _ _ _
      zero_add := fun _ ↦ by ext X; exact zero_add _
      add_zero := fun _ ↦ by ext X; exact add_zero _
      nsmul_zero := fun η ↦ by ext X; exact AddMonoid.nsmul_zero (η.app X)
      nsmul_succ := fun n η ↦ by ext X; exact AddMonoid.nsmul_succ n (η.app X)
      zsmul_zero' := fun η ↦ by ext X; exact SubNegMonoid.zsmul_zero' (η.app X)
      zsmul_succ' := fun n η ↦ by ext X; exact SubNegMonoid.zsmul_succ' n (η.app X)
      zsmul_neg' := fun n η ↦ by ext X; exact SubNegMonoid.zsmul_neg' n (η.app X)
      neg_add_cancel := fun _ ↦ by ext X; exact neg_add_cancel _
      sub_eq_add_neg := fun _ _ ↦ by ext X; exact sub_eq_add_neg _ _
      add_comm := fun _ _ ↦ by ext X; exact add_comm _ _ }
  add_comp _ _ _ η η' θ := by
    ext X
    exact Preadditive.add_comp _ _ _ (η.app X) (η'.app X) (θ.app X)
  comp_add _ _ _ η θ θ' := by
    ext X
    exact Preadditive.comp_add _ _ _ (η.app X) (θ.app X) (θ'.app X)

/-- Component evaluation of the zero natural transformation in `LinearEndCat R C`. -/
@[simp]
theorem zero_app (F G : LinearEndCat R C) (X : C) :
    (0 : F ⟶ G).app X = 0 :=
  rfl

/-- Component evaluation of a sum of natural transformations in `LinearEndCat R C`. -/
@[simp]
theorem add_app {F G : LinearEndCat R C} (η θ : F ⟶ G) (X : C) :
    (η + θ).app X = η.app X + θ.app X :=
  rfl

/-- Component evaluation of the negation of a natural transformation in `LinearEndCat R C`. -/
@[simp]
theorem neg_app {F G : LinearEndCat R C} (η : F ⟶ G) (X : C) :
    (-η).app X = -η.app X :=
  rfl

/-- Component evaluation of a difference of natural transformations in `LinearEndCat R C`. -/
@[simp]
theorem sub_app {F G : LinearEndCat R C} (η θ : F ⟶ G) (X : C) :
    (η - θ).app X = η.app X - θ.app X :=
  rfl

/-- `R`-linear category structure on `LinearEndCat R C` with componentwise scalar action. -/
instance instLinear : CategoryTheory.Linear R (LinearEndCat R C) where
  homModule F G :=
    { smul := fun c η ↦
        ⟨fun X ↦ c • η.app X,
         fun f ↦ by simp [η.naturality]⟩
      one_smul := fun _ ↦ by ext X; exact one_smul R _
      mul_smul := fun _ _ _ ↦ by ext X; exact mul_smul _ _ _
      smul_zero := fun _ ↦ by ext X; exact smul_zero _
      smul_add := fun _ _ _ ↦ by ext X; exact smul_add _ _ _
      add_smul := fun _ _ _ ↦ by ext X; exact add_smul _ _ _
      zero_smul := fun _ ↦ by ext X; exact zero_smul R _ }
  smul_comp _ _ _ c η θ := by
    ext X
    exact CategoryTheory.Linear.smul_comp _ _ _ c (η.app X) (θ.app X)
  comp_smul _ _ _ η c θ := by
    ext X
    exact CategoryTheory.Linear.comp_smul _ _ _ (η.app X) c (θ.app X)

/-- Component evaluation of scalar multiplication in `LinearEndCat R C`. -/
@[simp]
theorem smul_app {F G : LinearEndCat R C} (c : R) (η : F ⟶ G) (X : C) :
    (c • η).app X = c • η.app X :=
  rfl

/-- Strict monoidal category structure on `LinearEndCat R C` with representation-theoretic
composition order `(F ⊗ G)(X) = F(G(X))`. -/
instance instMonoidalCategory : MonoidalCategory.{max u v} (LinearEndCat R C) where
  tensorUnit := ⟨𝟭 C, inferInstance, inferInstance⟩
  tensorObj F G := ⟨G.functor ⋙ F.functor, inferInstance, inferInstance⟩
  whiskerLeft F {G₁ G₂} η :=
    ⟨fun X ↦ F.functor.map (η.app X),
     fun f ↦ by
       change F.functor.map (G₁.functor.map f) ≫ F.functor.map (η.app _) =
         F.functor.map (η.app _) ≫ F.functor.map (G₂.functor.map f)
       rw [← F.functor.map_comp, ← F.functor.map_comp, η.naturality f]⟩
  whiskerRight {F₁ F₂} η G :=
    ⟨fun X ↦ η.app (G.functor.obj X),
     fun f ↦ η.naturality (G.functor.map f)⟩
  tensorHom {F₁ F₂ G₁ G₂} η θ :=
    ⟨fun X ↦ η.app (G₁.functor.obj X) ≫ F₂.functor.map (θ.app X),
     fun f ↦ by
       change F₁.functor.map (G₁.functor.map f) ≫
           η.app (G₁.functor.obj _) ≫ F₂.functor.map (θ.app _) =
         (η.app (G₁.functor.obj _) ≫ F₂.functor.map (θ.app _)) ≫
           F₂.functor.map (G₂.functor.map f)
       rw [← Category.assoc, η.naturality (G₁.functor.map f), Category.assoc,
         ← F₂.functor.map_comp, θ.naturality f, F₂.functor.map_comp, Category.assoc]⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := by ext X; rfl
  id_tensorHom_id _ _ := by
    ext X
    change 𝟙 _ ≫ _ = 𝟙 _
    simp
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    ext X
    change (f₁.app (X₂.functor.obj X) ≫ Y₁.functor.map (f₂.app X)) ≫
        (g₁.app (Y₂.functor.obj X) ≫ Z₁.functor.map (g₂.app X)) =
      (f₁.app (X₂.functor.obj X) ≫ g₁.app (X₂.functor.obj X)) ≫
        Z₁.functor.map (f₂.app X ≫ g₂.app X)
    rw [Category.assoc, ← Category.assoc (Y₁.functor.map (f₂.app X)) (g₁.app _),
      g₁.naturality (f₂.app X), Category.assoc, ← Z₁.functor.map_comp, Category.assoc]
  whiskerLeft_id F G := by
    ext X
    exact F.functor.map_id (G.functor.obj X)
  id_whiskerRight _ _ := by ext X; rfl
  associator_naturality _ _ _ := by ext X; simp
  leftUnitor_naturality _ := by ext X; simp
  rightUnitor_naturality _ := by ext X; simp
  pentagon _ _ _ _ := by ext X; simp
  triangle _ _ := by ext X; simp

/-- Action of the monoidal unit of `LinearEndCat R C` on objects of `C`. -/
@[simp]
theorem tensorUnit_functor_obj (X : C) :
    (𝟙_ (LinearEndCat R C)).functor.obj X = X :=
  rfl

/-- Action of the tensor product of `LinearEndCat R C` on objects of `C`. -/
@[simp]
theorem tensorObj_functor_obj (F G : LinearEndCat R C) (X : C) :
    (F ⊗ G).functor.obj X = F.functor.obj (G.functor.obj X) :=
  rfl

/-- Action of the monoidal unit of `LinearEndCat R C` on morphisms of `C`. -/
@[simp]
theorem tensorUnit_functor_map {X Y : C} (f : X ⟶ Y) :
    (𝟙_ (LinearEndCat R C)).functor.map f = f :=
  rfl

/-- Action of the tensor product of `LinearEndCat R C` on morphisms of `C`. -/
@[simp]
theorem tensorObj_functor_map (F G : LinearEndCat R C) {X Y : C} (f : X ⟶ Y) :
    (F ⊗ G).functor.map f = F.functor.map (G.functor.map f) :=
  rfl

/-- Component evaluation of the associator forward morphism in `LinearEndCat R C`. -/
@[simp]
theorem associator_hom_app (F G H : LinearEndCat R C) (X : C) :
    (α_ F G H).hom.app X = 𝟙 (F.functor.obj (G.functor.obj (H.functor.obj X))) :=
  rfl

/-- Component evaluation of the associator inverse morphism in `LinearEndCat R C`. -/
@[simp]
theorem associator_inv_app (F G H : LinearEndCat R C) (X : C) :
    (α_ F G H).inv.app X = 𝟙 (F.functor.obj (G.functor.obj (H.functor.obj X))) :=
  rfl

/-- Component evaluation of the left unitor forward morphism in `LinearEndCat R C`. -/
@[simp]
theorem leftUnitor_hom_app (F : LinearEndCat R C) (X : C) :
    (λ_ F).hom.app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- Component evaluation of the left unitor inverse morphism in `LinearEndCat R C`. -/
@[simp]
theorem leftUnitor_inv_app (F : LinearEndCat R C) (X : C) :
    (λ_ F).inv.app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- Component evaluation of the right unitor forward morphism in `LinearEndCat R C`. -/
@[simp]
theorem rightUnitor_hom_app (F : LinearEndCat R C) (X : C) :
    (ρ_ F).hom.app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- Component evaluation of the right unitor inverse morphism in `LinearEndCat R C`. -/
@[simp]
theorem rightUnitor_inv_app (F : LinearEndCat R C) (X : C) :
    (ρ_ F).inv.app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- Component evaluation of left whiskering in `LinearEndCat R C`. -/
@[simp]
theorem whiskerLeft_app (F : LinearEndCat R C) {G₁ G₂ : LinearEndCat R C} (η : G₁ ⟶ G₂) (X : C) :
    (F ◁ η).app X = F.functor.map (η.app X) :=
  rfl

/-- Component evaluation of right whiskering in `LinearEndCat R C`. -/
@[simp]
theorem whiskerRight_app {F₁ F₂ : LinearEndCat R C} (η : F₁ ⟶ F₂) (G : LinearEndCat R C) (X : C) :
    (η ▷ G).app X = η.app (G.functor.obj X) :=
  rfl

/-- Component evaluation of the horizontal tensor product of morphisms in `LinearEndCat R C`. -/
@[simp]
theorem tensorHom_app {F₁ F₂ G₁ G₂ : LinearEndCat R C} (η : F₁ ⟶ F₂) (θ : G₁ ⟶ G₂) (X : C) :
    (η ⊗ₘ θ).app X = η.app (G₁.functor.obj X) ≫ F₂.functor.map (θ.app X) :=
  rfl

/-- Alternate interchange form of `tensorHom_app`. -/
theorem tensorHom_app_eq_map_comp {F₁ F₂ G₁ G₂ : LinearEndCat R C}
    (η : F₁ ⟶ F₂) (θ : G₁ ⟶ G₂) (X : C) :
    (η ⊗ₘ θ).app X = F₁.functor.map (θ.app X) ≫ η.app (G₂.functor.obj X) := by
  rw [tensorHom_app, η.naturality (θ.app X)]

/-- `LinearEndCat R C` is monoidal preadditive. -/
instance instMonoidalPreadditive : MonoidalPreadditive (LinearEndCat R C) where
  whiskerLeft_zero := by intro _ _ _; ext X; simp
  zero_whiskerRight := by intro _ _ _; ext X; simp
  whiskerLeft_add := by intro _ _ _ _ _; ext X; simp
  add_whiskerRight := by intro _ _ _ _ _; ext X; simp

/-- `LinearEndCat R C` is monoidal `R`-linear. -/
instance instMonoidalLinear : MonoidalLinear R (LinearEndCat R C) where
  whiskerLeft_smul := by intro _ _ _ _ _; ext X; simp
  smul_whiskerRight := by intro _ _ _ _ _; ext X; simp

/-- `LinearEndCat R C` is a strict monoidal category: tensor associativity and unitality hold
definitionally. -/
instance instIsStrictMonoidal : IsStrictMonoidal (LinearEndCat R C) where
  tensorObj_assoc _ _ _ := rfl
  tensorUnit_tensorObj _ := rfl
  tensorObj_tensorUnit _ := rfl
  associator_eq_eqToIso _ _ _ := rfl
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl

end LinearEndCat

/-! ### 3. Group towers and tower representation categories -/

/-- A tower of groups `G₀ ↪ G₁ ↪ G₂ ↪ ⋯` indexed by `ℕ` with injective transition homomorphisms. -/
structure GroupTower : Type (u + 1) where
  /-- The `n`-th group in the tower. -/
  group : ℕ → Type u
  /-- The group structure on `group n`. -/
  instGroup : ∀ n, Group (group n)
  /-- The transition homomorphism `Gₙ →* Gₙ₊₁`. -/
  embed : ∀ n, group n →* group (n + 1)
  /-- Each transition homomorphism is injective. -/
  embed_injective : ∀ n, Function.Injective (embed n)

attribute [instance] GroupTower.instGroup

namespace GroupTower

/-- Characterization of equality under `T.embed n`. -/
@[simp]
theorem embed_inj (T : GroupTower.{u}) (n : ℕ) {x y : T.group n} :
    T.embed n x = T.embed n y ↔ x = y :=
  (T.embed_injective n).eq_iff

end GroupTower

/-- The tower representation category `⨁_{n ∈ ℕ} FDRep R (T.group n)` of a group tower `T`
over a commutative ring `R`. -/
abbrev TowerFDRepCat (R : Type w) [CommRing R] (T : GroupTower.{u}) :=
  DirectSumCat ℕ (fun n ↦ FDRep.{w, u} R (T.group n))

/-- The canonical embedding `Sₙ →* Sₙ₊₁` of symmetric groups fixing `Fin.last n`. -/
noncomputable def symmetricEmbed (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := n))

/-- Unfolding lemma for `symmetricEmbed`. -/
theorem symmetricEmbed_def (n : ℕ) :
    symmetricEmbed n = Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := n)) := by
  rfl

/-- `symmetricEmbed n σ` acts as `σ` on `Fin.castSucc i`. -/
@[simp]
theorem symmetricEmbed_castSucc (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    symmetricEmbed n σ i.castSucc = (σ i).castSucc :=
  Equiv.Perm.viaEmbedding_apply σ (Fin.castSuccEmb (n := n)) i

/-- `symmetricEmbed n σ` fixes `Fin.last n`. -/
@[simp]
theorem symmetricEmbed_last (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    symmetricEmbed n σ (Fin.last n) = Fin.last n := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem σ (Fin.castSuccEmb (n := n)) (Fin.last n) ?_
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

/-- The inverse of `symmetricEmbed n σ` acts as `σ⁻¹` on `Fin.castSucc i`. -/
@[simp]
theorem symmetricEmbed_inv_castSucc (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (symmetricEmbed n σ)⁻¹ i.castSucc = (σ⁻¹ i).castSucc := by
  rw [← map_inv, symmetricEmbed_castSucc]

/-- The inverse of `symmetricEmbed n σ` fixes `Fin.last n`. -/
@[simp]
theorem symmetricEmbed_inv_last (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (symmetricEmbed n σ)⁻¹ (Fin.last n) = Fin.last n := by
  rw [← map_inv, symmetricEmbed_last]

/-- `symmetricEmbed n` is injective. -/
theorem symmetricEmbed_injective (n : ℕ) : Function.Injective (symmetricEmbed n) :=
  Equiv.Perm.viaEmbeddingHom_injective (Fin.castSuccEmb (n := n))

/-- The canonical symmetric group tower `S₀ ↪ S₁ ↪ S₂ ↪ ⋯`, where `Sₙ = Equiv.Perm (Fin n)`
embeds into `Sₙ₊₁` by fixing `Fin.last n`. -/
@[expose] noncomputable def symmetricGroupTower : GroupTower.{0} where
  group n := Equiv.Perm (Fin n)
  instGroup _ := inferInstance
  embed n := symmetricEmbed n
  embed_injective n := symmetricEmbed_injective n

/-- Unfolding lemma for the groups in `symmetricGroupTower`. -/
@[simp]
theorem symmetricGroupTower_group (n : ℕ) :
    symmetricGroupTower.group n = Equiv.Perm (Fin n) :=
  rfl

/-- Unfolding lemma for the embedding homomorphism in `symmetricGroupTower`. -/
@[simp]
theorem symmetricGroupTower_embed (n : ℕ) :
    symmetricGroupTower.embed n = symmetricEmbed n :=
  rfl

/-- The transition homomorphism `H ≀ Sₙ →* H ≀ Sₙ₊₁` extending base functions by `1` at
`Fin.last n` and permutations via `symmetricEmbed n`. -/
noncomputable def wreathEmbed (H : Type u) [Group H] (n : ℕ) :
    TauCeti.WreathProduct H (Fin n) →* TauCeti.WreathProduct H (Fin (n + 1)) where
  toFun w := ⟨Fin.lastCases 1 w.left, symmetricEmbed n w.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i
        simp
    · exact map_one (symmetricEmbed n)
  map_mul' a b := by
    apply SemidirectProduct.ext
    · funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [TauCeti.PermutationWreathProduct.mul_left]
      · intro i
        simp [TauCeti.PermutationWreathProduct.mul_left]
    · exact map_mul (symmetricEmbed n) a.right b.right

/-- Unfolding lemma for `wreathEmbed`. -/
theorem wreathEmbed_def (H : Type u) [Group H] (n : ℕ) (w : TauCeti.WreathProduct H (Fin n)) :
    wreathEmbed H n w = ⟨Fin.lastCases 1 w.left, symmetricEmbed n w.right⟩ := by
  rfl

/-- Base coordinate of `wreathEmbed` at `Fin.castSucc i`. -/
@[simp]
theorem wreathEmbed_left_castSucc (H : Type u) [Group H] (n : ℕ)
    (w : TauCeti.WreathProduct H (Fin n)) (i : Fin n) :
    (wreathEmbed H n w).left i.castSucc = w.left i := by
  simp [wreathEmbed_def]

/-- Base coordinate of `wreathEmbed` at `Fin.last n`. -/
@[simp]
theorem wreathEmbed_left_last (H : Type u) [Group H] (n : ℕ)
    (w : TauCeti.WreathProduct H (Fin n)) :
    (wreathEmbed H n w).left (Fin.last n) = 1 := by
  simp [wreathEmbed_def]

/-- Permutation coordinate of `wreathEmbed`. -/
@[simp]
theorem wreathEmbed_right (H : Type u) [Group H] (n : ℕ)
    (w : TauCeti.WreathProduct H (Fin n)) :
    (wreathEmbed H n w).right = symmetricEmbed n w.right := by
  rfl

/-- `wreathEmbed H n` is injective. -/
theorem wreathEmbed_injective (H : Type u) [Group H] (n : ℕ) :
    Function.Injective (wreathEmbed H n) := by
  intro a b hab
  apply SemidirectProduct.ext
  · funext i
    have hleft := congrArg (fun w : TauCeti.WreathProduct H (Fin (n + 1)) ↦ w.left i.castSucc) hab
    simpa only [wreathEmbed_left_castSucc] using hleft
  · have hright := congrArg SemidirectProduct.right hab
    exact symmetricEmbed_injective n hright

/-- The canonical wreath product group tower `H ≀ S₀ ↪ H ≀ S₁ ↪ H ≀ S₂ ↪ ⋯`. -/
@[expose] noncomputable def wreathProductTower (H : Type u) [Group H] : GroupTower.{u} where
  group n := TauCeti.WreathProduct H (Fin n)
  instGroup _ := inferInstance
  embed n := wreathEmbed H n
  embed_injective n := wreathEmbed_injective H n

/-- Unfolding lemma for the groups in `wreathProductTower H`. -/
@[simp]
theorem wreathProductTower_group (H : Type u) [Group H] (n : ℕ) :
    (wreathProductTower H).group n = TauCeti.WreathProduct H (Fin n) :=
  rfl

/-- Unfolding lemma for the embedding homomorphism in `wreathProductTower H`. -/
@[simp]
theorem wreathProductTower_embed (H : Type u) [Group H] (n : ℕ) :
    (wreathProductTower H).embed n = wreathEmbed H n :=
  rfl

/-! ### 4. Non-vacuity witnesses -/

/-- The trivial one-dimensional `FDRep` of a group `G` over a commutative ring `R`. -/
noncomputable abbrev trivialFDRep (R : Type w) [CommRing R] (G : Type u) [Group G] :
    FDRep.{w, u} R G :=
  FDRep.of (Representation.trivial R G R)

/-- The trivial one-dimensional representation is not a zero object over a nontrivial ring. -/
theorem not_isZero_trivialFDRep (R : Type w) [CommRing R] [Nontrivial R] (G : Type u) [Group G] :
    ¬ IsZero (trivialFDRep R G) := by
  intro hzero
  have hid : (𝟙 (trivialFDRep R G) : trivialFDRep R G ⟶ trivialFDRep R G) = 0 :=
    hzero.eq_of_src _ _
  have h1 : (1 : R) = (0 : R) := by
    have hhom := congrArg (fun f : trivialFDRep R G ⟶ trivialFDRep R G ↦ f.hom.hom (1 : R)) hid
    simp at hhom
  exact one_ne_zero h1

/-- The trivial one-dimensional representation placed at degree `n` in `TowerFDRepCat R T`. -/
noncomputable def trivialTowerObj (R : Type w) [CommRing R] [IsNoetherianRing R]
    (T : GroupTower.{u}) (n : ℕ) : TowerFDRepCat R T :=
  (DirectSumCat.incl (fun k ↦ FDRep.{w, u} R (T.group k)) n).obj
    (trivialFDRep R (T.group n))

/-- Unfolding lemma for `trivialTowerObj`. -/
theorem trivialTowerObj_def (R : Type w) [CommRing R] [IsNoetherianRing R]
    (T : GroupTower.{u}) (n : ℕ) :
    trivialTowerObj R T n =
      (DirectSumCat.incl (fun k ↦ FDRep.{w, u} R (T.group k)) n).obj
        (trivialFDRep R (T.group n)) := by
  rfl

/-- The trivial representation placed at degree `n` in `TowerFDRepCat R T` is not a zero object
over any nontrivial Noetherian commutative ring `R`. -/
theorem not_isZero_trivialTowerObj (R : Type w) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (T : GroupTower.{u}) (n : ℕ) :
    ¬ IsZero (trivialTowerObj R T n) := by
  intro hzero
  have hcomp : IsZero ((trivialTowerObj R T n).component n) :=
    (DirectSumCat.isZero_iff _).mp hzero n
  rw [trivialTowerObj_def, DirectSumCat.incl_obj, DirectSumCat.inclObj_component_self] at hcomp
  exact not_isZero_trivialFDRep R (T.group n) hcomp

/-- Non-vacuity witness for the symmetric group tower representation category in every degree. -/
theorem not_isZero_trivialSymmetricObj (R : Type w) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (n : ℕ) : ¬ IsZero (trivialTowerObj R symmetricGroupTower n) :=
  not_isZero_trivialTowerObj R symmetricGroupTower n

/-- Non-vacuity witness for the wreath product tower representation category in every degree. -/
theorem not_isZero_trivialWreathObj (R : Type w) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (H : Type u) [Group H] (n : ℕ) : ¬ IsZero (trivialTowerObj R (wreathProductTower H) n) :=
  not_isZero_trivialTowerObj R (wreathProductTower H) n

end CategoryTheory.TowerRep
