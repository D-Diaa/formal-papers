module

public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.CategoryTheory.Exact.Biproduct
public import TauCeti.CategoryTheory.Exact.Product

/-!
# Simplicial Homotopies of Nerves and Zero-Cone Contractions on `BQ(E)`

Following Segal and Quillen (Quillen 1973, §1, Proposition 2 and Corollaries 1–2; Srinivas 1996,
Ch. 2; Weibel 2013, Ch. IV, §§3 and 6), this module formalizes product and terminal preservation
of `CategoryTheory.nerve`, simplicial nerve homotopies induced by natural transformations,
homotopy equivalences from adjunctions, equivalences, and initial or terminal objects, and their
applications to `QuillenQ E` and `QuillenQ.nerve E`.

## Main declarations

* `Algebra.KTheory.SimplicialHomotopy.nerveProdLevelEquiv`, `nerveProdIso`,
  `nerveIsoTerminalOfUnique`: levelwise equivalence and `SSet` isomorphism
  `nerve (C₁ × C₂) ≅ nerve C₁ ⨯ nerve C₂`, plus terminal nerve isomorphisms.
* `Algebra.KTheory.SimplicialHomotopy.SimplicialNerveHomotopy`, `SimplicialNerveHomotopyEquiv`,
  `natTransCylinderFunctor`, `natTransPrismFunctor`: simplicial nerve homotopies (bridged to
  `SSet.Homotopy`), cylinder and `2`-prism functors, `SimplicialNerveHomotopy.ofNatTrans`,
  reflexivity, whiskering, adjunction/equivalence homotopy equivalences, and cone contractions.
* `Algebra.KTheory.SimplicialHomotopy.mapQuillenQ`, `mapQuillenQNatIso`,
  `quillenQNerveHomotopyOfNatIso`, `zeroConeInflationNerveHomotopy`,
  `zeroConeDeflationNerveHomotopy`: exact functoriality on `QuillenQ`, natural-isomorphism
  homotopy invariance, and zero-cone contractions on inflation and opposite-deflation subcategories.
* `Algebra.KTheory.SimplicialHomotopy.uniqueQuillenQHomOfForallIsZero`, `zeroQuillenQEquiv`,
  `zeroQuillenQNerveHomotopyEquivTerminal`, `zeroConstQuillenQNerveNullhomotopy`,
  `fgModuleIntBiprodNerveMap_ne_swapped`, `fgModuleIntBiprodSwapNerveHomotopy`,
  `fgModuleIntDiagSwapNerveHomotopy_ne_refl`: zero exact category contractibility, zero-functor
  nullhomotopy, and concrete `FGModuleCat ℤ` braided biproduct homotopies.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.SimplicialHomotopy

open CategoryTheory CategoryTheory.Limits MonoidalCategory ConcreteCategory Opposite ZeroObject
open Algebra.KTheory
open scoped Simplicial

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Product and terminal preservation of `CategoryTheory.nerve` -/

section NerveProducts

/-- Pair two chains `S₁ : ComposableArrows C₁ n` and `S₂ : ComposableArrows C₂ n` in `C₁ × C₂`. -/
@[expose, simps] def nerveProdPairFunctor {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {n : ℕ}
    (S₁ : ComposableArrows C₁ n) (S₂ : ComposableArrows C₂ n) : ComposableArrows (C₁ × C₂) n where
  obj i := (S₁.obj i, S₂.obj i)
  map f := (S₁.map f, S₂.map f)
  map_id i := Prod.ext (S₁.map_id i) (S₂.map_id i)
  map_comp f g := Prod.ext (S₁.map_comp f g) (S₂.map_comp f g)

/-- Levelwise equivalence between `Δ`-simplices of `nerve (C₁ × C₂)` and pairs of `Δ`-simplices. -/
@[expose, simps]
def nerveProdLevelEquiv (C₁ : Type u₁) [Category.{v₁} C₁] (C₂ : Type u₂) [Category.{v₂} C₂]
    (Δ : SimplexCategoryᵒᵖ) : (CategoryTheory.nerve (C₁ × C₂)).obj Δ ≃
      ((CategoryTheory.nerve C₁).obj Δ × (CategoryTheory.nerve C₂).obj Δ) where
  toFun S := (S ⋙ CategoryTheory.Prod.fst C₁ C₂, S ⋙ CategoryTheory.Prod.snd C₁ C₂)
  invFun p := nerveProdPairFunctor p.1 p.2
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl

theorem nerveProdLevelEquiv_naturality {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (S : (CategoryTheory.nerve (C₁ × C₂)).obj Δ) :
    nerveProdLevelEquiv C₁ C₂ Δ' ((CategoryTheory.nerve (C₁ × C₂)).map θ S) =
      ((CategoryTheory.nerve C₁).map θ (nerveProdLevelEquiv C₁ C₂ Δ S).1,
        (CategoryTheory.nerve C₂).map θ (nerveProdLevelEquiv C₁ C₂ Δ S).2) := by rfl

/-- Canonical comparison `X ⊗ Y ≅ X ⨯ Y` between monoidal and categorical binary products. -/
def tensorIsoBinaryProd (X Y : SSet.{w}) : (X ⊗ Y) ≅ X ⨯ Y where
  hom := Limits.prod.lift (CartesianMonoidalCategory.fst X Y) (CartesianMonoidalCategory.snd X Y)
  inv := CartesianMonoidalCategory.lift Limits.prod.fst Limits.prod.snd
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  inv_hom_id := Limits.prod.hom_ext (by simp) (by simp)

/-- Canonical isomorphism `nerve (C₁ × C₂) ≅ nerve C₁ ⊗ nerve C₂` in `SSet`. -/
@[expose, simps!] def nerveProdTensorIso (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] :
    CategoryTheory.nerve (C₁ × C₂) ≅ (CategoryTheory.nerve C₁ ⊗ CategoryTheory.nerve C₂) :=
  NatIso.ofComponents (fun Δ ↦ (nerveProdLevelEquiv C₁ C₂ Δ).toIso) (fun _ ↦ rfl)

/-- Canonical isomorphism `nerve (C₁ × C₂) ≅ nerve C₁ ⨯ nerve C₂` in `SSet`. -/
def nerveProdIso (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] :
    CategoryTheory.nerve (C₁ × C₂) ≅ CategoryTheory.nerve C₁ ⨯ CategoryTheory.nerve C₂ :=
  nerveProdTensorIso C₁ C₂ ≪≫ tensorIsoBinaryProd _ _

@[simp, reassoc] theorem nerveProdIso_hom_fst (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] :
    (nerveProdIso C₁ C₂).hom ≫ Limits.prod.fst =
      CategoryTheory.nerveMap (CategoryTheory.Prod.fst C₁ C₂) := by
  simp only [nerveProdIso, Iso.trans_hom, Category.assoc, tensorIsoBinaryProd, Limits.prod.lift_fst]
  rfl

@[simp, reassoc] theorem nerveProdIso_hom_snd (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] :
    (nerveProdIso C₁ C₂).hom ≫ Limits.prod.snd =
      CategoryTheory.nerveMap (CategoryTheory.Prod.snd C₁ C₂) := by
  simp only [nerveProdIso, Iso.trans_hom, Category.assoc, tensorIsoBinaryProd, Limits.prod.lift_snd]
  rfl

/-- Product isomorphism `nerve (ULift (Fin 2) × C) ≅ nerve (ULift (Fin 2)) ⨯ nerve C`. -/
def nerveIntervalProdIso (C : Type u) [Category.{v} C] :
    CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C) ≅
      CategoryTheory.nerve (ULift.{max u v} (Fin 2)) ⨯ CategoryTheory.nerve C :=
  NatIso.ofComponents (fun Δ ↦ (nerveProdLevelEquiv (ULift.{max u v} (Fin 2)) C Δ).toIso)
    (fun _ ↦ rfl) ≪≫ tensorIsoBinaryProd _ _

theorem subsingletonComposableArrows (T : Type u) [Category.{v} T] [Subsingleton T]
    [∀ X Y : T, Subsingleton (X ⟶ Y)] (n : ℕ) : Subsingleton (ComposableArrows T n) :=
  ⟨fun _ _ ↦ ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Zero-simplex `nerveEquiv.symm X₀` of `nerve C` attached to an object `X₀ : C`. -/
abbrev nervePt {C : Type u} [Category.{v} C] (X₀ : C) : (CategoryTheory.nerve C) _⦋0⦌ :=
  CategoryTheory.nerveEquiv.symm X₀

/-- If `T` has a unique object up to equality and subsingleton homs, `nerve T` is terminal. -/
def isTerminalNerveOfUnique (T : Type u) [Category.{v} T] [Nonempty T] [Subsingleton T]
    [∀ X Y : T, Subsingleton (X ⟶ Y)] : IsTerminal (CategoryTheory.nerve T) :=
  let t₀ : T := Classical.choice ‹Nonempty T›
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (nervePt t₀)) fun _ _ ↦ by
    ext Δ : 3
    funext _
    exact (subsingletonComposableArrows T Δ.unop.len).elim _ _

/-- Canonical isomorphism `nerve T ≅ ⊤_ SSet` for any one-object thin category `T`. -/
def nerveIsoTerminalOfUnique (T : Type u) [Category.{v} T] [Nonempty T] [Subsingleton T]
    [∀ X Y : T, Subsingleton (X ⟶ Y)] : CategoryTheory.nerve T ≅ ⊤_ SSet.{max u v} :=
  (isTerminalNerveOfUnique T).uniqueUpToIso terminalIsTerminal

/-- Canonical isomorphism `nerve (Discrete PUnit) ≅ ⊤_ SSet`. -/
def nerveDiscretePUnitIsoTerminal : CategoryTheory.nerve (Discrete PUnit.{u + 1}) ≅ ⊤_ SSet.{u} :=
  nerveIsoTerminalOfUnique (Discrete PUnit.{u + 1})

theorem nerveMap_const {C D : Type u} [Category.{v} C] [Category.{v} D] (Y₀ : D) :
    CategoryTheory.nerveMap ((Functor.const C).obj Y₀) = SSet.const (nervePt Y₀) := by
  ext Δ S
  refine ComposableArrows.ext (C := D) (fun _ ↦ rfl) fun _ _ ↦ ?_
  change 𝟙 Y₀ = eqToHom rfl ≫ 𝟙 Y₀ ≫ eqToHom rfl
  simp

theorem getHom_congr {C : Type u} [Category.{v} C] {X Y : C} {S₁ S₂ : ComposableArrows C 1}
    (h : S₁ = S₂) (h₀₁ : S₁.obj 0 = X) (h₁₁ : S₁.obj 1 = Y)
    (h₀₂ : S₂.obj 0 = X) (h₁₂ : S₂.obj 1 = Y) :
    eqToHom h₀₁.symm ≫ S₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h₁₁ =
      eqToHom h₀₂.symm ≫ S₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h₁₂ := by
  subst h
  congr

theorem mk₁_injective {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  simpa using getHom_congr h rfl rfl rfl rfl

end NerveProducts

/-! ### Simplicial nerve homotopies, cylinder and prism functors, and Segal's proposition -/

section SimplicialHomotopy

/-- Initial `0`-simplex `0` of `nerve (ULift (Fin 2))`. -/
def intervalVertex₀ : (CategoryTheory.nerve (ULift.{w} (Fin 2))) _⦋0⦌ := nervePt (ULift.up 0)

/-- Terminal `0`-simplex `1` of `nerve (ULift (Fin 2))`. -/
def intervalVertex₁ : (CategoryTheory.nerve (ULift.{w} (Fin 2))) _⦋0⦌ := nervePt (ULift.up 1)

/-- Vertex `0` inclusion `X ⟶ nerve (ULift (Fin 2)) ⨯ X` in `SSet`. -/
def vertexInclusion₀ (X : SSet.{w}) : X ⟶ CategoryTheory.nerve (ULift.{w} (Fin 2)) ⨯ X :=
  Limits.prod.lift (SSet.const intervalVertex₀) (𝟙 X)

/-- Vertex `1` inclusion `X ⟶ nerve (ULift (Fin 2)) ⨯ X` in `SSet`. -/
def vertexInclusion₁ (X : SSet.{w}) : X ⟶ CategoryTheory.nerve (ULift.{w} (Fin 2)) ⨯ X :=
  Limits.prod.lift (SSet.const intervalVertex₁) (𝟙 X)

@[simp, reassoc] theorem vertexInclusion₀_fst (X : SSet.{w}) :
    vertexInclusion₀ X ≫ Limits.prod.fst = SSet.const intervalVertex₀ := Limits.prod.lift_fst _ _

@[simp, reassoc] theorem vertexInclusion₀_snd (X : SSet.{w}) :
    vertexInclusion₀ X ≫ Limits.prod.snd = 𝟙 X := Limits.prod.lift_snd _ _

@[simp, reassoc] theorem vertexInclusion₁_fst (X : SSet.{w}) :
    vertexInclusion₁ X ≫ Limits.prod.fst = SSet.const intervalVertex₁ := Limits.prod.lift_fst _ _

@[simp, reassoc] theorem vertexInclusion₁_snd (X : SSet.{w}) :
    vertexInclusion₁ X ≫ Limits.prod.snd = 𝟙 X := Limits.prod.lift_snd _ _

@[simp, reassoc] theorem vertexInclusion₀_prodMap {X X' : SSet.{w}} (p : X' ⟶ X) :
    vertexInclusion₀ X' ≫ Limits.prod.map (𝟙 _) p = p ≫ vertexInclusion₀ X :=
  Limits.prod.hom_ext (by simp [vertexInclusion₀]) (by simp [vertexInclusion₀])

@[simp, reassoc] theorem vertexInclusion₁_prodMap {X X' : SSet.{w}} (p : X' ⟶ X) :
    vertexInclusion₁ X' ≫ Limits.prod.map (𝟙 _) p = p ≫ vertexInclusion₁ X :=
  Limits.prod.hom_ext (by simp [vertexInclusion₁]) (by simp [vertexInclusion₁])

/-- An explicit **simplicial nerve homotopy** between morphisms `f, g : X ⟶ Y` in `SSet`. -/
@[ext] structure SimplicialNerveHomotopy {X Y : SSet.{w}} (f g : X ⟶ Y) : Type w where
  /-- Underlying cylinder morphism `nerve (ULift (Fin 2)) ⨯ X ⟶ Y` in `SSet`. -/
  hom : CategoryTheory.nerve (ULift.{w} (Fin 2)) ⨯ X ⟶ Y
  /-- Restriction of `hom` to vertex `0` equals `f`. -/
  vertexInclusion₀_comp : vertexInclusion₀ X ≫ hom = f
  /-- Restriction of `hom` to vertex `1` equals `g`. -/
  vertexInclusion₁_comp : vertexInclusion₁ X ≫ hom = g

attribute [reassoc (attr := simp)]
  SimplicialNerveHomotopy.vertexInclusion₀_comp SimplicialNerveHomotopy.vertexInclusion₁_comp

/-- Canonical isomorphism `X ⊗ Δ[1] ≅ nerve (ULift (Fin 2)) ⨯ X`. -/
def cylinderSwapIso (X : SSet.{w}) : (X ⊗ Δ[1]) ≅ CategoryTheory.nerve (ULift.{w} (Fin 2)) ⨯ X where
  hom := Limits.prod.lift
    (CartesianMonoidalCategory.snd X Δ[1] ≫ (SSet.stdSimplex.isoNerve.{w} 1).hom)
    (CartesianMonoidalCategory.fst X Δ[1])
  inv := CartesianMonoidalCategory.lift Limits.prod.snd
    (Limits.prod.fst ≫ (SSet.stdSimplex.isoNerve.{w} 1).inv)
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  inv_hom_id := Limits.prod.hom_ext (by simp) (by simp)

@[simp, reassoc] theorem ι₀_cylinderSwapIso_hom (X : SSet.{w}) :
    SSet.ι₀ ≫ (cylinderSwapIso X).hom = vertexInclusion₀ X :=
  Limits.prod.hom_ext (by
    simp only [cylinderSwapIso, Category.assoc, Limits.prod.lift_fst, SSet.ι₀_snd_assoc,
      SSet.const_comp, vertexInclusion₀_fst]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)) (by simp [cylinderSwapIso])

@[simp, reassoc] theorem ι₁_cylinderSwapIso_hom (X : SSet.{w}) :
    SSet.ι₁ ≫ (cylinderSwapIso X).hom = vertexInclusion₁ X :=
  Limits.prod.hom_ext (by
    simp only [cylinderSwapIso, Category.assoc, Limits.prod.lift_fst, SSet.ι₁_snd_assoc,
      SSet.const_comp, vertexInclusion₁_fst]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)) (by simp [cylinderSwapIso])

namespace SimplicialNerveHomotopy

/-- Equivalence between `SimplicialNerveHomotopy f g` and Mathlib's `SSet.Homotopy f g`. -/
def equivSSetHomotopy {X Y : SSet.{w}} (f g : X ⟶ Y) :
    SimplicialNerveHomotopy f g ≃ SSet.Homotopy f g where
  toFun H :=
    { h := (cylinderSwapIso X).hom ≫ H.hom
      h₀ := by
        rw [← Category.assoc, ι₀_cylinderSwapIso_hom]
        exact H.vertexInclusion₀_comp
      h₁ := by
        rw [← Category.assoc, ι₁_cylinderSwapIso_hom]
        exact H.vertexInclusion₁_comp
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }
  invFun K :=
    { hom := (cylinderSwapIso X).inv ≫ K.h
      vertexInclusion₀_comp := by
        rw [← ι₀_cylinderSwapIso_hom, Category.assoc, Iso.hom_inv_id_assoc, K.h₀]
      vertexInclusion₁_comp := by
        rw [← ι₁_cylinderSwapIso_hom, Category.assoc, Iso.hom_inv_id_assoc, K.h₁] }
  left_inv _ := by
    ext
    simp
  right_inv _ := by
    apply SSet.RelativeMorphism.Homotopy.ext
    simp

/-- Reflexive simplicial nerve homotopy `Limits.prod.snd ≫ f` from `f` to `f`. -/
@[expose, simps] def refl {X Y : SSet.{w}} (f : X ⟶ Y) : SimplicialNerveHomotopy f f where
  hom := Limits.prod.snd ≫ f
  vertexInclusion₀_comp := by rw [← Category.assoc, vertexInclusion₀_snd, Category.id_comp]
  vertexInclusion₁_comp := by rw [← Category.assoc, vertexInclusion₁_snd, Category.id_comp]

/-- Simplicial nerve homotopy induced by equality `f = g`. -/
@[expose, simps]
def ofEq {X Y : SSet.{w}} {f g : X ⟶ Y} (h : f = g) : SimplicialNerveHomotopy f g where
  hom := Limits.prod.snd ≫ f
  vertexInclusion₀_comp := by rw [← Category.assoc, vertexInclusion₀_snd, Category.id_comp]
  vertexInclusion₁_comp := by rw [← Category.assoc, vertexInclusion₁_snd, Category.id_comp, h]

/-- Left whiskering of `H : SimplicialNerveHomotopy f g` along `p : X' ⟶ X`. -/
@[expose, simps] def whiskerLeft {X' X Y : SSet.{w}} {f g : X ⟶ Y}
    (H : SimplicialNerveHomotopy f g) (p : X' ⟶ X) : SimplicialNerveHomotopy (p ≫ f) (p ≫ g) where
  hom := Limits.prod.map (𝟙 _) p ≫ H.hom
  vertexInclusion₀_comp := by
    rw [← Category.assoc, vertexInclusion₀_prodMap, Category.assoc, H.vertexInclusion₀_comp]
  vertexInclusion₁_comp := by
    rw [← Category.assoc, vertexInclusion₁_prodMap, Category.assoc, H.vertexInclusion₁_comp]

/-- Right whiskering of `H : SimplicialNerveHomotopy f g` along `q : Y ⟶ Z`. -/
@[expose, simps] def whiskerRight {X Y Z : SSet.{w}} {f g : X ⟶ Y}
    (H : SimplicialNerveHomotopy f g) (q : Y ⟶ Z) : SimplicialNerveHomotopy (f ≫ q) (g ≫ q) where
  hom := H.hom ≫ q
  vertexInclusion₀_comp := by rw [← Category.assoc, H.vertexInclusion₀_comp]
  vertexInclusion₁_comp := by rw [← Category.assoc, H.vertexInclusion₁_comp]

end SimplicialNerveHomotopy

/-- A **simplicial nerve homotopy equivalence** between simplicial sets `X` and `Y`. -/
structure SimplicialNerveHomotopyEquiv (X Y : SSet.{w}) : Type w where
  /-- Forward simplicial morphism `X ⟶ Y`. -/
  toHom : X ⟶ Y
  /-- Homotopy-inverse simplicial morphism `Y ⟶ X`. -/
  invHom : Y ⟶ X
  /-- Simplicial nerve homotopy witnessing `𝟙 X ≃ toHom ≫ invHom`. -/
  idToComp : SimplicialNerveHomotopy (𝟙 X) (toHom ≫ invHom)
  /-- Simplicial nerve homotopy witnessing `invHom ≫ toHom ≃ 𝟙 Y`. -/
  compToId : SimplicialNerveHomotopy (invHom ≫ toHom) (𝟙 Y)

namespace SimplicialNerveHomotopyEquiv

/-- Reflexive homotopy equivalence on `X`. -/
@[expose, simps] def refl (X : SSet.{w}) : SimplicialNerveHomotopyEquiv X X where
  toHom := 𝟙 X
  invHom := 𝟙 X
  idToComp := SimplicialNerveHomotopy.ofEq (Category.id_comp (𝟙 X)).symm
  compToId := SimplicialNerveHomotopy.ofEq (Category.id_comp (𝟙 X))

/-- Every isomorphism in `SSet` induces a `SimplicialNerveHomotopyEquiv`. -/
@[expose, simps] def ofIso {X Y : SSet.{w}} (e : X ≅ Y) : SimplicialNerveHomotopyEquiv X Y where
  toHom := e.hom
  invHom := e.inv
  idToComp := SimplicialNerveHomotopy.ofEq e.hom_inv_id.symm
  compToId := SimplicialNerveHomotopy.ofEq e.inv_hom_id

end SimplicialNerveHomotopyEquiv

/-- Uncurry a `ComposableArrows (C ⥤ D) n` diagram into `ULift.{w} (Fin (n + 1)) × C ⥤ D`. -/
@[expose, simps]
def uncurryPosetFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {n : ℕ} (Φ : ComposableArrows (C ⥤ D) n) : ULift.{w} (Fin (n + 1)) × C ⥤ D where
  obj p := (Φ.obj p.1.down).obj p.2
  map {_ q} φ :=
    (Φ.obj _).map φ.2 ≫ (Φ.map (homOfLE (leOfHom (X := ULift.{w} (Fin (n + 1))) φ.1))).app q.2
  map_id _ := by simp
  map_comp _ _ := by
    dsimp
    rw [Functor.map_comp, Category.assoc, Category.assoc, ← NatTrans.naturality_assoc,
      ← NatTrans.comp_app, ← Φ.map_comp, homOfLE_comp]

/-- Categorical endpoint `0` inclusion `C ⥤ ULift.{w} (Fin 2) × C`. -/
@[expose, simps]
def endpointFunctor₀ (C : Type u₁) [Category.{v₁} C] : C ⥤ ULift.{w} (Fin 2) × C where
  obj X := (ULift.up 0, X)
  map f := (𝟙 (ULift.up 0), f)

/-- Categorical endpoint `1` inclusion `C ⥤ ULift.{w} (Fin 2) × C`. -/
@[expose, simps]
def endpointFunctor₁ (C : Type u₁) [Category.{v₁} C] : C ⥤ ULift.{w} (Fin 2) × C where
  obj X := (ULift.up 1, X)
  map f := (𝟙 (ULift.up 1), f)

/-- **Cylinder functor** `ULift.{w} (Fin 2) × C ⥤ D` associated to `η : F ⟶ G`. -/
@[expose, simps!] def natTransCylinderFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (η : F ⟶ G) : ULift.{w} (Fin 2) × C ⥤ D :=
  uncurryPosetFunctor.{w} (ComposableArrows.mk₁ η)

@[simp] theorem endpointFunctor₀_comp_natTransCylinderFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (η : F ⟶ G) :
    endpointFunctor₀.{w} C ⋙ natTransCylinderFunctor.{w} η = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    dsimp [natTransCylinderFunctor, uncurryPosetFunctor, endpointFunctor₀]
    change F.map f ≫ 𝟙 _ = eqToHom rfl ≫ F.map f ≫ eqToHom rfl
    simp

@[simp] theorem endpointFunctor₁_comp_natTransCylinderFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (η : F ⟶ G) :
    endpointFunctor₁.{w} C ⋙ natTransCylinderFunctor.{w} η = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    dsimp [natTransCylinderFunctor, uncurryPosetFunctor, endpointFunctor₁]
    change G.map f ≫ 𝟙 _ = eqToHom rfl ≫ G.map f ≫ eqToHom rfl
    simp

@[simp] theorem natTransCylinderFunctor_id {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    natTransCylinderFunctor.{w} (𝟙 F) = CategoryTheory.Prod.snd (ULift.{w} (Fin 2)) C ⋙ F := by
  have hmk : ComposableArrows.mk₁ (𝟙 F) = (Functor.const (Fin 2)).obj F :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  rw [natTransCylinderFunctor, hmk]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    dsimp [uncurryPosetFunctor]
    change F.map f.2 ≫ 𝟙 _ = eqToHom rfl ≫ F.map f.2 ≫ eqToHom rfl
    simp

/-- Pushforward of any cylinder functor `ULift.{max u v} (Fin 2) × C ⥤ D` to `SSet`. -/
@[expose, simps] def nerveMapIntervalProd {C D : Type u} [Category.{v} C] [Category.{v} D]
    (Ψ : ULift.{max u v} (Fin 2) × C ⥤ D) :
    CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C) ⟶ CategoryTheory.nerve D where
  app Δ := ↾fun (S : (CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C)).obj Δ) ↦
    (Ψ.mapComposableArrows Δ.unop.len).obj S

/-- Pushforward of `C ⥤ ULift.{max u v} (Fin 2) × C` to `SSet`. -/
@[expose, simps] def nerveMapToIntervalProd {C : Type u} [Category.{v} C]
    (Ψ : C ⥤ ULift.{max u v} (Fin 2) × C) :
    CategoryTheory.nerve C ⟶ CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C) where
  app Δ := ↾fun (S : (CategoryTheory.nerve C).obj Δ) ↦ (Ψ.mapComposableArrows Δ.unop.len).obj S

theorem vertexInclusion₀_nerveIntervalProdIso_inv (C : Type u) [Category.{v} C] :
    vertexInclusion₀ (CategoryTheory.nerve C) ≫ (nerveIntervalProdIso C).inv =
      nerveMapToIntervalProd (endpointFunctor₀.{max u v} C) := by
  rw [Iso.comp_inv_eq]
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [vertexInclusion₀_fst, nerveIntervalProdIso, Iso.trans_hom, Category.assoc,
      tensorIsoBinaryProd, Limits.prod.lift_fst]
    ext _ _
    rfl
  · simp only [vertexInclusion₀_snd, nerveIntervalProdIso, Iso.trans_hom, Category.assoc,
      tensorIsoBinaryProd, Limits.prod.lift_snd]
    rfl

theorem vertexInclusion₁_nerveIntervalProdIso_inv (C : Type u) [Category.{v} C] :
    vertexInclusion₁ (CategoryTheory.nerve C) ≫ (nerveIntervalProdIso C).inv =
      nerveMapToIntervalProd (endpointFunctor₁.{max u v} C) := by
  rw [Iso.comp_inv_eq]
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [vertexInclusion₁_fst, nerveIntervalProdIso, Iso.trans_hom, Category.assoc,
      tensorIsoBinaryProd, Limits.prod.lift_fst]
    ext _ _
    rfl
  · simp only [vertexInclusion₁_snd, nerveIntervalProdIso, Iso.trans_hom, Category.assoc,
      tensorIsoBinaryProd, Limits.prod.lift_snd]
    rfl

/-- **Segal's Proposition** (Quillen 1973, §1, Prop. 2): every natural transformation `η : F ⟶ G`
induces a canonical `SimplicialNerveHomotopy` from `nerveMap F` to `nerveMap G`. -/
@[expose, simps]
def SimplicialNerveHomotopy.ofNatTrans {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (η : F ⟶ G) :
    SimplicialNerveHomotopy (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) where
  hom := (nerveIntervalProdIso C).inv ≫ nerveMapIntervalProd (natTransCylinderFunctor.{max u v} η)
  vertexInclusion₀_comp := by
    rw [← Category.assoc, vertexInclusion₀_nerveIntervalProdIso_inv]
    exact congrArg CategoryTheory.nerveMap
      (endpointFunctor₀_comp_natTransCylinderFunctor.{max u v} η)
  vertexInclusion₁_comp := by
    rw [← Category.assoc, vertexInclusion₁_nerveIntervalProdIso_inv]
    exact congrArg CategoryTheory.nerveMap
      (endpointFunctor₁_comp_natTransCylinderFunctor.{max u v} η)

@[simp] theorem SimplicialNerveHomotopy.ofNatTrans_id {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) : SimplicialNerveHomotopy.ofNatTrans (𝟙 F) =
      SimplicialNerveHomotopy.refl (CategoryTheory.nerveMap F) := by
  ext1
  dsimp [SimplicialNerveHomotopy.ofNatTrans, SimplicialNerveHomotopy.refl]
  rw [congrArg nerveMapIntervalProd (natTransCylinderFunctor_id.{max u v} F), Iso.inv_comp_eq]
  simp only [nerveIntervalProdIso, Iso.trans_hom, Category.assoc, tensorIsoBinaryProd,
    Limits.prod.lift_snd_assoc]
  rfl

theorem SimplicialNerveHomotopy.ofNatTrans_whiskerLeft {C' C D : Type u}
    [Category.{v} C'] [Category.{v} C] [Category.{v} D] (P : C' ⥤ C) {F G : C ⥤ D} (η : F ⟶ G) :
    SimplicialNerveHomotopy.ofNatTrans (Functor.whiskerLeft P η) =
      (SimplicialNerveHomotopy.ofNatTrans η).whiskerLeft (CategoryTheory.nerveMap P) := by
  let ΦP : ULift.{max u v} (Fin 2) × C' ⥤ ULift.{max u v} (Fin 2) × C :=
    (CategoryTheory.Prod.fst _ C').prod' (CategoryTheory.Prod.snd _ C' ⋙ P)
  have hCyl : natTransCylinderFunctor.{max u v} (Functor.whiskerLeft P η) =
      ΦP ⋙ natTransCylinderFunctor.{max u v} η :=
    CategoryTheory.Functor.ext
      (fun
        | (⟨⟨0, _⟩⟩, _) => rfl
        | (⟨⟨1, _⟩⟩, _) => rfl
        | (⟨⟨_ + 2, h⟩⟩, _) => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _)))
      (fun
        | (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), _ =>
          (Category.comp_id _).symm.trans (Category.id_comp _).symm
        | (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), _ =>
          (Category.comp_id _).symm.trans (Category.id_comp _).symm
        | (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), φ =>
          False.elim (Nat.not_succ_le_zero 0 (leOfHom (X := ULift.{max u v} (Fin 2)) φ.1))
        | (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), _ =>
          (Category.comp_id _).symm.trans (Category.id_comp _).symm
        | (⟨⟨_ + 2, h⟩⟩, _), _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
        | _, (⟨⟨_ + 2, h⟩⟩, _), _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _)))
  let mapΦP : CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C') ⟶
      CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C) :=
    { app := fun Δ ↦ ↾fun (S : (CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C')).obj Δ) ↦
        (ΦP.mapComposableArrows Δ.unop.len).obj S }
  have hMap : Limits.prod.map (𝟙 _) (CategoryTheory.nerveMap P) ≫ (nerveIntervalProdIso C).inv =
      (nerveIntervalProdIso C').inv ≫ mapΦP := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id, nerveIntervalProdIso,
        Iso.trans_hom, tensorIsoBinaryProd, Limits.prod.lift_fst]
      rfl
    · simp only [Category.assoc, Limits.prod.map_snd, nerveIntervalProdIso, Iso.trans_hom,
        tensorIsoBinaryProd, Limits.prod.lift_snd, Limits.prod.lift_snd_assoc]
      rfl
  ext1
  dsimp [SimplicialNerveHomotopy.ofNatTrans, SimplicialNerveHomotopy.whiskerLeft]
  rw [← Category.assoc, hMap, Category.assoc, congrArg nerveMapIntervalProd hCyl]
  rfl

theorem SimplicialNerveHomotopy.ofNatTrans_whiskerRight {C D K : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} K] {F G : C ⥤ D} (η : F ⟶ G) (Q : D ⥤ K) :
    SimplicialNerveHomotopy.ofNatTrans (Functor.whiskerRight η Q) =
      (SimplicialNerveHomotopy.ofNatTrans η).whiskerRight (CategoryTheory.nerveMap Q) := by
  have hCyl : natTransCylinderFunctor.{max u v} (Functor.whiskerRight η Q) =
      natTransCylinderFunctor.{max u v} η ⋙ Q :=
    CategoryTheory.Functor.ext
      (fun
        | (⟨⟨0, _⟩⟩, _) => rfl
        | (⟨⟨1, _⟩⟩, _) => rfl
        | (⟨⟨_ + 2, h⟩⟩, _) => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _)))
      (fun
        | (⟨⟨0, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), φ => by
          dsimp [natTransCylinderFunctor, uncurryPosetFunctor]
          change Q.map (F.map φ.2) ≫ 𝟙 _ = eqToHom rfl ≫ Q.map (F.map φ.2 ≫ 𝟙 _) ≫ eqToHom rfl
          simp
        | (⟨⟨0, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), φ => by
          dsimp [natTransCylinderFunctor, uncurryPosetFunctor]
          change Q.map (F.map φ.2) ≫ Q.map (η.app _) =
            eqToHom rfl ≫ Q.map (F.map φ.2 ≫ η.app _) ≫ eqToHom rfl
          simp
        | (⟨⟨1, _⟩⟩, _), (⟨⟨0, _⟩⟩, _), φ =>
          False.elim (Nat.not_succ_le_zero 0 (leOfHom (X := ULift.{max u v} (Fin 2)) φ.1))
        | (⟨⟨1, _⟩⟩, _), (⟨⟨1, _⟩⟩, _), φ => by
          dsimp [natTransCylinderFunctor, uncurryPosetFunctor]
          change Q.map (G.map φ.2) ≫ 𝟙 _ = eqToHom rfl ≫ Q.map (G.map φ.2 ≫ 𝟙 _) ≫ eqToHom rfl
          simp
        | (⟨⟨_ + 2, h⟩⟩, _), _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
        | _, (⟨⟨_ + 2, h⟩⟩, _), _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _)))
  ext1
  dsimp [SimplicialNerveHomotopy.ofNatTrans, SimplicialNerveHomotopy.whiskerRight]
  rw [Category.assoc, congrArg nerveMapIntervalProd hCyl]
  rfl

/-- **Prism functor** `ULift.{w} (Fin 3) × C ⥤ D` for `η₁ : F ⟶ G` and `η₂ : G ⟶ K`. -/
@[expose, simps!]
def natTransPrismFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G K : C ⥤ D} (η₁ : F ⟶ G) (η₂ : G ⟶ K) : ULift.{w} (Fin 3) × C ⥤ D :=
  uncurryPosetFunctor.{w} (ComposableArrows.mk₂ η₁ η₂)

/-- Coface inclusion `δ_i : ULift.{w} (Fin 2) × C ⥤ ULift.{w} (Fin 3) × C` for `i : Fin 3`. -/
@[expose, simps] def prismCoface (i : Fin 3) (C : Type u₁) [Category.{v₁} C] :
    ULift.{w} (Fin 2) × C ⥤ ULift.{w} (Fin 3) × C where
  obj p := (ULift.up (i.succAbove p.1.down), p.2)
  map φ := (homOfLE ((Fin.succAboveOrderEmb i).monotone
    (leOfHom (X := ULift.{w} (Fin 2)) φ.1)), φ.2)

@[simp] theorem prismCoface₂_comp_natTransPrismFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G K : C ⥤ D} (η₁ : F ⟶ G) (η₂ : G ⟶ K) :
    prismCoface.{w} 2 C ⋙ natTransPrismFunctor.{w} η₁ η₂ = natTransCylinderFunctor.{w} η₁ := by
  change uncurryPosetFunctor.{w} ((CategoryTheory.nerve (C ⥤ D)).δ 2 (ComposableArrows.mk₂ η₁ η₂)) =
    uncurryPosetFunctor.{w} (ComposableArrows.mk₁ η₁)
  rw [CategoryTheory.nerve.δ₂_mk₂_eq]

@[simp] theorem prismCoface₀_comp_natTransPrismFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G K : C ⥤ D} (η₁ : F ⟶ G) (η₂ : G ⟶ K) :
    prismCoface.{w} 0 C ⋙ natTransPrismFunctor.{w} η₁ η₂ = natTransCylinderFunctor.{w} η₂ := by
  change uncurryPosetFunctor.{w} ((CategoryTheory.nerve (C ⥤ D)).δ 0 (ComposableArrows.mk₂ η₁ η₂)) =
    uncurryPosetFunctor.{w} (ComposableArrows.mk₁ η₂)
  rw [CategoryTheory.nerve.δ₀_mk₂_eq]

@[simp] theorem prismCoface₁_comp_natTransPrismFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G K : C ⥤ D} (η₁ : F ⟶ G) (η₂ : G ⟶ K) :
    prismCoface.{w} 1 C ⋙ natTransPrismFunctor.{w} η₁ η₂ =
      natTransCylinderFunctor.{w} (η₁ ≫ η₂) := by
  change uncurryPosetFunctor.{w} ((CategoryTheory.nerve (C ⥤ D)).δ 1 (ComposableArrows.mk₂ η₁ η₂)) =
    uncurryPosetFunctor.{w} (ComposableArrows.mk₁ (η₁ ≫ η₂))
  rw [CategoryTheory.nerve.δ₁_mk₂_eq]

/-- Concatenation of nerve homotopies on composable natural transformations `η₁` and `η₂`. -/
def SimplicialNerveHomotopy.ofNatTransComp {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G K : C ⥤ D} (η₁ : F ⟶ G) (η₂ : G ⟶ K) :
    SimplicialNerveHomotopy (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap K) :=
  SimplicialNerveHomotopy.ofNatTrans (η₁ ≫ η₂)

/-- **Quillen 1973, §1, Corollary 1**: any adjunction `F ⊣ G` induces a nerve homotopy equivalence.
-/
@[expose, simps] def nerveHomotopyEquivOfAdjunction {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    SimplicialNerveHomotopyEquiv (CategoryTheory.nerve C) (CategoryTheory.nerve D) where
  toHom := CategoryTheory.nerveMap F
  invHom := CategoryTheory.nerveMap G
  idToComp := SimplicialNerveHomotopy.ofNatTrans adj.unit
  compToId := SimplicialNerveHomotopy.ofNatTrans adj.counit

/-- Every categorical equivalence `C ≌ D` induces a `SimplicialNerveHomotopyEquiv` on nerves. -/
def nerveHomotopyEquivOfEquivalence {C D : Type u} [Category.{v} C] [Category.{v} D] (eqv : C ≌ D) :
    SimplicialNerveHomotopyEquiv (CategoryTheory.nerve C) (CategoryTheory.nerve D) :=
  nerveHomotopyEquivOfAdjunction eqv.toAdjunction

/-- **Quillen 1973, §1, Corollary 2 (initial object)**: constant map at `X₀` is homotopic to `𝟙`. -/
def nerveHomotopyOfIsInitial {C : Type u} [Category.{v} C] {X₀ : C} (hX₀ : IsInitial X₀) :
    SimplicialNerveHomotopy (SSet.const (nervePt X₀)) (𝟙 (CategoryTheory.nerve C)) := by
  rw [← nerveMap_const (C := C) X₀]
  have hid : CategoryTheory.nerveMap (𝟭 C) = 𝟙 (CategoryTheory.nerve C) :=
    CategoryTheory.nerveFunctor.map_id (Cat.of C)
  rw [← hid]
  exact SimplicialNerveHomotopy.ofNatTrans
    { app := fun X ↦ hX₀.to X
      naturality := fun _ _ _ ↦ hX₀.hom_ext _ _ }

/-- Any category `C` with an initial object `X₀` has simplicially contractible nerve. -/
def nerveContractibleOfIsInitial {C : Type u} [Category.{v} C] {X₀ : C} (hX₀ : IsInitial X₀) :
    SimplicialNerveHomotopyEquiv
      (CategoryTheory.nerve (Discrete PUnit.{max u v + 1})) (CategoryTheory.nerve C) where
  toHom := SSet.const (nervePt X₀)
  invHom := SSet.const (nervePt ⟨PUnit.unit⟩)
  idToComp := SimplicialNerveHomotopy.ofEq
    ((isTerminalNerveOfUnique (Discrete PUnit.{max u v + 1})).hom_ext _ _)
  compToId := nerveHomotopyOfIsInitial hX₀

/-- **Quillen 1973, §1, Corollary 2 (terminal object)**: `𝟙` is homotopic to constant map at `X₁`.
-/
def nerveHomotopyOfIsTerminal {C : Type u} [Category.{v} C] {X₁ : C} (hX₁ : IsTerminal X₁) :
    SimplicialNerveHomotopy (𝟙 (CategoryTheory.nerve C)) (SSet.const (nervePt X₁)) := by
  rw [← nerveMap_const (C := C) X₁]
  have hid : CategoryTheory.nerveMap (𝟭 C) = 𝟙 (CategoryTheory.nerve C) :=
    CategoryTheory.nerveFunctor.map_id (Cat.of C)
  rw [← hid]
  exact SimplicialNerveHomotopy.ofNatTrans
    { app := fun X ↦ hX₁.from X
      naturality := fun _ _ _ ↦ hX₁.hom_ext _ _ }

/-- Any category `C` with a terminal object `X₁` has simplicially contractible nerve. -/
def nerveContractibleOfIsTerminal {C : Type u} [Category.{v} C] {X₁ : C} (hX₁ : IsTerminal X₁) :
    SimplicialNerveHomotopyEquiv
      (CategoryTheory.nerve C) (CategoryTheory.nerve (Discrete PUnit.{max u v + 1})) where
  toHom := SSet.const (nervePt ⟨PUnit.unit⟩)
  invHom := SSet.const (nervePt X₁)
  idToComp := nerveHomotopyOfIsTerminal hX₁
  compToId := SimplicialNerveHomotopy.ofEq
    ((isTerminalNerveOfUnique (Discrete PUnit.{max u v + 1})).hom_ext _ _)

end SimplicialHomotopy

/-! ### Functoriality on `QuillenQ E`, natural isomorphisms, and zero-cone contractions -/

section QuillenQFunctoriality

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable {K : Type u₃} [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

theorem isInflation_iso_hom (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    E.IsInflation e.hom := by
  simpa using (E.inflations.cancel_left_of_respectsIso e.hom (𝟙 Y)).mpr (E.isInflation_id Y)

theorem isDeflation_iso_hom (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    E.IsDeflation e.hom := by
  simpa using (E.deflations.cancel_left_of_respectsIso e.hom (𝟙 Y)).mpr (E.isDeflation_id Y)

theorem inflationHom_injective {E : TauCeti.ExactStructure C} {X Y : C}
    {i j : X ⟶ Y} (hi : E.IsInflation i) (hj : E.IsInflation j)
    (h : QuillenQ.inflationHom i hi = QuillenQ.inflationHom j hj) : i = j := by
  obtain ⟨e⟩ := (QuillenQ.homMk_eq_homMk_iff
    (QuillenRoof.ofInflation i hi) (QuillenRoof.ofInflation j hj)).mp h
  have hid : (e.iso.hom : X ⟶ X) = 𝟙 X :=
    (Category.comp_id (f := (e.iso.hom : X ⟶ X))).symm.trans e.defl_comm
  have hinfl : CategoryStruct.comp (X := X) (Y := X) (Z := Y) e.iso.hom j = i := e.infl_comm
  rw [hid, Category.id_comp] at hinfl
  exact hinfl.symm

theorem deflationHom_injective {E : TauCeti.ExactStructure C} {X Y : C}
    {p q : Y ⟶ X} (hp : E.IsDeflation p) (hq : E.IsDeflation q)
    (h : QuillenQ.deflationHom p hp = QuillenQ.deflationHom q hq) : p = q := by
  obtain ⟨e⟩ := (QuillenQ.homMk_eq_homMk_iff
    (QuillenRoof.ofDeflation p hp) (QuillenRoof.ofDeflation q hq)).mp h
  have hid : (e.iso.hom : Y ⟶ Y) = 𝟙 Y :=
    (Category.comp_id (f := (e.iso.hom : Y ⟶ Y))).symm.trans e.infl_comm
  have hdefl : CategoryStruct.comp (X := Y) (Y := Y) (Z := X) e.iso.hom q = p := e.defl_comm
  rw [hid, Category.id_comp] at hdefl
  exact hdefl.symm

/-- Pushforward of a Quillen roof along an additive conflation-exact functor `F : C ⥤ D`. -/
@[simps -isSimp]
abbrev mapQuillenRoof {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} (R : QuillenRoof E X Y) : QuillenRoof E' (F.obj X) (F.obj Y) where
  mid := F.obj R.mid
  defl := F.map R.defl
  infl := F.map R.infl
  isDeflation_defl := hF.map_isDeflation R.isDeflation_defl
  isInflation_infl := hF.map_isInflation R.isInflation_infl

/-- Pushforward of a roof isomorphism along `F : C ⥤ D`. -/
def mapQuillenRoofIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} {R₁ R₂ : QuillenRoof E X Y} (e : QuillenRoof.Iso R₁ R₂) :
    QuillenRoof.Iso (mapQuillenRoof hF R₁) (mapQuillenRoof hF R₂) where
  iso := F.mapIso e.iso
  defl_comm := by
    change F.map e.iso.hom ≫ F.map R₂.defl = F.map R₁.defl
    rw [← F.map_comp, e.defl_comm]
  infl_comm := by
    change F.map e.iso.hom ≫ F.map R₂.infl = F.map R₁.infl
    rw [← F.map_comp, e.infl_comm]

/-- Induced functor `Q(F) : QuillenQ E ⥤ QuillenQ E'` for `hF : E.IsConflationExact E' F`. -/
@[expose]
def mapQuillenQ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) : QuillenQ E ⥤ QuillenQ E' where
  obj X := QuillenQ.mkObj E' (F.obj X.obj)
  map f := Quotient.liftOn f (fun R ↦ QuillenQ.homMk (mapQuillenRoof hF R))
    (fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨mapQuillenRoofIso hF e⟩)
  map_id X := (QuillenQ.homMk_eq_homMk_iff _ _).mpr
    ⟨{ iso := Iso.refl (F.obj X.obj)
       defl_comm := (Category.id_comp _).trans (F.map_id X.obj).symm
       infl_comm := (Category.id_comp _).trans (F.map_id X.obj).symm }⟩
  map_comp {X Y Z} f g := Quotient.inductionOn₂ f g fun R₁ R₂ ↦ by
    let _ : HasPullback R₂.defl R₁.infl :=
      E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
    have sq := IsPullback.of_hasPullback R₂.defl R₁.infl
    have sqF := hF.map_isPullback R₂.isDeflation_defl sq
    obtain ⟨eComp⟩ := (QuillenQ.homMk_eq_homMk_iff _ _).mp
      ((QuillenQ.homMk_comp_homMk R₁ R₂).symm.trans
        (QuillenQ.homMk_comp_homMk_of_isPullback _ _ sq))
    have hcomp : (QuillenQ.homMk R₁ : X ⟶ Y) ≫ (QuillenQ.homMk R₂ : Y ⟶ Z) =
        QuillenQ.homMk (R₁.comp R₂) := QuillenQ.homMk_comp_homMk R₁ R₂
    change Quotient.liftOn ((QuillenQ.homMk R₁ : X ⟶ Y) ≫ (QuillenQ.homMk R₂ : Y ⟶ Z)) _ _ =
      QuillenQ.homMk (mapQuillenRoof hF R₁) ≫ QuillenQ.homMk (mapQuillenRoof hF R₂)
    rw [hcomp]
    change QuillenQ.homMk (mapQuillenRoof hF (R₁.comp R₂)) =
      QuillenQ.homMk (mapQuillenRoof hF R₁) ≫ QuillenQ.homMk (mapQuillenRoof hF R₂)
    rw [QuillenQ.homMk_comp_homMk_of_isPullback _ _ sqF, QuillenQ.homMk_eq_homMk_iff]
    exact ⟨(mapQuillenRoofIso hF eComp).trans
      { iso := Iso.refl (F.obj (pullback R₂.defl R₁.infl))
        defl_comm := (Category.id_comp _).trans (F.map_comp _ _).symm
        infl_comm := (Category.id_comp _).trans (F.map_comp _ _).symm }⟩

@[simp] theorem mapQuillenQ_obj {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (X : QuillenQ E) :
    (mapQuillenQ hF).obj X = QuillenQ.mkObj E' (F.obj X.obj) := by rfl

@[simp] theorem mapQuillenQ_homMk {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C} (R : QuillenRoof E X Y) :
    (mapQuillenQ hF).map (QuillenQ.homMk R) = QuillenQ.homMk (mapQuillenRoof hF R) := by rfl

@[simp] theorem mapQuillenQ_inflationHom {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (mapQuillenQ hF).map (QuillenQ.inflationHom i hi) =
      QuillenQ.inflationHom (F.map i) (hF.map_isInflation hi) :=
  (QuillenQ.homMk_eq_homMk_iff _ _).mpr
    ⟨{ iso := Iso.refl (F.obj X), defl_comm := (Category.id_comp _).trans (F.map_id X).symm,
       infl_comm := Category.id_comp (F.map i) }⟩

@[simp] theorem mapQuillenQ_deflationHom {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} (p : Y ⟶ X) (hp : E.IsDeflation p) :
    (mapQuillenQ hF).map (QuillenQ.deflationHom p hp) =
      QuillenQ.deflationHom (F.map p) (hF.map_isDeflation hp) :=
  (QuillenQ.homMk_eq_homMk_iff _ _).mpr
    ⟨{ iso := Iso.refl (F.obj Y), defl_comm := Category.id_comp (F.map p),
       infl_comm := (Category.id_comp _).trans (F.map_id Y).symm }⟩

@[simp] theorem mapQuillenQ_id (E : TauCeti.ExactStructure C) :
    mapQuillenQ (TauCeti.ExactStructure.IsConflationExact.id (E := E)) = 𝟭 (QuillenQ E) :=
  CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun ⟨_⟩ ⟨_⟩ f ↦
    Quotient.inductionOn f fun _ ↦ (Category.comp_id _).symm.trans (Category.id_comp _).symm

theorem mapQuillenQ_comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {H : D ⥤ K} [F.Additive] [H.Additive]
    (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) :
    mapQuillenQ (hF.comp hH) = mapQuillenQ hF ⋙ mapQuillenQ hH :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    Quotient.inductionOn f fun _ ↦ (Category.comp_id _).symm.trans (Category.id_comp _).symm

omit [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] in
theorem isPullback_of_horiz_iso {W X Y Z : D} (e₁ : W ≅ X) (e₂ : Y ≅ Z)
    (l : W ⟶ Y) (r : X ⟶ Z) (hw : e₁.hom ≫ r = l ≫ e₂.hom) : IsPullback e₁.hom l r e₂.hom :=
  IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw (fun s ↦ s.fst ≫ e₁.inv) (fun _ ↦ by simp)
    (fun s ↦ by
      rw [← cancel_mono e₂.hom, Category.assoc, ← hw, ← Category.assoc, Category.assoc s.fst,
        e₁.inv_hom_id, Category.comp_id, s.condition])
    (fun _ _ hm₁ _ ↦ by rw [← hm₁, Category.assoc, e₁.hom_inv_id, Category.comp_id]))

theorem mapQuillenQ_inflation_naturality {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (e : F ≅ G)
    {X Y : QuillenQ E} (f : X ⟶ Y) :
    (mapQuillenQ hF).map f ≫
        QuillenQ.inflationHom (e.hom.app Y.obj) (isInflation_iso_hom E' (e.app Y.obj)) =
      QuillenQ.inflationHom (e.hom.app X.obj) (isInflation_iso_hom E' (e.app X.obj)) ≫
        (mapQuillenQ hG).map f :=
  Quotient.inductionOn f fun R ↦ by
    have sq₁ : IsPullback (F.map R.infl) (𝟙 (F.obj R.mid)) (𝟙 (F.obj Y.obj)) (F.map R.infl) :=
      IsPullback.of_id_snd
    have sq₂ := isPullback_of_horiz_iso (e.app R.mid) (e.app X.obj) (F.map R.defl) (G.map R.defl)
      (e.hom.naturality R.defl).symm
    change QuillenQ.homMk (mapQuillenRoof hF R) ≫
        QuillenQ.homMk (QuillenRoof.ofInflation (e.hom.app Y.obj) _) =
      QuillenQ.homMk (QuillenRoof.ofInflation (e.hom.app X.obj) _) ≫
        QuillenQ.homMk (mapQuillenRoof hG R)
    rw [QuillenQ.homMk_comp_homMk_of_isPullback _ _ sq₁,
      QuillenQ.homMk_comp_homMk_of_isPullback _ _ sq₂, QuillenQ.homMk_eq_homMk_iff]
    exact ⟨{ iso := Iso.refl (F.obj R.mid)
             defl_comm := by
               change 𝟙 _ ≫ F.map R.defl ≫ 𝟙 _ = 𝟙 _ ≫ F.map R.defl
               simp
             infl_comm := (Category.id_comp _).trans (e.hom.naturality R.infl).symm }⟩

/-- Natural isomorphism `mapQuillenQ hF ≅ mapQuillenQ hG` induced by `e : F ≅ G`. -/
@[expose, simps!]
def mapQuillenQNatIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (e : F ≅ G) :
    mapQuillenQ hF ≅ mapQuillenQ hG :=
  NatIso.ofComponents
    (fun X ↦
      { hom := QuillenQ.inflationHom (e.hom.app X.obj) (isInflation_iso_hom E' (e.app X.obj))
        inv := QuillenQ.inflationHom (e.inv.app X.obj) (isInflation_iso_hom E' (e.app X.obj).symm)
        hom_inv_id := by
          change QuillenQ.inflationHom _ _ ≫ QuillenQ.inflationHom _ _ = 𝟙 _
          rw [← QuillenQ.inflationHom_comp]
          simp [e.hom_inv_id_app X.obj]
        inv_hom_id := by
          change QuillenQ.inflationHom _ _ ≫ QuillenQ.inflationHom _ _ = 𝟙 _
          rw [← QuillenQ.inflationHom_comp]
          simp [e.inv_hom_id_app X.obj] })
    (fun f ↦ mapQuillenQ_inflation_naturality hF hG e f)

/-- Naturally isomorphic exact functors induce simplicially homotopic maps on `QuillenQ.nerve`. -/
def quillenQNerveHomotopyOfNatIso {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive]
    (hF : E₁.IsConflationExact E₂ F) (hG : E₁.IsConflationExact E₂ G) (e : F ≅ G) :
    SimplicialNerveHomotopy
      (CategoryTheory.nerveMap (mapQuillenQ hF)) (CategoryTheory.nerveMap (mapQuillenQ hG)) :=
  SimplicialNerveHomotopy.ofNatTrans (mapQuillenQNatIso hF hG e).hom

/-- Wide subcategory of `E`-inflations, universe-aligned with `QuillenQ E`. -/
structure InflationSubcat (E : TauCeti.ExactStructure C) : Type u₁ where
  /-- Underlying object of `C`. -/
  obj : C

/-- Construct an object of `InflationSubcat E`. -/
@[expose, simps]
def mkInflationSubcatObj (E : TauCeti.ExactStructure C) (X : C) : InflationSubcat E := ⟨X⟩

/-- Zero object of `InflationSubcat E`. -/
@[expose, simps]
def zeroInflationSubcatObj (E : TauCeti.ExactStructure C) : InflationSubcat E := ⟨0⟩

instance instCategoryInflationSubcat (E : TauCeti.ExactStructure C) :
    Category.{max u₁ v₁} (InflationSubcat E) where
  Hom X Y := ULift.{u₁} { i : X.obj ⟶ Y.obj // E.IsInflation i }
  id X := ⟨⟨𝟙 X.obj, E.isInflation_id X.obj⟩⟩
  comp f g := ⟨⟨f.down.1 ≫ g.down.1, E.isInflation_comp _ _ f.down.2 g.down.2⟩⟩

/-- Covariant embedding `InflationSubcat E ⥤ QuillenQ E` sending `i` to `QuillenQ.inflationHom`. -/
@[expose, simps] def inflationSubcatInclusion (E : TauCeti.ExactStructure C) :
    InflationSubcat E ⥤ QuillenQ E where
  obj X := QuillenQ.mkObj E X.obj
  map f := QuillenQ.inflationHom f.down.1 f.down.2
  map_id X := QuillenQ.inflationHom_id X.obj
  map_comp f g := QuillenQ.inflationHom_comp f.down.2 g.down.2

/-- The zero object `0` is initial in `InflationSubcat E`. -/
def isInitialZeroInflationSubcat (E : TauCeti.ExactStructure C) :
    IsInitial (zeroInflationSubcatObj E) :=
  IsInitial.ofUniqueHom (fun X ↦ ⟨⟨0, QuillenQ.isInflation_zero_to E X.obj⟩⟩)
    (fun _ ⟨⟨i, _⟩⟩ ↦ ULift.ext (Subtype.ext ((isZero_zero C).eq_of_src i 0)))

/-- Zero-cone simplicial nerve homotopy on `QuillenQ.nerve E` for `inflationSubcatInclusion E`. -/
def zeroConeInflationNerveHomotopy (E : TauCeti.ExactStructure C) :
    SimplicialNerveHomotopy (SSet.const (nervePt (QuillenQ.mkObj E (0 : C))))
      (CategoryTheory.nerveMap (inflationSubcatInclusion E)) := by
  rw [← nerveMap_const (C := InflationSubcat E) (QuillenQ.mkObj E (0 : C))]
  exact SimplicialNerveHomotopy.ofNatTrans
    { app := fun X ↦ QuillenQ.zeroInflationHom E X.obj
      naturality := fun _ Y f ↦
        (Category.id_comp _).trans (QuillenQ.zeroInflationHom_comp_inflationHom f.down.2).symm }

/-- Opposite wide subcategory of `E`-deflations, universe-aligned with `QuillenQ E`. -/
structure DeflationOpSubcat (E : TauCeti.ExactStructure C) : Type u₁ where
  /-- Underlying object of `C`. -/
  obj : C

/-- Construct an object of `DeflationOpSubcat E`. -/
@[expose, simps] def mkDeflationOpSubcatObj (E : TauCeti.ExactStructure C) (X : C) :
    DeflationOpSubcat E := ⟨X⟩

/-- Zero object of `DeflationOpSubcat E`. -/
@[expose, simps]
def zeroDeflationOpSubcatObj (E : TauCeti.ExactStructure C) : DeflationOpSubcat E := ⟨0⟩

instance instCategoryDeflationOpSubcat (E : TauCeti.ExactStructure C) :
    Category.{max u₁ v₁} (DeflationOpSubcat E) where
  Hom X Y := ULift.{u₁} { p : Y.obj ⟶ X.obj // E.IsDeflation p }
  id X := ⟨⟨𝟙 X.obj, E.isDeflation_id X.obj⟩⟩
  comp f g := ⟨⟨g.down.1 ≫ f.down.1, E.isDeflation_comp _ _ g.down.2 f.down.2⟩⟩

/-- Embedding `DeflationOpSubcat E ⥤ QuillenQ E` sending `p` to `QuillenQ.deflationHom`. -/
@[expose, simps] def deflationOpSubcatInclusion (E : TauCeti.ExactStructure C) :
    DeflationOpSubcat E ⥤ QuillenQ E where
  obj X := QuillenQ.mkObj E X.obj
  map f := QuillenQ.deflationHom f.down.1 f.down.2
  map_id X := QuillenQ.deflationHom_id X.obj
  map_comp f g := QuillenQ.deflationHom_comp f.down.2 g.down.2

/-- The zero object `0` is initial in `DeflationOpSubcat E`. -/
def isInitialZeroDeflationOpSubcat (E : TauCeti.ExactStructure C) :
    IsInitial (zeroDeflationOpSubcatObj E) :=
  IsInitial.ofUniqueHom (fun X ↦ ⟨⟨0, QuillenQ.isDeflation_to_zero E X.obj⟩⟩)
    (fun _ ⟨⟨p, _⟩⟩ ↦ ULift.ext (Subtype.ext ((isZero_zero C).eq_of_tgt p 0)))

/-- Zero-cone simplicial nerve homotopy on `QuillenQ.nerve E` for `deflationOpSubcatInclusion E`. -/
def zeroConeDeflationNerveHomotopy (E : TauCeti.ExactStructure C) :
    SimplicialNerveHomotopy (SSet.const (nervePt (QuillenQ.mkObj E (0 : C))))
      (CategoryTheory.nerveMap (deflationOpSubcatInclusion E)) := by
  rw [← nerveMap_const (C := DeflationOpSubcat E) (QuillenQ.mkObj E (0 : C))]
  exact SimplicialNerveHomotopy.ofNatTrans
    { app := fun X ↦ QuillenQ.zeroDeflationHom E X.obj
      naturality := fun _ Y f ↦
        (Category.id_comp _).trans (QuillenQ.zeroDeflationHom_comp_deflationHom f.down.2).symm }

end QuillenQFunctoriality

/-! ### Zero exact categories, zero-functor nullhomotopy, and `FGModuleCat ℤ` braiding -/

section ZeroExactCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- If every object of `C` is a zero object, every hom-set `X ⟶ Y` in `QuillenQ E` is `Unique`. -/
@[implicit_reducible] def uniqueQuillenQHomOfForallIsZero {E : TauCeti.ExactStructure C}
    (hzero : ∀ X : C, IsZero X) (X Y : QuillenQ E) : Unique (X ⟶ Y) where
  default :=
    let eX : (0 : C) ≅ X.obj := (isZero_zero C).iso (hzero X.obj)
    let eY : (0 : C) ≅ Y.obj := (isZero_zero C).iso (hzero Y.obj)
    Quotient.mk (QuillenRoof.setoid E X.obj Y.obj)
      { mid := 0, defl := eX.hom, infl := eY.hom,
        isDeflation_defl := isDeflation_iso_hom E eX, isInflation_infl := isInflation_iso_hom E eY }
  uniq f := Quotient.inductionOn f fun R ↦ Quotient.sound
    ⟨{ iso := (hzero R.mid).iso (isZero_zero C)
       defl_comm := (hzero X.obj).eq_of_tgt _ _, infl_comm := (hzero Y.obj).eq_of_tgt _ _ }⟩

/-- Categorical equivalence `QuillenQ E ≌ Discrete PUnit` when `∀ X : C, IsZero X`. -/
def zeroQuillenQEquiv {E : TauCeti.ExactStructure C} (hzero : ∀ X : C, IsZero X) :
    QuillenQ E ≌ Discrete PUnit.{max u v + 1} where
  functor := (Functor.const (QuillenQ E)).obj ⟨PUnit.unit⟩
  inverse := (Functor.const (Discrete PUnit.{max u v + 1})).obj (QuillenQ.mkObj E (0 : C))
  unitIso := NatIso.ofComponents
    (fun X ↦
      let uXX := uniqueQuillenQHomOfForallIsZero hzero X X
      let u00 := uniqueQuillenQHomOfForallIsZero hzero (QuillenQ.mkObj E 0) (QuillenQ.mkObj E 0)
      { hom := (uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))).default
        inv := (uniqueQuillenQHomOfForallIsZero hzero (QuillenQ.mkObj E (0 : C)) X).default
        hom_inv_id := (uXX.uniq _).trans (uXX.uniq (𝟙 X)).symm
        inv_hom_id := (u00.uniq _).trans (u00.uniq (𝟙 _)).symm })
    (fun {X _} _ ↦
      let uX0 := uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))
      (uX0.uniq _).trans (uX0.uniq _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Nullhomotopy of `𝟙 (QuillenQ.nerve E)` when every object of `C` is a zero object. -/
def zeroQuillenQNerveNullhomotopy {E : TauCeti.ExactStructure C} (hzero : ∀ X : C, IsZero X) :
    SimplicialNerveHomotopy (𝟙 (QuillenQ.nerve E)) (SSet.const (nervePt (QuillenQ.mkObj E 0))) :=
  nerveHomotopyOfIsTerminal (IsTerminal.ofUniqueHom
    (fun X ↦ (uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))).default)
    (fun X f ↦ (uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))).uniq f))

/-- Homotopy equivalence between `QuillenQ.nerve E` and `nerve (Discrete PUnit)` when `∀ X, IsZero`.
-/
def zeroQuillenQNerveHomotopyEquivTerminal {E : TauCeti.ExactStructure C}
    (hzero : ∀ X : C, IsZero X) : SimplicialNerveHomotopyEquiv
      (QuillenQ.nerve E) (CategoryTheory.nerve (Discrete PUnit.{max u v + 1})) :=
  nerveContractibleOfIsTerminal (IsTerminal.ofUniqueHom
    (fun X ↦ (uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))).default)
    (fun X f ↦ (uniqueQuillenQHomOfForallIsZero hzero X (QuillenQ.mkObj E (0 : C))).uniq f))

/-- If `∀ X : C, IsZero X` and `Subsingleton C`, `QuillenQ.nerve E` is strictly terminal. -/
def isTerminalZeroQuillenQNerve [Subsingleton C] {E : TauCeti.ExactStructure C}
    (hzero : ∀ X : C, IsZero X) : IsTerminal (QuillenQ.nerve E) := by
  let _ : Nonempty (QuillenQ E) := ⟨QuillenQ.mkObj E (0 : C)⟩
  let _ : Subsingleton (QuillenQ E) :=
    ⟨fun ⟨x⟩ ⟨y⟩ ↦ congrArg QuillenQ.mk (Subsingleton.elim x y)⟩
  let _ : ∀ X Y : QuillenQ E, Unique (X ⟶ Y) := uniqueQuillenQHomOfForallIsZero hzero
  exact isTerminalNerveOfUnique (QuillenQ E)

/-- Strict isomorphism `QuillenQ.nerve E ≅ ⊤_ SSet` for any one-object zero exact category. -/
def zeroQuillenQNerveIsoTerminal [Subsingleton C] {E : TauCeti.ExactStructure C}
    (hzero : ∀ X : C, IsZero X) : QuillenQ.nerve E ≅ ⊤_ SSet.{max u v} :=
  (isTerminalZeroQuillenQNerve hzero).uniqueUpToIso terminalIsTerminal

end ZeroExactCategory

section ZeroCategoryWitnesses

/-- Canonical strict one-object zero additive category `OneObjectZeroCat`. -/
inductive OneObjectZeroCat : Type u
  | /-- Unique object of `OneObjectZeroCat`. -/
    pt : OneObjectZeroCat

instance instSubsingletonOneObjectZeroCat : Subsingleton OneObjectZeroCat.{u} :=
  ⟨fun | .pt, .pt => rfl⟩

instance instCategoryOneObjectZeroCat : Category.{u} OneObjectZeroCat.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance instUniqueHomOneObjectZeroCat (X Y : OneObjectZeroCat.{u}) : Unique (X ⟶ Y) :=
  inferInstanceAs (Unique PUnit.{u + 1})

instance instPreadditiveOneObjectZeroCat : Preadditive OneObjectZeroCat.{u} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit.{u + 1})
  add_comp _ _ _ _ _ _ := by rfl
  comp_add _ _ _ _ _ _ := by rfl

instance instHasZeroObjectOneObjectZeroCat : HasZeroObject OneObjectZeroCat.{u} :=
  ⟨⟨OneObjectZeroCat.pt, ⟨fun _ ↦ ⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩,
    fun _ ↦ ⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩⟩⟩

instance instHasBinaryBiproductsOneObjectZeroCat : HasBinaryBiproducts OneObjectZeroCat.{u} :=
  HasBinaryBiproducts.mk fun {_ _} ↦
    ⟨⟨{ bicone := { pt := OneObjectZeroCat.pt, fst := PUnit.unit, snd := PUnit.unit,
                    inl := PUnit.unit, inr := PUnit.unit }
        isBilimit :=
          { isLimit := BinaryFan.IsLimit.mk _ (fun _ _ ↦ PUnit.unit)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
            isColimit := BinaryCofan.IsColimit.mk _ (fun _ _ ↦ PUnit.unit)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) } }⟩⟩

/-- Unconditional terminal nerve isomorphism for `OneObjectZeroCat`. -/
def oneObjectZeroQuillenQNerveIsoTerminal :
    QuillenQ.nerve (TauCeti.ExactStructure.split OneObjectZeroCat.{0}) ≅ ⊤_ SSet.{0} :=
  zeroQuillenQNerveIsoTerminal fun _ ↦
    ⟨fun _ ↦ ⟨⟨default⟩, fun _ ↦ Subsingleton.elim _ _⟩,
     fun _ ↦ ⟨⟨default⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩

theorem forall_isZero_moduleCat_punit (M : ModuleCat.{0} PUnit.{1}) : IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : M, z = 0 := fun z ↦ by
    have h1 := @MulAction.one_smul PUnit.{1} M _ M.isModule.toDistribMulAction.toMulAction z
    have h2 := @Module.add_smul PUnit.{1} M _ _ M.isModule 1 1 z
    have h3 : z = z + z := h1.symm.trans (h2.trans (congrArg₂ (· + ·) h1 h1))
    exact add_left_cancel (h3.symm.trans (add_zero z).symm)
  exact (h0 x).trans (h0 y).symm

/-- Unconditional contractibility of `QuillenQ.nerve` for `ModuleCat.{0} PUnit`. -/
def moduleCatPUnitQuillenQNerveContractible :
    SimplicialNerveHomotopyEquiv
      (QuillenQ.nerve (TauCeti.ExactStructure.abelian (ModuleCat.{0} PUnit.{1})))
      (CategoryTheory.nerve (Discrete PUnit.{2})) :=
  zeroQuillenQNerveHomotopyEquivTerminal forall_isZero_moduleCat_punit

end ZeroCategoryWitnesses

section ZeroFunctor

/-- Constant zero functor `C ⥤ D` sending every object to `0 : D` and every morphism to `0`. -/
@[expose, simps]
def zeroConstFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [Preadditive D] [HasZeroObject D] : C ⥤ D where
  obj _ := 0
  map _ := 0
  map_id _ := (isZero_zero D).eq_of_src _ _
  map_comp _ _ := (isZero_zero D).eq_of_src _ _

instance instAdditiveZeroConstFunctor (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [HasZeroObject D] :
    (zeroConstFunctor C D).Additive where map_add := (isZero_zero D).eq_of_src _ _

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

theorem isConflationExact_of_forall_isZero (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) {G : C ⥤ D} [G.Additive] (hG0 : ∀ X : C, IsZero (G.obj X)) :
    E.IsConflationExact E' G where
  map_conflation {S} _ :=
    E'.conflation_of_iso
      (ShortComplex.isoMk ((isZero_zero D).iso (hG0 S.X₁)) ((isZero_zero D).iso (hG0 S.X₂))
        ((isZero_zero D).iso (hG0 S.X₃)) ((isZero_zero D).eq_of_src _ _)
        ((hG0 S.X₃).eq_of_tgt _ _))
      (E'.conflation_zero_id (0 : D))

theorem isConflationExact_zeroConstFunctor (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) : E.IsConflationExact E' (zeroConstFunctor C D) :=
  isConflationExact_of_forall_isZero E E' fun _ ↦ isZero_zero D

/-- Canonical natural isomorphism from `(Functor.const _).obj (mkObj E' 0)` to `mapQuillenQ hG`. -/
@[expose, simps!]
def zeroConstQuillenQNatIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {G : C ⥤ D} [G.Additive] (hG : E.IsConflationExact E' G) (hG0 : ∀ X : C, IsZero (G.obj X)) :
    (Functor.const (QuillenQ E)).obj (QuillenQ.mkObj E' (0 : D)) ≅ mapQuillenQ hG :=
  NatIso.ofComponents
    (fun X ↦
      let eX : (0 : D) ≅ G.obj X.obj := (isZero_zero D).iso (hG0 X.obj)
      { hom := QuillenQ.zeroInflationHom E' (G.obj X.obj)
        inv := QuillenQ.inflationHom eX.inv (isInflation_iso_hom E' eX.symm)
        hom_inv_id := by
          change QuillenQ.inflationHom 0 _ ≫ QuillenQ.inflationHom eX.inv _ = 𝟙 _
          rw [← QuillenQ.inflationHom_comp]
          exact (QuillenQ.homMk_eq_homMk_iff _ _).mpr
            ⟨{ iso := Iso.refl (0 : D), defl_comm := Category.id_comp _,
               infl_comm := (isZero_zero D).eq_of_src _ _ }⟩
        inv_hom_id := by
          change QuillenQ.inflationHom eX.inv _ ≫ QuillenQ.inflationHom 0 _ = 𝟙 _
          rw [← QuillenQ.inflationHom_comp]
          exact (QuillenQ.homMk_eq_homMk_iff _ _).mpr
            ⟨{ iso := Iso.refl (G.obj X.obj), defl_comm := Category.id_comp _,
               infl_comm := (hG0 X.obj).eq_of_src _ _ }⟩ })
    (fun {X Y} f ↦ Quotient.inductionOn f fun R ↦ by
      have sq : IsPullback (((isZero_zero D).iso (hG0 R.mid)).hom) (𝟙 (0 : D))
          (G.map R.defl) (0 : (0 : D) ⟶ G.obj X.obj) := by
        rw [← (isZero_zero D).eq_of_src (((isZero_zero D).iso (hG0 X.obj)).hom) 0]
        exact isPullback_of_horiz_iso ((isZero_zero D).iso (hG0 R.mid))
          ((isZero_zero D).iso (hG0 X.obj)) (𝟙 (0 : D)) (G.map R.defl) ((hG0 X.obj).eq_of_tgt _ _)
      change 𝟙 (QuillenQ.mkObj E' (0 : D)) ≫ QuillenQ.zeroInflationHom E' (G.obj Y.obj) =
        QuillenQ.homMk (QuillenRoof.ofInflation (0 : (0 : D) ⟶ G.obj X.obj) _) ≫
          QuillenQ.homMk (mapQuillenRoof hG R)
      rw [Category.id_comp, QuillenQ.homMk_comp_homMk_of_isPullback _ _ sq]
      exact (QuillenQ.homMk_eq_homMk_iff _ _).mpr
        ⟨{ iso := Iso.refl (0 : D)
           defl_comm := (isZero_zero D).eq_of_src _ _,
           infl_comm := (isZero_zero D).eq_of_src _ _ }⟩)

/-- Simplicial nullhomotopy from `SSet.const (nervePt (mkObj E₂ 0))` to `nerveMap (mapQuillenQ hG)`.
-/
def zeroValuedQuillenQNerveNullhomotopy {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {G : C₁ ⥤ C₂} [G.Additive] (hG : E₁.IsConflationExact E₂ G)
    (hG0 : ∀ X : C₁, IsZero (G.obj X)) :
    SimplicialNerveHomotopy (SSet.const (nervePt (QuillenQ.mkObj E₂ (0 : C₂))))
      (CategoryTheory.nerveMap (mapQuillenQ hG)) := by
  rw [← nerveMap_const (C := QuillenQ E₁) (QuillenQ.mkObj E₂ (0 : C₂))]
  exact SimplicialNerveHomotopy.ofNatTrans (zeroConstQuillenQNatIso hG hG0).hom

/-- Canonical simplicial nullhomotopy for `zeroConstFunctor C₁ C₂` on `QuillenQ.nerve`. -/
def zeroConstQuillenQNerveNullhomotopy {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    SimplicialNerveHomotopy (SSet.const (nervePt (QuillenQ.mkObj E₂ (0 : C₂))))
      (CategoryTheory.nerveMap (mapQuillenQ (isConflationExact_zeroConstFunctor E₁ E₂))) :=
  zeroValuedQuillenQNerveNullhomotopy (isConflationExact_zeroConstFunctor E₁ E₂)
    fun _ ↦ isZero_zero C₂

end ZeroFunctor

section BiproductBraiding

theorem biprod_matrix_ext {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    {W X Y Z : C} {f g : W ⊞ X ⟶ Y ⊞ Z}
    (h₁₁ : (biprod.inl ≫ f) ≫ biprod.fst = (biprod.inl ≫ g) ≫ biprod.fst)
    (h₁₂ : (biprod.inl ≫ f) ≫ biprod.snd = (biprod.inl ≫ g) ≫ biprod.snd)
    (h₂₁ : (biprod.inr ≫ f) ≫ biprod.fst = (biprod.inr ≫ g) ≫ biprod.fst)
    (h₂₂ : (biprod.inr ≫ f) ≫ biprod.snd = (biprod.inr ≫ g) ≫ biprod.snd) : f = g :=
  biprod.hom_ext' _ _ (biprod.hom_ext _ _ h₁₁ h₁₂) (biprod.hom_ext _ _ h₂₁ h₂₂)

/-- Binary biproduct functor `(X, Y) ↦ X ⊞ Y`. -/
@[expose, simps]
def biprodFunctor (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] :
    C × C ⥤ C where
  obj p := p.1 ⊞ p.2
  map f := biprod.map f.1 f.2
  map_id _ := biprod_matrix_ext (by simp) (by simp) (by simp) (by simp)
  map_comp _ _ := biprod_matrix_ext (by simp) (by simp) (by simp) (by simp)

/-- Swapped binary biproduct functor `(X, Y) ↦ Y ⊞ X`. -/
@[expose, simps!] def swappedBiprodFunctor (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : C × C ⥤ C :=
  (CategoryTheory.Prod.braiding C C).functor ⋙ biprodFunctor C

/-- Diagonal biproduct endofunctor `X ↦ X ⊞ X`. -/
@[expose, simps!] def diagBiprodFunctor (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : C ⥤ C := CategoryTheory.Functor.diag C ⋙ biprodFunctor C

instance instAdditiveBiprodFunctor (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : (biprodFunctor C).Additive where
  map_add {_ _ f g} := by
    change biprod.map (f.1 + g.1) (f.2 + g.2) = biprod.map f.1 f.2 + biprod.map g.1 g.2
    exact biprod_matrix_ext (by simp) (by simp) (by simp) (by simp)

instance instAdditiveSwappedBiprodFunctor (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : (swappedBiprodFunctor C).Additive where
  map_add {_ _ f g} := by
    change biprod.map (f.2 + g.2) (f.1 + g.1) = biprod.map f.2 f.1 + biprod.map g.2 g.1
    exact biprod_matrix_ext (by simp) (by simp) (by simp) (by simp)

instance instAdditiveDiagBiprodFunctor (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : (diagBiprodFunctor C).Additive where
  map_add {_ _ f g} := by
    change biprod.map (f + g) (f + g) = biprod.map f f + biprod.map g g
    exact biprod_matrix_ext (by simp) (by simp) (by simp) (by simp)

theorem isConflationExact_biprodFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) :
    (E.prod E).IsConflationExact E (biprodFunctor C) where
  map_conflation {S} hS := by
    rw [TauCeti.ExactStructure.prod_conflation_iff] at hS
    exact E.conflation_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (biprod.map S.f.1 S.f.2)).trans (Category.comp_id _).symm)
        ((Category.id_comp (biprod.map S.g.1 S.g.2)).trans (Category.comp_id _).symm))
      (E.conflation_biprod hS.1 hS.2)

theorem isConflationExact_swappedBiprodFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) :
    (E.prod E).IsConflationExact E (swappedBiprodFunctor C) where
  map_conflation {S} hS := by
    rw [TauCeti.ExactStructure.prod_conflation_iff] at hS
    exact E.conflation_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (biprod.map S.f.2 S.f.1)).trans (Category.comp_id _).symm)
        ((Category.id_comp (biprod.map S.g.2 S.g.1)).trans (Category.comp_id _).symm))
      (E.conflation_biprod hS.2 hS.1)

theorem isConflationExact_diagBiprodFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) :
    E.IsConflationExact E (diagBiprodFunctor C) where
  map_conflation {S} hS :=
    E.conflation_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (biprod.map S.f S.f)).trans (Category.comp_id _).symm)
        ((Category.id_comp (biprod.map S.g S.g)).trans (Category.comp_id _).symm))
      (E.conflation_biprod hS hS)

/-- Symmetry braiding natural isomorphism `biprodFunctor C ≅ swappedBiprodFunctor C`. -/
@[expose, simps!] def biprodBraidingNatIso (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : biprodFunctor C ≅ swappedBiprodFunctor C :=
  NatIso.ofComponents (fun p ↦ biprod.braiding p.1 p.2) fun _ ↦ by
    dsimp [swappedBiprodFunctor, biprodFunctor, biprod.braiding]
    exact biprod_matrix_ext (by simp [Category.assoc]) (by simp [Category.assoc])
      (by simp [Category.assoc]) (by simp [Category.assoc])

/-- Symmetry braiding natural automorphism on `diagBiprodFunctor C`. -/
@[expose, simps!] def diagBiprodSwapNatIso (C : Type u) [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : diagBiprodFunctor C ≅ diagBiprodFunctor C :=
  NatIso.ofComponents (fun X ↦ biprod.braiding X X) fun _ ↦ by
    dsimp [diagBiprodFunctor, biprodFunctor, biprod.braiding]
    exact biprod_matrix_ext (by simp [Category.assoc]) (by simp [Category.assoc])
      (by simp [Category.assoc]) (by simp [Category.assoc])

end BiproductBraiding

section FGModuleInt

/-- Regular rank-one module `ℤ` in `FGModuleCat.{0} ℤ`. -/
def fgModuleIntUnit : FGModuleCat.{0} ℤ := FGModuleCat.of ℤ ℤ

local instance instNontrivialFgModuleIntUnit : Nontrivial fgModuleIntUnit :=
  inferInstanceAs (Nontrivial ℤ)

/-- Canonical abelian exact structure on `FGModuleCat.{0} ℤ`. -/
abbrev fgModuleIntExact : TauCeti.ExactStructure (FGModuleCat.{0} ℤ) :=
  TauCeti.ExactStructure.abelian (FGModuleCat.{0} ℤ)

theorem fgModuleIntBraiding_ne_id :
    (biprod.braiding fgModuleIntUnit fgModuleIntUnit).hom ≠
      𝟙 (fgModuleIntUnit ⊞ fgModuleIntUnit) := by
  intro h
  have h₁ :
      (biprod.inl : fgModuleIntUnit ⟶ fgModuleIntUnit ⊞ fgModuleIntUnit) ≫
        (biprod.braiding fgModuleIntUnit fgModuleIntUnit).hom ≫ biprod.fst =
      (biprod.inl : fgModuleIntUnit ⟶ fgModuleIntUnit ⊞ fgModuleIntUnit) ≫
        𝟙 (fgModuleIntUnit ⊞ fgModuleIntUnit) ≫ biprod.fst := by rw [h]
  simp only [biprod.braiding_hom, biprod.lift_fst, biprod.inl_snd, Category.id_comp,
    biprod.inl_fst] at h₁
  have h₂ : (0 : ℤ) = 1 :=
    congrArg (fun (f : fgModuleIntUnit ⟶ fgModuleIntUnit) ↦ f.hom.hom (1 : ℤ)) h₁
  exact zero_ne_one h₂

theorem fgModuleIntBiprodNerveMap_ne_swapped :
    CategoryTheory.nerveMap (mapQuillenQ (isConflationExact_biprodFunctor fgModuleIntExact)) ≠
      CategoryTheory.nerveMap
        (mapQuillenQ (isConflationExact_swappedBiprodFunctor fgModuleIntExact)) := by
  intro hEq
  let Z := fgModuleIntUnit
  have hInfPair : (fgModuleIntExact.prod fgModuleIntExact).IsInflation
      ((𝟙 Z, -𝟙 Z) : (Z, Z) ⟶ (Z, Z)) := by
    rw [TauCeti.ExactStructure.prod_isInflation_iff]
    exact ⟨fgModuleIntExact.isInflation_id Z, (fgModuleIntExact.isInflation_id Z).neg⟩
  let u : QuillenQ.mkObj (fgModuleIntExact.prod fgModuleIntExact) (Z, Z) ⟶
      QuillenQ.mkObj (fgModuleIntExact.prod fgModuleIntExact) (Z, Z) :=
    QuillenQ.inflationHom ((𝟙 Z, -𝟙 Z) : (Z, Z) ⟶ (Z, Z)) hInfPair
  let s₁ : (QuillenQ.nerve (fgModuleIntExact.prod fgModuleIntExact)) _⦋1⦌ := ComposableArrows.mk₁ u
  have hEdge := congr_hom (congr_app hEq (op ⦋1⦌)) s₁
  rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁] at hEdge
  have hMap := mk₁_injective hEdge
  rw [mapQuillenQ_inflationHom, mapQuillenQ_inflationHom] at hMap
  have hBiprod : biprod.map (𝟙 Z) (-𝟙 Z) = biprod.map (-𝟙 Z) (𝟙 Z) :=
    inflationHom_injective _ _ hMap
  have hProj := congrArg (fun k ↦ (biprod.inl : Z ⟶ Z ⊞ Z) ≫ k ≫ biprod.fst) hBiprod
  simp only [biprod.inl_map_assoc, biprod.inl_fst, Category.id_comp, Preadditive.neg_comp] at hProj
  have hVal : (1 : ℤ) = -1 := congrArg (fun (f : Z ⟶ Z) ↦ f.hom.hom (1 : ℤ)) hProj
  lia

/-- Explicit simplicial nerve homotopy between the distinct biproduct and swapped-biproduct maps on
`QuillenQ.nerve` over `FGModuleCat.{0} ℤ`. -/
def fgModuleIntBiprodSwapNerveHomotopy :
    SimplicialNerveHomotopy
      (CategoryTheory.nerveMap (mapQuillenQ (isConflationExact_biprodFunctor fgModuleIntExact)))
      (CategoryTheory.nerveMap
        (mapQuillenQ (isConflationExact_swappedBiprodFunctor fgModuleIntExact))) :=
  quillenQNerveHomotopyOfNatIso (isConflationExact_biprodFunctor fgModuleIntExact)
    (isConflationExact_swappedBiprodFunctor fgModuleIntExact)
    (biprodBraidingNatIso (FGModuleCat.{0} ℤ))

/-- Explicit braided self-homotopy on `diagBiprodFunctor (FGModuleCat.{0} ℤ)` on `QuillenQ.nerve`.
-/
def fgModuleIntDiagSwapNerveHomotopy :
    SimplicialNerveHomotopy
      (CategoryTheory.nerveMap (mapQuillenQ (isConflationExact_diagBiprodFunctor fgModuleIntExact)))
      (CategoryTheory.nerveMap
        (mapQuillenQ (isConflationExact_diagBiprodFunctor fgModuleIntExact))) :=
  quillenQNerveHomotopyOfNatIso (isConflationExact_diagBiprodFunctor fgModuleIntExact)
    (isConflationExact_diagBiprodFunctor fgModuleIntExact)
    (diagBiprodSwapNatIso (FGModuleCat.{0} ℤ))

private lemma ofNatTrans_ne_refl_of_app_ne_id {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} (η : F ⟶ F) (X : C) (hη : η.app X ≠ 𝟙 (F.obj X)) :
    SimplicialNerveHomotopy.ofNatTrans η ≠
      SimplicialNerveHomotopy.refl (CategoryTheory.nerveMap F) := by
  intro hEq
  let e₀₁ : (CategoryTheory.nerve (ULift.{max u v} (Fin 2))) _⦋1⦌ :=
    ComposableArrows.mk₁
      (homOfLE (by decide : (ULift.up 0 : ULift.{max u v} (Fin 2)) ≤ ULift.up 1))
  let sX : (CategoryTheory.nerve C) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 X)
  let raw : (CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C)) _⦋1⦌ :=
    (nerveProdLevelEquiv (ULift.{max u v} (Fin 2)) C (op ⦋1⦌)).symm (e₀₁, sX)
  have hSnd : (nerveIntervalProdIso C).hom ≫ Limits.prod.snd =
      { app := fun Δ ↦ ↾fun (S : (CategoryTheory.nerve (ULift.{max u v} (Fin 2) × C)).obj Δ) ↦
          S ⋙ CategoryTheory.Prod.snd (ULift.{max u v} (Fin 2)) C } := by
    simp only [nerveIntervalProdIso, Iso.trans_hom, Category.assoc, tensorIsoBinaryProd,
      Limits.prod.lift_snd]
    rfl
  have hChain :
      (nerveIntervalProdIso C).hom ≫ (nerveIntervalProdIso C).inv ≫
          nerveMapIntervalProd (natTransCylinderFunctor.{max u v} η) =
        (nerveIntervalProdIso C).hom ≫ Limits.prod.snd ≫ CategoryTheory.nerveMap F :=
    congrArg ((nerveIntervalProdIso C).hom ≫ ·) (congrArg SimplicialNerveHomotopy.hom hEq)
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, hSnd] at hChain
  have hEqS := congr_hom (congr_app hChain (op ⦋1⦌)) raw
  have hHom := getHom_congr (X := F.obj X) (Y := F.obj X) hEqS rfl rfl rfl rfl
  change 𝟙 (F.obj X) ≫ (F.map (𝟙 X) ≫ η.app X) ≫ 𝟙 (F.obj X) =
    𝟙 (F.obj X) ≫ F.map (𝟙 X) ≫ 𝟙 (F.obj X) at hHom
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hHom
  exact hη hHom

theorem fgModuleIntDiagSwapNerveHomotopy_ne_refl :
    fgModuleIntDiagSwapNerveHomotopy ≠ SimplicialNerveHomotopy.refl
      (CategoryTheory.nerveMap
        (mapQuillenQ (isConflationExact_diagBiprodFunctor fgModuleIntExact))) :=
  ofNatTrans_ne_refl_of_app_ne_id
    (mapQuillenQNatIso (isConflationExact_diagBiprodFunctor fgModuleIntExact)
      (isConflationExact_diagBiprodFunctor fgModuleIntExact)
      (diagBiprodSwapNatIso (FGModuleCat.{0} ℤ))).hom
    (QuillenQ.mkObj fgModuleIntExact fgModuleIntUnit)
    (fun h ↦ fgModuleIntBraiding_ne_id
      (inflationHom_injective _ _
        (h.trans (QuillenQ.inflationHom_id (fgModuleIntUnit ⊞ fgModuleIntUnit)).symm)))

end FGModuleInt

end PaperLib.Algebra.KTheory.SimplicialHomotopy
