module

public import PaperLib.AlgebraicTopology.CubeCategory.Defs

/-!
# Cubical Sets, Kan Homotopy Sets, Path Combinators, and Setoid Nerves

This module develops the presheaf category `CategoryTheory.CubeSet := Cubeᵒᵖ ⥤ Type u` of
cubical sets, path spaces, Kan and homotopy-set (`0`-type) conditions, fundamental groupoid
combinators, and setoid nerves.

## Main declarations

* `CategoryTheory.CubeSet`, `CategoryTheory.CubeSet.const`, `CategoryTheory.CubeSet.pt`,
  `CategoryTheory.CubeSet.isTerminalPt`, `CategoryTheory.CubeSet.power`,
  `CategoryTheory.CubeSet.powerProj`, `CategoryTheory.CubeSet.powerLift`:
  cubical sets, constant cubical sets, terminal object, and finite Cartesian powers.
* `CategoryTheory.CubeSet.iterPathSpace`, `CategoryTheory.CubeSet.pathSpace`,
  `CategoryTheory.CubeSet.d₀`, `CategoryTheory.CubeSet.d₁`, `CategoryTheory.CubeSet.reflMap`:
  iterated path spaces, endpoint projections, and constant path inclusions.
* `CategoryTheory.CubeSet.Path`, `CategoryTheory.CubeSet.Homotopy`,
  `CategoryTheory.CubeSet.IsHomotopyEquiv`: cubical paths, homotopies, and homotopy equivalences.
* `CategoryTheory.CubeSet.Boundary`, `CategoryTheory.CubeSet.OpenBox`,
  `CategoryTheory.CubeSet.IsKan`, `CategoryTheory.CubeSet.IsHSet`:
  boundaries, open boxes, Kan cubical sets, and Kan homotopy sets (`0`-types), together with
  closure instances under `const`, `power`, and `iterPathSpace`.
* `CategoryTheory.CubeSet.Path.refl`, `Path.symm`, `Path.trans`, `Path.map`,
  `CategoryTheory.CubeSet.Homotopy.refl`, `Homotopy.whiskerLeft`, `Homotopy.whiskerRight`,
  `Homotopy.ofEq`:
  fundamental groupoid operations on paths and homotopies in cubical sets.
* `CategoryTheory.CubeSet.setoidNerve`, `CategoryTheory.CubeSet.instIsKanSetoidNerve`,
  `CategoryTheory.CubeSet.instIsHSetSetoidNerve`, `CategoryTheory.CubeSet.setoidNerve_path_iff`:
  setoid nerve functorial Kan `0`-type realization and path classification.
-/

@[expose] public section

universe u

namespace CategoryTheory

open Opposite

/-- The category of cubical sets, defined as contravariant functors `Cubeᵒᵖ ⥤ Type u`. -/
abbrev CubeSet : Type (u + 1) := Cubeᵒᵖ ⥤ Type u

namespace CubeSet

/-! ### 1. Basic Cubical Sets, Powers, and Path Spaces -/

/-- Constant cubical set functor `Type u ⥤ CubeSet.{u}`. -/
abbrev const : Type u ⥤ CubeSet.{u} := Functor.const Cubeᵒᵖ

/-- Terminal point cubical set `CubeSet.const.obj PUnit`. -/
abbrev pt : CubeSet.{u} := const.obj PUnit

instance instUniqueToPt (X : CubeSet.{u}) : Unique (X ⟶ pt) where
  default := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  uniq _ := by ext; rfl

/-- `CubeSet.pt` is terminal in `CubeSet.{u}`. -/
def isTerminalPt : Limits.IsTerminal (pt.{u}) :=
  Limits.IsTerminal.ofUnique pt

/-- Finite Cartesian power `X^n` of a cubical set `X`. -/
abbrev power (X : CubeSet.{u}) (n : Nat) : CubeSet.{u} where
  obj m := Fin n → X.obj m
  map f := TypeCat.ofHom fun x i => X.map f (x i)
  map_id m := by ext x i; simp
  map_comp f g := by ext x i; simp

/-- `i`-th projection `X^n ⟶ X` from a finite power of cubical sets. -/
def powerProj (X : CubeSet.{u}) (n : Nat) (i : Fin n) : X.power n ⟶ X where
  app _ := TypeCat.ofHom fun x => x i

/-- Universal lift `Y ⟶ X^n` of an `n`-tuple of morphisms `Y ⟶ X`. -/
def powerLift {X Y : CubeSet.{u}} {n : Nat} (f : Fin n → (Y ⟶ X)) : Y ⟶ X.power n where
  app m := TypeCat.ofHom fun y i => (f i).app m y
  naturality m₁ m₂ g := by
    ext y i
    exact congrArg (fun h => h y) ((f i).naturality g)

@[simp]
lemma powerLift_proj {X Y : CubeSet.{u}} {n : Nat} (f : Fin n → (Y ⟶ X)) (i : Fin n) :
    powerLift f ≫ powerProj X n i = f i := rfl

lemma powerLift_unique {X Y : CubeSet.{u}} {n : Nat} (f : Fin n → (Y ⟶ X))
    (g : Y ⟶ X.power n) (hg : ∀ i, g ≫ powerProj X n i = f i) : g = powerLift f := by
  ext m y i
  exact congrArg (fun α : Y ⟶ X => α.app m y) (hg i)

lemma power_hom_ext {X Y : CubeSet.{u}} {n : Nat} {g₁ g₂ : Y ⟶ X.power n}
    (h : ∀ i, g₁ ≫ powerProj X n i = g₂ ≫ powerProj X n i) : g₁ = g₂ := by
  ext m y i
  exact congrArg (fun α : Y ⟶ X => α.app m y) (h i)

/-- `k`-fold iterated path space functor on `CubeSet.{u}`: `(iterPathSpace k).obj X` sends
`m` to `X.obj (op ⟨m.dim + k⟩)`. -/
abbrev iterPathSpace (k : Nat) : CubeSet.{u} ⥤ CubeSet.{u} where
  obj X :=
    { obj := fun m => X.obj (op (Cube.mk (m.unop.dim + k)))
      map := fun {m₁ m₂} f => X.map (op (Cube.sumHom f.unop (𝟙 (Cube.mk k))))
      map_id := fun m => by
        rw [unop_id, Cube.sumHom_id]
        exact X.map_id (op (Cube.mk (m.unop.dim + k)))
      map_comp := fun {m₁ m₂ m₃} f g => by
        rw [unop_comp, Cube.sumHom_comp_left]
        exact X.map_comp _ _ }
  map {X Y} α :=
    { app := fun m => α.app (op (Cube.mk (m.unop.dim + k)))
      naturality := fun _ _ f => α.naturality _ }

/-- Path space functor `pathSpace := iterPathSpace 1` on `CubeSet.{u}`. -/
abbrev pathSpace : CubeSet.{u} ⥤ CubeSet.{u} := iterPathSpace 1

private lemma castAdd_one_eq_succAbove_last (m : Nat) (i : Fin m) :
    Fin.castAdd 1 i = (Fin.last m).succAbove i := by
  ext; simp only [Cube.val_succAbove, Fin.val_last, Fin.val_castAdd]; split_ifs <;> omega

private lemma face_last_comm {m₁ m₂ : Cube} (f : m₁ ⟶ m₂) (ε : Bool) :
    f ≫ Cube.face m₂.dim (Fin.last m₂.dim) ε =
      Cube.face m₁.dim (Fin.last m₁.dim) ε ≫ Cube.sumHom f (𝟙 (Cube.mk 1)) := by
  ext x; have hxlt : x.val < m₂.dim + 1 := x.isLt
  by_cases hx : x = Fin.last m₂.dim
  · subst hx
    have hlast : Fin.last m₂.dim = Fin.natAdd m₂.dim 0 := by ext; simp
    have hlast₁ : Fin.natAdd m₁.dim 0 = Fin.last m₁.dim := by ext; simp
    rw [hlast, Cube.comp_toFun, Cube.face_toFun_self, Sum.elim_inr, Cube.comp_toFun,
      Cube.sumHom_toFun_natAdd, Cube.id_toFun, Sum.map_inl]
    exact ((congrArg (Cube.face m₁.dim (Fin.last m₁.dim) ε).toFun hlast₁).trans
      (Cube.face_toFun_self m₁.dim (Fin.last m₁.dim) ε)).symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [Cube.comp_toFun, Cube.face_toFun_succAbove, Sum.elim_inl]
    rw [← castAdd_one_eq_succAbove_last m₂.dim k, Cube.sumHom_toFun_castAdd]
    cases hf : f.toFun k with
    | inr δ => rfl
    | inl i =>
      change Sum.inl i = Sum.elim (Cube.face m₁.dim (Fin.last m₁.dim) ε).toFun Sum.inr
        (Sum.inl (Fin.castAdd 1 i))
      rw [castAdd_one_eq_succAbove_last m₁.dim i]
      simp only [Cube.face_toFun_succAbove, Sum.elim_inl]

private lemma degen_last_comm {m₁ m₂ : Cube} (f : m₁ ⟶ m₂) :
    Cube.sumHom f (𝟙 (Cube.mk 1)) ≫ Cube.degen m₂.dim (Fin.last m₂.dim) =
      Cube.degen m₁.dim (Fin.last m₁.dim) ≫ f := by
  ext k
  simp only [Cube.comp_toFun, Cube.degen_toFun, Sum.elim_inl]
  rw [← castAdd_one_eq_succAbove_last m₂.dim k, Cube.sumHom_toFun_castAdd]
  cases hf : f.toFun k with
  | inr δ => rfl
  | inl i =>
    change Sum.inl (Fin.castAdd 1 i) =
      Sum.elim (Cube.degen m₁.dim (Fin.last m₁.dim)).toFun Sum.inr (Sum.inl i)
    rw [castAdd_one_eq_succAbove_last m₁.dim i]
    simp only [Cube.degen_toFun, Sum.elim_inl]

/-- Initial endpoint evaluation `d₀ : pathSpace.obj X ⟶ X` (evaluating the path coordinate
at `false`). -/
def d₀ (X : CubeSet.{u}) : pathSpace.obj X ⟶ X where
  app m := X.map (Cube.face m.unop.dim (Fin.last m.unop.dim) false).op
  naturality m₁ m₂ f := by
    rw [← X.map_comp, ← X.map_comp]
    change X.map (Cube.face m₂.unop.dim (Fin.last m₂.unop.dim) false ≫
        Cube.sumHom f.unop (𝟙 (Cube.mk 1))).op =
      X.map (f.unop ≫ Cube.face m₁.unop.dim (Fin.last m₁.unop.dim) false).op
    rw [face_last_comm f.unop false]

/-- Terminal endpoint evaluation `d₁ : pathSpace.obj X ⟶ X` (evaluating the path coordinate
at `true`). -/
def d₁ (X : CubeSet.{u}) : pathSpace.obj X ⟶ X where
  app m := X.map (Cube.face m.unop.dim (Fin.last m.unop.dim) true).op
  naturality m₁ m₂ f := by
    rw [← X.map_comp, ← X.map_comp]
    change X.map (Cube.face m₂.unop.dim (Fin.last m₂.unop.dim) true ≫
        Cube.sumHom f.unop (𝟙 (Cube.mk 1))).op =
      X.map (f.unop ≫ Cube.face m₁.unop.dim (Fin.last m₁.unop.dim) true).op
    rw [face_last_comm f.unop true]

/-- Constant path inclusion `reflMap : X ⟶ pathSpace.obj X`. -/
def reflMap (X : CubeSet.{u}) : X ⟶ pathSpace.obj X where
  app m := X.map (Cube.degen m.unop.dim (Fin.last m.unop.dim)).op
  naturality m₁ m₂ f := by
    rw [← X.map_comp, ← X.map_comp]
    change X.map (Cube.degen m₂.unop.dim (Fin.last m₂.unop.dim) ≫ f.unop).op =
      X.map (Cube.sumHom f.unop (𝟙 (Cube.mk 1)) ≫
        Cube.degen m₁.unop.dim (Fin.last m₁.unop.dim)).op
    rw [degen_last_comm f.unop]

@[simp]
lemma reflMap_d₀ (X : CubeSet.{u}) : reflMap X ≫ d₀ X = 𝟙 X := by
  refine NatTrans.ext (funext fun m => ?_)
  change X.map _ ≫ X.map _ = 𝟙 _
  rw [← X.map_comp, ← op_comp, Cube.face_comp_degen_self]
  exact X.map_id (op (Cube.mk m.unop.dim))

@[simp]
lemma reflMap_d₁ (X : CubeSet.{u}) : reflMap X ≫ d₁ X = 𝟙 X := by
  refine NatTrans.ext (funext fun m => ?_)
  change X.map _ ≫ X.map _ = 𝟙 _
  rw [← X.map_comp, ← op_comp, Cube.face_comp_degen_self]
  exact X.map_id (op (Cube.mk m.unop.dim))

lemma d₀_naturality {X Y : CubeSet.{u}} (α : X ⟶ Y) :
    pathSpace.map α ≫ d₀ Y = d₀ X ≫ α :=
  NatTrans.ext (funext fun m =>
    (α.naturality (Cube.face m.unop.dim (Fin.last m.unop.dim) false).op).symm)

lemma d₁_naturality {X Y : CubeSet.{u}} (α : X ⟶ Y) :
    pathSpace.map α ≫ d₁ Y = d₁ X ≫ α :=
  NatTrans.ext (funext fun m =>
    (α.naturality (Cube.face m.unop.dim (Fin.last m.unop.dim) true).op).symm)

lemma reflMap_naturality {X Y : CubeSet.{u}} (α : X ⟶ Y) :
    α ≫ reflMap Y = reflMap X ≫ pathSpace.map α :=
  NatTrans.ext (funext fun m =>
    (α.naturality (Cube.degen m.unop.dim (Fin.last m.unop.dim)).op).symm)

/-- A `1`-cube path from `x` to `y` in a cubical set `X`. -/
@[ext]
structure Path (X : CubeSet.{u}) (x y : X.obj (op (Cube.mk 0))) : Type u where
  /-- Underlying `1`-cube in `X`. -/
  val : X.obj (op (Cube.mk 1))
  /-- Initial endpoint condition at `false`. -/
  src : X.map (op (Cube.face 0 0 false)) val = x
  /-- Terminal endpoint condition at `true`. -/
  tgt : X.map (op (Cube.face 0 0 true)) val = y

/-- A cubical homotopy from `f : X ⟶ Y` to `g : X ⟶ Y`, represented as a morphism into
`pathSpace.obj Y` restricting to `f` and `g` on the two endpoints. -/
@[ext]
structure Homotopy {X Y : CubeSet.{u}} (f g : X ⟶ Y) : Type u where
  /-- Underlying morphism into `pathSpace.obj Y`. -/
  hom : X ⟶ pathSpace.obj Y
  /-- Restriction along `d₀ Y` equals `f`. -/
  hom_d₀ : hom ≫ d₀ Y = f
  /-- Restriction along `d₁ Y` equals `g`. -/
  hom_d₁ : hom ≫ d₁ Y = g

/-- A morphism `f : X ⟶ Y` in `CubeSet.{u}` is a *homotopy equivalence* if it admits a
two-sided homotopy inverse. -/
def IsHomotopyEquiv {X Y : CubeSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y))

/-! ### 2. Boundaries, Open Boxes, Kan Cubical Sets, and Homotopy Sets -/

/-- Elementary face map transported along a dimension equality `hn : n = m + 1`. -/
def faceCast {n m : Nat} (hn : n = m + 1) (k : Fin (m + 1)) (ε : Bool) :
    Cube.mk m ⟶ Cube.mk n :=
  Cube.face m k ε ≫ eqToHom (congrArg Cube.mk hn.symm)

@[simp]
lemma faceCast_rfl {m : Nat} (k : Fin (m + 1)) (ε : Bool) :
    faceCast rfl k ε = Cube.face m k ε := by
  simp [faceCast]

/-- The boundary `∂□^(n + 1) → X` of an `(n + 1)`-cube in `X`, consisting of `2 * (n + 1)`
compatible `n`-dimensional faces. -/
@[ext]
structure Boundary (n : Nat) (X : CubeSet.{u}) : Type u where
  /-- The `(n + 1)` pairs of opposite `n`-dimensional faces. -/
  face : Fin (n + 1) → Bool → X.obj (op (Cube.mk n))
  /-- Compatibility of adjacent faces along shared `(n - 1)`-dimensional subfaces. -/
  compat : ∀ {m : Nat} (hn : n = m + 1) (k₁ k₂ : Fin (m + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool),
    X.map (op (faceCast hn k₁ ε₁)) (face ⟨k₂.val + 1, by omega⟩ ε₂) =
      X.map (op (faceCast hn k₂ ε₂)) (face ⟨k₁.val, by omega⟩ ε₁)

/-- An open `(n + 1)`-box `⊓^(n + 1)_{i₀, ε₀} → X` missing the single face `(i₀, ε₀)`. -/
@[ext]
structure OpenBox (n : Nat) (i₀ : Fin (n + 1)) (ε₀ : Bool) (X : CubeSet.{u}) : Type u where
  /-- All `n`-dimensional faces except `(i₀, ε₀)`. -/
  face : ∀ (i : Fin (n + 1)) (ε : Bool), (i, ε) ≠ (i₀, ε₀) → X.obj (op (Cube.mk n))
  /-- Compatibility of adjacent faces along shared `(n - 1)`-dimensional subfaces. -/
  compat : ∀ {m : Nat} (hn : n = m + 1) (k₁ k₂ : Fin (m + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
    (h₁ : (⟨k₁.val, by omega⟩, ε₁) ≠ (i₀, ε₀))
    (h₂ : (⟨k₂.val + 1, by omega⟩, ε₂) ≠ (i₀, ε₀)),
    X.map (op (faceCast hn k₁ ε₁)) (face ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
      X.map (op (faceCast hn k₂ ε₂)) (face ⟨k₁.val, by omega⟩ ε₁ h₁)

/-- A cubical set `X` is a **Kan cubical set** (`IsKan X`) if every open box in `X` admits a
filler cube. -/
class IsKan (X : CubeSet.{u}) : Prop where
  /-- Existence of a filler for every open box `OpenBox n i₀ ε₀ X`. -/
  fill : ∀ {n : Nat} {i₀ : Fin (n + 1)} {ε₀ : Bool} (B : OpenBox n i₀ ε₀ X),
    ∃ c : X.obj (op (Cube.mk (n + 1))), ∀ i ε (h : (i, ε) ≠ (i₀, ε₀)),
      X.map (op (Cube.face n i ε)) c = B.face i ε h

/-- A cubical set `X` is a **Kan homotopy set** (`IsHSet X`, `0`-truncated) if every boundary of
dimension `n + 2 ≥ 2` admits a filler cube. -/
class IsHSet (X : CubeSet.{u}) : Prop where
  /-- Existence of a filler for every `(n + 2)`-boundary `Boundary (n + 1) X`. -/
  fillBoundary : ∀ {n : Nat} (B : Boundary (n + 1) X),
    ∃ c : X.obj (op (Cube.mk (n + 2))), ∀ i ε,
      X.map (op (Cube.face (n + 1) i ε)) c = B.face i ε

/-- Transfer `IsKan` along an isomorphism `X ≅ Y` in `CubeSet.{u}`. -/
lemma IsKan.of_iso {X Y : CubeSet.{u}} (e : X ≅ Y) [IsKan X] : IsKan Y where
  fill {n i₀ ε₀} B := by
    let BX : OpenBox n i₀ ε₀ X :=
      { face := fun i ε h => e.inv.app (op (Cube.mk n)) (B.face i ε h)
        compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
          subst hn
          have hcomp := B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂
          simp only [faceCast_rfl] at hcomp
          have h₁' := ConcreteCategory.congr_hom (e.inv.naturality (op (Cube.face m k₁ ε₁))).symm
            (B.face ⟨k₂.val + 1, by omega⟩ ε₂ h₂)
          have h₂' := ConcreteCategory.congr_hom (e.inv.naturality (op (Cube.face m k₂ ε₂)))
            (B.face ⟨k₁.val, by omega⟩ ε₁ h₁)
          exact h₁'.trans ((congrArg (e.inv.app (op (Cube.mk m))) hcomp).trans h₂') }
    obtain ⟨c, hc⟩ := IsKan.fill BX
    refine ⟨e.hom.app (op (Cube.mk (n + 1))) c, fun i ε h => ?_⟩
    exact (ConcreteCategory.congr_hom (e.hom.naturality (op (Cube.face n i ε))) c).symm.trans
      ((congrArg (e.hom.app (op (Cube.mk n))) (hc i ε h)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op (Cube.mk n))) _))

/-- Transfer `IsHSet` along an isomorphism `X ≅ Y` in `CubeSet.{u}`. -/
lemma IsHSet.of_iso {X Y : CubeSet.{u}} (e : X ≅ Y) [IsHSet X] : IsHSet Y where
  fillBoundary {n} B := by
    let BX : Boundary (n + 1) X :=
      { face := fun i ε => e.inv.app (op (Cube.mk (n + 1))) (B.face i ε)
        compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ => by
          have hm : n = m := Nat.succ.inj hn; subst m
          have hcomp := B.compat rfl k₁ k₂ hk ε₁ ε₂
          simp only [faceCast_rfl] at hcomp
          have h₁' := ConcreteCategory.congr_hom (e.inv.naturality (op (Cube.face n k₁ ε₁))).symm
            (B.face ⟨k₂.val + 1, by omega⟩ ε₂)
          have h₂' := ConcreteCategory.congr_hom (e.inv.naturality (op (Cube.face n k₂ ε₂)))
            (B.face ⟨k₁.val, by omega⟩ ε₁)
          exact h₁'.trans ((congrArg (e.inv.app (op (Cube.mk n))) hcomp).trans h₂') }
    obtain ⟨c, hc⟩ := IsHSet.fillBoundary BX
    refine ⟨e.hom.app (op (Cube.mk (n + 2))) c, fun i ε => ?_⟩
    exact (ConcreteCategory.congr_hom (e.hom.naturality (op (Cube.face (n + 1) i ε))) c).symm.trans
      ((congrArg (e.hom.app (op (Cube.mk (n + 1)))) (hc i ε)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op (Cube.mk (n + 1)))) _))

private lemma const_faces_eq {E : Type u} {m : Nat} (P : Fin (m + 2) → Bool → Prop)
    (face : ∀ (i : Fin (m + 2)) (ε : Bool), P i ε → E)
    (hcompat : ∀ (k₁ k₂ : Fin (m + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
      (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂),
      face ⟨k₂.val + 1, by omega⟩ ε₂ h₂ = face ⟨k₁.val, by omega⟩ ε₁ h₁)
    {a b : Fin (m + 2)} {ε₁ ε₂ : Bool} (ha : P a ε₁) (hb : P b ε₂)
    (h1 : ∃ η, P ⟨0, by omega⟩ η) (h2 : ∃ η, P ⟨1, by omega⟩ η) :
    face a ε₁ ha = face b ε₂ hb := by
  have fcongr : ∀ {x y : Fin (m + 2)} {ε : Bool} (hxy : x = y) (hx : P x ε),
      face x ε hx = face y ε (hxy ▸ hx) := by intro x y ε hxy hx; subst hxy; rfl
  have h0 : ∀ {i : Fin (m + 2)} {ε : Bool} (hi : P i ε)
      {η : Bool} (hη : P ⟨0, by omega⟩ η), face i ε hi = face ⟨0, by omega⟩ η hη := by
    intro i ε hi η hη
    by_cases hi0 : i.val = 0
    · rw [fcongr (Fin.ext hi0 : i = ⟨0, by omega⟩) hi]
      obtain ⟨ζ, hζ⟩ := h2
      exact (hcompat ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) ε ζ _ hζ).symm.trans
        (hcompat ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) η ζ hη hζ)
    · rw [fcongr (Fin.ext (by dsimp only; omega) :
        i = ⟨(⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩) hi]
      exact hcompat ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (Fin.zero_le _) η ε hη _
  obtain ⟨η, hη⟩ := h1
  exact (h0 ha hη).trans (h0 hb hη).symm

/-- Constant cubical sets `CubeSet.const.obj E` are Kan cubical sets. -/
instance instIsKanConst (E : Type u) : IsKan (const.obj E) where
  fill {n i₀ ε₀} B := by
    rcases n with _ | m
    · obtain rfl : i₀ = 0 := Fin.ext (by omega)
      have ht : ((0 : Fin 1), !ε₀) ≠ (0, ε₀) := by cases ε₀ <;> decide
      refine ⟨B.face 0 (!ε₀) ht, fun i ε h => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      have hε : ε = !ε₀ := by cases ε <;> cases ε₀ <;> simp_all
      subst hε; rfl
    · have hex : ∀ k : Fin (m + 2), ∃ η, (k, η) ≠ (i₀, ε₀) := fun k => by
        by_cases h : (k, false) = (i₀, ε₀)
        · exact ⟨true, fun h2 => Bool.false_ne_true (Prod.ext_iff.mp (h.trans h2.symm)).2⟩
        · exact ⟨false, h⟩
      obtain ⟨η, hη⟩ := hex ⟨0, by omega⟩
      exact ⟨B.face ⟨0, by omega⟩ η hη, fun i ε h =>
        const_faces_eq (fun a b => (a, b) ≠ (i₀, ε₀)) B.face
          (fun k₁ k₂ hk ε₁ ε₂ h₁ h₂ => B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂)
          hη h (hex ⟨0, by omega⟩) (hex ⟨1, by omega⟩)⟩

/-- Constant cubical sets `CubeSet.const.obj E` are Kan homotopy sets (`0`-truncated). -/
instance instIsHSetConst (E : Type u) : IsHSet (const.obj E) where
  fillBoundary {n} B := ⟨B.face ⟨0, by omega⟩ false, fun i ε =>
    const_faces_eq (fun _ _ => True) (fun a b _ => B.face a b)
      (fun k₁ k₂ hk ε₁ ε₂ _ _ => B.compat rfl k₁ k₂ hk ε₁ ε₂)
      trivial trivial ⟨false, trivial⟩ ⟨false, trivial⟩⟩

/-- Finite powers `X^r` of a Kan cubical set are Kan cubical sets. -/
instance instIsKanPower (X : CubeSet.{u}) [IsKan X] (r : Nat) : IsKan (X.power r) where
  fill {n i₀ ε₀} B := by
    choose c hc using fun a : Fin r => IsKan.fill (n := n) (i₀ := i₀) (ε₀ := ε₀)
      { face := fun i ε h => B.face i ε h a
        compat := fun hn k₁ k₂ hk ε₁ ε₂ h₁ h₂ => congrFun (B.compat hn k₁ k₂ hk ε₁ ε₂ h₁ h₂) a }
    exact ⟨c, fun i ε h => funext fun a => hc a i ε h⟩

/-- Finite powers `X^r` of a Kan homotopy set are Kan homotopy sets. -/
instance instIsHSetPower (X : CubeSet.{u}) [IsHSet X] (r : Nat) : IsHSet (X.power r) where
  fillBoundary {n} B := by
    choose c hc using fun a : Fin r => IsHSet.fillBoundary (n := n)
      { face := fun i ε => B.face i ε a
        compat := fun hn k₁ k₂ hk ε₁ ε₂ => congrFun (B.compat hn k₁ k₂ hk ε₁ ε₂) a }
    exact ⟨c, fun i ε => funext fun a => hc a i ε⟩

private lemma map_comp_op {X : CubeSet.{u}} {a b c : Cube} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) :
    X.map (op f) (X.map (op g) x) = X.map (op (f ≫ g)) x := by
  rw [← Functor.map_comp_apply]; rfl

private lemma sumHom_face_one (m : Nat) (j : Fin (m + 1)) (ε : Bool) :
    Cube.sumHom (Cube.face m j ε) (𝟙 (Cube.mk 1)) = Cube.face (m + 1) j.castSucc ε := by
  have h : j.castSucc = ⟨j.val, by omega⟩ := rfl
  rw [h]
  exact Cube.sumHom_face_id m 1 j ε

private lemma face_last_comm_face (m : Nat) (k : Fin (m + 1)) (ε η : Bool) :
    Cube.face m k ε ≫ Cube.face (m + 1) (Fin.last (m + 1)) η =
      Cube.face m (Fin.last m) η ≫ Cube.sumHom (Cube.face m k ε) (𝟙 (Cube.mk 1)) := by
  rw [sumHom_face_one]
  exact Cube.face_comp_face (Fin.le_last k) ε η

private lemma pathSpace_face_apply (X : CubeSet.{u}) (m : Nat) (j : Fin (m + 1)) (ε : Bool)
    (c : (pathSpace.obj X).obj (op (Cube.mk (m + 1)))) :
    (pathSpace.obj X).map (op (Cube.face m j ε)) c =
      X.map (op (Cube.face (m + 1) j.castSucc ε)) c := by
  change X.map (op (Cube.sumHom (Cube.face m j ε) (𝟙 (Cube.mk 1)))) c = _
  rw [sumHom_face_one]

private def extendFace {X : CubeSet.{u}} {n : Nat}
    (P : Fin (n + 1) → Bool → Prop)
    (Bface : ∀ (i : Fin (n + 1)) (ε : Bool), P i ε → X.obj (op (Cube.mk (n + 1))))
    (c0 c1 : X.obj (op (Cube.mk (n + 1))))
    (i : Fin (n + 2)) (ε : Bool)
    (h : ∀ hi : i.val < n + 1, P ⟨i.val, hi⟩ ε) :
    X.obj (op (Cube.mk (n + 1))) :=
  if hi : i.val = n + 1 then (if ε = true then c1 else c0)
  else Bface ⟨i.val, by omega⟩ ε (h (by omega))

private lemma extendFace_lt {X : CubeSet.{u}} {n : Nat}
    (P : Fin (n + 1) → Bool → Prop)
    (Bface : ∀ (i : Fin (n + 1)) (ε : Bool), P i ε → X.obj (op (Cube.mk (n + 1))))
    (c0 c1 : X.obj (op (Cube.mk (n + 1))))
    (i : Fin (n + 2)) (ε : Bool)
    (h : ∀ hi : i.val < n + 1, P ⟨i.val, hi⟩ ε) (hi : i.val < n + 1) :
    extendFace P Bface c0 c1 i ε h = Bface ⟨i.val, hi⟩ ε (h hi) := by
  dsimp [extendFace]
  exact dite_eq_right (fun hne => absurd hne (by omega))

private lemma unop_op_eq {a b : Cube} (g : a ⟶ b) : Quiver.Hom.unop (op g) = g := rfl

private lemma extendFace_compat {X : CubeSet.{u}} {n : Nat}
    (P : Fin (n + 1) → Bool → Prop)
    (Bface : ∀ (i : Fin (n + 1)) (ε : Bool), P i ε → X.obj (op (Cube.mk (n + 1))))
    (hcompat : ∀ (q : Nat) (hq : n = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
      ∀ (ε₁ ε₂ : Bool)
      (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂),
      X.map (op ((eqToHom (congrArg Cube.mk (by omega : n = q + 1)) ≫
          Cube.face (q + 1) k₁.castSucc ε₁) ≫
          eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = n + 1))))
          (Bface ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
        X.map (op ((eqToHom (congrArg Cube.mk (by omega : n = q + 1)) ≫
          Cube.face (q + 1) k₂.castSucc ε₂) ≫
          eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = n + 1))))
          (Bface ⟨k₁.val, by omega⟩ ε₁ h₁))
    (c0 c1 : X.obj (op (Cube.mk (n + 1))))
    (hc0 : ∀ i ε (hi : P i ε),
      X.map (op (Cube.face n i ε)) c0 = X.map (op (Cube.face n (Fin.last n) false)) (Bface i ε hi))
    (hc1 : ∀ i ε (hi : P i ε),
      X.map (op (Cube.face n i ε)) c1 = X.map (op (Cube.face n (Fin.last n) true)) (Bface i ε hi))
    {m : Nat} (hn : n + 1 = m + 1) (k₁ k₂ : Fin (m + 1)) (hk : k₁ ≤ k₂) (ε₁ ε₂ : Bool)
    (h₁ : ∀ hlt : k₁.val < n + 1, P ⟨k₁.val, hlt⟩ ε₁)
    (h₂ : ∀ hlt : k₂.val + 1 < n + 1, P ⟨k₂.val + 1, hlt⟩ ε₂) :
    X.map (op (faceCast hn k₁ ε₁))
        (extendFace P Bface c0 c1 ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
      X.map (op (faceCast hn k₂ ε₂))
        (extendFace P Bface c0 c1 ⟨k₁.val, by omega⟩ ε₁ h₁) := by
  have hm : n = m := Nat.succ.inj hn; subst m
  simp only [faceCast_rfl]
  by_cases hk2 : k₂.val = n
  · obtain rfl : k₂ = Fin.last n := Fin.ext hk2
    have hlt1 : k₁.val < n + 1 := by omega
    have e2 : extendFace P Bface c0 c1 ⟨(Fin.last n).val + 1, by omega⟩ ε₂ h₂ =
        if ε₂ = true then c1 else c0 := by
      dsimp [extendFace]; split_ifs <;> rfl
    rw [e2, extendFace_lt P Bface c0 c1 ⟨k₁.val, by omega⟩ ε₁ h₁ hlt1]
    cases ε₂
    · exact hc0 k₁ ε₁ (h₁ hlt1)
    · exact hc1 k₁ ε₁ (h₁ hlt1)
  · rcases n with _ | q
    · omega
    · have hk1 : k₁.val < q + 1 := by omega
      have hk2' : k₂.val < q + 1 := by omega
      have hlt1 : k₁.val < (q + 1) + 1 := by omega
      have hlt2 : k₂.val + 1 < (q + 1) + 1 := by omega
      rw [extendFace_lt P Bface c0 c1 ⟨k₂.val + 1, by omega⟩ ε₂ h₂ hlt2,
        extendFace_lt P Bface c0 c1 ⟨k₁.val, by omega⟩ ε₁ h₁ hlt1]
      have hc := hcompat q rfl ⟨k₁.val, hk1⟩ ⟨k₂.val, hk2'⟩ hk ε₁ ε₂ (h₁ hlt1) (h₂ hlt2)
      simpa using hc

/-- Path space `pathSpace.obj X` of a Kan cubical set is a Kan cubical set. -/
instance instIsKanPathSpace (X : CubeSet.{u}) [IsKan X] : IsKan (pathSpace.obj X) where
  fill {n i₀ ε₀} B := by
    let P : Fin (n + 1) → Bool → Prop := fun i ε => (i, ε) ≠ (i₀, ε₀)
    have hcomp : ∀ (q : Nat) (hq : n = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
        ∀ (ε₁ ε₂ : Bool)
        (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂),
        X.map (op ((eqToHom (congrArg Cube.mk (by omega : n = q + 1)) ≫
            Cube.face (q + 1) k₁.castSucc ε₁) ≫
            eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = n + 1))))
            (B.face ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
          X.map (op ((eqToHom (congrArg Cube.mk (by omega : n = q + 1)) ≫
            Cube.face (q + 1) k₂.castSucc ε₂) ≫
            eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = n + 1))))
            (B.face ⟨k₁.val, by omega⟩ ε₁ h₁) := by
      intro q hq k₁ k₂ hk ε₁ ε₂ h₁ h₂
      subst hq
      have h := B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂
      dsimp only at h
      simp only [faceCast_rfl, eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      rw [unop_op_eq, unop_op_eq, sumHom_face_one, sumHom_face_one] at h
      exact h
    let slice : Bool → OpenBox n i₀ ε₀ X := fun η =>
      { face := fun i ε h => X.map (op (Cube.face n (Fin.last n) η)) (B.face i ε h)
        compat := fun {q} hq k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
          subst hq
          simp only [faceCast_rfl]
          rw [map_comp_op, map_comp_op, face_last_comm_face, face_last_comm_face,
            ← map_comp_op, ← map_comp_op, sumHom_face_one, sumHom_face_one]
          have hc := hcomp q rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
          exact congrArg (X.map (op (Cube.face q (Fin.last q) η))) hc }
    obtain ⟨c0, hc0⟩ := IsKan.fill (slice false)
    obtain ⟨c1, hc1⟩ := IsKan.fill (slice true)
    have hlt : ∀ {i : Fin (n + 2)} {ε : Bool}, (i, ε) ≠ (i₀.castSucc, ε₀) →
        ∀ hi : i.val < n + 1, P ⟨i.val, hi⟩ ε := fun h hi heq => h (by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact Prod.ext rfl rfl)
    obtain ⟨c, hc⟩ := IsKan.fill
      { face := fun i ε h => extendFace P B.face c0 c1 i ε (hlt h)
        compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ h₁ h₂ =>
          extendFace_compat P B.face hcomp c0 c1
            (fun i ε hi => hc0 i ε hi) (fun i ε hi => hc1 i ε hi)
            hn k₁ k₂ hk ε₁ ε₂ (hlt h₁) (hlt h₂) }
    refine ⟨c, fun i ε h => ?_⟩
    rw [pathSpace_face_apply]
    have hi_ne : (i.castSucc, ε) ≠ (i₀.castSucc, ε₀) := fun h' => h (by
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h'
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) rfl)
    exact (hc i.castSucc ε hi_ne).trans
      (extendFace_lt P B.face c0 c1 i.castSucc ε (hlt hi_ne) (by simp))

/-- Path space `pathSpace.obj X` of a Kan homotopy set is a Kan homotopy set. -/
instance instIsHSetPathSpace (X : CubeSet.{u}) [IsHSet X] : IsHSet (pathSpace.obj X) where
  fillBoundary {n} B := by
    let P : Fin (n + 2) → Bool → Prop := fun _ _ => True
    let Bface : ∀ i ε, P i ε → X.obj (op (Cube.mk (n + 2))) := fun i ε _ => B.face i ε
    have hcomp : ∀ (q : Nat) (hq : n + 1 = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
        ∀ (ε₁ ε₂ : Bool)
        (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂),
        X.map (op ((eqToHom (congrArg Cube.mk (by omega : n + 1 = q + 1)) ≫
            Cube.face (q + 1) k₁.castSucc ε₁) ≫
            eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = (n + 1) + 1))))
            (Bface ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
          X.map (op ((eqToHom (congrArg Cube.mk (by omega : n + 1 = q + 1)) ≫
            Cube.face (q + 1) k₂.castSucc ε₂) ≫
            eqToHom (congrArg Cube.mk (by omega : (q + 1) + 1 = (n + 1) + 1))))
            (Bface ⟨k₁.val, by omega⟩ ε₁ h₁) := by
      intro q hq k₁ k₂ hk ε₁ ε₂ _ _
      have hq' : n = q := Nat.succ.inj hq; subst q
      have h := B.compat rfl k₁ k₂ hk ε₁ ε₂
      dsimp only at h
      simp only [faceCast_rfl, eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      rw [unop_op_eq, unop_op_eq, sumHom_face_one, sumHom_face_one] at h
      exact h
    let slice : Bool → Boundary (n + 1) X := fun η =>
      { face := fun i ε => X.map (op (Cube.face (n + 1) (Fin.last (n + 1)) η)) (B.face i ε)
        compat := fun {q} hq k₁ k₂ hk ε₁ ε₂ => by
          have hq' : n = q := Nat.succ.inj hq; subst q
          simp only [faceCast_rfl]
          rw [map_comp_op, map_comp_op, face_last_comm_face, face_last_comm_face,
            ← map_comp_op, ← map_comp_op, sumHom_face_one, sumHom_face_one]
          have hc := hcomp n rfl k₁ k₂ hk ε₁ ε₂ trivial trivial
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
          exact congrArg (X.map (op (Cube.face n (Fin.last n) η))) hc }
    obtain ⟨c0, hc0⟩ := IsHSet.fillBoundary (slice false)
    obtain ⟨c1, hc1⟩ := IsHSet.fillBoundary (slice true)
    obtain ⟨c, hc⟩ := IsHSet.fillBoundary
      { face := fun i ε => extendFace P Bface c0 c1 i ε (fun _ => trivial)
        compat := fun {m} hn k₁ k₂ hk ε₁ ε₂ =>
          extendFace_compat P Bface hcomp c0 c1
            (fun i ε _ => hc0 i ε) (fun i ε _ => hc1 i ε)
            hn k₁ k₂ hk ε₁ ε₂ (fun _ => trivial) (fun _ => trivial) }
    refine ⟨c, fun i ε => ?_⟩
    rw [pathSpace_face_apply]
    exact (hc i.castSucc ε).trans
      (extendFace_lt P Bface c0 c1 i.castSucc ε (fun _ => trivial) (by simp))

private lemma sumHom_id_zero {m₁ m₂ : Cube} (f : m₁ ⟶ m₂) :
    Cube.sumHom f (𝟙 (Cube.mk 0)) = f := by
  ext x
  have hxlt : x.val < m₂.dim + 0 := x.isLt
  have hx : x = Fin.castAdd (Cube.mk 0).dim ⟨x.val, hxlt⟩ := by ext; rfl
  conv_lhs => rw [hx]
  rw [Cube.sumHom_toFun_castAdd]
  cases f.toFun ⟨x.val, hxlt⟩ <;> rfl

private lemma sumHom_toFun_castAdd_cast {a b c d : Cube} (f : a ⟶ b) (g : c ⟶ d)
    (i : Fin b.dim) (x : Fin (Cube.add b d).dim) (hx : x.val = i.val) :
    (Cube.sumHom f g).toFun x = Sum.map (Fin.castAdd c.dim) id (f.toFun i) := by
  obtain rfl : x = Fin.castAdd d.dim i := Fin.ext (by simp [hx])
  exact Cube.sumHom_toFun_castAdd f g i

private lemma sumHom_toFun_natAdd_cast {a b c d : Cube} (f : a ⟶ b) (g : c ⟶ d)
    (j : Fin d.dim) (x : Fin (Cube.add b d).dim) (hx : x.val = b.dim + j.val) :
    (Cube.sumHom f g).toFun x = Sum.map (Fin.natAdd a.dim) id (g.toFun j) := by
  obtain rfl : x = Fin.natAdd b.dim j := Fin.ext (by simp [hx])
  exact Cube.sumHom_toFun_natAdd f g j

private lemma sumHom_id_succ_coord {m₁ m₂ : Cube} (f : m₁ ⟶ m₂) (k : Nat)
    (i : Fin (Cube.add m₂ (Cube.mk (k + 1))).dim)
    (j : Fin (Cube.add (Cube.add m₂ (Cube.mk 1)) (Cube.mk k)).dim)
    (hij : i.val = j.val) :
    ((Cube.sumHom f (𝟙 (Cube.mk (k + 1)))).toFun i).map (fun x => ⟨x.val, by simp; omega⟩) id =
      (Cube.sumHom (Cube.sumHom f (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k))).toFun j := by
  by_cases h1 : i.val < m₂.dim
  · have hj1 : j.val < m₂.dim := hij ▸ h1
    let y : Fin (Cube.add m₂ (Cube.mk 1)).dim := ⟨j.val, by simp; omega⟩
    rw [sumHom_toFun_castAdd_cast f (𝟙 (Cube.mk (k + 1))) ⟨i.val, h1⟩ i rfl,
      sumHom_toFun_castAdd_cast (Cube.sumHom f (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k))
        y j rfl,
      sumHom_toFun_castAdd_cast f (𝟙 (Cube.mk 1)) ⟨j.val, hj1⟩ y rfl]
    have hidx : (⟨i.val, h1⟩ : Fin m₂.dim) = ⟨j.val, hj1⟩ := Fin.ext hij
    rw [hidx]
    cases f.toFun ⟨j.val, hj1⟩ <;> rfl
  · have hile : m₂.dim ≤ i.val := Nat.not_lt.mp h1
    have hilt : i.val - m₂.dim < (Cube.mk (k + 1)).dim := by
      have hi := i.isLt; simp at hi; simp; omega
    rw [sumHom_toFun_natAdd_cast f (𝟙 (Cube.mk (k + 1))) ⟨i.val - m₂.dim, hilt⟩ i
        (by simp; omega), Cube.id_toFun]
    by_cases h2 : j.val < m₂.dim + 1
    · let y : Fin (Cube.add m₂ (Cube.mk 1)).dim := ⟨j.val, by simp; omega⟩
      have hj0 : j.val - m₂.dim < (Cube.mk 1).dim := by simp; omega
      rw [sumHom_toFun_castAdd_cast (Cube.sumHom f (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k))
          y j rfl,
        sumHom_toFun_natAdd_cast f (𝟙 (Cube.mk 1)) ⟨j.val - m₂.dim, hj0⟩
          y (by simp [y]; omega), Cube.id_toFun]
      simp [Fin.ext_iff]
      omega
    · have hjlt : j.val - (m₂.dim + 1) < (Cube.mk k).dim := by
        have hj := j.isLt; simp at hj; simp; omega
      rw [sumHom_toFun_natAdd_cast (Cube.sumHom f (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k))
          ⟨j.val - (m₂.dim + 1), hjlt⟩ j (by simp; omega), Cube.id_toFun]
      simp [Fin.ext_iff]
      omega

/-- Canonical isomorphism `(iterPathSpace 0).obj X ≅ X`. -/
def iterPathSpaceZeroIso (X : CubeSet.{u}) : (iterPathSpace 0).obj X ≅ X where
  hom :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => by
        change X.map (op (Cube.sumHom f.unop (𝟙 (Cube.mk 0)))) ≫ 𝟙 _ = 𝟙 _ ≫ X.map f
        simp only [Category.comp_id, Category.id_comp]; rw [← op_unop f]
        exact congrArg (X.map ∘ op) (sumHom_id_zero f.unop) }
  inv :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => by
        change X.map f ≫ 𝟙 _ = 𝟙 _ ≫ X.map (op (Cube.sumHom f.unop (𝟙 (Cube.mk 0))))
        simp only [Category.comp_id, Category.id_comp]; rw [← op_unop f]
        exact (congrArg (X.map ∘ op) (sumHom_id_zero f.unop)).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => rfl)

private lemma cast_map_cube (X : CubeSet.{u}) (c₁ c₂ d₁ d₂ : Cube)
    (hc : c₁.dim = c₂.dim) (hd : d₁.dim = d₂.dim)
    (φ₁ : d₁ ⟶ c₁) (φ₂ : d₂ ⟶ c₂)
    (hφ : ∀ (i : Fin c₁.dim),
      (φ₁.toFun i).map (fun x => ⟨x.val, by omega⟩) id = φ₂.toFun ⟨i.val, by omega⟩)
    (x : X.obj (op c₁)) :
    cast (congrArg (fun n => X.obj (op (Cube.mk n))) hd) (X.map (op φ₁) x) =
      X.map (op φ₂) (cast (congrArg (fun n => X.obj (op (Cube.mk n))) hc) x) := by
  rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩; dsimp only at hc; subst hc
  rcases d₁ with ⟨d₁⟩; rcases d₂ with ⟨d₂⟩; dsimp only at hd; subst hd
  have hφeq : φ₁ = φ₂ := by
    ext i
    have h := hφ i
    cases h1 : φ₁.toFun i with
    | inl k => simp only [h1, Sum.map_inl] at h; exact h
    | inr ε => simp only [h1, Sum.map_inr, id_eq] at h; exact h
  subst hφeq
  rfl

private lemma sum_map_inv_eq {α β γ : Type*} (f : α → β) (g : β → α)
    (hfg : ∀ a, g (f a) = a) {x : β ⊕ γ} {y : α ⊕ γ}
    (h : Sum.map f id y = x) : Sum.map g id x = y := by
  subst h
  cases y with
  | inl a => simp [hfg a]
  | inr c => rfl

private lemma cast_cube_inv (X : CubeSet.{u}) {a b : Nat} (h1 : a = b) (h2 : b = a)
    (x : X.obj (op (Cube.mk a))) :
    cast (congrArg (fun d => X.obj (op (Cube.mk d))) h2)
      (cast (congrArg (fun d => X.obj (op (Cube.mk d))) h1) x) = x := by
  subst h1; rfl

/-- Canonical isomorphism between `(iterPathSpace (k + 1)).obj X` and
`pathSpace.obj ((iterPathSpace k).obj X)`. -/
def iterPathSpaceSuccIso (k : Nat) (X : CubeSet.{u}) :
    (iterPathSpace (k + 1)).obj X ≅ pathSpace.obj ((iterPathSpace k).obj X) where
  hom :=
    { app := fun m => TypeCat.ofHom fun x =>
        (cast (congrArg (fun d => X.obj (op (Cube.mk d)))
          (show m.unop.dim + (k + 1) = (m.unop.dim + 1) + k by omega)) x :
          X.obj (op (Cube.mk ((m.unop.dim + 1) + k))))
      naturality := fun m₁ m₂ f => by
        ext x
        refine cast_map_cube X
          (Cube.add m₁.unop (Cube.mk (k + 1)))
          (Cube.add (Cube.add m₁.unop (Cube.mk 1)) (Cube.mk k))
          (Cube.add m₂.unop (Cube.mk (k + 1)))
          (Cube.add (Cube.add m₂.unop (Cube.mk 1)) (Cube.mk k))
          (by simp; omega) (by simp; omega)
          (Cube.sumHom f.unop (𝟙 (Cube.mk (k + 1))))
          (Cube.sumHom (Cube.sumHom f.unop (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k)))
          (fun i => ?_) x
        exact sumHom_id_succ_coord f.unop k i ⟨i.val, by simp; omega⟩ rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun x =>
        (cast (congrArg (fun d => X.obj (op (Cube.mk d)))
          (show (m.unop.dim + 1) + k = m.unop.dim + (k + 1) by omega)) x :
          X.obj (op (Cube.mk (m.unop.dim + (k + 1)))))
      naturality := fun m₁ m₂ f => by
        ext x
        refine cast_map_cube X
          (Cube.add (Cube.add m₁.unop (Cube.mk 1)) (Cube.mk k))
          (Cube.add m₁.unop (Cube.mk (k + 1)))
          (Cube.add (Cube.add m₂.unop (Cube.mk 1)) (Cube.mk k))
          (Cube.add m₂.unop (Cube.mk (k + 1)))
          (by simp; omega) (by simp; omega)
          (Cube.sumHom (Cube.sumHom f.unop (𝟙 (Cube.mk 1))) (𝟙 (Cube.mk k)))
          (Cube.sumHom f.unop (𝟙 (Cube.mk (k + 1))))
          (fun i => ?_) x
        exact sum_map_inv_eq _ _ (fun _ => Fin.ext rfl)
          (sumHom_id_succ_coord f.unop k ⟨i.val, by simp at *; omega⟩ i rfl) }
  hom_inv_id := by
    ext m x
    rw [NatTrans.comp_app, NatTrans.id_app]
    exact cast_cube_inv X (by omega) (by omega) x
  inv_hom_id := by
    ext m x
    rw [NatTrans.comp_app, NatTrans.id_app]
    exact cast_cube_inv X (by rw [Opposite.unop_op]; dsimp only; omega)
      (by rw [Opposite.unop_op]; dsimp only; omega) x

/-- Iterated path spaces `(iterPathSpace k).obj X` of a Kan cubical set are Kan cubical sets. -/
instance instIsKanIterPathSpace (k : Nat) (X : CubeSet.{u}) [IsKan X] :
    IsKan ((iterPathSpace k).obj X) := by
  induction k with
  | zero => exact IsKan.of_iso (iterPathSpaceZeroIso X).symm
  | succ k ih => exact IsKan.of_iso (iterPathSpaceSuccIso k X).symm

/-- Iterated path spaces `(iterPathSpace k).obj X` of a Kan homotopy set are Kan homotopy sets. -/
instance instIsHSetIterPathSpace (k : Nat) (X : CubeSet.{u}) [IsHSet X] :
    IsHSet ((iterPathSpace k).obj X) := by
  induction k with
  | zero => exact IsHSet.of_iso (iterPathSpaceZeroIso X).symm
  | succ k ih => exact IsHSet.of_iso (iterPathSpaceSuccIso k X).symm

/-! ### 3. Fundamental Groupoid Combinators on Paths -/

private lemma face_degen_zero (X : CubeSet.{u}) (ε : Bool) (x : X.obj (op (Cube.mk 0))) :
    X.map (op (Cube.face 0 0 ε)) (X.map (op (Cube.degen 0 0)) x) = x := by
  rw [map_comp_op, Cube.face_comp_degen_self]
  exact ConcreteCategory.congr_hom (X.map_id (op (Cube.mk 0))) x

/-- Constant path at a `0`-cube `x`. -/
def Path.refl (X : CubeSet.{u}) (x : X.obj (op (Cube.mk 0))) : Path X x x where
  val := X.map (op (Cube.degen 0 0)) x
  src := by
    rw [map_comp_op, Cube.face_comp_degen_self]
    exact ConcreteCategory.congr_hom (X.map_id (op (Cube.mk 0))) x
  tgt := by
    rw [map_comp_op, Cube.face_comp_degen_self]
    exact ConcreteCategory.congr_hom (X.map_id (op (Cube.mk 0))) x

/-- Inverse path `p⁻¹` in a Kan cubical set `X`, obtained by filling an open `2`-box. -/
noncomputable def Path.symm {X : CubeSet.{u}} [IsKan X] {x y : X.obj (op (Cube.mk 0))}
    (p : Path X x y) : Path X y x :=
  let B : OpenBox 1 (0 : Fin 1).castSucc false X :=
    { face := fun i ε _ =>
        if i.val == 1 then (if ε then p.val else X.map (op (Cube.degen 0 0)) y)
        else X.map (op (Cube.degen 0 0)) y
      compat := fun {m} hn k₁ k₂ _ ε₁ ε₂ h₁ h₂ => by
        obtain rfl : m = 0 := (Nat.succ.inj hn).symm
        obtain rfl : hn = rfl := Subsingleton.elim _ _
        obtain rfl : k₁ = 0 := Fin.ext (by omega)
        obtain rfl : k₂ = 0 := Fin.ext (by omega)
        simp only [faceCast_rfl, Fin.val_zero, Nat.zero_add, beq_iff_eq, Nat.zero_ne_one,
          ↓reduceIte]
        cases ε₁
        · exact absurd rfl h₁
        · cases ε₂
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [face_degen_zero, face_degen_zero]
          · simp only [↓reduceIte]
            rw [face_degen_zero, p.tgt] }
  let c := (IsKan.fill B).choose
  let hc := (IsKan.fill B).choose_spec
  { val := X.map (op (Cube.face (0 + 1) (Fin.castSucc 0) false)) c
    src := by
      have hcomp := Cube.face_comp_face (n := 0) (i := 0) (j := 0) (le_refl 0) false false
      have h1 : X.map (op (Cube.face (0 + 1) (Fin.succ 0) false)) c =
          X.map (op (Cube.degen 0 0)) y := hc (Fin.last 1) false (by simp)
      change X.map (op (Cube.face 0 0 false))
        (X.map (op (Cube.face (0 + 1) (Fin.castSucc 0) false)) c) = y
      rw [map_comp_op, ← hcomp, ← map_comp_op, h1, face_degen_zero]
    tgt := by
      have hcomp := Cube.face_comp_face (n := 0) (i := 0) (j := 0) (le_refl 0) false true
      have h1 : X.map (op (Cube.face (0 + 1) (Fin.succ 0) true)) c = p.val :=
        hc (Fin.last 1) true (by simp)
      change X.map (op (Cube.face 0 0 true))
        (X.map (op (Cube.face (0 + 1) (Fin.castSucc 0) false)) c) = x
      rw [map_comp_op, ← hcomp, ← map_comp_op, h1]
      exact p.src }

/-- Concatenation `p ∙ q` of paths in a Kan cubical set `X`, obtained by filling an open `2`-box. -/
noncomputable def Path.trans {X : CubeSet.{u}} [IsKan X] {x y z : X.obj (op (Cube.mk 0))}
    (p : Path X x y) (q : Path X y z) : Path X x z :=
  let B : OpenBox 1 (Fin.last 1) true X :=
    { face := fun i ε _ =>
        if i.val == 0 then (if ε then q.val else X.map (op (Cube.degen 0 0)) x)
        else p.val
      compat := fun {m} hn k₁ k₂ _ ε₁ ε₂ h₁ h₂ => by
        obtain rfl : m = 0 := (Nat.succ.inj hn).symm
        obtain rfl : hn = rfl := Subsingleton.elim _ _
        obtain rfl : k₁ = 0 := Fin.ext (by omega)
        obtain rfl : k₂ = 0 := Fin.ext (by omega)
        simp only [faceCast_rfl, Fin.val_zero, Nat.zero_add, beq_iff_eq, Nat.one_ne_zero,
          ↓reduceIte]
        cases ε₂
        · cases ε₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [p.src, face_degen_zero]
          · simp only [↓reduceIte]
            exact p.tgt.trans q.src.symm
        · exact absurd rfl h₂ }
  let c := (IsKan.fill B).choose
  let hc := (IsKan.fill B).choose_spec
  { val := X.map (op (Cube.face (0 + 1) (Fin.succ 0) true)) c
    src := by
      have hcomp := Cube.face_comp_face (n := 0) (i := 0) (j := 0) (le_refl 0) false true
      have h1 : X.map (op (Cube.face (0 + 1) (Fin.castSucc 0) false)) c =
          X.map (op (Cube.degen 0 0)) x := hc (0 : Fin 1).castSucc false (by simp)
      change X.map (op (Cube.face 0 0 false))
        (X.map (op (Cube.face (0 + 1) (Fin.succ 0) true)) c) = x
      rw [map_comp_op, hcomp, ← map_comp_op, h1, face_degen_zero]
    tgt := by
      have hcomp := Cube.face_comp_face (n := 0) (i := 0) (j := 0) (le_refl 0) true true
      have h1 : X.map (op (Cube.face (0 + 1) (Fin.castSucc 0) true)) c = q.val :=
        hc (0 : Fin 1).castSucc true (by simp)
      change X.map (op (Cube.face 0 0 true))
        (X.map (op (Cube.face (0 + 1) (Fin.succ 0) true)) c) = z
      rw [map_comp_op, hcomp, ← map_comp_op, h1]
      exact q.tgt }

/-- Functorial action of a cubical morphism `f : X ⟶ Y` on paths. -/
def Path.map {X Y : CubeSet.{u}} (f : X ⟶ Y) {x y : X.obj (op (Cube.mk 0))}
    (p : Path X x y) : Path Y (f.app (op (Cube.mk 0)) x) (f.app (op (Cube.mk 0)) y) where
  val := f.app (op (Cube.mk 1)) p.val
  src := (ConcreteCategory.congr_hom (f.naturality (op (Cube.face 0 0 false))) p.val).symm.trans
    (congrArg (f.app (op (Cube.mk 0))) p.src)
  tgt := (ConcreteCategory.congr_hom (f.naturality (op (Cube.face 0 0 true))) p.val).symm.trans
    (congrArg (f.app (op (Cube.mk 0))) p.tgt)

/-- Constant homotopy from `f` to `f`. -/
def Homotopy.refl {X Y : CubeSet.{u}} (f : X ⟶ Y) : Homotopy f f where
  hom := f ≫ reflMap Y
  hom_d₀ := by rw [Category.assoc, reflMap_d₀, Category.comp_id]
  hom_d₁ := by rw [Category.assoc, reflMap_d₁, Category.comp_id]

/-- Homotopy induced by an equality of morphisms `f = g`. -/
def Homotopy.ofEq {X Y : CubeSet.{u}} {f g : X ⟶ Y} (h : f = g) : Homotopy f g :=
  h ▸ Homotopy.refl f

/-- Left-whiskering a homotopy `H : Homotopy f g` by a morphism `h : W ⟶ X`. -/
def Homotopy.whiskerLeft {W X Y : CubeSet.{u}} (h : W ⟶ X) {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (h ≫ f) (h ≫ g) where
  hom := h ≫ H.hom
  hom_d₀ := by rw [Category.assoc, H.hom_d₀]
  hom_d₁ := by rw [Category.assoc, H.hom_d₁]

/-- Right-whiskering a homotopy `H : Homotopy f g` by a morphism `k : Y ⟶ Z`. -/
def Homotopy.whiskerRight {X Y Z : CubeSet.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (k : Y ⟶ Z) : Homotopy (f ≫ k) (g ≫ k) where
  hom := H.hom ≫ pathSpace.map k
  hom_d₀ := by rw [Category.assoc, d₀_naturality, ← Category.assoc, H.hom_d₀]
  hom_d₁ := by rw [Category.assoc, d₁_naturality, ← Category.assoc, H.hom_d₁]

/-! ### 4. Setoid Nerves -/

/-- Action of a cube morphism `φ : m ⟶ n` on Boolean cube vertices
`(Fin m.dim → Bool) → (Fin n.dim → Bool)`. -/
def vertexMap {m n : Cube} (φ : m ⟶ n) (u : Fin m.dim → Bool) : Fin n.dim → Bool :=
  fun j => Sum.elim u id (φ.toFun j)

private lemma vertexMap_comp {l m n : Cube} (f : l ⟶ m) (g : m ⟶ n) (u : Fin l.dim → Bool) :
    vertexMap (f ≫ g) u = vertexMap g (vertexMap f u) := by
  ext j; simp only [vertexMap, Cube.comp_toFun]; cases g.toFun j <;> rfl

private def dropCoord {n : Nat} (i : Fin (n + 1)) (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun k => v (i.succAbove k)

private lemma vertexMap_face_drop {n : Nat} (i : Fin (n + 1)) (ε : Bool)
    (v : Fin (n + 1) → Bool) (hvi : v i = ε) :
    vertexMap (Cube.face n i ε) (dropCoord i v) = v := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [vertexMap, hvi]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [vertexMap, dropCoord]

private lemma dropCoord_face_cancel {n : Nat} (i : Fin (n + 1)) (ε : Bool)
    (w : Fin n → Bool) :
    dropCoord i (vertexMap (Cube.face n i ε) w) = w := by
  ext k; simp [dropCoord, vertexMap]

private lemma val_succAbove {n : Nat} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases h : k.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt i k h]
    split_ifs
    rfl
  · have hle : i ≤ k.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc i k hle]
    split_ifs
    rfl

private lemma succAbove_comm_of_le {n : Nat} {k₁ k₂ : Fin (n + 1)} (hk : k₁ ≤ k₂)
    (r : Fin n) :
    (⟨k₂.val + 1, by omega⟩ : Fin (n + 2)).succAbove (k₁.succAbove r) =
      (⟨k₁.val, by omega⟩ : Fin (n + 2)).succAbove (k₂.succAbove r) := by
  ext; simp only [val_succAbove]; split_ifs <;> omega

/-- An `n`-cube of the setoid nerve of `(E, s)`: a map `(Fin n → Bool) → E` whose vertices
all lie in the same equivalence class under `s`. -/
@[ext]
structure SetoidCell {E : Type u} (s : Setoid E) (n : Nat) : Type u where
  /-- Assignment of elements of `E` to vertices `{0, 1}^n`. -/
  toFun : (Fin n → Bool) → E
  /-- All vertices map to `s`-equivalent elements of `E`. -/
  clique : ∀ u v, s.r (toFun u) (toFun v)

/-- The setoid nerve `setoidNerve s : CubeSet.{u}` of a setoid `s : Setoid E`, whose `n`-cubes
are equivalence-clique maps `(Fin n → Bool) → E`. -/
def setoidNerve {E : Type u} (s : Setoid E) : CubeSet.{u} where
  obj m := SetoidCell s m.unop.dim
  map φ := TypeCat.ofHom fun x =>
    ⟨fun u => x.toFun (vertexMap φ.unop u), fun u v => x.clique _ _⟩
  map_id _ := rfl
  map_comp f g := by
    ext x u
    change x.toFun (vertexMap (g.unop ≫ f.unop) u) =
      x.toFun (vertexMap f.unop (vertexMap g.unop u))
    rw [vertexMap_comp]

private lemma setoid_face_agree {n : Nat} {E : Type u}
    (P : Fin (n + 2) → Bool → Prop)
    (face : ∀ (i : Fin (n + 2)) (ε : Bool), P i ε → (Fin (n + 1) → Bool) → E)
    (hcompat : ∀ (k₁ k₂ : Fin (n + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
      (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂) (w : Fin n → Bool),
      face ⟨k₂.val + 1, by omega⟩ ε₂ h₂ (vertexMap (Cube.face n k₁ ε₁) w) =
        face ⟨k₁.val, by omega⟩ ε₁ h₁ (vertexMap (Cube.face n k₂ ε₂) w))
    {a b : Fin (n + 2)} (hab : a < b) (v : Fin (n + 2) → Bool)
    (ha : P a (v a)) (hb : P b (v b)) :
    face b (v b) hb (dropCoord b v) = face a (v a) ha (dropCoord a v) := by
  let k₁ : Fin (n + 1) := ⟨a.val, by omega⟩
  let k₂ : Fin (n + 1) := ⟨b.val - 1, by omega⟩
  have hk : k₁ ≤ k₂ := by simp [k₁, k₂]; omega
  have ha' : (⟨k₁.val, by omega⟩ : Fin (n + 2)) = a := Fin.ext rfl
  have hb' : (⟨k₂.val + 1, by omega⟩ : Fin (n + 2)) = b := Fin.ext (by simp [k₂]; omega)
  let w : Fin n → Bool := dropCoord k₁ (dropCoord b v)
  have h1 : vertexMap (Cube.face n k₁ (v a)) w = dropCoord b v := by
    apply vertexMap_face_drop
    dsimp only [dropCoord, k₁]
    rw [Fin.succAbove_of_castSucc_lt b ⟨a.val, by omega⟩ hab]
    rfl
  have h2 : vertexMap (Cube.face n k₂ (v b)) w = dropCoord a v := by
    ext m
    by_cases hm : m = k₂
    · subst hm
      simp only [vertexMap, Cube.face_toFun_self, Sum.elim_inr, id_eq, dropCoord]
      have hle : a ≤ (⟨b.val - 1, by omega⟩ : Fin (n + 1)).castSucc := by
        simp [Fin.le_iff_val_le_val]; omega
      rw [Fin.succAbove_of_le_castSucc a ⟨b.val - 1, by omega⟩ hle]
      exact congrArg v (Fin.ext (by simp; omega))
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
      simp only [vertexMap, Cube.face_toFun_succAbove, Sum.elim_inl, w, dropCoord]
      have hcomm := succAbove_comm_of_le hk r
      rw [ha', hb'] at hcomm
      exact congrArg v hcomm
  have fsubst : ∀ {x y : Fin (n + 2)} (hxy : x = y) (hy : P y (v y)) (u₁ u₂ : Fin (n + 1) → Bool)
      (hu : u₁ = u₂), ∃ hx : P x (v y), face x (v y) hx u₁ = face y (v y) hy u₂ := by
    rintro x y rfl hy u₁ u₂ rfl; exact ⟨hy, rfl⟩
  obtain ⟨ha1, eqa⟩ := fsubst ha' ha (vertexMap (Cube.face n k₂ (v b)) w) (dropCoord a v) h2
  obtain ⟨hb1, eqb⟩ := fsubst hb' hb (vertexMap (Cube.face n k₁ (v a)) w) (dropCoord b v) h1
  exact eqb.symm.trans ((hcompat k₁ k₂ hk (v a) (v b) ha1 hb1 w).trans eqa)

private lemma setoid_face_agree_ne {n : Nat} {E : Type u}
    (P : Fin (n + 2) → Bool → Prop)
    (face : ∀ (i : Fin (n + 2)) (ε : Bool), P i ε → (Fin (n + 1) → Bool) → E)
    (hcompat : ∀ (k₁ k₂ : Fin (n + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
      (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂) (w : Fin n → Bool),
      face ⟨k₂.val + 1, by omega⟩ ε₂ h₂ (vertexMap (Cube.face n k₁ ε₁) w) =
        face ⟨k₁.val, by omega⟩ ε₁ h₁ (vertexMap (Cube.face n k₂ ε₂) w))
    {a b : Fin (n + 2)} (hab : a ≠ b) (v : Fin (n + 2) → Bool)
    (ha : P a (v a)) (hb : P b (v b)) :
    face a (v a) ha (dropCoord a v) = face b (v b) hb (dropCoord b v) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact (setoid_face_agree P face hcompat hlt v ha hb).symm
  · exact setoid_face_agree P face hcompat hgt v hb ha

private lemma setoidNerve_compat_eval {E : Type u} (s : Setoid E) {n : Nat}
    {a b : SetoidCell s (n + 1)} (k₁ k₂ : Fin (n + 1)) (ε₁ ε₂ : Bool)
    (h : (setoidNerve s).map (op (Cube.face n k₁ ε₁)) a =
      (setoidNerve s).map (op (Cube.face n k₂ ε₂)) b) (w : Fin n → Bool) :
    a.toFun (vertexMap (Cube.face n k₁ ε₁) w) = b.toFun (vertexMap (Cube.face n k₂ ε₂) w) :=
  congrArg (fun z : SetoidCell s n => z.toFun w) h

private lemma setoid_fill_aux {E : Type u} (s : Setoid E) {m : Nat}
    (P : Fin (m + 2) → Bool → Prop)
    (face : ∀ (i : Fin (m + 2)) (ε : Bool), P i ε → SetoidCell s (m + 1))
    (hcompat : ∀ (k₁ k₂ : Fin (m + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
      (h₁ : P ⟨k₁.val, by omega⟩ ε₁) (h₂ : P ⟨k₂.val + 1, by omega⟩ ε₂) (w : Fin m → Bool),
      (face ⟨k₂.val + 1, by omega⟩ ε₂ h₂).toFun (vertexMap (Cube.face m k₁ ε₁) w) =
        (face ⟨k₁.val, by omega⟩ ε₁ h₁).toFun (vertexMap (Cube.face m k₂ ε₂) w))
    (j₀ i₀ : Fin (m + 2)) (hj₀ : j₀ ≠ i₀) (hj₀_ne : ∀ ε, P j₀ ε)
    (η : Bool) (hη : P i₀ η) :
    ∃ c : SetoidCell s (m + 2),
      ∀ (i : Fin (m + 2)) (ε : Bool) (h : P i ε),
        (setoidNerve s).map (op (Cube.face (m + 1) i ε)) c = face i ε h := by
  let fval : ∀ i ε, P i ε → (Fin (m + 1) → Bool) → E := fun i ε h w => (face i ε h).toFun w
  let c : (Fin (m + 2) → Bool) → E := fun v => fval j₀ (v j₀) (hj₀_ne (v j₀)) (dropCoord j₀ v)
  have hc_eqv : ∀ u v, s.r (c u) (c v) := by
    intro u v
    let br : Bool → Fin (m + 2) → Bool := fun x k => if k = i₀ then η else x
    have hbr_i : ∀ x, br x i₀ = η := fun x => by
      dsimp [br]; split_ifs with h
      · rfl
      · exact absurd rfl h
    have hbr_j : ∀ x, br x j₀ = x := fun x => by
      dsimp [br]; split_ifs with h
      · exact absurd h hj₀
      · rfl
    have bridge_eq : ∀ x, fval j₀ x (hj₀_ne x) (dropCoord j₀ (br x)) =
        (face i₀ η hη).toFun (dropCoord i₀ (br x)) := by
      intro x
      have ag := setoid_face_agree_ne P fval hcompat hj₀ (br x)
        (by rw [hbr_j]; exact hj₀_ne x) (by rw [hbr_i]; exact hη)
      have fs1 : ∀ {ε₁ ε₂ : Bool} (hε : ε₁ = ε₂) (h1 : P j₀ ε₁) (h2 : P j₀ ε₂) u,
          fval j₀ ε₁ h1 u = fval j₀ ε₂ h2 u := by rintro ε₁ ε₂ rfl _ _ _; rfl
      have fs2 : ∀ {ε₁ ε₂ : Bool} (hε : ε₁ = ε₂) (h1 : P i₀ ε₁) (h2 : P i₀ ε₂) u,
          fval i₀ ε₁ h1 u = fval i₀ ε₂ h2 u := by rintro ε₁ ε₂ rfl _ _ _; rfl
      exact (fs1 (hbr_j x).symm _ _ _).trans (ag.trans (fs2 (hbr_i x) _ hη _))
    have step1 := (face j₀ (u j₀) (hj₀_ne (u j₀))).clique (dropCoord j₀ u)
      (dropCoord j₀ (br (u j₀)))
    have step2 : s.r (c u) ((face i₀ η hη).toFun (dropCoord i₀ (br (u j₀)))) :=
      bridge_eq (u j₀) ▸ step1
    have step3 := (face i₀ η hη).clique (dropCoord i₀ (br (u j₀))) (dropCoord i₀ (br (v j₀)))
    have step4 := (face j₀ (v j₀) (hj₀_ne (v j₀))).clique (dropCoord j₀ (br (v j₀)))
      (dropCoord j₀ v)
    have step5 : s.r ((face i₀ η hη).toFun (dropCoord i₀ (br (v j₀)))) (c v) :=
      bridge_eq (v j₀) ▸ step4
    exact s.iseqv.trans step2 (s.iseqv.trans step3 step5)
  refine ⟨⟨c, hc_eqv⟩, fun i ε h => SetoidCell.ext (funext fun w => ?_)⟩
  change c (vertexMap (Cube.face (m + 1) i ε) w) = (face i ε h).toFun w
  obtain ⟨v, hv⟩ : ∃ v, v = vertexMap (Cube.face (m + 1) i ε) w := ⟨_, rfl⟩
  rw [← hv]
  have hvi : v i = ε := by rw [hv]; simp [vertexMap]
  have hdrop : dropCoord i v = w := by rw [hv]; exact dropCoord_face_cancel i ε w
  by_cases hij : i = j₀
  · subst hij; dsimp [c, fval]; generalize_proofs p1; revert p1; rw [hvi, hdrop]; intro; rfl
  · have agree := setoid_face_agree_ne P fval hcompat (Ne.symm hij) v
      (hj₀_ne (v j₀)) (by rw [hvi]; exact h)
    dsimp [c, fval] at agree ⊢; rw [agree]
    generalize_proofs p1; revert p1; rw [hvi, hdrop]; intro; rfl

/-- The setoid nerve `setoidNerve s` is a Kan cubical set. -/
instance instIsKanSetoidNerve {E : Type u} (s : Setoid E) : IsKan (setoidNerve s) where
  fill {n i₀ ε₀} B := by
    rcases n with _ | m
    · obtain rfl : i₀ = 0 := Fin.ext (by omega)
      have hne : ((0 : Fin 1), !ε₀) ≠ (0, ε₀) := by cases ε₀ <;> decide
      refine ⟨⟨fun _ => (B.face 0 (!ε₀) hne).toFun Fin.elim0, fun _ _ => s.iseqv.refl _⟩,
        fun i ε h => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      have hε : ε = !ε₀ := by cases ε <;> cases ε₀ <;> simp_all
      subst hε
      refine SetoidCell.ext (funext fun u => ?_)
      obtain rfl : u = Fin.elim0 := Subsingleton.elim u Fin.elim0; rfl
    · let j₀ : Fin (m + 2) := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj₀ : j₀ ≠ i₀ := fun h => by
        have hv := Fin.ext_iff.mp h; dsimp [j₀] at hv
        split_ifs at hv with h0
        · change 1 = i₀.val at hv; omega
        · exact h0 hv.symm
      exact setoid_fill_aux s (fun i ε => (i, ε) ≠ (i₀, ε₀)) B.face
        (fun k₁ k₂ hk ε₁ ε₂ h₁ h₂ w =>
          setoidNerve_compat_eval s k₁ k₂ ε₁ ε₂ (B.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂) w)
        j₀ i₀ hj₀ (fun ε h => hj₀ (Prod.ext_iff.mp h).1) (!ε₀)
          (fun h => by cases ε₀ <;> simp at h)

/-- The setoid nerve `setoidNerve s` is a Kan homotopy set (`0`-truncated). -/
instance instIsHSetSetoidNerve {E : Type u} (s : Setoid E) : IsHSet (setoidNerve s) where
  fillBoundary {n} B := by
    obtain ⟨c, hc⟩ := setoid_fill_aux s (fun _ _ => True) (fun i ε _ => B.face i ε)
      (fun k₁ k₂ hk ε₁ ε₂ _ _ w =>
        setoidNerve_compat_eval s k₁ k₂ ε₁ ε₂ (B.compat rfl k₁ k₂ hk ε₁ ε₂) w)
      ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (fun _ => trivial) false trivial
    exact ⟨c, fun i ε => hc i ε trivial⟩

/-- Paths between `0`-cubes `x` and `y` in `setoidNerve s` exist iff `x` and `y` lie in the same
equivalence class under `s`. -/
theorem setoidNerve_path_iff {E : Type u} (s : Setoid E)
    (x y : (setoidNerve s).obj (op (Cube.mk 0))) :
    Nonempty (Path (setoidNerve s) x y) ↔ s.r (x.toFun Fin.elim0) (y.toFun Fin.elim0) := by
  constructor
  · rintro ⟨p⟩
    have hveq0 : vertexMap (Cube.face 0 0 false) Fin.elim0 = (fun _ : Fin 1 => false) :=
      funext fun ⟨j, hj⟩ => by have : j = 0 := Nat.lt_one_iff.mp hj; subst this; rfl
    have hveq1 : vertexMap (Cube.face 0 0 true) Fin.elim0 = (fun _ : Fin 1 => true) :=
      funext fun ⟨j, hj⟩ => by have : j = 0 := Nat.lt_one_iff.mp hj; subst this; rfl
    have h0 : p.val.toFun (fun _ => false) = x.toFun Fin.elim0 := by
      have hs := congrArg (fun z : SetoidCell s 0 => z.toFun Fin.elim0) p.src
      change p.val.toFun (vertexMap (Cube.face 0 0 false) Fin.elim0) = x.toFun Fin.elim0 at hs
      rwa [hveq0] at hs
    have h1 : p.val.toFun (fun _ => true) = y.toFun Fin.elim0 := by
      have ht := congrArg (fun z : SetoidCell s 0 => z.toFun Fin.elim0) p.tgt
      change p.val.toFun (vertexMap (Cube.face 0 0 true) Fin.elim0) = y.toFun Fin.elim0 at ht
      rwa [hveq1] at ht
    rw [← h0, ← h1]
    exact p.val.clique (fun _ => false) (fun _ => true)
  · intro hxy
    let val : (Fin 1 → Bool) → E := fun u => if u 0 then y.toFun Fin.elim0 else x.toFun Fin.elim0
    have hval : ∀ u v, s.r (val u) (val v) := by
      intro u v
      dsimp [val]
      cases u 0 <;> cases v 0
      · exact s.iseqv.refl _
      · exact hxy
      · exact s.iseqv.symm hxy
      · exact s.iseqv.refl _
    refine ⟨⟨⟨val, hval⟩, ?_, ?_⟩⟩
    · refine SetoidCell.ext (funext fun u => ?_)
      change val (vertexMap (Cube.face 0 0 false) u) = x.toFun u
      obtain rfl : u = Fin.elim0 := Subsingleton.elim u Fin.elim0
      rfl
    · refine SetoidCell.ext (funext fun u => ?_)
      change val (vertexMap (Cube.face 0 0 true) u) = y.toFun u
      obtain rfl : u = Fin.elim0 := Subsingleton.elim u Fin.elim0
      rfl

end CubeSet

end CategoryTheory
