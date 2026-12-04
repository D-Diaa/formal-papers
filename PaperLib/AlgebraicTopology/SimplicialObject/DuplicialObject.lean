/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialObject.ParacyclicObject
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Duplicial Objects, Duplicial Sets, and Cyclic Objects

Genuine Dwyer–Kan / Böhm–Ştefan duplicial objects (`CategoryTheory.DuplicialObject`) and duplicial
sets (`CategoryTheory.DuplicialSet`) without requiring invertibility of the cyclic-shift operator
`t n`, together with their faithful forgetful functor to simplicial objects/sets, exact bridge
with paracyclic objects (`ParacyclicObject.toDuplicialObject`,
`DuplicialObject.toParacyclicObject`), the cyclic condition (`DuplicialObject.IsCyclic`) with
automatic invertibility of `t n` (`isIso_t_of_isCyclic`), the full subcategories `CyclicObject`
and `CyclicSet`, and canonical positive, non-cyclic paracyclic, and non-invertible duplicial
witnesses (`coskZeroExtraDegeneracy`).

## Main declarations

* `CategoryTheory.DuplicialObject`, `CategoryTheory.DuplicialObject.Hom`,
  `CategoryTheory.DuplicialObject.instCategoryDuplicialObject`,
  `CategoryTheory.DuplicialObject.forgetToSimplicialObject`: simplicial object equipped with
  endomorphisms `t n : X_n ⟶ X_n` satisfying the four duplicial identities (no invertibility
  assumed).
* `CategoryTheory.DuplicialSet`, `CategoryTheory.DuplicialSet.toSSet`,
  `CategoryTheory.DuplicialSet.ofSSet`: `Type u`-valued duplicial objects and their constructor
  from a simplicial set and pointwise duplicial shift maps.
* `CategoryTheory.ParacyclicObject.toDuplicialObject`,
  `CategoryTheory.ParacyclicSet.toDuplicialSet`,
  `CategoryTheory.DuplicialObject.toParacyclicObject`: faithful embedding of paracyclic objects
  into duplicial objects and reconstruction of a paracyclic object when every `X.t n` is an
  isomorphism.
* `CategoryTheory.DuplicialObject.tPow`, `CategoryTheory.DuplicialObject.IsCyclic`,
  `CategoryTheory.DuplicialObject.isIso_t_of_isCyclic`, `CategoryTheory.DuplicialSet.isCyclic_iff`:
  iterated shift powers, the cyclic condition `X.tPow n (n + 1) = 𝟙 _`, automatic invertibility
  of `X.t n` for every cyclic duplicial object, and iteration characterization in `DuplicialSet`.
* `CategoryTheory.CyclicObject`, `CategoryTheory.CyclicSet`,
  `CategoryTheory.CyclicObject.toParacyclicObject`: full subcategory of cyclic objects with
  canonical lift to `ParacyclicObject`.
* `CategoryTheory.DuplicialObject.const`, `CategoryTheory.DuplicialSet.stdCyclic`,
  `CategoryTheory.DuplicialSet.not_isCyclic_yoneda_zero`,
  `CategoryTheory.DuplicialSet.coskZeroExtraDegeneracy`,
  `CategoryTheory.DuplicialSet.not_isIso_t_coskZeroExtraDegeneracy`: witnesses separating cyclic
  sets, non-cyclic paracyclic sets, and genuinely non-invertible duplicial sets.
-/

@[expose] public section

universe v u

open Opposite Simplicial

namespace CategoryTheory

/-! ### Duplicial Objects and Morphisms -/

/-- A duplicial object in a category `C` (Dwyer–Kan, Böhm–Ştefan): a simplicial object `X`
equipped with endomorphisms `t n : X_n ⟶ X_n` satisfying the four duplicial relations, without
requiring `t n` to be invertible. -/
@[ext]
structure DuplicialObject (C : Type u) [Category.{v} C] : Type max u v where
  /-- The underlying simplicial object. -/
  toSimplicialObject : SimplicialObject C
  /-- The degree-`n` duplicial shift endomorphism `t_n : X_n ⟶ X_n`. -/
  t : ∀ n : ℕ, toSimplicialObject _⦋n⦌ ⟶ toSimplicialObject _⦋n⦌
  /-- First duplicial relation: `t_{n+1} ≫ d_{i+1} = d_i ≫ t_n`. -/
  t_succ_comp_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)),
    t (n + 1) ≫ toSimplicialObject.δ i.succ = toSimplicialObject.δ i.castSucc ≫ t n
  /-- Second duplicial relation: `t_{n+1} ≫ d_0 = d_{n+1}`. -/
  t_succ_comp_d_zero : ∀ n : ℕ,
    t (n + 1) ≫ toSimplicialObject.δ 0 = toSimplicialObject.δ (Fin.last (n + 1))
  /-- Third duplicial relation: `t_n ≫ s_{i+1} = s_i ≫ t_{n+1}`. -/
  t_comp_s_succ : ∀ {n : ℕ} (i : Fin n),
    t n ≫ toSimplicialObject.σ i.succ = toSimplicialObject.σ i.castSucc ≫ t (n + 1)
  /-- Fourth duplicial relation: `t_n ≫ s_0 = s_n ≫ t_{n+1} ≫ t_{n+1}`. -/
  t_comp_s_zero : ∀ n : ℕ,
    t n ≫ toSimplicialObject.σ 0 = toSimplicialObject.σ (Fin.last n) ≫ t (n + 1) ≫ t (n + 1)

namespace DuplicialObject

/-- A morphism of duplicial objects is a morphism of underlying simplicial objects commuting with
the duplicial shift endomorphisms `t n`. -/
@[ext]
structure Hom {C : Type u} [Category.{v} C] (X Y : DuplicialObject C) : Type v where
  /-- The underlying morphism of simplicial objects. -/
  toNatTrans : X.toSimplicialObject ⟶ Y.toSimplicialObject
  /-- Compatibility with the duplicial shift operators `t n`. -/
  t_comm : ∀ n : ℕ, X.t n ≫ toNatTrans.app (op ⦋n⦌) = toNatTrans.app (op ⦋n⦌) ≫ Y.t n

/-- Category instance on `DuplicialObject C`. -/
instance instCategoryDuplicialObject (C : Type u) [Category.{v} C] :
    Category.{v} (DuplicialObject C) where
  Hom := Hom
  id X := ⟨𝟙 X.toSimplicialObject, fun n ↦ by simp⟩
  comp f g := ⟨f.toNatTrans ≫ g.toNatTrans, fun n ↦ by
    rw [NatTrans.comp_app, ← Category.assoc, f.t_comm n, Category.assoc, g.t_comm n,
      Category.assoc]⟩
  id_comp f := by ext n; simp
  comp_id f := by ext n; simp
  assoc f g h := by ext n; simp

/-- Two morphisms of duplicial objects are equal when their underlying simplicial morphisms
agree. -/
@[ext]
theorem hom_ext {C : Type u} [Category.{v} C] {X Y : DuplicialObject C} {f g : X ⟶ Y}
    (h : f.toNatTrans = g.toNatTrans) : f = g := Hom.ext h

@[simp, grind =] theorem id_toNatTrans {C : Type u} [Category.{v} C] (X : DuplicialObject C) :
    (𝟙 X : X ⟶ X).toNatTrans = 𝟙 X.toSimplicialObject := rfl

@[simp, grind =] theorem comp_toNatTrans {C : Type u} [Category.{v} C]
    {X Y Z : DuplicialObject C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toNatTrans = f.toNatTrans ≫ g.toNatTrans := rfl

/-- Construct an isomorphism of duplicial objects from an isomorphism of underlying simplicial
objects commuting with `t n`. -/
@[simps]
def isoMk {C : Type u} [Category.{v} C] {X Y : DuplicialObject C}
    (e : X.toSimplicialObject ≅ Y.toSimplicialObject)
    (ht : ∀ n : ℕ, X.t n ≫ e.hom.app (op ⦋n⦌) = e.hom.app (op ⦋n⦌) ≫ Y.t n) : X ≅ Y where
  hom := ⟨e.hom, ht⟩
  inv := ⟨e.inv, fun n ↦ by
    have h1 := congrArg (fun u ↦ e.inv.app (op ⦋n⦌) ≫ u ≫ e.inv.app (op ⦋n⦌)) (ht n)
    have hinv_hom : e.inv.app (op ⦋n⦌) ≫ e.hom.app (op ⦋n⦌) = 𝟙 _ := by
      have h := NatTrans.congr_app e.inv_hom_id (op ⦋n⦌)
      simpa only [NatTrans.comp_app, NatTrans.id_app] using h
    have hhom_inv : e.hom.app (op ⦋n⦌) ≫ e.inv.app (op ⦋n⦌) = 𝟙 _ := by
      have h := NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)
      simpa only [NatTrans.comp_app, NatTrans.id_app] using h
    simpa [Category.assoc, hinv_hom, hhom_inv] using h1.symm⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Faithful forgetful functor from duplicial objects to simplicial objects. -/
@[simps]
def forgetToSimplicialObject (C : Type u) [Category.{v} C] :
    DuplicialObject C ⥤ SimplicialObject C where
  obj X := X.toSimplicialObject
  map f := f.toNatTrans

/-- `DuplicialObject.forgetToSimplicialObject C` is faithful. -/
instance instFaithfulForgetToSimplicialObject (C : Type u) [Category.{v} C] :
    (forgetToSimplicialObject C).Faithful where
  map_injective h := hom_ext h

/-! ### Face, Degeneracy, and Shift Operators -/

section Operators

variable {C : Type u} [Category.{v} C] (X : DuplicialObject C)

/-- The `i`-th face morphism `X_{n+1} ⟶ X_n` of a duplicial object `X`. -/
def d {n : ℕ} (i : Fin (n + 2)) : X.toSimplicialObject _⦋n + 1⦌ ⟶ X.toSimplicialObject _⦋n⦌ :=
  X.toSimplicialObject.δ i

/-- Definitional formula for `DuplicialObject.d`. -/
theorem d_def {n : ℕ} (i : Fin (n + 2)) : X.d i = X.toSimplicialObject.δ i := rfl

/-- The `i`-th degeneracy morphism `X_n ⟶ X_{n+1}` of a duplicial object `X`. -/
def s {n : ℕ} (i : Fin (n + 1)) : X.toSimplicialObject _⦋n⦌ ⟶ X.toSimplicialObject _⦋n + 1⦌ :=
  X.toSimplicialObject.σ i

/-- Definitional formula for `DuplicialObject.s`. -/
theorem s_def {n : ℕ} (i : Fin (n + 1)) : X.s i = X.toSimplicialObject.σ i := rfl

/-- First contravariant simplicial identity on a duplicial object. -/
@[reassoc] theorem d_comp_d {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    X.d j.succ ≫ X.d i = X.d i.castSucc ≫ X.d j := X.toSimplicialObject.δ_comp_δ H

/-- Second contravariant simplicial identity on a duplicial object. -/
@[reassoc] theorem d_comp_s_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    X.s j.succ ≫ X.d i.castSucc = X.d i ≫ X.s j := X.toSimplicialObject.δ_comp_σ_of_le H

/-- First section–retraction simplicial identity on a duplicial object. -/
@[reassoc (attr := simp)] theorem d_comp_s_self {n : ℕ} {i : Fin (n + 1)} :
    X.s i ≫ X.d i.castSucc = 𝟙 _ := X.toSimplicialObject.δ_comp_σ_self (i := i)

/-- Second section–retraction simplicial identity on a duplicial object. -/
@[reassoc (attr := simp)] theorem d_comp_s_succ {n : ℕ} {i : Fin (n + 1)} :
    X.s i ≫ X.d i.succ = 𝟙 _ := X.toSimplicialObject.δ_comp_σ_succ (i := i)

/-- Fourth contravariant simplicial identity on a duplicial object. -/
@[reassoc] theorem d_comp_s_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    X.s j.castSucc ≫ X.d i.succ = X.d i ≫ X.s j := X.toSimplicialObject.δ_comp_σ_of_gt H

/-- Fifth contravariant simplicial identity on a duplicial object. -/
@[reassoc] theorem s_comp_s {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    X.s j ≫ X.s i.castSucc = X.s i ≫ X.s j.succ := X.toSimplicialObject.σ_comp_σ H

/-- First duplicial relation (`0 < i.val` form). -/
@[reassoc] theorem t_succ_comp_d_of_pos {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    X.t (n + 1) ≫ X.d i = X.d (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc ≫ X.t n := by
  have h := X.t_succ_comp_d_succ (i.pred (Fin.pos_iff_ne_zero.mp hi))
  rwa [Fin.succ_pred] at h

/-- Third duplicial relation (`0 < i.val` form). -/
@[reassoc] theorem t_comp_s_of_pos {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val) :
    X.t n ≫ X.s i = X.s (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc ≫ X.t (n + 1) := by
  have h := X.t_comp_s_succ (i.pred (Fin.pos_iff_ne_zero.mp hi))
  rwa [Fin.succ_pred] at h

end Operators

section Naturality

variable {C : Type u} [Category.{v} C] {X Y : DuplicialObject C} (f : X ⟶ Y)

@[reassoc (attr := simp)] theorem d_naturality {n : ℕ} (i : Fin (n + 2)) :
    X.d i ≫ f.toNatTrans.app (op ⦋n⦌) = f.toNatTrans.app (op ⦋n + 1⦌) ≫ Y.d i :=
  f.toNatTrans.naturality (SimplexCategory.δ i).op

@[reassoc (attr := simp)] theorem s_naturality {n : ℕ} (i : Fin (n + 1)) :
    X.s i ≫ f.toNatTrans.app (op ⦋n + 1⦌) = f.toNatTrans.app (op ⦋n⦌) ≫ Y.s i :=
  f.toNatTrans.naturality (SimplexCategory.σ i).op

@[reassoc (attr := simp)] theorem t_naturality (n : ℕ) :
    X.t n ≫ f.toNatTrans.app (op ⦋n⦌) = f.toNatTrans.app (op ⦋n⦌) ≫ Y.t n := f.t_comm n

end Naturality

/-! ### Iterated Shift Powers, Cyclic Condition, and Automatic Invertibility -/

section Cyclic

variable {C : Type u} [Category.{v} C]

/-- The `k`-th compositional power of `X.t n : X_n ⟶ X_n`, defined without assuming invertibility
of `X.t n`. -/
def tPow (X : DuplicialObject C) (n : ℕ) :
    ℕ → (X.toSimplicialObject _⦋n⦌ ⟶ X.toSimplicialObject _⦋n⦌)
  | 0 => 𝟙 _
  | k + 1 => X.tPow n k ≫ X.t n

@[simp, grind =] theorem tPow_zero (X : DuplicialObject C) (n : ℕ) : X.tPow n 0 = 𝟙 _ := rfl

@[simp, grind =] theorem tPow_succ (X : DuplicialObject C) (n k : ℕ) :
    X.tPow n (k + 1) = X.tPow n k ≫ X.t n := rfl

/-- First compositional shift power equals `X.t n`. -/
theorem tPow_one (X : DuplicialObject C) (n : ℕ) : X.tPow n 1 = X.t n :=
  Category.id_comp _

/-- Multiplicativity of iterated shift powers: `tPow n (a + b) = tPow n a ≫ tPow n b`. -/
theorem tPow_add (X : DuplicialObject C) (n a b : ℕ) :
    X.tPow n (a + b) = X.tPow n a ≫ X.tPow n b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, tPow_succ, ih, tPow_succ, Category.assoc]

/-- Commutativity of `X.tPow n k` with `X.t n`. -/
theorem tPow_comm_t (X : DuplicialObject C) (n k : ℕ) :
    X.tPow n k ≫ X.t n = X.t n ≫ X.tPow n k := by
  induction k with
  | zero => simp
  | succ k ih => rw [tPow_succ, Category.assoc, ← Category.assoc (X.t n), ← ih, Category.assoc]

/-- Naturality of iterated shift powers `tPow n k`. -/
@[reassoc] theorem tPow_naturality {X Y : DuplicialObject C} (f : X ⟶ Y) (n k : ℕ) :
    X.tPow n k ≫ f.toNatTrans.app (op ⦋n⦌) = f.toNatTrans.app (op ⦋n⦌) ≫ Y.tPow n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tPow_succ, tPow_succ, Category.assoc, f.t_comm n, ← Category.assoc, ih, Category.assoc]

/-- A duplicial object `X` is cyclic if for every `n : ℕ`, the `(n + 1)`-st compositional power
`X.tPow n (n + 1)` equals `𝟙 _`. -/
def IsCyclic (X : DuplicialObject C) : Prop := ∀ n : ℕ, X.tPow n (n + 1) = 𝟙 _

/-- Definitional characterization of `DuplicialObject.IsCyclic`. -/
theorem isCyclic_def (X : DuplicialObject C) :
    X.IsCyclic ↔ ∀ n : ℕ, X.tPow n (n + 1) = 𝟙 _ := Iff.rfl

/-- Automatic invertibility: in any cyclic duplicial object `X`, every cyclic-shift endomorphism
`X.t n` is an isomorphism with two-sided inverse `X.tPow n n`. -/
theorem isIso_t_of_isCyclic (X : DuplicialObject C) (hX : X.IsCyclic) (n : ℕ) : IsIso (X.t n) :=
  ⟨X.tPow n n, by rw [← tPow_comm_t, ← tPow_succ, hX n], by rw [← tPow_succ, hX n]⟩

/-- Cyclicness is invariant under isomorphism of duplicial objects. -/
theorem isCyclic_of_iso {X Y : DuplicialObject C} (e : X ≅ Y) (hX : X.IsCyclic) :
    Y.IsCyclic := by
  intro n
  have hinv : e.inv.toNatTrans.app (op ⦋n⦌) ≫ e.hom.toNatTrans.app (op ⦋n⦌) = 𝟙 _ := by
    have h := NatTrans.congr_app (congrArg Hom.toNatTrans e.inv_hom_id) (op ⦋n⦌)
    simpa only [comp_toNatTrans, NatTrans.comp_app, id_toNatTrans, NatTrans.id_app] using h
  calc Y.tPow n (n + 1)
      = 𝟙 _ ≫ Y.tPow n (n + 1) := (Category.id_comp _).symm
    _ = (e.inv.toNatTrans.app (op ⦋n⦌) ≫ e.hom.toNatTrans.app (op ⦋n⦌)) ≫ Y.tPow n (n + 1) := by
        rw [hinv]
    _ = e.inv.toNatTrans.app (op ⦋n⦌) ≫ X.tPow n (n + 1) ≫ e.hom.toNatTrans.app (op ⦋n⦌) := by
        rw [Category.assoc, ← tPow_naturality e.hom n (n + 1)]
    _ = 𝟙 _ := by rw [hX n, Category.id_comp, hinv]

/-- Isomorphic duplicial objects are simultaneously cyclic or non-cyclic. -/
theorem isCyclic_iff_of_iso {X Y : DuplicialObject C} (e : X ≅ Y) : X.IsCyclic ↔ Y.IsCyclic :=
  ⟨isCyclic_of_iso e, isCyclic_of_iso e.symm⟩

end Cyclic

/-! ### Constant Duplicial Objects -/

/-- Constant duplicial object functor `C ⥤ DuplicialObject C`. -/
@[simps]
def const (C : Type u) [Category.{v} C] : C ⥤ DuplicialObject C where
  obj X :=
    { toSimplicialObject := (Functor.const SimplexCategoryᵒᵖ).obj X
      t := fun _ ↦ 𝟙 X
      t_succ_comp_d_succ := fun _ ↦ by
        simp [SimplicialObject.δ_def]
      t_succ_comp_d_zero := fun _ ↦ by
        simp [SimplicialObject.δ_def]
      t_comp_s_succ := fun _ ↦ by
        simp [SimplicialObject.σ_def]
      t_comp_s_zero := fun _ ↦ by
        simp [SimplicialObject.σ_def] }
  map f := ⟨(Functor.const SimplexCategoryᵒᵖ).map f, fun _ ↦ by simp⟩

private lemma const_obj_tPow {C : Type u} [Category.{v} C] (X : C) (n k : ℕ) :
    ((const C).obj X).tPow n k = 𝟙 (((const C).obj X).toSimplicialObject _⦋n⦌) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tPow_succ, ih, Category.id_comp]; rfl

/-- Every constant duplicial object is cyclic. -/
theorem isCyclic_const {C : Type u} [Category.{v} C] (X : C) : ((const C).obj X).IsCyclic :=
  fun n ↦ const_obj_tPow X n (n + 1)

end DuplicialObject

/-! ### Bridge Between Paracyclic and Duplicial Objects -/

namespace ParacyclicObject

/-- Faithful forgetful functor from paracyclic objects (invertible `t_n`) to duplicial objects
(arbitrary endomorphisms `t_n`). -/
def toDuplicialObject (C : Type u) [Category.{v} C] :
    ParacyclicObject C ⥤ DuplicialObject C where
  obj X :=
    { toSimplicialObject := (ParacyclicObject.toSimplicialObject C).obj X
      t := fun n ↦ X.t n
      t_succ_comp_d_succ := fun i ↦ by
        change X.t _ ≫ ((ParacyclicObject.toSimplicialObject C).obj X).δ i.succ =
          ((ParacyclicObject.toSimplicialObject C).obj X).δ i.castSucc ≫ X.t _
        rw [toSimplicialObject_obj_δ, toSimplicialObject_obj_δ]; exact X.t_succ_comp_d_succ i
      t_succ_comp_d_zero := fun n ↦ by
        change X.t (n + 1) ≫ ((ParacyclicObject.toSimplicialObject C).obj X).δ 0 =
          ((ParacyclicObject.toSimplicialObject C).obj X).δ (Fin.last (n + 1))
        rw [toSimplicialObject_obj_δ, toSimplicialObject_obj_δ]; exact X.t_succ_comp_d_zero n
      t_comp_s_succ := fun i ↦ by
        change X.t _ ≫ ((ParacyclicObject.toSimplicialObject C).obj X).σ i.succ =
          ((ParacyclicObject.toSimplicialObject C).obj X).σ i.castSucc ≫ X.t _
        rw [toSimplicialObject_obj_σ, toSimplicialObject_obj_σ]; exact X.t_comp_s_succ i
      t_comp_s_zero := fun n ↦ by
        change X.t n ≫ ((ParacyclicObject.toSimplicialObject C).obj X).σ 0 =
          ((ParacyclicObject.toSimplicialObject C).obj X).σ (Fin.last n) ≫ X.t (n + 1) ≫
            X.t (n + 1)
        rw [toSimplicialObject_obj_σ, toSimplicialObject_obj_σ]; exact X.t_comp_s_zero n }
  map f := ⟨(ParacyclicObject.toSimplicialObject C).map f, fun n ↦ t_naturality f n⟩
  map_id X := DuplicialObject.hom_ext ((ParacyclicObject.toSimplicialObject C).map_id X)
  map_comp f g := DuplicialObject.hom_ext ((ParacyclicObject.toSimplicialObject C).map_comp f g)

@[simp, grind =] theorem toDuplicialObject_obj_toSimplicialObject {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) :
    ((toDuplicialObject C).obj X).toSimplicialObject =
      (ParacyclicObject.toSimplicialObject C).obj X := rfl

@[simp, grind =] theorem toDuplicialObject_obj_t {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) (n : ℕ) : ((toDuplicialObject C).obj X).t n = X.t n := rfl

@[simp, grind =] theorem toDuplicialObject_map_toNatTrans {C : Type u} [Category.{v} C]
    {X Y : ParacyclicObject C} (f : X ⟶ Y) :
    ((toDuplicialObject C).map f).toNatTrans = (ParacyclicObject.toSimplicialObject C).map f := rfl

/-- `ParacyclicObject.toDuplicialObject C` is faithful. -/
instance instFaithfulToDuplicialObject (C : Type u) [Category.{v} C] :
    (toDuplicialObject C).Faithful where
  map_injective h := (ParacyclicObject.toSimplicialObject C).map_injective
    (congrArg DuplicialObject.Hom.toNatTrans h)

@[simp, grind =] theorem toDuplicialObject_obj_d {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) {n : ℕ} (i : Fin (n + 2)) :
    ((toDuplicialObject C).obj X).d i = X.d i := by
  change ((ParacyclicObject.toSimplicialObject C).obj X).δ i = X.d i
  exact toSimplicialObject_obj_δ X i

@[simp, grind =] theorem toDuplicialObject_obj_s {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) {n : ℕ} (i : Fin (n + 1)) :
    ((toDuplicialObject C).obj X).s i = X.s i := by
  change ((ParacyclicObject.toSimplicialObject C).obj X).σ i = X.s i
  exact toSimplicialObject_obj_σ X i

private lemma toDuplicialObject_obj_tPow {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) (n k : ℕ) :
    ((toDuplicialObject C).obj X).tPow n k = ((Aut.of (X.tIso n) ^ k).asIso).hom := by
  induction k with
  | zero => rw [DuplicialObject.tPow_zero, pow_zero, Aut.one_asIso, Iso.refl_hom]; rfl
  | succ k ih =>
    rw [DuplicialObject.tPow_succ, ih, pow_succ', Aut.mul_asIso, Iso.trans_hom, tIso_hom]; rfl

/-- A paracyclic object is cyclic in `ParacyclicObject C` if and only if its image in
`DuplicialObject C` is cyclic. -/
theorem isCyclic_toDuplicialObject_iff {C : Type u} [Category.{v} C] (X : ParacyclicObject C) :
    ((toDuplicialObject C).obj X).IsCyclic ↔ X.IsCyclic := by
  refine forall_congr' fun n ↦ ?_
  rw [toDuplicialObject_obj_tPow, Aut.ext_iff, Iso.ext_iff, Aut.one_asIso, Iso.refl_hom]; rfl

end ParacyclicObject

namespace DuplicialObject

/-- Reconstruct a `ParacyclicObject C` from a `DuplicialObject C` whose cyclic-shift endomorphisms
`X.t n` are all isomorphisms. -/
noncomputable def toParacyclicObject {C : Type u} [Category.{v} C] (X : DuplicialObject C)
    [∀ n, IsIso (X.t n)] : ParacyclicObject C :=
  ParacyclicObject.mk (fun n ↦ X.toSimplicialObject _⦋n⦌) (fun i ↦ X.d i) (fun i ↦ X.s i)
    (fun n ↦ asIso (X.t n)) X.d_comp_d X.d_comp_s_of_le X.d_comp_s_self X.d_comp_s_succ
    X.d_comp_s_of_gt X.s_comp_s
    (fun i ↦ by rw [asIso_hom]; exact X.t_succ_comp_d_succ i)
    (fun n ↦ by rw [asIso_hom]; exact X.t_succ_comp_d_zero n)
    (fun i ↦ by rw [asIso_hom]; exact X.t_comp_s_succ i)
    (fun n ↦ by rw [asIso_hom]; exact X.t_comp_s_zero n)

@[simp, grind =] theorem toParacyclicObject_obj {C : Type u} [Category.{v} C]
    (X : DuplicialObject C) [∀ n, IsIso (X.t n)] (n : ℕ) :
    X.toParacyclicObject.obj (op (ParacyclicCategory.mk n)) = X.toSimplicialObject _⦋n⦌ := rfl

@[simp, grind =] theorem toParacyclicObject_d {C : Type u} [Category.{v} C]
    (X : DuplicialObject C) [∀ n, IsIso (X.t n)] {n : ℕ} (i : Fin (n + 2)) :
    X.toParacyclicObject.d i = X.d i :=
  ParacyclicObject.mk_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp, grind =] theorem toParacyclicObject_s {C : Type u} [Category.{v} C]
    (X : DuplicialObject C) [∀ n, IsIso (X.t n)] {n : ℕ} (i : Fin (n + 1)) :
    X.toParacyclicObject.s i = X.s i :=
  ParacyclicObject.mk_s _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp, grind =] theorem toParacyclicObject_t {C : Type u} [Category.{v} C]
    (X : DuplicialObject C) [∀ n, IsIso (X.t n)] (n : ℕ) :
    X.toParacyclicObject.t n = X.t n :=
  ParacyclicObject.mk_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ n

end DuplicialObject

/-! ### Duplicial Sets -/

/-- A duplicial set is a `Type u`-valued duplicial object (no bijectivity of `t_n` assumed). -/
abbrev DuplicialSet : Type (u + 1) := DuplicialObject (Type u)

namespace ParacyclicSet

/-- Faithful forgetful functor from paracyclic sets to duplicial sets. -/
def toDuplicialSet : ParacyclicSet.{u} ⥤ DuplicialSet.{u} :=
  ParacyclicObject.toDuplicialObject (Type u)

/-- `ParacyclicSet.toDuplicialSet` is faithful. -/
instance instFaithfulToDuplicialSet : toDuplicialSet.{u}.Faithful :=
  ParacyclicObject.instFaithfulToDuplicialObject (Type u)

@[simp, grind =] theorem toDuplicialSet_obj_toSSet (X : ParacyclicSet.{u}) :
    (toDuplicialSet.obj X).toSimplicialObject = ParacyclicSet.toSSet.obj X := rfl

@[simp, grind =] theorem toDuplicialSet_obj_t (X : ParacyclicSet.{u}) (n : ℕ) :
    (toDuplicialSet.obj X).t n = X.t n := rfl

/-- Cyclicity is preserved and reflected by `ParacyclicSet.toDuplicialSet`. -/
theorem isCyclic_toDuplicialSet_iff (X : ParacyclicSet.{u}) :
    (toDuplicialSet.obj X).IsCyclic ↔ X.IsCyclic :=
  ParacyclicObject.isCyclic_toDuplicialObject_iff X

end ParacyclicSet

namespace DuplicialSet

/-- Faithful forgetful functor from duplicial sets to simplicial sets. -/
def toSSet : DuplicialSet.{u} ⥤ SSet.{u} :=
  DuplicialObject.forgetToSimplicialObject (Type u)

/-- `DuplicialSet.toSSet` is faithful. -/
instance instFaithfulToSSet : toSSet.{u}.Faithful :=
  DuplicialObject.instFaithfulForgetToSimplicialObject (Type u)

@[simp, grind =] theorem toSSet_obj (X : DuplicialSet.{u}) :
    toSSet.obj X = X.toSimplicialObject := rfl

@[simp, grind =] theorem toSSet_map {X Y : DuplicialSet.{u}} (f : X ⟶ Y) :
    toSSet.map f = f.toNatTrans := rfl

/-- Face morphisms of `toSSet.obj X` agree with `X.d`. -/
theorem toSSet_obj_δ (X : DuplicialSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    (toSSet.obj X).δ i = X.d i := rfl

/-- Degeneracy morphisms of `toSSet.obj X` agree with `X.s`. -/
theorem toSSet_obj_σ (X : DuplicialSet.{u}) {n : ℕ} (i : Fin (n + 1)) :
    (toSSet.obj X).σ i = X.s i := rfl

/-- Construct a `DuplicialSet.{u}` from a simplicial set `X : SSet.{u}` and arbitrary endomaps
`t : ∀ n, X _⦋n⦌ → X _⦋n⦌` satisfying the four pointwise duplicial equations, with no bijectivity
requirement. -/
def ofSSet (X : SSet.{u}) (t : ∀ n : ℕ, X _⦋n⦌ → X _⦋n⦌)
    (ht_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n + 1⦌),
      X.δ i.succ (t (n + 1) x) = t n (X.δ i.castSucc x))
    (ht_d_zero : ∀ (n : ℕ) (x : X _⦋n + 1⦌), X.δ 0 (t (n + 1) x) = X.δ (Fin.last (n + 1)) x)
    (ht_s_succ : ∀ {n : ℕ} (i : Fin n) (x : X _⦋n⦌),
      X.σ i.succ (t n x) = t (n + 1) (X.σ i.castSucc x))
    (ht_s_zero : ∀ (n : ℕ) (x : X _⦋n⦌),
      X.σ 0 (t n x) = t (n + 1) (t (n + 1) (X.σ (Fin.last n) x))) : DuplicialSet.{u} where
  toSimplicialObject := X
  t n := ↾(t n)
  t_succ_comp_d_succ i := by ext x; exact ht_d_succ i x
  t_succ_comp_d_zero n := by ext x; exact ht_d_zero n x
  t_comp_s_succ i := by ext x; exact ht_s_succ i x
  t_comp_s_zero n := by ext x; exact ht_s_zero n x

@[simp, grind =] theorem ofSSet_toSimplicialObject (X : SSet.{u}) (t : ∀ n : ℕ, X _⦋n⦌ → X _⦋n⦌)
    (ht_d_succ ht_d_zero ht_s_succ ht_s_zero) :
    (ofSSet X t ht_d_succ ht_d_zero ht_s_succ ht_s_zero).toSimplicialObject = X := rfl

/-- Evaluation of the duplicial shift `t n` on `DuplicialSet.ofSSet`. -/
theorem ofSSet_t_apply (X : SSet.{u}) (t : ∀ n : ℕ, X _⦋n⦌ → X _⦋n⦌)
    (ht_d_succ ht_d_zero ht_s_succ ht_s_zero) (n : ℕ) (x : X _⦋n⦌) :
    (ofSSet X t ht_d_succ ht_d_zero ht_s_succ ht_s_zero).t n x = t n x := rfl

private lemma tPow_apply (X : DuplicialSet.{u}) (n k : ℕ) (x : X.toSimplicialObject _⦋n⦌) :
    (X.tPow n k) x = (X.t n)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [DuplicialObject.tPow_succ, Function.iterate_succ_apply']
    exact congrArg (X.t n) (ih x)

/-- A duplicial set `X` is cyclic if and only if `(X.t n)^[n + 1] x = x` for every `n : ℕ` and
every `n`-simplex `x`. -/
theorem isCyclic_iff (X : DuplicialSet.{u}) :
    X.IsCyclic ↔ ∀ (n : ℕ) (x : X.toSimplicialObject _⦋n⦌), (X.t n)^[n + 1] x = x := by
  refine forall_congr' fun n ↦ ?_
  rw [← (ConcreteCategory.hom_injective (C := Type u)).eq_iff, DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_; rw [tPow_apply]; rfl

/-! ### Constant, Standard Cyclic, Paracyclic, and Non-Invertible Duplicial Witnesses -/

/-- The constant duplicial set on a type `A : Type u`. -/
def const (A : Type u) : DuplicialSet.{u} := (DuplicialObject.const (Type u)).obj A

@[simp, grind =] theorem const_t (A : Type u) (n : ℕ) : (const A).t n = 𝟙 A := rfl

/-- Every constant duplicial set is cyclic. -/
theorem isCyclic_const (A : Type u) : (const A).IsCyclic := DuplicialObject.isCyclic_const A

/-- Connes's standard cyclic `m`-simplex `Λ[m]` as a duplicial set. -/
def stdCyclic (m : ℕ) : DuplicialSet.{0} :=
  ParacyclicSet.toDuplicialSet.obj (ParacyclicSet.stdCyclic m)

/-- Every standard cyclic `m`-simplex `DuplicialSet.stdCyclic m` is cyclic. -/
theorem isCyclic_stdCyclic (m : ℕ) : (stdCyclic m).IsCyclic :=
  (ParacyclicSet.isCyclic_toDuplicialSet_iff _).mpr (ParacyclicSet.isCyclic_stdCyclic m)

/-- Non-triviality of the cyclic shift on `DuplicialSet.stdCyclic 0`. -/
theorem stdCyclic_zero_t_one_ne :
    (stdCyclic 0).t 1 (Quotient.mk (ParacyclicSet.stdCyclicSetoid 0 1) (ParacyclicCategory.σ 0)) ≠
      Quotient.mk (ParacyclicSet.stdCyclicSetoid 0 1) (ParacyclicCategory.σ 0) :=
  ParacyclicSet.stdCyclic_zero_t_one_ne

/-- The representable paracyclic set `ParacyclicCategory.yoneda.obj (mk 0)` viewed as a duplicial
set has invertible shifts yet is not cyclic. -/
theorem not_isCyclic_yoneda_zero :
    ¬ (ParacyclicSet.toDuplicialSet.obj
      (ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk 0))).IsCyclic := by
  rw [ParacyclicSet.isCyclic_toDuplicialSet_iff]
  exact ParacyclicSet.not_isCyclic_yoneda_zero

/-- The `0`-coskeleton simplicial set on `A : Type u`, with `n`-simplices `Fin (n + 1) → A`. -/
def coskZeroSSet (A : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾(fun v i ↦ v (f.unop.toOrderHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Genuine non-invertible duplicial set on a pointed type `(A, a₀)`: the `0`-coskeleton
`Fin (n + 1) → A` equipped with the extra-degeneracy shift `t_n v = Fin.cons a₀ (Fin.init v)`,
whose image always has `0`-th coordinate `a₀` and is therefore not invertible whenever `A` is
nontrivial. -/
def coskZeroExtraDegeneracy (A : Type u) (a₀ : A) : DuplicialSet.{u} :=
  ofSSet (coskZeroSSet A) (fun _ v ↦ Fin.cons a₀ (Fin.init v))
    (fun {n} i v ↦ funext fun k ↦ by
      change (Fin.cons a₀ (Fin.init v) : Fin (n + 2) → A) (i.succ.succAbove k) =
        (Fin.cons a₀ (Fin.init (v ∘ i.castSucc.succAbove)) : Fin (n + 1) → A) k
      cases k using Fin.cases with
      | zero =>
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i), Fin.castSucc_zero, Fin.cons_zero,
          Fin.cons_zero]
      | succ k =>
        rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
        change v (i.succAbove k).castSucc = v (i.castSucc.succAbove k.castSucc)
        congr 1; rcases lt_or_ge k.castSucc i with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
        · rw [Fin.succAbove_of_le_castSucc _ _ h,
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h)]
          rfl)
    (fun n v ↦ funext fun k ↦ by
      change (Fin.cons a₀ (Fin.init v) : Fin (n + 2) → A) ((0 : Fin (n + 2)).succAbove k) =
        v ((Fin.last (n + 1)).succAbove k)
      rw [Fin.succAbove_zero, Fin.cons_succ, Fin.succAbove_last]; rfl)
    (fun {n} i v ↦ funext fun k ↦ by
      change (Fin.cons a₀ (Fin.init v) : Fin (n + 1) → A) (i.succ.predAbove k) =
        (Fin.cons a₀ (Fin.init (v ∘ i.castSucc.predAbove)) : Fin (n + 2) → A) k
      cases k using Fin.cases with
      | zero =>
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _), Fin.castPred_zero, Fin.cons_zero,
          Fin.cons_zero]
      | succ k =>
        rw [Fin.cons_succ]; change (Fin.cons a₀ (Fin.init v) : Fin (n + 1) → A)
          (i.succ.predAbove k.succ) = v (i.castSucc.predAbove k.castSucc)
        rcases le_or_gt k i.castSucc with h | h
        · have h1 : k.succ ≤ i.succ.castSucc := by simpa [Fin.le_def] using h
          have h2 : k.castSucc ≤ i.castSucc.castSucc := by simpa [Fin.le_def] using h
          rw [Fin.predAbove_of_le_castSucc _ _ h1, Fin.predAbove_of_le_castSucc _ _ h2]
          have hne1 : k.succ ≠ Fin.last (n + 1) :=
            Fin.ne_of_lt (lt_of_le_of_lt h1 i.succ.castSucc_lt_last)
          have hne2 : k ≠ Fin.last n :=
            Fin.ne_of_lt (lt_of_le_of_lt h i.castSucc_lt_last)
          have hcp : k.succ.castPred hne1 = (k.castPred hne2).succ := by ext; simp
          rw [hcp, Fin.cons_succ]; congr 1
        · have h1 : i.succ.castSucc < k.succ := by simpa [Fin.lt_def] using h
          have h2 : i.castSucc.castSucc < k.castSucc := by simpa [Fin.lt_def] using h
          rw [Fin.predAbove_of_castSucc_lt _ _ h1, Fin.predAbove_of_castSucc_lt _ _ h2,
            Fin.pred_succ]
          cases k using Fin.cases with
          | zero => exact absurd h (Fin.not_lt.mpr (Fin.zero_le _))
          | succ k' => rw [Fin.cons_succ]; congr 1)
    (fun n v ↦ funext fun k ↦ by
      let u : Fin (n + 2) → A := v ∘ (Fin.last n).predAbove
      change (Fin.cons a₀ (Fin.init v) : Fin (n + 1) → A) ((0 : Fin (n + 1)).predAbove k) =
        (Fin.cons a₀ (Fin.init (Fin.cons a₀ (Fin.init u) : Fin (n + 2) → A)) : Fin (n + 2) → A) k
      cases k using Fin.cases with
      | zero =>
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _), Fin.castPred_zero, Fin.cons_zero,
          Fin.cons_zero]
      | succ k =>
        rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.succ_pos k), Fin.pred_succ, Fin.cons_succ]
        cases k using Fin.cases with
        | zero => rfl
        | succ k' =>
          rw [Fin.cons_succ]
          change v k'.castSucc = u k'.castSucc.castSucc
          change v k'.castSucc = v ((Fin.last n).predAbove k'.castSucc.castSucc)
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))]
          rfl)

/-- For any nontrivial type `A` and any degree `n : ℕ`, the duplicial shift `t n` on
`coskZeroExtraDegeneracy A a₀` is not an isomorphism, proving that `DuplicialSet` strictly
generalizes `ParacyclicSet`. -/
theorem not_isIso_t_coskZeroExtraDegeneracy {A : Type u} [Nontrivial A] (a₀ : A) (n : ℕ) :
    ¬ IsIso ((coskZeroExtraDegeneracy A a₀).t n) := by
  intro h
  obtain ⟨a₁, ha₁⟩ := exists_ne a₀
  have hsurj : Function.Surjective ((coskZeroExtraDegeneracy A a₀).t n) :=
    (isIso_iff_bijective _).mp h |>.2
  obtain ⟨v, hv⟩ := hsurj (fun _ : Fin (n + 1) ↦ a₁)
  exact ha₁.symm (congrFun hv (0 : Fin (n + 1)))

/-- For any nontrivial type `A`, `coskZeroExtraDegeneracy A a₀` is not cyclic. -/
theorem not_isCyclic_coskZeroExtraDegeneracy {A : Type u} [Nontrivial A] (a₀ : A) :
    ¬ (coskZeroExtraDegeneracy A a₀).IsCyclic :=
  fun hcyc ↦ not_isIso_t_coskZeroExtraDegeneracy a₀ 0
    (DuplicialObject.isIso_t_of_isCyclic _ hcyc 0)

end DuplicialSet

/-! ### Cyclic Objects and Cyclic Sets -/

/-- The full subcategory of cyclic objects in a category `C`: duplicial objects `X` satisfying
`X.tPow n (n + 1) = 𝟙 _` for all `n : ℕ`. Every cyclic object automatically has invertible cyclic
shifts `X.t n`. -/
abbrev CyclicObject (C : Type u) [Category.{v} C] : Type max u v :=
  { X : DuplicialObject C // X.IsCyclic }

/-- Induced category instance on `CyclicObject C` as a full subcategory of `DuplicialObject C`. -/
instance instCategoryCyclicObject (C : Type u) [Category.{v} C] : Category.{v} (CyclicObject C) :=
  inferInstanceAs (Category (InducedCategory (DuplicialObject C) Subtype.val))

/-- The category of cyclic sets (`Type u`-valued cyclic objects). -/
abbrev CyclicSet : Type (u + 1) := CyclicObject (Type u)

namespace CyclicObject

/-- Two morphisms of cyclic objects are equal when their underlying morphisms of duplicial
objects agree. -/
@[ext] theorem hom_ext {C : Type u} [Category.{v} C] {X Y : CyclicObject C} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := InducedCategory.hom_ext h

/-- Constructor for morphisms in `CyclicObject C` from morphisms of underlying duplicial
objects. -/
@[simps!, implicit_reducible]
def homMk {C : Type u} [Category.{v} C] {X Y : CyclicObject C} (f : X.1 ⟶ Y.1) : X ⟶ Y :=
  InducedCategory.homMk f

/-- Constructor for isomorphisms in `CyclicObject C` from isomorphisms of underlying duplicial
objects. -/
@[simps!]
def isoMk {C : Type u} [Category.{v} C] {X Y : CyclicObject C} (e : X.1 ≅ Y.1) : X ≅ Y :=
  InducedCategory.isoMk e

/-- Fully faithful forgetful functor from cyclic objects to duplicial objects. -/
@[simps!, implicit_reducible]
def inclusion (C : Type u) [Category.{v} C] : CyclicObject C ⥤ DuplicialObject C :=
  inducedFunctor Subtype.val

instance instFullInclusion (C : Type u) [Category.{v} C] : (inclusion C).Full :=
  InducedCategory.full Subtype.val

instance instFaithfulInclusion (C : Type u) [Category.{v} C] : (inclusion C).Faithful :=
  InducedCategory.faithful Subtype.val

/-- Forgetful functor from cyclic objects to simplicial objects. -/
def toSimplicialObject (C : Type u) [Category.{v} C] : CyclicObject C ⥤ SimplicialObject C :=
  inclusion C ⋙ DuplicialObject.forgetToSimplicialObject C

instance instFaithfulToSimplicialObject (C : Type u) [Category.{v} C] :
    (toSimplicialObject C).Faithful :=
  Functor.Faithful.comp (inclusion C) (DuplicialObject.forgetToSimplicialObject C)

/-- Canonical lift of any cyclic object to a `ParacyclicObject C`, using automatic invertibility
of `X.1.t n` (`DuplicialObject.isIso_t_of_isCyclic`). -/
noncomputable def toParacyclicObject {C : Type u} [Category.{v} C] (X : CyclicObject C) :
    ParacyclicObject C :=
  let _ : ∀ n, IsIso (X.1.t n) := DuplicialObject.isIso_t_of_isCyclic X.1 X.2
  X.1.toParacyclicObject

/-- Constant cyclic object functor `C ⥤ CyclicObject C`. -/
def const (C : Type u) [Category.{v} C] : C ⥤ CyclicObject C where
  obj X := ⟨(DuplicialObject.const C).obj X, DuplicialObject.isCyclic_const X⟩
  map f := homMk ((DuplicialObject.const C).map f)

instance instInhabited (C : Type u) [Inhabited C] [Category.{v} C] : Inhabited (CyclicObject C) :=
  ⟨(const C).obj default⟩

end CyclicObject

namespace CyclicSet

/-- Fully faithful forgetful functor from cyclic sets to duplicial sets. -/
def inclusion : CyclicSet.{u} ⥤ DuplicialSet.{u} := CyclicObject.inclusion (Type u)

/-- Forgetful functor from cyclic sets to simplicial sets. -/
def toSSet : CyclicSet.{u} ⥤ SSet.{u} := CyclicObject.toSimplicialObject (Type u)

/-- The constant cyclic set on a type `A : Type u`. -/
def const (A : Type u) : CyclicSet.{u} := (CyclicObject.const (Type u)).obj A

/-- Connes's standard cyclic `m`-simplex `Λ[m]` as a cyclic set. -/
def stdCyclic (m : ℕ) : CyclicSet.{0} :=
  ⟨DuplicialSet.stdCyclic m, DuplicialSet.isCyclic_stdCyclic m⟩

instance instInhabited : Inhabited CyclicSet.{u} := ⟨const PUnit⟩

end CyclicSet

end CategoryTheory
