/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplexCategory.Paracyclic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

import Mathlib.Tactic.Ring

/-!
# Paracyclic Objects and Paracyclic Sets

Contravariant functors out of the skeletal paracyclic category `ParacyclicCategory`, their
faithful forgetful restriction to simplicial objects/sets, face/degeneracy/invertible cyclic-shift
operators and relations, universal presentation (`ParacyclicObject.mk`, `ParacyclicSet.mk`),
the cyclic condition (`ParacyclicObject.IsCyclic`, `ParacyclicSet.isCyclic_iff`), and positive and
negative paracyclic witnesses.

## Main declarations

* `CategoryTheory.ParacyclicObject`, `CategoryTheory.ParacyclicSet`: `ParacyclicCategoryᵒᵖ ⥤ C`
  and `ParacyclicCategoryᵒᵖ ⥤ Type u`.
* `CategoryTheory.ParacyclicObject.toSimplicialObject`, `CategoryTheory.ParacyclicSet.toSSet`:
  faithful forgetful functors to simplicial objects and simplicial sets.
* `CategoryTheory.ParacyclicObject.d`, `.s`, `.t`, `.tIso`: face, degeneracy, and invertible
  cyclic-shift operators with simplicial, paracyclic, and naturality identities.
* `CategoryTheory.ParacyclicObject.mk`, `CategoryTheory.ParacyclicSet.mk`: universal constructors
  with evaluation lemmas (`mk_obj`, `mk_d`, `mk_s`, `mk_t`, `mk_tIso`) and `mk_unique`/`mk_eta`.
* `CategoryTheory.ParacyclicObject.IsCyclic`, `CategoryTheory.ParacyclicSet.isCyclic_iff`,
  `CategoryTheory.ParacyclicObject.const`, `CategoryTheory.ParacyclicSet.stdCyclic`,
  `CategoryTheory.ParacyclicCategory.yoneda`, `CategoryTheory.ParacyclicSet.not_isCyclic_yoneda`:
  cyclic condition, invariance, and canonical witnesses.
-/

@[expose] public section

universe v u

open Opposite Simplicial

namespace CategoryTheory

/-- A paracyclic object in a category `C` is a contravariant functor `ParacyclicCategoryᵒᵖ ⥤ C`,
encoding a simplicial object together with invertible cyclic-shift automorphisms `t_n`. -/
abbrev ParacyclicObject (C : Type u) [Category.{v} C] : Type max u v := ParacyclicCategoryᵒᵖ ⥤ C

/-- A paracyclic set is a `Type u`-valued presheaf on `ParacyclicCategory`. -/
abbrev ParacyclicSet : Type (u + 1) := ParacyclicObject (Type u)

namespace ParacyclicObject

/-! ### Extensionality and Restriction to Simplicial Objects -/

/-- Two morphisms of paracyclic objects are equal when their components at every object agree. -/
theorem hom_ext {C : Type u} [Category.{v} C] {X Y : ParacyclicObject C} {f g : X ⟶ Y}
    (h : ∀ n : ParacyclicCategoryᵒᵖ, f.app n = g.app n) : f = g := NatTrans.ext (funext h)

/-- Two morphisms of paracyclic objects are equal when their components at `op (mk n)` agree
for all `n : ℕ`. -/
theorem hom_ext_mk {C : Type u} [Category.{v} C] {X Y : ParacyclicObject C} {f g : X ⟶ Y}
    (h : ∀ n : ℕ, f.app (op (ParacyclicCategory.mk n)) = g.app (op (ParacyclicCategory.mk n))) :
    f = g := hom_ext fun n ↦ by obtain ⟨⟨k⟩⟩ := n; exact h k

/-- Forgetful functor from paracyclic objects to simplicial objects induced by whiskering on the
left with `ParacyclicCategory.toParacyclic.op`. -/
def toSimplicialObject (C : Type u) [Category.{v} C] : ParacyclicObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ ParacyclicCategoryᵒᵖ C).obj
    ParacyclicCategory.toParacyclic.op

/-- Definitional formula for `ParacyclicObject.toSimplicialObject`. -/
theorem toSimplicialObject_def (C : Type u) [Category.{v} C] :
    toSimplicialObject C = (Functor.whiskeringLeft SimplexCategoryᵒᵖ ParacyclicCategoryᵒᵖ C).obj
      ParacyclicCategory.toParacyclic.op := rfl

@[simp, grind =] theorem toSimplicialObject_obj_obj {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) (n : SimplexCategoryᵒᵖ) :
    ((toSimplicialObject C).obj X).obj n = X.obj (op (ParacyclicCategory.mk n.unop.len)) := rfl

@[simp, grind =] theorem toSimplicialObject_obj_map {C : Type u} [Category.{v} C]
    (X : ParacyclicObject C) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((toSimplicialObject C).obj X).map f =
      X.map (ParacyclicCategory.toParacyclic.map f.unop).op := rfl

@[simp, grind =] theorem toSimplicialObject_map_app {C : Type u} [Category.{v} C]
    {X Y : ParacyclicObject C} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    ((toSimplicialObject C).map f).app n = f.app (op (ParacyclicCategory.mk n.unop.len)) := rfl

/-- `ParacyclicObject.toSimplicialObject C` is faithful because `toParacyclic` is surjective on
objects. -/
instance instFaithfulToSimplicialObject (C : Type u) [Category.{v} C] :
    (toSimplicialObject C).Faithful where
  map_injective {_ _} _ _ h := hom_ext_mk fun n ↦ NatTrans.congr_app h (op ⦋n⦌)

/-! ### Face, Degeneracy, and Cyclic-Shift Operators -/

section Operators

variable {C : Type u} [Category.{v} C] (X : ParacyclicObject C)

/-- The `i`-th face morphism `X_{n+1} ⟶ X_n` of a paracyclic object `X`. -/
def d {n : ℕ} (i : Fin (n + 2)) :
    X.obj (op (ParacyclicCategory.mk (n + 1))) ⟶ X.obj (op (ParacyclicCategory.mk n)) :=
  X.map (ParacyclicCategory.δ i).op

/-- Definitional formula for `ParacyclicObject.d`. -/
theorem d_def {n : ℕ} (i : Fin (n + 2)) : X.d i = X.map (ParacyclicCategory.δ i).op := rfl

/-- The `i`-th degeneracy morphism `X_n ⟶ X_{n+1}` of a paracyclic object `X`. -/
def s {n : ℕ} (i : Fin (n + 1)) :
    X.obj (op (ParacyclicCategory.mk n)) ⟶ X.obj (op (ParacyclicCategory.mk (n + 1))) :=
  X.map (ParacyclicCategory.σ i).op

/-- Definitional formula for `ParacyclicObject.s`. -/
theorem s_def {n : ℕ} (i : Fin (n + 1)) : X.s i = X.map (ParacyclicCategory.σ i).op := rfl

/-- The cyclic-shift endomorphism `t_n : X_n ⟶ X_n` of a paracyclic object `X`. -/
def t (n : ℕ) :
    X.obj (op (ParacyclicCategory.mk n)) ⟶ X.obj (op (ParacyclicCategory.mk n)) :=
  X.map (ParacyclicCategory.τ n).hom.op

/-- Definitional formula for `ParacyclicObject.t`. -/
theorem t_def (n : ℕ) : X.t n = X.map (ParacyclicCategory.τ n).hom.op := rfl

/-- The cyclic-shift automorphism `tIso n : X_n ≅ X_n` of a paracyclic object `X`. -/
def tIso (n : ℕ) :
    X.obj (op (ParacyclicCategory.mk n)) ≅ X.obj (op (ParacyclicCategory.mk n)) :=
  X.mapIso (ParacyclicCategory.τ n).op

/-- Definitional formula for `ParacyclicObject.tIso`. -/
theorem tIso_def (n : ℕ) : X.tIso n = X.mapIso (ParacyclicCategory.τ n).op := rfl

@[simp, grind =] theorem tIso_hom (n : ℕ) : (X.tIso n).hom = X.t n := rfl

@[reassoc (attr := simp)]
theorem t_comp_tIso_inv (n : ℕ) : X.t n ≫ (X.tIso n).inv = 𝟙 _ := (X.tIso n).hom_inv_id

@[reassoc (attr := simp)]
theorem tIso_inv_comp_t (n : ℕ) : (X.tIso n).inv ≫ X.t n = 𝟙 _ := (X.tIso n).inv_hom_id

@[simp, grind =]
theorem toSimplicialObject_obj_δ {n : ℕ} (i : Fin (n + 2)) :
    ((toSimplicialObject C).obj X).δ i = X.d i := by
  rw [SimplicialObject.δ_def, d_def, toSimplicialObject_obj_map, Quiver.Hom.unop_op,
    ParacyclicCategory.toParacyclic_map_δ]; rfl

@[simp, grind =]
theorem toSimplicialObject_obj_σ {n : ℕ} (i : Fin (n + 1)) :
    ((toSimplicialObject C).obj X).σ i = X.s i := by
  rw [SimplicialObject.σ_def, s_def, toSimplicialObject_obj_map, Quiver.Hom.unop_op,
    ParacyclicCategory.toParacyclic_map_σ]; rfl

/-- First contravariant simplicial identity on a paracyclic object. -/
@[reassoc] theorem d_comp_d {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    X.d j.succ ≫ X.d i = X.d i.castSucc ≫ X.d j := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_δ] using
    ((toSimplicialObject C).obj X).δ_comp_δ H

/-- Second contravariant simplicial identity on a paracyclic object. -/
@[reassoc] theorem d_comp_s_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    X.s j.succ ≫ X.d i.castSucc = X.d i ≫ X.s j := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_δ, toSimplicialObject_obj_σ] using
    ((toSimplicialObject C).obj X).δ_comp_σ_of_le H

/-- First section–retraction simplicial identity on a paracyclic object. -/
@[reassoc (attr := simp)] theorem d_comp_s_self {n : ℕ} {i : Fin (n + 1)} :
    X.s i ≫ X.d i.castSucc = 𝟙 _ := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_δ, toSimplicialObject_obj_σ] using
    ((toSimplicialObject C).obj X).δ_comp_σ_self (i := i)

/-- Second section–retraction simplicial identity on a paracyclic object. -/
@[reassoc (attr := simp)] theorem d_comp_s_succ {n : ℕ} {i : Fin (n + 1)} :
    X.s i ≫ X.d i.succ = 𝟙 _ := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_δ, toSimplicialObject_obj_σ] using
    ((toSimplicialObject C).obj X).δ_comp_σ_succ (i := i)

/-- Fourth contravariant simplicial identity on a paracyclic object. -/
@[reassoc] theorem d_comp_s_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    X.s j.castSucc ≫ X.d i.succ = X.d i ≫ X.s j := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_δ, toSimplicialObject_obj_σ] using
    ((toSimplicialObject C).obj X).δ_comp_σ_of_gt H

/-- Fifth contravariant simplicial identity on a paracyclic object. -/
@[reassoc] theorem s_comp_s {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    X.s j ≫ X.s i.castSucc = X.s i ≫ X.s j.succ := by
  simpa only [toSimplicialObject_obj_obj, toSimplicialObject_obj_σ] using
    ((toSimplicialObject C).obj X).σ_comp_σ H

/-- First contravariant paracyclic relation (`Fin.succ` form). -/
@[reassoc] theorem t_succ_comp_d_succ {n : ℕ} (i : Fin (n + 1)) :
    X.t (n + 1) ≫ X.d i.succ = X.d i.castSucc ≫ X.t n := by
  rw [t_def, d_def, d_def, t_def, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
    ParacyclicCategory.δ_succ_comp_τ]

/-- First contravariant paracyclic relation (`0 < i.val` form). -/
@[reassoc] theorem t_succ_comp_d_of_pos {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    X.t (n + 1) ≫ X.d i = X.d (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc ≫ X.t n := by
  rw [t_def, d_def, d_def, t_def, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
    ParacyclicCategory.δ_comp_τ_of_pos i hi]

/-- Second contravariant paracyclic relation. -/
@[reassoc] theorem t_succ_comp_d_zero (n : ℕ) : X.t (n + 1) ≫ X.d 0 = X.d (Fin.last (n + 1)) := by
  rw [t_def, d_def, d_def, ← X.map_comp, ← op_comp, ParacyclicCategory.δ_zero_comp_τ]

/-- Third contravariant paracyclic relation (`Fin.succ` form). -/
@[reassoc] theorem t_comp_s_succ {n : ℕ} (i : Fin n) :
    X.t n ≫ X.s i.succ = X.s i.castSucc ≫ X.t (n + 1) := by
  rw [t_def, s_def, s_def, t_def, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
    ParacyclicCategory.σ_succ_comp_τ]

/-- Third contravariant paracyclic relation (`0 < i.val` form). -/
@[reassoc] theorem t_comp_s_of_pos {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val) :
    X.t n ≫ X.s i = X.s (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc ≫ X.t (n + 1) := by
  rw [t_def, s_def, s_def, t_def, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
    ParacyclicCategory.σ_comp_τ_of_pos i hi]

/-- Fourth contravariant paracyclic relation. -/
@[reassoc] theorem t_comp_s_zero (n : ℕ) :
    X.t n ≫ X.s 0 = X.s (Fin.last n) ≫ X.t (n + 1) ≫ X.t (n + 1) := by
  rw [t_def, s_def, s_def, t_def, ← X.map_comp, ← X.map_comp, ← X.map_comp,
    ← op_comp, ← op_comp, ← op_comp, ParacyclicCategory.σ_zero_comp_τ]

end Operators

section Naturality

variable {C : Type u} [Category.{v} C] {X Y : ParacyclicObject C} (f : X ⟶ Y)

@[reassoc (attr := simp)] theorem d_naturality {n : ℕ} (i : Fin (n + 2)) :
    X.d i ≫ f.app (op (ParacyclicCategory.mk n)) =
      f.app (op (ParacyclicCategory.mk (n + 1))) ≫ Y.d i := f.naturality (ParacyclicCategory.δ i).op

@[reassoc (attr := simp)] theorem s_naturality {n : ℕ} (i : Fin (n + 1)) :
    X.s i ≫ f.app (op (ParacyclicCategory.mk (n + 1))) =
      f.app (op (ParacyclicCategory.mk n)) ≫ Y.s i := f.naturality (ParacyclicCategory.σ i).op

@[reassoc (attr := simp)] theorem t_naturality (n : ℕ) :
    X.t n ≫ f.app (op (ParacyclicCategory.mk n)) =
      f.app (op (ParacyclicCategory.mk n)) ≫ Y.t n := f.naturality (ParacyclicCategory.τ n).hom.op

end Naturality

/-! ### Universal Construction of Paracyclic Objects -/

section Mk

variable {C : Type u} [Category.{v} C]

private lemma eqToHom_op_unop {a b : C} (h : a = b) :
    (eqToHom (congrArg op h)).unop = eqToHom h.symm := by subst h; rfl

private lemma eqToHom_op_symm_unop {a b : C} (h : a = b) :
    (eqToHom (congrArg op h).symm).unop = eqToHom h := by subst h; rfl

/-- Universal constructor building a `ParacyclicObject C` from objects `X : ℕ → C`, face
morphisms `d`, degeneracy morphisms `s`, and cyclic automorphisms `t : ∀ n, X n ≅ X n`
satisfying the six contravariant simplicial identities and the four contravariant paracyclic
relations, via `ParacyclicCategory.lift` on `Cᵒᵖ`. -/
noncomputable def mk
    (X : ℕ → C) (d : ∀ {n : ℕ}, Fin (n + 2) → (X (n + 1) ⟶ X n))
    (s : ∀ {n : ℕ}, Fin (n + 1) → (X n ⟶ X (n + 1))) (t : ∀ n : ℕ, X n ≅ X n)
    (hd_d : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → d j.succ ≫ d i = d i.castSucc ≫ d j)
    (hd_s_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      s j.succ ≫ d i.castSucc = d i ≫ s j)
    (hd_s_self : ∀ {n : ℕ} {i : Fin (n + 1)}, s i ≫ d i.castSucc = 𝟙 (X n))
    (hd_s_succ : ∀ {n : ℕ} {i : Fin (n + 1)}, s i ≫ d i.succ = 𝟙 (X n))
    (hd_s_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      s j.castSucc ≫ d i.succ = d i ≫ s j)
    (hs_s : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → s j ≫ s i.castSucc = s i ≫ s j.succ)
    (ht_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)),
      (t (n + 1)).hom ≫ d i.succ = d i.castSucc ≫ (t n).hom)
    (ht_d_zero : ∀ n : ℕ, (t (n + 1)).hom ≫ d 0 = d (Fin.last (n + 1)))
    (ht_s_succ : ∀ {n : ℕ} (i : Fin n), (t n).hom ≫ s i.succ = s i.castSucc ≫ (t (n + 1)).hom)
    (ht_s_zero : ∀ n : ℕ,
      (t n).hom ≫ s 0 = s (Fin.last n) ≫ (t (n + 1)).hom ≫ (t (n + 1)).hom) :
    ParacyclicObject C :=
  (ParacyclicCategory.lift (fun n ↦ op (X n)) (fun i ↦ (d i).op)
    (fun i ↦ (s i).op) (fun n ↦ (t n).op)
    (fun h ↦ Quiver.Hom.unop_inj (hd_d h)) (fun h ↦ Quiver.Hom.unop_inj (hd_s_le h))
    (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_self (n := n) (i := i)))
    (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_succ (n := n) (i := i)))
    (fun h ↦ Quiver.Hom.unop_inj (hd_s_gt h)) (fun h ↦ Quiver.Hom.unop_inj (hs_s h))
    (fun {n} i hi ↦ Quiver.Hom.unop_inj (by
      have h := ht_d_succ (i.pred (Fin.pos_iff_ne_zero.mp hi)); rwa [Fin.succ_pred] at h))
    (fun n ↦ Quiver.Hom.unop_inj (ht_d_zero n))
    (fun {n} i hi ↦ Quiver.Hom.unop_inj (by
      have h := ht_s_succ (i.pred (Fin.pos_iff_ne_zero.mp hi)); rwa [Fin.succ_pred] at h))
    (fun n ↦ Quiver.Hom.unop_inj (ht_s_zero n))).leftOp

section MkLemmas

variable (X : ℕ → C) (d : ∀ {n : ℕ}, Fin (n + 2) → (X (n + 1) ⟶ X n))
  (s : ∀ {n : ℕ}, Fin (n + 1) → (X n ⟶ X (n + 1))) (t : ∀ n : ℕ, X n ≅ X n)
  (hd_d : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → d j.succ ≫ d i = d i.castSucc ≫ d j)
  (hd_s_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
    s j.succ ≫ d i.castSucc = d i ≫ s j)
  (hd_s_self : ∀ {n : ℕ} {i : Fin (n + 1)}, s i ≫ d i.castSucc = 𝟙 (X n))
  (hd_s_succ : ∀ {n : ℕ} {i : Fin (n + 1)}, s i ≫ d i.succ = 𝟙 (X n))
  (hd_s_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
    s j.castSucc ≫ d i.succ = d i ≫ s j)
  (hs_s : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → s j ≫ s i.castSucc = s i ≫ s j.succ)
  (ht_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)),
    (t (n + 1)).hom ≫ d i.succ = d i.castSucc ≫ (t n).hom)
  (ht_d_zero : ∀ n : ℕ, (t (n + 1)).hom ≫ d 0 = d (Fin.last (n + 1)))
  (ht_s_succ : ∀ {n : ℕ} (i : Fin n), (t n).hom ≫ s i.succ = s i.castSucc ≫ (t (n + 1)).hom)
  (ht_s_zero : ∀ n : ℕ,
    (t n).hom ≫ s 0 = s (Fin.last n) ≫ (t (n + 1)).hom ≫ (t (n + 1)).hom)

@[simp, grind =] theorem mk_obj (n : ℕ) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).obj (op (ParacyclicCategory.mk n)) = X n := rfl

private lemma mk_lift_eval :
    (∀ {n : ℕ} (i : Fin (n + 2)), (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).d i = d i) ∧
    (∀ {n : ℕ} (i : Fin (n + 1)), (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).s i = s i) ∧
    (∀ n : ℕ, (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).t n = (t n).hom) := by
  have h7 : ∀ {n : ℕ} (j : Fin (n + 2)) (hj : 0 < j.val), (d j).op ≫ (t (n + 1)).op.hom =
      (t n).op.hom ≫ (d (j.pred (Fin.pos_iff_ne_zero.mp hj)).castSucc).op :=
    fun j hj ↦ Quiver.Hom.unop_inj <| by
      have h := ht_d_succ (j.pred (Fin.pos_iff_ne_zero.mp hj)); rwa [Fin.succ_pred] at h
  have h9 : ∀ {n : ℕ} (j : Fin (n + 1)) (hj : 0 < j.val), (s j).op ≫ (t n).op.hom =
      (t (n + 1)).op.hom ≫ (s (j.pred (Fin.pos_iff_ne_zero.mp hj)).castSucc).op :=
    fun j hj ↦ Quiver.Hom.unop_inj <| by
      have h := ht_s_succ (j.pred (Fin.pos_iff_ne_zero.mp hj)); rwa [Fin.succ_pred] at h
  exact ⟨fun i ↦ congrArg Quiver.Hom.unop (ParacyclicCategory.lift_map_δ
      (fun n ↦ op (X n)) (fun i ↦ (d i).op) (fun i ↦ (s i).op) (fun n ↦ (t n).op)
      (fun h ↦ Quiver.Hom.unop_inj (hd_d h)) (fun h ↦ Quiver.Hom.unop_inj (hd_s_le h))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_self (n := n) (i := i)))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_succ (n := n) (i := i)))
      (fun h ↦ Quiver.Hom.unop_inj (hd_s_gt h)) (fun h ↦ Quiver.Hom.unop_inj (hs_s h))
      h7 (fun n ↦ Quiver.Hom.unop_inj (ht_d_zero n)) h9 (fun n ↦ Quiver.Hom.unop_inj (ht_s_zero n))
      i),
    fun i ↦ congrArg Quiver.Hom.unop (ParacyclicCategory.lift_map_σ
      (fun n ↦ op (X n)) (fun i ↦ (d i).op) (fun i ↦ (s i).op) (fun n ↦ (t n).op)
      (fun h ↦ Quiver.Hom.unop_inj (hd_d h)) (fun h ↦ Quiver.Hom.unop_inj (hd_s_le h))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_self (n := n) (i := i)))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_succ (n := n) (i := i)))
      (fun h ↦ Quiver.Hom.unop_inj (hd_s_gt h)) (fun h ↦ Quiver.Hom.unop_inj (hs_s h))
      h7 (fun n ↦ Quiver.Hom.unop_inj (ht_d_zero n)) h9 (fun n ↦ Quiver.Hom.unop_inj (ht_s_zero n))
      i),
    fun n ↦ congrArg Quiver.Hom.unop (ParacyclicCategory.lift_map_τ
      (fun n ↦ op (X n)) (fun i ↦ (d i).op) (fun i ↦ (s i).op) (fun n ↦ (t n).op)
      (fun h ↦ Quiver.Hom.unop_inj (hd_d h)) (fun h ↦ Quiver.Hom.unop_inj (hd_s_le h))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_self (n := n) (i := i)))
      (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_succ (n := n) (i := i)))
      (fun h ↦ Quiver.Hom.unop_inj (hd_s_gt h)) (fun h ↦ Quiver.Hom.unop_inj (hs_s h))
      h7 (fun n ↦ Quiver.Hom.unop_inj (ht_d_zero n)) h9 (fun n ↦ Quiver.Hom.unop_inj (ht_s_zero n))
      n)⟩

@[simp, grind =] theorem mk_d {n : ℕ} (i : Fin (n + 2)) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).d i = d i :=
  (mk_lift_eval X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
    ht_d_succ ht_d_zero ht_s_succ ht_s_zero).1 i

@[simp, grind =] theorem mk_s {n : ℕ} (i : Fin (n + 1)) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).s i = s i :=
  (mk_lift_eval X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
    ht_d_succ ht_d_zero ht_s_succ ht_s_zero).2.1 i

@[simp, grind =] theorem mk_t (n : ℕ) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).t n = (t n).hom :=
  (mk_lift_eval X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
    ht_d_succ ht_d_zero ht_s_succ ht_s_zero).2.2 n

@[simp, grind =] theorem mk_tIso (n : ℕ) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).tIso n = t n :=
  Iso.ext (mk_t X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
    ht_d_succ ht_d_zero ht_s_succ ht_s_zero n)

/-- Strict uniqueness for `ParacyclicObject.mk`: any paracyclic object `Y` agreeing with
`(X, d, s, t)` on objects and generators equals `mk X d s t ...`. -/
theorem mk_unique (Y : ParacyclicObject C)
    (hObj : ∀ n : ℕ, Y.obj (op (ParacyclicCategory.mk n)) = X n)
    (hd : ∀ {n : ℕ} (i : Fin (n + 2)),
      Y.d i = eqToHom (hObj (n + 1)) ≫ d i ≫ eqToHom (hObj n).symm)
    (hs : ∀ {n : ℕ} (i : Fin (n + 1)),
      Y.s i = eqToHom (hObj n) ≫ s i ≫ eqToHom (hObj (n + 1)).symm)
    (ht : ∀ n : ℕ,
      Y.t n = eqToHom (hObj n) ≫ (t n).hom ≫ eqToHom (hObj n).symm) :
    Y = mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero := by
  have hco := ParacyclicCategory.lift_unique
    (fun n ↦ op (X n)) (fun i ↦ (d i).op) (fun i ↦ (s i).op) (fun n ↦ (t n).op)
    (fun h ↦ Quiver.Hom.unop_inj (hd_d h)) (fun h ↦ Quiver.Hom.unop_inj (hd_s_le h))
    (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_self (n := n) (i := i)))
    (fun {n} {i} ↦ Quiver.Hom.unop_inj (hd_s_succ (n := n) (i := i)))
    (fun h ↦ Quiver.Hom.unop_inj (hd_s_gt h)) (fun h ↦ Quiver.Hom.unop_inj (hs_s h))
    (fun j hj ↦ Quiver.Hom.unop_inj (by
      have h := ht_d_succ (j.pred (Fin.pos_iff_ne_zero.mp hj)); rwa [Fin.succ_pred] at h))
    (fun n ↦ Quiver.Hom.unop_inj (ht_d_zero n))
    (fun j hj ↦ Quiver.Hom.unop_inj (by
      have h := ht_s_succ (j.pred (Fin.pos_iff_ne_zero.mp hj)); rwa [Fin.succ_pred] at h))
    (fun n ↦ Quiver.Hom.unop_inj (ht_s_zero n))
    Y.rightOp (fun n ↦ congrArg op (hObj n))
    (fun {n} i ↦ Quiver.Hom.unop_inj <| by
      simp only [Functor.rightOp_map, Quiver.Hom.unop_op, unop_comp, Category.assoc]
      rw [eqToHom_op_symm_unop (hObj (n + 1)), eqToHom_op_unop (hObj n)]; exact hd i)
    (fun {n} i ↦ Quiver.Hom.unop_inj <| by
      simp only [Functor.rightOp_map, Quiver.Hom.unop_op, unop_comp, Category.assoc]
      rw [eqToHom_op_symm_unop (hObj n), eqToHom_op_unop (hObj (n + 1))]; exact hs i)
    (fun n ↦ Quiver.Hom.unop_inj <| by
      simp only [Functor.rightOp_map, Quiver.Hom.unop_op, unop_comp, Iso.op_hom, Category.assoc]
      rw [eqToHom_op_symm_unop (hObj n), eqToHom_op_unop (hObj n)]; exact ht n)
  exact (congrArg Functor.leftOp hco : _)

end MkLemmas

end Mk

/-- Every paracyclic object `X` is canonically reconstructed by `ParacyclicObject.mk` from its own
object sequence, face morphisms, degeneracy morphisms, and cyclic-shift automorphisms. -/
theorem mk_eta {C : Type u} [Category.{v} C] (X : ParacyclicObject C) :
    mk (fun n ↦ X.obj (op (ParacyclicCategory.mk n)))
      X.d X.s X.tIso
      X.d_comp_d X.d_comp_s_of_le X.d_comp_s_self X.d_comp_s_succ X.d_comp_s_of_gt X.s_comp_s
      X.t_succ_comp_d_succ X.t_succ_comp_d_zero X.t_comp_s_succ X.t_comp_s_zero = X :=
  (mk_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ X (fun _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

/-! ### Cyclic Condition and Constant Paracyclic Objects -/

section Cyclic

variable {C : Type u} [Category.{v} C]

/-- A paracyclic object `X` is cyclic if for every `n : ℕ`, the `(n + 1)`-st power of the
cyclic shift automorphism `X.tIso n` is the identity automorphism. -/
def IsCyclic (X : ParacyclicObject C) : Prop := ∀ n : ℕ, (Aut.of (X.tIso n)) ^ (n + 1) = 1

/-- Definitional characterization of `ParacyclicObject.IsCyclic`. -/
theorem isCyclic_def (X : ParacyclicObject C) :
    X.IsCyclic ↔ ∀ n : ℕ, (Aut.of (X.tIso n)) ^ (n + 1) = 1 := Iff.rfl

private lemma tIso_pow_asIso_hom (X : ParacyclicObject C) (n k : ℕ) :
    ((Aut.of (X.tIso n) ^ k).asIso).hom =
      X.map (ParacyclicCategory.τPow n (k : ℤ)).hom.op := by
  induction k with
  | zero =>
    rw [pow_zero, Aut.one_asIso, Iso.refl_hom, Nat.cast_zero, ParacyclicCategory.τPow_zero,
      Iso.refl_hom, op_id, X.map_id]
  | succ k ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, tIso_hom, ih, t_def, ← X.map_comp, ← op_comp,
      ParacyclicCategory.τ_def, ParacyclicCategory.τPow_hom_comp]; rfl

/-- A paracyclic object `X` is cyclic if and only if
`X.map (ParacyclicCategory.τPow n ((n : ℤ) + 1)).hom.op = 𝟙 _` for every `n : ℕ`. -/
theorem isCyclic_iff_τPow (X : ParacyclicObject C) :
    X.IsCyclic ↔
      ∀ n : ℕ, X.map (ParacyclicCategory.τPow n ((n : ℤ) + 1)).hom.op =
        𝟙 (X.obj (op (ParacyclicCategory.mk n))) := by
  refine forall_congr' fun n ↦ ?_
  rw [Aut.ext_iff, Iso.ext_iff, Aut.one_asIso, Iso.refl_hom, tIso_pow_asIso_hom, Nat.cast_succ]

/-- Cyclicness is invariant under isomorphism of paracyclic objects. -/
theorem isCyclic_of_iso {X Y : ParacyclicObject C} (e : X ≅ Y) (hX : X.IsCyclic) :
    Y.IsCyclic := by
  intro n; let φ := e.app (op (ParacyclicCategory.mk n))
  have hnat : X.t n ≫ φ.hom = φ.hom ≫ Y.t n := t_naturality e.hom n
  have hconj : Aut.autMulEquivOfIso φ (Aut.of (X.tIso n)) = Aut.of (Y.tIso n) := by
    ext; change φ.inv ≫ (X.tIso n).hom ≫ φ.hom = (Y.tIso n).hom
    rw [tIso_hom, tIso_hom, hnat, ← Category.assoc, φ.inv_hom_id, Category.id_comp]
  rw [← hconj, ← map_pow, hX n, map_one]

/-- Isomorphic paracyclic objects are simultaneously cyclic or non-cyclic. -/
theorem isCyclic_iff_of_iso {X Y : ParacyclicObject C} (e : X ≅ Y) : X.IsCyclic ↔ Y.IsCyclic :=
  ⟨isCyclic_of_iso e, isCyclic_of_iso e.symm⟩

/-- Post-composing a cyclic paracyclic object with any functor preserves the cyclic condition. -/
theorem isCyclic_whiskeringRight {D : Type*} [Category* D] (F : C ⥤ D)
    {X : ParacyclicObject C} (hX : X.IsCyclic) :
    IsCyclic (((Functor.whiskeringRight ParacyclicCategoryᵒᵖ C D).obj F).obj X) := by
  intro n
  let Y : ParacyclicObject D := ((Functor.whiskeringRight ParacyclicCategoryᵒᵖ C D).obj F).obj X
  have hmap : F.mapAut (X.obj (op (ParacyclicCategory.mk n))) (Aut.of (X.tIso n)) =
      Aut.of (Y.tIso n) := by ext; rfl
  rw [← hmap, ← map_pow, hX n, map_one]

end Cyclic

/-- Constant paracyclic object functor `C ⥤ ParacyclicObject C`. -/
def const (C : Type u) [Category.{v} C] : C ⥤ ParacyclicObject C :=
  Functor.const ParacyclicCategoryᵒᵖ

@[simp, grind =] theorem const_obj_obj {C : Type u} [Category.{v} C] (X : C)
    (n : ParacyclicCategoryᵒᵖ) : ((const C).obj X).obj n = X := rfl

@[simp, grind =] theorem const_obj_t {C : Type u} [Category.{v} C] (X : C) (n : ℕ) :
    ((const C).obj X).t n = 𝟙 X := rfl

@[simp, grind =] theorem const_obj_tIso {C : Type u} [Category.{v} C] (X : C) (n : ℕ) :
    ((const C).obj X).tIso n = Iso.refl X := rfl

/-- Every constant paracyclic object is cyclic. -/
theorem isCyclic_const {C : Type u} [Category.{v} C] (X : C) : ((const C).obj X).IsCyclic :=
  fun n ↦ by change (1 : Aut X) ^ (n + 1) = 1; exact one_pow (n + 1)

end ParacyclicObject

/-! ### Paracyclic Sets -/

namespace ParacyclicSet

/-- Two morphisms of paracyclic sets are equal when their components at every object agree. -/
theorem hom_ext {X Y : ParacyclicSet.{u}} {f g : X ⟶ Y}
    (h : ∀ n : ParacyclicCategoryᵒᵖ, f.app n = g.app n) : f = g := ParacyclicObject.hom_ext h

/-- Forgetful functor from paracyclic sets to simplicial sets. -/
def toSSet : ParacyclicSet.{u} ⥤ SSet.{u} := ParacyclicObject.toSimplicialObject (Type u)

/-- Definitional formula for `ParacyclicSet.toSSet`. -/
theorem toSSet_def : toSSet.{u} = ParacyclicObject.toSimplicialObject (Type u) := rfl

@[simp, grind =] theorem toSSet_obj_obj (X : ParacyclicSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj X).obj n = X.obj (op (ParacyclicCategory.mk n.unop.len)) := rfl

@[simp, grind =] theorem toSSet_obj_map (X : ParacyclicSet.{u})
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (toSSet.obj X).map f = X.map (ParacyclicCategory.toParacyclic.map f.unop).op := rfl

@[simp, grind =] theorem toSSet_map_app {X Y : ParacyclicSet.{u}} (f : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) :
    (toSSet.map f).app n = f.app (op (ParacyclicCategory.mk n.unop.len)) := rfl

@[simp, grind =] theorem toSSet_obj_δ (X : ParacyclicSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    (toSSet.obj X).δ i = X.d i := ParacyclicObject.toSimplicialObject_obj_δ X i

@[simp, grind =] theorem toSSet_obj_σ (X : ParacyclicSet.{u}) {n : ℕ} (i : Fin (n + 1)) :
    (toSSet.obj X).σ i = X.s i := ParacyclicObject.toSimplicialObject_obj_σ X i

/-- `ParacyclicSet.toSSet` is faithful. -/
instance instFaithfulToSSet : toSSet.{u}.Faithful :=
  ParacyclicObject.instFaithfulToSimplicialObject (Type u)

section Mk

/-- Universal constructor building a `ParacyclicSet.{u}` from sets `X : ℕ → Type u`, face maps
`d`, degeneracy maps `s`, and cyclic bijections `t : ∀ n, X n ≃ X n` satisfying the six simplicial
identities and the four paracyclic identities. -/
noncomputable def mk
    (X : ℕ → Type u) (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (s : ∀ {n : ℕ}, Fin (n + 1) → X n → X (n + 1)) (t : ∀ n : ℕ, X n ≃ X n)
    (hd_d : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j →
      ∀ x : X (n + 2), d i (d j.succ x) = d j (d i.castSucc x))
    (hd_s_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      ∀ x : X (n + 1), d i.castSucc (s j.succ x) = s j (d i x))
    (hd_s_self : ∀ {n : ℕ} {i : Fin (n + 1)} (x : X n), d i.castSucc (s i x) = x)
    (hd_s_succ : ∀ {n : ℕ} {i : Fin (n + 1)} (x : X n), d i.succ (s i x) = x)
    (hd_s_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      ∀ x : X (n + 1), d i.succ (s j.castSucc x) = s j (d i x))
    (hs_s : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j →
      ∀ x : X n, s i.castSucc (s j x) = s j.succ (s i x))
    (ht_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : X (n + 1)),
      d i.succ (t (n + 1) x) = t n (d i.castSucc x))
    (ht_d_zero : ∀ (n : ℕ) (x : X (n + 1)), d 0 (t (n + 1) x) = d (Fin.last (n + 1)) x)
    (ht_s_succ : ∀ {n : ℕ} (i : Fin n) (x : X n), s i.succ (t n x) = t (n + 1) (s i.castSucc x))
    (ht_s_zero : ∀ (n : ℕ) (x : X n),
      s 0 (t n x) = t (n + 1) (t (n + 1) (s (Fin.last n) x))) :
    ParacyclicSet.{u} :=
  ParacyclicObject.mk X (fun i ↦ ↾(d i)) (fun i ↦ ↾(s i)) (fun n ↦ (t n).toIso)
    (fun h ↦ by ext x; exact hd_d h x) (fun h ↦ by ext x; exact hd_s_le h x)
    (fun {n} {i} ↦ by ext x; exact hd_s_self x) (fun {n} {i} ↦ by ext x; exact hd_s_succ x)
    (fun h ↦ by ext x; exact hd_s_gt h x) (fun h ↦ by ext x; exact hs_s h x)
    (fun i ↦ by ext x; exact ht_d_succ i x) (fun n ↦ by ext x; exact ht_d_zero n x)
    (fun i ↦ by ext x; exact ht_s_succ i x) (fun n ↦ by ext x; exact ht_s_zero n x)

section MkLemmas

variable (X : ℕ → Type u) (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
  (s : ∀ {n : ℕ}, Fin (n + 1) → X n → X (n + 1)) (t : ∀ n : ℕ, X n ≃ X n)
  (hd_d : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j →
    ∀ x : X (n + 2), d i (d j.succ x) = d j (d i.castSucc x))
  (hd_s_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
    ∀ x : X (n + 1), d i.castSucc (s j.succ x) = s j (d i x))
  (hd_s_self : ∀ {n : ℕ} {i : Fin (n + 1)} (x : X n), d i.castSucc (s i x) = x)
  (hd_s_succ : ∀ {n : ℕ} {i : Fin (n + 1)} (x : X n), d i.succ (s i x) = x)
  (hd_s_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
    ∀ x : X (n + 1), d i.succ (s j.castSucc x) = s j (d i x))
  (hs_s : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j →
    ∀ x : X n, s i.castSucc (s j x) = s j.succ (s i x))
  (ht_d_succ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : X (n + 1)),
    d i.succ (t (n + 1) x) = t n (d i.castSucc x))
  (ht_d_zero : ∀ (n : ℕ) (x : X (n + 1)), d 0 (t (n + 1) x) = d (Fin.last (n + 1)) x)
  (ht_s_succ : ∀ {n : ℕ} (i : Fin n) (x : X n), s i.succ (t n x) = t (n + 1) (s i.castSucc x))
  (ht_s_zero : ∀ (n : ℕ) (x : X n),
    s 0 (t n x) = t (n + 1) (t (n + 1) (s (Fin.last n) x)))

@[simp, grind =] theorem mk_obj (n : ℕ) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).obj (op (ParacyclicCategory.mk n)) = X n := rfl

@[simp, grind =] theorem mk_d {n : ℕ} (i : Fin (n + 2)) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).d i = ↾(d i) :=
  ParacyclicObject.mk_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp, grind =] theorem mk_s {n : ℕ} (i : Fin (n + 1)) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).s i = ↾(s i) :=
  ParacyclicObject.mk_s _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

@[simp, grind =] theorem mk_t (n : ℕ) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).t n = (t n).toIso.hom :=
  ParacyclicObject.mk_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ n

/-- Pointwise evaluation of face maps on `ParacyclicSet.mk`. -/
theorem mk_d_apply {n : ℕ} (i : Fin (n + 2)) (x : X (n + 1)) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).d i x = d i x := by rw [mk_d]; rfl

/-- Pointwise evaluation of degeneracy maps on `ParacyclicSet.mk`. -/
theorem mk_s_apply {n : ℕ} (i : Fin (n + 1)) (x : X n) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).s i x = s i x := by rw [mk_s]; rfl

/-- Pointwise evaluation of cyclic shifts on `ParacyclicSet.mk`. -/
theorem mk_t_apply (n : ℕ) (x : X n) :
    (mk X d s t hd_d hd_s_le hd_s_self hd_s_succ hd_s_gt hs_s
      ht_d_succ ht_d_zero ht_s_succ ht_s_zero).t n x = t n x := by rw [mk_t]; rfl

end MkLemmas

end Mk

private lemma tIso_pow_apply (X : ParacyclicSet.{u}) (n k : ℕ)
    (x : X.obj (op (ParacyclicCategory.mk n))) :
    ((Aut.of (X.tIso n) ^ k).asIso.hom) x = (X.t n)^[k] x := by
  induction k generalizing x with
  | zero => rw [pow_zero, Aut.one_asIso, Iso.refl_hom, Function.iterate_zero_apply]; rfl
  | succ k ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom]
    refine (ih ((X.tIso n).hom x)).trans ?_
    rw [ParacyclicObject.tIso_hom, Function.iterate_succ_apply]

/-- A paracyclic set `X` is cyclic if and only if `(X.t n)^[n + 1] x = x` for every `n : ℕ` and
every `n`-simplex `x`. -/
theorem isCyclic_iff (X : ParacyclicSet.{u}) :
    X.IsCyclic ↔
      ∀ (n : ℕ) (x : X.obj (op (ParacyclicCategory.mk n))), (X.t n)^[n + 1] x = x := by
  refine forall_congr' fun n ↦ ?_
  rw [Aut.ext_iff, Iso.ext_iff, Aut.one_asIso, Iso.refl_hom,
    ← (ConcreteCategory.hom_injective (C := Type u)).eq_iff, DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_; rw [tIso_pow_apply]; rfl

/-! ### Constant, Standard Cyclic, and Representable Witnesses -/

/-- The constant paracyclic set on a type `A : Type u`. -/
def const (A : Type u) : ParacyclicSet.{u} := (ParacyclicObject.const (Type u)).obj A

@[simp, grind =] theorem const_obj (A : Type u) (n : ParacyclicCategoryᵒᵖ) :
    (const A).obj n = A := rfl

@[simp, grind =] theorem const_t (A : Type u) (n : ℕ) : (const A).t n = 𝟙 A := rfl

/-- Every constant paracyclic set is cyclic. -/
theorem isCyclic_const (A : Type u) : (const A).IsCyclic := ParacyclicObject.isCyclic_const A

/-- Setoid on `ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m` identifying morphisms differing
by a multiple of `m + 1` in the target shift. -/
def stdCyclicSetoid (m n : ℕ) :
    Setoid (ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m) where
  r f g := ∃ q : ℤ, f = g ≫ (ParacyclicCategory.τPow m (q * ((m : ℤ) + 1))).hom
  iseqv :=
    { refl := fun f ↦ ⟨0, by simp⟩
      symm := by
        rintro f g ⟨q, rfl⟩; refine ⟨-q, ?_⟩
        rw [Category.assoc, ParacyclicCategory.τPow_hom_comp]
        have h0 : q * ((m : ℤ) + 1) + -q * ((m : ℤ) + 1) = 0 := by ring
        rw [h0, ParacyclicCategory.τPow_zero, Iso.refl_hom, Category.comp_id]
      trans := by
        rintro f g h ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; refine ⟨q₂ + q₁, ?_⟩
        rw [Category.assoc, ParacyclicCategory.τPow_hom_comp]
        have hadd : q₂ * ((m : ℤ) + 1) + q₁ * ((m : ℤ) + 1) = (q₂ + q₁) * ((m : ℤ) + 1) := by ring
        rw [hadd] }

/-- Connes's standard cyclic `m`-simplex `Λ[m]` as a paracyclic set, obtained by quotienting
`ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk m)` by shifts by multiples of `m + 1`. -/
def stdCyclic (m : ℕ) : ParacyclicSet.{0} where
  obj x := Quotient (stdCyclicSetoid m x.unop.len)
  map {x y} u := ↾(Quotient.map (fun f ↦ u.unop ≫ f) fun f g ⟨q, hfg⟩ ↦
    ⟨q, by rw [hfg, Category.assoc]⟩)
  map_id x := by ext ⟨f⟩; exact Quotient.sound ⟨0, by simp⟩
  map_comp {x y z} u v := by ext ⟨f⟩; exact Quotient.sound ⟨0, by simp [Category.assoc]⟩

private lemma stdCyclic_t_iterate (m n k : ℕ)
    (f : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m) :
    ((stdCyclic m).t n)^[k] (Quotient.mk (stdCyclicSetoid m n) f) =
      Quotient.mk (stdCyclicSetoid m n) ((ParacyclicCategory.τPow n (k : ℤ)).hom ≫ f) := by
  induction k generalizing f with
  | zero =>
    change Quotient.mk (stdCyclicSetoid m n) f =
      Quotient.mk (stdCyclicSetoid m n) ((ParacyclicCategory.τPow n 0).hom ≫ f); simp
  | succ k ih =>
    change ((stdCyclic m).t n)^[k] (Quotient.mk (stdCyclicSetoid m n)
      ((ParacyclicCategory.τ n).hom ≫ f)) = _
    rw [ih ((ParacyclicCategory.τ n).hom ≫ f), ← Category.assoc, ParacyclicCategory.τ_def,
      ParacyclicCategory.τPow_hom_comp]; rfl

/-- Every standard cyclic `m`-simplex `ParacyclicSet.stdCyclic m` is cyclic. -/
theorem isCyclic_stdCyclic (m : ℕ) : (stdCyclic m).IsCyclic := by
  rw [isCyclic_iff]; intro n x
  obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := stdCyclicSetoid m n) x
  rw [stdCyclic_t_iterate]; apply Quotient.sound; refine ⟨1, ?_⟩; ext l
  simp only [ParacyclicCategory.comp_apply, ParacyclicCategory.τPow_hom_apply, one_mul,
    Nat.cast_succ]
  exact ParacyclicCategory.map_sub_len_succ f l

/-- Non-triviality of the cyclic shift on `ParacyclicSet.stdCyclic 0`: `(stdCyclic 0).t 1` does
not act as the identity on `1`-simplices. -/
theorem stdCyclic_zero_t_one_ne :
    (stdCyclic 0).t 1 (Quotient.mk (stdCyclicSetoid 0 1) (ParacyclicCategory.σ 0)) ≠
      Quotient.mk (stdCyclicSetoid 0 1) (ParacyclicCategory.σ 0) := by
  intro h; obtain ⟨q, hq⟩ := Quotient.exact h
  have h0 := congrArg (fun φ : ParacyclicCategory.mk 1 ⟶ ParacyclicCategory.mk 0 ↦ φ 0) hq
  have h1 := congrArg (fun φ : ParacyclicCategory.mk 1 ⟶ ParacyclicCategory.mk 0 ↦ φ 1) hq
  change (ParacyclicCategory.σ 0) ((ParacyclicCategory.τ 1).hom 0) =
    (ParacyclicCategory.σ 0) 0 - q * ((0 : ℕ) + 1 : ℤ) at h0
  change (ParacyclicCategory.σ 0) ((ParacyclicCategory.τ 1).hom 1) =
    (ParacyclicCategory.σ 0) 1 - q * ((0 : ℕ) + 1 : ℤ) at h1
  rw [ParacyclicCategory.τ_hom_apply, zero_sub] at h0
  rw [ParacyclicCategory.τ_hom_apply, sub_self] at h1
  have hs0 : (ParacyclicCategory.σ (0 : Fin 1)) (0 : ℤ) = 0 := by
    simpa using ParacyclicCategory.σ_coe_fin (0 : Fin 1) (0 : Fin 2)
  have hs1 : (ParacyclicCategory.σ (0 : Fin 1)) (1 : ℤ) = 0 := by
    have hp : (0 : Fin 1).predAbove (1 : Fin 2) = 0 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ Fin.zero_lt_one]; exact Fin.pred_one
    simpa [hp] using ParacyclicCategory.σ_coe_fin (0 : Fin 1) (1 : Fin 2)
  have hsub := ParacyclicCategory.map_sub_len_succ (ParacyclicCategory.σ (0 : Fin 1)) (1 : ℤ)
  simp only [Nat.cast_zero, zero_add] at hsub
  have h12 : (1 : ℤ) - (↑(0 + 1 : ℕ) + 1) = -1 := rfl
  rw [h12, hs1] at hsub; rw [hs0] at h0; rw [hs0, hs1] at h1; omega

end ParacyclicSet

/-- Yoneda embedding `ParacyclicCategory ⥤ ParacyclicSet.{0}` sending `mk m` to the representable
paracyclic set `Hom(-, mk m)`. -/
abbrev ParacyclicCategory.yoneda : ParacyclicCategory ⥤ ParacyclicSet.{0} := CategoryTheory.yoneda

namespace ParacyclicSet

/-- The representable paracyclic set `ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk 0)` is
not cyclic, since `(ParacyclicCategory.τ 0).hom ≠ 𝟙 (ParacyclicCategory.mk 0)`. -/
theorem not_isCyclic_yoneda_zero :
    ¬ (ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk 0)).IsCyclic := by
  rw [isCyclic_iff]; push Not; refine ⟨0, 𝟙 (ParacyclicCategory.mk 0), ?_⟩
  change (ParacyclicCategory.τ 0).hom ≫ 𝟙 (ParacyclicCategory.mk 0) ≠ 𝟙 (ParacyclicCategory.mk 0)
  rw [Category.comp_id]; exact ParacyclicCategory.τ_zero_hom_ne_id

/-- For every `m : ℕ`, the representable paracyclic set
`ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk m)` is not cyclic. -/
theorem not_isCyclic_yoneda (m : ℕ) :
    ¬ (ParacyclicCategory.yoneda.obj (ParacyclicCategory.mk m)).IsCyclic := by
  rw [isCyclic_iff]; push Not
  let g : ParacyclicCategory.mk 0 ⟶ ParacyclicCategory.mk m :=
    ParacyclicCategory.toParacyclic.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
  refine ⟨0, g, fun h ↦ ?_⟩
  have h0 := congrArg (fun φ : ParacyclicCategory.mk 0 ⟶ ParacyclicCategory.mk m ↦ φ 0) h
  change g ((ParacyclicCategory.τ 0).hom 0) = g 0 at h0
  rw [ParacyclicCategory.τ_hom_apply, zero_sub] at h0
  have hsub := ParacyclicCategory.map_sub_len_succ g 0
  rw [ParacyclicCategory.len_mk, ParacyclicCategory.len_mk, Nat.cast_zero, zero_add,
    zero_sub] at hsub
  rw [hsub] at h0; omega

end ParacyclicSet

end CategoryTheory
