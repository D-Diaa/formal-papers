/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Localization.EndCat
public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Category.RelCat

/-!
# The Szymczak Category, the Franks--Richeson Theorem, and `FinRelCat`

This module constructs the Szymczak localization category (`CategoryTheory.SzymCat`) and functor
(`CategoryTheory.szymFunctor`) over an arbitrary category `C`, proves the Franks--Richeson
isomorphism characterization of shift equivalence
(`CategoryTheory.SzymCat.isShiftEquivalent_iff_nonempty_iso`), defines the category of finite sets
and binary relations (`CategoryTheory.FinRelCat`), and exhibits `[Nontrivial]` separating
witnesses in `SzymCat (Type 0)` and `EndCat FinRelCat.{0}`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CategoryTheory.SzymRel`, `CategoryTheory.szymSetoid`: the Szymczak equivalence relation on
  `(X ⟶ Y) × ℕ` and its induced `Setoid`.
* `CategoryTheory.SzymCat`, `CategoryTheory.SzymCat.Hom`, `CategoryTheory.SzymCat.compHom`,
  `CategoryTheory.SzymCat.instCategory`, `CategoryTheory.SzymCat.mk`: the Szymczak localization
  category `SzymCat C` of `EndCat C`.
* `CategoryTheory.szymFunctor`, `CategoryTheory.SzymCat.powHomIso`,
  `CategoryTheory.Functor.mapSzymCat`: the canonical localization functor `EndCat C ⥤ SzymCat C`,
  explicit inverses for `X.powHom m`, and functoriality in `C`.
* `CategoryTheory.SzymCat.isoOfShiftEquivalent`, `CategoryTheory.SzymCat.isoOfEndCatIso`:
  constructions of isomorphisms in `SzymCat C` from shift equivalences or `EndCat C` isomorphisms.
* `CategoryTheory.FinRelCat`, `CategoryTheory.FinRelCat.of`, `CategoryTheory.FinRelCat.homMk`,
  `CategoryTheory.FinRelCat.graphIso`, `CategoryTheory.FinRelCat.finTypeToFinRel`: the full
  subcategory of `RelCat` spanned by `Finite` types and its graph embedding from finite types.
* `CategoryTheory.boolConstFalseRelEnd`, `CategoryTheory.punitIdRelEnd`,
  `CategoryTheory.boolIdRelEnd`: explicit objects of `EndCat FinRelCat.{0}`.

## Main results

* `CategoryTheory.szymRel_iff_left`, `CategoryTheory.szymRel_equivalence`,
  `CategoryTheory.szymRel_comp`: left-action characterization, equivalence, and composition
  congruence for `SzymRel`.
* `CategoryTheory.SzymCat.exists_rep`, `CategoryTheory.SzymCat.mk_powHom_eq_id`,
  `CategoryTheory.SzymCat.mk_powHom_comp_add`, `CategoryTheory.SzymCat.mk_comp_powHom_add`,
  `CategoryTheory.Functor.szymFunctor_comp_mapSzymCat`: quotient calculus in `SzymCat C`.
* `CategoryTheory.EndCat.IsShiftEquivalent.nonempty_szymIso`,
  `CategoryTheory.EndCat.IsShiftEquivalent.of_mk_inverse`,
  `CategoryTheory.EndCat.IsShiftEquivalent.of_szymIso`,
  `CategoryTheory.SzymCat.isShiftEquivalent_iff_nonempty_iso`: the Franks--Richeson theorem
  characterizing shift equivalence in `EndCat C` as isomorphism in `SzymCat C`.
* `CategoryTheory.FinRelCat.finite_obj`, `CategoryTheory.FinRelCat.iso_iff_exists_equiv`,
  `CategoryTheory.FinRelCat.nonempty_iso_iff_nonempty_equiv`,
  `CategoryTheory.FinRelCat.instFaithfulFinTypeToFinRel`: isomorphism classification in `FinRelCat`
  and faithfulness of `finTypeToFinRel`.
* `CategoryTheory.nonempty_szymIso_boolConstFalseEnd_punitIdEnd`,
  `CategoryTheory.isEmpty_szymIso_boolIdEnd_boolConstFalseEnd`,
  `CategoryTheory.isShiftEquivalent_boolConstFalseRelEnd_punitIdRelEnd`,
  `CategoryTheory.isEmpty_iso_boolConstFalseRelEnd_punitIdRelEnd`,
  `CategoryTheory.not_isShiftEquivalent_boolIdRelEnd_boolConstFalseRelEnd`: separating witnesses
  in `SzymCat (Type 0)` and `EndCat FinRelCat.{0}`.

## References

* A. Szymczak, *The Conley index for discrete semidynamical systems* (1995), Topology and its
  Applications 66(3), 215--240.
* A. Szymczak, *The Conley index and symbolic dynamics* (1996), Topology 35(2), 287--299,
  doi:10.1016/0040-9383(95)00029-1, MR1380498.
* J. Franks and D. Richeson, *Shift equivalence and the Conley index* (2000), Transactions of the
  American Mathematical Society 352(7), 3305--3322, Proposition 8.1, MR1665329.

## Tags

category theory, localization, Szymczak category, shift equivalence, Franks--Richeson theorem,
finite relations
-/

public section

universe v v' u u'

namespace CategoryTheory

/-! ### The Szymczak Category and the Szymczak Functor -/

section SzymczakCategory

variable {C : Type u} [Category.{v} C]

/-- Objects of the Szymczak category `SzymCat C`: a type synonym for `EndCat C`. -/
@[ext]
structure SzymCat (C : Type u) [Category.{v} C] where
  of ::
  /-- Underlying object of `EndCat C`. -/
  val : EndCat C

namespace SzymCat

/-- Canonical `Inhabited` instance on `SzymCat C` inherited from `Inhabited C`. -/
instance [Inhabited C] : Inhabited (SzymCat C) := ⟨of default⟩

/-- Non-triviality of `SzymCat C` inherited from `Nontrivial C`. -/
instance [Nontrivial C] : Nontrivial (SzymCat C) :=
  let ⟨X, Y, hXY⟩ := exists_pair_ne (EndCat C)
  ⟨⟨of X, of Y, fun h ↦ hXY (congrArg SzymCat.val h)⟩⟩

end SzymCat

/-- The Szymczak equivalence relation on `(X ⟶ Y) × ℕ`: `(A₁, m₁)` and `(A₂, m₂)` are equivalent
when `∃ k : ℕ, A₁.hom ≫ Y.endoPow (m₂ + k) = A₂.hom ≫ Y.endoPow (m₁ + k)`. -/
@[expose]
def SzymRel {X Y : EndCat C} (p q : (X ⟶ Y) × ℕ) : Prop :=
  ∃ k : ℕ, p.1.hom ≫ Y.endoPow (q.2 + k) = q.1.hom ≫ Y.endoPow (p.2 + k)

/-- Definitional equality for `CategoryTheory.SzymRel`. -/
lemma szymRel_def {X Y : EndCat C} (p q : (X ⟶ Y) × ℕ) :
    SzymRel p q =
      (∃ k : ℕ, p.1.hom ≫ Y.endoPow (q.2 + k) = q.1.hom ≫ Y.endoPow (p.2 + k)) := rfl

/-- Expanded equivalence-relation formulation of `CategoryTheory.SzymRel`. -/
@[grind =]
lemma szymRel_iff {X Y : EndCat C} (A₁ A₂ : X ⟶ Y) (m₁ m₂ : ℕ) :
    SzymRel (A₁, m₁) (A₂, m₂) ↔
      ∃ k : ℕ, A₁.hom ≫ Y.endoPow (m₂ + k) = A₂.hom ≫ Y.endoPow (m₁ + k) := Iff.rfl

/-- Left-action formulation of `SzymRel`: `(A₁, m₁)` and `(A₂, m₂)` are Szymczak-equivalent iff
`∃ k : ℕ, X.endoPow (m₂ + k) ≫ A₁.hom = X.endoPow (m₁ + k) ≫ A₂.hom`. -/
theorem szymRel_iff_left {X Y : EndCat C} (A₁ A₂ : X ⟶ Y) (m₁ m₂ : ℕ) :
    SzymRel (A₁, m₁) (A₂, m₂) ↔
      ∃ k : ℕ, X.endoPow (m₂ + k) ≫ A₁.hom = X.endoPow (m₁ + k) ≫ A₂.hom := by
  simp only [szymRel_iff, EndCat.endoPow_comm]

/-- `SzymRel` is an equivalence relation on `(X ⟶ Y) × ℕ`. -/
theorem szymRel_equivalence (X Y : EndCat C) :
    _root_.Equivalence (SzymRel (X := X) (Y := Y)) where
  refl _ := ⟨0, rfl⟩
  symm h := let ⟨k, hk⟩ := h; ⟨k, hk.symm⟩
  trans {p₁ p₂ p₃} h₁ h₂ := by
    obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    refine ⟨p₂.2 + k₁ + k₂, ?_⟩
    have hsum₁ : p₃.2 + (p₂.2 + k₁ + k₂) = (p₂.2 + k₁) + (p₃.2 + k₂) := by omega
    have hsum₂ : p₁.2 + (p₂.2 + k₁ + k₂) = (p₂.2 + k₂) + (p₁.2 + k₁) := by omega
    calc p₁.1.hom ≫ Y.endoPow (p₃.2 + (p₂.2 + k₁ + k₂))
        = (p₁.1.hom ≫ Y.endoPow (p₂.2 + k₁)) ≫ Y.endoPow (p₃.2 + k₂) := by
          rw [hsum₁, ← EndCat.endoPow_add Y (p₂.2 + k₁) (p₃.2 + k₂), Category.assoc]
      _ = p₂.1.hom ≫ Y.endoPow (p₃.2 + k₂) ≫ Y.endoPow (p₁.2 + k₁) := by
          rw [hk₁, Category.assoc, EndCat.endoPow_comm_endoPow]
      _ = (p₃.1.hom ≫ Y.endoPow (p₂.2 + k₂)) ≫ Y.endoPow (p₁.2 + k₁) := by
          rw [← Category.assoc, hk₂]
      _ = p₃.1.hom ≫ Y.endoPow (p₁.2 + (p₂.2 + k₁ + k₂)) := by
          rw [hsum₂, ← EndCat.endoPow_add Y (p₂.2 + k₂) (p₁.2 + k₁), Category.assoc]

/-- The `Setoid` on `(X ⟶ Y) × ℕ` induced by `SzymRel`. -/
@[expose]
def szymSetoid (X Y : EndCat C) : Setoid ((X ⟶ Y) × ℕ) where
  r := SzymRel
  iseqv := szymRel_equivalence X Y

/-- `SzymRel` is a congruence with respect to composition `((A, m), (B, n)) ↦ (A ≫ B, m + n)`. -/
lemma szymRel_comp {X Y Z : EndCat C} {A₁ A₂ : X ⟶ Y} {m₁ m₂ : ℕ}
    {B₁ B₂ : Y ⟶ Z} {n₁ n₂ : ℕ}
    (hA : SzymRel (A₁, m₁) (A₂, m₂)) (hB : SzymRel (B₁, n₁) (B₂, n₂)) :
    SzymRel (A₁ ≫ B₁, m₁ + n₁) (A₂ ≫ B₂, m₂ + n₂) := by
  obtain ⟨k₁, hk₁⟩ := hA
  obtain ⟨k₂, hk₂⟩ := hB
  refine ⟨k₁ + k₂, ?_⟩
  have hsum₁ : m₂ + n₂ + (k₁ + k₂) = (n₂ + k₂) + (m₂ + k₁) := by omega
  have hsum₂ : m₁ + n₁ + (k₁ + k₂) = (m₁ + k₁) + (n₁ + k₂) := by omega
  calc (A₁ ≫ B₁).hom ≫ Z.endoPow (m₂ + n₂ + (k₁ + k₂))
      = A₁.hom ≫ (B₁.hom ≫ Z.endoPow (n₂ + k₂)) ≫ Z.endoPow (m₂ + k₁) := by
        rw [EndCat.comp_hom, hsum₁, ← EndCat.endoPow_add Z (n₂ + k₂) (m₂ + k₁),
          Category.assoc, Category.assoc]
    _ = A₁.hom ≫ (B₂.hom ≫ Z.endoPow (m₂ + k₁)) ≫ Z.endoPow (n₁ + k₂) := by
        rw [hk₂, Category.assoc, Category.assoc,
          EndCat.endoPow_comm_endoPow Z (n₁ + k₂) (m₂ + k₁), ← Category.assoc]
    _ = (A₁.hom ≫ Y.endoPow (m₂ + k₁)) ≫ B₂.hom ≫ Z.endoPow (n₁ + k₂) := by
        rw [EndCat.endoPow_comm, Category.assoc, Category.assoc]
    _ = (A₂.hom ≫ Y.endoPow (m₁ + k₁)) ≫ B₂.hom ≫ Z.endoPow (n₁ + k₂) := by rw [hk₁]
    _ = (A₂ ≫ B₂).hom ≫ Z.endoPow (m₁ + n₁ + (k₁ + k₂)) := by
        rw [EndCat.comp_hom, hsum₂, Category.assoc, ← EndCat.endoPow_comm_assoc,
          EndCat.endoPow_add, Category.assoc]

namespace SzymCat

/-- Morphisms in `SzymCat C` are `SzymRel`-equivalence classes of pairs
`(A, m) : (X.val ⟶ Y.val) × ℕ`. -/
@[expose]
def Hom (X Y : SzymCat C) : Type v := Quotient (szymSetoid X.val Y.val)

/-- Composition on `SzymCat.Hom` induced by `((A, m), (B, n)) ↦ (A ≫ B, m + n)`. -/
@[expose]
def compHom {X Y Z : SzymCat C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.lift₂
    (fun p q ↦ Quotient.mk (szymSetoid X.val Z.val) (p.1 ≫ q.1, p.2 + q.2))
    (fun _ _ _ _ hp hq ↦ Quotient.sound (szymRel_comp hp hq)) f g

/-- The category structure on `SzymCat C`. -/
instance instCategory : Category.{v} (SzymCat C) where
  Hom := Hom
  id X := Quotient.mk (szymSetoid X.val X.val) (𝟙 X.val, 0)
  comp := compHom
  id_comp {X Y} (f : Hom X Y) := Quotient.inductionOn f fun p ↦
    congrArg (Quotient.mk _) (Prod.ext (Category.id_comp p.1) (Nat.zero_add p.2))
  comp_id {X Y} (f : Hom X Y) := Quotient.inductionOn f fun p ↦
    congrArg (Quotient.mk _) (Prod.ext (Category.comp_id p.1) (Nat.add_zero p.2))
  assoc {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :=
    Quotient.inductionOn₃ f g h fun p q r ↦
      congrArg (Quotient.mk _) (Prod.ext (Category.assoc p.1 q.1 r.1) (Nat.add_assoc p.2 q.2 r.2))

/-- Constructor for morphisms `[A, m]` in `SzymCat C` from `A : X ⟶ Y` and `m : ℕ`. -/
@[expose]
def mk {X Y : EndCat C} (A : X ⟶ Y) (m : ℕ) : SzymCat.of X ⟶ SzymCat.of Y :=
  Quotient.mk (szymSetoid X Y) (A, m)

/-- Every morphism in `SzymCat C` is of the form `SzymCat.mk A m`. -/
theorem exists_rep {X Y : EndCat C} (f : SzymCat.of X ⟶ SzymCat.of Y) :
    ∃ (A : X ⟶ Y) (m : ℕ), f = SzymCat.mk A m :=
  Quotient.inductionOn (f : Hom (SzymCat.of X) (SzymCat.of Y)) fun ⟨A, m⟩ ↦ ⟨A, m, rfl⟩

/-- Induction principle for morphisms in `SzymCat C`. -/
@[elab_as_elim]
protected theorem ind {X Y : EndCat C} {motive : (SzymCat.of X ⟶ SzymCat.of Y) → Prop}
    (h : ∀ (A : X ⟶ Y) (m : ℕ), motive (SzymCat.mk A m))
    (f : SzymCat.of X ⟶ SzymCat.of Y) : motive f :=
  Quotient.inductionOn (f : Hom (SzymCat.of X) (SzymCat.of Y)) fun ⟨A, m⟩ ↦ h A m

/-- The identity morphism in `SzymCat C` is `[𝟙 X, 0]`. -/
@[simp] lemma mk_id (X : EndCat C) : SzymCat.mk (𝟙 X) 0 = 𝟙 (SzymCat.of X) := rfl

/-- Composition in `SzymCat C` satisfies `[A, m] ≫ [B, n] = [A ≫ B, m + n]`. -/
@[simp] lemma mk_comp {X Y Z : EndCat C} (A : X ⟶ Y) (B : Y ⟶ Z) (m n : ℕ) :
    SzymCat.mk A m ≫ SzymCat.mk B n = SzymCat.mk (A ≫ B) (m + n) := rfl

/-- Equality `[A₁, m₁] = [A₂, m₂]` in `SzymCat C` is equivalent to the Szymczak relation. -/
@[simp]
lemma mk_eq_iff {X Y : EndCat C} {A₁ A₂ : X ⟶ Y} {m₁ m₂ : ℕ} :
    SzymCat.mk A₁ m₁ = SzymCat.mk A₂ m₂ ↔
      ∃ k : ℕ, A₁.hom ≫ Y.endoPow (m₂ + k) = A₂.hom ≫ Y.endoPow (m₁ + k) :=
  Quotient.eq (r := szymSetoid X Y)

/-- Left-action criterion for equality `[A₁, m₁] = [A₂, m₂]` in `SzymCat C`. -/
lemma mk_eq_iff_left {X Y : EndCat C} {A₁ A₂ : X ⟶ Y} {m₁ m₂ : ℕ} :
    SzymCat.mk A₁ m₁ = SzymCat.mk A₂ m₂ ↔
      ∃ k : ℕ, X.endoPow (m₂ + k) ≫ A₁.hom = X.endoPow (m₁ + k) ≫ A₂.hom :=
  mk_eq_iff.trans (szymRel_iff_left A₁ A₂ m₁ m₂)

/-- For every `X : EndCat C` and `m : ℕ`, `[X.powHom m, m] = 𝟙 (SzymCat.of X)`. -/
@[simp]
lemma mk_powHom_eq_id (X : EndCat C) (m : ℕ) :
    SzymCat.mk (X.powHom m) m = 𝟙 (SzymCat.of X) := by
  rw [← mk_id, mk_eq_iff]; exact ⟨0, by simp⟩

/-- Canceling a precomposed `X.powHom m` against a shift of `m` in the exponent. -/
lemma mk_powHom_comp_add {X Y : EndCat C} (A : X ⟶ Y) (m n : ℕ) :
    SzymCat.mk (X.powHom m ≫ A) (n + m) = SzymCat.mk A n := by
  rw [mk_eq_iff_left]; exact ⟨0, by simp [Nat.add_comm]⟩

/-- Canceling a postcomposed `Y.powHom m` against a shift of `m` in the exponent. -/
lemma mk_comp_powHom_add {X Y : EndCat C} (A : X ⟶ Y) (m n : ℕ) :
    SzymCat.mk (A ≫ Y.powHom m) (n + m) = SzymCat.mk A n := by
  rw [mk_eq_iff]; exact ⟨0, by simp [Nat.add_comm]⟩

end SzymCat

/-- The canonical Szymczak functor `EndCat C ⥤ SzymCat C` sending `X` to `SzymCat.of X` and a
morphism `f` to `SzymCat.mk f 0`. -/
@[expose]
def szymFunctor : EndCat C ⥤ SzymCat C where
  obj := SzymCat.of
  map f := SzymCat.mk f 0
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `CategoryTheory.szymFunctor`. -/
@[simp] lemma szymFunctor_obj (X : EndCat C) : (szymFunctor (C := C)).obj X = SzymCat.of X := rfl

/-- Morphism action of `CategoryTheory.szymFunctor`. -/
@[simp] lemma szymFunctor_map {X Y : EndCat C} (f : X ⟶ Y) :
    (szymFunctor (C := C)).map f = SzymCat.mk f 0 := rfl

namespace SzymCat

/-- `szymFunctor.map (X.powHom m)` is an automorphism of `SzymCat.of X` with inverse
`SzymCat.mk (𝟙 X) m`. -/
@[expose]
def powHomIso (X : EndCat C) (m : ℕ) : SzymCat.of X ≅ SzymCat.of X where
  hom := szymFunctor.map (X.powHom m)
  inv := SzymCat.mk (𝟙 X) m
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The forward morphism of `SzymCat.powHomIso X m` is `szymFunctor.map (X.powHom m)`. -/
@[simp] lemma powHomIso_hom (X : EndCat C) (m : ℕ) :
    (powHomIso X m).hom = szymFunctor.map (X.powHom m) := rfl

/-- The inverse morphism of `SzymCat.powHomIso X m` is `SzymCat.mk (𝟙 X) m`. -/
@[simp] lemma powHomIso_inv (X : EndCat C) (m : ℕ) :
    (powHomIso X m).inv = SzymCat.mk (𝟙 X) m := rfl

/-- Every `szymFunctor.map (X.powHom m)` is an isomorphism in `SzymCat C`. -/
instance instIsIso_szymFunctor_map_powHom (X : EndCat C) (m : ℕ) :
    IsIso (szymFunctor.map (X.powHom m)) := (powHomIso X m).isIso_hom

end SzymCat

namespace Functor

variable {D : Type u'} [Category.{v'} D]

/-- Induced morphism map on `SzymCat.Hom` for a functor `F : C ⥤ D`. -/
@[expose]
def mapSzymCatHom (F : C ⥤ D) {X Y : SzymCat C} (f : SzymCat.Hom X Y) :
    SzymCat.Hom (SzymCat.of (F.mapEndCat.obj X.val)) (SzymCat.of (F.mapEndCat.obj Y.val)) :=
  Quotient.lift (fun p ↦ SzymCat.mk (F.mapEndCat.map p.1) p.2)
    (fun p q h ↦ by
      obtain ⟨k, hk⟩ := h
      rw [SzymCat.mk_eq_iff]
      refine ⟨k, ?_⟩
      have hk' : F.map (p.1.hom ≫ Y.val.endoPow (q.2 + k)) =
          F.map (q.1.hom ≫ Y.val.endoPow (p.2 + k)) := congrArg F.map hk
      rw [F.map_comp, F.map_comp] at hk'
      rw [mapEndCat_endoPow, mapEndCat_endoPow]
      exact hk') f

/-- Every functor `F : C ⥤ D` induces a functor `F.mapSzymCat : SzymCat C ⥤ SzymCat D`. -/
@[expose]
def mapSzymCat (F : C ⥤ D) : SzymCat C ⥤ SzymCat D where
  obj X := SzymCat.of (F.mapEndCat.obj X.val)
  map f := mapSzymCatHom F f
  map_id X := by
    change SzymCat.mk (F.mapEndCat.map (𝟙 X.val)) 0 = 𝟙 (SzymCat.of (F.mapEndCat.obj X.val))
    rw [F.mapEndCat.map_id]; rfl
  map_comp {X Y Z} f g :=
    Quotient.inductionOn₂ (f : SzymCat.Hom X Y) (g : SzymCat.Hom Y Z) fun p q ↦ by
      change SzymCat.mk (F.mapEndCat.map (p.1 ≫ q.1)) (p.2 + q.2) =
        SzymCat.mk (F.mapEndCat.map p.1) p.2 ≫ SzymCat.mk (F.mapEndCat.map q.1) q.2
      rw [F.mapEndCat.map_comp, SzymCat.mk_comp]

/-- Object action of `Functor.mapSzymCat`. -/
@[simp] lemma mapSzymCat_obj (F : C ⥤ D) (X : EndCat C) :
    F.mapSzymCat.obj (SzymCat.of X) = SzymCat.of (F.mapEndCat.obj X) := rfl

/-- Morphism action of `Functor.mapSzymCat` on representatives `SzymCat.mk A m`. -/
@[simp] lemma mapSzymCat_map_mk (F : C ⥤ D) {X Y : EndCat C} (A : X ⟶ Y) (m : ℕ) :
    F.mapSzymCat.map (SzymCat.mk A m) = SzymCat.mk (F.mapEndCat.map A) m := rfl

/-- `F.mapSzymCat` commutes strictly with `szymFunctor` and `F.mapEndCat`. -/
theorem szymFunctor_comp_mapSzymCat (F : C ⥤ D) :
    szymFunctor ⋙ F.mapSzymCat = F.mapEndCat ⋙ szymFunctor := rfl

end Functor

end SzymczakCategory

/-! ### The Franks--Richeson Characterization Theorem -/

section FranksRicheson

variable {C : Type u} [Category.{v} C]

namespace SzymCat

/-- Construct an isomorphism `SzymCat.of X ≅ SzymCat.of Y` from a shift-equivalence witness
`(A, B, ℓ)`. -/
@[expose]
def isoOfShiftEquivalent {X Y : EndCat C} (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ)
    (hAB : (A ≫ B).hom = X.endoPow ℓ) (hBA : (B ≫ A).hom = Y.endoPow ℓ) :
    SzymCat.of X ≅ SzymCat.of Y where
  hom := SzymCat.mk A 0
  inv := SzymCat.mk B ℓ
  hom_inv_id := by
    have hAB' : A ≫ B = X.powHom ℓ := EndCat.hom_ext hAB
    rw [mk_comp, Nat.zero_add, hAB', mk_powHom_eq_id]
  inv_hom_id := by
    have hBA' : B ≫ A = Y.powHom ℓ := EndCat.hom_ext hBA
    rw [mk_comp, Nat.add_zero, hBA', mk_powHom_eq_id]

/-- The forward morphism of `SzymCat.isoOfShiftEquivalent` is `SzymCat.mk A 0`. -/
@[simp] lemma isoOfShiftEquivalent_hom {X Y : EndCat C} (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ)
    (hAB : (A ≫ B).hom = X.endoPow ℓ) (hBA : (B ≫ A).hom = Y.endoPow ℓ) :
    (isoOfShiftEquivalent A B ℓ hAB hBA).hom = SzymCat.mk A 0 := rfl

/-- The inverse morphism of `SzymCat.isoOfShiftEquivalent` is `SzymCat.mk B ℓ`. -/
@[simp] lemma isoOfShiftEquivalent_inv {X Y : EndCat C} (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ)
    (hAB : (A ≫ B).hom = X.endoPow ℓ) (hBA : (B ≫ A).hom = Y.endoPow ℓ) :
    (isoOfShiftEquivalent A B ℓ hAB hBA).inv = SzymCat.mk B ℓ := rfl

/-- Construct an isomorphism in `SzymCat C` from an isomorphism in `EndCat C`. -/
@[expose]
def isoOfEndCatIso {X Y : EndCat C} (e : X ≅ Y) : SzymCat.of X ≅ SzymCat.of Y :=
  szymFunctor.mapIso e

end SzymCat

namespace EndCat.IsShiftEquivalent

/-- A shift equivalence between `X` and `Y` induces an isomorphism `SzymCat.of X ≅ SzymCat.of Y`. -/
theorem nonempty_szymIso {X Y : EndCat C} (h : IsShiftEquivalent X Y) :
    Nonempty (SzymCat.of X ≅ SzymCat.of Y) :=
  let ⟨A, B, ℓ, hAB, hBA⟩ := h
  ⟨SzymCat.isoOfShiftEquivalent A B ℓ hAB hBA⟩

/-- Mutually inverse Szymczak representatives `[A₀, m]` and `[B₀, n]` yield an explicit shift
equivalence between `X` and `Y`. -/
theorem of_mk_inverse {X Y : EndCat C} (A₀ : X ⟶ Y) (B₀ : Y ⟶ X) (m n : ℕ)
    (hAB : SzymCat.mk A₀ m ≫ SzymCat.mk B₀ n = 𝟙 (SzymCat.of X))
    (hBA : SzymCat.mk B₀ n ≫ SzymCat.mk A₀ m = 𝟙 (SzymCat.of Y)) :
    IsShiftEquivalent X Y := by
  rw [SzymCat.mk_comp, ← SzymCat.mk_id, SzymCat.mk_eq_iff] at hAB hBA
  obtain ⟨k₁, hk₁⟩ := hAB
  obtain ⟨k₂, hk₂⟩ := hBA
  simp only [Nat.zero_add, EndCat.comp_hom, EndCat.id_hom, Category.id_comp,
    Category.assoc] at hk₁ hk₂
  refine ⟨A₀ ≫ Y.powHom (k₁ + k₂), B₀, m + n + (k₁ + k₂), ?_, ?_⟩
  · calc ((A₀ ≫ Y.powHom (k₁ + k₂)) ≫ B₀).hom
        = A₀.hom ≫ (Y.endoPow (k₁ + k₂) ≫ B₀.hom) := by simp [Category.assoc]
      _ = (A₀.hom ≫ B₀.hom ≫ X.endoPow k₁) ≫ X.endoPow k₂ := by
          rw [← EndCat.endoPow_comm, ← EndCat.endoPow_add X k₁ k₂, Category.assoc, Category.assoc]
      _ = X.endoPow (m + n + (k₁ + k₂)) := by rw [hk₁, EndCat.endoPow_add, Nat.add_assoc]
  · calc (B₀ ≫ (A₀ ≫ Y.powHom (k₁ + k₂))).hom
        = (B₀.hom ≫ A₀.hom ≫ Y.endoPow k₂) ≫ Y.endoPow k₁ := by
          simp only [EndCat.comp_hom, EndCat.powHom_hom, Nat.add_comm k₁ k₂,
            ← EndCat.endoPow_add Y k₂ k₁, Category.assoc]
      _ = Y.endoPow (m + n + (k₁ + k₂)) := by
          rw [hk₂, EndCat.endoPow_add]; congr 1; omega

/-- Any isomorphism `SzymCat.of X ≅ SzymCat.of Y` yields a shift equivalence between `X` and `Y`. -/
theorem of_szymIso {X Y : EndCat C} (e : SzymCat.of X ≅ SzymCat.of Y) :
    IsShiftEquivalent X Y := by
  obtain ⟨A₀, m, hm⟩ := SzymCat.exists_rep e.hom
  obtain ⟨B₀, n, hn⟩ := SzymCat.exists_rep e.inv
  exact of_mk_inverse A₀ B₀ m n (by rw [← hm, ← hn, e.hom_inv_id])
    (by rw [← hm, ← hn, e.inv_hom_id])

end EndCat.IsShiftEquivalent

namespace SzymCat

/-- **Franks--Richeson Theorem**: two objects `X` and `Y` of `EndCat C` are shift equivalent iff
`SzymCat.of X` and `SzymCat.of Y` are isomorphic in `SzymCat C`. -/
theorem isShiftEquivalent_iff_nonempty_iso (X Y : EndCat C) :
    EndCat.IsShiftEquivalent X Y ↔ Nonempty (SzymCat.of X ≅ SzymCat.of Y) :=
  ⟨fun h ↦ h.nonempty_szymIso, fun ⟨e⟩ ↦ EndCat.IsShiftEquivalent.of_szymIso e⟩

end SzymCat

end FranksRicheson

/-! ### Finite Relations and Separating Witnesses -/

section FinRelAndWitnesses

/-- The category $\mathrm{Rel}_{\mathrm{f}}$ of finite sets and binary relations, realized as the
full subcategory of `RelCat.{u}` spanned by `Finite` types. -/
abbrev FinRelCat :=
  ObjectProperty.FullSubcategory (C := RelCat.{u}) (fun X : RelCat.{u} ↦ Finite X)

namespace FinRelCat

/-- Construct an object of `FinRelCat.{u}` from a `Finite` type `α : Type u`. -/
@[expose]
def of (α : Type u) [Finite α] : FinRelCat.{u} := ⟨α, ‹Finite α›⟩

/-- The underlying `RelCat` object of `FinRelCat.of α` is `α`. -/
@[simp] lemma of_obj (α : Type u) [Finite α] : (of α).obj = (α : RelCat.{u}) := rfl

/-- The underlying type of any object `X : FinRelCat.{u}` is `Finite`. -/
theorem finite_obj (X : FinRelCat.{u}) : Finite (X.obj : Type u) := X.property

/-- Construct a morphism in `FinRelCat.{u}` from a binary relation `r : SetRel X.obj Y.obj`. -/
@[expose]
def homMk {X Y : FinRelCat.{u}} (r : SetRel X.obj Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk (RelCat.Hom.ofRel r)

/-- The underlying relation of `FinRelCat.homMk r` is `r`. -/
@[simp] lemma homMk_hom_rel {X Y : FinRelCat.{u}} (r : SetRel X.obj Y.obj) :
    (homMk r).hom.rel = r := rfl

/-- A morphism `r : X ⟶ Y` in `FinRelCat.{u}` is an isomorphism iff its underlying relation is
the graph of a bijection `e : (X.obj : Type u) ≃ (Y.obj : Type u)`. -/
theorem iso_iff_exists_equiv {X Y : FinRelCat.{u}} (r : X ⟶ Y) :
    IsIso r ↔ ∃ e : (X.obj : Type u) ≃ (Y.obj : Type u),
      RelCat.graphFunctor.map (TypeCat.ofHom e.toFun) = r.hom := by
  rw [← ObjectProperty.isIso_hom_iff, RelCat.rel_iso_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.toEquiv, hf⟩, fun ⟨e, he⟩ ↦ ⟨e.toIso, he⟩⟩

/-- Construct an isomorphism in `FinRelCat.{u}` from an equivalence between the underlying finite
types. -/
@[expose]
def graphIso {X Y : FinRelCat.{u}} (e : (X.obj : Type u) ≃ (Y.obj : Type u)) : X ≅ Y :=
  ObjectProperty.isoMk (P := fun Z : RelCat.{u} ↦ Finite Z) (RelCat.graphFunctor.mapIso e.toIso)

/-- Two objects in `FinRelCat.{u}` are isomorphic iff their underlying finite types are
equivalent. -/
theorem nonempty_iso_iff_nonempty_equiv (X Y : FinRelCat.{u}) :
    Nonempty (X ≅ Y) ↔ Nonempty ((X.obj : Type u) ≃ (Y.obj : Type u)) :=
  ⟨fun ⟨e⟩ ↦ ⟨((iso_iff_exists_equiv e.hom).mp e.isIso_hom).choose⟩, fun ⟨e⟩ ↦ ⟨graphIso e⟩⟩

/-- The graph embedding from finite types and functions into `FinRelCat.{u}`. -/
@[expose]
def finTypeToFinRel : ObjectProperty.FullSubcategory (C := Type u) Finite ⥤ FinRelCat.{u} where
  obj X := @FinRelCat.of X.obj X.property
  map f := FinRelCat.homMk (Function.graph f.hom)
  map_id _ := by ext ⟨_, _⟩; exact Iff.rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext; apply RelCat.Hom.ext; exact Function.graph_comp g.hom f.hom

/-- The graph embedding `FinRelCat.finTypeToFinRel` is faithful. -/
instance instFaithfulFinTypeToFinRel : finTypeToFinRel.{u}.Faithful where
  map_injective {X Y f g} h := by
    have hrel : Function.graph (f.hom : X.obj → Y.obj) =
        Function.graph (g.hom : X.obj → Y.obj) := congrArg (fun m ↦ m.hom.rel) h
    exact ObjectProperty.hom_ext (P := Finite)
      (TypeCat.homEquiv.injective (Function.graph_injective hrel))

end FinRelCat

section SeparatingWitnesses

/-- By the Franks--Richeson theorem, `(Bool, const false)` and `(PUnit, id)` are isomorphic in
`SzymCat (Type 0)`. -/
theorem nonempty_szymIso_boolConstFalseEnd_punitIdEnd :
    Nonempty (SzymCat.of boolConstFalseEnd ≅ SzymCat.of punitIdEnd) :=
  (SzymCat.isShiftEquivalent_iff_nonempty_iso _ _).mp
    isShiftEquivalent_boolConstFalseEnd_punitIdEnd

/-- Consequently, `(Bool, id)` and `(Bool, const false)` are not isomorphic in
`SzymCat (Type 0)`. -/
theorem isEmpty_szymIso_boolIdEnd_boolConstFalseEnd :
    IsEmpty (SzymCat.of boolIdEnd ≅ SzymCat.of boolConstFalseEnd) :=
  ⟨fun e ↦ not_isShiftEquivalent_boolIdEnd_boolConstFalseEnd
    (EndCat.IsShiftEquivalent.of_szymIso e)⟩

/-- Finite-relation endomorphism `(Bool, graph (const false))` in `EndCat FinRelCat.{0}`. -/
@[expose]
def boolConstFalseRelEnd : EndCat FinRelCat.{0} :=
  EndCat.of (FinRelCat.of Bool) (FinRelCat.homMk (Function.graph fun _ : Bool ↦ false))

/-- Finite-relation endomorphism `(PUnit, id)` in `EndCat FinRelCat.{0}`. -/
@[expose]
def punitIdRelEnd : EndCat FinRelCat.{0} :=
  have : Finite (PUnit : Type 0) :=
    Finite.intro (n := 1)
      ⟨fun _ ↦ 0, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun i ↦ Subsingleton.elim 0 i⟩
  EndCat.of (FinRelCat.of (PUnit : Type 0)) (𝟙 (FinRelCat.of (PUnit : Type 0)))

/-- Finite-relation endomorphism `(Bool, id)` in `EndCat FinRelCat.{0}`. -/
@[expose]
def boolIdRelEnd : EndCat FinRelCat.{0} :=
  EndCat.of (FinRelCat.of Bool) (𝟙 (FinRelCat.of Bool))

/-- `(Bool, graph (const false))` and `(PUnit, id)` are shift equivalent in `EndCat FinRelCat.{0}`
with lag `1`. -/
theorem isShiftEquivalent_boolConstFalseRelEnd_punitIdRelEnd :
    EndCat.IsShiftEquivalent boolConstFalseRelEnd punitIdRelEnd := by
  let rA : SetRel boolConstFalseRelEnd.obj.obj punitIdRelEnd.obj.obj :=
    Function.graph (α := Bool) (β := PUnit.{1}) fun _ ↦ PUnit.unit
  let rB : SetRel punitIdRelEnd.obj.obj boolConstFalseRelEnd.obj.obj :=
    Function.graph (α := PUnit.{1}) (β := Bool) fun _ ↦ false
  let A : boolConstFalseRelEnd ⟶ punitIdRelEnd :=
    ⟨FinRelCat.homMk rA, by ext ⟨_, _⟩; exact ⟨fun _ ↦ ⟨false, rfl, rfl⟩,
      fun _ ↦ ⟨PUnit.unit, rfl, rfl⟩⟩⟩
  let B : punitIdRelEnd ⟶ boolConstFalseRelEnd :=
    ⟨FinRelCat.homMk rB, by ext ⟨u, _⟩; exact ⟨fun ⟨_, _, hy⟩ ↦ ⟨u, rfl, hy⟩,
      fun ⟨_, _, hy⟩ ↦ ⟨false, rfl, hy⟩⟩⟩
  refine ⟨A, B, 1, ?_, ?_⟩
  · rw [EndCat.endoPow_one]; ext ⟨_, _⟩
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨PUnit.unit, rfl, hy⟩⟩
  · rw [EndCat.endoPow_one]; ext ⟨_, _⟩; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨false, rfl, rfl⟩⟩

/-- `(Bool, graph (const false))` and `(PUnit, id)` are not isomorphic in
`EndCat FinRelCat.{0}`. -/
theorem isEmpty_iso_boolConstFalseRelEnd_punitIdRelEnd :
    IsEmpty (boolConstFalseRelEnd ≅ punitIdRelEnd) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨φ⟩ := (FinRelCat.nonempty_iso_iff_nonempty_equiv _ _).mp ⟨EndCat.forget.mapIso e⟩
  change Bool ≃ PUnit.{1} at φ
  have h1 : φ true = φ false := rfl
  exact Bool.false_ne_true (φ.injective h1).symm

/-- `(Bool, id)` and `(Bool, graph (const false))` are not shift equivalent in
`EndCat FinRelCat.{0}`. -/
theorem not_isShiftEquivalent_boolIdRelEnd_boolConstFalseRelEnd :
    ¬ EndCat.IsShiftEquivalent boolIdRelEnd boolConstFalseRelEnd := by
  rintro ⟨A, B, ℓ, hAB, _⟩
  have hcomm : ∀ x y : Bool, (x, y) ∈ A.hom.hom.rel → y = false := by
    intro x y hxy
    have h1 : (x, y) ∈ (boolIdRelEnd.endo ≫ A.hom).hom.rel := by simpa [boolIdRelEnd] using hxy
    rw [← A.comm] at h1
    rcases h1 with ⟨_, _, hzy⟩
    exact (hzy : false = y).symm
  have hid : ∀ n : ℕ, boolIdRelEnd.endoPow n = 𝟙 (FinRelCat.of Bool) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [EndCat.endoPow_succ, ih]; exact Category.id_comp _
  rw [hid ℓ] at hAB
  have htt : (true, true) ∈ (A ≫ B).hom.hom.rel := by rw [hAB]; rfl
  have hff : (false, false) ∈ (A ≫ B).hom.hom.rel := by rw [hAB]; rfl
  rcases htt with ⟨y₁, hty₁, _⟩
  rcases hff with ⟨y₂, hfy₂, hy₂f⟩
  rw [hcomm true y₁ hty₁] at hty₁
  rw [hcomm false y₂ hfy₂] at hy₂f
  have htf : (true, false) ∈ (A ≫ B).hom.hom.rel := ⟨false, hty₁, hy₂f⟩
  rw [hAB] at htf
  exact Bool.false_ne_true htf.symm

end SeparatingWitnesses

end FinRelAndWitnesses

end CategoryTheory
