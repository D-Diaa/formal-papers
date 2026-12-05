module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Endomorphism Categories, Morphism Iteration, and Shift Equivalence

This module develops the categorical theory of endomorphism pairs (`CategoryTheory.EndCat`),
morphism iteration (`CategoryTheory.EndCat.endoPow`), shift equivalence
(`CategoryTheory.EndCat.IsShiftEquivalent`), functoriality under arbitrary functors
(`CategoryTheory.Functor.mapEndCat`), and concrete `[Nontrivial]` separating witnesses in
`EndCat (Type 0)`.

## Main declarations

- `CategoryTheory.EndCat`, `CategoryTheory.EndCat.Hom`, `CategoryTheory.EndCat.instCategory`,
  `CategoryTheory.EndCat.forget`, `CategoryTheory.EndCat.endoPow`, `CategoryTheory.EndCat.powHom`,
  `CategoryTheory.EndCat.toEnd`, `CategoryTheory.EndCat.ofEnd`
- `CategoryTheory.EndCat.IsShiftEquivalent`, `CategoryTheory.EndCat.IsShiftEquivalent.equivalence`,
  `CategoryTheory.EndCat.isShiftEquivalent_of_iso`, `CategoryTheory.Functor.mapEndCat`,
  `CategoryTheory.EndCat.IsShiftEquivalent.map`,
  `CategoryTheory.EndCat.IsShiftEquivalent.iff_of_fullyFaithful`
- `CategoryTheory.boolConstFalseEnd`, `CategoryTheory.punitIdEnd`, `CategoryTheory.boolIdEnd`,
  `CategoryTheory.isShiftEquivalent_boolConstFalseEnd_punitIdEnd`,
  `CategoryTheory.isEmpty_iso_boolConstFalseEnd_punitIdEnd`,
  `CategoryTheory.not_isShiftEquivalent_boolIdEnd_boolConstFalseEnd`
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

section EndCat

variable {C : Type u} [Category.{v} C]

/-- An object of the endomorphism category $\mathrm{End}(\mathcal{C})$: a pair `(obj, endo)`
consisting of an object `obj : C` equipped with an endomorphism `endo : obj ⟶ obj`. -/
@[ext]
structure EndCat (C : Type u) [Category.{v} C] where
  of ::
  /-- Underlying object in `C`. -/
  obj : C
  /-- Distinguished endomorphism of `obj`. -/
  endo : obj ⟶ obj

namespace EndCat

instance [Inhabited C] : Inhabited (EndCat C) := ⟨of default (𝟙 _)⟩

instance [Nontrivial C] : Nontrivial (EndCat C) :=
  let ⟨X, Y, hXY⟩ := exists_pair_ne C
  ⟨⟨of X (𝟙 X), of Y (𝟙 Y), fun h ↦ hXY (congrArg EndCat.obj h)⟩⟩

/-- A morphism $A : (X, f) \to (Y, g)$ in $\mathrm{End}(\mathcal{C})$ is a morphism
$A : X \to Y$ in $\mathcal{C}$ satisfying `hom ≫ Y.endo = X.endo ≫ hom`. -/
@[ext]
structure Hom (X Y : EndCat C) where
  /-- Underlying morphism between the objects in `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- Equivariance with respect to the distinguished endomorphisms. -/
  comm : hom ≫ Y.endo = X.endo ≫ hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- The category structure on `EndCat C`. -/
instance instCategory : Category.{v} (EndCat C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp⟩
  id_comp f := by ext; exact Category.id_comp f.hom
  comp_id f := by ext; exact Category.comp_id f.hom
  assoc f g h := by ext; exact Category.assoc f.hom g.hom h.hom

/-- Two morphisms in `EndCat C` are equal if their underlying morphisms in `C` are equal. -/
@[ext]
lemma hom_ext {X Y : EndCat C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The underlying morphism of the identity morphism in `EndCat C` is `𝟙 X.obj`. -/
@[simp]
lemma id_hom (X : EndCat C) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

/-- The underlying morphism of a composition in `EndCat C` is the composition of the underlying
morphisms. -/
@[simp, reassoc]
lemma comp_hom {X Y Z : EndCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `EndCat C` from an isomorphism `e : X.obj ≅ Y.obj` intertwining
the distinguished endomorphisms. -/
def isoMk {X Y : EndCat C} (e : X.obj ≅ Y.obj) (h : e.hom ≫ Y.endo = X.endo ≫ e.hom) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    calc e.inv ≫ X.endo = e.inv ≫ (X.endo ≫ e.hom) ≫ e.inv := by simp
      _ = e.inv ≫ (e.hom ≫ Y.endo) ≫ e.inv := by rw [h]
      _ = Y.endo ≫ e.inv := by simp⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
lemma isoMk_hom_hom {X Y : EndCat C} (e : X.obj ≅ Y.obj)
    (h : e.hom ≫ Y.endo = X.endo ≫ e.hom) : (isoMk e h).hom.hom = e.hom := rfl

@[simp]
lemma isoMk_inv_hom {X Y : EndCat C} (e : X.obj ≅ Y.obj)
    (h : e.hom ≫ Y.endo = X.endo ≫ e.hom) : (isoMk e h).inv.hom = e.inv := rfl

/-- A morphism in `EndCat C` is an isomorphism iff its underlying morphism in `C` is one. -/
theorem isIso_iff {X Y : EndCat C} (f : X ⟶ Y) : IsIso f ↔ IsIso f.hom :=
  ⟨fun _ ↦ ⟨⟨(inv f).hom, by rw [← comp_hom, IsIso.hom_inv_id, id_hom],
    by rw [← comp_hom, IsIso.inv_hom_id, id_hom]⟩⟩,
   fun _ ↦ (isoMk (asIso f.hom) f.comm).isIso_hom⟩

/-- The forgetful functor `EndCat C ⥤ C` sending `(X, f)` to `X`. -/
def forget : EndCat C ⥤ C where
  obj X := X.obj
  map f := f.hom

@[simp] lemma forget_obj (X : EndCat C) : (forget (C := C)).obj X = X.obj := rfl

@[simp] lemma forget_map {X Y : EndCat C} (f : X ⟶ Y) : (forget (C := C)).map f = f.hom := rfl

/-- `EndCat.forget` is faithful. -/
instance instFaithfulForget : (forget (C := C)).Faithful where
  map_injective h := hom_ext h

/-- The $n$-fold iterate $f^n : X \to X$ of the distinguished endomorphism of `X : EndCat C`. -/
def endoPow (X : EndCat C) : ℕ → (X.obj ⟶ X.obj)
  | 0 => 𝟙 X.obj
  | n + 1 => X.endoPow n ≫ X.endo

/-- The $0$-th iterate of the distinguished endomorphism is the identity morphism. -/
@[simp] lemma endoPow_zero (X : EndCat C) : X.endoPow 0 = 𝟙 X.obj := rfl

/-- The first iterate of the distinguished endomorphism is the endomorphism itself. -/
lemma endoPow_one (X : EndCat C) : X.endoPow 1 = X.endo := Category.id_comp X.endo

/-- Inductive step for `EndCat.endoPow`: `X.endoPow (n + 1) = X.endoPow n ≫ X.endo`. -/
@[simp] lemma endoPow_succ (X : EndCat C) (n : ℕ) :
    X.endoPow (n + 1) = X.endoPow n ≫ X.endo := rfl

/-- An endomorphism commutes with all of its iterates. -/
@[reassoc (attr := simp)]
lemma endo_comp_endoPow (X : EndCat C) (n : ℕ) :
    X.endo ≫ X.endoPow n = X.endoPow n ≫ X.endo := by
  induction n with
  | zero => simp
  | succ n ih => rw [endoPow_succ, ← Category.assoc, ih, Category.assoc]

/-- Opposite-sided inductive step: `X.endoPow (n + 1) = X.endo ≫ X.endoPow n`. -/
lemma endoPow_succ' (X : EndCat C) (n : ℕ) : X.endoPow (n + 1) = X.endo ≫ X.endoPow n := by
  rw [endoPow_succ, endo_comp_endoPow]

/-- Composition of iterates adds exponents: `X.endoPow m ≫ X.endoPow n = X.endoPow (m + n)`. -/
@[reassoc (attr := simp)]
lemma endoPow_add (X : EndCat C) (m n : ℕ) :
    X.endoPow m ≫ X.endoPow n = X.endoPow (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [endoPow_succ, ← Category.assoc, ih, ← Nat.add_assoc, endoPow_succ]

/-- Iterates of the same endomorphism commute with one another. -/
lemma endoPow_comm_endoPow (X : EndCat C) (m n : ℕ) :
    X.endoPow m ≫ X.endoPow n = X.endoPow n ≫ X.endoPow m := by
  rw [endoPow_add, endoPow_add, Nat.add_comm]

/-- Any morphism `f : X ⟶ Y` in `EndCat C` intertwines the $n$-th iterates. -/
@[reassoc (attr := simp)]
lemma endoPow_comm {X Y : EndCat C} (f : X ⟶ Y) (n : ℕ) :
    f.hom ≫ Y.endoPow n = X.endoPow n ≫ f.hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [endoPow_succ, endoPow_succ, ← Category.assoc, ih, Category.assoc, f.comm, ← Category.assoc]

/-- The $n$-th iterate `X.endoPow n` packaged as an endomorphism `X ⟶ X` in `EndCat C`. -/
def powHom (X : EndCat C) (n : ℕ) : X ⟶ X where
  hom := X.endoPow n
  comm := by simp

/-- The underlying morphism in `C` of `X.powHom n` is `X.endoPow n`. -/
@[simp] lemma powHom_hom (X : EndCat C) (n : ℕ) : (X.powHom n).hom = X.endoPow n := rfl

@[simp] lemma powHom_zero (X : EndCat C) : X.powHom 0 = 𝟙 X := by ext; simp

@[simp] lemma powHom_add (X : EndCat C) (m n : ℕ) :
    X.powHom m ≫ X.powHom n = X.powHom (m + n) := by ext; simp

/-- View `X : EndCat C` as an element of the endomorphism monoid `CategoryTheory.End X.obj`. -/
def toEnd (X : EndCat C) : End X.obj := End.of X.endo

@[simp] lemma toEnd_asHom (X : EndCat C) : X.toEnd.asHom = X.endo := rfl

/-- Construct an object of `EndCat C` from `X : C` and `f : End X`. -/
def ofEnd {X : C} (f : End X) : EndCat C := of X f.asHom

@[simp] lemma ofEnd_obj {X : C} (f : End X) : (ofEnd f).obj = X := rfl

@[simp] lemma ofEnd_endo {X : C} (f : End X) : (ofEnd f).endo = f.asHom := rfl

/-- Powers in `CategoryTheory.End X.obj` coincide with `EndCat.endoPow`. -/
theorem toEnd_pow_asHom (X : EndCat C) (n : ℕ) : (X.toEnd ^ n).asHom = X.endoPow n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, End.mul_asHom, toEnd_asHom, ih, endoPow_succ']

end EndCat

end EndCat

section ShiftEquivalence

variable {C : Type u} [Category.{v} C]

namespace EndCat

/-- Two objects `X Y : EndCat C` are *shift equivalent* (`IsShiftEquivalent X Y`) if there exist
morphisms `A : X ⟶ Y` and `B : Y ⟶ X` and `ℓ : ℕ` with `(A ≫ B).hom = X.endoPow ℓ` and
`(B ≫ A).hom = Y.endoPow ℓ`. -/
def IsShiftEquivalent (X Y : EndCat C) : Prop :=
  ∃ (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ),
    (A ≫ B).hom = X.endoPow ℓ ∧ (B ≫ A).hom = Y.endoPow ℓ

/-- Definitional equality for `EndCat.IsShiftEquivalent`. -/
lemma isShiftEquivalent_def (X Y : EndCat C) :
    IsShiftEquivalent X Y = (∃ (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ),
      (A ≫ B).hom = X.endoPow ℓ ∧ (B ≫ A).hom = Y.endoPow ℓ) := rfl

@[grind =]
lemma isShiftEquivalent_iff (X Y : EndCat C) :
    IsShiftEquivalent X Y ↔ ∃ (A : X ⟶ Y) (B : Y ⟶ X) (ℓ : ℕ),
      (A ≫ B).hom = X.endoPow ℓ ∧ (B ≫ A).hom = Y.endoPow ℓ := Iff.rfl

namespace IsShiftEquivalent

/-- Shift equivalence is reflexive (witnessed by `𝟙 X` and lag `0`). -/
theorem refl (X : EndCat C) : IsShiftEquivalent X X := ⟨𝟙 X, 𝟙 X, 0, by simp, by simp⟩

/-- Shift equivalence is symmetric. -/
theorem symm {X Y : EndCat C} (h : IsShiftEquivalent X Y) : IsShiftEquivalent Y X :=
  let ⟨A, B, ℓ, hAB, hBA⟩ := h; ⟨B, A, ℓ, hBA, hAB⟩

/-- Shift equivalence is transitive: composing lags `ℓ₁` and `ℓ₂` gives lag `ℓ₁ + ℓ₂`. -/
theorem trans {X Y Z : EndCat C} (h₁ : IsShiftEquivalent X Y) (h₂ : IsShiftEquivalent Y Z) :
    IsShiftEquivalent X Z := by
  obtain ⟨A₁, B₁, ℓ₁, hAB₁, hBA₁⟩ := h₁
  obtain ⟨A₂, B₂, ℓ₂, hAB₂, hBA₂⟩ := h₂
  refine ⟨A₁ ≫ A₂, B₂ ≫ B₁, ℓ₁ + ℓ₂, ?_, ?_⟩
  · calc ((A₁ ≫ A₂) ≫ (B₂ ≫ B₁)).hom = A₁.hom ≫ (A₂ ≫ B₂).hom ≫ B₁.hom := by simp [Category.assoc]
      _ = A₁.hom ≫ Y.endoPow ℓ₂ ≫ B₁.hom := by rw [hAB₂]
      _ = X.endoPow ℓ₂ ≫ (A₁ ≫ B₁).hom := by simp
      _ = X.endoPow (ℓ₁ + ℓ₂) := by rw [hAB₁]; simp [Nat.add_comm]
  · calc ((B₂ ≫ B₁) ≫ (A₁ ≫ A₂)).hom = B₂.hom ≫ (B₁ ≫ A₁).hom ≫ A₂.hom := by simp [Category.assoc]
      _ = B₂.hom ≫ Y.endoPow ℓ₁ ≫ A₂.hom := by rw [hBA₁]
      _ = Z.endoPow ℓ₁ ≫ (B₂ ≫ A₂).hom := by simp
      _ = Z.endoPow (ℓ₁ + ℓ₂) := by rw [hBA₂]; simp

/-- Shift equivalence forms an `_root_.Equivalence` relation on `EndCat C`. -/
theorem equivalence : _root_.Equivalence (IsShiftEquivalent (C := C)) := ⟨refl, symm, trans⟩

end IsShiftEquivalent

/-- Isomorphic objects of `EndCat C` are shift equivalent (with lag `0`). -/
theorem isShiftEquivalent_of_iso {X Y : EndCat C} (e : X ≅ Y) : IsShiftEquivalent X Y :=
  ⟨e.hom, e.inv, 0, by simp, by simp⟩

end EndCat

namespace Functor

variable {D : Type u'} [Category.{v'} D]

/-- A functor `F : C ⥤ D` induces `F.mapEndCat : EndCat C ⥤ EndCat D` sending `(X, f)` to
`(F.obj X, F.map f)`. -/
def mapEndCat (F : C ⥤ D) : EndCat C ⥤ EndCat D where
  obj X := EndCat.of (F.obj X.obj) (F.map X.endo)
  map f := ⟨F.map f.hom, by rw [← F.map_comp, f.comm, F.map_comp]⟩
  map_id X := by ext; exact F.map_id X.obj
  map_comp f g := by ext; exact F.map_comp f.hom g.hom

@[simp] lemma mapEndCat_obj_obj (F : C ⥤ D) (X : EndCat C) :
    (F.mapEndCat.obj X).obj = F.obj X.obj := rfl

@[simp] lemma mapEndCat_obj_endo (F : C ⥤ D) (X : EndCat C) :
    (F.mapEndCat.obj X).endo = F.map X.endo := rfl

@[simp] lemma mapEndCat_map_hom (F : C ⥤ D) {X Y : EndCat C} (f : X ⟶ Y) :
    (F.mapEndCat.map f).hom = F.map f.hom := rfl

/-- `F.mapEndCat` preserves `n`-fold iterates of distinguished endomorphisms. -/
@[simp]
lemma mapEndCat_endoPow (F : C ⥤ D) (X : EndCat C) (n : ℕ) :
    (F.mapEndCat.obj X).endoPow n = F.map (X.endoPow n) := by
  induction n with
  | zero => exact (F.map_id X.obj).symm
  | succ n ih =>
    rw [EndCat.endoPow_succ, EndCat.endoPow_succ, F.map_comp]
    exact congrArg (· ≫ F.map X.endo) ih

/-- `F.mapEndCat` sends `X.powHom n` to `(F.mapEndCat.obj X).powHom n`. -/
lemma mapEndCat_powHom (F : C ⥤ D) (X : EndCat C) (n : ℕ) :
    F.mapEndCat.map (X.powHom n) = (F.mapEndCat.obj X).powHom n := by ext; simp

/-- `F.mapEndCat` commutes with the forgetful functors to `C` and `D`. -/
def mapEndCatCompForgetIso (F : C ⥤ D) :
    F.mapEndCat ⋙ EndCat.forget ≅ EndCat.forget ⋙ F := Iso.refl _

end Functor

namespace EndCat.IsShiftEquivalent

variable {D : Type u'} [Category.{v'} D]

/-- Every functor `F : C ⥤ D` preserves shift equivalence via `F.mapEndCat`. -/
theorem map {X Y : EndCat C} (h : IsShiftEquivalent X Y) (F : C ⥤ D) :
    IsShiftEquivalent (F.mapEndCat.obj X) (F.mapEndCat.obj Y) := by
  obtain ⟨A, B, ℓ, hAB, hBA⟩ := h
  refine ⟨F.mapEndCat.map A, F.mapEndCat.map B, ℓ, ?_, ?_⟩
  · rw [F.mapEndCat_endoPow]; exact (F.map_comp A.hom B.hom).symm.trans (congrArg F.map hAB)
  · rw [F.mapEndCat_endoPow]; exact (F.map_comp B.hom A.hom).symm.trans (congrArg F.map hBA)

/-- A fully faithful functor `F : C ⥤ D` preserves and reflects shift equivalence. -/
theorem iff_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] (X Y : EndCat C) :
    IsShiftEquivalent (F.mapEndCat.obj X) (F.mapEndCat.obj Y) ↔ IsShiftEquivalent X Y := by
  refine ⟨?_, fun h ↦ h.map F⟩
  rintro ⟨A, B, ℓ, hAB, hBA⟩
  let fA : F.obj X.obj ⟶ F.obj Y.obj := A.hom
  let fB : F.obj Y.obj ⟶ F.obj X.obj := B.hom
  have hA : F.preimage fA ≫ Y.endo = X.endo ≫ F.preimage fA :=
    F.map_injective (by rw [F.map_comp, F.map_comp, F.map_preimage]; exact A.comm)
  have hB : F.preimage fB ≫ X.endo = Y.endo ≫ F.preimage fB :=
    F.map_injective (by rw [F.map_comp, F.map_comp, F.map_preimage]; exact B.comm)
  let A₀ : X ⟶ Y := ⟨F.preimage fA, hA⟩
  let B₀ : Y ⟶ X := ⟨F.preimage fB, hB⟩
  refine ⟨A₀, B₀, ℓ, F.map_injective ?_, F.map_injective ?_⟩
  · have hcomp : F.map (A₀ ≫ B₀).hom = (A ≫ B).hom := by
      rw [comp_hom, F.map_comp, F.map_preimage, F.map_preimage]; rfl
    rw [hcomp, hAB, F.mapEndCat_endoPow]
  · have hcomp : F.map (B₀ ≫ A₀).hom = (B ≫ A).hom := by
      rw [comp_hom, F.map_comp, F.map_preimage, F.map_preimage]; rfl
    rw [hcomp, hBA, F.mapEndCat_endoPow]

end EndCat.IsShiftEquivalent

end ShiftEquivalence

section SetWitnesses

/-- Endomorphism `(Bool, const false)` in `EndCat (Type 0)` on the `[Nontrivial]` carrier
`Bool`. -/
def boolConstFalseEnd : EndCat (Type 0) := EndCat.of Bool (TypeCat.ofHom fun _ ↦ false)

/-- Endomorphism `(PUnit, id)` in `EndCat (Type 0)`. -/
def punitIdEnd : EndCat (Type 0) := EndCat.of PUnit (𝟙 PUnit)

/-- Endomorphism `(Bool, id)` in `EndCat (Type 0)` on the `[Nontrivial]` carrier `Bool`. -/
def boolIdEnd : EndCat (Type 0) := EndCat.of Bool (𝟙 Bool)

@[simp] lemma boolConstFalseEnd_obj : boolConstFalseEnd.obj = Bool := rfl

@[simp] lemma boolConstFalseEnd_endo :
    boolConstFalseEnd.endo = TypeCat.ofHom (fun _ ↦ false) := rfl

@[simp] lemma punitIdEnd_obj : punitIdEnd.obj = PUnit := rfl

@[simp] lemma punitIdEnd_endo : punitIdEnd.endo = 𝟙 PUnit := rfl

@[simp] lemma boolIdEnd_obj : boolIdEnd.obj = Bool := rfl

@[simp] lemma boolIdEnd_endo : boolIdEnd.endo = 𝟙 Bool := rfl

/-- `(Bool, const false)` and `(PUnit, id)` are shift equivalent in `EndCat (Type 0)` with lag
`1`. -/
theorem isShiftEquivalent_boolConstFalseEnd_punitIdEnd :
    EndCat.IsShiftEquivalent boolConstFalseEnd punitIdEnd :=
  ⟨⟨TypeCat.ofHom fun _ ↦ PUnit.unit, rfl⟩, ⟨TypeCat.ofHom fun _ ↦ false, rfl⟩, 1,
    by ext _; rfl, by ext _; rfl⟩

/-- Separating witness showing shift equivalence is strictly coarser than isomorphism in
`EndCat (Type 0)`. -/
theorem isEmpty_iso_boolConstFalseEnd_punitIdEnd :
    IsEmpty (boolConstFalseEnd ≅ punitIdEnd) := by
  refine ⟨fun e ↦ ?_⟩
  have hinv := congrArg EndCat.Hom.hom e.hom_inv_id
  have ht : e.inv.hom (e.hom.hom true) = true := congr($hinv true)
  have hf : e.inv.hom (e.hom.hom false) = false := congr($hinv false)
  have heq : e.hom.hom true = e.hom.hom false := by change PUnit.unit = PUnit.unit; rfl
  rw [heq, hf] at ht
  exact Bool.false_ne_true ht

/-- Non-shift-equivalence witness on `[Nontrivial]` `Bool`: `(Bool, id)` and
`(Bool, const false)` are not shift equivalent in `EndCat (Type 0)`. -/
theorem not_isShiftEquivalent_boolIdEnd_boolConstFalseEnd :
    ¬ EndCat.IsShiftEquivalent boolIdEnd boolConstFalseEnd := by
  rintro ⟨A, B, ℓ, hAB, _⟩
  have hcomm : ∀ b : Bool, A.hom b = false := fun b ↦ (congr($(A.comm) b)).symm
  have hid : ∀ n : ℕ, boolIdEnd.endoPow n = 𝟙 boolIdEnd.obj := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [EndCat.endoPow_succ, ih]; exact Category.id_comp _
  have hconst : (A ≫ B).hom true = (A ≫ B).hom false := by
    change B.hom (A.hom true) = B.hom (A.hom false)
    rw [hcomm true, hcomm false]
  rw [hAB, hid ℓ] at hconst
  exact Bool.false_ne_true hconst.symm

end SetWitnesses

end CategoryTheory
