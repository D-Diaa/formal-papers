module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.Basic

import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# $n$-$\Sigma$-Sequences, Morphisms, Weak Isomorphisms, and Identity Shifts

This module develops the category of Geiss–Keller–Oppermann $n$-$\Sigma$-sequences
(`PaperLib.CategoryTheory.HigherAngulated.NAngle`) in categories equipped with a $\mathbb{Z}$-shift:

1. **$n$-$\Sigma$-sequences and morphisms**: objects `NAngle C n`, raw morphism commutativity
   `IsNAngleMorphism`, bundled morphisms `NAngleMorphism`, weak isomorphisms
   `NAngleMorphism.IsWeakIso`, the category instance `NAngle.instCategory`, and object evaluation
   functors `NAngle.evalFunctor`.
2. **Componentwise isomorphisms and transport**: `NAngle.isoMk`, `NAngle.componentIso`,
   `NAngle.isIso_iff_forall_isIso_hom`, `NAngle.isIso_shift_iff`, weak-isomorphism stability under
   composition with isomorphisms, and object-family transport `NAngle.transportIso` /
   `NAngle.transportIsoIso`.
3. **Preadditive structure and zero object**: componentwise `AddCommGroup` and `Preadditive`
   instances on `NAngle C n`, additivity of `NAngle.evalFunctor`, sign involution
   `PaperLib.CategoryTheory.HigherAngulated.negOnePow_smul_self`, and the explicit zero sequence
   `NAngle.zero` equipping `NAngle C n` with `HasZeroObject`.
4. **Identity-shift wrapper and `[Nontrivial]` witnesses**: `TrivialShift C` endowing any category
   with the identity $\mathbb{Z}$-shift, together with separating non-vacuity and non-tautology
   witnesses for `IsNAngleMorphism`, `NAngleMorphism.IsWeakIso`, and `IsIso`.

## Main declarations

- `PaperLib.CategoryTheory.HigherAngulated.lastIdx`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle`,
  `PaperLib.CategoryTheory.HigherAngulated.IsNAngleMorphism`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngleMorphism`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngleMorphism.IsWeakIso`.
- `PaperLib.CategoryTheory.HigherAngulated.NAngle.instCategory`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.homMk`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.evalFunctor`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.isoMk`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.componentIso`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.isIso_iff_forall_isIso_hom`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.isIso_shift_iff`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.transportIso`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.transportIsoIso`.
- `PaperLib.CategoryTheory.HigherAngulated.NAngle.instPreadditive`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.instAdditiveEvalFunctor`,
  `PaperLib.CategoryTheory.HigherAngulated.negOnePow_smul_self`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.zero`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.isZero_iff_forall_isZero`,
  `PaperLib.CategoryTheory.HigherAngulated.NAngle.instHasZeroObject`.
- `PaperLib.CategoryTheory.HigherAngulated.TrivialShift`,
  `PaperLib.CategoryTheory.HigherAngulated.TrivialShift.shiftIso`,
  `PaperLib.CategoryTheory.HigherAngulated.exists_isNAngleMorphism_nontrivial`,
  `PaperLib.CategoryTheory.HigherAngulated.exists_not_isNAngleMorphism_nontrivial`,
  `PaperLib.CategoryTheory.HigherAngulated.exists_isWeakIso_nontrivial`,
  `PaperLib.CategoryTheory.HigherAngulated.exists_isWeakIso_not_isIso_nontrivial`,
  `PaperLib.CategoryTheory.HigherAngulated.exists_not_isWeakIso_nontrivial`.
-/

public section

section NAngleDefs

namespace PaperLib.CategoryTheory.HigherAngulated

open _root_.CategoryTheory _root_.CategoryTheory.Category

/-- The last index `⟨n - 1, _⟩` in `Fin n` when `[NeZero n]`. -/
@[expose] def lastIdx (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩

@[simp, grind =] lemma val_lastIdx (n : ℕ) [NeZero n] : (lastIdx n).1 = n - 1 := rfl

lemma lastIdx_def (n : ℕ) [NeZero n] : lastIdx n = ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ := rfl

/-- The last index `lastIdx n` has no successor in `Fin n`. -/
lemma not_lastIdx_add_one_lt (n : ℕ) [NeZero n] : ¬ ((lastIdx n).1 + 1 < n) := by
  have := Nat.pos_of_ne_zero (NeZero.ne n); simp only [val_lastIdx]; lia

/-- Any index `i : Fin n` with `¬ (i.1 + 1 < n)` equals `lastIdx n`. -/
lemma eq_lastIdx_of_not_lt {n : ℕ} [NeZero n] (i : Fin n) (hi : ¬ (i.1 + 1 < n)) :
    i = lastIdx n := by ext; simp only [val_lastIdx]; lia

/-- An $n$-$\Sigma$-sequence in a category `C` equipped with a $\mathbb{Z}$-shift, indexed over
`Fin n` for `[NeZero n]`. This structure bundles object data $A_0, \dots, A_{n-1}$, internal
morphisms $\alpha_i : A_i \to A_{i+1}$ for $i + 1 < n$, and a connecting morphism
$\alpha_{n-1} : A_{n-1} \to A_0\llbracket 1 \rrbracket$. -/
structure NAngle (C : Type*) [Category* C] [HasShift C ℤ] (n : ℕ) [NeZero n] where
  /-- The $i$-th object $A_i$ of the $n$-$\Sigma$-sequence for $i \in \mathrm{Fin}\,n$. -/
  obj : Fin n → C
  /-- The $i$-th internal morphism $\alpha_i : A_i \to A_{i+1}$ for $i + 1 < n$. -/
  mor : ∀ (i : Fin n) (hi : i.1 + 1 < n), obj i ⟶ obj ⟨i.1 + 1, hi⟩
  /-- The connecting morphism $\alpha_{n-1} : A_{n-1} \to A_0\llbracket 1 \rrbracket$. -/
  endMor : obj (lastIdx n) ⟶ (obj 0)⟦(1 : ℤ)⟧

attribute [simp, grind =] NAngle.mk.injEq

namespace NAngle

variable {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]

@[simp] lemma mk_obj (obj : Fin n → C)
    (mor : ∀ (i : Fin n) (hi : i.1 + 1 < n), obj i ⟶ obj ⟨i.1 + 1, hi⟩)
    (endMor : obj (lastIdx n) ⟶ (obj 0)⟦(1 : ℤ)⟧) (i : Fin n) :
    (NAngle.mk obj mor endMor).obj i = obj i := rfl

@[simp] lemma mk_mor (obj : Fin n → C)
    (mor : ∀ (i : Fin n) (hi : i.1 + 1 < n), obj i ⟶ obj ⟨i.1 + 1, hi⟩)
    (endMor : obj (lastIdx n) ⟶ (obj 0)⟦(1 : ℤ)⟧) (i : Fin n) (hi : i.1 + 1 < n) :
    (NAngle.mk obj mor endMor).mor i hi = mor i hi := rfl

@[simp] lemma mk_endMor (obj : Fin n → C)
    (mor : ∀ (i : Fin n) (hi : i.1 + 1 < n), obj i ⟶ obj ⟨i.1 + 1, hi⟩)
    (endMor : obj (lastIdx n) ⟶ (obj 0)⟦(1 : ℤ)⟧) :
    (NAngle.mk obj mor endMor).endMor = endMor := rfl

end NAngle

/-- Commutativity predicate for a family of component morphisms `hom i : A.obj i ⟶ B.obj i`
($i \in \mathrm{Fin}\,n$) to form a morphism of $n$-$\Sigma$-sequences $A_\bullet \to B_\bullet$:
every internal square commutes and the connecting square commutes with `(hom 0)⟦(1 : ℤ)⟧'`. -/
@[expose] def IsNAngleMorphism {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    (A B : NAngle C n) (hom : ∀ i : Fin n, A.obj i ⟶ B.obj i) : Prop :=
  (∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ hom ⟨i.1 + 1, hi⟩ = hom i ≫ B.mor i hi) ∧
  A.endMor ≫ (hom 0)⟦(1 : ℤ)⟧' = hom (lastIdx n) ≫ B.endMor

@[grind =]
lemma isNAngleMorphism_iff {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    (A B : NAngle C n) (hom : ∀ i : Fin n, A.obj i ⟶ B.obj i) : IsNAngleMorphism A B hom ↔
      (∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ hom ⟨i.1 + 1, hi⟩ = hom i ≫ B.mor i hi) ∧
      A.endMor ≫ (hom 0)⟦(1 : ℤ)⟧' = hom (lastIdx n) ≫ B.endMor := Iff.rfl

/-- The componentwise identity family is a morphism of $n$-$\Sigma$-sequences `A ⟶ A`. -/
lemma isNAngleMorphism_id {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    (A : NAngle C n) : IsNAngleMorphism A A (fun i ↦ 𝟙 (A.obj i)) := ⟨fun _ _ ↦ by simp, by simp⟩

/-- Componentwise composition preserves the `IsNAngleMorphism` commutativity predicate. -/
lemma IsNAngleMorphism.comp {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    {A B D : NAngle C n} {f : ∀ i : Fin n, A.obj i ⟶ B.obj i} {g : ∀ i : Fin n, B.obj i ⟶ D.obj i}
    (hf : IsNAngleMorphism A B f) (hg : IsNAngleMorphism B D g) :
    IsNAngleMorphism A D (fun i ↦ f i ≫ g i) :=
  ⟨fun i hi ↦ by rw [← assoc, hf.1 i hi, assoc, hg.1 i hi, assoc],
    by rw [Functor.map_comp, ← assoc, hf.2, assoc, hg.2, assoc]⟩

/-- The componentwise inverses of an isomorphism family satisfying `IsNAngleMorphism A B f`
satisfy `IsNAngleMorphism B A (fun i ↦ inv (f i))`. -/
lemma IsNAngleMorphism.inv_of_isIso {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i) [∀ i, IsIso (f i)]
    (hf : IsNAngleMorphism A B f) : IsNAngleMorphism B A (fun i ↦ inv (f i)) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · dsimp only
    rw [← cancel_mono (f ⟨i.1 + 1, hi⟩), assoc, assoc, IsIso.inv_hom_id, comp_id,
      hf.1 i hi, IsIso.inv_hom_id_assoc]
  · dsimp only
    rw [← cancel_mono ((f 0)⟦(1 : ℤ)⟧'), assoc, assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      _root_.CategoryTheory.Functor.map_id, comp_id, hf.2, IsIso.inv_hom_id_assoc]

/-- The type of morphisms of $n$-$\Sigma$-sequences from `A` to `B`, defined as component families
satisfying `IsNAngleMorphism`. -/
@[expose] def NAngleMorphism {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    (A B : NAngle C n) : Type _ :=
  { hom : ∀ i : Fin n, A.obj i ⟶ B.obj i // IsNAngleMorphism A B hom }

end PaperLib.CategoryTheory.HigherAngulated

end NAngleDefs

section NAngleCategory

namespace PaperLib.CategoryTheory.HigherAngulated

open _root_.CategoryTheory _root_.CategoryTheory.Category

namespace NAngleMorphism

variable {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]

/-- The $i$-th component morphism $A_i \to B_i$ of a morphism of $n$-$\Sigma$-sequences. -/
@[expose] def hom {A B : NAngle C n} (φ : NAngleMorphism A B) (i : Fin n) : A.obj i ⟶ B.obj i :=
  φ.1 i

lemma hom_def {A B : NAngle C n} (φ : NAngleMorphism A B) (i : Fin n) : φ.hom i = φ.1 i := rfl

@[simp, grind =]
lemma coe_mk_hom {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hf : IsNAngleMorphism A B f) (i : Fin n) :
    hom (⟨f, hf⟩ : NAngleMorphism A B) i = f i := rfl

/-- Construct a morphism of $n$-$\Sigma$-sequences from its components and commutativity proofs. -/
@[expose] def mk {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) : NAngleMorphism A B :=
  ⟨f, hcomm, hend⟩

lemma mk_def {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) :
    mk f hcomm hend = ⟨f, hcomm, hend⟩ := rfl

@[simp, grind =] lemma mk_hom {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) (i : Fin n) :
    (mk f hcomm hend).hom i = f i := rfl

@[ext]
lemma ext {A B : NAngle C n} {φ ψ : NAngleMorphism A B} (h : ∀ i : Fin n, φ.hom i = ψ.hom i) :
    φ = ψ := Subtype.ext (funext h)

/-- The component family of a bundled `NAngleMorphism` satisfies `IsNAngleMorphism`. -/
lemma isNAngleMorphism_hom {A B : NAngle C n} (φ : NAngleMorphism A B) :
    IsNAngleMorphism A B φ.hom := φ.2

/-- Internal square commutativity of a morphism of $n$-$\Sigma$-sequences at index `i` with
`i.1 + 1 < n`. -/
@[reassoc] lemma comm {A B : NAngle C n} (φ : NAngleMorphism A B) (i : Fin n) (hi : i.1 + 1 < n) :
    A.mor i hi ≫ φ.hom ⟨i.1 + 1, hi⟩ = φ.hom i ≫ B.mor i hi := φ.2.1 i hi

/-- Connecting square commutativity of a morphism of $n$-$\Sigma$-sequences with respect to the
`1`-shift of its `0`-th component. -/
@[reassoc] lemma endComm {A B : NAngle C n} (φ : NAngleMorphism A B) :
    A.endMor ≫ (φ.hom 0)⟦(1 : ℤ)⟧' = φ.hom (lastIdx n) ≫ B.endMor := φ.2.2

/-- A morphism $\varphi : A_\bullet \to B_\bullet$ of $n$-$\Sigma$-sequences is a **weak
isomorphism** if two cyclically adjacent components are isomorphisms: either there exists
$i$ with $i + 1 < n$ such that $\varphi_i$ and $\varphi_{i+1}$ are isomorphisms, or
$\varphi_{n-1}$ and $\varphi_0\llbracket 1 \rrbracket$ are isomorphisms. -/
@[expose] def IsWeakIso {A B : NAngle C n} (φ : NAngleMorphism A B) : Prop :=
  (∃ (i : Fin n) (hi : i.1 + 1 < n), IsIso (φ.hom i) ∧ IsIso (φ.hom ⟨i.1 + 1, hi⟩)) ∨
  (IsIso (φ.hom (lastIdx n)) ∧ IsIso ((φ.hom 0)⟦(1 : ℤ)⟧'))

@[grind =] lemma isWeakIso_iff {A B : NAngle C n} (φ : NAngleMorphism A B) : φ.IsWeakIso ↔
      (∃ (i : Fin n) (hi : i.1 + 1 < n), IsIso (φ.hom i) ∧ IsIso (φ.hom ⟨i.1 + 1, hi⟩)) ∨
      (IsIso (φ.hom (lastIdx n)) ∧ IsIso ((φ.hom 0)⟦(1 : ℤ)⟧')) := Iff.rfl

end NAngleMorphism

namespace NAngle

variable {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]

/-- Category structure on `NAngle C n` with morphisms `NAngleMorphism A B`. -/
instance instCategory : Category (NAngle C n) where
  Hom A B := NAngleMorphism A B
  id A := ⟨fun i ↦ 𝟙 (A.obj i), isNAngleMorphism_id A⟩
  comp f g := ⟨fun i ↦ f.hom i ≫ g.hom i, f.isNAngleMorphism_hom.comp g.isNAngleMorphism_hom⟩
  id_comp f := NAngleMorphism.ext fun i ↦ id_comp (f.hom i)
  comp_id f := NAngleMorphism.ext fun i ↦ comp_id (f.hom i)
  assoc f g h := NAngleMorphism.ext fun i ↦ assoc (f.hom i) (g.hom i) (h.hom i)

/-- Construct a morphism `A ⟶ B` in `NAngle C n` from component morphisms and commutativity. -/
@[expose] def homMk {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) : A ⟶ B :=
  NAngleMorphism.mk f hcomm hend

lemma homMk_def {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) :
    homMk f hcomm hend = NAngleMorphism.mk f hcomm hend := rfl

@[simp, grind =] lemma homMk_hom {A B : NAngle C n} (f : ∀ i : Fin n, A.obj i ⟶ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n), A.mor i hi ≫ f ⟨i.1 + 1, hi⟩ = f i ≫ B.mor i hi)
    (hend : A.endMor ≫ (f 0)⟦(1 : ℤ)⟧' = f (lastIdx n) ≫ B.endMor) (i : Fin n) :
    (homMk f hcomm hend).hom i = f i := rfl

@[simp, grind =]
lemma id_hom (A : NAngle C n) (i : Fin n) : NAngleMorphism.hom (𝟙 A) i = 𝟙 (A.obj i) := rfl

@[simp, reassoc, grind =] lemma comp_hom {A B D : NAngle C n} (φ : A ⟶ B) (ψ : B ⟶ D) (i : Fin n) :
    (φ ≫ ψ).hom i = φ.hom i ≫ ψ.hom i := rfl

@[ext]
lemma hom_ext {A B : NAngle C n} {φ ψ : A ⟶ B} (h : ∀ i : Fin n, φ.hom i = ψ.hom i) : φ = ψ :=
  NAngleMorphism.ext h

variable (C n) in
/-- The $i$-th object evaluation functor `NAngle C n ⥤ C`. -/
@[expose, simps] def evalFunctor (i : Fin n) : NAngle C n ⥤ C where
  obj A := A.obj i
  map φ := φ.hom i

attribute [grind =] evalFunctor_obj evalFunctor_map

variable (C n) in
lemma evalFunctor_def (i : Fin n) :
    evalFunctor C n i = { obj := fun A ↦ A.obj i, map := fun φ ↦ φ.hom i } := rfl

end NAngle

/-- Naturality of component morphisms `φ.hom` with respect to `eqToHom` along an index equality
`hij : i = j`. -/
@[reassoc]
lemma NAngleMorphism.hom_congr_eqToHom {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]
    {A B : NAngle C n} (φ : A ⟶ B) {i j : Fin n} (hij : i = j) :
    φ.hom i ≫ eqToHom (congrArg B.obj hij) = eqToHom (congrArg A.obj hij) ≫ φ.hom j := by
  subst hij; simp

end PaperLib.CategoryTheory.HigherAngulated

end NAngleCategory

section NAngleIsoAndWeakIso

namespace PaperLib.CategoryTheory.HigherAngulated.NAngle

open _root_.CategoryTheory _root_.CategoryTheory.Category

variable {C : Type*} [Category* C] [HasShift C ℤ] {n : ℕ} [NeZero n]

private lemma isoMk_inv_comm {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor)
    (i : Fin n) (hi : i.1 + 1 < n) :
    B.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).inv = (e i).inv ≫ A.mor i hi := by
  simpa using (IsNAngleMorphism.inv_of_isIso (fun i ↦ (e i).hom) ⟨hcomm, hend⟩).1 i hi

private lemma isoMk_inv_endComm {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor) :
    B.endMor ≫ ((e 0).inv)⟦(1 : ℤ)⟧' = (e (lastIdx n)).inv ≫ A.endMor := by
  simpa using (IsNAngleMorphism.inv_of_isIso (fun i ↦ (e i).hom) ⟨hcomm, hend⟩).2

/-- Construct an isomorphism of $n$-$\Sigma$-sequences from componentwise isomorphisms and
commutativity proofs. -/
@[expose, simps] def isoMk {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor) : A ≅ B where
  hom := homMk (fun i ↦ (e i).hom) hcomm hend
  inv := homMk (fun i ↦ (e i).inv) (fun i hi ↦ by exact isoMk_inv_comm e hcomm hend i hi)
    (by exact isoMk_inv_endComm e hcomm hend)
  hom_inv_id := by ext i; simp
  inv_hom_id := by ext i; simp

lemma isoMk_def {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor) :
    isoMk e hcomm hend =
      { hom := homMk (fun i ↦ (e i).hom) hcomm hend
        inv := homMk (fun i ↦ (e i).inv) (fun i hi ↦ by exact isoMk_inv_comm e hcomm hend i hi)
          (by exact isoMk_inv_endComm e hcomm hend)
        hom_inv_id := by ext i; simp
        inv_hom_id := by ext i; simp } := rfl

@[simp, grind =] lemma isoMk_hom_hom {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor) (i : Fin n) :
    (isoMk e hcomm hend).hom.hom i = (e i).hom := rfl

@[simp, grind =] lemma isoMk_inv_hom {A B : NAngle C n} (e : ∀ i : Fin n, A.obj i ≅ B.obj i)
    (hcomm : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      A.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).hom = (e i).hom ≫ B.mor i hi)
    (hend : A.endMor ≫ ((e 0).hom)⟦(1 : ℤ)⟧' = (e (lastIdx n)).hom ≫ B.endMor) (i : Fin n) :
    (isoMk e hcomm hend).inv.hom i = (e i).inv := rfl

/-- A morphism of $n$-$\Sigma$-sequences whose components are all isomorphisms in `C` is an
isomorphism in `NAngle C n`. -/
lemma isIso_of_isIso_hom {A B : NAngle C n} (φ : A ⟶ B) (hφ : ∀ i : Fin n, IsIso (φ.hom i)) :
    IsIso φ := by
  let e := isoMk (fun i ↦ @asIso _ _ _ _ (φ.hom i) (hφ i)) (fun i hi ↦ φ.comm i hi) φ.endComm
  exact (inferInstance : IsIso e.hom)

/-- Every component of an isomorphism in `NAngle C n` is an isomorphism in `C`. -/
instance instIsIsoHomOfIsIso {A B : NAngle C n} (φ : A ⟶ B) [IsIso φ] (i : Fin n) :
    IsIso (φ.hom i) := (inferInstance : IsIso ((evalFunctor C n i).map φ))

/-- A morphism of $n$-$\Sigma$-sequences is an isomorphism if and only if every component morphism
is an isomorphism in `C`. -/
theorem isIso_iff_forall_isIso_hom {A B : NAngle C n} (φ : A ⟶ B) :
    IsIso φ ↔ ∀ i : Fin n, IsIso (φ.hom i) := ⟨fun _ _ ↦ inferInstance, isIso_of_isIso_hom φ⟩

@[reassoc (attr := simp)]
lemma iso_hom_inv_id_hom {A B : NAngle C n} (e : A ≅ B) (i : Fin n) :
    e.hom.hom i ≫ e.inv.hom i = 𝟙 (A.obj i) := by rw [← comp_hom, e.hom_inv_id, id_hom]

@[reassoc (attr := simp)]
lemma iso_inv_hom_id_hom {A B : NAngle C n} (e : A ≅ B) (i : Fin n) :
    e.inv.hom i ≫ e.hom.hom i = 𝟙 (B.obj i) := by rw [← comp_hom, e.inv_hom_id, id_hom]

/-- Component isomorphism `A.obj i ≅ B.obj i` induced by an isomorphism `e : A ≅ B` in
`NAngle C n`. -/
@[expose, simps]
def componentIso {A B : NAngle C n} (e : A ≅ B) (i : Fin n) : A.obj i ≅ B.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := iso_hom_inv_id_hom e i
  inv_hom_id := iso_inv_hom_id_hom e i

attribute [grind =] componentIso_hom componentIso_inv

lemma componentIso_def {A B : NAngle C n} (e : A ≅ B) (i : Fin n) :
    componentIso e i =
      { hom := e.hom.hom i
        inv := e.inv.hom i
        hom_inv_id := iso_hom_inv_id_hom e i
        inv_hom_id := iso_inv_hom_id_hom e i } := rfl

/-- Componentwise evaluation of `eqToHom` on an equality of $n$-$\Sigma$-sequences. -/
lemma eqToHom_hom {A B : NAngle C n} (h : A = B) (i : Fin n) :
    (eqToHom h).hom i = eqToHom (by subst h; rfl) := by subst h; rfl

/-- Shifting a morphism by `k : ℤ` preserves and reflects `IsIso`. -/
theorem isIso_shift_iff {X Y : C} (k : ℤ) (f : X ⟶ Y) : IsIso (f⟦k⟧') ↔ IsIso f :=
  ⟨fun hf ↦ by
    have : IsIso ((shiftEquiv C k).functor.map f) := hf
    exact isIso_of_reflects_iso f (shiftEquiv C k).functor, fun _ ↦ inferInstance⟩

/-- Every isomorphism of $n$-$\Sigma$-sequences is a weak isomorphism. -/
lemma isWeakIso_of_isIso {A B : NAngle C n} (φ : A ⟶ B) [IsIso φ] : φ.IsWeakIso :=
  Or.inr ⟨inferInstance, inferInstance⟩

/-- A morphism of $n$-$\Sigma$-sequences (for `1 < n`) whose `0`-th and `1`-st components are
isomorphisms is a weak isomorphism. -/
lemma isWeakIso_of_isIso_zero_one {A B : NAngle C n} (φ : A ⟶ B) (hn : 1 < n)
    (h0 : IsIso (φ.hom 0)) (h1 : IsIso (φ.hom ⟨1, hn⟩)) : φ.IsWeakIso := Or.inl ⟨0, hn, h0, h1⟩

/-- A morphism of $n$-$\Sigma$-sequences whose last and `0`-th components are isomorphisms is a
weak isomorphism. -/
lemma isWeakIso_of_isIso_lastIdx_zero {A B : NAngle C n} (φ : A ⟶ B)
    (hlast : IsIso (φ.hom (lastIdx n))) (h0 : IsIso (φ.hom 0)) : φ.IsWeakIso :=
  Or.inr ⟨hlast, (isIso_shift_iff (1 : ℤ) (φ.hom 0)).mpr h0⟩

/-- Precomposing with an isomorphism preserves and reflects weak isomorphisms. -/
theorem isWeakIso_comp_left_iff {A' A B : NAngle C n} (e : A' ⟶ A) [IsIso e] (φ : A ⟶ B) :
    (e ≫ φ).IsWeakIso ↔ φ.IsWeakIso := by
  have he : ∀ i : Fin n, IsIso ((e ≫ φ).hom i) ↔ IsIso (φ.hom i) := fun i ↦ by
    rw [comp_hom]
    exact ⟨fun _ ↦ by
      have : IsIso (inv (e.hom i) ≫ (e.hom i ≫ φ.hom i)) := IsIso.comp_isIso
      simpa using this, fun _ ↦ IsIso.comp_isIso⟩
  simp only [NAngleMorphism.isWeakIso_iff, isIso_shift_iff, he]

/-- Postcomposing with an isomorphism preserves and reflects weak isomorphisms. -/
theorem isWeakIso_comp_right_iff {A B B' : NAngle C n} (φ : A ⟶ B) (e : B ⟶ B') [IsIso e] :
    (φ ≫ e).IsWeakIso ↔ φ.IsWeakIso := by
  have he : ∀ i : Fin n, IsIso ((φ ≫ e).hom i) ↔ IsIso (φ.hom i) := fun i ↦ by
    rw [comp_hom]
    exact ⟨fun _ ↦ by
      have : IsIso ((φ.hom i ≫ e.hom i) ≫ inv (e.hom i)) := IsIso.comp_isIso
      simpa using this, fun _ ↦ IsIso.comp_isIso⟩
  simp only [NAngleMorphism.isWeakIso_iff, isIso_shift_iff, he]

/-- Transport an $n$-$\Sigma$-sequence `T` along a family of object isomorphisms
`e : ∀ i : Fin n, obj' i ≅ T.obj i`. -/
@[expose] def transportIso (T : NAngle C n) (obj' : Fin n → C) (e : ∀ i : Fin n, obj' i ≅ T.obj i) :
    NAngle C n where
  obj := obj'
  mor i hi := (e i).hom ≫ T.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).inv
  endMor := (e (lastIdx n)).hom ≫ T.endMor ≫ ((e 0).inv)⟦(1 : ℤ)⟧'

lemma transportIso_def (T : NAngle C n) (obj' : Fin n → C) (e : ∀ i : Fin n, obj' i ≅ T.obj i) :
    T.transportIso obj' e =
      { obj := obj'
        mor := fun i hi ↦ (e i).hom ≫ T.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).inv
        endMor := (e (lastIdx n)).hom ≫ T.endMor ≫ ((e 0).inv)⟦(1 : ℤ)⟧' } := rfl

@[simp, grind =]
lemma transportIso_obj (T : NAngle C n) (obj' : Fin n → C) (e : ∀ i : Fin n, obj' i ≅ T.obj i)
    (i : Fin n) : (T.transportIso obj' e).obj i = obj' i := rfl

@[simp, grind =]
lemma transportIso_mor (T : NAngle C n) (obj' : Fin n → C) (e : ∀ i : Fin n, obj' i ≅ T.obj i)
    (i : Fin n) (hi : i.1 + 1 < n) :
    (T.transportIso obj' e).mor i hi = (e i).hom ≫ T.mor i hi ≫ (e ⟨i.1 + 1, hi⟩).inv := rfl

@[simp, grind =]
lemma transportIso_endMor (T : NAngle C n) (obj' : Fin n → C) (e : ∀ i : Fin n, obj' i ≅ T.obj i) :
    (T.transportIso obj' e).endMor = (e (lastIdx n)).hom ≫ T.endMor ≫ ((e 0).inv)⟦(1 : ℤ)⟧' := rfl

/-- Canonical isomorphism `T.transportIso obj' e ≅ T` with component isomorphisms `e`. -/
@[expose] def transportIsoIso (T : NAngle C n) (obj' : Fin n → C)
    (e : ∀ i : Fin n, obj' i ≅ T.obj i) : T.transportIso obj' e ≅ T :=
  isoMk e (fun _ _ ↦ by simp) (by simp [← Functor.map_comp])

lemma transportIsoIso_def (T : NAngle C n) (obj' : Fin n → C)
    (e : ∀ i : Fin n, obj' i ≅ T.obj i) :
    T.transportIsoIso obj' e =
      isoMk e (fun _ _ ↦ by simp) (by simp [← Functor.map_comp]) := rfl

@[simp, grind =]
lemma transportIsoIso_hom_hom (T : NAngle C n) (obj' : Fin n → C)
    (e : ∀ i : Fin n, obj' i ≅ T.obj i) (i : Fin n) :
    (T.transportIsoIso obj' e).hom.hom i = (e i).hom := rfl

@[simp, grind =]
lemma transportIsoIso_inv_hom (T : NAngle C n) (obj' : Fin n → C)
    (e : ∀ i : Fin n, obj' i ≅ T.obj i) (i : Fin n) :
    (T.transportIsoIso obj' e).inv.hom i = (e i).inv := rfl

end PaperLib.CategoryTheory.HigherAngulated.NAngle

end NAngleIsoAndWeakIso

section NAnglePreadditive

namespace PaperLib.CategoryTheory.HigherAngulated

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Preadditive

namespace NAngle

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ k : ℤ, (shiftFunctor C k).Additive] {n : ℕ} [NeZero n]

/-- Zero morphism between $n$-$\Sigma$-sequences, given componentwise by `0`. -/
instance instZeroHom (A B : NAngle C n) : Zero (A ⟶ B) where
  zero := homMk (fun _ ↦ 0) (fun _ _ ↦ by simp) (by simp)

@[simp, grind =] lemma zero_hom (A B : NAngle C n) (i : Fin n) : (0 : A ⟶ B).hom i = 0 := rfl

/-- Addition of morphisms between $n$-$\Sigma$-sequences, given componentwise. -/
instance instAddHom (A B : NAngle C n) : Add (A ⟶ B) where
  add f g := homMk (fun i ↦ f.hom i + g.hom i)
    (fun i hi ↦ by simp [comp_add, add_comp, f.comm i hi, g.comm i hi])
    (by simp [Functor.map_add, comp_add, add_comp, f.endComm, g.endComm])

@[simp, grind =] lemma add_hom {A B : NAngle C n} (f g : A ⟶ B) (i : Fin n) :
    (f + g).hom i = f.hom i + g.hom i := rfl

/-- Negation of morphisms between $n$-$\Sigma$-sequences, given componentwise. -/
instance instNegHom (A B : NAngle C n) : Neg (A ⟶ B) where
  neg f := homMk (fun i ↦ -f.hom i) (fun i hi ↦ by simp [comp_neg, neg_comp, f.comm i hi])
    (by simp [Functor.map_neg, comp_neg, neg_comp, f.endComm])

@[simp, grind =]
lemma neg_hom {A B : NAngle C n} (f : A ⟶ B) (i : Fin n) : (-f).hom i = -f.hom i := rfl

/-- Subtraction of morphisms between $n$-$\Sigma$-sequences, given componentwise. -/
instance instSubHom (A B : NAngle C n) : Sub (A ⟶ B) where
  sub f g := homMk (fun i ↦ f.hom i - g.hom i)
    (fun i hi ↦ by simp [comp_sub, sub_comp, f.comm i hi, g.comm i hi])
    (by simp [Functor.map_sub, comp_sub, sub_comp, f.endComm, g.endComm])

@[simp, grind =] lemma sub_hom {A B : NAngle C n} (f g : A ⟶ B) (i : Fin n) :
    (f - g).hom i = f.hom i - g.hom i := rfl

/-- Additive commutative group structure on `A ⟶ B` in `NAngle C n`. -/
instance instAddCommGroupHom (A B : NAngle C n) : AddCommGroup (A ⟶ B) where
  zero_add f := by ext i; exact zero_add (f.hom i)
  add_assoc f g h := by ext i; exact add_assoc (f.hom i) (g.hom i) (h.hom i)
  add_zero f := by ext i; exact add_zero (f.hom i)
  add_comm f g := by ext i; exact add_comm (f.hom i) (g.hom i)
  neg_add_cancel f := by ext i; exact neg_add_cancel (f.hom i)
  sub_eq_add_neg f g := by ext i; exact sub_eq_add_neg (f.hom i) (g.hom i)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Preadditive category structure on `NAngle C n`. -/
instance instPreadditive : Preadditive (NAngle C n) where
  add_comp _ _ _ f f' g := by ext i; exact Preadditive.add_comp _ _ _ (f.hom i) (f'.hom i) (g.hom i)
  comp_add _ _ _ f g g' := by ext i; exact Preadditive.comp_add _ _ _ (f.hom i) (g.hom i) (g'.hom i)

/-- Each object evaluation functor `evalFunctor C n i : NAngle C n ⥤ C` is additive. -/
instance instAdditiveEvalFunctor (i : Fin n) : (evalFunctor C n i).Additive where
  map_add := rfl

@[simp, grind =] lemma zsmul_hom {A B : NAngle C n} (m : ℤ) (f : A ⟶ B) (i : Fin n) :
    (m • f).hom i = m • f.hom i := (evalFunctor C n i).map_zsmul

@[simp, grind =] lemma units_smul_hom {A B : NAngle C n} (u : ℤˣ) (f : A ⟶ B) (i : Fin n) :
    (u • f).hom i = u • f.hom i := by rw [Units.smul_def, Units.smul_def, zsmul_hom]

end NAngle

/-- Scaling any morphism twice by `m.negOnePow : ℤˣ` in a preadditive category is the identity. -/
theorem negOnePow_smul_self {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (m : ℤ) (f : X ⟶ Y) : m.negOnePow • (m.negOnePow • f) = f := by
  have hm : m.negOnePow * m.negOnePow = 1 := by
    rw [← Int.negOnePow_add, ← two_mul]; exact Int.negOnePow_even _ ⟨m, two_mul m⟩
  rw [smul_smul, hm, one_smul]

end PaperLib.CategoryTheory.HigherAngulated

end NAnglePreadditive

section NAngleZeroObject

namespace PaperLib.CategoryTheory.HigherAngulated.NAngle

open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  {n : ℕ} [NeZero n]

variable (C n) in
/-- The explicit zero $n$-$\Sigma$-sequence `(0, ..., 0)` with zero morphisms. -/
@[expose] noncomputable def zero : NAngle C n where
  obj _ := 0
  mor _ _ := 0
  endMor := 0

variable (C n) in
lemma zero_def : zero C n = { obj := fun _ ↦ 0, mor := fun _ _ ↦ 0, endMor := 0 } := rfl

@[simp, grind =] lemma zero_obj (i : Fin n) : (zero C n).obj i = (0 : C) := rfl

@[simp, grind =] lemma zero_mor (i : Fin n) (hi : i.1 + 1 < n) : (zero C n).mor i hi = 0 := rfl

@[simp, grind =] lemma zero_endMor : (zero C n).endMor = (0 : (0 : C) ⟶ (0 : C)⟦(1 : ℤ)⟧) := rfl

end PaperLib.CategoryTheory.HigherAngulated.NAngle

end NAngleZeroObject

section NAngleZeroInstances

namespace PaperLib.CategoryTheory.HigherAngulated.NAngle

open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject

/-- An $n$-$\Sigma$-sequence in a preadditive category with additive shifts is a zero object if and
only if each of its component objects is a zero object in `C`. -/
theorem isZero_iff_forall_isZero {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ k : ℤ, (shiftFunctor C k).Additive] {n : ℕ} [NeZero n] (A : NAngle C n) :
    IsZero A ↔ ∀ i : Fin n, IsZero (A.obj i) := by
  simp only [IsZero.iff_id_eq_zero, NAngle.hom_ext_iff, id_hom, zero_hom]

/-- The explicit zero $n$-$\Sigma$-sequence `NAngle.zero C n` is a zero object in `NAngle C n`. -/
theorem isZero_zero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ k : ℤ, (shiftFunctor C k).Additive] {n : ℕ} [NeZero n] : IsZero (zero C n) := by
  rw [isZero_iff_forall_isZero]; exact fun _ ↦ Limits.isZero_zero C

/-- `NAngle C n` has a zero object whenever `C` is preadditive with additive shifts and a zero
object. -/
instance instHasZeroObject {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive] {n : ℕ} [NeZero n] :
    HasZeroObject (NAngle C n) := ⟨⟨zero C n, isZero_zero⟩⟩

end PaperLib.CategoryTheory.HigherAngulated.NAngle

end NAngleZeroInstances

section TrivialShiftWrapper

namespace PaperLib.CategoryTheory.HigherAngulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject

/-- Type wrapper equipping any category `C` with the identity `ℤ`-shift (`X⟦k⟧ ≅ X`). -/
@[expose] def TrivialShift (C : Type*) := C

namespace TrivialShift

/-- Category structure on `TrivialShift C` inherited from `C`. -/
instance instCategory {C : Type*} [Category* C] : Category (TrivialShift C) :=
  inferInstanceAs (Category C)

/-- Preadditive structure on `TrivialShift C` inherited from `C`. -/
instance instPreadditive {C : Type*} [Category* C] [Preadditive C] :
    Preadditive (TrivialShift C) := inferInstanceAs (Preadditive C)

/-- Zero morphisms on `TrivialShift C` inherited from `C`. -/
instance instHasZeroMorphisms {C : Type*} [Category* C] [HasZeroMorphisms C] :
    HasZeroMorphisms (TrivialShift C) := inferInstanceAs (HasZeroMorphisms C)

/-- Zero object on `TrivialShift C` inherited from `C`. -/
instance instHasZeroObject {C : Type*} [Category* C] [HasZeroObject C] :
    HasZeroObject (TrivialShift C) := inferInstanceAs (HasZeroObject C)

/-- Binary biproducts on `TrivialShift C` inherited from `C`. -/
instance instHasBinaryBiproducts {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] : HasBinaryBiproducts (TrivialShift C) :=
  inferInstanceAs (HasBinaryBiproducts C)

/-- Identity `ℤ`-shift on `TrivialShift C`. -/
instance instHasShift {C : Type*} [Category* C] : HasShift (TrivialShift C) ℤ :=
  hasShiftMk (TrivialShift C) ℤ
    { F := fun _ ↦ 𝟭 (TrivialShift C)
      zero := Iso.refl _
      add := fun _ _ ↦ Iso.refl _ }

/-- Every shift functor on `TrivialShift C` is additive when `C` is preadditive. -/
instance instAdditiveShiftFunctor {C : Type*} [Category* C] [Preadditive C] (k : ℤ) :
    (shiftFunctor (TrivialShift C) k).Additive := inferInstanceAs (𝟭 C).Additive

/-- Canonical natural isomorphism `shiftFunctor (TrivialShift C) k ≅ 𝟭 (TrivialShift C)`. -/
@[expose] def shiftIso (C : Type*) [Category* C] (k : ℤ) :
    shiftFunctor (TrivialShift C) k ≅ 𝟭 (TrivialShift C) := Iso.refl _

lemma shiftIso_def (C : Type*) [Category* C] (k : ℤ) :
    shiftIso C k = Iso.refl _ := rfl

@[simp, grind =]
lemma shiftIso_hom_app (C : Type*) [Category* C] (k : ℤ) (X : TrivialShift C) :
    (shiftIso C k).hom.app X = 𝟙 X := rfl

@[simp, grind =]
lemma shiftIso_inv_app (C : Type*) [Category* C] (k : ℤ) (X : TrivialShift C) :
    (shiftIso C k).inv.app X = 𝟙 X := rfl

end TrivialShift

end PaperLib.CategoryTheory.HigherAngulated

end TrivialShiftWrapper

section DefsWitnesses

namespace PaperLib.CategoryTheory.HigherAngulated

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

private abbrev WitnessCat : Type 1 := TrivialShift AddCommGrpCat.{0}

private abbrev intPairGrp : AddCommGrpCat.{0} := AddCommGrpCat.of (ℤ × ℤ)

private abbrev intPairObj : WitnessCat := intPairGrp

private noncomputable def pairHomGrp (a b c d : ℤ) : intPairGrp ⟶ intPairGrp :=
  AddCommGrpCat.ofHom
    { toFun := fun p ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> lia }

private noncomputable abbrev pairHom (a b c d : ℤ) : intPairObj ⟶ intPairObj := pairHomGrp a b c d

private noncomputable abbrev pairEnd (a b c d : ℤ) : intPairObj ⟶ intPairObj⟦(1 : ℤ)⟧ :=
  pairHom a b c d ≫ (TrivialShift.shiftIso AddCommGrpCat.{0} (1 : ℤ)).inv.app intPairObj

private noncomputable abbrev pairNAngle (n : ℕ) [NeZero n] (a b c d e f g h : ℤ) :
    NAngle WitnessCat n where
  obj _ := intPairObj
  mor _ _ := pairHom a b c d
  endMor := pairEnd e f g h

private lemma pairHom_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    pairHom a₁ b₁ c₁ d₁ ≫ pairHom a₂ b₂ c₂ d₂ =
      pairHom (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
        (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) := by
  have hexpand : ∀ p q r s u v x y : ℤ,
      p * (r * x + s * y) + q * (u * x + v * y) = (p * r + q * u) * x + (p * s + q * v) * y := by
    intro p q r s u v x y
    rw [mul_add, mul_add, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    lia
  exact AddCommGrpCat.ext fun ⟨x, y⟩ ↦ Prod.ext (hexpand _ _ _ _ _ _ x y) (hexpand _ _ _ _ _ _ x y)

private lemma pairEnd_ne {e₁ f₁ g₁ h₁ e₂ f₂ g₂ h₂ : ℤ} (he : e₁ ≠ e₂ ∨ h₁ ≠ h₂) :
    pairEnd e₁ f₁ g₁ h₁ ≠ pairEnd e₂ f₂ g₂ h₂ := by
  intro h
  have hhom : pairHomGrp e₁ f₁ g₁ h₁ = pairHomGrp e₂ f₂ g₂ h₂ := by
    rw [pairEnd, pairEnd, TrivialShift.shiftIso_inv_app, comp_id, comp_id] at h
    exact h
  have h10 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ (u.hom (1, 0)).1) hhom
  have h01 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ (u.hom (0, 1)).2) hhom
  dsimp [pairHomGrp] at h10 h01
  rcases he with he | hh
  · exact he (by lia)
  · exact hh (by lia)

private lemma pairNAngle_ne (n : ℕ) [NeZero n] {a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁
    a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ : ℤ} (he : e₁ ≠ e₂ ∨ h₁ ≠ h₂) :
    pairNAngle n a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ ≠ pairNAngle n a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ := by
  intro h
  dsimp only [pairNAngle] at h
  rw [NAngle.mk.injEq] at h
  exact pairEnd_ne he (eq_of_heq h.2.2)

private lemma pairHom_ne_zero {a b c d : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    pairHom a b c d ≠ 0 := by
  intro hz
  have hz' : pairHomGrp a b c d = 0 := hz
  have h10 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ u.hom (1, 0)) hz'
  have h01 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ u.hom (0, 1)) hz'
  dsimp [pairHomGrp] at h10 h01
  have ha : a = 0 := by simpa using congrArg _root_.Prod.fst h10
  have hc : c = 0 := by simpa using congrArg _root_.Prod.snd h10
  have hb : b = 0 := by simpa using congrArg _root_.Prod.fst h01
  rcases h with h | h | h
  · exact h ha
  · exact h hb
  · exact h hc

private lemma nontrivial_witness_nAngle (n : ℕ) [NeZero n] : Nontrivial (NAngle WitnessCat n) :=
  ⟨pairNAngle n 1 0 0 0 2 0 0 0, pairNAngle n 0 0 0 1 0 0 0 2, pairNAngle_ne n (Or.inl (by decide))⟩

private lemma isIso_swap_pairHom : IsIso (pairHom 0 1 1 0) :=
  ⟨⟨pairHom 0 1 1 0,
    by
      rw [pairHom_comp]
      change pairHomGrp _ _ _ _ = 𝟙 intPairGrp
      refine AddCommGrpCat.ext fun ⟨x, y⟩ ↦ ?_; ext <;> simp [pairHomGrp],
    by
      rw [pairHom_comp]
      change pairHomGrp _ _ _ _ = 𝟙 intPairGrp
      refine AddCommGrpCat.ext fun ⟨x, y⟩ ↦ ?_; ext <;> simp [pairHomGrp]⟩⟩

private lemma not_isIso_fst_pairHom : ¬ IsIso (pairHom 1 0 0 0) := by
  intro h
  have hcomp : pairHom 0 0 0 1 ≫ pairHom 1 0 0 0 = pairHom 0 0 0 0 ≫ pairHom 1 0 0 0 := by
    rw [pairHom_comp, pairHom_comp]; rfl
  have : IsIso (pairHom 1 0 0 0) := h
  have heq : pairHomGrp 0 0 0 1 = pairHomGrp 0 0 0 0 := (cancel_mono (pairHom 1 0 0 0)).mp hcomp
  have h01 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ (u.hom (0, 1)).2) heq
  dsimp [pairHomGrp] at h01
  exact one_ne_zero h01

/-- Non-vacuity witness: there exists a preadditive category `C` with `[Nontrivial (NAngle C n)]`,
distinct $n$-$\Sigma$-sequences `A ≠ B`, and a componentwise non-zero family `f` satisfying
`IsNAngleMorphism A B f`. -/
theorem exists_isNAngleMorphism_nontrivial (n : ℕ) [NeZero n] :
    ∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : Preadditive C) (_ : HasShift C ℤ)
      (_ : Nontrivial (NAngle C n)) (A B : NAngle C n) (_ : A ≠ B)
      (f : ∀ i : Fin n, A.obj i ⟶ B.obj i) (_ : ∀ i, f i ≠ 0), IsNAngleMorphism A B f := by
  let A := pairNAngle n 1 0 0 0 2 0 0 0
  let B := pairNAngle n 0 0 0 1 0 0 0 2
  refine ⟨WitnessCat, inferInstance, inferInstance, inferInstance, nontrivial_witness_nAngle n,
    A, B, pairNAngle_ne n (Or.inl (by decide)), fun _ ↦ pairHom 0 0 3 0,
    fun _ ↦ pairHom_ne_zero (Or.inr (Or.inr (by decide))), fun _ _ ↦ ?_, ?_⟩
  · dsimp only [A, B, pairNAngle]; rw [pairHom_comp, pairHom_comp]; rfl
  · dsimp only [A, B, pairNAngle, pairEnd, TrivialShift.shiftIso_inv_app]
    have hmap : (pairHom 0 0 3 0)⟦(1 : ℤ)⟧' = pairHom 0 0 3 0 := rfl
    rw [comp_id, comp_id, hmap, pairHom_comp, pairHom_comp]; rfl

/-- Non-tautology witness: there exists a preadditive category `C` with
`[Nontrivial (NAngle C n)]`, distinct $n$-$\Sigma$-sequences `A ≠ B`, and a componentwise non-zero
family `f` violating `IsNAngleMorphism A B f`. -/
theorem exists_not_isNAngleMorphism_nontrivial (n : ℕ) [NeZero n] :
    ∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : Preadditive C) (_ : HasShift C ℤ)
      (_ : Nontrivial (NAngle C n)) (A B : NAngle C n) (_ : A ≠ B)
      (f : ∀ i : Fin n, A.obj i ⟶ B.obj i) (_ : ∀ i, f i ≠ 0), ¬ IsNAngleMorphism A B f := by
  let A := pairNAngle n 1 0 0 0 2 0 0 0
  let B := pairNAngle n 0 0 0 1 0 0 0 2
  refine ⟨WitnessCat, inferInstance, inferInstance, inferInstance, nontrivial_witness_nAngle n,
    A, B, pairNAngle_ne n (Or.inl (by decide)), fun _ ↦ pairHom 1 0 0 0,
    fun _ ↦ pairHom_ne_zero (Or.inl (by decide)), ?_⟩
  rintro ⟨_, hend⟩
  dsimp only [A, B, pairNAngle, pairEnd, TrivialShift.shiftIso_inv_app] at hend
  have hmap : (pairHom 1 0 0 0)⟦(1 : ℤ)⟧' = pairHom 1 0 0 0 := rfl
  rw [comp_id, comp_id, hmap, pairHom_comp, pairHom_comp] at hend
  have hhom : pairHomGrp 2 0 0 0 = pairHomGrp 0 0 0 0 := hend
  have h1 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ (u.hom (1, 0)).1) hhom
  dsimp [pairHomGrp] at h1
  lia

/-- Non-vacuity witness: there exists a preadditive category `C` with `[Nontrivial (NAngle C n)]`,
distinct $n$-$\Sigma$-sequences `A ≠ B`, and a componentwise non-zero morphism `φ : A ⟶ B`
satisfying `NAngleMorphism.IsWeakIso`. -/
theorem exists_isWeakIso_nontrivial (n : ℕ) [NeZero n] :
    ∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : Preadditive C) (_ : HasShift C ℤ)
      (_ : Nontrivial (NAngle C n)) (A B : NAngle C n) (_ : A ≠ B) (φ : A ⟶ B)
      (_ : ∀ i, φ.hom i ≠ 0), φ.IsWeakIso := by
  let A := pairNAngle n 1 0 0 2 1 0 0 2
  let B := pairNAngle n 2 0 0 1 2 0 0 1
  let φ : A ⟶ B := NAngle.homMk (fun _ ↦ pairHom 0 1 1 0)
    (fun _ _ ↦ by dsimp only [A, B, pairNAngle]; rw [pairHom_comp, pairHom_comp]; rfl)
    (by
      dsimp only [A, B, pairNAngle, pairEnd, TrivialShift.shiftIso_inv_app]
      have hmap : (pairHom 0 1 1 0)⟦(1 : ℤ)⟧' = pairHom 0 1 1 0 := rfl
      rw [comp_id, comp_id, hmap, pairHom_comp, pairHom_comp]; rfl)
  exact ⟨WitnessCat, inferInstance, inferInstance, inferInstance, nontrivial_witness_nAngle n,
    A, B, pairNAngle_ne n (Or.inl (by decide)), φ,
    fun _ ↦ pairHom_ne_zero (Or.inr (Or.inl (by decide))),
    NAngle.isWeakIso_of_isIso_lastIdx_zero φ isIso_swap_pairHom isIso_swap_pairHom⟩

/-- Non-vacuity witness separating `IsWeakIso` from `IsIso`: at $n = 3$, there exist a category `C`
with `[Nontrivial (NAngle C 3)]`, distinct $3$-$\Sigma$-sequences `A ≠ B`, and a weak isomorphism
`φ : A ⟶ B` that is not an isomorphism. -/
theorem exists_isWeakIso_not_isIso_nontrivial :
    ∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : HasShift C ℤ) (_ : Nontrivial (NAngle C 3))
      (A B : NAngle C 3) (_ : A ≠ B) (φ : A ⟶ B) (_ : ¬ IsIso φ), φ.IsWeakIso := by
  let A : NAngle WitnessCat 3 :=
    { obj := fun _ ↦ intPairObj
      mor := fun | ⟨0, _⟩, _ => pairHom 1 0 0 2 | ⟨1, _⟩, _ => 0 | ⟨2, _⟩, h => absurd h (by lia)
      endMor := 0 }
  let B : NAngle WitnessCat 3 :=
    { obj := fun _ ↦ intPairObj
      mor := fun | ⟨0, _⟩, _ => pairHom 2 0 0 1 | ⟨1, _⟩, _ => 0 | ⟨2, _⟩, h => absurd h (by lia)
      endMor := 0 }
  have hAB : A ≠ B := fun h ↦ by
    dsimp only [A, B] at h
    rw [NAngle.mk.injEq] at h
    have hfn := eq_of_heq h.2.1
    have hmor : pairHomGrp 1 0 0 2 = pairHomGrp 2 0 0 1 := congrArg (fun m ↦ m 0 (by decide)) hfn
    have h10 := congrArg (fun u : intPairGrp ⟶ intPairGrp ↦ (u.hom (1, 0)).1) hmor
    dsimp [pairHomGrp] at h10
    lia
  let φ : A ⟶ B := NAngle.homMk
    (fun | ⟨0, _⟩ => pairHom 0 1 1 0 | ⟨1, _⟩ => pairHom 0 1 1 0 | ⟨2, _⟩ => pairHom 1 0 0 0)
    (fun
      | ⟨0, _⟩, _ => by dsimp only [A, B]; rw [pairHom_comp, pairHom_comp]; rfl
      | ⟨1, _⟩, _ => by dsimp only [A, B]; simp
      | ⟨2, _⟩, h => absurd h (by lia))
    (by dsimp only [A, B]; simp)
  have hnot : ¬ IsIso φ := fun hφ ↦ by
    have : IsIso (φ.hom 2) := inferInstance
    exact not_isIso_fst_pairHom this
  exact ⟨WitnessCat, inferInstance, inferInstance, nontrivial_witness_nAngle 3, A, B, hAB, φ, hnot,
    NAngle.isWeakIso_of_isIso_zero_one φ (by decide) isIso_swap_pairHom isIso_swap_pairHom⟩

/-- Non-tautology witness: there exists a preadditive category `C` with
`[Nontrivial (NAngle C n)]`, distinct $n$-$\Sigma$-sequences `A ≠ B`, and a componentwise non-zero
morphism `φ : A ⟶ B` violating `NAngleMorphism.IsWeakIso`. -/
theorem exists_not_isWeakIso_nontrivial (n : ℕ) [NeZero n] :
    ∃ (C : Type 1) (_ : Category.{0, 1} C) (_ : Preadditive C) (_ : HasShift C ℤ)
      (_ : Nontrivial (NAngle C n)) (A B : NAngle C n) (_ : A ≠ B) (φ : A ⟶ B)
      (_ : ∀ i, φ.hom i ≠ 0), ¬ φ.IsWeakIso := by
  let A := pairNAngle n 1 0 0 2 1 0 0 2
  let B := pairNAngle n 1 0 0 0 1 0 0 0
  have hAB : A ≠ B := pairNAngle_ne n (Or.inr (by decide))
  let φ : A ⟶ B := NAngle.homMk (fun _ ↦ pairHom 1 0 0 0)
    (fun _ _ ↦ by dsimp only [A, B, pairNAngle]; rw [pairHom_comp, pairHom_comp]; rfl)
    (by
      dsimp only [A, B, pairNAngle, pairEnd, TrivialShift.shiftIso_inv_app]
      have hmap : (pairHom 1 0 0 0)⟦(1 : ℤ)⟧' = pairHom 1 0 0 0 := rfl
      rw [comp_id, comp_id, hmap, pairHom_comp, pairHom_comp]; rfl)
  refine ⟨WitnessCat, inferInstance, inferInstance, inferInstance, nontrivial_witness_nAngle n,
    A, B, hAB, φ, fun _ ↦ pairHom_ne_zero (Or.inl (by decide)), ?_⟩
  rw [NAngleMorphism.isWeakIso_iff, NAngle.isIso_shift_iff]
  rintro (⟨i, _, hi, _⟩ | ⟨hlast, _⟩)
  · exact not_isIso_fst_pairHom hi
  · exact not_isIso_fst_pairHom hlast

end PaperLib.CategoryTheory.HigherAngulated

end DefsWitnesses
