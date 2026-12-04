/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.WeakComonad
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Functor
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Lifts for the Tangent Weak Comonad

This module develops **lifts** (associative coalgebras for the tangent weak comonad `(T, ℓ)`) in a
tangent category `C`, their canonical natural idempotent `e = p ∘ λ`, creation of `T`-limits in
`Lift C`, and the induced tangent category structure on `Lift C`, following Rosický (1984),
Grabowski–Rotkiewicz (2009), Wisbauer (2013), and Cockett–Cruttwell (2014).

## Main declarations

* `CategoryTheory.TangentCategory.weakComonad`: the tangent weak comonad `(T, ℓ)` on any tangent
  category `C`.
* `CategoryTheory.TangentCategory.Lift`: the category `(weakComonad C).Coalgebra` of lifts in `C`,
  with forgetful functor `Lift.forget`, free lift functor `Lift.free`, canonical coalgebra natural
  transformation `Lift.lambdaNat`, trivial lifts `Lift.trivial`, `Lift.trivialFunctor`, and the
  natural idempotent `Lift.naturalIdempotent`.
* `CategoryTheory.TangentCategory.Lift.tangentEndofunctor`,
  `CategoryTheory.TangentCategory.Lift.freeTangentEndofunctorIso`,
  `CategoryTheory.TangentCategory.Lift.isLimitOfForgetIsLimit`,
  `CategoryTheory.TangentCategory.Lift.liftCone`,
  `CategoryTheory.TangentCategory.Lift.isLimitOfPreservesT`,
  `CategoryTheory.TangentCategory.Lift.preservesLimit_tangentEndofunctor`,
  `CategoryTheory.TangentCategory.Lift.preservesLimit_tangentEndofunctor_iter`,
  `CategoryTheory.TangentCategory.Lift.isPullback_of_preserves_T`: the lifted tangent
  endofunctor and creation of `T`-limits in `Lift C`.
* `CategoryTheory.TangentCategory.Lift.instTangentCategory`: the tangent category structure on
  `Lift C`, together with explicit field reduction lemmas (`instTangentCategory_T`, etc.).

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. Grabowski and M. Rotkiewicz, *Higher vector bundles and multi-graded symplectic manifolds*,
  J. Geom. Phys. 59 (2009), 1285–1305.
* R. Wisbauer, *Algebras versus coalgebras*, Appl. Categ. Structures 21 (2013), 41–54.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
-/

public section

universe w' w v u

namespace CategoryTheory.TangentCategory

open Limits
open PaperLib.CategoryTheory.Functor (iter iterOneIso iter_zero iter_succ)

section WeakComonadAndLift

variable (C : Type u) [Category.{v} C] [TangentCategory C]

/-- The tangent weak comonad `(T, ℓ)` on a tangent category `C`. -/
@[expose, implicit_reducible]
def weakComonad : WeakComonad C where
  toEndofunctor := T
  δ := ℓ
  coassoc := ℓ_coassoc

theorem weakComonad_def :
    weakComonad C = { toEndofunctor := T, δ := ℓ, coassoc := ℓ_coassoc } := rfl

@[simp]
theorem weakComonad_toEndofunctor : (weakComonad C).toEndofunctor = T := rfl

@[simp]
theorem weakComonad_δ : (weakComonad C).δ = ℓ := rfl

/-- The category of lifts (associative coalgebras for the tangent weak comonad `(T, ℓ)`) in a
tangent category `C`. -/
abbrev Lift : Type max u v := (weakComonad C).Coalgebra

namespace Lift

/-- The forgetful functor `Lift C ⥤ C` sending a lift `(E, λ)` to its underlying object `E`. -/
abbrev forget : Lift C ⥤ C := (weakComonad C).forget

/-- The free lift functor `C ⥤ Lift C` sending `X` to `(T X, ℓ_X)`. -/
abbrev free : C ⥤ Lift C := (weakComonad C).free

/-- The canonical natural transformation `𝟭 (Lift C) ⟶ forget C ⋙ free C` whose component at
`(E, λ)` has underlying morphism `λ : E ⟶ T E`. -/
abbrev lambdaNat : 𝟭 (Lift C) ⟶ forget C ⋙ free C := (weakComonad C).lambdaNat

variable {C}

theorem forget_obj (E : Lift C) : (forget C).obj E = E.A := rfl

theorem forget_map {E F : Lift C} (φ : E ⟶ F) : (forget C).map φ = φ.f := rfl

theorem free_obj_A (X : C) : ((free C).obj X).A = T.obj X := rfl

theorem free_obj_a (X : C) : ((free C).obj X).a = ℓ.app X := rfl

theorem free_map_f {X Y : C} (f : X ⟶ Y) : ((free C).map f).f = T.map f := rfl

theorem free_comp_forget : free C ⋙ forget C = T := rfl

theorem lambdaNat_app_f (E : Lift C) : ((lambdaNat C).app E).f = E.a :=
  WeakComonad.lambdaNat_app_f (weakComonad C) E

@[reassoc]
theorem coassoc_eq (E : Lift C) : E.a ≫ ℓ.app E.A = E.a ≫ T.map E.a := E.coassoc

@[reassoc]
theorem hom_h {E F : Lift C} (φ : E ⟶ F) : E.a ≫ T.map φ.f = φ.f ≫ F.a := φ.h

/-- Every object `X : C` carries the trivial lift `(X, zero_X)`. -/
@[expose]
def trivial (X : C) : Lift C where
  A := X
  a := zero.app X
  coassoc := zero_ℓ X

theorem trivial_def (X : C) :
    trivial X = { A := X, a := zero.app X, coassoc := zero_ℓ X } := rfl

@[simp]
theorem trivial_A (X : C) : (trivial X).A = X := rfl

@[simp]
theorem trivial_a (X : C) : (trivial X).a = zero.app X := rfl

variable (C) in
/-- Functoriality of assigning the trivial lift `(X, zero_X)` to each object `X : C`. -/
@[expose]
def trivialFunctor : C ⥤ Lift C where
  obj := trivial
  map f := { f := f, h := by dsimp [trivial]; exact (zero.naturality f).symm }

theorem trivialFunctor_def :
    trivialFunctor C =
      { obj := trivial
        map := fun f ↦ { f := f, h := by dsimp [trivial]; exact (zero.naturality f).symm } } :=
  rfl

@[simp]
theorem trivialFunctor_obj (X : C) : (trivialFunctor C).obj X = trivial X := rfl

@[simp]
theorem trivialFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    ((trivialFunctor C).map f).f = f := rfl

variable (C) in
/-- The canonical natural idempotent `e : 𝟭 (Lift C) ⟶ 𝟭 (Lift C)` with component
`e_{(E, λ)} = p_E ∘ λ : E ⟶ E`. -/
@[expose]
def naturalIdempotent : 𝟭 (Lift C) ⟶ 𝟭 (Lift C) where
  app E :=
    { f := E.a ≫ p.app E.A
      h := by
        change E.a ≫ T.map (E.a ≫ p.app E.A) = (E.a ≫ p.app E.A) ≫ E.a
        have h1 : E.a ≫ T.map E.a = E.a ≫ T.map E.a ≫ c.app E.A := by
          rw [← coassoc_eq E, ← ℓ_c E.A, coassoc_eq_assoc E]
        have hp := p.naturality E.a
        dsimp at hp
        rw [T.map_comp, ← Category.assoc, h1, Category.assoc, Category.assoc, c_proj, hp,
          Category.assoc] }
  naturality {E F} φ := by
    apply WeakComonad.Coalgebra.Hom.ext
    have hp := p.naturality φ.f
    dsimp at hp ⊢
    rw [Category.assoc, ← hp, ← hom_h_assoc φ]

theorem naturalIdempotent_def :
    naturalIdempotent C =
      { app := fun E ↦
          { f := E.a ≫ p.app E.A
            h := ((naturalIdempotent C).app E).h }
        naturality := (naturalIdempotent C).naturality } := rfl

@[simp]
theorem naturalIdempotent_app_f (E : Lift C) :
    ((naturalIdempotent C).app E).f = E.a ≫ p.app E.A := rfl

/-- The underlying morphism of `naturalIdempotent` is idempotent. -/
theorem naturalIdempotent_app_f_idem (E : Lift C) :
    ((naturalIdempotent C).app E).f ≫ ((naturalIdempotent C).app E).f =
      ((naturalIdempotent C).app E).f := by
  rw [naturalIdempotent_app_f]
  have hp := p.naturality E.a
  dsimp at hp
  rw [Category.assoc, ← Category.assoc (p.app E.A), ← hp, Category.assoc, ← coassoc_eq_assoc E,
    ℓ_proj_fst_assoc, zero_proj, Category.comp_id]

/-- The natural transformation `naturalIdempotent C` is idempotent on `Lift C`. -/
@[reassoc]
theorem naturalIdempotent_idem (E : Lift C) :
    (naturalIdempotent C).app E ≫ (naturalIdempotent C).app E =
      (naturalIdempotent C).app E :=
  WeakComonad.Coalgebra.Hom.ext (naturalIdempotent_app_f_idem E)

theorem naturalIdempotent_free_f (X : C) :
    ((naturalIdempotent C).app ((free C).obj X)).f = p.app X ≫ zero.app X := by
  simp [WeakComonad.free_obj_a, ℓ_proj_fst]

theorem naturalIdempotent_trivial_f (X : C) :
    ((naturalIdempotent C).app (trivial X)).f = 𝟙 X := by
  simp [zero_proj]

end Lift

end WeakComonadAndLift

section TangentFunctorAndLimits

variable {C : Type u} [Category.{v} C] [TangentCategory C]

namespace Lift

variable (C) in
/-- The lifted tangent endofunctor `Lift C ⥤ Lift C` sending `(E, λ)` to `(T E, c_E ∘ T(λ))`. -/
@[expose]
def tangentEndofunctor : Lift C ⥤ Lift C where
  obj E :=
    { A := T.obj E.A
      a := T.map E.a ≫ c.app E.A
      coassoc := by
        change (T.map E.a ≫ c.app E.A) ≫ ℓ.app (T.obj E.A) =
          (T.map E.a ≫ c.app E.A) ≫ T.map (T.map E.a ≫ c.app E.A)
        have hc := c.naturality E.a
        dsimp at hc
        rw [Category.assoc, ← c_ℓ E.A, ← T.map_comp_assoc, coassoc_eq E, T.map_comp,
          Category.assoc, reassoc_of% hc, T.map_comp, Category.assoc] }
  map {E F} φ :=
    { f := T.map φ.f
      h := by
        change (T.map E.a ≫ c.app E.A) ≫ T.map (T.map φ.f) =
          T.map φ.f ≫ (T.map F.a ≫ c.app F.A)
        have hc := c.naturality φ.f
        dsimp at hc
        rw [Category.assoc, ← hc, ← T.map_comp_assoc, hom_h φ, T.map_comp, Category.assoc] }
  map_id E := WeakComonad.Coalgebra.Hom.ext (T.map_id E.A)
  map_comp φ ψ := WeakComonad.Coalgebra.Hom.ext (T.map_comp φ.f ψ.f)

theorem tangentEndofunctor_def :
    tangentEndofunctor C =
      { obj := fun E ↦
          { A := T.obj E.A
            a := T.map E.a ≫ c.app E.A
            coassoc := ((tangentEndofunctor C).obj E).coassoc }
        map := fun φ ↦
          { f := T.map φ.f
            h := ((tangentEndofunctor C).map φ).h }
        map_id := fun E ↦ WeakComonad.Coalgebra.Hom.ext (T.map_id E.A)
        map_comp := fun φ ψ ↦ WeakComonad.Coalgebra.Hom.ext (T.map_comp φ.f ψ.f) } := rfl

@[simp]
theorem tangentEndofunctor_obj_A (E : Lift C) :
    ((tangentEndofunctor C).obj E).A = T.obj E.A := rfl

@[simp]
theorem tangentEndofunctor_obj_a (E : Lift C) :
    ((tangentEndofunctor C).obj E).a = T.map E.a ≫ c.app E.A := rfl

@[simp]
theorem tangentEndofunctor_map_f {E F : Lift C} (φ : E ⟶ F) :
    ((tangentEndofunctor C).map φ).f = T.map φ.f := rfl

theorem tangentEndofunctor_comp_forget :
    tangentEndofunctor C ⋙ forget C = forget C ⋙ T := rfl

theorem tangentEndofunctor_iter_forget_obj (k : ℕ) (E : Lift C) :
    ((iter (tangentEndofunctor C) k).obj E).A = (iter T k).obj E.A := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

theorem tangentEndofunctor_iter_forget_map (k : ℕ) {E F : Lift C} (φ : E ⟶ F) :
    ((iter (tangentEndofunctor C) k).map φ).f ≫
        eqToHom (tangentEndofunctor_iter_forget_obj k F) =
      eqToHom (tangentEndofunctor_iter_forget_obj k E) ≫ (iter T k).map φ.f := by
  induction k with
  | zero =>
    dsimp [iter_zero]
    exact (Category.comp_id φ.f).trans (Category.id_comp φ.f).symm
  | succ k ih =>
    have hF := eqToHom_map T (tangentEndofunctor_iter_forget_obj k F)
    have hE := eqToHom_map T (tangentEndofunctor_iter_forget_obj k E)
    dsimp [iter_succ]
    rw [← hF, ← T.map_comp, ih, T.map_comp, hE]

theorem tangentEndofunctor_iter_comp_forget (k : ℕ) :
    iter (tangentEndofunctor C) k ⋙ forget C = forget C ⋙ iter T k :=
  Functor.ext (tangentEndofunctor_iter_forget_obj k) fun E F φ ↦ by
    have h := congrArg (· ≫ eqToHom (tangentEndofunctor_iter_forget_obj k F).symm)
      (tangentEndofunctor_iter_forget_map k φ)
    simpa [WeakComonad.forget_map, Category.assoc] using h

/-- The canonical flip `c_X` gives an isomorphism
`tangentEndofunctor.obj (free.obj X) ≅ free.obj (T.obj X)` in `Lift C`. -/
@[expose]
def freeTangentEndofunctorIso (X : C) :
    (tangentEndofunctor C).obj ((free C).obj X) ≅ (free C).obj (T.obj X) where
  hom := { f := c.app X, h := by simpa [Category.assoc] using c_ℓ X }
  inv :=
    { f := c.app X
      h := by
        have hc := congrArg (fun u ↦ c.app X ≫ u ≫ T.map (c.app X)) (c_ℓ X)
        simpa [Category.assoc, ← T.map_comp, c_c] using hc.symm }
  hom_inv_id := WeakComonad.Coalgebra.Hom.ext (c_c X)
  inv_hom_id := WeakComonad.Coalgebra.Hom.ext (c_c X)

theorem freeTangentEndofunctorIso_def (X : C) :
    freeTangentEndofunctorIso X =
      { hom := { f := c.app X, h := (freeTangentEndofunctorIso X).hom.h }
        inv := { f := c.app X, h := (freeTangentEndofunctorIso X).inv.h }
        hom_inv_id := WeakComonad.Coalgebra.Hom.ext (c_c X)
        inv_hom_id := WeakComonad.Coalgebra.Hom.ext (c_c X) } := rfl

@[simp]
theorem freeTangentEndofunctorIso_hom_f (X : C) :
    (freeTangentEndofunctorIso X).hom.f = c.app X := rfl

@[simp]
theorem freeTangentEndofunctorIso_inv_f (X : C) :
    (freeTangentEndofunctorIso X).inv.f = c.app X := rfl

section LimitsCreation

variable {J : Type w} [Category.{w'} J]

/-- A cone `s` in `Lift C` is a limit cone whenever its underlying cone `(forget C).mapCone s` is
a limit cone in `C` preserved by `T`. -/
@[expose]
noncomputable def isLimitOfForgetIsLimit {K : J ⥤ Lift C} (s : Cone K)
    (hs : IsLimit ((forget C).mapCone s))
    (hsT : IsLimit (T.mapCone ((forget C).mapCone s))) : IsLimit s where
  lift t :=
    { f := (hs.lift ((forget C).mapCone t) : t.pt.A ⟶ s.pt.A)
      h := by
        let u : t.pt.A ⟶ s.pt.A := hs.lift ((forget C).mapCone t)
        change t.pt.a ≫ T.map u = u ≫ s.pt.a
        apply hsT.hom_ext
        intro j
        have hfac : u ≫ (s.π.app j).f = (t.π.app j).f := hs.fac ((forget C).mapCone t) j
        have ht := hom_h (t.π.app j)
        have hs' := hom_h (s.π.app j)
        dsimp at ht hs'
        change (t.pt.a ≫ T.map u) ≫ T.map (s.π.app j).f = (u ≫ s.pt.a) ≫ T.map (s.π.app j).f
        rw [Category.assoc, ← T.map_comp, hfac, ht, Category.assoc, hs', reassoc_of% hfac] }
  fac t j := WeakComonad.Coalgebra.Hom.ext (hs.fac ((forget C).mapCone t) j)
  uniq t m hm := WeakComonad.Coalgebra.Hom.ext <| hs.uniq ((forget C).mapCone t) m.f fun j ↦
    congrArg WeakComonad.Coalgebra.Hom.f (hm j)

/-- Lift a cone `c` over `K ⋙ forget C` to a cone over `K` in `Lift C`, assuming `T` and `T ⋙ T`
send `c` to limit cones in `C`. -/
@[expose]
noncomputable def liftCone (K : J ⥤ Lift C) (c : Cone (K ⋙ forget C))
    (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c)) : Cone K :=
  let p : ∀ j : J, c.pt ⟶ (K.obj j).A := fun j ↦ c.π.app j
  let hp_nat : ∀ {j j' : J} (u : j ⟶ j'), p j' = p j ≫ (K.map u).f := fun {j j'} u ↦ by
    have hn := c.π.naturality u
    dsimp [Functor.comp_map, WeakComonad.forget_map] at hn
    exact (Category.id_comp _).symm.trans hn
  let a : c.pt ⟶ T.obj c.pt :=
    hsT.lift
      { pt := c.pt
        π :=
          { app := fun j ↦ p j ≫ (K.obj j).a
            naturality := fun j j' u ↦ by
              dsimp
              rw [Category.id_comp, hp_nat u, Category.assoc, ← hom_h (K.map u), Category.assoc] } }
  have hfac : ∀ j : J, a ≫ T.map (p j) = p j ≫ (K.obj j).a := fun j ↦ hsT.fac _ j
  { pt :=
      { A := c.pt
        a := a
        coassoc := by
          change a ≫ ℓ.app c.pt = a ≫ T.map a
          apply hsTT.hom_ext
          intro j
          have hℓ := ℓ.naturality (p j)
          dsimp at hℓ
          change (a ≫ ℓ.app c.pt) ≫ T.map (T.map (p j)) =
            (a ≫ T.map a) ≫ T.map (T.map (p j))
          rw [Category.assoc, ← hℓ, ← Category.assoc, hfac j, Category.assoc,
            coassoc_eq (K.obj j), Category.assoc, ← T.map_comp, hfac j, T.map_comp,
            reassoc_of% (hfac j)] }
    π :=
      { app := fun j ↦ { f := p j, h := by simpa using hfac j }
        naturality := fun j j' u ↦ by
          apply WeakComonad.Coalgebra.Hom.ext
          dsimp
          exact (Category.id_comp (p j')).trans (hp_nat u) } }

@[simp]
theorem liftCone_pt_A (K : J ⥤ Lift C) (c : Cone (K ⋙ forget C))
    (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c)) :
    (liftCone K c hsT hsTT).pt.A = c.pt := rfl

@[simp]
theorem liftCone_π_app_f (K : J ⥤ Lift C) (c : Cone (K ⋙ forget C))
    (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c)) (j : J) :
    ((liftCone K c hsT hsTT).π.app j).f = c.π.app j := rfl

theorem forget_mapCone_liftCone (K : J ⥤ Lift C) (c : Cone (K ⋙ forget C))
    (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c)) :
    (forget C).mapCone (liftCone K c hsT hsTT) = c := rfl

/-- Creation of `T`-limits in `Lift C`: if `c` is a limit cone for `K ⋙ forget C` preserved by
`T` and `T ⋙ T`, then `liftCone K c hsT hsTT` is a limit cone for `K` in `Lift C`. -/
@[expose]
noncomputable def isLimitOfPreservesT {K : J ⥤ Lift C} {c : Cone (K ⋙ forget C)}
    (hs : IsLimit c) (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c)) :
    IsLimit (liftCone K c hsT hsTT) :=
  isLimitOfForgetIsLimit (liftCone K c hsT hsTT) hs hsT

/-- If `s : Cone K` in `Lift C` has its underlying cone in `C` preserved by `iter T k` and
`iter T (k + 1)`, then `(iter (tangentEndofunctor C) k).mapCone s` is a limit cone in `Lift C`. -/
@[expose]
noncomputable def isLimitTangentEndofunctorIterMapCone {K : J ⥤ Lift C} (s : Cone K) (k : ℕ)
    (hk : IsLimit ((iter T k).mapCone ((forget C).mapCone s)))
    (hk1 : IsLimit ((iter T (k + 1)).mapCone ((forget C).mapCone s))) :
    IsLimit ((iter (tangentEndofunctor C) k).mapCone s) := by
  have h0 : IsLimit ((forget C).mapCone ((iter (tangentEndofunctor C) k).mapCone s)) := by
    change IsLimit ((iter (tangentEndofunctor C) k ⋙ forget C).mapCone s)
    rw [tangentEndofunctor_iter_comp_forget k]
    exact hk
  have h1 :
      IsLimit (T.mapCone ((forget C).mapCone ((iter (tangentEndofunctor C) k).mapCone s))) := by
    change IsLimit (((iter (tangentEndofunctor C) k ⋙ forget C) ⋙ T).mapCone s)
    rw [tangentEndofunctor_iter_comp_forget k]
    exact hk1
  exact isLimitOfForgetIsLimit ((iter (tangentEndofunctor C) k).mapCone s) h0 h1

/-- If `K ⋙ forget C` has a limit preserved by `T`, `T ⋙ T`, `iter T k`, and `iter T (k + 1)`,
then `iter (tangentEndofunctor C) k` preserves limits of `K`. -/
theorem preservesLimit_tangentEndofunctor_iter (K : J ⥤ Lift C) [HasLimit (K ⋙ forget C)]
    [PreservesLimit (K ⋙ forget C) T] [PreservesLimit (K ⋙ forget C) (T ⋙ T)] (k : ℕ)
    [PreservesLimit (K ⋙ forget C) (iter T k)]
    [PreservesLimit (K ⋙ forget C) (iter T (k + 1))] :
    PreservesLimit K (iter (tangentEndofunctor C) k) where
  preserves {c} hc := by
    let lCone := limit.cone (K ⋙ forget C)
    let hlT := isLimitOfPreserves T (limit.isLimit (K ⋙ forget C))
    let hlTT := isLimitOfPreserves (T ⋙ T) (limit.isLimit (K ⋙ forget C))
    let l : Cone K := liftCone K lCone hlT hlTT
    have hl : IsLimit l := isLimitOfPreservesT (limit.isLimit (K ⋙ forget C)) hlT hlTT
    let iso : c ≅ l := hc.uniqueUpToIso hl
    let isoPt : ((forget C).mapCone c).pt ≅ l.pt.A :=
      { hom := iso.hom.hom.f
        inv := iso.inv.hom.f
        hom_inv_id := congrArg (fun m ↦ m.hom.f) iso.hom_inv_id
        inv_hom_id := congrArg (fun m ↦ m.hom.f) iso.inv_hom_id }
    let isoCone : (forget C).mapCone c ≅ (forget C).mapCone l :=
      Cone.ext isoPt fun j ↦ (congrArg WeakComonad.Coalgebra.Hom.f (iso.hom.w j)).symm
    let hc_forget : IsLimit ((forget C).mapCone c) :=
      (IsLimit.equivIsoLimit isoCone).symm
        (by rw [forget_mapCone_liftCone K lCone hlT hlTT]; exact limit.isLimit (K ⋙ forget C))
    exact ⟨isLimitTangentEndofunctorIterMapCone c k
      (isLimitOfPreserves (iter T k) hc_forget)
      (isLimitOfPreserves (iter T (k + 1)) hc_forget)⟩

/-- If `K ⋙ forget C` has a limit preserved by `T` and `T ⋙ T`, then `tangentEndofunctor C`
preserves limits of `K`. -/
theorem preservesLimit_tangentEndofunctor (K : J ⥤ Lift C) [HasLimit (K ⋙ forget C)]
    [PreservesLimit (K ⋙ forget C) T] [PreservesLimit (K ⋙ forget C) (T ⋙ T)] :
    PreservesLimit K (tangentEndofunctor C) := by
  have h1 : PreservesLimit (K ⋙ forget C) (iter T 1) :=
    preservesLimit_of_natIso _ (iterOneIso T).symm
  have h2 : PreservesLimit (K ⋙ forget C) (iter T 2) :=
    preservesLimit_of_natIso _ (Functor.isoWhiskerRight (iterOneIso T).symm T)
  have hiter := preservesLimit_tangentEndofunctor_iter K 1
  exact preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C))

/-- Creation of `T`-pullback squares in `Lift C`. -/
theorem isPullback_of_preserves_T {P X Y Z : Lift C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (comm : fst ≫ f = snd ≫ g)
    (h : IsPullback fst.f snd.f f.f g.f)
    (hT : IsPullback (T.map fst.f) (T.map snd.f) (T.map f.f) (T.map g.f)) :
    IsPullback fst snd f g := by
  refine IsPullback.mk' comm ?_ ?_
  · intro W φ φ' h₀ h₁
    exact WeakComonad.Coalgebra.Hom.ext (h.hom_ext
      (congrArg WeakComonad.Coalgebra.Hom.f h₀) (congrArg WeakComonad.Coalgebra.Hom.f h₁))
  · intro W a b hab
    let u : W.A ⟶ P.A := h.lift a.f b.f (congrArg WeakComonad.Coalgebra.Hom.f hab)
    have hu : W.a ≫ T.map u = u ≫ P.a := by
      apply hT.hom_ext
      · rw [Category.assoc, ← T.map_comp, h.lift_fst, hom_h a, Category.assoc, hom_h fst,
          h.lift_fst_assoc]
      · rw [Category.assoc, ← T.map_comp, h.lift_snd, hom_h b, Category.assoc, hom_h snd,
          h.lift_snd_assoc]
    exact ⟨{ f := u, h := hu }, WeakComonad.Coalgebra.Hom.ext (h.lift_fst _ _ _),
      WeakComonad.Coalgebra.Hom.ext (h.lift_snd _ _ _)⟩

end LimitsCreation

section TangentCategoryInstance

private lemma lift_isPullback_lift_f {P X Y Z : Lift C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hL : IsPullback fst snd f g)
    (hC : IsPullback fst.f snd.f f.f g.f) {W : Lift C} (a : W ⟶ X) (b : W ⟶ Y)
    (w : a ≫ f = b ≫ g) :
    (hL.lift a b w).f = hC.lift a.f b.f (congrArg WeakComonad.Coalgebra.Hom.f w) := by
  apply hC.hom_ext
  · have h1 := congrArg WeakComonad.Coalgebra.Hom.f (hL.lift_fst a b w)
    dsimp at h1
    exact h1.trans (hC.lift_fst _ _ _).symm
  · have h2 := congrArg WeakComonad.Coalgebra.Hom.f (hL.lift_snd a b w)
    dsimp at h2
    exact h2.trans (hC.lift_snd _ _ _).symm

private lemma isPullback_map_lift_f {P X Y : Lift C} {π₀' : P ⟶ Y} {π₁' : P ⟶ Y}
    {p' : Y ⟶ X} (h : IsPullback π₀' π₁' p' p')
    [PreservesLimit (WidePullbackShape.wideCospan X (fun _ : Fin 2 ↦ Y) (fun _ ↦ p'))
      (iter (tangentEndofunctor C) 1)]
    (hC : IsPullback (T.map π₀'.f) (T.map π₁'.f) (T.map p'.f) (T.map p'.f))
    {W : Lift C} (a b : W ⟶ (tangentEndofunctor C).obj Y)
    (w : a ≫ (tangentEndofunctor C).map p' = b ≫ (tangentEndofunctor C).map p') :
    ((@isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _ h
      (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))).lift a b w).f =
      hC.lift a.f b.f (congrArg WeakComonad.Coalgebra.Hom.f w) := by
  let hMap := @isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _
    h (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))
  apply hC.hom_ext
  · have h1 := congrArg WeakComonad.Coalgebra.Hom.f (hMap.lift_fst a b w)
    dsimp [hMap, tangentEndofunctor_map_f] at h1
    exact h1.trans (hC.lift_fst _ _ _).symm
  · have h2 := congrArg WeakComonad.Coalgebra.Hom.f (hMap.lift_snd a b w)
    dsimp [hMap, tangentEndofunctor_map_f] at h2
    exact h2.trans (hC.lift_snd _ _ _).symm

private lemma isPullback_iter_forget {P X Y Z : Lift C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (k : ℕ)
    (h : IsPullback ((iter T k).map fst.f) ((iter T k).map snd.f)
      ((iter T k).map f.f) ((iter T k).map g.f)) :
    IsPullback ((iter (tangentEndofunctor C) k).map fst).f
      ((iter (tangentEndofunctor C) k).map snd).f
      ((iter (tangentEndofunctor C) k).map f).f
      ((iter (tangentEndofunctor C) k).map g).f := by
  have hmove : ∀ {A B : Lift C} (u : A ⟶ B),
      (iter T k).map u.f ≫ eqToHom (tangentEndofunctor_iter_forget_obj k B).symm =
        eqToHom (tangentEndofunctor_iter_forget_obj k A).symm ≫
          ((iter (tangentEndofunctor C) k).map u).f := fun {A B} u ↦ by
    have hu := congrArg (eqToHom (tangentEndofunctor_iter_forget_obj k A).symm ≫ · ≫
      eqToHom (tangentEndofunctor_iter_forget_obj k B).symm)
      (tangentEndofunctor_iter_forget_map k u)
    simpa [Category.assoc] using hu.symm
  refine IsPullback.of_iso h
    (eqToIso (tangentEndofunctor_iter_forget_obj k P).symm)
    (eqToIso (tangentEndofunctor_iter_forget_obj k X).symm)
    (eqToIso (tangentEndofunctor_iter_forget_obj k Y).symm)
    (eqToIso (tangentEndofunctor_iter_forget_obj k Z).symm)
    (hmove fst) (hmove snd) (hmove f) (hmove g)

private lemma lift_isPullback_μ_aux (k : ℕ) (E : Lift C) {P₁ P₂ P₃ Q₁ P₄ : Lift C}
    {f₀ f₁ : P₁ ⟶ P₂} {p₀ : P₂ ⟶ P₃} (hpres : IsPullback f₀ f₁ p₀ p₀)
    {q₀ q₁ : Q₁ ⟶ P₃} {pz pℓ : P₃ ⟶ P₂} {pmadd : P₁ ⟶ P₂} {pp : P₃ ⟶ P₄} {pzero : P₄ ⟶ P₃}
    (hw : (q₀ ≫ pz) ≫ p₀ = (q₁ ≫ pℓ) ≫ p₀)
    (hA₁ : P₁.A = T.obj (T₂.obj E.A)) (hA₂ : P₂.A = T.obj (T.obj E.A))
    (hA₃ : P₃.A = T.obj E.A) (hAQ : Q₁.A = T₂.obj E.A) (hA₄ : P₄.A = E.A)
    (hf₀ : f₀.f = eqToHom hA₁ ≫ T.map (π₀.app E.A) ≫ eqToHom hA₂.symm)
    (hf₁ : f₁.f = eqToHom hA₁ ≫ T.map (π₁.app E.A) ≫ eqToHom hA₂.symm)
    (hp₀ : p₀.f = eqToHom hA₂ ≫ T.map (p.app E.A) ≫ eqToHom hA₃.symm)
    (hq₀ : q₀.f = eqToHom hAQ ≫ π₀.app E.A ≫ eqToHom hA₃.symm)
    (hq₁ : q₁.f = eqToHom hAQ ≫ π₁.app E.A ≫ eqToHom hA₃.symm)
    (hpz : pz.f = eqToHom hA₃ ≫ zero.app (T.obj E.A) ≫ eqToHom hA₂.symm)
    (hpℓ : pℓ.f = eqToHom hA₃ ≫ ℓ.app E.A ≫ eqToHom hA₂.symm)
    (hmadd : pmadd.f = eqToHom hA₁ ≫ T.map (add.app E.A) ≫ eqToHom hA₂.symm)
    (hpp : pp.f = eqToHom hA₃ ≫ p.app E.A ≫ eqToHom hA₄.symm)
    (hpzero : pzero.f = eqToHom hA₄ ≫ zero.app E.A ≫ eqToHom hA₃.symm) :
    IsPullback ((iter (tangentEndofunctor C) k).map (hpres.lift (q₀ ≫ pz) (q₁ ≫ pℓ) hw ≫ pmadd))
      ((iter (tangentEndofunctor C) k).map (q₀ ≫ pp))
      ((iter (tangentEndofunctor C) k).map p₀)
      ((iter (tangentEndofunctor C) k).map pzero) := by
  let muL := hpres.lift (q₀ ≫ pz) (q₁ ≫ pℓ) hw ≫ pmadd
  have hpb1 : IsPullback f₀.f f₁.f p₀.f p₀.f := by
    refine IsPullback.of_iso (preserves_T₂_one E.A) (eqToIso hA₁.symm)
      (eqToIso hA₂.symm) (eqToIso hA₂.symm) (eqToIso hA₃.symm) ?_ ?_ ?_ ?_
    · simp [hf₀]
    · simp [hf₁]
    · simp [hp₀]
    · simp [hp₀]
  have hwC : (q₀ ≫ pz).f ≫ p₀.f = (q₁ ≫ pℓ).f ≫ p₀.f := by
    simpa using congrArg WeakComonad.Coalgebra.Hom.f hw
  have hmu : muL.f = eqToHom hAQ ≫ μ E.A ≫ eqToHom hA₂.symm := by
    dsimp [muL]
    rw [lift_isPullback_lift_f hpres hpb1, hmadd, μ_def]
    have hL : hpb1.lift (q₀ ≫ pz).f (q₁ ≫ pℓ).f hwC =
        eqToHom hAQ ≫ (preserves_T₂_one E.A).lift
          (π₀.app E.A ≫ zero.app (T.obj E.A)) (π₁.app E.A ≫ ℓ.app E.A) (μ_lift_cond E.A) ≫
          eqToHom hA₁.symm := by
      apply hpb1.hom_ext
      · rw [hpb1.lift_fst]
        simp [hf₀, hq₀, hpz, Category.assoc]
      · rw [hpb1.lift_snd]
        simp [hf₁, hq₁, hpℓ, Category.assoc]
    rw [hL]
    simp [Category.assoc]
  have hcomm0 : muL ≫ p₀ = (q₀ ≫ pp) ≫ pzero := by
    apply WeakComonad.Coalgebra.Hom.ext
    simp [hmu, hp₀, hq₀, hpp, hpzero, Category.assoc, (isPullback_μ_zero E.A).w_assoc]
  have hk0 : IsPullback ((iter T k).map muL.f) ((iter T k).map (q₀ ≫ pp).f)
      ((iter T k).map p₀.f) ((iter T k).map pzero.f) := by
    refine IsPullback.of_iso (isPullback_μ_iter k E.A) ((iter T k).mapIso (eqToIso hAQ.symm))
      ((iter T k).mapIso (eqToIso hA₂.symm)) ((iter T k).mapIso (eqToIso hA₄.symm))
      ((iter T k).mapIso (eqToIso hA₃.symm)) ?_ ?_ ?_ ?_
    · simp [hmu, ← Functor.map_comp]
    · simp [hq₀, hpp, Category.assoc, ← Functor.map_comp]
    · simp [hp₀, ← Functor.map_comp]
    · simp [hpzero, ← Functor.map_comp]
  have hk1 : IsPullback ((iter T (k + 1)).map muL.f) ((iter T (k + 1)).map (q₀ ≫ pp).f)
      ((iter T (k + 1)).map p₀.f) ((iter T (k + 1)).map pzero.f) := by
    refine IsPullback.of_iso (isPullback_μ_iter (k + 1) E.A)
      ((iter T (k + 1)).mapIso (eqToIso hAQ.symm)) ((iter T (k + 1)).mapIso (eqToIso hA₂.symm))
      ((iter T (k + 1)).mapIso (eqToIso hA₄.symm)) ((iter T (k + 1)).mapIso (eqToIso hA₃.symm))
      ?_ ?_ ?_ ?_
    · simp [hmu, ← Functor.map_comp]
    · simp [hq₀, hpp, Category.assoc, ← Functor.map_comp]
    · simp [hp₀, ← Functor.map_comp]
    · simp [hpzero, ← Functor.map_comp]
  exact isPullback_of_preserves_T
    (by rw [← Functor.map_comp, hcomm0, Functor.map_comp])
    (isPullback_iter_forget k hk0) (isPullback_iter_forget (k + 1) hk1)

private lemma wideCospan_lift_compat (n : ℕ) (E : Lift C)
    (pE : (tangentEndofunctor C).obj E ⟶ E) (hpE : pE.f = p.app E.A) :
    Nonempty (WidePullbackShape.wideCospan E.A (fun _ : Fin n ↦ T.obj E.A) (fun _ ↦ p.app E.A) ≅
      WidePullbackShape.wideCospan E (fun _ : Fin n ↦ (tangentEndofunctor C).obj E)
        (fun _ ↦ pE) ⋙ forget C) := by
  refine ⟨WidePullbackShape.functorExt (Iso.refl E.A) (fun _ ↦ Iso.refl (T.obj E.A)) ?_⟩
  intro j
  dsimp [WeakComonad.forget_map]
  simp [hpE]

private lemma liftP_h (E : Lift C) :
    (T.map E.a ≫ c.app E.A) ≫ T.map (p.app E.A) = p.app E.A ≫ E.a := by
  have hp := p.naturality E.a
  dsimp at hp
  rw [Category.assoc, c_proj, hp]

private noncomputable def liftP : tangentEndofunctor C ⟶ 𝟭 (Lift C) where
  app E := { f := p.app E.A, h := liftP_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (p.naturality φ.f)

private lemma liftZero_h (E : Lift C) :
    E.a ≫ T.map (zero.app E.A) = zero.app E.A ≫ (T.map E.a ≫ c.app E.A) := by
  have hz := zero.naturality E.a
  dsimp at hz
  rw [← Category.assoc, ← hz, Category.assoc, zero_c]

private noncomputable def liftZero : 𝟭 (Lift C) ⟶ tangentEndofunctor C where
  app E := { f := zero.app E.A, h := liftZero_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (zero.naturality φ.f)

private lemma liftT₂_cond (E : Lift C) :
    (π₀.app E.A ≫ T.map E.a ≫ c.app E.A) ≫ T.map (p.app E.A) =
      (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) ≫ T.map (p.app E.A) := by
  have hp := p.naturality E.a
  dsimp at hp
  simp only [Category.assoc, c_proj, hp]
  exact (isPullback_T₂ E.A).w_assoc E.a

private noncomputable def liftT₂_a (E : Lift C) : T₂.obj E.A ⟶ T.obj (T₂.obj E.A) :=
  (preserves_T₂_one E.A).lift
    (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
    (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)

private lemma liftT₂_obj_coassoc (E : Lift C) :
    ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫ ℓ.app (T₂.obj E.A) =
      ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫
        T.map ((preserves_T₂_one E.A).lift
          (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
          (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) := by
  change liftT₂_a E ≫ ℓ.app (T₂.obj E.A) = liftT₂_a E ≫ T.map (liftT₂_a E)
  have h0 : liftT₂_a E ≫ T.map (π₀.app E.A) = π₀.app E.A ≫ T.map E.a ≫ c.app E.A :=
    (preserves_T₂_one E.A).lift_fst _ _ _
  have h1 : liftT₂_a E ≫ T.map (π₁.app E.A) = π₁.app E.A ≫ T.map E.a ≫ c.app E.A :=
    (preserves_T₂_one E.A).lift_snd _ _ _
  apply (preserves_T₂ 2 E.A).hom_ext
  · change (liftT₂_a E ≫ ℓ.app (T₂.obj E.A)) ≫ T.map (T.map (π₀.app E.A)) =
      (liftT₂_a E ≫ T.map (liftT₂_a E)) ≫ T.map (T.map (π₀.app E.A))
    have hℓ := ℓ.naturality (π₀.app E.A)
    dsimp at hℓ
    rw [Category.assoc (liftT₂_a E), ← hℓ, ← Category.assoc (liftT₂_a E), h0, Category.assoc]
    rw [Category.assoc (liftT₂_a E), ← T.map_comp, h0, T.map_comp, ← Category.assoc (liftT₂_a E),
      h0]
    simpa [Category.assoc] using
      congrArg (π₀.app E.A ≫ ·) (coassoc_eq ((tangentEndofunctor C).obj E))
  · change (liftT₂_a E ≫ ℓ.app (T₂.obj E.A)) ≫ T.map (T.map (π₁.app E.A)) =
      (liftT₂_a E ≫ T.map (liftT₂_a E)) ≫ T.map (T.map (π₁.app E.A))
    have hℓ := ℓ.naturality (π₁.app E.A)
    dsimp at hℓ
    rw [Category.assoc (liftT₂_a E), ← hℓ, ← Category.assoc (liftT₂_a E), h1, Category.assoc]
    rw [Category.assoc (liftT₂_a E), ← T.map_comp, h1, T.map_comp, ← Category.assoc (liftT₂_a E),
      h1]
    simpa [Category.assoc] using
      congrArg (π₁.app E.A ≫ ·) (coassoc_eq ((tangentEndofunctor C).obj E))

private lemma liftT₂_map_h {E F : Lift C} (φ : E ⟶ F) :
    ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫ T.map (T₂.map φ.f) =
      T₂.map φ.f ≫
        (preserves_T₂_one F.A).lift
          (π₀.app F.A ≫ T.map F.a ≫ c.app F.A)
          (π₁.app F.A ≫ T.map F.a ≫ c.app F.A) (liftT₂_cond F) := by
  apply (preserves_T₂_one F.A).hom_ext
  · have h0 := π₀.naturality φ.f
    have hc := c.naturality φ.f
    dsimp at h0 hc ⊢
    rw [Category.assoc, ← T.map_comp, h0, T.map_comp,
      (preserves_T₂_one E.A).lift_fst_assoc]
    rw [Category.assoc (T₂.map φ.f), (preserves_T₂_one F.A).lift_fst,
      ← Category.assoc (T₂.map φ.f), h0, Category.assoc, Category.assoc, ← hc,
      ← T.map_comp_assoc, hom_h φ, T.map_comp, Category.assoc, Category.assoc]
  · have h1 := π₁.naturality φ.f
    have hc := c.naturality φ.f
    dsimp at h1 hc ⊢
    rw [Category.assoc, ← T.map_comp, h1, T.map_comp,
      (preserves_T₂_one E.A).lift_snd_assoc]
    rw [Category.assoc (T₂.map φ.f), (preserves_T₂_one F.A).lift_snd,
      ← Category.assoc (T₂.map φ.f), h1, Category.assoc, Category.assoc, ← hc,
      ← T.map_comp_assoc, hom_h φ, T.map_comp, Category.assoc, Category.assoc]

private noncomputable def liftT₂ : Lift C ⥤ Lift C where
  obj E :=
    { A := T₂.obj E.A
      a := (preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)
      coassoc := liftT₂_obj_coassoc E }
  map {_ _} φ := { f := T₂.map φ.f, h := liftT₂_map_h φ }
  map_id E := WeakComonad.Coalgebra.Hom.ext (T₂.map_id E.A)
  map_comp φ ψ := WeakComonad.Coalgebra.Hom.ext (T₂.map_comp φ.f ψ.f)

private lemma liftπ₀_h (E : Lift C) :
    ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫ T.map (π₀.app E.A) =
      π₀.app E.A ≫ (T.map E.a ≫ c.app E.A) :=
  (preserves_T₂_one E.A).lift_fst _ _ _

private noncomputable def liftπ₀ : (liftT₂ : Lift C ⥤ Lift C) ⟶ tangentEndofunctor C where
  app E := { f := π₀.app E.A, h := liftπ₀_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (π₀.naturality φ.f)

private lemma liftπ₁_h (E : Lift C) :
    ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫ T.map (π₁.app E.A) =
      π₁.app E.A ≫ (T.map E.a ≫ c.app E.A) :=
  (preserves_T₂_one E.A).lift_snd _ _ _

private noncomputable def liftπ₁ : (liftT₂ : Lift C ⥤ Lift C) ⟶ tangentEndofunctor C where
  app E := { f := π₁.app E.A, h := liftπ₁_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (π₁.naturality φ.f)

private lemma lift_isPullback_T₂ (E : Lift C) :
    IsPullback ((liftπ₀ : liftT₂ ⟶ tangentEndofunctor C).app E) (liftπ₁.app E)
      (liftP.app E) (liftP.app E) :=
  isPullback_of_preserves_T
    (WeakComonad.Coalgebra.Hom.ext (isPullback_T₂ E.A).w)
    (isPullback_T₂ E.A) (preserves_T₂_one E.A)

private lemma liftAdd_h (E : Lift C) :
    ((preserves_T₂_one E.A).lift
        (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
        (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (liftT₂_cond E)) ≫ T.map (add.app E.A) =
      add.app E.A ≫ (T.map E.a ≫ c.app E.A) := by
  have hcancel : ∀ {u v : T₂.obj E.A ⟶ T.obj (T.obj E.A)},
      u ≫ c.app E.A = v ≫ c.app E.A → u = v := fun huv ↦ by
    simpa [Category.assoc, c_c] using congrArg (· ≫ c.app E.A) huv
  apply hcancel
  have hw2 : (T.map (π₀.app E.A) ≫ c.app E.A) ≫ p.app (T.obj E.A) =
      (T.map (π₁.app E.A) ≫ c.app E.A) ≫ p.app (T.obj E.A) := by
    simp only [Category.assoc, c_proj_snd, ← T.map_comp, (isPullback_T₂ E.A).w]
  change (liftT₂_a E ≫ T.map (add.app E.A)) ≫ c.app E.A =
    (add.app E.A ≫ T.map E.a ≫ c.app E.A) ≫ c.app E.A
  simp only [Category.assoc, c_c, weakComonad_toEndofunctor, Category.comp_id, add_c]
  have hlift : liftT₂_a E ≫
      (isPullback_T₂ (T.obj E.A)).lift
        (T.map (π₀.app E.A) ≫ c.app E.A)
        (T.map (π₁.app E.A) ≫ c.app E.A) hw2 = T₂.map E.a := by
    rw [T₂_map_eq E.a]
    apply (isPullback_T₂ (T.obj E.A)).hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, liftT₂_a,
        (preserves_T₂_one E.A).lift_fst_assoc, c_c, weakComonad_toEndofunctor, Category.comp_id]
    · simp only [Category.assoc, IsPullback.lift_snd, liftT₂_a,
        (preserves_T₂_one E.A).lift_snd_assoc, c_c, weakComonad_toEndofunctor, Category.comp_id]
  rw [← Category.assoc, hlift]
  simpa only [weakComonad_toEndofunctor, Category.comp_id] using add.naturality E.a

private noncomputable def liftAdd : (liftT₂ : Lift C ⥤ Lift C) ⟶ tangentEndofunctor C where
  app E := { f := add.app E.A, h := liftAdd_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (add.naturality φ.f)

private lemma liftℓ_h (E : Lift C) :
    (T.map E.a ≫ c.app E.A) ≫ T.map (ℓ.app E.A) =
      ℓ.app E.A ≫ (T.map (T.map E.a ≫ c.app E.A) ≫ c.app (T.obj E.A)) := by
  have hcℓ : c.app E.A ≫ T.map (ℓ.app E.A) =
      ℓ.app (T.obj E.A) ≫ T.map (c.app E.A) ≫ c.app (T.obj E.A) := by
    simpa [Category.assoc, c_c] using congrArg (· ≫ c.app (T.obj E.A)) (c_ℓ_conj E.A)
  have hℓ := ℓ.naturality E.a
  dsimp at hℓ
  rw [Category.assoc, hcℓ, ← Category.assoc, hℓ, T.map_comp, Category.assoc, Category.assoc]

private noncomputable def liftℓ :
    tangentEndofunctor C ⟶ tangentEndofunctor C ⋙ tangentEndofunctor C where
  app E := { f := ℓ.app E.A, h := liftℓ_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (ℓ.naturality φ.f)

private lemma liftC_h (E : Lift C) :
    (T.map (T.map E.a ≫ c.app E.A) ≫ c.app (T.obj E.A)) ≫ T.map (c.app E.A) =
      c.app E.A ≫ (T.map (T.map E.a ≫ c.app E.A) ≫ c.app (T.obj E.A)) := by
  have hc := c.naturality E.a
  dsimp at hc
  rw [T.map_comp, Category.assoc, Category.assoc, c_yang_baxter, ← Category.assoc,
    ← Category.assoc, hc, Category.assoc, Category.assoc, Category.assoc]

private noncomputable def liftC :
    tangentEndofunctor C ⋙ tangentEndofunctor C ⟶
      tangentEndofunctor C ⋙ tangentEndofunctor C where
  app E := { f := c.app E.A, h := liftC_h E }
  naturality {_ _} φ := WeakComonad.Coalgebra.Hom.ext (c.naturality φ.f)

private lemma lift_hasWidePullback (n : ℕ) (E : Lift C) :
    HasWidePullback E (fun _ : Fin n ↦ (tangentEndofunctor C).obj E)
      (fun _ ↦ (liftP : tangentEndofunctor C ⟶ 𝟭 (Lift C)).app E) := by
  let D := WidePullbackShape.wideCospan E (fun _ : Fin n ↦ (tangentEndofunctor C).obj E)
    (fun _ ↦ (liftP : tangentEndofunctor C ⟶ 𝟭 (Lift C)).app E)
  obtain ⟨eDiag⟩ := wideCospan_lift_compat n E (liftP.app E) rfl
  have : HasLimit (D ⋙ forget C) := hasLimit_of_iso eDiag
  have : PreservesLimit (D ⋙ forget C) (iter T 1) := preservesLimit_of_iso_diagram _ eDiag
  have : PreservesLimit (D ⋙ forget C) (iter T 1 ⋙ T) :=
    (preservesLimit_of_iso_diagram _ eDiag : PreservesLimit (D ⋙ forget C) (iter T 2))
  have : PreservesLimit (D ⋙ forget C) T := preservesLimit_of_natIso _ (iterOneIso T)
  have : PreservesLimit (D ⋙ forget C) (T ⋙ T) :=
    preservesLimit_of_natIso _ (Functor.isoWhiskerRight (iterOneIso T) T)
  exact ⟨⟨_, isLimitOfPreservesT (limit.isLimit (D ⋙ forget C))
    (isLimitOfPreserves T (limit.isLimit (D ⋙ forget C)))
    (isLimitOfPreserves (T ⋙ T) (limit.isLimit (D ⋙ forget C)))⟩⟩

private lemma lift_preservesWidePullback (n k : ℕ) (E : Lift C) :
    PreservesLimit (WidePullbackShape.wideCospan E (fun _ : Fin n ↦ (tangentEndofunctor C).obj E)
      (fun _ ↦ (liftP : tangentEndofunctor C ⟶ 𝟭 (Lift C)).app E))
      (iter (tangentEndofunctor C) k) := by
  let D := WidePullbackShape.wideCospan E (fun _ : Fin n ↦ (tangentEndofunctor C).obj E)
    (fun _ ↦ (liftP : tangentEndofunctor C ⟶ 𝟭 (Lift C)).app E)
  obtain ⟨eDiag⟩ := wideCospan_lift_compat n E (liftP.app E) rfl
  have : HasLimit (D ⋙ forget C) := hasLimit_of_iso eDiag
  have : PreservesLimit (D ⋙ forget C) (iter T 1) := preservesLimit_of_iso_diagram _ eDiag
  have : PreservesLimit (D ⋙ forget C) (iter T 1 ⋙ T) :=
    (preservesLimit_of_iso_diagram _ eDiag : PreservesLimit (D ⋙ forget C) (iter T 2))
  have : PreservesLimit (D ⋙ forget C) (iter T k) := preservesLimit_of_iso_diagram _ eDiag
  have : PreservesLimit (D ⋙ forget C) (iter T (k + 1)) := preservesLimit_of_iso_diagram _ eDiag
  have : PreservesLimit (D ⋙ forget C) T := preservesLimit_of_natIso _ (iterOneIso T)
  have : PreservesLimit (D ⋙ forget C) (T ⋙ T) :=
    preservesLimit_of_natIso _ (Functor.isoWhiskerRight (iterOneIso T) T)
  exact preservesLimit_tangentEndofunctor_iter D k

private lemma lift_add_comm (E : Lift C) :
    (lift_isPullback_T₂ E).lift (liftπ₁.app E) (liftπ₀.app E) (lift_isPullback_T₂ E).w.symm ≫
      liftAdd.app E = liftAdd.app E := by
  apply WeakComonad.Coalgebra.Hom.ext
  change ((lift_isPullback_T₂ E).lift (liftπ₁.app E) (liftπ₀.app E) _).f ≫ add.app E.A =
    add.app E.A
  rw [lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A)]
  exact add_comm E.A

private lemma lift_add_zero_id (E : Lift C) :
    (lift_isPullback_T₂ E).lift (𝟙 ((tangentEndofunctor C).obj E))
        (liftP.app E ≫ liftZero.app E)
        (by rw [Category.id_comp, Category.assoc]; exact (WeakComonad.Coalgebra.Hom.ext
          (by simp [liftP, liftZero])).symm) ≫
      liftAdd.app E = 𝟙 ((tangentEndofunctor C).obj E) := by
  apply WeakComonad.Coalgebra.Hom.ext
  change ((lift_isPullback_T₂ E).lift (𝟙 ((tangentEndofunctor C).obj E))
      (liftP.app E ≫ liftZero.app E) _).f ≫ add.app E.A = 𝟙 (T.obj E.A)
  rw [lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A)]
  exact add_zero_id E.A

private lemma lift_add_assoc {W E : Lift C} (f g h : W ⟶ (tangentEndofunctor C).obj E)
    (hfg : f ≫ liftP.app E = g ≫ liftP.app E)
    (hgh : g ≫ liftP.app E = h ≫ liftP.app E) :
    (lift_isPullback_T₂ E).lift ((lift_isPullback_T₂ E).lift f g hfg ≫ liftAdd.app E) h
        (by
          have haddP : liftAdd.app E ≫ liftP.app E = liftπ₀.app E ≫ liftP.app E :=
            WeakComonad.Coalgebra.Hom.ext (add_proj E.A)
          rw [Category.assoc, haddP, ← Category.assoc, IsPullback.lift_fst]
          exact hfg.trans hgh) ≫
      liftAdd.app E =
    (lift_isPullback_T₂ E).lift f ((lift_isPullback_T₂ E).lift g h hgh ≫ liftAdd.app E)
        (by
          have haddP : liftAdd.app E ≫ liftP.app E = liftπ₀.app E ≫ liftP.app E :=
            WeakComonad.Coalgebra.Hom.ext (add_proj E.A)
          rw [Category.assoc, haddP, ← Category.assoc, IsPullback.lift_fst]
          exact hfg) ≫
      liftAdd.app E := by
  apply WeakComonad.Coalgebra.Hom.ext
  rw [WeakComonad.Coalgebra.comp_f, WeakComonad.Coalgebra.comp_f]
  rw [lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A),
    lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A)]
  let f' : W.A ⟶ T.obj E.A := f.f
  let g' : W.A ⟶ T.obj E.A := g.f
  let h' : W.A ⟶ T.obj E.A := h.f
  let l1 : W.A ⟶ T.obj E.A := ((lift_isPullback_T₂ E).lift f g hfg ≫ liftAdd.app E).f
  let l2 : W.A ⟶ T.obj E.A := ((lift_isPullback_T₂ E).lift g h hgh ≫ liftAdd.app E).f
  have hfg' : f' ≫ p.app E.A = g' ≫ p.app E.A := congrArg WeakComonad.Coalgebra.Hom.f hfg
  have hgh' : g' ≫ p.app E.A = h' ≫ p.app E.A := congrArg WeakComonad.Coalgebra.Hom.f hgh
  have h1 : l1 = (isPullback_T₂ E.A).lift f' g' hfg' ≫ add.app E.A := by
    dsimp only [l1]
    rw [WeakComonad.Coalgebra.comp_f,
      lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A)]
    rfl
  have h2 : l2 = (isPullback_T₂ E.A).lift g' h' hgh' ≫ add.app E.A := by
    dsimp only [l2]
    rw [WeakComonad.Coalgebra.comp_f,
      lift_isPullback_lift_f (lift_isPullback_T₂ E) (isPullback_T₂ E.A)]
    rfl
  have hwL : l1 ≫ p.app E.A = h' ≫ p.app E.A := by
    rw [h1, Category.assoc, add_proj, ← Category.assoc, IsPullback.lift_fst]
    exact hfg'.trans hgh'
  have hwR : f' ≫ p.app E.A = l2 ≫ p.app E.A := by
    rw [h2, Category.assoc, add_proj, ← Category.assoc, IsPullback.lift_fst]
    exact hfg'
  have hL :
      (isPullback_T₂ E.A).lift l1 h' hwL =
        (isPullback_T₂ E.A).lift
          ((isPullback_T₂ E.A).lift f' g' hfg' ≫ add.app E.A) h'
          (by
            rw [Category.assoc, add_proj, ← Category.assoc, IsPullback.lift_fst]
            exact hfg'.trans hgh') := by
    apply (isPullback_T₂ E.A).hom_ext
    · rw [IsPullback.lift_fst, IsPullback.lift_fst, h1]
    · rw [IsPullback.lift_snd, IsPullback.lift_snd]
  have hR :
      (isPullback_T₂ E.A).lift f' l2 hwR =
        (isPullback_T₂ E.A).lift f'
          ((isPullback_T₂ E.A).lift g' h' hgh' ≫ add.app E.A)
          (by
            rw [Category.assoc, add_proj, ← Category.assoc, IsPullback.lift_fst]
            exact hfg') := by
    apply (isPullback_T₂ E.A).hom_ext
    · rw [IsPullback.lift_fst, IsPullback.lift_fst]
    · rw [IsPullback.lift_snd, IsPullback.lift_snd, h2]
  dsimp only [liftAdd]
  change (isPullback_T₂ E.A).lift l1 h' hwL ≫ add.app E.A =
    (isPullback_T₂ E.A).lift f' l2 hwR ≫ add.app E.A
  rw [hL, hR]
  exact add_assoc f' g' h' hfg' hgh'

private lemma lift_add_c (E : Lift C) :
    (tangentEndofunctor C).map (liftAdd.app E) ≫ liftC.app E =
      (lift_isPullback_T₂ ((tangentEndofunctor C).obj E)).lift
        ((tangentEndofunctor C).map (liftπ₀.app E) ≫ liftC.app E)
        ((tangentEndofunctor C).map (liftπ₁.app E) ≫ liftC.app E)
        (by
          have hc : liftC.app E ≫ liftP.app ((tangentEndofunctor C).obj E) =
              (tangentEndofunctor C).map (liftP.app E) := by
            apply WeakComonad.Coalgebra.Hom.ext
            dsimp only [WeakComonad.Coalgebra.comp_f, liftC, liftP, tangentEndofunctor_map_f,
              tangentEndofunctor_obj_A]
            exact c_proj_snd E.A
          rw [Category.assoc, hc, ← Functor.map_comp, (lift_isPullback_T₂ E).w, Functor.map_comp,
            ← hc, Category.assoc]) ≫
      liftAdd.app ((tangentEndofunctor C).obj E) := by
  apply WeakComonad.Coalgebra.Hom.ext
  have hwC : (T.map (π₀.app E.A) ≫ c.app E.A) ≫ p.app (T.obj E.A) =
      (T.map (π₁.app E.A) ≫ c.app E.A) ≫ p.app (T.obj E.A) := by
    simp only [Category.assoc, c_proj_snd, ← T.map_comp, (isPullback_T₂ E.A).w]
  have hL :
      ((lift_isPullback_T₂ ((tangentEndofunctor C).obj E)).lift
        ((tangentEndofunctor C).map (liftπ₀.app E) ≫ liftC.app E)
        ((tangentEndofunctor C).map (liftπ₁.app E) ≫ liftC.app E)
        (by
          have hc : liftC.app E ≫ liftP.app ((tangentEndofunctor C).obj E) =
              (tangentEndofunctor C).map (liftP.app E) := by
            apply WeakComonad.Coalgebra.Hom.ext
            dsimp only [WeakComonad.Coalgebra.comp_f, liftC, liftP, tangentEndofunctor_map_f,
              tangentEndofunctor_obj_A]
            exact c_proj_snd E.A
          rw [Category.assoc, hc, ← Functor.map_comp, (lift_isPullback_T₂ E).w, Functor.map_comp,
            ← hc, Category.assoc])).f =
      (isPullback_T₂ (T.obj E.A)).lift
        (T.map (π₀.app E.A) ≫ c.app E.A) (T.map (π₁.app E.A) ≫ c.app E.A) hwC := by
    rw [lift_isPullback_lift_f (lift_isPullback_T₂ ((tangentEndofunctor C).obj E))
      (isPullback_T₂ (T.obj E.A))]
    rfl
  rw [WeakComonad.Coalgebra.comp_f, WeakComonad.Coalgebra.comp_f, hL]
  dsimp only [liftAdd, liftC, liftT₂, tangentEndofunctor_map_f, tangentEndofunctor_obj_A]
  exact add_c E.A

private lemma lift_add_ℓ (E : Lift C) :
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 (Lift C)).obj E)
        (fun _ : Fin 2 ↦ (tangentEndofunctor C).obj E) (fun _ ↦ liftP.app E))
        (iter (tangentEndofunctor C) 1) := lift_preservesWidePullback 2 1 E
    liftAdd.app E ≫ liftℓ.app E =
      (@isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _
        (lift_isPullback_T₂ E)
        (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))).lift
        (liftπ₀.app E ≫ liftℓ.app E) (liftπ₁.app E ≫ liftℓ.app E)
        (by
          have hℓp : liftℓ.app E ≫ (tangentEndofunctor C).map (liftP.app E) =
              liftP.app E ≫ liftZero.app E :=
            WeakComonad.Coalgebra.Hom.ext (by
              dsimp only [WeakComonad.Coalgebra.comp_f, liftℓ, liftP, liftZero,
                tangentEndofunctor_map_f]
              exact ℓ_proj E.A)
          rw [Category.assoc, hℓp, ← Category.assoc, (lift_isPullback_T₂ E).w,
            Category.assoc, ← hℓp, Category.assoc]) ≫
      (tangentEndofunctor C).map (liftAdd.app E) := by
  let : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 (Lift C)).obj E)
      (fun _ : Fin 2 ↦ (tangentEndofunctor C).obj E) (fun _ ↦ liftP.app E))
      (iter (tangentEndofunctor C) 1) := lift_preservesWidePullback 2 1 E
  apply WeakComonad.Coalgebra.Hom.ext
  have hpb : IsPullback (T.map (liftπ₀.app E).f) (T.map (liftπ₁.app E).f)
      (T.map (liftP.app E).f) (T.map (liftP.app E).f) := by
    dsimp only [liftπ₀, liftπ₁, liftP, liftT₂]
    exact preserves_T₂_one E.A
  have hwpb :
      ((π₀.app E.A ≫ ℓ.app E.A : T₂.obj E.A ⟶ T.obj ((tangentEndofunctor C).obj E).A) ≫
          T.map (liftP.app E).f) =
        ((π₁.app E.A ≫ ℓ.app E.A : T₂.obj E.A ⟶ T.obj ((tangentEndofunctor C).obj E).A) ≫
          T.map (liftP.app E).f) := by
    dsimp only [liftP, tangentEndofunctor_obj_A]
    rw [Category.assoc, ℓ_proj, ← Category.assoc, (isPullback_T₂ E.A).w,
      Category.assoc, ← ℓ_proj, Category.assoc]
  have hL :
      ((@isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _
        (lift_isPullback_T₂ E)
        (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))).lift
        (liftπ₀.app E ≫ liftℓ.app E) (liftπ₁.app E ≫ liftℓ.app E)
        (by
          have hℓp : liftℓ.app E ≫ (tangentEndofunctor C).map (liftP.app E) =
              liftP.app E ≫ liftZero.app E :=
            WeakComonad.Coalgebra.Hom.ext (by
              dsimp only [WeakComonad.Coalgebra.comp_f, liftℓ, liftP, liftZero,
                tangentEndofunctor_map_f]
              exact ℓ_proj E.A)
          rw [Category.assoc, hℓp, ← Category.assoc, (lift_isPullback_T₂ E).w,
            Category.assoc, ← hℓp, Category.assoc])).f =
      hpb.lift (π₀.app E.A ≫ ℓ.app E.A) (π₁.app E.A ≫ ℓ.app E.A) hwpb := by
    rw [isPullback_map_lift_f (lift_isPullback_T₂ E) hpb]
    rfl
  rw [WeakComonad.Coalgebra.comp_f, WeakComonad.Coalgebra.comp_f, hL]
  dsimp only [liftAdd, liftℓ, liftT₂, liftP, tangentEndofunctor_map_f, tangentEndofunctor_obj_A]
  have heq : hpb.lift (π₀.app E.A ≫ ℓ.app E.A) (π₁.app E.A ≫ ℓ.app E.A) hwpb =
      (preserves_T₂_one E.A).lift (π₀.app E.A ≫ ℓ.app E.A) (π₁.app E.A ≫ ℓ.app E.A)
        (by
          rw [Category.assoc, ℓ_proj, ← Category.assoc, (isPullback_T₂ E.A).w,
            Category.assoc, ← ℓ_proj, Category.assoc]) := by
    apply (preserves_T₂_one E.A).hom_ext
    · rw [(preserves_T₂_one E.A).lift_fst]; exact hpb.lift_fst _ _ _
    · rw [(preserves_T₂_one E.A).lift_snd]; exact hpb.lift_snd _ _ _
  change _ =
    hpb.lift (π₀.app E.A ≫ ℓ.app E.A) (π₁.app E.A ≫ ℓ.app E.A) hwpb ≫ T.map (add.app E.A)
  rw [heq]
  exact add_ℓ E.A

omit [TangentCategory C] in
private lemma eq_conj_eqToHom {A B A' B' : C} (hA : A = A') (hB : B' = B)
    {f : A ⟶ B} {g : A' ⟶ B'} (hfg : f ≍ g) :
    f = eqToHom hA ≫ g ≫ eqToHom hB := by
  subst hA hB
  simp [eq_of_heq hfg]

private lemma lift_isPullback_μ_cond (E : Lift C) :
    ((liftπ₀.app E ≫ liftZero.app ((tangentEndofunctor C).obj E)) ≫
        (tangentEndofunctor C).map (liftP.app E)) =
      ((liftπ₁.app E ≫ liftℓ.app E) ≫ (tangentEndofunctor C).map (liftP.app E)) := by
  have hz : liftZero.app ((tangentEndofunctor C).obj E) ≫
      (tangentEndofunctor C).map (liftP.app E) = liftP.app E ≫ liftZero.app E :=
    WeakComonad.Coalgebra.Hom.ext (by
      dsimp only [WeakComonad.Coalgebra.comp_f, liftZero, liftP, tangentEndofunctor_map_f,
        tangentEndofunctor_obj_A]
      simpa using (zero.naturality (p.app E.A)).symm)
  have hℓp : liftℓ.app E ≫ (tangentEndofunctor C).map (liftP.app E) =
      liftP.app E ≫ liftZero.app E :=
    WeakComonad.Coalgebra.Hom.ext (by
      dsimp only [WeakComonad.Coalgebra.comp_f, liftℓ, liftP, liftZero, tangentEndofunctor_map_f]
      exact ℓ_proj E.A)
  rw [Category.assoc, hz, ← Category.assoc, (lift_isPullback_T₂ E).w,
    Category.assoc, ← hℓp, Category.assoc]

private lemma lift_isPullback_μ (k : ℕ) (E : Lift C) :
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 (Lift C)).obj E)
        (fun _ : Fin 2 ↦ (tangentEndofunctor C).obj E) (fun _ ↦ liftP.app E))
        (iter (tangentEndofunctor C) 1) := lift_preservesWidePullback 2 1 E
    IsPullback ((iter (tangentEndofunctor C) k).map
        ((@isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _
          (lift_isPullback_T₂ E)
          (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))).lift
        (liftπ₀.app E ≫ liftZero.app ((tangentEndofunctor C).obj E))
        (liftπ₁.app E ≫ liftℓ.app E) (lift_isPullback_μ_cond E) ≫
        (tangentEndofunctor C).map (liftAdd.app E)))
      ((iter (tangentEndofunctor C) k).map (liftπ₀.app E ≫ liftP.app E))
      ((iter (tangentEndofunctor C) k).map ((tangentEndofunctor C).map (liftP.app E)))
      ((iter (tangentEndofunctor C) k).map (liftZero.app E)) := by
  let : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 (Lift C)).obj E)
      (fun _ : Fin 2 ↦ (tangentEndofunctor C).obj E) (fun _ ↦ liftP.app E))
      (iter (tangentEndofunctor C) 1) := lift_preservesWidePullback 2 1 E
  let hpres : IsPullback ((tangentEndofunctor C).map (liftπ₀.app E))
      ((tangentEndofunctor C).map (liftπ₁.app E))
      ((tangentEndofunctor C).map (liftP.app E))
      ((tangentEndofunctor C).map (liftP.app E)) :=
    @isPullback_map_of_preservesWidePullback _ _ _ _ (tangentEndofunctor C) _ _ _ _ _ _
      (lift_isPullback_T₂ E) (preservesLimit_of_natIso _ (iterOneIso (tangentEndofunctor C)))
  refine lift_isPullback_μ_aux k E hpres (lift_isPullback_μ_cond E)
    (rfl : ((tangentEndofunctor C).obj (liftT₂.obj E)).A = T.obj (T₂.obj E.A))
    (rfl : ((tangentEndofunctor C).obj ((tangentEndofunctor C).obj E)).A = T.obj (T.obj E.A))
    (rfl : ((tangentEndofunctor C).obj ((𝟭 (Lift C)).obj E)).A = T.obj E.A)
    (rfl : (liftT₂.obj E).A = T₂.obj E.A)
    (rfl : ((𝟭 (Lift C)).obj E).A = E.A)
    (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_)
    (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_)
    (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_) (eq_conj_eqToHom rfl rfl ?_)
    (eq_conj_eqToHom rfl rfl ?_)
  all_goals dsimp only [liftπ₀, liftπ₁, liftP, liftZero, liftℓ, liftAdd, liftT₂, tangentEndofunctor]
  all_goals rfl

/-- The induced tangent category structure on `Lift C`, with tangent endofunctor
`tangentEndofunctor C` and structure maps lifted pointwise from `C`. -/
@[expose, instance_reducible]
noncomputable def instTangentCategory : TangentCategory (Lift C) where
  T := tangentEndofunctor C
  p :=
    { app := fun E ↦ { f := p.app E.A, h := by exact liftP_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (p.naturality φ.f) }
  zero :=
    { app := fun E ↦ { f := zero.app E.A, h := by exact liftZero_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (zero.naturality φ.f) }
  T₂ :=
    { obj := fun E ↦
        { A := T₂.obj E.A
          a := (preserves_T₂_one E.A).lift
            (π₀.app E.A ≫ T.map E.a ≫ c.app E.A)
            (π₁.app E.A ≫ T.map E.a ≫ c.app E.A) (by exact liftT₂_cond E)
          coassoc := by exact liftT₂_obj_coassoc E }
      map := fun φ ↦ { f := T₂.map φ.f, h := by exact liftT₂_map_h φ }
      map_id := fun E ↦ WeakComonad.Coalgebra.Hom.ext (T₂.map_id E.A)
      map_comp := fun φ ψ ↦ WeakComonad.Coalgebra.Hom.ext (T₂.map_comp φ.f ψ.f) }
  π₀ :=
    { app := fun E ↦ { f := π₀.app E.A, h := by exact liftπ₀_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (π₀.naturality φ.f) }
  π₁ :=
    { app := fun E ↦ { f := π₁.app E.A, h := by exact liftπ₁_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (π₁.naturality φ.f) }
  isPullback_T₂ := by exact lift_isPullback_T₂
  add :=
    { app := fun E ↦ { f := add.app E.A, h := by exact liftAdd_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (add.naturality φ.f) }
  ℓ :=
    { app := fun E ↦ { f := ℓ.app E.A, h := by exact liftℓ_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (ℓ.naturality φ.f) }
  c :=
    { app := fun E ↦ { f := c.app E.A, h := by exact liftC_h E }
      naturality := fun {_ _} φ ↦ WeakComonad.Coalgebra.Hom.ext (c.naturality φ.f) }
  hasWidePullback := by exact lift_hasWidePullback
  preservesWidePullback := by exact lift_preservesWidePullback
  zero_proj E := WeakComonad.Coalgebra.Hom.ext (zero_proj E.A)
  add_proj E := WeakComonad.Coalgebra.Hom.ext (add_proj E.A)
  add_comm := by exact lift_add_comm
  add_zero_id := by exact lift_add_zero_id
  add_assoc := by exact lift_add_assoc
  c_c E := WeakComonad.Coalgebra.Hom.ext (c_c E.A)
  c_yang_baxter E := WeakComonad.Coalgebra.Hom.ext (c_yang_baxter E.A)
  c_proj E := WeakComonad.Coalgebra.Hom.ext (c_proj E.A)
  zero_c E := WeakComonad.Coalgebra.Hom.ext (zero_c E.A)
  add_c := by exact lift_add_c
  ℓ_proj E := WeakComonad.Coalgebra.Hom.ext (ℓ_proj E.A)
  zero_ℓ E := WeakComonad.Coalgebra.Hom.ext (zero_ℓ E.A)
  add_ℓ := by exact lift_add_ℓ
  ℓ_coassoc E := WeakComonad.Coalgebra.Hom.ext (ℓ_coassoc E.A)
  ℓ_c E := WeakComonad.Coalgebra.Hom.ext (ℓ_c E.A)
  c_ℓ E := WeakComonad.Coalgebra.Hom.ext (c_ℓ E.A)
  isPullback_μ k E := by
    let : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 (Lift C)).obj E)
        (fun _ : Fin 2 ↦ (tangentEndofunctor C).obj E) _)
        (iter (tangentEndofunctor C) 1) := lift_preservesWidePullback 2 1 E
    exact lift_isPullback_μ k E

@[simp]
theorem instTangentCategory_T : (instTangentCategory (C := C)).T = tangentEndofunctor C := rfl

@[simp]
theorem instTangentCategory_p_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).p.app E).f = p.app E.A := rfl

@[simp]
theorem instTangentCategory_zero_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).zero.app E).f = zero.app E.A := rfl

@[simp]
theorem instTangentCategory_T₂_obj_A (E : Lift C) :
    ((instTangentCategory (C := C)).T₂.obj E).A = T₂.obj E.A := rfl

@[simp]
theorem instTangentCategory_T₂_map_f {E F : Lift C} (φ : E ⟶ F) :
    ((instTangentCategory (C := C)).T₂.map φ).f = T₂.map φ.f := rfl

@[simp]
theorem instTangentCategory_π₀_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).π₀.app E).f = π₀.app E.A := rfl

@[simp]
theorem instTangentCategory_π₁_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).π₁.app E).f = π₁.app E.A := rfl

@[simp]
theorem instTangentCategory_add_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).add.app E).f = add.app E.A := rfl

@[simp]
theorem instTangentCategory_ℓ_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).ℓ.app E).f = ℓ.app E.A := rfl

@[simp]
theorem instTangentCategory_c_app_f (E : Lift C) :
    ((instTangentCategory (C := C)).c.app E).f = c.app E.A := rfl

end TangentCategoryInstance

end Lift

end TangentFunctorAndLimits

end CategoryTheory.TangentCategory

