module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Categories with Families

This module defines Dybjer's categories with families (CwFs) over an arbitrary category `C`,
develops the derived substitution, projection, generic variable, context-extension pairing, and
context-lifting calculus, and constructs the canonical set-theoretic realization on `Type u`.

## Main declarations

* `PaperLib.CategoryTheory.CategoryWithFamilies`: Dybjer category with families over `C`,
  comprising a terminal empty context, type and term presheaves `ty : Cᵒᵖ ⥤ Type w₁` and
  `tm : ty.Elements ⥤ Type w₂`, a context extension functor `ext : ty.Elementsᵒᵖ ⥤ C`, and a
  natural comprehension equivalence `compEquiv`.
* `PaperLib.CategoryTheory.CategoryWithFamilies.Ty`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.Tm`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.substTy`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.substTm`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.extObj`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.proj`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.var`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.cons`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.liftSub`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.secSub`: context-indexed types, terms,
  substitutions, weakening projections, generic variables, substitution extension, functorial
  context lifting, and section morphisms.
* `PaperLib.CategoryTheory.CategoryWithFamilies.proj_cons`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.cons_proj_var`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.liftSub_proj`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.secSub_proj`: derived Dybjer comprehension
  equations.
* `PaperLib.CategoryTheory.typesCwF`: the canonical CwF structure on `Type u`.

## References

* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN 978-0-444-50170-7.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-- A category with families (CwF) over a category `C`, following Dybjer (1996).

Since Mathlib's `Functor.Elements ty` is covariant over `Cᵒᵖ`, its opposite `ty.Elementsᵒᵖ` is
the contravariant category of elements `∫ Ty`, so a presheaf `(∫ Ty)ᵒᵖ ⥤ Type w₂` is represented
directly as a functor `tm : ty.Elements ⥤ Type w₂` and context extension as a functor
`ext : ty.Elementsᵒᵖ ⥤ C`. -/
structure CategoryWithFamilies.{w₁, w₂, v, u} (C : Type u) [Category.{v} C] :
    Type (max u v (w₁ + 1) (w₂ + 1)) where
  /-- The empty context, which is terminal in `C`. -/
  emptyCtx : C
  /-- Proof that `emptyCtx` is terminal in `C`. -/
  isTerminalEmptyCtx : Limits.IsTerminal emptyCtx
  /-- The presheaf of semantic types `Γ ↦ Ty Γ`. -/
  ty : Cᵒᵖ ⥤ Type w₁
  /-- The presheaf of semantic terms `(Γ, A) ↦ Tm (Γ, A)`. -/
  tm : ty.Elements ⥤ Type w₂
  /-- The context extension functor `(Γ, A) ↦ Γ.A`. -/
  ext : ty.Elementsᵒᵖ ⥤ C
  /-- Comprehension equivalence `Hom(Δ, Γ.A) ≃ Σ γ : Hom(Δ, Γ), Tm(Δ, A · γ)`. -/
  compEquiv (Δ : C) (ΓA : ty.Elements) :
    (Δ ⟶ ext.obj (Opposite.op ΓA)) ≃
      Σ γ : Δ ⟶ ΓA.obj.unop, tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op ΓA.val))
  /-- Left naturality of `compEquiv` with respect to morphisms `δ : Δ' ⟶ Δ`. -/
  compEquiv_naturality_left {Δ' Δ : C} (ΓA : ty.Elements) (δ : Δ' ⟶ Δ)
      (σ : Δ ⟶ ext.obj (Opposite.op ΓA)) :
    compEquiv Δ' ΓA (δ ≫ σ) =
      ⟨δ ≫ (compEquiv Δ ΓA σ).1,
        tm.map (Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map (compEquiv Δ ΓA σ).1.op ΓA.val))
          (y := Functor.elementsMk ty (Opposite.op Δ')
            (ty.map (δ ≫ (compEquiv Δ ΓA σ).1).op ΓA.val))
          δ.op (by
            change ty.map δ.op (ty.map (compEquiv Δ ΓA σ).1.op ΓA.val) =
              ty.map (δ ≫ (compEquiv Δ ΓA σ).1).op ΓA.val
            rw [op_comp, Functor.map_comp]
            rfl)) (compEquiv Δ ΓA σ).2⟩
  /-- Right naturality of `compEquiv` with respect to morphisms `φ : ΓA ⟶ ΓA'` in
  `ty.Elements`. -/
  compEquiv_naturality_right (Δ : C) {ΓA ΓA' : ty.Elements} (φ : ΓA ⟶ ΓA')
      (σ : Δ ⟶ ext.obj (Opposite.op ΓA')) :
    compEquiv Δ ΓA (σ ≫ ext.map φ.op) =
      ⟨(compEquiv Δ ΓA' σ).1 ≫ φ.hom.unop,
        tm.map (Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map (compEquiv Δ ΓA' σ).1.op ΓA'.val))
          (y := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map ((compEquiv Δ ΓA' σ).1 ≫ φ.hom.unop).op ΓA.val))
          (𝟙 (Opposite.op Δ)) (by
            have hφ : ty.map φ.hom ΓA.val = ΓA'.val := φ.map_val
            change ty.map (𝟙 (Opposite.op Δ))
                (ty.map (compEquiv Δ ΓA' σ).1.op ΓA'.val) =
              ty.map ((compEquiv Δ ΓA' σ).1 ≫ φ.hom.unop).op ΓA.val
            rw [Functor.map_id, types_id_apply, op_comp, Quiver.Hom.op_unop,
              Functor.map_comp, types_comp_apply, hφ])) (compEquiv Δ ΓA' σ).2⟩

namespace CategoryWithFamilies

section API

universe w₁ w₂ v u

variable {C : Type u} [Category.{v} C] (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)

/-- Types in context `Γ : C`. -/
abbrev Ty (Γ : C) : Type w₁ := cwf.ty.obj (Opposite.op Γ)

/-- Terms of type `A : cwf.Ty Γ` in context `Γ : C`. -/
abbrev Tm (Γ : C) (A : cwf.Ty Γ) : Type w₂ :=
  cwf.tm.obj (Functor.elementsMk cwf.ty (Opposite.op Γ) A)

/-- Type substitution `A[γ]` along a context morphism `γ : Δ ⟶ Γ`. -/
abbrev substTy {Δ Γ : C} (A : cwf.Ty Γ) (γ : Δ ⟶ Γ) : cwf.Ty Δ :=
  cwf.ty.map γ.op A

/-- Transport a term across an equality of types in the same context. -/
@[expose] def castTm {Γ : C} {A B : cwf.Ty Γ} (h : A = B) (t : cwf.Tm Γ A) : cwf.Tm Γ B :=
  h ▸ t

/-- Explicit definition of `castTm`. -/
lemma castTm_def {Γ : C} {A B : cwf.Ty Γ} (h : A = B) (t : cwf.Tm Γ A) :
    cwf.castTm h t = h ▸ t := rfl

@[simp, grind =]
lemma castTm_rfl {Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) :
    cwf.castTm rfl t = t := rfl

@[simp, grind =]
lemma castTm_trans {Γ : C} {A B D : cwf.Ty Γ} (h₁ : A = B) (h₂ : B = D) (t : cwf.Tm Γ A) :
    cwf.castTm h₂ (cwf.castTm h₁ t) = cwf.castTm (h₁.trans h₂) t := by
  subst h₁ h₂
  rfl

/-- Term substitution `t[γ]` along a context morphism `γ : Δ ⟶ Γ`. -/
@[expose] def substTm {Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    cwf.Tm Δ (cwf.substTy A γ) :=
  cwf.tm.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
    (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl) t

/-- Explicit definition of `substTm`. -/
lemma substTm_def {Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    cwf.substTm t γ =
      cwf.tm.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
        (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl) t := rfl

@[simp, grind =]
lemma substTy_id {Γ : C} (A : cwf.Ty Γ) : cwf.substTy A (𝟙 Γ) = A := by
  change cwf.ty.map (𝟙 (Opposite.op Γ)) A = A
  simp

@[simp, grind =]
lemma substTy_comp {Θ Δ Γ : C} (A : cwf.Ty Γ) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    cwf.substTy A (δ ≫ γ) = cwf.substTy (cwf.substTy A γ) δ := by
  change cwf.ty.map (γ.op ≫ δ.op) A = cwf.ty.map δ.op (cwf.ty.map γ.op A)
  rw [Functor.map_comp]
  rfl

private lemma castTm_eq_of_heq {Γ : C} {A B : cwf.Ty Γ} (h : A = B) {t : cwf.Tm Γ A}
    {u : cwf.Tm Γ B} (hheq : HEq t u) : cwf.castTm h t = u := by
  subst h
  exact eq_of_heq hheq

private lemma heq_castTm {Γ : C} {A B : cwf.Ty Γ} (h : A = B) (t : cwf.Tm Γ A) :
    HEq t (cwf.castTm h t) := by
  subst h
  rfl

private lemma heq_tm_map {Γ Δ : C} {A : cwf.Ty Γ} {B₁ B₂ : cwf.Ty Δ} (hb : B₁ = B₂)
    (e₁ : Functor.elementsMk cwf.ty (Opposite.op Γ) A ⟶
      Functor.elementsMk cwf.ty (Opposite.op Δ) B₁)
    (e₂ : Functor.elementsMk cwf.ty (Opposite.op Γ) A ⟶
      Functor.elementsMk cwf.ty (Opposite.op Δ) B₂)
    (he : e₁.hom = e₂.hom) (t : cwf.Tm Γ A) :
    HEq (cwf.tm.map e₁ t) (cwf.tm.map e₂ t) := by
  subst hb
  have : e₁ = e₂ := Functor.Elements.hom_ext he
  subst this
  rfl

@[simp, grind =]
lemma substTm_id {Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) :
    cwf.castTm (cwf.substTy_id A) (cwf.substTm t (𝟙 Γ)) = t := by
  refine cwf.castTm_eq_of_heq _ ?_
  have heq := cwf.heq_tm_map (cwf.substTy_id A)
    (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
      (y := Functor.elementsMk cwf.ty (Opposite.op Γ) (cwf.substTy A (𝟙 Γ))) (𝟙 Γ).op rfl)
    (𝟙 (Functor.elementsMk cwf.ty (Opposite.op Γ) A)) rfl t
  simpa [substTm_def] using heq

lemma substTm_comp {Θ Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    cwf.castTm (cwf.substTy_comp A δ γ) (cwf.substTm t (δ ≫ γ)) =
      cwf.substTm (cwf.substTm t γ) δ := by
  refine cwf.castTm_eq_of_heq _ ?_
  let e₁ : Functor.elementsMk cwf.ty (Opposite.op Γ) A ⟶
      Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy A (δ ≫ γ)) :=
    Functor.Elements.homMk (δ ≫ γ).op rfl
  let e₂ : Functor.elementsMk cwf.ty (Opposite.op Γ) A ⟶
      Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy (cwf.substTy A γ) δ) :=
    Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl ≫
    Functor.Elements.homMk
      (x := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ))
      (y := Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy (cwf.substTy A γ) δ))
      δ.op rfl
  have he : e₁.hom = e₂.hom := op_comp
  have heq := cwf.heq_tm_map (cwf.substTy_comp A δ γ) e₁ e₂ he t
  simpa [substTm_def, e₁, e₂, Functor.map_comp] using heq

/-- Extended context `Γ.A`. -/
abbrev extObj (Γ : C) (A : cwf.Ty Γ) : C :=
  cwf.ext.obj (Opposite.op (Functor.elementsMk cwf.ty (Opposite.op Γ) A))

/-- Canonical weakening projection `p : Γ.A ⟶ Γ`. -/
@[expose] def proj (Γ : C) (A : cwf.Ty Γ) : cwf.extObj Γ A ⟶ Γ :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).1

/-- Explicit definition of `proj`. -/
lemma proj_def (Γ : C) (A : cwf.Ty Γ) :
    cwf.proj Γ A =
      (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).1 :=
  rfl

/-- Generic variable term `q : Tm (Γ.A) (A[p])`. -/
@[expose] def var (Γ : C) (A : cwf.Ty Γ) :
    cwf.Tm (cwf.extObj Γ A) (cwf.substTy A (cwf.proj Γ A)) :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).2

/-- Explicit definition of `var`. -/
lemma var_def (Γ : C) (A : cwf.Ty Γ) :
    cwf.var Γ A =
      (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).2 :=
  rfl

/-- Substitution extension `⟨γ, t⟩ : Δ ⟶ Γ.A`. -/
@[expose] def cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    Δ ⟶ cwf.extObj Γ A :=
  (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).symm ⟨γ, t⟩

/-- Explicit definition of `cons`. -/
lemma cons_def {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.cons γ t =
      (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).symm ⟨γ, t⟩ := rfl

@[simp, grind =]
lemma compEquiv_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) = ⟨γ, t⟩ :=
  (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).apply_symm_apply ⟨γ, t⟩

@[simp, grind =]
lemma proj_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.cons γ t ≫ cwf.proj Γ A = γ := by
  have hnat := cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) (𝟙 _)
  rw [Category.comp_id, cwf.compEquiv_cons] at hnat
  exact congrArg Sigma.fst hnat.symm

lemma var_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.castTm (by rw [← cwf.substTy_comp, cwf.proj_cons])
      (cwf.substTm (cwf.var Γ A) (cwf.cons γ t)) = t := by
  have hnat := cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) (𝟙 _)
  rw [Category.comp_id, cwf.compEquiv_cons] at hnat
  have hsnd := (Sigma.ext_iff.mp hnat).2
  refine cwf.castTm_eq_of_heq _ ?_
  have heq := cwf.heq_tm_map
    (show cwf.substTy (cwf.substTy A (cwf.proj Γ A)) (cwf.cons γ t) =
        cwf.substTy A (cwf.cons γ t ≫ cwf.proj Γ A) from
      (cwf.substTy_comp A (cwf.cons γ t) (cwf.proj Γ A)).symm)
    (Functor.Elements.homMk
      (x := Functor.elementsMk cwf.ty (Opposite.op (cwf.extObj Γ A))
        (cwf.substTy A (cwf.proj Γ A)))
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ)
        (cwf.substTy (cwf.substTy A (cwf.proj Γ A)) (cwf.cons γ t)))
      (cwf.cons γ t).op rfl)
    (Functor.Elements.homMk
      (x := Functor.elementsMk cwf.ty (Opposite.op (cwf.extObj Γ A))
        (cwf.substTy A (cwf.proj Γ A)))
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ)
        (cwf.substTy A (cwf.cons γ t ≫ cwf.proj Γ A)))
      (cwf.cons γ t).op (by
        change cwf.substTy (cwf.substTy A (cwf.proj Γ A)) (cwf.cons γ t) =
          cwf.substTy A (cwf.cons γ t ≫ cwf.proj Γ A)
        rw [← cwf.substTy_comp]))
    rfl (cwf.var Γ A)
  exact heq.trans hsnd.symm

@[simp, grind =]
lemma cons_proj_var (Γ : C) (A : cwf.Ty Γ) :
    cwf.cons (cwf.proj Γ A) (cwf.var Γ A) = 𝟙 (cwf.extObj Γ A) :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).symm_apply_apply
    (𝟙 _)

lemma comp_cons {Θ Δ Γ : C} {A : cwf.Ty Γ} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (t : cwf.Tm Δ (cwf.substTy A γ)) :
    δ ≫ cwf.cons γ t = cwf.cons (δ ≫ γ) (cwf.castTm (cwf.substTy_comp A δ γ).symm
      (cwf.substTm t δ)) := by
  apply (cwf.compEquiv Θ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).injective
  rw [cwf.compEquiv_cons, cwf.compEquiv_naturality_left]
  have aux : ∀ (p : Σ γ' : Δ ⟶ Γ, cwf.Tm Δ (cwf.substTy A γ'))
      (_hp : p = ⟨γ, t⟩),
      (⟨δ ≫ p.1, cwf.tm.map (Functor.Elements.homMk
        (x := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A p.1))
        (y := Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy A (δ ≫ p.1)))
        δ.op (by
          change cwf.substTy (cwf.substTy A p.1) δ = cwf.substTy A (δ ≫ p.1)
          rw [← cwf.substTy_comp])) p.2⟩ :
        Σ γ'' : Θ ⟶ Γ, cwf.Tm Θ (cwf.substTy A γ'')) =
      ⟨δ ≫ γ, cwf.castTm (cwf.substTy_comp A δ γ).symm (cwf.substTm t δ)⟩ := by
    rintro p rfl
    refine Sigma.ext rfl ?_
    have heq := cwf.heq_tm_map (cwf.substTy_comp A δ γ)
      (Functor.Elements.homMk
        (x := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ))
        (y := Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy A (δ ≫ γ)))
        δ.op (by
          change cwf.substTy (cwf.substTy A γ) δ = cwf.substTy A (δ ≫ γ)
          rw [cwf.substTy_comp]))
      (Functor.Elements.homMk
        (x := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ))
        (y := Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.substTy (cwf.substTy A γ) δ))
        δ.op rfl)
      rfl t
    exact heq.trans (cwf.heq_castTm (cwf.substTy_comp A δ γ).symm (cwf.substTm t δ))
  exact aux _ (cwf.compEquiv_cons γ t)

/-- Weakening/lifting of a context morphism `γ : Δ ⟶ Γ` across a type `A : Ty Γ`,
`γ^+ : Δ.(A[γ]) ⟶ Γ.A`. -/
@[expose] def liftSub {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.extObj Δ (cwf.substTy A γ) ⟶ cwf.extObj Γ A :=
  cwf.ext.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
    (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl).op

/-- Explicit definition of `liftSub`. -/
lemma liftSub_def {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub γ A =
      cwf.ext.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
        (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl).op := rfl

@[simp, grind =]
lemma liftSub_id {Γ : C} (A : cwf.Ty Γ) :
    cwf.liftSub (𝟙 Γ) A =
      cwf.ext.map (eqToHom (congrArg (fun B ↦ Functor.elementsMk cwf.ty (Opposite.op Γ) B)
        (cwf.substTy_id A).symm)).op := by
  dsimp [liftSub]
  congr 2
  apply Functor.Elements.hom_ext
  have heqTo : ∀ {E₁ E₂ : cwf.ty.Elements} (h : E₁ = E₂),
      (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
    rintro E₁ _ rfl
    rfl
  rw [heqTo]
  rfl

lemma liftSub_proj {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub γ A ≫ cwf.proj Γ A = cwf.proj Δ (cwf.substTy A γ) ≫ γ := by
  have hnat := cwf.compEquiv_naturality_right (cwf.extObj Δ (cwf.substTy A γ))
    (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl)
    (𝟙 _)
  rw [Category.id_comp] at hnat
  have h1 := congrArg Sigma.fst hnat
  exact (congrArg Sigma.fst (cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.liftSub γ A) (𝟙 _))).symm.trans
    (by simpa [proj_def, liftSub_def] using h1)

/-- Section substitution `⟨𝟙 Γ, a⟩ : Γ ⟶ Γ.A` associated to a term `a : Tm Γ A`. -/
@[expose] def secSub {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) : Γ ⟶ cwf.extObj Γ A :=
  cwf.cons (𝟙 Γ) (cwf.castTm (cwf.substTy_id A).symm a)

/-- Explicit definition of `secSub`. -/
lemma secSub_def {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.secSub a = cwf.cons (𝟙 Γ) (cwf.castTm (cwf.substTy_id A).symm a) := rfl

@[simp, grind =]
lemma secSub_proj {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.secSub a ≫ cwf.proj Γ A = 𝟙 Γ :=
  cwf.proj_cons (𝟙 Γ) _

end API

end CategoryWithFamilies

section TypeModel

universe u

/-- Presheaf of type families over `Type u`. -/
@[expose] def typesTy : (Type u)ᵒᵖ ⥤ Type (u + 1) where
  obj Γ := Γ.unop → Type u
  map γ := ↾fun A x ↦ A (γ.unop x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Presheaf of dependent term sections over `typesTy`. -/
@[expose] def typesTm : typesTy.{u}.Elements ⥤ Type u where
  obj ΓA := ∀ x : ΓA.obj.unop, ΓA.val x
  map φ := ↾fun t x ↦ cast (congrFun φ.map_val x) (t (φ.hom.unop x))
  map_id _ := by ext t x; rfl
  map_comp _ _ := by
    ext t x
    dsimp
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

/-- Context extension functor `(Γ, A) ↦ Σ x : Γ, A x` on `Type u`. -/
@[expose] def typesExt : typesTy.{u}.Elementsᵒᵖ ⥤ Type u where
  obj ΓA := Σ x : ΓA.unop.obj.unop, ΓA.unop.val x
  map φ := ↾fun p ↦ ⟨φ.unop.hom.unop p.1, cast (congrFun φ.unop.map_val p.1).symm p.2⟩
  map_id _ := by
    ext p
    · rfl
    · dsimp
      exact cast_heq _ _
  map_comp _ _ := by
    ext p
    · rfl
    · dsimp
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm

/-- The canonical category with families structure on `Type u`, where types in context `Γ` are
families `Γ → Type u`, terms are dependent sections `(x : Γ) → A x`, and context extension is
the dependent sum `(x : Γ) × A x`. -/
@[expose, simps! emptyCtx isTerminalEmptyCtx compEquiv_apply compEquiv_symm_apply]
def typesCwF : CategoryWithFamilies.{u + 1, u, u, u + 1} (Type u) where
  emptyCtx := PUnit.{u + 1}
  isTerminalEmptyCtx :=
    Limits.IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit) fun _ _ ↦ by ext x
  ty := typesTy
  tm := typesTm
  ext := typesExt
  compEquiv Δ ΓA :=
    { toFun := fun σ ↦ ⟨↾fun d ↦ (σ d).1, fun d ↦ (σ d).2⟩
      invFun := fun p ↦ ↾fun d ↦ ⟨p.1 d, p.2 d⟩
      left_inv := fun σ ↦ by ext d; rfl
      right_inv := fun _ ↦ rfl }
  compEquiv_naturality_left _ _ _ := rfl
  compEquiv_naturality_right Δ ΓA ΓA' φ σ := by
    refine Sigma.ext rfl ?_
    have hfun : ∀ (F G : Δ → Type u) (h : ∀ d, F d = G d) (f : ∀ d, F d)
        (g : ∀ d, G d) (_hg : ∀ d, HEq (f d) (g d)), HEq g (fun d ↦ cast (h d) (f d)) := by
      rintro F G h f g hg
      have heqFG : F = G := funext h
      subst heqFG
      have hfg : f = g := funext fun d ↦ eq_of_heq (hg d)
      subst hfg
      rfl
    exact hfun _ _ _ _ _ fun d ↦ (cast_heq _ _).symm

end TypeModel

end PaperLib.CategoryTheory
