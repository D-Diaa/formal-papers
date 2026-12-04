module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Presheaf Natural Models of Dependent Type Theory

This module formalizes Awodey's presheaf natural models of Martin-Löf dependent type theory over an
arbitrary category `J`, represented as morphisms `tp : tmObj ⟶ tyObj` in `Jᵒᵖ ⥤ Type w` equipped
with canonical pointwise pullback comprehension. Because semantic types in context `Γ` are presheaf
morphisms `Γ ⟶ tyObj` and semantic terms are over-morphisms `{ val : Γ ⟶ tmObj // val ≫ tp = A }`,
substitution associativity, identity substitution, and Dybjer's comprehension equations hold
strictly by morphism composition, eliminating dependent cast coherence overhead.

## Main declarations

* `PaperLib.CategoryTheory.ptPsh`, `PaperLib.CategoryTheory.toPtPsh`,
  `PaperLib.CategoryTheory.isTerminalPtPsh`: canonical terminal presheaf over `J`.
* `PaperLib.CategoryTheory.NaturalCwF`: presheaf natural model `(tyObj, tmObj, tp)` over
  `Jᵒᵖ ⥤ Type w`.
* `PaperLib.CategoryTheory.NaturalCwF.Ty`, `PaperLib.CategoryTheory.NaturalCwF.Tm`,
  `PaperLib.CategoryTheory.NaturalCwF.ext`, `PaperLib.CategoryTheory.NaturalCwF.proj`,
  `PaperLib.CategoryTheory.NaturalCwF.var`, `PaperLib.CategoryTheory.NaturalCwF.cons`,
  `PaperLib.CategoryTheory.NaturalCwF.sec`, `PaperLib.CategoryTheory.NaturalCwF.liftSub`:
  context-indexed types, terms, pointwise pullback comprehension, projections, generic variables,
  pairings, sections, and weakened context morphisms.
* `PaperLib.CategoryTheory.NaturalCwF.isPullback_ext`,
  `PaperLib.CategoryTheory.NaturalCwF.toCwF`: pullback square verification for context extension
  and canonical conversion to `CategoryWithFamilies`.
* `PaperLib.CategoryTheory.NaturalCwF.PiStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.SigmaStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.IdFormation`,
  `PaperLib.CategoryTheory.NaturalCwF.IdStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.EmptyStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.UnitStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.BoolFormation`,
  `PaperLib.CategoryTheory.NaturalCwF.BoolStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.CoprodFormation`,
  `PaperLib.CategoryTheory.NaturalCwF.CoprodStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.NatFormation`,
  `PaperLib.CategoryTheory.NaturalCwF.NatIndStructure`: intensional Martin-Löf type-theoretic
  connectives on a presheaf natural model.

## References

* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268.
* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN 978-0-444-50170-7.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v₁ v₂

section PresheafTerminal

variable (J : Type v₁) [Category.{v₂} J]

/-- Canonical terminal presheaf over `J`, assigning `PUnit.{w + 1}` to every object. -/
@[expose]
def ptPsh : Jᵒᵖ ⥤ Type w where
  obj _ := PUnit.{w + 1}
  map _ := 𝟙 (PUnit.{w + 1})

/-- Canonical terminal morphism from any presheaf `Γ` into `ptPsh J`. -/
@[expose]
def toPtPsh {J : Type v₁} [Category.{v₂} J] (Γ : Jᵒᵖ ⥤ Type w) : Γ ⟶ ptPsh.{w} J where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit

@[simp, grind =]
lemma toPtPsh_app {J : Type v₁} [Category.{v₂} J] (Γ : Jᵒᵖ ⥤ Type w) (j : Jᵒᵖ) (x : Γ.obj j) :
    (toPtPsh Γ).app j x = PUnit.unit :=
  rfl

@[simp, grind =]
lemma comp_toPtPsh {J : Type v₁} [Category.{v₂} J] {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    σ ≫ toPtPsh Γ = toPtPsh Δ := by
  ext j x
  rfl

/-- Unique-morphism structure into `ptPsh J`. -/
@[expose, instance_reducible]
def uniqueHomToPtPsh {J : Type v₁} [Category.{v₂} J] (Γ : Jᵒᵖ ⥤ Type w) :
    Unique (Γ ⟶ ptPsh.{w} J) where
  default := toPtPsh Γ
  uniq f := by
    ext j x
    dsimp [ptPsh]

/-- Proof that `ptPsh J` is terminal in `Jᵒᵖ ⥤ Type w`. -/
@[expose]
def isTerminalPtPsh : Limits.IsTerminal (ptPsh.{w} J) :=
  Limits.IsTerminal.ofUniqueHom toPtPsh fun _ f ↦ (uniqueHomToPtPsh _).uniq f

/-- Pointwise evaluation congruence for an equality of presheaf morphisms. -/
lemma congr_app_elem {J : Type v₁} [Category.{v₂} J] {F G : Jᵒᵖ ⥤ Type w}
    {α β : F ⟶ G} (h : α = β) (j : Jᵒᵖ) (x : F.obj j) :
    α.app j x = β.app j x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h j) x

end PresheafTerminal

/-- An Awodey natural model over `Jᵒᵖ ⥤ Type w`, consisting of presheaves of semantic types
`tyObj` and semantic terms `tmObj` linked by a typing projection `tp : tmObj ⟶ tyObj`. -/
structure NaturalCwF (J : Type v₁) [Category.{v₂} J] :
    Type (max v₁ v₂ (w + 1)) where
  /-- Presheaf of semantic types. -/
  tyObj : Jᵒᵖ ⥤ Type w
  /-- Presheaf of semantic terms. -/
  tmObj : Jᵒᵖ ⥤ Type w
  /-- Typing projection morphism `tmObj ⟶ tyObj`. -/
  tp : tmObj ⟶ tyObj

namespace NaturalCwF

section Core

variable {J : Type v₁} [Category.{v₂} J] (M : NaturalCwF.{w, v₁, v₂} J)

/-- Semantic types in context `Γ : Jᵒᵖ ⥤ Type w`. -/
abbrev Ty (Γ : Jᵒᵖ ⥤ Type w) : Type (max v₁ w) :=
  Γ ⟶ M.tyObj

/-- Substitution (weakening) of a semantic type `A : M.Ty Γ` along `σ : Δ ⟶ Γ`. -/
abbrev wkTy {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) : M.Ty Δ :=
  σ ≫ A

lemma wkTy_id {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.wkTy (𝟙 Γ) A = A :=
  Category.id_comp A

lemma wkTy_comp {Ε Δ Γ : Jᵒᵖ ⥤ Type w} (τ : Ε ⟶ Δ) (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy (τ ≫ σ) A = M.wkTy τ (M.wkTy σ A) :=
  Category.assoc τ σ A

/-- Semantic terms of type `A : M.Ty Γ` in context `Γ`, represented as presheaf morphisms
`val : Γ ⟶ M.tmObj` over `A`. -/
@[ext]
structure Tm (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) : Type (max v₁ w) where
  /-- Underlying morphism into `M.tmObj`. -/
  val : Γ ⟶ M.tmObj
  /-- Typing equation `val ≫ M.tp = A`. -/
  over : val ≫ M.tp = A

/-- Transport a semantic term across a propositional equality of semantic types without changing
its underlying morphism `val`. -/
@[expose]
def Tm.cast {M : NaturalCwF.{w, v₁, v₂} J} {Γ : Jᵒᵖ ⥤ Type w} {A A' : M.Ty Γ}
    (h : A = A') (t : M.Tm Γ A) : M.Tm Γ A' where
  val := t.val
  over := t.over.trans h

@[simp, grind =]
lemma Tm.cast_val {M : NaturalCwF.{w, v₁, v₂} J} {Γ : Jᵒᵖ ⥤ Type w} {A A' : M.Ty Γ}
    (h : A = A') (t : M.Tm Γ A) : (t.cast h).val = t.val :=
  rfl

@[simp, grind =]
lemma Tm.cast_rfl {M : NaturalCwF.{w, v₁, v₂} J} {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    (h : A = A) (t : M.Tm Γ A) : t.cast h = t :=
  rfl

@[simp, grind =]
lemma Tm.cast_cast {M : NaturalCwF.{w, v₁, v₂} J} {Γ : Jᵒᵖ ⥤ Type w} {A A' A'' : M.Ty Γ}
    (h₁ : A = A') (h₂ : A' = A'') (t : M.Tm Γ A) :
    (t.cast h₁).cast h₂ = t.cast (h₁.trans h₂) :=
  rfl

/-- Substitution (weakening) of a semantic term `t : M.Tm Γ A` along `σ : Δ ⟶ Γ`. -/
@[expose]
def Tm.wk {M : NaturalCwF.{w, v₁, v₂} J} {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (t : M.Tm Γ A) : M.Tm Δ (M.wkTy σ A) where
  val := σ ≫ t.val
  over := by rw [Category.assoc, t.over]

@[simp, grind =]
lemma Tm.wk_val {M : NaturalCwF.{w, v₁, v₂} J} {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (t : M.Tm Γ A) : (t.wk σ).val = σ ≫ t.val :=
  rfl

lemma Tm.wk_id {M : NaturalCwF.{w, v₁, v₂} J} {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    (t : M.Tm Γ A) : (t.wk (𝟙 Γ)).cast (M.wkTy_id A) = t := by
  ext1
  exact Category.id_comp t.val

lemma Tm.wk_comp {M : NaturalCwF.{w, v₁, v₂} J} {Ε Δ Γ : Jᵒᵖ ⥤ Type w}
    (τ : Ε ⟶ Δ) (σ : Δ ⟶ Γ) {A : M.Ty Γ} (t : M.Tm Γ A) :
    (t.wk (τ ≫ σ)).cast (M.wkTy_comp τ σ A) = (t.wk σ).wk τ := by
  ext1
  exact Category.assoc τ σ t.val

@[simp, grind =]
lemma Tm.cast_wk {M : NaturalCwF.{w, v₁, v₂} J} {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A A' : M.Ty Γ} (h : A = A') (t : M.Tm Γ A) :
    (t.cast h).wk σ = (t.wk σ).cast (congrArg (σ ≫ ·) h) :=
  rfl

/-- Pointwise fibered product elements of the extended context `Γ.A` at stage `j : Jᵒᵖ`. -/
@[ext]
structure ExtElem (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) (j : Jᵒᵖ) : Type w where
  /-- Base context element in `Γ.obj j`. -/
  base : Γ.obj j
  /-- Fiber term element in `M.tmObj.obj j`. -/
  fiber : M.tmObj.obj j
  /-- Fibered product equation `A.app j base = M.tp.app j fiber`. -/
  eq_tp : A.app j base = M.tp.app j fiber

/-- Pointwise pullback comprehension functor `Γ.A : Jᵒᵖ ⥤ Type w`. -/
@[expose]
def ext (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) : Jᵒᵖ ⥤ Type w where
  obj j := M.ExtElem Γ A j
  map {j j'} φ := TypeCat.ofHom fun p ↦
    { base := Γ.map φ p.base
      fiber := M.tmObj.map φ p.fiber
      eq_tp := by
        have hA := ConcreteCategory.congr_hom (A.naturality φ) p.base
        have htp := ConcreteCategory.congr_hom (M.tp.naturality φ) p.fiber
        dsimp at hA htp
        rw [hA, p.eq_tp, ← htp] }
  map_id j := by
    ext p
    · exact ConcreteCategory.congr_hom (Γ.map_id j) p.base
    · exact ConcreteCategory.congr_hom (M.tmObj.map_id j) p.fiber
  map_comp {i j k} φ ψ := by
    ext p
    · exact ConcreteCategory.congr_hom (Γ.map_comp φ ψ) p.base
    · exact ConcreteCategory.congr_hom (M.tmObj.map_comp φ ψ) p.fiber

/-- Weakening projection `proj Γ A : M.ext Γ A ⟶ Γ`. -/
@[expose]
def proj (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) : M.ext Γ A ⟶ Γ where
  app _ := TypeCat.ofHom fun p ↦ p.base

/-- Generic variable `var Γ A : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) A)`. -/
@[expose]
def var (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) :
    M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) A) where
  val := { app := fun _ ↦ TypeCat.ofHom fun p ↦ p.fiber }
  over := by
    ext j p
    exact p.eq_tp.symm

/-- Context morphism extension `⟨σ, a⟩ : Δ ⟶ M.ext Γ A`. -/
@[expose]
def cons {Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    Δ ⟶ M.ext Γ A where
  app j := TypeCat.ofHom fun d ↦
    { base := σ.app j d
      fiber := a.val.app j d
      eq_tp := (congr_app_elem a.over j d).symm }
  naturality {X Y} f := by
    ext d
    refine ExtElem.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (σ.naturality f) d
    · exact ConcreteCategory.congr_hom (a.val.naturality f) d

/-- Two morphisms into `M.ext Γ A` are equal iff their compositions with `proj` and `var` agree. -/
lemma ext_hom {Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {f g : Δ ⟶ M.ext Γ A}
    (hbase : f ≫ M.proj Γ A = g ≫ M.proj Γ A)
    (hval : f ≫ (M.var Γ A).val = g ≫ (M.var Γ A).val) :
    f = g := by
  ext j d
  exact ExtElem.ext (congr_app_elem hbase j d) (congr_app_elem hval j d)

@[reassoc (attr := simp), grind =]
lemma proj_cons {Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    M.cons σ a ≫ M.proj Γ A = σ := by
  ext j d
  rfl

@[reassoc (attr := simp), grind =]
lemma var_cons_val {Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    M.cons σ a ≫ (M.var Γ A).val = a.val := by
  ext j d
  rfl

@[simp, grind =]
lemma var_cons {Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    ((M.var Γ A).wk (M.cons σ a)).cast (by rw [← M.wkTy_comp, M.proj_cons]) = a := by
  ext1
  exact M.var_cons_val σ a

@[simp, grind =]
lemma cons_proj_var (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) :
    M.cons (M.proj Γ A) (M.var Γ A) = 𝟙 (M.ext Γ A) := by
  ext j p; rfl

lemma comp_cons {Ε Δ Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (τ : Ε ⟶ Δ) (σ : Δ ⟶ Γ)
    (a : M.Tm Δ (M.wkTy σ A)) :
    τ ≫ M.cons σ a = M.cons (τ ≫ σ) ((a.wk τ).cast (M.wkTy_comp τ σ A).symm) := by
  ext j e; rfl

/-- Section morphism `⟨𝟙 Γ, a⟩ : Γ ⟶ M.ext Γ A` associated to a term `a : M.Tm Γ A`. -/
@[expose]
def sec {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) : Γ ⟶ M.ext Γ A :=
  M.cons (𝟙 Γ) (a.cast (M.wkTy_id A).symm)

@[reassoc (attr := simp), grind =]
lemma sec_proj {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.sec a ≫ M.proj Γ A = 𝟙 Γ :=
  M.proj_cons (𝟙 Γ) _

@[reassoc (attr := simp), grind =]
lemma sec_var_val {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.sec a ≫ (M.var Γ A).val = a.val :=
  M.var_cons_val (𝟙 Γ) _

/-- Functorial lifting `σ^+ : M.ext Δ (M.wkTy σ A) ⟶ M.ext Γ A` of `σ : Δ ⟶ Γ`. -/
@[expose]
def liftSub {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.ext Δ (M.wkTy σ A) ⟶ M.ext Γ A :=
  M.cons (M.proj Δ (M.wkTy σ A) ≫ σ)
    ((M.var Δ (M.wkTy σ A)).cast (M.wkTy_comp (M.proj Δ (M.wkTy σ A)) σ A).symm)

@[reassoc (attr := simp), grind =]
lemma liftSub_proj {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.liftSub σ A ≫ M.proj Γ A = M.proj Δ (M.wkTy σ A) ≫ σ :=
  M.proj_cons _ _

@[reassoc (attr := simp), grind =]
lemma liftSub_var_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.liftSub σ A ≫ (M.var Γ A).val = (M.var Δ (M.wkTy σ A)).val :=
  M.var_cons_val _ _

@[reassoc (attr := simp), grind =]
lemma sec_liftSub {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.sec (a.wk σ) ≫ M.liftSub σ A = σ ≫ M.sec a := by
  ext j d; rfl

@[simp, grind =]
lemma liftSub_id {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) :
    M.liftSub (𝟙 Γ) A =
      M.cons (M.proj Γ (M.wkTy (𝟙 Γ) A))
        ((M.var Γ (M.wkTy (𝟙 Γ) A)).cast (by rw [M.wkTy_id])) := by
  ext j p; rfl

lemma wkTy_sec_proj {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) (B : M.Ty Γ) :
    M.wkTy (M.sec a) (M.wkTy (M.proj Γ A) B) = B := by
  change M.sec a ≫ M.proj Γ A ≫ B = B
  rw [← Category.assoc, M.sec_proj, Category.id_comp]

lemma wkTy_liftSub_proj {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy (M.liftSub σ A) (M.wkTy (M.proj Γ A) B) =
      M.wkTy (M.proj Δ (M.wkTy σ A)) (M.wkTy σ B) := by
  change M.liftSub σ A ≫ M.proj Γ A ≫ B = M.proj Δ (σ ≫ A) ≫ σ ≫ B
  rw [← Category.assoc, M.liftSub_proj, Category.assoc]

lemma wkTy_sec_liftSub {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ}
    (a : M.Tm Γ A) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (M.wkTy (M.sec a) B) =
      M.wkTy (M.sec (a.wk σ)) (M.wkTy (M.liftSub σ A) B) := by
  change σ ≫ M.sec a ≫ B = M.sec (a.wk σ) ≫ M.liftSub σ A ≫ B
  rw [← Category.assoc, ← M.sec_liftSub σ a, Category.assoc]

/-- The context comprehension square for `M.ext Γ A` is a pullback square in `Jᵒᵖ ⥤ Type w`. -/
theorem isPullback_ext (Γ : Jᵒᵖ ⥤ Type w) (A : M.Ty Γ) :
    IsPullback (M.var Γ A).val (M.proj Γ A) M.tp A := by
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (M.var Γ A).over
    (fun s ↦ M.cons s.snd ⟨s.fst, s.condition⟩)
    (fun s ↦ M.var_cons_val s.snd ⟨s.fst, s.condition⟩)
    (fun s ↦ M.proj_cons s.snd ⟨s.fst, s.condition⟩) ?_)
  intro s m hm₁ hm₂
  exact M.ext_hom
    (hm₂.trans (M.proj_cons s.snd ⟨s.fst, s.condition⟩).symm)
    (hm₁.trans (M.var_cons_val s.snd ⟨s.fst, s.condition⟩).symm)

/-- Presheaf of semantic types for `M.toCwF`. -/
abbrev cwfTy : (Jᵒᵖ ⥤ Type w)ᵒᵖ ⥤ Type (max v₁ w) where
  obj Γ := M.Ty Γ.unop
  map σ := TypeCat.ofHom fun A ↦ M.wkTy σ.unop A
  map_id _ := by ext A j x; rfl
  map_comp _ _ := by ext A j x; rfl

/-- Presheaf of semantic terms for `M.toCwF`. -/
abbrev cwfTm : M.cwfTy.Elements ⥤ Type (max v₁ w) where
  obj ΓA := M.Tm ΓA.obj.unop ΓA.val
  map φ := TypeCat.ofHom fun t ↦ (t.wk φ.hom.unop).cast φ.map_val
  map_id _ := by ext t j x; rfl
  map_comp _ _ := by ext t j x; rfl

/-- Context extension functor for `M.toCwF`. -/
abbrev cwfExt : M.cwfTy.Elementsᵒᵖ ⥤ (Jᵒᵖ ⥤ Type w) where
  obj ΓA := M.ext ΓA.unop.obj.unop ΓA.unop.val
  map {X Y} φ :=
    have h : M.wkTy φ.unop.hom.unop Y.unop.val = X.unop.val := φ.unop.map_val
    M.cons (M.proj X.unop.obj.unop X.unop.val ≫ φ.unop.hom.unop)
      ((M.var X.unop.obj.unop X.unop.val).cast
        ((congrArg (M.proj _ _ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm))
  map_id _ := by
    refine M.ext_hom ?_ ?_ <;> simp
  map_comp _ _ := by
    refine M.ext_hom ?_ ?_ <;> simp [Category.assoc]

lemma sigma_tm_ext {Δ Γ : Jᵒᵖ ⥤ Type w} {B : (Δ ⟶ Γ) → M.Ty Δ}
    {p q : Σ σ : Δ ⟶ Γ, M.Tm Δ (B σ)} (h₁ : p.1 = q.1) (h₂ : p.2.val = q.2.val) :
    p = q := by
  rcases p with ⟨σ₁, t₁⟩
  rcases q with ⟨σ₂, t₂⟩
  dsimp at h₁ h₂
  subst h₁
  congr 1
  exact Tm.ext h₂

/-- Comprehension equivalence `Hom(Δ, Γ.A) ≃ Σ γ : Hom(Δ, Γ), Tm(Δ, A[γ])` for `M.toCwF`. -/
@[expose]
def cwfCompEquiv (Δ : Jᵒᵖ ⥤ Type w) (ΓA : M.cwfTy.Elements) :
    (Δ ⟶ M.ext ΓA.obj.unop ΓA.val) ≃ Σ γ : Δ ⟶ ΓA.obj.unop, M.Tm Δ (M.wkTy γ ΓA.val) where
  toFun σ :=
    ⟨σ ≫ M.proj ΓA.obj.unop ΓA.val,
      ((M.var ΓA.obj.unop ΓA.val).wk σ).cast (M.wkTy_comp _ _ _).symm⟩
  invFun p := M.cons p.1 p.2
  left_inv σ := by ext j d; rfl
  right_inv p := M.sigma_tm_ext (M.proj_cons p.1 p.2) (M.var_cons_val p.1 p.2)

/-- Canonical Dybjer category with families induced by a presheaf natural model `M`. -/
@[expose]
def toCwF : CategoryWithFamilies (Jᵒᵖ ⥤ Type w) where
  emptyCtx := ptPsh.{w} J
  isTerminalEmptyCtx := isTerminalPtPsh.{w} J
  ty := M.cwfTy
  tm := M.cwfTm
  ext := M.cwfExt
  compEquiv := M.cwfCompEquiv
  compEquiv_naturality_left ΓA δ σ :=
    M.sigma_tm_ext
      (Category.assoc δ σ (M.proj ΓA.obj.unop ΓA.val)).symm
      (Category.assoc δ σ (M.var ΓA.obj.unop ΓA.val).val).symm
  compEquiv_naturality_right Δ ΓA ΓA' φ σ :=
    M.sigma_tm_ext
      (by
        change (σ ≫ M.cwfExt.map φ.op) ≫ M.proj _ _ = (σ ≫ M.proj _ _) ≫ φ.hom.unop
        dsimp [cwfExt]
        rw [Category.assoc, M.proj_cons, Category.assoc])
      (by
        change (σ ≫ M.cwfExt.map φ.op) ≫ (M.var _ _).val = 𝟙 Δ ≫ σ ≫ (M.var _ _).val
        dsimp [cwfExt]
        rw [Category.assoc, M.var_cons_val, Tm.cast_val, Category.id_comp])

end Core

section Connectives

variable {J : Type v₁} [Category.{v₂} J] (M : NaturalCwF.{w, v₁, v₂} J)

/-- Dependent product (`Π`-type) structure on a presheaf natural model `M`. -/
structure PiStructure where
  /-- Type formation `Π A B` in context `Γ`. -/
  pi {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) : M.Ty Γ
  /-- Substitution stability of `pi`. -/
  pi_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (pi A B) = pi (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
  /-- Currying equivalence `M.Tm Γ (pi A B) ≃ M.Tm (M.ext Γ A) B`. -/
  equiv {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.Tm Γ (pi A B) ≃ M.Tm (M.ext Γ A) B
  /-- Naturality of uncurrying (`equiv`) under context substitution `σ : Δ ⟶ Γ`. -/
  app_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (f : M.Tm Γ (pi A B)) :
    M.liftSub σ A ≫ (equiv A B f).val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((f.wk σ).cast (pi_wk σ A B))).val

namespace PiStructure

variable {M} (π : M.PiStructure)

/-- Uncurried application of `f : M.Tm Γ (π.pi A B)` in the extended context `M.ext Γ A`. -/
@[expose]
def app {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) : M.Tm (M.ext Γ A) B :=
  π.equiv A B f

/-- Lambda abstraction of `b : M.Tm (M.ext Γ A) B`. -/
@[expose]
def lam {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) : M.Tm Γ (π.pi A B) :=
  (π.equiv A B).symm b

@[simp, grind =]
lemma app_lam {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) : π.app (π.lam b) = b :=
  (π.equiv A B).apply_symm_apply b

@[simp, grind =]
lemma lam_app {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) : π.lam (π.app f) = f :=
  (π.equiv A B).symm_apply_apply f

/-- Pointwise evaluation `f(a) : M.Tm Γ (B[sec a])` at a term `a : M.Tm Γ A`. -/
@[expose]
def eval {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) (a : M.Tm Γ A) : M.Tm Γ (M.wkTy (M.sec a) B) :=
  (π.app f).wk (M.sec a)

@[simp, grind =]
lemma eval_lam {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) (a : M.Tm Γ A) :
    π.eval (π.lam b) a = b.wk (M.sec a) := by
  simp [eval]

lemma lam_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) :
    σ ≫ (π.lam b).val = (π.lam (b.wk (M.liftSub σ A))).val := by
  have h1 : (π.equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
      (((π.lam b).wk σ).cast (π.pi_wk σ A B))) = b.wk (M.liftSub σ A) := by
    ext1
    rw [← π.app_wk_val σ A B (π.lam b)]
    change M.liftSub σ A ≫ (π.app (π.lam b)).val = _
    rw [π.app_lam]
    rfl
  have h2 := congrArg (π.equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)).symm h1
  rw [(π.equiv _ _).symm_apply_apply] at h2
  exact congrArg Tm.val h2

lemma eval_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) (a : M.Tm Γ A) :
    σ ≫ (π.eval f a).val =
      (π.eval ((f.wk σ).cast (π.pi_wk σ A B)) (a.wk σ)).val := by
  change σ ≫ M.sec a ≫ (π.app f).val = M.sec (a.wk σ) ≫ (π.app _).val
  rw [← Category.assoc, ← M.sec_liftSub σ a, Category.assoc]
  exact congrArg (M.sec (a.wk σ) ≫ ·) (π.app_wk_val σ A B f)

lemma eval_val_congr {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B₁ B₂ : M.Ty (M.ext Γ A)}
    (hB : B₁ = B₂) {f₁ : M.Tm Γ (π.pi A B₁)} {f₂ : M.Tm Γ (π.pi A B₂)}
    (hf : f₁.val = f₂.val) (a : M.Tm Γ A) :
    (π.eval f₁ a).val = (π.eval f₂ a).val := by
  subst hB
  cases Tm.ext hf
  rfl

/-- Non-dependent function space `A → B` in context `Γ`. -/
abbrev arr {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.Ty Γ :=
  π.pi A (M.wkTy (M.proj Γ A) B)

lemma arr_def {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) :
    π.arr A B = π.pi A (M.wkTy (M.proj Γ A) B) :=
  rfl

lemma arr_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (π.arr A B) = π.arr (M.wkTy σ A) (M.wkTy σ B) := by
  dsimp [arr]
  rw [π.pi_wk, M.wkTy_liftSub_proj]

/-- Application `f $ a : M.Tm Γ B` of a non-dependent function `f : M.Tm Γ (π.arr A B)`. -/
@[expose]
def appArr {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    M.Tm Γ B :=
  (π.eval f a).cast (M.wkTy_sec_proj a B)

lemma appArr_val_congr {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) :
    (π.appArr f₁ a₁).val = (π.appArr f₂ a₂).val := by
  subst hA; subst hB
  cases Tm.ext hf
  cases Tm.ext ha
  rfl

lemma appArr_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    σ ≫ (π.appArr f a).val = (π.appArr ((f.wk σ).cast (π.arr_wk σ A B)) (a.wk σ)).val :=
  (π.eval_wk_val σ f a).trans (π.eval_val_congr (M.wkTy_liftSub_proj σ A B) rfl (a.wk σ))

/-- Lambda constructor for a non-dependent function `A → B`. -/
@[expose]
def lamArr {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) {B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) : M.Tm Γ (π.arr A B) :=
  π.lam b

lemma lamArr_def {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) {B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) :
    π.lamArr A b = π.lam b :=
  rfl

@[simp, grind =]
lemma app_lamArr {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) :
    π.app (π.lamArr A b) = b :=
  π.app_lam b

@[simp, grind =]
lemma appArr_lamArr {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) (a : M.Tm Γ A) :
    π.appArr (π.lamArr A b) a = (b.wk (M.sec a)).cast (M.wkTy_sec_proj a B) := by
  ext1
  dsimp [appArr, lamArr, eval]
  rw [π.app_lam]

/-- Semantic identity function `id_A : A → A`. -/
@[expose]
def idFunc {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Tm Γ (π.arr A A) :=
  π.lamArr A (M.var Γ A)

lemma idFunc_def {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) :
    π.idFunc A = π.lam (M.var Γ A) :=
  rfl

@[simp, grind =]
lemma appArr_idFunc {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) :
    π.appArr (π.idFunc A) a = a := by
  ext1
  rw [idFunc, appArr_lamArr, Tm.cast_val, Tm.wk_val, M.sec_var_val]

/-- Semantic composite `g ∘ f : A → C` of `f : A → B` and `g : B → C`. -/
@[expose]
def compFunc {Γ : Jᵒᵖ ⥤ Type w} {A B C : M.Ty Γ}
    (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) : M.Tm Γ (π.arr A C) :=
  π.lamArr A <|
    π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B C))
      (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A))

lemma compFunc_def {Γ : Jᵒᵖ ⥤ Type w} {A B C : M.Ty Γ}
    (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) :
    π.compFunc g f =
      π.lam (π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B C))
        (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A))) :=
  rfl

lemma app_compFunc {Γ : Jᵒᵖ ⥤ Type w} {A B C : M.Ty Γ}
    (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) :
    π.app (π.compFunc g f) =
      π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B C))
        (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A)) :=
  π.app_lam _

@[simp, grind =]
lemma appArr_compFunc {Γ : Jᵒᵖ ⥤ Type w} {A B C : M.Ty Γ}
    (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    π.appArr (π.compFunc g f) a = π.appArr g (π.appArr f a) := by
  ext1
  rw [compFunc, appArr_lamArr, Tm.cast_val, Tm.wk_val, π.appArr_wk_val]
  refine π.appArr_val_congr (M.wkTy_sec_proj a B) (M.wkTy_sec_proj a C) ?_ ?_
  · change M.sec a ≫ M.proj Γ A ≫ g.val = g.val
    rw [← Category.assoc, M.sec_proj, Category.id_comp]
  · rw [Tm.wk_val, π.appArr_wk_val]
    refine π.appArr_val_congr (M.wkTy_sec_proj a A) (M.wkTy_sec_proj a B) ?_ (M.sec_var_val a)
    change M.sec a ≫ M.proj Γ A ≫ f.val = f.val
    rw [← Category.assoc, M.sec_proj, Category.id_comp]

/-- Semantic constant function `const_b : A → B`. -/
@[expose]
def constFunc {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    M.Tm Γ (π.arr A B) :=
  π.lamArr A (b.wk (M.proj Γ A))

@[simp, grind =]
lemma appArr_constFunc {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (b : M.Tm Γ B) (a : M.Tm Γ A) :
    π.appArr (π.constFunc A b) a = b := by
  ext1
  simp [constFunc, ← Category.assoc]

end PiStructure

/-- Dependent sum (`Σ`-type) structure on a presheaf natural model `M`. -/
structure SigmaStructure where
  /-- Type formation `Σ A B` in context `Γ`. -/
  sigma {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) : M.Ty Γ
  /-- Substitution stability of `sigma`. -/
  sigma_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (sigma A B) = sigma (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
  /-- Pairing equivalence `M.Tm Γ (sigma A B) ≃ Σ a : M.Tm Γ A, M.Tm Γ (B[sec a])`. -/
  equiv {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.Tm Γ (sigma A B) ≃ Σ a : M.Tm Γ A, M.Tm Γ (M.wkTy (M.sec a) B)
  /-- Naturality of the first projection under `σ : Δ ⟶ Γ`. -/
  fst_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (p : M.Tm Γ (sigma A B)) :
    σ ≫ (equiv A B p).1.val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((p.wk σ).cast (sigma_wk σ A B))).1.val
  /-- Naturality of the second projection under `σ : Δ ⟶ Γ`. -/
  snd_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (p : M.Tm Γ (sigma A B)) :
    σ ≫ (equiv A B p).2.val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((p.wk σ).cast (sigma_wk σ A B))).2.val

namespace SigmaStructure

variable {M} (ς : M.SigmaStructure)

/-- First projection `pr₁(p) : M.Tm Γ A` of a semantic `Σ`-term. -/
@[expose]
def fst {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) : M.Tm Γ A :=
  (ς.equiv A B p).1

/-- Second projection `pr₂(p) : M.Tm Γ (B[sec (fst p)])` of a semantic `Σ`-term. -/
@[expose]
def snd {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) : M.Tm Γ (M.wkTy (M.sec (ς.fst p)) B) :=
  (ς.equiv A B p).2

/-- Dependent pairing `(a, b) : M.Tm Γ (ς.sigma A B)`. -/
@[expose]
def pair {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) : M.Tm Γ (ς.sigma A B) :=
  (ς.equiv A B).symm ⟨a, b⟩

@[simp, grind =]
lemma fst_pair {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    ς.fst (ς.pair a b) = a :=
  congrArg Sigma.fst ((ς.equiv A B).apply_symm_apply ⟨a, b⟩)

@[simp, grind =]
lemma snd_pair_val {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    (ς.snd (ς.pair a b)).val = b.val := by
  have h := (ς.equiv A B).apply_symm_apply ⟨a, b⟩
  exact congrArg (fun q : Σ x : M.Tm Γ A, M.Tm Γ (M.wkTy (M.sec x) B) ↦ q.2.val) h

@[simp, grind =]
lemma snd_pair {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    (ς.snd (ς.pair a b)).cast (by rw [ς.fst_pair]) = b := by
  ext1
  exact ς.snd_pair_val a b

@[simp, grind =]
lemma pair_fst_snd {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) :
    ς.pair (ς.fst p) (ς.snd p) = p :=
  (ς.equiv A B).symm_apply_apply p

lemma pair_congr {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    {a₁ a₂ : M.Tm Γ A} (ha : a₁ = a₂)
    {b₁ : M.Tm Γ (M.wkTy (M.sec a₁) B)} {b₂ : M.Tm Γ (M.wkTy (M.sec a₂) B)}
    (hb : b₁.val = b₂.val) :
    ς.pair a₁ b₁ = ς.pair a₂ b₂ := by
  subst ha
  cases Tm.ext hb
  rfl

lemma pair_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    σ ≫ (ς.pair a b).val =
      (ς.pair (a.wk σ) ((b.wk σ).cast (M.wkTy_sec_liftSub σ a B))).val := by
  let q : M.Tm Δ (ς.sigma (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)) :=
    ((ς.pair a b).wk σ).cast (ς.sigma_wk σ A B)
  have hf : ς.fst q = a.wk σ := by
    ext1
    dsimp [fst, q]
    rw [← ς.fst_wk_val σ A B (ς.pair a b)]
    change σ ≫ (ς.fst (ς.pair a b)).val = _
    rw [ς.fst_pair]
  have hs : (ς.snd q).val = (b.wk σ).val := by
    dsimp [snd, q]
    rw [← ς.snd_wk_val σ A B (ς.pair a b)]
    change σ ≫ (ς.snd (ς.pair a b)).val = _
    rw [ς.snd_pair_val]
  have heq : q = ς.pair (a.wk σ) ((b.wk σ).cast (M.wkTy_sec_liftSub σ a B)) := by
    rw [← ς.pair_fst_snd q]
    exact ς.pair_congr hf hs
  exact congrArg Tm.val heq

/-- Non-dependent cartesian product `A × B` in context `Γ`. -/
abbrev prod {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.Ty Γ :=
  ς.sigma A (M.wkTy (M.proj Γ A) B)

lemma prod_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (ς.prod A B) = ς.prod (M.wkTy σ A) (M.wkTy σ B) := by
  dsimp [prod]
  rw [ς.sigma_wk, M.wkTy_liftSub_proj]

/-- First projection `A × B → A`. -/
@[expose]
def fstProd {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) : M.Tm Γ A :=
  ς.fst p

/-- Second projection `A × B → B`. -/
@[expose]
def sndProd {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) : M.Tm Γ B :=
  (ς.snd p).cast (M.wkTy_sec_proj (ς.fst p) B)

/-- Non-dependent pairing `(a, b) : M.Tm Γ (ς.prod A B)`. -/
@[expose]
def pairProd {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    M.Tm Γ (ς.prod A B) :=
  ς.pair a (b.cast (M.wkTy_sec_proj a B).symm)

lemma pairProd_def {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    ς.pairProd a b = ς.pair a (b.cast (M.wkTy_sec_proj a B).symm) :=
  rfl

@[simp, grind =]
lemma fstProd_pairProd {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    ς.fstProd (ς.pairProd a b) = a :=
  ς.fst_pair a _

@[simp, grind =]
lemma sndProd_pairProd {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    ς.sndProd (ς.pairProd a b) = b := by
  ext1
  exact ς.snd_pair_val a _

@[simp, grind =]
lemma pairProd_eta {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) :
    ς.pairProd (ς.fstProd p) (ς.sndProd p) = p :=
  ς.pair_fst_snd p

end SigmaStructure

/-- Formation and reflexivity rules for intensional Martin-Löf identity types on `M`. -/
structure IdFormation where
  /-- Identity type `a =_A b` in context `Γ`. -/
  idTy {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (a b : M.Tm Γ A) : M.Ty Γ
  /-- Substitution stability of `idTy`. -/
  idTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (a b : M.Tm Γ A) :
    M.wkTy σ (idTy A a b) = idTy (M.wkTy σ A) (a.wk σ) (b.wk σ)
  /-- Reflexivity identification `refl a : M.Tm Γ (idTy A a a)`. -/
  refl {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) : M.Tm Γ (idTy A a a)
  /-- Substitution stability of `refl`. -/
  refl_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    σ ≫ (refl a).val = (refl (a.wk σ)).val

namespace IdFormation

variable {M} (ι₀ : M.IdFormation)

lemma idTy_congr {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {a₁ b₁ : M.Tm Γ A₁} {a₂ b₂ : M.Tm Γ A₂}
    (ha : a₁.val = a₂.val) (hb : b₁.val = b₂.val) :
    ι₀.idTy A₁ a₁ b₁ = ι₀.idTy A₂ a₂ b₂ := by
  subst hA
  congr 1 <;> ext1 <;> assumption

/-- Based identity family `(x : A) ⊢ (a =_A x)` in context `M.ext Γ A`. -/
@[expose]
def basedFam {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) : M.Ty (M.ext Γ A) :=
  ι₀.idTy (M.wkTy (M.proj Γ A) A) (a.wk (M.proj Γ A)) (M.var Γ A)

lemma basedFam_def {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.basedFam a = ι₀.idTy (M.wkTy (M.proj Γ A) A) (a.wk (M.proj Γ A)) (M.var Γ A) :=
  rfl

/-- Context `(Γ, x : A, α : a =_A x)` of based paths starting at `a`. -/
abbrev basedCtx {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) : Jᵒᵖ ⥤ Type w :=
  M.ext (M.ext Γ A) (ι₀.basedFam a)

lemma basedFam_sec {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a x : M.Tm Γ A) :
    M.wkTy (M.sec x) (ι₀.basedFam a) = ι₀.idTy A a x := by
  dsimp [basedFam]
  rw [ι₀.idTy_wk]
  refine ι₀.idTy_congr (M.wkTy_sec_proj x A) ?_ (M.sec_var_val x)
  change M.sec x ≫ M.proj Γ A ≫ a.val = a.val
  rw [← Category.assoc, M.sec_proj, Category.id_comp]

/-- Substitution `⟨sec x, p⟩ : Γ ⟶ ι₀.basedCtx a` pairing `x : A` and `p : a =_A x`. -/
@[expose]
def basedSub {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    Γ ⟶ ι₀.basedCtx a :=
  M.cons (M.sec x) (p.cast (ι₀.basedFam_sec a x).symm)

@[reassoc (attr := simp), grind =]
lemma basedSub_proj {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a x : M.Tm Γ A)
    (p : M.Tm Γ (ι₀.idTy A a x)) :
    ι₀.basedSub a x p ≫ M.proj _ _ = M.sec x :=
  M.proj_cons _ _

@[simp, grind =]
lemma basedSub_var_val {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a x : M.Tm Γ A)
    (p : M.Tm Γ (ι₀.idTy A a x)) :
    ι₀.basedSub a x p ≫ (M.var _ _).val = p.val := by
  rw [basedSub, M.var_cons_val, Tm.cast_val]

lemma basedFam_liftSub {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.wkTy (M.liftSub σ A) (ι₀.basedFam a) = ι₀.basedFam (a.wk σ) := by
  dsimp [basedFam]
  rw [ι₀.idTy_wk]
  refine ι₀.idTy_congr (M.wkTy_liftSub_proj σ A A) ?_ (M.liftSub_var_val σ A)
  change M.liftSub σ A ≫ M.proj Γ A ≫ a.val = M.proj Δ (M.wkTy σ A) ≫ σ ≫ a.val
  rw [← Category.assoc, M.liftSub_proj, Category.assoc]

/-- Lifted substitution `ι₀.basedCtx (a.wk σ) ⟶ ι₀.basedCtx a` across `σ : Δ ⟶ Γ`. -/
@[expose]
def liftBasedCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.basedCtx (a.wk σ) ⟶ ι₀.basedCtx a :=
  M.cons (M.proj _ _ ≫ M.liftSub σ A)
    ((M.var _ _).cast
      ((congrArg (M.proj _ (ι₀.basedFam (a.wk σ)) ≫ ·)
        (ι₀.basedFam_liftSub σ a).symm).trans (Category.assoc _ _ _).symm))

@[reassoc (attr := simp), grind =]
lemma liftBasedCtx_proj {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.liftBasedCtx σ a ≫ M.proj _ _ = M.proj _ _ ≫ M.liftSub σ A :=
  M.proj_cons _ _

lemma basedSub_liftBasedCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ}
    (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    ι₀.basedSub (a.wk σ) (x.wk σ) ((p.wk σ).cast (ι₀.idTy_wk σ A a x)) ≫
      ι₀.liftBasedCtx σ a = σ ≫ ι₀.basedSub a x p := by
  refine M.ext_hom ?_ ?_
  · simp [basedSub, liftBasedCtx, Category.assoc]
  · simp [basedSub, liftBasedCtx, Category.assoc]

lemma refl_basedSub_liftBasedCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ}
    (a : M.Tm Γ A) :
    ι₀.basedSub (a.wk σ) (a.wk σ) (ι₀.refl (a.wk σ)) ≫ ι₀.liftBasedCtx σ a =
      σ ≫ ι₀.basedSub a a (ι₀.refl a) := by
  refine M.ext_hom ?_ ?_
  · simp [basedSub, liftBasedCtx, Category.assoc]
  · simp [basedSub, liftBasedCtx, Category.assoc, ι₀.refl_wk_val]

end IdFormation

/-- Intensional Martin-Löf identity type structure on `M` with Paulin-Mohring based path induction
(`ind_{a=}`) satisfying strict computation at `refl a`. -/
structure IdStructure extends M.IdFormation where
  /-- Based path induction: given `a : M.Tm Γ A`, a motive `P` on `basedCtx a`, and a base term
  `d` at `(a, refl a)`, produces a section at `(x, p)`. -/
  indId {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P))
      (x : M.Tm Γ A) (p : M.Tm Γ (idTy A a x)) :
    M.Tm Γ (M.wkTy (toIdFormation.basedSub a x p) P)
  /-- Strict computation rule `indId a P d a (refl a) = d`. -/
  indId_refl {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P)) :
    indId a P d a (refl a) = d
  /-- Substitution naturality of `indId` under `σ : Δ ⟶ Γ`. -/
  indId_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P))
      (x : M.Tm Γ A) (p : M.Tm Γ (idTy A a x)) :
    σ ≫ (indId a P d x p).val =
      (indId (a.wk σ) (M.wkTy (toIdFormation.liftBasedCtx σ a) P)
        ((d.wk σ).cast
          (congrArg (· ≫ P) (toIdFormation.refl_basedSub_liftBasedCtx σ a).symm))
        (x.wk σ) ((p.wk σ).cast (idTy_wk σ A a x))).val

attribute [simp, grind =] IdStructure.indId_refl

/-- Empty type (`𝟎`) structure on `M` with dependent ex falso elimination and semantic consistency
on nonempty contexts. -/
structure EmptyStructure where
  /-- Semantic empty type `𝟎` in context `Γ`. -/
  emptyTy (Γ : Jᵒᵖ ⥤ Type w) : M.Ty Γ
  /-- Substitution stability of `emptyTy`. -/
  emptyTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : M.wkTy σ (emptyTy Γ) = emptyTy Δ
  /-- Dependent eliminator out of `emptyTy`. -/
  indEmpty {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (emptyTy Γ))) (e : M.Tm Γ (emptyTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec e) P)
  /-- Substitution naturality of `indEmpty`. -/
  indEmpty_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (emptyTy Γ)))
      (e : M.Tm Γ (emptyTy Γ)) :
    σ ≫ (indEmpty P e).val =
      (indEmpty
        (M.wkTy
          (M.cons (M.proj _ _ ≫ σ)
            ((M.var _ _).cast (congrArg (M.proj _ _ ≫ ·) (emptyTy_wk σ).symm))) P)
        ((e.wk σ).cast (emptyTy_wk σ))).val
  /-- Semantic consistency: `emptyTy Γ` has no terms whenever `ptPsh J ⟶ Γ` is nonempty. -/
  isEmpty_tm {Γ : Jᵒᵖ ⥤ Type w} : Nonempty (ptPsh.{w} J ⟶ Γ) → IsEmpty (M.Tm Γ (emptyTy Γ))

/-- Unit type (`𝟏`) structure on `M` with unique term `star`. -/
structure UnitStructure where
  /-- Semantic unit type `𝟏` in context `Γ`. -/
  unitTy (Γ : Jᵒᵖ ⥤ Type w) : M.Ty Γ
  /-- Substitution stability of `unitTy`. -/
  unitTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : M.wkTy σ (unitTy Γ) = unitTy Δ
  /-- Canonical term `star : M.Tm Γ (unitTy Γ)`. -/
  star (Γ : Jᵒᵖ ⥤ Type w) : M.Tm Γ (unitTy Γ)
  /-- Uniqueness (`η`) of terms of `unitTy Γ`. -/
  subsingleton_tm (Γ : Jᵒᵖ ⥤ Type w) : Subsingleton (M.Tm Γ (unitTy Γ))

namespace UnitStructure

variable {M} (υ : M.UnitStructure)

/-- Dependent eliminator for `unitTy Γ`, derived directly from `η`-uniqueness. -/
@[expose]
def indUnit {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (υ.unitTy Γ)))
    (u : M.Tm Γ (M.wkTy (M.sec (υ.star Γ)) P)) (t : M.Tm Γ (υ.unitTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec t) P) :=
  u.cast (by rw [(υ.subsingleton_tm Γ).elim t (υ.star Γ)])

@[simp, grind =]
lemma indUnit_star {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (υ.unitTy Γ)))
    (u : M.Tm Γ (M.wkTy (M.sec (υ.star Γ)) P)) :
    υ.indUnit P u (υ.star Γ) = u :=
  rfl

lemma star_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    σ ≫ (υ.star Γ).val = (υ.star Δ).val :=
  congrArg Tm.val ((υ.subsingleton_tm Δ).elim (((υ.star Γ).wk σ).cast (υ.unitTy_wk σ)) (υ.star Δ))

end UnitStructure

/-- Formation and constants for the boolean type (`𝟐`) on `M`. -/
structure BoolFormation where
  /-- Semantic boolean type `𝟐` in context `Γ`. -/
  boolTy (Γ : Jᵒᵖ ⥤ Type w) : M.Ty Γ
  /-- Substitution stability of `boolTy`. -/
  boolTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : M.wkTy σ (boolTy Γ) = boolTy Δ
  /-- Boolean constant `1_𝟐`. -/
  btrue (Γ : Jᵒᵖ ⥤ Type w) : M.Tm Γ (boolTy Γ)
  /-- Boolean constant `0_𝟐`. -/
  bfalse (Γ : Jᵒᵖ ⥤ Type w) : M.Tm Γ (boolTy Γ)
  /-- Substitution stability of `btrue`. -/
  btrue_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : σ ≫ (btrue Γ).val = (btrue Δ).val
  /-- Substitution stability of `bfalse`. -/
  bfalse_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : σ ≫ (bfalse Γ).val = (bfalse Δ).val

namespace BoolFormation

variable {M} (β₀ : M.BoolFormation)

/-- Lifted context morphism `M.ext Δ (boolTy Δ) ⟶ M.ext Γ (boolTy Γ)`. -/
@[expose]
def liftBoolCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M.ext Δ (β₀.boolTy Δ) ⟶ M.ext Γ (β₀.boolTy Γ) :=
  M.cons (M.proj _ _ ≫ σ) ((M.var _ _).cast (congrArg (M.proj _ _ ≫ ·) (β₀.boolTy_wk σ).symm))

@[reassoc (attr := simp), grind =]
lemma liftBoolCtx_proj {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    β₀.liftBoolCtx σ ≫ M.proj _ _ = M.proj _ _ ≫ σ :=
  M.proj_cons _ _

@[simp, grind =]
lemma liftBoolCtx_var_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    β₀.liftBoolCtx σ ≫ (M.var _ _).val = (M.var _ _).val := by
  rw [liftBoolCtx, M.var_cons_val, Tm.cast_val]

lemma sec_btrue_liftBoolCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M.sec (β₀.btrue Δ) ≫ β₀.liftBoolCtx σ = σ ≫ M.sec (β₀.btrue Γ) := by
  refine M.ext_hom ?_ ?_
  · rw [Category.assoc, liftBoolCtx, M.proj_cons, ← Category.assoc, M.sec_proj, Category.id_comp,
      Category.assoc, M.sec_proj, Category.comp_id]
  · rw [Category.assoc, liftBoolCtx, M.var_cons_val, Tm.cast_val, M.sec_var_val,
      Category.assoc, M.sec_var_val, β₀.btrue_wk_val]

lemma sec_bfalse_liftBoolCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M.sec (β₀.bfalse Δ) ≫ β₀.liftBoolCtx σ = σ ≫ M.sec (β₀.bfalse Γ) := by
  refine M.ext_hom ?_ ?_
  · rw [Category.assoc, liftBoolCtx, M.proj_cons, ← Category.assoc, M.sec_proj, Category.id_comp,
      Category.assoc, M.sec_proj, Category.comp_id]
  · rw [Category.assoc, liftBoolCtx, M.var_cons_val, Tm.cast_val, M.sec_var_val,
      Category.assoc, M.sec_var_val, β₀.bfalse_wk_val]

end BoolFormation

/-- Boolean type (`𝟐`) structure on `M` with dependent case elimination and non-degeneracy. -/
structure BoolStructure extends M.BoolFormation where
  /-- Dependent boolean eliminator. -/
  indBool {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P))
      (b : M.Tm Γ (boolTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec b) P)
  /-- Computation rule at `btrue`. -/
  indBool_btrue {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P)) :
    indBool P pt pf (btrue Γ) = pt
  /-- Computation rule at `bfalse`. -/
  indBool_bfalse {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P)) :
    indBool P pt pf (bfalse Γ) = pf
  /-- Substitution naturality of `indBool`. -/
  indBool_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P))
      (b : M.Tm Γ (boolTy Γ)) :
    σ ≫ (indBool P pt pf b).val =
      (indBool (M.wkTy (toBoolFormation.liftBoolCtx σ) P)
        ((pt.wk σ).cast (congrArg (· ≫ P) (toBoolFormation.sec_btrue_liftBoolCtx σ).symm))
        ((pf.wk σ).cast (congrArg (· ≫ P) (toBoolFormation.sec_bfalse_liftBoolCtx σ).symm))
        ((b.wk σ).cast (boolTy_wk σ))).val
  /-- Distinctness `btrue ≠ bfalse` on nonempty contexts. -/
  btrue_ne_bfalse {Γ : Jᵒᵖ ⥤ Type w} : Nonempty (ptPsh.{w} J ⟶ Γ) → btrue Γ ≠ bfalse Γ

attribute [simp, grind =] BoolStructure.indBool_btrue BoolStructure.indBool_bfalse

/-- Formation and constructors for binary coproducts (`A + B`) on `M`. -/
structure CoprodFormation where
  /-- Coproduct type `A + B` in context `Γ`. -/
  coprod {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.Ty Γ
  /-- Substitution stability of `coprod`. -/
  coprod_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (coprod A B) = coprod (M.wkTy σ A) (M.wkTy σ B)
  /-- Left injection `inl : A → A + B`. -/
  inl {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (B : M.Ty Γ) (a : M.Tm Γ A) : M.Tm Γ (coprod A B)
  /-- Right injection `inr : B → A + B`. -/
  inr {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) : M.Tm Γ (coprod A B)
  /-- Substitution stability of `inl`. -/
  inl_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (B : M.Ty Γ) (a : M.Tm Γ A) :
    σ ≫ (inl B a).val = (inl (M.wkTy σ B) (a.wk σ)).val
  /-- Substitution stability of `inr`. -/
  inr_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    σ ≫ (inr A b).val = (inr (M.wkTy σ A) (b.wk σ)).val

namespace CoprodFormation

variable {M} (κ₀ : M.CoprodFormation)

/-- Context morphism `M.ext Γ A ⟶ M.ext Γ (coprod A B)` along `inl`. -/
@[expose]
def inlSub {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.ext Γ A ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.cons (M.proj Γ A)
    ((κ₀.inl (M.wkTy (M.proj Γ A) B) (M.var Γ A)).cast (κ₀.coprod_wk _ _ _).symm)

/-- Context morphism `M.ext Γ B ⟶ M.ext Γ (coprod A B)` along `inr`. -/
@[expose]
def inrSub {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.ext Γ B ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.cons (M.proj Γ B)
    ((κ₀.inr (M.wkTy (M.proj Γ B) A) (M.var Γ B)).cast (κ₀.coprod_wk _ _ _).symm)

/-- Lifted context morphism `M.ext Δ (coprod (A[σ]) (B[σ])) ⟶ M.ext Γ (coprod A B)`. -/
@[expose]
def liftCoprodCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.ext Δ (κ₀.coprod (M.wkTy σ A) (M.wkTy σ B)) ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.cons (M.proj _ _ ≫ σ)
    ((M.var _ _).cast (congrArg (M.proj _ _ ≫ ·) (κ₀.coprod_wk σ A B).symm))

lemma inl_val_congr {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) :
    (κ₀.inl B₁ a₁).val = (κ₀.inl B₂ a₂).val := by
  subst hA; subst hB
  cases Tm.ext ha
  rfl

lemma inr_val_congr {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {b₁ : M.Tm Γ B₁} {b₂ : M.Tm Γ B₂} (hb : b₁.val = b₂.val) :
    (κ₀.inr A₁ b₁).val = (κ₀.inr A₂ b₂).val := by
  subst hA; subst hB
  cases Tm.ext hb
  rfl

lemma inlSub_liftCoprodCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    κ₀.inlSub (M.wkTy σ A) (M.wkTy σ B) ≫ κ₀.liftCoprodCtx σ A B =
      M.liftSub σ A ≫ κ₀.inlSub A B := by
  refine M.ext_hom ?_ ?_
  · simp [inlSub, liftCoprodCtx, Category.assoc]
  · dsimp [inlSub, liftCoprodCtx]
    rw [Category.assoc, M.var_cons_val, Category.assoc, M.var_cons_val, Tm.cast_val, Tm.cast_val,
      M.var_cons_val, Tm.cast_val]
    refine Eq.trans ?_ (κ₀.inl_wk_val (M.liftSub σ A) (M.wkTy (M.proj Γ A) B) (M.var Γ A)).symm
    exact κ₀.inl_val_congr (M.wkTy_liftSub_proj σ A A).symm (M.wkTy_liftSub_proj σ A B).symm
      (M.liftSub_var_val σ A).symm

lemma inrSub_liftCoprodCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    κ₀.inrSub (M.wkTy σ A) (M.wkTy σ B) ≫ κ₀.liftCoprodCtx σ A B =
      M.liftSub σ B ≫ κ₀.inrSub A B := by
  refine M.ext_hom ?_ ?_
  · simp [inrSub, liftCoprodCtx, Category.assoc]
  · dsimp [inrSub, liftCoprodCtx]
    rw [Category.assoc, M.var_cons_val, Category.assoc, M.var_cons_val, Tm.cast_val, Tm.cast_val,
      M.var_cons_val, Tm.cast_val]
    refine Eq.trans ?_ (κ₀.inr_wk_val (M.liftSub σ B) (M.wkTy (M.proj Γ B) A) (M.var Γ B)).symm
    exact κ₀.inr_val_congr (M.wkTy_liftSub_proj σ B A).symm (M.wkTy_liftSub_proj σ B B).symm
      (M.liftSub_var_val σ B).symm

end CoprodFormation

/-- Binary coproduct (`A + B`) structure on `M` with dependent case analysis. -/
structure CoprodStructure extends M.CoprodFormation where
  /-- Dependent coproduct eliminator. -/
  indCoprod {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (s : M.Tm Γ (coprod A B)) :
    M.Tm Γ (M.wkTy (M.sec s) P)
  /-- Computation rule on `inl B a`. -/
  indCoprod_inl_val {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (a : M.Tm Γ A) :
    (indCoprod P pl pr (inl B a)).val = M.sec a ≫ pl.val
  /-- Computation rule on `inr A b`. -/
  indCoprod_inr_val {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (b : M.Tm Γ B) :
    (indCoprod P pl pr (inr A b)).val = M.sec b ≫ pr.val
  /-- Substitution naturality of `indCoprod`. -/
  indCoprod_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A B : M.Ty Γ}
      (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (s : M.Tm Γ (coprod A B)) :
    σ ≫ (indCoprod P pl pr s).val =
      (indCoprod (M.wkTy (toCoprodFormation.liftCoprodCtx σ A B) P)
        ((pl.wk (M.liftSub σ A)).cast
          (congrArg (· ≫ P) (toCoprodFormation.inlSub_liftCoprodCtx σ A B).symm))
        ((pr.wk (M.liftSub σ B)).cast
          (congrArg (· ≫ P) (toCoprodFormation.inrSub_liftCoprodCtx σ A B).symm))
        ((s.wk σ).cast (coprod_wk σ A B))).val

/-- Formation and constructors (`0`, `succ`) for semantic natural numbers (`ℕ`) on `M`. -/
structure NatFormation where
  /-- Semantic natural numbers type `ℕ` in context `Γ`. -/
  natTy (Γ : Jᵒᵖ ⥤ Type w) : M.Ty Γ
  /-- Substitution stability of `natTy`. -/
  natTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : M.wkTy σ (natTy Γ) = natTy Δ
  /-- Zero constructor `0 : M.Tm Γ (natTy Γ)`. -/
  zero (Γ : Jᵒᵖ ⥤ Type w) : M.Tm Γ (natTy Γ)
  /-- Successor constructor `succ : M.Tm Γ (natTy Γ) → M.Tm Γ (natTy Γ)`. -/
  succ {Γ : Jᵒᵖ ⥤ Type w} (n : M.Tm Γ (natTy Γ)) : M.Tm Γ (natTy Γ)
  /-- Substitution stability of `zero`. -/
  zero_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) : σ ≫ (zero Γ).val = (zero Δ).val
  /-- Substitution stability of `succ`. -/
  succ_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (n : M.Tm Γ (natTy Γ)) :
    σ ≫ (succ n).val = (succ ((n.wk σ).cast (natTy_wk σ))).val

namespace NatFormation

variable {M} (ν₀ : M.NatFormation)

/-- Context `(Γ, n : ℕ, ih : P(n))` for the inductive step of dependent `ℕ`-induction. -/
abbrev stepCtx {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) : Jᵒᵖ ⥤ Type w :=
  M.ext (M.ext Γ (ν₀.natTy Γ)) P

/-- Successor substitution `stepCtx P ⟶ M.ext Γ (natTy Γ)` sending `(γ, n, ih)` to
`(γ, succ n)`. -/
@[expose]
def stepSuccSub {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) :
    ν₀.stepCtx P ⟶ M.ext Γ (ν₀.natTy Γ) :=
  let nVar : M.Tm (M.ext Γ (ν₀.natTy Γ)) (ν₀.natTy (M.ext Γ (ν₀.natTy Γ))) :=
    (M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)
  M.cons (M.proj _ P ≫ M.proj Γ (ν₀.natTy Γ))
    (((ν₀.succ nVar).wk (M.proj _ P)).cast
      (by rw [ν₀.natTy_wk]; exact (ν₀.natTy_wk _).symm))

/-- Lifted context morphism `M.ext Δ (natTy Δ) ⟶ M.ext Γ (natTy Γ)` across `σ : Δ ⟶ Γ`. -/
@[expose]
def liftNatCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M.ext Δ (ν₀.natTy Δ) ⟶ M.ext Γ (ν₀.natTy Γ) :=
  M.cons (M.proj _ _ ≫ σ) ((M.var _ _).cast (congrArg (M.proj _ _ ≫ ·) (ν₀.natTy_wk σ).symm))

lemma sec_zero_liftNatCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M.sec (ν₀.zero Δ) ≫ ν₀.liftNatCtx σ = σ ≫ M.sec (ν₀.zero Γ) := by
  refine M.ext_hom ?_ ?_
  · rw [Category.assoc, liftNatCtx, M.proj_cons, ← Category.assoc, M.sec_proj, Category.id_comp,
      Category.assoc, M.sec_proj, Category.comp_id]
  · rw [Category.assoc, liftNatCtx, M.var_cons_val, Tm.cast_val, M.sec_var_val,
      Category.assoc, M.sec_var_val, ν₀.zero_wk_val]

lemma stepSuccSub_liftNatCtx {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) :
    ν₀.stepSuccSub (M.wkTy (ν₀.liftNatCtx σ) P) ≫ ν₀.liftNatCtx σ =
      M.liftSub (ν₀.liftNatCtx σ) P ≫ ν₀.stepSuccSub P := by
  refine M.ext_hom ?_ ?_
  · simp [stepSuccSub, liftNatCtx, Category.assoc]
  · dsimp [stepSuccSub, liftNatCtx]
    rw [Category.assoc, M.var_cons_val, Category.assoc, M.var_cons_val, Tm.cast_val, Tm.cast_val,
      M.var_cons_val, Tm.cast_val, Tm.wk_val, Tm.wk_val, ← Category.assoc, M.liftSub_proj,
      Category.assoc]
    have hs := ν₀.succ_wk_val (ν₀.liftNatCtx σ)
      ((M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _))
    have hvar : (((M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)).wk (ν₀.liftNatCtx σ)).cast
        (ν₀.natTy_wk (ν₀.liftNatCtx σ)) =
        (M.var Δ (ν₀.natTy Δ)).cast (ν₀.natTy_wk _) := by
      ext1; exact M.var_cons_val _ _
    rw [hvar] at hs
    exact congrArg (M.proj _ _ ≫ ·) hs.symm

end NatFormation

/-- Natural numbers (`ℕ`) structure on `M` with full dependent induction. -/
structure NatIndStructure extends M.NatFormation where
  /-- Full dependent `ℕ`-induction over `P : M.Ty (M.ext Γ (natTy Γ))`. -/
  indNat {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec n) P)
  /-- Computation rule at `zero`. -/
  indNat_zero {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P)) :
    indNat P pz ps (zero Γ) = pz
  /-- Computation rule at `succ n`. -/
  indNat_succ_val {Γ : Jᵒᵖ ⥤ Type w} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    (indNat P pz ps (succ n)).val =
      M.cons (M.sec n) ((indNat P pz ps n).cast rfl) ≫ ps.val
  /-- Substitution naturality of `indNat`. -/
  indNat_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    σ ≫ (indNat P pz ps n).val =
      (indNat (M.wkTy (toNatFormation.liftNatCtx σ) P)
        ((pz.wk σ).cast (congrArg (· ≫ P) (toNatFormation.sec_zero_liftNatCtx σ).symm))
        ((ps.wk (M.liftSub (toNatFormation.liftNatCtx σ) P)).cast
          (congrArg (· ≫ P) (toNatFormation.stepSuccSub_liftNatCtx σ P).symm))
        ((n.wk σ).cast (natTy_wk σ))).val

attribute [simp, grind =] NatIndStructure.indNat_zero

end Connectives

end NaturalCwF

end PaperLib.CategoryTheory
