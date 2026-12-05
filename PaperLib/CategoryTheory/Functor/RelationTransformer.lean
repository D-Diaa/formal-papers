module

public import PaperLib.CategoryTheory.Accessible.BinaryRelation
public import PaperLib.CategoryTheory.Presentable.OmegaCocontinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Relation Transformers and Algebraic Combinators

We develop the category `CategoryTheory.RelTransformer.{u} k` of `k`-ary $\omega$-cocontinuous
relation transformers on `Type u` and `PaperLib.CategoryTheory.BinaryRel.{u}` (Hermida–Jacobs
fibrational relational lifting), together with:
- Re-indexed evaluation `RelTransformer.applyRel`, `applyRelIso`, `applyRelMap`,
  `applyRelFunctor`, `applyRelNatIso`, and `instPreservesFilteredColimitsApplyRelFunctor`.
- Smart constructors `RelTransformer.relFunctorOfSetRel` and `RelTransformer.mkOfRel`.
- Category structure `RelTransformer.Hom`, `RelTransformer.instCategory`, `RelTransformer.isoMk`,
  and projection functors `fstFunctor`, `sndFunctor`, `relFunctor`.
- Algebraic combinators (`const`, `constFunctor`, `initial`, `terminal`, `proj`, `sum`, `prod`,
  `comp`) and the $0$-ary equivalence
  `RelTransformer.equivBinaryRel0 : RelTransformer.{u} 0 ≌ BinaryRel.{u}`.
- Componentwise colimits in `RelTransformer.{u} k` (`colimitCocone`, `isColimitColimitCocone`,
  `instHasColimitsOfShape`), preservation by `fstFunctor` and `sndFunctor`, and
  `mem_applyRel_colimit_iff`.

## Main declarations

- `CategoryTheory.RelTransformer`, `RelTransformer.applyRel`, `RelTransformer.mkOfRel`,
  `RelTransformer.Hom`, `RelTransformer.instCategory`, `RelTransformer.isoMk`.
- `RelTransformer.{fstFunctor,sndFunctor,relFunctor}`.
- `RelTransformer.{const,constFunctor,initial,terminal,proj,sum,prod,comp,equivBinaryRel0}`.
- `RelTransformer.{colimitCocone,isColimitColimitCocone,instHasColimitsOfShape}`,
  `RelTransformer.{rel_of_isColimit,mem_applyRel_colimit_iff}`.
-/

public section

namespace CategoryTheory

open Limits ConcreteCategory
open PaperLib.CategoryTheory (BinaryRel)

universe w₀' w₀ w' w v₁ u₁ u

section Helpers

private instance instPreservesFilteredColimitsPiEvalPi₁ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private instance instPreservesFilteredColimitsPiEvalPi₂ (k : ℕ) (i : Fin k) :
    PreservesFilteredColimitsOfSize.{w', w}
      (Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u}) where
  preserves_filtered_colimits J _ _ := by
    have := preservesColimitsOfShape_piEval (fun _ : Fin k ↦ BinaryRel.{u}) i J
    infer_instance

private def tuplePi₁ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private def tuplePi₂ (k : ℕ) : (Fin k → BinaryRel.{u}) ⥤ (Fin k → Type u) :=
  Functor.pi' (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

private instance instPreservesFilteredColimitsTuplePi₁ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₁.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₁.{u})

private instance instPreservesFilteredColimitsTuplePi₂ (k : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w} (tuplePi₂.{u} k) :=
  preservesFilteredColimitsOfSize_pi'.{w', w}
    (fun i : Fin k ↦ Pi.eval (fun _ : Fin k ↦ BinaryRel.{u}) i ⋙ BinaryRel.pi₂.{u})

end Helpers

section RelTransformerDef

/-- A `k`-ary $\omega$-cocontinuous relation transformer consisting of left and right
$\omega$-cocontinuous type constructors `fst, snd : (Fin k → Type u) ⥤ Type u` together with a
compatible $\omega$-cocontinuous relational lifting `rel : (Fin k → BinaryRel.{u}) ⥤ BinaryRel.{u}`.
-/
@[ext]
structure RelTransformer (k : ℕ) : Type (u + 1) where
  /-- Left type constructor $F^1$. -/
  fst : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)
  /-- Right type constructor $F^2$. -/
  snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)
  /-- Relational lifting functor $F^*$. -/
  rel : OmegaCocontFunctor.{u, u} (Fin k → BinaryRel.{u}) BinaryRel.{u}
  /-- Compatibility of left carrier types on objects. -/
  rel_fst : ∀ R : Fin k → BinaryRel.{u}, (rel.obj R).fst = fst.obj (fun i ↦ (R i).fst)
  /-- Compatibility of right carrier types on objects. -/
  rel_snd : ∀ R : Fin k → BinaryRel.{u}, (rel.obj R).snd = snd.obj (fun i ↦ (R i).snd)
  /-- Compatibility of left morphism actions. -/
  map_fst : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) (x : (rel.obj R).fst),
    cast (rel_fst S) ((rel.map f).fst x) =
      fst.map (fun i ↦ ↾(f i).fst) (cast (rel_fst R) x)
  /-- Compatibility of right morphism actions. -/
  map_snd : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) (y : (rel.obj R).snd),
    cast (rel_snd S) ((rel.map f).snd y) =
      snd.map (fun i ↦ ↾(f i).snd) (cast (rel_snd R) y)

namespace RelTransformer

section ApplyRel

variable {k : ℕ} (F : RelTransformer.{u} k)

/-- Re-indexed evaluation of `F.rel` on `R : Fin k → BinaryRel.{u}` whose `.fst` and `.snd`
carriers are definitionally `F.fst.obj (fun i ↦ (R i).fst)` and `F.snd.obj (fun i ↦ (R i).snd)`. -/
@[expose] def applyRel (R : Fin k → BinaryRel.{u}) : BinaryRel.{u} where
  fst := F.fst.obj (fun i ↦ (R i).fst)
  snd := F.snd.obj (fun i ↦ (R i).snd)
  rel := { p | (cast (F.rel_fst R).symm p.1, cast (F.rel_snd R).symm p.2) ∈ (F.rel.obj R).rel }

theorem applyRel_def (R : Fin k → BinaryRel.{u}) :
    F.applyRel R =
      { fst := F.fst.obj (fun i ↦ (R i).fst)
        snd := F.snd.obj (fun i ↦ (R i).snd)
        rel :=
          { p | (cast (F.rel_fst R).symm p.1,
            cast (F.rel_snd R).symm p.2) ∈ (F.rel.obj R).rel } } := rfl

@[simp] theorem applyRel_fst (R : Fin k → BinaryRel.{u}) :
    (F.applyRel R).fst = F.fst.obj (fun i ↦ (R i).fst) := rfl

@[simp] theorem applyRel_snd (R : Fin k → BinaryRel.{u}) :
    (F.applyRel R).snd = F.snd.obj (fun i ↦ (R i).snd) := rfl

@[simp, grind =] theorem mem_applyRel_iff (R : Fin k → BinaryRel.{u})
    (x : F.fst.obj (fun i ↦ (R i).fst)) (y : F.snd.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ (F.applyRel R).rel ↔
      (cast (F.rel_fst R).symm x, cast (F.rel_snd R).symm y) ∈ (F.rel.obj R).rel := Iff.rfl

/-- Canonical isomorphism `F.applyRel R ≅ F.rel.obj R` in `BinaryRel.{u}`. -/
@[expose] def applyRelIso (R : Fin k → BinaryRel.{u}) : F.applyRel R ≅ F.rel.obj R where
  hom := ⟨cast (F.rel_fst R).symm, cast (F.rel_snd R).symm, fun h ↦ h⟩
  inv := ⟨cast (F.rel_fst R), cast (F.rel_snd R), fun {x y} h ↦ by
    have hx : cast (F.rel_fst R).symm (cast (F.rel_fst R) x) = x := by rw [cast_cast, cast_eq]
    have hy : cast (F.rel_snd R).symm (cast (F.rel_snd R) y) = y := by rw [cast_cast, cast_eq]
    change (cast (F.rel_fst R).symm (cast (F.rel_fst R) x),
      cast (F.rel_snd R).symm (cast (F.rel_snd R) y)) ∈ (F.rel.obj R).rel
    rw [hx, hy]
    exact h⟩
  hom_inv_id := BinaryRel.hom_ext
    (funext fun x ↦ by
      change cast (F.rel_fst R) (cast (F.rel_fst R).symm x) = x
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
    (funext fun y ↦ by
      change cast (F.rel_snd R) (cast (F.rel_snd R).symm y) = y
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
  inv_hom_id := BinaryRel.hom_ext
    (funext fun x ↦ by
      change cast (F.rel_fst R).symm (cast (F.rel_fst R) x) = x
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
    (funext fun y ↦ by
      change cast (F.rel_snd R).symm (cast (F.rel_snd R) y) = y
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))

@[simp] theorem applyRelIso_hom_fst (R : Fin k → BinaryRel.{u}) :
    (F.applyRelIso R).hom.fst = cast (F.rel_fst R).symm := rfl

@[simp] theorem applyRelIso_hom_snd (R : Fin k → BinaryRel.{u}) :
    (F.applyRelIso R).hom.snd = cast (F.rel_snd R).symm := rfl

@[simp] theorem applyRelIso_inv_fst (R : Fin k → BinaryRel.{u}) :
    (F.applyRelIso R).inv.fst = cast (F.rel_fst R) := rfl

@[simp] theorem applyRelIso_inv_snd (R : Fin k → BinaryRel.{u}) :
    (F.applyRelIso R).inv.snd = cast (F.rel_snd R) := rfl

/-- Morphism action on `F.applyRel` with definitional `.fst` and `.snd` components. -/
@[expose] def applyRelMap {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    F.applyRel R ⟶ F.applyRel S where
  fst := F.fst.map (fun i ↦ ↾(f i).fst)
  snd := F.snd.map (fun i ↦ ↾(f i).snd)
  map_rel {x y} hxy := by
    have h1 := congrArg (cast (F.rel_fst S).symm) (F.map_fst f (cast (F.rel_fst R).symm x))
    have h2 := congrArg (cast (F.rel_snd S).symm) (F.map_snd f (cast (F.rel_snd R).symm y))
    have h1' : (F.rel.map f).fst (cast (F.rel_fst R).symm x) =
        cast (F.rel_fst S).symm (F.fst.map (fun i ↦ ↾(f i).fst) x) :=
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)) :
        cast (F.rel_fst S).symm (cast (F.rel_fst S) ((F.rel.map f).fst
          (cast (F.rel_fst R).symm x))) =
          (F.rel.map f).fst (cast (F.rel_fst R).symm x)).symm.trans
        (h1.trans (congrArg (fun z ↦ cast (F.rel_fst S).symm (F.fst.map _ z))
          (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))))
    have h2' : (F.rel.map f).snd (cast (F.rel_snd R).symm y) =
        cast (F.rel_snd S).symm (F.snd.map (fun i ↦ ↾(f i).snd) y) :=
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)) :
        cast (F.rel_snd S).symm (cast (F.rel_snd S) ((F.rel.map f).snd
          (cast (F.rel_snd R).symm y))) =
          (F.rel.map f).snd (cast (F.rel_snd R).symm y)).symm.trans
        (h2.trans (congrArg (fun z ↦ cast (F.rel_snd S).symm (F.snd.map _ z))
          (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))))
    have hrel : ((F.rel.map f).fst (cast (F.rel_fst R).symm x),
        (F.rel.map f).snd (cast (F.rel_snd R).symm y)) ∈ (F.rel.obj S).rel :=
      (F.rel.map f).map_rel hxy
    change (cast (F.rel_fst S).symm (F.fst.map (fun i ↦ ↾(f i).fst) x),
      cast (F.rel_snd S).symm (F.snd.map (fun i ↦ ↾(f i).snd) y)) ∈ (F.rel.obj S).rel
    rw [← h1', ← h2']
    exact hrel

theorem applyRelMap_def {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    F.applyRelMap f =
      { fst := F.fst.map (fun i ↦ ↾(f i).fst)
        snd := F.snd.map (fun i ↦ ↾(f i).snd)
        map_rel := (F.applyRelMap f).map_rel } := rfl

@[simp] theorem applyRelMap_fst {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    (F.applyRelMap f).fst = F.fst.map (fun i ↦ ↾(f i).fst) := rfl

@[simp] theorem applyRelMap_snd {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    (F.applyRelMap f).snd = F.snd.map (fun i ↦ ↾(f i).snd) := rfl

/-- The functor `(Fin k → BinaryRel.{u}) ⥤ BinaryRel.{u}` given by `F.applyRel`. -/
@[expose] def applyRelFunctor : (Fin k → BinaryRel.{u}) ⥤ BinaryRel.{u} where
  obj := F.applyRel
  map := F.applyRelMap
  map_id R := BinaryRel.hom_ext
    (funext fun x ↦ by change F.fst.map (𝟙 _) x = id x; rw [F.fst.map_id]; rfl)
    (funext fun y ↦ by change F.snd.map (𝟙 _) y = id y; rw [F.snd.map_id]; rfl)
  map_comp f g := BinaryRel.hom_ext
    (funext fun x ↦ by
      change F.fst.map ((fun i ↦ ↾(f i).fst) ≫ (fun i ↦ ↾(g i).fst)) x = _
      rw [F.fst.map_comp]; rfl)
    (funext fun y ↦ by
      change F.snd.map ((fun i ↦ ↾(f i).snd) ≫ (fun i ↦ ↾(g i).snd)) y = _
      rw [F.snd.map_comp]; rfl)

theorem applyRelFunctor_def :
    F.applyRelFunctor =
      { obj := F.applyRel
        map := F.applyRelMap
        map_id := F.applyRelFunctor.map_id
        map_comp := F.applyRelFunctor.map_comp } := rfl

@[simp] theorem applyRelFunctor_obj (R : Fin k → BinaryRel.{u}) :
    F.applyRelFunctor.obj R = F.applyRel R := rfl

@[simp] theorem applyRelFunctor_map {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    F.applyRelFunctor.map f = F.applyRelMap f := rfl

/-- Natural isomorphism `F.applyRelFunctor ≅ F.rel.toFunctor`. -/
@[expose] def applyRelNatIso : F.applyRelFunctor ≅ F.rel.toFunctor :=
  NatIso.ofComponents F.applyRelIso fun {R S} f ↦ BinaryRel.hom_ext
    (funext fun x ↦ by
      have h1 := congrArg (cast (F.rel_fst S).symm) (F.map_fst f (cast (F.rel_fst R).symm x))
      exact (congrArg (fun z ↦ cast (F.rel_fst S).symm (F.fst.map _ z))
        (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)) :
          cast (F.rel_fst R) (cast (F.rel_fst R).symm x) = x)).symm.trans
        (h1.symm.trans (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))))
    (funext fun y ↦ by
      have h2 := congrArg (cast (F.rel_snd S).symm) (F.map_snd f (cast (F.rel_snd R).symm y))
      exact (congrArg (fun z ↦ cast (F.rel_snd S).symm (F.snd.map _ z))
        (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)) :
          cast (F.rel_snd R) (cast (F.rel_snd R).symm y) = y)).symm.trans
        (h2.symm.trans (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))))

@[simp] theorem applyRelNatIso_hom_app (R : Fin k → BinaryRel.{u}) :
    F.applyRelNatIso.hom.app R = (F.applyRelIso R).hom := rfl

@[simp] theorem applyRelNatIso_inv_app (R : Fin k → BinaryRel.{u}) :
    F.applyRelNatIso.inv.app R = (F.applyRelIso R).inv := rfl

instance instPreservesFilteredColimitsApplyRelFunctor :
    PreservesFilteredColimitsOfSize.{u, u} F.applyRelFunctor where
  preserves_filtered_colimits _ _ _ :=
    preservesColimitsOfShape_of_natIso F.applyRelNatIso.symm

end ApplyRel

/-- Raw functor `(Fin k → BinaryRel.{u}) ⥤ BinaryRel.{u}` built from `fst`, `snd`, and a family
of relations `relSet R` on `fst.obj (fun i ↦ (R i).fst)` and `snd.obj (fun i ↦ (R i).snd)`. -/
@[expose] def relFunctorOfSetRel {k : ℕ}
    (fst snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (relSet : ∀ R : Fin k → BinaryRel.{u},
      SetRel (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)))
    (mapRel : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) {x y},
      (x, y) ∈ relSet R →
        (fst.map (fun i ↦ ↾(f i).fst) x, snd.map (fun i ↦ ↾(f i).snd) y) ∈ relSet S) :
    (Fin k → BinaryRel.{u}) ⥤ BinaryRel.{u} where
  obj R := BinaryRel.of (fst.obj (fun i ↦ (R i).fst))
    (snd.obj (fun i ↦ (R i).snd)) (relSet R)
  map f := ⟨fst.map (fun i ↦ ↾(f i).fst), snd.map (fun i ↦ ↾(f i).snd), mapRel f⟩
  map_id R := BinaryRel.hom_ext
    (funext fun x ↦ by change fst.map (𝟙 _) x = id x; rw [fst.map_id]; rfl)
    (funext fun y ↦ by change snd.map (𝟙 _) y = id y; rw [snd.map_id]; rfl)
  map_comp f g := BinaryRel.hom_ext
    (funext fun x ↦ by
      change fst.map ((fun i ↦ ↾(f i).fst) ≫ (fun i ↦ ↾(g i).fst)) x = _
      rw [fst.map_comp]; rfl)
    (funext fun y ↦ by
      change snd.map ((fun i ↦ ↾(f i).snd) ≫ (fun i ↦ ↾(g i).snd)) y = _
      rw [snd.map_comp]; rfl)

section
variable {k : ℕ} (fst snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
  (relSet : ∀ R : Fin k → BinaryRel.{u},
    SetRel (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)))
  (mapRel : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) {x y},
    (x, y) ∈ relSet R →
      (fst.map (fun i ↦ ↾(f i).fst) x, snd.map (fun i ↦ ↾(f i).snd) y) ∈ relSet S)

theorem relFunctorOfSetRel_def :
    relFunctorOfSetRel fst snd relSet mapRel =
      { obj := fun R ↦ BinaryRel.of (fst.obj (fun i ↦ (R i).fst))
          (snd.obj (fun i ↦ (R i).snd)) (relSet R)
        map := fun f ↦ ⟨fst.map (fun i ↦ ↾(f i).fst), snd.map (fun i ↦ ↾(f i).snd), mapRel f⟩
        map_id := (relFunctorOfSetRel fst snd relSet mapRel).map_id
        map_comp := (relFunctorOfSetRel fst snd relSet mapRel).map_comp } := rfl

@[simp] theorem relFunctorOfSetRel_obj (R : Fin k → BinaryRel.{u}) :
    (relFunctorOfSetRel fst snd relSet mapRel).obj R =
      BinaryRel.of (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)) (relSet R) := rfl

@[simp] theorem relFunctorOfSetRel_map {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) :
    (relFunctorOfSetRel fst snd relSet mapRel).map f =
      ⟨fst.map (fun i ↦ ↾(f i).fst), snd.map (fun i ↦ ↾(f i).snd), mapRel f⟩ := rfl
end

private lemma preservesFilteredColimits_relFunctorOfSetRel {k : ℕ}
    (fst snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (relSet : ∀ R : Fin k → BinaryRel.{u},
      SetRel (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)))
    (mapRel : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) {x y},
      (x, y) ∈ relSet R →
        (fst.map (fun i ↦ ↾(f i).fst) x, snd.map (fun i ↦ ↾(f i).snd) y) ∈ relSet S)
    (hsurj : ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
      {K : J ⥤ (Fin k → BinaryRel.{u})} {c : Cocone K}, IsColimit c →
      ∀ (a : fst.obj (fun i ↦ (c.pt i).fst)) (b : snd.obj (fun i ↦ (c.pt i).snd)),
      (a, b) ∈ relSet c.pt →
      ∃ (j : J) (a' : fst.obj (fun i ↦ ((K.obj j) i).fst))
        (b' : snd.obj (fun i ↦ ((K.obj j) i).snd)),
        fst.map (fun i ↦ ↾(c.ι.app j i).fst) a' = a ∧
        snd.map (fun i ↦ ↾(c.ι.app j i).snd) b' = b ∧
        (a', b') ∈ relSet (K.obj j)) :
    PreservesFilteredColimitsOfSize.{u, u} (relFunctorOfSetRel fst snd relSet mapRel) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    have hc₁ : IsColimit ((tuplePi₁.{u} k).mapCocone c) :=
      isColimitOfPreserves (tuplePi₁.{u} k) hc
    have hc₂ : IsColimit ((tuplePi₂.{u} k).mapCocone c) :=
      isColimitOfPreserves (tuplePi₂.{u} k) hc
    have hF : IsColimit (fst.toFunctor.mapCocone ((tuplePi₁.{u} k).mapCocone c)) :=
      isColimitOfPreserves fst.toFunctor hc₁
    have hG : IsColimit (snd.toFunctor.mapCocone ((tuplePi₂.{u} k).mapCocone c)) :=
      isColimitOfPreserves snd.toFunctor hc₂
    exact BinaryRel.isColimitOfForget _
      (IsColimit.ofIsoColimit hF (Cocone.ext (Iso.refl _) fun _ ↦ by dsimp; rfl))
      (IsColimit.ofIsoColimit hG (Cocone.ext (Iso.refl _) fun _ ↦ by dsimp; rfl))
      (hsurj hc)⟩⟩⟩

/-- Construct a `RelTransformer.{u} k` directly from `fst`, `snd`, and a family of relations on
`fst.obj (fun i ↦ (R i).fst)` and `snd.obj (fun i ↦ (R i).snd)` preserving filtered colimits. -/
@[expose] def mkOfRel {k : ℕ}
    (fst snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
    (relSet : ∀ R : Fin k → BinaryRel.{u},
      SetRel (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)))
    (mapRel : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) {x y},
      (x, y) ∈ relSet R →
        (fst.map (fun i ↦ ↾(f i).fst) x, snd.map (fun i ↦ ↾(f i).snd) y) ∈ relSet S)
    (preserves :
      PreservesFilteredColimitsOfSize.{u, u} (relFunctorOfSetRel fst snd relSet mapRel)) :
    RelTransformer.{u} k where
  fst := fst
  snd := snd
  rel := { toFunctor := relFunctorOfSetRel fst snd relSet mapRel, preserves := preserves }
  rel_fst _ := rfl
  rel_snd _ := rfl
  map_fst _ _ := rfl
  map_snd _ _ := rfl

section
variable {k : ℕ} (fst snd : OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u))
  (relSet : ∀ R : Fin k → BinaryRel.{u},
    SetRel (fst.obj (fun i ↦ (R i).fst)) (snd.obj (fun i ↦ (R i).snd)))
  (mapRel : ∀ {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S) {x y},
    (x, y) ∈ relSet R →
      (fst.map (fun i ↦ ↾(f i).fst) x, snd.map (fun i ↦ ↾(f i).snd) y) ∈ relSet S)
  (preserves :
    PreservesFilteredColimitsOfSize.{u, u} (relFunctorOfSetRel fst snd relSet mapRel))

theorem mkOfRel_def :
    mkOfRel fst snd relSet mapRel preserves =
      { fst := fst, snd := snd
        rel := { toFunctor := relFunctorOfSetRel fst snd relSet mapRel, preserves := preserves }
        rel_fst := fun _ ↦ rfl, rel_snd := fun _ ↦ rfl
        map_fst := fun _ _ ↦ rfl, map_snd := fun _ _ ↦ rfl } := rfl

@[simp] theorem mkOfRel_fst : (mkOfRel fst snd relSet mapRel preserves).fst = fst := rfl

@[simp] theorem mkOfRel_snd : (mkOfRel fst snd relSet mapRel preserves).snd = snd := rfl

@[simp, grind =] theorem mem_applyRel_mkOfRel (R : Fin k → BinaryRel.{u})
    (x : fst.obj (fun i ↦ (R i).fst)) (y : snd.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ ((mkOfRel fst snd relSet mapRel preserves).applyRel R).rel ↔
      (x, y) ∈ relSet R := Iff.rfl
end

section Category

variable {k : ℕ}

/-- A morphism `δ : F ⟶ G` between `k`-ary relation transformers is a pair of natural
transformations `(δ.fst : F.fst ⟶ G.fst, δ.snd : F.snd ⟶ G.snd)` preserving the relation
componentwise. -/
@[ext]
structure Hom (F G : RelTransformer.{u} k) : Type (u + 1) where
  /-- Natural transformation on left type constructors. -/
  fst : F.fst ⟶ G.fst
  /-- Natural transformation on right type constructors. -/
  snd : F.snd ⟶ G.snd
  /-- Relational preservation condition. -/
  map_rel : ∀ (R : Fin k → BinaryRel.{u}) (x : F.fst.obj (fun i ↦ (R i).fst))
    (y : F.snd.obj (fun i ↦ (R i).snd)),
    (x, y) ∈ (F.applyRel R).rel →
      (fst.app (fun i ↦ (R i).fst) x, snd.app (fun i ↦ (R i).snd) y) ∈ (G.applyRel R).rel

/-- Category instance on `RelTransformer.{u} k`. -/
instance instCategory : Category.{u + 1, u + 1} (RelTransformer.{u} k) where
  Hom := Hom
  id F := { fst := 𝟙 F.fst, snd := 𝟙 F.snd, map_rel := fun _ _ _ h ↦ h }
  comp δ η :=
    { fst := δ.fst ≫ η.fst, snd := δ.snd ≫ η.snd
      map_rel := fun R x y h ↦ η.map_rel R _ _ (δ.map_rel R x y h) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {F G : RelTransformer.{u} k} {δ η : F ⟶ G}
    (h₁ : δ.fst = η.fst) (h₂ : δ.snd = η.snd) : δ = η := Hom.ext h₁ h₂

@[simp] theorem id_fst (F : RelTransformer.{u} k) : (𝟙 F : F ⟶ F).fst = 𝟙 F.fst := rfl

@[simp] theorem id_snd (F : RelTransformer.{u} k) : (𝟙 F : F ⟶ F).snd = 𝟙 F.snd := rfl

@[simp] theorem comp_fst {F G H : RelTransformer.{u} k} (δ : F ⟶ G) (η : G ⟶ H) :
    (δ ≫ η).fst = δ.fst ≫ η.fst := rfl

@[simp] theorem comp_snd {F G H : RelTransformer.{u} k} (δ : F ⟶ G) (η : G ⟶ H) :
    (δ ≫ η).snd = δ.snd ≫ η.snd := rfl

/-- Construct an isomorphism `F ≅ G` in `RelTransformer.{u} k` from natural isomorphisms
`e₁ : F.fst ≅ G.fst` and `e₂ : F.snd ≅ G.snd` preserving and reflecting `applyRel`. -/
@[expose] def isoMk {F G : RelTransformer.{u} k} (e₁ : F.fst ≅ G.fst) (e₂ : F.snd ≅ G.snd)
    (hrel : ∀ (R : Fin k → BinaryRel.{u}) (x : F.fst.obj (fun i ↦ (R i).fst))
      (y : F.snd.obj (fun i ↦ (R i).snd)),
      (x, y) ∈ (F.applyRel R).rel ↔
        (e₁.hom.app (fun i ↦ (R i).fst) x, e₂.hom.app (fun i ↦ (R i).snd) y) ∈
          (G.applyRel R).rel) : F ≅ G where
  hom := ⟨e₁.hom, e₂.hom, fun R x y h ↦ (hrel R x y).mp h⟩
  inv := ⟨e₁.inv, e₂.inv, fun R x y h ↦ (hrel R _ _).mpr (by
    have hx : e₁.hom.app (fun i ↦ (R i).fst) (e₁.inv.app (fun i ↦ (R i).fst) x) = x :=
      congr_hom (NatTrans.congr_app e₁.inv_hom_id (fun i ↦ (R i).fst)) x
    have hy : e₂.hom.app (fun i ↦ (R i).snd) (e₂.inv.app (fun i ↦ (R i).snd) y) = y :=
      congr_hom (NatTrans.congr_app e₂.inv_hom_id (fun i ↦ (R i).snd)) y
    rwa [hx, hy])⟩
  hom_inv_id := hom_ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := hom_ext e₁.inv_hom_id e₂.inv_hom_id

section
variable {F G : RelTransformer.{u} k} (e₁ : F.fst ≅ G.fst) (e₂ : F.snd ≅ G.snd)
  (hrel : ∀ (R : Fin k → BinaryRel.{u}) (x : F.fst.obj (fun i ↦ (R i).fst))
    (y : F.snd.obj (fun i ↦ (R i).snd)),
    (x, y) ∈ (F.applyRel R).rel ↔
      (e₁.hom.app (fun i ↦ (R i).fst) x, e₂.hom.app (fun i ↦ (R i).snd) y) ∈
        (G.applyRel R).rel)

@[simp] theorem isoMk_hom_fst : (isoMk e₁ e₂ hrel).hom.fst = e₁.hom := rfl

@[simp] theorem isoMk_hom_snd : (isoMk e₁ e₂ hrel).hom.snd = e₂.hom := rfl

@[simp] theorem isoMk_inv_fst : (isoMk e₁ e₂ hrel).inv.fst = e₁.inv := rfl

@[simp] theorem isoMk_inv_snd : (isoMk e₁ e₂ hrel).inv.snd = e₂.inv := rfl
end

/-- Natural transformation on `applyRelFunctor` induced by `δ : F ⟶ G`. -/
@[expose] def toApplyRelNatTrans {F G : RelTransformer.{u} k} (δ : F ⟶ G) :
    F.applyRelFunctor ⟶ G.applyRelFunctor where
  app R := ⟨δ.fst.app (fun i ↦ (R i).fst), δ.snd.app (fun i ↦ (R i).snd),
    fun {x y} h ↦ δ.map_rel R x y h⟩
  naturality {_ _} f := BinaryRel.hom_ext
    (funext fun x ↦ congr_hom (δ.fst.naturality (fun i ↦ ↾(f i).fst)) x)
    (funext fun y ↦ congr_hom (δ.snd.naturality (fun i ↦ ↾(f i).snd)) y)

@[simp] theorem toApplyRelNatTrans_app_fst {F G : RelTransformer.{u} k} (δ : F ⟶ G)
    (R : Fin k → BinaryRel.{u}) :
    ((toApplyRelNatTrans δ).app R).fst = δ.fst.app (fun i ↦ (R i).fst) := rfl

@[simp] theorem toApplyRelNatTrans_app_snd {F G : RelTransformer.{u} k} (δ : F ⟶ G)
    (R : Fin k → BinaryRel.{u}) :
    ((toApplyRelNatTrans δ).app R).snd = δ.snd.app (fun i ↦ (R i).snd) := rfl

/-- Natural transformation `F.rel ⟶ G.rel` induced by `δ : F ⟶ G`. -/
@[expose] def toRelNatTrans {F G : RelTransformer.{u} k} (δ : F ⟶ G) : F.rel ⟶ G.rel :=
  (F.applyRelNatIso.inv ≫ toApplyRelNatTrans δ ≫ G.applyRelNatIso.hom :
    F.rel.toFunctor ⟶ G.rel.toFunctor)

theorem toRelNatTrans_def {F G : RelTransformer.{u} k} (δ : F ⟶ G) :
    toRelNatTrans δ =
      (F.applyRelNatIso.inv ≫ toApplyRelNatTrans δ ≫ G.applyRelNatIso.hom :
        F.rel.toFunctor ⟶ G.rel.toFunctor) := rfl

variable (k) in
/-- Left projection functor
`RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)`. -/
@[expose] def fstFunctor :
    RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u) where
  obj F := F.fst
  map δ := δ.fst

variable (k) in
/-- Right projection functor
`RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u)`. -/
@[expose] def sndFunctor :
    RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → Type u) (Type u) where
  obj F := F.snd
  map δ := δ.snd

variable (k) in
/-- Relational projection functor
`RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → BinaryRel.{u}) BinaryRel.{u}`. -/
@[expose] def relFunctor :
    RelTransformer.{u} k ⥤ OmegaCocontFunctor.{u, u} (Fin k → BinaryRel.{u}) BinaryRel.{u} where
  obj F := F.rel
  map δ := toRelNatTrans δ
  map_id F := by
    ext R : 1
    exact BinaryRel.hom_ext
      (funext fun x ↦ by
        change cast (F.rel_fst R).symm (cast (F.rel_fst R) x) = x
        exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
      (funext fun y ↦ by
        change cast (F.rel_snd R).symm (cast (F.rel_snd R) y) = y
        exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
  map_comp {F G H} δ η := by
    ext R : 1
    exact BinaryRel.hom_ext
      (funext fun x ↦ by
        change cast (H.rel_fst R).symm (η.fst.app _ (δ.fst.app _ (cast (F.rel_fst R) x))) =
          cast (H.rel_fst R).symm (η.fst.app _ (cast (G.rel_fst R) (cast (G.rel_fst R).symm
            (δ.fst.app _ (cast (F.rel_fst R) x)))))
        exact (congrArg (fun z ↦ cast (H.rel_fst R).symm (η.fst.app _ z))
          (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))).symm)
      (funext fun y ↦ by
        change cast (H.rel_snd R).symm (η.snd.app _ (δ.snd.app _ (cast (F.rel_snd R) y))) =
          cast (H.rel_snd R).symm (η.snd.app _ (cast (G.rel_snd R) (cast (G.rel_snd R).symm
            (δ.snd.app _ (cast (F.rel_snd R) y)))))
        exact (congrArg (fun z ↦ cast (H.rel_snd R).symm (η.snd.app _ z))
          (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))).symm)

theorem fstFunctor_def :
    fstFunctor.{u} k = { obj := fun F : RelTransformer.{u} k ↦ F.fst, map := fun δ ↦ δ.fst } := rfl

theorem sndFunctor_def :
    sndFunctor.{u} k = { obj := fun F : RelTransformer.{u} k ↦ F.snd, map := fun δ ↦ δ.snd } := rfl

theorem relFunctor_def :
    relFunctor.{u} k =
      { obj := fun F : RelTransformer.{u} k ↦ F.rel
        map := fun δ ↦ toRelNatTrans δ
        map_id := (relFunctor.{u} k).map_id
        map_comp := (relFunctor.{u} k).map_comp } := rfl

@[simp] theorem fstFunctor_obj (F : RelTransformer.{u} k) : (fstFunctor k).obj F = F.fst := rfl

@[simp] theorem fstFunctor_map {F G : RelTransformer.{u} k} (δ : F ⟶ G) :
    (fstFunctor k).map δ = δ.fst := rfl

@[simp] theorem sndFunctor_obj (F : RelTransformer.{u} k) : (sndFunctor k).obj F = F.snd := rfl

@[simp] theorem sndFunctor_map {F G : RelTransformer.{u} k} (δ : F ⟶ G) :
    (sndFunctor k).map δ = δ.snd := rfl

@[simp] theorem relFunctor_obj (F : RelTransformer.{u} k) : (relFunctor k).obj F = F.rel := rfl

@[simp] theorem relFunctor_map {F G : RelTransformer.{u} k} (δ : F ⟶ G) :
    (relFunctor k).map δ = toRelNatTrans δ := rfl

end Category

section AlgebraicCombinators

/-- Constant `k`-ary relation transformer sending every `k`-tuple of relations to `R`. -/
@[expose] def const (k : ℕ) (R : BinaryRel.{u}) : RelTransformer.{u} k where
  fst := OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.fst
  snd := OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.snd
  rel := OmegaCocontFunctor.const (Fin k → BinaryRel.{u}) BinaryRel.{u} R
  rel_fst _ := rfl
  rel_snd _ := rfl
  map_fst _ _ := rfl
  map_snd _ _ := rfl

theorem const_def (k : ℕ) (R : BinaryRel.{u}) :
    const.{u} k R =
      { fst := OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.fst
        snd := OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.snd
        rel := OmegaCocontFunctor.const (Fin k → BinaryRel.{u}) BinaryRel.{u} R
        rel_fst := fun _ ↦ rfl
        rel_snd := fun _ ↦ rfl
        map_fst := fun _ _ ↦ rfl
        map_snd := fun _ _ ↦ rfl } := rfl

@[simp] theorem const_fst (k : ℕ) (R : BinaryRel.{u}) :
    (const.{u} k R).fst = OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.fst := rfl

@[simp] theorem const_snd (k : ℕ) (R : BinaryRel.{u}) :
    (const.{u} k R).snd = OmegaCocontFunctor.const (Fin k → Type u) (Type u) R.snd := rfl

@[simp] theorem const_rel (k : ℕ) (R : BinaryRel.{u}) :
    (const.{u} k R).rel = OmegaCocontFunctor.const (Fin k → BinaryRel.{u}) BinaryRel.{u} R := rfl

@[simp] theorem const_applyRel (k : ℕ) (R : BinaryRel.{u}) (S : Fin k → BinaryRel.{u}) :
    (const.{u} k R).applyRel S = R := rfl

/-- Constant embedding `BinaryRel.{u} ⥤ RelTransformer.{u} k`. -/
@[expose] def constFunctor (k : ℕ) : BinaryRel.{u} ⥤ RelTransformer.{u} k where
  obj R := const.{u} k R
  map f :=
    { fst := { app := fun _ ↦ ↾f.fst }
      snd := { app := fun _ ↦ ↾f.snd }
      map_rel := fun _ _ _ h ↦ f.map_rel h }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem constFunctor_def (k : ℕ) :
    constFunctor.{u} k =
      { obj := fun R ↦ const.{u} k R
        map := fun f ↦
          { fst := { app := fun _ ↦ ↾f.fst }
            snd := { app := fun _ ↦ ↾f.snd }
            map_rel := fun _ _ _ h ↦ f.map_rel h }
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

@[simp] theorem constFunctor_obj (k : ℕ) (R : BinaryRel.{u}) :
    (constFunctor.{u} k).obj R = const.{u} k R := rfl

@[simp] theorem constFunctor_map_fst (k : ℕ) {R S : BinaryRel.{u}} (f : R ⟶ S)
    (X : Fin k → Type u) :
    ((constFunctor.{u} k).map f).fst.app X = ↾f.fst := rfl

@[simp] theorem constFunctor_map_snd (k : ℕ) {R S : BinaryRel.{u}} (f : R ⟶ S)
    (Y : Fin k → Type u) :
    ((constFunctor.{u} k).map f).snd.app Y = ↾f.snd := rfl

/-- Initial `k`-ary relation transformer $K_0 = \mathrm{const}\ \bot$. -/
@[expose] def initial (k : ℕ) : RelTransformer.{u} k := const.{u} k BinaryRel.initial.{u}

theorem initial_def (k : ℕ) : initial.{u} k = const.{u} k BinaryRel.initial.{u} := rfl

@[simp] theorem initial_fst (k : ℕ) :
    (initial.{u} k).fst = OmegaCocontFunctor.zeroType (Fin k → Type u) := rfl

@[simp] theorem initial_snd (k : ℕ) :
    (initial.{u} k).snd = OmegaCocontFunctor.zeroType (Fin k → Type u) := rfl

@[simp] theorem initial_applyRel (k : ℕ) (S : Fin k → BinaryRel.{u}) :
    (initial.{u} k).applyRel S = BinaryRel.initial.{u} := rfl

/-- `RelTransformer.initial.{u} k` is initial in `RelTransformer.{u} k`. -/
@[expose] def isInitialInitial (k : ℕ) : IsInitial (initial.{u} k) :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { fst := { app := fun _ ↦ ↾fun x ↦ PEmpty.elim x }
        snd := { app := fun _ ↦ ↾fun y ↦ PEmpty.elim y }
        map_rel := fun _ x _ _ ↦ PEmpty.elim x })
    fun _ _ ↦ hom_ext
      (OmegaCocontFunctor.hom_ext fun _ ↦
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ PEmpty.elim x)))
      (OmegaCocontFunctor.hom_ext fun _ ↦
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun y ↦ PEmpty.elim y)))

instance instHasInitial (k : ℕ) : HasInitial (RelTransformer.{u} k) :=
  (isInitialInitial k).hasInitial

/-- Terminal `k`-ary relation transformer $\mathrm{const}\ \top$. -/
@[expose] def terminal (k : ℕ) : RelTransformer.{u} k := const.{u} k BinaryRel.terminal.{u}

theorem terminal_def (k : ℕ) : terminal.{u} k = const.{u} k BinaryRel.terminal.{u} := rfl

@[simp] theorem terminal_fst (k : ℕ) :
    (terminal.{u} k).fst = OmegaCocontFunctor.oneType (Fin k → Type u) := rfl

@[simp] theorem terminal_snd (k : ℕ) :
    (terminal.{u} k).snd = OmegaCocontFunctor.oneType (Fin k → Type u) := rfl

@[simp] theorem terminal_applyRel (k : ℕ) (S : Fin k → BinaryRel.{u}) :
    (terminal.{u} k).applyRel S = BinaryRel.terminal.{u} := rfl

/-- `RelTransformer.terminal.{u} k` is terminal in `RelTransformer.{u} k`. -/
@[expose] def isTerminalTerminal (k : ℕ) : IsTerminal (terminal.{u} k) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { fst := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
        snd := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
        map_rel := fun _ _ _ _ ↦ trivial })
    fun _ _ ↦ hom_ext
      (OmegaCocontFunctor.hom_ext fun _ ↦
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ ↦
          Subsingleton.elim (α := PUnit.{u + 1}) _ _)))
      (OmegaCocontFunctor.hom_ext fun _ ↦
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ ↦
          Subsingleton.elim (α := PUnit.{u + 1}) _ _)))

instance instHasTerminal (k : ℕ) : HasTerminal (RelTransformer.{u} k) :=
  (isTerminalTerminal k).hasTerminal

/-- The `i`-th projection `k`-ary relation transformer sending `R` to `R i`. -/
@[expose] def proj (k : ℕ) (i : Fin k) : RelTransformer.{u} k where
  fst := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i
  snd := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i
  rel := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ BinaryRel.{u}) i
  rel_fst _ := rfl
  rel_snd _ := rfl
  map_fst _ _ := rfl
  map_snd _ _ := rfl

theorem proj_def (k : ℕ) (i : Fin k) :
    proj.{u} k i =
      { fst := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i
        snd := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i
        rel := OmegaCocontFunctor.piEval (fun _ : Fin k ↦ BinaryRel.{u}) i
        rel_fst := fun _ ↦ rfl
        rel_snd := fun _ ↦ rfl
        map_fst := fun _ _ ↦ rfl
        map_snd := fun _ _ ↦ rfl } := rfl

@[simp] theorem proj_fst (k : ℕ) (i : Fin k) :
    (proj.{u} k i).fst = OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i := rfl

@[simp] theorem proj_snd (k : ℕ) (i : Fin k) :
    (proj.{u} k i).snd = OmegaCocontFunctor.piEval (fun _ : Fin k ↦ Type u) i := rfl

@[simp] theorem proj_rel (k : ℕ) (i : Fin k) :
    (proj.{u} k i).rel = OmegaCocontFunctor.piEval (fun _ : Fin k ↦ BinaryRel.{u}) i := rfl

@[simp] theorem proj_applyRel (k : ℕ) (i : Fin k) (R : Fin k → BinaryRel.{u}) :
    (proj.{u} k i).applyRel R = R i := rfl

/-- Filtered-colimit preservation for the pointwise sum relation functor. -/
theorem preservesFilteredColimitsOfSize_sumRel {k : ℕ} (F G : RelTransformer.{u} k) :
    PreservesFilteredColimitsOfSize.{u, u}
      (relFunctorOfSetRel (F.fst.sumType G.fst) (F.snd.sumType G.snd)
        (fun R ↦ (BinaryRel.sum (F.applyRel R) (G.applyRel R)).rel)
        (fun {R S} (f : R ⟶ S) {_ _} h ↦
          (BinaryRel.sumMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)) := by
  refine preservesFilteredColimits_relFunctorOfSetRel _ _ _ _ fun hc a b hab ↦ ?_
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨j, a', b', ha', hb', hab'⟩ :=
      (BinaryRel.rel_of_isColimit (isColimitOfPreserves F.applyRelFunctor hc) a b).mp hab
    exact ⟨j, Sum.inl a', Sum.inl b', congrArg Sum.inl ha', congrArg Sum.inl hb', hab'⟩
  · exact False.elim hab
  · exact False.elim hab
  · obtain ⟨j, a', b', ha', hb', hab'⟩ :=
      (BinaryRel.rel_of_isColimit (isColimitOfPreserves G.applyRelFunctor hc) a b).mp hab
    exact ⟨j, Sum.inr a', Sum.inr b', congrArg Sum.inr ha', congrArg Sum.inr hb', hab'⟩

/-- Pointwise disjoint union `F.sum G` of two `k`-ary relation transformers. -/
@[expose] def sum {k : ℕ} (F G : RelTransformer.{u} k) : RelTransformer.{u} k :=
  mkOfRel (F.fst.sumType G.fst) (F.snd.sumType G.snd)
    (fun R ↦ (BinaryRel.sum (F.applyRel R) (G.applyRel R)).rel)
    (fun {R S} (f : R ⟶ S) {_ _} h ↦
      (BinaryRel.sumMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)
    (preservesFilteredColimitsOfSize_sumRel F G)

theorem sum_def {k : ℕ} (F G : RelTransformer.{u} k) :
    F.sum G =
      mkOfRel (F.fst.sumType G.fst) (F.snd.sumType G.snd)
        (fun R ↦ (BinaryRel.sum (F.applyRel R) (G.applyRel R)).rel)
        (fun {R S} (f : R ⟶ S) {_ _} h ↦
          (BinaryRel.sumMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)
        (preservesFilteredColimitsOfSize_sumRel F G) := rfl

@[simp] theorem sum_fst {k : ℕ} (F G : RelTransformer.{u} k) :
    (F.sum G).fst = F.fst.sumType G.fst := rfl

@[simp] theorem sum_snd {k : ℕ} (F G : RelTransformer.{u} k) :
    (F.sum G).snd = F.snd.sumType G.snd := rfl

@[simp] theorem sum_applyRel {k : ℕ} (F G : RelTransformer.{u} k) (R : Fin k → BinaryRel.{u}) :
    (F.sum G).applyRel R = BinaryRel.sum (F.applyRel R) (G.applyRel R) := rfl

/-- Left coproduct injection `F ⟶ F.sum G`. -/
@[expose] def sumInl {k : ℕ} (F G : RelTransformer.{u} k) : F ⟶ F.sum G where
  fst := { app := fun X ↦ (↾Sum.inl : F.fst.obj X ⟶ (F.sum G).fst.obj X), naturality :=
    fun _ _ _ ↦ rfl }
  snd := { app := fun Y ↦ (↾Sum.inl : F.snd.obj Y ⟶ (F.sum G).snd.obj Y), naturality :=
    fun _ _ _ ↦ rfl }
  map_rel _ _ _ h := h

/-- Right coproduct injection `G ⟶ F.sum G`. -/
@[expose] def sumInr {k : ℕ} (F G : RelTransformer.{u} k) : G ⟶ F.sum G where
  fst := { app := fun X ↦ (↾Sum.inr : G.fst.obj X ⟶ (F.sum G).fst.obj X), naturality :=
    fun _ _ _ ↦ rfl }
  snd := { app := fun Y ↦ (↾Sum.inr : G.snd.obj Y ⟶ (F.sum G).snd.obj Y), naturality :=
    fun _ _ _ ↦ rfl }
  map_rel _ _ _ h := h

/-- Coproduct pairing `F.sum G ⟶ H` from `δ : F ⟶ H` and `η : G ⟶ H`. -/
@[expose] def sumDesc {k : ℕ} {F G H : RelTransformer.{u} k} (δ : F ⟶ H) (η : G ⟶ H) :
    F.sum G ⟶ H where
  fst :=
    { app := fun X ↦ (↾Sum.elim (δ.fst.app X) (η.fst.app X) :
        (F.sum G).fst.obj X ⟶ H.fst.obj X)
      naturality := fun X Y f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
        funext fun (z : F.fst.obj X ⊕ G.fst.obj X) ↦ by
          cases z with
          | inl x => exact congr_hom (δ.fst.naturality f) x
          | inr x => exact congr_hom (η.fst.naturality f) x }
  snd :=
    { app := fun Y ↦ (↾Sum.elim (δ.snd.app Y) (η.snd.app Y) :
        (F.sum G).snd.obj Y ⟶ H.snd.obj Y)
      naturality := fun X Y f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
        funext fun (z : F.snd.obj X ⊕ G.snd.obj X) ↦ by
          cases z with
          | inl y => exact congr_hom (δ.snd.naturality f) y
          | inr y => exact congr_hom (η.snd.naturality f) y }
  map_rel R x y hxy := by
    rcases x with x | x <;> rcases y with y | y
    · exact δ.map_rel R x y hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact η.map_rel R x y hxy

@[simp] theorem sumInl_fst_app {k : ℕ} (F G : RelTransformer.{u} k) (X : Fin k → Type u) :
    (sumInl F G).fst.app X = (↾Sum.inl : F.fst.obj X ⟶ (F.sum G).fst.obj X) := rfl

@[simp] theorem sumInl_snd_app {k : ℕ} (F G : RelTransformer.{u} k) (Y : Fin k → Type u) :
    (sumInl F G).snd.app Y = (↾Sum.inl : F.snd.obj Y ⟶ (F.sum G).snd.obj Y) := rfl

@[simp] theorem sumInr_fst_app {k : ℕ} (F G : RelTransformer.{u} k) (X : Fin k → Type u) :
    (sumInr F G).fst.app X = (↾Sum.inr : G.fst.obj X ⟶ (F.sum G).fst.obj X) := rfl

@[simp] theorem sumInr_snd_app {k : ℕ} (F G : RelTransformer.{u} k) (Y : Fin k → Type u) :
    (sumInr F G).snd.app Y = (↾Sum.inr : G.snd.obj Y ⟶ (F.sum G).snd.obj Y) := rfl

@[simp] theorem sumDesc_fst_app {k : ℕ} {F G H : RelTransformer.{u} k} (δ : F ⟶ H) (η : G ⟶ H)
    (X : Fin k → Type u) :
    (sumDesc δ η).fst.app X =
      (↾Sum.elim (δ.fst.app X) (η.fst.app X) : (F.sum G).fst.obj X ⟶ H.fst.obj X) := rfl

@[simp] theorem sumDesc_snd_app {k : ℕ} {F G H : RelTransformer.{u} k} (δ : F ⟶ H) (η : G ⟶ H)
    (Y : Fin k → Type u) :
    (sumDesc δ η).snd.app Y =
      (↾Sum.elim (δ.snd.app Y) (η.snd.app Y) : (F.sum G).snd.obj Y ⟶ H.snd.obj Y) := rfl

private lemma applyRelMap_comp_fst {k : ℕ} (F : RelTransformer.{u} k)
    {R S T : Fin k → BinaryRel.{u}} (f : R ⟶ S) (g : S ⟶ T) (a : (F.applyRel R).fst) :
    (F.applyRelMap g).fst ((F.applyRelMap f).fst a) = (F.applyRelMap (f ≫ g)).fst a := by
  have hw : F.applyRelMap f ≫ F.applyRelMap g = F.applyRelMap (f ≫ g) :=
    (F.applyRelFunctor.map_comp f g).symm
  exact congrFun (congrArg BinaryRel.Hom.fst hw) a

private lemma applyRelMap_comp_snd {k : ℕ} (F : RelTransformer.{u} k)
    {R S T : Fin k → BinaryRel.{u}} (f : R ⟶ S) (g : S ⟶ T) (b : (F.applyRel R).snd) :
    (F.applyRelMap g).snd ((F.applyRelMap f).snd b) = (F.applyRelMap (f ≫ g)).snd b := by
  have hw : F.applyRelMap f ≫ F.applyRelMap g = F.applyRelMap (f ≫ g) :=
    (F.applyRelFunctor.map_comp f g).symm
  exact congrFun (congrArg BinaryRel.Hom.snd hw) b

/-- Filtered-colimit preservation for the pointwise Cartesian product relation functor. -/
theorem preservesFilteredColimitsOfSize_prodRel {k : ℕ} (F G : RelTransformer.{u} k) :
    PreservesFilteredColimitsOfSize.{u, u}
      (relFunctorOfSetRel (F.fst.prodType G.fst) (F.snd.prodType G.snd)
        (fun R ↦ (BinaryRel.prod (F.applyRel R) (G.applyRel R)).rel)
        (fun {R S} (f : R ⟶ S) {_ _} h ↦
          (BinaryRel.prodMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)) := by
  refine preservesFilteredColimits_relFunctorOfSetRel _ _ _ _ fun {J _ _ K c} hc a b hab ↦ ?_
  obtain ⟨j₁, a₁', b₁', ha₁', hb₁', hab₁'⟩ :=
    (BinaryRel.rel_of_isColimit (isColimitOfPreserves F.applyRelFunctor hc) a.1 b.1).mp hab.1
  obtain ⟨j₂, a₂', b₂', ha₂', hb₂', hab₂'⟩ :=
    (BinaryRel.rel_of_isColimit (isColimitOfPreserves G.applyRelFunctor hc) a.2 b.2).mp hab.2
  let m := IsFiltered.max j₁ j₂
  let u₁ : j₁ ⟶ m := IsFiltered.leftToMax j₁ j₂
  let u₂ : j₂ ⟶ m := IsFiltered.rightToMax j₁ j₂
  refine ⟨m, ((F.applyRelMap (K.map u₁)).fst a₁', (G.applyRelMap (K.map u₂)).fst a₂'),
    ((F.applyRelMap (K.map u₁)).snd b₁', (G.applyRelMap (K.map u₂)).snd b₂'),
    Prod.ext ((applyRelMap_comp_fst F _ _ a₁').trans (by rw [c.w u₁]; exact ha₁'))
      ((applyRelMap_comp_fst G _ _ a₂').trans (by rw [c.w u₂]; exact ha₂')),
    Prod.ext ((applyRelMap_comp_snd F _ _ b₁').trans (by rw [c.w u₁]; exact hb₁'))
      ((applyRelMap_comp_snd G _ _ b₂').trans (by rw [c.w u₂]; exact hb₂')),
    ⟨(F.applyRelMap (K.map u₁)).map_rel hab₁', (G.applyRelMap (K.map u₂)).map_rel hab₂'⟩⟩

/-- Pointwise Cartesian product `F.prod G` of two `k`-ary relation transformers. -/
@[expose] def prod {k : ℕ} (F G : RelTransformer.{u} k) : RelTransformer.{u} k :=
  mkOfRel (F.fst.prodType G.fst) (F.snd.prodType G.snd)
    (fun R ↦ (BinaryRel.prod (F.applyRel R) (G.applyRel R)).rel)
    (fun {R S} (f : R ⟶ S) {_ _} h ↦
      (BinaryRel.prodMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)
    (preservesFilteredColimitsOfSize_prodRel F G)

theorem prod_def {k : ℕ} (F G : RelTransformer.{u} k) :
    F.prod G =
      mkOfRel (F.fst.prodType G.fst) (F.snd.prodType G.snd)
        (fun R ↦ (BinaryRel.prod (F.applyRel R) (G.applyRel R)).rel)
        (fun {R S} (f : R ⟶ S) {_ _} h ↦
          (BinaryRel.prodMap (F.applyRelMap f) (G.applyRelMap f)).map_rel h)
        (preservesFilteredColimitsOfSize_prodRel F G) := rfl

@[simp] theorem prod_fst {k : ℕ} (F G : RelTransformer.{u} k) :
    (F.prod G).fst = F.fst.prodType G.fst := rfl

@[simp] theorem prod_snd {k : ℕ} (F G : RelTransformer.{u} k) :
    (F.prod G).snd = F.snd.prodType G.snd := rfl

@[simp] theorem prod_applyRel {k : ℕ} (F G : RelTransformer.{u} k) (R : Fin k → BinaryRel.{u}) :
    (F.prod G).applyRel R = BinaryRel.prod (F.applyRel R) (G.applyRel R) := rfl

/-- First product projection `F.prod G ⟶ F`. -/
@[expose] def prodFst {k : ℕ} (F G : RelTransformer.{u} k) : F.prod G ⟶ F where
  fst := { app := fun X ↦ (↾_root_.Prod.fst : (F.prod G).fst.obj X ⟶ F.fst.obj X), naturality :=
    fun _ _ _ ↦ rfl }
  snd := { app := fun Y ↦ (↾_root_.Prod.fst : (F.prod G).snd.obj Y ⟶ F.snd.obj Y), naturality :=
    fun _ _ _ ↦ rfl }
  map_rel _ _ _ h := h.1

/-- Second product projection `F.prod G ⟶ G`. -/
@[expose] def prodSnd {k : ℕ} (F G : RelTransformer.{u} k) : F.prod G ⟶ G where
  fst := { app := fun X ↦ (↾_root_.Prod.snd : (F.prod G).fst.obj X ⟶ G.fst.obj X), naturality :=
    fun _ _ _ ↦ rfl }
  snd := { app := fun Y ↦ (↾_root_.Prod.snd : (F.prod G).snd.obj Y ⟶ G.snd.obj Y), naturality :=
    fun _ _ _ ↦ rfl }
  map_rel _ _ _ h := h.2

/-- Product pairing `H ⟶ F.prod G` from `δ : H ⟶ F` and `η : H ⟶ G`. -/
@[expose] def prodLift {k : ℕ} {H F G : RelTransformer.{u} k} (δ : H ⟶ F) (η : H ⟶ G) :
    H ⟶ F.prod G where
  fst :=
    { app := fun X ↦ (↾(fun x ↦ (δ.fst.app X x, η.fst.app X x)) :
        H.fst.obj X ⟶ (F.prod G).fst.obj X)
      naturality := fun X Y f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
        funext fun (x : H.fst.obj X) ↦ by
          change (δ.fst.app Y (H.fst.map f x), η.fst.app Y (H.fst.map f x)) =
            (F.fst.map f (δ.fst.app X x), G.fst.map f (η.fst.app X x))
          exact Prod.ext (congr_hom (δ.fst.naturality f) x) (congr_hom (η.fst.naturality f) x) }
  snd :=
    { app := fun Y ↦ (↾(fun y ↦ (δ.snd.app Y y, η.snd.app Y y)) :
        H.snd.obj Y ⟶ (F.prod G).snd.obj Y)
      naturality := fun X Y f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
        funext fun (y : H.snd.obj X) ↦ by
          change (δ.snd.app Y (H.snd.map f y), η.snd.app Y (H.snd.map f y)) =
            (F.snd.map f (δ.snd.app X y), G.snd.map f (η.snd.app X y))
          exact Prod.ext (congr_hom (δ.snd.naturality f) y) (congr_hom (η.snd.naturality f) y) }
  map_rel R x y hxy := ⟨δ.map_rel R x y hxy, η.map_rel R x y hxy⟩

@[simp] theorem prodFst_fst_app {k : ℕ} (F G : RelTransformer.{u} k) (X : Fin k → Type u) :
    (prodFst F G).fst.app X = (↾_root_.Prod.fst : (F.prod G).fst.obj X ⟶ F.fst.obj X) := rfl

@[simp] theorem prodFst_snd_app {k : ℕ} (F G : RelTransformer.{u} k) (Y : Fin k → Type u) :
    (prodFst F G).snd.app Y = (↾_root_.Prod.fst : (F.prod G).snd.obj Y ⟶ F.snd.obj Y) := rfl

@[simp] theorem prodSnd_fst_app {k : ℕ} (F G : RelTransformer.{u} k) (X : Fin k → Type u) :
    (prodSnd F G).fst.app X = (↾_root_.Prod.snd : (F.prod G).fst.obj X ⟶ G.fst.obj X) := rfl

@[simp] theorem prodSnd_snd_app {k : ℕ} (F G : RelTransformer.{u} k) (Y : Fin k → Type u) :
    (prodSnd F G).snd.app Y = (↾_root_.Prod.snd : (F.prod G).snd.obj Y ⟶ G.snd.obj Y) := rfl

@[simp] theorem prodLift_fst_app {k : ℕ} {H F G : RelTransformer.{u} k} (δ : H ⟶ F) (η : H ⟶ G)
    (X : Fin k → Type u) :
    (prodLift δ η).fst.app X =
      (↾(fun x ↦ (δ.fst.app X x, η.fst.app X x)) : H.fst.obj X ⟶ (F.prod G).fst.obj X) := rfl

@[simp] theorem prodLift_snd_app {k : ℕ} {H F G : RelTransformer.{u} k} (δ : H ⟶ F) (η : H ⟶ G)
    (Y : Fin k → Type u) :
    (prodLift δ η).snd.app Y =
      (↾(fun y ↦ (δ.snd.app Y y, η.snd.app Y y)) : H.snd.obj Y ⟶ (F.prod G).snd.obj Y) := rfl

/-- Composition / substitution `F.comp G : RelTransformer.{u} k` of an `m`-ary relation
transformer `F` with an `m`-tuple `G : Fin m → RelTransformer.{u} k`. -/
@[expose] def comp {k m : ℕ} (F : RelTransformer.{u} m) (G : Fin m → RelTransformer.{u} k) :
    RelTransformer.{u} k where
  fst := (OmegaCocontFunctor.piFan (fun i ↦ (G i).fst)).comp F.fst
  snd := (OmegaCocontFunctor.piFan (fun i ↦ (G i).snd)).comp F.snd
  rel := (OmegaCocontFunctor.piFan (fun i ↦
    ({ toFunctor := (G i).applyRelFunctor
       preserves := (G i).instPreservesFilteredColimitsApplyRelFunctor } :
      OmegaCocontFunctor.{u, u} (Fin k → BinaryRel.{u}) BinaryRel.{u}))).comp F.rel
  rel_fst R := F.rel_fst (fun i ↦ (G i).applyRel R)
  rel_snd R := F.rel_snd (fun i ↦ (G i).applyRel R)
  map_fst f x := F.map_fst (fun i ↦ (G i).applyRelMap f) x
  map_snd f y := F.map_snd (fun i ↦ (G i).applyRelMap f) y

theorem comp_def {k m : ℕ} (F : RelTransformer.{u} m) (G : Fin m → RelTransformer.{u} k) :
    F.comp G =
      { fst := (OmegaCocontFunctor.piFan (fun i ↦ (G i).fst)).comp F.fst
        snd := (OmegaCocontFunctor.piFan (fun i ↦ (G i).snd)).comp F.snd
        rel := (OmegaCocontFunctor.piFan (fun i ↦
          ({ toFunctor := (G i).applyRelFunctor
             preserves := (G i).instPreservesFilteredColimitsApplyRelFunctor } :
            OmegaCocontFunctor.{u, u} (Fin k → BinaryRel.{u}) BinaryRel.{u}))).comp F.rel
        rel_fst := fun R ↦ F.rel_fst (fun i ↦ (G i).applyRel R)
        rel_snd := fun R ↦ F.rel_snd (fun i ↦ (G i).applyRel R)
        map_fst := fun f x ↦ F.map_fst (fun i ↦ (G i).applyRelMap f) x
        map_snd := fun f y ↦ F.map_snd (fun i ↦ (G i).applyRelMap f) y } := rfl

@[simp] theorem comp_fst_obj {k m : ℕ} (F : RelTransformer.{u} m)
    (G : Fin m → RelTransformer.{u} k) (X : Fin k → Type u) :
    (F.comp G).fst.obj X = F.fst.obj (fun i ↦ (G i).fst.obj X) := rfl

@[simp] theorem comp_snd_obj {k m : ℕ} (F : RelTransformer.{u} m)
    (G : Fin m → RelTransformer.{u} k) (Y : Fin k → Type u) :
    (F.comp G).snd.obj Y = F.snd.obj (fun i ↦ (G i).snd.obj Y) := rfl

@[simp] theorem comp_applyRel {k m : ℕ} (F : RelTransformer.{u} m)
    (G : Fin m → RelTransformer.{u} k) (R : Fin k → BinaryRel.{u}) :
    (F.comp G).applyRel R = F.applyRel (fun i ↦ (G i).applyRel R) := rfl

/-- Evaluation at the empty tuple `Fin.elim0` giving `RelTransformer.{u} 0 ⥤ BinaryRel.{u}`. -/
@[expose] def eval0 : RelTransformer.{u} 0 ⥤ BinaryRel.{u} where
  obj F := F.applyRel Fin.elim0
  map {F G} δ :=
    ({ fst := ⇑(δ.fst.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst))
       snd := ⇑(δ.snd.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd))
       map_rel := fun {x y} h ↦ δ.map_rel Fin.elim0 x y h } :
      F.applyRel Fin.elim0 ⟶ G.applyRel Fin.elim0)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem eval0_def :
    eval0.{u} =
      { obj := fun F : RelTransformer.{u} 0 ↦ F.applyRel Fin.elim0
        map := fun {F G} δ ↦
          ({ fst := ⇑(δ.fst.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst))
             snd := ⇑(δ.snd.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd))
             map_rel := fun {x y} h ↦ δ.map_rel Fin.elim0 x y h } :
            F.applyRel Fin.elim0 ⟶ G.applyRel Fin.elim0)
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

@[simp] theorem eval0_obj (F : RelTransformer.{u} 0) :
    eval0.{u}.obj F = F.applyRel Fin.elim0 := rfl

@[simp] theorem eval0_map_fst {F G : RelTransformer.{u} 0} (δ : F ⟶ G) :
    (eval0.{u}.map δ).fst =
      ⇑(δ.fst.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst)) := rfl

@[simp] theorem eval0_map_snd {F G : RelTransformer.{u} 0} (δ : F ⟶ G) :
    (eval0.{u}.map δ).snd =
      ⇑(δ.snd.app (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd)) := rfl

/-- Constant embedding `BinaryRel.{u} ⥤ RelTransformer.{u} 0`. -/
@[expose] def const0 : BinaryRel.{u} ⥤ RelTransformer.{u} 0 := constFunctor.{u} 0

theorem const0_def : const0.{u} = constFunctor.{u} 0 := rfl

@[simp] theorem const0_obj (R : BinaryRel.{u}) : const0.{u}.obj R = const.{u} 0 R := rfl

@[simp] theorem const0_map_fst {R S : BinaryRel.{u}} (f : R ⟶ S) (X : Fin 0 → Type u) :
    (const0.{u}.map f).fst.app X = ↾f.fst := rfl

@[simp] theorem const0_map_snd {R S : BinaryRel.{u}} (f : R ⟶ S) (Y : Fin 0 → Type u) :
    (const0.{u}.map f).snd.app Y = ↾f.snd := rfl

/-- Equivalence `RelTransformer.{u} 0 ≌ BinaryRel.{u}` identifying $0$-ary relation
transformers with heterogeneous binary relations. -/
@[expose] def equivBinaryRel0 : RelTransformer.{u} 0 ≌ BinaryRel.{u} where
  functor := eval0
  inverse := const0
  unitIso := NatIso.ofComponents
    (fun F ↦ isoMk
      (OmegaCocontFunctor.isoMk (NatIso.ofComponents
        (fun X ↦ eqToIso (congrArg F.fst.obj
          (funext fun i ↦ Fin.elim0 i : X = fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst)))
        fun {X Y} f ↦ by
          obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst) = X :=
            funext fun i ↦ Fin.elim0 i
          obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst) = Y :=
            funext fun i ↦ Fin.elim0 i
          obtain rfl : f = 𝟙 _ := funext fun i ↦ Fin.elim0 i
          dsimp [eval0, const0, const]
          simp [F.fst.map_id]))
      (OmegaCocontFunctor.isoMk (NatIso.ofComponents
        (fun Y ↦ eqToIso (congrArg F.snd.obj
          (funext fun i ↦ Fin.elim0 i : Y = fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd)))
        fun {X Y} f ↦ by
          obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd) = X :=
            funext fun i ↦ Fin.elim0 i
          obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd) = Y :=
            funext fun i ↦ Fin.elim0 i
          obtain rfl : f = 𝟙 _ := funext fun i ↦ Fin.elim0 i
          dsimp [eval0, const0, const]
          simp [F.snd.map_id]))
      fun R x y ↦ by
        obtain rfl : (Fin.elim0 : Fin 0 → BinaryRel.{u}) = R := funext fun i ↦ Fin.elim0 i
        rfl)
    fun {F G} δ ↦ hom_ext
      (OmegaCocontFunctor.hom_ext fun X ↦ by
        obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).fst) = X :=
          funext fun i ↦ Fin.elim0 i
        rfl)
      (OmegaCocontFunctor.hom_ext fun Y ↦ by
        obtain rfl : (fun i ↦ (Fin.elim0 i : BinaryRel.{u}).snd) = Y :=
          funext fun i ↦ Fin.elim0 i
        rfl)
  counitIso := Iso.refl _
  functor_unitIso_comp F := BinaryRel.hom_ext rfl rfl

theorem equivBinaryRel0_def :
    equivBinaryRel0.{u} =
      { functor := eval0
        inverse := const0
        unitIso := equivBinaryRel0.{u}.unitIso
        counitIso := Iso.refl _
        functor_unitIso_comp := equivBinaryRel0.{u}.functor_unitIso_comp } := rfl

@[simp] theorem equivBinaryRel0_functor : equivBinaryRel0.{u}.functor = eval0 := rfl

@[simp] theorem equivBinaryRel0_inverse : equivBinaryRel0.{u}.inverse = const0 := rfl

end AlgebraicCombinators

section Colimits

variable {k : ℕ} {J : Type w₀} [Category.{w₀'} J]

/-- Componentwise colimit relation set at `R : Fin k → BinaryRel.{u}`. -/
@[expose] noncomputable def colimRelSet [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) (R : Fin k → BinaryRel.{u}) :
    SetRel ((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt.obj (fun i ↦ (R i).fst))
      ((OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt.obj (fun i ↦ (R i).snd)) :=
  { p | ∃ (j : J) (a : (D.obj j).fst.obj (fun i ↦ (R i).fst))
      (b : (D.obj j).snd.obj (fun i ↦ (R i).snd)),
      ((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.app j).app
        (fun i ↦ (R i).fst) a = p.1 ∧
      ((OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.app j).app
        (fun i ↦ (R i).snd) b = p.2 ∧
      (a, b) ∈ ((D.obj j).applyRel R).rel }

theorem colimRelSet_def [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) (R : Fin k → BinaryRel.{u}) :
    colimRelSet D R =
      { p | ∃ (j : J) (a : (D.obj j).fst.obj (fun i ↦ (R i).fst))
          (b : (D.obj j).snd.obj (fun i ↦ (R i).snd)),
          ((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.app j).app
            (fun i ↦ (R i).fst) a = p.1 ∧
          ((OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.app j).app
            (fun i ↦ (R i).snd) b = p.2 ∧
          (a, b) ∈ ((D.obj j).applyRel R).rel } := rfl

/-- Functorial action of `colimRelSet D` on morphisms `f : R ⟶ S`. -/
theorem colimRelSet_map [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) {R S : Fin k → BinaryRel.{u}} (f : R ⟶ S)
    {a : (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt.obj (fun i ↦ (R i).fst)}
    {b : (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt.obj (fun i ↦ (R i).snd)}
    (hab : (a, b) ∈ colimRelSet D R) :
    ((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt.map (fun i ↦ ↾(f i).fst) a,
      (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt.map (fun i ↦ ↾(f i).snd) b) ∈
        colimRelSet D S := by
  obtain ⟨j, a', b', ha', hb', hab'⟩ := hab
  refine ⟨j, ((D.obj j).applyRelMap f).fst a', ((D.obj j).applyRelMap f).snd b', ?_, ?_,
    ((D.obj j).applyRelMap f).map_rel hab'⟩
  · have hnat := congr_hom
      (((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.app j).naturality
        (fun i ↦ ↾(f i).fst)) a'
    exact hnat.trans (congrArg _ ha')
  · have hnat := congr_hom
      (((OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.app j).naturality
        (fun i ↦ ↾(f i).snd)) b'
    exact hnat.trans (congrArg _ hb')

/-- Filtered-colimit preservation for the componentwise colimit relation functor. -/
theorem preservesFilteredColimitsOfSize_colimRel [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) :
    PreservesFilteredColimitsOfSize.{u, u}
      (relFunctorOfSetRel
        (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt
        (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt
        (colimRelSet D) (colimRelSet_map D)) := by
  refine preservesFilteredColimits_relFunctorOfSetRel _ _ _ _
    fun {I _ _ K c} hc a b ⟨j, a', b', ha', hb', hab'⟩ ↦ ?_
  let c₁ := OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)
  let c₂ := OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)
  obtain ⟨i, a'', b'', ha'', hb'', hab''⟩ :=
    (BinaryRel.rel_of_isColimit (isColimitOfPreserves (D.obj j).applyRelFunctor hc) a' b').mp hab'
  let a_i := (c₁.ι.app j).app (fun l ↦ ((K.obj i) l).fst) a''
  let b_i := (c₂.ι.app j).app (fun l ↦ ((K.obj i) l).snd) b''
  refine ⟨i, a_i, b_i, ?_, ?_, ⟨j, a'', b'', rfl, rfl, hab''⟩⟩
  · have hnat := congr_hom ((c₁.ι.app j).naturality (fun l ↦ ↾(c.ι.app i l).fst)) a''
    exact hnat.symm.trans ((congrArg ((c₁.ι.app j).app (fun l ↦ (c.pt l).fst)) ha'').trans ha')
  · have hnat := congr_hom ((c₂.ι.app j).naturality (fun l ↦ ↾(c.ι.app i l).snd)) b''
    exact hnat.symm.trans ((congrArg ((c₂.ι.app j).app (fun l ↦ (c.pt l).snd)) hb'').trans hb')

/-- Componentwise colimit cocone for `D : J ⥤ RelTransformer.{u} k` whenever `Type u` has
colimits of shape `J`. -/
@[expose] noncomputable def colimitCocone [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) : Cocone D where
  pt := mkOfRel
    (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt
    (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt
    (colimRelSet D)
    (colimRelSet_map D)
    (preservesFilteredColimitsOfSize_colimRel D)
  ι :=
    { app := fun j ↦
        { fst := (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.app j
          snd := (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.app j
          map_rel := fun _ a b hab ↦ ⟨j, a, b, rfl, rfl, hab⟩ }
      naturality := fun _ _ u ↦ hom_ext
        ((OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.naturality u)
        ((OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.naturality u) }

theorem colimitCocone_def [HasColimitsOfShape J (Type u)] (D : J ⥤ RelTransformer.{u} k) :
    colimitCocone D =
      { pt := mkOfRel
          (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt
          (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt
          (colimRelSet D)
          (colimRelSet_map D)
          (preservesFilteredColimitsOfSize_colimRel D)
        ι := (colimitCocone D).ι } := rfl

@[simp] theorem colimitCocone_pt_fst [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) :
    (colimitCocone D).pt.fst = (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).pt := rfl

@[simp] theorem colimitCocone_pt_snd [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) :
    (colimitCocone D).pt.snd = (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).pt := rfl

@[simp] theorem colimitCocone_ι_app_fst [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) (j : J) :
    ((colimitCocone D).ι.app j).fst =
      (OmegaCocontFunctor.colimitCocone (D ⋙ fstFunctor k)).ι.app j := rfl

@[simp] theorem colimitCocone_ι_app_snd [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) (j : J) :
    ((colimitCocone D).ι.app j).snd =
      (OmegaCocontFunctor.colimitCocone (D ⋙ sndFunctor k)).ι.app j := rfl

/-- Universal property showing `RelTransformer.colimitCocone D` is a colimit cocone. -/
@[expose] noncomputable def isColimitColimitCocone [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) : IsColimit (colimitCocone D) where
  desc s :=
    { fst := (OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k)).desc
        ((fstFunctor k).mapCocone s)
      snd := (OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k)).desc
        ((sndFunctor k).mapCocone s)
      map_rel := fun R x y hxy ↦ by
        change (x, y) ∈ colimRelSet D R at hxy
        obtain ⟨j, a, b, ha, hb, hab⟩ := hxy
        dsimp only at ha hb
        have h1 :
            ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k)).desc
              ((fstFunctor k).mapCocone s)).app (fun i ↦ (R i).fst) x =
            (s.ι.app j).fst.app (fun i ↦ (R i).fst) a := by
          rw [← ha]
          exact congr_hom (NatTrans.congr_app
            ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k)).fac
              ((fstFunctor k).mapCocone s) j) _) a
        have h2 :
            ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k)).desc
              ((sndFunctor k).mapCocone s)).app (fun i ↦ (R i).snd) y =
            (s.ι.app j).snd.app (fun i ↦ (R i).snd) b := by
          rw [← hb]
          exact congr_hom (NatTrans.congr_app
            ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k)).fac
              ((sndFunctor k).mapCocone s) j) _) b
        exact h1 ▸ h2 ▸ (s.ι.app j).map_rel R a b hab }
  fac s j := hom_ext
    ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k)).fac
      ((fstFunctor k).mapCocone s) j)
    ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k)).fac
      ((sndFunctor k).mapCocone s) j)
  uniq s m hm := hom_ext
    ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k)).uniq
      ((fstFunctor k).mapCocone s) m.fst fun j ↦ congrArg Hom.fst (hm j))
    ((OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k)).uniq
      ((sndFunctor k).mapCocone s) m.snd fun j ↦ congrArg Hom.snd (hm j))

noncomputable instance instHasColimitsOfShape [HasColimitsOfShape J (Type u)] :
    HasColimitsOfShape J (RelTransformer.{u} k) where
  has_colimit D := ⟨⟨colimitCocone D, isColimitColimitCocone D⟩⟩

instance instPreservesColimitsOfShapeFstFunctor [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (fstFunctor.{u} k) where
  preservesColimit {D} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D)
      (OmegaCocontFunctor.isColimitColimitCocone (D ⋙ fstFunctor k))

instance instPreservesColimitsOfShapeSndFunctor [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (sndFunctor.{u} k) where
  preservesColimit {D} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D)
      (OmegaCocontFunctor.isColimitColimitCocone (D ⋙ sndFunctor k))

/-- Characterization of the relation in the vertex of any colimit cocone in
`RelTransformer.{u} k`. -/
theorem rel_of_isColimit [HasColimitsOfShape J (Type u)]
    {D : J ⥤ RelTransformer.{u} k} {c : Cocone D} (hc : IsColimit c)
    (R : Fin k → BinaryRel.{u})
    (x : c.pt.fst.obj (fun i ↦ (R i).fst))
    (y : c.pt.snd.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ (c.pt.applyRel R).rel ↔
      ∃ (j : J) (a : (D.obj j).fst.obj (fun i ↦ (R i).fst))
        (b : (D.obj j).snd.obj (fun i ↦ (R i).snd)),
        (c.ι.app j).fst.app (fun i ↦ (R i).fst) a = x ∧
        (c.ι.app j).snd.app (fun i ↦ (R i).snd) b = y ∧
        (a, b) ∈ ((D.obj j).applyRel R).rel := by
  refine ⟨fun hxy ↦ ?_, fun ⟨j, a, b, ha, hb, hab⟩ ↦ ha ▸ hb ▸ (c.ι.app j).map_rel R a b hab⟩
  let e : (colimitCocone D).pt ≅ c.pt :=
    (isColimitColimitCocone D).coconePointUniqueUpToIso hc
  obtain ⟨j, a, b, ha, hb, hab⟩ :=
    (show (e.inv.fst.app (fun i ↦ (R i).fst) x, e.inv.snd.app (fun i ↦ (R i).snd) y) ∈
        colimRelSet D R from e.inv.map_rel R x y hxy)
  have hfac := (isColimitColimitCocone D).comp_coconePointUniqueUpToIso_hom hc j
  refine ⟨j, a, b, ?_, ?_, hab⟩
  · have h1 := congrArg (e.hom.fst.app (fun i ↦ (R i).fst)) ha
    have h1' : ((colimitCocone D).ι.app j ≫ e.hom).fst.app (fun i ↦ (R i).fst) a =
        (e.inv ≫ e.hom).fst.app (fun i ↦ (R i).fst) x := h1
    rw [hfac, e.inv_hom_id] at h1'
    exact h1'
  · have h2 := congrArg (e.hom.snd.app (fun i ↦ (R i).snd)) hb
    have h2' : ((colimitCocone D).ι.app j ≫ e.hom).snd.app (fun i ↦ (R i).snd) b =
        (e.inv ≫ e.hom).snd.app (fun i ↦ (R i).snd) y := h2
    rw [hfac, e.inv_hom_id] at h2'
    exact h2'

/-- Characterization of the relation in the chosen colimit `colimit D` in
`RelTransformer.{u} k`. -/
theorem mem_applyRel_colimit_iff [HasColimitsOfShape J (Type u)]
    (D : J ⥤ RelTransformer.{u} k) (R : Fin k → BinaryRel.{u})
    (x : (colimit D).fst.obj (fun i ↦ (R i).fst))
    (y : (colimit D).snd.obj (fun i ↦ (R i).snd)) :
    (x, y) ∈ ((colimit D).applyRel R).rel ↔
      ∃ (j : J) (a : (D.obj j).fst.obj (fun i ↦ (R i).fst))
        (b : (D.obj j).snd.obj (fun i ↦ (R i).snd)),
        (colimit.ι D j).fst.app (fun i ↦ (R i).fst) a = x ∧
        (colimit.ι D j).snd.app (fun i ↦ (R i).snd) b = y ∧
        (a, b) ∈ ((D.obj j).applyRel R).rel :=
  rel_of_isColimit (colimit.isColimit D) R x y

end Colimits

end RelTransformer

end RelTransformerDef

end CategoryTheory
