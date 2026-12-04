module

public import PaperLib.CategoryTheory.HigherToposAlgebra.PosetGluing
public import PaperLib.CategoryTheory.HigherToposAlgebra.SkeletalLift
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex

import PaperLib.CategoryTheory.HigherToposAlgebra.PosetAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Plain Comma Simplicial Set and Single-Simplex Terminal Filling

Defines the plain comma simplicial set `SSet.MPlain F` for a morphism `F : B ⟶ C` with projections
`pPlain F : MPlain F ⟶ C` and `bPlain F : MPlain F ⟶ B`, exact roundtrip constructors
`MPlain.ofTriple` and `MPlain.toHomotopy`, and proves the single-simplex terminal filling lemma
`SSet.mPlain_terminal_fill` using `KPlainSubcomplex.glue`,
`innerAnodyneExtensions_KPlainSubcomplex`, and `nerveQPlain_glue`.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MorphismProperty

namespace SSet

/-! ### 1. The plain comma simplicial set `MPlain F` -/

section MPlainDef

variable {B C : SSet.{u}}

private lemma nerveMap_id_eq {α : Type u} [Preorder α] :
    nerveMap (𝟭 α) = 𝟙 (nerve α) :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma nerveMap_comp_eq {α β γ : Type u} [Preorder α] [Preorder β] [Preorder γ]
    (F : α ⥤ β) (G : β ⥤ γ) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma qPlain_map_id (n : ℕ) :
    (QPlain.map.{u} (𝟙 ⦋n⦌)).monotone.functor = 𝟭 (QPlain.{u} n) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma qPlain_map_comp {l m n : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QPlain.map.{u} (ψ ≫ φ)).monotone.functor =
      (QPlain.map.{u} ψ).monotone.functor ⋙ (QPlain.map.{u} φ).monotone.functor :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma nerveMap_qPlain_ofLeft_comp_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (QPlain.ofLeft.{u} m).monotone.functor ≫
        nerveMap (QPlain.map.{u} φ).monotone.functor =
      nerveMap (uliftOrderHom.{u} φ).monotone.functor ≫
        nerveMap (QPlain.ofLeft.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1

private lemma nerveMap_qPlain_ofRight_comp_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (QPlain.ofRight.{u} m).monotone.functor ≫
        nerveMap (QPlain.map.{u} φ).monotone.functor =
      nerveMap (uliftOrderHom.{u} φ).monotone.functor ≫
        nerveMap (QPlain.ofRight.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1

/-- An `n`-simplex of `MPlain F` consists of `b : B _⦋n⦌`, `c : C _⦋n⦌`, and a natural map
`h : nerve (QPlain n) ⟶ C` restricting on `Δ[n] × {0}` to `F(b)` and on `Δ[n] × {1}` to `c`. -/
@[ext]
structure MPlainSimplex (F : B ⟶ C) (n : ℕ) where
  /-- Simplex in `B`. -/
  b : B _⦋n⦌
  /-- Simplex in `C`. -/
  c : C _⦋n⦌
  /-- Cylinder morphism `nerve (QPlain n) ⟶ C`. -/
  h : nerve (QPlain.{u} n) ⟶ C
  /-- Lower boundary matches `F(b)`. -/
  left_eq : nerveMap (QPlain.ofLeft.{u} n).monotone.functor ≫ h =
    (stdSimplex.isoNerve n).inv ≫ yonedaEquiv.symm b ≫ F
  /-- Upper boundary matches `c`. -/
  right_eq : nerveMap (QPlain.ofRight.{u} n).monotone.functor ≫ h =
    (stdSimplex.isoNerve n).inv ≫ yonedaEquiv.symm c

/-- Functorial simplicial action on `MPlainSimplex F`. -/
@[expose] def MPlainSimplex.map {F : B ⟶ C} {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : MPlainSimplex F n) :
    MPlainSimplex F m where
  b := B.map φ.op s.b
  c := C.map φ.op s.c
  h := nerveMap (QPlain.map.{u} φ).monotone.functor ≫ s.h
  left_eq := by
    rw [← Category.assoc, nerveMap_qPlain_ofLeft_comp_map, Category.assoc, s.left_eq,
      ← Category.assoc, nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
      ← Category.assoc (stdSimplex.map φ), yonedaEquiv_symm_naturality_left]
  right_eq := by
    rw [← Category.assoc, nerveMap_qPlain_ofRight_comp_map, Category.assoc, s.right_eq,
      ← Category.assoc, nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
      yonedaEquiv_symm_naturality_left]

/-- The plain comma simplicial set `MPlain F` whose `n`-simplices are `MPlainSimplex F n`. -/
@[expose] def MPlain (F : B ⟶ C) : SSet.{u} where
  obj m := MPlainSimplex F m.unop.len
  map φ := TypeCat.ofHom (MPlainSimplex.map φ.unop)
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ MPlainSimplex.ext ?_ ?_ ?_
    · change B.map (𝟙 _) s.b = s.b; rw [B.map_id]; rfl
    · change C.map (𝟙 _) s.c = s.c; rw [C.map_id]; rfl
    · change nerveMap (QPlain.map.{u} (𝟙 _)).monotone.functor ≫ s.h = s.h
      rw [qPlain_map_id, nerveMap_id_eq, Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ MPlainSimplex.ext ?_ ?_ ?_
    · exact ConcreteCategory.congr_hom (B.map_comp f g) s.b
    · exact ConcreteCategory.congr_hom (C.map_comp f g) s.c
    · change nerveMap (QPlain.map.{u} (g.unop ≫ f.unop)).monotone.functor ≫ s.h =
        nerveMap (QPlain.map.{u} g.unop).monotone.functor ≫
          nerveMap (QPlain.map.{u} f.unop).monotone.functor ≫ s.h
      rw [qPlain_map_comp, nerveMap_comp_eq, Category.assoc]

@[simp]
lemma MPlain_map_b (F : B ⟶ C) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : (MPlain F) _⦋n⦌) :
    ((MPlain F).map φ.op s).b = B.map φ.op s.b := rfl

@[simp]
lemma MPlain_map_c (F : B ⟶ C) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : (MPlain F) _⦋n⦌) :
    ((MPlain F).map φ.op s).c = C.map φ.op s.c := rfl

@[simp]
lemma MPlain_map_h (F : B ⟶ C) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : (MPlain F) _⦋n⦌) :
    ((MPlain F).map φ.op s).h = nerveMap (QPlain.map.{u} φ).monotone.functor ≫ s.h := rfl

/-- Projection `pPlain F : MPlain F ⟶ C` forgetting `(b, h)`. -/
@[expose] def pPlain (F : B ⟶ C) : MPlain F ⟶ C where
  app _ := TypeCat.ofHom MPlainSimplex.c
  naturality _ _ _ := rfl

/-- Projection `bPlain F : MPlain F ⟶ B` forgetting `(c, h)`. -/
@[expose] def bPlain (F : B ⟶ C) : MPlain F ⟶ B where
  app _ := TypeCat.ofHom MPlainSimplex.b
  naturality _ _ _ := rfl

@[simp] lemma pPlain_app (F : B ⟶ C) {n : ℕ} (s : (MPlain F) _⦋n⦌) :
    (pPlain F).app (op ⦋n⦌) s = s.c := rfl

@[simp] lemma bPlain_app (F : B ⟶ C) {n : ℕ} (s : (MPlain F) _⦋n⦌) :
    (bPlain F).app (op ⦋n⦌) s = s.b := rfl

private lemma nerveMap_ofLeft_comp_prodIsoNerve_inv (n : ℕ) :
    nerveMap (QPlain.ofLeft.{u} n).monotone.functor ≫ (prodStdSimplex.isoNerve n 1).inv =
      (stdSimplex.isoNerve n).inv ≫ lift (𝟙 Δ[n]) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)

private lemma nerveMap_ofRight_comp_prodIsoNerve_inv (n : ℕ) :
    nerveMap (QPlain.ofRight.{u} n).monotone.functor ≫ (prodStdSimplex.isoNerve n 1).inv =
      (stdSimplex.isoNerve n).inv ≫ lift (𝟙 Δ[n]) (const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)

private lemma nerveMap_qPlain_map_comp_prodIsoNerve_inv {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (QPlain.map.{u} φ).monotone.functor ≫ (prodStdSimplex.isoNerve n 1).inv =
      (prodStdSimplex.isoNerve m 1).inv ≫ (stdSimplex.map φ ⊗ₘ 𝟙 Δ[1]) := by
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- Build a map `X ⟶ MPlain F` from `bMap : X ⟶ B`, `cMap : X ⟶ C`, and a homotopy
`H : X ⊗ Δ[1] ⟶ C` from `bMap ≫ F` to `cMap`. -/
def MPlain.ofTriple {F : B ⟶ C} {X : SSet.{u}}
    (bMap : X ⟶ B) (cMap : X ⟶ C) (H : X ⊗ Δ[1] ⟶ C)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = bMap ≫ F)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = cMap) :
    X ⟶ MPlain F where
  app m := TypeCat.ofHom fun x ↦
    { b := bMap.app m x
      c := cMap.app m x
      h := (prodStdSimplex.isoNerve m.unop.len 1).inv ≫
        (yonedaEquiv.symm x ⊗ₘ 𝟙 Δ[1]) ≫ H
      left_eq := by
        rw [← Category.assoc, nerveMap_ofLeft_comp_prodIsoNerve_inv, Category.assoc]
        congr 1
        have hcomp : lift (𝟙 (stdSimplex.obj m.unop)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
            (yonedaEquiv.symm x ⊗ₘ 𝟙 Δ[1]) =
            yonedaEquiv.symm x ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [← Category.assoc, hcomp, Category.assoc, h0, ← Category.assoc,
          yonedaEquiv_symm_comp]
      right_eq := by
        rw [← Category.assoc, nerveMap_ofRight_comp_prodIsoNerve_inv, Category.assoc]
        congr 1
        have hcomp : lift (𝟙 (stdSimplex.obj m.unop)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
            (yonedaEquiv.symm x ⊗ₘ 𝟙 Δ[1]) =
            yonedaEquiv.symm x ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [← Category.assoc, hcomp, Category.assoc, h1, yonedaEquiv_symm_comp] }
  naturality {m n} φ := by
    rcases m with ⟨⟨dm⟩⟩; rcases n with ⟨⟨dn⟩⟩
    refine ConcreteCategory.hom_ext _ _ fun x ↦ MPlainSimplex.ext ?_ ?_ ?_
    · exact ConcreteCategory.congr_hom (bMap.naturality φ) x
    · exact ConcreteCategory.congr_hom (cMap.naturality φ) x
    · change (prodStdSimplex.isoNerve dn 1).inv ≫
          (yonedaEquiv.symm (X.map φ x) ⊗ₘ 𝟙 Δ[1]) ≫ H =
        nerveMap (QPlain.map.{u} φ.unop).monotone.functor ≫
          (prodStdSimplex.isoNerve dm 1).inv ≫ (yonedaEquiv.symm x ⊗ₘ 𝟙 Δ[1]) ≫ H
      rw [← Category.assoc (nerveMap _), nerveMap_qPlain_map_comp_prodIsoNerve_inv, Category.assoc]
      congr 1
      rw [← Category.assoc (stdSimplex.map φ.unop ⊗ₘ 𝟙 Δ[1]), tensorHom_comp_tensorHom,
        Category.id_comp, yonedaEquiv_symm_naturality_left]
      rfl

@[simp]
lemma MPlain.ofTriple_comp_bPlain {F : B ⟶ C} {X : SSet.{u}}
    (bMap : X ⟶ B) (cMap : X ⟶ C) (H : X ⊗ Δ[1] ⟶ C) (h0 h1) :
    MPlain.ofTriple (F := F) bMap cMap H h0 h1 ≫ bPlain F = bMap := by
  ext ⟨m⟩ x; rfl

@[simp]
lemma MPlain.ofTriple_comp_pPlain {F : B ⟶ C} {X : SSet.{u}}
    (bMap : X ⟶ B) (cMap : X ⟶ C) (H : X ⊗ Δ[1] ⟶ C) (h0 h1) :
    MPlain.ofTriple (F := F) bMap cMap H h0 h1 ≫ pPlain F = cMap := by
  ext ⟨m⟩ x; rfl

lemma MPlain.comp_ofTriple {F : B ⟶ C} {W X : SSet.{u}} (u : W ⟶ X)
    (bMap : X ⟶ B) (cMap : X ⟶ C) (H : X ⊗ Δ[1] ⟶ C) (h0 h1) :
    u ≫ MPlain.ofTriple (F := F) bMap cMap H h0 h1 =
      MPlain.ofTriple (F := F) (u ≫ bMap) (u ≫ cMap) ((u ⊗ₘ 𝟙 Δ[1]) ≫ H)
        (by
          have hc : lift (𝟙 W) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (u ⊗ₘ 𝟙 Δ[1]) =
              u ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) :=
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
          rw [← Category.assoc, hc, Category.assoc, h0, Category.assoc])
        (by
          have hc : lift (𝟙 W) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (u ⊗ₘ 𝟙 Δ[1]) =
              u ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) :=
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
          rw [← Category.assoc, hc, Category.assoc, h1]) := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
  refine MPlainSimplex.ext rfl rfl ?_
  change (prodStdSimplex.isoNerve m.len 1).inv ≫
      (yonedaEquiv.symm (u.app (op m) w) ⊗ₘ 𝟙 Δ[1]) ≫ H =
    (prodStdSimplex.isoNerve m.len 1).inv ≫
      (yonedaEquiv.symm w ⊗ₘ 𝟙 Δ[1]) ≫ (u ⊗ₘ 𝟙 Δ[1]) ≫ H
  rw [← Category.assoc (yonedaEquiv.symm w ⊗ₘ 𝟙 Δ[1]), tensorHom_comp_tensorHom,
    Category.id_comp, ← yonedaEquiv_symm_comp]

lemma MPlain.ofTriple_congr {F : B ⟶ C} {X : SSet.{u}}
    {b1 b2 : X ⟶ B} {c1 c2 : X ⟶ C} {H1 H2 : X ⊗ Δ[1] ⟶ C}
    (hb : b1 = b2) (hc : c1 = c2) (hH : H1 = H2) (h0 h1 h0' h1') :
    MPlain.ofTriple (F := F) b1 c1 H1 h0 h1 = MPlain.ofTriple (F := F) b2 c2 H2 h0' h1' := by
  subst hb hc hH; rfl

/-- Extract the homotopy `X ⊗ Δ[1] ⟶ C` encoded by `s : X ⟶ MPlain F`. -/
@[expose] def MPlain.toHomotopy {F : B ⟶ C} {X : SSet.{u}} (s : X ⟶ MPlain F) : X ⊗ Δ[1] ⟶ C where
  app := fun ⟨m⟩ ↦ TypeCat.ofHom fun ⟨x, t⟩ ↦
    (s.app (op m) x).h.app (op m)
      ((prodStdSimplex.isoNerve m.len 1).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m)), t))
  naturality := fun {m n} φ ↦ by
    rcases m with ⟨m⟩; rcases n with ⟨n⟩
    ext ⟨x, t⟩
    change (s.app (op n) (X.map φ x)).h.app (op n)
        ((prodStdSimplex.isoNerve n.len 1).hom.app (op n)
          (yonedaEquiv (𝟙 (stdSimplex.obj n)), (Δ[1] : SSet.{u}).map φ t)) =
      C.map φ ((s.app (op m) x).h.app (op m)
        ((prodStdSimplex.isoNerve m.len 1).hom.app (op m)
          (yonedaEquiv (𝟙 (stdSimplex.obj m)), t)))
    have hsnat : s.app (op n) (X.map φ x) = (MPlain F).map φ (s.app (op m) x) :=
      ConcreteCategory.congr_hom (s.naturality φ) x
    rw [hsnat]
    change (s.app (op m) x).h.app (op n)
        ((nerveMap (QPlain.map.{u} φ.unop).monotone.functor).app (op n)
          ((prodStdSimplex.isoNerve n.len 1).hom.app (op n)
            (yonedaEquiv (𝟙 (stdSimplex.obj n)), (Δ[1] : SSet.{u}).map φ t))) =
      C.map φ _
    have hnat := ConcreteCategory.congr_hom ((s.app (op m) x).h.naturality φ)
      ((prodStdSimplex.isoNerve m.len 1).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m)), t))
    refine Eq.trans ?_ hnat
    congr 1

lemma MPlain.toHomotopy_comp_zero {F : B ⟶ C} {X : SSet.{u}} (s : X ⟶ MPlain F) :
    lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ MPlain.toHomotopy s =
      (s ≫ bPlain F) ≫ F := by
  ext ⟨m⟩ x
  change (s.app (op m) x).h.app (op m)
      ((prodStdSimplex.isoNerve m.len 1).hom.app (op m)
        (yonedaEquiv (𝟙 (stdSimplex.obj m)),
          (const (X := X) (stdSimplex.obj₀Equiv.symm 0)).app (op m) x)) =
    F.app (op m) (s.app (op m) x).b
  have hq : (prodStdSimplex.isoNerve m.len 1).hom.app (op m)
        (yonedaEquiv (𝟙 (stdSimplex.obj m)),
          (const (X := X) (stdSimplex.obj₀Equiv.symm 0)).app (op m) x) =
      (nerveMap (QPlain.ofLeft.{u} m.len).monotone.functor).app (op m)
        ((stdSimplex.isoNerve m.len).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m)))) :=
    ComposableArrows.ext (fun _ ↦ ULift.ext (Prod.ext rfl rfl)) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [hq]
  have hL := ConcreteCategory.congr_hom
    (NatTrans.congr_app (s.app (op m) x).left_eq (op m))
    ((stdSimplex.isoNerve m.len).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m))))
  refine hL.trans ?_
  change F.app (op m) ((yonedaEquiv.symm (s.app (op m) x).b).app (op m)
    (((stdSimplex.isoNerve m.len).hom ≫ (stdSimplex.isoNerve m.len).inv).app (op m)
      (yonedaEquiv (𝟙 (stdSimplex.obj m))))) = F.app (op m) (s.app (op m) x).b
  rw [Iso.hom_inv_id]
  congr 1
  exact yonedaEquiv_symm_app_id _

lemma MPlain.toHomotopy_comp_one {F : B ⟶ C} {X : SSet.{u}} (s : X ⟶ MPlain F) :
    lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ MPlain.toHomotopy s =
      s ≫ pPlain F := by
  ext ⟨m⟩ x
  change (s.app (op m) x).h.app (op m)
      ((prodStdSimplex.isoNerve m.len 1).hom.app (op m)
        (yonedaEquiv (𝟙 (stdSimplex.obj m)),
          (const (X := X) (stdSimplex.obj₀Equiv.symm 1)).app (op m) x)) =
    (s.app (op m) x).c
  have hq : (prodStdSimplex.isoNerve m.len 1).hom.app (op m)
        (yonedaEquiv (𝟙 (stdSimplex.obj m)),
          (const (X := X) (stdSimplex.obj₀Equiv.symm 1)).app (op m) x) =
      (nerveMap (QPlain.ofRight.{u} m.len).monotone.functor).app (op m)
        ((stdSimplex.isoNerve m.len).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m)))) :=
    ComposableArrows.ext (fun _ ↦ ULift.ext (Prod.ext rfl rfl)) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [hq]
  have hR := ConcreteCategory.congr_hom
    (NatTrans.congr_app (s.app (op m) x).right_eq (op m))
    ((stdSimplex.isoNerve m.len).hom.app (op m) (yonedaEquiv (𝟙 (stdSimplex.obj m))))
  refine hR.trans ?_
  change (yonedaEquiv.symm (s.app (op m) x).c).app (op m)
    (((stdSimplex.isoNerve m.len).hom ≫ (stdSimplex.isoNerve m.len).inv).app (op m)
      (yonedaEquiv (𝟙 (stdSimplex.obj m)))) = (s.app (op m) x).c
  rw [Iso.hom_inv_id]
  exact yonedaEquiv_symm_app_id _

lemma MPlain.comp_toHomotopy {F : B ⟶ C} {W X : SSet.{u}} (u : W ⟶ X) (s : X ⟶ MPlain F) :
    (u ⊗ₘ 𝟙 Δ[1]) ≫ MPlain.toHomotopy s = MPlain.toHomotopy (u ≫ s) := by
  ext ⟨m⟩ ⟨w, t⟩; rfl

@[simp]
lemma MPlain.toHomotopy_ofTriple {F : B ⟶ C} {X : SSet.{u}}
    (bMap : X ⟶ B) (cMap : X ⟶ C) (H : X ⊗ Δ[1] ⟶ C) (h0 h1) :
    MPlain.toHomotopy (MPlain.ofTriple (F := F) bMap cMap H h0 h1) = H := by
  ext ⟨m⟩ ⟨x, t⟩
  change H.app (op m) ((yonedaEquiv.symm x ⊗ₘ 𝟙 Δ[1]).app (op m)
    (((prodStdSimplex.isoNerve m.len 1).hom ≫ (prodStdSimplex.isoNerve m.len 1).inv).app (op m)
      (yonedaEquiv (𝟙 (stdSimplex.obj m)), t))) = H.app (op m) (x, t)
  rw [Iso.hom_inv_id]
  congr 1
  exact Prod.ext (yonedaEquiv_symm_app_id x) rfl

@[simp]
lemma MPlain.ofTriple_toHomotopy {F : B ⟶ C} {X : SSet.{u}} (s : X ⟶ MPlain F) :
    MPlain.ofTriple (F := F) (s ≫ bPlain F) (s ≫ pPlain F) (MPlain.toHomotopy s)
      (MPlain.toHomotopy_comp_zero s) (MPlain.toHomotopy_comp_one s) = s := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine MPlainSimplex.ext rfl rfl ?_
  ext ⟨k⟩ σ
  let αt := (prodStdSimplex.isoNerve m.len 1).inv.app (op k) σ
  let α : k ⟶ m := stdSimplex.objEquiv αt.1
  change (s.app (op k) (X.map α.op x)).h.app (op k)
      ((prodStdSimplex.isoNerve k.len 1).hom.app (op k)
        (yonedaEquiv (𝟙 (stdSimplex.obj k)), αt.2)) =
    (s.app (op m) x).h.app (op k) σ
  have hsnat : s.app (op k) (X.map α.op x) = (MPlain F).map α.op (s.app (op m) x) :=
    ConcreteCategory.congr_hom (s.naturality α.op) x
  rw [hsnat]
  change (s.app (op m) x).h.app (op k)
      ((nerveMap (QPlain.map.{u} α).monotone.functor).app (op k)
        ((prodStdSimplex.isoNerve k.len 1).hom.app (op k)
          (yonedaEquiv (𝟙 (stdSimplex.obj k)), αt.2))) =
    (s.app (op m) x).h.app (op k) σ
  congr 1

end MPlainDef


/-! ### 2. Pullback-slice bridge and single-simplex terminal filling for `MPlain F` -/

section MPlainFilling

variable {B C : SSet.{u}}

/-- Order isomorphism `ULift (Fin 2) ≃o QPlain 0`. -/
@[expose] def qPlainConeHomZeroIso : ULift.{u} (Fin 2) ≃o QPlain.{u} 0 where
  toFun := QPlain.coneHom.{u} 0
  invFun q := ULift.up q.down.2
  left_inv x := by
    rcases x with ⟨x⟩; fin_cases x <;> rfl
  right_inv q := by
    rcases q with ⟨⟨i, t⟩⟩; fin_cases i; fin_cases t <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    change (QPlain.coneHom.{u} 0 (ULift.up a)).down ≤
      (QPlain.coneHom.{u} 0 (ULift.up b)).down ↔ a ≤ b
    fin_cases a <;> fin_cases b <;> decide

private lemma qPlain_coneHom_zero_comp_symm :
    nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor =
      𝟙 (nerve (ULift.{u} (Fin 2))) := by
  rw [← nerveMap_comp_eq, ← nerveMap_id_eq]
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ qPlainConeHomZeroIso.left_inv x)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma qPlain_symm_comp_coneHom_zero :
    nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} 0).monotone.functor =
      𝟙 (nerve (QPlain.{u} 0)) := by
  rw [← nerveMap_comp_eq, ← nerveMap_id_eq]
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ qPlainConeHomZeroIso.right_inv x)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma qPlain_ofLeft_eq_delta_comp_coneHom (n : ℕ) :
    nerveMap (QPlain.ofLeft.{u} n).monotone.functor =
      nerveMap (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last (n + 1)))).monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (x, (0 : Fin 2)) =
    (QPlain.coneHom.{u} n (ULift.up ((Fin.last (n + 1)).succAbove x))).down
  rw [congrFun Fin.succAbove_last x, QPlain.coneHom_castSucc.{u}]

private lemma const_last_comp_coneHom (n : ℕ) :
    nerveMap (uliftOrderHom.{u}
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))).monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} n).monotone.functor =
      nerveMap (uliftOrderHom.{u}
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).monotone.functor ≫
        nerveMap (QPlain.ofRight.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact QPlain.coneHom_last.{u} n

/-- Send a vertex `v : (MPlain F) _⦋0⦌` to the corresponding vertex of `PullbackSlice F v.c`. -/
@[expose] noncomputable def mPlainVertexToPullbackSlice (F : B ⟶ C) (v : (MPlain F) _⦋0⦌) :
    (PullbackSlice F v.c) _⦋0⦌ :=
  yonedaEquiv (Limits.pullback.lift
    (yonedaEquiv.symm v.b)
    (yonedaEquiv.symm (slice.objEquiv.symm
      ⟨(coneToJoin 0).hom ≫ nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫ v.h, by
        rw [← Category.assoc, join_inr_comp_coneToJoin_hom, Category.assoc, ← Category.assoc
          (nerveMap (uliftOrderHom.{u} _).monotone.functor), const_last_comp_coneHom,
          Category.assoc, v.right_eq]
        dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
        rw [← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
          nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
          ← Category.assoc (stdSimplex.isoNerve 0).hom, Iso.hom_inv_id, Category.id_comp]
        have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [h0, CategoryTheory.Functor.map_id, Category.id_comp]
        exact yonedaEquiv.injective (by simp)⟩))
    (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hL := v.left_eq
      rw [qPlain_ofLeft_eq_delta_comp_coneHom, Category.assoc] at hL
      have hc : join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom ≫
          nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫ v.h = yonedaEquiv.symm v.b ≫ F := by
        rw [← Category.assoc, join_inl_comp_coneToJoin_hom, Category.assoc, hL,
          Iso.hom_inv_id_assoc]
      change F.app (op ⦋0⦌) v.b =
        yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom ≫
          nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫ v.h)
      rw [hc, yonedaEquiv_comp, Equiv.apply_symm_apply]))

/-- Convert a vertex `t` of `PullbackSlice F c` into a vertex of `MPlain F` over `c`. -/
@[expose] noncomputable def mPlainOfPullbackSlice (F : B ⟶ C) (c : C _⦋0⦌)
    (t : (PullbackSlice F c) _⦋0⦌) : (MPlain F) _⦋0⦌ where
  b := (Limits.pullback.fst F (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t
  c := c
  h := nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor ≫
    (coneToJoin 0).inv ≫
    (slice.objEquiv ((Limits.pullback.snd F (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t)).1
  left_eq := by
    have hcomp : nerveMap (QPlain.ofLeft.{u} 0).monotone.functor ≫
        nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor =
        (stdSimplex.isoNerve 0).inv ≫ join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom := by
      rw [join_inl_comp_coneToJoin_hom, Iso.inv_hom_id_assoc]
      rw [qPlain_ofLeft_eq_delta_comp_coneHom, Category.assoc, qPlain_coneHom_zero_comp_symm,
        Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
    dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
    congr 1
    apply yonedaEquiv.injective
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (Limits.pullback.condition (f := F) (g := slice.π (const c : Δ[0] ⟶ C))) (op ⦋0⦌)) t
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, slice.π_app] at hcond
    conv_rhs => rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hcond.symm
  right_eq := by
    have hcomp : nerveMap (QPlain.ofRight.{u} 0).monotone.functor ≫
        nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor =
        (stdSimplex.isoNerve 0).inv ≫ join.inr (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom := by
      rw [join_inr_comp_coneToJoin_hom, Iso.inv_hom_id_assoc]
      have h0 : nerveMap (QPlain.ofRight.{u} 0).monotone.functor =
          nerveMap (uliftOrderHom.{u}
            (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0))).monotone.functor ≫
            nerveMap (QPlain.ofRight.{u} 0).monotone.functor := by
        rw [← nerveMap_comp_eq]
        congr 1
        exact CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext (Prod.ext (Fin.eq_zero x) rfl))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [h0, ← const_last_comp_coneHom, Category.assoc, qPlain_coneHom_zero_comp_symm,
        Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc,
      (slice.objEquiv ((Limits.pullback.snd F _).app (op ⦋0⦌) t)).2]
    dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
    congr 1
    exact yonedaEquiv.injective (by simp)

lemma mPlainVertexToPullbackSlice_ofPullbackSlice (F : B ⟶ C) (c : C _⦋0⦌)
    (t : (PullbackSlice F c) _⦋0⦌) :
    mPlainVertexToPullbackSlice F (mPlainOfPullbackSlice F c t) = t := by
  apply yonedaEquiv.symm.injective
  rw [mPlainVertexToPullbackSlice, Equiv.symm_apply_apply]
  apply Limits.pullback.hom_ext
  · rw [Limits.pullback.lift_fst]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
    change (Limits.pullback.fst F (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t =
      (Limits.pullback.fst F (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌)
        (yonedaEquiv (yonedaEquiv.symm t))
    rw [Equiv.apply_symm_apply]
  · rw [Limits.pullback.lift_snd]
    apply yonedaEquiv.injective
    apply slice.objEquiv.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (coneToJoin 0).hom ≫ nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPlainConeHomZeroIso.{u}.symm.monotone.functor ≫
          (coneToJoin 0).inv ≫
          (slice.objEquiv ((Limits.pullback.snd F _).app (op ⦋0⦌) t)).1 =
      (slice.objEquiv (yonedaEquiv (yonedaEquiv.symm t ≫ Limits.pullback.snd F _))).1
    rw [← Category.assoc (nerveMap (QPlain.coneHom.{u} 0).monotone.functor),
      qPlain_coneHom_zero_comp_symm, Category.id_comp, Iso.hom_inv_id_assoc,
      yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma pullback_fst_mPlainVertexToPullbackSlice (F : B ⟶ C) (v : (MPlain F) _⦋0⦌) :
    (Limits.pullback.fst F (slice.π (const v.c : Δ[0] ⟶ C))).app (op ⦋0⦌)
      (mPlainVertexToPullbackSlice F v) = v.b := by
  rw [mPlainVertexToPullbackSlice]
  change yonedaEquiv (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) = v.b
  rw [Limits.pullback.lift_fst, Equiv.apply_symm_apply]

lemma pullback_snd_mPlainVertexToPullbackSlice (F : B ⟶ C) (v : (MPlain F) _⦋0⦌) :
    (slice.objEquiv ((Limits.pullback.snd F (slice.π (const v.c : Δ[0] ⟶ C))).app (op ⦋0⦌)
      (mPlainVertexToPullbackSlice F v))).1 =
      (coneToJoin 0).hom ≫ nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫ v.h := by
  rw [mPlainVertexToPullbackSlice]
  change (slice.objEquiv (yonedaEquiv (Limits.pullback.lift _ _ _ ≫
    Limits.pullback.snd _ _))).1 = _
  rw [Limits.pullback.lift_snd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A vertex `v` of `MPlain F` is *terminal* when its image in `PullbackSlice F v.c` is terminal. -/
@[expose] def IsTerminalMPlainVertex (F : B ⟶ C) (v : (MPlain F) _⦋0⦌) : Prop :=
  (PullbackSlice F v.c).IsTerminalVertex (mPlainVertexToPullbackSlice F v)

private lemma succAbove_last_of_lt_last {m : ℕ} {k : Fin (m + 2)} (hk : k < Fin.last (m + 1)) :
    k.succAbove (Fin.last m) = Fin.last (m + 1) := by
  have hle : k ≤ (Fin.last m).castSucc := by
    rw [Fin.le_iff_val_le_val]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact Nat.le_of_lt_succ (show k.val < m + 1 from Fin.lt_def.mp hk)
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  exact Fin.succ_last m

private lemma extendLast_δ_comp_coneHom {m : ℕ} {k : Fin (m + 2)}
    (hk : k < Fin.last (m + 1)) :
    nerveMap (uliftOrderHom.{u} (extendLast (SimplexCategory.δ k))).monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} (m + 1)).monotone.functor =
      nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
        nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · apply ULift.ext
    change (QPlain.coneHom.{u} (m + 1) (uliftOrderHom (extendLast (SimplexCategory.δ k))
        (ULift.up (Fin.last (m + 1))))).down =
      ((SimplexCategory.δ k).toOrderHom (QPlain.coneHom.{u} m (ULift.up (Fin.last (m + 1)))).down.1,
        (QPlain.coneHom.{u} m (ULift.up (Fin.last (m + 1)))).down.2)
    have he : uliftOrderHom.{u} (extendLast (SimplexCategory.δ k))
        (ULift.up (Fin.last (m + 1))) = ULift.up (Fin.last (m + 2)) :=
      ULift.ext (extendLast_last _)
    rw [he, QPlain.coneHom_last.{u}, QPlain.coneHom_last.{u}]
    exact Prod.ext (succAbove_last_of_lt_last hk).symm rfl
  · apply ULift.ext
    change (QPlain.coneHom.{u} (m + 1) (uliftOrderHom (extendLast (SimplexCategory.δ k))
        (ULift.up j.castSucc))).down =
      ((SimplexCategory.δ k).toOrderHom (QPlain.coneHom.{u} m (ULift.up j.castSucc)).down.1,
        (QPlain.coneHom.{u} m (ULift.up j.castSucc)).down.2)
    have he : uliftOrderHom.{u} (extendLast (SimplexCategory.δ k)) (ULift.up j.castSucc) =
        ULift.up ((SimplexCategory.δ k).toOrderHom j).castSucc :=
      ULift.ext (extendLast_castSucc _ j)
    rw [he, QPlain.coneHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}]

private lemma extendLast_δ_last (m : ℕ) :
    extendLast (SimplexCategory.δ (Fin.last (m + 1))) =
      SimplexCategory.δ (Fin.last (m + 1)).castSucc := by
  ext x
  refine congrArg Fin.val ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · rw [extendLast_last]
    change Fin.last (m + 2) = (Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1))
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
  · rw [extendLast_castSucc]
    change ((Fin.last (m + 1)).succAbove j).castSucc =
      (Fin.last (m + 1)).castSucc.succAbove j.castSucc
    rw [congrFun Fin.succAbove_last j, Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.mpr j.castSucc_lt_last)]

private lemma extendLast_const_last_comp_coneHom (m : ℕ) :
    nerveMap (uliftOrderHom.{u}
        (extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))).monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} m).monotone.functor =
      nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
        nerveMap (QPlain.map.{u}
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases x
  · apply ULift.ext
    change (QPlain.coneHom.{u} m (ULift.up
        ((extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).toOrderHom
          (0 : Fin 1).castSucc))).down =
      ((SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).toOrderHom
          (QPlain.coneHom.{u} 0 (ULift.up (0 : Fin 1).castSucc)).down.1,
        (QPlain.coneHom.{u} 0 (ULift.up (0 : Fin 1).castSucc)).down.2)
    rw [extendLast_castSucc, QPlain.coneHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}]
  · apply ULift.ext
    change (QPlain.coneHom.{u} m (ULift.up
        ((extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).toOrderHom
          (Fin.last 1)))).down =
      ((SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).toOrderHom
          (QPlain.coneHom.{u} 0 (ULift.up (Fin.last 1))).down.1,
        (QPlain.coneHom.{u} 0 (ULift.up (Fin.last 1))).down.2)
    rw [extendLast_last, QPlain.coneHom_last.{u}, QPlain.coneHom_last.{u}]
    rfl

private lemma coneFaceHom_comp_toQ_eq_coneHom (m : ℕ) :
    nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor ≫
        nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor =
      nerveMap (uliftOrderHom.{u}
          (SimplexCategory.δ (Fin.last (m + 1)).castSucc)).monotone.functor ≫
        nerveMap (QPlain.coneHom.{u} (m + 1)).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · apply ULift.ext
    change (QPlain'.coneFaceHom.{u} (m + 1) (ULift.up (Fin.last (m + 1)))).down.1 = _
    rw [QPlain'.coneFaceHom_last.{u}]
    have h1 : (Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
    change (Fin.last (m + 1), 1) =
      (QPlain.coneHom.{u} (m + 1) (ULift.up
        ((Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1))))).down
    rw [h1, QPlain.coneHom_last.{u}]
  · apply ULift.ext
    change (QPlain'.coneFaceHom.{u} (m + 1) (ULift.up j.castSucc)).down.1 = _
    rw [QPlain'.coneFaceHom_castSucc.{u}]
    have h1 : (Fin.last (m + 1)).castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr j.castSucc_lt_last)
    change (j.castSucc, 0) =
      (QPlain.coneHom.{u} (m + 1) (ULift.up
        ((Fin.last (m + 1)).castSucc.succAbove j.castSucc))).down
    rw [h1, QPlain.coneHom_castSucc.{u}]

private lemma δ_comp_δ_qPlain {m : ℕ} (k₁ k₂ : Fin (m + 3)) (hjk : k₁ < k₂) :
    nerveMap (QPlain.map.{u}
        (SimplexCategory.δ (k₂.pred (Fin.ne_zero_of_lt hjk)))).monotone.functor ≫
        nerveMap (QPlain.map.{u} (SimplexCategory.δ k₁)).monotone.functor =
      nerveMap (QPlain.map.{u}
          (SimplexCategory.δ (k₁.castPred (Fin.ne_last_of_lt hjk)))).monotone.functor ≫
        nerveMap (QPlain.map.{u} (SimplexCategory.δ k₂)).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨⟨p, t⟩⟩ ↦ ULift.ext (Prod.ext ?_ rfl))
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨k₁', rfl⟩ := k₁.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
  obtain ⟨k₂', rfl⟩ := k₂.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
  rw [Fin.pred_succ, Fin.castPred_castSucc]
  exact congrArg (fun f : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ f.toOrderHom p)
    (SimplexCategory.δ_comp_δ (show k₁' ≤ k₂' by
      have hval : k₁'.val < k₂'.val + 1 := by simpa [Fin.lt_def] using hjk
      exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hval))).symm

private lemma mPlain_glue_extend [Quasicategory C] (F : B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MPlain F) (cSimp : Δ[m + 1] ⟶ C)
    (hsFace_c : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).c = C.δ k (yonedaEquiv cSimp)) :
    ∃ σ' : nerve (QPlain'.{u} (m + 1)) ⟶ C,
      (∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
        σ'.app (op ⦋d⦌)
          ((nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) =
        ((stdSimplex.isoNerve (m + 1)).inv ≫ cSimp).app (op ⦋d⦌) sr) ∧
      (∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
        (sq0 : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌),
        (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 =
          (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
        σ'.app (op ⦋d⦌) sq0 = (yonedaEquiv (boundary.ι k ≫ σ₀)).h.app (op ⦋d⦌) sf) := by
  classical
  let sFace (k : Fin (m + 2)) : (MPlain F) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let fR : nerve (ULift.{u} (Fin (m + 2))) ⟶ C := (stdSimplex.isoNerve (m + 1)).inv ≫ cSimp
  have hfR : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
      (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf =
        (nerveMap (QPlain.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr →
      (sFace k).h.app (op ⦋d⦌) sf = fR.app (op ⦋d⦌) sr := by
    intro k d sf sr heq
    let sf' : (nerve (ULift.{u} (Fin (m + 1)))) _⦋d⦌ :=
      (show Monotone (fun a : Fin (d + 1) ↦ ULift.up (sf.obj a).down.1) from
        fun _ _ hab ↦ (sf.monotone hab).1).functor
    have hsf_eq : (nerveMap (QPlain.ofRight.{u} m).monotone.functor).app (op ⦋d⦌) sf' = sf := by
      refine ComposableArrows.ext (fun a ↦ ULift.ext (Prod.ext rfl ?_))
        (fun _ _ ↦ Subsingleton.elim _ _)
      have ha := congrArg (fun x : QPlain.{u} (m + 1) ↦ x.down.2) (Functor.congr_obj heq a)
      exact ha.symm
    have hsr_eq : (nerveMap (uliftOrderHom.{u} (SimplexCategory.δ k)).monotone.functor).app
        (op ⦋d⦌) sf' = sr := by
      refine ComposableArrows.ext (fun a ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact congrArg (fun x : QPlain.{u} (m + 1) ↦ x.down.1) (Functor.congr_obj heq a)
    rw [← hsf_eq, ← hsr_eq]
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (sFace k).right_eq (op ⦋d⦌)) sf'
    refine h1.trans ?_
    have h2 : yonedaEquiv.symm (sFace k).c = stdSimplex.map (SimplexCategory.δ k) ≫ cSimp := by
      rw [hsFace_c k]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (stdSimplex.yonedaEquiv_δ_comp cSimp k).symm
    have h3 : (stdSimplex.isoNerve m).inv ≫ yonedaEquiv.symm (sFace k).c =
        nerveMap (uliftOrderHom.{u} (SimplexCategory.δ k)).monotone.functor ≫ fR := by
      rw [h2, ← Category.assoc, ← nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋d⦌)) sf'
  have hfFace : ∀ (k₁ k₂ : Fin (m + 2)) {d : ℕ} (s₁ s₂ : (nerve (QPlain.{u} m)) _⦋d⦌),
      (nerveMap (QPlain.map.{u} (SimplexCategory.δ k₁)).monotone.functor).app (op ⦋d⦌) s₁ =
        (nerveMap (QPlain.map.{u} (SimplexCategory.δ k₂)).monotone.functor).app (op ⦋d⦌) s₂ →
      (sFace k₁).h.app (op ⦋d⦌) s₁ = (sFace k₂).h.app (op ⦋d⦌) s₂ := by
    intro k₁ k₂ d s₁ s₂ heq
    have haux : ∀ (j k : Fin (m + 2)) (hjk : j < k) (u₁ u₂ : (nerve (QPlain.{u} m)) _⦋d⦌),
        (nerveMap (QPlain.map.{u} (SimplexCategory.δ j)).monotone.functor).app (op ⦋d⦌) u₁ =
          (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) u₂ →
        (sFace j).h.app (op ⦋d⦌) u₁ = (sFace k).h.app (op ⦋d⦌) u₂ := by
      intro j k hjk u₁ u₂ hu
      cases m with
      | zero =>
        exfalso
        have h0 := congrArg (fun x : QPlain.{u} 1 ↦ x.down.1) (Functor.congr_obj hu 0)
        change j.succAbove (u₁.obj 0).down.1 = k.succAbove (u₂.obj 0).down.1 at h0
        have hu1 : (u₁.obj 0).down.1 = 0 := Fin.eq_zero _
        have hu2 : (u₂.obj 0).down.1 = 0 := Fin.eq_zero _
        rw [hu1, hu2] at h0
        revert hjk h0
        fin_cases j <;> fin_cases k <;> decide
      | succ m' =>
        have hcomp := (boundary.IsCompatible.of_hom σ₀).δ_pred_comp j k hjk
        have hne1 : ∀ a, (u₁.obj a).down.1 ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
          intro a hEq
          have ha := congrArg (fun x : QPlain.{u} (m' + 2) ↦ x.down.1) (Functor.congr_obj hu a)
          change j.succAbove (u₁.obj a).down.1 = k.succAbove (u₂.obj a).down.1 at ha
          rw [hEq] at ha
          have hj_val : j.succAbove (k.pred (Fin.ne_zero_of_lt hjk)) = k := by
            obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
            obtain ⟨k', rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
            rw [Fin.pred_succ]
            rw [Fin.succAbove_of_le_castSucc _ _ (by
              have hval : j'.val < k'.val + 1 := by simpa [Fin.lt_def] using hjk
              exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hval))]
          rw [hj_val] at ha
          exact Fin.succAbove_ne k _ ha.symm
        let u0fun : Fin (d + 1) → QPlain.{u} m' := fun a ↦
          ULift.up ((Fin.exists_succAbove_eq (hne1 a)).choose, (u₁.obj a).down.2)
        have hu0m : Monotone u0fun := fun a b hab ↦ by
          refine ⟨(Fin.succAbove_le_succAbove_iff (p := k.pred (Fin.ne_zero_of_lt hjk))).1 ?_,
            (u₁.monotone hab).2⟩
          rw [(Fin.exists_succAbove_eq (hne1 a)).choose_spec,
            (Fin.exists_succAbove_eq (hne1 b)).choose_spec]
          exact (u₁.monotone hab).1
        let u0 : (nerve (QPlain.{u} m')) _⦋d⦌ := hu0m.functor
        have hu1_eq : (nerveMap (QPlain.map.{u}
            (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))).monotone.functor).app
            (op ⦋d⦌) u0 = u₁ :=
          ComposableArrows.ext (fun a ↦ ULift.ext (Prod.ext
            (Fin.exists_succAbove_eq (hne1 a)).choose_spec rfl))
            (fun _ _ ↦ Subsingleton.elim _ _)
        have hu2_eq : (nerveMap (QPlain.map.{u}
            (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))).monotone.functor).app
            (op ⦋d⦌) u0 = u₂ := by
          have h1 : (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app
              (op ⦋d⦌) ((nerveMap (QPlain.map.{u}
                (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))).monotone.functor).app
                (op ⦋d⦌) u0) =
              (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app
                (op ⦋d⦌) u₂ := by
            have hd := ConcreteCategory.congr_hom
              (NatTrans.congr_app (δ_comp_δ_qPlain j k hjk) (op ⦋d⦌)) u0
            exact hd.symm.trans ((congrArg _ hu1_eq).trans hu)
          refine ComposableArrows.ext (fun a ↦ ULift.ext (Prod.ext ?_ ?_))
            (fun _ _ ↦ Subsingleton.elim _ _)
          · exact Fin.succAbove_right_injective
              (congrArg (fun x : QPlain.{u} (m' + 2) ↦ x.down.1) (Functor.congr_obj h1 a))
          · exact congrArg (fun x : QPlain.{u} (m' + 2) ↦ x.down.2) (Functor.congr_obj h1 a)
        have hcomp' : ((MPlain F).δ (k.pred (Fin.ne_zero_of_lt hjk)) (sFace j)).h =
            ((MPlain F).δ (j.castPred (Fin.ne_last_of_lt hjk)) (sFace k)).h := by
          have := congrArg (fun t : Δ[m'] ⟶ MPlain F ↦ (yonedaEquiv t).h) hcomp
          simpa [sFace, stdSimplex.yonedaEquiv_δ_comp] using this
        rw [← hu1_eq, ← hu2_eq]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp' (op ⦋d⦌)) u0
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact haux k₁ k₂ hlt s₁ s₂ heq
    · congr 1
      refine ComposableArrows.ext (fun a ↦ ULift.ext (Prod.ext ?_ ?_))
        (fun _ _ ↦ Subsingleton.elim _ _)
      · exact Fin.succAbove_right_injective
          (congrArg (fun x : QPlain.{u} (m + 1) ↦ x.down.1) (Functor.congr_obj heq a))
      · exact congrArg (fun x : QPlain.{u} (m + 1) ↦ x.down.2) (Functor.congr_obj heq a)
    · exact (haux k₂ k₁ hgt s₂ s₁ heq.symm).symm
  obtain ⟨g, hgR, hgFace⟩ := KPlainSubcomplex.glue fR (fun k ↦ (sFace k).h) hfR hfFace
  have hAnod : innerAnodyneExtensions (KPlainSubcomplex.{u} (m + 1)).ι :=
    innerAnodyneExtensions_KPlainSubcomplex (m + 1)
  have hLLP : HasLiftingProperty (KPlainSubcomplex.{u} (m + 1)).ι (terminal.from C) :=
    hAnod (terminal.from C) (mem_innerFibrations (terminal.from C))
  have sq : CommSq g (KPlainSubcomplex.{u} (m + 1)).ι (terminal.from C) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  let σ' : nerve (QPlain'.{u} (m + 1)) ⟶ C := sq.lift
  have hσ'_fac : (KPlainSubcomplex.{u} (m + 1)).ι ≫ σ' = g := sq.fac_left
  refine ⟨σ', fun {d} sr ↦ ?_, fun k {d} sf sq0 hsq ↦ ?_⟩
  · have hmem : (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr ∈
        (KPlainSubcomplex.{u} (m + 1)).obj (op ⦋d⦌) := Or.inl fun _ ↦ rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'_fac (op ⦋d⦌)) ⟨_, hmem⟩).trans
      (hgR sr hmem)
  · have hmem : sq0 ∈ (KPlainSubcomplex.{u} (m + 1)).obj (op ⦋d⦌) :=
      Or.inr ⟨k, fun a ↦ by
        have ha := congrArg (fun p : QPlain.{u} (m + 1) ↦ p.down.1) (Functor.congr_obj hsq a)
        change (sq0.obj a).down.1.1 = k.succAbove (sf.obj a).down.1 at ha
        rw [ha]; exact Fin.succAbove_ne k _⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'_fac (op ⦋d⦌)) ⟨sq0, hmem⟩).trans
      (hgFace k sf sq0 hmem hsq)

private lemma qPlain_coneFaceHom_extendLast_eq {m' : ℕ} {j k : Fin (m' + 3)}
    (hjk : j < k) (hk_eq : k = Fin.last (m' + 2)) (x : Fin (m' + 2)) :
    (QPlain'.toQ.{u} (m' + 2) (QPlain'.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast
        (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)))).toOrderHom x)))).down =
    (QPlain.map.{u} (SimplexCategory.δ j) (QPlain.coneHom.{u} (m' + 1) (ULift.up
      ((extendLast
        (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))).toOrderHom x)))).down := by
  have hj_lt : j < Fin.last (m' + 2) := lt_of_lt_of_le hjk (Fin.le_last k)
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · change (QPlain'.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast _).toOrderHom (Fin.last (m' + 1))))).down.1 =
      (j.succAbove ((QPlain.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast _).toOrderHom (Fin.last (m' + 1))))).down.1),
      (QPlain.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast _).toOrderHom (Fin.last (m' + 1))))).down.2)
    simp only [extendLast_last, QPlain'.coneFaceHom_last.{u}, QPlain.coneHom_last.{u}]
    exact Prod.ext (succAbove_last_of_lt_last hj_lt).symm rfl
  · change (QPlain'.coneFaceHom.{u} (m' + 2) (ULift.up
      ((extendLast _).toOrderHom y.castSucc))).down.1 =
      (j.succAbove ((QPlain.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast _).toOrderHom y.castSucc))).down.1),
      (QPlain.coneHom.{u} (m' + 1) (ULift.up
        ((extendLast _).toOrderHom y.castSucc))).down.2)
    simp only [extendLast_castSucc, QPlain'.coneFaceHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}]
    refine Prod.ext ?_ rfl
    have hkp_eq : k.pred (Fin.ne_zero_of_lt hjk) = Fin.last (m' + 1) := by
      apply Fin.ext; simp [hk_eq]
    rw [hkp_eq]
    change ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove y).castSucc =
      j.succAbove ((Fin.last (m' + 1)).succAbove y)
    rw [congrFun Fin.succAbove_last y]
    obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    rw [Fin.castPred_castSucc]
    by_cases hy : y.castSucc < j'
    · rw [Fin.succAbove_of_castSucc_lt _ _ hy, Fin.succAbove_of_castSucc_lt _ _
        (Fin.castSucc_lt_castSucc_iff.mpr hy)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hy),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hy))]
      exact Fin.ext rfl

private lemma mPlain_slice_fill (F : B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MPlain F) (cSimp : Δ[m + 1] ⟶ C)
    (hsFace_c : ∀ k : Fin (m + 2),
      (yonedaEquiv (boundary.ι k ≫ σ₀)).c = C.δ k (yonedaEquiv cSimp))
    (hvLast_c : ((MPlain F).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))).c =
      C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp))
    (hterm : IsTerminalMPlainVertex F
      ((MPlain F).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))))
    (σ' : nerve (QPlain'.{u} (m + 1)) ⟶ C)
    (hσ'_R : ∀ {d : ℕ} (sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌),
      σ'.app (op ⦋d⦌)
        ((nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) =
      ((stdSimplex.isoNerve (m + 1)).inv ≫ cSimp).app (op ⦋d⦌) sr)
    (hσ'_face : ∀ (k : Fin (m + 2)) {d : ℕ} (sf : (nerve (QPlain.{u} m)) _⦋d⦌)
      (sq0 : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌),
      (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 =
        (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf →
      σ'.app (op ⦋d⦌) sq0 = (yonedaEquiv (boundary.ι k ≫ σ₀)).h.app (op ⦋d⦌) sf) :
    let cLast := C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
    ∃ ψ : Δ[m + 1] ⟶ PullbackSlice F cLast,
      (∀ k : Fin (m + 2),
        yonedaEquiv (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.fst F _) =
          (yonedaEquiv (boundary.ι k ≫ σ₀)).b) ∧
      (∀ (k : Fin (m + 2)), k < Fin.last (m + 1) →
        (slice.objEquiv (yonedaEquiv (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.snd F _))).1 =
          (coneToJoin m).hom ≫ nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
            (yonedaEquiv (boundary.ι k ≫ σ₀)).h) ∧
      ((slice.objEquiv (yonedaEquiv
          (stdSimplex.δ (Fin.last (m + 1)) ≫ ψ ≫ Limits.pullback.snd F _))).1 =
        (coneToJoin m).hom ≫ nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ') := by
  classical
  dsimp only
  let sFace (k : Fin (m + 2)) : (MPlain F) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let cLast : C _⦋0⦌ :=
    C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
  let vLast : (MPlain F) _⦋0⦌ :=
    (MPlain F).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0)
  let sliceFaceMap (k : Fin (m + 2)) : nerve (ULift.{u} (Fin (m + 2))) ⟶ C :=
    if k < Fin.last (m + 1) then
      nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace k).h
    else
      nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ'
  have hslice_last_eq : ∀ (k : Fin (m + 2)),
      join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k = const cLast := by
    intro k
    by_cases hk : k < Fin.last (m + 1)
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      rw [← Category.assoc, join_inr_comp_coneToJoin_hom, Category.assoc,
        ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
        const_last_comp_coneHom, Category.assoc, (sFace k).right_eq]
      dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
      rw [← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
        nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
        ← Category.assoc (stdSimplex.isoNerve 0).hom, Iso.hom_inv_id, Category.id_comp]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, hsFace_c k]
      change (C.map (SimplexCategory.δ k).op ≫
          C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv cSimp) = cLast
      rw [← C.map_comp]
      have hc : SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ SimplexCategory.δ k =
          SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
        ext i; fin_cases i
        exact congrArg Fin.val (succAbove_last_of_lt_last hk)
      change C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ SimplexCategory.δ k).op
        (yonedaEquiv cSimp) = cLast
      rw [hc]
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      let sr : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ :=
        (show Monotone (fun _ : Fin (d + 1) ↦ ULift.up (Fin.last (m + 1))) from
          fun _ _ _ ↦ le_rfl).functor
      have hsr : (nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
          (((join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x)) =
          (nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr := by
        refine ComposableArrows.ext (fun a ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply QPlain'.toQ_injective (m + 1)
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (join_inr_comp_coneToJoin_hom m) (op ⦋d⦌)) x
        have h1' := Functor.congr_obj h1 a
        change QPlain'.toQ.{u} (m + 1) (QPlain'.coneFaceHom.{u} (m + 1)
          (((join.inr Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x).obj a)) =
          ULift.up (Fin.last (m + 1), 1)
        rw [h1']
        exact ULift.ext (QPlain'.coneFaceHom_last.{u} (m + 1))
      change σ'.app (op ⦋d⦌) ((nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor).app
          (op ⦋d⦌) ((join.inr Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x)) =
        (const cLast).app (op ⦋d⦌) x
      rw [hsr]
      refine (hσ'_R sr).trans ?_
      change cSimp.app (op ⦋d⦌) ((stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌) sr) =
        C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op cLast
      have hsr_inv : (stdSimplex.isoNerve (m + 1)).inv.app (op ⦋d⦌) sr =
          (Δ[m + 1] : SSet.{u}).map
            (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op
            (yonedaEquiv (𝟙 Δ[m + 1])) :=
        stdSimplex.ext _ _ fun _ ↦ rfl
      rw [hsr_inv]
      have hnat := ConcreteCategory.congr_hom
        (cSimp.naturality (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op)
        (yonedaEquiv (𝟙 Δ[m + 1]))
      refine hnat.trans ?_
      change C.map (SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp) =
        (C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op ≫
          C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op) (yonedaEquiv cSimp)
      rw [← C.map_comp]
      have hcomp : SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) =
          SimplexCategory.const ⦋d⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
        ext a; rfl
      change C.map _ _ = C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 ≫
        SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
      rw [hcomp]
  have hslice_base_eq : ∀ (k : Fin (m + 2)),
      join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k =
        yonedaEquiv.symm (sFace k).b ≫ F := by
    intro k
    by_cases hk : k < Fin.last (m + 1)
    · simp only [sliceFaceMap, hk, ↓reduceIte]
      have hL := (sFace k).left_eq
      rw [qPlain_ofLeft_eq_delta_comp_coneHom, Category.assoc] at hL
      rw [← Category.assoc, join_inl_comp_coneToJoin_hom, Category.assoc, hL, Iso.hom_inv_id_assoc]
    · have hk_eq : k = Fin.last (m + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
      simp only [sliceFaceMap, hk, ↓reduceIte]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      let s0 := ((stdSimplex.isoNerve m).hom.app (op ⦋d⦌) x)
      let sf : (nerve (QPlain.{u} m)) _⦋d⦌ :=
        (nerveMap (QPlain.ofLeft.{u} m).monotone.functor).app (op ⦋d⦌) s0
      let sq0 : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌ :=
        (nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
          ((join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x)
      have hsq_eq : (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 =
          (nerveMap (QPlain.map.{u} (SimplexCategory.δ (Fin.last (m + 1)))).monotone.functor).app
            (op ⦋d⦌) sf := by
        refine ComposableArrows.ext (fun a ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (join_inl_comp_coneToJoin_hom m) (op ⦋d⦌)) x
        have h1' := Functor.congr_obj h1 a
        change (QPlain'.coneFaceHom.{u} (m + 1)
          (((join.inl Δ[m] Δ[0] ≫ (coneToJoin m).hom).app (op ⦋d⦌) x).obj a)).down.1 =
          ((Fin.last (m + 1)).succAbove (x a), 0)
        rw [h1']
        change (QPlain'.coneFaceHom.{u} (m + 1)
          (ULift.up ((Fin.last (m + 1)).succAbove (x a)))).down.1 = _
        rw [congrFun Fin.succAbove_last (x a)]
        exact QPlain'.coneFaceHom_castSucc.{u} (m + 1) (x a)
      change σ'.app (op ⦋d⦌) sq0 = (yonedaEquiv.symm (sFace k).b ≫ F).app (op ⦋d⦌) x
      rw [hk_eq]
      refine (hσ'_face (Fin.last (m + 1)) sf sq0 hsq_eq).trans ?_
      have hL := ConcreteCategory.congr_hom
        (NatTrans.congr_app (sFace (Fin.last (m + 1))).left_eq (op ⦋d⦌)) s0
      refine hL.trans ?_
      change (yonedaEquiv.symm (sFace (Fin.last (m + 1))).b ≫ F).app (op ⦋d⦌)
        (((stdSimplex.isoNerve m).hom ≫ (stdSimplex.isoNerve m).inv).app (op ⦋d⦌) x) = _
      rw [Iso.hom_inv_id]; rfl
  let faceMap (k : Fin (m + 2)) : Δ[m] ⟶ PullbackSlice F cLast :=
    Limits.pullback.lift
      (yonedaEquiv.symm (sFace k).b)
      (yonedaEquiv.symm (slice.objEquiv.symm ⟨(coneToJoin m).hom ≫ sliceFaceMap k,
        hslice_last_eq k⟩))
      (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change F.app (op ⦋m⦌) (sFace k).b =
          yonedaEquiv (join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫ sliceFaceMap k)
        rw [hslice_base_eq k, yonedaEquiv_comp, Equiv.apply_symm_apply])
  have hcompat_ψ : boundary.IsCompatible faceMap := by
    cases m with
    | zero => exact (boundary.isCompatible_zero_iff_true _).2 trivial
    | succ m' =>
      rw [boundary.isCompatible_iff]
      intro j k hjk
      have hcomp := (boundary.IsCompatible.of_hom σ₀).δ_pred_comp j k hjk
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
        have hbi : ∀ i : Fin (m' + 3),
            yonedaEquiv.symm (sFace i).b = boundary.ι i ≫ σ₀ ≫ bPlain F := fun i ↦
          yonedaEquiv.injective (by
            rw [Equiv.apply_symm_apply, ← Category.assoc, yonedaEquiv_comp]; rfl)
        rw [hbi j, hbi k]
        simpa only [Category.assoc] using congrArg (· ≫ bPlain F) hcomp
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
        apply yonedaEquiv.injective
        apply slice.objEquiv.injective
        apply Subtype.ext
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [SimplicialObject.δ, slice.objEquiv_map_coe, Equiv.apply_symm_apply,
          SimplicialObject.δ, slice.objEquiv_map_coe, Equiv.apply_symm_apply]
        change join.map (stdSimplex.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))))
              (𝟙 Δ[0]) ≫ (coneToJoin (m' + 1)).hom ≫ sliceFaceMap j =
          join.map (stdSimplex.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))
              (𝟙 Δ[0]) ≫ (coneToJoin (m' + 1)).hom ≫ sliceFaceMap k
        conv_lhs => rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc]
        conv_rhs => rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc]
        congr 1
        have hj_lt : j < Fin.last (m' + 2) := lt_of_lt_of_le hjk (Fin.le_last k)
        simp only [sliceFaceMap, hj_lt, ↓reduceIte]
        by_cases hk : k < Fin.last (m' + 2)
        · simp only [hk, ↓reduceIte]
          have hkp : k.pred (Fin.ne_zero_of_lt hjk) < Fin.last (m' + 1) := by
            rw [Fin.lt_def]; simp only [Fin.val_pred, Fin.val_last]
            have : k.val < m' + 2 := hk; omega
          have hjp : j.castPred (Fin.ne_last_of_lt hjk) < Fin.last (m' + 1) := by
            rw [Fin.lt_def]; simp only [Fin.coe_castPred, Fin.val_last]
            have : j.val < k.val := hjk; have : k.val < m' + 2 := hk; omega
          conv_lhs => rw [← Category.assoc, extendLast_δ_comp_coneHom hkp, Category.assoc]
          conv_rhs => rw [← Category.assoc, extendLast_δ_comp_coneHom hjp, Category.assoc]
          congr 1
          have h1 := congrArg (fun t : Δ[m'] ⟶ MPlain F ↦ (yonedaEquiv t).h) hcomp
          rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h1
          exact h1
        · have hk_eq : k = Fin.last (m' + 2) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
          simp only [hk, ↓reduceIte]
          refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sc ↦ ?_)
          let sf : (nerve (QPlain.{u} (m' + 1))) _⦋d⦌ :=
            (nerveMap (uliftOrderHom.{u}
                (extendLast
                  (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))))).monotone.functor ≫
              nerveMap (QPlain.coneHom.{u} (m' + 1)).monotone.functor).app (op ⦋d⦌) sc
          let sq0 : (nerve (QPlain'.{u} (m' + 2))) _⦋d⦌ :=
            (nerveMap (uliftOrderHom.{u}
                (extendLast
                  (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))))).monotone.functor ≫
              nerveMap (QPlain'.coneFaceHom.{u} (m' + 2)).monotone.functor).app (op ⦋d⦌) sc
          have hsq_eq : (nerveMap (QPlain'.toQ.{u} (m' + 2)).monotone.functor).app (op ⦋d⦌) sq0 =
              (nerveMap (QPlain.map.{u} (SimplexCategory.δ j)).monotone.functor).app
                (op ⦋d⦌) sf :=
            ComposableArrows.ext
              (fun a ↦ ULift.ext (qPlain_coneFaceHom_extendLast_eq.{u} hjk hk_eq (sc.obj a).down))
              (fun _ _ ↦ Subsingleton.elim _ _)
          exact (hσ'_face j sf sq0 hsq_eq).symm
  let ψ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ PullbackSlice F cLast := hcompat_ψ.desc
  have hterm' : (PullbackSlice F cLast).IsTerminalVertex
      ((PullbackSlice F cLast).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ ψ₀))) := by
    have hterm_c : ∀ (c' : C _⦋0⦌) (hc : vLast.c = c'),
        (PullbackSlice F c').IsTerminalVertex
          ((eqToHom (congrArg (PullbackSlice F) hc)).app (op ⦋0⦌)
            (mPlainVertexToPullbackSlice F vLast)) := by
      rintro _ rfl
      rw [eqToHom_refl]; exact hterm
    have hlast_eq : (PullbackSlice F cLast).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ ψ₀)) =
        (eqToHom (congrArg (PullbackSlice F) hvLast_c)).app (op ⦋0⦌)
          (mPlainVertexToPullbackSlice F vLast) := by
      have h0lt : (0 : Fin (m + 2)) < Fin.last (m + 1) := by
        rw [Fin.lt_def]; simp
      have h0c_last : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
          nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const cLast := by
        have h := hslice_last_eq 0
        simp only [sliceFaceMap, h0lt, ↓reduceIte] at h
        exact h
      have hw0 : ∀ (c' : C _⦋0⦌)
          (h0c : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const c'),
          yonedaEquiv.symm (sFace 0).b ≫ F =
            yonedaEquiv.symm (slice.objEquiv.symm
              ⟨(coneToJoin m).hom ≫ nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
                (sFace 0).h, h0c⟩) ≫ slice.π (const c') := fun c' h0c ↦ by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hL := (sFace 0).left_eq
        rw [qPlain_ofLeft_eq_delta_comp_coneHom, Category.assoc] at hL
        change F.app (op ⦋m⦌) (sFace 0).b =
          yonedaEquiv (join.inl (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace 0).h)
        rw [← Category.assoc, join_inl_comp_coneToJoin_hom, Category.assoc, hL,
          Iso.hom_inv_id_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]
      have : ∀ (c' : C _⦋0⦌) (hc : vLast.c = c')
          (h0c : join.inr (Δ[m] : SSet.{u}) Δ[0] ≫ (coneToJoin m).hom ≫
            nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace 0).h = const c'),
          (PullbackSlice F c').map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
            (yonedaEquiv (Limits.pullback.lift
              (yonedaEquiv.symm (sFace 0).b)
              (yonedaEquiv.symm (slice.objEquiv.symm
                ⟨(coneToJoin m).hom ≫ nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
                  (sFace 0).h, h0c⟩))
              (hw0 c' h0c))) =
            (eqToHom (congrArg (PullbackSlice F) hc)).app (op ⦋0⦌)
              (mPlainVertexToPullbackSlice F vLast) := by
        rintro _ rfl h0c
        rw [eqToHom_refl]; change _ = mPlainVertexToPullbackSlice F vLast
        apply yonedaEquiv.symm.injective
        rw [mPlainVertexToPullbackSlice, ← yonedaEquiv_symm_naturality_left,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
          exact yonedaEquiv_symm_naturality_left _ _
        · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
          apply yonedaEquiv.injective
          apply slice.objEquiv.injective
          apply Subtype.ext
          rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, slice.objEquiv_map_coe,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change join.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
              (𝟙 Δ[0]) ≫ (coneToJoin m).hom ≫
                nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace 0).h =
            (coneToJoin 0).hom ≫ nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
              nerveMap (QPlain.map.{u}
                (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).monotone.functor ≫
                (sFace 0).h
          rw [← Category.assoc, join_map_comp_coneToJoin_hom, Category.assoc,
            ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
            extendLast_const_last_comp_coneHom, Category.assoc]
      have hf0 : boundary.ι 0 ≫ ψ₀ = faceMap 0 := hcompat_ψ.ι_desc 0
      rw [hf0]
      have hfm : faceMap 0 = Limits.pullback.lift (yonedaEquiv.symm (sFace 0).b)
          (yonedaEquiv.symm (slice.objEquiv.symm
            ⟨(coneToJoin m).hom ≫ nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
              (sFace 0).h, h0c_last⟩)) (hw0 cLast h0c_last) := by
        apply Limits.pullback.hom_ext
        · simp [faceMap]
        · simp only [Limits.pullback.lift_snd, faceMap]
          apply yonedaEquiv.injective; apply slice.objEquiv.injective; apply Subtype.ext
          simp only [Equiv.apply_symm_apply, sliceFaceMap, h0lt, ↓reduceIte]
      rw [hfm]
      exact this cLast hvLast_c h0c_last
    rw [hlast_eq]; exact hterm_c cLast hvLast_c
  obtain ⟨ψ, hψ⟩ := (isTerminalVertex_iff _).mp hterm' ψ₀ rfl
  have hface : ∀ k : Fin (m + 2), stdSimplex.δ k ≫ ψ = faceMap k := fun k ↦ by
    have h1 := congrArg (boundary.ι k ≫ ·) hψ
    rw [hcompat_ψ.ι_desc, boundary.ι_ι_assoc] at h1
    exact h1.symm
  refine ⟨ψ, fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have h1 := congrArg (fun f ↦ yonedaEquiv (f ≫ Limits.pullback.fst F _)) (hface k)
    rw [Category.assoc, Limits.pullback.lift_fst, Equiv.apply_symm_apply] at h1
    exact h1
  · have h1 := congrArg
      (fun f ↦ (slice.objEquiv (yonedaEquiv (f ≫ Limits.pullback.snd F _))).1) (hface k)
    rw [Category.assoc, Limits.pullback.lift_snd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h1
    simpa only [sliceFaceMap, hk, ↓reduceIte] using h1
  · have h1 := congrArg
      (fun f ↦ (slice.objEquiv (yonedaEquiv (f ≫ Limits.pullback.snd F _))).1)
      (hface (Fin.last (m + 1)))
    rw [Category.assoc, Limits.pullback.lift_snd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h1
    simpa only [sliceFaceMap, lt_irrefl, ↓reduceIte] using h1

/-- **Single-Simplex Terminal Filling Lemma for `MPlain F`**: when `C` is a quasicategory, any
boundary `σ₀ : ∂Δ[m + 1] ⟶ MPlain F` over `cSimp : Δ[m + 1] ⟶ C` whose last vertex is terminal
in `PullbackSlice F _` extends to a simplex `σ : Δ[m + 1] ⟶ MPlain F` over `cSimp`. -/
theorem mPlain_terminal_fill [Quasicategory C] (F : B ⟶ C) (m : ℕ)
    (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ MPlain F) (cSimp : Δ[m + 1] ⟶ C)
    (hp : σ₀ ≫ pPlain F = ∂Δ[m + 1].ι ≫ cSimp)
    (hterm : IsTerminalMPlainVertex F
      ((MPlain F).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀)))) :
    ∃ σ : Δ[m + 1] ⟶ MPlain F, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ pPlain F = cSimp := by
  classical
  let sFace (k : Fin (m + 2)) : (MPlain F) _⦋m⦌ := yonedaEquiv (boundary.ι k ≫ σ₀)
  let cLast : C _⦋0⦌ :=
    C.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op (yonedaEquiv cSimp)
  have hsFace_c : ∀ k : Fin (m + 2), (sFace k).c = C.δ k (yonedaEquiv cSimp) := fun k ↦ by
    have h1 := congrArg yonedaEquiv (show boundary.ι k ≫ σ₀ ≫ pPlain F =
      boundary.ι k ≫ ∂Δ[m + 1].ι ≫ cSimp by rw [hp])
    rw [← Category.assoc, yonedaEquiv_comp, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1
  have hvLast_c : ((MPlain F).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0)).c =
      cLast := by
    change C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op (sFace 0).c = cLast
    rw [hsFace_c 0]
    change (C.map (SimplexCategory.δ (0 : Fin (m + 2))).op ≫
        C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (yonedaEquiv cSimp) = cLast
    rw [← C.map_comp]
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫
        SimplexCategory.δ (0 : Fin (m + 2)) =
        SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
      ext i; fin_cases i
      refine congrArg Fin.val ?_
      change (0 : Fin (m + 2)).succAbove (Fin.last m) = Fin.last (m + 1)
      rw [Fin.succAbove_zero]
      exact Fin.succ_last m
    change C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫
      SimplexCategory.δ (0 : Fin (m + 2))).op (yonedaEquiv cSimp) = cLast
    rw [hcomp]
  obtain ⟨σ', hσ'_R, hσ'_face⟩ := mPlain_glue_extend F m σ₀ cSimp hsFace_c
  obtain ⟨ψ, hψ_fst, hψ_snd_lt, hψ_snd_last⟩ :=
    mPlain_slice_fill F m σ₀ cSimp hsFace_c hvLast_c hterm σ' hσ'_R hσ'_face
  let bNew : B _⦋m + 1⦌ := yonedaEquiv (ψ ≫ Limits.pullback.fst F _)
  let uNew : join (Δ[m + 1] : SSet.{u}) Δ[0] ⟶ C :=
    (slice.objEquiv (yonedaEquiv (ψ ≫ Limits.pullback.snd F _))).1
  let τ : nerve (ULift.{u} (Fin (m + 3))) ⟶ C := (coneToJoin (m + 1)).inv ≫ uNew
  have hcompat_glue :
      nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ' =
        nerveMap (uliftOrderHom.{u}
          (SimplexCategory.δ (Fin.last (m + 1)).castSucc)).monotone.functor ≫ τ := by
    have hlhs : (slice.objEquiv (yonedaEquiv
        (stdSimplex.δ (Fin.last (m + 1)) ≫ ψ ≫ Limits.pullback.snd F _))).1 =
        join.map (stdSimplex.δ (Fin.last (m + 1))) (𝟙 Δ[0]) ≫ uNew := by
      rw [stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ, slice.objEquiv_map_coe]; rfl
    have h1 : join.map (stdSimplex.δ (Fin.last (m + 1))) (𝟙 Δ[0]) ≫ uNew =
        (coneToJoin m).hom ≫ nerveMap (QPlain'.coneFaceHom.{u} (m + 1)).monotone.functor ≫ σ' :=
      hlhs.symm.trans hψ_snd_last
    rw [← cancel_epi (coneToJoin m).hom, h1.symm]
    dsimp only [τ]
    rw [← extendLast_δ_last m, ← Category.assoc (coneToJoin m).hom,
      ← join_map_comp_coneToJoin_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  obtain ⟨hNew, hhQ', hhCone⟩ := nerveQPlain_glue σ' τ hcompat_glue
  let sNew : (MPlain F) _⦋m + 1⦌ := {
    b := bNew
    c := yonedaEquiv cSimp
    h := hNew
    left_eq := by
      rw [qPlain_ofLeft_eq_delta_comp_coneHom, Category.assoc, hhCone]
      dsimp only [τ]
      rw [← cancel_epi (stdSimplex.isoNerve (m + 1)).hom, ← Category.assoc,
        ← join_inl_comp_coneToJoin_hom, Category.assoc, Iso.hom_inv_id_assoc,
        Iso.hom_inv_id_assoc]
      apply yonedaEquiv.injective
      have hcond := congrArg yonedaEquiv
        (show (ψ ≫ Limits.pullback.fst F _) ≫ F = (ψ ≫ Limits.pullback.snd F _) ≫ slice.π _ by
          rw [Category.assoc, Category.assoc, Limits.pullback.condition])
      conv_lhs at hcond => rw [yonedaEquiv_comp]
      conv_rhs at hcond => rw [yonedaEquiv_comp, slice.π_app]
      conv_rhs => rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hcond.symm
    right_eq := by
      dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
      refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sr ↦ ?_)
      have hq : (nerveMap (QPlain.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr =
          (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌)
            ((nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) :=
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      change hNew.app (op ⦋d⦌)
        ((nerveMap (QPlain.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr) = _
      rw [hq]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhQ' (op ⦋d⦌))
        ((nerveMap (QPlain'.ofRight.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sr)
      refine h1.trans ((hσ'_R sr).trans ?_)
      rw [Equiv.symm_apply_apply] }
  refine ⟨yonedaEquiv.symm sNew, ?_, ?_⟩
  · symm
    rw [boundary.eq_ι_comp_iff]
    intro k
    rw [Equiv.apply_symm_apply]
    change sFace k = (MPlain F).δ k sNew
    refine MPlainSimplex.ext ?_ ?_ ?_
    · exact (hψ_fst k).symm.trans (stdSimplex.yonedaEquiv_δ_comp _ k)
    · exact hsFace_c k
    · refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun sf ↦ ?_)
      let q := (nerveMap (QPlain.map.{u} (SimplexCategory.δ k)).monotone.functor).app (op ⦋d⦌) sf
      change (sFace k).h.app (op ⦋d⦌) sf = hNew.app (op ⦋d⦌) q
      by_cases htop : ULift.up (Fin.last (m + 1), (0 : Fin 2)) ∈ Set.range q.obj
      · obtain ⟨a₀, ha₀⟩ := htop
        have ha1 : k.succAbove (sf.obj a₀).down.1 = Fin.last (m + 1) :=
          congrArg (fun p : QPlain.{u} (m + 1) ↦ p.down.1) ha₀
        have hk_lt : k < Fin.last (m + 1) := by
          by_contra hge
          have hke : k = Fin.last (m + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hge)
          subst hke
          exact Fin.succAbove_ne (Fin.last (m + 1)) _ ha1
        have hsf_last : (sf.obj a₀).down = (Fin.last m, 0) := by
          refine Prod.ext ?_ (congrArg (fun p : QPlain.{u} (m + 1) ↦ p.down.2) ha₀)
          exact Fin.succAbove_right_injective (ha1.trans (succAbove_last_of_lt_last hk_lt).symm)
        have hmem_cone : ∀ a, ∃ x : Fin (m + 2),
            (QPlain.coneHom.{u} m (ULift.up x)).down = (sf.obj a).down := by
          intro a
          rcases le_total a a₀ with hle | hge
          · have h1 := sf.monotone hle
            have h2 : (sf.obj a).down.2 = 0 :=
              le_antisymm (h1.2.trans (le_of_eq (congrArg Prod.snd hsf_last))) (Fin.zero_le _)
            exact ⟨(sf.obj a).down.1.castSucc, by
              rw [QPlain.coneHom_castSucc.{u}]; exact Prod.ext rfl h2.symm⟩
          · have h1 := sf.monotone hge
            have h2 : (sf.obj a).down.1 = Fin.last m :=
              le_antisymm (Fin.le_last _) ((le_of_eq (congrArg Prod.fst hsf_last).symm).trans h1.1)
            rcases Fin.eq_zero_or_eq_succ (sf.obj a).down.2 with hz | ⟨j, ho⟩
            · exact ⟨(Fin.last m).castSucc, by
                rw [QPlain.coneHom_castSucc.{u}]; exact Prod.ext h2.symm hz.symm⟩
            · have ho' : (sf.obj a).down.2 = 1 := by rw [ho, Fin.eq_zero j]; rfl
              exact ⟨Fin.last (m + 1), by
                rw [QPlain.coneHom_last.{u}]; exact Prod.ext h2.symm ho'.symm⟩
        have hmono_c : Monotone (fun a : Fin (d + 1) ↦ ULift.up (hmem_cone a).choose) := by
          intro a b hab
          have hle : QPlain.coneHom.{u} m (ULift.up (hmem_cone a).choose) ≤
              QPlain.coneHom.{u} m (ULift.up (hmem_cone b).choose) := by
            rw [ULift.ext (hmem_cone a).choose_spec, ULift.ext (hmem_cone b).choose_spec]
            exact sf.monotone hab
          change (hmem_cone a).choose ≤ (hmem_cone b).choose
          revert hle
          generalize (hmem_cone a).choose = xa; generalize (hmem_cone b).choose = xb
          refine Fin.lastCases ?_ (fun ia ↦ ?_) xa
          · refine Fin.lastCases (fun _ ↦ le_rfl) (fun ib h ↦ ?_) xb
            change (QPlain.coneHom.{u} m (ULift.up (Fin.last (m + 1)))).down ≤
              (QPlain.coneHom.{u} m (ULift.up ib.castSucc)).down at h
            rw [QPlain.coneHom_last.{u}, QPlain.coneHom_castSucc.{u}] at h
            exact absurd h.2 (show ¬ ((1 : Fin 2) ≤ (0 : Fin 2)) by decide)
          · refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun ib h ↦ ?_) xb
            change (QPlain.coneHom.{u} m (ULift.up ia.castSucc)).down ≤
              (QPlain.coneHom.{u} m (ULift.up ib.castSucc)).down at h
            rw [QPlain.coneHom_castSucc.{u}, QPlain.coneHom_castSucc.{u}] at h
            exact Fin.castSucc_le_castSucc_iff.mpr h.1
        let sc : (nerve (ULift.{u} (Fin (m + 2)))) _⦋d⦌ := hmono_c.functor
        have hsf_eq : (nerveMap (QPlain.coneHom.{u} m).monotone.functor).app (op ⦋d⦌) sc = sf :=
          ComposableArrows.ext (fun a ↦ ULift.ext (hmem_cone a).choose_spec)
            (fun _ _ ↦ Subsingleton.elim _ _)
        have hτk : nerveMap (uliftOrderHom.{u}
            (extendLast (SimplexCategory.δ k))).monotone.functor ≫
            τ = nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫ (sFace k).h := by
          have hlhs : (slice.objEquiv (yonedaEquiv
              (stdSimplex.δ k ≫ ψ ≫ Limits.pullback.snd F _))).1 =
              join.map (stdSimplex.δ k) (𝟙 Δ[0]) ≫ uNew := by
            rw [stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ, slice.objEquiv_map_coe]; rfl
          have h1 : join.map (stdSimplex.δ k) (𝟙 Δ[0]) ≫ uNew =
              (coneToJoin m).hom ≫ nerveMap (QPlain.coneHom.{u} m).monotone.functor ≫
                (sFace k).h :=
            hlhs.symm.trans (hψ_snd_lt k hk_lt)
          rw [← cancel_epi (coneToJoin m).hom, ← h1]
          dsimp only [τ]
          rw [← Category.assoc (coneToJoin m).hom, ← join_map_comp_coneToJoin_hom, Category.assoc,
            Iso.hom_inv_id_assoc]
          rfl
        have hq_eq : q = (nerveMap (uliftOrderHom.{u}
            (extendLast (SimplexCategory.δ k))).monotone.functor ≫
            nerveMap (QPlain.coneHom.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sc := by
          dsimp only [q]
          rw [← hsf_eq]
          exact (ConcreteCategory.congr_hom
            (NatTrans.congr_app (extendLast_δ_comp_coneHom hk_lt) (op ⦋d⦌)) sc).symm
        rw [hq_eq, ← hsf_eq]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhCone (op ⦋d⦌))
          ((nerveMap (uliftOrderHom.{u} (extendLast (SimplexCategory.δ k))).monotone.functor).app
            (op ⦋d⦌) sc)
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hτk (op ⦋d⦌)) sc
        exact h2.symm.trans h1.symm
      · let sq0 : (nerve (QPlain'.{u} (m + 1))) _⦋d⦌ :=
          (show Monotone (fun a : Fin (d + 1) ↦
              (ULift.up ⟨(q.obj a).down, fun heq ↦ htop ⟨a, ULift.ext heq⟩⟩ : QPlain'.{u} (m + 1)))
            from fun _ _ hab ↦ q.monotone hab).functor
        have hsq_eq : (nerveMap (QPlain'.toQ.{u} (m + 1)).monotone.functor).app (op ⦋d⦌) sq0 = q :=
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        rw [← hsq_eq]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hhQ' (op ⦋d⦌)) sq0
        exact (h1.trans (hσ'_face k sf sq0 hsq_eq)).symm
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end MPlainFilling

end SSet
