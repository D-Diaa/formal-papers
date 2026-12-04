module

public import PaperLib.CategoryTheory.HigherToposAlgebra.PlainAdjoint
public import PaperLib.CategoryTheory.HigherToposAlgebra.PosetGluing
public import PaperLib.CategoryTheory.HigherToposAlgebra.SkeletalLift
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex

import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Parametrized Comma Simplicial Set and Homotopy-Category Square

Defines the parametrized comma simplicial set `SSet.MParam T` for a bifunctor `T : A ⊗ B ⟶ C` with
projections `pParam T : MParam T ⟶ A.op ⊗ C` and `bParam T : MParam T ⟶ B`, identifies its
`0`-simplices with vertices of `PullbackSlice (lift (const a) (𝟙 B) ≫ T) c`, defines the strict
fiber embedding `mPlainToMParam : MPlain (lift (const a) (𝟙 B) ≫ T) ⟶ MParam T`, and proves the
homotopy-category square identity `SSet.MParam.homotopyCategory_square_eq` for `1`-simplices.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

/-! ### 1. The parametrized comma simplicial set `MParam T` -/

section MParamDef

variable {A B C : SSet.{u}}

private lemma nerveMap_id_eq {α : Type u} [Preorder α] :
    nerveMap (𝟭 α) = 𝟙 (nerve α) :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma nerveMap_comp_eq {α β γ : Type u} [Preorder α] [Preorder β] [Preorder γ]
    (F : α ⥤ β) (G : β ⥤ γ) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma qPoset_map_id (n : ℕ) :
    (QPoset.map.{u} (𝟙 ⦋n⦌)).monotone.functor = 𝟭 (QPoset.{u} n) :=
  CategoryTheory.Functor.ext
    (fun ⟨q⟩ ↦ ULift.ext (by cases q <;> rfl))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma qPoset_map_comp {l m n : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QPoset.map.{u} (ψ ≫ φ)).monotone.functor =
      (QPoset.map.{u} ψ).monotone.functor ⋙ (QPoset.map.{u} φ).monotone.functor :=
  CategoryTheory.Functor.ext
    (fun ⟨q⟩ ↦ ULift.ext (by cases q <;> rfl))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma nerveMap_pPoset_toQ_comp_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (PPoset.toQ.{u} m).monotone.functor ≫
        nerveMap (QPoset.map.{u} φ).monotone.functor =
      nerveMap (PPoset.map.{u} φ).monotone.functor ≫
        nerveMap (PPoset.toQ.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1

private lemma nerveMap_pPoset_map_comp_projA {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (PPoset.map.{u} φ).monotone.functor ≫
        nerveMap (PPoset.projA.{u} n).monotone.functor =
      nerveMap (PPoset.projA.{u} m).monotone.functor ≫
        nerveMap (uliftOrderHom.{u} (SimplexCategory.rev.map φ)).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨p⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (φ.toOrderHom p.fst).rev = (SimplexCategory.rev.map φ).toOrderHom p.fst.rev
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

private lemma nerveMap_pPoset_map_comp_projB {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (PPoset.map.{u} φ).monotone.functor ≫
        nerveMap (PPoset.projB.{u} n).monotone.functor =
      nerveMap (PPoset.projB.{u} m).monotone.functor ≫
        nerveMap (uliftOrderHom.{u} φ).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1

private lemma nerveMap_qPoset_ofRight_comp_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (QPoset.ofRight.{u} m).monotone.functor ≫
        nerveMap (QPoset.map.{u} φ).monotone.functor =
      nerveMap (uliftOrderHom.{u} φ).monotone.functor ≫
        nerveMap (QPoset.ofRight.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1

/-- An `n`-simplex of `MParam T` consists of `a : A.op _⦋n⦌`, `b : B _⦋n⦌`, `c : C _⦋n⦌`, and a
diagram `h : nerve (QPoset n) ⟶ C` agreeing with `T(opObjEquiv a, b)` on `PPoset n` and with `c`
on the upper simplex `QPoset.ofRight n`. -/
@[ext]
structure MParamSimplex (T : A ⊗ B ⟶ C) (n : ℕ) where
  /-- Simplex in `A.op`. -/
  a : A.op _⦋n⦌
  /-- Simplex in `B`. -/
  b : B _⦋n⦌
  /-- Simplex in `C`. -/
  c : C _⦋n⦌
  /-- Diagram morphism `nerve (QPoset n) ⟶ C`. -/
  h : nerve (QPoset.{u} n) ⟶ C
  /-- Lower boundary matches `T` on `(opObjEquiv a, b)`. -/
  left_eq : nerveMap (PPoset.toQ.{u} n).monotone.functor ≫ h =
    lift
      (nerveMap (PPoset.projA.{u} n).monotone.functor ≫ (stdSimplex.isoNerve n).inv ≫
        yonedaEquiv.symm (A.opObjEquiv a))
      (nerveMap (PPoset.projB.{u} n).monotone.functor ≫ (stdSimplex.isoNerve n).inv ≫
        yonedaEquiv.symm b) ≫ T
  /-- Upper boundary matches `c`. -/
  right_eq : nerveMap (QPoset.ofRight.{u} n).monotone.functor ≫ h =
    (stdSimplex.isoNerve n).inv ≫ yonedaEquiv.symm c

/-- Functorial simplicial action on `MParamSimplex T`. -/
@[expose] def MParamSimplex.map {T : A ⊗ B ⟶ C} {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : MParamSimplex T n) : MParamSimplex T m where
  a := A.op.map φ.op s.a
  b := B.map φ.op s.b
  c := C.map φ.op s.c
  h := nerveMap (QPoset.map.{u} φ).monotone.functor ≫ s.h
  left_eq := by
    rw [← Category.assoc, nerveMap_pPoset_toQ_comp_map, Category.assoc, s.left_eq,
      ← Category.assoc, comp_lift]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, lift_fst, ← Category.assoc, ← Category.assoc,
        nerveMap_pPoset_map_comp_projA, Category.assoc, Category.assoc,
        ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
        nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
        yonedaEquiv_symm_naturality_left]
      congr 2
    · rw [lift_snd, lift_snd, ← Category.assoc, ← Category.assoc,
        nerveMap_pPoset_map_comp_projB, Category.assoc, Category.assoc,
        ← Category.assoc (nerveMap (uliftOrderHom.{u} φ).monotone.functor),
        nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
        yonedaEquiv_symm_naturality_left]
  right_eq := by
    rw [← Category.assoc, nerveMap_qPoset_ofRight_comp_map, Category.assoc, s.right_eq,
      ← Category.assoc, nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
      yonedaEquiv_symm_naturality_left]

/-- The parametrized comma simplicial set `MParam T` for a bifunctor `T : A ⊗ B ⟶ C`. -/
@[expose] def MParam (T : A ⊗ B ⟶ C) : SSet.{u} where
  obj m := MParamSimplex T m.unop.len
  map φ := TypeCat.ofHom (MParamSimplex.map φ.unop)
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ MParamSimplex.ext ?_ ?_ ?_ ?_
    · change A.op.map (𝟙 _) s.a = s.a; rw [A.op.map_id]; rfl
    · change B.map (𝟙 _) s.b = s.b; rw [B.map_id]; rfl
    · change C.map (𝟙 _) s.c = s.c; rw [C.map_id]; rfl
    · change nerveMap (QPoset.map.{u} (𝟙 _)).monotone.functor ≫ s.h = s.h
      rw [qPoset_map_id, nerveMap_id_eq, Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ MParamSimplex.ext ?_ ?_ ?_ ?_
    · change A.op.map (f ≫ g) s.a = A.op.map g (A.op.map f s.a); rw [A.op.map_comp]; rfl
    · change B.map (f ≫ g) s.b = B.map g (B.map f s.b); rw [B.map_comp]; rfl
    · change C.map (f ≫ g) s.c = C.map g (C.map f s.c); rw [C.map_comp]; rfl
    · change nerveMap (QPoset.map.{u} (g.unop ≫ f.unop)).monotone.functor ≫ s.h =
        nerveMap (QPoset.map.{u} g.unop).monotone.functor ≫
          nerveMap (QPoset.map.{u} f.unop).monotone.functor ≫ s.h
      rw [qPoset_map_comp, nerveMap_comp_eq, Category.assoc]

/-- Base projection `pParam T : MParam T ⟶ A.op ⊗ C`. -/
@[expose] def pParam (T : A ⊗ B ⟶ C) : MParam T ⟶ A.op ⊗ C where
  app _ := TypeCat.ofHom fun s ↦ (s.a, s.c)
  naturality _ _ _ := rfl

/-- Fiber projection `bParam T : MParam T ⟶ B`. -/
@[expose] def bParam (T : A ⊗ B ⟶ C) : MParam T ⟶ B where
  app _ := TypeCat.ofHom fun s ↦ s.b
  naturality _ _ _ := rfl

lemma pParam_app (T : A ⊗ B ⟶ C) (m : SimplexCategoryᵒᵖ) (s : (MParam T).obj m) :
    (pParam T).app m s = (s.a, s.c) := rfl

@[simp]
lemma bParam_app (T : A ⊗ B ⟶ C) (m : SimplexCategoryᵒᵖ) (s : (MParam T).obj m) :
    (bParam T).app m s = s.b := rfl

/-- Slice inclusion `j ↦ (last n, j)` into `PPoset n`. -/
@[expose] def PPoset.lastSlice (n : ℕ) : ULift.{u} (Fin (n + 1)) →o PPoset.{u} n where
  toFun j := ULift.up ⟨Fin.last n, j.down, Fin.le_last j.down⟩
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    exact ⟨le_rfl, hab⟩

lemma pPoset_lastSlice_comp_toQ (n : ℕ) :
    nerveMap (PPoset.lastSlice.{u} n).monotone.functor ≫
        nerveMap (PPoset.toQ.{u} n).monotone.functor =
      nerveMap (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last (n + 1)))).monotone.functor ≫
        nerveMap (QPoset.coneHom.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨j⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change QPoset0.inl (Fin.last n) j (Fin.le_last j) =
    (QPoset.coneHom.{u} n (ULift.up ((Fin.last (n + 1)).succAbove j))).down
  rw [congrFun Fin.succAbove_last j, QPoset.coneHom_castSucc.{u}]

lemma pPoset_lastSlice_comp_projA (n : ℕ) :
    nerveMap (PPoset.lastSlice.{u} n).monotone.functor ≫
        nerveMap (PPoset.projA.{u} n).monotone.functor =
      nerveMap (uliftOrderHom.{u} (SimplexCategory.const ⦋n⦌ ⦋n⦌ 0)).monotone.functor := by
  rw [← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (Fin.last n).rev = (0 : Fin (n + 1))
  exact Fin.rev_last n

lemma pPoset_lastSlice_comp_projB (n : ℕ) :
    nerveMap (PPoset.lastSlice.{u} n).monotone.functor ≫
        nerveMap (PPoset.projB.{u} n).monotone.functor =
      𝟙 (nerve (ULift.{u} (Fin (n + 1)))) := by
  rw [← nerveMap_comp_eq, ← nerveMap_id_eq]
  congr 1

lemma qPoset_const_last_comp_coneHom (n : ℕ) :
    nerveMap (uliftOrderHom.{u}
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))).monotone.functor ≫
        nerveMap (QPoset.coneHom.{u} n).monotone.functor =
      nerveMap (uliftOrderHom.{u}
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).monotone.functor ≫
        nerveMap (QPoset.ofRight.{u} n).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact QPoset.coneHom_last.{u} n

lemma rev_map_const_last (n : ℕ) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
  ext i
  rw [SimplexCategory.rev_map_apply]
  change ((Fin.last n).rev).val = (0 : Fin (n + 1)).val
  rw [Fin.rev_last]

lemma stdSimplex_map_const_zero_comp_yoneda {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋n⦌ ⦋n⦌ 0) ≫ yonedaEquiv.symm x =
      const (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) := by
  have hfac : SimplexCategory.const ⦋n⦌ ⦋n⦌ 0 =
      SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    ext i; rfl
  rw [hfac, SSet.stdSimplex.{u}.map_comp, Category.assoc, yonedaEquiv_symm_naturality_left,
    yonedaEquiv_symm_naturality_left]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Base of `QPoset.coneHom n ≫ s.h` factors through `fixFirstArg` at the last vertex of `s.a`. -/
lemma mParamSimplex_coneHom_base_eq {T : A ⊗ B ⟶ C} {n : ℕ} (s : MParamSimplex T n) :
    join.inl (Δ[n] : SSet.{u}) Δ[0] ≫ (coneToJoin n).hom ≫
        nerveMap (QPoset.coneHom.{u} n).monotone.functor ≫ s.h =
      yonedaEquiv.symm s.b ≫
        (lift (const (A.opObjEquiv (A.op.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s.a)))
          (𝟙 B) ≫ T) := by
  rw [← Category.assoc, join_inl_comp_coneToJoin_hom, Category.assoc,
    ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
    ← pPoset_lastSlice_comp_toQ, Category.assoc, s.left_eq, ← Category.assoc,
    ← Category.assoc, comp_lift]
  rw [← Category.assoc (yonedaEquiv.symm s.b), comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, lift_fst, Category.assoc,
      ← Category.assoc (nerveMap (PPoset.lastSlice.{u} n).monotone.functor),
      pPoset_lastSlice_comp_projA,
      ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
      nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
      ← Category.assoc (stdSimplex.isoNerve n).hom, Iso.hom_inv_id, Category.id_comp,
      stdSimplex_map_const_zero_comp_yoneda]
    have ha : A.opObjEquiv (A.op.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s.a) =
        A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (A.opObjEquiv s.a) := by
      rw [op_map, Equiv.apply_symm_apply]
      change A.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op
        (A.opObjEquiv s.a) = _
      rw [rev_map_const_last]
    rw [ha, comp_const]
  · rw [lift_snd, lift_snd, Category.assoc,
      ← Category.assoc (nerveMap (PPoset.lastSlice.{u} n).monotone.functor),
      pPoset_lastSlice_comp_projB, Category.id_comp,
      ← Category.assoc (stdSimplex.isoNerve n).hom, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id]

/-- Apex of `QPoset.coneHom n ≫ s.h` is the last vertex of `s.c`. -/
lemma mParamSimplex_coneHom_apex_eq {T : A ⊗ B ⟶ C} {n : ℕ} (s : MParamSimplex T n) :
    join.inr (Δ[n] : SSet.{u}) Δ[0] ≫ (coneToJoin n).hom ≫
        nerveMap (QPoset.coneHom.{u} n).monotone.functor ≫ s.h =
      const (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s.c) := by
  rw [← Category.assoc, join_inr_comp_coneToJoin_hom, Category.assoc,
    ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
    qPoset_const_last_comp_coneHom, Category.assoc, s.right_eq,
    ← Category.assoc (nerveMap (uliftOrderHom.{u} _).monotone.functor),
    nerveMap_uliftOrderHom_comp_isoNerve_inv, Category.assoc,
    ← Category.assoc (stdSimplex.isoNerve 0).hom, Iso.hom_inv_id, Category.id_comp,
    yonedaEquiv_symm_naturality_left]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_const]

/-! ### 2. Zero-simplices and `PullbackSlice` equivalence -/

/-- Order isomorphism `ULift (Fin 2) ≃o QPoset 0` via `0 ↦ inl 0 0`, `1 ↦ inr 0`. -/
@[expose] def qPosetConeHomZeroIso : ULift.{u} (Fin 2) ≃o QPoset.{u} 0 where
  toFun := QPoset.coneHom.{u} 0
  invFun q := match q.down with
    | .inl _ _ _ => ULift.up 0
    | .inr _ => ULift.up 1
  left_inv x := by
    rcases x with ⟨x⟩; apply ULift.ext
    fin_cases x <;> rfl
  right_inv q := by
    rcases q with ⟨q⟩; apply ULift.ext
    cases q with
    | inl i j h =>
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj; rfl
    | inr k =>
      have hk : k = 0 := Fin.eq_zero k
      subst hk; rfl
  map_rel_iff' := by
    intro a b
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    refine ⟨fun h ↦ ?_, fun h ↦ (QPoset.coneHom.{u} 0).monotone h⟩
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact Fin.zero_le _
    · exact False.elim h
    · exact le_rfl

lemma qPoset_coneHom_zero_comp_symm :
    nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor =
      𝟙 (nerve (ULift.{u} (Fin 2))) := by
  rw [← nerveMap_comp_eq, ← nerveMap_id_eq]
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ qPosetConeHomZeroIso.left_inv x)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

lemma qPoset_symm_comp_coneHom_zero :
    nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor ≫
        nerveMap (QPoset.coneHom.{u} 0).monotone.functor =
      𝟙 (nerve (QPoset.{u} 0)) := by
  rw [← nerveMap_comp_eq, ← nerveMap_id_eq]
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ qPosetConeHomZeroIso.right_inv x)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma const_zero_zero_eq_id :
    SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 ⦋0⦌ :=
  Subsingleton.elim _ _

/-- Send a vertex `v : (MParam T) _⦋0⦌` to the corresponding vertex of
`PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) v.c`. -/
@[expose] noncomputable def mParamVertexToPullbackSlice (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) :
    (PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) v.c) _⦋0⦌ :=
  yonedaEquiv (Limits.pullback.lift
    (yonedaEquiv.symm v.b)
    (yonedaEquiv.symm (slice.objEquiv.symm
      ⟨(coneToJoin 0).hom ≫ nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫ v.h, by
        have h := mParamSimplex_coneHom_apex_eq v
        rw [const_zero_zero_eq_id, op_id, C.map_id] at h
        exact h⟩))
    (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, slice.π_app,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h := mParamSimplex_coneHom_base_eq v
      rw [const_zero_zero_eq_id, op_id, A.op.map_id] at h
      change (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T).app (op ⦋0⦌) v.b =
        yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom ≫
          nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫ v.h)
      rw [h, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl))

/-- Convert a vertex `t` of `PullbackSlice (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T) c` into a
vertex of `MParam T` over `(a, c)`. -/
@[expose] noncomputable def mParamOfPullbackSlice (T : A ⊗ B ⟶ C) (a : A.op _⦋0⦌) (c : C _⦋0⦌)
    (t : (PullbackSlice (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T) c) _⦋0⦌) :
    (MParam T) _⦋0⦌ where
  a := a
  b := (Limits.pullback.fst (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
    (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t
  c := c
  h := nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor ≫
    (coneToJoin 0).inv ≫
    (slice.objEquiv ((Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
      (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t)).1
  left_eq := by
    have hLS : nerveMap (PPoset.toQ.{u} 0).monotone.functor =
        nerveMap (PPoset.projB.{u} 0).monotone.functor ≫
          nerveMap (PPoset.lastSlice.{u} 0).monotone.functor ≫
            nerveMap (PPoset.toQ.{u} 0).monotone.functor := by
      rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
      congr 1
      refine CategoryTheory.Functor.ext (fun ⟨p⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rcases p with ⟨fst, snd, le⟩
      cases Fin.eq_zero fst
      rfl
    have hcomp : nerveMap (PPoset.lastSlice.{u} 0).monotone.functor ≫
        nerveMap (PPoset.toQ.{u} 0).monotone.functor ≫
          nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor =
        (stdSimplex.isoNerve 0).inv ≫ join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom := by
      rw [join_inl_comp_coneToJoin_hom, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, pPoset_lastSlice_comp_toQ, Category.assoc,
        qPoset_coneHom_zero_comp_symm, Category.comp_id]
    have h1 : nerveMap (PPoset.toQ.{u} 0).monotone.functor ≫
        nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor =
        nerveMap (PPoset.projB.{u} 0).monotone.functor ≫
          (stdSimplex.isoNerve 0).inv ≫ join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom := by
      rw [hLS, Category.assoc, Category.assoc, hcomp]
    rw [← Category.assoc (nerveMap (PPoset.toQ.{u} 0).monotone.functor), h1,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
    have hbase : join.inl (Δ[0] : SSet.{u}) Δ[0] ≫
        (slice.objEquiv ((Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
          (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t)).1 =
        yonedaEquiv.symm ((Limits.pullback.fst (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
          (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t) ≫
          lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T := by
      apply yonedaEquiv.injective
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (Limits.pullback.condition (f := lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
            (g := slice.π (const c : Δ[0] ⟶ C))) (op ⦋0⦌)) t
      change (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T).app (op ⦋0⦌)
          ((Limits.pullback.fst (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
            (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t) =
        (slice.π (const c : Δ[0] ⟶ C)).app (op ⦋0⦌)
          ((Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
            (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t) at hcond
      rw [slice.π_app] at hcond
      conv_rhs => rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hcond.symm
    rw [hbase, ← Category.assoc, ← Category.assoc, ← Category.assoc, comp_lift]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, lift_fst, comp_const]
      have hc : yonedaEquiv.symm (A.opObjEquiv a) = const (A.opObjEquiv a) :=
        yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const])
      rw [hc, comp_const, comp_const]
    · rw [lift_snd, lift_snd, Category.comp_id]
      simp [Category.assoc]
  right_eq := by
    have hcomp : nerveMap (QPoset.ofRight.{u} 0).monotone.functor ≫
        nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor =
        (stdSimplex.isoNerve 0).inv ≫ join.inr (Δ[0] : SSet.{u}) Δ[0] ≫ (coneToJoin 0).hom := by
      rw [join_inr_comp_coneToJoin_hom, Iso.inv_hom_id_assoc]
      have h0 : nerveMap (QPoset.ofRight.{u} 0).monotone.functor =
          nerveMap (uliftOrderHom.{u}
            (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0))).monotone.functor ≫
            nerveMap (QPoset.ofRight.{u} 0).monotone.functor := by
        rw [← nerveMap_comp_eq]
        congr 1
        exact CategoryTheory.Functor.ext
          (fun ⟨x⟩ ↦ ULift.ext (congrArg QPoset0.inr (Fin.eq_zero x)))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [h0, ← qPoset_const_last_comp_coneHom, Category.assoc, qPoset_coneHom_zero_comp_symm,
        Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc,
      (slice.objEquiv ((Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
        (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t)).2]
    dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
    congr 1
    exact yonedaEquiv.injective (by rw [yonedaEquiv_const, Equiv.apply_symm_apply])

lemma mParamVertexToPullbackSlice_ofPullbackSlice (T : A ⊗ B ⟶ C) (a : A.op _⦋0⦌) (c : C _⦋0⦌)
    (t : (PullbackSlice (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T) c) _⦋0⦌) :
    mParamVertexToPullbackSlice T (mParamOfPullbackSlice T a c t) = t := by
  apply yonedaEquiv.symm.injective
  rw [mParamVertexToPullbackSlice, Equiv.symm_apply_apply]
  apply Limits.pullback.hom_ext
  · rw [Limits.pullback.lift_fst]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
    change (Limits.pullback.fst (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
        (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t =
      (Limits.pullback.fst (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
        (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) (yonedaEquiv (yonedaEquiv.symm t))
    rw [Equiv.apply_symm_apply]
  · rw [Limits.pullback.lift_snd]
    apply yonedaEquiv.injective
    apply slice.objEquiv.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (coneToJoin 0).hom ≫ nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPosetConeHomZeroIso.{u}.symm.monotone.functor ≫
          (coneToJoin 0).inv ≫
          (slice.objEquiv ((Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
            (slice.π (const c : Δ[0] ⟶ C))).app (op ⦋0⦌) t)).1 =
      (slice.objEquiv (yonedaEquiv (yonedaEquiv.symm t ≫
        Limits.pullback.snd (lift (const (A.opObjEquiv a)) (𝟙 B) ≫ T)
          (slice.π (const c : Δ[0] ⟶ C))))).1
    rw [← Category.assoc (nerveMap (QPoset.coneHom.{u} 0).monotone.functor),
      qPoset_coneHom_zero_comp_symm, Category.id_comp, Iso.hom_inv_id_assoc,
      yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- A vertex `v` of `MParam T` is *terminal* when its image in the pullback slice over `(v.a, v.c)`
is a terminal vertex. -/
@[expose] def IsTerminalMParamVertex (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) : Prop :=
  (PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) v.c).IsTerminalVertex
    (mParamVertexToPullbackSlice T v)

/-! ### 3. Strict fiber embedding `mPlainToMParam` -/

/-- Natural monotone projection `QPoset n →o QPlain n` collapsing the contravariant coordinate:
`inl i j ↦ (j, 0)` and `inr k ↦ (k, 1)`. -/
@[expose] def qPosetToQPlain (n : ℕ) : QPoset.{u} n →o QPlain.{u} n where
  toFun q := ULift.up <| match q.down with
    | .inl _ j _ => (j, 0)
    | .inr k => (k, 1)
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [ULift.up_le] at hab ⊢
    cases a <;> cases b
    · exact ⟨hab.2, le_rfl⟩
    · exact ⟨hab, Fin.zero_le _⟩
    · exact False.elim hab
    · exact ⟨hab, le_rfl⟩

private lemma qPosetToQPlain_natural {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (QPoset.map.{u} φ).monotone.functor ≫
        nerveMap (qPosetToQPlain.{u} n).monotone.functor =
      nerveMap (qPosetToQPlain.{u} m).monotone.functor ≫
        nerveMap (QPlain.map.{u} φ).monotone.functor := by
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨q⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  cases q <;> rfl

/-- Strict simplicial embedding of the plain fiber `MPlain (lift (const a) (𝟙 B) ≫ T)` into
`MParam T` over the constant object `A.opObjEquiv.symm a`. -/
@[expose] noncomputable def mPlainToMParam (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    MPlain (lift (const a) (𝟙 B) ≫ T) ⟶ MParam T where
  app m := TypeCat.ofHom fun u ↦
    { a := A.op.map (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op (A.opObjEquiv.symm a)
      b := u.b
      c := u.c
      h := nerveMap (qPosetToQPlain.{u} m.unop.len).monotone.functor ≫ u.h
      left_eq := by
        have hcomp : nerveMap (PPoset.toQ.{u} m.unop.len).monotone.functor ≫
            nerveMap (qPosetToQPlain.{u} m.unop.len).monotone.functor =
            nerveMap (PPoset.projB.{u} m.unop.len).monotone.functor ≫
              nerveMap (QPlain.ofLeft.{u} m.unop.len).monotone.functor := by
          rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
          congr 1
        rw [← Category.assoc, hcomp, Category.assoc, u.left_eq, ← Category.assoc,
          ← Category.assoc, ← Category.assoc, comp_lift]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, lift_fst, comp_const]
          have ha_eq : yonedaEquiv.symm (A.opObjEquiv
              (A.op.map (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op (A.opObjEquiv.symm a))) =
              const a := by
            rw [op_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0) =
                SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0 := by
              ext i; exact (Fin.val_eq_zero _).trans (Fin.val_eq_zero _).symm
            change yonedaEquiv.symm (A.map
              (SimplexCategory.rev.map (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0)).op a) = _
            rw [hrev]
            apply yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            rfl
          rw [ha_eq, comp_const, comp_const]
        · rw [lift_snd, lift_snd, Category.comp_id]
          simp [Category.assoc]
      right_eq := by
        have hcomp : nerveMap (QPoset.ofRight.{u} m.unop.len).monotone.functor ≫
            nerveMap (qPosetToQPlain.{u} m.unop.len).monotone.functor =
            nerveMap (QPlain.ofRight.{u} m.unop.len).monotone.functor := by
          rw [← nerveMap_comp_eq]
          congr 1
        rw [← Category.assoc, hcomp, u.right_eq] }
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    apply MParamSimplex.ext
    · change A.op.map (SimplexCategory.const ⦋n.unop.len⦌ ⦋0⦌ 0).op (A.opObjEquiv.symm a) =
        (A.op.map (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op ≫ A.op.map φ)
          (A.opObjEquiv.symm a)
      rw [← A.op.map_comp]
      have huniq : φ.unop ≫ SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0 =
          SimplexCategory.const ⦋n.unop.len⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
      exact congrArg (fun f : n.unop ⟶ ⦋0⦌ ↦ A.op.map f.op (A.opObjEquiv.symm a)) huniq.symm
    · rfl
    · rfl
    · change nerveMap (qPosetToQPlain.{u} n.unop.len).monotone.functor ≫
          nerveMap (QPlain.map.{u} φ.unop).monotone.functor ≫ u.h =
        nerveMap (QPoset.map.{u} φ.unop).monotone.functor ≫
          nerveMap (qPosetToQPlain.{u} m.unop.len).monotone.functor ≫ u.h
      rw [← Category.assoc, ← Category.assoc, qPosetToQPlain_natural]

@[simp]
lemma mPlainToMParam_comp_pParam (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    mPlainToMParam T a ≫ pParam T =
      pPlain (lift (const a) (𝟙 B) ≫ T) ≫ lift (const (A.opObjEquiv.symm a)) (𝟙 C) := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  exact Prod.ext rfl rfl

@[simp]
lemma mPlainToMParam_comp_bParam (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) :
    mPlainToMParam T a ≫ bParam T = bPlain (lift (const a) (𝟙 B) ≫ T) := rfl

lemma pullback_fst_mParamVertexToPullbackSlice (T : A ⊗ B ⟶ C) (w : (MParam T) _⦋0⦌) :
    (Limits.pullback.fst (lift (const (A.opObjEquiv w.a)) (𝟙 B) ≫ T)
      (slice.π (const w.c : Δ[0] ⟶ C))).app (op ⦋0⦌) (mParamVertexToPullbackSlice T w) = w.b := by
  rw [mParamVertexToPullbackSlice]
  change yonedaEquiv (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) = w.b
  rw [Limits.pullback.lift_fst, Equiv.apply_symm_apply]

lemma pullback_snd_mParamVertexToPullbackSlice (T : A ⊗ B ⟶ C) (w : (MParam T) _⦋0⦌) :
    (slice.objEquiv ((Limits.pullback.snd (lift (const (A.opObjEquiv w.a)) (𝟙 B) ≫ T)
      (slice.π (const w.c : Δ[0] ⟶ C))).app (op ⦋0⦌) (mParamVertexToPullbackSlice T w))).1 =
      (coneToJoin 0).hom ≫ nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫ w.h := by
  rw [mParamVertexToPullbackSlice]
  change (slice.objEquiv (yonedaEquiv (Limits.pullback.lift _ _ _ ≫
    Limits.pullback.snd _ _))).1 = _
  rw [Limits.pullback.lift_snd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma pullbackSlice_vertex_eq_eqToHom {F₁ F₂ : B ⟶ C} {c₁ c₂ : C _⦋0⦌}
    (hF : F₁ = F₂) (hc : c₁ = c₂)
    (x₁ : (PullbackSlice F₁ c₁) _⦋0⦌) (x₂ : (PullbackSlice F₂ c₂) _⦋0⦌)
    (hfst : (Limits.pullback.fst F₁ (slice.π (const c₁))).app (op ⦋0⦌) x₁ =
      (Limits.pullback.fst F₂ (slice.π (const c₂))).app (op ⦋0⦌) x₂)
    (hsnd : (slice.objEquiv ((Limits.pullback.snd F₁ (slice.π (const c₁))).app (op ⦋0⦌) x₁)).1 =
      (slice.objEquiv ((Limits.pullback.snd F₂ (slice.π (const c₂))).app (op ⦋0⦌) x₂)).1) :
    x₁ = (eqToHom (show PullbackSlice F₂ c₂ = PullbackSlice F₁ c₁ by rw [hF, hc])).app (op ⦋0⦌)
      x₂ := by
  subst hF hc
  rw [eqToHom_refl]
  change x₁ = x₂
  apply yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hfst
  · apply yonedaEquiv.injective; apply slice.objEquiv.injective; apply Subtype.ext
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hsnd

private lemma mPlainToMParam_app_zero_a (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌) :
    A.opObjEquiv ((mPlainToMParam T a).app (op ⦋0⦌) v).a = a := by
  change A.opObjEquiv (A.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (A.opObjEquiv.symm a)) = a
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
    op_id, A.op.map_id]
  exact Equiv.apply_symm_apply _ _

private lemma mPlainToMParam_app_zero_b (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌) :
    ((mPlainToMParam T a).app (op ⦋0⦌) v).b = v.b := rfl

private lemma mPlainToMParam_app_zero_c (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌) :
    ((mPlainToMParam T a).app (op ⦋0⦌) v).c = v.c := rfl

private lemma mPlainToMParam_app_zero_h (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌) :
    ((mPlainToMParam T a).app (op ⦋0⦌) v).h =
      nerveMap (qPosetToQPlain.{u} 0).monotone.functor ≫ v.h := rfl

lemma mParamVertexToPullbackSlice_mPlainToMParam (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌) :
    mParamVertexToPullbackSlice T ((mPlainToMParam T a).app (op ⦋0⦌) v) =
      (eqToHom (show PullbackSlice (lift (const a) (𝟙 B) ≫ T) v.c =
          PullbackSlice (lift (const (A.opObjEquiv
            ((mPlainToMParam T a).app (op ⦋0⦌) v).a)) (𝟙 B) ≫ T)
            ((mPlainToMParam T a).app (op ⦋0⦌) v).c from by
        rw [mPlainToMParam_app_zero_a T a v, mPlainToMParam_app_zero_c T a v])).app (op ⦋0⦌)
        (mPlainVertexToPullbackSlice (lift (const a) (𝟙 B) ≫ T) v) := by
  have ha := mPlainToMParam_app_zero_a T a v
  have hc := mPlainToMParam_app_zero_c T a v
  have hF : lift (const (A.opObjEquiv ((mPlainToMParam T a).app (op ⦋0⦌) v).a)) (𝟙 B) ≫ T =
      lift (const a) (𝟙 B) ≫ T := by
    rw [ha]
  have hcomp : nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫
      nerveMap (qPosetToQPlain.{u} 0).monotone.functor =
      nerveMap (QPlain.coneHom.{u} 0).monotone.functor := by
    rw [← nerveMap_comp_eq]
    congr 1
    refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases x <;> rfl
  refine pullbackSlice_vertex_eq_eqToHom hF hc
    (mParamVertexToPullbackSlice T ((mPlainToMParam T a).app (op ⦋0⦌) v))
    (mPlainVertexToPullbackSlice (lift (const a) (𝟙 B) ≫ T) v) ?_ ?_
  · rw [pullback_fst_mParamVertexToPullbackSlice, pullback_fst_mPlainVertexToPullbackSlice]
    exact mPlainToMParam_app_zero_b T a v
  · rw [pullback_snd_mParamVertexToPullbackSlice, pullback_snd_mPlainVertexToPullbackSlice,
      mPlainToMParam_app_zero_h,
      ← Category.assoc (nerveMap (QPoset.coneHom.{u} 0).monotone.functor), hcomp]

lemma isTerminalMParamVertex_mPlainToMParam (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (v : (MPlain (lift (const a) (𝟙 B) ≫ T)) _⦋0⦌)
    (hv : IsTerminalMPlainVertex (lift (const a) (𝟙 B) ≫ T) v) :
    IsTerminalMParamVertex T ((mPlainToMParam T a).app (op ⦋0⦌) v) := by
  unfold IsTerminalMParamVertex
  have h := mParamVertexToPullbackSlice_mPlainToMParam T a v
  have hXY : PullbackSlice (lift (const a) (𝟙 B) ≫ T) v.c =
      PullbackSlice (lift (const (A.opObjEquiv
        ((mPlainToMParam T a).app (op ⦋0⦌) v).a)) (𝟙 B) ≫ T)
        ((mPlainToMParam T a).app (op ⦋0⦌) v).c := by
    rw [mPlainToMParam_app_zero_a T a v, mPlainToMParam_app_zero_c T a v]
  have hgen : ∀ (X Y : SSet.{u}) (hXY : Y = X) (y : Y _⦋0⦌) (x : X _⦋0⦌),
      x = (eqToHom hXY).app (op ⦋0⦌) y → Y.IsTerminalVertex y → X.IsTerminalVertex x := by
    rintro _ Y rfl y x rfl hy; exact hy
  exact hgen _ _ hXY (mPlainVertexToPullbackSlice _ v) _ h hv

/-! ### 4. Counit edge and homotopy-category square for a `1`-simplex of `MParam T` -/

/-- The `1`-simplex in `nerve (QPoset n)` corresponding to `p ≤ q`. -/
@[expose] def nerveQPosetEdge {n : ℕ} (p q : QPoset.{u} n) (hpq : p ≤ q) :
    (nerve (QPoset.{u} n)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE hpq)

private def nerveQPosetTri {n : ℕ} (p q r : QPoset.{u} n) (hpq : p ≤ q) (hqr : q ≤ r) :
    (nerve (QPoset.{u} n)) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE hpq) (homOfLE hqr)

private def nerveQPosetEdgeOf {n : ℕ} (p q : QPoset.{u} n) (hpq : p ≤ q) :
    (nerve (QPoset.{u} n)).Edge (ComposableArrows.mk₀ p) (ComposableArrows.mk₀ q) :=
  Edge.mk (nerveQPosetEdge p q hpq)
    (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))
    (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private def nerveQPosetCompStruct {n : ℕ} (p q r : QPoset.{u} n) (hpq : p ≤ q) (hqr : q ≤ r) :
    Edge.CompStruct (nerveQPosetEdgeOf p q hpq) (nerveQPosetEdgeOf q r hqr)
      (nerveQPosetEdgeOf p r (hpq.trans hqr)) := by
  refine Edge.CompStruct.mk (nerveQPosetTri p q r hpq hqr) ?_ ?_ ?_
  · exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  · exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  · exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The counit edge `T(opObjEquiv v.a, v.b) ⟶ v.c` extracted from a vertex `v : (MParam T) _⦋0⦌`. -/
@[expose] noncomputable def counitEdgeOfMParamVertex (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) :
    C.Edge (T.app (op ⦋0⦌) (A.opObjEquiv v.a, v.b)) v.c :=
  Edge.mk
    (v.h.app (op ⦋1⦌)
      (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
        (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0))))
    (by
      have h1 : (nerve (QPoset.{u} 0)).δ 1
          (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
            (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0))) =
          (nerveMap (PPoset.toQ.{u} 0).monotone.functor).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (ULift.up ⟨0, 0, le_rfl⟩)) :=
        ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      have hnat := ConcreteCategory.congr_hom (v.h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
          (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0)))
      change C.map (SimplexCategory.δ (1 : Fin 2)).op (v.h.app (op ⦋1⦌) _) = _
      refine hnat.symm.trans ?_
      change v.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 0)).δ 1 _) = _
      rw [h1]
      have hL := ConcreteCategory.congr_hom (NatTrans.congr_app v.left_eq (op ⦋0⦌))
        (ComposableArrows.mk₀ (ULift.up ⟨0, 0, le_rfl⟩))
      refine hL.trans ?_
      change T.app (op ⦋0⦌) (_, _) = T.app (op ⦋0⦌) (A.opObjEquiv v.a, v.b)
      congr 1; refine Prod.ext ?_ ?_
      · have h0 : ((stdSimplex.isoNerve 0).inv.app (op ⦋0⦌)
            ((nerveMap (PPoset.projA.{u} 0).monotone.functor).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (ULift.up ⟨0, 0, le_rfl⟩)))) =
            yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg ((yonedaEquiv.symm (A.opObjEquiv v.a)).app (op ⦋0⦌)) h0).trans
          (yonedaEquiv.apply_symm_apply (A.opObjEquiv v.a))
      · have h0 : ((stdSimplex.isoNerve 0).inv.app (op ⦋0⦌)
            ((nerveMap (PPoset.projB.{u} 0).monotone.functor).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (ULift.up ⟨0, 0, le_rfl⟩)))) =
            yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg ((yonedaEquiv.symm v.b).app (op ⦋0⦌)) h0).trans
          (yonedaEquiv.apply_symm_apply v.b))
    (by
      have h0 : (nerve (QPoset.{u} 0)).δ 0
          (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
            (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0))) =
          (nerveMap (QPoset.ofRight.{u} 0).monotone.functor).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (ULift.up 0)) :=
        ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      have hnat := ConcreteCategory.congr_hom (v.h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
          (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0)))
      change C.map (SimplexCategory.δ (0 : Fin 2)).op (v.h.app (op ⦋1⦌) _) = v.c
      refine hnat.symm.trans ?_
      change v.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 0)).δ 0 _) = v.c
      rw [h0]
      have hR := ConcreteCategory.congr_hom (NatTrans.congr_app v.right_eq (op ⦋0⦌))
        (ComposableArrows.mk₀ (ULift.up 0))
      refine hR.trans ?_
      have hi : (stdSimplex.isoNerve 0).inv.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up 0)) =
          yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg ((yonedaEquiv.symm v.c).app (op ⦋0⦌)) hi).trans
        (yonedaEquiv.apply_symm_apply v.c))

lemma counitEdgeOfMParamVertex_mPlainToMParam_edge (T : A ⊗ B ⟶ C) (a : A _⦋0⦌)
    (t : C ⟶ MPlain (lift (const a) (𝟙 B) ≫ T))
    (ht_p : t ≫ pPlain (lift (const a) (𝟙 B) ≫ T) = 𝟙 C) (c : C _⦋0⦌) :
    (counitEdgeOfMParamVertex T
      ((mPlainToMParam T a).app (op ⦋0⦌) (t.app (op ⦋0⦌) c))).edge =
    (counitEdgeOfSection t ht_p c).edge := by
  rw [counitEdgeOfSection_edge]
  change (t.app (op ⦋0⦌) c).h.app (op ⦋1⦌)
      ((nerveMap (qPosetToQPlain.{u} 0).monotone.functor).app (op ⦋1⦌)
        (nerveQPosetEdge (ULift.up (.inl 0 0 le_rfl)) (ULift.up (.inr 0))
          (ULift.up_le.2 (le_rfl : (0 : Fin 1) ≤ 0)))) =
    (t.app (op ⦋1⦌) (C.σ 0 c)).h.app (op ⦋1⦌)
      ((prodStdSimplex.isoNerve 1 1).hom.app (op ⦋1⦌)
        (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
  have hnat : t.app (op ⦋1⦌) (C.σ 0 c) =
      (MPlain (lift (const a) (𝟙 B) ≫ T)).σ 0 (t.app (op ⦋0⦌) c) :=
    ConcreteCategory.congr_hom (t.naturality (SimplexCategory.σ (0 : Fin 1)).op) c
  rw [hnat]
  change (t.app (op ⦋0⦌) c).h.app (op ⦋1⦌) _ =
    (t.app (op ⦋0⦌) c).h.app (op ⦋1⦌)
      ((nerveMap (QPlain.map.{u} (SimplexCategory.σ (0 : Fin 1))).monotone.functor).app (op ⦋1⦌) _)
  congr 1
  refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

/-- **Homotopy-category square for a `1`-simplex of `MParam T`**: for any `s : (MParam T) _⦋1⦌`
between `v₀ = δ 1 s` and `v₁ = δ 0 s`, the two paths from `T(a₁', b₀)` to `c₁` built from
`u = opObjEquiv s.a : a₁' → a₀'`, `s.b : b₀ → b₁`, `s.c : c₀ → c₁`, and the two counit edges
`ε₀, ε₁` agree in `C.HomotopyCategory`. -/
theorem MParam.homotopyCategory_square_eq (T : A ⊗ B ⟶ C) (s : (MParam T) _⦋1⦌) :
    let v₀ : (MParam T) _⦋0⦌ := (MParam T).δ 1 s
    let v₁ : (MParam T) _⦋0⦌ := (MParam T).δ 0 s
    let a₀' : A _⦋0⦌ := A.opObjEquiv v₀.a
    let a₁' : A _⦋0⦌ := A.opObjEquiv v₁.a
    let eb : (A ⊗ B).Edge (a₁', v₀.b) (a₁', v₁.b) :=
      Edge.mk (A.σ 0 a₁', s.b)
        (Prod.ext (Edge.id a₁').src_eq rfl)
        (Prod.ext (Edge.id a₁').tgt_eq rfl)
    let ea : (A ⊗ B).Edge (a₁', v₀.b) (a₀', v₀.b) :=
      Edge.mk (A.opObjEquiv s.a, B.σ 0 v₀.b)
        (Prod.ext (by
          change A.map (SimplexCategory.δ 1).op (A.opObjEquiv s.a) =
            A.opObjEquiv (A.op.map (SimplexCategory.δ 0).op s.a)
          rw [op_map, Equiv.apply_symm_apply]
          have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
              SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
          exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (A.opObjEquiv s.a)) hrev.symm)
          (Edge.id v₀.b).src_eq)
        (Prod.ext (by
          change A.map (SimplexCategory.δ 0).op (A.opObjEquiv s.a) =
            A.opObjEquiv (A.op.map (SimplexCategory.δ 1).op s.a)
          rw [op_map, Equiv.apply_symm_apply]
          have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
              SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
          exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (A.opObjEquiv s.a)) hrev.symm)
          (Edge.id v₀.b).tgt_eq)
    let ec : C.Edge v₀.c v₁.c := Edge.mk s.c rfl rfl
    HomotopyCategory.homMk (eb.map T) ≫
        HomotopyCategory.homMk (counitEdgeOfMParamVertex T v₁) =
      HomotopyCategory.homMk (ea.map T) ≫
        HomotopyCategory.homMk (counitEdgeOfMParamVertex T v₀) ≫
          HomotopyCategory.homMk ec := by
  intro v₀ v₁ a₀' a₁' eb ea ec
  let p10 : QPoset.{u} 1 := ULift.up (.inl 1 0 (Fin.zero_le _))
  let p11 : QPoset.{u} 1 := ULift.up (.inl 1 1 le_rfl)
  let p00 : QPoset.{u} 1 := ULift.up (.inl 0 0 le_rfl)
  let r0 : QPoset.{u} 1 := ULift.up (.inr 0)
  let r1 : QPoset.{u} 1 := ULift.up (.inr 1)
  have h10_11 : p10 ≤ p11 := ULift.up_le.2 ⟨le_rfl, Fin.zero_le _⟩
  have h11_r1 : p11 ≤ r1 := ULift.up_le.2 (le_rfl : (1 : Fin 2) ≤ 1)
  have h10_00 : p10 ≤ p00 := ULift.up_le.2 ⟨Fin.zero_le _, le_rfl⟩
  have h00_r0 : p00 ≤ r0 := ULift.up_le.2 (le_rfl : (0 : Fin 2) ≤ 0)
  have h10_r0 : p10 ≤ r0 := ULift.up_le.2 (le_rfl : (0 : Fin 2) ≤ 0)
  have hr0_r1 : r0 ≤ r1 := ULift.up_le.2 (Fin.zero_le _)
  let c1 := (nerveQPosetCompStruct p10 p11 r1 h10_11 h11_r1).map s.h
  let c2 := (nerveQPosetCompStruct p10 p00 r0 h10_00 h00_r0).map s.h
  let c3 := (nerveQPosetCompStruct p10 r0 r1 h10_r0 hr0_r1).map s.h
  have he_b_edge : s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 p11 h10_11) =
      (eb.map T).edge := by
    let pEdgeB : (nerve (PPoset.{u} 1)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE
      (x := (ULift.up ⟨1, 0, Fin.zero_le _⟩ : PPoset.{u} 1))
      (y := (ULift.up ⟨1, 1, le_rfl⟩ : PPoset.{u} 1))
      (ULift.up_le.2 ⟨le_rfl, Fin.zero_le _⟩))
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app s.left_eq (op ⦋1⦌)) pEdgeB
    have hsrc : nerveQPosetEdge p10 p11 h10_11 =
        (nerveMap (PPoset.toQ.{u} 1).monotone.functor).app (op ⦋1⦌) pEdgeB :=
      ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [hsrc]
    refine hL.trans (congrArg (T.app (op ⦋1⦌)) (Prod.ext ?_ ?_))
    · have ha_map : ((nerveMap (PPoset.projA.{u} 1).monotone.functor ≫
            (stdSimplex.isoNerve 1).inv).app (op ⦋1⦌) pEdgeB) =
          yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) :=
        stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
      refine (congrArg ((yonedaEquiv.symm (A.opObjEquiv s.a)).app (op ⦋1⦌)) ha_map).trans ?_
      have hq : (yonedaEquiv.symm (A.opObjEquiv s.a)).app (op ⦋1⦌)
          (yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))) =
          yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫
            yonedaEquiv.symm (A.opObjEquiv s.a)) := by
        rw [yonedaEquiv_comp]
      rw [hq, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      have hfac : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [hfac, op_comp, A.map_comp]
      change A.σ 0 (A.δ 1 (A.opObjEquiv s.a)) = A.σ 0 a₁'
      congr 1
      change A.map (SimplexCategory.δ (1 : Fin 2)).op (A.opObjEquiv s.a) =
        A.opObjEquiv (A.op.map (SimplexCategory.δ (0 : Fin 2)).op s.a)
      rw [op_map, Equiv.apply_symm_apply]
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (A.opObjEquiv s.a)) hrev.symm
    · have hb_map : ((nerveMap (PPoset.projB.{u} 1).monotone.functor ≫
            (stdSimplex.isoNerve 1).inv).app (op ⦋1⦌) pEdgeB) =
          yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
        stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
      exact (congrArg ((yonedaEquiv.symm s.b).app (op ⦋1⦌)) hb_map).trans
        (yonedaEquiv.apply_symm_apply s.b)
  have he_a_edge : s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 p00 h10_00) =
      (ea.map T).edge := by
    let pEdgeA : (nerve (PPoset.{u} 1)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE
      (x := (ULift.up ⟨1, 0, Fin.zero_le _⟩ : PPoset.{u} 1))
      (y := (ULift.up ⟨0, 0, le_rfl⟩ : PPoset.{u} 1))
      (ULift.up_le.2 ⟨Fin.zero_le _, le_rfl⟩))
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app s.left_eq (op ⦋1⦌)) pEdgeA
    have hsrc : nerveQPosetEdge p10 p00 h10_00 =
        (nerveMap (PPoset.toQ.{u} 1).monotone.functor).app (op ⦋1⦌) pEdgeA :=
      ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [hsrc]
    refine hL.trans (congrArg (T.app (op ⦋1⦌)) (Prod.ext ?_ ?_))
    · have ha_map : ((nerveMap (PPoset.projA.{u} 1).monotone.functor ≫
            (stdSimplex.isoNerve 1).inv).app (op ⦋1⦌) pEdgeA) =
          yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
        stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
      exact (congrArg ((yonedaEquiv.symm (A.opObjEquiv s.a)).app (op ⦋1⦌)) ha_map).trans
        (yonedaEquiv.apply_symm_apply (A.opObjEquiv s.a))
    · have hb_map : ((nerveMap (PPoset.projB.{u} 1).monotone.functor ≫
            (stdSimplex.isoNerve 1).inv).app (op ⦋1⦌) pEdgeA) =
          yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) :=
        stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
      refine (congrArg ((yonedaEquiv.symm s.b).app (op ⦋1⦌)) hb_map).trans ?_
      have hq : (yonedaEquiv.symm s.b).app (op ⦋1⦌)
          (yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))) =
          yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫
            yonedaEquiv.symm s.b) := by
        rw [yonedaEquiv_comp]
      rw [hq, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      have hfac : SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [hfac, op_comp, B.map_comp]; rfl
  have hε1_edge : s.h.app (op ⦋1⦌) (nerveQPosetEdge p11 r1 h11_r1) =
      (counitEdgeOfMParamVertex T v₁).edge := by
    change s.h.app (op ⦋1⦌) _ = s.h.app (op ⦋1⦌)
      ((nerveMap (QPoset.map.{u} (SimplexCategory.δ (0 : Fin 2))).monotone.functor).app (op ⦋1⦌) _)
    congr 1
    exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hε0_edge : s.h.app (op ⦋1⦌) (nerveQPosetEdge p00 r0 h00_r0) =
      (counitEdgeOfMParamVertex T v₀).edge := by
    change s.h.app (op ⦋1⦌) _ = s.h.app (op ⦋1⦌)
      ((nerveMap (QPoset.map.{u} (SimplexCategory.δ (1 : Fin 2))).monotone.functor).app (op ⦋1⦌) _)
    congr 1
    exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hrc_edge : s.h.app (op ⦋1⦌) (nerveQPosetEdge r0 r1 hr0_r1) = ec.edge := by
    let rEdge : (nerve (ULift.{u} (Fin 2))) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE
      (x := ULift.up (0 : Fin 2)) (y := ULift.up (1 : Fin 2)) (ULift.up_le.2 (Fin.zero_le _)))
    have hsrc : nerveQPosetEdge r0 r1 hr0_r1 =
        (nerveMap (QPoset.ofRight.{u} 1).monotone.functor).app (op ⦋1⦌) rEdge :=
      ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [hsrc]
    have hR := ConcreteCategory.congr_hom (NatTrans.congr_app s.right_eq (op ⦋1⦌)) rEdge
    refine hR.trans ?_
    have hi : (stdSimplex.isoNerve 1).inv.app (op ⦋1⦌) rEdge =
        yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
      stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    exact (congrArg ((yonedaEquiv.symm s.c).app (op ⦋1⦌)) hi).trans
      (yonedaEquiv.apply_symm_apply s.c)
  have h10_r1_src : C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))) =
      T.app (op ⦋0⦌) (a₁', v₀.b) := by
    have h1 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))
    have h2 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (nerveQPosetEdge p10 p00 h10_00)
    calc C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1)))
        = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 1
            (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))) := h1.symm
      _ = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 1
            (nerveQPosetEdge p10 p00 h10_00)) :=
          congrArg (s.h.app (op ⦋0⦌))
            (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      _ = C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 p00 h10_00)) := h2
      _ = C.δ 1 (ea.map T).edge := congrArg (C.δ 1) he_a_edge
      _ = T.app (op ⦋0⦌) (a₁', v₀.b) := (ea.map T).src_eq
  have h10_r1_tgt : C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))) =
      v₁.c := by
    have h1 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))
    have h2 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (nerveQPosetEdge r0 r1 hr0_r1)
    calc C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1)))
        = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 0
            (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))) := h1.symm
      _ = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 0
            (nerveQPosetEdge r0 r1 hr0_r1)) :=
          congrArg (s.h.app (op ⦋0⦌))
            (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      _ = C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge r0 r1 hr0_r1)) := h2
      _ = C.δ 0 ec.edge := congrArg (C.δ 0) hrc_edge
      _ = v₁.c := ec.tgt_eq
  have h10_r0_src : C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r0 h10_r0)) =
      T.app (op ⦋0⦌) (a₁', v₀.b) := by
    have h1 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (nerveQPosetEdge p10 r0 h10_r0)
    have h2 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (nerveQPosetEdge p10 p00 h10_00)
    calc C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r0 h10_r0))
        = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 1
            (nerveQPosetEdge p10 r0 h10_r0)) := h1.symm
      _ = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 1
            (nerveQPosetEdge p10 p00 h10_00)) :=
          congrArg (s.h.app (op ⦋0⦌))
            (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      _ = C.δ 1 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 p00 h10_00)) := h2
      _ = C.δ 1 (ea.map T).edge := congrArg (C.δ 1) he_a_edge
      _ = T.app (op ⦋0⦌) (a₁', v₀.b) := (ea.map T).src_eq
  have h10_r0_tgt : C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r0 h10_r0)) = v₀.c := by
    have h1 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (nerveQPosetEdge p10 r0 h10_r0)
    have h2 := ConcreteCategory.congr_hom (s.h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (nerveQPosetEdge p00 r0 h00_r0)
    calc C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r0 h10_r0))
        = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 0
            (nerveQPosetEdge p10 r0 h10_r0)) := h1.symm
      _ = s.h.app (op ⦋0⦌) ((nerve (QPoset.{u} 1)).δ 0
            (nerveQPosetEdge p00 r0 h00_r0)) :=
          congrArg (s.h.app (op ⦋0⦌))
            (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      _ = C.δ 0 (s.h.app (op ⦋1⦌) (nerveQPosetEdge p00 r0 h00_r0)) := h2
      _ = C.δ 0 (counitEdgeOfMParamVertex T v₀).edge := congrArg (C.δ 0) hε0_edge
      _ = v₀.c := (counitEdgeOfMParamVertex T v₀).tgt_eq
  let e10_r1 : C.Edge (T.app (op ⦋0⦌) (a₁', v₀.b)) v₁.c :=
    Edge.mk (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r1 (h10_11.trans h11_r1))) h10_r1_src h10_r1_tgt
  let e10_r0 : C.Edge (T.app (op ⦋0⦌) (a₁', v₀.b)) v₀.c :=
    Edge.mk (s.h.app (op ⦋1⦌) (nerveQPosetEdge p10 r0 h10_r0)) h10_r0_src h10_r0_tgt
  have hC1 : Edge.CompStruct (eb.map T) (counitEdgeOfMParamVertex T v₁) e10_r1 :=
    c1.ofEq he_b_edge hε1_edge rfl
  have hC2 : Edge.CompStruct (ea.map T) (counitEdgeOfMParamVertex T v₀) e10_r0 :=
    c2.ofEq he_a_edge hε0_edge rfl
  have hC3 : Edge.CompStruct e10_r0 ec e10_r1 :=
    c3.ofEq rfl hrc_edge rfl
  rw [HomotopyCategory.homMk_comp_homMk hC1, ← Category.assoc,
    HomotopyCategory.homMk_comp_homMk hC2, HomotopyCategory.homMk_comp_homMk hC3]

end MParamDef

end SSet
