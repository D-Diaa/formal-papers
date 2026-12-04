module

public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import PaperLib.CategoryTheory.SemiAbelian.HuqCommutator

import Mathlib.GroupTheory.Perm.Fin

/-!
# Distributivity of the Huq Commutator over Binary Joins

This module proves that in a semi-abelian category where change-of-base along `0 : B ⟶ 0` in the
fibration of points preserves binary coproducts—and in particular in every semi-abelian
algebraically coherent category—Huq cooperation is closed under binary coproduct descents and
binary subobject joins, and the Huq commutator (together with its iterated series `iterHuqComm`)
distributes over binary joins of subobjects.

## Main declarations
- `CategoryTheory.PtCat.prodPointFunctor`,
  `CategoryTheory.PtCat.isColimitBinaryCofanProdOfPreserves`: functor `A ↦ PtCat.prodPoint A B`
  and binary coproduct cocone of trivial product points when `PtCat.pullback (0 : B ⟶ 0)`
  preserves binary coproducts.
- `CategoryTheory.HuqCooperate.coprod_desc_of_preserves`,
  `CategoryTheory.HuqCooperate.coprod_desc`,
  `CategoryTheory.HuqCooperate.coprod_desc_right_of_preserves`,
  `CategoryTheory.HuqCooperate.coprod_desc_right`: Huq cooperation of `coprod.desc f f'` with `g`.
- `CategoryTheory.HuqCooperate.sup_of_preserves`, `CategoryTheory.HuqCooperate.sup`,
  `CategoryTheory.HuqCooperate.sup_right_of_preserves`, `CategoryTheory.HuqCooperate.sup_right`:
  Huq cooperation of `(X ⊔ Y).arrow` with `g`.
- `CategoryTheory.NormalSubobject.toSubobject_sup`: compatibility of `NormalSubobject.toSubobject`
  with binary joins in a semi-abelian category.
- `CategoryTheory.huqComm_sup_left_of_preserves`, `CategoryTheory.huqComm_sup_left`,
  `CategoryTheory.huqComm_sup_right_of_preserves`, `CategoryTheory.huqComm_sup_right`,
  `CategoryTheory.huqComm_sup_left_toSubobject_of_preserves`,
  `CategoryTheory.huqComm_sup_left_toSubobject`,
  `CategoryTheory.huqComm_sup_right_toSubobject_of_preserves`,
  `CategoryTheory.huqComm_sup_right_toSubobject`,
  `CategoryTheory.iterHuqComm_sup_of_preserves`, `CategoryTheory.iterHuqComm_sup`: distributivity
  of `huqComm` and `iterHuqComm` over binary joins.
- `CategoryTheory.exists_nontrivial_huqComm_sup_ne_bot`,
  `CategoryTheory.exists_nontrivial_huqCooperate_not_sup`,
  `CategoryTheory.exists_nontrivial_huqComm_inf_lt`: non-abelian `[Nontrivial]` witnesses on
  `Equiv.Perm (Fin 3)` exhibiting non-degenerate join distributivity, hypothesis sharpness of
  `HuqCooperate.sup`, and failure of dual meet distributivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section CoprodCooperation
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteLimits C]

/-- The functor `C ⥤ PtCat B` sending `A` to the trivial product point `PtCat.prodPoint A B` and
`f : A ⟶ A'` to `PtCat.prodPointMap B f`. -/
@[simps]
noncomputable def PtCat.prodPointFunctor (B : C) : C ⥤ PtCat B where
  obj A := PtCat.prodPoint A B
  map f := PtCat.prodPointMap B f
  map_id A := PtCat.hom_ext (Limits.prod.hom_ext
    (by change Limits.prod.map (𝟙 A) (𝟙 B) ≫ Limits.prod.fst =
          𝟙 (Limits.prod A B) ≫ Limits.prod.fst
        rw [Limits.prod.map_fst, id_comp, comp_id])
    (by change Limits.prod.map (𝟙 A) (𝟙 B) ≫ Limits.prod.snd =
          𝟙 (Limits.prod A B) ≫ Limits.prod.snd
        rw [Limits.prod.map_snd, id_comp, comp_id]))
  map_comp f g := PtCat.hom_ext (Limits.prod.hom_ext
    (by change Limits.prod.map (f ≫ g) (𝟙 B) ≫ Limits.prod.fst =
          (Limits.prod.map f (𝟙 B) ≫ Limits.prod.map g (𝟙 B)) ≫ Limits.prod.fst
        rw [Limits.prod.map_fst, assoc, Limits.prod.map_fst, Limits.prod.map_fst_assoc])
    (by change Limits.prod.map (f ≫ g) (𝟙 B) ≫ Limits.prod.snd =
          (Limits.prod.map f (𝟙 B) ≫ Limits.prod.map g (𝟙 B)) ≫ Limits.prod.snd
        rw [Limits.prod.map_snd, assoc, Limits.prod.map_snd, Limits.prod.map_snd_assoc, id_comp]))

private lemma HuqCooperate.coprod_desc_of_isColimit {A A' B Z : C} [HasBinaryCoproduct A A']
    (hc : IsColimit (BinaryCofan.mk
      (PtCat.prodPointMap B (coprod.inl : A ⟶ A ⨿ A'))
      (PtCat.prodPointMap B (coprod.inr : A' ⟶ A ⨿ A'))))
    {f : A ⟶ Z} {f' : A' ⟶ Z} {g : B ⟶ Z}
    (hf : HuqCooperate f g) (hf' : HuqCooperate f' g) :
    HuqCooperate (coprod.desc f f') g := by
  rw [huqCooperate_iff] at hf hf' ⊢
  obtain ⟨φ, hφ₁, hφ₂⟩ := hf
  obtain ⟨φ', hφ'₁, hφ'₂⟩ := hf'
  let Q : PtCat B := ⟨Z ⨯ B, Limits.prod.snd, Limits.prod.lift g (𝟙 B), Limits.prod.lift_snd _ _⟩
  let u₁ : PtCat.prodPoint A B ⟶ Q :=
    { hom := Limits.prod.lift φ Limits.prod.snd
      w_p := Limits.prod.lift_snd _ _
      w_s := Limits.prod.hom_ext
        (by change (Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.lift φ Limits.prod.snd) ≫
              Limits.prod.fst = Limits.prod.lift g (𝟙 B) ≫ Limits.prod.fst
            rw [assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, hφ₂])
        (by change (Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.lift φ Limits.prod.snd) ≫
              Limits.prod.snd = Limits.prod.lift g (𝟙 B) ≫ Limits.prod.snd
            rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, Limits.prod.lift_snd]) }
  let u₂ : PtCat.prodPoint A' B ⟶ Q :=
    { hom := Limits.prod.lift φ' Limits.prod.snd
      w_p := Limits.prod.lift_snd _ _
      w_s := Limits.prod.hom_ext
        (by change (Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.lift φ' Limits.prod.snd) ≫
              Limits.prod.fst = Limits.prod.lift g (𝟙 B) ≫ Limits.prod.fst
            rw [assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, hφ'₂])
        (by change (Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.lift φ' Limits.prod.snd) ≫
              Limits.prod.snd = Limits.prod.lift g (𝟙 B) ≫ Limits.prod.snd
            rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, Limits.prod.lift_snd]) }
  let θ : PtCat.prodPoint (A ⨿ A') B ⟶ Q := hc.desc (BinaryCofan.mk u₁ u₂)
  let θHom : (A ⨿ A') ⨯ B ⟶ Z ⨯ B := θ.hom
  have hθ₁ : Limits.prod.map (coprod.inl : A ⟶ A ⨿ A') (𝟙 B) ≫ θHom =
      Limits.prod.lift φ Limits.prod.snd :=
    congrArg PtCat.Hom.hom (hc.fac (BinaryCofan.mk u₁ u₂) ⟨WalkingPair.left⟩)
  have hθ₂ : Limits.prod.map (coprod.inr : A' ⟶ A ⨿ A') (𝟙 B) ≫ θHom =
      Limits.prod.lift φ' Limits.prod.snd :=
    congrArg PtCat.Hom.hom (hc.fac (BinaryCofan.mk u₁ u₂) ⟨WalkingPair.right⟩)
  refine ⟨θHom ≫ Limits.prod.fst, coprod.hom_ext ?_ ?_, ?_⟩
  · have hinl : (coprod.inl : A ⟶ A ⨿ A') ≫ Limits.prod.lift (𝟙 (A ⨿ A')) 0 =
        Limits.prod.lift (𝟙 A) 0 ≫ Limits.prod.map coprod.inl (𝟙 B) :=
      Limits.prod.hom_ext (by simp) (by simp)
    rw [← assoc, hinl, assoc, ← assoc _ θHom, hθ₁, Limits.prod.lift_fst, hφ₁, coprod.inl_desc]
  · have hinr : (coprod.inr : A' ⟶ A ⨿ A') ≫ Limits.prod.lift (𝟙 (A ⨿ A')) 0 =
        Limits.prod.lift (𝟙 A') 0 ≫ Limits.prod.map coprod.inr (𝟙 B) :=
      Limits.prod.hom_ext (by simp) (by simp)
    rw [← assoc, hinr, assoc, ← assoc _ θHom, hθ₂, Limits.prod.lift_fst, hφ'₁, coprod.inr_desc]
  · change (PtCat.prodPoint (A ⨿ A') B).s ≫ θ.hom ≫ Limits.prod.fst = g
    rw [← assoc, θ.w_s]
    exact Limits.prod.lift_fst g (𝟙 B)

section PullbackZeroCoprod
variable [HasZeroObject C]

/-- When `PtCat.pullback (0 : B ⟶ (0 : C))` preserves binary coproducts,
`PtCat.prodPoint (A ⨿ A') B` is a binary coproduct of `PtCat.prodPoint A B` and
`PtCat.prodPoint A' B` in `PtCat B`. -/
noncomputable def PtCat.isColimitBinaryCofanProdOfPreserves (A A' B : C)
    [HasBinaryCoproduct A A']
    [PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C)))] :
    IsColimit (BinaryCofan.mk
      (PtCat.prodPointMap B (coprod.inl : A ⟶ A ⨿ A'))
      (PtCat.prodPointMap B (coprod.inr : A' ⟶ A ⨿ A'))) := by
  let zB : B ⟶ (0 : C) := 0
  let isoObj (X : C) :
      (PtCat.pullback zB).obj (PtCat.zeroInverse.obj X) ≅ PtCat.prodPoint X B :=
    let e0 : Limits.pullback (0 : X ⟶ (0 : C)) zB ≅ Limits.prod X B :=
      { hom := Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
          (pullback.snd (0 : X ⟶ (0 : C)) zB)
        inv := pullback.lift (Limits.prod.fst : Limits.prod X B ⟶ X)
          (Limits.prod.snd : Limits.prod X B ⟶ B) ((isZero_zero C).eq_of_tgt _ _)
        hom_inv_id := pullback.hom_ext
          (by rw [id_comp, assoc, pullback.lift_fst, Limits.prod.lift_fst])
          (by rw [id_comp, assoc, pullback.lift_snd, Limits.prod.lift_snd])
        inv_hom_id := Limits.prod.hom_ext
          (by rw [id_comp, assoc, Limits.prod.lift_fst, pullback.lift_fst])
          (by rw [id_comp, assoc, Limits.prod.lift_snd, pullback.lift_snd]) }
    PtCat.isoMk e0
      (by change Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
            (pullback.snd (0 : X ⟶ (0 : C)) zB) ≫ Limits.prod.snd =
            pullback.snd (0 : X ⟶ (0 : C)) zB
          exact Limits.prod.lift_snd _ _)
      (Limits.prod.hom_ext
        (by have hfst : pullback.lift (zB ≫ (0 : (0 : C) ⟶ X)) (𝟙 B)
                ((isZero_zero C).eq_of_tgt _ _) ≫
                pullback.fst (0 : X ⟶ (0 : C)) zB = 0 := by
              rw [pullback.lift_fst, comp_zero]
            change (pullback.lift (zB ≫ (0 : (0 : C) ⟶ X)) (𝟙 B)
              ((isZero_zero C).eq_of_tgt _ _) ≫
              Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
                (pullback.snd (0 : X ⟶ (0 : C)) zB)) ≫ Limits.prod.fst =
              Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.fst
            rw [assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, hfst])
        (by have hsnd : pullback.lift (zB ≫ (0 : (0 : C) ⟶ X)) (𝟙 B)
                ((isZero_zero C).eq_of_tgt _ _) ≫
                pullback.snd (0 : X ⟶ (0 : C)) zB = 𝟙 B := pullback.lift_snd _ _ _
            change (pullback.lift (zB ≫ (0 : (0 : C) ⟶ X)) (𝟙 B)
              ((isZero_zero C).eq_of_tgt _ _) ≫
              Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
                (pullback.snd (0 : X ⟶ (0 : C)) zB)) ≫ Limits.prod.snd =
              Limits.prod.lift 0 (𝟙 B) ≫ Limits.prod.snd
            rw [assoc, Limits.prod.lift_snd, Limits.prod.lift_snd, hsnd]))
  let eNat : PtCat.zeroInverse ⋙ PtCat.pullback zB ≅ PtCat.prodPointFunctor B :=
    NatIso.ofComponents isoObj
      (fun {X X'} f ↦
        let mapZeroF : Limits.pullback (0 : X ⟶ (0 : C)) zB ⟶
            Limits.pullback (0 : X' ⟶ (0 : C)) zB :=
          ((PtCat.pullback zB).map (PtCat.zeroInverse.map f)).hom
        PtCat.hom_ext (Limits.prod.hom_ext
          (by have h1 : mapZeroF ≫ pullback.fst (0 : X' ⟶ (0 : C)) zB =
                  pullback.fst (0 : X ⟶ (0 : C)) zB ≫ f :=
                (congrArg (· ≫ pullback.fst (0 : X' ⟶ (0 : C)) zB)
                  (PtCat.pullback_map_hom _ _)).trans (pullback.lift_fst _ _ _)
              change (mapZeroF ≫
                Limits.prod.lift (pullback.fst (0 : X' ⟶ (0 : C)) zB)
                  (pullback.snd (0 : X' ⟶ (0 : C)) zB)) ≫ Limits.prod.fst =
                (Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
                  (pullback.snd (0 : X ⟶ (0 : C)) zB) ≫
                  Limits.prod.map f (𝟙 B)) ≫ Limits.prod.fst
              rw [assoc, Limits.prod.lift_fst, h1, assoc, Limits.prod.map_fst,
                Limits.prod.lift_fst_assoc])
          (by have h1 : mapZeroF ≫ pullback.snd (0 : X' ⟶ (0 : C)) zB =
                  pullback.snd (0 : X ⟶ (0 : C)) zB :=
                (congrArg (· ≫ pullback.snd (0 : X' ⟶ (0 : C)) zB)
                  (PtCat.pullback_map_hom _ _)).trans (pullback.lift_snd _ _ _)
              change (mapZeroF ≫
                Limits.prod.lift (pullback.fst (0 : X' ⟶ (0 : C)) zB)
                  (pullback.snd (0 : X' ⟶ (0 : C)) zB)) ≫ Limits.prod.snd =
                (Limits.prod.lift (pullback.fst (0 : X ⟶ (0 : C)) zB)
                  (pullback.snd (0 : X ⟶ (0 : C)) zB) ≫
                  Limits.prod.map f (𝟙 B)) ≫ Limits.prod.snd
              rw [assoc, Limits.prod.lift_snd, h1, assoc, Limits.prod.map_snd, comp_id,
                Limits.prod.lift_snd])))
  have : (PtCat.zeroInverse (C := C)).IsEquivalence :=
    (PtCat.zeroEquiv (C := C)).isEquivalence_inverse
  have : PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.zeroInverse ⋙ PtCat.pullback zB) := inferInstance
  have : PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.prodPointFunctor B) :=
    preservesColimitsOfShape_of_natIso eNat
  exact (isColimitMapCoconeBinaryCofanEquiv (PtCat.prodPointFunctor B) coprod.inl coprod.inr)
    (isColimitOfPreserves (PtCat.prodPointFunctor B) (coprodIsCoprod A A'))

/-- If change-of-base along `0 : B ⟶ 0` preserves binary coproducts and both `f : A ⟶ Z` and
`f' : A' ⟶ Z` cooperate with `g : B ⟶ Z`, then `coprod.desc f f' : A ⨿ A' ⟶ Z` cooperates with
`g`. -/
theorem HuqCooperate.coprod_desc_of_preserves {A A' B Z : C} [HasBinaryCoproduct A A']
    [PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C)))]
    {f : A ⟶ Z} {f' : A' ⟶ Z} {g : B ⟶ Z}
    (hf : HuqCooperate f g) (hf' : HuqCooperate f' g) :
    HuqCooperate (coprod.desc f f') g :=
  HuqCooperate.coprod_desc_of_isColimit
    (PtCat.isColimitBinaryCofanProdOfPreserves A A' B) hf hf'

/-- If change-of-base along `0 : B ⟶ 0` preserves binary coproducts and `f : B ⟶ Z` cooperates with
both `g : A ⟶ Z` and `g' : A' ⟶ Z`, then `f` cooperates with `coprod.desc g g' : A ⨿ A' ⟶ Z`. -/
theorem HuqCooperate.coprod_desc_right_of_preserves {A A' B Z : C} [HasBinaryCoproduct A A']
    [PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C)))]
    {f : B ⟶ Z} {g : A ⟶ Z} {g' : A' ⟶ Z}
    (hg : HuqCooperate f g) (hg' : HuqCooperate f g') :
    HuqCooperate f (coprod.desc g g') :=
  (hg.symm.coprod_desc_of_preserves hg'.symm).symm

end PullbackZeroCoprod

/-- In a semi-abelian algebraically coherent category `C`, if `f : A ⟶ Z` and `f' : A' ⟶ Z` both
cooperate with `g : B ⟶ Z`, then `coprod.desc f f' : A ⨿ A' ⟶ Z` cooperates with `g`. -/
theorem HuqCooperate.coprod_desc (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) {A A' B Z : C} [HasBinaryCoproduct A A']
    {f : A ⟶ Z} {f' : A' ⟶ Z} {g : B ⟶ Z}
    (hf : HuqCooperate f g) (hf' : HuqCooperate f' g) :
    HuqCooperate (coprod.desc f f') g := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi B
  exact hf.coprod_desc_of_preserves hf'

/-- In a semi-abelian algebraically coherent category `C`, if `f : B ⟶ Z` cooperates with both
`g : A ⟶ Z` and `g' : A' ⟶ Z`, then `f` cooperates with `coprod.desc g g' : A ⨿ A' ⟶ Z`. -/
theorem HuqCooperate.coprod_desc_right (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) {A A' B Z : C} [HasBinaryCoproduct A A']
    {f : B ⟶ Z} {g : A ⟶ Z} {g' : A' ⟶ Z}
    (hg : HuqCooperate f g) (hg' : HuqCooperate f g') :
    HuqCooperate f (coprod.desc g g') :=
  (hg.symm.coprod_desc hSemi hCoh hg'.symm).symm

end CoprodCooperation

section RegularSubobjectHelpers
variable {C : Type u} [Category.{v} C]

private noncomputable def existsFactorEpi' [HasImages C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    (S : C) ⟶ ((Subobject.«exists» g).obj S : C) :=
  factorThruImage (S.arrow ≫ g) ≫ (Subobject.existsIsoImage g S).inv

private lemma existsFactorEpi'_comp_arrow [HasImages C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    existsFactorEpi' g S ≫ ((Subobject.«exists» g).obj S).arrow = S.arrow ≫ g :=
  (Subobject.imageFactorisation g S).F.fac

private lemma isRegularEpi_existsFactorEpi' [Regular C] {A B : C} (g : A ⟶ B) (S : Subobject A) :
    IsRegularEpi (existsFactorEpi' g S) :=
  have : StrongEpi (existsFactorEpi' g S) := strongEpi_comp _ _
  isRegularEpi_of_strongEpi _

private lemma isRegularEpi_comp' [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) :=
  have := strongEpi_comp f g
  isRegularEpi_of_strongEpi (f ≫ g)

private lemma subobject_sup_eq_mk_factorisation [Regular C] [HasBinaryCoproducts C]
    {Z : C} (X Y : Subobject Z) :
    X ⊔ Y = Subobject.mk (Regular.strongEpiMonoFactorisation (coprod.desc X.arrow Y.arrow)).m := by
  let F := Regular.strongEpiMonoFactorisation (coprod.desc X.arrow Y.arrow)
  have hle : X ⊔ Y ≤ Subobject.mk F.m := sup_le
    (Subobject.le_mk_of_comm (coprod.inl ≫ F.e) (by rw [assoc, F.fac, coprod.inl_desc]))
    (Subobject.le_mk_of_comm (coprod.inr ≫ F.e) (by rw [assoc, F.fac, coprod.inr_desc]))
  let u : (X : C) ⨿ (Y : C) ⟶ ((X ⊔ Y : Subobject Z) : C) :=
    coprod.desc (Subobject.ofLE X (X ⊔ Y) le_sup_left) (Subobject.ofLE Y (X ⊔ Y) le_sup_right)
  have hsq : CommSq u F.e (X ⊔ Y).arrow F.m := ⟨by
    rw [F.fac]
    exact coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, Subobject.ofLE_arrow, coprod.inl_desc])
      (by rw [coprod.inr_desc_assoc, Subobject.ofLE_arrow, coprod.inr_desc])⟩
  exact le_antisymm hle (Subobject.mk_le_of_comm hsq.lift hsq.fac_right)

end RegularSubobjectHelpers

section SupCooperation
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [Regular C] [HasBinaryCoproducts C]

/-- In a regular pointed-protomodular category with binary coproducts where change-of-base along
`0 : B ⟶ 0` preserves binary coproducts, if `X, Y : Subobject Z` both cooperate with `g : B ⟶ Z`,
then `(X ⊔ Y).arrow` cooperates with `g`. -/
theorem HuqCooperate.sup_of_preserves [HasZeroObject C] (hP : IsProtomodular C)
    {B Z : C} [PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C)))]
    {X Y : Subobject Z} {g : B ⟶ Z}
    (hX : HuqCooperate X.arrow g) (hY : HuqCooperate Y.arrow g) :
    HuqCooperate (X ⊔ Y).arrow g := by
  let F := Regular.strongEpiMonoFactorisation (coprod.desc X.arrow Y.arrow)
  have hd : HuqCooperate (F.e ≫ F.m) g := by
    rw [F.fac]; exact hX.coprod_desc_of_preserves hY
  have hm : HuqCooperate F.m g := hd.of_comp_regularEpi_left hP
  have hEq : X ⊔ Y = Subobject.mk F.m := subobject_sup_eq_mk_factorisation X Y
  let u : ((X ⊔ Y : Subobject Z) : C) ⟶ F.I :=
    Subobject.ofLE (X ⊔ Y) (Subobject.mk F.m) hEq.le ≫ (Subobject.underlyingIso F.m).hom
  have hu : u ≫ F.m = (X ⊔ Y).arrow := by
    dsimp [u]
    rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
  simpa only [hu, id_comp] using hm.comp_left u (𝟙 B)

/-- Right-hand version of `CategoryTheory.HuqCooperate.sup_of_preserves`. -/
theorem HuqCooperate.sup_right_of_preserves [HasZeroObject C] (hP : IsProtomodular C)
    {B Z : C} [PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : B ⟶ (0 : C)))]
    {f : B ⟶ Z} {X Y : Subobject Z}
    (hX : HuqCooperate f X.arrow) (hY : HuqCooperate f Y.arrow) :
    HuqCooperate f (X ⊔ Y).arrow :=
  (hX.symm.sup_of_preserves hP hY.symm).symm

/-- In a semi-abelian algebraically coherent category `C`, if `X, Y : Subobject Z` both cooperate
with `g : B ⟶ Z`, then `(X ⊔ Y).arrow` cooperates with `g`. -/
theorem HuqCooperate.sup (hSemi : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C)
    {B Z : C} {X Y : Subobject Z} {g : B ⟶ Z}
    (hX : HuqCooperate X.arrow g) (hY : HuqCooperate Y.arrow g) :
    HuqCooperate (X ⊔ Y).arrow g := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi B
  exact hX.sup_of_preserves hSemi.isProtomodular hY

/-- In a semi-abelian algebraically coherent category `C`, if `f : B ⟶ Z` cooperates with both
`X.arrow` and `Y.arrow` for `X, Y : Subobject Z`, then `f` cooperates with `(X ⊔ Y).arrow`. -/
theorem HuqCooperate.sup_right (hSemi : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C)
    {B Z : C} {f : B ⟶ Z} {X Y : Subobject Z}
    (hX : HuqCooperate f X.arrow) (hY : HuqCooperate f Y.arrow) :
    HuqCooperate f (X ⊔ Y).arrow :=
  (hX.symm.sup hSemi hCoh hY.symm).symm

end SupCooperation

section HuqDistributivity
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a semi-abelian category `C`, the canonical order embedding
`NormalSubobject.toSubobject : NormalSubobject A ↪o Subobject A` preserves binary joins (with
respect to `NormalSubobject.latticeOfIsBarrExact`). -/
theorem NormalSubobject.toSubobject_sup (hSemi : IsSemiAbelian C) [Regular C]
    [HasBinaryCoproducts C] {A : C} (N₁ N₂ : NormalSubobject A) :
    let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
    (N₁ ⊔ N₂).toSubobject = N₁.toSubobject ⊔ N₂.toSubobject := by
  have := hSemi.hasZeroObject
  let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
  refine le_antisymm ?_ (sup_le (NormalSubobject.toSubobject.monotone le_sup_left)
    (NormalSubobject.toSubobject.monotone le_sup_right))
  obtain ⟨Q₁, q₁, _, hq₁⟩ := hSemi.isHomological.exists_regularEpi_ofKernel N₁
  obtain ⟨K, hK⟩ := Subobject.exists_normal_of_regularEpi hSemi q₁ N₂
  obtain ⟨R, r, _, hr⟩ := hSemi.isHomological.exists_regularEpi_ofKernel K
  have := isRegularEpi_comp' q₁ r
  let M : NormalSubobject A := NormalSubobject.ofKernel (q₁ ≫ r)
  have hM : M.toSubobject = N₁.toSubobject ⊔ N₂.toSubobject := by
    calc M.toSubobject
      _ = kernelSubobject (q₁ ≫ r) := NormalSubobject.toSubobject_ofKernel _
      _ = (Subobject.pullback q₁).obj (kernelSubobject r) :=
          (Subobject.pullback_kernelSubobject r q₁).symm
      _ = (Subobject.pullback q₁).obj K.toSubobject := by
          rw [← NormalSubobject.toSubobject_ofKernel r, hr]
      _ = (Subobject.pullback q₁).obj ((Subobject.«exists» q₁).obj N₂.toSubobject) := by rw [hK]
      _ = N₂.toSubobject ⊔ kernelSubobject q₁ :=
          Subobject.pullback_exists_eq_sup_kernel hSemi.isProtomodular q₁ N₂.toSubobject
      _ = N₂.toSubobject ⊔ N₁.toSubobject := by
          rw [← NormalSubobject.toSubobject_ofKernel q₁, hq₁]
      _ = N₁.toSubobject ⊔ N₂.toSubobject := sup_comm _ _
  have hN₁ : N₁ ≤ M := NormalSubobject.toSubobject.le_iff_le.mp (hM.symm ▸ le_sup_left)
  have hN₂ : N₂ ≤ M := NormalSubobject.toSubobject.le_iff_le.mp (hM.symm ▸ le_sup_right)
  exact hM ▸ NormalSubobject.toSubobject.monotone (sup_le hN₁ hN₂)

/-- Left distributivity of the Huq commutator over binary joins in a semi-abelian category `C`
whenever `PtCat.pullback (0 : (Z : C) ⟶ 0)` preserves binary coproducts:
`[X ⊔ Y, Z] = [X, Z] ⊔ [Y, Z]`. -/
theorem huqComm_sup_left_of_preserves (hSemi : IsSemiAbelian C) [HasZeroObject C] [Regular C]
    [HasBinaryCoproducts C] {A : C} (X Y Z : Subobject A)
    [PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.pullback (0 : (Z : C) ⟶ (0 : C)))] :
    let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
    huqComm hSemi (X ⊔ Y) Z = huqComm hSemi X Z ⊔ huqComm hSemi Y Z := by
  let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
  refine le_antisymm ?_
    (sup_le (huqComm_mono hSemi le_sup_left le_rfl) (huqComm_mono hSemi le_sup_right le_rfl))
  obtain ⟨Q, q, _, hq⟩ := hSemi.isHomological.exists_regularEpi_ofKernel
    (huqComm hSemi X Z ⊔ huqComm hSemi Y Z)
  have hXq : HuqCooperate (X.arrow ≫ q) (Z.arrow ≫ q) :=
    (huqComm_le_ofKernel_iff hSemi X Z q).mp (hq.symm ▸ le_sup_left)
  have hYq : HuqCooperate (Y.arrow ≫ q) (Z.arrow ≫ q) :=
    (huqComm_le_ofKernel_iff hSemi Y Z q).mp (hq.symm ▸ le_sup_right)
  have := isRegularEpi_existsFactorEpi' q X
  have := isRegularEpi_existsFactorEpi' q Y
  have hXim : HuqCooperate ((Subobject.«exists» q).obj X).arrow (Z.arrow ≫ q) := by
    rw [← existsFactorEpi'_comp_arrow q X] at hXq
    exact hXq.of_comp_regularEpi_left hSemi.isProtomodular
  have hYim : HuqCooperate ((Subobject.«exists» q).obj Y).arrow (Z.arrow ≫ q) := by
    rw [← existsFactorEpi'_comp_arrow q Y] at hYq
    exact hYq.of_comp_regularEpi_left hSemi.isProtomodular
  have hSupIm : HuqCooperate ((Subobject.«exists» q).obj (X ⊔ Y)).arrow (Z.arrow ≫ q) := by
    rw [Subobject.exists_sup q X Y]
    exact hXim.sup_of_preserves hSemi.isProtomodular hYim
  have hXYq : HuqCooperate ((X ⊔ Y).arrow ≫ q) (Z.arrow ≫ q) := by
    rw [← existsFactorEpi'_comp_arrow q (X ⊔ Y)]
    simpa only [id_comp] using hSupIm.comp_left (existsFactorEpi' q (X ⊔ Y)) (𝟙 (Z : C))
  rw [← hq]
  exact (huqComm_le_ofKernel_iff hSemi (X ⊔ Y) Z q).mpr hXYq

/-- Right distributivity of the Huq commutator over binary joins in a semi-abelian category `C`
whenever `PtCat.pullback (0 : (X : C) ⟶ 0)` preserves binary coproducts:
`[X, Y ⊔ Z] = [X, Y] ⊔ [X, Z]`. -/
theorem huqComm_sup_right_of_preserves (hSemi : IsSemiAbelian C) [HasZeroObject C] [Regular C]
    [HasBinaryCoproducts C] {A : C} (X Y Z : Subobject A)
    [PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.pullback (0 : (X : C) ⟶ (0 : C)))] :
    let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
    huqComm hSemi X (Y ⊔ Z) = huqComm hSemi X Y ⊔ huqComm hSemi X Z := by
  let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
  rw [huqComm_symm hSemi X (Y ⊔ Z), huqComm_sup_left_of_preserves hSemi Y Z X,
    huqComm_symm hSemi Y X, huqComm_symm hSemi Z X]

/-- Subobject-level left distributivity of `huqComm` over binary joins under
`PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : (Z : C) ⟶ 0))`. -/
theorem huqComm_sup_left_toSubobject_of_preserves (hSemi : IsSemiAbelian C) [HasZeroObject C]
    [Regular C] [HasBinaryCoproducts C] {A : C} (X Y Z : Subobject A)
    [PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.pullback (0 : (Z : C) ⟶ (0 : C)))] :
    (huqComm hSemi (X ⊔ Y) Z).toSubobject =
      (huqComm hSemi X Z).toSubobject ⊔ (huqComm hSemi Y Z).toSubobject := by
  let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
  rw [huqComm_sup_left_of_preserves hSemi X Y Z, NormalSubobject.toSubobject_sup hSemi]

/-- Subobject-level right distributivity of `huqComm` over binary joins under
`PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback (0 : (X : C) ⟶ 0))`. -/
theorem huqComm_sup_right_toSubobject_of_preserves (hSemi : IsSemiAbelian C) [HasZeroObject C]
    [Regular C] [HasBinaryCoproducts C] {A : C} (X Y Z : Subobject A)
    [PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.pullback (0 : (X : C) ⟶ (0 : C)))] :
    (huqComm hSemi X (Y ⊔ Z)).toSubobject =
      (huqComm hSemi X Y).toSubobject ⊔ (huqComm hSemi X Z).toSubobject := by
  let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
  rw [huqComm_sup_right_of_preserves hSemi X Y Z, NormalSubobject.toSubobject_sup hSemi]

/-- Left distributivity of the Huq commutator over binary joins in a semi-abelian algebraically
coherent category `C`: `[X ⊔ Y, Z] = [X, Z] ⊔ [Y, Z]`. -/
theorem huqComm_sup_left (hSemi : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C]
    (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : Subobject A) :
    let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
    huqComm hSemi (X ⊔ Y) Z = huqComm hSemi X Z ⊔ huqComm hSemi Y Z := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi (Z : C)
  exact huqComm_sup_left_of_preserves hSemi X Y Z

/-- Right distributivity of the Huq commutator over binary joins in a semi-abelian algebraically
coherent category `C`: `[X, Y ⊔ Z] = [X, Y] ⊔ [X, Z]`. -/
theorem huqComm_sup_right (hSemi : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C]
    (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : Subobject A) :
    let _ := NormalSubobject.latticeOfIsBarrExact hSemi.isHomological hSemi.isBarrExact A
    huqComm hSemi X (Y ⊔ Z) = huqComm hSemi X Y ⊔ huqComm hSemi X Z := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi (X : C)
  exact huqComm_sup_right_of_preserves hSemi X Y Z

/-- Subobject-level left distributivity of the Huq commutator over binary joins in a semi-abelian
algebraically coherent category `C`. -/
theorem huqComm_sup_left_toSubobject (hSemi : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C]
    (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : Subobject A) :
    (huqComm hSemi (X ⊔ Y) Z).toSubobject =
      (huqComm hSemi X Z).toSubobject ⊔ (huqComm hSemi Y Z).toSubobject := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi (Z : C)
  exact huqComm_sup_left_toSubobject_of_preserves hSemi X Y Z

/-- Subobject-level right distributivity of the Huq commutator over binary joins in a semi-abelian
algebraically coherent category `C`. -/
theorem huqComm_sup_right_toSubobject (hSemi : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C]
    (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : Subobject A) :
    (huqComm hSemi X (Y ⊔ Z)).toSubobject =
      (huqComm hSemi X Y).toSubobject ⊔ (huqComm hSemi X Z).toSubobject := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi (X : C)
  exact huqComm_sup_right_toSubobject_of_preserves hSemi X Y Z

/-- Iterated Huq commutators `iterHuqComm hSemi S n` distribute over binary joins whenever
`PtCat.pullback (0 : (S : C) ⟶ 0)` preserves binary coproducts. -/
theorem iterHuqComm_sup_of_preserves (hSemi : IsSemiAbelian C) [HasZeroObject C] [Regular C]
    [HasBinaryCoproducts C] {A : C} (S : Subobject A)
    [PreservesColimitsOfShape (Discrete WalkingPair)
      (PtCat.pullback (0 : (S : C) ⟶ (0 : C)))]
    (n : ℕ) (X Y : Subobject A) :
    iterHuqComm hSemi S n (X ⊔ Y) = iterHuqComm hSemi S n X ⊔ iterHuqComm hSemi S n Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterHuqComm_succ, ih, huqComm_sup_right_toSubobject_of_preserves hSemi S,
      iterHuqComm_succ, iterHuqComm_succ]

/-- In a semi-abelian algebraically coherent category `C`, the iterated Huq commutator
`iterHuqComm hSemi S n` distributes over binary joins for every `n : ℕ`. -/
theorem iterHuqComm_sup (hSemi : IsSemiAbelian C) [Regular C] [HasBinaryCoproducts C]
    (hCoh : IsAlgebraicallyCoherent C) {A : C} (S : Subobject A) (n : ℕ) (X Y : Subobject A) :
    iterHuqComm hSemi S n (X ⊔ Y) = iterHuqComm hSemi S n X ⊔ iterHuqComm hSemi S n Y := by
  have := hSemi.hasZeroObject
  have := hCoh.preservesBinaryCoproducts_pullback_zero hSemi (S : C)
  exact iterHuqComm_sup_of_preserves hSemi S n X Y

end HuqDistributivity

section Witnesses

private abbrev Perm3 := Equiv.Perm (Fin 3)

private def swap01Subgroup : Subgroup Perm3 where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have h : ∀ x y : Perm3, (x = 1 ∨ x = Equiv.swap 0 1) → (y = 1 ∨ y = Equiv.swap 0 1) →
        (x * y = 1 ∨ x * y = Equiv.swap 0 1) := by decide
    exact h a b ha hb
  inv_mem' {a} ha := by
    have h : ∀ x : Perm3, (x = 1 ∨ x = Equiv.swap 0 1) →
        (x⁻¹ = 1 ∨ x⁻¹ = Equiv.swap 0 1) := by decide
    exact h a ha

private def swap12Subgroup : Subgroup Perm3 where
  carrier := {g | g = 1 ∨ g = Equiv.swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have h : ∀ x y : Perm3, (x = 1 ∨ x = Equiv.swap 1 2) → (y = 1 ∨ y = Equiv.swap 1 2) →
        (x * y = 1 ∨ x * y = Equiv.swap 1 2) := by decide
    exact h a b ha hb
  inv_mem' {a} ha := by
    have h : ∀ x : Perm3, (x = 1 ∨ x = Equiv.swap 1 2) →
        (x⁻¹ = 1 ∨ x⁻¹ = Equiv.swap 1 2) := by decide
    exact h a ha

private lemma mono_subgroup_subtype {G : Type} [Group G] (H : Subgroup G) :
    Mono (GrpCat.ofHom H.subtype) :=
  (GrpCat.mono_iff_injective (GrpCat.ofHom H.subtype)).mpr Subtype.val_injective

private noncomputable def subgroupSubobject {G : Type} [Group G] (H : Subgroup G) :
    Subobject (GrpCat.of G) :=
  let _ := mono_subgroup_subtype H
  Subobject.mk (GrpCat.ofHom H.subtype)

private noncomputable def subgroupSubobjectIso {G : Type} [Group G] (H : Subgroup G) :
    ((subgroupSubobject H : Subobject (GrpCat.of G)) : GrpCat.{0}) ≅ GrpCat.of H :=
  let _ := mono_subgroup_subtype H
  Subobject.underlyingIso (GrpCat.ofHom H.subtype)

private lemma subgroupSubobjectIso_hom_comp {G : Type} [Group G] (H : Subgroup G) :
    (subgroupSubobjectIso H).hom ≫ GrpCat.ofHom H.subtype = (subgroupSubobject H).arrow := by
  let _ := mono_subgroup_subtype H
  exact Subobject.underlyingIso_hom_comp_eq_mk (GrpCat.ofHom H.subtype)

private lemma subgroupSubobjectIso_inv_comp {G : Type} [Group G] (H : Subgroup G) :
    (subgroupSubobjectIso H).inv ≫ (subgroupSubobject H).arrow = GrpCat.ofHom H.subtype := by
  let _ := mono_subgroup_subtype H
  exact Subobject.underlyingIso_arrow (GrpCat.ofHom H.subtype)

private lemma perm3_sup_eq_top :
    subgroupSubobject swap01Subgroup ⊔ subgroupSubobject swap12Subgroup = ⊤ := by
  let X := subgroupSubobject swap01Subgroup
  let Y := subgroupSubobject swap12Subgroup
  let M := X ⊔ Y
  have hinj : Function.Injective M.arrow := (GrpCat.mono_iff_injective M.arrow).mp inferInstance
  have h01 : Equiv.swap (0 : Fin 3) 1 ∈ M.arrow.hom.range := by
    let u : GrpCat.of swap01Subgroup ⟶ (M : GrpCat.{0}) :=
      (subgroupSubobjectIso swap01Subgroup).inv ≫ Subobject.ofLE X M le_sup_left
    have hu : u ≫ M.arrow = GrpCat.ofHom swap01Subgroup.subtype := by
      dsimp [u]; rw [assoc, Subobject.ofLE_arrow, subgroupSubobjectIso_inv_comp]
    exact ⟨u ⟨Equiv.swap 0 1, Or.inr rfl⟩, ConcreteCategory.congr_hom hu _⟩
  have h12 : Equiv.swap (1 : Fin 3) 2 ∈ M.arrow.hom.range := by
    let u : GrpCat.of swap12Subgroup ⟶ (M : GrpCat.{0}) :=
      (subgroupSubobjectIso swap12Subgroup).inv ≫ Subobject.ofLE Y M le_sup_right
    have hu : u ≫ M.arrow = GrpCat.ofHom swap12Subgroup.subtype := by
      dsimp [u]; rw [assoc, Subobject.ofLE_arrow, subgroupSubobjectIso_inv_comp]
    exact ⟨u ⟨Equiv.swap 1 2, Or.inr rfl⟩, ConcreteCategory.congr_hom hu _⟩
  have hgen : ∀ g : Perm3,
      g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have hsurj : Function.Surjective M.arrow := fun g ↦ by
    rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.arrow.hom.range.one_mem
    · exact h01
    · exact h12
    · exact M.arrow.hom.range.mul_mem h01 h12
    · exact M.arrow.hom.range.mul_mem h12 h01
    · exact M.arrow.hom.range.mul_mem (M.arrow.hom.range.mul_mem h01 h12) h01
  have : IsIso M.arrow := (ConcreteCategory.isIso_iff_bijective M.arrow).mpr ⟨hinj, hsurj⟩
  exact Subobject.eq_top_of_isIso_arrow M

private lemma perm3_swap01_ne_top : subgroupSubobject swap01Subgroup ≠ ⊤ := by
  intro htop
  have : IsIso (subgroupSubobject swap01Subgroup).arrow := by rw [htop]; infer_instance
  have hi₁ : GrpCat.ofHom swap01Subgroup.subtype =
      (subgroupSubobjectIso swap01Subgroup).inv ≫ (subgroupSubobject swap01Subgroup).arrow :=
    (subgroupSubobjectIso_inv_comp swap01Subgroup).symm
  have hIso : IsIso (GrpCat.ofHom swap01Subgroup.subtype) := by rw [hi₁]; infer_instance
  obtain ⟨⟨g, hg⟩, hval⟩ :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hIso).2 (Equiv.swap 1 2)
  have hne : ∀ x : Perm3, (x = 1 ∨ x = Equiv.swap 0 1) → x ≠ Equiv.swap 1 2 := by decide
  exact hne g hg hval

private lemma perm3_swap12_ne_top : subgroupSubobject swap12Subgroup ≠ ⊤ := by
  intro htop
  have : IsIso (subgroupSubobject swap12Subgroup).arrow := by rw [htop]; infer_instance
  have hi₂ : GrpCat.ofHom swap12Subgroup.subtype =
      (subgroupSubobjectIso swap12Subgroup).inv ≫ (subgroupSubobject swap12Subgroup).arrow :=
    (subgroupSubobjectIso_inv_comp swap12Subgroup).symm
  have hIso : IsIso (GrpCat.ofHom swap12Subgroup.subtype) := by rw [hi₂]; infer_instance
  obtain ⟨⟨g, hg⟩, hval⟩ :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hIso).2 (Equiv.swap 0 1)
  have hne : ∀ x : Perm3, (x = 1 ∨ x = Equiv.swap 1 2) → x ≠ Equiv.swap 0 1 := by decide
  exact hne g hg hval

private lemma perm3_huqCooperate_swap01_self :
    HuqCooperate (subgroupSubobject swap01Subgroup).arrow
      (subgroupSubobject swap01Subgroup).arrow := by
  let S : GrpCat.{0} := GrpCat.of swap01Subgroup
  let A : GrpCat.{0} := GrpCat.of Perm3
  let i₁ : S ⟶ A := GrpCat.ofHom swap01Subgroup.subtype
  have hcomm : ∀ x y : swap01Subgroup, x.1 * y.1 = y.1 * x.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have h : ∀ a b : Perm3, (a = 1 ∨ a = Equiv.swap 0 1) → (b = 1 ∨ b = Equiv.swap 0 1) →
        a * b = b * a := by decide
    exact h x y hx hy
  let p₁ : S ⨯ S ⟶ S := Limits.prod.fst
  let p₂ : S ⨯ S ⟶ S := Limits.prod.snd
  let l₁ : S ⟶ S ⨯ S := Limits.prod.lift (𝟙 S) 0
  let l₂ : S ⟶ S ⨯ S := Limits.prod.lift 0 (𝟙 S)
  let φ : S ⨯ S ⟶ A := GrpCat.ofHom
    { toFun w := (p₁ w).1 * (p₂ w).1
      map_one' := by rw [map_one p₁.hom, map_one p₂.hom]; exact mul_one 1
      map_mul' u v := by
        rw [map_mul p₁.hom, map_mul p₂.hom]
        change (p₁ u).1 * (p₁ v).1 * ((p₂ u).1 * (p₂ v).1) =
          (p₁ u).1 * (p₂ u).1 * ((p₁ v).1 * (p₂ v).1)
        rw [mul_assoc ((p₁ u).1), ← mul_assoc ((p₁ v).1), hcomm (p₁ v) (p₂ u),
          mul_assoc, mul_assoc] }
  have hcoop : HuqCooperate i₁ i₁ := ⟨φ,
    ConcreteCategory.hom_ext _ _ fun x ↦ by
      have h1 : (p₁ (l₁ x)).1 = x.1 :=
        congrArg Subtype.val (ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 S) (0 : S ⟶ S)) x)
      have h2 : (p₂ (l₁ x)).1 = 1 :=
        congrArg Subtype.val
          ((ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 S) (0 : S ⟶ S)) x).trans rfl)
      exact (congrArg₂ (· * ·) h1 h2).trans (mul_one x.1),
    ConcreteCategory.hom_ext _ _ fun x ↦ by
      have h1 : (p₁ (l₂ x)).1 = 1 :=
        congrArg Subtype.val
          ((ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : S ⟶ S) (𝟙 S)) x).trans rfl)
      have h2 : (p₂ (l₂ x)).1 = x.1 :=
        congrArg Subtype.val (ConcreteCategory.congr_hom (Limits.prod.lift_snd (0 : S ⟶ S) (𝟙 S)) x)
      exact (congrArg₂ (· * ·) h1 h2).trans (one_mul x.1)⟩
  rw [← subgroupSubobjectIso_hom_comp swap01Subgroup]
  exact hcoop.comp_left (subgroupSubobjectIso swap01Subgroup).hom
    (subgroupSubobjectIso swap01Subgroup).hom

private lemma perm3_not_huqCooperate_swap12_swap01 :
    ¬ HuqCooperate (subgroupSubobject swap12Subgroup).arrow
      (subgroupSubobject swap01Subgroup).arrow := by
  let S₁ : GrpCat.{0} := GrpCat.of swap01Subgroup
  let S₂ : GrpCat.{0} := GrpCat.of swap12Subgroup
  let A : GrpCat.{0} := GrpCat.of Perm3
  let i₁ : S₁ ⟶ A := GrpCat.ofHom swap01Subgroup.subtype
  let i₂ : S₂ ⟶ A := GrpCat.ofHom swap12Subgroup.subtype
  intro h
  have h' : HuqCooperate i₂ i₁ := by
    have hcomp := h.comp_left (subgroupSubobjectIso swap12Subgroup).inv
      (subgroupSubobjectIso swap01Subgroup).inv
    rwa [subgroupSubobjectIso_inv_comp, subgroupSubobjectIso_inv_comp] at hcomp
  obtain ⟨φ, hφ₁, hφ₂⟩ := h'
  let τ : S₂ := ⟨Equiv.swap 1 2, Or.inr rfl⟩
  let σ : S₁ := ⟨Equiv.swap 0 1, Or.inr rfl⟩
  let a : (S₂ ⨯ S₁ : GrpCat.{0}) := (Limits.prod.lift (𝟙 S₂) 0 : S₂ ⟶ S₂ ⨯ S₁) τ
  let b : (S₂ ⨯ S₁ : GrpCat.{0}) := (Limits.prod.lift 0 (𝟙 S₁) : S₁ ⟶ S₂ ⨯ S₁) σ
  have ha1 : (Limits.prod.fst : S₂ ⨯ S₁ ⟶ S₂) a = τ :=
    ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 S₂) (0 : S₂ ⟶ S₁)) τ
  have ha2 : (Limits.prod.snd : S₂ ⨯ S₁ ⟶ S₁) a = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 S₂) (0 : S₂ ⟶ S₁)) τ).trans rfl
  have hb1 : (Limits.prod.fst : S₂ ⨯ S₁ ⟶ S₂) b = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : S₁ ⟶ S₂) (𝟙 S₁)) σ).trans rfl
  have hb2 : (Limits.prod.snd : S₂ ⨯ S₁ ⟶ S₁) b = σ :=
    ConcreteCategory.congr_hom (Limits.prod.lift_snd (0 : S₁ ⟶ S₂) (𝟙 S₁)) σ
  have hab : a * b = b * a := GrpCat.elHom_inj (Limits.prod.hom_ext
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha1, hb1, mul_one, one_mul])
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha2, hb2, one_mul, mul_one]))
  have hτσ : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
    have hφa : φ a = Equiv.swap 1 2 := ConcreteCategory.congr_hom hφ₁ τ
    have hφb : φ b = Equiv.swap 0 1 := ConcreteCategory.congr_hom hφ₂ σ
    calc Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
      _ = φ a * φ b := by rw [hφa, hφb]
      _ = φ (a * b) := (map_mul φ.hom a b).symm
      _ = φ (b * a) := by rw [hab]
      _ = φ b * φ a := map_mul φ.hom b a
      _ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by rw [hφa, hφb]
  exact (by decide : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 ≠
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) hτσ

/-- Non-abelian `[Nontrivial]` witness on `GrpCat.of (Equiv.Perm (Fin 3))` instantiating
`huqComm_sup_left` with proper non-redundant summands `X < X ⊔ Y` and `Y < X ⊔ Y`, `[X, Z] = ⊥`,
and `[X ⊔ Y, Z] = [X, Z] ⊔ [Y, Z] ≠ ⊥`. -/
theorem exists_nontrivial_huqComm_sup_ne_bot :
    let _ := GrpCat.isSemiAbelian.hasZeroObject
    ∃ (A : GrpCat.{0}) (_ : Nontrivial A) (X Y Z : Subobject A),
      let _ := NormalSubobject.latticeOfIsBarrExact
        GrpCat.isSemiAbelian.isHomological GrpCat.isSemiAbelian.isBarrExact A
      X < X ⊔ Y ∧ Y < X ⊔ Y ∧
        huqComm GrpCat.isSemiAbelian X Z = ⊥ ∧
        huqComm GrpCat.isSemiAbelian (X ⊔ Y) Z =
          huqComm GrpCat.isSemiAbelian X Z ⊔ huqComm GrpCat.isSemiAbelian Y Z ∧
        huqComm GrpCat.isSemiAbelian (X ⊔ Y) Z ≠ ⊥ := by
  let _ := GrpCat.isSemiAbelian.hasZeroObject
  let A : GrpCat.{0} := GrpCat.of Perm3
  let _ := NormalSubobject.latticeOfIsBarrExact
    GrpCat.isSemiAbelian.isHomological GrpCat.isSemiAbelian.isBarrExact A
  have hnt : Nontrivial A :=
    ⟨1, Equiv.swap 0 1, (by decide : (1 : Perm3) ≠ Equiv.swap 0 1)⟩
  let X := subgroupSubobject swap01Subgroup
  let Y := subgroupSubobject swap12Subgroup
  have hsup : X ⊔ Y = ⊤ := perm3_sup_eq_top
  have hXlt : X < X ⊔ Y := lt_of_le_of_ne le_sup_left (by rw [hsup]; exact perm3_swap01_ne_top)
  have hYlt : Y < X ⊔ Y := lt_of_le_of_ne le_sup_right (by rw [hsup]; exact perm3_swap12_ne_top)
  have hXX : huqComm GrpCat.isSemiAbelian X X = ⊥ :=
    (huqComm_eq_bot_iff GrpCat.isSemiAbelian X X).mpr perm3_huqCooperate_swap01_self
  have hYX_ne : huqComm GrpCat.isSemiAbelian Y X ≠ ⊥ := fun h ↦
    perm3_not_huqCooperate_swap12_swap01 ((huqComm_eq_bot_iff GrpCat.isSemiAbelian Y X).mp h)
  have hdist := huqComm_sup_left GrpCat.isSemiAbelian GrpCat.isAlgebraicallyCoherent X Y X
  have hne : huqComm GrpCat.isSemiAbelian (X ⊔ Y) X ≠ ⊥ := fun h0 ↦
    hYX_ne (le_bot_iff.mp (h0 ▸ hdist ▸ le_sup_right))
  exact ⟨A, hnt, X, Y, X, hXlt, hYlt, hXX, hdist, hne⟩

/-- Hypothesis-sharpness witness on `GrpCat.of (Equiv.Perm (Fin 3))`: `X.arrow` cooperates with `g`
while `Y.arrow` does not, and neither `coprod.desc X.arrow Y.arrow` nor `(X ⊔ Y).arrow` cooperates
with `g` (showing neither cooperation hypothesis in `HuqCooperate.coprod_desc` or
`HuqCooperate.sup` can be omitted). -/
theorem exists_nontrivial_huqCooperate_not_sup :
    ∃ (A : GrpCat.{0}) (_ : Nontrivial A) (X Y : Subobject A),
      HuqCooperate X.arrow X.arrow ∧ ¬ HuqCooperate Y.arrow X.arrow ∧
        ¬ HuqCooperate (coprod.desc X.arrow Y.arrow) X.arrow ∧
        ¬ HuqCooperate (X ⊔ Y).arrow X.arrow := by
  let A : GrpCat.{0} := GrpCat.of Perm3
  have hnt : Nontrivial A :=
    ⟨1, Equiv.swap 0 1, (by decide : (1 : Perm3) ≠ Equiv.swap 0 1)⟩
  let X := subgroupSubobject swap01Subgroup
  let Y := subgroupSubobject swap12Subgroup
  have hnot_coprod : ¬ HuqCooperate (coprod.desc X.arrow Y.arrow) X.arrow := fun h ↦ by
    have hcomp := h.comp_left (coprod.inr : (Y : GrpCat.{0}) ⟶ (X : GrpCat.{0}) ⨿ _)
      (𝟙 (X : GrpCat.{0}))
    rw [coprod.inr_desc, id_comp] at hcomp
    exact perm3_not_huqCooperate_swap12_swap01 hcomp
  have hnot_sup : ¬ HuqCooperate (X ⊔ Y).arrow X.arrow := fun h ↦ by
    have hcomp := h.comp_left (Subobject.ofLE Y (X ⊔ Y) le_sup_right) (𝟙 (X : GrpCat.{0}))
    rw [Subobject.ofLE_arrow, id_comp] at hcomp
    exact perm3_not_huqCooperate_swap12_swap01 hcomp
  exact ⟨A, hnt, X, Y, perm3_huqCooperate_swap01_self, perm3_not_huqCooperate_swap12_swap01,
    hnot_coprod, hnot_sup⟩

/-- Dual non-distributivity witness on `GrpCat.of (Equiv.Perm (Fin 3))`: unlike binary joins, the
Huq commutator does not distribute over binary meets, satisfying `[X ⊓ Y, ⊤] < [X, ⊤] ⊓ [Y, ⊤]`. -/
theorem exists_nontrivial_huqComm_inf_lt :
    ∃ (A : GrpCat.{0}) (_ : Nontrivial A) (X Y Z : Subobject A),
      huqComm GrpCat.isSemiAbelian (X ⊓ Y) Z <
        huqComm GrpCat.isSemiAbelian X Z ⊓ huqComm GrpCat.isSemiAbelian Y Z := by
  have := GrpCat.isSemiAbelian.hasZeroObject
  let A : GrpCat.{0} := GrpCat.of Perm3
  have hnt : Nontrivial A :=
    ⟨1, Equiv.swap 0 1, (by decide : (1 : Perm3) ≠ Equiv.swap 0 1)⟩
  let X := subgroupSubobject swap01Subgroup
  let Y := subgroupSubobject swap12Subgroup
  let W := X ⊓ Y
  have hW_zero : W.arrow = 0 := by
    refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    let u₁ : (W : GrpCat.{0}) ⟶ GrpCat.of swap01Subgroup :=
      Subobject.ofLE W X inf_le_left ≫ (subgroupSubobjectIso swap01Subgroup).hom
    let u₂ : (W : GrpCat.{0}) ⟶ GrpCat.of swap12Subgroup :=
      Subobject.ofLE W Y inf_le_right ≫ (subgroupSubobjectIso swap12Subgroup).hom
    have hu₁ : W.arrow w = (u₁ w).1 := by
      have hc : u₁ ≫ GrpCat.ofHom swap01Subgroup.subtype = W.arrow := by
        dsimp [u₁]
        rw [assoc, subgroupSubobjectIso_hom_comp, Subobject.ofLE_arrow]
      exact (ConcreteCategory.congr_hom hc w).symm
    have hu₂ : W.arrow w = (u₂ w).1 := by
      have hc : u₂ ≫ GrpCat.ofHom swap12Subgroup.subtype = W.arrow := by
        dsimp [u₂]
        rw [assoc, subgroupSubobjectIso_hom_comp, Subobject.ofLE_arrow]
      exact (ConcreteCategory.congr_hom hc w).symm
    have hmem₁ : W.arrow w = 1 ∨ W.arrow w = Equiv.swap 0 1 := hu₁ ▸ (u₁ w).2
    have hmem₂ : W.arrow w = 1 ∨ W.arrow w = Equiv.swap 1 2 := hu₂ ▸ (u₂ w).2
    have hinter : ∀ g : Perm3, (g = 1 ∨ g = Equiv.swap 0 1) → (g = 1 ∨ g = Equiv.swap 1 2) →
        g = 1 := by decide
    exact hinter (W.arrow w) hmem₁ hmem₂
  have hW_bot : W = ⊥ := by
    refine le_bot_iff.mp ?_
    have hfac : (⊥ : Subobject A).Factors W.arrow := (Subobject.bot_factors_iff_zero _).mpr hW_zero
    exact Subobject.le_of_comm (Subobject.factorThru _ _ hfac) (Subobject.factorThru_arrow _ _ hfac)
  have hlhs : huqComm GrpCat.isSemiAbelian (X ⊓ Y) ⊤ = ⊥ := by
    change huqComm GrpCat.isSemiAbelian W ⊤ = ⊥
    rw [hW_bot, huqComm_bot_left]
  have hYX_le : huqComm GrpCat.isSemiAbelian Y X ≤
      huqComm GrpCat.isSemiAbelian X ⊤ ⊓ huqComm GrpCat.isSemiAbelian Y ⊤ :=
    le_inf ((huqComm_symm GrpCat.isSemiAbelian Y X).trans_le (huqComm_mono GrpCat.isSemiAbelian
      le_rfl le_top)) (huqComm_mono GrpCat.isSemiAbelian le_rfl le_top)
  have hYX_ne : huqComm GrpCat.isSemiAbelian Y X ≠ ⊥ := fun h ↦
    perm3_not_huqCooperate_swap12_swap01 ((huqComm_eq_bot_iff GrpCat.isSemiAbelian Y X).mp h)
  have hrhs_ne : huqComm GrpCat.isSemiAbelian X ⊤ ⊓ huqComm GrpCat.isSemiAbelian Y ⊤ ≠ ⊥ :=
    fun h0 ↦ hYX_ne (le_bot_iff.mp (h0 ▸ hYX_le))
  refine ⟨A, hnt, X, Y, ⊤, ?_⟩
  rw [hlhs]
  exact lt_of_le_of_ne bot_le hrhs_ne.symm

end Witnesses

end CategoryTheory
