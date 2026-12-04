/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Cobase Change of Leibniz Pushout-Products Along Pushout Squares

For a bifunctor `F : C₁ ⥤ C₂ ⥤ C₃`, given a pushout square `hA : IsPushout u f₁ f₁' v` in `C₁`
(expressing `B' = B ⊔_A A'` along `u : A ⟶ A'` and `f₁ : A ⟶ B`) and a morphism `f₂ : X ⟶ Y` in
`C₂`, any pair of Leibniz pushout structures `sq : F.PushoutObjObj f₁ f₂` and
`sq' : F.PushoutObjObj f₁' f₂` induces a canonical comparison square via `sq.mapArrowLeft sq'`:
```
  F(B, X) ⊔_{F(A, X)} F(A, Y)  ───sq.ι───▶  F(B, Y)
               │                                │
               ▼                                ▼ F(v, Y)
  F(B', X) ⊔_{F(A', X)} F(A', Y) ─sq'.ι──▶  F(B', Y)
```
Whenever `F(-, X)` and `F(-, Y)` preserve the pushout `hA`, both the left pasting square on `inr`
and the Leibniz comparison square on `ι` are pushout squares in `C₃`. Symmetrically, cobase change
in the second variable along a pushout square `hX : IsPushout u₂ f₂ f₂' v₂` yields pushout squares
whenever `F(A, -)` and `F(B, -)` preserve `hX`.

Specializing `F = curriedTensor C` in any (braided) monoidal closed category `C` — and in
particular `C = Type u` with Cartesian products — establishes that pushout-products commute with
cobase change in either factor without set-theoretic case analysis. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `CategoryTheory.Functor.PushoutObjObj.isPushout_inr_mapArrowLeft`: left pasting pushout square
  `IsPushout sq.inr ((F.map u).app Y) (sq.mapArrowLeft sq' _).left sq'.inr` when `F.flip.obj X`
  preserves `hA`.
* `CategoryTheory.Functor.PushoutObjObj.isPushout_ι_mapArrowLeft`: Leibniz cobase-change pushout
  square `IsPushout sq.ι (sq.mapArrowLeft sq' _).left ((F.map v).app Y) sq'.ι` when `F.flip.obj X`
  and `F.flip.obj Y` preserve `hA`.
* `CategoryTheory.Functor.PushoutObjObj.isPushout_inl_mapArrowRight`,
  `CategoryTheory.Functor.PushoutObjObj.isPushout_ι_mapArrowRight`: symmetric cobase-change pushout
  squares in the second variable.
* `CategoryTheory.Functor.PushoutObjObj.isPushout_ι_mapArrowLeft_curriedTensor`,
  `CategoryTheory.Functor.PushoutObjObj.isPushout_ι_mapArrowRight_curriedTensor`: unconditional
  Leibniz cobase-change pushout squares in any (braided) monoidal closed category.
* `CategoryTheory.Functor.PushoutObjObj.isPushout_ι_mapArrowLeft_types`: pushout-product corner
  cobase-change square in `Type u`, together with the nontriviality witness
  `CategoryTheory.Functor.PushoutObjObj.not_isIso_pushoutObjObj_ι_bool`.

## Implementation notes

* All bifunctorial and monoidal closed results are universe-polymorphic over arbitrary categories
  `C₁ : Type u₁`, `C₂ : Type u₂`, `C₃ : Type u₃` (and `Type u` in the set-theoretic specialization).
* The monoidal closed corollaries deduce the required pushout-preservation instances from the
  left-adjointness of `tensorLeft` (and `tensorRight` in the braided case).

## References

* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society (1999), Lemma 4.2.4, doi:10.1090/surv/063.
* E. Riehl and D. Verity, *Elements of ∞-Category Theory*, Cambridge University Press (2022),
  Appendix C.2, doi:10.1017/9781108936880.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory.Functor.PushoutObjObj

open CategoryTheory Limits MonoidalCategory

section Bifunctor

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃}

/-- If `hA : IsPushout u f₁ f₁' v` is a pushout square in `C₁` preserved by `F.flip.obj X`
(`F(-, X)`), then for any `f₂ : X ⟶ Y` in `C₂` and Leibniz pushout structures
`sq : F.PushoutObjObj f₁ f₂` and `sq' : F.PushoutObjObj f₁' f₂`, the induced square on right
inclusions `sq.inr` and `sq'.inr` is a pushout square in `C₃`. -/
theorem isPushout_inr_mapArrowLeft {A B A' B' : C₁} {u : A ⟶ A'} {f₁ : A ⟶ B} {f₁' : A' ⟶ B'}
    {v : B ⟶ B'} (hA : IsPushout u f₁ f₁' v) {X Y : C₂} {f₂ : X ⟶ Y}
    (sq : F.PushoutObjObj f₁ f₂) (sq' : F.PushoutObjObj f₁' f₂)
    [PreservesColimit (span u f₁) (F.flip.obj X)] :
    IsPushout sq.inr ((F.map u).app Y)
      (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq'
        (Arrow.homMk u v hA.w)).left
      sq'.inr := by
  let m : sq.pt ⟶ sq'.pt :=
    (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq'
      (Arrow.homMk u v hA.w)).left
  have hm_inl : sq.inl ≫ m = (F.map v).app X ≫ sq'.inl := sq.isPushout.inl_desc _ _ _
  have hm_inr : sq.inr ≫ m = (F.map u).app Y ≫ sq'.inr := sq.isPushout.inr_desc _ _ _
  have hAX : IsPushout ((F.map u).app X) ((F.map f₁).app X) ((F.map f₁').app X)
      ((F.map v).app X) := hA.map (F.flip.obj X)
  refine IsPushout.of_isColimit' ⟨hm_inr⟩ ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦
      sq'.isPushout.desc
        (hAX.desc ((F.obj A').map f₂ ≫ s.inr) (sq.inl ≫ s.inl) (by
          rw [← NatTrans.naturality_assoc, ← s.condition, ← sq.isPushout.w_assoc]))
        s.inr
        (hAX.inl_desc _ _ _))
    (fun s ↦ by
      apply sq.hom_ext
      · rw [← Category.assoc, hm_inl, Category.assoc, sq'.isPushout.inl_desc, hAX.inr_desc]
      · rw [← Category.assoc, hm_inr, Category.assoc, sq'.isPushout.inr_desc, ← s.condition])
    (fun s ↦ sq'.isPushout.inr_desc _ _ _)
    (fun s d hd₁ hd₂ ↦ by
      apply sq'.hom_ext
      · apply hAX.hom_ext
        · rw [← Category.assoc, sq'.isPushout.w, Category.assoc, hd₂, sq'.isPushout.inl_desc,
            hAX.inl_desc]
        · rw [sq'.isPushout.inl_desc, hAX.inr_desc, ← Category.assoc, ← hm_inl, Category.assoc,
            hd₁]
      · rw [sq'.isPushout.inr_desc, hd₂])

/-- If `hA : IsPushout u f₁ f₁' v` is a pushout square in `C₁` preserved by both `F.flip.obj X`
and `F.flip.obj Y`, then for any `f₂ : X ⟶ Y` in `C₂` and Leibniz pushout structures
`sq : F.PushoutObjObj f₁ f₂` and `sq' : F.PushoutObjObj f₁' f₂`, the Leibniz comparison square
from `sq.ι` to `sq'.ι` is a pushout square in `C₃`. -/
theorem isPushout_ι_mapArrowLeft {A B A' B' : C₁} {u : A ⟶ A'} {f₁ : A ⟶ B} {f₁' : A' ⟶ B'}
    {v : B ⟶ B'} (hA : IsPushout u f₁ f₁' v) {X Y : C₂} {f₂ : X ⟶ Y}
    (sq : F.PushoutObjObj f₁ f₂) (sq' : F.PushoutObjObj f₁' f₂)
    [PreservesColimit (span u f₁) (F.flip.obj X)]
    [PreservesColimit (span u f₁) (F.flip.obj Y)] :
    IsPushout sq.ι
      (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq'
        (Arrow.homMk u v hA.w)).left
      ((F.map v).app Y) sq'.ι := by
  let α : Arrow.mk f₁ ⟶ Arrow.mk f₁' := Arrow.homMk u v hA.w
  have hleft : IsPushout sq.inr ((F.map u).app Y)
      (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq' α).left
      sq'.inr :=
    isPushout_inr_mapArrowLeft hA sq sq'
  have houter : IsPushout (sq.inr ≫ sq.ι) ((F.map u).app Y) ((F.map v).app Y)
      (sq'.inr ≫ sq'.ι) := by
    rw [sq.inr_ι, sq'.inr_ι]
    exact (hA.map (F.flip.obj Y)).flip
  exact IsPushout.of_left houter
    (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq' α).w.symm
    hleft

/-- Symmetric version in the second variable: if `hX : IsPushout u₂ f₂ f₂' v₂` is a pushout square
in `C₂` preserved by `F.obj A` (`F(A, -)`), then for any `f₁ : A ⟶ B` in `C₁` and Leibniz pushout
structures `sq : F.PushoutObjObj f₁ f₂` and `sq' : F.PushoutObjObj f₁ f₂'`, the induced square on
left inclusions `sq.inl` and `sq'.inl` is a pushout square in `C₃`. -/
theorem isPushout_inl_mapArrowRight {A B : C₁} {f₁ : A ⟶ B} {X Y X' Y' : C₂}
    {u₂ : X ⟶ X'} {f₂ : X ⟶ Y} {f₂' : X' ⟶ Y'} {v₂ : Y ⟶ Y'} (hX : IsPushout u₂ f₂ f₂' v₂)
    (sq : F.PushoutObjObj f₁ f₂) (sq' : F.PushoutObjObj f₁ f₂')
    [PreservesColimit (span u₂ f₂) (F.obj A)] :
    IsPushout sq.inl ((F.obj B).map u₂)
      (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq'
        (Arrow.homMk u₂ v₂ hX.w)).left
      sq'.inl := by
  let m : sq.pt ⟶ sq'.pt :=
    (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq'
      (Arrow.homMk u₂ v₂ hX.w)).left
  have hm_inl : sq.inl ≫ m = (F.obj B).map u₂ ≫ sq'.inl := sq.isPushout.inl_desc _ _ _
  have hm_inr : sq.inr ≫ m = (F.obj A).map v₂ ≫ sq'.inr := sq.isPushout.inr_desc _ _ _
  have hAX : IsPushout ((F.obj A).map u₂) ((F.obj A).map f₂) ((F.obj A).map f₂')
      ((F.obj A).map v₂) := hX.map (F.obj A)
  refine IsPushout.of_isColimit' ⟨hm_inl⟩ ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦
      sq'.isPushout.desc s.inr
        (hAX.desc ((F.map f₁).app X' ≫ s.inr) (sq.inr ≫ s.inl) (by
          rw [(F.map f₁).naturality_assoc, ← s.condition, sq.isPushout.w_assoc]))
        (hAX.inl_desc _ _ _).symm)
    (fun s ↦ by
      apply sq.hom_ext
      · rw [← Category.assoc, hm_inl, Category.assoc, sq'.isPushout.inl_desc, ← s.condition]
      · rw [← Category.assoc, hm_inr, Category.assoc, sq'.isPushout.inr_desc, hAX.inr_desc])
    (fun s ↦ sq'.isPushout.inl_desc _ _ _)
    (fun s d hd₁ hd₂ ↦ by
      apply sq'.hom_ext
      · rw [sq'.isPushout.inl_desc, hd₂]
      · apply hAX.hom_ext
        · rw [← Category.assoc, ← sq'.isPushout.w, Category.assoc, hd₂, sq'.isPushout.inr_desc,
            hAX.inl_desc]
        · rw [sq'.isPushout.inr_desc, hAX.inr_desc, ← Category.assoc, ← hm_inr, Category.assoc,
            hd₁])

/-- Symmetric Leibniz cobase-change pushout square in the second variable: if `F.obj A` and
`F.obj B` preserve `hX : IsPushout u₂ f₂ f₂' v₂`, then the comparison square from `sq.ι` to
`sq'.ι` under `mapArrowRight` is a pushout square in `C₃`. -/
theorem isPushout_ι_mapArrowRight {A B : C₁} {f₁ : A ⟶ B} {X Y X' Y' : C₂}
    {u₂ : X ⟶ X'} {f₂ : X ⟶ Y} {f₂' : X' ⟶ Y'} {v₂ : Y ⟶ Y'} (hX : IsPushout u₂ f₂ f₂' v₂)
    (sq : F.PushoutObjObj f₁ f₂) (sq' : F.PushoutObjObj f₁ f₂')
    [PreservesColimit (span u₂ f₂) (F.obj A)]
    [PreservesColimit (span u₂ f₂) (F.obj B)] :
    IsPushout sq.ι
      (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq'
        (Arrow.homMk u₂ v₂ hX.w)).left
      ((F.obj B).map v₂) sq'.ι := by
  let α : Arrow.mk f₂ ⟶ Arrow.mk f₂' := Arrow.homMk u₂ v₂ hX.w
  have hleft : IsPushout sq.inl ((F.obj B).map u₂)
      (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq' α).left
      sq'.inl :=
    isPushout_inl_mapArrowRight hX sq sq'
  have houter : IsPushout (sq.inl ≫ sq.ι) ((F.obj B).map u₂) ((F.obj B).map v₂)
      (sq'.inl ≫ sq'.ι) := by
    rw [sq.inl_ι, sq'.inl_ι]
    exact (hX.map (F.obj B)).flip
  exact IsPushout.of_left houter
    (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq' α).w.symm
    hleft

end Bifunctor

section MonoidalClosed

/-- In any braided monoidal closed category `C`, cobase change of a Leibniz pushout-tensor-product
along a pushout square `hA : IsPushout u f₁ f₁' v` in the first factor yields a pushout square. -/
theorem isPushout_ι_mapArrowLeft_curriedTensor {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
    {A B A' B' X Y : C} {u : A ⟶ A'} {f₁ : A ⟶ B} {f₁' : A' ⟶ B'} {v : B ⟶ B'}
    (hA : IsPushout u f₁ f₁' v) {f₂ : X ⟶ Y}
    (sq : (curriedTensor C).PushoutObjObj f₁ f₂)
    (sq' : (curriedTensor C).PushoutObjObj f₁' f₂) :
    IsPushout sq.ι
      (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq'
        (Arrow.homMk u v hA.w)).left
      (v ▷ Y) sq'.ι := by
  have : PreservesColimit (span u f₁) ((curriedTensor C).flip.obj X) :=
    inferInstanceAs (PreservesColimit (span u f₁) (tensorRight X))
  have : PreservesColimit (span u f₁) ((curriedTensor C).flip.obj Y) :=
    inferInstanceAs (PreservesColimit (span u f₁) (tensorRight Y))
  exact isPushout_ι_mapArrowLeft hA sq sq'

/-- In any monoidal closed category `C`, cobase change of a Leibniz pushout-tensor-product along a
pushout square `hX : IsPushout u₂ f₂ f₂' v₂` in the second factor yields a pushout square. -/
theorem isPushout_ι_mapArrowRight_curriedTensor {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [MonoidalClosed C]
    {A B X Y X' Y' : C} {f₁ : A ⟶ B} {u₂ : X ⟶ X'} {f₂ : X ⟶ Y} {f₂' : X' ⟶ Y'} {v₂ : Y ⟶ Y'}
    (hX : IsPushout u₂ f₂ f₂' v₂)
    (sq : (curriedTensor C).PushoutObjObj f₁ f₂)
    (sq' : (curriedTensor C).PushoutObjObj f₁ f₂') :
    IsPushout sq.ι
      (mapArrowRight (f₁ := Arrow.mk f₁) (f₂ := Arrow.mk f₂) (f₂' := Arrow.mk f₂') sq sq'
        (Arrow.homMk u₂ v₂ hX.w)).left
      (B ◁ v₂) sq'.ι := by
  have : PreservesColimit (span u₂ f₂) ((curriedTensor C).obj A) :=
    inferInstanceAs (PreservesColimit (span u₂ f₂) (tensorLeft A))
  have : PreservesColimit (span u₂ f₂) ((curriedTensor C).obj B) :=
    inferInstanceAs (PreservesColimit (span u₂ f₂) (tensorLeft B))
  exact isPushout_ι_mapArrowRight hX sq sq'

end MonoidalClosed

section Types

/-- Set-theoretic pushout-product cobase-change square in `Type u`: for maps `f₁ : A ⟶ B`,
`f₂ : X ⟶ Y`, and `u : A ⟶ A'` with pushout `hA : IsPushout u f₁ f₁' v` (`B' = B ⊔_A A'`), the
canonical square comparing `B × X ⊔_{A × X} A × Y ⟶ B × Y` with
`B' × X ⊔_{A' × X} A' × Y ⟶ B' × Y` is a pushout square in `Type u`. -/
theorem isPushout_ι_mapArrowLeft_types {A B A' B' X Y : Type u}
    {u : A ⟶ A'} {f₁ : A ⟶ B} {f₁' : A' ⟶ B'} {v : B ⟶ B'}
    (hA : IsPushout u f₁ f₁' v) (f₂ : X ⟶ Y) :
    let sq := ofHasPushout (curriedTensor (Type u)) f₁ f₂
    let sq' := ofHasPushout (curriedTensor (Type u)) f₁' f₂
    IsPushout sq.ι
      (mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₁') (f₂ := Arrow.mk f₂) sq sq'
        (Arrow.homMk u v hA.w)).left
      (v ▷ Y) sq'.ι :=
  isPushout_ι_mapArrowLeft_curriedTensor hA _ _

/-- Nontriviality witness in `Type u`: for the empty-to-`ULift Bool` inclusion `PEmpty ⟶ ULift Bool`
against itself, the Leibniz pushout-product map `ι` is not an isomorphism (its domain admits a
unique map to `ULift Bool` whereas `ULift Bool ⊗ ULift Bool` is inhabited). -/
theorem not_isIso_pushoutObjObj_ι_bool :
    ¬ IsIso (ofHasPushout (curriedTensor (Type u))
      (↾(PEmpty.elim : PEmpty.{u + 1} → ULift.{u} Bool))
      (↾(PEmpty.elim : PEmpty.{u + 1} → ULift.{u} Bool))).ι := by
  let f : PEmpty.{u + 1} ⟶ ULift.{u} Bool := ↾PEmpty.elim
  let sq := ofHasPushout (curriedTensor (Type u)) f f
  intro hIso
  let g₁ : (ULift.{u} Bool ⊗ ULift.{u} Bool) ⟶ ULift.{u} Bool := ↾fun _ ↦ ⟨true⟩
  let g₂ : (ULift.{u} Bool ⊗ ULift.{u} Bool) ⟶ ULift.{u} Bool := ↾fun _ ↦ ⟨false⟩
  have hcomp : sq.ι ≫ g₁ = sq.ι ≫ g₂ := by
    apply sq.hom_ext
    · ext p
      exact PEmpty.elim (CartesianMonoidalCategory.snd (ULift.{u} Bool) PEmpty.{u + 1} p)
    · ext p
      exact PEmpty.elim (CartesianMonoidalCategory.fst PEmpty.{u + 1} (ULift.{u} Bool) p)
  have heq : g₁ = g₂ := (cancel_epi sq.ι).mp hcomp
  have hval := ConcreteCategory.congr_hom heq
    (CartesianMonoidalCategory.lift (𝟙 (ULift.{u} Bool)) (𝟙 (ULift.{u} Bool)) ⟨true⟩)
  exact Bool.noConfusion (congrArg ULift.down hval)

end Types

end CategoryTheory.Functor.PushoutObjObj
