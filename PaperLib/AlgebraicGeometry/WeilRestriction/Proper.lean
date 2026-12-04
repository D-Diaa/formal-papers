/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
public import PaperLib.AlgebraicGeometry.WeilRestriction.FiniteEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit

/-!
# Properness of Weil Restriction along Finite Étale Morphisms

This file proves that Weil restriction along a finite étale morphism preserves properness of
scheme morphisms: if `p : S' ⟶ S` is finite and étale, and `f' : X' ⟶ Y'` is a proper morphism
of `S'`-schemes whose Weil restrictions `X`, `Y` over `S` exist, then
`weilRestrictionMapOfIso eX eY f'`
is proper.

We proceed by fppf descent along an étale covering `∐ s, Spec (A s) ⟶ S` on which `p` splits as a
trivial finite étale cover `Spec (Fin n → A s) ⟶ Spec (A s)`. Over each split cover, the Weil
restriction of `X'` is canonically represented by the finite fibered product `∏ᶜ i, X'ᵢ` over
`Spec (A s)` of the pullbacks of `X'` along the `n` sections `Spec (A s) ⟶ Spec (Fin n → A s)`.
By induction on `n`, finite products of proper morphisms in `Over S₀` are proper, and fppf descent
for `@IsProper` descends properness back to `S`.

## Main declarations

* `AlgebraicGeometry.isProper_pi_map`: a finite product morphism `Limits.Pi.map f` in `Over S` of
  proper morphisms over `S` is proper.
* `AlgebraicGeometry.weilRestrictionSplitFinIso`: for any commutative ring `A`, `n : ℕ`, and
  `X' : Over (Spec (.of (Fin n → A)))`, `∏ᶜ i, (Over.pullback (specPiEval (.of A) n i)).obj X'`
  represents `Res_{(Fin n → A)/A}(X')`.
* `AlgebraicGeometry.isProper_weilRestrictionMap_of_isFinite_etale`: Weil restriction along a
  finite étale morphism preserves `IsProper`.
* `AlgebraicGeometry.isProper_hom_of_weilRestriction_isFinite_etale`: if `p : S' ⟶ S` is finite
  étale and `X' ⟶ S'` is proper, then any representing scheme `X ⟶ S` of `Res_{S'/S}(X')` is
  proper over `S`.
* `AlgebraicGeometry.isProper_weilRestrictionMap_splitFinTwo_witness`: concrete non-vacuity
  witness over any field `k`.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Finite Products of Proper Morphisms in `Over S` -/

section ProperProduct

private lemma isPullback_prod_fst {S : Scheme.{u}} (A B : Over S) :
    IsPullback (Limits.prod.fst : Limits.prod A B ⟶ A).left
      (Limits.prod.snd : Limits.prod A B ⟶ B).left A.hom B.hom := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk _ _ (by rw [Over.w (Limits.prod.fst : Limits.prod A B ⟶ A),
      Over.w (Limits.prod.snd : Limits.prod A B ⟶ B)])) fun s ↦ ?_)
  let u : Over.mk (s.fst ≫ A.hom) ⟶ Limits.prod A B :=
    Limits.prod.lift (Over.homMk s.fst rfl) (Over.homMk s.snd s.condition.symm)
  refine ⟨u.left, by change (u ≫ Limits.prod.fst).left = _; simp [u],
    by change (u ≫ Limits.prod.snd).left = _; simp [u], ?_⟩
  intro k hk1 hk2
  have hk_fst : k ≫ (Limits.prod.fst : Limits.prod A B ⟶ A).left = s.fst := hk1
  have hk_snd : k ≫ (Limits.prod.snd : Limits.prod A B ⟶ B).left = s.snd := hk2
  let kOver : Over.mk (s.fst ≫ A.hom) ⟶ Limits.prod A B :=
    Over.homMk k (by
      have hw : (Limits.prod.fst : Limits.prod A B ⟶ A).left ≫ A.hom = (Limits.prod A B).hom :=
        Over.w (Limits.prod.fst : Limits.prod A B ⟶ A)
      exact (congrArg (k ≫ ·) hw.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.hom) hk_fst)))
  have hu : kOver = u := by
    apply Limits.prod.hom_ext
    · apply Over.OverMorphism.ext
      change k ≫ (Limits.prod.fst : Limits.prod A B ⟶ A).left = (u ≫ Limits.prod.fst).left
      rw [hk_fst]
      simp [u]
    · apply Over.OverMorphism.ext
      change k ≫ (Limits.prod.snd : Limits.prod A B ⟶ B).left = (u ≫ Limits.prod.snd).left
      rw [hk_snd]
      simp [u]
  exact congrArg Over.Hom.left hu

private lemma isProper_prod_map {S : Scheme.{u}} {A₁ B₁ A₂ B₂ : Over S}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) [IsProper f₁.left] [IsProper f₂.left] :
    IsProper (Limits.prod.map f₁ f₂).left := by
  let M : Over S := Limits.prod A₁ B₂
  let l : Limits.prod A₁ A₂ ⟶ M := Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ f₂)
  let r : M ⟶ Limits.prod B₁ B₂ := Limits.prod.lift (Limits.prod.fst ≫ f₁) Limits.prod.snd
  have hfac : Limits.prod.map f₁ f₂ = l ≫ r := by
    apply Limits.prod.hom_ext <;> simp [l, r]
  have hl_pb : IsPullback l.left (Limits.prod.snd : Limits.prod A₁ A₂ ⟶ A₂).left
      (Limits.prod.snd : M ⟶ B₂).left f₂.left := by
    have hsq : l.left ≫ (Limits.prod.snd : M ⟶ B₂).left =
        (Limits.prod.snd : Limits.prod A₁ A₂ ⟶ A₂).left ≫ f₂.left := by
      rw [← Over.comp_left, ← Over.comp_left]; simp [l]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    have hs_over : s.fst ≫ M.hom = s.snd ≫ A₂.hom := by
      have h1 : s.fst ≫ (Limits.prod.snd : M ⟶ B₂).left ≫ B₂.hom = s.fst ≫ M.hom := by
        rw [Over.w]
      rw [← h1, ← Category.assoc, s.condition, Category.assoc, Over.w f₂]
    let mLeft : Over.mk (s.fst ≫ M.hom) ⟶ Limits.prod A₁ A₂ :=
      Limits.prod.lift
        (Over.homMk (s.fst ≫ (Limits.prod.fst : M ⟶ A₁).left) (by rw [Category.assoc, Over.w]; rfl))
        (Over.homMk s.snd hs_over.symm)
    refine ⟨mLeft.left, ?_, by change (mLeft ≫ Limits.prod.snd).left = _; simp [mLeft], ?_⟩
    · apply (isPullback_prod_fst A₁ B₂).hom_ext
      · change (mLeft ≫ l ≫ Limits.prod.fst).left = _; simp [mLeft, l]
      · change (mLeft ≫ l ≫ Limits.prod.snd).left = _; simp [mLeft, l, s.condition]
    · intro k hk1 hk2
      have hk_l : k ≫ l.left = s.fst := hk1
      have hk_s : k ≫ (Limits.prod.snd : Limits.prod A₁ A₂ ⟶ A₂).left = s.snd := hk2
      let kOver : Over.mk (s.fst ≫ M.hom) ⟶ Limits.prod A₁ A₂ :=
        Over.homMk k (by
          change k ≫ (Limits.prod A₁ A₂).hom = s.fst ≫ M.hom
          rw [← Over.w l, ← Category.assoc]
          exact congrArg (· ≫ M.hom) hk_l)
      have hk2' : kOver ≫ Limits.prod.snd = mLeft ≫ Limits.prod.snd := by
        apply Over.OverMorphism.ext; exact hk_s.trans (by simp [mLeft])
      have hk1' : kOver ≫ l = Over.homMk s.fst rfl := by
        apply Over.OverMorphism.ext; exact hk_l
      have hk_fst : kOver ≫ Limits.prod.fst = mLeft ≫ Limits.prod.fst := by
        have h := congrArg (· ≫ Limits.prod.fst) hk1'
        apply Over.OverMorphism.ext
        simpa [l, mLeft] using congrArg Over.Hom.left h
      have hu : kOver = mLeft := Limits.prod.hom_ext hk_fst hk2'
      exact congrArg Over.Hom.left hu
  have hr_pb : IsPullback r.left (Limits.prod.fst : M ⟶ A₁).left
      (Limits.prod.fst : Limits.prod B₁ B₂ ⟶ B₁).left f₁.left := by
    have hsq : r.left ≫ (Limits.prod.fst : Limits.prod B₁ B₂ ⟶ B₁).left =
        (Limits.prod.fst : M ⟶ A₁).left ≫ f₁.left := by
      rw [← Over.comp_left, ← Over.comp_left]; simp [r]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    have hs_over : s.fst ≫ (Limits.prod B₁ B₂).hom = s.snd ≫ A₁.hom := by
      have h1 : s.fst ≫ (Limits.prod.fst : Limits.prod B₁ B₂ ⟶ B₁).left ≫ B₁.hom =
          s.fst ≫ (Limits.prod B₁ B₂).hom := by
        rw [Over.w]
      rw [← h1, ← Category.assoc, s.condition, Category.assoc, Over.w f₁]
    let mRight : Over.mk (s.fst ≫ (Limits.prod B₁ B₂).hom) ⟶ M :=
      Limits.prod.lift
        (Over.homMk s.snd hs_over.symm)
        (Over.homMk (s.fst ≫ (Limits.prod.snd : Limits.prod B₁ B₂ ⟶ B₂).left)
          (by rw [Category.assoc, Over.w]; rfl))
    refine ⟨mRight.left, ?_, by change (mRight ≫ Limits.prod.fst).left = _; simp [mRight], ?_⟩
    · apply (isPullback_prod_fst B₁ B₂).hom_ext
      · change (mRight ≫ r ≫ Limits.prod.fst).left = _; simp [mRight, r, s.condition]
      · change (mRight ≫ r ≫ Limits.prod.snd).left = _; simp [mRight, r]
    · intro k hk1 hk2
      have hk_r : k ≫ r.left = s.fst := hk1
      have hk_f : k ≫ (Limits.prod.fst : M ⟶ A₁).left = s.snd := hk2
      let kOver : Over.mk (s.fst ≫ (Limits.prod B₁ B₂).hom) ⟶ M :=
        Over.homMk k (by
          change k ≫ M.hom = s.fst ≫ (Limits.prod B₁ B₂).hom
          rw [← Over.w r, ← Category.assoc]
          exact congrArg (· ≫ (Limits.prod B₁ B₂).hom) hk_r)
      have hk1' : kOver ≫ r = Over.homMk s.fst rfl := by
        apply Over.OverMorphism.ext; exact hk_r
      have hk2' : kOver ≫ Limits.prod.fst = mRight ≫ Limits.prod.fst := by
        apply Over.OverMorphism.ext; exact hk_f.trans (by simp [mRight])
      have hk_snd : kOver ≫ Limits.prod.snd = mRight ≫ Limits.prod.snd := by
        have h := congrArg (· ≫ Limits.prod.snd) hk1'
        apply Over.OverMorphism.ext
        simpa [r, mRight] using congrArg Over.Hom.left h
      have hu : kOver = mRight := Limits.prod.hom_ext hk2' hk_snd
      exact congrArg Over.Hom.left hu
  have hl_prop : IsProper l.left :=
    IsProper.isStableUnderBaseChange.of_isPullback hl_pb.flip ‹IsProper f₂.left›
  have hr_prop : IsProper r.left :=
    IsProper.isStableUnderBaseChange.of_isPullback hr_pb.flip ‹IsProper f₁.left›
  rw [hfac, Over.comp_left]
  exact MorphismProperty.comp_mem _ l.left r.left hl_prop hr_prop

/-- Any finite product morphism `Limits.Pi.map f` in `Over S` of proper morphisms over `S` is
proper. -/
theorem isProper_pi_map {S : Scheme.{u}} :
    ∀ (n : ℕ) {X Y : Fin n → Over S} (f : ∀ i : Fin n, X i ⟶ Y i)
      [∀ i, IsProper (f i).left],
      IsProper (Limits.Pi.map f).left
  | 0, X, Y, f, _ => by
    let t := Over.mk (𝟙 S)
    have hX : IsTerminal (∏ᶜ X) :=
      IsTerminal.ofUniqueHom (fun Z ↦ Limits.Pi.lift fun i ↦ i.elim0) fun Z m ↦ by
        apply Limits.Pi.hom_ext; intro i; exact i.elim0
    have hY : IsTerminal (∏ᶜ Y) :=
      IsTerminal.ofUniqueHom (fun Z ↦ Limits.Pi.lift fun i ↦ i.elim0) fun Z m ↦ by
        apply Limits.Pi.hom_ext; intro i; exact i.elim0
    let eX : (∏ᶜ X) ≅ t := hX.uniqueUpToIso Over.mkIdTerminal
    let eY : (∏ᶜ Y) ≅ t := hY.uniqueUpToIso Over.mkIdTerminal
    have hcomp : Limits.Pi.map f = eX.hom ≫ eY.inv := by
      apply Limits.Pi.hom_ext; intro i; exact i.elim0
    rw [hcomp, Over.comp_left]
    have _ : IsIso eX.hom.left := (Over.forget S).map_isIso eX.hom
    have _ : IsIso eY.inv.left := (Over.forget S).map_isIso eY.inv
    infer_instance
  | n + 1, X, Y, f, hf => by
    let X₀ := fun i : Fin n ↦ X i.castSucc
    let Y₀ := fun i : Fin n ↦ Y i.castSucc
    let f₀ : ∀ i : Fin n, X₀ i ⟶ Y₀ i := fun i ↦ f i.castSucc
    have _ : IsProper (Limits.Pi.map f₀).left := isProper_pi_map n f₀
    have _ : IsProper (f (Fin.last n)).left := hf (Fin.last n)
    have _ : IsProper (Limits.prod.map (Limits.Pi.map f₀) (f (Fin.last n))).left :=
      isProper_prod_map (Limits.Pi.map f₀) (f (Fin.last n))
    let splitX : (∏ᶜ X) ≅ Limits.prod (∏ᶜ X₀) (X (Fin.last n)) :=
      { hom := Limits.prod.lift (Limits.Pi.lift fun i ↦ Limits.Pi.π X i.castSucc)
          (Limits.Pi.π X (Fin.last n))
        inv := Limits.Pi.lift
          (Fin.lastCases Limits.prod.snd fun i ↦ Limits.prod.fst ≫ Limits.Pi.π X₀ i)
        hom_inv_id := by
          apply Limits.Pi.hom_ext
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [X₀]
        inv_hom_id := by
          apply Limits.prod.hom_ext
          · apply Limits.Pi.hom_ext; intro j; simp [X₀]
          · simp }
    let splitY : (∏ᶜ Y) ≅ Limits.prod (∏ᶜ Y₀) (Y (Fin.last n)) :=
      { hom := Limits.prod.lift (Limits.Pi.lift fun i ↦ Limits.Pi.π Y i.castSucc)
          (Limits.Pi.π Y (Fin.last n))
        inv := Limits.Pi.lift
          (Fin.lastCases Limits.prod.snd fun i ↦ Limits.prod.fst ≫ Limits.Pi.π Y₀ i)
        hom_inv_id := by
          apply Limits.Pi.hom_ext
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Y₀]
        inv_hom_id := by
          apply Limits.prod.hom_ext
          · apply Limits.Pi.hom_ext; intro j; simp [Y₀]
          · simp }
    have hfac : Limits.Pi.map f =
        splitX.hom ≫ Limits.prod.map (Limits.Pi.map f₀) (f (Fin.last n)) ≫ splitY.inv := by
      apply Limits.Pi.hom_ext
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [splitX, splitY, f₀, Y₀]
      · simp [splitX, splitY, f₀, X₀, Y₀]
    rw [hfac, Over.comp_left, Over.comp_left]
    have _ : IsIso splitX.hom := ⟨⟨splitX.inv, splitX.hom_inv_id, splitX.inv_hom_id⟩⟩
    have _ : IsIso splitY.inv := ⟨⟨splitY.hom, splitY.inv_hom_id, splitY.hom_inv_id⟩⟩
    have _ : IsIso splitX.hom.left := (Over.forget S).map_isIso splitX.hom
    have _ : IsIso splitY.inv.left := (Over.forget S).map_isIso splitY.inv
    infer_instance

end ProperProduct

/-! ### Section 2: Split Finite Cover Representability for Arbitrary `n : ℕ` -/

section SplitFin

private def splitFinOpenCover {A : CommRingCat.{u}} {W : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) :
    (pullback q (Spec.algebraMap A (Fin n → A)) : Scheme.{u}).OpenCover where
  I₀ := ULift.{u} (Fin n)
  X _ := W
  f i := pullbackSpecPiIncl q n i.down
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun z ↦ by
      obtain ⟨i, w, hw⟩ := pullbackSpecPiIncl_jointlySurjective q n z
      exact ⟨⟨i⟩, w, hw⟩, fun _ ↦ inferInstance⟩

private def glueSplitFin {A : CommRingCat.{u}} {W Y : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) (f : Fin n → (W ⟶ Y)) :
    pullback q (Spec.algebraMap A (Fin n → A)) ⟶ Y :=
  (splitFinOpenCover q n).glueMorphisms (fun i ↦ f i.down) (fun i j ↦ by
    let 𝒰 := splitFinOpenCover q n
    by_cases hij : i = j
    · subst hij
      have hEq : pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd (𝒰.f i) (𝒰.f i) :=
        (cancel_mono (𝒰.f i)).mp pullback.condition
      rw [hEq]
    · have hempty : IsEmpty (pullback (𝒰.f i) (𝒰.f j) : Scheme.{u}) := ⟨fun z ↦ by
        let P : Scheme.{u} := pullback (𝒰.f i) (𝒰.f j)
        let Q : Scheme.{u} := pullback q (Spec.algebraMap A (Fin n → A))
        have h := congrArg (fun (g : P ⟶ Q) ↦ g z)
          (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j))
        simp only [Scheme.Hom.comp_apply] at h
        exact pullbackSpecPiIncl_disjoint q n (fun h' ↦ hij (congrArg ULift.up h')) _ _ h⟩
      exact Scheme.hom_ext_of_forall _ _ fun z ↦ hempty.elim z)

@[reassoc (attr := simp)]
private lemma pullbackSpecPiIncl_comp_glueSplitFin {A : CommRingCat.{u}} {W Y : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) (f : Fin n → (W ⟶ Y)) (i : Fin n) :
    pullbackSpecPiIncl q n i ≫ glueSplitFin q n f = f i :=
  (splitFinOpenCover q n).ι_glueMorphisms _ _ ⟨i⟩

private lemma glueSplitFin_hom_ext {A : CommRingCat.{u}} {W Y : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) {g₁ g₂ : pullback q (Spec.algebraMap A (Fin n → A)) ⟶ Y}
    (h : ∀ i : Fin n, pullbackSpecPiIncl q n i ≫ g₁ = pullbackSpecPiIncl q n i ≫ g₂) :
    g₁ = g₂ :=
  (splitFinOpenCover q n).hom_ext _ _ fun ⟨i⟩ ↦ h i

private def splitFinProdInvComponent {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T ⟶ X') (i : Fin n) :
    T ⟶ (Over.pullback (specPiEval A n i)).obj X' :=
  Over.homMk
    (pullback.lift (pullbackSpecPiIncl T.hom n i ≫ v.left) T.hom (by
      have hv : v.left ≫ X'.hom =
          pullback.snd T.hom (Spec.algebraMap A (Fin n → A)) := Over.w v
      rw [Category.assoc, hv, pullbackSpecPiIncl_snd]))
    (by simp)

@[simp]
private lemma splitFinProdInvComponent_left {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T ⟶ X') (i : Fin n) :
    (splitFinProdInvComponent n X' T v i).left =
      pullback.lift (pullbackSpecPiIncl T.hom n i ≫ v.left) T.hom (by
        have hv : v.left ≫ X'.hom =
            pullback.snd T.hom (Spec.algebraMap A (Fin n → A)) := Over.w v
        rw [Category.assoc, hv, pullbackSpecPiIncl_snd]) :=
  rfl

private def splitFinProdInv {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T ⟶ X') :
    T ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X' :=
  Limits.Pi.lift (splitFinProdInvComponent n X' T v)

@[simp]
private lemma splitFinProdInv_comp_pi {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T ⟶ X') (i : Fin n) :
    splitFinProdInv n X' T v ≫
        Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj X') i =
      splitFinProdInvComponent n X' T v i :=
  Limits.Pi.lift_comp_π _ i

private def splitFinProdHomLeft {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (u : T ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') :
    pullback T.hom (Spec.algebraMap A (Fin n → A)) ⟶ X'.left :=
  glueSplitFin T.hom n fun i ↦
    (u ≫ Limits.Pi.π _ i).left ≫ pullback.fst X'.hom (specPiEval A n i)

private lemma pullbackSpecPiIncl_splitFinProdHomLeft {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (u : T ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') (i : Fin n) :
    pullbackSpecPiIncl T.hom n i ≫ splitFinProdHomLeft n X' T u =
      (u ≫ Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj X') i).left ≫
        pullback.fst X'.hom (specPiEval A n i) :=
  pullbackSpecPiIncl_comp_glueSplitFin T.hom n _ i

private def splitFinProdHom {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (u : T ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') :
    (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T ⟶ X' :=
  Over.homMk (splitFinProdHomLeft n X' T u) (by
    apply glueSplitFin_hom_ext T.hom n
    intro i
    rw [← Category.assoc, pullbackSpecPiIncl_splitFinProdHomLeft, Category.assoc,
      pullback.condition, ← Category.assoc]
    have hw := Over.w (u ≫ Limits.Pi.π _ i)
    change (u ≫ Limits.Pi.π _ i).left ≫ pullback.snd X'.hom (specPiEval A n i) = T.hom at hw
    rw [hw]
    exact (pullbackSpecPiIncl_snd T.hom n i).symm)

@[simp]
private lemma splitFinProdHom_left {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : Over (Spec A))
    (u : T ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') :
    (splitFinProdHom n X' T u).left = splitFinProdHomLeft n X' T u :=
  rfl

private lemma splitFinProdHom_natural {A : CommRingCat.{u}} (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) {T₁ T₂ : Over (Spec A)} (φ : T₂ ⟶ T₁)
    (u : T₁ ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') :
    splitFinProdHom n X' T₂ (φ ≫ u) =
      (Over.pullback (Spec.algebraMap A (Fin n → A))).map φ ≫ splitFinProdHom n X' T₁ u := by
  apply Over.OverMorphism.ext
  apply glueSplitFin_hom_ext T₂.hom n
  intro i
  have hcomm : pullbackSpecPiIncl T₂.hom n i ≫
        ((Over.pullback (Spec.algebraMap A (Fin n → A))).map φ).left =
      φ.left ≫ pullbackSpecPiIncl T₁.hom n i := by
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      rw [pullbackSpecPiIncl_fst_assoc, pullbackSpecPiIncl_fst, Category.comp_id]
    · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_snd]
      rw [pullbackSpecPiIncl_snd, pullbackSpecPiIncl_snd, Over.w_assoc]
  rw [splitFinProdHom_left, pullbackSpecPiIncl_splitFinProdHomLeft]
  conv_rhs =>
    rw [Over.comp_left, splitFinProdHom_left, reassoc_of% hcomm,
      pullbackSpecPiIncl_splitFinProdHomLeft]
  simp only [Over.comp_left, Category.assoc]

/-- Component isomorphism for `weilRestrictionSplitFinIso` at `T : (Over (Spec A))ᵒᵖ`. -/
def weilRestrictionSplitFinIsoApp (A : CommRingCat.{u}) (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : (Over (Spec A))ᵒᵖ) :
    (yoneda.obj (∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X')).obj T ≅
      (weilRestrictionSchemeFunctor (Spec.algebraMap A (Fin n → A)) X').obj T where
  hom := TypeCat.ofHom (splitFinProdHom n X' T.unop)
  inv := TypeCat.ofHom (splitFinProdInv n X' T.unop)
  hom_inv_id := by
    ext (u : T.unop ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X')
    apply Limits.Pi.hom_ext
    intro i
    apply Over.OverMorphism.ext
    change (splitFinProdInv n X' T.unop (splitFinProdHom n X' T.unop u) ≫ Limits.Pi.π _ i).left =
      (u ≫ Limits.Pi.π _ i).left
    rw [splitFinProdInv_comp_pi, splitFinProdInvComponent_left]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, splitFinProdHom_left, pullbackSpecPiIncl_splitFinProdHomLeft]
    · rw [pullback.lift_snd]
      exact (Over.w (u ≫ Limits.Pi.π _ i)).symm
  inv_hom_id := by
    ext (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T.unop ⟶ X')
    apply Over.OverMorphism.ext
    change (splitFinProdHom n X' T.unop (splitFinProdInv n X' T.unop v)).left = v.left
    apply glueSplitFin_hom_ext T.unop.hom n
    intro i
    rw [splitFinProdHom_left, pullbackSpecPiIncl_splitFinProdHomLeft, splitFinProdInv_comp_pi,
      splitFinProdInvComponent_left, pullback.lift_fst]

/-- For any commutative ring `A`, natural number `n`, and `X' : Over (Spec (.of (Fin n → A)))`,
the finite product `∏ᶜ i : Fin n, (Over.pullback (specPiEval A n i)).obj X'` in `Over (Spec A)`
represents the Weil restriction of `X'` along `Spec (Fin n → A) ⟶ Spec A`. -/
def weilRestrictionSplitFinIso (A : CommRingCat.{u}) (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) :
    yoneda.obj (∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') ≅
      weilRestrictionSchemeFunctor (Spec.algebraMap A (Fin n → A)) X' :=
  NatIso.ofComponents (weilRestrictionSplitFinIsoApp A n X') (fun {T₁ T₂} φ ↦ by
    ext (u : T₁.unop ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X')
    exact splitFinProdHom_natural n X' φ.unop u)

private lemma weilRestrictionSplitFinIso_hom_app (A : CommRingCat.{u}) (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : (Over (Spec A))ᵒᵖ)
    (u : T.unop ⟶ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X') :
    (weilRestrictionSplitFinIso A n X').hom.app T u = splitFinProdHom n X' T.unop u :=
  rfl

private lemma weilRestrictionSplitFinIso_inv_app (A : CommRingCat.{u}) (n : ℕ)
    (X' : Over (Spec (.of (Fin n → A)))) (T : (Over (Spec A))ᵒᵖ)
    (v : (Over.pullback (Spec.algebraMap A (Fin n → A))).obj T.unop ⟶ X') :
    (weilRestrictionSplitFinIso A n X').inv.app T v = splitFinProdInv n X' T.unop v :=
  rfl

private lemma weilRestrictionMap_splitFin_comp_pi (A : CommRingCat.{u}) (n : ℕ)
    {X' Y' : Over (Spec (.of (Fin n → A)))} (f' : X' ⟶ Y')
    (T : Over (Spec A))
    (u : T ⟶ ∏ᶜ fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj X') (i : Fin n) :
    ((u ≫ weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
        (weilRestrictionSplitFinIso A n Y') f') ≫
      Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj Y') i).left =
    ((u ≫ Limits.Pi.map fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).map f') ≫
      Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj Y') i).left := by
  have hcomp : splitFinProdHom n Y' T (u ≫
        weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
          (weilRestrictionSplitFinIso A n Y') f') =
      splitFinProdHom n X' T u ≫ f' :=
    weilRestrictionMapOfIso_comp_app
      (weilRestrictionSplitFinIso A n X') (weilRestrictionSplitFinIso A n Y') f' u
  have hcancel : splitFinProdInv n Y' T (splitFinProdHom n Y' T (u ≫
        weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
          (weilRestrictionSplitFinIso A n Y') f')) =
      u ≫ weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
        (weilRestrictionSplitFinIso A n Y') f' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (weilRestrictionSplitFinIso A n Y').hom_inv_id (op T)) _
  have hlhs : u ≫ weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
        (weilRestrictionSplitFinIso A n Y') f' =
      splitFinProdInv n Y' T (splitFinProdHom n X' T u ≫ f') :=
    hcancel.symm.trans (congrArg (splitFinProdInv n Y' T) hcomp)
  have hpi : Limits.Pi.map (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).map f') ≫
      Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj Y') i =
      Limits.Pi.π (fun j : Fin n ↦ (Over.pullback (specPiEval A n j)).obj X') i ≫
        (Over.pullback (specPiEval A n i)).map f' :=
    Limits.Pi.map_π _ i
  rw [hlhs, splitFinProdInv_comp_pi, Category.assoc, hpi, ← Category.assoc,
    splitFinProdInvComponent_left]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Over.comp_left, ← Category.assoc, splitFinProdHom_left,
      pullbackSpecPiIncl_splitFinProdHomLeft, Category.assoc]
    conv_rhs =>
      simp only [Over.comp_left, Over.pullback_map_left, pullback.lift_fst, Category.assoc]
    simp only [Over.comp_left, Category.assoc]
  · rw [pullback.lift_snd]
    have hw := Over.w ((u ≫ Limits.Pi.π (fun j : Fin n ↦
        (Over.pullback (specPiEval A n j)).obj X') i) ≫
      (Over.pullback (specPiEval A n i)).map f')
    rw [Over.comp_left] at hw
    exact hw.symm

lemma weilRestrictionMapOfIso_splitFin (A : CommRingCat.{u}) (n : ℕ)
    {X' Y' : Over (Spec (.of (Fin n → A)))} (f' : X' ⟶ Y') :
    weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X')
      (weilRestrictionSplitFinIso A n Y') f' =
      Limits.Pi.map fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).map f' := by
  apply Limits.Pi.hom_ext
  intro i
  apply Over.OverMorphism.ext
  simpa using weilRestrictionMap_splitFin_comp_pi A n f' _ (𝟙 _) i

end SplitFin

/-! ### Section 3: Properness of Weil Restriction along Finite Étale Morphisms -/

section WeilRestrictionProper

private lemma weilRestrictionMapOfIso_baseChange {S S' T : Scheme.{u}} {p : S' ⟶ S} (q : T ⟶ S)
    {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') :
    weilRestrictionMapOfIso (weilRestrictionBaseChangeIsoOfIso q eX)
      (weilRestrictionBaseChangeIsoOfIso q eY)
        ((Over.pullback (pullback.snd q p)).map f') =
      (Over.pullback q).map (weilRestrictionMapOfIso eX eY f') := by
  apply yoneda.map_injective
  ext U (u : U.unop ⟶ (Over.pullback q).obj X)
  apply Over.OverMorphism.ext
  have h1 : (weilRestrictionBaseChangeIsoOfIso q eY).hom.app U
      (u ≫ weilRestrictionMapOfIso (weilRestrictionBaseChangeIsoOfIso q eX)
        (weilRestrictionBaseChangeIsoOfIso q eY) ((Over.pullback (pullback.snd q p)).map f')) =
      (weilRestrictionBaseChangeIsoOfIso q eX).hom.app U u ≫
        (Over.pullback (pullback.snd q p)).map f' :=
    weilRestrictionMapOfIso_comp_app _ _ _ u
  have h2 : (weilRestrictionBaseChangeIsoOfIso q eY).hom.app U
      (u ≫ (Over.pullback q).map (weilRestrictionMapOfIso eX eY f')) =
      (weilRestrictionBaseChangeIsoOfIso q eX).hom.app U u ≫
        (Over.pullback (pullback.snd q p)).map f' := by
    let adjU := (Over.mapPullbackAdj q).homEquiv U.unop
    let v : (Over.map q).obj U.unop ⟶ X := (adjU X).symm u
    have hv : ((Over.mapPullbackAdj q).homEquiv U.unop Y).symm
          (u ≫ (Over.pullback q).map (weilRestrictionMapOfIso eX eY f')) =
        v ≫ weilRestrictionMapOfIso eX eY f' :=
      (Over.mapPullbackAdj q).homEquiv_naturality_right_symm u (weilRestrictionMapOfIso eX eY f')
    let isoObj :
        (Over.pullback p).obj ((Over.map q).obj U.unop) ≅
          (Over.map (pullback.snd q p)).obj ((Over.pullback (pullback.fst q p)).obj U.unop) :=
      Over.isoMk (pullbackRightPullbackFstIso q p U.unop.hom).symm
        (by simp [pullbackRightPullbackFstIso_inv_snd_snd])
    have happ : ∀ {Z' : Over S'} {Z : Over S}
        (eZ : yoneda.obj Z ≅ weilRestrictionSchemeFunctor p Z')
        (w : U.unop ⟶ (Over.pullback q).obj Z),
        (weilRestrictionBaseChangeIsoOfIso q eZ).hom.app U w =
          (Over.mapPullbackAdj (pullback.snd q p)).homEquiv
            ((Over.pullback (pullback.fst q p)).obj U.unop) Z'
            (isoObj.inv ≫ eZ.hom.app (op ((Over.map q).obj U.unop)) ((adjU Z).symm w)) :=
      fun eZ w ↦ weilRestrictionBaseChangeIsoOfIso_hom_app q eZ U w
    rw [happ eY _, happ eX u, hv, weilRestrictionMapOfIso_comp_app eX eY f' v]
    have hnatL : isoObj.inv ≫ (eX.hom.app (op ((Over.map q).obj U.unop)) v ≫ f') =
        (isoObj.inv ≫ eX.hom.app (op ((Over.map q).obj U.unop)) v) ≫ f' :=
      (Category.assoc _ _ _).symm
    rw [hnatL]
    exact (Over.mapPullbackAdj (pullback.snd q p)).homEquiv_naturality_right
      (isoObj.inv ≫ eX.hom.app (op ((Over.map q).obj U.unop)) v) f'
  have heq := congrArg ((weilRestrictionBaseChangeIsoOfIso q eY).inv.app U) (h1.trans h2.symm)
  have hi1 : (weilRestrictionBaseChangeIsoOfIso q eY).inv.app U
      ((weilRestrictionBaseChangeIsoOfIso q eY).hom.app U
        (u ≫ weilRestrictionMapOfIso (weilRestrictionBaseChangeIsoOfIso q eX)
          (weilRestrictionBaseChangeIsoOfIso q eY) ((Over.pullback (pullback.snd q p)).map f'))) =
      u ≫ weilRestrictionMapOfIso (weilRestrictionBaseChangeIsoOfIso q eX)
        (weilRestrictionBaseChangeIsoOfIso q eY) ((Over.pullback (pullback.snd q p)).map f') :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (weilRestrictionBaseChangeIsoOfIso q eY).hom_inv_id U) _
  have hi2 : (weilRestrictionBaseChangeIsoOfIso q eY).inv.app U
      ((weilRestrictionBaseChangeIsoOfIso q eY).hom.app U
        (u ≫ (Over.pullback q).map (weilRestrictionMapOfIso eX eY f'))) =
      u ≫ (Over.pullback q).map (weilRestrictionMapOfIso eX eY f') :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (weilRestrictionBaseChangeIsoOfIso q eY).hom_inv_id U) _
  exact congrArg Over.Hom.left (hi1.symm.trans (heq.trans hi2))

private lemma isPullback_over_pullback_map {S₁ S₂ : Scheme.{u}} (q : S₁ ⟶ S₂)
    {X' Y' : Over S₂} (f' : X' ⟶ Y') :
    IsPullback ((Over.pullback q).map f').left (pullback.fst X'.hom q)
      (pullback.fst Y'.hom q) f'.left := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk ((Over.pullback q).map f').left (pullback.fst X'.hom q)
      (by simp [Over.pullback_map_left])) fun s ↦ ?_)
  dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd]
  refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd Y'.hom q) (by
    rw [← Over.w f', ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
      Category.assoc]),
    by
      apply pullback.hom_ext
      · simpa [Over.pullback_map_left] using s.condition.symm
      · simp [Over.pullback_map_left],
    by simp, ?_⟩
  intro l hl1 hl2
  apply pullback.hom_ext
  · simpa using hl2
  · simpa [Over.pullback_map_left] using congrArg (· ≫ pullback.snd Y'.hom q) hl1

private lemma isProper_over_pullback_map {S₁ S₂ : Scheme.{u}} (q : S₁ ⟶ S₂)
    {X' Y' : Over S₂} (f' : X' ⟶ Y') [IsProper f'.left] :
    IsProper ((Over.pullback q).map f').left :=
  IsProper.isStableUnderBaseChange.of_isPullback
    (isPullback_over_pullback_map q f').flip ‹IsProper f'.left›

private lemma isProper_weilRestrictionMap_of_splitIso {S' : Scheme.{u}} {A : CommRingCat.{u}}
    {p : S' ⟶ Spec A} {X' Y' : Over S'} {X Y : Over (Spec A)}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') [IsProper f'.left] {n : ℕ}
    (eSplit : Over.mk p ≅ Over.mk (Spec.algebraMap A (Fin n → A))) :
    IsProper (weilRestrictionMapOfIso eX eY f').left := by
  let pFin : Spec (.of (Fin n → A)) ⟶ Spec A := Spec.algebraMap A (Fin n → A)
  let hS'_iso : S' ≅ Spec (.of (Fin n → A)) := (Over.forget (Spec A)).mapIso eSplit
  have heSplitW : hS'_iso.hom ≫ pFin = p := Over.w eSplit.hom
  have heSplitInvW : hS'_iso.inv ≫ p = pFin := Over.w eSplit.inv
  let X'' : Over (Spec (.of (Fin n → A))) := (Over.map hS'_iso.hom).obj X'
  let Y'' : Over (Spec (.of (Fin n → A))) := (Over.map hS'_iso.hom).obj Y'
  let f'' : X'' ⟶ Y'' := (Over.map hS'_iso.hom).map f'
  have hf'' : IsProper f''.left := ‹IsProper f'.left›
  let pbIso (T : Over (Spec A)) :
      (Over.pullback pFin).obj T ≅ (Over.map hS'_iso.hom).obj ((Over.pullback p).obj T) :=
    Over.isoMk
      { hom := pullback.map T.hom pFin T.hom p (𝟙 T.left) hS'_iso.inv (𝟙 (Spec A))
          (by simp) (by simp [heSplitInvW])
        inv := pullback.map T.hom p T.hom pFin (𝟙 T.left) hS'_iso.hom (𝟙 (Spec A))
          (by simp) (by simp [heSplitW])
        hom_inv_id := by apply pullback.hom_ext <;> simp [hS'_iso]
        inv_hom_id := by apply pullback.hom_ext <;> simp [hS'_iso] }
      (by simp)
  have pbIso_naturality {T₁ T₂ : Over (Spec A)} (φ : T₁ ⟶ T₂) :
      (Over.pullback pFin).map φ ≫ (pbIso T₂).hom =
        (pbIso T₁).hom ≫ (Over.map hS'_iso.hom).map ((Over.pullback p).map φ) := by
    ext; apply pullback.hom_ext <;> simp [pbIso]
  let wrTransport (Z' : Over S') :
      weilRestrictionSchemeFunctor p Z' ≅
        weilRestrictionSchemeFunctor pFin ((Over.map hS'_iso.hom).obj Z') :=
    NatIso.ofComponents
      (fun T ↦
        { hom := TypeCat.ofHom fun (u : (Over.pullback p).obj T.unop ⟶ Z') ↦
            (pbIso T.unop).hom ≫ (Over.map hS'_iso.hom).map u
          inv := TypeCat.ofHom fun (v : (Over.pullback pFin).obj T.unop ⟶
              (Over.map hS'_iso.hom).obj Z') ↦
            Over.homMk ((pbIso T.unop).inv.left ≫ v.left) (by
              have hv := Over.w v
              change v.left ≫ Z'.hom ≫ hS'_iso.hom = pullback.snd T.unop.hom pFin at hv
              have hpb : (pbIso T.unop).inv.left ≫ pullback.snd T.unop.hom pFin =
                  pullback.snd T.unop.hom p ≫ hS'_iso.hom := by
                change pullback.map T.unop.hom p T.unop.hom pFin (𝟙 T.unop.left) hS'_iso.hom
                  (𝟙 (Spec A)) (by simp) (by simp [heSplitW]) ≫
                  pullback.snd T.unop.hom pFin = _
                simp
              have h1 := congrArg (· ≫ hS'_iso.inv) (by
                calc ((pbIso T.unop).inv.left ≫ v.left) ≫ Z'.hom ≫ hS'_iso.hom
                    = (pbIso T.unop).inv.left ≫ (v.left ≫ Z'.hom ≫ hS'_iso.hom) :=
                      (Category.assoc _ _ _).symm
                  _ = (pbIso T.unop).inv.left ≫ pullback.snd T.unop.hom pFin := by rw [hv]
                  _ = pullback.snd T.unop.hom p ≫ hS'_iso.hom := hpb)
              simpa [Category.assoc, hS'_iso] using h1)
          hom_inv_id := by
            ext u
            apply Over.OverMorphism.ext
            change (pbIso T.unop).inv.left ≫ (pbIso T.unop).hom.left ≫ u.left = u.left
            rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
              Category.id_comp]
          inv_hom_id := by
            ext v
            apply Over.OverMorphism.ext
            change (pbIso T.unop).hom.left ≫ (pbIso T.unop).inv.left ≫ v.left = v.left
            rw [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
              Category.id_comp] })
      (fun {T₁ T₂} φ ↦ by
        ext u
        apply Over.OverMorphism.ext
        have hn := congrArg Over.Hom.left (pbIso_naturality φ.unop)
        exact congrArg (· ≫ u.left) hn.symm)
  let eX'' : yoneda.obj X ≅ weilRestrictionSchemeFunctor pFin X'' :=
    eX ≪≫ wrTransport X'
  let eY'' : yoneda.obj Y ≅ weilRestrictionSchemeFunctor pFin Y'' :=
    eY ≪≫ wrTransport Y'
  have heq : weilRestrictionMapOfIso eX eY f' = weilRestrictionMapOfIso eX'' eY'' f'' := by
    apply yoneda.map_injective
    rw [yoneda_map_weilRestrictionMapOfIso, yoneda_map_weilRestrictionMapOfIso]
    simp only [eX'', eY'', Iso.trans_hom, Iso.trans_inv, Category.assoc]
    congr 1
    have hnat : presheafWeilRestrictionMap p (yoneda.map f') ≫ (wrTransport Y').hom =
        (wrTransport X').hom ≫ presheafWeilRestrictionMap pFin (yoneda.map f'') := by
      ext T u
      apply Over.OverMorphism.ext
      simp [wrTransport, f'']
    calc presheafWeilRestrictionMap p (yoneda.map f') ≫ eY.inv
        = (presheafWeilRestrictionMap p (yoneda.map f') ≫ (wrTransport Y').hom) ≫
            (wrTransport Y').inv ≫ eY.inv := by simp [Category.assoc]
      _ = ((wrTransport X').hom ≫ presheafWeilRestrictionMap pFin (yoneda.map f'')) ≫
            (wrTransport Y').inv ≫ eY.inv := by rw [hnat]
      _ = (wrTransport X').hom ≫ presheafWeilRestrictionMap pFin (yoneda.map f'') ≫
            (wrTransport Y').inv ≫ eY.inv := by simp [Category.assoc]
  let isoX : X ≅ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj X'' :=
    yoneda.preimageIso (eX'' ≪≫ (weilRestrictionSplitFinIso A n X'').symm)
  let isoY : Y ≅ ∏ᶜ fun i : Fin n ↦ (Over.pullback (specPiEval A n i)).obj Y'' :=
    yoneda.preimageIso (eY'' ≪≫ (weilRestrictionSplitFinIso A n Y'').symm)
  have hfac : weilRestrictionMapOfIso eX'' eY'' f'' =
      isoX.hom ≫ weilRestrictionMapOfIso (weilRestrictionSplitFinIso A n X'')
        (weilRestrictionSplitFinIso A n Y'') f'' ≫ isoY.inv := by
    apply yoneda.map_injective
    have hmapX : yoneda.map isoX.hom = (eX'' ≪≫ (weilRestrictionSplitFinIso A n X'').symm).hom :=
      yoneda.map_preimage _
    have hmapY : yoneda.map isoY.inv = (eY'' ≪≫ (weilRestrictionSplitFinIso A n Y'').symm).inv :=
      yoneda.map_preimage _
    rw [yoneda.map_comp, yoneda.map_comp, yoneda_map_weilRestrictionMapOfIso,
      yoneda_map_weilRestrictionMapOfIso, hmapX, hmapY]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl
  rw [heq, hfac, Over.comp_left, Over.comp_left, weilRestrictionMapOfIso_splitFin]
  have _ : ∀ i : Fin n, IsProper ((Over.pullback (specPiEval A n i)).map f'').left := fun i ↦
    isProper_over_pullback_map (specPiEval A n i) f''
  have hPi : IsProper (Limits.Pi.map fun i : Fin n ↦
      (Over.pullback (specPiEval A n i)).map f'').left := isProper_pi_map n _
  have _ : IsIso isoX.hom.left := (Over.forget (Spec A)).map_isIso isoX.hom
  have _ : IsIso isoY.inv.left := (Over.forget (Spec A)).map_isIso isoY.inv
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
    (MorphismProperty.comp_mem @IsProper _ _ hPi inferInstance)

/-- **Properness of Weil restriction along finite étale morphisms.**
Let `p : S' ⟶ S` be a finite étale morphism of schemes, let `f' : X' ⟶ Y'` be a proper morphism
of `S'`-schemes, and suppose `X` and `Y` represent the Weil restrictions of `X'` and `Y'` along
`p`. Then the induced `S`-morphism `weilRestrictionMapOfIso eX eY f' : X ⟶ Y` is proper. -/
theorem isProper_weilRestrictionMap_of_isFinite_etale {S S' : Scheme.{u}} {p : S' ⟶ S}
    [IsFinite p] [Etale p] {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') [IsProper f'.left] :
    IsProper (weilRestrictionMapOfIso eX eY f').left := by
  let A (s : S) : CommRingCat.{u} := (Scheme.Hom.exists_split_etaleLocally p s).choose
  let g (s : S) : Spec (A s) ⟶ S := (Scheme.Hom.exists_split_etaleLocally p s).choose_spec.choose
  have hg (s : S) := (Scheme.Hom.exists_split_etaleLocally p s).choose_spec.choose_spec
  let U : Scheme.{u} := ∐ fun s : S ↦ Spec (A s)
  let q : U ⟶ S := Sigma.desc g
  have hq_surj : Surjective q := ⟨fun s ↦ by
    obtain ⟨a, ha, _⟩ := (hg s).2
    exact ⟨Sigma.ι (fun t ↦ Spec (A t)) s a,
      by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]; exact ha⟩⟩
  have hq_etale : Etale q := by
    have : IsZariskiLocalAtSource @Etale.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
    exact IsZariskiLocalAtSource.sigmaDesc fun s ↦ (hg s).1
  have hq_flat : Flat q := inferInstance
  have hq_lfp : LocallyOfFinitePresentation q := inferInstance
  let f : X ⟶ Y := weilRestrictionMapOfIso eX eY f'
  have hpbU : IsPullback ((Over.pullback q).map f).left (pullback.fst X.hom q)
      (pullback.fst Y.hom q) f.left :=
    isPullback_over_pullback_map q f
  have hqY_fppf : ((@Surjective.{u} ⊓ @Flat.{u} : MorphismProperty Scheme.{u}) ⊓
      @LocallyOfFinitePresentation.{u}) (pullback.fst Y.hom q) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective.{u} ⊓ @Flat.{u}) ⊓ @LocallyOfFinitePresentation.{u}) hpbU hqY_fppf ?_
  let 𝒰U := sigmaOpenCover (fun s : S ↦ Spec (A s))
  let 𝒰Y := 𝒰U.pullback₁ (pullback.snd Y.hom q)
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) 𝒰Y]
  intro (s : S)
  let gs := g s
  have hfg : IsProper ((Over.pullback gs).map f).left := by
    obtain ⟨_, _, n, ⟨eSplit⟩⟩ := (hg s).2
    have hsplit : Over.mk (pullback.fst gs p) ≅
        Over.mk (Spec.algebraMap (A s) (Fin n → A s)) :=
      (Over.isoMk (pullbackSymmetry gs p) (pullbackSymmetry_hom_comp_snd gs p) :
        Over.mk (pullback.fst gs p) ≅ Over.mk (pullback.snd p gs)) ≪≫ eSplit
    have : IsProper ((Over.pullback (pullback.snd gs p)).map f').left :=
      isProper_over_pullback_map (pullback.snd gs p) f'
    have hres := isProper_weilRestrictionMap_of_splitIso
      (weilRestrictionBaseChangeIsoOfIso gs eX) (weilRestrictionBaseChangeIsoOfIso gs eY)
      ((Over.pullback (pullback.snd gs p)).map f') hsplit
    rwa [weilRestrictionMapOfIso_baseChange gs eX eY f'] at hres
  have hιs : Sigma.ι (fun t : S ↦ Spec (A t)) s ≫ q = gs := Sigma.ι_comp_desc g s
  let eYS : pullback (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≅
      pullback Y.hom gs :=
    { hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst Y.hom q) (pullback.snd _ _) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, hιs])
      inv := pullback.lift
        (pullback.lift (pullback.fst Y.hom gs)
          (pullback.snd Y.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s) (by
            simp only [Category.assoc, hιs, pullback.condition]))
        (pullback.snd Y.hom gs) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;> simp [pullback.condition]
        · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have h𝒰Y_snd_eYS : eYS.hom ≫ pullback.snd Y.hom gs =
      pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) :=
    pullback.lift_snd _ _ _
  have h𝒰Y_fst : eYS.hom ≫ pullback.fst Y.hom gs =
      pullback.fst (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫
        pullback.fst Y.hom q :=
    pullback.lift_fst _ _ _
  have hinv_snd : eYS.inv ≫
      pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) =
      pullback.snd Y.hom gs :=
    pullback.lift_snd _ _ _
  let fYs := pullback.fst (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s)
  have hinv_fst : eYS.inv ≫ fYs ≫ pullback.fst Y.hom q = pullback.fst Y.hom gs := by
    simp [eYS, fYs]
  let liftX : pullback X.hom gs ⟶ pullback ((Over.pullback q).map f).left fYs :=
    pullback.lift
      (pullback.lift (pullback.fst X.hom gs)
        (pullback.snd X.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s) (by
          simp only [Category.assoc, hιs, pullback.condition]))
      (((Over.pullback gs).map f).left ≫ eYS.inv)
      (by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Over.pullback_map_left]
          rw [hinv_fst, pullback.lift_fst]
          simp
        · simp only [Category.assoc, pullback.lift_snd, Over.pullback_map_left]
          have hfYs_snd : fYs ≫ pullback.snd Y.hom q =
              pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫
                Sigma.ι (fun t : S ↦ Spec (A t)) s :=
            pullback.condition
          rw [hfYs_snd, reassoc_of% hinv_snd]
          simp)
  have hliftX_fst : liftX ≫ pullback.fst ((Over.pullback q).map f).left fYs =
      pullback.lift (pullback.fst X.hom gs)
        (pullback.snd X.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s) (by
          simp only [Category.assoc, hιs, pullback.condition]) :=
    pullback.lift_fst _ _ _
  have hliftX_snd : liftX ≫ pullback.snd ((Over.pullback q).map f).left fYs =
      ((Over.pullback gs).map f).left ≫ eYS.inv :=
    pullback.lift_snd _ _ _
  have hc_cond : pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.snd X.hom q =
      pullback.snd ((Over.pullback q).map f).left fYs ≫ eYS.hom ≫
        pullback.snd Y.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s := by
    have hc := congrArg (· ≫ pullback.snd Y.hom q)
      (pullback.condition (f := ((Over.pullback q).map f).left) (g := fYs))
    have h2 : ((Over.pullback q).map f).left ≫ pullback.snd Y.hom q = pullback.snd X.hom q := by
      simp [Over.pullback_map_left]
    have hfYs_snd : fYs ≫ pullback.snd Y.hom q =
        pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫
          Sigma.ι (fun t : S ↦ Spec (A t)) s :=
      pullback.condition
    rw [Category.assoc, h2, Category.assoc, hfYs_snd, ← h𝒰Y_snd_eYS, Category.assoc] at hc
    exact hc
  let liftX_inv : pullback ((Over.pullback q).map f).left fYs ⟶ pullback X.hom gs :=
    pullback.lift
      (pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.fst X.hom q)
      (pullback.snd ((Over.pullback q).map f).left fYs ≫ eYS.hom ≫ pullback.snd Y.hom gs)
      (by
        calc (pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.fst X.hom q) ≫ X.hom
            = pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.fst X.hom q ≫ X.hom :=
                Category.assoc _ _ _
          _ = pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.snd X.hom q ≫ q := by
                rw [pullback.condition]
          _ = (pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.snd X.hom q) ≫ q :=
                (Category.assoc _ _ _).symm
          _ = (pullback.snd ((Over.pullback q).map f).left fYs ≫
                eYS.hom ≫ pullback.snd Y.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫ q := by
                rw [hc_cond]
          _ = (pullback.snd ((Over.pullback q).map f).left fYs ≫ eYS.hom ≫ pullback.snd Y.hom gs) ≫
                gs := by simp only [Category.assoc, hιs])
  have h_inv_comp : liftX_inv ≫ liftX = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hliftX_fst, Category.id_comp]
      apply pullback.hom_ext
      · simp [liftX_inv]
      · simp only [Category.assoc, pullback.lift_snd, liftX_inv]
        have hlift_snd : liftX_inv ≫ pullback.snd X.hom gs =
            pullback.snd ((Over.pullback q).map f).left fYs ≫ eYS.hom ≫ pullback.snd Y.hom gs :=
          pullback.lift_snd _ _ _
        rw [← Category.assoc, hlift_snd, Category.assoc, Category.assoc]
        exact hc_cond.symm
    · rw [Category.assoc, hliftX_snd, Category.id_comp]
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · calc (liftX_inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv) ≫
                  fYs ≫ pullback.fst Y.hom q
              = liftX_inv ≫ ((Over.pullback gs).map f).left ≫
                  eYS.inv ≫ fYs ≫ pullback.fst Y.hom q := by simp only [Category.assoc]
            _ = liftX_inv ≫ ((Over.pullback gs).map f).left ≫ pullback.fst Y.hom gs := by
                  rw [hinv_fst]
            _ = liftX_inv ≫ pullback.fst X.hom gs ≫ f.left := by
                  simp [Over.pullback_map_left]
            _ = (liftX_inv ≫ pullback.fst X.hom gs) ≫ f.left := (Category.assoc _ _ _).symm
            _ = (pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.fst X.hom q) ≫
                  f.left := by simp [liftX_inv]
            _ = pullback.fst ((Over.pullback q).map f).left fYs ≫
                  ((Over.pullback q).map f).left ≫ pullback.fst Y.hom q := by
                  simp [Over.pullback_map_left]
            _ = (pullback.fst ((Over.pullback q).map f).left fYs ≫
                  ((Over.pullback q).map f).left) ≫ pullback.fst Y.hom q :=
                  (Category.assoc _ _ _).symm
            _ = pullback.snd ((Over.pullback q).map f).left fYs ≫
                  fYs ≫ pullback.fst Y.hom q := by
                  rw [pullback.condition, Category.assoc]
        · have hfYs_snd : fYs ≫ pullback.snd Y.hom q =
              pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫
                Sigma.ι (fun t : S ↦ Spec (A t)) s :=
            pullback.condition
          calc (liftX_inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv) ≫
                  fYs ≫ pullback.snd Y.hom q
              = liftX_inv ≫ ((Over.pullback gs).map f).left ≫
                  eYS.inv ≫ pullback.snd (pullback.snd Y.hom q)
                    (Sigma.ι (fun t : S ↦ Spec (A t)) s) ≫
                  Sigma.ι (fun t : S ↦ Spec (A t)) s := by
                  rw [hfYs_snd]; simp only [Category.assoc]
            _ = liftX_inv ≫ ((Over.pullback gs).map f).left ≫
                  pullback.snd Y.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s := by
                  rw [reassoc_of% hinv_snd]
            _ = (liftX_inv ≫ pullback.snd X.hom gs) ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s := by
                  simp only [Over.pullback_map_left, pullback.lift_snd_assoc, Category.assoc]
            _ = pullback.snd ((Over.pullback q).map f).left fYs ≫
                  eYS.hom ≫ pullback.snd Y.hom gs ≫ Sigma.ι (fun t : S ↦ Spec (A t)) s := by
                  simp [liftX_inv, Category.assoc]
            _ = pullback.fst ((Over.pullback q).map f).left fYs ≫ pullback.snd X.hom q :=
                  hc_cond.symm
            _ = pullback.fst ((Over.pullback q).map f).left fYs ≫
                  ((Over.pullback q).map f).left ≫ pullback.snd Y.hom q := by
                  simp [Over.pullback_map_left]
            _ = pullback.snd ((Over.pullback q).map f).left fYs ≫
                  fYs ≫ pullback.snd Y.hom q := by
                  rw [← Category.assoc, pullback.condition, Category.assoc]
      · calc (liftX_inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv) ≫
                pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s)
            = liftX_inv ≫ ((Over.pullback gs).map f).left ≫
                eYS.inv ≫ pullback.snd (pullback.snd Y.hom q)
                  (Sigma.ι (fun t : S ↦ Spec (A t)) s) := by simp only [Category.assoc]
          _ = liftX_inv ≫ ((Over.pullback gs).map f).left ≫ pullback.snd Y.hom gs := by
                rw [hinv_snd]
          _ = liftX_inv ≫ pullback.snd X.hom gs := by simp [Over.pullback_map_left]
          _ = pullback.snd ((Over.pullback q).map f).left fYs ≫
                eYS.hom ≫ pullback.snd Y.hom gs := by simp [liftX_inv]
          _ = pullback.snd ((Over.pullback q).map f).left fYs ≫
                pullback.snd (pullback.snd Y.hom q) (Sigma.ι (fun t : S ↦ Spec (A t)) s) := by
                rw [h𝒰Y_snd_eYS]
  have h_comp_inv : liftX ≫ liftX_inv = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      simp only [liftX_inv, pullback.lift_fst, Category.id_comp]
      rw [← Category.assoc, hliftX_fst, pullback.lift_fst]
    · rw [Category.assoc]
      simp only [liftX_inv, pullback.lift_snd, Category.id_comp]
      rw [← Category.assoc, hliftX_snd, Category.assoc]
      calc ((Over.pullback gs).map f).left ≫ eYS.inv ≫ eYS.hom ≫ pullback.snd Y.hom gs
          = ((Over.pullback gs).map f).left ≫ (eYS.inv ≫ eYS.hom) ≫ pullback.snd Y.hom gs := by
              simp only [Category.assoc]
        _ = ((Over.pullback gs).map f).left ≫ pullback.snd Y.hom gs := by
              rw [Iso.inv_hom_id, Category.id_comp]
        _ = pullback.snd X.hom gs := by simp [Over.pullback_map_left]
  let ePb : pullback X.hom gs ≅ pullback ((Over.pullback q).map f).left fYs :=
    ⟨liftX, liftX_inv, h_comp_inv, h_inv_comp⟩
  have hfac_snd : pullback.snd ((Over.pullback q).map f).left fYs =
      ePb.inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv := by
    change pullback.snd _ _ = liftX_inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv
    calc pullback.snd ((Over.pullback q).map f).left fYs
        = (liftX_inv ≫ liftX) ≫ pullback.snd ((Over.pullback q).map f).left fYs := by
            rw [h_inv_comp, Category.id_comp]
      _ = liftX_inv ≫ liftX ≫ pullback.snd ((Over.pullback q).map f).left fYs :=
            Category.assoc _ _ _
      _ = liftX_inv ≫ ((Over.pullback gs).map f).left ≫ eYS.inv := by rw [hliftX_snd]
  change IsProper (pullback.snd ((Over.pullback q).map f).left fYs)
  rw [hfac_snd]
  have _ : IsProper ((Over.pullback gs).map f).left := hfg
  have _ : IsIso ePb.inv := ⟨⟨ePb.hom, h_inv_comp, h_comp_inv⟩⟩
  have _ : IsIso eYS.inv := ⟨⟨eYS.hom, eYS.inv_hom_id, eYS.hom_inv_id⟩⟩
  have _ : IsProper ePb.inv := inferInstance
  have _ : IsProper eYS.inv := inferInstance
  have _ : IsProper (((Over.pullback gs).map f).left ≫ eYS.inv) := inferInstance
  infer_instance

/-- Corollary: if `p : S' ⟶ S` is finite étale and `X' ⟶ S'` is proper, then any scheme `X`
representing `Res_{S'/S}(X')` is proper over `S`. -/
theorem isProper_hom_of_weilRestriction_isFinite_etale {S S' : Scheme.{u}} {p : S' ⟶ S}
    [IsFinite p] [Etale p] {X' : Over S'} {X : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X') [IsProper X'.hom] :
    IsProper X.hom := by
  let f' : X' ⟶ Over.mk (𝟙 S') := Over.homMk X'.hom (by simp)
  have _ : IsProper f'.left := ‹IsProper X'.hom›
  have h := isProper_weilRestrictionMap_of_isFinite_etale eX
    (weilRestrictionSchemeFunctorTerminalIso p) f'
  rwa [weilRestrictionMapOfIso_to_terminal eX] at h

/-- Concrete non-vacuity witness: over any field `k`, pulling back `Spec (Fin 2 → k) ⟶ Spec k`
along itself yields a proper morphism whose Weil restriction is represented by
`weilRestrictionSplitFinTwoIso` and is proper. -/
theorem isProper_weilRestrictionMap_splitFinTwo_witness (k : Type u) [Field k] :
    let p₂ : Spec (.of (Fin 2 → k)) ⟶ Spec (.of k) := Spec.algebraMap k (Fin 2 → k)
    let X₀ : Over (Spec (.of k)) := Over.mk p₂
    let Y₀ : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
    let f' : (Over.pullback p₂).obj X₀ ⟶ (Over.pullback p₂).obj Y₀ :=
      (Over.pullback p₂).map (Over.homMk p₂ (Category.comp_id p₂))
    IsProper (weilRestrictionMapOfIso
      (weilRestrictionSplitFinTwoIso k X₀)
      (weilRestrictionSplitFinTwoIso k Y₀) f').left := by
  intro p₂ X₀ Y₀ f'
  have hp₂_fin : IsFinite p₂ :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hp₂_et : Etale p₂ :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hf'_prop : IsProper f'.left := by
    have _ : IsProper p₂ := inferInstance
    have hpb : IsPullback f'.left (pullback.fst X₀.hom p₂) (pullback.fst Y₀.hom p₂) p₂ := by
      have hsq : f'.left ≫ pullback.fst Y₀.hom p₂ = pullback.fst X₀.hom p₂ ≫ p₂ := by
        simp [f', X₀, Y₀]
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
      refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd Y₀.hom p₂) (by
        have h1 := s.condition
        simp only [X₀, Y₀, Over.mk_hom] at h1 ⊢
        have h2 : pullback.snd (𝟙 (Spec (.of k))) p₂ ≫ p₂ =
            pullback.fst (𝟙 (Spec (.of k))) p₂ := by
          rw [← pullback.condition, Category.comp_id]
        rw [Category.assoc, h2, h1]), ?_, ?_, ?_⟩
      · apply pullback.hom_ext
        · simp only [PullbackCone.mk_fst, Category.assoc, f', Over.pullback_map_left,
            Over.homMk_left, pullback.lift_fst, pullback.lift_fst_assoc]
          exact s.condition.symm
        · simp [f', X₀, Y₀]
      · simp
      · intro l hl1 hl2
        dsimp only [PullbackCone.mk_pt, Over.pullback_obj_left] at l ⊢
        apply pullback.hom_ext
        · simpa using hl2
        · simpa [f', X₀, Y₀] using congrArg (· ≫ pullback.snd Y₀.hom p₂) hl1
    exact IsProper.isStableUnderBaseChange.of_isPullback hpb.flip inferInstance
  exact isProper_weilRestrictionMap_of_isFinite_etale
    (weilRestrictionSplitFinTwoIso k X₀) (weilRestrictionSplitFinTwoIso k Y₀) f'

end WeilRestrictionProper

end

end AlgebraicGeometry
