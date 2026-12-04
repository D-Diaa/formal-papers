module

public import PaperLib.AlgebraicGeometry.WeilRestriction.OpenLocus
public import Mathlib.AlgebraicGeometry.Sites.Representability

import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# Zariski Sheaf Gluing and Open-Cover Charts for Weil Restrictions

This module establishes the Zariski sheaf property of `totalPresheaf g X'`, relative
representability of `weilRestrictionToTotalPresheaf g j'` as an open immersion of presheaves along
universally closed `g : S' ⟶ S`, Zariski gluing from open-locus covers and affine-open base
covers, and open-cover chart families on `weilRestriction g X'`.

## Main declarations

* `AlgebraicGeometry.totalPresheaf`, `AlgebraicGeometry.isSheaf_totalPresheaf`,
  `AlgebraicGeometry.hasWeilRestriction_of_isRepresentable_totalPresheaf`
* `AlgebraicGeometry.weilRestrictionToTotalPresheaf`,
  `AlgebraicGeometry.isOpenImmersion_presheaf_weilRestrictionToTotalPresheaf`
* `AlgebraicGeometry.hasWeilRestriction_of_openLocus_cover`,
  `AlgebraicGeometry.weilRestriction_iSup_opensRange_eq_top_of_openLocus_cover`,
  `AlgebraicGeometry.hasWeilRestriction_of_affineOpens_baseChange`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### 1. Total Presheaf, Zariski Sheaf Property, and Open Subfunctors -/

section OpenSubfunctors

variable {S' S : Scheme.{u}} (g : S' ⟶ S)

private theorem overPullback_eqToHom_heq {X' : Scheme.{u}} [X'.Over S'] {A B : Over S}
    (h : A = B) (φ : Over.mk (pullback.snd B.hom g) ⟶ X'.asOver S') :
    ((Over.pullback g).map (eqToHom h) ≫ φ) ≍ φ := by
  subst h; simp

/-- Auxiliary presheaf on `Scheme.{u}` pairing a base morphism `t : Y ⟶ S` with a section of
`weilRestrictionPresheaf g X'` over `Over.mk t`. -/
def totalPresheaf (X' : Scheme.{u}) [X'.Over S'] : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj U := Σ (t : U.unop ⟶ S), (weilRestrictionPresheaf g X').obj (op (Over.mk t))
  map {U V} h := TypeCat.ofHom fun p ↦
    ⟨h.unop ≫ p.1,
      (weilRestrictionPresheaf g X').map
        (Over.homMk h.unop rfl : Over.mk (h.unop ≫ p.1) ⟶ Over.mk p.1).op p.2⟩
  map_id U := by
    ext ⟨t, φ⟩
    · exact Category.id_comp t
    · change ((Over.pullback g).map
          (Over.homMk (𝟙 U.unop) rfl : Over.mk (𝟙 U.unop ≫ t) ⟶ Over.mk t) ≫ φ) ≍ φ
      have heq : (Over.homMk (𝟙 U.unop) rfl : Over.mk (𝟙 U.unop ≫ t) ⟶ Over.mk t) =
          eqToHom (congrArg Over.mk (Category.id_comp t)) := Over.OverMorphism.ext (by simp)
      rw [heq]
      exact overPullback_eqToHom_heq g (congrArg Over.mk (Category.id_comp t)) φ
  map_comp {U V W} f₁ f₂ := by
    ext ⟨t, φ⟩
    · exact Category.assoc f₂.unop f₁.unop t
    · let φ' : Over.mk (pullback.snd t g) ⟶ X'.asOver S' := φ
      change ((Over.pullback g).map
          (Over.homMk (f₂.unop ≫ f₁.unop) rfl :
            Over.mk ((f₂.unop ≫ f₁.unop) ≫ t) ⟶ Over.mk t) ≫ φ') ≍
          ((Over.pullback g).map
            (Over.homMk f₂.unop rfl :
              Over.mk (f₂.unop ≫ f₁.unop ≫ t) ⟶ Over.mk (f₁.unop ≫ t)) ≫
            (Over.pullback g).map
              (Over.homMk f₁.unop rfl : Over.mk (f₁.unop ≫ t) ⟶ Over.mk t) ≫ φ')
      have hcomp :
          (Over.homMk (f₂.unop ≫ f₁.unop) rfl :
            Over.mk ((f₂.unop ≫ f₁.unop) ≫ t) ⟶ Over.mk t) =
            eqToHom (congrArg Over.mk (Category.assoc f₂.unop f₁.unop t)) ≫
              (Over.homMk f₂.unop rfl :
                Over.mk (f₂.unop ≫ f₁.unop ≫ t) ⟶ Over.mk (f₁.unop ≫ t)) ≫
              (Over.homMk f₁.unop rfl : Over.mk (f₁.unop ≫ t) ⟶ Over.mk t) :=
        Over.OverMorphism.ext (by simp)
      rw [hcomp, (Over.pullback g).map_comp, (Over.pullback g).map_comp]
      simp only [Category.assoc]
      exact overPullback_eqToHom_heq g (congrArg Over.mk (Category.assoc f₂.unop f₁.unop t)) _

private def wrOf {X' : Scheme.{u}} [X'.Over S'] {T : Over S}
    (φ : (weilRestrictionPresheaf g X').obj (op T)) :
    Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S' := φ

private def wrMk {X' : Scheme.{u}} [X'.Over S'] {T : Over S}
    (φ : Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S') :
    (weilRestrictionPresheaf g X').obj (op T) := φ

private theorem wrOf_wrMk {X' : Scheme.{u}} [X'.Over S'] {T : Over S}
    (φ : Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S') :
    wrOf g (wrMk g φ) = φ := rfl

private theorem wrPresheaf_ext {X' : Scheme.{u}} [X'.Over S'] {T : Over S}
    {φ₁ φ₂ : (weilRestrictionPresheaf g X').obj (op T)}
    (h : wrOf g φ₁ = wrOf g φ₂) : φ₁ = φ₂ := h

private theorem wrPresheaf_map {X' : Scheme.{u}} [X'.Over S'] {T₁ T₂ : Over S}
    (h : T₁ ⟶ T₂) (φ : (weilRestrictionPresheaf g X').obj (op T₂)) :
    wrOf g ((weilRestrictionPresheaf g X').map h.op φ) = (Over.pullback g).map h ≫ wrOf g φ := rfl

private theorem wrPresheafMap_app {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] (T : Over S)
    (φ : (weilRestrictionPresheaf g X₁').obj (op T)) :
    wrOf g ((weilRestrictionPresheafMap g f').app (op T) φ) = wrOf g φ ≫ f'.asOver S' := rfl

private theorem wrMap_counitSection {X' : Scheme.{u}} [X'.Over S'] [HasWeilRestriction g X']
    {T : Over S} (u : T ⟶ (weilRestriction g X').asOver S) :
    wrOf g ((weilRestrictionPresheaf g X').map u.op (weilRestrictionCounitSection g X')) =
      weilRestrictionOverHomEquiv g X' T u :=
  congrArg (wrOf g) (weilRestrictionPresheaf_map_counitSection g X' u)

private def totalFst {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    (p : (totalPresheaf g X').obj (op Y)) : Y ⟶ S := p.1

private def totalSnd {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    (p : (totalPresheaf g X').obj (op Y)) :
    Over.mk (pullback.snd (totalFst g p) g) ⟶ X'.asOver S' := p.2

private def totalMk {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}} (t : Y ⟶ S)
    (φ : Over.mk (pullback.snd t g) ⟶ X'.asOver S') :
    (totalPresheaf g X').obj (op Y) := ⟨t, φ⟩

private theorem totalMk_fst {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}} (t : Y ⟶ S)
    (φ : Over.mk (pullback.snd t g) ⟶ X'.asOver S') :
    totalFst g (totalMk g t φ) = t := rfl

private theorem totalMk_snd {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}} (t : Y ⟶ S)
    (φ : Over.mk (pullback.snd t g) ⟶ X'.asOver S') :
    totalSnd g (totalMk g t φ) = φ := rfl

private theorem totalPresheaf_map_apply {X' : Scheme.{u}} [X'.Over S'] {Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (p : (totalPresheaf g X').obj (op Y)) :
    (totalPresheaf g X').map f.op p =
      totalMk g (f ≫ totalFst g p)
        ((Over.pullback g).map (Over.homMk f rfl :
          Over.mk (f ≫ totalFst g p) ⟶ Over.mk (totalFst g p)) ≫ totalSnd g p) := rfl

private theorem totalPresheaf_ext {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    {p₁ p₂ : (totalPresheaf g X').obj (op Y)} (ht : totalFst g p₁ = totalFst g p₂)
    (hφ : (Over.pullback g).map
      (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, ht]) :
        Over.mk (totalFst g p₁) ⟶ Over.mk (totalFst g p₂)) ≫
        totalSnd g p₂ = totalSnd g p₁) :
    p₁ = p₂ := by
  have hid : (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, ht]) :
      Over.mk (totalFst g p₁) ⟶ Over.mk (totalFst g p₂)) = eqToHom (congrArg Over.mk ht) :=
    Over.OverMorphism.ext (by simp)
  rw [hid] at hφ
  refine Sigma.ext ht ?_
  exact ((overPullback_eqToHom_heq g (congrArg Over.mk ht) (totalSnd g p₂)).symm.trans
    (heq_of_eq hφ)).symm

private theorem totalPresheaf_eq_iff {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    {p₁ p₂ : (totalPresheaf g X').obj (op Y)} :
    p₁ = p₂ ↔ ∃ ht : totalFst g p₁ = totalFst g p₂,
      (Over.pullback g).map
        (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, ht]) :
          Over.mk (totalFst g p₁) ⟶ Over.mk (totalFst g p₂)) ≫
          totalSnd g p₂ = totalSnd g p₁ := by
  refine ⟨fun h ↦ by
    subst h; refine ⟨rfl, ?_⟩
    have hid : (Over.homMk (𝟙 Y) (Category.id_comp (totalFst g p₁)) :
        Over.mk (totalFst g p₁) ⟶ Over.mk (totalFst g p₁)) = 𝟙 _ := Over.OverMorphism.ext rfl
    rw [hid, CategoryTheory.Functor.map_id]; exact Category.id_comp _,
    fun ⟨ht, hφ⟩ ↦ totalPresheaf_ext g ht hφ⟩

private theorem totalPresheaf_map_totalMk {X' : Scheme.{u}} [X'.Over S'] {Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (t : Y ⟶ S) (φ : Over.mk (pullback.snd t g) ⟶ X'.asOver S') :
    (totalPresheaf g X').map f.op (totalMk g t φ) =
      totalMk g (f ≫ t) ((Over.pullback g).map (Over.homMk f rfl :
        Over.mk (f ≫ t) ⟶ Over.mk t) ≫ φ) := rfl

private theorem eq_of_totalMk_eq {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    {t₁ t₂ : Y ⟶ S}
    {φ₁ : Over.mk (pullback.snd t₁ g) ⟶ X'.asOver S'}
    {φ₂ : Over.mk (pullback.snd t₂ g) ⟶ X'.asOver S'}
    (h : totalMk g t₁ φ₁ = totalMk g t₂ φ₂) :
    ∃ ht : t₁ = t₂, (Over.pullback g).map
      (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, ht]) :
        Over.mk t₁ ⟶ Over.mk t₂) ≫ φ₂ = φ₁ :=
  (totalPresheaf_eq_iff g).1 h

private theorem totalMk_eq_of_eq {X' : Scheme.{u}} [X'.Over S'] {Y : Scheme.{u}}
    {t₁ t₂ : Y ⟶ S} (ht : t₁ = t₂)
    {φ₁ : Over.mk (pullback.snd t₁ g) ⟶ X'.asOver S'}
    {φ₂ : Over.mk (pullback.snd t₂ g) ⟶ X'.asOver S'}
    (hφ : (Over.pullback g).map
      (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, ht]) :
        Over.mk t₁ ⟶ Over.mk t₂) ≫ φ₂ = φ₁) :
    totalMk g t₁ φ₁ = totalMk g t₂ φ₂ :=
  totalPresheaf_ext g ht hφ

/-- `totalPresheaf g X'` is a sheaf for the big Zariski topology on `Scheme.{u}`. -/
theorem isSheaf_totalPresheaf (X' : Scheme.{u}) [X'.Over S'] :
    Presieve.IsSheaf Scheme.zariskiTopology (totalPresheaf g X') := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro Y R hR x hx
  obtain ⟨(𝓤 : Y.OpenCover), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hR
  let tLoc (j : 𝓤.I₀) : 𝓤.X j ⟶ S := totalFst g (x (𝓤.f j) (.mk j))
  have htCompat (i j : 𝓤.I₀) :
      pullback.fst (𝓤.f i) (𝓤.f j) ≫ tLoc i = pullback.snd (𝓤.f i) (𝓤.f j) ≫ tLoc j := by
    have hcompat :
        (totalPresheaf g X').map (pullback.fst (𝓤.f i) (𝓤.f j)).op (x (𝓤.f i) (.mk i)) =
          (totalPresheaf g X').map (pullback.snd (𝓤.f i) (𝓤.f j)).op (x (𝓤.f j) (.mk j)) := by
      apply hx
      exact Limits.pullback.condition
    have h1 := congrArg (totalFst g) hcompat
    rwa [totalPresheaf_map_apply, totalPresheaf_map_apply, totalMk_fst, totalMk_fst] at h1
  let t : Y ⟶ S := 𝓤.glueMorphisms tLoc htCompat
  have ht (j : 𝓤.I₀) : 𝓤.f j ≫ t = tLoc j := 𝓤.ι_glueMorphisms tLoc htCompat j
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝓤 t g
  let f𝒱 (j : 𝓤.I₀) : pullback (𝓤.f j ≫ t) g ⟶ pullback t g :=
    ((Over.pullback g).map (Over.homMk (𝓤.f j) rfl : Over.mk (𝓤.f j ≫ t) ⟶ Over.mk t)).left
  let ePull (j : 𝓤.I₀) :=
    (Over.pullback g).map
      (Over.homMk (𝟙 (𝓤.X j)) (by dsimp; rw [Category.id_comp, ht j]) :
        Over.mk (𝓤.f j ≫ t) ⟶ Over.mk (tLoc j))
  let φLoc (j : 𝓤.I₀) : pullback (𝓤.f j ≫ t) g ⟶ X' :=
    (ePull j ≫ totalSnd g (x (𝓤.f j) (.mk j))).left
  have hφCompat (i j : 𝓤.I₀) :
      pullback.fst (f𝒱 i) (f𝒱 j) ≫ φLoc i = pullback.snd (f𝒱 i) (f𝒱 j) ≫ φLoc j := by
    let Q := pullback (f𝒱 i) (f𝒱 j)
    let a₁ : Q ⟶ 𝓤.X i := pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.fst (𝓤.f i ≫ t) g
    let a₂ : Q ⟶ 𝓤.X j := pullback.snd (f𝒱 i) (f𝒱 j) ≫ pullback.fst (𝓤.f j ≫ t) g
    have ha : a₁ ≫ 𝓤.f i = a₂ ≫ 𝓤.f j := by
      have hf₁ : pullback.fst (𝓤.f i ≫ t) g ≫ 𝓤.f i = f𝒱 i ≫ pullback.fst t g :=
        (pullback.lift_fst _ _ _).symm
      have hf₂ : pullback.fst (𝓤.f j ≫ t) g ≫ 𝓤.f j = f𝒱 j ≫ pullback.fst t g :=
        (pullback.lift_fst _ _ _).symm
      calc a₁ ≫ 𝓤.f i
          = pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.fst (𝓤.f i ≫ t) g ≫ 𝓤.f i :=
              Category.assoc _ _ _
        _ = (pullback.fst (f𝒱 i) (f𝒱 j) ≫ f𝒱 i) ≫ pullback.fst t g := by
              rw [hf₁, Category.assoc]
        _ = (pullback.snd (f𝒱 i) (f𝒱 j) ≫ f𝒱 j) ≫ pullback.fst t g := by
              rw [pullback.condition]
        _ = pullback.snd (f𝒱 i) (f𝒱 j) ≫ pullback.fst (𝓤.f j ≫ t) g ≫ 𝓤.f j := by
              rw [Category.assoc, hf₂, ← Category.assoc]
        _ = a₂ ≫ 𝓤.f j := (Category.assoc _ _ _).symm
    have hcompat :
        (totalPresheaf g X').map a₁.op (x (𝓤.f i) (.mk i)) =
          (totalPresheaf g X').map a₂.op (x (𝓤.f j) (.mk j)) := by
      apply hx
      exact ha
    rw [totalPresheaf_map_apply, totalPresheaf_map_apply] at hcompat
    have hfst_compat : a₁ ≫ tLoc i = a₂ ≫ tLoc j := by
      have h1 := congrArg (totalFst g) hcompat
      rwa [totalMk_fst, totalMk_fst] at h1
    obtain ⟨_, hxij⟩ := eq_of_totalMk_eq g hcompat
    let δ : Q ⟶ pullback (a₁ ≫ tLoc i) g :=
      pullback.lift (𝟙 Q) (pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.snd (𝓤.f i ≫ t) g)
        (calc (𝟙 Q) ≫ a₁ ≫ tLoc i
            = pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.fst (𝓤.f i ≫ t) g ≫ (𝓤.f i ≫ t) := by
                rw [Category.id_comp, ← ht i, Category.assoc]
          _ = pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.snd (𝓤.f i ≫ t) g ≫ g := by
                rw [pullback.condition]
          _ = (pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.snd (𝓤.f i ≫ t) g) ≫ g :=
                (Category.assoc _ _ _).symm)
    have hδ₁ : δ ≫ ((Over.pullback g).map
          (Over.homMk a₁ rfl : Over.mk (a₁ ≫ tLoc i) ⟶ Over.mk (tLoc i))).left =
        pullback.fst (f𝒱 i) (f𝒱 j) ≫ (ePull i).left := by
      apply pullback.hom_ext
      · dsimp [δ, ePull, a₁]; simp
      · dsimp [δ, ePull]; simp
    have hδ₂ : δ ≫ ((Over.pullback g).map
          (Over.homMk (𝟙 Q) (by dsimp; rw [Category.id_comp, hfst_compat]) :
            Over.mk (a₁ ≫ tLoc i) ⟶ Over.mk (a₂ ≫ tLoc j))).left ≫
          ((Over.pullback g).map
            (Over.homMk a₂ rfl : Over.mk (a₂ ≫ tLoc j) ⟶ Over.mk (tLoc j))).left =
        pullback.snd (f𝒱 i) (f𝒱 j) ≫ (ePull j).left := by
      have hsnd_eq : pullback.fst (f𝒱 i) (f𝒱 j) ≫ pullback.snd (𝓤.f i ≫ t) g =
          pullback.snd (f𝒱 i) (f𝒱 j) ≫ pullback.snd (𝓤.f j ≫ t) g := by
        have hs₁ : pullback.snd (𝓤.f i ≫ t) g = f𝒱 i ≫ pullback.snd t g :=
          (pullback.lift_snd _ _ _).symm
        have hs₂ : pullback.snd (𝓤.f j ≫ t) g = f𝒱 j ≫ pullback.snd t g :=
          (pullback.lift_snd _ _ _).symm
        rw [hs₁, ← Category.assoc, pullback.condition, Category.assoc, ← hs₂]
      apply pullback.hom_ext
      · dsimp [δ, ePull, a₂]; simp
      · dsimp [δ, ePull]; simp [hsnd_eq]
    have hxijL := congrArg (δ ≫ ·) (congrArg Over.Hom.left hxij)
    simp only [Over.comp_left, ← Category.assoc] at hxijL
    rw [Category.assoc δ, hδ₂, hδ₁, Category.assoc, Category.assoc] at hxijL
    exact hxijL.symm
  let φL : pullback t g ⟶ X' := 𝒱.glueMorphisms φLoc hφCompat
  have h𝒱_ι (j : 𝓤.I₀) : f𝒱 j ≫ φL = φLoc j := 𝒱.ι_glueMorphisms φLoc hφCompat j
  have h𝒱_ext {Z : Scheme.{u}} (a b : pullback t g ⟶ Z)
      (h : ∀ j : 𝓤.I₀, f𝒱 j ≫ a = f𝒱 j ≫ b) : a = b :=
    𝒱.hom_ext a b h
  have hφL_over : φL ≫ (X' ↘ S') = pullback.snd t g := by
    refine h𝒱_ext _ _ fun j ↦ ?_
    rw [← Category.assoc, h𝒱_ι j]
    have hw := Over.w (ePull j ≫ totalSnd g (x (𝓤.f j) (.mk j)))
    have hsnd : f𝒱 j ≫ pullback.snd t g = pullback.snd (𝓤.f j ≫ t) g := pullback.lift_snd _ _ _
    exact hw.trans hsnd.symm
  let φSec : Over.mk (pullback.snd t g) ⟶ X'.asOver S' := Over.homMk φL hφL_over
  refine ⟨totalMk g t φSec, ?_, ?_⟩
  · rintro Z f ⟨j⟩
    rw [totalPresheaf_map_apply]
    refine totalPresheaf_ext g (by rw [totalMk_fst]; exact ht j) ?_
    apply Over.OverMorphism.ext
    rw [totalMk_snd]
    exact (h𝒱_ι j).symm
  · rintro p' h
    have htt' : totalFst g p' = t := by
      refine 𝓤.hom_ext _ _ fun j ↦ ?_
      rw [ht j]
      have h1 := congrArg (totalFst g) (h (𝓤.f j) (.mk j))
      rwa [totalPresheaf_map_apply, totalMk_fst] at h1
    suffices hsymm : totalMk g t φSec = p' from hsymm.symm
    change totalMk g t φSec = totalMk g (totalFst g p') (totalSnd g p')
    refine totalMk_eq_of_eq g htt'.symm ?_
    apply Over.OverMorphism.ext
    refine (h𝒱_ext _ _ fun j ↦ ?_).symm
    have h_ι : f𝒱 j ≫ φSec.left = φLoc j := h𝒱_ι j
    rw [h_ι, Over.comp_left, ← Category.assoc]
    have hj_sec : totalMk g (𝓤.f j ≫ totalFst g p')
          ((Over.pullback g).map (Over.homMk (𝓤.f j) rfl :
            Over.mk (𝓤.f j ≫ totalFst g p') ⟶ Over.mk (totalFst g p')) ≫ totalSnd g p') =
        totalMk g (tLoc j) (totalSnd g (x (𝓤.f j) (.mk j))) := by
      rw [← totalPresheaf_map_apply]
      exact h (𝓤.f j) (.mk j)
    obtain ⟨_, hj⟩ := eq_of_totalMk_eq g hj_sec
    let isoStep : Over.mk (𝓤.f j ≫ t) ⟶ Over.mk (𝓤.f j ≫ totalFst g p') :=
      Over.homMk (𝟙 (𝓤.X j)) (by dsimp; rw [Category.id_comp, htt'.symm])
    have hL :
        isoStep ≫
          (Over.homMk (𝟙 (𝓤.X j)) (by dsimp; rw [Category.id_comp, htt', ht j]) :
            Over.mk (𝓤.f j ≫ totalFst g p') ⟶ Over.mk (tLoc j)) =
          (Over.homMk (𝟙 (𝓤.X j)) (by dsimp; rw [Category.id_comp, ht j]) :
            Over.mk (𝓤.f j ≫ t) ⟶ Over.mk (tLoc j)) :=
      Over.OverMorphism.ext (Category.id_comp _)
    have hR :
        isoStep ≫
          (Over.homMk (𝓤.f j) rfl :
            Over.mk (𝓤.f j ≫ totalFst g p') ⟶ Over.mk (totalFst g p')) =
          (Over.homMk (𝓤.f j) rfl : Over.mk (𝓤.f j ≫ t) ⟶ Over.mk t) ≫
            (Over.homMk (𝟙 Y) (by dsimp; rw [Category.id_comp, htt']) :
              Over.mk t ⟶ Over.mk (totalFst g p')) :=
      Over.OverMorphism.ext (by simp [isoStep])
    have hj' := congrArg ((Over.pullback g).map isoStep ≫ ·) hj
    rw [← Category.assoc, ← (Over.pullback g).map_comp, hL,
      ← Category.assoc, ← (Over.pullback g).map_comp, hR,
      (Over.pullback g).map_comp] at hj'
    have hjL := congrArg Over.Hom.left hj'
    rw [Over.comp_left, Over.comp_left] at hjL
    exact hjL

/-- Representability of `totalPresheaf g X'` on `Scheme.{u}` implies `HasWeilRestriction g X'`. -/
theorem hasWeilRestriction_of_isRepresentable_totalPresheaf {X' : Scheme.{u}} [X'.Over S']
    (hRep : (totalPresheaf g X').IsRepresentable) : HasWeilRestriction g X' := by
  rcases hRep with ⟨W, ⟨rTot⟩⟩
  let e : yoneda.obj W ≅ totalPresheaf g X' := Functor.representableByEquiv rTot
  let u₀ : (totalPresheaf g X').obj (op W) := rTot.homEquiv (𝟙 W)
  have he_app {Y : Scheme.{u}} (f : Y ⟶ W) :
      e.hom.app (op Y) f = (totalPresheaf g X').map f.op u₀ := by
    have h1 : e.hom.app (op Y) (f ≫ 𝟙 W) =
        (totalPresheaf g X').map f.op (e.hom.app (op W) (𝟙 W)) :=
      NatTrans.naturality_apply e.hom f.op (𝟙 W)
    rwa [Category.comp_id] at h1
  let TW : Over S := Over.mk (totalFst g u₀)
  let c₀ : (weilRestrictionPresheaf g X').obj (op TW) := wrMk g (totalSnd g u₀)
  let η : yoneda.obj TW ⟶ weilRestrictionPresheaf g X' := yonedaEquiv.symm c₀
  have _ : IsIso η := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨T⟩
    rw [isIso_iff_bijective]
    refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
    · apply Over.OverMorphism.ext
      have hab_eq (a : T ⟶ TW) :
          e.hom.app (op T.left) a.left = totalMk g T.hom (wrOf g (η.app (op T) a)) := by
        rw [he_app, totalPresheaf_map_apply]
        refine totalMk_eq_of_eq g (Over.w a) ?_
        have h1 : wrOf g (η.app (op T) a) = (Over.pullback g).map a ≫ wrOf g c₀ :=
          congrArg (wrOf g) (yonedaEquiv_symm_app_apply c₀ (op T) a)
        rw [h1, wrOf_wrMk]
        apply Over.OverMorphism.ext
        rw [Over.comp_left, Over.comp_left, Over.comp_left, ← Category.assoc]
        congr 1
        apply pullback.hom_ext <;> dsimp [TW] <;> simp
      exact ((ConcreteCategory.bijective_of_isIso (e.hom.app (op T.left))).1)
        ((hab_eq a).trans ((congrArg (fun x ↦ totalMk g T.hom (wrOf g x)) hab).trans
          (hab_eq b).symm))
    · let f : T.left ⟶ W := e.inv.app (op T.left) (totalMk g T.hom (wrOf g φ))
      have hf_eq : e.hom.app (op T.left) f = totalMk g T.hom (wrOf g φ) :=
        ConcreteCategory.congr_hom (e.inv_hom_id_app (op T.left)) _
      have hf_over : f ≫ totalFst g u₀ = T.hom := by
        rw [he_app, totalPresheaf_map_apply] at hf_eq
        have h1 := congrArg (totalFst g) hf_eq
        rwa [totalMk_fst, totalMk_fst] at h1
      refine ⟨Over.homMk f hf_over, ?_⟩
      have h1 : wrOf g (η.app (op T) (Over.homMk f hf_over)) =
          (Over.pullback g).map (Over.homMk f hf_over) ≫ wrOf g c₀ :=
        congrArg (wrOf g) (yonedaEquiv_symm_app_apply c₀ (op T) (Over.homMk f hf_over))
      rw [he_app, totalPresheaf_map_apply] at hf_eq
      obtain ⟨_, hφ_eq⟩ := eq_of_totalMk_eq g hf_eq.symm
      apply wrPresheaf_ext g
      rw [h1, wrOf_wrMk, ← hφ_eq]
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, Over.comp_left, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> dsimp [TW] <;> simp
  exact (hasWeilRestriction_iff_isRepresentable g X').2
    ⟨TW, ⟨Functor.representableByEquiv.symm (asIso η)⟩⟩

private def overMkAsOverIso (S : Scheme.{u}) (X : Scheme.{u}) [X.Over S] :
    Over.mk (X ↘ S) ≅ X.asOver S :=
  Iso.refl _

private theorem overMkAsOverIso_hom_left (S : Scheme.{u}) (X : Scheme.{u}) [X.Over S] :
    (overMkAsOverIso S X).hom.left = 𝟙 X := rfl

private theorem yonedaEquiv_map_comp {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*}
    {X Z : C} (a : Z ⟶ X) (k : yoneda.obj X ⟶ F) :
    yonedaEquiv (yoneda.map a ≫ k) = F.map a.op (yonedaEquiv k) := by
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_apply]
  simpa [yoneda_obj_map] using (NatTrans.naturality_apply k a.op (𝟙 X))

/-- Canonical morphism `yoneda.obj (weilRestriction g U') ⟶ totalPresheaf g X'` induced by an
`S'`-morphism `j' : U' ⟶ X'`. -/
def weilRestrictionToTotalPresheaf {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S']
    [HasWeilRestriction g U'] (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] :
    yoneda.obj (weilRestriction g U') ⟶ totalPresheaf g X' :=
  yonedaEquiv.symm
    (totalMk g (weilRestriction g U' ↘ S)
      (wrOf g ((weilRestrictionPresheafMap g j').app
        (op (Over.mk (weilRestriction g U' ↘ S)))
        ((weilRestrictionPresheaf g U').map (overMkAsOverIso S (weilRestriction g U')).hom.op
          (weilRestrictionCounitSection g U')))))

private theorem yonedaEquiv_weilRestrictionToTotalPresheaf {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S']
    [HasWeilRestriction g U'] (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] :
    yonedaEquiv (weilRestrictionToTotalPresheaf g j') =
      totalMk g (weilRestriction g U' ↘ S)
        (wrOf g ((weilRestrictionPresheafMap g j').app
          (op (Over.mk (weilRestriction g U' ↘ S)))
          ((weilRestrictionPresheaf g U').map (overMkAsOverIso S (weilRestriction g U')).hom.op
            (weilRestrictionCounitSection g U')))) :=
  yonedaEquiv.apply_symm_apply _

private theorem isPullback_of_yoneda_map {C : Type*} [Category C]
    {W X Y : C} {P : Cᵒᵖ ⥤ Type*} {f : W ⟶ X} {g : W ⟶ Y}
    {fst : yoneda.obj X ⟶ P} {snd : yoneda.obj Y ⟶ P}
    (hcomm : yoneda.map f ≫ fst = yoneda.map g ≫ snd)
    (huniq : ∀ {Z : C} (a : Z ⟶ X) (b : Z ⟶ Y),
      yoneda.map a ≫ fst = yoneda.map b ≫ snd →
      ∃! l : Z ⟶ W, l ≫ f = a ∧ l ≫ g = b) :
    IsPullback (yoneda.map f) (yoneda.map g) fst snd := by
  have hsq (s : PullbackCone fst snd) (Z : C) (q : s.pt.obj (op Z)) :
      ∃! l : Z ⟶ W, l ≫ f = s.fst.app (op Z) q ∧ l ≫ g = s.snd.app (op Z) q := by
    apply huniq
    have hnat {Y' : C} (k : s.pt ⟶ yoneda.obj Y') :
        yoneda.map (k.app (op Z) q) = yonedaEquiv.symm q ≫ k := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
      exact congrArg (k.app (op Z)) (yonedaEquiv.apply_symm_apply q).symm
    rw [hnat s.fst, hnat s.snd, Category.assoc, Category.assoc, s.condition]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
    (fun s ↦ {
      app := fun ⟨Z⟩ ↦ TypeCat.ofHom fun q ↦ (hsq s Z q).choose
      naturality := fun {Z Z'} u ↦ by
        ext q
        have hnat₁ : s.fst.app Z' (s.pt.map u q) = u.unop ≫ s.fst.app (op Z.unop) q := by
          simp [yoneda_obj_map]
        have hnat₂ : s.snd.app Z' (s.pt.map u q) = u.unop ≫ s.snd.app (op Z.unop) q := by
          simp [yoneda_obj_map]
        refine (hsq s Z'.unop (s.pt.map u q)).unique (hsq s Z'.unop (s.pt.map u q)).choose_spec.1
          ⟨by
            change (u.unop ≫ (hsq s Z.unop q).choose) ≫ f = s.fst.app Z' (s.pt.map u q)
            rw [Category.assoc, (hsq s Z.unop q).choose_spec.1.1, ← hnat₁],
           by
            change (u.unop ≫ (hsq s Z.unop q).choose) ≫ g = s.snd.app Z' (s.pt.map u q)
            rw [Category.assoc, (hsq s Z.unop q).choose_spec.1.2, ← hnat₂]⟩ })
    (fun s ↦ by ext ⟨Z⟩ q; exact (hsq s Z q).choose_spec.1.1)
    (fun s ↦ by ext ⟨Z⟩ q; exact (hsq s Z q).choose_spec.1.2)
    (fun s m hm₁ hm₂ ↦ by
      ext ⟨Z⟩ q
      exact (hsq s Z q).unique
        ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ (op Z)) q,
         ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ (op Z)) q⟩
        (hsq s Z q).choose_spec.1))

private theorem totalPresheaf_map_weilRestrictionToTotalPresheaf {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S'] [HasWeilRestriction g U']
    (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] {Y : Scheme.{u}}
    (p : (totalPresheaf g X').obj (op Y)) (V : Y.Opens)
    (ψ₀ : (weilRestrictionPresheaf g U').obj (op (Over.mk (V.ι ≫ totalFst g p))))
    (hψ₀ : (weilRestrictionPresheafMap g j').app _ ψ₀ =
      (weilRestrictionPresheaf g X').map
        (Over.homMk V.ι rfl : Over.mk (V.ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p)).op
        (wrMk g (totalSnd g p))) :
    let uOver := (weilRestrictionOverHomEquiv g U' (Over.mk (V.ι ≫ totalFst g p))).symm ψ₀
    (totalPresheaf g X').map uOver.left.op
        (yonedaEquiv (weilRestrictionToTotalPresheaf g j')) =
      (totalPresheaf g X').map V.ι.op p := by
  intro uOver
  let fst₀ : (V : Scheme.{u}) ⟶ weilRestriction g U' := uOver.left
  change (totalPresheaf g X').map fst₀.op (yonedaEquiv (weilRestrictionToTotalPresheaf g j')) =
    (totalPresheaf g X').map V.ι.op p
  rw [yonedaEquiv_weilRestrictionToTotalPresheaf, totalPresheaf_map_totalMk,
    totalPresheaf_map_apply]
  refine totalMk_eq_of_eq g (Over.w uOver) ?_
  have huOver : (Over.pullback g).map uOver ≫
      wrOf g (weilRestrictionCounitSection g U') = wrOf g ψ₀ := by
    rw [← wrPresheaf_map, wrMap_counitSection]
    exact congrArg (wrOf g)
      ((weilRestrictionOverHomEquiv g U' (Over.mk (V.ι ≫ totalFst g p))).apply_symm_apply ψ₀)
  have hmerge :
      (Over.homMk fst₀ rfl : Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶
        Over.mk (weilRestriction g U' ↘ S)) ≫
      (overMkAsOverIso S (weilRestriction g U')).hom =
      (Over.homMk (𝟙 (V : Scheme.{u}))
        (by dsimp; rw [Category.id_comp]; exact (Over.w uOver).symm) :
        Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (V.ι ≫ totalFst g p)) ≫ uOver :=
    Over.OverMorphism.ext ((Category.comp_id fst₀).trans (Category.id_comp _).symm)
  have hψ₀' := congrArg (wrOf g) hψ₀
  rw [wrPresheafMap_app, wrPresheaf_map, wrOf_wrMk] at hψ₀'
  have hmap := congrArg (Over.pullback g).map hmerge
  rw [(Over.pullback g).map_comp, (Over.pullback g).map_comp] at hmap
  have hlhs :
      (Over.pullback g).map (Over.homMk (𝟙 (Over.mk (V.ι ≫ totalFst g p)).left)
        (by
          change 𝟙 (V : Scheme.{u}) ≫ (V.ι ≫ totalFst g p) = fst₀ ≫ (weilRestriction g U' ↘ S)
          rw [Category.id_comp]
          exact (Over.w uOver).symm) :
          Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (V.ι ≫ totalFst g p)) ≫
        (Over.pullback g).map (Over.homMk V.ι rfl :
          Over.mk (V.ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p)) ≫ totalSnd g p =
      (Over.pullback g).map (Over.homMk V.ι
        (by
          change V.ι ≫ totalFst g p = fst₀ ≫ (weilRestriction g U' ↘ S)
          exact (Over.w uOver).symm) :
          Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (totalFst g p)) ≫
        totalSnd g p := by
    rw [← Category.assoc, ← (Over.pullback g).map_comp]
    congr 2
  have hrhs :
      (Over.pullback g).map (Over.homMk fst₀ rfl :
          Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (weilRestriction g U' ↘ S)) ≫
        wrOf g ((weilRestrictionPresheafMap g j').app _
          ((weilRestrictionPresheaf g U').map (overMkAsOverIso S (weilRestriction g U')).hom.op
            (weilRestrictionCounitSection g U'))) =
      (Over.pullback g).map (Over.homMk V.ι
        (by
          change V.ι ≫ totalFst g p = fst₀ ≫ (weilRestriction g U' ↘ S)
          exact (Over.w uOver).symm) :
          Over.mk (fst₀ ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (totalFst g p)) ≫
        totalSnd g p := by
    rw [wrPresheafMap_app, wrPresheaf_map, ← Category.assoc, ← Category.assoc, hmap,
      Category.assoc _ ((Over.pullback g).map uOver), huOver, Category.assoc _ (wrOf g ψ₀),
      hψ₀', ← Category.assoc, ← (Over.pullback g).map_comp]
    congr 2
  exact hlhs.trans hrhs.symm

/-- **Open subfunctor lemma.** When `g : S' ⟶ S` is universally closed and `j' : U' ⟶ X'` is an
open immersion over `S'`, `weilRestrictionToTotalPresheaf g j'` is a relatively representable open
immersion of presheaves on `Scheme.{u}`. -/
theorem isOpenImmersion_presheaf_weilRestrictionToTotalPresheaf [UniversallyClosed g]
    {U' X' : Scheme.{u}} [Scheme.Over U' S'] [Scheme.Over X' S'] [HasWeilRestriction g U']
    (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] [IsOpenImmersion j'] :
    IsOpenImmersion.presheaf (weilRestrictionToTotalPresheaf g j') := by
  apply MorphismProperty.relative.of_exists
  intro Y y
  let p : (totalPresheaf g X').obj (op Y) := yonedaEquiv y
  let V : Y.Opens := weilRestrictionOpenLocus g j' (Over.mk (totalFst g p)) (wrMk g (totalSnd g p))
  let hV : Over.mk (V.ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p) := Over.homMk V.ι rfl
  have hV_top : weilRestrictionOpenLocus g j' (Over.mk (V.ι ≫ totalFst g p))
      ((weilRestrictionPresheaf g X').map hV.op (wrMk g (totalSnd g p))) = ⊤ := by
    rw [← preimage_weilRestrictionOpenLocus g j' hV (wrMk g (totalSnd g p)), eq_top_iff]
    rintro ⟨x, hx⟩ _
    exact hx
  obtain ⟨ψ₀, hψ₀⟩ := (weilRestrictionOpenLocus_eq_top_iff g j' _ _).1 hV_top
  let uOver : Over.mk (V.ι ≫ totalFst g p) ⟶ (weilRestriction g U').asOver S :=
    (weilRestrictionOverHomEquiv g U' (Over.mk (V.ι ≫ totalFst g p))).symm ψ₀
  let fst₀ : (V : Scheme.{u}) ⟶ weilRestriction g U' := uOver.left
  have hfst₀_over : fst₀ ≫ (weilRestriction g U' ↘ S) = V.ι ≫ totalFst g p := Over.w uOver
  have hcomm : yoneda.map fst₀ ≫ weilRestrictionToTotalPresheaf g j' = yoneda.map V.ι ≫ y := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_map_comp, yonedaEquiv_map_comp]
    exact totalPresheaf_map_weilRestrictionToTotalPresheaf g j' p V ψ₀ hψ₀
  refine ⟨(V : Scheme.{u}), yoneda.map fst₀, V.ι, ?_, inferInstance⟩
  refine isPullback_of_yoneda_map hcomm ?_
  intro Z a b hab
  have hab_sec : (totalPresheaf g X').map a.op (yonedaEquiv (weilRestrictionToTotalPresheaf g j')) =
      (totalPresheaf g X').map b.op p := by
    have h1 := congrArg yonedaEquiv hab
    rwa [yonedaEquiv_map_comp, yonedaEquiv_map_comp] at h1
  rw [yonedaEquiv_weilRestrictionToTotalPresheaf, totalPresheaf_map_totalMk,
    totalPresheaf_map_apply] at hab_sec
  obtain ⟨hab_base, hab_φ⟩ := eq_of_totalMk_eq g hab_sec
  rw [wrPresheafMap_app, wrPresheaf_map] at hab_φ
  let hb_over : Over.mk (b ≫ totalFst g p) ⟶ Over.mk (totalFst g p) := Over.homMk b rfl
  let eZ : Over.mk (a ≫ (weilRestriction g U' ↘ S)) ≅ Over.mk (b ≫ totalFst g p) :=
    Over.isoMk (Iso.refl Z) (by dsimp; rw [Category.id_comp, hab_base])
  have hb_range : Set.range b ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have htopZ : weilRestrictionOpenLocus g j' (Over.mk (b ≫ totalFst g p))
        ((weilRestrictionPresheaf g X').map hb_over.op (wrMk g (totalSnd g p))) = ⊤ := by
      rw [weilRestrictionOpenLocus_eq_top_iff]
      refine ⟨wrMk g ((Over.pullback g).map eZ.inv ≫
          (Over.pullback g).map (Over.homMk a rfl :
            Over.mk (a ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (weilRestriction g U' ↘ S)) ≫
          (Over.pullback g).map (overMkAsOverIso S (weilRestriction g U')).hom ≫
          wrOf g (weilRestrictionCounitSection g U')), ?_⟩
      apply wrPresheaf_ext g
      rw [wrPresheafMap_app, wrPresheaf_map, wrOf_wrMk, wrOf_wrMk]
      rw [← Category.assoc, ← cancel_epi ((Over.pullback g).map eZ.hom)]
      have hL :
          (Over.pullback g).map eZ.hom ≫
            (((Over.pullback g).map eZ.inv ≫ (Over.pullback g).map (Over.homMk a rfl :
              Over.mk (a ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (weilRestriction g U' ↘ S))) ≫
              (Over.pullback g).map (overMkAsOverIso S (weilRestriction g U')).hom ≫
              wrOf g (weilRestrictionCounitSection g U')) ≫ j'.asOver S' =
            ((Over.pullback g).map (Over.homMk a rfl :
              Over.mk (a ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (weilRestriction g U' ↘ S)) ≫
              (Over.pullback g).map (overMkAsOverIso S (weilRestriction g U')).hom ≫
              wrOf g (weilRestrictionCounitSection g U')) ≫ j'.asOver S' := by
        simp only [← Category.assoc]
        rw [← (Over.pullback g).map_comp, eZ.hom_inv_id, (Over.pullback g).map_id,
          Category.id_comp]
      have heZ_eq : (eZ.hom :
          Over.mk (a ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (b ≫ totalFst g p)) =
          Over.homMk (𝟙 Z) (by dsimp; rw [Category.id_comp, hab_base]) := rfl
      rw [hL, heZ_eq, Category.assoc]
      exact hab_φ.symm
    have hz : z ∈ hb_over.left ⁻¹ᵁ weilRestrictionOpenLocus g j'
        (Over.mk (totalFst g p)) (wrMk g (totalSnd g p)) := by
      rw [preimage_weilRestrictionOpenLocus g j' hb_over (wrMk g (totalSnd g p)), htopZ]; trivial
    exact hz
  let l : Z ⟶ V := IsOpenImmersion.lift V.ι b hb_range
  have hl_snd : l ≫ V.ι = b := IsOpenImmersion.lift_fac V.ι b hb_range
  have hl_fst : l ≫ fst₀ = a := by
    let _ : Z.Over S := ⟨a ≫ (weilRestriction g U' ↘ S)⟩
    have ha_over : a.IsOver S := ⟨rfl⟩
    have hl_over : (l ≫ fst₀).IsOver S := ⟨by
      change (l ≫ fst₀) ≫ (weilRestriction g U' ↘ S) = a ≫ (weilRestriction g U' ↘ S)
      rw [Category.assoc, hfst₀_over, ← Category.assoc, hl_snd, hab_base]⟩
    refine weilRestriction_hom_ext g ?_
    rw [← cancel_mono j']
    have heq_tot : (totalPresheaf g X').map (l ≫ fst₀).op
          (yonedaEquiv (weilRestrictionToTotalPresheaf g j')) =
        (totalPresheaf g X').map a.op (yonedaEquiv (weilRestrictionToTotalPresheaf g j')) := by
      have h1 := congrArg yonedaEquiv
        (show yoneda.map (l ≫ fst₀) ≫ weilRestrictionToTotalPresheaf g j' =
          yoneda.map a ≫ weilRestrictionToTotalPresheaf g j' by
          rw [yoneda.map_comp, Category.assoc, hcomm, ← Category.assoc, ← yoneda.map_comp,
            hl_snd, hab])
      rwa [yonedaEquiv_map_comp, yonedaEquiv_map_comp] at h1
    rw [yonedaEquiv_weilRestrictionToTotalPresheaf, totalPresheaf_map_totalMk,
      totalPresheaf_map_totalMk] at heq_tot
    obtain ⟨_, heq_φ⟩ := eq_of_totalMk_eq g heq_tot
    rw [wrPresheafMap_app, wrPresheaf_map] at heq_φ
    simp only [← Category.assoc, ← (Over.pullback g).map_comp] at heq_φ
    let m₁ :
        Over.mk ((l ≫ fst₀) ≫ (weilRestriction g U' ↘ S)) ⟶ (weilRestriction g U').asOver S :=
      ((Over.homMk (𝟙 Z) (by dsimp; rw [Category.id_comp]; exact hl_over.1.symm) :
          Over.mk ((l ≫ fst₀) ≫ (weilRestriction g U' ↘ S)) ⟶
            Over.mk (a ≫ (weilRestriction g U' ↘ S))) ≫
        (Over.homMk a rfl :
          Over.mk (a ≫ (weilRestriction g U' ↘ S)) ⟶ Over.mk (weilRestriction g U' ↘ S))) ≫
        (overMkAsOverIso S (weilRestriction g U')).hom
    let m₂ :
        Over.mk ((l ≫ fst₀) ≫ (weilRestriction g U' ↘ S)) ⟶ (weilRestriction g U').asOver S :=
      (Over.homMk (l ≫ fst₀) rfl :
        Over.mk ((l ≫ fst₀) ≫ (weilRestriction g U' ↘ S)) ⟶
          Over.mk (weilRestriction g U' ↘ S)) ≫
        (overMkAsOverIso S (weilRestriction g U')).hom
    let c : (Over.pullback g).obj ((weilRestriction g U').asOver S) ⟶ U'.asOver S' :=
      wrOf g (weilRestrictionCounitSection g U')
    change (((Over.pullback g).map m₁ ≫ c) ≫ j'.asOver S') =
      (((Over.pullback g).map m₂ ≫ c) ≫ j'.asOver S') at heq_φ
    have hmap_eq {m : Over.mk ((l ≫ fst₀) ≫ (weilRestriction g U' ↘ S)) ⟶
          (weilRestriction g U').asOver S} {f : Z ⟶ weilRestriction g U'}
        (hm : m.left = f) (hf : f.IsOver S) :
        (pullback.congrHom hl_over.1.symm rfl).hom ≫ ((Over.pullback g).map m).left =
          pullback.map (Z ↘ S) g (weilRestriction g U' ↘ S) g f (𝟙 S') (𝟙 S)
            (by simp [hf.1]) (by simp) := by
      apply pullback.hom_ext
      · simp only [Over.pullback_obj_left, pullback.congrHom_hom, Over.pullback_map_left,
          Over.mk_left, Over.mk_hom, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
          PullbackCone.mk_π_app, hm]
        refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))
      · simp only [Over.pullback_obj_left, pullback.congrHom_hom, Over.pullback_map_left,
          Over.mk_left, Over.mk_hom, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
          PullbackCone.mk_π_app, Category.comp_id]
        exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
    have hm₁L : m₁.left = a := by
      change (𝟙 Z ≫ a) ≫ 𝟙 (weilRestriction g U') = a
      rw [Category.id_comp, Category.comp_id]
    have hm₂L : m₂.left = l ≫ fst₀ := Category.comp_id (l ≫ fst₀)
    have hlL := congrArg ((pullback.congrHom hl_over.1.symm rfl).hom ≫ Over.Hom.left ·) heq_φ
    rw [Over.comp_left, Over.comp_left, Over.comp_left, Over.comp_left] at hlL
    simp only [← Category.assoc] at hlL
    rw [hmap_eq hm₁L ha_over, hmap_eq hm₂L hl_over,
      show c.left = weilRestrictionCounit g U' from weilRestrictionCounitSection_left g U',
      show (j'.asOver S').left = j' from rfl] at hlL
    exact hlL.symm
  refine ⟨l, ⟨hl_fst, hl_snd⟩, fun l' ⟨_, hl'_snd⟩ ↦ ?_⟩
  rw [← cancel_mono V.ι, hl'_snd, hl_snd]

end OpenSubfunctors

/-! ### 3. Zariski Gluing of Open Subfunctors and Base Affine Covers -/

section GluingLemma

/-- **Gluing Weil restrictions from an open-locus cover.**
Let `g : S' ⟶ S` be universally closed and let `{U' i}` be a family of open subschemes of `X'`,
each admitting a Weil restriction along `g`, whose open loci `weilRestrictionOpenLocus` cover every
test scheme `Y` over `S`. Then `X'` admits a Weil restriction along `g`. -/
theorem hasWeilRestriction_of_openLocus_cover {S' S : Scheme.{u}} (g : S' ⟶ S)
    [UniversallyClosed g] {X' : Scheme.{u}} [X'.Over S']
    {ι : Type u} (U' : ι → X'.Opens)
    (hWR : ∀ i, @HasWeilRestriction _ _ g (U' i : Scheme.{u}) ⟨(U' i).ι ≫ (X' ↘ S')⟩)
    (hcov : ∀ {Y : Scheme.{u}} (t : Y ⟶ S)
      (φ : (weilRestrictionPresheaf g X').obj (op (Over.mk t))) (y : Y),
      ∃ i : ι,
        @Membership.mem _ _ SetLike.instMembership
          (@weilRestrictionOpenLocus _ _ g _ (U' i : Scheme.{u}) X' _
            (U' i).ι inferInstance (Over.mk t) φ) y) :
    HasWeilRestriction g X' := by
  let _ (i : ι) : (U' i : Scheme.{u}).Over S' := ⟨(U' i).ι ≫ (X' ↘ S')⟩
  have _ (i : ι) : (U' i).ι.IsOver S' := ⟨rfl⟩
  have _ (i : ι) : HasWeilRestriction g (U' i : Scheme.{u}) := hWR i
  let F : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨totalPresheaf g X', (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_totalPresheaf g X')⟩
  let f (i : ι) : yoneda.obj (weilRestriction g (U' i : Scheme.{u})) ⟶ totalPresheaf g X' :=
    weilRestrictionToTotalPresheaf g (U' i).ι
  have hf (i : ι) : IsOpenImmersion.presheaf (f i) :=
    isOpenImmersion_presheaf_weilRestrictionToTotalPresheaf g (U' i).ι
  have _ : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    refine ⟨fun {Y₀} p ↦ ?_⟩
    let Vloc (i : ι) : Y₀.Opens :=
      weilRestrictionOpenLocus g (U' i).ι (Over.mk (totalFst g p)) (wrMk g (totalSnd g p))
    have htop : IsOpenCover Vloc := by
      rw [IsOpenCover, eq_top_iff]
      intro y _
      exact Opens.mem_iSup.2 (hcov (totalFst g p) (wrMk g (totalSnd g p)) y)
    let 𝒰 : Y₀.OpenCover := Y₀.openCoverOfIsOpenCover Vloc htop
    refine GrothendieckTopology.superset_covering _ ?_ 𝒰.mem_grothendieckTopology
    rintro Z _ ⟨W, a, _, ⟨i₀⟩, rfl⟩
    let i : ι := i₀
    let _ : HasWeilRestriction g (U' i : Scheme.{u}) := hWR i
    refine (Presheaf.imageSieve (Sigma.desc f) p).downward_closed ?_ a
    change ∃ g', (Sigma.desc f).app (op (Vloc i : Scheme.{u})) g' =
      (totalPresheaf g X').map (Vloc i).ι.op p
    let hVi : Over.mk ((Vloc i).ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p) :=
      Over.homMk (Vloc i).ι rfl
    have hV_top : weilRestrictionOpenLocus g (U' i).ι (Over.mk ((Vloc i).ι ≫ totalFst g p))
        ((weilRestrictionPresheaf g X').map hVi.op (wrMk g (totalSnd g p))) = ⊤ := by
      rw [← preimage_weilRestrictionOpenLocus g (U' i).ι hVi (wrMk g (totalSnd g p)), eq_top_iff]
      rintro ⟨x, hx⟩ _; exact hx
    obtain ⟨ψ₀, hψ₀⟩ := (weilRestrictionOpenLocus_eq_top_iff g (U' i).ι _ _).1 hV_top
    let uOver := (weilRestrictionOverHomEquiv g (U' i : Scheme.{u})
      (Over.mk ((Vloc i).ι ≫ totalFst g p))).symm ψ₀
    let fst₀ : (Vloc i : Scheme.{u}) ⟶ weilRestriction g (U' i : Scheme.{u}) := uOver.left
    refine ⟨(Sigma.ι (fun k : ι ↦ yoneda.obj (weilRestriction g (U' k : Scheme.{u}))) i).app
      (op (Vloc i : Scheme.{u})) fst₀, ?_⟩
    have hdesc :
        (Sigma.desc f).app (op (Vloc i : Scheme.{u}))
          ((Sigma.ι (fun k : ι ↦ yoneda.obj (weilRestriction g (U' k : Scheme.{u}))) i).app
            (op (Vloc i : Scheme.{u})) fst₀) = (f i).app (op (Vloc i : Scheme.{u})) fst₀ := by
      rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
    rw [hdesc]
    have hf_app : (f i).app (op (Vloc i : Scheme.{u})) fst₀ =
        (totalPresheaf g X').map fst₀.op (yonedaEquiv (f i)) := by
      rw [← yonedaEquiv_map_comp, yonedaEquiv_apply, NatTrans.comp_app_apply, yoneda_map_app]
      simp
    rw [hf_app]
    exact totalPresheaf_map_weilRestrictionToTotalPresheaf g (U' i).ι p (Vloc i) ψ₀ hψ₀
  exact hasWeilRestriction_of_isRepresentable_totalPresheaf g
    (Scheme.LocalRepresentability.isRepresentable (F := F) hf)

/-- **Open-cover chart property for `weilRestriction g X'`.**
Whenever the open loci of `{U' i}` cover `weilRestriction g X'` on its universal counit, the open
immersions `weilRestrictionMap g (U' i).ι` jointly cover `weilRestriction g X'`. -/
theorem weilRestriction_iSup_opensRange_eq_top_of_openLocus_cover {S' S : Scheme.{u}}
    (g : S' ⟶ S) [UniversallyClosed g] {X' : Scheme.{u}} [X'.Over S'] [HasWeilRestriction g X']
    {ι : Type*} (U' : ι → X'.Opens) [∀ i, Scheme.Over (U' i : Scheme.{u}) S']
    [∀ i, Scheme.Hom.IsOver (U' i).ι S'] [∀ i, HasWeilRestriction g (U' i : Scheme.{u})]
    (hcov : ∀ w : weilRestriction g X', ∃ i : ι,
      w ∈ weilRestrictionOpenLocus g (U' i).ι ((weilRestriction g X').asOver S)
        (weilRestrictionCounitSection g X')) :
    (⨆ i : ι, (weilRestrictionMap g (U' i).ι).opensRange) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hw⟩ := hcov w
  rw [Opens.mem_iSup]
  refine ⟨i, ?_⟩
  let V : (weilRestriction g X').Opens := weilRestrictionOpenLocus g (U' i).ι
    ((weilRestriction g X').asOver S) (weilRestrictionCounitSection g X')
  let _ : (V : Scheme.{u}).Over S := ⟨V.ι ≫ (weilRestriction g X' ↘ S)⟩
  have _ : V.ι.IsOver S := ⟨rfl⟩
  have hV_top : weilRestrictionOpenLocus g (U' i).ι ((V : Scheme.{u}).asOver S)
      ((weilRestrictionPresheaf g X').map (V.ι.asOver S).op
        (weilRestrictionCounitSection g X')) = ⊤ := by
    rw [← preimage_weilRestrictionOpenLocus g (U' i).ι (V.ι.asOver S)
      (weilRestrictionCounitSection g X'), eq_top_iff]
    rintro ⟨x, hx⟩ _; exact hx
  obtain ⟨ψV, hψV⟩ := (weilRestrictionOpenLocus_eq_top_iff g (U' i).ι _ _).1 hV_top
  let ψVL : pullback ((V : Scheme.{u}) ↘ S) g ⟶ (U' i : Scheme.{u}) := ψV.left
  have _ : ψVL.IsOver S' := ⟨Over.w ψV⟩
  let invF : (V : Scheme.{u}) ⟶ weilRestriction g (U' i : Scheme.{u}) :=
    weilRestrictionLift g ψVL
  have hinvF_over : invF.IsOver S := instIsOverWeilRestrictionLift g ψVL
  have hinvF_fac : invF ≫ weilRestrictionMap g (U' i).ι = V.ι := by
    have _ : (invF ≫ weilRestrictionMap g (U' i).ι).IsOver S :=
      ⟨by rw [Category.assoc, comp_over, hinvF_over.1]⟩
    refine weilRestriction_hom_ext g ?_
    have hm :
        pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g X' ↘ S) g
          (invF ≫ weilRestrictionMap g (U' i).ι) (𝟙 S') (𝟙 S) (by simp) (by simp) =
        pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g (U' i : Scheme.{u}) ↘ S) g
          invF (𝟙 S') (𝟙 S) (by rw [Category.comp_id, hinvF_over.1]) (by simp) ≫
        pullback.map (weilRestriction g (U' i : Scheme.{u}) ↘ S) g (weilRestriction g X' ↘ S) g
          (weilRestrictionMap g (U' i).ι) (𝟙 S') (𝟙 S) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [hm, Category.assoc, pullback_map_weilRestrictionMap_counit, ← Category.assoc,
      pullback_map_weilRestrictionLift_counit g ψVL]
    have h1 := congrArg (wrOf g) hψV
    rw [wrPresheafMap_app, wrPresheaf_map] at h1
    have h1L := congrArg Over.Hom.left h1
    rw [Over.comp_left, Over.comp_left, show ((U' i).ι.asOver S').left = (U' i).ι from rfl] at h1L
    dsimp only [wrOf] at h1L
    rw [weilRestrictionCounitSection_left] at h1L
    exact h1L.trans (by congr 1)
  change w ∈ Set.range (weilRestrictionMap g (U' i).ι)
  let wV : (V : Scheme.{u}) := ⟨w, hw⟩
  refine ⟨invF wV, ?_⟩
  rw [← Scheme.Hom.comp_apply, hinvF_fac]; rfl

/-- **Base-local gluing of Weil restrictions over affine opens of `S`.**
If the base change of `X'` along `V.1.ι : V.1 ⟶ S` admits a Weil restriction for every affine open
`V` of `S`, then `X'` admits a Weil restriction along `g : S' ⟶ S`. -/
theorem hasWeilRestriction_of_affineOpens_baseChange {S' S : Scheme.{u}} (g : S' ⟶ S)
    (X' : Scheme.{u}) [X'.Over S']
    (hBase : ∀ V : S.affineOpens,
      HasWeilRestriction (pullback.snd g V.1.ι) (pullback (X' ↘ S') (pullback.fst g V.1.ι))) :
    HasWeilRestriction g X' := by
  let F : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨totalPresheaf g X', (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_totalPresheaf g X')⟩
  let gV (V : S.affineOpens) := pullback.snd g V.1.ι
  let X'V (V : S.affineOpens) := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  let WV (V : S.affineOpens) : Scheme.{u} := @weilRestriction _ _ (gV V) (X'V V) _ (hBase V)
  let cV (V : S.affineOpens) :
      Over.mk (pullback.snd ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) g) ⟶ X'.asOver S' :=
    baseChangeSectionEquiv g V.1.ι X' ((WV V).asOver (V.1 : Scheme.{u}))
      (@weilRestrictionCounitSection _ _ (gV V) (X'V V) _ (hBase V))
  let secV (V : S.affineOpens) : (totalPresheaf g X').obj (op (WV V)) :=
    totalMk g ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) (cV V)
  let ι (V : S.affineOpens) : yoneda.obj (WV V) ⟶ totalPresheaf g X' := yonedaEquiv.symm (secV V)
  have hι_eq (V : S.affineOpens) : yonedaEquiv (ι V) = secV V := yonedaEquiv.apply_symm_apply _
  let uOverOf (V : S.affineOpens) {Y : Scheme.{u}} (p : (totalPresheaf g X').obj (op Y)) :
      let _ : HasWeilRestriction (gV V) (X'V V) := hBase V
      Over.mk (totalFst g p ∣_ V.1) ⟶ (WV V).asOver (V.1 : Scheme.{u}) :=
    let _ : HasWeilRestriction (gV V) (X'V V) := hBase V
    let UY : Y.Opens := totalFst g p ⁻¹ᵁ V.1
    let φUY : Over.mk (pullback.snd ((totalFst g p ∣_ V.1) ≫ V.1.ι) g) ⟶ X'.asOver S' :=
      (Over.pullback g).map (Over.homMk UY.ι (by
        dsimp; exact (morphismRestrict_ι (totalFst g p) V.1).symm) :
        Over.mk ((totalFst g p ∣_ V.1) ≫ V.1.ι) ⟶ Over.mk (totalFst g p)) ≫ totalSnd g p
    (weilRestrictionOverHomEquiv (gV V) (X'V V) (Over.mk (totalFst g p ∣_ V.1))).symm
      ((baseChangeSectionEquiv g V.1.ι X' (Over.mk (totalFst g p ∣_ V.1))).symm φUY)
  have h_pullback_agree {Y : Scheme.{u}} (V : S.affineOpens)
      (p : (totalPresheaf g X').obj (op Y)) :
      (totalPresheaf g X').map (uOverOf V p).left.op (secV V) =
        (totalPresheaf g X').map (totalFst g p ⁻¹ᵁ V.1).ι.op p := by
    let _ : HasWeilRestriction (gV V) (X'V V) := hBase V
    let UY : Y.Opens := totalFst g p ⁻¹ᵁ V.1
    let tV : (UY : Scheme.{u}) ⟶ (V.1 : Scheme.{u}) := totalFst g p ∣_ V.1
    have htV : tV ≫ V.1.ι = UY.ι ≫ totalFst g p := morphismRestrict_ι (totalFst g p) V.1
    let fst₀ : (UY : Scheme.{u}) ⟶ WV V := (uOverOf V p).left
    have hw : fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) = tV := Over.w (uOverOf V p)
    change (totalPresheaf g X').map fst₀.op (secV V) = (totalPresheaf g X').map UY.ι.op p
    dsimp only [secV]
    rw [totalPresheaf_map_totalMk, totalPresheaf_map_apply]
    refine totalMk_eq_of_eq g (by rw [← Category.assoc, hw, htV]) ?_
    let φUY : Over.mk (pullback.snd (tV ≫ V.1.ι) g) ⟶ X'.asOver S' :=
      (Over.pullback g).map (Over.homMk UY.ι (by dsimp; exact htV.symm) :
        Over.mk (tV ≫ V.1.ι) ⟶ Over.mk (totalFst g p)) ≫ totalSnd g p
    let ψV := (baseChangeSectionEquiv g V.1.ι X' (Over.mk tV)).symm φUY
    have huOver : (weilRestrictionPresheaf (gV V) (X'V V)).map (uOverOf V p).op
        (@weilRestrictionCounitSection _ _ (gV V) (X'V V) _ (hBase V)) = ψV := by
      rw [weilRestrictionPresheaf_map_counitSection]
      exact (weilRestrictionOverHomEquiv (gV V) (X'V V) (Over.mk tV)).apply_symm_apply ψV
    have hsymm : baseChangeSectionEquiv g V.1.ι X' (Over.mk tV) ψV = φUY :=
      (baseChangeSectionEquiv g V.1.ι X' (Over.mk tV)).apply_symm_apply φUY
    rw [← huOver, baseChangeSectionEquiv_naturality] at hsymm
    change (Over.pullback g).map (Over.homMk fst₀ (by dsimp; rw [← Category.assoc, hw]) :
        Over.mk (tV ≫ V.1.ι) ⟶ Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) ≫ cV V = φUY
      at hsymm
    let step : Over.mk (fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶ Over.mk (tV ≫ V.1.ι) :=
      Over.homMk (𝟙 (UY : Scheme.{u})) (by dsimp; rw [Category.id_comp, ← Category.assoc, hw])
    have heq_m :
        step ≫ (Over.homMk fst₀ (by dsimp; rw [← Category.assoc, hw]) :
          Over.mk (tV ≫ V.1.ι) ⟶ Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) =
        (Over.homMk fst₀ rfl :
          Over.mk (fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
            Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) := by
      apply Over.OverMorphism.ext
      dsimp [step]
      exact Category.id_comp fst₀
    have heq_p :
        step ≫ (Over.homMk UY.ι (by dsimp; exact htV.symm) :
          Over.mk (tV ≫ V.1.ι) ⟶ Over.mk (totalFst g p)) =
        (Over.homMk (𝟙 (UY : Scheme.{u}))
          (by dsimp; rw [Category.id_comp, ← Category.assoc, hw, htV]) :
          Over.mk (fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
            Over.mk (UY.ι ≫ totalFst g p)) ≫
        (Over.homMk UY.ι rfl : Over.mk (UY.ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p)) :=
      Over.OverMorphism.ext rfl
    have hL :
        (Over.pullback g).map step ≫
            ((Over.pullback g).map (Over.homMk fst₀ (by dsimp; rw [← Category.assoc, hw]) :
              Over.mk (tV ≫ V.1.ι) ⟶ Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) ≫ cV V) =
          (Over.pullback g).map (Over.homMk fst₀ rfl :
            Over.mk (fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
              Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) ≫ cV V := by
      rw [← Category.assoc _ _ (cV V), ← (Over.pullback g).map_comp, heq_m]
    have hR :
        (Over.pullback g).map step ≫ φUY =
          (Over.pullback g).map (Over.homMk (𝟙 (UY : Scheme.{u}))
            (by dsimp; rw [Category.id_comp, ← Category.assoc, hw, htV]) :
            Over.mk (fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
              Over.mk (UY.ι ≫ totalFst g p)) ≫
          (Over.pullback g).map (Over.homMk UY.ι rfl :
            Over.mk (UY.ι ≫ totalFst g p) ⟶ Over.mk (totalFst g p)) ≫ totalSnd g p := by
      dsimp only [φUY]
      rw [← Category.assoc _ _ (totalSnd g p), ← (Over.pullback g).map_comp, heq_p,
        (Over.pullback g).map_comp, Category.assoc]
    exact hR.symm.trans ((congrArg ((Over.pullback g).map step ≫ ·) hsymm.symm).trans hL)
  have hι (V : S.affineOpens) : IsOpenImmersion.presheaf (ι V) := by
    let _ : HasWeilRestriction (gV V) (X'V V) := hBase V
    apply MorphismProperty.relative.of_exists
    intro Y y
    let p : (totalPresheaf g X').obj (op Y) := yonedaEquiv y
    let UY : Y.Opens := totalFst g p ⁻¹ᵁ V.1
    let tV : (UY : Scheme.{u}) ⟶ (V.1 : Scheme.{u}) := totalFst g p ∣_ V.1
    have htV : tV ≫ V.1.ι = UY.ι ≫ totalFst g p := morphismRestrict_ι (totalFst g p) V.1
    let fst₀ : (UY : Scheme.{u}) ⟶ WV V := (uOverOf V p).left
    have hfst₀_over : fst₀ ≫ (WV V ↘ (V.1 : Scheme.{u})) = tV := Over.w (uOverOf V p)
    have hcomm : yoneda.map fst₀ ≫ ι V = yoneda.map UY.ι ≫ y := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_map_comp, yonedaEquiv_map_comp, hι_eq]
      exact h_pullback_agree V p
    refine ⟨(UY : Scheme.{u}), yoneda.map fst₀, UY.ι, ?_, inferInstance⟩
    refine isPullback_of_yoneda_map hcomm ?_
    intro Z a b hab
    have hab_sec : (totalPresheaf g X').map a.op (secV V) = (totalPresheaf g X').map b.op p := by
      have h1 := congrArg yonedaEquiv hab
      rwa [yonedaEquiv_map_comp, yonedaEquiv_map_comp, hι_eq] at h1
    rw [totalPresheaf_map_apply, totalPresheaf_map_apply] at hab_sec
    obtain ⟨hab_base, _⟩ := (totalPresheaf_eq_iff g).1 hab_sec
    dsimp only [secV] at hab_base
    rw [totalMk_fst, totalMk_fst, totalMk_fst] at hab_base
    have hab_base' : a ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι = b ≫ totalFst g p := hab_base
    have hb_range : Set.range b ⊆ Set.range UY.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change totalFst g p (b z) ∈ ((V.1 : S.Opens) : Set S)
      rw [← Scheme.Opens.range_ι (U := V.1)]
      refine ⟨(a ≫ (WV V ↘ (V.1 : Scheme.{u}))) z, ?_⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, hab_base', Scheme.Hom.comp_apply]
    let l : Z ⟶ UY := IsOpenImmersion.lift UY.ι b hb_range
    have hl_snd : l ≫ UY.ι = b := IsOpenImmersion.lift_fac UY.ι b hb_range
    have hl_over_V :
        (l ≫ fst₀) ≫ (WV V ↘ (V.1 : Scheme.{u})) = a ≫ (WV V ↘ (V.1 : Scheme.{u})) := by
      rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, ← Category.assoc fst₀, hfst₀_over,
        htV, ← Category.assoc, hl_snd, ← hab_base', Category.assoc]
    have hl_fst : l ≫ fst₀ = a := by
      let k₁ : Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u}))) ⟶ (WV V).asOver (V.1 : Scheme.{u}) :=
        Over.homMk (l ≫ fst₀) hl_over_V
      let k₂ : Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u}))) ⟶ (WV V).asOver (V.1 : Scheme.{u}) :=
        Over.homMk a rfl
      suffices hk : k₁ = k₂ from congrArg CommaMorphism.left hk
      apply (weilRestrictionOverHomEquiv (gV V) (X'V V)
        (Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u}))))).injective
      apply (baseChangeSectionEquiv g V.1.ι X'
        (Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u}))))).injective
      rw [← weilRestrictionPresheaf_map_counitSection (gV V) (X'V V) k₁,
        ← weilRestrictionPresheaf_map_counitSection (gV V) (X'V V) k₂,
        baseChangeSectionEquiv_naturality, baseChangeSectionEquiv_naturality]
      let ka :
          Over.mk ((a ≫ (WV V ↘ (V.1 : Scheme.{u}))) ≫ V.1.ι) ⟶
            Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) :=
        Over.homMk a (by dsimp; rw [← Category.assoc])
      let kl :
          Over.mk ((a ≫ (WV V ↘ (V.1 : Scheme.{u}))) ≫ V.1.ι) ⟶
            Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) :=
        Over.homMk (l ≫ fst₀) (by
          dsimp; rw [← Category.assoc (l ≫ fst₀), hl_over_V, Category.assoc])
      change (Over.pullback g).map kl ≫ cV V = (Over.pullback g).map ka ≫ cV V
      have heq_tot : (totalPresheaf g X').map (l ≫ fst₀).op (secV V) =
          (totalPresheaf g X').map a.op (secV V) := by
        have h3 := congrArg yonedaEquiv
          (show yoneda.map (l ≫ fst₀) ≫ ι V = yoneda.map a ≫ ι V by
            rw [yoneda.map_comp, Category.assoc, hcomm, ← Category.assoc, ← yoneda.map_comp,
              hl_snd, hab])
        rwa [yonedaEquiv_map_comp, yonedaEquiv_map_comp, hι_eq] at h3
      dsimp only [secV] at heq_tot
      rw [totalPresheaf_map_totalMk, totalPresheaf_map_totalMk] at heq_tot
      obtain ⟨_, heq_φ⟩ := eq_of_totalMk_eq g heq_tot
      let step :
          Over.mk ((a ≫ (WV V ↘ (V.1 : Scheme.{u}))) ≫ V.1.ι) ⟶
            Over.mk ((l ≫ fst₀) ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) :=
        Over.homMk (𝟙 Z) (by
          dsimp; rw [Category.id_comp, ← Category.assoc (l ≫ fst₀), hl_over_V])
      have hm1 :
          step ≫
            ((Over.homMk (𝟙 Z)
              (by dsimp; rw [Category.id_comp, ← Category.assoc a, ← hl_over_V, Category.assoc]) :
              Over.mk ((l ≫ fst₀) ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
                Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) ≫
            (Over.homMk a rfl : Over.mk (a ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
              Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι))) = ka :=
        Over.OverMorphism.ext (by
          change (𝟙 Z ≫ 𝟙 Z ≫ a) = a
          rw [Category.id_comp, Category.id_comp])
      have hm2 :
          step ≫ (Over.homMk (l ≫ fst₀) rfl :
            Over.mk ((l ≫ fst₀) ≫ (WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι) ⟶
              Over.mk ((WV V ↘ (V.1 : Scheme.{u})) ≫ V.1.ι)) = kl :=
        Over.OverMorphism.ext (Category.id_comp (l ≫ fst₀))
      have hstep := congrArg ((Over.pullback g).map step ≫ ·) heq_φ
      rw [← Category.assoc _ _ (cV V), ← (Over.pullback g).map_comp,
        ← Category.assoc _ _ (cV V), ← (Over.pullback g).map_comp, hm1,
        ← Category.assoc _ _ (cV V), ← (Over.pullback g).map_comp, hm2] at hstep
      exact hstep.symm
    refine ⟨l, ⟨hl_fst, hl_snd⟩, fun l' ⟨_, hl'_snd⟩ ↦ ?_⟩
    rw [← cancel_mono UY.ι, hl'_snd, hl_snd]
  have _ : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc ι) := by
    refine ⟨fun {Y₀} p ↦ ?_⟩
    have hcov : IsOpenCover (fun V : S.affineOpens ↦ totalFst g p ⁻¹ᵁ V.1) := by
      rw [IsOpenCover, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top,
        Scheme.Hom.preimage_top]
    let 𝒰 : Y₀.OpenCover :=
      Y₀.openCoverOfIsOpenCover (fun V : S.affineOpens ↦ totalFst g p ⁻¹ᵁ V.1) hcov
    refine GrothendieckTopology.superset_covering _ ?_ 𝒰.mem_grothendieckTopology
    rintro Z _ ⟨W, a, _, ⟨V₀⟩, rfl⟩
    let V : S.affineOpens := V₀
    let _ : HasWeilRestriction (gV V) (X'V V) := hBase V
    let UY : Y₀.Opens := totalFst g p ⁻¹ᵁ V.1
    let fst₀ : (UY : Scheme.{u}) ⟶ WV V := (uOverOf V p).left
    refine (Presheaf.imageSieve (Sigma.desc ι) p).downward_closed ?_ a
    change ∃ g', (Sigma.desc ι).app (op (UY : Scheme.{u})) g' =
      (totalPresheaf g X').map UY.ι.op p
    refine ⟨(Sigma.ι (fun V' : S.affineOpens ↦ yoneda.obj (WV V')) V).app
      (op (UY : Scheme.{u})) fst₀, ?_⟩
    have hdesc :
        (Sigma.desc ι).app (op (UY : Scheme.{u}))
          ((Sigma.ι (fun V' : S.affineOpens ↦ yoneda.obj (WV V')) V).app
            (op (UY : Scheme.{u})) fst₀) = (ι V).app (op (UY : Scheme.{u})) fst₀ := by
      rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
    rw [hdesc]
    dsimp only [ι]; rw [yonedaEquiv_symm_app_apply]
    exact h_pullback_agree V p
  exact hasWeilRestriction_of_isRepresentable_totalPresheaf g
    (Scheme.LocalRepresentability.isRepresentable (F := F) hι)

end GluingLemma

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness exercising `weilRestrictionOpenLocus` and
`isOpenImmersion_weilRestrictionMap` over the nontrivial dual-number tangent bundle of `𝔸¹_ℤ`. -/
example :
    let B := DualNumber ℤ
    let C := Polynomial B
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
    ∃ (_ : IsFinite g),
      Nontrivial
        (weilRestrictionOpenLocus g (𝟙 (Spec (.of C)))
          ((weilRestriction g (Spec (.of C))).asOver (Spec (.of ℤ)))
          (weilRestrictionCounitSection g (Spec (.of C)))) := by
  let B := DualNumber ℤ
  let C := Polynomial B
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
  have hFin : IsFinite g :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨hFin, ?_⟩
  have htop :
      weilRestrictionOpenLocus g (𝟙 (Spec (.of C)))
        ((weilRestriction g (Spec (.of C))).asOver (Spec (.of ℤ)))
        (weilRestrictionCounitSection g (Spec (.of C))) = ⊤ := by
    rw [weilRestrictionOpenLocus_eq_top_iff]
    exact ⟨weilRestrictionCounitSection g (Spec (.of C)),
      Over.OverMorphism.ext (Category.comp_id _)⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (weilRestriction g (Spec (.of C)))
  exact ⟨⟨x, by rw [htop]; trivial⟩, ⟨y, by rw [htop]; trivial⟩,
    fun h ↦ hxy (congrArg Subtype.val h)⟩

end NonVacuity

end AlgebraicGeometry
