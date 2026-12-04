/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.GrothendieckRing
public import PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.SymmetricSpectrum
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Two-Categorical Operations, Small-Model Conjugation, and Grothendieck-Ring Sharpness

This module develops standalone 2-categorical operations on symmetric bimonoidal natural
isomorphisms, small-model transport and conjugation for essentially small tight symmetric
bimonoidal categories, underlying spectrum maps of commutative symmetric ring spectra, and
uniqueness and sharpness theorems for `K_0(Core FintypeCat)` and the initial symmetric spectrum.

## Main definitions

* `PaperLib.CategoryTheory.SymmBimonoidalNatIso.leftUnitor`, `rightUnitor`, `associator`,
  `whiskerLeft`, `whiskerRight`: 2-categorical unitors, associator, and whiskering on symmetric
  bimonoidal natural isomorphisms.
* `PaperLib.BimonoidalKTheory.commMonHom`: underlying morphism of symmetric spectra for a
  morphism in `CommMon PaperLib.SymmetricSpectrumUniv.{w}`.
* `PaperLib.BimonoidalKTheory.instSymmBimonoidalCategorySmallModel`,
  `PaperLib.BimonoidalKTheory.instIsGroupoidSmallModel`,
  `PaperLib.BimonoidalKTheory.smallModelConjugate`: small-model transport of tight symmetric
  bimonoidal categories, groupoids, and strong symmetric bimonoidal functors.

## Main results

* `PaperLib.BimonoidalKTheory.unique_ring_mul_extending_add_fintypeCore`: uniqueness of the ring
  multiplication on `GrothendieckRing.{w} (Core FintypeCat.{w})` extending its addition.
* `PaperLib.BimonoidalKTheory.not_isGroupoid_fintypeCat`: sharpness witness showing
  `FintypeCat.{w}` is not a groupoid.
* `PaperLib.BimonoidalKTheory.isEmpty_ringEquiv_initial_fintypeCore`: no multiplication structure on
  `(⊥_ PaperLib.SymmetricSpectrumUniv.{w}).stablePiZero` yields a ring equivalence with
  `GrothendieckRing.{w} (Core FintypeCat.{w})`.

## References

* A. D. Elmendorf and M. A. Mandell, *Rings, modules, and algebras in infinite loop space theory*,
  Adv. Math. 205 (2006), no. 1, 163–228, DOI `10.1016/j.aim.2005.07.007`.
* N. Johnson and D. Yau, *Bimonoidal Categories, $E_n$-Monoidal Categories, and Algebraic
  $K$-Theory*, AMS Math. Surveys Monogr. 258 (2024), DOI `10.1090/surv/285`.
* M. Hovey, B. Shipley, and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  no. 1, 149–208, DOI `10.1090/s0894-0347-99-00320-3`.
-/

public section

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace PaperLib

namespace CategoryTheory.SymmBimonoidalNatIso

open _root_.CategoryTheory _root_.CategoryTheory.Category

section TwoCategory

variable {B : Type u₄} {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₄} B] [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [SymmBimonoidalCategory B] [SymmBimonoidalCategory C]
  [SymmBimonoidalCategory D] [SymmBimonoidalCategory E]

/-- Left unitor `(id C).comp F ≅ F` as a symmetric bimonoidal natural isomorphism. -/
def leftUnitor (F : StrongSymmBimonoidalFunctor C D) :
    SymmBimonoidalNatIso ((StrongSymmBimonoidalFunctor.id C).comp F) F where
  iso := Functor.leftUnitor F.toFunctor
  add_unit := by
    change ((StrongSymmBimonoidalFunctor.id C).addMonoidal.comp F.addMonoidal).εIso.hom ≫ 𝟙 _ = _
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom]
    change F.addMonoidal.εIso.hom ≫ F.toFunctor.map (𝟙 _) = F.addMonoidal.εIso.hom
    rw [F.toFunctor.map_id, comp_id]
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫
        (F.addMonoidal.μIso X Y).hom =
      (((StrongSymmBimonoidalFunctor.id C).addMonoidal.comp F.addMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id, StrongSymmMonoidal.comp_μIso_hom]
    change (F.addMonoidal.μIso X Y).hom =
      (F.addMonoidal.μIso X Y).hom ≫ F.toFunctor.map (𝟙 _)
    rw [F.toFunctor.map_id, comp_id]
  mul_unit := by
    change ((StrongSymmBimonoidalFunctor.id C).mulMonoidal.comp F.mulMonoidal).εIso.hom ≫ 𝟙 _ = _
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom]
    change F.mulMonoidal.εIso.hom ≫ F.toFunctor.map (𝟙 _) = F.mulMonoidal.εIso.hom
    rw [F.toFunctor.map_id, comp_id]
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫
        (F.mulMonoidal.μIso X Y).hom =
      (((StrongSymmBimonoidalFunctor.id C).mulMonoidal.comp F.mulMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id, StrongSymmMonoidal.comp_μIso_hom]
    change (F.mulMonoidal.μIso X Y).hom =
      (F.mulMonoidal.μIso X Y).hom ≫ F.toFunctor.map (𝟙 _)
    rw [F.toFunctor.map_id, comp_id]

@[simp]
theorem leftUnitor_iso (F : StrongSymmBimonoidalFunctor C D) :
    (leftUnitor F).iso = Functor.leftUnitor F.toFunctor := by
  dsimp [leftUnitor]

/-- Right unitor `F.comp (id D) ≅ F` as a symmetric bimonoidal natural isomorphism. -/
def rightUnitor (F : StrongSymmBimonoidalFunctor C D) :
    SymmBimonoidalNatIso (F.comp (StrongSymmBimonoidalFunctor.id D)) F where
  iso := Functor.rightUnitor F.toFunctor
  add_unit := by
    change (F.addMonoidal.comp (StrongSymmBimonoidalFunctor.id D).addMonoidal).εIso.hom ≫ 𝟙 _ = _
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom]
    exact id_comp _
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫
        (F.addMonoidal.μIso X Y).hom =
      ((F.addMonoidal.comp (StrongSymmBimonoidalFunctor.id D).addMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id, StrongSymmMonoidal.comp_μIso_hom]
    exact (id_comp _).symm
  mul_unit := by
    change (F.mulMonoidal.comp (StrongSymmBimonoidalFunctor.id D).mulMonoidal).εIso.hom ≫ 𝟙 _ = _
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom]
    exact id_comp _
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := D)).tensorHom (𝟙 _) (𝟙 _) ≫
        (F.mulMonoidal.μIso X Y).hom =
      ((F.mulMonoidal.comp (StrongSymmBimonoidalFunctor.id D).mulMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id, StrongSymmMonoidal.comp_μIso_hom]
    exact (id_comp _).symm

@[simp]
theorem rightUnitor_iso (F : StrongSymmBimonoidalFunctor C D) :
    (rightUnitor F).iso = Functor.rightUnitor F.toFunctor := by
  dsimp [rightUnitor]

/-- Associator `((F.comp G).comp H) ≅ (F.comp (G.comp H))` as a symmetric bimonoidal natural
isomorphism. -/
def associator (F : StrongSymmBimonoidalFunctor C D) (G : StrongSymmBimonoidalFunctor D E)
    (H : StrongSymmBimonoidalFunctor E B) :
    SymmBimonoidalNatIso ((F.comp G).comp H) (F.comp (G.comp H)) where
  iso := Functor.associator F.toFunctor G.toFunctor H.toFunctor
  add_unit := by
    change ((F.addMonoidal.comp G.addMonoidal).comp H.addMonoidal).εIso.hom ≫ 𝟙 _ =
      (F.addMonoidal.comp (G.addMonoidal.comp H.addMonoidal)).εIso.hom
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom,
      StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom,
      H.toFunctor.map_comp, assoc]
    rfl
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := B)).tensorHom (𝟙 _) (𝟙 _) ≫
        ((F.addMonoidal.comp (G.addMonoidal.comp H.addMonoidal)).μIso X Y).hom =
      (((F.addMonoidal.comp G.addMonoidal).comp H.addMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      H.toFunctor.map_comp, assoc]
    rfl
  mul_unit := by
    change ((F.mulMonoidal.comp G.mulMonoidal).comp H.mulMonoidal).εIso.hom ≫ 𝟙 _ =
      (F.mulMonoidal.comp (G.mulMonoidal.comp H.mulMonoidal)).εIso.hom
    rw [comp_id, StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom,
      StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom,
      H.toFunctor.map_comp, assoc]
    rfl
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := B)).tensorHom (𝟙 _) (𝟙 _) ≫
        ((F.mulMonoidal.comp (G.mulMonoidal.comp H.mulMonoidal)).μIso X Y).hom =
      (((F.mulMonoidal.comp G.mulMonoidal).comp H.mulMonoidal).μIso X Y).hom ≫ 𝟙 _
    rw [SymmMonoidal.tensorHom_id, id_comp, comp_id,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      H.toFunctor.map_comp, assoc]
    rfl

@[simp]
theorem associator_iso (F : StrongSymmBimonoidalFunctor C D) (G : StrongSymmBimonoidalFunctor D E)
    (H : StrongSymmBimonoidalFunctor E B) :
    (associator F G H).iso = Functor.associator F.toFunctor G.toFunctor H.toFunctor := by
  dsimp [associator]

/-- Left whiskering `F.comp G₁ ≅ F.comp G₂` of a `SymmBimonoidalNatIso`. -/
def whiskerLeft (F : StrongSymmBimonoidalFunctor C D) {G₁ G₂ : StrongSymmBimonoidalFunctor D E}
    (η : SymmBimonoidalNatIso G₁ G₂) :
    SymmBimonoidalNatIso (F.comp G₁) (F.comp G₂) where
  iso := Functor.isoWhiskerLeft F.toFunctor η.iso
  add_unit := by
    change (F.addMonoidal.comp G₁.addMonoidal).εIso.hom ≫
        η.iso.hom.app (F.toFunctor.obj (SymmBimonoidalCategory.zeroObj C)) =
      (F.addMonoidal.comp G₂.addMonoidal).εIso.hom
    rw [StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom, assoc,
      η.iso.hom.naturality, ← assoc, η.add_unit]
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := E)).tensorHom
        (η.iso.hom.app (F.toFunctor.obj X)) (η.iso.hom.app (F.toFunctor.obj Y)) ≫
        ((F.addMonoidal.comp G₂.addMonoidal).μIso X Y).hom =
      ((F.addMonoidal.comp G₁.addMonoidal).μIso X Y).hom ≫
        η.iso.hom.app (F.toFunctor.obj (SymmBimonoidalCategory.addObj X Y))
    rw [StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      ← assoc, η.add_tensor, assoc, ← η.iso.hom.naturality, assoc]
  mul_unit := by
    change (F.mulMonoidal.comp G₁.mulMonoidal).εIso.hom ≫
        η.iso.hom.app (F.toFunctor.obj (SymmBimonoidalCategory.oneObj C)) =
      (F.mulMonoidal.comp G₂.mulMonoidal).εIso.hom
    rw [StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom, assoc,
      η.iso.hom.naturality, ← assoc, η.mul_unit]
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := E)).tensorHom
        (η.iso.hom.app (F.toFunctor.obj X)) (η.iso.hom.app (F.toFunctor.obj Y)) ≫
        ((F.mulMonoidal.comp G₂.mulMonoidal).μIso X Y).hom =
      ((F.mulMonoidal.comp G₁.mulMonoidal).μIso X Y).hom ≫
        η.iso.hom.app (F.toFunctor.obj (SymmBimonoidalCategory.mulObj X Y))
    rw [StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      ← assoc, η.mul_tensor, assoc, ← η.iso.hom.naturality, assoc]

@[simp]
theorem whiskerLeft_iso (F : StrongSymmBimonoidalFunctor C D)
    {G₁ G₂ : StrongSymmBimonoidalFunctor D E} (η : SymmBimonoidalNatIso G₁ G₂) :
    (whiskerLeft F η).iso = Functor.isoWhiskerLeft F.toFunctor η.iso := by
  dsimp [whiskerLeft]

/-- Right whiskering `F₁.comp G ≅ F₂.comp G` of a `SymmBimonoidalNatIso`. -/
def whiskerRight {F₁ F₂ : StrongSymmBimonoidalFunctor C D} (η : SymmBimonoidalNatIso F₁ F₂)
    (G : StrongSymmBimonoidalFunctor D E) :
    SymmBimonoidalNatIso (F₁.comp G) (F₂.comp G) where
  iso := Functor.isoWhiskerRight η.iso G.toFunctor
  add_unit := by
    change (F₁.addMonoidal.comp G.addMonoidal).εIso.hom ≫
        G.toFunctor.map (η.iso.hom.app (SymmBimonoidalCategory.zeroObj C)) =
      (F₂.addMonoidal.comp G.addMonoidal).εIso.hom
    rw [StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom, assoc,
      ← G.toFunctor.map_comp, η.add_unit]
  add_tensor X Y := by
    change (SymmBimonoidalCategory.add (C := E)).tensorHom
        (G.toFunctor.map (η.iso.hom.app X)) (G.toFunctor.map (η.iso.hom.app Y)) ≫
        ((F₂.addMonoidal.comp G.addMonoidal).μIso X Y).hom =
      ((F₁.addMonoidal.comp G.addMonoidal).μIso X Y).hom ≫
        G.toFunctor.map (η.iso.hom.app (SymmBimonoidalCategory.addObj X Y))
    rw [StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      ← assoc, G.addMonoidal.naturality, assoc, ← G.toFunctor.map_comp, η.add_tensor,
      G.toFunctor.map_comp, assoc]
  mul_unit := by
    change (F₁.mulMonoidal.comp G.mulMonoidal).εIso.hom ≫
        G.toFunctor.map (η.iso.hom.app (SymmBimonoidalCategory.oneObj C)) =
      (F₂.mulMonoidal.comp G.mulMonoidal).εIso.hom
    rw [StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_εIso_hom, assoc,
      ← G.toFunctor.map_comp, η.mul_unit]
  mul_tensor X Y := by
    change (SymmBimonoidalCategory.mul (C := E)).tensorHom
        (G.toFunctor.map (η.iso.hom.app X)) (G.toFunctor.map (η.iso.hom.app Y)) ≫
        ((F₂.mulMonoidal.comp G.mulMonoidal).μIso X Y).hom =
      ((F₁.mulMonoidal.comp G.mulMonoidal).μIso X Y).hom ≫
        G.toFunctor.map (η.iso.hom.app (SymmBimonoidalCategory.mulObj X Y))
    rw [StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      ← assoc, G.mulMonoidal.naturality, assoc, ← G.toFunctor.map_comp, η.mul_tensor,
      G.toFunctor.map_comp, assoc]

@[simp]
theorem whiskerRight_iso {F₁ F₂ : StrongSymmBimonoidalFunctor C D} (η : SymmBimonoidalNatIso F₁ F₂)
    (G : StrongSymmBimonoidalFunctor D E) :
    (whiskerRight η G).iso = Functor.isoWhiskerRight η.iso G.toFunctor := by
  dsimp [whiskerRight]

end TwoCategory

end CategoryTheory.SymmBimonoidalNatIso

namespace BimonoidalKTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.Core PaperLib.CategoryTheory.SymmBimonoidalCategory

/-- Underlying morphism `R.X ⟶ S.X` of a morphism `f : R ⟶ S` in
`CommMon SymmetricSpectrumUniv.{w}`, typed directly on `.X` to avoid unfolding
`CommMon.toMon` against `DayConvolution` morphisms during unification. -/
@[expose]
def commMonHom {R S : CommMon SymmetricSpectrumUniv.{w}} (f : R ⟶ S) : R.X ⟶ S.X :=
  f.hom.hom

@[simp]
theorem commMonHom_id (R : CommMon SymmetricSpectrumUniv.{w}) :
    commMonHom (𝟙 R) = 𝟙 R.X :=
  rfl

@[simp]
theorem commMonHom_comp {R S T : CommMon SymmetricSpectrumUniv.{w}}
    (f : R ⟶ S) (g : S ⟶ T) :
    commMonHom (f ≫ g) = commMonHom f ≫ commMonHom g :=
  rfl

/-- Uniqueness of ring multiplication on `K_0(Core FintypeCat.{w})`: the cartesian-product ring
multiplication is the unique binary operation right-distributing over disjoint union
`(⊕, PEmpty)` with left multiplicative unit `[PUnit]`. -/
theorem unique_ring_mul_extending_add_fintypeCore
    (m : SymmBimonoidalCategory.GrothendieckRing.{w} (Core FintypeCat.{w}) →
      SymmBimonoidalCategory.GrothendieckRing.{w} (Core FintypeCat.{w}) →
      SymmBimonoidalCategory.GrothendieckRing.{w} (Core FintypeCat.{w}))
    (h_one_left : ∀ b, m 1 b = b)
    (h_right_distrib : ∀ a b c, m (a + b) c = m a c + m b c) :
    m = (· * ·) := by
  let R := SymmBimonoidalCategory.GrothendieckRing.{w} (Core FintypeCat.{w})
  let e : R ≃+* ℤ := SymmBimonoidalCategory.GrothendieckRing.fintypeCoreEquivInt.{w}
  have h_zero_left : ∀ b : R, m 0 b = 0 := fun b => by
    have h := h_right_distrib 0 0 b
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (m 0 b)).symm)
  have h_neg_left : ∀ a b : R, m (-a) b = -m a b := fun a b => by
    apply eq_neg_of_add_eq_zero_left
    rw [← h_right_distrib, neg_add_cancel, h_zero_left]
  have h_nat : ∀ (n : ℕ) (b : R), m (n : R) b = (n : R) * b := fun n b => by
    induction n with
    | zero => rw [Nat.cast_zero, h_zero_left, zero_mul]
    | succ k ih => rw [Nat.cast_succ, h_right_distrib, ih, h_one_left, add_mul, one_mul]
  have h_int : ∀ (z : ℤ) (b : R), m (z : R) b = (z : R) * b := fun z b => by
    cases z with
    | ofNat n =>
      change m (n : R) b = (n : R) * b
      exact h_nat n b
    | negSucc n =>
      rw [Int.cast_negSucc, h_neg_left, h_nat, neg_mul]
  funext a b
  have ha : a = (e a : R) := by
    apply e.injective
    simp
  rw [ha, h_int]

/-- Sharpness witness for groupoid hypotheses in bimonoidal $K$-theory: the full category
`FintypeCat.{w}` (with non-invertible functions, where `PEmpty → PUnit` is initial) is not a
groupoid. -/
theorem not_isGroupoid_fintypeCat : ¬ IsGroupoid FintypeCat.{w} := by
  intro _
  let f : FintypeCat.of PEmpty.{w + 1} ⟶ FintypeCat.of PUnit.{w + 1} :=
    FintypeCat.homMk fun e => nomatch e
  have hf : IsIso f := inferInstance
  let g : FintypeCat.of PUnit.{w + 1} ⟶ FintypeCat.of PEmpty.{w + 1} := inv f
  exact nomatch g PUnit.unit

/-- Non-degeneracy witness for the initial symmetric spectrum: no multiplication structure on
the zeroth stable homotopy group of `⊥_ SymmetricSpectrumUniv.{w}` can yield a
ring equivalence with `K_0(Core FintypeCat.{w})`. -/
theorem isEmpty_ringEquiv_initial_fintypeCore
    (_ : Mul (⊥_ SymmetricSpectrumUniv.{w}).stablePiZero) :
    IsEmpty ((⊥_ SymmetricSpectrumUniv.{w}).stablePiZero ≃+*
      SymmBimonoidalCategory.GrothendieckRing.{w} (Core FintypeCat.{w})) :=
  ⟨fun e =>
    have : Nontrivial (⊥_ SymmetricSpectrumUniv.{w}).stablePiZero := e.toEquiv.nontrivial
    false_of_nontrivial_of_subsingleton (⊥_ SymmetricSpectrumUniv.{w}).stablePiZero⟩

section EssentiallySmall

/-- Transported tight symmetric bimonoidal structure on `SmallModel.{w} C` along
`equivSmallModel.{w} C`. -/
noncomputable instance instSymmBimonoidalCategorySmallModel (C : Type u₁) [Category.{v₁} C]
    [SymmBimonoidalCategory C] [EssentiallySmall.{w} C] :
    SymmBimonoidalCategory (SmallModel.{w} C) :=
  SymmBimonoidalCategory.ofEquivalence (equivSmallModel.{w} C)

/-- `SmallModel.{w} C` inherits `IsGroupoid` from `C` since `(equivSmallModel.{w} C).inverse`
reflects isomorphisms. -/
noncomputable scoped instance instIsGroupoidSmallModel
    (C : Type u₁) [Category.{v₁} C] [IsGroupoid C] [EssentiallySmall.{w} C] :
    IsGroupoid (SmallModel.{w} C) :=
  isGroupoid_of_reflects_iso (equivSmallModel.{w} C).inverse

/-- Conjugate a `StrongSymmBimonoidalFunctor` `F : C → D` across `equivSmallModel.{w}` to obtain a
`StrongSymmBimonoidalFunctor (SmallModel.{w} C) (SmallModel.{w} D)`. -/
noncomputable def smallModelConjugate {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D]
    [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w} D]
    (F : StrongSymmBimonoidalFunctor C D) :
    StrongSymmBimonoidalFunctor (SmallModel.{w} C) (SmallModel.{w} D) :=
  ((StrongSymmBimonoidalFunctor.ofEquivalenceInverse (equivSmallModel.{w} C)).comp F).comp
    (StrongSymmBimonoidalFunctor.ofEquivalenceFunctor (equivSmallModel.{w} D))

@[simp]
theorem smallModelConjugate_toFunctor {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D]
    [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w} D]
    (F : StrongSymmBimonoidalFunctor C D) :
    (smallModelConjugate.{w} F).toFunctor =
      ((equivSmallModel.{w} C).inverse ⋙ F.toFunctor) ⋙ (equivSmallModel.{w} D).functor := by
  simp [smallModelConjugate, StrongSymmBimonoidalFunctor.toFunctor_ofEquivalenceInverse,
    StrongSymmBimonoidalFunctor.toFunctor_ofEquivalenceFunctor]

end EssentiallySmall

end BimonoidalKTheory

end PaperLib
