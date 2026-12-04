/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting

import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks

/-!
# Weak Pullbacks, Beck--Chevalley Calculus, and Difunctional Relations

This module develops a `CommSq`-based categorical API for weak pullback squares
(`CategoryTheory.IsWeakPullback`), their equivalence with weak-pullback preservation
(`CategoryTheory.IsWeakPullback.preservesWeakPullbacks_iff`,
`CategoryTheory.Functor.PreservesWeakPullbacks.map_isWeakPullback`), elementwise, split-epi, and
Beck--Chevalley characterizations in `Type u` (`CategoryTheory.isWeakPullback_types_iff`,
`CategoryTheory.isWeakPullback_types_iff_splitEpi`,
`CategoryTheory.isWeakPullback_types_iff_cograph_comp_graph`), the relational adjunction laws
between `Function.graph` and `PaperLib.Function.cograph`
(`CategoryTheory.graph_leftAdjoint_cograph`, `CategoryTheory.splitEpi_cograph_comp_graph`,
`CategoryTheory.splitMono_graph_comp_cograph`), and Riguet's theory of difunctional relations and
relational collages (`SetRel.IsDifunctional`, `SetRel.collage`, `SetRel.collageLift`,
`SetRel.isDifunctional_iff_exists_cospan`, `SetRel.isWeakPullback_collage_of_isDifunctional`), with
`ULift.{u} Bool` separating witnesses.

## Main definitions

* `CategoryTheory.IsWeakPullback`, `CategoryTheory.IsWeakPullback.cone`,
  `CategoryTheory.IsWeakPullback.isWeakLimit`, `CategoryTheory.IsWeakPullback.lift`: `CommSq`-based
  weak pullback squares and mediating lifts.
* `SetRel.IsDifunctional`: Riguet's difunctional binary relations `R.comp (R.inv.comp R) ≤ R`.
* `SetRel.collage`, `SetRel.collageInl`, `SetRel.collageInr`, `SetRel.collageLift`: relational
  collage (cotabulator) pushouts in `Type u` and their universal mediating maps.

## Main results

* `CategoryTheory.IsPullback.isWeakPullback`, `CategoryTheory.IsWeakPullback.flip`,
  `CategoryTheory.IsWeakPullback.flip_iff`, `CategoryTheory.IsWeakPullback.of_iso`,
  `CategoryTheory.IsWeakPullback.isWeakPullback_iff_isSplitEpi_pullbackLift`: closure, symmetry,
  isomorphism invariance, and split-epimorphism criterion for weak pullback squares.
* `CategoryTheory.IsWeakPullback.preservesWeakPullbacks_iff`,
  `CategoryTheory.Functor.PreservesWeakPullbacks.map_isPullback`,
  `CategoryTheory.IsWeakPullback.map`,
  `CategoryTheory.Functor.PreservesWeakPullbacks.map_isWeakPullback`: preservation of weak
  pullbacks by functors.
* `CategoryTheory.isWeakPullback_types_iff`, `CategoryTheory.isWeakPullback_types_iff_splitEpi`,
  `CategoryTheory.isWeakPullback_types_iff_surjective`,
  `CategoryTheory.isWeakPullback_types_iff_cograph_comp_graph`: elementwise, split-epi,
  surjectivity, and Beck--Chevalley characterizations of weak pullbacks in `Type u`.
* `CategoryTheory.id_le_graph_comp_cograph`, `CategoryTheory.cograph_comp_graph_le_id`,
  `CategoryTheory.graph_leftAdjoint_cograph`, `CategoryTheory.splitEpi_cograph_comp_graph`,
  `CategoryTheory.splitMono_graph_comp_cograph`: graph/cograph unit, counit, and inverse laws.
* `SetRel.isDifunctional_iff`, `SetRel.IsEquiv.isDifunctional`, `SetRel.isDifunctional_inv`,
  `SetRel.isDifunctional_graph_comp_cograph`: basic closure and zigzag characterization of
  difunctional relations.
* `SetRel.isPushout_collage`, `SetRel.collageLift_unique`,
  `SetRel.isDifunctional_iff_eq_graph_collageInl_comp_cograph_collageInr`,
  `SetRel.isDifunctional_iff_exists_cospan`, `SetRel.isWeakPullback_collage_iff_isDifunctional`,
  `SetRel.isWeakPullback_collage_of_isDifunctional`: cotabulator universal property and the
  Riguet--Carboni--Kelly--Wood characterization of difunctionality.
* `CategoryTheory.exists_isWeakPullback_not_isPullback`,
  `SetRel.exists_isDifunctional_not_isEquiv`, `SetRel.exists_not_isDifunctional`: separation
  witnesses on `ULift.{u} Bool`.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Cambridge
  University Press, 1994.
* P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library,
  North-Holland, Amsterdam, 1990, `doi:10.1016/s0924-6509(08)x7003-5`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* J. Riguet, *Relations binaires, fermetures, correspondances de Galois*, Bull. Soc. Math. France
  **76** (1948), 114–155, `doi:10.24033/bsmf.1401`.

## Tags

weak pullback, Beck-Chevalley, difunctional relation, cotabulator, collage, allegory
-/

public section

namespace CategoryTheory

section IsWeakPullback

variable {C : Type*} [Category* C]

/-- The proposition that a commuting square `(fst : P ⟶ X, snd : P ⟶ Y, f : X ⟶ Z, g : Y ⟶ Z)`
is a weak pullback square (every cone over `(f, g)` admits a factorization through `P`). -/
structure IsWeakPullback {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) : Prop extends CommSq fst snd f g where
  /-- The underlying pullback cone is a weak limit cone. -/
  isWeakLimit' : Nonempty (Limits.IsWeakLimit (Limits.PullbackCone.mk _ _ w))

namespace IsWeakPullback

variable {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The `Limits.PullbackCone f g` implicit in `IsWeakPullback fst snd f g`. -/
@[expose] def cone (h : IsWeakPullback fst snd f g) : Limits.PullbackCone f g := h.toCommSq.cone

/-- The first projection of `h.cone` is `fst`. -/
@[simp] theorem cone_fst (h : IsWeakPullback fst snd f g) : h.cone.fst = fst := rfl

/-- The second projection of `h.cone` is `snd`. -/
@[simp] theorem cone_snd (h : IsWeakPullback fst snd f g) : h.cone.snd = snd := rfl

/-- Extract a `Limits.IsWeakLimit` witness from `IsWeakPullback fst snd f g`. -/
noncomputable def isWeakLimit (h : IsWeakPullback fst snd f g) : Limits.IsWeakLimit h.cone :=
  h.isWeakLimit'.some

/-- Given a weak pullback square and `h : W ⟶ X`, `k : W ⟶ Y` with `h ≫ f = k ≫ g`, obtain a
mediating morphism `W ⟶ P`. -/
noncomputable def lift (hP : IsWeakPullback fst snd f g) {W : C} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : W ⟶ P :=
  Limits.PullbackCone.IsWeakLimit.lift hP.isWeakLimit h k w

/-- First projection compatibility for `IsWeakPullback.lift`. -/
@[reassoc (attr := simp)]
lemma lift_fst (hP : IsWeakPullback fst snd f g) {W : C} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : hP.lift h k w ≫ fst = h :=
  Limits.PullbackCone.IsWeakLimit.lift_fst hP.isWeakLimit h k w

/-- Second projection compatibility for `IsWeakPullback.lift`. -/
@[reassoc (attr := simp)]
lemma lift_snd (hP : IsWeakPullback fst snd f g) {W : C} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : hP.lift h k w ≫ snd = k :=
  Limits.PullbackCone.IsWeakLimit.lift_snd hP.isWeakLimit h k w

/-- Existence of a mediating morphism into a weak pullback square. -/
lemma exists_lift (hP : IsWeakPullback fst snd f g) {W : C} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : ∃ l : W ⟶ P, l ≫ fst = h ∧ l ≫ snd = k :=
  ⟨hP.lift h k w, by simp, by simp⟩

/-- Construct `IsWeakPullback` from a `Limits.IsWeakLimit` witness on a `PullbackCone`. -/
theorem of_isWeakLimit {c : Limits.PullbackCone f g} (h : Limits.IsWeakLimit c) :
    IsWeakPullback c.fst c.snd f g where
  w := c.condition
  isWeakLimit' :=
    ⟨Limits.IsWeakLimit.ofIsoWeakLimit h
      (Limits.PullbackCone.ext (Iso.refl _) (by simp) (by simp))⟩

/-- Variant of `IsWeakPullback.of_isWeakLimit` taking an explicit `CommSq`. -/
theorem of_isWeakLimit' (w : CommSq fst snd f g) (h : Limits.IsWeakLimit w.cone) :
    IsWeakPullback fst snd f g :=
  of_isWeakLimit h

/-- Flipping a weak pullback square along the diagonal yields a weak pullback square. -/
theorem flip (h : IsWeakPullback fst snd f g) : IsWeakPullback snd fst g f where
  w := h.w.symm
  isWeakLimit' := by
    let hw := h.isWeakLimit
    refine ⟨Limits.PullbackCone.IsWeakLimit.mk h.w.symm (fun s ↦
      hw.lift (Limits.PullbackCone.mk s.snd s.fst s.condition.symm)) ?_ ?_⟩
    · intro s; exact hw.fac (Limits.PullbackCone.mk s.snd s.fst s.condition.symm) .right
    · intro s; exact hw.fac (Limits.PullbackCone.mk s.snd s.fst s.condition.symm) .left

/-- A square is a weak pullback square if and only if its diagonal flip is. -/
theorem flip_iff : IsWeakPullback fst snd f g ↔ IsWeakPullback snd fst g f := ⟨flip, flip⟩

/-- Transport `IsWeakPullback` across an isomorphism of commuting squares. -/
lemma of_iso (h : IsWeakPullback fst snd f g)
    {P' X' Y' Z' : C} {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (e₁ : P ≅ P') (e₂ : X ≅ X') (e₃ : Y ≅ Y') (e₄ : Z ≅ Z')
    (commfst : fst ≫ e₂.hom = e₁.hom ≫ fst') (commsnd : snd ≫ e₃.hom = e₁.hom ≫ snd')
    (commf : f ≫ e₄.hom = e₂.hom ≫ f') (commg : g ≫ e₄.hom = e₃.hom ≫ g') :
    IsWeakPullback fst' snd' f' g' := by
  have w' : fst' ≫ f' = snd' ≫ g' := by
    rw [← cancel_epi e₁.hom, ← reassoc_of% commfst, ← commf,
      ← reassoc_of% commsnd, ← commg, h.w_assoc]
  have hf : e₂.inv ≫ f = f' ≫ e₄.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← commf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hg : e₃.inv ≫ g = g' ≫ e₄.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← commg, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine ⟨⟨w'⟩, ⟨Limits.PullbackCone.IsWeakLimit.mk w' (fun s ↦ ?_) ?_ ?_⟩⟩
  · refine h.lift (s.fst ≫ e₂.inv) (s.snd ≫ e₃.inv) ?_ ≫ e₁.hom
    rw [Category.assoc, hf, Category.assoc, hg, ← Category.assoc, ← Category.assoc, s.condition]
  · intro s
    rw [Category.assoc, ← commfst, ← Category.assoc, h.lift_fst, Category.assoc,
      e₂.inv_hom_id, Category.comp_id]
  · intro s
    rw [Category.assoc, ← commsnd, ← Category.assoc, h.lift_snd, Category.assoc,
      e₃.inv_hom_id, Category.comp_id]

/-- When `(f, g)` admits a categorical pullback, a commuting square is a weak pullback if and
only if the universal mediating morphism `P ⟶ pullback f g` is a split epimorphism. -/
theorem isWeakPullback_iff_isSplitEpi_pullbackLift [Limits.HasPullback f g]
    (h : fst ≫ f = snd ≫ g) :
    IsWeakPullback fst snd f g ↔ IsSplitEpi (Limits.pullback.lift fst snd h) := by
  constructor
  · intro hwp
    exact ⟨⟨⟨hwp.lift (Limits.pullback.fst f g) (Limits.pullback.snd f g)
      Limits.pullback.condition, Limits.pullback.hom_ext (by simp) (by simp)⟩⟩⟩
  · intro _
    let u := Limits.pullback.lift fst snd h
    have hfst : section_ u ≫ fst = Limits.pullback.fst f g := by
      rw [← show u ≫ Limits.pullback.fst f g = fst from Limits.pullback.lift_fst fst snd h,
        ← Category.assoc, IsSplitEpi.id u, Category.id_comp]
    have hsnd : section_ u ≫ snd = Limits.pullback.snd f g := by
      rw [← show u ≫ Limits.pullback.snd f g = snd from Limits.pullback.lift_snd fst snd h,
        ← Category.assoc, IsSplitEpi.id u, Category.id_comp]
    refine ⟨⟨h⟩, ⟨Limits.PullbackCone.IsWeakLimit.mk h (fun s ↦
      Limits.pullback.lift s.fst s.snd s.condition ≫ section_ u) ?_ ?_⟩⟩
    · intro s; rw [Category.assoc, hfst, Limits.pullback.lift_fst]
    · intro s; rw [Category.assoc, hsnd, Limits.pullback.lift_snd]

/-- A functor `F : C ⥤ D` preserves weak pullbacks if and only if it maps every `IsPullback`
square in `C` to an `IsWeakPullback` square in `D`. -/
theorem preservesWeakPullbacks_iff {D : Type*} [Category* D] (F : C ⥤ D) :
    PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F ↔
      ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
        IsPullback fst snd f g → IsWeakPullback (F.map fst) (F.map snd) (F.map f) (F.map g) := by
  constructor
  · intro hF P X Y Z fst snd f g hpb
    obtain ⟨hw⟩ := hF.preservesWeakPullback hpb.cone hpb.isLimit
    have w : F.map fst ≫ F.map f = F.map snd ≫ F.map g := by rw [← F.map_comp, hpb.w, F.map_comp]
    let d := Limits.PullbackCone.mk (F.map fst) (F.map snd) w
    let α := Limits.cospanCompIso F f g
    let wIso : (Limits.Cone.postcompose α.hom).obj (F.mapCone hpb.cone) ≅ d :=
      Limits.Cone.ext (Iso.refl _)
        (by rintro (_ | _ | _) <;> dsimp [α, d, IsPullback.cone, CommSq.cone] <;> simp)
    exact ⟨⟨w⟩, (Limits.IsWeakLimit.iff_of_natIso_of_iso α (F.mapCone hpb.cone) d wIso).mp ⟨hw⟩⟩
  · intro h
    refine ⟨fun {X Y Z f g} c hc ↦ ?_⟩
    have hwp := h (IsPullback.of_isLimit hc)
    let d := Limits.PullbackCone.mk (F.map c.fst) (F.map c.snd) hwp.w
    let α := Limits.cospanCompIso F f g
    let wIso : (Limits.Cone.postcompose α.hom).obj (F.mapCone c) ≅ d :=
      Limits.Cone.ext (Iso.refl _) (by
        rintro (_ | _ | _) <;> dsimp [α, d] <;> simp [← c.w Limits.WalkingCospan.Hom.inl])
    exact (Limits.IsWeakLimit.iff_of_natIso_of_iso α (F.mapCone c) d wIso).mpr ⟨hwp.isWeakLimit⟩

end IsWeakPullback

/-- Every pullback square is a weak pullback square. -/
theorem IsPullback.isWeakPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) : IsWeakPullback fst snd f g where
  w := h.w
  isWeakLimit' := ⟨h.isLimit.isWeakLimit⟩

/-- A weak-pullback-preserving functor sends any `IsPullback` square to an `IsWeakPullback`
square. -/
theorem Functor.PreservesWeakPullbacks.map_isPullback {D : Type*} [Category* D] (F : C ⥤ D)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F] {P X Y Z : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    IsWeakPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  (IsWeakPullback.preservesWeakPullbacks_iff F).mp ‹_› h

/-- Over a cospan admitting a categorical pullback, a weak-pullback-preserving functor sends any
`IsWeakPullback` square to an `IsWeakPullback` square. -/
theorem IsWeakPullback.map {D : Type*} [Category* D] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Limits.HasPullback f g] (h : IsWeakPullback fst snd f g)
    (F : C ⥤ D) [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F] :
    IsWeakPullback (F.map fst) (F.map snd) (F.map f) (F.map g) := by
  have hFpb := Functor.PreservesWeakPullbacks.map_isPullback F (IsPullback.of_hasPullback f g)
  let s := h.lift (Limits.pullback.fst f g) (Limits.pullback.snd f g) Limits.pullback.condition
  have hsfst : s ≫ fst = Limits.pullback.fst f g := by simp [s]
  have hssnd : s ≫ snd = Limits.pullback.snd f g := by simp [s]
  have w : F.map fst ≫ F.map f = F.map snd ≫ F.map g := by rw [← F.map_comp, h.w, F.map_comp]
  refine ⟨⟨w⟩, ⟨Limits.PullbackCone.IsWeakLimit.mk w
    (fun t ↦ hFpb.lift t.fst t.snd t.condition ≫ F.map s) ?_ ?_⟩⟩
  · intro t; rw [Category.assoc, ← F.map_comp, hsfst, hFpb.lift_fst]
  · intro t; rw [Category.assoc, ← F.map_comp, hssnd, hFpb.lift_snd]

end IsWeakPullback

section TypesWeakPullbacks

universe u v

/-- Elementwise characterization of weak pullback squares in `Type u`. -/
theorem isWeakPullback_types_iff {P X Y Z : Type u} (fst : P → X) (snd : P → Y) (f : X → Z)
    (g : Y → Z) :
    IsWeakPullback (↾fst) (↾snd) (↾f) (↾g) ↔
      f ∘ fst = g ∘ snd ∧ ∀ x y, f x = g y → ∃ p, fst p = x ∧ snd p = y := by
  constructor
  · intro h
    refine ⟨funext fun p ↦ ConcreteCategory.congr_hom h.w p, fun x y hxy ↦ ?_⟩
    have hw : (↾fun _ : PUnit.{u + 1} ↦ x) ≫ (↾f) = (↾fun _ : PUnit.{u + 1} ↦ y) ≫ (↾g) :=
      TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ hxy
    obtain ⟨l, hl₁, hl₂⟩ := h.exists_lift (↾fun _ : PUnit.{u + 1} ↦ x)
      (↾fun _ : PUnit.{u + 1} ↦ y) hw
    exact ⟨l PUnit.unit, ConcreteCategory.congr_hom hl₁ PUnit.unit,
      ConcreteCategory.congr_hom hl₂ PUnit.unit⟩
  · rintro ⟨hw, hex⟩
    have hcomm : (↾fst) ≫ (↾f) = (↾snd) ≫ (↾g) := by ext p; exact congrFun hw p
    refine ⟨⟨hcomm⟩, ⟨Limits.PullbackCone.IsWeakLimit.mk hcomm (fun s ↦
      ↾fun z ↦ Classical.choose (hex (s.fst z) (s.snd z)
        (ConcreteCategory.congr_hom s.condition z))) ?_ ?_⟩⟩
    · intro s; ext z
      exact (Classical.choose_spec (hex (s.fst z) (s.snd z)
        (ConcreteCategory.congr_hom s.condition z))).1
    · intro s; ext z
      exact (Classical.choose_spec (hex (s.fst z) (s.snd z)
        (ConcreteCategory.congr_hom s.condition z))).2

/-- A commuting square in `Type u` is a weak pullback if and only if the canonical map
`P → Limits.Types.PullbackObj (↾f) (↾g)` admits a right inverse (split epimorphism). -/
theorem isWeakPullback_types_iff_splitEpi {P X Y Z : Type u} {fst : P → X} {snd : P → Y}
    {f : X → Z} {g : Y → Z} (h : (↾fst) ≫ (↾f) = (↾snd) ≫ (↾g)) :
    IsWeakPullback (↾fst) (↾snd) (↾f) (↾g) ↔
      ∃ s : Limits.Types.PullbackObj (↾f) (↾g) → P,
        (Limits.PullbackCone.toPullbackObj
          (Limits.PullbackCone.mk (↾fst) (↾snd) h) ∘ s) = id := by
  constructor
  · intro hwp
    let c := Limits.Types.pullbackCone (↾f) (↾g)
    obtain ⟨s, hs₁, hs₂⟩ := hwp.exists_lift c.fst c.snd c.condition
    refine ⟨s, funext fun q ↦ Subtype.ext <| Prod.ext ?_ ?_⟩
    · exact ConcreteCategory.congr_hom hs₁ q
    · exact ConcreteCategory.congr_hom hs₂ q
  · rintro ⟨s, hs⟩
    rw [isWeakPullback_types_iff]
    refine ⟨funext fun p ↦ ConcreteCategory.congr_hom h p, fun x y hxy ↦ ?_⟩
    have hq := Prod.ext_iff.mp (Subtype.ext_iff.mp (congrFun hs ⟨(x, y), hxy⟩))
    exact ⟨s ⟨(x, y), hxy⟩, hq.1, hq.2⟩

/-- A commuting square in `Type u` is a weak pullback if and only if the canonical map
`P → Limits.Types.PullbackObj (↾f) (↾g)` is surjective. -/
theorem isWeakPullback_types_iff_surjective {P X Y Z : Type u} {fst : P → X} {snd : P → Y}
    {f : X → Z} {g : Y → Z} (h : (↾fst) ≫ (↾f) = (↾snd) ≫ (↾g)) :
    IsWeakPullback (↾fst) (↾snd) (↾f) (↾g) ↔
      Function.Surjective
        (Limits.PullbackCone.toPullbackObj (Limits.PullbackCone.mk (↾fst) (↾snd) h)) := by
  rw [isWeakPullback_types_iff_splitEpi h, Function.surjective_iff_hasRightInverse]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, congrFun hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, funext hs⟩⟩

/-- Beck--Chevalley characterization of weak pullbacks in `Type u`: a square is a weak pullback if
and only if `(PaperLib.Function.cograph fst).comp (Function.graph snd) =
(Function.graph f).comp (PaperLib.Function.cograph g)`. -/
theorem isWeakPullback_types_iff_cograph_comp_graph {P X Y Z : Type u} (fst : P → X)
    (snd : P → Y) (f : X → Z) (g : Y → Z) :
    IsWeakPullback (↾fst) (↾snd) (↾f) (↾g) ↔
      (PaperLib.Function.cograph fst).comp (Function.graph snd) =
        (Function.graph f).comp (PaperLib.Function.cograph g) := by
  rw [isWeakPullback_types_iff]
  constructor
  · rintro ⟨hw, hex⟩
    ext ⟨x, y⟩
    simp only [SetRel.mem_comp, PaperLib.Function.mem_cograph, Function.mem_graph]
    constructor
    · rintro ⟨p, rfl, rfl⟩; exact ⟨f (fst p), rfl, (congrFun hw p).symm⟩
    · rintro ⟨_, rfl, hz⟩; exact hex x y hz.symm
  · intro heq
    refine ⟨?_, fun x y hxy ↦ ?_⟩
    · ext p
      have hp : (fst p, snd p) ∈ (PaperLib.Function.cograph fst).comp (Function.graph snd) :=
        ⟨p, rfl, rfl⟩
      rw [heq] at hp
      rcases hp with ⟨z, hfx, hgy⟩
      exact hfx.trans hgy.symm
    · have hmem : (x, y) ∈ (Function.graph f).comp (PaperLib.Function.cograph g) :=
        ⟨f x, rfl, hxy.symm⟩
      rw [← heq] at hmem
      exact hmem

/-- Unit of the relational adjunction `Function.graph f ⊣ PaperLib.Function.cograph f`. -/
theorem id_le_graph_comp_cograph {A : Type*} {B : Type*} (f : A → B) :
    SetRel.id ≤ (Function.graph f).comp (PaperLib.Function.cograph f) := by
  rintro ⟨a, a'⟩ (rfl : a = a'); exact ⟨f a, rfl, rfl⟩

/-- Counit of the relational adjunction `Function.graph f ⊣ PaperLib.Function.cograph f`. -/
theorem cograph_comp_graph_le_id {A : Type*} {B : Type*} (f : A → B) :
    (PaperLib.Function.cograph f).comp (Function.graph f) ≤ SetRel.id := by
  rintro ⟨b₁, b₂⟩ ⟨a, ha₁, ha₂⟩; exact ha₁.symm.trans ha₂

/-- Relational adjunction unit/counit laws for `Function.graph f` and
`PaperLib.Function.cograph f`. -/
theorem graph_leftAdjoint_cograph {A : Type*} {B : Type*} (f : A → B) :
    SetRel.id ≤ (Function.graph f).comp (PaperLib.Function.cograph f) ∧
      (PaperLib.Function.cograph f).comp (Function.graph f) ≤ SetRel.id :=
  ⟨id_le_graph_comp_cograph f, cograph_comp_graph_le_id f⟩

/-- If `f : A → B` has a right inverse `s : B → A` (`f ∘ s = id`), then
`(PaperLib.Function.cograph f).comp (Function.graph f) = SetRel.id`. -/
theorem splitEpi_cograph_comp_graph {A : Type*} {B : Type*} (f : A → B) (s : B → A)
    (hs : f ∘ s = id) : (PaperLib.Function.cograph f).comp (Function.graph f) = SetRel.id := by
  refine le_antisymm (cograph_comp_graph_le_id f) ?_
  rintro ⟨b₁, b₂⟩ (rfl : b₁ = b₂); exact ⟨s b₁, congrFun hs b₁, congrFun hs b₁⟩

/-- If `f : A → B` has a left inverse `r : B → A` (`r ∘ f = id`), then
`(Function.graph f).comp (PaperLib.Function.cograph f) = SetRel.id`. -/
theorem splitMono_graph_comp_cograph {A : Type*} {B : Type*} (f : A → B) (r : B → A)
    (hr : r ∘ f = id) : (Function.graph f).comp (PaperLib.Function.cograph f) = SetRel.id := by
  refine le_antisymm ?_ (id_le_graph_comp_cograph f)
  rintro ⟨a₁, a₂⟩ ⟨b, hb₁, hb₂⟩
  change f a₁ = b at hb₁
  change f a₂ = b at hb₂
  have h₁ : r (f a₁) = a₁ := congrFun hr a₁
  have h₂ : r (f a₂) = a₂ := congrFun hr a₂
  rw [← h₁, ← h₂, hb₁, hb₂]; rfl

/-- A functor `F : Type u ⥤ Type v` preserving weak pullbacks maps every `IsWeakPullback` square
in `Type u` to an `IsWeakPullback` square in `Type v`. -/
theorem Functor.PreservesWeakPullbacks.map_isWeakPullback (F : Type u ⥤ Type v)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F] {P X Y Z : Type u} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsWeakPullback fst snd f g) :
    IsWeakPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  h.map F

/-- Concrete weak-pullback witness on `ULift.{u} Bool` over `PUnit.{u + 1}`. -/
theorem isWeakPullback_uliftBool_punit :
    IsWeakPullback (↾fun _ : ULift.{u} Bool ↦ PUnit.unit)
      (↾fun _ : ULift.{u} Bool ↦ PUnit.unit) (↾fun _ : PUnit.{u + 1} ↦ PUnit.unit)
      (↾fun _ : PUnit.{u + 1} ↦ PUnit.unit) := by
  rw [isWeakPullback_types_iff]; exact ⟨rfl, fun _ _ _ ↦ ⟨ULift.up false, rfl, rfl⟩⟩

/-- The weak-pullback square on `ULift.{u} Bool` over `PUnit.{u + 1}` is not a strict pullback. -/
theorem not_isPullback_uliftBool_punit :
    ¬ IsPullback (↾fun _ : ULift.{u} Bool ↦ PUnit.unit)
        (↾fun _ : ULift.{u} Bool ↦ PUnit.unit) (↾fun _ : PUnit.{u + 1} ↦ PUnit.unit)
        (↾fun _ : PUnit.{u + 1} ↦ PUnit.unit) := by
  intro h
  exact Bool.noConfusion (ULift.up.inj (Limits.Types.ext_of_isPullback h
    (x₁ := ULift.up false) (y₁ := ULift.up true) rfl rfl))

/-- Existence witness in `Type u` of a weak pullback square that is not a pullback square. -/
theorem exists_isWeakPullback_not_isPullback :
    ∃ (P X Y Z : Type u) (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsWeakPullback fst snd f g ∧ ¬ IsPullback fst snd f g :=
  ⟨ULift.{u} Bool, PUnit.{u + 1}, PUnit.{u + 1}, PUnit.{u + 1},
    ↾fun _ ↦ PUnit.unit, ↾fun _ ↦ PUnit.unit, ↾fun _ ↦ PUnit.unit, ↾fun _ ↦ PUnit.unit,
    isWeakPullback_uliftBool_punit, not_isPullback_uliftBool_punit⟩

end TypesWeakPullbacks

end CategoryTheory

namespace SetRel

section Difunctional

variable {X : Type*} {Y : Type*} {Z : Type*}

/-- A binary relation `R : SetRel X Y` is *difunctional* (in the sense of Riguet) if
`R.comp (R.inv.comp R) ≤ R`. -/
def IsDifunctional (R : SetRel X Y) : Prop := R.comp (R.inv.comp R) ≤ R

/-- Definitional characterization of `SetRel.IsDifunctional`. -/
lemma isDifunctional_def (R : SetRel X Y) :
    R.IsDifunctional = (R.comp (R.inv.comp R) ≤ R) := by rfl

/-- Elementwise zigzag characterization of `SetRel.IsDifunctional`. -/
theorem isDifunctional_iff {R : SetRel X Y} :
    R.IsDifunctional ↔
      ∀ ⦃x x' : X⦄ ⦃y y' : Y⦄, (x, y) ∈ R → (x', y) ∈ R → (x', y') ∈ R → (x, y') ∈ R :=
  ⟨fun h _ _ _ _ hxy hx'y hx'y' ↦ h ⟨_, hxy, _, hx'y, hx'y'⟩,
    fun h ⟨_, _⟩ ⟨_, hxy, _, hx'y, hx'y'⟩ ↦ h hxy hx'y hx'y'⟩

/-- Every symmetric and transitive relation `R : SetRel X X` is difunctional. -/
theorem isDifunctional_of_isSymm_of_isTrans {R : SetRel X X} [R.IsSymm] [R.IsTrans] :
    R.IsDifunctional :=
  isDifunctional_iff.mpr fun _ _ _ _ hxy hx'y hx'y' ↦
    R.trans (R.trans hxy (R.symm hx'y)) hx'y'

/-- Every equivalence relation (`_root_.IsEquiv`) on `X` is difunctional. -/
theorem IsEquiv.isDifunctional {R : SetRel X X}
    (h : _root_.IsEquiv X (fun a b ↦ (a, b) ∈ R)) : R.IsDifunctional :=
  @isDifunctional_of_isSymm_of_isTrans X R h.toSymm h.toIsTrans

/-- Every equivalence relation (`_root_.IsEquiv` typeclass) on `X` is difunctional. -/
theorem isDifunctional_of_isEquiv (R : SetRel X X)
    [h : _root_.IsEquiv X (fun a b ↦ (a, b) ∈ R)] : R.IsDifunctional :=
  IsEquiv.isDifunctional h

/-- Every relation satisfying `Equivalence` on `X` is difunctional. -/
theorem isDifunctional_of_equivalence {R : SetRel X X}
    (h : Equivalence (fun a b ↦ (a, b) ∈ R)) : R.IsDifunctional :=
  IsEquiv.isDifunctional (_root_.IsEquiv.of_equivalence h)

/-- A binary relation `R : SetRel X Y` is difunctional iff its converse `R.inv` is. -/
theorem isDifunctional_inv {R : SetRel X Y} : R.inv.IsDifunctional ↔ R.IsDifunctional := by
  simp only [isDifunctional_iff, mem_inv]
  exact ⟨fun h _ _ _ _ hxy hx'y hx'y' ↦ h hx'y' hx'y hxy,
    fun h _ _ _ _ hyx hy'x hy'x' ↦ h hy'x' hy'x hyx⟩

/-- Every cospan relation `(Function.graph h).comp (PaperLib.Function.cograph k)` is
difunctional. -/
theorem isDifunctional_graph_comp_cograph (h : X → Z) (k : Y → Z) :
    ((Function.graph h).comp (PaperLib.Function.cograph k)).IsDifunctional := by
  rw [isDifunctional_iff]
  simp only [mem_comp, Function.mem_graph, PaperLib.Function.mem_cograph]
  rintro x x' y y' ⟨_, rfl, hy⟩ ⟨_, hx', hy₂⟩ ⟨_, hx'₃, hy'⟩
  exact ⟨h x, rfl, ((hy'.trans hx'₃.symm).trans hx').trans (hy₂.symm.trans hy)⟩

end Difunctional

section Collage

universe u

open CategoryTheory

variable {X Y Z : Type u} (R : SetRel X Y)

/-- The relational *collage* (cotabulator) of `R : SetRel X Y`, realized as the pushout
`Limits.Types.Pushout (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)` of its canonical
span projections in `Type u`. -/
@[expose] def collage : Type u :=
  Limits.Types.Pushout (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)

/-- Definitional unfolding of `SetRel.collage` as a pushout in `Type u`. -/
lemma collage_def :
    R.collage = Limits.Types.Pushout (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) :=
  rfl

/-- Left inclusion `X → R.collage` into the relational collage of `R`. -/
def collageInl : X → R.collage :=
  Limits.Types.Pushout.inl (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)

/-- Definitional characterization of `SetRel.collageInl`. -/
lemma collageInl_def :
    R.collageInl =
      Limits.Types.Pushout.inl (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) := by
  rfl

/-- Right inclusion `Y → R.collage` into the relational collage of `R`. -/
def collageInr : Y → R.collage :=
  Limits.Types.Pushout.inr (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R)

/-- Definitional characterization of `SetRel.collageInr`. -/
lemma collageInr_def :
    R.collageInr =
      Limits.Types.Pushout.inr (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) := by
  rfl

/-- Whenever `(x, y) ∈ R`, the collage inclusions identify `R.collageInl x` with
`R.collageInr y`. -/
theorem collage_cond {x : X} {y : Y} (h : (x, y) ∈ R) : R.collageInl x = R.collageInr y :=
  ConcreteCategory.congr_hom
    (Limits.Types.Pushout.condition (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R))
    ⟨(x, y), h⟩

/-- Every relation `R : SetRel X Y` satisfies
`R ≤ (Function.graph R.collageInl).comp (PaperLib.Function.cograph R.collageInr)`. -/
theorem le_graph_collageInl_comp_cograph_collageInr :
    R ≤ (Function.graph R.collageInl).comp (PaperLib.Function.cograph R.collageInr) :=
  fun ⟨x, _⟩ hxy ↦ ⟨R.collageInl x, rfl, (R.collage_cond hxy).symm⟩

/-- The canonical collage square of `R : SetRel X Y` is a pushout square in `Type u`. -/
theorem isPushout_collage :
    IsPushout (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) (↾R.collageInl)
      (↾R.collageInr) :=
  IsPushout.of_isColimit
    (Limits.Types.Pushout.isColimitCocone (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R))

/-- Universal mediating map `R.collage → Z` induced by a cospan `h : X → Z`, `k : Y → Z`
satisfying `R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)`. -/
def collageLift (h : X → Z) (k : Y → Z)
    (hk : R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)) : R.collage → Z :=
  Quot.lift (Sum.elim h k) <| by
    rintro _ _ ⟨p⟩
    obtain ⟨z, hz₁, hz₂⟩ := hk p.2
    exact hz₁.trans hz₂.symm

/-- Left inclusion compatibility for `SetRel.collageLift`. -/
@[simp] theorem collageLift_inl (h : X → Z) (k : Y → Z)
    (hk : R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)) (x : X) :
    R.collageLift h k hk (R.collageInl x) = h x := by rfl

/-- Right inclusion compatibility for `SetRel.collageLift`. -/
@[simp] theorem collageLift_inr (h : X → Z) (k : Y → Z)
    (hk : R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)) (y : Y) :
    R.collageLift h k hk (R.collageInr y) = k y := by rfl

/-- Extensionality for functions out of `R.collage` via `R.collageInl` and `R.collageInr`. -/
theorem collage_hom_ext {u v : R.collage → Z}
    (hl : u ∘ R.collageInl = v ∘ R.collageInl) (hr : u ∘ R.collageInr = v ∘ R.collageInr) :
    u = v := by
  funext q
  refine Quot.inductionOn q fun s ↦ ?_
  rcases s with x | y
  · exact congrFun hl x
  · exact congrFun hr y

/-- Cotabulator universal property of `R.collage`: any pair `(h, k)` with
`R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)` factors uniquely through `R.collage`. -/
theorem collageLift_unique (h : X → Z) (k : Y → Z)
    (hk : R ≤ (Function.graph h).comp (PaperLib.Function.cograph k)) :
    ∃! u : R.collage → Z, u ∘ R.collageInl = h ∧ u ∘ R.collageInr = k := by
  refine ⟨R.collageLift h k hk, ⟨funext (R.collageLift_inl h k hk),
    funext (R.collageLift_inr h k hk)⟩, fun u ⟨hu₁, hu₂⟩ ↦ R.collage_hom_ext ?_ ?_⟩
  · exact hu₁.trans (funext (R.collageLift_inl h k hk)).symm
  · exact hu₂.trans (funext (R.collageLift_inr h k hk)).symm

private lemma collageDiffEquivRel {X Y : Type u} (R : SetRel X Y) (hR : R.IsDifunctional) :
    Equivalence fun a b : X ⊕ Y ↦
      match a, b with
      | Sum.inl x₁, Sum.inl x₂ => x₁ = x₂ ∨ ∃ y, (x₁, y) ∈ R ∧ (x₂, y) ∈ R
      | Sum.inl x, Sum.inr y => (x, y) ∈ R
      | Sum.inr y, Sum.inl x => (x, y) ∈ R
      | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂ ∨ ∃ x, (x, y₁) ∈ R ∧ (x, y₂) ∈ R where
  refl a := by cases a <;> exact Or.inl rfl
  symm := by
    rintro (x₁ | y₁) (x₂ | y₂) hab
    · exact hab.elim (fun h ↦ Or.inl h.symm) fun ⟨y, h₁, h₂⟩ ↦ Or.inr ⟨y, h₂, h₁⟩
    · exact hab
    · exact hab
    · exact hab.elim (fun h ↦ Or.inl h.symm) fun ⟨x, h₁, h₂⟩ ↦ Or.inr ⟨x, h₂, h₁⟩
  trans := by
    rw [isDifunctional_iff] at hR
    rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) hab hbc
    · rcases hab with rfl | ⟨y, h₁, h₂⟩
      · exact hbc
      · rcases hbc with rfl | ⟨y', h₂', h₃⟩
        · exact Or.inr ⟨y, h₁, h₂⟩
        · exact Or.inr ⟨y', hR h₁ h₂ h₂', h₃⟩
    · rcases hab with rfl | ⟨y, h₁, h₂⟩ <;> [exact hbc; exact hR h₁ h₂ hbc]
    · exact Or.inr ⟨y₂, hab, hbc⟩
    · rcases hbc with rfl | ⟨x, h₂, h₃⟩ <;> [exact hab; exact hR hab h₂ h₃]
    · rcases hbc with rfl | ⟨y, h₂, h₃⟩ <;> [exact hab; exact hR h₃ h₂ hab]
    · exact Or.inr ⟨x₂, hab, hbc⟩
    · rcases hab with rfl | ⟨x, h₁, h₂⟩ <;> [exact hbc; exact hR hbc h₂ h₁]
    · rcases hab with rfl | ⟨x, h₁, h₂⟩
      · exact hbc
      · rcases hbc with rfl | ⟨x', h₂', h₃⟩
        · exact Or.inr ⟨x, h₁, h₂⟩
        · exact Or.inr ⟨x, h₁, hR h₂ h₂' h₃⟩

/-- Riguet--Carboni--Kelly--Wood characterization: a binary relation `R : SetRel X Y` is
difunctional if and only if it equals `(Function.graph R.collageInl).comp
(PaperLib.Function.cograph R.collageInr)`. -/
theorem isDifunctional_iff_eq_graph_collageInl_comp_cograph_collageInr :
    R.IsDifunctional ↔
      R = (Function.graph R.collageInl).comp (PaperLib.Function.cograph R.collageInr) := by
  constructor
  · intro hR
    refine le_antisymm R.le_graph_collageInl_comp_cograph_collageInr ?_
    rintro ⟨x, y⟩ ⟨z, hx, hy⟩
    change R.collageInl x = z at hx
    change R.collageInr y = z at hy
    let setoid : Setoid (X ⊕ Y) := ⟨_, collageDiffEquivRel R hR⟩
    let q : R.collage → Quotient setoid := Quot.lift (Quotient.mk setoid) <| by
      rintro _ _ ⟨p⟩; exact Quotient.sound p.2
    exact Quotient.exact (congrArg q (hx.trans hy.symm))
  · intro heq; rw [heq]; exact isDifunctional_graph_comp_cograph R.collageInl R.collageInr

/-- Cospan factorization characterization: `R : SetRel X Y` is difunctional if and only if it is
of the form `(Function.graph h).comp (PaperLib.Function.cograph k)` for some cospan
`X → Z ← Y`. -/
theorem isDifunctional_iff_exists_cospan :
    R.IsDifunctional ↔
      ∃ (Z : Type u) (h : X → Z) (k : Y → Z),
        R = (Function.graph h).comp (PaperLib.Function.cograph k) :=
  ⟨fun hR ↦ ⟨R.collage, R.collageInl, R.collageInr,
      (R.isDifunctional_iff_eq_graph_collageInl_comp_cograph_collageInr).mp hR⟩,
    fun ⟨_, h, k, heq⟩ ↦ heq ▸ isDifunctional_graph_comp_cograph h k⟩

/-- The collage pushout square of `R : SetRel X Y` is a weak pullback square if and only if `R`
is difunctional. -/
theorem isWeakPullback_collage_iff_isDifunctional :
    IsWeakPullback (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) (↾R.collageInl)
      (↾R.collageInr) ↔ R.IsDifunctional := by
  rw [isWeakPullback_types_iff_cograph_comp_graph, PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂,
    isDifunctional_iff_eq_graph_collageInl_comp_cograph_collageInr]

/-- Every difunctional relation `R : SetRel X Y` yields a weak pullback collage pushout square. -/
theorem isWeakPullback_collage_of_isDifunctional {R : SetRel X Y} (h : R.IsDifunctional) :
    IsWeakPullback (↾PaperLib.SetRel.proj₁ R) (↾PaperLib.SetRel.proj₂ R) (↾R.collageInl)
      (↾R.collageInr) :=
  R.isWeakPullback_collage_iff_isDifunctional.mpr h

end Collage

section Witnesses

universe u

/-- The singleton relation `{(ULift.up false, ULift.up true)}` on `ULift.{u} Bool` is
difunctional. -/
theorem isDifunctional_singlePair_uliftBool :
    ({(ULift.up false, ULift.up true)} :
      SetRel (ULift.{u} Bool) (ULift.{u} Bool)).IsDifunctional := by
  rw [isDifunctional_iff]
  rintro x x' y y' hxy _ hx'y'
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy hx'y' ⊢
  exact ⟨hxy.1, hx'y'.2⟩

/-- The singleton relation `{(ULift.up false, ULift.up true)}` on `ULift.{u} Bool` is not
reflexive. -/
theorem not_isRefl_singlePair_uliftBool :
    ¬ ({(ULift.up false, ULift.up true)} : SetRel (ULift.{u} Bool) (ULift.{u} Bool)).IsRefl :=
  fun h ↦ by simpa using h.refl (ULift.up false)

/-- The singleton relation `{(ULift.up false, ULift.up true)}` on `ULift.{u} Bool` is not
symmetric. -/
theorem not_isSymm_singlePair_uliftBool :
    ¬ ({(ULift.up false, ULift.up true)} : SetRel (ULift.{u} Bool) (ULift.{u} Bool)).IsSymm :=
  fun h ↦ by
    simpa using @Std.Symm.symm _ _ h (ULift.up false) (ULift.up true) (Set.mem_singleton _)

/-- Positive non-equivalence witness for `SetRel.IsDifunctional` on `ULift.{u} Bool`. -/
theorem exists_isDifunctional_not_isEquiv :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      R.Nonempty ∧ R.IsDifunctional ∧ ¬ _root_.IsEquiv (ULift.{u} Bool) (fun a b ↦ (a, b) ∈ R) :=
  ⟨{(ULift.up false, ULift.up true)}, ⟨(ULift.up false, ULift.up true), Set.mem_singleton _⟩,
    isDifunctional_singlePair_uliftBool, fun h ↦ not_isRefl_singlePair_uliftBool h.toRefl⟩

/-- The three-pair relation `{(false, false), (false, true), (true, false)}` on `ULift.{u} Bool`
is not difunctional. -/
theorem not_isDifunctional_threePairs_uliftBool :
    ¬ ({(ULift.up false, ULift.up false), (ULift.up false, ULift.up true),
        (ULift.up true, ULift.up false)} :
      SetRel (ULift.{u} Bool) (ULift.{u} Bool)).IsDifunctional := by
  rw [isDifunctional_iff]
  intro h
  have hmem := h (x := ULift.up true) (x' := ULift.up false) (y := ULift.up false)
    (y' := ULift.up true) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
  simp at hmem

/-- Negative non-tautology witness for `SetRel.IsDifunctional` on `ULift.{u} Bool`. -/
theorem exists_not_isDifunctional :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), ¬ R.IsDifunctional :=
  ⟨_, not_isDifunctional_threePairs_uliftBool⟩

end Witnesses

end SetRel
