module

public import PaperLib.AlgebraicGeometry.WeilRestriction.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Arrow-Isomorphism Invariance and Open Subfunctors for Weil Restrictions

This module establishes arrow-isomorphism invariance of representability for scheme-theoretic Weil
restrictions (`representableByOfArrowIso`, `hasWeilRestriction_of_arrowIso`,
`weilRestrictionArrowIso`), constructs the open locus `weilRestrictionOpenLocus` where a section of
`weilRestrictionPresheaf g X'` lands in an open subscheme `j' : U' ⟶ X'` along a universally
closed morphism `g : S' ⟶ S`, and proves representability and open-immersion preservation for open
subschemes (`hasWeilRestriction_of_isOpenImmersion`, `isOpenImmersion_weilRestrictionMap`).

## Main declarations

* `AlgebraicGeometry.representableByOfArrowIso`,
  `AlgebraicGeometry.hasWeilRestriction_of_arrowIso`,
  `AlgebraicGeometry.weilRestrictionArrowIso`,
  `AlgebraicGeometry.weilRestrictionArrowIso_hom_over`,
  `AlgebraicGeometry.weilRestrictionArrowIso_inv_over`
* `AlgebraicGeometry.weilRestrictionOpenLocus`,
  `AlgebraicGeometry.mem_weilRestrictionOpenLocus_iff`,
  `AlgebraicGeometry.preimage_weilRestrictionOpenLocus`,
  `AlgebraicGeometry.weilRestrictionOpenLocus_eq_top_iff`
* `AlgebraicGeometry.hasWeilRestriction_of_isOpenImmersion`,
  `AlgebraicGeometry.isOpenImmersion_weilRestrictionMap`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

private def wrOf {S' S : Scheme.{u}} (g : S' ⟶ S) {X' : Scheme.{u}} [X'.Over S']
    {T : Over S} (φ : (weilRestrictionPresheaf g X').obj (op T)) :
    Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S' := φ

private theorem wrPresheaf_map {S' S : Scheme.{u}} (g : S' ⟶ S) {X' : Scheme.{u}} [X'.Over S']
    {T₁ T₂ : Over S} (h : T₁ ⟶ T₂) (φ : (weilRestrictionPresheaf g X').obj (op T₂)) :
    wrOf g ((weilRestrictionPresheaf g X').map h.op φ) = (Over.pullback g).map h ≫ wrOf g φ := rfl

/-! ### 1. Arrow-Isomorphism Invariance of Weil Restrictions -/

section ArrowIso

private def arrowIsoPullback {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom) (T₂ : Over S₂) :
    pullback (T₂.hom ≫ e.inv) g₁ ≅ pullback T₂.hom g₂ where
  hom := pullback.lift (pullback.fst (T₂.hom ≫ e.inv) g₁)
    (pullback.snd (T₂.hom ≫ e.inv) g₁ ≫ e'.hom)
    (by
      rw [Category.assoc, he, ← Category.assoc, ← pullback.condition, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id])
  inv := pullback.lift (pullback.fst T₂.hom g₂) (pullback.snd T₂.hom g₂ ≫ e'.inv)
    (by
      have he' : e'.inv ≫ g₁ = g₂ ≫ e.inv := by
        rw [Iso.inv_comp_eq, reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
      rw [Category.assoc, he', ← Category.assoc, pullback.condition, Category.assoc])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- **Invariance of `RepresentableBy` under arrow isomorphisms of the base morphism.** -/
def representableByOfArrowIso {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom)
    (X₁' : Scheme.{u}) (X₂' : Scheme.{u})
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] (eX : X₁' ≅ X₂')
    (heX : eX.hom ≫ (X₂' ↘ S₂') = (X₁' ↘ S₁') ≫ e'.hom)
    (W₁ : Scheme.{u}) [Scheme.Over W₁ S₁]
    (r₁ : (weilRestrictionPresheaf g₁ X₁').RepresentableBy (W₁.asOver S₁)) :
    (weilRestrictionPresheaf g₂ X₂').RepresentableBy (Over.mk ((W₁ ↘ S₁) ≫ e.hom)) where
  homEquiv {T₂} :=
    let T₁ : Over S₁ := Over.mk (T₂.hom ≫ e.inv)
    let ePb := arrowIsoPullback g₁ g₂ e' e he T₂
    ({ toFun := fun u ↦ let uL : T₂.left ⟶ W₁ := u.left; Over.homMk uL (by
         have hw : uL ≫ (W₁ ↘ S₁) ≫ e.hom = T₂.hom := Over.w u
         change uL ≫ (W₁ ↘ S₁) = T₂.hom ≫ e.inv
         rw [← hw, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
       invFun := fun u ↦ let uL : T₂.left ⟶ W₁ := u.left; Over.homMk uL (by
         have hw : uL ≫ (W₁ ↘ S₁) = T₂.hom ≫ e.inv := Over.w u
         change uL ≫ (W₁ ↘ S₁) ≫ e.hom = T₂.hom
         rw [← Category.assoc, hw, Category.assoc, Iso.inv_hom_id, Category.comp_id])
       left_inv := fun _ ↦ Over.OverMorphism.ext rfl
       right_inv := fun _ ↦ Over.OverMorphism.ext rfl } :
      (T₂ ⟶ Over.mk ((W₁ ↘ S₁) ≫ e.hom)) ≃ (T₁ ⟶ W₁.asOver S₁)).trans <|
      r₁.homEquiv.trans
        { toFun := fun φ ↦ let φL : pullback T₁.hom g₁ ⟶ X₁' := φ.left
            Over.homMk (ePb.inv ≫ φL ≫ eX.hom) (by
              have hw : φL ≫ (X₁' ↘ S₁') = pullback.snd T₁.hom g₁ := Over.w φ
              change ePb.inv ≫ φL ≫ eX.hom ≫ (X₂' ↘ S₂') = pullback.snd T₂.hom g₂
              rw [heX, ← Category.assoc φL, hw]
              dsimp [ePb, arrowIsoPullback, T₁]
              rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
          invFun := fun ψ ↦ let ψL : pullback T₂.hom g₂ ⟶ X₂' := ψ.left
            Over.homMk (ePb.hom ≫ ψL ≫ eX.inv) (by
              have hw : ψL ≫ (X₂' ↘ S₂') = pullback.snd T₂.hom g₂ := Over.w ψ
              have heX' : eX.inv ≫ (X₁' ↘ S₁') = (X₂' ↘ S₂') ≫ e'.inv := by
                rw [Iso.inv_comp_eq, reassoc_of% heX, Iso.hom_inv_id, Category.comp_id]
              change ePb.hom ≫ ψL ≫ eX.inv ≫ (X₁' ↘ S₁') = pullback.snd T₁.hom g₁
              rw [heX', ← Category.assoc ψL, hw]
              dsimp [ePb, arrowIsoPullback, T₁]
              rw [pullback.lift_snd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
          left_inv := fun φ ↦ Over.OverMorphism.ext (by
            let φL : pullback T₁.hom g₁ ⟶ X₁' := φ.left
            change ePb.hom ≫ (ePb.inv ≫ φL ≫ eX.hom) ≫ eX.inv = φL
            rw [← Category.assoc ePb.hom, ePb.hom_inv_id_assoc, Category.assoc,
              eX.hom_inv_id, Category.comp_id])
          right_inv := fun ψ ↦ Over.OverMorphism.ext (by
            let ψL : pullback T₂.hom g₂ ⟶ X₂' := ψ.left
            change ePb.inv ≫ (ePb.hom ≫ ψL ≫ eX.inv) ≫ eX.hom = ψL
            rw [← Category.assoc ePb.inv, ePb.inv_hom_id_assoc, Category.assoc,
              eX.inv_hom_id, Category.comp_id]) }
  homEquiv_comp := fun {T₂ T₂'} h u ↦ Over.OverMorphism.ext <| by
    let h₁ : Over.mk (T₂.hom ≫ e.inv) ⟶ Over.mk (T₂'.hom ≫ e.inv) :=
      Over.homMk h.left (by dsimp; rw [← Category.assoc, Over.w h])
    let uL : T₂'.left ⟶ W₁ := u.left
    have hw : uL ≫ (W₁ ↘ S₁) ≫ e.hom = T₂'.hom := Over.w u
    let u₁ : Over.mk (T₂'.hom ≫ e.inv) ⟶ W₁.asOver S₁ :=
      Over.homMk uL (by
        change uL ≫ (W₁ ↘ S₁) = T₂'.hom ≫ e.inv
        rw [← hw, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    have hnat :
        (wrOf g₁ (r₁.homEquiv (h₁ ≫ u₁))).left =
          ((Over.pullback g₁).map h₁).left ≫ (wrOf g₁ (r₁.homEquiv u₁)).left := by
      have h1 := congrArg (wrOf g₁) (r₁.homEquiv_comp h₁ u₁)
      rw [wrPresheaf_map] at h1
      exact congrArg CommaMorphism.left h1
    have hpb :
        (arrowIsoPullback g₁ g₂ e' e he T₂).inv ≫ ((Over.pullback g₁).map h₁).left =
          ((Over.pullback g₂).map h).left ≫ (arrowIsoPullback g₁ g₂ e' e he T₂').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      apply pullback.hom_ext
      · dsimp [arrowIsoPullback]; simp; rfl
      · dsimp [arrowIsoPullback]; simp [Category.assoc]
    let f₁ : pullback (T₂'.hom ≫ e.inv) g₁ ⟶ X₁' := (wrOf g₁ (r₁.homEquiv u₁)).left
    change (arrowIsoPullback g₁ g₂ e' e he T₂).inv ≫
        (wrOf g₁ (r₁.homEquiv (h₁ ≫ u₁))).left ≫ eX.hom =
      ((Over.pullback g₂).map h).left ≫
        (arrowIsoPullback g₁ g₂ e' e he T₂').inv ≫ f₁ ≫ eX.hom
    rw [hnat]
    change (arrowIsoPullback g₁ g₂ e' e he T₂).inv ≫
        (((Over.pullback g₁).map h₁).left ≫ f₁) ≫ eX.hom =
      ((Over.pullback g₂).map h).left ≫
        (arrowIsoPullback g₁ g₂ e' e he T₂').inv ≫ f₁ ≫ eX.hom
    rw [← Category.assoc _ _ eX.hom, ← Category.assoc _ (((Over.pullback g₁).map h₁).left), hpb,
      Category.assoc, Category.assoc]

/-- **Existence of Weil restrictions is invariant under arrow isomorphisms.** -/
theorem hasWeilRestriction_of_arrowIso {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom)
    (X₁' : Scheme.{u}) (X₂' : Scheme.{u})
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] (eX : X₁' ≅ X₂')
    (heX : eX.hom ≫ (X₂' ↘ S₂') = (X₁' ↘ S₁') ≫ e'.hom)
    [HasWeilRestriction g₁ X₁'] :
    HasWeilRestriction g₂ X₂' :=
  (hasWeilRestriction_iff_isRepresentable g₂ X₂').2
    ⟨_, ⟨representableByOfArrowIso g₁ g₂ e' e he X₁' X₂' eX heX (weilRestriction g₁ X₁')
      (weilRestrictionRepresentableBy g₁ X₁')⟩⟩

/-- **Canonical isomorphism between Weil restrictions across an arrow isomorphism.** -/
def weilRestrictionArrowIso {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom)
    (X₁' : Scheme.{u}) (X₂' : Scheme.{u})
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] (eX : X₁' ≅ X₂')
    (heX : eX.hom ≫ (X₂' ↘ S₂') = (X₁' ↘ S₁') ≫ e'.hom)
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂'] :
    weilRestriction g₁ X₁' ≅ weilRestriction g₂ X₂' :=
  (Over.forget S₂).mapIso
    ((representableByOfArrowIso g₁ g₂ e' e he X₁' X₂' eX heX (weilRestriction g₁ X₁')
      (weilRestrictionRepresentableBy g₁ X₁')).uniqueUpToIso
        (weilRestrictionRepresentableBy g₂ X₂'))

@[simp, reassoc]
theorem weilRestrictionArrowIso_hom_over {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom)
    (X₁' : Scheme.{u}) (X₂' : Scheme.{u})
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] (eX : X₁' ≅ X₂')
    (heX : eX.hom ≫ (X₂' ↘ S₂') = (X₁' ↘ S₁') ≫ e'.hom)
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂'] :
    (weilRestrictionArrowIso g₁ g₂ e' e he X₁' X₂' eX heX).hom ≫
        (weilRestriction g₂ X₂' ↘ S₂) =
      (weilRestriction g₁ X₁' ↘ S₁) ≫ e.hom :=
  Over.w ((representableByOfArrowIso g₁ g₂ e' e he X₁' X₂' eX heX (weilRestriction g₁ X₁')
    (weilRestrictionRepresentableBy g₁ X₁')).uniqueUpToIso
      (weilRestrictionRepresentableBy g₂ X₂')).hom

@[simp, reassoc]
theorem weilRestrictionArrowIso_inv_over {S₁' S₂' S₁ S₂ : Scheme.{u}}
    (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂) (e' : S₁' ≅ S₂') (e : S₁ ≅ S₂)
    (he : e'.hom ≫ g₂ = g₁ ≫ e.hom)
    (X₁' : Scheme.{u}) (X₂' : Scheme.{u})
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] (eX : X₁' ≅ X₂')
    (heX : eX.hom ≫ (X₂' ↘ S₂') = (X₁' ↘ S₁') ≫ e'.hom)
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂'] :
    (weilRestrictionArrowIso g₁ g₂ e' e he X₁' X₂' eX heX).inv ≫
        (weilRestriction g₁ X₁' ↘ S₁) ≫ e.hom =
      (weilRestriction g₂ X₂' ↘ S₂) :=
  Over.w ((representableByOfArrowIso g₁ g₂ e' e he X₁' X₂' eX heX (weilRestriction g₁ X₁')
    (weilRestrictionRepresentableBy g₁ X₁')).uniqueUpToIso
      (weilRestrictionRepresentableBy g₂ X₂')).inv

end ArrowIso

/-! ### 2. Open Locus and Representability of Open Subschemes -/

section OpenSubfunctors

variable {S' S : Scheme.{u}} (g : S' ⟶ S)

private theorem wrPresheaf_ext {X' : Scheme.{u}} [X'.Over S'] {T : Over S}
    {φ₁ φ₂ : (weilRestrictionPresheaf g X').obj (op T)}
    (h : wrOf g φ₁ = wrOf g φ₂) : φ₁ = φ₂ := h

private theorem wrPresheafMap_app {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] (T : Over S)
    (φ : (weilRestrictionPresheaf g X₁').obj (op T)) :
    wrOf g ((weilRestrictionPresheafMap g f').app (op T) φ) = wrOf g φ ≫ f'.asOver S' := rfl

private theorem wrMap_counitSection {X' : Scheme.{u}} [X'.Over S'] [HasWeilRestriction g X']
    {T : Over S} (u : T ⟶ (weilRestriction g X').asOver S) :
    wrOf g ((weilRestrictionPresheaf g X').map u.op (weilRestrictionCounitSection g X')) =
      weilRestrictionOverHomEquiv g X' T u :=
  congrArg (wrOf g) (weilRestrictionPresheaf_map_counitSection g X' u)

/-- **Open locus where a section of `weilRestrictionPresheaf g X'` lands in an open subscheme.** -/
def weilRestrictionOpenLocus [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over X' S'] (j' : U' ⟶ X') [IsOpenImmersion j'] (T : Over S)
    (φ : (weilRestrictionPresheaf g X').obj (op T)) : T.left.Opens where
  carrier := (pullback.fst T.hom g '' (φ.left ⁻¹' (j'.opensRange : Set X')ᶜ))ᶜ
  is_open' := by
    rw [isOpen_compl_iff]
    exact (pullback.fst T.hom g).isClosedMap _
      (j'.opensRange.isOpen.isClosed_compl.preimage φ.left.continuous)

@[simp]
theorem mem_weilRestrictionOpenLocus_iff [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over X' S'] (j' : U' ⟶ X') [IsOpenImmersion j'] (T : Over S)
    (φ : (weilRestrictionPresheaf g X').obj (op T)) (x : T.left) :
    x ∈ weilRestrictionOpenLocus g j' T φ ↔
      ∀ z : (pullback T.hom g : Scheme.{u}),
        pullback.fst T.hom g z = x → φ.left z ∈ j'.opensRange := by
  change x ∉ pullback.fst T.hom g '' (φ.left ⁻¹' (j'.opensRange : Set X')ᶜ) ↔ _
  simp only [Set.mem_image, Set.mem_preimage, not_exists, not_and]
  exact ⟨fun h z hz ↦ by by_contra hnot; exact h z hnot hz, fun h z hnot hz ↦ hnot (h z hz)⟩

theorem preimage_weilRestrictionOpenLocus [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over X' S'] (j' : U' ⟶ X') [IsOpenImmersion j'] {T₁ T₂ : Over S}
    (h : T₁ ⟶ T₂) (φ : (weilRestrictionPresheaf g X').obj (op T₂)) :
    h.left ⁻¹ᵁ weilRestrictionOpenLocus g j' T₂ φ =
      weilRestrictionOpenLocus g j' T₁ ((weilRestrictionPresheaf g X').map h.op φ) := by
  have hfst_map : ((Over.pullback g).map h).left ≫ pullback.fst T₂.hom g =
      pullback.fst T₁.hom g ≫ h.left := pullback.lift_fst _ _ _
  have hsq : IsPullback (((Over.pullback g).map h).left) (pullback.fst T₁.hom g)
      (pullback.fst T₂.hom g) h.left := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hfst_map ?_ ?_ ?_ ?_)
    · intro s
      refine pullback.lift s.snd (s.fst ≫ pullback.snd T₂.hom g) ?_
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.condition, Category.assoc,
        Over.w h]
    · intro s
      apply pullback.hom_ext
      · simp [s.condition]
      · simp
    · intro s; simp
    · intro s m hm₁ hm₂
      apply pullback.hom_ext
      · simp [hm₂]
      · rw [pullback.lift_snd, ← hm₁, Category.assoc]
        congr 1; simp
  let ePb := hsq.isoPullback
  ext x
  change h.left x ∈ weilRestrictionOpenLocus g j' T₂ φ ↔
    x ∈ weilRestrictionOpenLocus g j' T₁ ((weilRestrictionPresheaf g X').map h.op φ)
  rw [mem_weilRestrictionOpenLocus_iff, mem_weilRestrictionOpenLocus_iff]
  refine ⟨fun hx z₁ hz₁ ↦ ?_, fun hx z₂ hz₂ ↦ ?_⟩
  · refine hx (((Over.pullback g).map h).left z₁) ?_
    rw [← Scheme.Hom.comp_apply, hfst_map, Scheme.Hom.comp_apply, hz₁]
  · obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback z₂ x hz₂
    let z₁ : (pullback T₁.hom g : Scheme.{u}) := ePb.inv w
    have hz₁_fst : pullback.fst T₁.hom g z₁ = x := by
      rw [← hw₂, ← Scheme.Hom.comp_apply, hsq.isoPullback_inv_snd]
    have hz₁_map : ((Over.pullback g).map h).left z₁ = z₂ := by
      rw [← hw₁, ← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst]
    have hmem : (((Over.pullback g).map h).left ≫ φ.left) z₁ ∈ j'.opensRange :=
      hx z₁ hz₁_fst
    rw [Scheme.Hom.comp_apply, hz₁_map] at hmem
    exact hmem

theorem weilRestrictionOpenLocus_eq_top_iff [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S']
    (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] [IsOpenImmersion j'] (T : Over S)
    (φ : (weilRestrictionPresheaf g X').obj (op T)) :
    weilRestrictionOpenLocus g j' T φ = ⊤ ↔
      ∃ ψ : (weilRestrictionPresheaf g U').obj (op T),
        (weilRestrictionPresheafMap g j').app (op T) ψ = φ := by
  refine ⟨fun htop ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · have hrange : Set.range φ.left ⊆ Set.range j' := by
      rintro _ ⟨z, rfl⟩
      have hx : pullback.fst T.hom g z ∈ weilRestrictionOpenLocus g j' T φ := by rw [htop]; trivial
      exact (mem_weilRestrictionOpenLocus_iff g j' T φ _).1 hx z rfl
    let ψL : pullback T.hom g ⟶ U' := IsOpenImmersion.lift j' φ.left hrange
    have hfac : ψL ≫ j' = φ.left := IsOpenImmersion.lift_fac j' φ.left hrange
    have hψL_over : ψL ≫ (U' ↘ S') = pullback.snd T.hom g := by
      rw [← comp_over j' S', ← Category.assoc, hfac]; exact Over.w φ
    exact ⟨Over.homMk ψL hψL_over, Over.OverMorphism.ext hfac⟩
  · rw [eq_top_iff]
    intro x _
    rw [mem_weilRestrictionOpenLocus_iff]
    intro z _; rw [← hψ]; exact ⟨ψ.left z, rfl⟩

/-- **Representability of open subfunctors.** If `X'` admits a Weil restriction along universally
closed `g : S' ⟶ S`, then so does any open subscheme `j' : U' ⟶ X'`, represented by the open locus
`weilRestrictionOpenLocus g j' ((weilRestriction g X').asOver S)
(weilRestrictionCounitSection g X')`. -/
theorem hasWeilRestriction_of_isOpenImmersion [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S'] (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S']
    [IsOpenImmersion j'] [HasWeilRestriction g X'] :
    HasWeilRestriction g U' := by
  let V : (weilRestriction g X').Opens :=
    weilRestrictionOpenLocus g j' ((weilRestriction g X').asOver S)
      (weilRestrictionCounitSection g X')
  let uXOf {T : Over S} (u : T ⟶ Over.mk (V.ι ≫ (weilRestriction g X' ↘ S))) :
      T ⟶ (weilRestriction g X').asOver S :=
    Over.homMk (u.left ≫ V.ι) (by
      change (u.left ≫ V.ι) ≫ (weilRestriction g X' ↘ S) = T.hom
      rw [Category.assoc]; exact Over.w u)
  have htopOf {T : Over S} (u : T ⟶ Over.mk (V.ι ≫ (weilRestriction g X' ↘ S))) :
      weilRestrictionOpenLocus g j' T
        ((weilRestrictionPresheaf g X').map (uXOf u).op
          (weilRestrictionCounitSection g X')) = ⊤ := by
    rw [← preimage_weilRestrictionOpenLocus g j' (uXOf u)
      (weilRestrictionCounitSection g X'), eq_top_iff]
    intro x _
    change (u.left ≫ V.ι) x ∈ V
    exact (u.left x).2
  let toFunFn {T : Over S} (u : T ⟶ Over.mk (V.ι ≫ (weilRestriction g X' ↘ S))) :
      (weilRestrictionPresheaf g U').obj (op T) :=
    ((weilRestrictionOpenLocus_eq_top_iff g j' T
      ((weilRestrictionPresheaf g X').map (uXOf u).op
        (weilRestrictionCounitSection g X'))).1 (htopOf u)).choose
  have toFunFn_spec {T : Over S} (u : T ⟶ Over.mk (V.ι ≫ (weilRestriction g X' ↘ S))) :
      (weilRestrictionPresheafMap g j').app (op T) (toFunFn u) =
        (weilRestrictionPresheaf g X').map (uXOf u).op
          (weilRestrictionCounitSection g X') :=
    ((weilRestrictionOpenLocus_eq_top_iff g j' T
      ((weilRestrictionPresheaf g X').map (uXOf u).op
        (weilRestrictionCounitSection g X'))).1 (htopOf u)).choose_spec
  let invFunFn {T : Over S} (ψ : (weilRestrictionPresheaf g U').obj (op T)) :
      T ⟶ Over.mk (V.ι ≫ (weilRestriction g X' ↘ S)) := by
    let φ : (weilRestrictionPresheaf g X').obj (op T) :=
      (weilRestrictionPresheafMap g j').app (op T) ψ
    let uX : T ⟶ (weilRestriction g X').asOver S :=
      (weilRestrictionOverHomEquiv g X' T).symm φ
    let uXL : T.left ⟶ weilRestriction g X' := uX.left
    have huX : (weilRestrictionPresheaf g X').map uX.op
        (weilRestrictionCounitSection g X') = φ := by
      apply wrPresheaf_ext g
      rw [wrMap_counitSection]
      exact congrArg (wrOf g) ((weilRestrictionOverHomEquiv g X' T).apply_symm_apply φ)
    have hrange : Set.range uXL ⊆ Set.range V.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      have htop : weilRestrictionOpenLocus g j' T
          ((weilRestrictionPresheaf g X').map uX.op
            (weilRestrictionCounitSection g X')) = ⊤ := by
        rw [huX, weilRestrictionOpenLocus_eq_top_iff]
        exact ⟨ψ, rfl⟩
      have hx : x ∈ (uX.left ⁻¹ᵁ V) := by
        rw [preimage_weilRestrictionOpenLocus g j' uX
          (weilRestrictionCounitSection g X'), htop]
        trivial
      exact hx
    exact Over.homMk (IsOpenImmersion.lift V.ι uXL hrange) (by
      change IsOpenImmersion.lift V.ι uXL hrange ≫ (V.ι ≫ (weilRestriction g X' ↘ S)) =
        T.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w uX)
  have invFunFn_uX {T : Over S} (ψ : (weilRestrictionPresheaf g U').obj (op T)) :
      uXOf (invFunFn ψ) =
        (weilRestrictionOverHomEquiv g X' T).symm
          ((weilRestrictionPresheafMap g j').app (op T) ψ) :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac V.ι _ _)
  have rV : (weilRestrictionPresheaf g U').RepresentableBy
      (Over.mk (V.ι ≫ (weilRestriction g X' ↘ S))) :=
    { homEquiv {T} :=
        { toFun := toFunFn
          invFun := invFunFn
          left_inv := fun u ↦ Over.OverMorphism.ext <| by
            rw [← cancel_mono V.ι]
            have h1 : uXOf (invFunFn (toFunFn u)) = uXOf u := by
              rw [invFunFn_uX, toFunFn_spec u]
              have h2 : (weilRestrictionPresheaf g X').map (uXOf u).op
                  (weilRestrictionCounitSection g X') =
                  weilRestrictionOverHomEquiv g X' T (uXOf u) :=
                wrPresheaf_ext g (wrMap_counitSection g (uXOf u))
              rw [h2]
              exact (weilRestrictionOverHomEquiv g X' T).symm_apply_apply (uXOf u)
            exact congrArg CommaMorphism.left h1
          right_inv := fun ψ ↦ Over.OverMorphism.ext <| by
            have h1 := congrArg (wrOf g) (toFunFn_spec (invFunFn ψ))
            rw [invFunFn_uX, wrMap_counitSection] at h1
            have h2 := congrArg (wrOf g)
              ((weilRestrictionOverHomEquiv g X' T).apply_symm_apply
                ((weilRestrictionPresheafMap g j').app (op T) ψ))
            rw [wrPresheafMap_app] at h1 h2
            have h1L := congrArg CommaMorphism.left (h1.trans h2)
            simp only [Over.comp_left, OverClass.asOverHom_left] at h1L
            exact (cancel_mono j').mp h1L }
      homEquiv_comp := fun {T₁ T₂} h u ↦ Over.OverMorphism.ext <| by
        have huX : uXOf (h ≫ u) = h ≫ uXOf u := Over.OverMorphism.ext (Category.assoc _ _ _)
        have h1 := toFunFn_spec (h ≫ u)
        rw [huX, op_comp, Functor.map_comp_apply, ← toFunFn_spec u,
          ← (weilRestrictionPresheafMap g j').naturality_apply h.op (toFunFn u)] at h1
        have hL := congrArg CommaMorphism.left (congrArg (wrOf g) h1)
        rw [wrPresheafMap_app, wrPresheafMap_app, wrPresheaf_map] at hL
        simp only [Over.comp_left, OverClass.asOverHom_left] at hL
        exact (cancel_mono j').mp hL }
  exact (hasWeilRestriction_iff_isRepresentable g U').2 ⟨_, ⟨rV⟩⟩

/-- **Open immersions are preserved by `weilRestrictionMap`.** -/
instance isOpenImmersion_weilRestrictionMap [UniversallyClosed g] {U' X' : Scheme.{u}}
    [Scheme.Over U' S'] [Scheme.Over X' S']
    (j' : U' ⟶ X') [Scheme.Hom.IsOver j' S'] [IsOpenImmersion j']
    [HasWeilRestriction g U'] [HasWeilRestriction g X'] :
    IsOpenImmersion (weilRestrictionMap g j') := by
  let V : (weilRestriction g X').Opens :=
    weilRestrictionOpenLocus g j' ((weilRestriction g X').asOver S)
      (weilRestrictionCounitSection g X')
  let _ : (V : Scheme.{u}).Over S := ⟨V.ι ≫ (weilRestriction g X' ↘ S)⟩
  have _ : V.ι.IsOver S := ⟨rfl⟩
  have hV_top : weilRestrictionOpenLocus g j' ((V : Scheme.{u}).asOver S)
      ((weilRestrictionPresheaf g X').map (V.ι.asOver S).op
        (weilRestrictionCounitSection g X')) = ⊤ := by
    rw [← preimage_weilRestrictionOpenLocus g j' (V.ι.asOver S)
      (weilRestrictionCounitSection g X'), eq_top_iff]
    rintro ⟨x, hx⟩ _
    exact hx
  obtain ⟨ψV, hψV⟩ := (weilRestrictionOpenLocus_eq_top_iff g j' _ _).1 hV_top
  let ψVL : pullback ((V : Scheme.{u}) ↘ S) g ⟶ U' := ψV.left
  have _ : ψVL.IsOver S' := ⟨Over.w ψV⟩
  let invF : (V : Scheme.{u}) ⟶ weilRestriction g U' := weilRestrictionLift g ψVL
  have hinvF_over : invF.IsOver S := instIsOverWeilRestrictionLift g ψVL
  have hinvF_counit :
      pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g U' ↘ S) g invF (𝟙 S') (𝟙 S)
          (by rw [Category.comp_id, hinvF_over.1]) (by simp) ≫
        weilRestrictionCounit g U' = ψVL :=
    pullback_map_weilRestrictionLift_counit g ψVL
  have hψV_left : ψVL ≫ j' =
      pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g X' ↘ S) g V.ι (𝟙 S') (𝟙 S)
        (by simp) (by simp) ≫ weilRestrictionCounit g X' := by
    have h1 := congrArg (wrOf g) hψV
    rw [wrPresheafMap_app, wrPresheaf_map] at h1
    have h1L : ψVL ≫ j' =
        ((Over.pullback g).map (V.ι.asOver S)).left ≫ (weilRestrictionCounitSection g X').left := by
      dsimp only [wrOf] at h1; exact congrArg Over.Hom.left h1
    rw [weilRestrictionCounitSection_left] at h1L
    refine h1L.trans (congrArg (· ≫ weilRestrictionCounit g X') ?_)
    exact pullback.hom_ext (pullback.lift_fst _ _ _ |>.trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).symm.trans
        (pullback.lift_snd _ _ _).symm))
  have hinvF_fac : invF ≫ weilRestrictionMap g j' = V.ι := by
    have _ : (invF ≫ weilRestrictionMap g j').IsOver S :=
      ⟨by rw [Category.assoc, comp_over, hinvF_over.1]⟩
    refine weilRestriction_hom_ext g ?_
    have hm :
        pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g X' ↘ S) g
            (invF ≫ weilRestrictionMap g j') (𝟙 S') (𝟙 S) (by simp) (by simp) =
          pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g U' ↘ S) g invF (𝟙 S') (𝟙 S)
            (by rw [Category.comp_id, hinvF_over.1]) (by simp) ≫
          pullback.map (weilRestriction g U' ↘ S) g (weilRestriction g X' ↘ S) g
            (weilRestrictionMap g j') (𝟙 S') (𝟙 S) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [hm, Category.assoc, pullback_map_weilRestrictionMap_counit, ← Category.assoc, hinvF_counit]
    exact hψV_left
  have hf_range : Set.range (weilRestrictionMap g j') ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hf_top : weilRestrictionOpenLocus g j' ((weilRestriction g U').asOver S)
        ((weilRestrictionPresheaf g X').map ((weilRestrictionMap g j').asOver S).op
          (weilRestrictionCounitSection g X')) = ⊤ := by
      rw [weilRestrictionOpenLocus_eq_top_iff]
      refine ⟨weilRestrictionCounitSection g U', wrPresheaf_ext g ?_⟩
      rw [wrPresheafMap_app, wrPresheaf_map]
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, OverClass.asOverHom_left]
      change (weilRestrictionCounitSection g U').left ≫ j' =
        ((Over.pullback g).map ((weilRestrictionMap g j').asOver S)).left ≫
          (weilRestrictionCounitSection g X').left
      rw [weilRestrictionCounitSection_left, weilRestrictionCounitSection_left]
      exact (pullback_map_weilRestrictionMap_counit g j').symm
    have hw : w ∈ ((weilRestrictionMap g j').asOver S).left ⁻¹ᵁ V := by
      rw [preimage_weilRestrictionOpenLocus g j' ((weilRestrictionMap g j').asOver S)
        (weilRestrictionCounitSection g X'), hf_top]
      trivial
    exact hw
  let toV : weilRestriction g U' ⟶ V := IsOpenImmersion.lift V.ι (weilRestrictionMap g j') hf_range
  have htoV_ι : toV ≫ V.ι = weilRestrictionMap g j' :=
    IsOpenImmersion.lift_fac V.ι (weilRestrictionMap g j') hf_range
  have htoV_over : toV.IsOver S := ⟨by
    change toV ≫ (V.ι ≫ (weilRestriction g X' ↘ S)) = weilRestriction g U' ↘ S
    rw [← Category.assoc, htoV_ι, comp_over]⟩
  have htoV_invF : toV ≫ invF = 𝟙 (weilRestriction g U') := by
    have _ : (toV ≫ invF).IsOver S := ⟨by rw [Category.assoc, hinvF_over.1, htoV_over.1]⟩
    refine weilRestriction_hom_ext g ?_
    rw [← cancel_mono j']
    have hm_id :
        pullback.map (weilRestriction g U' ↘ S) g (weilRestriction g U' ↘ S) g
          (𝟙 (weilRestriction g U')) (𝟙 S') (𝟙 S) (by simp) (by simp) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp
    have hm_comp :
        pullback.map (weilRestriction g U' ↘ S) g (weilRestriction g U' ↘ S) g
            (toV ≫ invF) (𝟙 S') (𝟙 S) (by simp) (by simp) =
          pullback.map (weilRestriction g U' ↘ S) g ((V : Scheme.{u}) ↘ S) g toV (𝟙 S') (𝟙 S)
            (by rw [Category.comp_id, htoV_over.1]) (by simp) ≫
          pullback.map ((V : Scheme.{u}) ↘ S) g (weilRestriction g U' ↘ S) g invF (𝟙 S') (𝟙 S)
            (by rw [Category.comp_id, hinvF_over.1]) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [hm_id, Category.id_comp, hm_comp, Category.assoc, Category.assoc, reassoc_of% hinvF_counit,
      hψV_left, ← Category.assoc]
    refine (congrArg (· ≫ weilRestrictionCounit g X') ?_).trans
      (pullback_map_weilRestrictionMap_counit g j')
    apply pullback.hom_ext <;> simp [htoV_ι]
  have hinvF_toV : invF ≫ toV = 𝟙 (V : Scheme.{u}) := by
    rw [← cancel_mono V.ι, Category.assoc, htoV_ι, hinvF_fac, Category.id_comp]
  have _ : IsIso toV := ⟨⟨invF, htoV_invF, hinvF_toV⟩⟩
  rw [show weilRestrictionMap g j' = toV ≫ V.ι from htoV_ι.symm]
  exact IsOpenImmersion.comp toV V.ι

end OpenSubfunctors

/-! ### 3. Non-Vacuity Witness -/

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
