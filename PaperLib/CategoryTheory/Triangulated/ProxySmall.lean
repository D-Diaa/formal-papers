/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Triangulated.CompactGeneration

/-!
# Shifted Right Orthogonals and Proxy-Small Objects in Pretriangulated Categories

This module develops the general theory of shifted right orthogonals and Dwyer–Greenlees–Iyengar
proxy-smallness in pretriangulated categories, building on `ObjectProperty.IsThick`,
`ObjectProperty.thickClosure`, and `IsCompactObject` from
`PaperLib.CategoryTheory.Triangulated.CompactGeneration`.

1. **Retract stability of orthogonals**: in any category with zero morphisms, both
   `P.rightOrthogonal` and `P.leftOrthogonal` are stable under retracts.
2. **Shifted right orthogonals (`shiftedRightOrthogonal`)**: the object property of targets `X`
   receiving only zero morphisms from all shifts `Y⟦n⟧` (`Y ∈ S`, `n : ℤ`), with antitonicity,
   isomorphism invariance, shift invariance, and adjoint transfer along shift-commuting adjunctions.
3. **Thick orthogonal complements**: for any `ℤ`-shift-stable object property `P`, both
   `P.rightOrthogonal` and `P.leftOrthogonal` are thick subcategories, and for every object
   property `S`, `S.thickClosure.rightOrthogonal = shiftedRightOrthogonal S`; hence
   `shiftedRightOrthogonal S` is thick and invariant under replacing `S` by `S.thickClosure`.
4. **Dwyer–Greenlees–Iyengar proxy-smallness (`IsProxySmall`)**: an object `K` is proxy-small
   relative to `R` when there exists a Koszul proxy `W ∈ thick(R) ∩ thick(K)` with
   `shiftedRightOrthogonal (ObjectProperty.singleton W) =
     shiftedRightOrthogonal (ObjectProperty.singleton K)`, satisfying thick-inclusion,
   reflexivity, isomorphism and right-shift invariance, transitivity along `S ∈ thick(R)`,
   compact Koszul proxy extraction when `R` is `w`-compact, and thick-closure right-orthogonal
   equality.

## Main definitions

* `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal`: the shifted right orthogonal of
  an object property in a category with zero morphisms and a `ℤ`-shift.
* `PaperLib.CategoryTheory.Triangulated.IsProxySmall`: Dwyer–Greenlees–Iyengar proxy-smallness
  of `K` relative to `R` via a Koszul proxy `W`.

## Main results

* `PaperLib.CategoryTheory.Triangulated.isStableUnderRetracts_rightOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.isStableUnderRetracts_leftOrthogonal`: retract stability
  of Hom-orthogonals.
* `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal_anti`,
  `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal_singleton_of_iso`,
  `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal_singleton_shift`,
  `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal_adjunction_iff`: invariance and
  adjoint transfer for shifted right orthogonals.
* `PaperLib.CategoryTheory.Triangulated.isThick_rightOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.isThick_leftOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.instIsThickShiftedRightOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.shiftedRightOrthogonal_thickClosure`: thick closure of
  orthogonals and identification of `S.thickClosure.rightOrthogonal` with
  `shiftedRightOrthogonal S`.
* `PaperLib.CategoryTheory.Triangulated.isProxySmall_iff`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.of_mem_thickClosure`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.self`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.of_iso_left`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.of_iso_right`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.shift_right`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.trans_of_mem_thickClosure`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.exists_isCompactObject`,
  `PaperLib.CategoryTheory.Triangulated.IsProxySmall.thickClosure_rightOrthogonal_eq`:
  calculus of proxy-smallness and compact Koszul proxy extraction.

## References

* W. G. Dwyer, J. P. C. Greenlees, and S. Iyengar, *Duality in algebra and topology*, Adv. Math.
  **200** (2006), no. 2, 357–402, doi:10.1016/j.aim.2005.11.004, arXiv:math/0510247.
* M. Hovey, J. H. Palmieri, and N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer.
  Math. Soc. **128** (1997), no. 610, doi:10.1090/memo/0610.
* A. Neeman, *Triangulated Categories*, Princeton Univ. Press, 2001,
  doi:10.1515/9781400837212.

## Tags

triangulated category, shifted right orthogonal, thick subcategory, proxy-small, Koszul proxy,
compact object
-/

public section

noncomputable section

namespace PaperLib.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive
  _root_.CategoryTheory.Pretriangulated
open scoped ZeroObject

universe w v v₁ v₂ u u₁ u₂

/-! ### 1. Retract Stability of Hom-Orthogonals -/

section RetractOrthogonal

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The right Hom-orthogonal of any object property in a category with zero morphisms is stable
under retracts. -/
theorem isStableUnderRetracts_rightOrthogonal (P : ObjectProperty C) :
    P.rightOrthogonal.IsStableUnderRetracts where
  of_retract r hY _ f hX := by
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc, hY (f ≫ r.i) hX, zero_comp]

/-- The left Hom-orthogonal of any object property in a category with zero morphisms is stable
under retracts. -/
theorem isStableUnderRetracts_leftOrthogonal (P : ObjectProperty C) :
    P.leftOrthogonal.IsStableUnderRetracts where
  of_retract r hY _ f hY' := by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, hY (r.r ≫ f) hY', comp_zero]

end RetractOrthogonal

/-! ### 2. Shifted Right Orthogonals and Adjoint Transfer -/

section ShiftedOrthogonal

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- **Shifted right orthogonal** of an object property `S : ObjectProperty C`: the class of objects
`X : C` receiving only zero morphisms from every `ℤ`-shift `Y⟦n⟧` of every `Y ∈ S`. -/
@[expose]
def shiftedRightOrthogonal (S : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ ⦃Y : C⦄, S Y → ∀ n : ℤ, ∀ f : Y⟦n⟧ ⟶ X, f = 0

/-- Membership characterization for `shiftedRightOrthogonal`. -/
theorem shiftedRightOrthogonal_iff (S : ObjectProperty C) (X : C) :
    shiftedRightOrthogonal S X ↔ ∀ ⦃Y : C⦄, S Y → ∀ n : ℤ, ∀ f : Y⟦n⟧ ⟶ X, f = 0 :=
  Iff.rfl

/-- Singleton specialization of `shiftedRightOrthogonal`. -/
theorem shiftedRightOrthogonal_singleton_iff (K X : C) :
    shiftedRightOrthogonal (ObjectProperty.singleton K) X ↔
      ∀ n : ℤ, ∀ f : K⟦n⟧ ⟶ X, f = 0 := by
  refine ⟨fun h n f ↦ h ((ObjectProperty.singleton_iff K K).mpr rfl) n f, fun h Y hY n f ↦ ?_⟩
  rw [ObjectProperty.singleton_iff] at hY
  subst hY
  exact h n f

/-- Antitonicity of `shiftedRightOrthogonal` in the generating object property. -/
theorem shiftedRightOrthogonal_anti {S T : ObjectProperty C} (h : S ≤ T) :
    shiftedRightOrthogonal T ≤ shiftedRightOrthogonal S :=
  fun _ hX _ hSY n f ↦ hX (h _ hSY) n f

/-- Isomorphism invariance of `shiftedRightOrthogonal` on singleton properties. -/
theorem shiftedRightOrthogonal_singleton_of_iso {K K' : C} (e : K ≅ K') :
    shiftedRightOrthogonal (ObjectProperty.singleton K) =
      shiftedRightOrthogonal (ObjectProperty.singleton K') := by
  ext X
  simp only [shiftedRightOrthogonal_singleton_iff]
  refine ⟨fun h n f ↦ ?_, fun h n f ↦ ?_⟩
  · have h0 : (shiftFunctor C n).map e.hom ≫ f = 0 := h n ((shiftFunctor C n).map e.hom ≫ f)
    rw [← cancel_epi ((shiftFunctor C n).map e.hom), comp_zero]
    exact h0
  · have h0 : (shiftFunctor C n).map e.inv ≫ f = 0 := h n ((shiftFunctor C n).map e.inv ≫ f)
    rw [← cancel_epi ((shiftFunctor C n).map e.inv), comp_zero]
    exact h0

/-- Shift invariance of `shiftedRightOrthogonal` on singleton properties. -/
theorem shiftedRightOrthogonal_singleton_shift (K : C) (m : ℤ) :
    shiftedRightOrthogonal (ObjectProperty.singleton (K⟦m⟧)) =
      shiftedRightOrthogonal (ObjectProperty.singleton K) := by
  ext X
  simp only [shiftedRightOrthogonal_singleton_iff]
  refine ⟨fun h n f ↦ ?_, fun h n f ↦ ?_⟩
  · let e : (K⟦m⟧)⟦n - m⟧ ≅ K⟦n⟧ :=
      ((shiftFunctorAdd' C m (n - m) n (add_sub_cancel m n)).app K).symm
    have h0 : e.hom ≫ f = 0 := h (n - m) (e.hom ≫ f)
    rw [← cancel_epi e.hom, comp_zero]
    exact h0
  · let e : K⟦m + n⟧ ≅ (K⟦m⟧)⟦n⟧ := (shiftFunctorAdd C m n).app K
    have h0 : e.hom ≫ f = 0 := h (m + n) (e.hom ≫ f)
    rw [← cancel_epi e.hom, comp_zero]
    exact h0

end ShiftedOrthogonal

/-- **Adjoint transfer of shifted right orthogonals**: for an adjunction `adj : F ⊣ G` between
`ℤ`-shifted categories with zero morphisms such that `F` commutes with `ℤ`-shifts, an object
`X : D` lies in `shiftedRightOrthogonal (singleton (F.obj K))` if and only if `G.obj X` lies in
`shiftedRightOrthogonal (singleton K)`. -/
theorem shiftedRightOrthogonal_adjunction_iff
    {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasShift D ℤ]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] (K : C) (X : D) :
    shiftedRightOrthogonal (ObjectProperty.singleton (F.obj K)) X ↔
      shiftedRightOrthogonal (ObjectProperty.singleton K) (G.obj X) := by
  have hFL : F.IsLeftAdjoint := adj.isLeftAdjoint
  have hGR : G.IsRightAdjoint := adj.isRightAdjoint
  simp only [shiftedRightOrthogonal_singleton_iff]
  refine ⟨fun h n g ↦ ?_, fun h n f ↦ ?_⟩
  · let φ := (F.commShiftIso n).inv.app K ≫ (adj.homEquiv (K⟦n⟧) X).symm g
    have hφ : φ = 0 := h n φ
    have hsymm : (adj.homEquiv (K⟦n⟧) X).symm g = 0 := by
      rw [← cancel_epi ((F.commShiftIso n).inv.app K), comp_zero]
      exact hφ
    have hg := congrArg (adj.homEquiv (K⟦n⟧) X) hsymm
    rw [(adj.homEquiv (K⟦n⟧) X).apply_symm_apply, adj.homEquiv_unit, G.map_zero,
      comp_zero] at hg
    exact hg
  · let ψ := adj.homEquiv (K⟦n⟧) X ((F.commShiftIso n).hom.app K ≫ f)
    have hψ : ψ = 0 := h n ψ
    have hcomp := congrArg (adj.homEquiv (K⟦n⟧) X).symm hψ
    rw [(adj.homEquiv (K⟦n⟧) X).symm_apply_apply, adj.homEquiv_counit, F.map_zero,
      zero_comp] at hcomp
    rw [← cancel_epi ((F.commShiftIso n).hom.app K), comp_zero]
    exact hcomp

/-! ### 3. Thick Subcategories and Orthogonal Complements -/

section ThickOrthogonals

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For any `ℤ`-shift-stable object property `P`, `P.rightOrthogonal` is a thick subcategory. -/
theorem isThick_rightOrthogonal (P : ObjectProperty C) [P.IsStableUnderShift ℤ] :
    P.rightOrthogonal.IsThick :=
  (ObjectProperty.isThick_iff _).mpr ⟨inferInstance, isStableUnderRetracts_rightOrthogonal P⟩

/-- For any `ℤ`-shift-stable object property `P`, `P.leftOrthogonal` is a thick subcategory. -/
theorem isThick_leftOrthogonal (P : ObjectProperty C) [P.IsStableUnderShift ℤ] :
    P.leftOrthogonal.IsThick :=
  (ObjectProperty.isThick_iff _).mpr ⟨inferInstance, isStableUnderRetracts_leftOrthogonal P⟩

private def shiftOrbitProperty (X : C) : ObjectProperty C :=
  fun Z ↦ ∃ n : ℤ, Nonempty (Z ≅ X⟦n⟧)

private instance instIsStableUnderShiftOrbit (X : C) :
    (shiftOrbitProperty X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun _ ⟨n, ⟨e⟩⟩ ↦
        ⟨n + a, ⟨(shiftFunctor C a).mapIso e ≪≫ (shiftFunctorAdd C n a).symm.app X⟩⟩ }

/-- **Thick-closure orthogonal identity**: an object lies in `S.thickClosure.rightOrthogonal` if
and only if it lies in `shiftedRightOrthogonal S`. -/
theorem thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal (S : ObjectProperty C) :
    S.thickClosure.rightOrthogonal = shiftedRightOrthogonal S := by
  ext X
  constructor
  · intro hX Y hY n f
    exact hX f (S.thickClosure.le_shift n Y (S.le_thickClosure Y hY))
  · intro hX Z f hZ
    let Q : ObjectProperty C := (shiftOrbitProperty X).leftOrthogonal
    have hQThick : Q.IsThick := isThick_leftOrthogonal (shiftOrbitProperty X)
    have hSQ : S ≤ Q := by
      intro Y hY W g ⟨n, ⟨eW⟩⟩
      let ηX : X⟦n⟧⟦-n⟧ ≅ X := (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app X
      let h₀ : Y⟦-n⟧ ⟶ X := (shiftFunctor C (-n)).map (g ≫ eW.hom) ≫ ηX.hom
      have hh₀ : h₀ = 0 := hX hY (-n) h₀
      have hk_neg : (shiftFunctor C (-n)).map (g ≫ eW.hom) = 0 := by
        rw [← Category.comp_id ((shiftFunctor C (-n)).map (g ≫ eW.hom)), ← ηX.hom_inv_id,
          ← Category.assoc]
        change h₀ ≫ ηX.inv = 0
        rw [hh₀, zero_comp]
      let ε := shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)
      let εY : Y⟦-n⟧⟦n⟧ ≅ Y := ε.app Y
      have hnat := ε.hom.naturality (g ≫ eW.hom)
      change (shiftFunctor C n).map ((shiftFunctor C (-n)).map (g ≫ eW.hom)) ≫
          ε.hom.app (X⟦n⟧) =
        εY.hom ≫ (g ≫ eW.hom) at hnat
      rw [hk_neg, Functor.map_zero, zero_comp] at hnat
      have hg0 : g ≫ eW.hom = 0 := by
        rw [← Category.id_comp (g ≫ eW.hom), ← εY.inv_hom_id, Category.assoc, ← hnat, comp_zero]
      rw [← Category.comp_id g, ← eW.hom_inv_id, ← Category.assoc, hg0, zero_comp]
    have hZQ : Q Z := ((S.prop_thickClosure_iff Z).mp hZ) Q hSQ hQThick
    exact hZQ f ⟨0, ⟨((shiftFunctorZero C ℤ).app X).symm⟩⟩

/-- For every object property `S`, `shiftedRightOrthogonal S` is a thick subcategory. -/
instance instIsThickShiftedRightOrthogonal (S : ObjectProperty C) :
    (shiftedRightOrthogonal S).IsThick := by
  rw [← thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal S]
  exact isThick_rightOrthogonal S.thickClosure

/-- Taking `shiftedRightOrthogonal` is invariant under passing to `thickClosure`. -/
@[simp]
theorem shiftedRightOrthogonal_thickClosure (S : ObjectProperty C) :
    shiftedRightOrthogonal S.thickClosure = shiftedRightOrthogonal S := by
  rw [← thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal,
    ← thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal,
    ObjectProperty.thickClosure_thickClosure]

end ThickOrthogonals

/-! ### 4. Dwyer–Greenlees–Iyengar Proxy-Smallness -/

section ProxySmall

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Dwyer–Greenlees–Iyengar Proxy-Smallness** (*Adv. Math.* **200** (2006), Definition 4.6):
an object `K : C` is *proxy-small* relative to `R : C` if there exists a Koszul proxy `W : C`
belonging to both `thick(R)` and `thick(K)` with `shiftedRightOrthogonal (singleton W) =
shiftedRightOrthogonal (singleton K)`. -/
class IsProxySmall (R K : C) : Prop where
  /-- Existence of a Koszul proxy `W ∈ thick(R) ∩ thick(K)` detecting `K`-acyclicity. -/
  exists_koszulProxy :
    ∃ W : C,
      (ObjectProperty.singleton R).thickClosure W ∧
      (ObjectProperty.singleton K).thickClosure W ∧
      shiftedRightOrthogonal (ObjectProperty.singleton W) =
        shiftedRightOrthogonal (ObjectProperty.singleton K)

/-- Explicit existential characterization of `IsProxySmall R K`. -/
theorem isProxySmall_iff (R K : C) :
    IsProxySmall R K ↔
      ∃ W : C,
        (ObjectProperty.singleton R).thickClosure W ∧
        (ObjectProperty.singleton K).thickClosure W ∧
        shiftedRightOrthogonal (ObjectProperty.singleton W) =
          shiftedRightOrthogonal (ObjectProperty.singleton K) :=
  ⟨fun h ↦ h.exists_koszulProxy, fun h ↦ ⟨h⟩⟩

private lemma thickClosure_singleton_le_of_mem {A : C} {P : ObjectProperty C} [P.IsThick]
    (hA : P A) : (ObjectProperty.singleton A).thickClosure ≤ P := by
  rw [ObjectProperty.thickClosure_le_iff]
  intro Z hZ
  rw [ObjectProperty.singleton_iff] at hZ
  subst hZ
  exact hA

private lemma thickClosure_singleton_le_of_iso {A B : C} (e : A ≅ B) :
    (ObjectProperty.singleton A).thickClosure ≤ (ObjectProperty.singleton B).thickClosure :=
  thickClosure_singleton_le_of_mem <|
    (ObjectProperty.singleton B).thickClosure.prop_of_iso e.symm
      ((ObjectProperty.singleton B).le_thickClosure B ((ObjectProperty.singleton_iff B B).mpr rfl))

/-- Every object in `(ObjectProperty.singleton R).thickClosure` is proxy-small relative to `R` with
Koszul proxy `W = K`. -/
theorem IsProxySmall.of_mem_thickClosure {R K : C}
    (hK : (ObjectProperty.singleton R).thickClosure K) : IsProxySmall R K :=
  ⟨⟨K, hK,
    (ObjectProperty.singleton K).le_thickClosure K ((ObjectProperty.singleton_iff K K).mpr rfl),
    rfl⟩⟩

/-- Reflexivity of proxy-smallness: `R` is proxy-small relative to itself. -/
theorem IsProxySmall.self (R : C) : IsProxySmall R R :=
  IsProxySmall.of_mem_thickClosure
    ((ObjectProperty.singleton R).le_thickClosure R ((ObjectProperty.singleton_iff R R).mpr rfl))

/-- Left isomorphism invariance of `IsProxySmall`. -/
theorem IsProxySmall.of_iso_left {R R' K : C} (e : R ≅ R') (hRK : IsProxySmall R K) :
    IsProxySmall R' K := by
  obtain ⟨W, hWR, hWK, horth⟩ := hRK.exists_koszulProxy
  exact ⟨⟨W, thickClosure_singleton_le_of_iso e W hWR, hWK, horth⟩⟩

/-- Right isomorphism invariance of `IsProxySmall`. -/
theorem IsProxySmall.of_iso_right {R K K' : C} (e : K ≅ K') (hRK : IsProxySmall R K) :
    IsProxySmall R K' := by
  obtain ⟨W, hWR, hWK, horth⟩ := hRK.exists_koszulProxy
  exact ⟨⟨W, hWR, thickClosure_singleton_le_of_iso e W hWK,
    horth.trans (shiftedRightOrthogonal_singleton_of_iso e)⟩⟩

/-- Shift invariance of `IsProxySmall` in the right argument. -/
theorem IsProxySmall.shift_right {R K : C} (hRK : IsProxySmall R K) (m : ℤ) :
    IsProxySmall R (K⟦m⟧) := by
  obtain ⟨W, hWR, hWK, horth⟩ := hRK.exists_koszulProxy
  have hKm : (ObjectProperty.singleton (K⟦m⟧)).thickClosure (K⟦m⟧) :=
    (ObjectProperty.singleton (K⟦m⟧)).le_thickClosure (K⟦m⟧)
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hKmNeg : (ObjectProperty.singleton (K⟦m⟧)).thickClosure ((K⟦m⟧)⟦-m⟧) :=
    (ObjectProperty.singleton (K⟦m⟧)).thickClosure.le_shift (-m) (K⟦m⟧) hKm
  have e : (K⟦m⟧)⟦-m⟧ ≅ K := (shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).app K
  have hK : (ObjectProperty.singleton (K⟦m⟧)).thickClosure K :=
    (ObjectProperty.singleton (K⟦m⟧)).thickClosure.prop_of_iso e hKmNeg
  exact ⟨⟨W, hWR, thickClosure_singleton_le_of_mem hK W hWK,
    horth.trans (shiftedRightOrthogonal_singleton_shift K m).symm⟩⟩

/-- **Transitivity of proxy-smallness** (*Adv. Math.* **200** (2006), Proposition 4.10): if
`S ∈ thick(R)` and `K` is proxy-small relative to `S`, then `K` is proxy-small relative to `R`. -/
theorem IsProxySmall.trans_of_mem_thickClosure {R S K : C}
    (hRS : (ObjectProperty.singleton R).thickClosure S) (hSK : IsProxySmall S K) :
    IsProxySmall R K := by
  obtain ⟨W, hWS, hWK, horth⟩ := hSK.exists_koszulProxy
  exact ⟨⟨W, thickClosure_singleton_le_of_mem hRS W hWS, hWK, horth⟩⟩

/-- When `R` is `w`-compact in a pretriangulated category with `Type w`-coproducts, every `K` that
is proxy-small relative to `R` admits a `w`-compact Koszul proxy `W ∈ thick(K)` with the same
shifted right orthogonal as `K`. -/
theorem IsProxySmall.exists_isCompactObject [∀ I : Type w, HasCoproductsOfShape I C]
    {R K : C} (hR : IsCompactObject.{w} R) (hRK : IsProxySmall R K) :
    ∃ W : C, IsCompactObject.{w} W ∧
      (ObjectProperty.singleton K).thickClosure W ∧
      shiftedRightOrthogonal (ObjectProperty.singleton W) =
        shiftedRightOrthogonal (ObjectProperty.singleton K) := by
  obtain ⟨W, hWR, hWK, horth⟩ := hRK.exists_koszulProxy
  have hle : (ObjectProperty.singleton R).thickClosure ≤ ObjectProperty.compactObject.{w} C :=
    thickClosure_singleton_le_of_mem ((ObjectProperty.compactObject_iff R).mpr hR)
  exact ⟨W, (ObjectProperty.compactObject_iff W).mp (hle W hWR), hWK, horth⟩

/-- Equality of thick-closure right orthogonals induced by a Koszul proxy `W` with the same shifted
right orthogonal as `K`. -/
theorem IsProxySmall.thickClosure_rightOrthogonal_eq {W K : C}
    (h : shiftedRightOrthogonal (ObjectProperty.singleton W) =
      shiftedRightOrthogonal (ObjectProperty.singleton K)) :
    (ObjectProperty.singleton W).thickClosure.rightOrthogonal =
      (ObjectProperty.singleton K).thickClosure.rightOrthogonal := by
  rw [thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal,
    thickClosure_rightOrthogonal_eq_shiftedRightOrthogonal, h]

end ProxySmall

/-! ### 5. Non-Vacuity Witness -/

private example :
    let Q0 : _root_.HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ) :=
      (_root_.HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ IsZero Q0 ∧ IsCompactObject.{0} Q0 ∧ IsProxySmall Q0 (Q0⟦(1 : ℤ)⟧) := by
  intro Q0
  have hcomp : IsCompactObject.{0} Q0 :=
    (ObjectProperty.compactObject_iff Q0).mp
      ((_root_.HomotopyCategory.isCompactGenerating_singleton_single_rat).le_compactObject Q0
        ((ObjectProperty.singleton_iff Q0 Q0).mpr rfl))
  refine ⟨fun h0 ↦ ?_, hcomp, (IsProxySmall.self Q0).shift_right 1⟩
  have hq : (_root_.HomotopyCategory.quotient (ModuleCat.{0} ℚ) (.up ℤ)).map
      (𝟙 ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj
        (ModuleCat.of ℚ ℚ))) = 0 := h0.eq_of_src _ _
  have H : Homotopy
      (𝟙 ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj (ModuleCat.of ℚ ℚ))) 0 :=
    _root_.HomotopyCategory.homotopyOfEq _ _ hq
  have hcomm := H.comm 0
  rw [dNext_eq H.hom (ComplexShape.up_mk (0 : ℤ) 1 rfl),
    prevD_eq H.hom (ComplexShape.up_mk (-1 : ℤ) 0 rfl),
    HomologicalComplex.single_obj_d, HomologicalComplex.single_obj_d,
    zero_comp, comp_zero, HomologicalComplex.zero_f, add_zero, add_zero,
    HomologicalComplex.id_f] at hcomm
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (ModuleCat.of ℚ ℚ)
  have hid : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := by
    rw [← e.inv_hom_id, ← Category.comp_id e.inv, hcomm, comp_zero, zero_comp]
  have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hid) (1 : ℚ)
  exact one_ne_zero h1

end PaperLib.CategoryTheory.Triangulated
