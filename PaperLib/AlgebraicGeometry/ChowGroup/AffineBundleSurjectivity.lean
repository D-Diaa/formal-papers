module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import PaperLib.AlgebraicGeometry.Blowup.VectorBundle
public import PaperLib.AlgebraicGeometry.ChowGroup.ChernCompatibility
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import PaperLib.AlgebraicGeometry.ChowGroup.LocalizationHomotopy
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Charts
public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
import PaperLib.AlgebraicGeometry.ChowGroup.OrderOfVanishing
import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
import PaperLib.AlgebraicGeometry.ChowGroup.PushforwardPullback
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
import PaperLib.AlgebraicGeometry.WeilDivisor.PolynomialHomotopy
import PaperLib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Surjectivity of Flat Pullback for Zariski Affine Bundles (Fulton Prop. 1.9)

Following Fulton's *Intersection Theory* (Proposition 1.9), this module proves surjectivity of flat
pullback on integral and rational Chow groups for arbitrary Zariski-locally trivial affine
`r`-bundles over Noetherian `κ`-schemes locally of finite type:

1. **General Zariski affine `r`-bundles**: `flatPullback_surjective_of_isZariskiAffineBundle` and
   `rationalFlatPullback_surjective_of_isZariskiAffineBundle`, proved by double induction on the
   fiber rank `r` and Noetherian closed subsets `Z ⊆ X` together with polynomial localization on
   `Spec A[X]` over generic points of integral closed subschemes.
2. **Geometric vector bundles and relative affine spaces**: specializations
   `flatPullback_surjective_totalSpaceScheme`, `rationalFlatPullback_surjective_totalSpaceScheme`,
   `flatPullback_surjective_affineSpace`, and `rationalFlatPullback_surjective_affineSpace`.
3. **Non-degenerate witnesses**: explicit verification on `𝔸^r_κ ↘ Spec κ` and on the total
   space of the non-trivial line bundle `𝒪_{ℙ¹_κ}(1)` over `ℙ¹_κ`.

## Main declarations

- `AlgebraicGeometry.Chow.flatPullback_surjective_of_isZariskiAffineBundle`,
  `rationalFlatPullback_surjective_of_isZariskiAffineBundle`.
- `AlgebraicGeometry.Chow.flatPullback_surjective_totalSpaceScheme`,
  `rationalFlatPullback_surjective_totalSpaceScheme`,
  `flatPullback_surjective_affineSpace`,
  `rationalFlatPullback_surjective_affineSpace`.
- `AlgebraicGeometry.Chow.flatPullback_affineSpace_spec_witness`,
  `flatPullback_totalSpace_projectiveLine_witness`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Chow

/-! ### 1. Localization step, isomorphism transfer, and polynomial-fiber vanishing -/

section Helpers

private lemma isPullback_of_iso_over {E' E S : Scheme.{u}} (e : E' ≅ E)
    (π' : E' ⟶ S) (π : E ⟶ S) (he : e.hom ≫ π = π') :
    IsPullback π' e.hom (𝟙 S) π :=
  (IsPullback.of_id_snd (f := π)).of_iso e.symm (Iso.refl S) (Iso.refl E) (Iso.refl S)
    (by simp [← he]) (by simp) (by simp) (by simp)

private lemma flatPullback_surjective_of_iso {κ : Type u} [Field κ] {E' E S : Scheme.{u}}
    [IsLocallyNoetherian E'] [IsLocallyNoetherian E] [IsLocallyNoetherian S]
    [Scheme.Over E' (Spec (.of κ))] [Scheme.Over E (Spec (.of κ))]
    [Scheme.Over S (Spec (.of κ))]
    [LocallyOfFiniteType (E' ↘ Spec (.of κ))] [LocallyOfFiniteType (E ↘ Spec (.of κ))]
    [LocallyOfFiniteType (S ↘ Spec (.of κ))]
    (e : E' ≅ E) (π' : E' ⟶ S) (π : E ⟶ S) (he : e.hom ≫ π = π')
    [Scheme.Hom.IsOver π' (Spec (.of κ))] [Scheme.Hom.IsOver π (Spec (.of κ))]
    [Flat π'] [Flat π] (r : ℕ) [PureRelativeDimension r π'] [PureRelativeDimension r π]
    {m : ℤ} (hsurj : Function.Surjective (flatPullback κ r π' (m := m))) :
    Function.Surjective (flatPullback κ r π (m := m)) := fun c ↦ by
  have _ : Scheme.Hom.IsOver e.hom (Spec (.of κ)) :=
    ⟨by rw [← comp_over π (Spec (.of κ)), ← Category.assoc, he, comp_over π' (Spec (.of κ))]⟩
  have _ : Scheme.Hom.IsOver (𝟙 S) (Spec (.of κ)) := inferInstance
  have hpb : IsPullback π' e.hom (𝟙 S) π := isPullback_of_iso_over e π' π he
  obtain ⟨α', hα'⟩ := hsurj (pushforwardLinear e.inv (m + r) c)
  refine ⟨pushforwardLinear (𝟙 S) m α', ?_⟩
  rw [flatPullback_pushforwardLinear_of_isPullback κ r (𝟙 S) π hpb α', hα',
    pushforwardLinear_apply, pushforwardLinear_apply, ← equivOfIsoLinear_apply e (m + r),
    ← equivOfIsoLinear_symm_apply e (m + r), LinearEquiv.apply_symm_apply]

private lemma isClosedImmersion_range_eq {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    Set.range i = (i.ker.support : Set X) := by
  rw [Scheme.Hom.support_ker i, i.isClosedEmbedding.isClosed_range.closure_eq]

private lemma isPullback_of_isOpenImmersion {X' X Y' Y : Scheme.{u}}
    {j' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {j : Y' ⟶ Y}
    [IsOpenImmersion j'] [IsOpenImmersion j]
    (hw : j' ≫ f = f' ≫ j) (hr : Set.range j' = f ⁻¹' Set.range j) :
    IsPullback j' f' f j := by
  let e₁ : X' ≅ ((f ⁻¹ᵁ j.opensRange : X.Opens) : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq j' (f ⁻¹ᵁ j.opensRange).ι (by
      rw [Scheme.Opens.range_ι, hr]; change f ⁻¹' Set.range j = f ⁻¹' (j.opensRange : Set Y)
      rw [Scheme.Hom.coe_opensRange])
  have he₁ : e₁.hom ≫ (f ⁻¹ᵁ j.opensRange).ι = j' :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let e₂ : Y' ≅ (j.opensRange : Scheme.{u}) := j.isoOpensRange
  have he₂ : e₂.hom ≫ j.opensRange.ι = j := j.isoOpensRange_hom_ι
  have hf' : e₁.hom ≫ (f ∣_ j.opensRange) = f' ≫ e₂.hom := by
    rw [← cancel_mono j.opensRange.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      he₁, hw, Category.assoc, he₂]
  have hf'' : (f ∣_ j.opensRange) ≫ e₂.inv = e₁.inv ≫ f' := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hf', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (isPullback_morphismRestrict f j.opensRange).flip.of_iso e₁.symm (Iso.refl X)
    e₂.symm (Iso.refl Y) (by simp [← he₁]) (by simp [hf'']) (by simp) (by simp [← he₂])

private lemma isCompl_preimage_of_isPullback_open {Z S U E E_Z E_U : Scheme.{u}}
    {i : Z ⟶ S} {j : U ⟶ S} {π : E ⟶ S} {i' : E_Z ⟶ E} {π_Z : E_Z ⟶ Z}
    {j' : E_U ⟶ E} {π_U : E_U ⟶ U}
    [IsClosedImmersion i] [IsOpenImmersion j] [IsClosedImmersion i']
    (hij : IsCompl (Set.range i) (Set.range j))
    (H_Z : IsPullback i' π_Z π i) (H_U : IsPullback j' π_U π j) :
    IsCompl (Set.range i') (Set.range j') := by
  have hri : Set.range i' = π ⁻¹' Set.range i := by
    rw [isClosedImmersion_range_eq i', Scheme.IdealSheafData.ker_eq_comap_of_isPullback i H_Z,
      Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, ← isClosedImmersion_range_eq i]
  have H_U' :
      IsPullback (π ⁻¹ᵁ j.opensRange).ι ((π ∣_ j.opensRange) ≫ j.isoOpensRange.inv) π j :=
    (isPullback_morphismRestrict π j.opensRange).flip.of_iso (Iso.refl _) (Iso.refl _)
      j.isoOpensRange.symm (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  let e := H_U.isoIsPullback _ _ H_U'
  have he : e.hom ≫ (π ⁻¹ᵁ j.opensRange).ι = j' := H_U.isoIsPullback_hom_fst _ _ H_U'
  have hrj : Set.range j' = π ⁻¹' Set.range j := by
    rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
    exact congrArg (π ⁻¹' ·) (Scheme.Hom.coe_opensRange j)
  rw [hri, hrj]
  exact ⟨Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ Set.disjoint_left.mp hij.disjoint hx1 hx2,
    codisjoint_iff.mpr (Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      simpa [Set.mem_preimage] using hij.codisjoint.eq_top.ge (Set.mem_univ (π x))⟩)⟩

private lemma surj_of_open_compl (κ : Type u) [Field κ] (r : ℕ) {S E_S U E_U : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian E_S]
    [Scheme.Over S (Spec (.of κ))] [Scheme.Over E_S (Spec (.of κ))]
    [LocallyOfFiniteType (S ↘ Spec (.of κ))] [LocallyOfFiniteType (E_S ↘ Spec (.of κ))]
    (π_S : E_S ⟶ S) [Scheme.Hom.IsOver π_S (Spec (.of κ))] [Flat π_S]
    [PureRelativeDimension r π_S] [LocallyOfFiniteType π_S]
    (j : U ⟶ S) [IsOpenImmersion j] (j' : E_U ⟶ E_S) [IsOpenImmersion j']
    (π_U : E_U ⟶ U) (H_U : IsPullback j' π_U π_S j) {m : ℤ}
    (hC_surj :
      let C : Closeds S := ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
      let S_C := (Scheme.IdealSheafData.vanishingIdeal C).subscheme
      let i_C : S_C ⟶ S := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
      let E_C := pullback π_S i_C
      let π_C := pullback.snd π_S i_C
      let i'_C := pullback.fst π_S i_C
      ∀ [Scheme.Over S_C (Spec (.of κ))] [Scheme.Over E_C (Spec (.of κ))]
        [Scheme.Hom.IsOver i_C (Spec (.of κ))] [Scheme.Hom.IsOver i'_C (Spec (.of κ))]
        [Scheme.Hom.IsOver π_C (Spec (.of κ))] [IsClosedImmersion i'_C]
        [IsLocallyNoetherian S_C] [IsLocallyNoetherian E_C]
        [LocallyOfFiniteType (S_C ↘ Spec (.of κ))] [LocallyOfFiniteType (E_C ↘ Spec (.of κ))]
        [Flat π_C] [PureRelativeDimension r π_C],
        Function.Surjective (flatPullback κ r π_C (m := m)))
    {c : ChowGroup E_S (m + r)}
    (hcU :
      ∀ [Scheme.Over U (Spec (.of κ))] [Scheme.Over E_U (Spec (.of κ))]
        [Scheme.Hom.IsOver j (Spec (.of κ))] [Scheme.Hom.IsOver j' (Spec (.of κ))]
        [Scheme.Hom.IsOver π_U (Spec (.of κ))]
        [IsLocallyNoetherian U] [IsLocallyNoetherian E_U]
        [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (E_U ↘ Spec (.of κ))]
        [Flat π_U] [PureRelativeDimension r π_U],
        openPullbackLinear κ j' (m + r) c ∈ LinearMap.range (flatPullback κ r π_U (m := m))) :
    c ∈ LinearMap.range (flatPullback κ r π_S (m := m)) := by
  let C : Closeds S := ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let S_C := (Scheme.IdealSheafData.vanishingIdeal C).subscheme
  let i_C : S_C ⟶ S := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  let E_C := pullback π_S i_C; let π_C := pullback.snd π_S i_C; let i'_C := pullback.fst π_S i_C
  let H_C : IsPullback i'_C π_C π_S i_C := IsPullback.of_hasPullback π_S i_C
  let _ : Scheme.Over S_C (Spec (.of κ)) := ⟨i_C ≫ (S ↘ Spec (.of κ))⟩
  let _ : Scheme.Over E_C (Spec (.of κ)) := ⟨i'_C ≫ (E_S ↘ Spec (.of κ))⟩
  let _ : Scheme.Over U (Spec (.of κ)) := ⟨j ≫ (S ↘ Spec (.of κ))⟩
  let _ : Scheme.Over E_U (Spec (.of κ)) := ⟨j' ≫ (E_S ↘ Spec (.of κ))⟩
  have _ : Scheme.Hom.IsOver i_C (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver i'_C (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver j (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver j' (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver π_C (Spec (.of κ)) := ⟨by
    change π_C ≫ (i_C ≫ (S ↘ Spec (.of κ))) = i'_C ≫ (E_S ↘ Spec (.of κ))
    rw [← Category.assoc, ← H_C.w, Category.assoc, comp_over π_S (Spec (.of κ))]⟩
  have _ : Scheme.Hom.IsOver π_U (Spec (.of κ)) := ⟨by
    change π_U ≫ (j ≫ (S ↘ Spec (.of κ))) = j' ≫ (E_S ↘ Spec (.of κ))
    rw [← Category.assoc, ← H_U.w, Category.assoc, comp_over π_S (Spec (.of κ))]⟩
  have _ : IsClosedImmersion i'_C := MorphismProperty.of_isPullback H_C.flip inferInstance
  have _ : IsLocallyNoetherian S_C := LocallyOfFiniteType.isLocallyNoetherian i_C
  have _ : IsLocallyNoetherian E_C := LocallyOfFiniteType.isLocallyNoetherian i'_C
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have _ : IsLocallyNoetherian E_U := LocallyOfFiniteType.isLocallyNoetherian j'
  have _ : LocallyOfFiniteType (S_C ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ i_C (S ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : LocallyOfFiniteType (E_C ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ i'_C (E_S ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : LocallyOfFiniteType (U ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ j (S ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : LocallyOfFiniteType (E_U ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ j' (E_S ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : Flat π_C := MorphismProperty.of_isPullback H_C ‹Flat π_S›
  have _ : Flat π_U := MorphismProperty.of_isPullback H_U ‹Flat π_S›
  have _ : PureRelativeDimension r π_C := PureRelativeDimension.of_isPullback H_C
  have _ : PureRelativeDimension r π_U := PureRelativeDimension.of_isPullback H_U
  have hiC_j : IsCompl (Set.range i_C) (Set.range j) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact isCompl_compl.symm
  have hi'j' : IsCompl (Set.range i'_C) (Set.range j') :=
    isCompl_preimage_of_isPullback_open hiC_j H_C H_U
  obtain ⟨αU, hαU⟩ := hcU
  obtain ⟨α, rfl⟩ := openPullbackLinear_surjective κ j m αU
  have hker : c - flatPullback κ r π_S α ∈ LinearMap.ker (openPullbackLinear κ j' (m + r)) := by
    rw [LinearMap.mem_ker, map_sub, openPullbackLinear_flatPullback_of_isPullback κ r π_S j H_U,
      hαU, sub_self]
  rw [ker_openPullbackLinear_eq_range_pushforwardLinear κ i'_C j' hi'j' (m + r)] at hker
  obtain ⟨β, hβ⟩ := hker
  obtain ⟨αC, rfl⟩ := hC_surj β
  refine ⟨α + pushforwardLinear i_C m αC, ?_⟩
  rw [map_add, flatPullback_pushforwardLinear_of_isPullback κ r i_C π_S H_C.flip, hβ,
    add_sub_cancel]

private noncomputable def affineSpaceOneSpecIso (A : Type u) [CommRing A] :
    𝔸(ULift.{u} (Fin 1); Spec (.of A)) ≅ Spec (.of A[X]) :=
  let e1 := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) (Spec (.of A))
  let eA := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let e2 : MvPolynomial (ULift.{u} (Fin 1)) Γ(Spec (.of A), ⊤) ≃+* A[X] :=
    (MvPolynomial.mapEquiv (ULift.{u} (Fin 1)) eA).trans
      (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).toRingEquiv
  e1.trans (AlgebraicGeometry.specRingEquivIso e2.symm)

private lemma affineSpaceOneSpecIso_inv_over (A : Type u) [CommRing A] :
    (affineSpaceOneSpecIso A).inv ≫
      (𝔸(ULift.{u} (Fin 1); Spec (.of A)) ↘ Spec (.of A)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) := by
  let e1 := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) (Spec (.of A))
  let eA := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let e2 : MvPolynomial (ULift.{u} (Fin 1)) Γ(Spec (.of A), ⊤) ≃+* A[X] :=
    (MvPolynomial.mapEquiv (ULift.{u} (Fin 1)) eA).trans
      (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).toRingEquiv
  change ((AlgebraicGeometry.specRingEquivIso e2.symm).inv ≫ e1.inv) ≫ _ = _
  rw [Category.assoc, AffineSpace.isoOfIsAffine_inv_over, ← Category.assoc, specRingEquivIso_inv,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun a ↦ ?_
  change e2 (MvPolynomial.C ((Scheme.ΓSpecIso (.of A)).inv a)) = Polynomial.C a
  simp only [RingEquiv.coe_trans, Function.comp_apply, e2, MvPolynomial.mapEquiv_apply,
    MvPolynomial.map_C]
  change (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1)))
    (MvPolynomial.C (eA ((Scheme.ΓSpecIso (.of A)).inv a))) = Polynomial.C a
  rw [show eA ((Scheme.ΓSpecIso (.of A)).inv a) = a from
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id a]
  exact (MvPolynomial.uniqueAlgEquiv A (ULift.{u} (Fin 1))).commutes a

private lemma affineSpaceOneSpecIso_hom_over (A : Type u) [CommRing A] :
    (affineSpaceOneSpecIso A).hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) =
      𝔸(ULift.{u} (Fin 1); Spec (.of A)) ↘ Spec (.of A) := by
  rw [← affineSpaceOneSpecIso_inv_over, Iso.hom_inv_id_assoc]

private lemma genericPoint_asIdeal_of_isDomain (R : Type u) [CommRing R] [IsDomain R] :
    (genericPoint (Spec (.of R))).asIdeal = ⊥ :=
  le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr
    (genericPoint_specializes (⊥ : PrimeSpectrum R)))

private lemma cycleClass_primeCycle_specPolynomial_localization_eq_zero (κ : Type u) [Field κ]
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Scheme.Over (Spec (.of R)) (Spec (.of κ))]
    [LocallyOfFiniteType (Spec (.of R) ↘ Spec (.of κ))]
    {m : ℤ} (w : Spec (.of R[X])) (hw_mem : w ∈ pointsOfDimension (Spec (.of R[X])) (m + 1))
    (hw_bot : w.asIdeal.comap (Polynomial.C : R →+* R[X]) = ⊥)
    (hw_ne : w ≠ genericPoint (Spec (.of R[X]))) :
    ∃ (b : R) (_hb : b ≠ 0),
      let R₀ := Localization.Away b
      have : IsNoetherianRing R₀ :=
        IsLocalization.isNoetherianRing (Submonoid.powers b) R₀ inferInstance
      have : IsLocallyNoetherian (Spec (.of R₀[X])) := inferInstance
      ∃ (w₀ : Spec (.of R₀[X])) (hw₀ : w₀ ∈ pointsOfDimension (Spec (.of R₀[X])) (m + 1)),
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R R₀))) w₀ = w ∧
          cycleClass ⟨AlgebraicCycle.primeCycle w₀,
            AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hw₀⟩ = 0 := by
  let K := FractionRing R
  have hw_prime : w.asIdeal.IsPrime := w.isPrime
  have hw_ne_bot : w.asIdeal ≠ ⊥ := fun h0 ↦ hw_ne <|
    PrimeSpectrum.ext (h0.trans (genericPoint_asIdeal_of_isDomain R[X]).symm)
  have hup : w.asIdeal.IsUpperTo (⊥ : _root_.Ideal R) :=
    _root_.Ideal.isUpperTo_bot_iff.mpr ⟨hw_prime, hw_bot, hw_ne_bot⟩
  let qK := Polynomial.upperToBotEquivMonicIrreducible R K ⟨w.asIdeal, hup⟩
  let _ : Algebra R[X] K[X] := Polynomial.algebra R K
  have _ : IsLocalization (Polynomial.nonZeroConstantSubmonoid R) K[X] :=
    Polynomial.isLocalization_nonZeroConstantSubmonoid R K
  have hspanK : _root_.Ideal.span {(qK : K[X])} = w.asIdeal.map (algebraMap R[X] K[X]) :=
    Polynomial.span_upperToBotEquivMonicIrreducible_apply R K ⟨w.asIdeal, hup⟩
  have hqK_mem : (qK : K[X]) ∈ w.asIdeal.map (algebraMap R[X] K[X]) :=
    hspanK ▸ _root_.Ideal.mem_span_singleton_self _
  obtain ⟨⟨⟨f, hf_mem⟩, s⟩, hfs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Polynomial.nonZeroConstantSubmonoid R) K[X]).mp hqK_mem
  obtain ⟨b, hb_nz, hb_eq⟩ := (Polynomial.mem_nonZeroConstantSubmonoid_iff).mp s.2
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_nz
  let R₀ := Localization.Away b
  have hR₀_dom : IsDomain R₀ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr hb_nz)
  have hR₀_noeth : IsNoetherianRing R₀ :=
    IsLocalization.isNoetherianRing (Submonoid.powers b) R₀ inferInstance
  let toK : R₀ →+* K := IsLocalization.lift (M := Submonoid.powers b) (g := algebraMap R K) (by
    rintro ⟨x, k, rfl⟩
    exact isUnit_iff_ne_zero.mpr (by
      rw [map_pow]
      exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb)))
  let _ : Algebra R₀ K := toK.toAlgebra
  have _ : IsScalarTower R R₀ K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  have hK_frac : IsFractionRing R₀ K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers b) R₀ K
  have hloc_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R R₀))) :=
    IsOpenImmersion.of_isLocalization b
  let φ : R[X] →+* R₀[X] := Polynomial.mapRingHom (algebraMap R R₀)
  let _ : Algebra R[X] R₀[X] := φ.toAlgebra
  have hloc_poly : IsLocalization.Away (Polynomial.C b) R₀[X] := by
    rw [IsLocalization.Away, ← Submonoid.map_powers]; exact Polynomial.isLocalization _ R₀
  have hφ_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsOpenImmersion.of_isLocalization (Polynomial.C b)
  have hCb_notMem : Polynomial.C b ∉ w.asIdeal := fun hmem ↦
    hb (_root_.Ideal.mem_bot.mp (hw_bot ▸ (_root_.Ideal.mem_comap.mpr hmem)))
  have hw_disj :
      Disjoint (Submonoid.powers (Polynomial.C b) : Set R[X]) (w.asIdeal : Set R[X]) :=
    Set.disjoint_iff.mpr (by
      rintro _ ⟨⟨k, rfl⟩, hx⟩; exact hCb_notMem (hw_prime.mem_of_pow_mem k hx))
  let w' : PrimeSpectrum R[X] := w
  have hw_in_range : w' ∈ Set.range (PrimeSpectrum.comap φ) := by
    change w' ∈ Set.range (PrimeSpectrum.comap (algebraMap R[X] R₀[X]))
    rw [PrimeSpectrum.localization_comap_range R₀[X] (Submonoid.powers (Polynomial.C b))]
    exact hw_disj
  obtain ⟨w₀', hw₀_eq⟩ := hw_in_range
  let w₀ : Spec (.of R₀[X]) := w₀'
  have hw₀_map : Spec.map (CommRingCat.ofHom φ) w₀ = w :=
    PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal hw₀_eq)
  let _ : Scheme.Over (Spec (.of R₀)) (Spec (.of κ)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R R₀)) ≫ (Spec (.of R) ↘ Spec (.of κ))⟩
  have _ : LocallyOfFiniteType (Spec (.of R₀) ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ (Spec.map (CommRingCat.ofHom (algebraMap R R₀)))
      (Spec (.of R) ↘ Spec (.of κ)) inferInstance inferInstance
  let _ : Scheme.Over (Spec (.of R₀[X])) (Spec (.of κ)) :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : R₀ →+* R₀[X])) ≫
      (Spec (.of R₀) ↘ Spec (.of κ))⟩
  have hC_lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : R₀ →+* R₀[X]))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : LocallyOfFiniteType (Spec (.of R₀[X]) ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ (Spec.map (CommRingCat.ofHom (Polynomial.C : R₀ →+* R₀[X])))
      (Spec (.of R₀) ↘ Spec (.of κ)) hC_lft inferInstance
  let _ : Scheme.Over (Spec (.of R[X])) (Spec (.of κ)) :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) ≫ (Spec (.of R) ↘ Spec (.of κ))⟩
  have hCR_lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : LocallyOfFiniteType (Spec (.of R[X]) ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
      (Spec (.of R) ↘ Spec (.of κ)) hCR_lft inferInstance
  have _ : Scheme.Hom.IsOver (Spec.map (CommRingCat.ofHom φ)) (Spec (.of κ)) := ⟨by
    change Spec.map (CommRingCat.ofHom φ) ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) ≫ (Spec (.of R) ↘ Spec (.of κ))) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R₀ →+* R₀[X])) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R R₀)) ≫ (Spec (.of R) ↘ Spec (.of κ)))
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 3; refine RingHom.ext fun r ↦ ?_; simp [φ]⟩
  have hw₀_mem : w₀ ∈ pointsOfDimension (Spec (.of R₀[X])) (m + 1) := by
    rw [mem_pointsOfDimension_iff_of_isOpenImmersion κ (j := Spec.map (CommRingCat.ofHom φ)),
      hw₀_map]; exact hw_mem
  have hw₀_ideal : w₀.asIdeal = w.asIdeal.map φ := by
    have hcom : w.asIdeal = w₀.asIdeal.comap φ := congrArg PrimeSpectrum.asIdeal hw₀_map.symm
    rw [hcom]
    exact (IsLocalization.map_under (Submonoid.powers (Polynomial.C b)) R₀[X] w₀.asIdeal).symm
  have hw₀_bot : w₀.asIdeal.comap (Polynomial.C : R₀ →+* R₀[X]) = ⊥ := by
    apply le_bot_iff.mp; intro r₀ hr₀
    obtain ⟨⟨r, s₀, k, hk⟩, hr_eq⟩ := IsLocalization.surj (Submonoid.powers b) r₀
    have hmul : algebraMap R R₀ (b ^ k) * r₀ = algebraMap R R₀ r := by
      simpa only [hk, mul_comm] using hr_eq
    have hmem_C : φ (Polynomial.C r) ∈ w₀.asIdeal := by
      rw [show φ (Polynomial.C r) = Polynomial.C (algebraMap R R₀ r) by simp [φ], ← hmul, map_mul]
      exact w₀.asIdeal.mul_mem_left _ (_root_.Ideal.mem_comap.mp hr₀)
    have hCr : Polynomial.C r ∈ w.asIdeal :=
      (congrArg PrimeSpectrum.asIdeal hw₀_map.symm) ▸ _root_.Ideal.mem_comap.mpr hmem_C
    have hr0 : r = 0 := _root_.Ideal.mem_bot.mp (hw_bot ▸ _root_.Ideal.mem_comap.mpr hCr)
    have hbk_unit : IsUnit (algebraMap R R₀ (b ^ k)) :=
      IsLocalization.map_units (M := Submonoid.powers b) R₀ ⟨b ^ k, k, rfl⟩
    rw [hr0, map_zero] at hmul
    exact _root_.Ideal.mem_bot.mpr (hbk_unit.mul_right_eq_zero.mp hmul)
  have hw₀_ne_bot : w₀.asIdeal ≠ ⊥ := fun h0 ↦ hw_ne_bot <| by
    have h1 := congrArg (_root_.Ideal.comap φ) h0
    have hcom : w.asIdeal = w₀.asIdeal.comap φ := congrArg PrimeSpectrum.asIdeal hw₀_map.symm
    rwa [← hcom, _root_.Ideal.comap_bot_of_injective φ
      (Polynomial.map_injective _ (IsLocalization.injective R₀ (Submonoid.powers_le.mpr hb_nz)))]
      at h1
  have hup₀ : w₀.asIdeal.IsUpperTo (⊥ : _root_.Ideal R₀) :=
    _root_.Ideal.isUpperTo_bot_iff.mpr ⟨w₀.isPrime, hw₀_bot, hw₀_ne_bot⟩
  let inv_b : R₀ := IsLocalization.Away.invSelf b
  let g₀ : R₀[X] := Polynomial.C inv_b * (f.map (algebraMap R R₀))
  have hmap_g₀ : g₀.map (algebraMap R₀ K) = (qK : K[X]) := by
    have hinjK : Function.Injective (algebraMap R₀ K) := IsFractionRing.injective R₀ K
    have hbinv : algebraMap R₀ K inv_b * algebraMap R K b = 1 := by
      have h1 := congrArg (algebraMap R₀ K) (IsLocalization.Away.mul_invSelf (S := R₀) b)
      rwa [map_mul, map_one, ← IsScalarTower.algebraMap_apply R R₀ K b, mul_comm] at h1
    have hfg : (f.map (algebraMap R R₀)).map (algebraMap R₀ K) = algebraMap R[X] K[X] f := by
      rw [Polynomial.map_map]
      exact (congrArg (fun ψ ↦ f.map ψ) (RingHom.ext fun r ↦
        (IsScalarTower.algebraMap_apply R R₀ K r).symm)).trans rfl
    have hfs' : algebraMap R[X] K[X] f = (qK : K[X]) * algebraMap R[X] K[X] (Polynomial.C b) := by
      have hfs1 : (qK : K[X]) * algebraMap R[X] K[X] (s : R[X]) = algebraMap R[X] K[X] f := hfs
      rw [← hfs1, ← hb_eq]
    have hCb : algebraMap R[X] K[X] (Polynomial.C b) = Polynomial.C (algebraMap R K b) := by
      change Polynomial.map (algebraMap R K) (Polynomial.C b) = _; rw [Polynomial.map_C]
    rw [Polynomial.map_mul, Polynomial.map_C, hfg, hfs', hCb]
    calc Polynomial.C (algebraMap R₀ K inv_b) * ((qK : K[X]) * Polynomial.C (algebraMap R K b))
      _ = (qK : K[X]) * Polynomial.C (algebraMap R₀ K inv_b * algebraMap R K b) := by
          rw [Polynomial.C_mul]; ring
      _ = (qK : K[X]) := by rw [hbinv, map_one, mul_one]
  have hg₀_monic : g₀.Monic := by
    have hinjK : Function.Injective (algebraMap R₀ K) := IsFractionRing.injective R₀ K
    have hnat : g₀.natDegree = (qK : K[X]).natDegree := by
      rw [← hmap_g₀, Polynomial.natDegree_map_eq_of_injective hinjK]
    apply hinjK
    rw [map_one, ← qK.2.1.leadingCoeff, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      ← hnat, ← hmap_g₀, Polynomial.coeff_map]
  have hg₀_ne : g₀ ≠ 0 := hg₀_monic.ne_zero
  let _ : Algebra R₀[X] K[X] := Polynomial.algebra R₀ K
  have _ : IsLocalization (Polynomial.nonZeroConstantSubmonoid R₀) K[X] :=
    Polynomial.isLocalization_nonZeroConstantSubmonoid R₀ K
  have hg₀_mem : g₀ ∈ w₀.asIdeal := by
    rw [hw₀_ideal]; exact _root_.Ideal.mul_mem_left _ _ (_root_.Ideal.mem_map_of_mem φ hf_mem)
  have hmap_g₀' : algebraMap R₀[X] K[X] g₀ = (qK : K[X]) := hmap_g₀
  have hspan_g₀ : w₀.asIdeal.map (algebraMap R₀[X] K[X]) =
      _root_.Ideal.span {algebraMap R₀[X] K[X] g₀} := by
    have hqK_gen : _root_.Ideal.span {(qK : K[X])} =
        w₀.asIdeal.map (algebraMap R₀[X] K[X]) := by
      have hmap_comp : (w.asIdeal.map φ).map (algebraMap R₀[X] K[X]) =
          w.asIdeal.map (algebraMap R[X] K[X]) := by
        rw [_root_.Ideal.map_map]; congr 1; ext p <;>
          simp [φ, IsScalarTower.algebraMap_apply R R₀ K]
      rw [hw₀_ideal, hmap_comp, ← hspanK]
    rw [← hqK_gen, hmap_g₀']
  have hw₀_coht : coheight w₀ = 1 := by
    have hhtK : (w₀.asIdeal.map (algebraMap R₀[X] K[X])).height = 1 := by
      rw [hspan_g₀]
      have hmaxK : (_root_.Ideal.span {(qK : K[X])}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible qK.2.2
      rw [← hmap_g₀'] at hmaxK
      exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField K)
    have hht : w₀.asIdeal.height = 1 := by
      have := @IsLocalization.height_map_of_disjoint R₀[X] _ K[X] _ _
        (Polynomial.nonZeroConstantSubmonoid R₀) _ w₀.asIdeal w₀.isPrime
        ((Polynomial.disjoint_nonZeroConstantSubmonoid_iff R₀).mpr hw₀_bot)
      rwa [this] at hhtK
    exact (idealHeight_eq_coheight (.of R₀[X]) w₀).symm.trans hht
  have hgen₀ :
      genericPoint (Spec (.of R₀[X])) ∈ pointsOfDimension (Spec (.of R₀[X])) ((m + 1) + 1) := by
    obtain ⟨n, hn_ht, hn_eq⟩ := mem_pointsOfDimension.mp hw₀_mem
    have hdim0 : topologicalKrullDim (Spec (.of R₀[X])) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      have hc := coheight_add_height_eq_topologicalKrullDim κ w₀
      rw [hw₀_coht, hn_ht] at hc; simpa [add_comm] using hc.symm
    rw [show (m + 1) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
    exact (mem_pointsOfDimension_iff_eq_genericPoint κ hdim0).mpr rfl
  have _ : Nonempty (⊤ : (Spec (.of R₀[X])).Opens) := ⟨⟨genericPoint _, Opens.mem_top _⟩⟩
  let sg₀ : (Spec (.of R₀[X])).functionFieldˣ := Units.mk0
    ((Spec (.of R₀[X])).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R₀[X])).inv g₀))
    ((map_ne_zero_iff _ ((Spec (.of R₀[X])).germToFunctionField_injective ⊤)).mpr
      ((map_ne_zero_iff (Scheme.ΓSpecIso (.of R₀[X])).commRingCatIsoToRingEquiv.symm
        ((Scheme.ΓSpecIso (.of R₀[X])).commRingCatIsoToRingEquiv.symm.injective)).mpr hg₀_ne))
  have hcyc_eq : principalCycle κ hgen₀ sg₀ =
      ⟨AlgebraicCycle.primeCycle w₀,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hw₀_mem⟩ := by
    apply Subtype.ext; ext Q; rw [principalCycle_apply]
    by_cases hQ1 : coheight Q = 1
    · let Q₁ : CodimensionOnePoint (Spec (.of R₀[X])) := ⟨Q, hQ1⟩
      let w₀p : PrimeSpectrum R₀[X] := w₀; let Qp : PrimeSpectrum R₀[X] := Q
      have _ : w₀p.asIdeal.IsPrime := w₀p.isPrime; have _ : Qp.asIdeal.IsPrime := Qp.isPrime
      by_cases hQbot : Qp.asIdeal.comap (Polynomial.C : R₀ →+* R₀[X]) = ⊥
      · by_cases hQw : Q = w₀
        · subst hQw; rw [AlgebraicCycle.primeCycle_apply_self]
          change ((Spec (.of R₀[X])).ord _ Q₁ : ℤ) = 1
          dsimp only [sg₀]; rw [Units.val_mk0,
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ord_spec_global_section g₀ Q₁]
          let L_w := Localization.AtPrime w₀p.asIdeal
          have hhtw : w₀p.asIdeal.height = 1 :=
            (idealHeight_eq_coheight (.of R₀[X]) w₀).trans hw₀_coht
          have hmax :
              IsLocalRing.maximalIdeal L_w = _root_.Ideal.span {algebraMap R₀[X] L_w g₀} := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal w₀p.asIdeal L_w]
            refine le_antisymm (_root_.Ideal.map_le_iff_le_comap.mpr fun h hh ↦ ?_)
              ((_root_.Ideal.span_singleton_le_iff_mem _).mpr
                (_root_.Ideal.mem_map_of_mem _ hg₀_mem))
            obtain ⟨hK, hhK⟩ := _root_.Ideal.mem_span_singleton.mp
              (hspan_g₀ ▸ _root_.Ideal.mem_map_of_mem _ hh)
            obtain ⟨⟨h₁, t⟩, hht⟩ :=
              IsLocalization.surj (Polynomial.nonZeroConstantSubmonoid R₀) hK
            have hht' : hK * algebraMap R₀[X] K[X] t.1 = algebraMap R₀[X] K[X] h₁ := hht
            have hmulR : t.1 * h = g₀ * h₁ :=
              Polynomial.map_injective _ (IsFractionRing.injective R₀ K) <| by
                change algebraMap R₀[X] K[X] (t.1 * h) = algebraMap R₀[X] K[X] (g₀ * h₁)
                rw [map_mul, map_mul, hhK, mul_left_comm, mul_comm (algebraMap R₀[X] K[X] t.1) hK,
                  hht']
            have ht_unit : IsUnit (algebraMap R₀[X] L_w t.1) :=
              (IsLocalization.AtPrime.isUnit_to_map_iff L_w w₀p.asIdeal t.1).mpr
                (Set.disjoint_left.mp
                  ((Polynomial.disjoint_nonZeroConstantSubmonoid_iff R₀).mpr hw₀_bot) t.2)
            rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_span_singleton]
            refine ⟨((ht_unit.unit⁻¹ : L_wˣ) : L_w) * algebraMap R₀[X] L_w h₁,
              ht_unit.mul_left_cancel ?_⟩
            have hmulL := congrArg (algebraMap R₀[X] L_w) hmulR
            rw [map_mul, map_mul] at hmulL; rw [hmulL]
            conv_lhs => rw [← one_mul (algebraMap R₀[X] L_w h₁), ← IsUnit.mul_val_inv ht_unit]
            ring
          have _ : IsNoetherianRing L_w :=
            IsLocalization.isNoetherianRing w₀p.asIdeal.primeCompl L_w inferInstance
          have _ : IsDomain L_w :=
            IsLocalization.isDomain_localization w₀p.asIdeal.primeCompl_le_nonZeroDivisors
          have hnf : ¬IsField L_w := by
            rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, _root_.Ideal.span_singleton_eq_bot]
            exact fun h0 ↦ hg₀_ne (IsLocalization.injective L_w
              w₀p.asIdeal.primeCompl_le_nonZeroDivisors (by rwa [map_zero]))
          have hprin : (IsLocalRing.maximalIdeal L_w).IsPrincipal :=
            ⟨⟨algebraMap R₀[X] L_w g₀, by simpa [_root_.Ideal.submodule_span_eq] using hmax⟩⟩
          have : IsDiscreteValuationRing L_w :=
            ((IsDiscreteValuationRing.TFAE L_w hnf).out 1 5).mpr hprin
          rw [Ring.ord_of_irreducible
              ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax),
            ENat.toNat_one, Nat.cast_one]
        · rw [AlgebraicCycle.primeCycle_apply_of_ne hQw]
          change ((Spec (.of R₀[X])).ord _ Q₁ : ℤ) = 0
          dsimp only [sg₀]; rw [Units.val_mk0,
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ord_spec_global_section g₀ Q₁]
          have hg₀_notQ : g₀ ∉ Qp.asIdeal := fun hg₀Q ↦ by
            have hle_iso : Polynomial.genericFiberOrderIso R₀ K ⟨w₀p, hw₀_bot⟩ ≤
                Polynomial.genericFiberOrderIso R₀ K ⟨Qp, hQbot⟩ := by
              change (Polynomial.genericFiberOrderIso R₀ K ⟨w₀p, hw₀_bot⟩).asIdeal ≤
                (Polynomial.genericFiberOrderIso R₀ K ⟨Qp, hQbot⟩).asIdeal
              rw [Polynomial.genericFiberOrderIso_apply_asIdeal,
                Polynomial.genericFiberOrderIso_apply_asIdeal]
              change _root_.Ideal.map (algebraMap R₀[X] K[X]) w₀.asIdeal ≤
                _root_.Ideal.map (algebraMap R₀[X] K[X]) Qp.asIdeal
              rw [hspan_g₀]
              exact (_root_.Ideal.span_singleton_le_iff_mem _).mpr
                (_root_.Ideal.mem_map_of_mem _ hg₀Q)
            exact hQw (PrimeSpectrum.ext
              (hup₀.eq_of_le ((Polynomial.genericFiberOrderIso R₀ K).le_iff_le.mp hle_iso)
                hQbot)).symm
          rw [Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ Qp.asIdeal g₀).mpr
            hg₀_notQ), ENat.toNat_zero, Nat.cast_zero]
      · have hne : Q ≠ w₀ := fun h ↦ hQbot (by subst h; exact hw₀_bot)
        rw [AlgebraicCycle.primeCycle_apply_of_ne hne]
        change ((Spec (.of R₀[X])).ord _ Q₁ : ℤ) = 0
        dsimp only [sg₀]; rw [Units.val_mk0,
          TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ord_spec_global_section g₀ Q₁]
        have hhtQ : Qp.asIdeal.height = 1 := (idealHeight_eq_coheight (.of R₀[X]) Q).trans hQ1
        have hQ_eq :=
          (TauCeti.AlgebraicGeometry.SchemeWeilDivisor.comap_C_eq_bot_or_eq_map_C_of_height_eq_one
            hhtQ).resolve_left (fun h ↦ hQbot h.1)
        have hg₀_notQ : g₀ ∉ Qp.asIdeal := fun hg₀Q ↦ by
          rw [hQ_eq.1, _root_.Ideal.mem_map_polynomial_C_iff] at hg₀Q
          have h1 : (1 : R₀) ∈ Qp.asIdeal.comap (Polynomial.C : R₀ →+* R₀[X]) := by
            simpa only [Polynomial.coeff_natDegree, hg₀_monic.leadingCoeff] using hg₀Q g₀.natDegree
          exact (Qp.isPrime.comap Polynomial.C).ne_top (_root_.Ideal.eq_top_iff_one _ |>.mpr h1)
        rw [Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ Qp.asIdeal g₀).mpr
          hg₀_notQ), ENat.toNat_zero, Nat.cast_zero]
    · have hne : Q ≠ w₀ := fun h ↦ hQ1 (h ▸ hw₀_coht)
      rw [AlgebraicCycle.primeCycle_apply_of_ne hne,
        (Spec (.of R₀[X])).ord_eq_zero_of_coheight_neq_one hQ1]
  refine ⟨b, hb, w₀, hw₀_mem, hw₀_map, ?_⟩
  rw [← hcyc_eq, cycleClass_eq_zero_iff]; exact principalCycle_mem_ratEquiv κ hgen₀ sg₀

private noncomputable def affineSpaceMapIso (n : Type u) {S T : Scheme.{u}} (e : S ≅ T) :
    𝔸(n; S) ≅ 𝔸(n; T) where
  hom := AffineSpace.map n e.hom
  inv := AffineSpace.map n e.inv
  hom_inv_id := by rw [← AffineSpace.map_comp, Iso.hom_inv_id, AffineSpace.map_id]
  inv_hom_id := by rw [← AffineSpace.map_comp, Iso.inv_hom_id, AffineSpace.map_id]

private lemma mem_pointsOfDimension_iff_of_isClosedImmersion_local {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] {k : ℤ} {z : Z} :
    z ∈ pointsOfDimension Z k ↔ i z ∈ pointsOfDimension X k := by
  simp [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height]

private lemma closeds_image_range_compl_lt {X S U : Scheme.{u}} {i : S ⟶ X} [IsClosedImmersion i]
    {Z : Closeds X} (hi : Set.range i = (Z : Set X)) (j : U ⟶ S) [IsOpenImmersion j]
    {s₀ : S} (hs₀ : s₀ ∈ Set.range j) :
    (⟨i '' (Set.range j)ᶜ,
      i.isClosedEmbedding.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl⟩ :
      Closeds X) < Z := by
  rw [lt_iff_le_and_ne]; refine ⟨?_, fun heq ↦ ?_⟩
  · rintro _ ⟨s, _, rfl⟩; change i s ∈ (Z : Set X); rw [← hi]; exact Set.mem_range_self s
  · have hs₀' : i s₀ ∈ (Z : Set X) := by rw [← hi]; exact Set.mem_range_self s₀
    rw [← heq] at hs₀'
    obtain ⟨s₁, hs₁C, hs₁_eq⟩ := hs₀'
    exact hs₁C (i.isClosedEmbedding.injective hs₁_eq ▸ hs₀)

private theorem flatPullback_surjective_of_isZariskiAffineBundle_aux (κ : Type u) [Field κ]
    (r : ℕ) :
    ∀ {E X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian E]
      [Scheme.Over X (Spec (.of κ))] [Scheme.Over E (Spec (.of κ))]
      [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (E ↘ Spec (.of κ))]
      (π : E ⟶ X) [Scheme.Hom.IsOver π (Spec (.of κ))] [Flat π]
      [PureRelativeDimension r π] [IsZariskiAffineBundle r π] (m : ℤ),
      Function.Surjective (flatPullback κ r π (m := m)) := by
  induction r using Nat.strong_induction_on with
  | _ r ih_r =>
    intro E X _ _ _ _ _ _ π _ _ _ _ m
    have _ : LocallyOfFiniteType π := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π
    have hclosed : ∀ Z : Closeds X,
        ∀ (S : Scheme.{u}) [IsLocallyNoetherian S] [IsReduced S] (i : S ⟶ X)
          [IsClosedImmersion i] [Scheme.Over S (Spec (.of κ))]
          [Scheme.Hom.IsOver i (Spec (.of κ))] [LocallyOfFiniteType (S ↘ Spec (.of κ))],
          Set.range i = (Z : Set X) →
          ∀ (E_S : Scheme.{u}) [IsLocallyNoetherian E_S] (π_S : E_S ⟶ S) (i' : E_S ⟶ E)
            [Scheme.Over E_S (Spec (.of κ))] [Scheme.Hom.IsOver i' (Spec (.of κ))]
            [LocallyOfFiniteType (E_S ↘ Spec (.of κ))]
            [Scheme.Hom.IsOver π_S (Spec (.of κ))] [Flat π_S] [PureRelativeDimension r π_S]
            (H : IsPullback i' π_S π i),
            Function.Surjective (flatPullback κ r π_S (m := m)) := by
      intro Z
      induction Z using WellFoundedLT.induction with
      | ind Z ih_Z =>
        intro S _ _ i _ _ _ _ hi_range E_S _ π_S i' _ _ _ _ _ _ H
        have _ : IsClosedImmersion i' := MorphismProperty.of_isPullback H.flip ‹IsClosedImmersion i›
        by_cases hZ_bot : Z = ⊥
        · have : IsEmpty S := ⟨fun s ↦ by
            have hs : i s ∈ (Z : Set X) := by rw [← hi_range]; exact Set.mem_range_self s
            rw [hZ_bot] at hs; exact hs⟩
          have : IsEmpty E_S := Function.isEmpty π_S
          have : Subsingleton (ChowGroup E_S (m + r)) := inferInstance
          exact fun c ↦ ⟨0, Subsingleton.elim _ _⟩
        · have hneS : Nonempty S := by
            obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hZ_bot (Closeds.ext h0)
            obtain ⟨s, _⟩ := hi_range.symm.subset hx
            exact ⟨s⟩
          have hbundle_S : IsZariskiAffineBundle r π_S := IsZariskiAffineBundle.of_isPullback H
          have _ : LocallyOfFiniteType π_S := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π_S
          have hnoeth_S : AlgebraicGeometry.IsNoetherian S := isNoetherian_of_finiteType i
          have hnoeth_ES : AlgebraicGeometry.IsNoetherian E_S :=
            IsZariskiAffineBundle.isNoetherian (r := r) π_S
          have hC_step : ∀ {U : Scheme.{u}} (j : U ⟶ S) [IsOpenImmersion j] {s₀ : S}
              (hs₀ : s₀ ∈ Set.range j),
              let C : Closeds S := ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
              let S_C := (Scheme.IdealSheafData.vanishingIdeal C).subscheme
              let i_C : S_C ⟶ S := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
              let E_C := pullback π_S i_C; let π_C := pullback.snd π_S i_C
              let i'_C := pullback.fst π_S i_C
              ∀ [Scheme.Over S_C (Spec (.of κ))] [Scheme.Over E_C (Spec (.of κ))]
                [Scheme.Hom.IsOver i_C (Spec (.of κ))] [Scheme.Hom.IsOver i'_C (Spec (.of κ))]
                [Scheme.Hom.IsOver π_C (Spec (.of κ))] [IsClosedImmersion i'_C]
                [IsLocallyNoetherian S_C] [IsLocallyNoetherian E_C]
                [LocallyOfFiniteType (S_C ↘ Spec (.of κ))]
                [LocallyOfFiniteType (E_C ↘ Spec (.of κ))]
                [Flat π_C] [PureRelativeDimension r π_C],
                Function.Surjective (flatPullback κ r π_C (m := m)) := by
            intro U j _ s₀ hs₀ C S_C i_C E_C π_C i'_C _ _ _ _ _ _ _ _ _ _ _ _
            have _ : Scheme.Hom.IsOver (i_C ≫ i) (Spec (.of κ)) := ⟨by
              rw [Category.assoc, comp_over i (Spec (.of κ)), comp_over i_C (Spec (.of κ))]⟩
            have _ : Scheme.Hom.IsOver (i'_C ≫ i') (Spec (.of κ)) := ⟨by
              rw [Category.assoc, comp_over i' (Spec (.of κ)), comp_over i'_C (Spec (.of κ))]⟩
            exact ih_Z _ (closeds_image_range_compl_lt hi_range j hs₀) S_C (i_C ≫ i) (by
              rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
                Scheme.IdealSheafData.range_subschemeι,
                Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl)
              E_C π_C (i'_C ≫ i') ((IsPullback.of_hasPullback π_S i_C).paste_horiz H)
          rcases r with _ | _ | r'
          · obtain ⟨s₀⟩ := hneS
            obtain ⟨U, hs₀U, eU, heU⟩ := hbundle_S.exists_iso_affineSpace s₀
            let j : (U : Scheme.{u}) ⟶ S := U.ι
            let E_U : Scheme.{u} := (π_S ⁻¹ᵁ U : Scheme.{u})
            let π_U : E_U ⟶ (U : Scheme.{u}) := π_S ∣_ U; let j' : E_U ⟶ E_S := (π_S ⁻¹ᵁ U).ι
            have H_U : IsPullback j' π_U π_S j := (isPullback_morphismRestrict π_S U).flip
            intro c
            refine surj_of_open_compl κ 0 π_S j j' π_U H_U
              (hC_step j ⟨⟨s₀, hs₀U⟩, rfl⟩) ?_
            intro _ _ _ _ _ _ _ _ _ _ _
            let e_empty : E_U ≅ (U : Scheme.{u}) :=
              eU.trans (AffineSpace.emptyIso (ULift.{u} (Fin 0)) (U : Scheme.{u}))
            have he_empty : e_empty.hom ≫ 𝟙 (U : Scheme.{u}) = π_U := by
              change (eU.hom ≫ (AffineSpace.emptyIso _ _).hom) ≫ 𝟙 _ = π_U
              rw [Category.comp_id, AffineSpace.emptyIso_hom]; exact heU
            have hU_surj : Function.Surjective (flatPullback κ 0 π_U (m := m)) :=
              flatPullback_surjective_of_iso e_empty.symm (𝟙 (U : Scheme.{u})) π_U
                (by rw [Iso.symm_hom, Iso.inv_comp_eq, he_empty]) 0 fun d ↦
                  ⟨(chowGroupCongr (by omega : m = m + (0 : ℕ))).symm d, by
                    rw [LinearMap.congr_fun (flatPullback_id κ (X := (U : Scheme.{u})) (m := m)),
                      LinearEquiv.coe_coe, chowGroupCongr_symm]
                    change ((chowGroupCongr _).trans (chowGroupCongr _)) d = d
                    rw [chowGroupCongr_trans, chowGroupCongr_rfl, LinearEquiv.refl_apply]⟩
            exact hU_surj _
          · intro c
            obtain ⟨α, rfl⟩ := cycleClass_surjective c
            let f := cyclesOfDimensionEquivFinsupp E_S (m + (1 : ℕ)) α
            have hf : α = (cyclesOfDimensionEquivFinsupp E_S (m + (1 : ℕ))).symm f :=
              ((cyclesOfDimensionEquivFinsupp E_S (m + (1 : ℕ))).symm_apply_apply α).symm
            rw [hf]; clear hf
            induction f using Finsupp.induction with
            | zero => exact ⟨0, by simp⟩
            | single_add w n β _ _ ih =>
              simp only [map_add]
              obtain ⟨a₂, ha₂⟩ := ih
              suffices h1 : cycleClass ((cyclesOfDimensionEquivFinsupp E_S (m + (1 : ℕ))).symm
                  (Finsupp.single w n)) ∈ LinearMap.range (flatPullback κ 1 π_S (m := m)) by
                obtain ⟨a₁, ha₁⟩ := h1
                exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
              rw [cyclesOfDimensionEquivFinsupp_symm_single, map_zsmul]
              refine Submodule.smul_mem _ n ?_
              let w_pt : E_S := w.1
              have hw_mem : w_pt ∈ pointsOfDimension E_S (m + (1 : ℕ)) := w.2
              let Zw : Closeds X := ⟨closure {i (π_S w_pt)}, isClosed_closure⟩
              have hZw_le : Zw ≤ Z := Z.isClosed.closure_subset_iff.mpr
                (Set.singleton_subset_iff.mpr (by rw [← hi_range]; exact Set.mem_range_self _))
              by_cases hZw_eq : Zw = Z
              · have hZ_irr : IsIrreducible (Z : Set X) := by
                  rw [← hZw_eq]; exact isIrreducible_singleton.closure
                have hIrrS : IrreducibleSpace S :=
                  { isPreirreducible_univ := fun U V hUo hVo hU hV ↦ by
                      by_contra hUV
                      have hsub : (Z : Set X) ⊆ i '' Uᶜ ∪ i '' Vᶜ := by
                        rw [← hi_range]; rintro _ ⟨s, rfl⟩
                        by_cases hsU : s ∈ U
                        · exact Or.inr ⟨s, fun hv ↦ hUV ⟨s, trivial, hsU, hv⟩, rfl⟩
                        · exact Or.inl ⟨s, hsU, rfl⟩
                      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp
                          hZ_irr.isPreirreducible) _ _
                          (i.isClosedEmbedding.isClosedMap _ hUo.isClosed_compl)
                          (i.isClosedEmbedding.isClosedMap _ hVo.isClosed_compl) hsub with
                          h₁ | h₂
                      · obtain ⟨s, -, hsU⟩ := hU
                        obtain ⟨s', hs', he⟩ := h₁ (hi_range.subset ⟨s, rfl⟩)
                        exact hs' (i.isClosedEmbedding.injective he ▸ hsU)
                      · obtain ⟨s, -, hsV⟩ := hV
                        obtain ⟨s', hs', he⟩ := h₂ (hi_range.subset ⟨s, rfl⟩)
                        exact hs' (i.isClosedEmbedding.injective he ▸ hsV)
                    toNonempty := hneS }
                have : IsIntegral S :=
                  (isIntegral_iff_irreducibleSpace_and_isReduced S).mpr ⟨hIrrS, ‹_›⟩
                have hπw_gen : π_S w_pt = genericPoint S := by
                  have hgw : IsGenericPoint (i (π_S w_pt)) (Z : Set X) :=
                    congrArg SetLike.coe hZw_eq
                  have hgs : IsGenericPoint (i (genericPoint S)) (Z : Set X) := by
                    have h := (genericPoint_spec S).image i.continuous
                    rwa [Set.image_univ, hi_range, Z.isClosed.closure_eq] at h
                  exact i.isClosedEmbedding.injective (hgw.eq hgs)
                obtain ⟨U₁, hgenU₁, e₁, he₁⟩ := hbundle_S.exists_iso_affineSpace (genericPoint S)
                obtain ⟨U₂, hU₂_aff, hgenU₂, hU₂_le⟩ :=
                  exists_isAffineOpen_mem_and_subset hgenU₁
                let hU₂_le' : U₂ ≤ U₁ := hU₂_le
                let _ : IsAffine (U₂ : Scheme.{u}) := hU₂_aff
                have _ : Nonempty (U₂ : Scheme.{u}) := ⟨⟨genericPoint S, hgenU₂⟩⟩
                have hU₂_int : IsIntegral (U₂ : Scheme.{u}) :=
                  isIntegral_of_isOpenImmersion U₂.ι
                have hU₂_noeth : AlgebraicGeometry.IsNoetherian (U₂ : Scheme.{u}) :=
                  isNoetherian_of_finiteType U₂.ι
                have hR_U₂ : IsPullback (π_S ⁻¹ᵁ U₁).ι (π_S ∣_ U₁) π_S U₁.ι :=
                  (isPullback_morphismRestrict π_S U₁).flip
                have hW_comm : (π_S ⁻¹ᵁ U₂).ι ≫ π_S =
                    ((π_S ∣_ U₂) ≫ S.homOfLE hU₂_le') ≫ U₁.ι := by
                  rw [Category.assoc, Scheme.homOfLE_ι, ← morphismRestrict_ι]
                let qU : (π_S ⁻¹ᵁ U₂ : Scheme.{u}) ⟶ (π_S ⁻¹ᵁ U₁ : Scheme.{u}) :=
                  hR_U₂.lift (π_S ⁻¹ᵁ U₂).ι ((π_S ∣_ U₂) ≫ S.homOfLE hU₂_le') hW_comm
                have hqU : IsPullback qU (π_S ∣_ U₂) (π_S ∣_ U₁) (S.homOfLE hU₂_le') := by
                  refine IsPullback.of_right ?_ (hR_U₂.lift_snd _ _ hW_comm) hR_U₂
                  simpa only [qU, hR_U₂.lift_fst, Scheme.homOfLE_ι] using
                    (isPullback_morphismRestrict π_S U₂).flip
                have hqA : IsPullback (qU ≫ e₁.hom) (π_S ∣_ U₂)
                    (𝔸(ULift.{u} (Fin 1); (U₁ : Scheme.{u})) ↘ (U₁ : Scheme.{u}))
                    (S.homOfLE hU₂_le') :=
                  hqU.of_iso (Iso.refl _) e₁ (Iso.refl _) (Iso.refl _)
                    (by simp) (by simp) (by simp [he₁]) (by simp)
                let e₂ : (π_S ⁻¹ᵁ U₂ : Scheme.{u}) ≅ 𝔸(ULift.{u} (Fin 1); (U₂ : Scheme.{u})) :=
                  hqA.isoIsPullback _ _ (AffineSpace.isPullback_map (S.homOfLE hU₂_le'))
                have he₂ : e₂.hom ≫ (𝔸(ULift.{u} (Fin 1); (U₂ : Scheme.{u})) ↘
                    (U₂ : Scheme.{u})) = π_S ∣_ U₂ := hqA.isoIsPullback_hom_snd _ _ _
                let A := Γ((U₂ : Scheme.{u}), ⊤)
                let eSpec : (U₂ : Scheme.{u}) ≅ Spec (.of A) := (U₂ : Scheme.{u}).isoSpec
                have _ : IsIntegral (Spec (.of A)) := IsIntegral.of_isIso eSpec.hom
                have hA_dom : IsDomain A := (affine_isIntegral_iff (.of A)).mp inferInstance
                have hA_noeth : IsNoetherianRing A :=
                  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (U₂ : Scheme.{u})⟩
                let _ : Scheme.Over (Spec (.of A)) (Spec (.of κ)) :=
                  ⟨eSpec.inv ≫ U₂.ι ≫ (S ↘ Spec (.of κ))⟩
                have _ : Scheme.Hom.IsOver eSpec.inv (Spec (.of κ)) := ⟨rfl⟩
                have _ : LocallyOfFiniteType (Spec (.of A) ↘ Spec (.of κ)) :=
                  MorphismProperty.comp_mem _ eSpec.inv _ inferInstance inferInstance
                let π_A : Spec (.of A[X]) ⟶ Spec (.of A) :=
                  Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X]))
                let _ : Scheme.Over (Spec (.of A[X])) (Spec (.of κ)) :=
                  ⟨π_A ≫ (Spec (.of A) ↘ Spec (.of κ))⟩
                have _ : Scheme.Hom.IsOver π_A (Spec (.of κ)) := ⟨rfl⟩
                have hC_lft : LocallyOfFiniteType π_A :=
                  HasRingHomProperty.Spec_iff.mpr
                    (RingHom.finiteType_algebraMap.mpr inferInstance)
                have _ : LocallyOfFiniteType (Spec (.of A[X]) ↘ Spec (.of κ)) :=
                  MorphismProperty.comp_mem _ π_A _ hC_lft inferInstance
                let φPoly : (π_S ⁻¹ᵁ U₂ : Scheme.{u}) ≅ Spec (.of A[X]) :=
                  e₂.trans ((affineSpaceMapIso _ eSpec).trans (affineSpaceOneSpecIso A))
                have hφPoly_over : φPoly.hom ≫ π_A = (π_S ∣_ U₂) ≫ eSpec.hom := by
                  simp only [φPoly, Iso.trans_hom, Category.assoc]
                  change e₂.hom ≫ (AffineSpace.map (ULift.{u} (Fin 1)) eSpec.hom ≫
                    ((affineSpaceOneSpecIso A).hom ≫ π_A)) = _
                  rw [show (affineSpaceOneSpecIso A).hom ≫ π_A =
                      𝔸(ULift.{u} (Fin 1); Spec (.of A)) ↘ Spec (.of A) from
                    affineSpaceOneSpecIso_hom_over A,
                    AffineSpace.map_over, ← Category.assoc, he₂]
                let _ : Scheme.Over (π_S ⁻¹ᵁ U₂ : Scheme.{u}) (Spec (.of κ)) :=
                  ⟨(π_S ⁻¹ᵁ U₂).ι ≫ (E_S ↘ Spec (.of κ))⟩
                have _ : Scheme.Hom.IsOver (π_S ⁻¹ᵁ U₂).ι (Spec (.of κ)) := ⟨rfl⟩
                have _ : LocallyOfFiniteType ((π_S ⁻¹ᵁ U₂ : Scheme.{u}) ↘ Spec (.of κ)) :=
                  MorphismProperty.comp_mem _ (π_S ⁻¹ᵁ U₂).ι _ inferInstance inferInstance
                have _ : Scheme.Hom.IsOver φPoly.inv (Spec (.of κ)) := ⟨by
                  rw [Iso.inv_comp_eq]; symm
                  change φPoly.hom ≫ (π_A ≫ eSpec.inv ≫ U₂.ι ≫ (S ↘ Spec (.of κ))) =
                    (π_S ⁻¹ᵁ U₂).ι ≫ (E_S ↘ Spec (.of κ))
                  rw [← Category.assoc, hφPoly_over, Category.assoc, Iso.hom_inv_id_assoc,
                    morphismRestrict_ι_assoc, comp_over π_S (Spec (.of κ))]⟩
                have hw_in_pre : w_pt ∈ (π_S ⁻¹ᵁ U₂ : Set E_S) := by
                  change π_S w_pt ∈ U₂; rwa [hπw_gen]
                obtain ⟨w_U₂, hw_U₂_eq⟩ := (Scheme.Opens.range_ι (π_S ⁻¹ᵁ U₂)).symm.subset hw_in_pre
                have hw_U₂_mem :
                    w_U₂ ∈ pointsOfDimension (π_S ⁻¹ᵁ U₂ : Scheme.{u}) (m + 1) := by
                  rw [mem_pointsOfDimension_iff_of_isOpenImmersion κ (π_S ⁻¹ᵁ U₂).ι, hw_U₂_eq]
                  exact hw_mem
                let wA : Spec (.of A[X]) := φPoly.hom w_U₂
                have hφPoly_over_pt : π_A wA = eSpec.hom ((π_S ∣_ U₂) w_U₂) := by
                  change (φPoly.hom ≫ π_A) w_U₂ = ((π_S ∣_ U₂) ≫ eSpec.hom) w_U₂; rw [hφPoly_over]
                have hwA_mem : wA ∈ pointsOfDimension (Spec (.of A[X])) (m + 1) := by
                  have hinv : φPoly.inv wA = w_U₂ := by
                    change (φPoly.hom ≫ φPoly.inv) w_U₂ = w_U₂; rw [φPoly.hom_inv_id]; rfl
                  rw [mem_pointsOfDimension_iff_of_isOpenImmersion κ φPoly.inv, hinv]
                  exact hw_U₂_mem
                have hmaxU : IsMax ((π_S ∣_ U₂) w_U₂) := by
                  rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion U₂.ι]
                  have hpt : U₂.ι ((π_S ∣_ U₂) w_U₂) = genericPoint S := by
                    change (π_S ∣_ U₂ ≫ U₂.ι) w_U₂ = _
                    rw [morphismRestrict_ι, Scheme.Hom.comp_apply, hw_U₂_eq, hπw_gen]
                  rw [hpt, Order.coheight_eq_zero]
                  exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
                have hmaxA : IsMax (π_A wA) := by
                  rwa [hφPoly_over_pt, ← Order.coheight_eq_zero,
                    coheight_eq_of_isOpenImmersion eSpec.hom, Order.coheight_eq_zero]
                have hπA_gen : π_A wA = genericPoint (Spec (.of A)) :=
                  TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax hmaxA
                have hwA_bot : wA.asIdeal.comap (Polynomial.C : A →+* A[X]) = ⊥ :=
                  (congrArg PrimeSpectrum.asIdeal hπA_gen).trans
                    (genericPoint_asIdeal_of_isDomain A)
                by_cases hwA_gen : wA = genericPoint (Spec (.of A[X]))
                · let j₂ : (U₂ : Scheme.{u}) ⟶ S := U₂.ι
                  let E_U₂ : Scheme.{u} := (π_S ⁻¹ᵁ U₂ : Scheme.{u})
                  let π_U₂ : E_U₂ ⟶ (U₂ : Scheme.{u}) := π_S ∣_ U₂
                  let j'₂ : E_U₂ ⟶ E_S := (π_S ⁻¹ᵁ U₂).ι
                  have H_U₂ : IsPullback j'₂ π_U₂ π_S j₂ :=
                    (isPullback_morphismRestrict π_S U₂).flip
                  refine surj_of_open_compl κ 1 π_S j₂ j'₂ π_U₂ H_U₂
                    (hC_step j₂ ⟨⟨genericPoint S, hgenU₂⟩, rfl⟩) ?_
                  intro _ _ _ _ _ _ _ _ _ _ _
                  have _ : IsIntegral (Spec (.of A[X])) := inferInstance
                  have _ : Nonempty E_U₂ := ⟨φPoly.inv (genericPoint (Spec (.of A[X])))⟩
                  have _ : IsIntegral E_U₂ := isIntegral_of_isOpenImmersion φPoly.hom
                  have hw_U₂_coht : Order.coheight w_U₂ = 0 := by
                    rw [← coheight_eq_of_isOpenImmersion φPoly.hom, Order.coheight_eq_zero]
                    change IsMax wA; rw [hwA_gen]
                    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
                  have hw_U₂_gen : w_U₂ = genericPoint E_U₂ :=
                    TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
                      (Order.coheight_eq_zero.mp hw_U₂_coht)
                  have hπ_U₂_mem : π_U₂ w_U₂ ∈ pointsOfDimension (U₂ : Scheme.{u}) m := by
                    let n₀ := (Algebra.trdeg κ ((U₂ : Scheme.{u}).residueField (π_U₂ w_U₂))).toNat
                    have hmem₀ : π_U₂ w_U₂ ∈ pointsOfDimension (U₂ : Scheme.{u}) (n₀ : ℤ) :=
                      mem_pointsOfDimension.mpr
                        ⟨n₀, height_eq_toNat_trdeg_residueField κ _, rfl⟩
                    have hw_mem' := mem_pointsOfDimension_of_coheight_eq_zero_of_flat κ 1 π_U₂
                      hw_U₂_coht hmem₀
                    obtain ⟨n₁, hn₁, hm₁⟩ := mem_pointsOfDimension.mp hw_U₂_mem
                    obtain ⟨n₂, hn₂, hm₂⟩ := mem_pointsOfDimension.mp hw_mem'
                    have hn_eq : (n₁ : ℤ) = (n₂ : ℤ) :=
                      congrArg (Nat.cast (R := ℤ)) (ENat.natCast_inj.mp (hn₁.symm.trans hn₂))
                    rwa [show m = (n₀ : ℤ) by omega]
                  have hdim_U₂ : ∀ y : (U₂ : Scheme.{u}), Order.coheight y = 0 →
                      y ∈ pointsOfDimension (U₂ : Scheme.{u}) m := fun y hy ↦ by
                    rw [(TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
                        (Order.coheight_eq_zero.mp hy)).trans
                        (TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax hmaxU).symm]
                    exact hπ_U₂_mem
                  have hdim_EU₂ : ∀ w' : E_U₂, Order.coheight w' = 0 →
                      w' ∈ pointsOfDimension E_U₂ (m + (1 : ℕ)) := fun w' hw' ↦ by
                    rw [(TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
                        (Order.coheight_eq_zero.mp hw')).trans hw_U₂_gen.symm]
                    exact hw_U₂_mem
                  have hpull_eq :
                      openPullbackLinear κ j'₂ (m + (1 : ℕ))
                        (cycleClass ⟨AlgebraicCycle.primeCycle w_pt,
                          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hw_mem⟩) =
                        flatPullback κ 1 π_U₂ (fundamentalClass (U₂ : Scheme.{u}) hdim_U₂) := by
                    classical
                    rw [flatPullback_fundamentalClass_of_isIntegral κ 1 π_U₂ hdim_U₂ hdim_EU₂,
                      fundamentalClass_eq_primeCycle_of_isIntegral, openPullbackLinear_apply,
                      ChowGroup.openPullback_cycleClass]
                    congr 1; apply Subtype.ext; ext u; rw [cyclesOpenPullback_apply]
                    by_cases hu : u = w_U₂
                    · subst hu
                      rw [hw_U₂_eq, hw_U₂_gen, AlgebraicCycle.primeCycle_apply_self,
                        AlgebraicCycle.primeCycle_apply_self]
                    · have hne : j'₂ u ≠ w_pt := fun h ↦
                        hu (j'₂.isOpenEmbedding.injective (h.trans hw_U₂_eq.symm))
                      have hne' : u ≠ genericPoint E_U₂ := fun h ↦ hu (h.trans hw_U₂_gen.symm)
                      rw [AlgebraicCycle.primeCycle_apply_of_ne hne,
                        AlgebraicCycle.primeCycle_apply_of_ne hne']
                  exact ⟨fundamentalClass (U₂ : Scheme.{u}) hdim_U₂, hpull_eq.symm⟩
                · obtain ⟨b, hb, w₀, hw₀_mem, hw₀_map, hw₀_zero⟩ :=
                    cycleClass_primeCycle_specPolynomial_localization_eq_zero κ A wA
                      hwA_mem hwA_bot hwA_gen
                  let R₀ := Localization.Away b
                  let j₀ : Spec (.of R₀) ⟶ Spec (.of A) :=
                    Spec.map (CommRingCat.ofHom (algebraMap A R₀))
                  let π_R₀ : Spec (.of R₀[X]) ⟶ Spec (.of R₀) :=
                    Spec.map (CommRingCat.ofHom (Polynomial.C : R₀ →+* R₀[X]))
                  let φ : A[X] →+* R₀[X] := Polynomial.mapRingHom (algebraMap A R₀)
                  let j'₀ : Spec (.of R₀[X]) ⟶ Spec (.of A[X]) := Spec.map (CommRingCat.ofHom φ)
                  have _ : IsOpenImmersion j₀ := IsOpenImmersion.of_isLocalization b
                  let _ : Algebra A[X] R₀[X] := φ.toAlgebra
                  have _ : IsLocalization.Away (Polynomial.C b) R₀[X] := by
                    rw [IsLocalization.Away, ← Submonoid.map_powers]
                    exact Polynomial.isLocalization _ R₀
                  have _ : IsOpenImmersion j'₀ := IsOpenImmersion.of_isLocalization (Polynomial.C b)
                  have hw₀_com : j'₀ ≫ π_A = π_R₀ ≫ j₀ := by
                    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                      ← CommRingCat.ofHom_comp]
                    congr 2; refine RingHom.ext fun a ↦ ?_; simp [φ]
                  have H_poly : IsPullback j'₀ π_R₀ π_A j₀ := by
                    refine isPullback_of_isOpenImmersion hw₀_com ?_; ext w'
                    let w'' : PrimeSpectrum A[X] := w'
                    change w'' ∈ Set.range (PrimeSpectrum.comap (algebraMap A[X] R₀[X])) ↔
                      PrimeSpectrum.comap Polynomial.C w'' ∈
                        Set.range (PrimeSpectrum.comap (algebraMap A R₀))
                    rw [PrimeSpectrum.localization_comap_range R₀[X]
                        (Submonoid.powers (Polynomial.C b)),
                      PrimeSpectrum.localization_comap_range R₀ (Submonoid.powers b)]
                    simp only [Set.mem_ofPred_eq, Set.disjoint_left, SetLike.mem_coe,
                      Submonoid.mem_powers_iff, forall_exists_index, forall_apply_eq_imp_iff,
                      PrimeSpectrum.comap_asIdeal, _root_.Ideal.mem_comap, ← map_pow]
                  have H_mid : IsPullback φPoly.inv π_A (π_S ∣_ U₂) eSpec.inv := by
                    refine IsPullback.of_horiz_isIso ⟨?_⟩
                    rw [Iso.inv_comp_eq, ← Category.assoc, hφPoly_over, Category.assoc,
                      Iso.hom_inv_id, Category.comp_id]
                  let j₃ : Spec (.of R₀) ⟶ S := j₀ ≫ eSpec.inv ≫ U₂.ι
                  let j'₃ : Spec (.of R₀[X]) ⟶ E_S := j'₀ ≫ φPoly.inv ≫ (π_S ⁻¹ᵁ U₂).ι
                  have H_U₃ : IsPullback j'₃ π_R₀ π_S j₃ :=
                    (H_poly.paste_horiz H_mid).paste_horiz
                      (isPullback_morphismRestrict π_S U₂).flip
                  have hgen_j₀ : genericPoint (Spec (.of A)) ∈ Set.range j₀ := by
                    change (genericPoint (Spec (.of A)) : PrimeSpectrum A) ∈
                      Set.range (PrimeSpectrum.comap (algebraMap A R₀))
                    rw [PrimeSpectrum.localization_comap_range R₀ (Submonoid.powers b)]
                    change Disjoint _ _; rw [Set.disjoint_left]
                    intro _ ⟨k, hk⟩ hmem
                    rw [SetLike.mem_coe, genericPoint_asIdeal_of_isDomain A,
                      _root_.Ideal.mem_bot] at hmem
                    exact pow_ne_zero k hb (hk.trans hmem)
                  obtain ⟨u₀, hu₀⟩ := hgen_j₀
                  have hgen_j₃ : genericPoint S ∈ Set.range j₃ := by
                    refine ⟨u₀, TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax ?_⟩
                    rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion j₃,
                      ← coheight_eq_of_isOpenImmersion j₀, hu₀, Order.coheight_eq_zero]
                    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
                  refine surj_of_open_compl κ 1 π_S j₃ j'₃ π_R₀ H_U₃ (hC_step j₃ hgen_j₃) ?_
                  intro _ _ _ _ _ _ _ _ _ _ _
                  have hw₀_pt : j'₃ w₀ = w_pt := by
                    change (π_S ⁻¹ᵁ U₂).ι (φPoly.inv (j'₀ w₀)) = w_pt; rw [hw₀_map]
                    change (π_S ⁻¹ᵁ U₂).ι ((φPoly.hom ≫ φPoly.inv) w_U₂) = w_pt
                    rw [φPoly.hom_inv_id]; change (π_S ⁻¹ᵁ U₂).ι w_U₂ = w_pt; exact hw_U₂_eq
                  have hpull0 :
                      openPullbackLinear κ j'₃ (m + (1 : ℕ))
                        (cycleClass ⟨AlgebraicCycle.primeCycle w_pt,
                          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hw_mem⟩) =
                        flatPullback κ 1 π_R₀ 0 := by
                    classical
                    rw [map_zero, openPullbackLinear_apply, ChowGroup.openPullback_cycleClass,
                      ← hw₀_zero]
                    congr 1; apply Subtype.ext; ext u
                    rw [cyclesOpenPullback_apply, AlgebraicCycle.primeCycle_apply,
                      AlgebraicCycle.primeCycle_apply, ← hw₀_pt,
                      j'₃.isOpenEmbedding.injective.eq_iff]
                  exact ⟨0, hpull0.symm⟩
              · let C : Closeds S := ⟨i ⁻¹' (Zw : Set X), Zw.isClosed.preimage i.continuous⟩
                let S_C := (Scheme.IdealSheafData.vanishingIdeal C).subscheme
                let i_C : S_C ⟶ S := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
                let E_C := pullback π_S i_C; let π_C := pullback.snd π_S i_C
                let i'_C := pullback.fst π_S i_C
                have H_C : IsPullback i'_C π_C π_S i_C := IsPullback.of_hasPullback π_S i_C
                have hiC_range : Set.range (i_C ≫ i) = (Zw : Set X) := by
                  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
                    Scheme.IdealSheafData.range_subschemeι,
                    Scheme.IdealSheafData.coe_support_vanishingIdeal]
                  exact Set.image_preimage_eq_iff.mpr (hi_range.symm ▸ hZw_le)
                let _ : Scheme.Over S_C (Spec (.of κ)) := ⟨i_C ≫ (S ↘ Spec (.of κ))⟩
                let _ : Scheme.Over E_C (Spec (.of κ)) := ⟨i'_C ≫ (E_S ↘ Spec (.of κ))⟩
                have _ : Scheme.Hom.IsOver i_C (Spec (.of κ)) := ⟨rfl⟩
                have _ : Scheme.Hom.IsOver i'_C (Spec (.of κ)) := ⟨rfl⟩
                have _ : Scheme.Hom.IsOver (i_C ≫ i) (Spec (.of κ)) := ⟨by
                  rw [Category.assoc, comp_over i (Spec (.of κ))]; rfl⟩
                have _ : Scheme.Hom.IsOver (i'_C ≫ i') (Spec (.of κ)) := ⟨by
                  rw [Category.assoc, comp_over i' (Spec (.of κ))]; rfl⟩
                have _ : IsClosedImmersion i'_C :=
                  MorphismProperty.of_isPullback H_C.flip inferInstance
                have _ : IsLocallyNoetherian S_C := LocallyOfFiniteType.isLocallyNoetherian i_C
                have _ : IsLocallyNoetherian E_C := LocallyOfFiniteType.isLocallyNoetherian i'_C
                have _ : LocallyOfFiniteType (S_C ↘ Spec (.of κ)) :=
                  MorphismProperty.comp_mem _ i_C (S ↘ Spec (.of κ)) inferInstance inferInstance
                have _ : LocallyOfFiniteType (E_C ↘ Spec (.of κ)) :=
                  MorphismProperty.comp_mem _ i'_C (E_S ↘ Spec (.of κ)) inferInstance inferInstance
                have _ : Scheme.Hom.IsOver π_C (Spec (.of κ)) := ⟨by
                  change π_C ≫ (i_C ≫ (S ↘ Spec (.of κ))) = i'_C ≫ (E_S ↘ Spec (.of κ))
                  rw [← Category.assoc, ← H_C.w, Category.assoc, comp_over π_S (Spec (.of κ))]⟩
                have _ : Flat π_C := MorphismProperty.of_isPullback H_C ‹Flat π_S›
                have _ : PureRelativeDimension 1 π_C := PureRelativeDimension.of_isPullback H_C
                have hC_surj := ih_Z Zw (lt_of_le_of_ne hZw_le hZw_eq) S_C (i_C ≫ i) hiC_range
                  E_C π_C (i'_C ≫ i') (H_C.paste_horiz H)
                have hw_in_iC : π_S w_pt ∈ Set.range i_C := by
                  rw [Scheme.IdealSheafData.range_subschemeι,
                    Scheme.IdealSheafData.coe_support_vanishingIdeal]
                  exact subset_closure (Set.mem_singleton _)
                have hw_in_i'C : w_pt ∈ Set.range i'_C := by
                  have hri' : Set.range i'_C = π_S ⁻¹' Set.range i_C := by
                    rw [isClosedImmersion_range_eq i'_C,
                      Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_C H_C,
                      Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
                      ← isClosedImmersion_range_eq i_C]
                  exact hri' ▸ hw_in_iC
                obtain ⟨w'_pt, hw'_eq⟩ := hw_in_i'C
                have hw'_mem : w'_pt ∈ pointsOfDimension E_C (m + (1 : ℕ)) := by
                  rwa [mem_pointsOfDimension_iff_of_isClosedImmersion_local i'_C, hw'_eq]
                obtain ⟨αC, hαC⟩ := hC_surj (cycleClass ⟨AlgebraicCycle.primeCycle w'_pt,
                  AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hw'_mem⟩)
                refine ⟨pushforwardLinear i_C m αC, ?_⟩
                rw [flatPullback_pushforwardLinear_of_isPullback κ 1 i_C π_S H_C.flip αC, hαC,
                  pushforwardLinear_apply, ChowGroup.pushforward_cycleClass]
                congr 1; apply Subtype.ext; rw [coe_cyclesPushforward]
                exact (AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion i'_C w'_pt).trans
                  (congrArg AlgebraicCycle.primeCycle hw'_eq)
          · obtain ⟨s₀⟩ := hneS
            obtain ⟨U, hs₀U, eU, heU⟩ := hbundle_S.exists_iso_affineSpace s₀
            let j : (U : Scheme.{u}) ⟶ S := U.ι
            let E_U : Scheme.{u} := (π_S ⁻¹ᵁ U : Scheme.{u})
            let π_U : E_U ⟶ (U : Scheme.{u}) := π_S ∣_ U; let j' : E_U ⟶ E_S := (π_S ⁻¹ᵁ U).ι
            have H_U : IsPullback j' π_U π_S j := (isPullback_morphismRestrict π_S U).flip
            intro c
            refine surj_of_open_compl κ (r' + 2) π_S j j' π_U H_U
              (hC_step j ⟨⟨s₀, hs₀U⟩, rfl⟩) ?_
            intro _ _ _ _ _ _ _ _ _ _ _
            let n₁ := ULift.{u} (Fin 1); let n₂ := ULift.{u} (Fin (r' + 1))
            let eqv : (n₁ ⊕ n₂) ≃ ULift.{u} (Fin (r' + 2)) :=
              Fintype.equivOfCardEq (by simp [n₁, n₂]; omega)
            let A₁ : Scheme.{u} := 𝔸(n₁; (U : Scheme.{u}))
            let A₂ : Scheme.{u} := 𝔸(n₂; A₁)
            let π₁ : A₁ ⟶ (U : Scheme.{u}) := A₁ ↘ (U : Scheme.{u}); let π₂ : A₂ ⟶ A₁ := A₂ ↘ A₁
            let eSum : A₂ ≅ 𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) :=
              (AffineSpace.sumIso n₁ n₂ (U : Scheme.{u})).trans
                (AffineSpace.reindexIso eqv (U : Scheme.{u}))
            have heSum : eSum.hom ≫ (𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) ↘
                (U : Scheme.{u})) = π₂ ≫ π₁ := by
              change ((AffineSpace.sumIso n₁ n₂ _).hom ≫ (AffineSpace.reindexIso eqv _).hom) ≫ _ =
                π₂ ≫ π₁
              rw [Category.assoc, AffineSpace.reindexIso_hom_over, AffineSpace.sumIso_hom]
              exact AffineSpace.sumIsoHom_over n₁ n₂ _
            have _ : AlgebraicGeometry.IsNoetherian (U : Scheme.{u}) :=
              isNoetherian_of_finiteType U.ι
            have _ : AlgebraicGeometry.IsNoetherian A₁ := AffineSpace.isNoetherian_of_finite n₁ _
            have _ : AlgebraicGeometry.IsNoetherian A₂ := AffineSpace.isNoetherian_of_finite n₂ _
            have _ : AlgebraicGeometry.IsNoetherian 𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) :=
              AffineSpace.isNoetherian_of_finite _ _
            have _ : LocallyOfFiniteType (A₁ ↘ Spec (.of κ)) := by
              have := IsZariskiAffineBundle.locallyOfFiniteType (r := 1) π₁
              rw [← comp_over π₁ (Spec (.of κ))]; exact MorphismProperty.comp_mem _ π₁ _ ‹_› ‹_›
            have _ : LocallyOfFiniteType (A₂ ↘ Spec (.of κ)) := by
              have := IsZariskiAffineBundle.locallyOfFiniteType (r := r' + 1) π₂
              rw [← comp_over π₂ (Spec (.of κ))]; exact MorphismProperty.comp_mem _ π₂ _ ‹_› ‹_›
            have _ : LocallyOfFiniteType
                (𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) ↘ Spec (.of κ)) := by
              let πA := 𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) ↘ (U : Scheme.{u})
              have := IsZariskiAffineBundle.locallyOfFiniteType (r := r' + 2) πA
              rw [← comp_over πA (Spec (.of κ))]; exact MorphismProperty.comp_mem _ πA _ ‹_› ‹_›
            have _ : Flat π₁ := AffineSpace.flat_over n₁ _
            have _ : Flat π₂ := AffineSpace.flat_over n₂ _
            have _ : PureRelativeDimension 1 π₁ := pureRelativeDimension_affineSpace_fin 1 _
            have _ : PureRelativeDimension (r' + 1) π₂ :=
              pureRelativeDimension_affineSpace_fin (r' + 1) _
            have _ := pureRelativeDimension_affineSpace_fin (r' + 2) (U : Scheme.{u})
            have _ : IsZariskiAffineBundle 1 π₁ := isZariskiAffineBundle_affineSpace 1 _
            have _ : IsZariskiAffineBundle (r' + 1) π₂ :=
              isZariskiAffineBundle_affineSpace (r' + 1) _
            have _ : Flat (π₂ ≫ π₁) := MorphismProperty.comp_mem _ π₂ π₁ ‹_› ‹_›
            have _ : PureRelativeDimension (r' + 2) (π₂ ≫ π₁) := by
              rw [← heSum]
              exact MorphismProperty.RespectsIso.precomp (@PureRelativeDimension.{u} (r' + 2))
                eSum.hom _ inferInstance
            have hcomp_surj :
                Function.Surjective (flatPullback κ (r' + 2) (π₂ ≫ π₁) (m := m)) := fun d ↦ by
              obtain ⟨β, hβ⟩ := ih_r (r' + 1) (by omega) π₂ (m + (1 : ℕ)) ((chowGroupCongr
                (by omega : (m + (1 : ℕ)) + ↑(r' + 1) = m + ↑((r' + 1) + 1))).symm d)
              obtain ⟨α, hα⟩ := ih_r 1 (by omega) π₁ m β; refine ⟨α, ?_⟩
              have hc := LinearMap.congr_fun (flatPullback_comp κ (r' + 1) 1 π₂ π₁ (m := m)) α
              change flatPullback κ ((r' + 1) + 1) (π₂ ≫ π₁) α = d
              rw [hc, LinearMap.comp_apply, LinearMap.comp_apply, hα, hβ, LinearEquiv.coe_coe,
                chowGroupCongr_symm]
              change ((chowGroupCongr _).trans (chowGroupCongr _)) d = d
              rw [chowGroupCongr_trans, chowGroupCongr_rfl, LinearEquiv.refl_apply]
            have hA_surj : Function.Surjective (flatPullback κ (r' + 2)
                (𝔸(ULift.{u} (Fin (r' + 2)); (U : Scheme.{u})) ↘ (U : Scheme.{u})) (m := m)) :=
              flatPullback_surjective_of_iso eSum (π₂ ≫ π₁) _ heSum (r' + 2) hcomp_surj
            exact flatPullback_surjective_of_iso eU.symm _ π_U
              (by rw [Iso.symm_hom, Iso.inv_comp_eq, heU]) (r' + 2) hA_surj _
    let i_red := X.nilradical.subschemeι; let E_red := pullback π i_red
    let π_red := pullback.snd π i_red; let i'_red := pullback.fst π i_red
    have H_red : IsPullback i'_red π_red π i_red := IsPullback.of_hasPullback π i_red
    let _ : Scheme.Over X.nilradical.subscheme (Spec (.of κ)) := ⟨i_red ≫ (X ↘ Spec (.of κ))⟩
    let _ : Scheme.Over E_red (Spec (.of κ)) := ⟨i'_red ≫ (E ↘ Spec (.of κ))⟩
    have _ : Scheme.Hom.IsOver i_red (Spec (.of κ)) := ⟨rfl⟩
    have _ : Scheme.Hom.IsOver i'_red (Spec (.of κ)) := ⟨rfl⟩
    have _ : IsClosedImmersion i'_red := MorphismProperty.of_isPullback H_red.flip inferInstance
    have _ : Surjective i'_red := MorphismProperty.of_isPullback H_red.flip inferInstance
    have _ : IsLocallyNoetherian X.nilradical.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian i_red
    have _ : IsLocallyNoetherian E_red := LocallyOfFiniteType.isLocallyNoetherian i'_red
    have _ : LocallyOfFiniteType (X.nilradical.subscheme ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ i_red (X ↘ Spec (.of κ)) inferInstance inferInstance
    have _ : LocallyOfFiniteType (E_red ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ i'_red (E ↘ Spec (.of κ)) inferInstance inferInstance
    have _ : Scheme.Hom.IsOver π_red (Spec (.of κ)) := ⟨by
      change π_red ≫ (i_red ≫ (X ↘ Spec (.of κ))) = i'_red ≫ (E ↘ Spec (.of κ))
      rw [← Category.assoc, ← H_red.w, Category.assoc, comp_over π (Spec (.of κ))]⟩
    have _ : Flat π_red := MorphismProperty.of_isPullback H_red ‹Flat π›
    have _ : PureRelativeDimension r π_red := PureRelativeDimension.of_isPullback H_red
    have _ := isReduced_nilradical_subscheme X
    have hred_surj := hclosed ⊤ X.nilradical.subscheme i_red
      (Set.range_eq_univ.mpr i_red.surjective) E_red π_red i'_red H_red
    intro c; obtain ⟨γ, rfl⟩ := cycleClass_surjective c
    obtain ⟨γ', hγ'⟩ := (mem_range_cyclesPushforward_iff (i := i'_red) (α := γ)).mpr
      (by rw [Set.range_eq_univ.mpr i'_red.surjective]; exact Set.subset_univ _)
    obtain ⟨α, hα⟩ := hred_surj (cycleClass γ')
    refine ⟨pushforwardLinear i_red m α, ?_⟩
    rw [flatPullback_pushforwardLinear_of_isPullback κ r i_red π H_red.flip α, hα,
      pushforwardLinear_apply, ChowGroup.pushforward_cycleClass, hγ']
end Helpers

/-! ### 2. Fulton Proposition 1.9: surjectivity of flat pullback for Zariski affine bundles -/
section Surjectivity
/-- **Fulton, Proposition 1.9 (integral Chow groups):** for any Zariski-locally trivial affine
`r`-bundle `π : E ⟶ X` over a Noetherian scheme `X` locally of finite type over `Spec κ`, flat
pullback `π^* : CH_m(X) → CH_{m + r}(E)` is surjective for every `m : ℤ`. -/
theorem flatPullback_surjective_of_isZariskiAffineBundle (κ : Type u) [Field κ] (r : ℕ)
    {E X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian E]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over E (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (E ↘ Spec (.of κ))]
    (π : E ⟶ X) [Scheme.Hom.IsOver π (Spec (.of κ))] [Flat π]
    [PureRelativeDimension r π] [IsZariskiAffineBundle r π] (m : ℤ) :
    Function.Surjective (flatPullback κ r π (m := m)) :=
  flatPullback_surjective_of_isZariskiAffineBundle_aux κ r π m

/-- **Fulton, Proposition 1.9 (rational Chow groups):** for any Zariski-locally trivial affine
`r`-bundle `π : E ⟶ X` over a Noetherian scheme `X` locally of finite type over `Spec κ`,
rational flat pullback `π^*_ℚ : CH_m(X)_ℚ → CH_{m + r}(E)_ℚ` is surjective for every `m : ℤ`. -/
theorem rationalFlatPullback_surjective_of_isZariskiAffineBundle (κ : Type u) [Field κ] (r : ℕ)
    {E X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian E]
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over E (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (E ↘ Spec (.of κ))]
    (π : E ⟶ X) [Scheme.Hom.IsOver π (Spec (.of κ))] [Flat π]
    [PureRelativeDimension r π] [IsZariskiAffineBundle r π] (m : ℤ) :
    Function.Surjective (rationalFlatPullback κ r π (m := m)) := by
  rw [rationalFlatPullback_def]
  exact LinearMap.baseChange_surjective ℚ (flatPullback_surjective_of_isZariskiAffineBundle κ r π m)

/-- **Surjectivity for geometric vector bundles (`CH_*`):** for any rank-`r` finite locally free
sheaf `E` on a Noetherian `κ`-scheme `X` locally of finite type, flat pullback along
`π : 𝕍(E) ⟶ X` is surjective on `CH_m(X) → CH_{m + r}(𝕍(E))`. -/
theorem flatPullback_surjective_totalSpaceScheme (κ : Type u) [Field κ] (r : ℕ)
    {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (m : ℤ) :
    let V : Scheme.{u} := ((totalSpaceScheme X).obj E.obj).left
    let π : V ⟶ X := ((totalSpaceScheme X).obj E.obj).hom
    let _ : Scheme.Over V (Spec (.of κ)) := ⟨π ≫ (X ↘ Spec (.of κ))⟩
    have : Scheme.Hom.IsOver π (Spec (.of κ)) := ⟨rfl⟩
    have : IsZariskiAffineBundle r π := isZariskiAffineBundle_totalSpaceScheme r X E
    have : PureRelativeDimension r π := IsZariskiAffineBundle.pureRelativeDimension (r := r) π
    have : LocallyOfFiniteType π := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π
    have : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ π (X ↘ Spec (.of κ)) inferInstance inferInstance
    have : AlgebraicGeometry.IsNoetherian V := IsZariskiAffineBundle.isNoetherian (r := r) π
    Function.Surjective (flatPullback κ r π (m := m)) := by
  intro V π _ _ _ _ _ _ _
  exact flatPullback_surjective_of_isZariskiAffineBundle κ r π m

/-- **Surjectivity for geometric vector bundles (`CH_*(-)_ℚ`):** for any rank-`r` finite locally
free sheaf `E` on a Noetherian `κ`-scheme `X` locally of finite type, rational flat pullback along
`π : 𝕍(E) ⟶ X` is surjective on `CH_m(X)_ℚ → CH_{m + r}(𝕍(E))_ℚ`. -/
theorem rationalFlatPullback_surjective_totalSpaceScheme (κ : Type u) [Field κ] (r : ℕ)
    {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (m : ℤ) :
    let V : Scheme.{u} := ((totalSpaceScheme X).obj E.obj).left
    let π : V ⟶ X := ((totalSpaceScheme X).obj E.obj).hom
    let _ : Scheme.Over V (Spec (.of κ)) := ⟨π ≫ (X ↘ Spec (.of κ))⟩
    have : Scheme.Hom.IsOver π (Spec (.of κ)) := ⟨rfl⟩
    have : IsZariskiAffineBundle r π := isZariskiAffineBundle_totalSpaceScheme r X E
    have : PureRelativeDimension r π := IsZariskiAffineBundle.pureRelativeDimension (r := r) π
    have : LocallyOfFiniteType π := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π
    have : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ π (X ↘ Spec (.of κ)) inferInstance inferInstance
    have : AlgebraicGeometry.IsNoetherian V := IsZariskiAffineBundle.isNoetherian (r := r) π
    Function.Surjective (rationalFlatPullback κ r π (m := m)) := by
  intro V π _ _ _ _ _ _ _
  rw [rationalFlatPullback_def]
  exact LinearMap.baseChange_surjective ℚ
    (flatPullback_surjective_totalSpaceScheme κ r E m)

/-- **Surjectivity for relative affine spaces (`CH_*`):** for any finite index type `n` with
`Nat.card n = r` and any Noetherian `κ`-scheme `X` locally of finite type, flat pullback along
`𝔸(n; X) ↘ X` is surjective on `CH_m(X) → CH_{m + r}(𝔸(n; X))`. -/
theorem flatPullback_surjective_affineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    let π := 𝔸(n; X) ↘ X
    have : AlgebraicGeometry.IsNoetherian 𝔸(n; X) := AffineSpace.isNoetherian_of_finite n X
    have : Flat π := AffineSpace.flat_over n X
    have : PureRelativeDimension r π := pureRelativeDimension_affineSpace n hn X
    have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) := by
      have : Smooth (𝔸(n; X) ↘ X) :=
        have := AffineSpace.smoothOfRelativeDimension_of_card_eq X hn
        SmoothOfRelativeDimension.smooth r (𝔸(n; X) ↘ X)
      have : LocallyOfFiniteType π := inferInstance
      rw [← comp_over π (Spec (.of κ))]
      exact MorphismProperty.comp_mem _ π (X ↘ Spec (.of κ)) inferInstance inferInstance
    Function.Surjective (flatPullback κ r π (m := m)) := by
  intro π _ _ _ _
  let _ : Fintype n := Fintype.ofFinite n
  have hcard : Fintype.card n = Fintype.card (ULift.{u} (Fin r)) := by
    simpa [Nat.card_eq_fintype_card] using hn
  let eqv : n ≃ ULift.{u} (Fin r) := Fintype.equivOfCardEq hcard
  let e : 𝔸(n; X) ≅ 𝔸(ULift.{u} (Fin r); X) := AffineSpace.reindexIso eqv X
  let π' := 𝔸(ULift.{u} (Fin r); X) ↘ X
  have he : e.hom ≫ π' = π := AffineSpace.reindexIso_hom_over eqv X
  have : AlgebraicGeometry.IsNoetherian 𝔸(ULift.{u} (Fin r); X) :=
    AffineSpace.isNoetherian_of_finite _ X
  have : Flat π' := AffineSpace.flat_over _ X
  have : PureRelativeDimension r π' := pureRelativeDimension_affineSpace_fin r X
  have : LocallyOfFiniteType (𝔸(ULift.{u} (Fin r); X) ↘ Spec (.of κ)) := by
    have : LocallyOfFiniteType π' := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π'
    rw [← comp_over π' (Spec (.of κ))]
    exact MorphismProperty.comp_mem _ π' (X ↘ Spec (.of κ)) inferInstance inferInstance
  exact flatPullback_surjective_of_iso e.symm π' π (by rw [Iso.symm_hom, Iso.inv_comp_eq, he]) r
    (flatPullback_surjective_of_isZariskiAffineBundle κ r π' m)

/-- **Surjectivity for relative affine spaces (`CH_*(-)_ℚ`):** for any finite index type `n` with
`Nat.card n = r` and any Noetherian `κ`-scheme `X` locally of finite type, rational flat pullback
along `𝔸(n; X) ↘ X` is surjective on `CH_m(X)_ℚ → CH_{m + r}(𝔸(n; X))_ℚ`. -/
theorem rationalFlatPullback_surjective_affineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n]
    {r : ℕ} (hn : Nat.card n = r) {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] (m : ℤ) :
    let π := 𝔸(n; X) ↘ X
    have : AlgebraicGeometry.IsNoetherian 𝔸(n; X) := AffineSpace.isNoetherian_of_finite n X
    have : Flat π := AffineSpace.flat_over n X
    have : PureRelativeDimension r π := pureRelativeDimension_affineSpace n hn X
    have : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) := by
      have : Smooth (𝔸(n; X) ↘ X) :=
        have := AffineSpace.smoothOfRelativeDimension_of_card_eq X hn
        SmoothOfRelativeDimension.smooth r (𝔸(n; X) ↘ X)
      have : LocallyOfFiniteType π := inferInstance
      rw [← comp_over π (Spec (.of κ))]
      exact MorphismProperty.comp_mem _ π (X ↘ Spec (.of κ)) inferInstance inferInstance
    Function.Surjective (rationalFlatPullback κ r π (m := m)) := by
  intro π _ _ _ _
  rw [rationalFlatPullback_def]
  exact LinearMap.baseChange_surjective ℚ
    (flatPullback_surjective_affineSpace κ n hn m)

end Surjectivity

/-! ### 3. Non-degenerate witnesses on `𝔸^r_κ` and `𝕍(𝒪_{ℙ¹_κ}(1))` -/

section Witnesses

/-- **Relative affine `r`-space witness over `Spec κ`:**
for every field `κ` and rank `r : ℕ`, the projection `π : 𝔸(ULift.{u} (Fin r); Spec κ) ↘ Spec κ`
is a Zariski affine `r`-bundle whose integral and rational flat pullbacks are surjective in all
dimensions, and at `m = 0` sends `[Spec κ]` to `[𝔸^r_κ] ≠ 0`, with `chowGroupTopEquivInt` equal
to `1`. -/
theorem flatPullback_affineSpace_spec_witness (κ : Type u) [Field κ] (r : ℕ) :
    let A := 𝔸(ULift.{u} (Fin r); Spec (.of κ))
    let π : A ⟶ Spec (.of κ) := A ↘ Spec (.of κ)
    have : Scheme.Hom.IsOver π (Spec (.of κ)) := ⟨by simp [π, specOverSpec_self_eq_id]⟩
    have : AlgebraicGeometry.IsNoetherian A := AffineSpace.isNoetherian_of_finite _ _
    have : Flat π := AffineSpace.flat_over _ _
    have : PureRelativeDimension r π := pureRelativeDimension_affineSpace_fin r _
    have : LocallyOfFiniteType (A ↘ Spec (.of κ)) :=
      IsZariskiAffineBundle.locallyOfFiniteType (r := r) π
    let hA_dim : ∀ x : A, Order.coheight x = 0 → x ∈ pointsOfDimension A (0 + (r : ℕ)) :=
      fun x hx ↦ by
        rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx),
          zero_add]
        exact (mem_pointsOfDimension_iff_eq_genericPoint κ
          (AffineSpace.topologicalKrullDim_fin κ r)).mpr rfl
    IsZariskiAffineBundle r π ∧
      (∀ m : ℤ, Function.Surjective (flatPullback κ r π (m := m)) ∧
        Function.Surjective (rationalFlatPullback κ r π (m := m))) ∧
      flatPullback κ r π (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique) =
        fundamentalClass A hA_dim ∧
      chowGroupTopEquivInt κ (AffineSpace.topologicalKrullDim_fin κ r)
          (chowGroupCongr (by omega : 0 + (r : ℕ) = (r : ℤ))
            (flatPullback κ r π
              (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique))) = 1 ∧
      flatPullback κ r π
          (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique) ≠ 0 := by
  intro A π _ _ _ _ _ hA_dim
  have hfund : flatPullback κ r π
      (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique) =
      fundamentalClass A hA_dim :=
    flatPullback_fundamentalClass_of_isIntegral κ r π mem_pointsOfDimension_zero_of_unique hA_dim
  have htop : chowGroupTopEquivInt κ (AffineSpace.topologicalKrullDim_fin κ r)
      (chowGroupCongr (by omega : 0 + (r : ℕ) = (r : ℤ))
        (flatPullback κ r π
          (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique))) = 1 := by
    rw [hfund, fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupCongr_cycleClass,
      chowGroupTopEquivInt_cycleClass, coe_cyclesOfDimensionCongr]
    exact AlgebraicCycle.primeCycle_apply_self (genericPoint A)
  refine ⟨isZariskiAffineBundle_affineSpace r _, fun m ↦
    ⟨flatPullback_surjective_of_isZariskiAffineBundle κ r π m,
      rationalFlatPullback_surjective_of_isZariskiAffineBundle κ r π m⟩,
    hfund, htop, fun h0 ↦ ?_⟩
  rw [h0, map_zero, map_zero] at htop
  exact zero_ne_one htop

/-- **Non-trivial rank-`1` geometric vector bundle witness on `ℙ¹_κ`:**
for the twisting line bundle `𝒪_{ℙ¹_κ}(1)` (`LineBundleClass ≠ 1`), its total space projection
`π : 𝕍(𝒪_{ℙ¹_κ}(1)) ⟶ ℙ¹_κ` is a Zariski affine `1`-bundle whose integral and rational flat
pullbacks are surjective in all dimensions, and `π^* [ℙ¹_κ] ≠ 0` in `CH_2(𝕍(𝒪_{ℙ¹_κ}(1)))`. -/
theorem flatPullback_totalSpace_projectiveLine_witness (κ : Type u) [Field κ] :
    let X := projectiveLine κ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)
    let hinv : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
        (Proj.twistingSheaf 𝒜 1) :=
      twistingSheaf_isInvertible_of_iSup_eq_top (projectiveLine.coord κ)
        (projectiveLine.coord_mem κ) (projectiveLine.iSup_basicOpen_coord_eq_top κ) 1
    let O1 : InvertibleSheaf X := ⟨Proj.twistingSheaf 𝒜 1, hinv⟩
    let E : FiniteLocallyFreeSheaf.FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj O1
    let V := ((totalSpaceScheme X).obj E.obj).left
    let π : V ⟶ X := ((totalSpaceScheme X).obj E.obj).hom
    let _ : Scheme.Over V (Spec (.of κ)) := ⟨π ≫ (X ↘ Spec (.of κ))⟩
    have : Scheme.Hom.IsOver π (Spec (.of κ)) := ⟨rfl⟩
    have : IsZariskiAffineBundle 1 π := isZariskiAffineBundle_totalSpaceScheme 1 X E
    have : PureRelativeDimension 1 π := IsZariskiAffineBundle.pureRelativeDimension (r := 1) π
    have : LocallyOfFiniteType π := IsZariskiAffineBundle.locallyOfFiniteType (r := 1) π
    have : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
      MorphismProperty.comp_mem _ π (X ↘ Spec (.of κ)) inferInstance inferInstance
    have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of κ))
    have : AlgebraicGeometry.IsNoetherian V := IsZariskiAffineBundle.isNoetherian (r := 1) π
    have hdim1 : topologicalKrullDim X = (1 : ℕ) := by
      simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := X)
    let hX_dim : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X (1 : ℕ) :=
      fun x hx ↦ by
        rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx)]
        exact (mem_pointsOfDimension_iff_eq_genericPoint κ hdim1).mpr rfl
    LineBundleClass.mk O1 ≠ 1 ∧
      IsZariskiAffineBundle 1 π ∧
      (∀ m : ℤ, Function.Surjective (flatPullback κ 1 π (m := m)) ∧
        Function.Surjective (rationalFlatPullback κ 1 π (m := m))) ∧
      flatPullback κ 1 π (fundamentalClass X hX_dim) ≠ 0 := by
  intro X 𝒜 hinv O1 E V π _ _ _ _ _ _ _ _ hdim1 hX_dim
  have hwit := projectiveLine_chernOneCap_witness κ
  have hO1_eq : LineBundleClass.mk O1 =
      IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1 := by
    rw [IntersectionTheory.ProjectiveLine.twistingLineBundleClass_def]
  have hO1_ne_one : LineBundleClass.mk O1 ≠ 1 := fun h1 ↦ by
    have h_eq : IntersectionTheory.ProjectiveLine.twistingLineBundleClass κ 1 = 1 := hO1_eq ▸ h1
    apply hwit.2.2.1
    rw [LineBundleClass.chernOneCap_cycleClass, h_eq, LineBundleClass.intersectCycle_one]
  refine ⟨hO1_ne_one, ‹IsZariskiAffineBundle 1 π›, fun m ↦
    ⟨flatPullback_surjective_totalSpaceScheme κ 1 E m,
      rationalFlatPullback_surjective_totalSpaceScheme κ 1 E m⟩, fun h0 ↦ ?_⟩
  obtain ⟨U, hgenU, eU, _⟩ := (‹IsZariskiAffineBundle 1 π›).exists_iso_affineSpace (genericPoint X)
  let E_U : Scheme.{u} := (π ⁻¹ᵁ U : Scheme.{u}); let π_U : E_U ⟶ (U : Scheme.{u}) := π ∣_ U
  let j : (U : Scheme.{u}) ⟶ X := U.ι; let j' : E_U ⟶ V := (π ⁻¹ᵁ U).ι
  have H_U : IsPullback j' π_U π j := (isPullback_morphismRestrict π U).flip
  let _ : Scheme.Over (U : Scheme.{u}) (Spec (.of κ)) := ⟨j ≫ (X ↘ Spec (.of κ))⟩
  let _ : Scheme.Over E_U (Spec (.of κ)) := ⟨j' ≫ (V ↘ Spec (.of κ))⟩
  have _ : Scheme.Hom.IsOver j (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver j' (Spec (.of κ)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver π_U (Spec (.of κ)) := ⟨by
    change π_U ≫ (j ≫ (X ↘ Spec (.of κ))) = j' ≫ (V ↘ Spec (.of κ))
    rw [← Category.assoc, ← H_U.w, Category.assoc, comp_over π (Spec (.of κ))]⟩
  have _ : LocallyOfFiniteType ((U : Scheme.{u}) ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ j (X ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : LocallyOfFiniteType (E_U ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ j' (V ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : IsLocallyNoetherian E_U := LocallyOfFiniteType.isLocallyNoetherian (E_U ↘ Spec (.of κ))
  have _ : AlgebraicGeometry.IsNoetherian (U : Scheme.{u}) := isNoetherian_of_finiteType j
  have _ : AlgebraicGeometry.IsNoetherian E_U := isNoetherian_of_finiteType j'
  have _ : Flat π_U := MorphismProperty.of_isPullback H_U (IsZariskiAffineBundle.flat (r := 1) π)
  have _ : PureRelativeDimension 1 π_U := PureRelativeDimension.of_isPullback H_U
  have _ : Nonempty (U : Scheme.{u}) := ⟨⟨genericPoint X, hgenU⟩⟩
  have _ : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion j
  have _ : Nonempty E_U :=
    ⟨eU.inv (AffineSpace.zeroSection _ (U : Scheme.{u}) ⟨genericPoint X, hgenU⟩)⟩
  have _ : IsIntegral E_U := isIntegral_of_isOpenImmersion eU.hom
  have hgen_j : j (genericPoint (U : Scheme.{u})) = genericPoint X :=
    TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (by
      rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion j, Order.coheight_eq_zero]
      exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)
  have hU_dim1 : topologicalKrullDim (U : Scheme.{u}) = (1 : ℕ) := by
    have hmem : genericPoint (U : Scheme.{u}) ∈ pointsOfDimension (U : Scheme.{u}) (1 : ℕ) := by
      rw [mem_pointsOfDimension_iff_of_isOpenImmersion κ j, hgen_j]
      exact hX_dim (genericPoint X)
        (Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)
    obtain ⟨n, hn, hn_eq⟩ := mem_pointsOfDimension.mp hmem
    have hc := coheight_add_height_eq_topologicalKrullDim κ (genericPoint (U : Scheme.{u}))
    rw [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
      WithBot.coe_zero, zero_add, hn, show n = 1 from Int.ofNat.inj hn_eq] at hc
    exact hc.symm
  have hEU_dim2 : topologicalKrullDim E_U = (2 : ℕ) := by
    have hAU_dim : topologicalKrullDim 𝔸(ULift.{u} (Fin 1); (U : Scheme.{u})) = (2 : ℕ) := by
      rw [AffineSpace.topologicalKrullDim_eq, hU_dim1,
        (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 1)]; rfl
    exact (le_antisymm eU.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
      eU.inv.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hAU_dim
  have hU_dim' : ∀ y : (U : Scheme.{u}), Order.coheight y = 0 →
      y ∈ pointsOfDimension (U : Scheme.{u}) (1 : ℕ) := fun y hy ↦ by
    rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hy)]
    exact (mem_pointsOfDimension_iff_eq_genericPoint κ hU_dim1).mpr rfl
  have hEU_dim' : ∀ w : E_U, Order.coheight w = 0 →
      w ∈ pointsOfDimension E_U ((1 : ℕ) + (1 : ℕ)) := fun w hw ↦ by
    rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hw)]
    exact (mem_pointsOfDimension_iff_eq_genericPoint κ hEU_dim2).mpr rfl
  have hpull_j : openPullbackLinear κ j (1 : ℕ) (fundamentalClass X hX_dim) =
      fundamentalClass (U : Scheme.{u}) hU_dim' := by
    classical
    rw [openPullbackLinear_apply, fundamentalClass_eq_primeCycle_of_isIntegral,
      fundamentalClass_eq_primeCycle_of_isIntegral, ChowGroup.openPullback_cycleClass]
    congr 1; apply Subtype.ext; ext u
    rw [cyclesOpenPullback_apply, AlgebraicCycle.primeCycle_apply, AlgebraicCycle.primeCycle_apply]
    simp [← hgen_j, j.isOpenEmbedding.injective.eq_iff]
  have hzero := congrArg (openPullbackLinear κ j' ((1 : ℕ) + (1 : ℕ))) h0
  rw [map_zero, openPullbackLinear_flatPullback_of_isPullback κ 1 π j H_U, hpull_j,
    flatPullback_fundamentalClass_of_isIntegral κ 1 π_U hU_dim' hEU_dim'] at hzero
  have htop := chowGroupTopEquivInt_fundamentalClass_of_isIntegral κ hEU_dim2 fun w hw ↦ by
    simpa [Nat.cast_add] using hEU_dim' w hw
  have hzero' : fundamentalClass E_U (fun w hw ↦ by
      simpa [Nat.cast_add] using hEU_dim' w hw) = 0 := by
    convert hzero using 2
  rw [hzero', map_zero] at htop
  exact zero_ne_one htop

end Witnesses

end AlgebraicGeometry.Chow

end
