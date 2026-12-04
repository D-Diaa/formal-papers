module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupCollapse
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiniteProjective

import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Blowup Tower Projectivity and Stalk Base Change Charts

This module establishes two global tools for working with blowups on arbitrary Noetherian schemes:

1. **Global projectivity of blowup towers** (`IsBlowupTower.isProjective_of_isNoetherian`):
   combining blowup collapse (`exists_blowup_collapse`) with finite-projectivity
   (`isProjective_blowupToBase_comp_of_isFinite`), every blowup tower over a Noetherian scheme
   is projective without requiring an ambient projective base.
2. **Flat stalk base change and blowup stalk charts** (`blowupStalkChart`):
   `Y.fromSpecStalk y : Spec (𝒪_{Y, y}) ⟶ Y` is flat, and the base change of `I.blowup ⟶ Y` to
   `Spec (𝒪_{Y, y})` identifies with `Proj (grade (I.stalkIdeal y))` via an injective morphism
   inducing stalk isomorphisms everywhere and covering the entire fiber over `y`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

/-! ### 1. Global Projectivity of Blowup Towers over Noetherian Schemes -/

section BlowupTowerNoetherianProjective

private lemma isNoetherian_blowup {X : Scheme.{u}} [IsNoetherian X] (C : X.IdealSheafData) :
    IsNoetherian C.blowup := by
  have : IsLocallyNoetherian C.blowup := LocallyOfFiniteType.isLocallyNoetherian C.blowupToBase
  have : CompactSpace C.blowup := QuasiCompact.compactSpace_of_compactSpace C.blowupToBase
  exact {}

/-- Every `n`-step blowup tower `f : Y ⟶ X` over a Noetherian scheme `X` collapses to a single
blowup `K.blowup ≅ Y` over `X`. -/
theorem IsBlowupTower.exists_single_blowup_iso {X : Scheme.{u}} [hX : IsNoetherian X]
    {n : ℕ} {Y : Scheme.{u}} {f : Y ⟶ X} (hf : IsBlowupTower n f) :
    ∃ (K : X.IdealSheafData) (e : Y ≅ K.blowup), e.hom ≫ K.blowupToBase = f := by
  revert hX
  induction hf with
  | @zero Y' X' f _ =>
    intro _
    refine ⟨⊤, asIso f ≪≫ (asIso (⊤ : X'.IdealSheafData).blowupToBase).symm, ?_⟩
    simp
  | @succ k Y' X' C g _ hg ih =>
    intro _
    have : IsNoetherian C.blowup := isNoetherian_blowup C
    obtain ⟨J, e₁, he₁⟩ := ih
    obtain ⟨K, e₂, he₂, -⟩ := exists_blowup_collapse C J
    refine ⟨K, e₁ ≪≫ e₂, ?_⟩
    rw [Iso.trans_hom, Category.assoc, he₂, ← Category.assoc, he₁]

/-- **Global projectivity of blowup towers**: any `n`-step blowup tower `f : Y ⟶ X` over a
Noetherian scheme `X` is a projective morphism. -/
theorem IsBlowupTower.isProjective_of_isNoetherian {X : Scheme.{u}} [IsNoetherian X]
    {n : ℕ} {Y : Scheme.{u}} {f : Y ⟶ X} (hf : IsBlowupTower n f) :
    IsProjective f := by
  obtain ⟨K, e, he⟩ := hf.exists_single_blowup_iso
  have hK : IsProjective K.blowupToBase := by
    simpa [Category.comp_id] using isProjective_blowupToBase_comp_of_isFinite (𝟙 X) K
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProjective e.hom K.blowupToBase).mpr hK

end BlowupTowerNoetherianProjective

/-! ### 2. Flat Base Change of Morphisms and Blowups to `Spec (𝒪_{Y, y})` -/

section StalkBaseChange

/-- The canonical morphism `Y.fromSpecStalk y : Spec (𝒪_{Y, y}) ⟶ Y` is flat. -/
theorem flat_fromSpecStalk (Y : Scheme.{u}) (y : Y) : Flat (Y.fromSpecStalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have heq : Y.fromSpecStalk y = Spec.map (Y.presheaf.germ U y hyU) ≫ hU.fromSpec :=
    (hU.fromSpecStalk_eq_fromSpecStalk hyU).symm
  rw [heq]
  have hflat : Flat (Spec.map (Y.presheaf.germ U y hyU)) := by
    rw [Flat.SpecMap_iff]
    let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hyU).hom.toAlgebra
    have : IsLocalization (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (Y.presheaf.stalk y) :=
      hU.isLocalization_stalk ⟨y, hyU⟩
    change RingHom.Flat (algebraMap Γ(Y, U) (Y.presheaf.stalk y))
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl
  exact MorphismProperty.comp_mem @Flat _ _ hflat inferInstance

/-- Explicit composition of `IsIso` without relying on local instance caching. -/
theorem isIso_comp_of {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by
  obtain ⟨⟨f', hf₁, hf₂⟩⟩ := hf
  obtain ⟨⟨g', hg₁, hg₂⟩⟩ := hg
  refine ⟨⟨g' ≫ f', ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc g, hg₁, Category.id_comp, hf₁]
  · rw [Category.assoc, ← Category.assoc f', hf₂, Category.id_comp, hg₂]

/-- Explicit right-cancellation of `IsIso` without relying on local instance caching. -/
theorem isIso_of_comp_right {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsIso g) (hfg : IsIso (f ≫ g)) : IsIso f := by
  obtain ⟨⟨g', hg₁, hg₂⟩⟩ := hg
  obtain ⟨⟨h, hh₁, hh₂⟩⟩ := hfg
  refine ⟨⟨g ≫ h, ?_, ?_⟩⟩
  · rw [← Category.assoc]; exact hh₁
  · calc (g ≫ h) ≫ f = (g ≫ h) ≫ f ≫ 𝟙 Y := by rw [Category.comp_id]
      _ = (g ≫ h) ≫ f ≫ (g ≫ g') := by rw [hg₁]
      _ = g ≫ (h ≫ (f ≫ g)) ≫ g' := by simp only [Category.assoc]
      _ = g ≫ 𝟙 Z ≫ g' := by rw [hh₂]
      _ = 𝟙 Y := by rw [Category.id_comp, hg₁]

/-- If `f ∣_ U` is an isomorphism and `z ∈ f ⁻¹ᵁ U`, then `f.stalkMap z` is an isomorphism. -/
theorem isIso_stalkMap_of_isIso_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} [IsIso (f ∣_ U)] {z : X} (hz : z ∈ f ⁻¹ᵁ U) :
    IsIso (f.stalkMap z) := by
  let zU : (f ⁻¹ᵁ U).toScheme := ⟨z, hz⟩
  have hUι : IsIso (U.ι.stalkMap ((f ∣_ U) zU)) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 _
  have hpreι : IsIso ((f ⁻¹ᵁ U).ι.stalkMap zU) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := (f ⁻¹ᵁ U).ι)).mp inferInstance).2 _
  have h1 : IsIso (((f ∣_ U) ≫ U.ι).stalkMap zU) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of hUι inferInstance
  rw [morphismRestrict_ι, Scheme.Hom.stalkMap_comp] at h1
  exact isIso_of_comp_right hpreι h1

/-- Two ideal sheaves on an affine scheme agree if their ideals on `⊤` coincide. -/
theorem idealSheafData_eq_of_ideal_top {R : CommRingCat.{u}}
    {I J : (Spec R).IdealSheafData}
    (htop : I.ideal ⟨⊤, isAffineOpen_top _⟩ = J.ideal ⟨⊤, isAffineOpen_top _⟩) : I = J :=
  Scheme.IdealSheafData.ext <| funext fun V ↦ by
    have hle : V ≤ ⟨⊤, isAffineOpen_top _⟩ := show V.1 ≤ ⊤ from le_top
    have h1 := I.map_ideal (U := V) (V := ⟨⊤, isAffineOpen_top _⟩) hle
    have h2 := J.map_ideal (U := V) (V := ⟨⊤, isAffineOpen_top _⟩) hle
    rw [← h1, ← h2, htop]

/-- If `A` is a localization of `R` at `S` and `Q` is a prime of `A`, then `A_Q` is a localization
of `R` at `(Q ∩ R).primeCompl`. -/
private lemma isLocalization_atPrime_of_isLocalization {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A] (Q : Ideal A) [hQ : Q.IsPrime] :
    IsLocalization (Q.comap (algebraMap R A)).primeCompl (Localization.AtPrime Q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q)]
    exact IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q)
      ⟨algebraMap R A r, hr⟩
  · intro z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj Q.primeCompl z
    obtain ⟨⟨r₁, ⟨u₁, hu₁⟩⟩, ha⟩ := IsLocalization.surj S a
    obtain ⟨⟨r₂, ⟨u₂, hu₂⟩⟩, hs'⟩ := IsLocalization.surj S s
    have hu₁Q : u₁ ∈ (Q.comap (algebraMap R A)).primeCompl := fun hmem ↦
      hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem (IsLocalization.map_units A ⟨u₁, hu₁⟩))
    have hr₂Q : r₂ ∈ (Q.comap (algebraMap R A)).primeCompl := fun hmem ↦ by
      have hsu : s * algebraMap R A u₂ ∈ Q := hs'.symm ▸ hmem
      have hu₂_not : algebraMap R A u₂ ∉ Q := fun hu₂Q ↦
        hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hu₂Q (IsLocalization.map_units A ⟨u₂, hu₂⟩))
      exact hs ((hQ.mem_or_mem hsu).resolve_right hu₂_not)
    refine ⟨(r₁ * u₂, ⟨u₁ * r₂, (Q.comap (algebraMap R A)).primeCompl.mul_mem hu₁Q hr₂Q⟩), ?_⟩
    simp only [IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q), map_mul]
    have hzs' : z * algebraMap A (Localization.AtPrime Q) s =
        algebraMap A (Localization.AtPrime Q) a := hzs
    have ha' : algebraMap A (Localization.AtPrime Q) a *
        algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁) =
        algebraMap A (Localization.AtPrime Q) (algebraMap R A r₁) := by
      rw [← map_mul]; exact congrArg (algebraMap A (Localization.AtPrime Q)) ha
    have hs'' : algebraMap A (Localization.AtPrime Q) s *
        algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) =
        algebraMap A (Localization.AtPrime Q) (algebraMap R A r₂) := by
      rw [← map_mul]; exact congrArg (algebraMap A (Localization.AtPrime Q)) hs'
    have hu₂_u : IsUnit (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) :=
      (IsLocalization.map_units A ⟨u₂, hu₂⟩).map (algebraMap A (Localization.AtPrime Q))
    apply hu₂_u.mul_right_cancel
    calc z * (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A r₂)) *
            algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)
        = (z * algebraMap A (Localization.AtPrime Q) (algebraMap R A r₂)) *
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) := by ring
      _ = (z * (algebraMap A (Localization.AtPrime Q) s *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂))) *
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) := by rw [hs'']
      _ = ((z * algebraMap A (Localization.AtPrime Q) s) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁)) *
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) := by ring
      _ = (algebraMap A (Localization.AtPrime Q) a *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₁)) *
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) := by rw [hzs']
      _ = algebraMap A (Localization.AtPrime Q) (algebraMap R A r₁) *
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) *
              algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂)) := by rw [ha']
      _ = algebraMap A (Localization.AtPrime Q) (algebraMap R A r₁) *
            algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) *
            algebraMap A (Localization.AtPrime Q) (algebraMap R A u₂) := by ring
  · intro x y hxy
    simp only [IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q)] at hxy
    obtain ⟨⟨s, hs⟩, hseq⟩ :=
      (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hxy
    obtain ⟨⟨r, ⟨u, hu⟩⟩, hs'⟩ := IsLocalization.surj S s
    have hrQ : r ∈ (Q.comap (algebraMap R A)).primeCompl := fun hmem ↦ by
      have hsu : s * algebraMap R A u ∈ Q := hs'.symm ▸ hmem
      have hu_not : algebraMap R A u ∉ Q := fun huQ ↦
        hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q huQ (IsLocalization.map_units A ⟨u, hu⟩))
      exact hs ((hQ.mem_or_mem hsu).resolve_right hu_not)
    have hreq : algebraMap R A (r * x) = algebraMap R A (r * y) := by
      rw [map_mul, map_mul, ← hs']
      calc s * algebraMap R A u * algebraMap R A x =
            algebraMap R A u * (s * algebraMap R A x) := by ring
        _ = algebraMap R A u * (s * algebraMap R A y) := by rw [hseq]
        _ = s * algebraMap R A u * algebraMap R A y := by ring
    obtain ⟨⟨v, hv⟩, hveq⟩ := (IsLocalization.eq_iff_exists S A).mp hreq
    have hvQ : v ∈ (Q.comap (algebraMap R A)).primeCompl := fun hmem ↦
      hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem (IsLocalization.map_units A ⟨v, hv⟩))
    refine ⟨⟨v * r, (Q.comap (algebraMap R A)).primeCompl.mul_mem hvQ hrQ⟩, ?_⟩
    simpa [mul_assoc] using hveq

/-- Localization properties for `Spec (S⁻¹ R) ⟶ Spec R`: every stalk map is an isomorphism,
the underlying map is injective, and every prime disjoint from `S` lies in the image. -/
private lemma specMap_localization_properties {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A] :
    let φ : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
    (∀ q : Spec (.of A), IsIso (φ.stalkMap q)) ∧
    Function.Injective φ ∧
    ∀ p : Spec (.of R), Disjoint (S : Set R) (p.asIdeal : Set R) →
      ∃ q : Spec (.of A), φ q = p := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have : (φ q).asIdeal.IsPrime := (φ q).isPrime
    have : q.asIdeal.IsPrime := q.isPrime
    have : IsLocalization (φ q).asIdeal.primeCompl (Localization.AtPrime q.asIdeal) :=
      isLocalization_atPrime_of_isLocalization S q.asIdeal
    let eLoc : Localization.AtPrime (φ q).asIdeal ≃+* Localization.AtPrime q.asIdeal :=
      (IsLocalization.algEquiv (φ q).asIdeal.primeCompl
        (Localization.AtPrime (φ q).asIdeal) (Localization.AtPrime q.asIdeal)).toRingEquiv
    have hcomm : (Spec.stalkIso (.of R) (φ q)).inv ≫ φ.stalkMap q =
        eLoc.toCommRingCatIso.hom ≫ (Spec.stalkIso (.of A) q).inv := by
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (φ q).asIdeal.primeCompl
      ext r
      have hR := ConcreteCategory.congr_hom
        (Spec.algebraMap_stalkIso_inv (R := .of R) (φ q)) r
      have hA := ConcreteCategory.congr_hom
        (Spec.algebraMap_stalkIso_inv (R := .of A) q) (algebraMap R A r)
      have hgerm := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap φ ⊤ q (Opens.mem_top _)) ((Scheme.ΓSpecIso (.of R)).inv r)
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) r
      have h3 : eLoc (algebraMap R (Localization.AtPrime (φ q).asIdeal) r) =
          algebraMap A (Localization.AtPrime q.asIdeal) (algebraMap R A r) := by
        change (IsLocalization.algEquiv (φ q).asIdeal.primeCompl
          (Localization.AtPrime (φ q).asIdeal) (Localization.AtPrime q.asIdeal))
          (algebraMap R _ r) = _
        rw [AlgEquiv.commutes]
        exact IsScalarTower.algebraMap_apply R A (Localization.AtPrime q.asIdeal) r
      change (φ.stalkMap q) ((Spec.stalkIso (.of R) (φ q)).inv (algebraMap R _ r)) =
        (Spec.stalkIso (.of A) q).inv (eLoc (algebraMap R _ r))
      rw [h3]
      change (φ.stalkMap q) (((CommRingCat.ofHom (algebraMap R _) ≫
          (Spec.stalkIso (.of R) (φ q)).inv)) r) =
        ((CommRingCat.ofHom (algebraMap A _) ≫ (Spec.stalkIso (.of A) q).inv)) (algebraMap R A r)
      rw [hR, hA]
      change ((Spec (.of R)).presheaf.germ ⊤ (φ q) (Opens.mem_top _) ≫ φ.stalkMap q)
        ((Scheme.ΓSpecIso (.of R)).inv r) = _
      rw [hgerm]
      exact congrArg ((Spec (.of A)).presheaf.germ ⊤ q (Opens.mem_top _)) hnat.symm
    have hfact : φ.stalkMap q = (Spec.stalkIso (.of R) (φ q)).hom ≫
        eLoc.toCommRingCatIso.hom ≫ (Spec.stalkIso (.of A) q).inv := by
      rw [← hcomm, Iso.hom_inv_id_assoc]
    rw [hfact]
    exact isIso_comp_of inferInstance (isIso_comp_of inferInstance inferInstance)
  · exact PrimeSpectrum.localization_comap_injective A S
  · intro p hdisj
    refine ⟨⟨p.asIdeal.map (algebraMap R A),
      IsLocalization.isPrime_of_isPrime_disjoint S A p.asIdeal p.isPrime hdisj⟩, ?_⟩
    exact PrimeSpectrum.ext
      (IsLocalization.under_map_of_isPrime_disjoint S A p.isPrime hdisj)

/-- Postcomposing both target legs of a pullback square with a monomorphism preserves pullbacks. -/
private lemma isPullback_comp_mono {C : Type*} [Category C] {P X Y Z W : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    (m : Z ⟶ W) [Mono m] : IsPullback fst snd (f ≫ m) (g ≫ m) :=
  IsPullback.of_isLimit <|
    PullbackCone.IsLimit.mk (by rw [reassoc_of% h.w])
      (fun s ↦ h.lift s.fst s.snd
        (by rw [← cancel_mono m, Category.assoc, Category.assoc]; exact s.condition))
      (fun s ↦ h.lift_fst _ _ _)
      (fun s ↦ h.lift_snd _ _ _)
      (fun s t hfst hsnd ↦ h.hom_ext (hfst.trans (h.lift_fst _ _ _).symm)
        (hsnd.trans (h.lift_snd _ _ _).symm))

/-- Over an affine open `U ∋ y` of `Y` and an affine open `V ⊆ f⁻¹(U)` of `Z`, the open
subscheme `p₂ ⁻¹ᵁ V` of `Spec 𝒪_{Y, y} ×_Y Z` is isomorphic to `Spec (B ⊗_R 𝒪_{Y, y})`, which
is a localization of `B = Γ(Z, V)` at the image of `P_y.primeCompl`. -/
private lemma pullback_fromSpecStalk_local_iso {Z Y : Scheme.{u}} (f : Z ⟶ Y) (y : Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hyU : y ∈ U)
    {V : Z.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    let p₂ := pullback.snd (Y.fromSpecStalk y) f
    let S : Submonoid Γ(Z, V) :=
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl.map (f.appLE U V hVU).hom.toMonoidHom
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra Γ(Z, V) B') (_ : IsLocalization S B')
      (e : (p₂ ⁻¹ᵁ V).toScheme ≅ Spec (.of B')),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B')) ≫ hV.fromSpec =
        (p₂ ⁻¹ᵁ V).ι ≫ p₂ := by
  intro p₂ S
  let R := Γ(Y, U)
  let A := Y.presheaf.stalk y
  let B := Γ(Z, V)
  let : Algebra R A := (Y.presheaf.germ U y hyU).hom.toAlgebra
  let : Algebra R B := (f.appLE U V hVU).hom.toAlgebra
  have : IsLocalization (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl A :=
    hU.isLocalization_stalk ⟨y, hyU⟩
  let B' := TensorProduct R B A
  have hlocB' : IsLocalization S B' := by
    change IsLocalization (Algebra.algebraMapSubmonoid B
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl) (TensorProduct R B A)
    infer_instance
  have hfrom : Y.fromSpecStalk y = Spec.map (Y.presheaf.germ U y hyU) ≫ hU.fromSpec :=
    (hU.fromSpecStalk_eq_fromSpecStalk hyU).symm
  have hsq : Spec.map (f.appLE U V hVU) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  let eTensor : Spec (.of B') ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    (pullbackSpecIso R B A).symm
  have hpb_open : IsPullback ((p₂ ⁻¹ᵁ V).ι ≫ pullback.fst (Y.fromSpecStalk y) f)
      ((p₂ ∣_ V) ≫ hV.isoSpec.hom) (Y.fromSpecStalk y) (hV.fromSpec ≫ f) := by
    have h1 := ((isPullback_morphismRestrict p₂ V).paste_vert
      (IsPullback.of_hasPullback (Y.fromSpecStalk y) f).flip).flip
    refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id, IsAffineOpen.fromSpec, ← Category.assoc, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hpb_B' : IsPullback (eTensor.hom ≫ pullback.snd _ _)
      (eTensor.hom ≫ pullback.fst _ _) (Y.fromSpecStalk y) (hV.fromSpec ≫ f) := by
    have h1 : IsPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          (Spec.map (CommRingCat.ofHom (algebraMap R A))))
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          (Spec.map (CommRingCat.ofHom (algebraMap R A))))
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      (IsPullback.of_hasPullback _ _).flip
    have h2 := isPullback_comp_mono h1 hU.fromSpec
    have hA_eq : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ hU.fromSpec =
        Y.fromSpecStalk y := hfrom.symm
    have hB_eq : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ hU.fromSpec =
        hV.fromSpec ≫ f := hsq
    rw [hA_eq, hB_eq] at h2
    exact h2.of_iso eTensor.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  let e : (p₂ ⁻¹ᵁ V).toScheme ≅ Spec (.of B') :=
    IsPullback.isoIsPullback _ _ hpb_open hpb_B'
  refine ⟨B', inferInstance, inferInstance, hlocB', e, ?_⟩
  have hfst : e.hom ≫ (eTensor.hom ≫ pullback.fst _ _) = (p₂ ∣_ V) ≫ hV.isoSpec.hom :=
    IsPullback.isoIsPullback_hom_snd _ _ hpb_open hpb_B'
  have hmap : eTensor.hom ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      Spec.map (CommRingCat.ofHom (algebraMap B B')) :=
    pullbackSpecIso_inv_fst R B A
  rw [← hmap, ← Category.assoc, hfst, Category.assoc]
  have hiso : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
    rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  rw [hiso, morphismRestrict_ι]

/-- Universal stalk-base-change properties for ANY morphism `f : Z ⟶ Y` and ANY point `y : Y`:
1. Every stalk map of `p₂ : Spec 𝒪_{Y, y} ×_Y Z ⟶ Z` is an isomorphism.
2. `p₂` is injective.
3. Every `z : Z` with `f z = y` lifts to a point `w` of the pullback with `p₂ w = z` and
   `p₁ w = closedPoint (Spec 𝒪_{Y, y})`. -/
theorem pullback_fromSpecStalk_properties {Z Y : Scheme.{u}} (f : Z ⟶ Y) (y : Y) :
    let p₁ := pullback.fst (Y.fromSpecStalk y) f
    let p₂ := pullback.snd (Y.fromSpecStalk y) f
    (∀ w, IsIso (p₂.stalkMap w)) ∧
    Function.Injective p₂ ∧
    ∀ z : Z, f z = y → ∃ w, p₂ w = z ∧
      p₁ w = ⟨maximalIdeal (Y.presheaf.stalk y),
        (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
  intro p₁ p₂
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have hmemU : ∀ w, f (p₂ w) ∈ U := by
    intro w
    have hcomm : Y.fromSpecStalk y (p₁ w) = f (p₂ w) :=
      congrArg (fun g : pullback (Y.fromSpecStalk y) f ⟶ Y ↦ g w) pullback.condition
    rw [← hcomm]
    have hspec : Y.fromSpecStalk y (p₁ w) ⤳ y :=
      ((IsLocalRing.specializes_closedPoint (p₁ w)).map (Y.fromSpecStalk y).continuous).trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
    exact hspec.mem_open U.isOpen hyU
  refine ⟨?_, ?_, ?_⟩
  · intro w
    obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := p₂ w) (U := f ⁻¹ᵁ U)
      (hmemU w)
    obtain ⟨B', _, _, hloc, e, he⟩ := pullback_fromSpecStalk_local_iso f y hU hyU hV hVU
    let wV : (p₂ ⁻¹ᵁ V).toScheme := ⟨w, hzV⟩
    have h1 : IsIso ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B'))).stalkMap
        (e.hom wV)) := (specMap_localization_properties
      ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl.map (f.appLE U V hVU).hom.toMonoidHom)
      (A := B')).1 (e.hom wV)
    have h2 : IsIso (hV.fromSpec.stalkMap
        ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B'))) (e.hom wV))) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := hV.fromSpec)).mp inferInstance).2 _
    have h3 : IsIso (e.hom.stalkMap wV) := inferInstance
    have h4 : IsIso ((p₂ ⁻¹ᵁ V).ι.stalkMap wV) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := (p₂ ⁻¹ᵁ V).ι)).mp inferInstance).2 _
    have hcomp_iso : IsIso (((p₂ ⁻¹ᵁ V).ι ≫ p₂).stalkMap wV) := by
      rw [← he, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
      exact isIso_comp_of (isIso_comp_of h2 h1) h3
    rw [Scheme.Hom.stalkMap_comp] at hcomp_iso
    exact isIso_of_comp_right h4 hcomp_iso
  · intro w₁ w₂ heq
    obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := p₂ w₁) (U := f ⁻¹ᵁ U)
      (hmemU w₁)
    obtain ⟨B', _, _, hloc, e, he⟩ := pullback_fromSpecStalk_local_iso f y hU hyU hV hVU
    have hzV₂ : p₂ w₂ ∈ V := heq ▸ hzV
    let u₁ : (p₂ ⁻¹ᵁ V).toScheme := ⟨w₁, hzV⟩
    let u₂ : (p₂ ⁻¹ᵁ V).toScheme := ⟨w₂, hzV₂⟩
    have hspec_inj := (specMap_localization_properties
      ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl.map (f.appLE U V hVU).hom.toMonoidHom)
      (A := B')).2.1
    have hfrom_inj : Function.Injective hV.fromSpec := hV.fromSpec.isOpenEmbedding.injective
    have he_inj : Function.Injective e.hom :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).injective
    have hcomp_eq : (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B')) ≫
        hV.fromSpec) u₁ =
        (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B')) ≫ hV.fromSpec) u₂ := by
      rw [he]; exact heq
    have hu_eq : u₁ = u₂ := he_inj (hspec_inj (hfrom_inj hcomp_eq))
    exact congrArg Subtype.val hu_eq
  · intro z hfz
    have hz_pre : z ∈ f ⁻¹ᵁ U := by change f z ∈ U; rw [hfz]; exact hyU
    obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := f ⁻¹ᵁ U) hz_pre
    obtain ⟨B', _, _, hloc, e, he⟩ := pullback_fromSpecStalk_local_iso f y hU hyU hV hVU
    let pz : Spec (.of Γ(Z, V)) := hV.isoSpec.hom ⟨z, hzV⟩
    have hpz_from : hV.fromSpec pz = z := by
      change (hV.isoSpec.hom ≫ hV.fromSpec) ⟨z, hzV⟩ = z
      rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
      rfl
    have hdisj : Disjoint
        (((hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl.map (f.appLE U V hVU).hom.toMonoidHom) :
          Set Γ(Z, V))
        (pz.asIdeal : Set Γ(Z, V)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hmem
      have hcomm : Spec.map (f.appLE U V hVU) pz = hU.primeIdealOf ⟨y, hyU⟩ := by
        apply hU.fromSpec.isOpenEmbedding.injective
        have hsq : Spec.map (f.appLE U V hVU) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
          IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
        have h1 : hU.fromSpec (Spec.map (f.appLE U V hVU) pz) = f (hV.fromSpec pz) :=
          congrArg (fun g : Spec (.of Γ(Z, V)) ⟶ Y ↦ g pz) hsq
        rw [h1, hpz_from, hfz]
        exact (hU.fromSpec_primeIdealOf ⟨y, hyU⟩).symm
      have hr_in : r ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
        rw [← hcomm]; exact hmem
      exact hr hr_in
    obtain ⟨q, hq⟩ := (specMap_localization_properties
      ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl.map (f.appLE U V hVU).hom.toMonoidHom)
      (A := B')).2.2 pz hdisj
    let w : ↥(pullback (Y.fromSpecStalk y) f) := (p₂ ⁻¹ᵁ V).ι (e.inv q)
    have hw_snd : p₂ w = z := by
      have h1 : ((p₂ ⁻¹ᵁ V).ι ≫ p₂) (e.inv q) =
          (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B')) ≫ hV.fromSpec)
            (e.inv q) := by rw [he]
      change ((p₂ ⁻¹ᵁ V).ι ≫ p₂) (e.inv q) = z
      rw [h1]
      have h2 : e.hom (e.inv q) = q :=
        congrArg (fun g : Spec (.of B') ⟶ Spec (.of B') ↦ g q) e.inv_hom_id
      change hV.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, V) B')) (e.hom (e.inv q))) =
        z
      rw [h2, hq, hpz_from]
    have hw_fst : p₁ w = ⟨maximalIdeal (Y.presheaf.stalk y),
        (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
      apply (Y.fromSpecStalk y).isEmbedding.injective
      have hcomm : Y.fromSpecStalk y (p₁ w) = f (p₂ w) :=
        congrArg (fun g : pullback (Y.fromSpecStalk y) f ⟶ Y ↦ g w) pullback.condition
      rw [hcomm, hw_snd, hfz]
      exact Scheme.fromSpecStalk_closedPoint.symm
    exact ⟨w, hw_snd, hw_fst⟩

/-- Identification of `I.comap (Y.fromSpecStalk y)` with `ofIdealTop` of `I.stalkIdeal y`. -/
theorem comap_fromSpecStalk_eq_ofIdealTop {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    I.comap (Y.fromSpecStalk y) =
      Scheme.IdealSheafData.ofIdealTop
        ((I.stalkIdeal y).map (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom) := by
  let g := Y.fromSpecStalk y
  refine idealSheafData_eq_of_ideal_top ?_
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let Ua : Y.affineOpens := ⟨U, hU⟩
  have hle : (⊤ : (Spec (Y.presheaf.stalk y)).Opens) ≤ g ⁻¹ᵁ Ua.1 := by
    intro q _
    have hspec : g q ⤳ y :=
      ((IsLocalRing.specializes_closedPoint q).map g.continuous).trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
    exact hspec.mem_open Ua.1.isOpen hyU
  have hφ : g.appLE Ua.1 ⊤ hle =
      Y.presheaf.germ Ua.1 y hyU ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hyU, Category.assoc, Category.assoc]
    have hmap_top : (Spec (Y.presheaf.stalk y)).presheaf.map (homOfLE le_top).op ≫
        (Spec (Y.presheaf.stalk y)).presheaf.map (homOfLE hle).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      exact CategoryTheory.Functor.map_id _ _
    rw [hmap_top, Category.comp_id]
  rw [I.ideal_comap_of_le g Ua ⟨⊤, isAffineOpen_top _⟩ hle,
    I.stalkIdeal_eq_map_germ Ua y hyU, Ideal.map_map, Scheme.IdealSheafData.ofIdealTop_ideal,
    ← CommRingCat.hom_comp, hφ]
  have hid_map : (Spec (Y.presheaf.stalk y)).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hid_map]
  simp

/-- Canonical isomorphism `Proj (grade (I.stalkIdeal y)) ≅ (I.comap (Y.fromSpecStalk y)).blowup`
over `Spec (𝒪_{Y, y})`. -/
noncomputable def blowupStalkIso {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    Proj (grade (I.stalkIdeal y)) ≅ (I.comap (Y.fromSpecStalk y)).blowup := by
  let J := I.stalkIdeal y
  let C := I.comap (Y.fromSpecStalk y)
  let C₀ := Scheme.IdealSheafData.ofIdealTop
    (J.map (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom)
  have hC : C = C₀ := comap_fromSpecStalk_eq_ofIdealTop I y
  let πJ : Proj (grade J) ⟶ Spec (Y.presheaf.stalk y) :=
    Proj.toSpecZero (grade J) ≫ Spec.map (gradeZeroEquiv J).toCommRingCatIso.hom
  have hCart₀ : (C₀.comap πJ).IsEffectiveCartier :=
    isEffectiveCartier_comap_toSpecZero_reesAlgebra J
  have hCart₁ : (C.comap πJ).IsEffectiveCartier := hC ▸ hCart₀
  have hCart₂ : (C₀.comap C.blowupToBase).IsEffectiveCartier :=
    hC ▸ C.isEffectiveCartier_comap_blowupToBase
  exact
    { hom := C.blowupLift πJ hCart₁
      inv := projReesAlgebraLift J C.blowupToBase hCart₂
      hom_inv_id := projReesAlgebra_hom_ext
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase,
              Category.id_comp])
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase]
            exact hCart₀)
      inv_hom_id := C.blowup_hom_ext
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero,
              Category.id_comp])
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero]
            exact C.isEffectiveCartier_comap_blowupToBase) }

/-- `blowupStalkIso` commutes with the structure morphisms to `Spec (𝒪_{Y, y})`. -/
theorem blowupStalkIso_hom_blowupToBase {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    (blowupStalkIso I y).hom ≫ (I.comap (Y.fromSpecStalk y)).blowupToBase =
      Proj.toSpecCoeff (grade (I.stalkIdeal y)) := by
  rw [toSpecCoeff_reesAlgebra]
  exact Scheme.IdealSheafData.blowupLift_blowupToBase _ _ _

/-- The canonical stalk-chart morphism `Proj (grade (I.stalkIdeal y)) ⟶ I.blowup`. -/
noncomputable def blowupStalkChart {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    Proj (grade (I.stalkIdeal y)) ⟶ I.blowup :=
  (blowupStalkIso I y).hom ≫ I.blowupMap (Y.fromSpecStalk y)

/-- `blowupStalkChart` commutes over `Y.fromSpecStalk y`. -/
theorem blowupStalkChart_comp_blowupToBase {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    blowupStalkChart I y ≫ I.blowupToBase =
      Proj.toSpecCoeff (grade (I.stalkIdeal y)) ≫ Y.fromSpecStalk y := by
  rw [blowupStalkChart, Category.assoc, I.blowupMap_blowupToBase,
    ← Category.assoc, blowupStalkIso_hom_blowupToBase]

/-- Every stalk map of `blowupStalkChart I y` is an isomorphism. -/
theorem isIso_stalkMap_blowupStalkChart {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y)
    (w : Proj (grade (I.stalkIdeal y))) :
    IsIso ((blowupStalkChart I y).stalkMap w) := by
  have : Flat (Y.fromSpecStalk y) := flat_fromSpecStalk Y y
  let e := (blowupStalkIso I y).hom ≫ I.blowupBaseChangeHom (Y.fromSpecStalk y)
  have hfact : blowupStalkChart I y = e ≫ pullback.snd (Y.fromSpecStalk y) I.blowupToBase := by
    dsimp only [e, blowupStalkChart]; rw [Category.assoc, I.blowupBaseChangeHom_snd]
  rw [hfact, Scheme.Hom.stalkMap_comp]
  have h1 : IsIso ((pullback.snd (Y.fromSpecStalk y) I.blowupToBase).stalkMap (e w)) :=
    (pullback_fromSpecStalk_properties I.blowupToBase y).1 (e w)
  have h2 : IsIso (e.stalkMap w) := inferInstance
  exact isIso_comp_of h1 h2

/-- `blowupStalkChart I y` is injective on underlying points. -/
theorem blowupStalkChart_injective {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    Function.Injective (blowupStalkChart I y) := by
  have : Flat (Y.fromSpecStalk y) := flat_fromSpecStalk Y y
  have hfact : blowupStalkChart I y =
      ((blowupStalkIso I y).hom ≫ I.blowupBaseChangeHom (Y.fromSpecStalk y)) ≫
        pullback.snd (Y.fromSpecStalk y) I.blowupToBase := by
    rw [blowupStalkChart, Category.assoc, I.blowupBaseChangeHom_snd]
  rw [hfact]
  let e : Proj (grade (I.stalkIdeal y)) ≅ pullback (Y.fromSpecStalk y) I.blowupToBase :=
    blowupStalkIso I y ≪≫ asIso (I.blowupBaseChangeHom (Y.fromSpecStalk y))
  have he_inj : Function.Injective e.hom :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).injective
  exact (pullback_fromSpecStalk_properties I.blowupToBase y).2.1.comp he_inj

/-- Every point `z : I.blowup` lying over `y` is in the image of `blowupStalkChart I y` at a
point lying over `maximalIdeal (𝒪_{Y, y})`. -/
theorem exists_blowupStalkChart_eq_of_blowupToBase_eq {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (y : Y) {z : I.blowup} (hz : I.blowupToBase z = y) :
    ∃ w : Proj (grade (I.stalkIdeal y)), blowupStalkChart I y w = z ∧
      Proj.toSpecCoeff (grade (I.stalkIdeal y)) w =
        ⟨maximalIdeal (Y.presheaf.stalk y), (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
  have : Flat (Y.fromSpecStalk y) := flat_fromSpecStalk Y y
  obtain ⟨u, hu_snd, hu_fst⟩ := (pullback_fromSpecStalk_properties I.blowupToBase y).2.2 z hz
  let e : Proj (grade (I.stalkIdeal y)) ≅ pullback (Y.fromSpecStalk y) I.blowupToBase :=
    blowupStalkIso I y ≪≫ asIso (I.blowupBaseChangeHom (Y.fromSpecStalk y))
  have hinv : e.hom (e.inv u) = u :=
    congrArg (fun g : pullback (Y.fromSpecStalk y) I.blowupToBase ⟶
      pullback (Y.fromSpecStalk y) I.blowupToBase ↦ g u) e.inv_hom_id
  refine ⟨e.inv u, ?_, ?_⟩
  · have hfact :
        blowupStalkChart I y = e.hom ≫ pullback.snd (Y.fromSpecStalk y) I.blowupToBase := by
      dsimp [e, blowupStalkChart]; rw [Category.assoc, I.blowupBaseChangeHom_snd]
    rw [hfact]
    change pullback.snd (Y.fromSpecStalk y) I.blowupToBase (e.hom (e.inv u)) = z
    rw [hinv, hu_snd]
  · have hfst : e.hom ≫ pullback.fst (Y.fromSpecStalk y) I.blowupToBase =
        Proj.toSpecCoeff (grade (I.stalkIdeal y)) := by
      dsimp [e]; rw [Category.assoc, I.blowupBaseChangeHom_fst, blowupStalkIso_hom_blowupToBase]
    rw [← hfst]
    change pullback.fst (Y.fromSpecStalk y) I.blowupToBase (e.hom (e.inv u)) = _
    rw [hinv, hu_fst]

end StalkBaseChange

end AlgebraicGeometry
