module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussLocalization
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussValuation
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Graph Compactification Preliminaries and Special-Fiber Transcendence Charts

This module supplies the scheme-theoretic lemmas bridging integral proper flat models to the
away-localization degree formula in `GaussLocalization.lean`:

1. **Separated-section isomorphism criterion** (`section_isIso_of_isSeparated_of_isDominant`) and
   surjectivity of proper dominant morphisms (`surjective_of_isProper_of_isDominant`).
2. **Fiber multiplicity and invariance under open-iso restrictions**
   (`fiberMaximalIdeal_eq_map_maximalIdeal`, `fiberMultiplicity_eq_length_maximalIdeal_map`,
   `isIso_stalkMap_of_isIso_restrict`, `isIso_residueFieldMap_of_isIso_restrict`,
   `isDominant_and_isIso_functionFieldMap_of_isIso_restrict`,
   `maximal_iff_of_isIso_restrict`, `fiberMultiplicity_eq_of_isIso_restrict`).
3. **Special-fiber maximality, transcendence bounds, and preimage finiteness**
   (`maximal_specialFiber_of_trdeg_ge`, `trdeg_le_of_functionField_hom`,
   `trdeg_le_of_hom_specialFiber`, `preimage_maximal_and_finite`).
4. **Transcendence-basis polynomial charts** (`trdeg_gaussPrimeIdeal_ge`,
   `exists_affine_chart_mvPolynomial`).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.GaussValuation AlgebraicGeometry.GaussLocalization

universe u

namespace AlgebraicGeometry.GraphCompactification

/-! ### Part 1: Separated Sections and Proper Dominant Surjectivity -/

/-- If `q : A ⟶ B` is separated with reduced source `A`, and `s : B ⟶ A` is a dominant section
(`s ≫ q = 𝟙 B`), then `q` and `s` are mutually inverse isomorphisms. -/
theorem section_isIso_of_isSeparated_of_isDominant {A B : Scheme.{u}}
    [IsReduced A] (q : A ⟶ B) [IsSeparated q]
    (s : B ⟶ A) [IsDominant s] (hs : s ≫ q = 𝟙 B) :
    IsIso q ∧ IsIso s := by
  have hqs : q ≫ s = 𝟙 A :=
    ext_of_isDominant_of_isSeparated q
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) s
      (by rw [← Category.assoc, hs, Category.id_comp, Category.comp_id])
  exact ⟨⟨⟨s, hqs, hs⟩⟩, ⟨⟨q, hs, hqs⟩⟩⟩

/-- Every proper dominant morphism of schemes is surjective. -/
theorem surjective_of_isProper_of_isDominant {A B : Scheme.{u}}
    (f : A ⟶ B) [IsProper f] [IsDominant f] : Function.Surjective f := by
  have hclosed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isClosedMap Set.univ isClosed_univ
  have hrange : Set.range f = Set.univ := by
    rw [← hclosed.closure_eq]
    exact f.denseRange.closure_eq
  exact Set.range_eq_univ.mp hrange

/-! ### Part 2: Local-Ring Identification of Fiber Multiplicity and Open-Iso Invariance -/

private lemma map_maximalIdeal_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    (IsLocalRing.maximalIdeal R).map e.toRingHom = IsLocalRing.maximalIdeal S := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu
    have ha' : IsUnit a := by
      rw [← e.symm_apply_apply a]
      exact hu.map e.symm.toRingHom
    exact (IsLocalRing.mem_maximalIdeal a).mp ha ha'
  · intro b hb
    have ha : e.symm b ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      have hb' : IsUnit b := by
        rw [← e.apply_symm_apply b]
        exact hu.map e.toRingHom
      exact (IsLocalRing.mem_maximalIdeal b).mp hb hb'
    rw [← e.apply_symm_apply b]
    exact Ideal.mem_map_of_mem e.toRingHom ha

private noncomputable def localRingEquivAtPrime (R : Type u) [CommRing R] [IsLocalRing R] :
    R ≃+* Localization.AtPrime (IsLocalRing.maximalIdeal R) := by
  refine RingEquiv.ofBijective
    (algebraMap R (Localization.AtPrime (IsLocalRing.maximalIdeal R))) ⟨?_, ?_⟩
  · apply IsLocalization.injective (M := (IsLocalRing.maximalIdeal R).primeCompl)
      (Localization.AtPrime (IsLocalRing.maximalIdeal R))
    intro s hs
    exact (IsLocalRing.notMem_maximalIdeal.mp hs).mem_nonZeroDivisors
  · intro x
    obtain ⟨⟨a, s⟩, hxs⟩ :=
      IsLocalization.mk'_surjective (IsLocalRing.maximalIdeal R).primeCompl x
    dsimp only at hxs
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp s.2
    refine ⟨a * (u⁻¹ : Rˣ), ?_⟩
    rw [← hxs, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
    congr 1
    rw [← hu]
    calc a * (u⁻¹ : Rˣ) * (u : R) = a * ((u⁻¹ : Rˣ) * (u : R)) := by ring
      _ = a * 1 := by rw [Units.inv_mul]
      _ = a := mul_one a

private lemma germ_stalkCongr_eq {X : Scheme.{u}} {U : X.Opens} {x y : X} (h : x = y)
    (hx : x ∈ U) (hy : y ∈ U) (s : Γ(X, U)) :
    (X.presheaf.stalkCongr (.of_eq h)).hom (X.presheaf.germ U x hx s) =
      X.presheaf.germ U y hy s := by
  subst h
  simp

private lemma germ_top_stalkMap_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (s : Γ(Y, ⊤)) :
    f.stalkMap x (Y.presheaf.germ ⊤ (f x) trivial s) =
      X.presheaf.germ ⊤ x trivial (f.appTop s) := by
  have h := ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap f ⊤ x trivial) s
  exact h

private lemma spec_stalkIso_inv_algebraMap_apply {R : CommRingCat.{u}} (x : PrimeSpectrum R)
    (c : R) :
    (Spec.stalkIso R x).inv (algebraMap R (Localization.AtPrime x.asIdeal) c) =
      (Spec R).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso R).inv c) :=
  ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := R) (x := x)) c

/-- At a special-fiber point `ξ` over a local ring `R`, the fiber maximal ideal equals
`(maximalIdeal R).map (algebraMap R (𝒳.presheaf.stalk ξ))`. -/
theorem fiberMaximalIdeal_eq_map_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of R))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R) :
    (𝒳 ↘ Spec (.of R)).fiberMaximalIdeal ξ =
      (IsLocalRing.maximalIdeal R).map (algebraMap R (𝒳.presheaf.stalk ξ)) := by
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  let z₀ : PrimeSpectrum (CommRingCat.of R) := IsLocalRing.closedPoint R
  let e₁ : R ≃+* Localization.AtPrime z₀.asIdeal := localRingEquivAtPrime R
  let e₂ : Localization.AtPrime z₀.asIdeal ≃+* (Spec (.of R)).presheaf.stalk z₀ :=
    (Spec.stalkIso (.of R) z₀).symm.commRingCatIsoToRingEquiv
  let e₃ : (Spec (.of R)).presheaf.stalk z₀ ≃+* (Spec (.of R)).presheaf.stalk (p𝒳 ξ) :=
    ((Spec (.of R)).presheaf.stalkCongr (.of_eq hξ.symm)).commRingCatIsoToRingEquiv
  let e : R ≃+* (Spec (.of R)).presheaf.stalk (p𝒳 ξ) := (e₁.trans e₂).trans e₃
  have hcomp : (p𝒳.stalkMap ξ).hom.comp e.toRingHom =
      algebraMap R (𝒳.presheaf.stalk ξ) := by
    apply RingHom.ext; intro c
    have h1 := spec_stalkIso_inv_algebraMap_apply (R := .of R) z₀ c
    have h2 : e c = (Spec (.of R)).presheaf.germ ⊤ (p𝒳 ξ) trivial
        ((Scheme.ΓSpecIso (.of R)).inv c) := by
      change ((Spec (.of R)).presheaf.stalkCongr (.of_eq hξ.symm)).hom
        ((Spec.stalkIso (.of R) z₀).inv (algebraMap R (Localization.AtPrime z₀.asIdeal) c)) = _
      rw [h1]
      exact germ_stalkCongr_eq hξ.symm trivial trivial ((Scheme.ΓSpecIso (.of R)).inv c)
    change p𝒳.stalkMap ξ (e c) = algebraMap R (𝒳.presheaf.stalk ξ) c
    rw [h2, germ_top_stalkMap_apply p𝒳 ξ ((Scheme.ΓSpecIso (.of R)).inv c),
      Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
  rw [Scheme.Hom.fiberMaximalIdeal_def, ← map_maximalIdeal_ringEquiv e, Ideal.map_map, hcomp]

/-- At a maximal point `ξ` of the special fiber over a local ring `R`, `fiberMultiplicity` equals
the length of `𝒪_{𝒳,ξ} / 𝔪_R 𝒪_{𝒳,ξ}`. -/
theorem fiberMultiplicity_eq_length_maximalIdeal_map {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of R))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R)
    (hmax : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ) :
    (𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ =
      (Module.length (𝒳.presheaf.stalk ξ)
        (𝒳.presheaf.stalk ξ ⧸
          (IsLocalRing.maximalIdeal R).map (algebraMap R (𝒳.presheaf.stalk ξ)))).toNat := by
  have hmax' : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) ξ) ξ := by
    simpa only [hξ] using hmax
  rw [(𝒳 ↘ Spec (.of R)).fiberMultiplicity_of_maximal hmax',
    fiberMaximalIdeal_eq_map_maximalIdeal 𝒳 hξ]

/-- If `p ∣_ V` is an isomorphism, then `p.stalkMap z` is an isomorphism for every `z` with
`p z ∈ V`. -/
theorem isIso_stalkMap_of_isIso_restrict {Z W : Scheme.{u}} (p : Z ⟶ W) (V : W.Opens)
    [IsIso (p ∣_ V)] {z : Z} (hz : p z ∈ V) : IsIso (p.stalkMap z) := by
  let z' : (p ⁻¹ᵁ V).toScheme := ⟨z, hz⟩
  have hcomp : (p ∣_ V) ≫ V.ι = (p ⁻¹ᵁ V).ι ≫ p := morphismRestrict_ι p V
  have hstalk := Scheme.Hom.stalkMap_congr_hom _ _ hcomp z'
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hstalk
  have _ : IsIso (V.ι.stalkMap ((p ∣_ V) z')) := by
    rw [← V.stalkIso_inv ((p ∣_ V) z')]
    exact ⟨(V.stalkIso _).hom, (V.stalkIso _).inv_hom_id, (V.stalkIso _).hom_inv_id⟩
  have _ : IsIso ((p ⁻¹ᵁ V).ι.stalkMap z') := by
    rw [← (p ⁻¹ᵁ V).stalkIso_inv z']
    exact ⟨((p ⁻¹ᵁ V).stalkIso _).hom, ((p ⁻¹ᵁ V).stalkIso _).inv_hom_id,
      ((p ⁻¹ᵁ V).stalkIso _).hom_inv_id⟩
  have hLHS : IsIso (V.ι.stalkMap ((p ∣_ V) z') ≫ (p ∣_ V).stalkMap z') := inferInstance
  rw [hstalk] at hLHS
  have h1 : ∀ {A B C : CommRingCat.{u}} (e : A ≅ B) (f : B ⟶ C), IsIso (e.hom ≫ f) → IsIso f :=
    fun e f h ↦ by have _ := h; exact IsIso.of_isIso_comp_left e.hom f
  have _ : IsIso (p.stalkMap ((p ⁻¹ᵁ V).ι z') ≫ (p ⁻¹ᵁ V).ι.stalkMap z') := h1 _ _ hLHS
  exact IsIso.of_isIso_comp_right (p.stalkMap ((p ⁻¹ᵁ V).ι z')) ((p ⁻¹ᵁ V).ι.stalkMap z')

/-- If `p.stalkMap z` is an isomorphism, then `p.residueFieldMap z` is an isomorphism. -/
theorem isIso_residueFieldMap_of_isIso_stalkMap {Z W : Scheme.{u}} (p : Z ⟶ W) {z : Z}
    [IsIso (p.stalkMap z)] : IsIso (p.residueFieldMap z) := by
  let e : W.presheaf.stalk (p z) ≃+* Z.presheaf.stalk z :=
    (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
  let er := IsLocalRing.ResidueField.mapEquiv e
  refine (ConcreteCategory.isIso_iff_bijective (p.residueFieldMap z)).2 ?_
  change Function.Bijective er
  exact er.bijective

/-- If `p ∣_ V` is an isomorphism, then `p.residueFieldMap z` is an isomorphism for every `z` with
`p z ∈ V`. -/
theorem isIso_residueFieldMap_of_isIso_restrict {Z W : Scheme.{u}} (p : Z ⟶ W) (V : W.Opens)
    [IsIso (p ∣_ V)] {z : Z} (hz : p z ∈ V) : IsIso (p.residueFieldMap z) := by
  have _ : IsIso (p.stalkMap z) := isIso_stalkMap_of_isIso_restrict p V hz
  exact isIso_residueFieldMap_of_isIso_stalkMap p

private lemma inv_restrict_apply_val {Z W : Scheme.{u}} (p : Z ⟶ W) (V : W.Opens)
    [IsIso (p ∣_ V)] (b : V) : p ((inv (p ∣_ V) b).1) = b.1 := by
  have h1 : inv (p ∣_ V) ≫ (p ∣_ V) ≫ V.ι = V.ι := by
    rw [IsIso.inv_hom_id_assoc]
  have h2 : inv (p ∣_ V) ≫ (p ⁻¹ᵁ V).ι ≫ p = V.ι := by
    rw [← morphismRestrict_ι p V, h1]
  exact congrArg (fun f : V.toScheme ⟶ W ↦ f b) h2

/-- If `p : Z ⟶ W` restricts to an isomorphism over an open `V ⊆ W` containing `p z`, then
maximality in the fiber over `s₀` is preserved between `z` and `p z`. -/
theorem maximal_iff_of_isIso_restrict {Z W S : Scheme.{u}}
    [Scheme.Over Z S] [Scheme.Over W S] (p : Z ⟶ W) (hp_over : p ≫ (W ↘ S) = Z ↘ S)
    (V : W.Opens) [IsIso (p ∣_ V)] {z : Z} (hz : p z ∈ V) (s₀ : S) :
    Maximal (fun a : Z ↦ (Z ↘ S) a = s₀) z ↔ Maximal (fun b : W ↦ (W ↘ S) b = s₀) (p z) := by
  have hp_base : ∀ a : Z, (W ↘ S) (p a) = (Z ↘ S) a := fun a ↦ by
    rw [← hp_over, Scheme.Hom.comp_apply]
  have hhomeo : IsHomeomorph (p ∣_ V) :=
    (TopCat.isIso_iff_isHomeomorph (p ∣_ V).base).mp inferInstance
  have hspec_V : ∀ a₁ a₂ : (p ⁻¹ᵁ V).toScheme,
      a₁.1 ⤳ a₂.1 ↔ p a₁.1 ⤳ p a₂.1 := fun a₁ a₂ ↦ by
    have h1 : a₁ ⤳ a₂ ↔ a₁.1 ⤳ a₂.1 :=
      (p ⁻¹ᵁ V).isOpenEmbedding'.isInducing.specializes_iff.symm
    have h2 : (p ∣_ V) a₁ ⤳ (p ∣_ V) a₂ ↔ ((p ∣_ V) a₁).1 ⤳ ((p ∣_ V) a₂).1 :=
      V.isOpenEmbedding'.isInducing.specializes_iff.symm
    have h3 : a₁ ⤳ a₂ ↔ (p ∣_ V) a₁ ⤳ (p ∣_ V) a₂ :=
      hhomeo.isInducing.specializes_iff.symm
    have hval : ∀ a : (p ⁻¹ᵁ V).toScheme, ((p ∣_ V) a).1 = p a.1 := fun a ↦
      congrArg (fun f : (p ⁻¹ᵁ V).toScheme ⟶ W ↦ f a) (morphismRestrict_ι p V)
    rw [← h1, h3, h2, hval a₁, hval a₂]
  constructor
  · rintro ⟨hzs, hmax⟩
    refine ⟨(hp_base z).trans hzs, fun b hbs hle ↦ ?_⟩
    have hsp : b ⤳ p z := Scheme.le_iff_specializes.mp hle
    have hbV : b ∈ V := hsp.mem_open V.isOpen hz
    let a : (p ⁻¹ᵁ V).toScheme := inv (p ∣_ V) ⟨b, hbV⟩
    have hpa : p a.1 = b := inv_restrict_apply_val p V ⟨b, hbV⟩
    have hsp_a : a.1 ⤳ z := (hspec_V a ⟨z, hz⟩).mpr (by rwa [hpa])
    have ha_s : (Z ↘ S) a.1 = s₀ := by rw [← hp_base a.1, hpa, hbs]
    have hle_back : a.1 ≤ z := hmax ha_s (Scheme.le_iff_specializes.mpr hsp_a)
    have hsp_back : z ⤳ a.1 := Scheme.le_iff_specializes.mp hle_back
    exact Scheme.le_iff_specializes.mpr (by rw [← hpa]; exact (hspec_V ⟨z, hz⟩ a).mp hsp_back)
  · rintro ⟨hzs, hmax⟩
    refine ⟨(hp_base z).symm.trans hzs, fun a has hle ↦ ?_⟩
    have hsp : a ⤳ z := Scheme.le_iff_specializes.mp hle
    have haV : p a ∈ V := hsp.mem_open (p ⁻¹ᵁ V).isOpen hz
    have hsp_p : p a ⤳ p z := (hspec_V ⟨a, haV⟩ ⟨z, hz⟩).mp hsp
    have hpa_s : (W ↘ S) (p a) = s₀ := (hp_base a).trans has
    have hle_back : p a ≤ p z := hmax hpa_s (Scheme.le_iff_specializes.mpr hsp_p)
    have hsp_back : p z ⤳ p a := Scheme.le_iff_specializes.mp hle_back
    exact Scheme.le_iff_specializes.mpr ((hspec_V ⟨z, hz⟩ ⟨a, haV⟩).mpr hsp_back)

/-- If `p : Z ⟶ W` over `S` restricts to an isomorphism over an open `V ⊆ W` containing `p z`,
then `(Z ↘ S).fiberMultiplicity z = (W ↘ S).fiberMultiplicity (p z)`. -/
theorem fiberMultiplicity_eq_of_isIso_restrict {Z W S : Scheme.{u}}
    [Scheme.Over Z S] [Scheme.Over W S] (p : Z ⟶ W) (hp_over : p ≫ (W ↘ S) = Z ↘ S)
    (V : W.Opens) [IsIso (p ∣_ V)] {z : Z} (hz : p z ∈ V) :
    (Z ↘ S).fiberMultiplicity z = (W ↘ S).fiberMultiplicity (p z) := by
  let s₀ : S := (Z ↘ S) z
  have hps : (W ↘ S) (p z) = s₀ := by
    change (W ↘ S) (p z) = (Z ↘ S) z
    rw [← hp_over, Scheme.Hom.comp_apply]
  have hmax_iff := maximal_iff_of_isIso_restrict p hp_over V hz s₀
  by_cases hm : Maximal (fun a : Z ↦ (Z ↘ S) a = s₀) z
  · have hmW : Maximal (fun b : W ↦ (W ↘ S) b = (W ↘ S) (p z)) (p z) := by
      simpa only [hps] using hmax_iff.mp hm
    rw [(Z ↘ S).fiberMultiplicity_of_maximal hm, (W ↘ S).fiberMultiplicity_of_maximal hmW]
    have _ : IsIso (p.stalkMap z) := isIso_stalkMap_of_isIso_restrict p V hz
    let e : W.presheaf.stalk (p z) ≃+* Z.presheaf.stalk z :=
      (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
    have hstalk := Scheme.Hom.stalkMap_congr_hom _ _ hp_over z
    rw [Scheme.Hom.stalkMap_comp] at hstalk
    have hideal : (Z ↘ S).fiberMaximalIdeal z =
        ((W ↘ S).fiberMaximalIdeal (p z)).map e.toRingHom := by
      rw [Scheme.Hom.fiberMaximalIdeal_def, Scheme.Hom.fiberMaximalIdeal_def, Ideal.map_map]
      let ec : S.presheaf.stalk ((W ↘ S) (p z)) ≃+* S.presheaf.stalk ((Z ↘ S) z) :=
        (S.presheaf.stalkCongr (.of_eq hps)).commRingCatIsoToRingEquiv
      have hcomp : ((Z ↘ S).stalkMap z).hom.comp ec.toRingHom =
          e.toRingHom.comp ((W ↘ S).stalkMap (p z)).hom := by
        ext x
        have h := ConcreteCategory.congr_hom hstalk x
        exact h.symm
      rw [← map_maximalIdeal_ringEquiv ec, Ideal.map_map, hcomp]
    rw [hideal]
    exact (congrArg ENat.toNat
      (length_quotient_eq_of_ringEquiv e ((W ↘ S).fiberMaximalIdeal (p z)))).symm
  · have hmW : ¬ Maximal (fun b : W ↦ (W ↘ S) b = (W ↘ S) (p z)) (p z) := by
      simpa only [hps] using fun h ↦ hm (hmax_iff.mpr h)
    rw [(Z ↘ S).fiberMultiplicity_of_not_maximal hm,
      (W ↘ S).fiberMultiplicity_of_not_maximal hmW]

/-- If `p : Z ⟶ W` between integral schemes restricts to an isomorphism over a nonempty open
`V ⊆ W`, then `p` is dominant and `p.functionFieldMap` is an isomorphism. -/
theorem isDominant_and_isIso_functionFieldMap_of_isIso_restrict {Z W : Scheme.{u}}
    [IsIntegral Z] [IsIntegral W] (p : Z ⟶ W) (V : W.Opens) (hV : (V : Set W).Nonempty)
    [IsIso (p ∣_ V)] :
    IsDominant p ∧ ∀ [IsDominant p], IsIso p.functionFieldMap := by
  have hpre_ne : ((p ⁻¹ᵁ V : Set Z)).Nonempty := by
    obtain ⟨w, hw⟩ := hV
    let z := inv (p ∣_ V) ⟨w, hw⟩
    exact ⟨z.1, z.2⟩
  have hgen_mem : genericPoint Z ∈ p ⁻¹ᵁ V :=
    ((genericPoint_spec Z).mem_open_set_iff (p ⁻¹ᵁ V).isOpen).mpr (by simpa using hpre_ne)
  have hgenW_mem : genericPoint W ∈ V :=
    ((genericPoint_spec W).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have hp_gen : p (genericPoint Z) = genericPoint W := by
    have hsp : p (genericPoint Z) ⤳ genericPoint W := by
      let z₀ : (p ⁻¹ᵁ V).toScheme := inv (p ∣_ V) ⟨genericPoint W, hgenW_mem⟩
      have h1 : genericPoint Z ⤳ z₀.1 := (genericPoint_spec Z).specializes trivial
      have h2 := h1.map p.continuous
      have h3 : p z₀.1 = genericPoint W :=
        inv_restrict_apply_val p V ⟨genericPoint W, hgenW_mem⟩
      rwa [h3] at h2
    exact (hsp.antisymm ((genericPoint_spec W).specializes trivial)).eq
  have hdom : IsDominant p := isDominant_iff_genericPoint_eq.mpr hp_gen
  refine ⟨hdom, ?_⟩
  intro _
  have _ : IsIso (p.stalkMap (genericPoint Z)) :=
    isIso_stalkMap_of_isIso_restrict p V hgen_mem
  have _ : IsIso (W.presheaf.stalkSpecializes
      (specializes_of_eq p.genericPoint_eq_of_isDominant)) :=
    ⟨W.presheaf.stalkSpecializes (specializes_of_eq p.genericPoint_eq_of_isDominant.symm),
      by simp, by simp⟩
  have hdef : W.presheaf.stalkSpecializes (specializes_of_eq p.genericPoint_eq_of_isDominant) ≫
      p.stalkMap (genericPoint Z) = p.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [← hdef]
  infer_instance

/-! ### Part 3: Maximality, Transcendence Bounds, and Preimage Finiteness -/

/-- On a proper `K°`-scheme `Z` whose special-fiber residue fields all have transcendence degree
`≤ d` over `κ(K°)`, any special-fiber point with transcendence degree `≥ d` is maximal in the
special fiber. -/
theorem maximal_specialFiber_of_trdeg_ge (K : Type u) [NormedField K] [IsUltrametricDist K]
    (Z : Scheme.{u}) [Scheme.Over Z (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (Z ↘ Spec (.of (NormedField.valuationSubring K)))] (d : ℕ)
    (hbound : ∀ w : Z, (hw : (Z ↘ Spec (.of (NormedField.valuationSubring K))) w =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) →
      let _ := (specialFiberResidueFieldHom K Z hw).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (Z.residueField w) ≤ (d : Cardinal))
    {z : Z} (hz : (Z ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hge : let _ := (specialFiberResidueFieldHom K Z hz).toAlgebra
      (d : Cardinal) ≤ Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (Z.residueField z)) :
    Maximal (fun w : Z ↦ (Z ↘ Spec (.of (NormedField.valuationSubring K))) w =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) z := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  refine ⟨hz, fun w hw hle ↦ ?_⟩
  by_contra hnot
  have hsp : w ⤳ z := Scheme.le_iff_specializes.mp hle
  have hne : w ≠ z := fun h ↦ hnot (le_of_eq h)
  obtain ⟨Vw, hOvw, hIntw, ιw, _, hpropw, _, hgenw, hdimw⟩ :=
    exists_integral_specialFiber_component K Z hw
  obtain ⟨Vz, hOvz, hIntz, ιz, _, hpropz, _, hgenz, hdimz⟩ :=
    exists_integral_specialFiber_component K Z hz
  have hrange_z : Set.range ιz = closure ({z} : Set Z) := by
    apply subset_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ closure ({genericPoint Vz} : Set Vz) := by
        rw [genericPoint_spec Vz]; trivial
      have him := image_closure_subset_closure_image ιz.continuous ⟨v, hv, rfl⟩
      rwa [Set.image_singleton, hgenz] at him
    · exact ιz.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint Vz, hgenz⟩)
  have hrange_w : Set.range ιw = closure ({w} : Set Z) := by
    apply subset_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ closure ({genericPoint Vw} : Set Vw) := by
        rw [genericPoint_spec Vw]; trivial
      have him := image_closure_subset_closure_image ιw.continuous ⟨v, hv, rfl⟩
      rwa [Set.image_singleton, hgenw] at him
    · exact ιw.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint Vw, hgenw⟩)
  have hsub : Set.range ιz ⊆ Set.range ιw := by
    rw [hrange_z, hrange_w]
    exact isClosed_closure.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
  let C : Closeds Vw :=
    ⟨ιw ⁻¹' Set.range ιz, ιz.isClosedEmbedding.isClosed_range.preimage ιw.continuous⟩
  have hC_ne : (C : Set Vw) ≠ Set.univ := fun heq ↦ by
    have hg : genericPoint Vw ∈ (C : Set Vw) := by rw [heq]; trivial
    have hmem : w ∈ closure ({z} : Set Z) := by
      rw [← hrange_z, ← hgenw]; exact hg
    exact hne (hsp.antisymm (specializes_iff_mem_closure.mpr hmem)).eq
  let CS : Set Vw := C
  have hlift : ∀ v : Vz, ∃ u : CS, ιw u.1 = ιz v := fun v ↦ by
    obtain ⟨u, hu⟩ := hsub ⟨v, rfl⟩
    exact ⟨⟨u, by change ιw u ∈ Set.range ιz; rw [hu]; exact ⟨v, rfl⟩⟩, hu⟩
  choose f hf using hlift
  have hf_ind : Topology.IsInducing f := by
    let g : CS → Z := fun u ↦ ιw u.1
    have hcomp : g ∘ f = (ιz : Vz → Z) := funext hf
    have hind_l : Topology.IsInducing g :=
      ιw.isClosedEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    rw [Topology.isInducing_iff, hind_l.eq_induced, induced_compose, hcomp]
    exact ιz.isClosedEmbedding.isInducing.eq_induced
  have hdim_le : topologicalKrullDim Vz ≤ topologicalKrullDim CS :=
    hf_ind.topologicalKrullDim_le
  have hVw_fin : topologicalKrullDim Vw ≠ ⊤ := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ]
    exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hC_lt : topologicalKrullDim CS < topologicalKrullDim Vw :=
    C.isClosed.topologicalKrullDim_lt hC_ne hVw_fin
  have hlt : topologicalKrullDim Vz < topologicalKrullDim Vw :=
    lt_of_le_of_lt hdim_le hC_lt
  rw [Scheme.topologicalKrullDim_eq_varietyDim κ, Scheme.topologicalKrullDim_eq_varietyDim κ] at hlt
  have hnat_lt : Vz.varietyDim κ < Vw.varietyDim κ := by exact_mod_cast hlt
  have hcard_z : (d : Cardinal) ≤ (Vz.varietyDim κ : Cardinal) := by
    rw [hdimz]; exact hge
  have hcard_w : (Vw.varietyDim κ : Cardinal) ≤ (d : Cardinal) := by
    rw [hdimw]; exact hbound w hw
  have hdz : d ≤ Vz.varietyDim κ := Nat.cast_le.mp hcard_z
  have hdw : Vw.varietyDim κ ≤ d := Nat.cast_le.mp hcard_w
  omega

/-- General Abhyankar transcendence-degree bound: if an integral `K°`-scheme `Z` has a ring
homomorphism `iF : Z.functionField →+* X.functionField` sending `K°` compatibly into `K`, then
every special-fiber point of `Z` has residue-field transcendence degree `≤ X.varietyDim K`. -/
theorem trdeg_le_of_functionField_hom (K : Type u) [NormedField K] [IsUltrametricDist K]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Z (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Z] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (iF : Z.functionField →+* X.functionField)
    (hiF : ∀ c : NormedField.valuationSubring K,
      iF (algebraMap (NormedField.valuationSubring K) Z.functionField c) =
        algebraMap K X.functionField (c : K))
    {w : Z} (hw : (Z ↘ Spec (.of (NormedField.valuationSubring K))) w =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    let _ := (specialFiberResidueFieldHom K Z hw).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (Z.residueField w) ≤ (X.varietyDim K : Cardinal) := by
  let R := NormedField.valuationSubring K
  let _ : Algebra (IsLocalRing.ResidueField R) (Z.residueField w) :=
    (specialFiberResidueFieldHom K Z hw).toAlgebra
  rw [Scheme.cast_varietyDim_eq_trdeg_functionField K]
  let iB : Z.presheaf.stalk w →+* X.functionField :=
    iF.comp (algebraMap (Z.presheaf.stalk w) Z.functionField)
  have hiB : Function.Injective iB :=
    iF.injective.comp (IsFractionRing.injective (Z.presheaf.stalk w) Z.functionField)
  have hL : ∀ c : R, iB (algebraMap R (Z.presheaf.stalk w) c) =
      algebraMap K X.functionField (c : K) := fun c ↦ by
    change iF (algebraMap (Z.presheaf.stalk w) Z.functionField
      (algebraMap R (Z.presheaf.stalk w) c)) = _
    rw [← IsScalarTower.algebraMap_apply R (Z.presheaf.stalk w) Z.functionField c]
    exact hiF c
  have hF : ∀ c : R,
      (Z.residue w).hom (algebraMap R (Z.presheaf.stalk w) c) =
        algebraMap (IsLocalRing.ResidueField R) (Z.residueField w) (IsLocalRing.residue R c) :=
    fun c ↦ by
      change (Z.residue w).hom (algebraMap R (Z.presheaf.stalk w) c) =
        specialFiberResidueFieldHom K Z hw (IsLocalRing.residue R c)
      rw [specialFiberResidueFieldHom_residue]
      rfl
  exact trdeg_le_of_valuationSubring R iB hiB (algebraMap R (Z.presheaf.stalk w)) hL
    (Z.residue w).hom Ideal.Quotient.mk_surjective hF

/-- Compatibility of `specialFiberResidueFieldHom` with a `K°`-morphism `f : Z ⟶ W`: residue field
transcendence degree over `κ(K°)` does not decrease along `f`. -/
theorem trdeg_le_of_hom_specialFiber (K : Type u) [NormedField K] [IsUltrametricDist K]
    {Z W : Scheme.{u}}
    [Scheme.Over Z (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over W (Spec (.of (NormedField.valuationSubring K)))]
    (f : Z ⟶ W)
    (hf_over : f ≫ (W ↘ Spec (.of (NormedField.valuationSubring K))) =
      Z ↘ Spec (.of (NormedField.valuationSubring K)))
    {z : Z}
    (hz : (Z ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hw : (W ↘ Spec (.of (NormedField.valuationSubring K))) (f z) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    (let _ := (specialFiberResidueFieldHom K W hw).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (W.residueField (f z))) ≤
    (let _ := (specialFiberResidueFieldHom K Z hz).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (Z.residueField z)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (W.residueField (f z)) := (specialFiberResidueFieldHom K W hw).toAlgebra
  let _ : Algebra κ (Z.residueField z) := (specialFiberResidueFieldHom K Z hz).toAlgebra
  have hcomm : ∀ a : κ,
      (f.residueFieldMap z).hom (algebraMap κ (W.residueField (f z)) a) =
        algebraMap κ (Z.residueField z) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (f.residueFieldMap z).hom
        (specialFiberResidueFieldHom K W hw (IsLocalRing.residue R c)) =
      specialFiberResidueFieldHom K Z hz (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue, specialFiberResidueFieldHom_residue]
    have _ : f.IsOver (Spec (.of R)) :=
      (Scheme.Hom.isOver_iff (f := f) (S := Spec (.of R))).mpr hf_over
    exact Scheme.Hom.residueFieldMap_algebraMap R f z c
  let φ : W.residueField (f z) →ₐ[κ] Z.residueField z :=
    { toRingHom := (f.residueFieldMap z).hom
      commutes' := hcomm }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (W.residueField (f z))
  have hind : AlgebraicIndependent κ (φ ∘ ((↑) : s → W.residueField (f z))) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    have hcomp : MvPolynomial.aeval (φ ∘ ((↑) : s → W.residueField (f z))) Q =
        φ (MvPolynomial.aeval ((↑) : s → W.residueField (f z)) Q) :=
      (MvPolynomial.comp_aeval_apply ((↑) : s → W.residueField (f z)) φ Q).symm
    rw [hcomp] at hQ
    exact (algebraicIndependent_iff.mp hs.1) Q
      ((map_eq_zero_iff φ.toRingHom φ.toRingHom.injective).mp hQ)
  rw [← hs.cardinalMk_eq_trdeg]
  exact hind.cardinalMk_le_trdeg

/-- For a proper model morphism `ψ : 𝒴 ⟶ 𝒳` extending a dominant `K`-morphism `φ : Y ⟶ X` of
equal dimension, the preimage of any top-dimensional special-fiber point `ξ ∈ 𝒳_s` is nonempty,
finite, and consists exclusively of maximal special-fiber points of top transcendence degree. -/
theorem preimage_maximal_and_finite (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    {jX : X ⟶ 𝒳} {jY : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (ψ : 𝒴 ⟶ 𝒳)
    (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jY ≫ ψ = φ ≫ jX)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htrdeg : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) :
    (ψ ⁻¹' {ξ}).Nonempty ∧
    (ψ ⁻¹' {ξ}).Finite ∧
    ∀ η ∈ ψ ⁻¹' {ξ},
      ∃ (hη : (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) η =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)),
        Maximal (fun z : 𝒴 ↦ (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) η ∧
        (let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
         Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
           (𝒴.residueField η) = (X.varietyDim K : Cardinal)) := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
  have _ : IsProper ψ := by
    have : IsProper (ψ ≫ (𝒳 ↘ Spec (.of R))) := by rw [hψ_over]; infer_instance
    exact IsProper.of_comp ψ (𝒳 ↘ Spec (.of R))
  have _ : IsOpenImmersion jX := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
  have hdom : IsDominant ψ := by
    have hj : IsDominant (φ ≫ jX) := inferInstance
    rw [← hcomm] at hj
    exact IsDominant.of_comp jY ψ
  have hsurj : Function.Surjective ψ := surjective_of_isProper_of_isDominant ψ
  have hne : (ψ ⁻¹' {ξ}).Nonempty := by
    obtain ⟨η, hη⟩ := hsurj ξ
    exact ⟨η, hη⟩
  have hpt : ∀ η ∈ ψ ⁻¹' {ξ},
      ∃ (hη : (𝒴 ↘ Spec (.of R)) η = IsLocalRing.closedPoint R),
        Maximal (fun z : 𝒴 ↦ (𝒴 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η ∧
        (let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
         Algebra.trdeg (IsLocalRing.ResidueField R) (𝒴.residueField η) =
           (X.varietyDim K : Cardinal)) := by
    intro η hη_eq
    have hψη : ψ η = ξ := hη_eq
    have hη : (𝒴 ↘ Spec (.of R)) η = IsLocalRing.closedPoint R := by
      rw [← hψ_over, Scheme.Hom.comp_apply, hψη, hξ]
    have hψξ : (𝒳 ↘ Spec (.of R)) (ψ η) = IsLocalRing.closedPoint R := by rw [hψη, hξ]
    have hle : (let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField R) (𝒴.residueField η)) ≤
          (X.varietyDim K : Cardinal) := by
      rw [← hdim]
      exact trdeg_residueField_le_varietyDim_of_model K h𝒴 hη
    have hge : (X.varietyDim K : Cardinal) ≤
        (let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
         Algebra.trdeg (IsLocalRing.ResidueField R) (𝒴.residueField η)) := by
      have h1 := trdeg_le_of_hom_specialFiber K ψ hψ_over hη hψξ
      have h2 : (let _ := (specialFiberResidueFieldHom K 𝒳 hψξ).toAlgebra
          Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳.residueField (ψ η))) =
            (X.varietyDim K : Cardinal) := by
        subst hψη; exact htrdeg
      exact h2 ▸ h1
    have heq : (let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField R) (𝒴.residueField η)) =
          (X.varietyDim K : Cardinal) := le_antisymm hle hge
    have hbound : ∀ w : 𝒴, (hw : (𝒴 ↘ Spec (.of R)) w = IsLocalRing.closedPoint R) →
        let _ := (specialFiberResidueFieldHom K 𝒴 hw).toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField R) (𝒴.residueField w) ≤
          (X.varietyDim K : Cardinal) := fun w hw ↦ by
      rw [← hdim]
      exact trdeg_residueField_le_varietyDim_of_model K h𝒴 hw
    have hmax := maximal_specialFiber_of_trdeg_ge K 𝒴 (X.varietyDim K) hbound hη hge
    exact ⟨hη, hmax, heq⟩
  have hfin : (ψ ⁻¹' {ξ}).Finite := by
    refine (finite_maximal_specialFiber K 𝒴).subset ?_
    intro η hη
    obtain ⟨h1, h2, _⟩ := hpt η hη
    exact ⟨h1, h2⟩
  exact ⟨hne, hfin, hpt⟩

/-! ### Part 4: Transcendence-Basis Polynomial Charts -/

private lemma residue_eq_zero_iff_mem_maximalIdeal {X : Scheme.{u}} (x : X)
    (s : X.presheaf.stalk x) :
    (X.residue x) s = 0 ↔ s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  change IsLocalRing.residue (X.presheaf.stalk x) s = 0 ↔ _
  exact IsLocalRing.residue_eq_zero_iff s

/-- The point `⟨gaussPrimeIdeal R d, _⟩` of `Spec (MvPolynomial (Fin d) R)` lies in the special
fiber over `closedPoint R` and its residue field has transcendence degree at least `d` over
`κ(R)`. -/
theorem trdeg_gaussPrimeIdeal_ge (K : Type u) [NormedField K] [IsUltrametricDist K] (d : ℕ) :
    let R := NormedField.valuationSubring K
    let A := MvPolynomial (Fin d) R
    let _ : Scheme.Over (Spec (.of A)) (Spec (.of R)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap R A))⟩
    let P₀ : Spec (.of A) := ⟨gaussPrimeIdeal R d, gaussPrimeIdeal_isPrime R d⟩
    ∃ hP₀ : (Spec (.of A) ↘ Spec (.of R)) P₀ = IsLocalRing.closedPoint R,
      (let _ := (specialFiberResidueFieldHom K (Spec (.of A)) hP₀).toAlgebra
       (d : Cardinal) ≤ Algebra.trdeg (IsLocalRing.ResidueField R)
         ((Spec (.of A)).residueField P₀)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let A := MvPolynomial (Fin d) R
  let _ : Scheme.Over (Spec (.of A)) (Spec (.of R)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R A))⟩
  let P₀ : Spec (.of A) := ⟨gaussPrimeIdeal R d, gaussPrimeIdeal_isPrime R d⟩
  have hP₀ : (Spec (.of A) ↘ Spec (.of R)) P₀ = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change (gaussPrimeIdeal R d).comap (algebraMap R A) = IsLocalRing.maximalIdeal R
    ext c
    change MvPolynomial.C c ∈ gaussPrimeIdeal R d ↔ c ∈ IsLocalRing.maximalIdeal R
    rw [mem_gaussPrimeIdeal_iff]
    constructor
    · intro h
      have h0 := h 0
      classical
      rw [MvPolynomial.coeff_C] at h0
      simpa using h0
    · intro hc m
      classical
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hc
      · exact Ideal.zero_mem _
  refine ⟨hP₀, ?_⟩
  let _ : Algebra κ ((Spec (.of A)).residueField P₀) :=
    (specialFiberResidueFieldHom K (Spec (.of A)) hP₀).toAlgebra
  let φ : A →+* (Spec (.of A)).residueField P₀ :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).presheaf.germ ⊤ P₀ trivial ≫ (Spec (.of A)).residue P₀).hom
  have hφ_ker : ∀ f : A, φ f = 0 ↔ f ∈ gaussPrimeIdeal R d := fun f ↦ by
    change ((Spec (.of A)).residue P₀)
      ((Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv f)) = 0 ↔ _
    rw [residue_eq_zero_iff_mem_maximalIdeal]
    let e := (Spec.stalkIso (.of A) P₀).commRingCatIsoToRingEquiv
    have hg : e ((Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv f)) =
        algebraMap A (Localization.AtPrime P₀.asIdeal) f := by
      have h := ConcreteCategory.congr_hom
        (Spec.germ_stalkMapIso_hom (R := .of A) (x := P₀))
        ((Scheme.ΓSpecIso (.of A)).inv f)
      refine h.trans ?_
      change algebraMap A (Localization.AtPrime P₀.asIdeal)
        (((Scheme.ΓSpecIso (.of A)).inv ≫ (Scheme.ΓSpecIso (.of A)).hom) f) = _
      rw [Iso.inv_hom_id]
      rfl
    have hm : (Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv f) ∈
        IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk P₀) ↔
        algebraMap A (Localization.AtPrime P₀.asIdeal) f ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P₀.asIdeal) := by
      rw [← hg, ← map_maximalIdeal_ringEquiv e]
      exact ⟨fun h ↦ Ideal.mem_map_of_mem e.toRingHom h, fun h ↦ by
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h
        exact e.injective hyx ▸ hy⟩
    rw [hm, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P₀.asIdeal)
      P₀.asIdeal f]
  have hφ_C : ∀ c : R, φ (MvPolynomial.C c) =
      algebraMap κ ((Spec (.of A)).residueField P₀) (IsLocalRing.residue R c) := fun c ↦ by
    change ((Spec (.of A)).residue P₀)
      ((Spec (.of A)).presheaf.germ ⊤ P₀ trivial
        ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A c))) =
      specialFiberResidueFieldHom K (Spec (.of A)) hP₀ (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) c
    change ((Spec (.of A)).residue P₀)
      ((Spec (.of A)).presheaf.germ ⊤ P₀ trivial
        ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A c))) =
      ((Spec (.of A)).residue P₀)
        (Scheme.baseRingToStalk R (Spec (.of A)) P₀ c)
    rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    congr 2
  have hind_fin : AlgebraicIndependent κ (fun i : Fin d ↦ φ (MvPolynomial.X i)) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    obtain ⟨P, hPQ⟩ := MvPolynomial.map_surjective (IsLocalRing.residue R)
      Ideal.Quotient.mk_surjective Q
    have hφP : φ P = 0 := by
      have heval : MvPolynomial.aeval (fun i : Fin d ↦ φ (MvPolynomial.X i))
          (MvPolynomial.map (IsLocalRing.residue R) P) = φ P := by
        rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
        have hcomp : (algebraMap κ ((Spec (.of A)).residueField P₀)).comp
            (IsLocalRing.residue R) = φ.comp MvPolynomial.C := by
          ext c; exact (hφ_C c).symm
        change MvPolynomial.eval₂ ((algebraMap κ _).comp (IsLocalRing.residue R))
          (fun i ↦ φ (MvPolynomial.X i)) P = φ P
        rw [hcomp, ← MvPolynomial.hom_eval₂]
        have hev : MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X P = P :=
          MvPolynomial.eval₂_eta P
        rw [hev]
      rw [← heval, hPQ]
      exact hQ
    have hPmem : P ∈ gaussPrimeIdeal R d := (hφ_ker P).mp hφP
    rw [← hPQ]
    ext m
    rw [MvPolynomial.coeff_map]
    change IsLocalRing.residue R (P.coeff m) = 0
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_gaussPrimeIdeal_iff R d P).mp hPmem m)
  have hind : AlgebraicIndependent κ (fun i : ULift.{u} (Fin d) ↦ φ (MvPolynomial.X i.down)) :=
    hind_fin.comp ULift.down ULift.down_injective
  have hcard := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at hcard
  exact hcard

private lemma open_germ_stalkIso_hom_appTop {X : Scheme.{u}} (V : X.Opens) {x : X} (hxV : x ∈ V)
    (s : Γ(X, ⊤)) :
    (V.stalkIso ⟨x, hxV⟩).hom
      (V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial (V.ι.appTop s)) =
      X.presheaf.germ ⊤ x trivial s := by
  have h1 : (V.stalkIso ⟨x, hxV⟩).inv (X.presheaf.germ ⊤ x trivial s) =
      V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial (V.ι.appTop s) := by
    rw [V.stalkIso_inv ⟨x, hxV⟩]
    exact germ_top_stalkMap_apply V.ι ⟨x, hxV⟩ s
  rw [← h1]
  exact ConcreteCategory.congr_hom (V.stalkIso ⟨x, hxV⟩).inv_hom_id _

private lemma germ_topIso_inv_res {X : Scheme.{u}} (V U : X.Opens) (hVU : V ≤ U)
    {x : X} (hxV : x ∈ V) (f : Γ(X, U)) :
    (V.stalkIso ⟨x, hxV⟩).hom
      (V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial
        (V.topIso.inv (X.presheaf.map (homOfLE hVU).op f))) =
      X.presheaf.germ U x (hVU hxV) f := by
  have hgs := ConcreteCategory.congr_hom (V.germ_stalkIso_hom ⟨x, hxV⟩ trivial)
    (V.topIso.inv (X.presheaf.map (homOfLE hVU).op f))
  change (V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial ≫ (V.stalkIso ⟨x, hxV⟩).hom) _ = _
  refine hgs.trans ?_
  have hcomp := ConcreteCategory.congr_hom
    (X.presheaf.germ_res (homOfLE V.ι_image_top.le) x ⟨⟨x, hxV⟩, trivial, rfl⟩)
    (X.presheaf.map (homOfLE hVU).op f)
  exact hcomp.trans (X.presheaf.germ_res_apply (homOfLE hVU) x hxV f)

private lemma eval_ker_iff_mem_toSpecΓ {X : Scheme.{u}} (V : X.Opens)
    {x : X} (hxV : x ∈ V) (s : Γ(V.toScheme, ⊤)) :
    (X.residue x) ((V.stalkIso ⟨x, hxV⟩).hom (V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial s)) = 0 ↔
      s ∈ (V.toScheme.toSpecΓ ⟨x, hxV⟩).asIdeal := by
  let W : Scheme.{u} := V.toScheme
  let y : W := ⟨x, hxV⟩
  have _ : IsLocalRing (W.presheaf.stalk y) := W.toLocallyRingedSpace.isLocalRing y
  rw [residue_eq_zero_iff_mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
  let e : W.presheaf.stalk y ≃+* X.presheaf.stalk x :=
    (V.stalkIso ⟨x, hxV⟩).commRingCatIsoToRingEquiv
  let a : W.presheaf.stalk y := W.presheaf.germ ⊤ y trivial s
  have hunit : IsUnit (e a) ↔ IsUnit a :=
    ⟨fun h ↦ by rw [← e.symm_apply_apply a]; exact h.map e.symm.toRingHom,
      fun h ↦ h.map e.toRingHom⟩
  have h1 : ¬ IsUnit (e a) ↔ ¬ IsUnit a := not_congr hunit
  have h2 : ¬ IsUnit a ↔ a ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk y) :=
    (IsLocalRing.mem_maximalIdeal a).symm
  exact h1.trans h2

private lemma toSpecΓ_comp_specMap_eq {U : Scheme.{u}} {R A : CommRingCat.{u}}
    (g : U ⟶ Spec R) (j : R ⟶ A) (φ : A ⟶ Γ(U, ⊤))
    (hcomp : j ≫ φ = (Scheme.ΓSpecIso R).inv ≫ g.appTop) :
    (U.toSpecΓ ≫ Spec.map φ) ≫ Spec.map j = g := by
  calc (U.toSpecΓ ≫ Spec.map φ) ≫ Spec.map j
      = U.toSpecΓ ≫ Spec.map (j ≫ φ) := by rw [Category.assoc, ← Spec.map_comp]
    _ = U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) := by rw [hcomp]
    _ = (U.toSpecΓ ≫ Spec.map g.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
        rw [Spec.map_comp, Category.assoc]
    _ = (g ≫ (Spec R).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
        rw [← Scheme.toSpecΓ_naturality]
    _ = g ≫ Spec.map (Scheme.ΓSpecIso R).hom ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
        rw [Category.assoc, SpecMap_ΓSpecIso_hom]
    _ = g := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- Given a point `ξ` in the special fiber of a `K°`-scheme `𝒳` whose residue field has
transcendence degree `d` over `κ(K°)`, there exist an affine open neighborhood `V ∋ ξ` and a
`K°`-morphism `α : V.toScheme ⟶ Spec (MvPolynomial (Fin d) K°)` mapping `⟨ξ, hξV⟩` to the Gauss
prime point `⟨gaussPrimeIdeal K° d, _⟩`. -/
theorem exists_affine_chart_mvPolynomial (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {d : ℕ}
    (htrdeg : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (d : Cardinal)) :
    let R := NormedField.valuationSubring K
    let A := MvPolynomial (Fin d) R
    ∃ (V : 𝒳.Opens) (_ : IsAffineOpen V) (hξV : ξ ∈ V)
      (α : V.toScheme ⟶ Spec (.of A)),
      α ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = V.ι ≫ (𝒳 ↘ Spec (.of R)) ∧
      α ⟨ξ, hξV⟩ = ⟨gaussPrimeIdeal R d, gaussPrimeIdeal_isPrime R d⟩ := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let A := MvPolynomial (Fin d) R
  let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒳.residueField ξ)
  have hcard : Cardinal.mk s = (d : Cardinal.{u}) := hs.cardinalMk_eq_trdeg.trans htrdeg
  have hcard_fin : Cardinal.mk (ULift.{u} (Fin d)) = Cardinal.mk s := by
    rw [hcard, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
  obtain ⟨eFin⟩ := Cardinal.eq.mp hcard_fin
  let t : Fin d → 𝒳.residueField ξ := fun i ↦ (eFin (ULift.up i)).1
  have hind : AlgebraicIndependent κ t :=
    hs.1.comp (fun i : Fin d ↦ eFin (ULift.up i))
      (eFin.injective.comp ULift.up_injective)
  have hstalk_ex : ∀ i : Fin d, ∃ (U : 𝒳.Opens) (hU : ξ ∈ U) (f : Γ(𝒳, U)),
      (𝒳.residue ξ) (𝒳.presheaf.germ U ξ hU f) = t i := fun i ↦ by
    obtain ⟨st, hst⟩ := Ideal.Quotient.mk_surjective (t i)
    obtain ⟨U, hU, f, hf⟩ := 𝒳.presheaf.exists_germ_eq st
    exact ⟨U, hU, f, by rw [hf]; exact hst⟩
  choose Ui hξi fi hfi using hstalk_ex
  let W : 𝒳.Opens := ⟨⋂ i : Fin d, (Ui i : Set 𝒳), isOpen_iInter_of_finite fun i ↦ (Ui i).isOpen⟩
  have hξW : ξ ∈ W := Set.mem_iInter.mpr hξi
  obtain ⟨V₀, hVaff, hξV, hVW⟩ :=
    (Opens.isBasis_iff_nbhd.mp 𝒳.isBasis_affineOpens) hξW
  let V : 𝒳.Opens := V₀
  let gi : Fin d → Γ(V.toScheme, ⊤) := fun i ↦
    V.topIso.inv (𝒳.presheaf.map (homOfLE (hVW.trans (Set.iInter_subset _ i))).op (fi i))
  let baseMap : R →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.ι ≫ (𝒳 ↘ Spec (.of R))).appTop).hom
  let φ : A →+* Γ(V.toScheme, ⊤) := MvPolynomial.eval₂Hom baseMap gi
  have _ : IsAffine V.toScheme := hVaff
  let α : V.toScheme ⟶ Spec (.of A) := V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  have hα_over : α ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      V.ι ≫ (𝒳 ↘ Spec (.of R)) := by
    refine toSpecΓ_comp_specMap_eq (V.ι ≫ (𝒳 ↘ Spec (.of R)))
      (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom φ) ?_
    ext c
    exact MvPolynomial.eval₂Hom_C baseMap gi c
  have hα_pt : α ⟨ξ, hξV⟩ = ⟨gaussPrimeIdeal R d, gaussPrimeIdeal_isPrime R d⟩ := by
    let ψ_eval : Γ(V.toScheme, ⊤) →+* 𝒳.residueField ξ :=
      (V.toScheme.presheaf.germ ⊤ ⟨ξ, hξV⟩ trivial ≫
        (V.stalkIso ⟨ξ, hξV⟩).hom ≫ 𝒳.residue ξ).hom
    have hψ_base : ∀ c : R, ψ_eval (baseMap c) =
        algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c) := fun c ↦ by
      change (𝒳.residue ξ) ((V.stalkIso ⟨ξ, hξV⟩).hom
          (V.toScheme.presheaf.germ ⊤ ⟨ξ, hξV⟩ trivial
            ((V.ι ≫ (𝒳 ↘ Spec (.of R))).appTop ((Scheme.ΓSpecIso (.of R)).inv c)))) =
        specialFiberResidueFieldHom K 𝒳 hξ (IsLocalRing.residue R c)
      rw [specialFiberResidueFieldHom_residue, Scheme.Hom.comp_appTop]
      change (𝒳.residue ξ) ((V.stalkIso ⟨ξ, hξV⟩).hom
          (V.toScheme.presheaf.germ ⊤ ⟨ξ, hξV⟩ trivial
            (V.ι.appTop ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c))))) = _
      rw [open_germ_stalkIso_hom_appTop V hξV,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
        Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    have hψ_gi : ∀ i : Fin d, ψ_eval (gi i) = t i := fun i ↦ by
      change (𝒳.residue ξ) ((V.stalkIso ⟨ξ, hξV⟩).hom
          (V.toScheme.presheaf.germ ⊤ ⟨ξ, hξV⟩ trivial (gi i))) = t i
      rw [germ_topIso_inv_res V (Ui i) (hVW.trans (Set.iInter_subset _ i)) hξV (fi i)]
      exact hfi i
    apply PrimeSpectrum.ext
    ext f
    have hmem : f ∈ (α ⟨ξ, hξV⟩).asIdeal ↔ ψ_eval (φ f) = 0 :=
      (eval_ker_iff_mem_toSpecΓ V hξV (φ f)).symm
    have heval : ψ_eval (φ f) =
        MvPolynomial.aeval t (MvPolynomial.map (IsLocalRing.residue R) f) := by
      change ψ_eval (MvPolynomial.eval₂ baseMap gi f) = _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
      have hc : ψ_eval.comp baseMap =
          (algebraMap κ (𝒳.residueField ξ)).comp (IsLocalRing.residue R) := by
        ext c; exact hψ_base c
      change MvPolynomial.eval₂ (ψ_eval.comp baseMap) (fun i ↦ ψ_eval (gi i)) f =
        MvPolynomial.eval₂ ((algebraMap κ (𝒳.residueField ξ)).comp (IsLocalRing.residue R)) t f
      rw [hc]
      congr 1; funext i; exact hψ_gi i
    refine hmem.trans ?_
    rw [heval]
    constructor
    · intro h0
      have hmap0 : MvPolynomial.map (IsLocalRing.residue R) f = 0 :=
        (algebraicIndependent_iff.mp hind) _ h0
      rw [mem_gaussPrimeIdeal_iff]
      intro m
      have hm0 := congrArg (fun p ↦ p.coeff m) hmap0
      rw [MvPolynomial.coeff_map] at hm0
      exact (IsLocalRing.residue_eq_zero_iff _).mp hm0
    · intro hf
      have hmap0 : MvPolynomial.map (IsLocalRing.residue R) f = 0 := by
        ext m
        rw [MvPolynomial.coeff_map]
        change IsLocalRing.residue R (f.coeff m) = 0
        exact (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_gaussPrimeIdeal_iff R d f).mp hf m)
      rw [hmap0, map_zero]
  exact ⟨V, hVaff, hξV, α, hα_over, hα_pt⟩

end AlgebraicGeometry.GraphCompactification
