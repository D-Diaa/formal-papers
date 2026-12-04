module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FunctionFieldSpreading
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataDomination
import PaperLib.AlgebraicGeometry.Scheme.Compactification.NagataSeparation
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.Extension
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Compactification.BaseChange
import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
import TauCeti.AlgebraicGeometry.Compactification.SourceIso
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Ideal.AffineBlowup

/-!
# Separation of Berkovich Points by Integral Proper Flat Models

Given an integral proper `K`-variety `X` over a nontrivially normed ultrametric field `K` and any
two distinct Berkovich points `p₁ ≠ p₂ ∈ X^{\mathrm{an}}` lying over the generic point of `X`, we
construct an integral proper flat model `(𝒳, j)` of `X` over `Spec K°` whose reduction centers
satisfy `reductionCenter h𝒳 p₁ ≠ reductionCenter h𝒳 p₂`.

The construction spreads `X` and a separating rational function `f ∈ K(X)` (`p₁(f) < 1 < p₂(f)`)
out to a Noetherian subring `R₀' ⊆ K°`, compactifies via Noetherian Nagata compactification,
adjoins a small nonzero `π ∈ K°`, extends and blows up the affine ideal `(b₁, b₂, π)` on an affine
chart around the common center (using `Scheme.IdealSheafData.exists_blowup_extension`), and takes
the dense replacement of the base change to `Spec K°`. Combining pairwise separating models via
`exists_common_integral_model` separates any finite set of generic Berkovich points on a single
dominating integral proper flat model.

## Main results

- `AlgebraicGeometry.exists_separating_model_of_pair`
- `AlgebraicGeometry.exists_separating_integral_model`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section ModelSeparation

/-! ### Part 1: Local Lifting, Uniqueness, and Function-Field Evaluation Helpers -/

/-- Any morphism from `Spec R` (for a local ring `R`) sending the closed point into an open `U`
factors through `U.ι`. -/
private lemma exists_lift_of_closedPoint_mem {R : Type u} [CommRing R] [IsLocalRing R]
    {Z : Scheme.{u}} (φ : Spec (.of R) ⟶ Z) {U : Z.Opens}
    (hmem : φ (IsLocalRing.closedPoint R) ∈ U) :
    ∃ ψ : Spec (.of R) ⟶ U.toScheme, ψ ≫ U.ι = φ := by
  have htop : φ ⁻¹ᵁ U = ⊤ := eq_top_iff.mpr fun x _ ↦
    (IsLocalRing.specializes_closedPoint x).mem_open (φ ⁻¹ᵁ U).isOpen hmem
  have _ : IsIso (φ ⁻¹ᵁ U).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using htop)
  exact ⟨inv (φ ⁻¹ᵁ U).ι ≫ (φ ∣_ U), by
    rw [Category.assoc, morphismRestrict_ι, IsIso.inv_hom_id_assoc]⟩

/-- Two morphisms `Spec p.valuationSubring ⟶ Z` into a separated scheme `Z` agree once they agree
on `Spec κ(p.point)`. -/
private lemma reductionLift_comp_ext {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 Z : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (_h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Z.IsSeparated] (p : X.BerkovichAnalytification K)
    {φ₁ φ₂ : Spec (.of p.valuationSubring) ⟶ Z}
    (hgen : Spec.map (CommRingCat.ofHom
        (algebraMap p.valuationSubring (X.residueField p.point))) ≫ φ₁ =
      Spec.map (CommRingCat.ofHom
        (algebraMap p.valuationSubring (X.residueField p.point))) ≫ φ₂) :
    φ₁ = φ₂ := by
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom
      (algebraMap p.valuationSubring (X.residueField p.point)))) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap
      (algebraMap p.valuationSubring (X.residueField p.point)))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    have hx0 : x = 0 := Subtype.ext (show (x : X.residueField p.point) = 0 from hx)
    rw [hx0]
    exact zero_mem _
  exact ext_of_isDominant
    (ι := Spec.map (CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))))
    hgen

/-- Extracting the ring hom `Γ(Xbar₀', V₀') →+* p.valuationSubring` induced by a valuation lift
landing in an affine open `V₀'`, and computing its composite to `κ(p.point)` via
`gbar'.functionFieldMap`. -/
private lemma lift_ringHom_of_closedPoint_mem_affine {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 Xbar₀' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Xbar₀']
    {j : X ⟶ 𝒳} (hMod : IsProperFlatModelOver K X 𝒳 j)
    {ψ : 𝒳 ⟶ Xbar₀'} {gbar' : X ⟶ Xbar₀'} [IsDominant gbar'] (hjψ : j ≫ ψ = gbar')
    {V₀' : Xbar₀'.Opens} (hV₀'_aff : IsAffineOpen V₀') [Nonempty V₀']
    (p : X.BerkovichAnalytification K) (hp : p.point = genericPoint X)
    (hmem : (reductionLift hMod p ≫ ψ) (IsLocalRing.closedPoint p.valuationSubring) ∈ V₀') :
    ∃ φ : Γ(Xbar₀', V₀') →+* p.valuationSubring,
      Spec.map (CommRingCat.ofHom φ) ≫ hV₀'_aff.fromSpec = reductionLift hMod p ≫ ψ ∧
      ∀ b : Γ(Xbar₀', V₀'), ((φ b : p.valuationSubring) : X.residueField p.point) =
        (X.residueFieldCongr hp.symm).hom ((X.residue (genericPoint X)).hom
          (gbar'.functionFieldMap (Xbar₀'.germToFunctionField V₀' b))) := by
  obtain ⟨ψV, hψV⟩ := exists_lift_of_closedPoint_mem (reductionLift hMod p ≫ ψ) hmem
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (ψV ≫ hV₀'_aff.isoSpec.hom)
  have hfac : Spec.map φ ≫ hV₀'_aff.fromSpec = reductionLift hMod p ≫ ψ := by
    rw [hφ, Category.assoc, hV₀'_aff.isoSpec_hom_fromSpec, hψV]
  have hgen_Spec : Spec.map (CommRingCat.ofHom
      ((algebraMap p.valuationSubring (X.residueField p.point)).comp φ.hom)) ≫
      hV₀'_aff.fromSpec = X.fromSpecResidueField p.point ≫ gbar' := by
    have h1 : Spec.map (CommRingCat.ofHom
          (algebraMap p.valuationSubring (X.residueField p.point))) ≫
        Spec.map φ ≫ hV₀'_aff.fromSpec = X.fromSpecResidueField p.point ≫ gbar' := by
      rw [hfac, ← Category.assoc, reductionLift_fac_left, Category.assoc, hjψ]
    rw [← Spec.map_comp_assoc] at h1
    exact h1
  have hgenV₀' : genericPoint Xbar₀' ∈ V₀' := by
    let x₀ : Spec (.of (X.residueField p.point)) := IsLocalRing.closedPoint (X.residueField p.point)
    have h1 : (Spec.map (CommRingCat.ofHom
        ((algebraMap p.valuationSubring (X.residueField p.point)).comp φ.hom)) ≫
        hV₀'_aff.fromSpec) x₀ ∈ V₀' := by
      rw [Scheme.Hom.comp_apply]
      exact hV₀'_aff.range_fromSpec.le ⟨_, rfl⟩
    rw [hgen_Spec, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hp,
      gbar'.genericPoint_eq_of_isDominant] at h1
    exact h1
  have hcomp_eq : CommRingCat.ofHom
      ((algebraMap p.valuationSubring (X.residueField p.point)).comp φ.hom) =
      Xbar₀'.germToFunctionField V₀' ≫ gbar'.functionFieldMap ≫
        X.residue (genericPoint X) ≫ (X.residueFieldCongr hp.symm).hom := by
    apply Spec.map_injective
    apply (cancel_mono hV₀'_aff.fromSpec).mp
    rw [hgen_Spec, Spec.map_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      Category.assoc]
    change X.fromSpecResidueField p.point ≫ gbar' =
      Spec.map (X.residueFieldCongr hp.symm).hom ≫
        Spec.map (X.residue (genericPoint X)) ≫ Spec.map gbar'.functionFieldMap ≫
        hV₀'_aff.fromSpecStalk hgenV₀'
    rw [hV₀'_aff.fromSpecStalk_eq_fromSpecStalk hgenV₀',
      gbar'.SpecMap_functionFieldMap_fromSpecStalk,
      ← Category.assoc (Spec.map (X.residue (genericPoint X))),
      ← Scheme.fromSpecResidueField,
      Scheme.residueFieldCongr_fromSpecResidueField_assoc]
  exact ⟨φ.hom, hfac, fun b ↦ ConcreteCategory.congr_hom hcomp_eq b⟩

/-! ### Part 2: Admissible Blowup Extension and Model Construction -/

/-- Extending the affine ideal `(b₁', b₂', π')` on `V₀' ⊆ Xbar₀'` to an ideal sheaf `J` on `Xbar₀'`
whose blowup is proper and an isomorphism over `U_K = p_bar'⁻¹(D(π₀))`. -/
private lemma exists_blowup_ideal_disjoint {R₀'' : Type u} [CommRing R₀'']
    {Xbar₀' : Scheme.{u}} [IsLocallyNoetherian Xbar₀']
    (p_bar' : Xbar₀' ⟶ Spec (.of R₀''))
    {V₀' : Xbar₀'.Opens} (hV₀'_aff : IsAffineOpen V₀')
    (b₁' b₂' : Γ(Xbar₀', V₀')) (π₀ : R₀'') :
    let π' : Γ(Xbar₀', V₀') := ((Scheme.ΓSpecIso (.of R₀'')).inv ≫ p_bar'.appLE ⊤ V₀' le_top) π₀
    let I₀ : Ideal Γ(Xbar₀', V₀') := Ideal.span ({b₁', b₂', π'} : Set Γ(Xbar₀', V₀'))
    let U_K : Xbar₀'.Opens := p_bar' ⁻¹ᵁ PrimeSpectrum.basicOpen π₀
    ∃ J : Xbar₀'.IdealSheafData,
      J.ideal ⟨V₀', hV₀'_aff⟩ = I₀ ∧
      IsProper J.blowupToBase ∧
      IsIso (J.blowupToBase ∣_ U_K) := by
  let B := Γ(Xbar₀', V₀')
  let π' : B := ((Scheme.ΓSpecIso (.of R₀'')).inv ≫ p_bar'.appLE ⊤ V₀' le_top) π₀
  let I₀ : Ideal B := Ideal.span ({b₁', b₂', π'} : Set B)
  let I_V : (Spec B).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I₀.map (Scheme.ΓSpecIso B).inv.hom)
  let U_K : Xbar₀'.Opens := p_bar' ⁻¹ᵁ PrimeSpectrum.basicOpen π₀
  have hdisj : Disjoint (hV₀'_aff.fromSpec ⁻¹' (U_K : Set Xbar₀'))
      (I_V.support : Set (Spec B)) := by
    refine Set.disjoint_left.mpr fun x hxU hxI ↦ ?_
    have hxπ : π₀ ∉ (p_bar' (hV₀'_aff.fromSpec x)).asIdeal := hxU
    have hπ'_mem : π' ∈ x.asIdeal := by
      have hxI' : x ∈ (Spec B).zeroLocus (U := ⊤) (I₀.map (Scheme.ΓSpecIso B).inv.hom) := hxI
      rw [Spec_zeroLocus] at hxI'
      exact hxI' (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
    obtain ⟨φV, hφV⟩ := Spec.map_surjective (hV₀'_aff.fromSpec ≫ p_bar')
    have hφV_eq : φV = (Scheme.ΓSpecIso (.of R₀'')).inv ≫ p_bar'.appLE ⊤ V₀' le_top := by
      have hpre : (⊤ : (Spec B).Opens) ≤ hV₀'_aff.fromSpec ⁻¹ᵁ V₀' :=
        fun x _ ↦ (Set.ext_iff.mp hV₀'_aff.range_fromSpec _).mp ⟨x, rfl⟩
      have hfrom_le : hV₀'_aff.fromSpec.appLE V₀' ⊤ hpre = (Scheme.ΓSpecIso B).inv := by
        dsimp only [Scheme.Hom.appLE]
        rw [hV₀'_aff.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
        have hid : ∀ f : (op (⊤ : (Spec B).Opens)) ⟶ op ⊤,
            (Spec B).presheaf.map f = 𝟙 _ := fun f ↦ by
          rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
        rw [hid, Category.comp_id]
      have hcomp_app : (hV₀'_aff.fromSpec ≫ p_bar').appTop =
          p_bar'.appLE ⊤ V₀' le_top ≫ (Scheme.ΓSpecIso B).inv := by
        have h1 := Scheme.Hom.appLE_comp_appLE hV₀'_aff.fromSpec p_bar' ⊤ V₀' ⊤ le_top hpre
        rw [hfrom_le] at h1
        rw [h1]
        simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
        rfl
      have hnat := (Scheme.ΓSpecIso_inv_naturality φV).symm
      rw [hφV, hcomp_app, ← Category.assoc] at hnat
      exact (cancel_mono (Scheme.ΓSpecIso B).inv).mp hnat.symm
    have hcomap : (p_bar' (hV₀'_aff.fromSpec x)).asIdeal = Ideal.comap φV.hom x.asIdeal := by
      have h1 : p_bar' (hV₀'_aff.fromSpec x) = (Spec.map φV) x := by
        rw [← Scheme.Hom.comp_apply, ← hφV]
      rw [h1]
      rfl
    apply hxπ
    rw [hcomap, Ideal.mem_comap, hφV_eq]
    exact hπ'_mem
  have _ : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V₀', hV₀'_aff⟩
  have _ : NoetherianSpace (Spec B) := inferInstance
  have _ : QuasiCompact hV₀'_aff.fromSpec := quasiCompact_of_noetherianSpace_source _
  obtain ⟨J, _, hJ_comap, _, hJ_prop, _, hIso_UK⟩ :=
    I_V.exists_blowup_extension hV₀'_aff.fromSpec U_K hdisj
  have hJ_ideal : J.ideal ⟨V₀', hV₀'_aff⟩ = I₀ := by
    rw [J.comap_fromSpec_eq_ofIdealTop hV₀'_aff] at hJ_comap
    have h1 := congrArg (fun K : (Spec B).IdealSheafData ↦
      K.ideal ⟨⊤, isAffineOpen_top _⟩) hJ_comap
    simp only [I_V, Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
      (Spec B).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id] at h1
    have hinv_map := congrArg (Ideal.map (Scheme.ΓSpecIso B).hom.hom) h1
    rw [Ideal.map_map, Ideal.map_map] at hinv_map
    have hid : (Scheme.ΓSpecIso B).hom.hom.comp (Scheme.ΓSpecIso B).inv.hom = RingHom.id B := by
      ext a
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso B).inv_hom_id a
    rw [hid, Ideal.map_id, Ideal.map_id] at hinv_map
    exact hinv_map
  exact ⟨J, hJ_ideal, hJ_prop, hIso_UK⟩

/-- Given a proper blowup `J.blowupToBase : J.blowup ⟶ Xbar₀'` that is an isomorphism over `U_K`,
where `gbar' : X ⟶ Xbar₀'` lands in `U_base = q_bar⁻¹(j₁(X₁')) ∩ U_K`, construct the integral
proper flat model `(𝒳, j)` over `Spec K°` with map `ψ_Bl : 𝒳 ⟶ J.blowup` such that
`j ≫ ψ_Bl ≫ J.blowupToBase = gbar'`. -/
private lemma exists_blowup_model_from_ideal {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X X₁' Xbar₀ Xbar₀' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {R₀' R₀'' : Subring (NormedField.valuationSubring K)} (hle'' : R₀' ≤ R₀'')
    [IsNoetherianRing R₀'']
    {f₀' : X₁' ⟶ Spec (.of R₀')} {g' : X ⟶ X₁'}
    (hpb' : IsPullback g' ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      f₀' (Spec.map (CommRingCat.ofHom R₀'.subtype)))
    {j₁ : X₁' ⟶ Xbar₀} [IsOpenImmersion j₁] {p_bar : Xbar₀ ⟶ Spec (.of R₀')}
    (hj₁p : j₁ ≫ p_bar = f₀')
    {ι'' : Xbar₀' ⟶ pullback p_bar (Spec.map (CommRingCat.ofHom (Subring.inclusion hle'')))}
    [Mono ι'']
    {gbar' : X ⟶ Xbar₀'}
    (hgbar'_q : gbar' ≫ ι'' ≫ pullback.fst p_bar _ = g' ≫ j₁)
    (hgbar'_p : gbar' ≫ ι'' ≫ pullback.snd p_bar _ =
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) ≫
        Spec.map (CommRingCat.ofHom R₀''.subtype))
    [IsProper (ι'' ≫ pullback.snd p_bar (Spec.map (CommRingCat.ofHom (Subring.inclusion hle''))))]
    (J : Xbar₀'.IdealSheafData) [IsProper J.blowupToBase]
    {U_K : Xbar₀'.Opens} (hIso_UK : IsIso (J.blowupToBase ∣_ U_K))
    (hgbar'_UK : ∀ x : X, gbar' x ∈ U_K) :
    let R := NormedField.valuationSubring K
    ∃ (𝒳 : Scheme.{u}) (_ : Scheme.Over 𝒳 (Spec (.of R))) (_ : IsIntegral 𝒳)
      (j : X ⟶ 𝒳) (_ : IsProperFlatModelOver K X 𝒳 j) (ψ_Bl : 𝒳 ⟶ J.blowup),
      j ≫ ψ_Bl ≫ J.blowupToBase = gbar' := by
  let R := NormedField.valuationSubring K
  let i₀' : Spec (.of R) ⟶ Spec (.of R₀') := Spec.map (CommRingCat.ofHom R₀'.subtype)
  let i₀'' : Spec (.of R) ⟶ Spec (.of R₀'') := Spec.map (CommRingCat.ofHom R₀''.subtype)
  let i₁₂ : Spec (.of R₀'') ⟶ Spec (.of R₀') :=
    Spec.map (CommRingCat.ofHom (Subring.inclusion hle''))
  have hi_comp'' : i₀'' ≫ i₁₂ = i₀' := by
    dsimp only [i₀'', i₁₂, i₀']
    rw [← Spec.map_comp]
    congr 1
  let p_bar' : Xbar₀' ⟶ Spec (.of R₀'') := ι'' ≫ pullback.snd p_bar i₁₂
  let q_bar : Xbar₀' ⟶ Xbar₀ := ι'' ≫ pullback.fst p_bar i₁₂
  let U'' : Xbar₀'.Opens := q_bar ⁻¹ᵁ j₁.opensRange
  let U_base : Xbar₀'.Opens := U'' ⊓ U_K
  have hgbar'_mem : ∀ x : X, gbar' x ∈ U_base := fun x ↦ by
    refine ⟨?_, hgbar'_UK x⟩
    change q_bar (gbar' x) ∈ j₁.opensRange
    rw [← Scheme.Hom.comp_apply, hgbar'_q, Scheme.Hom.comp_apply]
    exact ⟨g' x, rfl⟩
  have htop_Ubase : gbar' ⁻¹ᵁ U_base = ⊤ := eq_top_iff.mpr fun x _ ↦ hgbar'_mem x
  have _ : IsIso (gbar' ⁻¹ᵁ U_base).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using htop_Ubase)
  let g_Ubase : X ⟶ U_base.toScheme := inv (gbar' ⁻¹ᵁ U_base).ι ≫ (gbar' ∣_ U_base)
  have hgUbase_ι : g_Ubase ≫ U_base.ι = gbar' := by
    dsimp only [g_Ubase]
    rw [Category.assoc, morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hpb_Ubase : IsPullback g_Ubase
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      (U_base.ι ≫ p_bar') i₀'' := by
    let P₁' := pullback f₀' i₁₂
    have hpbP₁' : IsPullback
        (pullback.lift g' (((X ↘ Spec (.of K)) ≫
          NormedField.specValuationSubringMap K) ≫ i₀'')
          (by rw [Category.assoc, hi_comp'']; exact hpb'.w))
        ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
        (pullback.snd f₀' i₁₂) i₀'' := by
      refine IsPullback.of_right (h₁₂ := pullback.fst f₀' i₁₂) (h₂₂ := i₁₂) ?_
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f₀' i₁₂)
      simpa only [pullback.lift_fst, hi_comp''] using hpb'
    let ιU : U_base.toScheme ⟶ P₁' :=
      pullback.lift
        (Xbar₀'.homOfLE (inf_le_left : U_base ≤ U'') ≫ (q_bar ∣_ j₁.opensRange) ≫
          j₁.isoOpensRange.inv)
        (U_base.ι ≫ p_bar')
        (by
          rw [Category.assoc, Category.assoc, ← hj₁p, ← Category.assoc j₁.isoOpensRange.inv,
            Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι_assoc,
            Scheme.homOfLE_ι_assoc]
          dsimp only [q_bar, p_bar']
          simp only [Category.assoc, pullback.condition])
    have hιU_comp : ιU ≫ pullback.map f₀' i₁₂ p_bar i₁₂ j₁ (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hj₁p]) (by simp) = U_base.ι ≫ ι'' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
          morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
        rfl
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
        rfl
    have _ : Mono ιU := by
      have hmono : Mono (U_base.ι ≫ ι'') := mono_comp _ _
      rw [← hιU_comp] at hmono
      exact @mono_of_mono _ _ _ _ _ ιU _ hmono
    have hg_fac : g_Ubase ≫ ιU = pullback.lift g' (((X ↘ Spec (.of K)) ≫
        NormedField.specValuationSubringMap K) ≫ i₀'')
        (by rw [Category.assoc, hi_comp'']; exact hpb'.w) := by
      apply pullback.hom_ext
      · apply (cancel_mono j₁).mp
        dsimp only [ιU]
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc,
          Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι,
          Scheme.homOfLE_ι_assoc]
        change (g_Ubase ≫ U_base.ι) ≫ q_bar = _
        rw [hgUbase_ι, pullback.lift_fst]
        exact hgbar'_q
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc g_Ubase, hgUbase_ι,
          pullback.lift_snd]
        exact hgbar'_p
    have hsnd : ιU ≫ pullback.snd f₀' i₁₂ = U_base.ι ≫ p_bar' := pullback.lift_snd _ _ _
    rw [← hsnd]
    exact isPullback_of_mono_fac hpbP₁' g_Ubase hg_fac
  have hIso_Ubase : IsIso (J.blowupToBase ∣_ U_base) :=
    (MorphismProperty.isomorphisms.iff _).mp
      (IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
        ((MorphismProperty.isomorphisms.iff _).mpr hIso_UK) inf_le_right)
  let j_Bl : U_base.toScheme ⟶ J.blowup :=
    inv (J.blowupToBase ∣_ U_base) ≫ (J.blowupToBase ⁻¹ᵁ U_base).ι
  have _ : IsOpenImmersion j_Bl := IsOpenImmersion.comp _ _
  have _ : IsLocallyNoetherian Xbar₀' := LocallyOfFiniteType.isLocallyNoetherian p_bar'
  have _ : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian J.blowupToBase
  have _ : CompactSpace J.blowup :=
    QuasiCompact.compactSpace_of_compactSpace (J.blowupToBase ≫ p_bar')
  have _ : IsNoetherian J.blowup := {}
  have _ : NoetherianSpace U_base.toScheme := by
    have _ : CompactSpace Xbar₀' := QuasiCompact.compactSpace_of_compactSpace p_bar'
    have _ : IsNoetherian Xbar₀' := {}
    have _ : NoetherianSpace Xbar₀' := inferInstance
    exact (noetherianSpace_set_iff (U_base : Set Xbar₀')).mpr fun t _ ↦ NoetherianSpace.isCompact t
  have _ : J.blowup.IsSeparated :=
    Scheme.IsSeparated.of_isSeparated (J.blowupToBase ≫ p_bar')
  have _ : QuasiCompact j_Bl := quasiCompact_of_noetherianSpace_source j_Bl
  have hjBl_comp : j_Bl ≫ J.blowupToBase = U_base.ι := by
    dsimp only [j_Bl]
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let C_Bl : TauCeti.Compactification (U_base.ι ≫ p_bar') :=
    TauCeti.Compactification.ofHom j_Bl (J.blowupToBase ≫ p_bar')
      (by rw [← Category.assoc, hjBl_comp])
  let C_Bl_R := (C_Bl.baseChange i₀'').precomp hpb_Ubase.isoPullback.hom
    hpb_Ubase.isoPullback_hom_snd
  let E_Bl := TauCeti.Compactification.denseReplacement C_Bl_R
  let 𝒳 : Scheme.{u} := E_Bl.obj.Xbar
  let _ : Scheme.Over 𝒳 (Spec (.of R)) := ⟨E_Bl.obj.p⟩
  obtain ⟨hInt, hMod⟩ := gp_isProperFlatModelOver_of_denseCompactification K E_Bl
  let j : X ⟶ 𝒳 := E_Bl.obj.j
  let ψ_Bl : 𝒳 ⟶ J.blowup := C_Bl_R.j.imageι ≫ pullback.fst (J.blowupToBase ≫ p_bar') i₀''
  have hjψ : j ≫ ψ_Bl = g_Ubase ≫ j_Bl := by
    dsimp only [j, ψ_Bl, E_Bl, C_Bl_R]
    rw [TauCeti.Compactification.denseReplacement_j, ← Category.assoc, Scheme.Hom.toImage_imageι]
    change hpb_Ubase.isoPullback.hom ≫ (C_Bl.baseChange i₀'').j ≫
      pullback.fst (J.blowupToBase ≫ p_bar') i₀'' = g_Ubase ≫ j_Bl
    rw [TauCeti.Compactification.baseChange_j_fst, hpb_Ubase.isoPullback_hom_fst_assoc]
  have hjψ_base : j ≫ ψ_Bl ≫ J.blowupToBase = gbar' := by
    rw [← Category.assoc, hjψ, Category.assoc, hjBl_comp, hgUbase_ι]
  exact ⟨𝒳, ⟨E_Bl.obj.p⟩, hInt, j, hMod, ψ_Bl, hjψ_base⟩

/-! ### Part 3: Pairwise Separation via Admissible Blowup -/

/-- **Pairwise separation of generic Berkovich points by an integral proper flat model.**
Given two distinct Berkovich points `p₁ ≠ p₂ ∈ X^{\mathrm{an}}` both lying over `genericPoint X`,
there exists an integral proper flat model `(𝒳, j)` of `X` over `Spec K°` on which
`reductionCenter h𝒳 p₁ ≠ reductionCenter h𝒳 p₂`. -/
theorem exists_separating_model_of_pair (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {p₁ p₂ : X.BerkovichAnalytification K} (hne : p₁ ≠ p₂)
    (h₁ : p₁.point = genericPoint X) (h₂ : p₂.point = genericPoint X) :
    ∃ (𝒳 : Scheme.{u})
      (_ : Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳) (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j),
      reductionCenter h𝒳 p₁ ≠ reductionCenter h𝒳 p₂ := by
  let R := NormedField.valuationSubring K
  let v₁ : MulRingSeminorm X.functionField :=
    p₁.seminorm.comp (((X.residueFieldCongr h₁.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  let v₂ : MulRingSeminorm X.functionField :=
    p₂.seminorm.comp (((X.residueFieldCongr h₂.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  -- Step 1: Separating rational function `f ∈ K(X)` with `v₁(f) < 1 < v₂(f)`, spread out to `R₀'`.
  obtain ⟨f, hf0, hv₁f, hv₂f⟩ := exists_functionField_lt_one_lt hne h₁ h₂
  obtain ⟨R₀', _, X₁', _, f₀', _, _, _, g', _, hpb', f₁, hgf₁⟩ :=
    exists_spreadingOut_with_functionField_elem K f
  -- Step 2: Compactify `X₁' ⟶ Spec R₀'` via Noetherian Nagata compactification.
  obtain ⟨C₀⟩ := exists_denseCompactification_of_isIntegral_isNoetherian f₀'
  let Xbar₀ : Scheme.{u} := C₀.obj.Xbar
  let j₁ : X₁' ⟶ Xbar₀ := C₀.obj.j
  let p_bar : Xbar₀ ⟶ Spec (.of R₀') := C₀.obj.p
  have _ : IsIntegral Xbar₀ := isIntegral_of_isSchemeTheoreticallyDominant j₁
  have _ : IsProper p_bar := inferInstance
  have _ : Xbar₀.IsSeparated := Scheme.IsSeparated.of_isSeparated p_bar
  let i₀' : Spec (.of R) ⟶ Spec (.of R₀') := Spec.map (CommRingCat.ofHom R₀'.subtype)
  let C₁ := (C₀.obj.baseChange i₀').precomp hpb'.isoPullback.hom hpb'.isoPullback_hom_snd
  let E₀ := TauCeti.Compactification.denseReplacement C₁
  let 𝒳₀ : Scheme.{u} := E₀.obj.Xbar
  let _ : Scheme.Over 𝒳₀ (Spec (.of R)) := ⟨E₀.obj.p⟩
  obtain ⟨hInt₀, hMod₀⟩ := gp_isProperFlatModelOver_of_denseCompactification K E₀
  let j₀ : X ⟶ 𝒳₀ := E₀.obj.j
  let ψ₀ : 𝒳₀ ⟶ Xbar₀ := C₁.j.imageι ≫ pullback.fst p_bar i₀'
  have hj₀ψ₀ : j₀ ≫ ψ₀ = g' ≫ j₁ := by
    dsimp only [j₀, ψ₀, E₀, C₁]
    rw [TauCeti.Compactification.denseReplacement_j, ← Category.assoc, Scheme.Hom.toImage_imageι]
    change hpb'.isoPullback.hom ≫ (C₀.obj.baseChange i₀').j ≫ pullback.fst p_bar i₀' = g' ≫ j₁
    rw [TauCeti.Compactification.baseChange_j_fst, hpb'.isoPullback_hom_fst_assoc]
  let ξ₁ : Xbar₀ := ψ₀ (reductionCenter hMod₀ p₁)
  let ξ₂ : Xbar₀ := ψ₀ (reductionCenter hMod₀ p₂)
  by_cases hξ_ne : ξ₁ ≠ ξ₂
  · exact ⟨𝒳₀, ⟨E₀.obj.p⟩, hInt₀, j₀, hMod₀, fun h ↦ hξ_ne (congrArg ψ₀ h)⟩
  -- Step 3: `ξ₁ = ξ₂ = ξ₀` in `Xbar₀`. Write `f_bar = b₁ / b₂` on an affine chart `V₀ ∋ ξ₀`.
  push Not at hξ_ne
  let ξ₀ : Xbar₀ := ξ₁
  obtain ⟨_, ⟨V₀_raw, hV₀_raw, rfl⟩, hξ₀V₀, -⟩ :=
    (Scheme.isBasis_affineOpens Xbar₀).exists_subset_of_mem_open (Set.mem_univ ξ₀) isOpen_univ
  let V₀ : Xbar₀.Opens := V₀_raw
  have hV₀ : IsAffineOpen V₀ := hV₀_raw
  have _ : Nonempty V₀ := ⟨⟨ξ₀, hξ₀V₀⟩⟩
  have _ : IsFractionRing Γ(Xbar₀, V₀) Xbar₀.functionField :=
    functionField_isFractionRing_of_isAffineOpen Xbar₀ V₀ hV₀
  have _ : IsIso j₁.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j₁
  let f_bar : Xbar₀.functionField := (asIso j₁.functionFieldMap).inv f₁
  have hgf_bar : (g' ≫ j₁).functionFieldMap f_bar = f := by
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    have hinv : j₁.functionFieldMap f_bar = f₁ :=
      ConcreteCategory.congr_hom (asIso j₁.functionFieldMap).inv_hom_id f₁
    rw [hinv, hgf₁]
  obtain ⟨⟨b₁, b₂⟩, hf_bar_eq⟩ := IsLocalization.surj (nonZeroDivisors Γ(Xbar₀, V₀)) f_bar
  have hb₂_ne : (Xbar₀.germToFunctionField V₀ b₂.1 : Xbar₀.functionField) ≠ 0 := by
    have h0 : b₂.1 ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    exact fun h ↦ h0 (Xbar₀.germToFunctionField_injective V₀ (h.trans (map_zero _).symm))
  have hf_bar_div : f_bar =
      Xbar₀.germToFunctionField V₀ b₁ / Xbar₀.germToFunctionField V₀ b₂.1 :=
    (eq_div_iff hb₂_ne).mpr hf_bar_eq
  let val₁ : X.functionField := (g' ≫ j₁).functionFieldMap (Xbar₀.germToFunctionField V₀ b₁)
  let val₂ : X.functionField := (g' ≫ j₁).functionFieldMap (Xbar₀.germToFunctionField V₀ b₂.1)
  have hval₁0 : val₁ ≠ 0 := by
    intro h0
    have hf_zero : f = 0 := by
      rw [← hgf_bar, hf_bar_div, map_div₀]
      change val₁ / val₂ = 0
      rw [h0, zero_div]
    exact hf0 hf_zero
  have hv₂b₁_pos : 0 < v₂ val₁ := by
    have hmul : v₂ val₁ * v₂ val₁⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hval₁0, map_one]
    have hne0 : v₂ val₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact lt_of_le_of_ne (apply_nonneg v₂ val₁) hne0.symm
  -- Step 4: Pick nonzero `π ∈ K°` with `‖π‖ < min(1, v₂ val₁)` and adjoin `π` to `R₀'`.
  obtain ⟨x_K, hx_K1⟩ := NormedField.exists_one_lt_norm K
  have hx_K0 : x_K ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_K1; linarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (min (1 : ℝ) (v₂ val₁)) := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (min (1 / 2 : ℝ) (min (1 : ℝ) (v₂ val₁)))⁻¹ hx_K1
  have hnorm_inv_pow : ‖(x_K⁻¹) ^ m‖ < min (1 / 2 : ℝ) (min (1 : ℝ) (v₂ val₁)) := by
    rw [norm_pow, norm_inv, inv_pow]
    exact (inv_lt_comm₀ hmin_pos (pow_pos (by linarith : 0 < ‖x_K‖) m)).mp hm
  have hπ_le : ‖(x_K⁻¹) ^ m‖ ≤ 1 :=
    (hnorm_inv_pow.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  let π : R := ⟨(x_K⁻¹) ^ m, hπ_le⟩
  have hπ_ne : (π : K) ≠ 0 := pow_ne_zero m (inv_ne_zero hx_K0)
  have hπ_lt_v₂ : ‖(π : K)‖ < v₂ val₁ :=
    hnorm_inv_pow.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hle'', hπ_mem, _⟩ := isNoetherianRing_closure_union_finset R₀' ({π} : Finset R)
  let R₀'' : Subring R := Subring.closure ((R₀' : Set R) ∪ (({π} : Finset R) : Set R))
  let π₀ : R₀'' := ⟨π, hπ_mem (by simp)⟩
  let i₀'' : Spec (.of R) ⟶ Spec (.of R₀'') := Spec.map (CommRingCat.ofHom R₀''.subtype)
  let i₁₂ : Spec (.of R₀'') ⟶ Spec (.of R₀') :=
    Spec.map (CommRingCat.ofHom (Subring.inclusion hle''))
  have hi_comp'' : i₀'' ≫ i₁₂ = i₀' := by
    dsimp only [i₀'', i₁₂, i₀']
    rw [← Spec.map_comp]
    congr 1
  let Pbar := pullback p_bar i₁₂
  let gbarP : X ⟶ Pbar := pullback.lift (g' ≫ j₁)
    (((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) ≫ i₀'')
    (by rw [Category.assoc, C₀.obj.obj.ι_π, Category.assoc, hi_comp'']; exact hpb'.w)
  have _ : IsProper (pullback.snd p_bar i₁₂) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have _ : Pbar.IsSeparated := Scheme.IsSeparated.of_isSeparated (pullback.snd p_bar i₁₂)
  have _ : QuasiCompact gbarP := quasiCompact_of_compactSpace gbarP
  let Xbar₀' : Scheme.{u} := gbarP.image
  let ι'' : Xbar₀' ⟶ Pbar := gbarP.imageι
  let gbar' : X ⟶ Xbar₀' := gbarP.toImage
  let p_bar' : Xbar₀' ⟶ Spec (.of R₀'') := ι'' ≫ pullback.snd p_bar i₁₂
  let q_bar : Xbar₀' ⟶ Xbar₀ := ι'' ≫ pullback.fst p_bar i₁₂
  have _ : IsIntegral Xbar₀' := isIntegral_of_isSchemeTheoreticallyDominant gbar'
  have _ : IsProper p_bar' := inferInstance
  have _ : IsLocallyNoetherian Xbar₀' := LocallyOfFiniteType.isLocallyNoetherian p_bar'
  have _ : Xbar₀'.IsSeparated := Scheme.IsSeparated.of_isSeparated p_bar'
  have _ : QuasiCompact gbar' := quasiCompact_of_compactSpace gbar'
  have _ : IsDominant gbar' := inferInstance
  have hgbar'_q : gbar' ≫ q_bar = g' ≫ j₁ := by
    dsimp only [q_bar]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, pullback.lift_fst]
  have hgbar'_p : gbar' ≫ p_bar' =
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) ≫ i₀'' := by
    dsimp only [p_bar']
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, pullback.lift_snd]
  have _ : IsDominant q_bar := by
    have hdom_comp : IsDominant (gbar' ≫ q_bar) := by rw [hgbar'_q]; infer_instance
    exact PaperLib.AlgebraicGeometry.isDominant_of_comp_left gbar' q_bar
  -- Step 5: Affine open `V₀' = q_bar⁻¹(V₀)`, ideal `I₀ = (b₁', b₂', π')`, and blowup model `𝒳`.
  let V₀' : Xbar₀'.Opens := q_bar ⁻¹ᵁ V₀
  have hV₀'_aff : IsAffineOpen V₀' := by
    have haff1 : IsAffineOpen (pullback.fst p_bar i₁₂ ⁻¹ᵁ V₀) := by
      have _ : IsAffine (Spec (.of R₀'')) := inferInstance
      have _ : IsAffine (Spec (.of R₀')) := inferInstance
      have hpbV2 : IsPullback (pullback.fst p_bar i₁₂ ∣_ V₀)
          ((pullback.fst p_bar i₁₂ ⁻¹ᵁ V₀).ι ≫ pullback.snd p_bar i₁₂)
          (V₀.ι ≫ p_bar) i₁₂ :=
        (isPullback_morphismRestrict (pullback.fst p_bar i₁₂) V₀).paste_vert
          (IsPullback.of_hasPullback p_bar i₁₂)
      have _ : IsAffine V₀.toScheme := hV₀
      have _ : IsAffine (pullback (V₀.ι ≫ p_bar) i₁₂) := inferInstance
      exact IsAffine.of_isIso hpbV2.isoPullback.hom
    change IsAffineOpen (ι'' ⁻¹ᵁ (pullback.fst p_bar i₁₂ ⁻¹ᵁ V₀))
    exact haff1.preimage ι''
  let B := Γ(Xbar₀', V₀')
  let b₁' : B := q_bar.appLE V₀ V₀' le_rfl b₁
  let b₂' : B := q_bar.appLE V₀ V₀' le_rfl b₂.1
  let π' : B := ((Scheme.ΓSpecIso (.of R₀'')).inv ≫ p_bar'.appLE ⊤ V₀' le_top) π₀
  let U_K : Xbar₀'.Opens := p_bar' ⁻¹ᵁ PrimeSpectrum.basicOpen π₀
  obtain ⟨J, hJ_ideal, _, hIso_UK⟩ := exists_blowup_ideal_disjoint p_bar' hV₀'_aff b₁' b₂' π₀
  have hgbar'_UK : ∀ x : X, gbar' x ∈ U_K := fun x ↦ by
    change π₀ ∉ (p_bar' (gbar' x)).asIdeal
    rw [← Scheme.Hom.comp_apply, hgbar'_p]
    change π₀ ∉ (PrimeSpectrum.comap R₀''.subtype
      (PrimeSpectrum.comap R.subtype ((X ↘ Spec (.of K)) x))).asIdeal
    intro hmem
    have hmemK : (π : K) ∈ ((X ↘ Spec (.of K)) x).asIdeal := hmem
    have hbot : ((X ↘ Spec (.of K)) x).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right ((X ↘ Spec (.of K)) x).isPrime.ne_top
    rw [hbot] at hmemK
    exact hπ_ne hmemK
  obtain ⟨𝒳, hOv𝒳, hInt𝒳, j, hMod, ψ_Bl, hjψ_base⟩ :=
    exists_blowup_model_from_ideal hle'' hpb' C₀.obj.obj.ι_π hgbar'_q hgbar'_p J hIso_UK hgbar'_UK
  have _ : J.blowup.IsSeparated := Scheme.IsSeparated.of_isSeparated (J.blowupToBase ≫ p_bar')
  -- Step 6: Show `reductionCenter hMod p₁ ≠ reductionCenter hMod p₂` using the `b₁'` blowup chart.
  refine ⟨𝒳, hOv𝒳, hInt𝒳, j, hMod, ?_⟩
  intro heq_rc
  have hcomp_Xbar₀ : ∀ p : X.BerkovichAnalytification K,
      reductionLift hMod p ≫ (ψ_Bl ≫ J.blowupToBase) ≫ q_bar = reductionLift hMod₀ p ≫ ψ₀ := by
    intro p
    refine reductionLift_comp_ext hMod p ?_
    rw [← Category.assoc, ← Category.assoc, reductionLift_fac_left,
      ← Category.assoc _ (reductionLift hMod₀ p), reductionLift_fac_left,
      Category.assoc, Category.assoc, ← Category.assoc j, hjψ_base, Category.assoc, hj₀ψ₀,
      hgbar'_q]
  have hξ_V₀' : ∀ i : Bool,
      let p := if i then p₁ else p₂
      (reductionLift hMod p ≫ ψ_Bl ≫ J.blowupToBase) (IsLocalRing.closedPoint p.valuationSubring) ∈
        V₀' := by
    intro i
    cases i with
    | true =>
      let c₁ : Spec (.of p₁.valuationSubring) := IsLocalRing.closedPoint p₁.valuationSubring
      change q_bar ((reductionLift hMod p₁ ≫ ψ_Bl ≫ J.blowupToBase) c₁) ∈ V₀
      rw [← Scheme.Hom.comp_apply, Category.assoc, hcomp_Xbar₀ p₁, Scheme.Hom.comp_apply,
        ← reductionCenter_def]
      exact hξ₀V₀
    | false =>
      let c₂ : Spec (.of p₂.valuationSubring) := IsLocalRing.closedPoint p₂.valuationSubring
      change q_bar ((reductionLift hMod p₂ ≫ ψ_Bl ≫ J.blowupToBase) c₂) ∈ V₀
      rw [← Scheme.Hom.comp_apply, Category.assoc, hcomp_Xbar₀ p₂, Scheme.Hom.comp_apply,
        ← reductionCenter_def]
      change ξ₂ ∈ V₀
      rw [← hξ_ne]
      exact hξ₀V₀
  have hb₁'_mem : b₁' ∈ J.ideal ⟨V₀', hV₀'_aff⟩ := by
    rw [hJ_ideal]; exact Ideal.subset_span (by simp)
  have hb₂'_mem : b₂' ∈ J.ideal ⟨V₀', hV₀'_aff⟩ := by
    rw [hJ_ideal]; exact Ideal.subset_span (by simp)
  have hπ'_mem : π' ∈ J.ideal ⟨V₀', hV₀'_aff⟩ := by
    rw [hJ_ideal]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  let A₁ := (J.ideal ⟨V₀', hV₀'_aff⟩).affineBlowup b₁' (Localization.Away b₁')
  let chart₁ : Spec (.of A₁) ⟶ J.blowup :=
    affineBlowupι (Localization.Away b₁') hb₁'_mem ≫ J.blowupChart hV₀'_aff
  have _ : IsOpenImmersion chart₁ := IsOpenImmersion.comp _ _
  have hchart₁_base : chart₁ ≫ J.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap B A₁)) ≫ hV₀'_aff.fromSpec := by
    dsimp only [chart₁]
    rw [Category.assoc, J.blowupChart_blowupToBase hV₀'_aff, toSpecCoeff_reesAlgebra,
      Category.assoc, affineBlowupι_toSpecZero_assoc]
  have _ : Nonempty V₀' := ⟨⟨_, hξ_V₀' true⟩⟩
  have hff_eq : (gbar' ≫ q_bar).functionFieldMap = (g' ≫ j₁).functionFieldMap := by
    have hcongr : ∀ {f₁ f₂ : X ⟶ Xbar₀} [IsDominant f₁] [IsDominant f₂],
        f₁ = f₂ → f₁.functionFieldMap = f₂.functionFieldMap := by
      rintro f₁ _ _ _ rfl; rfl
    exact hcongr hgbar'_q
  have hgb₁' : gbar'.functionFieldMap (Xbar₀'.germToFunctionField V₀' b₁') = val₁ := by
    have hb₁'_eq : b₁' = q_bar.app V₀ b₁ :=
      ConcreteCategory.congr_hom q_bar.appLE_eq_app b₁
    have h1 := ConcreteCategory.congr_hom (q_bar.germToFunctionField_functionFieldMap V₀) b₁
    simp only [ConcreteCategory.comp_apply] at h1
    have h2 : gbar'.functionFieldMap (q_bar.functionFieldMap (Xbar₀.germToFunctionField V₀ b₁)) =
        val₁ := by
      dsimp only [val₁]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp, hff_eq]
    rw [hb₁'_eq]
    change gbar'.functionFieldMap (Xbar₀'.germToFunctionField (q_bar ⁻¹ᵁ V₀) (q_bar.app V₀ b₁)) = _
    rw [← h1, h2]
  have hgb₂' : gbar'.functionFieldMap (Xbar₀'.germToFunctionField V₀' b₂') = val₂ := by
    have hb₂'_eq : b₂' = q_bar.app V₀ b₂.1 :=
      ConcreteCategory.congr_hom q_bar.appLE_eq_app b₂.1
    have h1 := ConcreteCategory.congr_hom (q_bar.germToFunctionField_functionFieldMap V₀) b₂.1
    simp only [ConcreteCategory.comp_apply] at h1
    have h2 : gbar'.functionFieldMap
        (q_bar.functionFieldMap (Xbar₀.germToFunctionField V₀ b₂.1)) = val₂ := by
      dsimp only [val₂]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp, hff_eq]
    rw [hb₂'_eq]
    change gbar'.functionFieldMap
      (Xbar₀'.germToFunctionField (q_bar ⁻¹ᵁ V₀) (q_bar.app V₀ b₂.1)) = _
    rw [← h1, h2]
  have hgπ' : gbar'.functionFieldMap (Xbar₀'.germToFunctionField V₀' π') =
      algebraMap K X.functionField (π : K) := by
    have h1 : gbar'.functionFieldMap (Xbar₀'.germToFunctionField V₀' π') =
        X.germToFunctionField (gbar' ⁻¹ᵁ V₀') (gbar'.app V₀' π') :=
      ConcreteCategory.congr_hom (gbar'.germToFunctionField_functionFieldMap V₀') π'
    rw [h1]
    have happ : gbar'.app V₀' π' =
        ((Scheme.ΓSpecIso (.of R₀'')).inv ≫
          (gbar' ≫ p_bar').appLE ⊤ (gbar' ⁻¹ᵁ V₀') le_top) π₀ := by
      dsimp only [π']
      have hcomp_app : p_bar'.appLE ⊤ V₀' le_top ≫ gbar'.app V₀' =
          (gbar' ≫ p_bar').appLE ⊤ (gbar' ⁻¹ᵁ V₀') le_top := by
        rw [← gbar'.appLE_eq_app]
        exact Scheme.Hom.appLE_comp_appLE gbar' p_bar' ⊤ V₀' (gbar' ⁻¹ᵁ V₀') le_top le_rfl
      rw [← ConcreteCategory.comp_apply, Category.assoc, hcomp_app]
    rw [happ, hgbar'_p]
    have happ2 : ((Scheme.ΓSpecIso (.of R₀'')).inv ≫
        (((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) ≫ i₀'').appLE
          ⊤ (gbar' ⁻¹ᵁ V₀') le_top) π₀ =
        ((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ (gbar' ⁻¹ᵁ V₀') le_top) (π : K) := by
      have hassoc : (((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) ≫ i₀'').appLE
            ⊤ (gbar' ⁻¹ᵁ V₀') le_top =
          (NormedField.specValuationSubringMap K ≫ i₀'').appLE ⊤ ⊤ (fun _ _ ↦ trivial) ≫
            (X ↘ Spec (.of K)).appLE ⊤ (gbar' ⁻¹ᵁ V₀') le_top := by
        rw [Category.assoc]
        exact (Scheme.Hom.appLE_comp_appLE (X ↘ Spec (.of K))
          (NormedField.specValuationSubringMap K ≫ i₀'') ⊤ ⊤ (gbar' ⁻¹ᵁ V₀')
          (fun _ _ ↦ trivial) le_top).symm
      rw [hassoc, ← Category.assoc]
      have hspec : (Scheme.ΓSpecIso (.of R₀'')).inv ≫
          (NormedField.specValuationSubringMap K ≫ i₀'').appLE ⊤ ⊤ (fun _ _ ↦ trivial) =
          CommRingCat.ofHom (R.subtype.comp R₀''.subtype) ≫ (Scheme.ΓSpecIso (.of K)).inv := by
        have hcomp : NormedField.specValuationSubringMap K ≫ i₀'' =
            Spec.map (CommRingCat.ofHom (R.subtype.comp R₀''.subtype)) := by
          rw [NormedField.specValuationSubringMap_def]
          dsimp only [i₀'']
          rw [← Spec.map_comp]
          rfl
        rw [hcomp]
        have htop : (Spec.map (CommRingCat.ofHom (R.subtype.comp R₀''.subtype))).appLE ⊤ ⊤
            (fun _ _ ↦ trivial) =
            (Spec.map (CommRingCat.ofHom (R.subtype.comp R₀''.subtype))).appTop := by
          simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
          rfl
        rw [htop, ← Scheme.ΓSpecIso_inv_naturality]
      rw [hspec, Category.assoc]
      rfl
    have _ : Nonempty (gbar' ⁻¹ᵁ V₀') := by
      have hgen_V₀' : genericPoint Xbar₀' ∈ V₀' :=
        (genericPoint_specializes _).mem_open V₀'.isOpen (hξ_V₀' true)
      refine ⟨⟨genericPoint X, ?_⟩⟩
      change gbar' (genericPoint X) ∈ V₀'
      rwa [gbar'.genericPoint_eq_of_isDominant]
    rw [happ2, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE K X (gbar' ⁻¹ᵁ V₀')]
    rfl
  -- Claim A: `ψ_Bl (reductionCenter hMod p₂) ∈ Set.range chart₁`.
  obtain ⟨φ₂, hφ₂_spec, hφ₂_val⟩ :=
    lift_ringHom_of_closedPoint_mem_affine hMod hjψ_base hV₀'_aff p₂ h₂ (hξ_V₀' false)
  have hne_b₁_p₂ : ((φ₂ b₁' : p₂.valuationSubring) : X.residueField p₂.point) ≠ 0 := by
    rw [hφ₂_val b₁', hgb₁']
    have h_inj : Function.Injective (((X.residueFieldCongr h₂.symm).hom).hom.comp
        (X.residue (genericPoint X)).hom) :=
      ((ConcreteCategory.bijective_of_isIso (X.residueFieldCongr h₂.symm).hom).injective).comp
        (RingHom.injective (X.residue (genericPoint X)).hom)
    exact (map_ne_zero_iff _ h_inj).mpr hval₁0
  have hclaimA : ψ_Bl (reductionCenter hMod p₂) ∈ Set.range chart₁ := by
    let _ : Algebra B p₂.valuationSubring := φ₂.toAlgebra
    have hI_le : (J.ideal ⟨V₀', hV₀'_aff⟩).map (algebraMap B p₂.valuationSubring) ≤
        Ideal.span {algebraMap B p₂.valuationSubring b₁'} := by
      rw [hJ_ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Ideal.subset_span rfl
      · have hmem_v₂ : ((φ₂ b₂' : p₂.valuationSubring) : X.residueField p₂.point) /
            ((φ₂ b₁' : p₂.valuationSubring) : X.residueField p₂.point) ∈ p₂.valuationSubring := by
          rw [p₂.mem_valuationSubring_iff, hφ₂_val b₂', hφ₂_val b₁', hgb₂', hgb₁']
          have hdiv : (X.residueFieldCongr h₂.symm).hom ((X.residue (genericPoint X)).hom val₂) /
              (X.residueFieldCongr h₂.symm).hom ((X.residue (genericPoint X)).hom val₁) =
              (X.residueFieldCongr h₂.symm).hom ((X.residue (genericPoint X)).hom f⁻¹) := by
            rw [← map_div₀, ← map_div₀]
            congr 2
            rw [← hgf_bar, hf_bar_div, map_div₀, inv_div]
          rw [hdiv]
          change v₂ f⁻¹ ≤ 1
          have hmul : v₂ f * v₂ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
          rw [eq_inv_of_mul_eq_one_right hmul]
          exact (inv_lt_one_of_one_lt₀ hv₂f).le
        exact Ideal.mem_span_singleton'.mpr
          ⟨⟨_, hmem_v₂⟩, Subtype.ext (div_mul_cancel₀ _ hne_b₁_p₂)⟩
      · have hmem_π : ((φ₂ π' : p₂.valuationSubring) : X.residueField p₂.point) /
            ((φ₂ b₁' : p₂.valuationSubring) : X.residueField p₂.point) ∈ p₂.valuationSubring := by
          rw [p₂.mem_valuationSubring_iff, hφ₂_val π', hφ₂_val b₁', hgπ', hgb₁']
          have hdiv : (X.residueFieldCongr h₂.symm).hom
              ((X.residue (genericPoint X)).hom (algebraMap K X.functionField (π : K))) /
              (X.residueFieldCongr h₂.symm).hom ((X.residue (genericPoint X)).hom val₁) =
              (X.residueFieldCongr h₂.symm).hom
                ((X.residue (genericPoint X)).hom
                  (algebraMap K X.functionField (π : K) / val₁)) := by
            rw [← map_div₀, ← map_div₀]
          rw [hdiv]
          change v₂ (algebraMap K X.functionField (π : K) / val₁) ≤ 1
          have hdiv_v : v₂ (algebraMap K X.functionField (π : K) / val₁) =
              v₂ (algebraMap K X.functionField (π : K)) / v₂ val₁ := by
            rw [div_eq_mul_inv, map_mul]
            have hmul : v₂ val₁ * v₂ val₁⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hval₁0, map_one]
            rw [eq_inv_of_mul_eq_one_right hmul, div_eq_mul_inv]
          rw [hdiv_v, show v₂ (algebraMap K X.functionField (π : K)) = ‖(π : K)‖ from
            eval_base_seminorm p₂ h₂ (π : K)]
          exact ((div_lt_one hv₂b₁_pos).mpr hπ_lt_v₂).le
        exact Ideal.mem_span_singleton'.mpr
          ⟨⟨_, hmem_π⟩, Subtype.ext (div_mul_cancel₀ _ hne_b₁_p₂)⟩
    have hreg_b₁ : IsLeftRegular (algebraMap B p₂.valuationSubring b₁') := by
      have hne0 : algebraMap B p₂.valuationSubring b₁' ≠ 0 :=
        fun h0 ↦ hne_b₁_p₂ (congrArg Subtype.val h0)
      exact fun _ _ h ↦ mul_left_cancel₀ hne0 h
    let ψ₂ : A₁ →ₐ[B] p₂.valuationSubring :=
      Ideal.affineBlowupLift (J.ideal ⟨V₀', hV₀'_aff⟩) b₁' (Localization.Away b₁') hI_le hreg_b₁
    let τ₂ : Spec (.of p₂.valuationSubring) ⟶ J.blowup :=
      Spec.map (CommRingCat.ofHom ψ₂.toRingHom) ≫ chart₁
    have hτ₂_base : τ₂ ≫ J.blowupToBase = reductionLift hMod p₂ ≫ ψ_Bl ≫ J.blowupToBase := by
      dsimp only [τ₂]
      rw [Category.assoc, hchart₁_base, ← Category.assoc, ← Spec.map_comp]
      have hring : CommRingCat.ofHom (algebraMap B A₁) ≫ CommRingCat.ofHom ψ₂.toRingHom =
          CommRingCat.ofHom φ₂ := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro b
        exact ψ₂.commutes b
      rw [hring, hφ₂_spec]
    have hτ₂_eq : τ₂ = reductionLift hMod p₂ ≫ ψ_Bl := by
      refine reductionLift_comp_ext hMod p₂ ?_
      let gen₂ : Spec (.of (X.residueField p₂.point)) ⟶ Spec (.of p₂.valuationSubring) :=
        Spec.map (CommRingCat.ofHom (algebraMap p₂.valuationSubring (X.residueField p₂.point)))
      have hbase_gen : (gen₂ ≫ τ₂) ≫ J.blowupToBase =
          (gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ≫ J.blowupToBase := by
        rw [Category.assoc, hτ₂_base, Category.assoc, Category.assoc]
      have hmem_UK' : ∀ x : Spec (.of (X.residueField p₂.point)),
          (gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) x ∈ J.blowupToBase ⁻¹ᵁ U_K := fun x ↦ by
        change ((gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ≫ J.blowupToBase) x ∈ U_K
        rw [Category.assoc, Category.assoc, ← Category.assoc gen₂, reductionLift_fac_left,
          Category.assoc, hjψ_base, Scheme.Hom.comp_apply]
        exact hgbar'_UK _
      have hmem_UK : ∀ x : Spec (.of (X.residueField p₂.point)),
          (gen₂ ≫ τ₂) x ∈ J.blowupToBase ⁻¹ᵁ U_K := fun x ↦ by
        change ((gen₂ ≫ τ₂) ≫ J.blowupToBase) x ∈ U_K
        rw [hbase_gen]
        exact hmem_UK' x
      have htop1 : (gen₂ ≫ τ₂) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K) = ⊤ :=
        eq_top_iff.mpr fun x _ ↦ hmem_UK x
      have htop2 : (gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K) = ⊤ :=
        eq_top_iff.mpr fun x _ ↦ hmem_UK' x
      have _ : IsIso ((gen₂ ≫ τ₂) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K)).ι :=
        isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using htop1)
      have _ : IsIso ((gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K)).ι :=
        isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using htop2)
      let f₁U := inv ((gen₂ ≫ τ₂) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K)).ι ≫
        ((gen₂ ≫ τ₂) ∣_ (J.blowupToBase ⁻¹ᵁ U_K))
      let f₂U := inv ((gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ⁻¹ᵁ (J.blowupToBase ⁻¹ᵁ U_K)).ι ≫
        ((gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl) ∣_ (J.blowupToBase ⁻¹ᵁ U_K))
      have hf₁U : f₁U ≫ (J.blowupToBase ⁻¹ᵁ U_K).ι = gen₂ ≫ τ₂ := by
        dsimp only [f₁U]
        rw [Category.assoc, morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      have hf₂U : f₂U ≫ (J.blowupToBase ⁻¹ᵁ U_K).ι = gen₂ ≫ reductionLift hMod p₂ ≫ ψ_Bl := by
        dsimp only [f₂U]
        rw [Category.assoc, morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      have hfU_eq : f₁U = f₂U := by
        apply (cancel_mono (J.blowupToBase ∣_ U_K)).mp
        apply (cancel_mono U_K.ι).mp
        simp only [Category.assoc, morphismRestrict_ι]
        rw [← Category.assoc f₁U, hf₁U, ← Category.assoc f₂U, hf₂U]
        exact hbase_gen
      rw [← hf₁U, ← hf₂U, hfU_eq]
    have hpt : ψ_Bl (reductionCenter hMod p₂) =
        τ₂ (IsLocalRing.closedPoint p₂.valuationSubring) := by
      let c₂ : Spec (.of p₂.valuationSubring) := IsLocalRing.closedPoint p₂.valuationSubring
      change ψ_Bl (reductionCenter hMod p₂) = τ₂ c₂
      rw [hτ₂_eq, Scheme.Hom.comp_apply, ← reductionCenter_def]
    rw [hpt]
    exact ⟨Spec.map (CommRingCat.ofHom ψ₂.toRingHom)
      (IsLocalRing.closedPoint p₂.valuationSubring), rfl⟩
  -- Claim B: `ψ_Bl (reductionCenter hMod p₁) ∈ range chart₁` gives `v₁(f⁻¹) ≤ 1`, contradicting
  -- `v₁(f) < 1`.
  obtain ⟨φ₁, hφ₁_spec, hφ₁_val⟩ :=
    lift_ringHom_of_closedPoint_mem_affine hMod hjψ_base hV₀'_aff p₁ h₁ (hξ_V₀' true)
  have hmem₁ : (reductionLift hMod p₁ ≫ ψ_Bl)
      (IsLocalRing.closedPoint p₁.valuationSubring) ∈ chart₁.opensRange := by
    let c₁ : Spec (.of p₁.valuationSubring) := IsLocalRing.closedPoint p₁.valuationSubring
    change (reductionLift hMod p₁ ≫ ψ_Bl) c₁ ∈ Set.range chart₁
    rw [Scheme.Hom.comp_apply, ← reductionCenter_def, heq_rc]
    exact hclaimA
  obtain ⟨σ₁, hσ₁⟩ := exists_lift_of_closedPoint_mem (reductionLift hMod p₁ ≫ ψ_Bl) hmem₁
  obtain ⟨ψ₁, hψ₁⟩ := Spec.map_surjective (σ₁ ≫ chart₁.isoOpensRange.inv)
  have hψ₁_chart : Spec.map ψ₁ ≫ chart₁ = reductionLift hMod p₁ ≫ ψ_Bl := by
    rw [hψ₁, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, hσ₁]
  have hψ₁_B : CommRingCat.ofHom (algebraMap B A₁) ≫ ψ₁ = CommRingCat.ofHom φ₁ := by
    apply Spec.map_injective
    apply (cancel_mono hV₀'_aff.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, ← hchart₁_base, ← Category.assoc, hψ₁_chart,
      Category.assoc, hφ₁_spec]
  let u : A₁ := ⟨TauCeti.Localization.divBy b₂' b₁', Ideal.divBy_mem_affineBlowup hb₂'_mem⟩
  have hu_mul : algebraMap B A₁ b₁' * u = algebraMap B A₁ b₂' := by
    ext
    simp [u]
  have hψ₁u_mul : φ₁ b₁' * ψ₁.hom u = φ₁ b₂' := by
    have h1 := congrArg ψ₁.hom hu_mul
    rw [map_mul] at h1
    have hcomm : ∀ b : B, ψ₁.hom (algebraMap B A₁ b) = φ₁ b :=
      fun b ↦ ConcreteCategory.congr_hom hψ₁_B b
    rwa [hcomm b₁', hcomm b₂'] at h1
  have hne_b₁_p₁ : ((φ₁ b₁' : p₁.valuationSubring) : X.residueField p₁.point) ≠ 0 := by
    rw [hφ₁_val b₁', hgb₁']
    have h_inj : Function.Injective (((X.residueFieldCongr h₁.symm).hom).hom.comp
        (X.residue (genericPoint X)).hom) :=
      ((ConcreteCategory.bijective_of_isIso (X.residueFieldCongr h₁.symm).hom).injective).comp
        (RingHom.injective (X.residue (genericPoint X)).hom)
    exact (map_ne_zero_iff _ h_inj).mpr hval₁0
  have hval_u : ((ψ₁.hom u : p₁.valuationSubring) : X.residueField p₁.point) =
      (X.residueFieldCongr h₁.symm).hom ((X.residue (genericPoint X)).hom f⁻¹) := by
    have hmul_K : ((φ₁ b₁' : p₁.valuationSubring) : X.residueField p₁.point) *
        ((ψ₁.hom u : p₁.valuationSubring) : X.residueField p₁.point) =
        ((φ₁ b₂' : p₁.valuationSubring) : X.residueField p₁.point) := by
      exact_mod_cast congrArg Subtype.val hψ₁u_mul
    have hdiv : ((ψ₁.hom u : p₁.valuationSubring) : X.residueField p₁.point) =
        ((φ₁ b₂' : p₁.valuationSubring) : X.residueField p₁.point) /
          ((φ₁ b₁' : p₁.valuationSubring) : X.residueField p₁.point) :=
      (eq_div_iff hne_b₁_p₁).mpr (by rw [mul_comm]; exact hmul_K)
    rw [hdiv, hφ₁_val b₂', hφ₁_val b₁', hgb₂', hgb₁', ← map_div₀, ← map_div₀]
    congr 2
    rw [← hgf_bar, hf_bar_div, map_div₀, inv_div]
  have hle1 : v₁ f⁻¹ ≤ 1 := by
    have hle := (ψ₁.hom u).2
    rw [p₁.mem_valuationSubring_iff, hval_u] at hle
    exact hle
  have hmul1 : v₁ f * v₁ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  have hv₁f_ge : 1 ≤ v₁ f := by
    have h1 := mul_le_mul_of_nonneg_left hle1 (apply_nonneg v₁ f)
    linarith
  linarith

/-! ### Part 4: Separating Any Finite Set of Generic Berkovich Points -/

/-- Given any proper flat model `(𝒳, j)` of an integral proper `K`-variety `X` and any finite set
`S` of Berkovich points lying over `genericPoint X`, there exists an integral proper flat model
`(𝒳', j')` dominating `𝒳` via a proper `K°`-morphism `π : 𝒳' ⟶ 𝒳` on which `reductionCenter h𝒳'`
is injective on `S`. -/
theorem exists_separating_integral_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (S : Set (X.BerkovichAnalytification K)) (hS_fin : S.Finite)
    (hS_gen : ∀ p ∈ S, p.point = genericPoint X) :
    ∃ (𝒳' : Scheme.{u})
      (_ : Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (j' : X ⟶ 𝒳') (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
      (π : 𝒳' ⟶ 𝒳),
      IsProper π ∧
      π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π = j ∧
      Set.InjOn (reductionCenter h𝒳') S := by
  let _ : Finite S := hS_fin.to_subtype
  let Pairs := {q : S × S // q.1 ≠ q.2}
  have _ : Finite Pairs := inferInstance
  have hpair : ∀ q : Pairs,
      ∃ (ℳ : Scheme.{u})
        (_ : Scheme.Over ℳ (Spec (.of (NormedField.valuationSubring K))))
        (_ : IsIntegral ℳ) (jM : X ⟶ ℳ) (hM : IsProperFlatModelOver K X ℳ jM),
        reductionCenter hM q.1.1.1 ≠ reductionCenter hM q.1.2.1 := fun q ↦
    exists_separating_model_of_pair K (fun h ↦ q.2 (Subtype.ext h))
      (hS_gen q.1.1.1 q.1.1.2) (hS_gen q.1.2.1 q.1.2.2)
  choose ℳ hOvM hIntM jM hModM hsepM using hpair
  let ι := Option Pairs
  have _ : Finite ι := inferInstance
  let 𝒳s : ι → Scheme.{u} := fun o ↦ match o with
    | none => 𝒳
    | some q => ℳ q
  let hOv : ∀ o : ι, Scheme.Over (𝒳s o) (Spec (.of (NormedField.valuationSubring K))) :=
    fun o ↦ match o with
      | none => inferInstance
      | some q => hOvM q
  let js : ∀ o : ι, X ⟶ 𝒳s o := fun o ↦ match o with
    | none => j
    | some q => jM q
  let hMods : ∀ o : ι, @IsProperFlatModelOver K _ _ X _ (𝒳s o) (hOv o) (js o) :=
    fun o ↦ match o with
      | none => h𝒳
      | some q => hModM q
  obtain ⟨𝒳', hOv', hInt', j', h𝒳', πs, hprop, hover, hjcomp⟩ :=
    exists_common_integral_model K 𝒳s hOv js hMods
  refine ⟨𝒳', hOv', hInt', j', h𝒳', πs none, hprop none, hover none, hjcomp none, ?_⟩
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  let q : Pairs := ⟨(⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩), fun h ↦ hne (congrArg Subtype.val h)⟩
  let _ := hOvM q
  have h1 := reductionCenter_comp_of_modelHom_self (h𝒳 := hModM q) (h𝒳' := h𝒳')
    (πs (some q)) (hover (some q)) (hjcomp (some q)) p₁
  have h2 := reductionCenter_comp_of_modelHom_self (h𝒳 := hModM q) (h𝒳' := h𝒳')
    (πs (some q)) (hover (some q)) (hjcomp (some q)) p₂
  exact hsepM q (by change reductionCenter (hModM q) p₁ = reductionCenter (hModM q) p₂
                    rw [← h1, ← h2, heq])

end ModelSeparation

end AlgebraicGeometry
