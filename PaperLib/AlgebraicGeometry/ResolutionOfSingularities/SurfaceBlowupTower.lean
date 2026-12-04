module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupStalkChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.RegularNormalCrossings
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.VanDerWaerden
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePointBlowup

import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Global Point Blowups and Regular Normal Crossings Stability on Regular Surfaces

This module builds the global point-blowup API on arbitrary Noetherian regular schemes of Krull
dimension at most `2` (characteristic-free, mixed-characteristic allowed) and proves:

1. **Global point blowups**: blowing up a closed point `y` of coheight `2` on a regular surface `Y`
   yields a regular surface `Bl_y(Y)` (`isRegular_and_dim_pointBlowup`), is a proper birational
   modification (`isModification_pointBlowupToBase`), and has exceptional locus equal to the
   support of the exceptional divisor (`exceptionalLocus_pointBlowupToBase`).
2. **RNC stability under point blowups** (`isRegularNormalCrossings_pointBlowup_mul_radical` and
   `isRegularNormalCrossings_pointBlowup_exceptional`): for any regular normal crossings divisor
   `D` on `Y`, the reduced total transform `((D.comap π) * (I_y.comap π)).radical` is a regular
   normal crossings divisor on `Bl_y(Y)`, and the exceptional divisor `I_y.comap π` is already
   reduced and regular normal crossings.
3. **Iterated point-blowup towers on regular surfaces** (`SurfacePointBlowupTower`):
   a sequence of point blowups at closed points of coheight `2`, carrying its underlying
   `IsBlowupTower`, regularity, dimension bound `≤ 2`, projectivity, modification property, and
   regular normal crossings total-exceptional divisor.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

/-! ### 1. Point Ideal Sheaves and Regularity / Modification Properties -/

section GlobalPointBlowup

/-- On a scheme of topological Krull dimension `≤ 2`, any point `y` of coheight `2` is closed. -/
theorem isClosed_singleton_of_coheight_eq_two {Y : Scheme.{u}} (hdim : topologicalKrullDim Y ≤ 2)
    {y : Y} (hy : Order.coheight y = 2) : IsClosed ({y} : Set Y) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm ?_ subset_closure
  intro z hz
  rw [Set.mem_singleton_iff]
  have hspec : y ⤳ z := specializes_iff_mem_closure.mpr hz
  by_contra hne
  have hlt : z < y := lt_of_le_of_ne hspec fun h ↦ hne (hspec.antisymm h.ge).eq.symm
  have hfin : Order.coheight y < ⊤ := by rw [hy]; decide
  have hco : Order.coheight y < Order.coheight z := Order.coheight_strictAnti hlt hfin
  have hle : (Order.coheight z : WithBot ℕ∞) ≤ 2 := by
    calc (Order.coheight z : WithBot ℕ∞)
        ≤ ⨆ x : Y, (Order.coheight x : WithBot ℕ∞) :=
          le_iSup (fun x : Y ↦ (Order.coheight x : WithBot ℕ∞)) z
      _ = topologicalKrullDim Y := (TauCeti.topologicalKrullDim_eq_iSup_coheight Y).symm
      _ ≤ 2 := hdim
  have hlt' : (2 : ℕ∞) < Order.coheight z := hy ▸ hco
  have hle' : Order.coheight z ≤ (2 : ℕ∞) := WithBot.coe_le_coe.mp hle
  exact not_lt_of_ge hle' hlt'

/-- The reduced ideal sheaf `pointIdeal Y y hy` of a closed point `y : Y`. -/
noncomputable def pointIdeal (Y : Scheme.{u}) (y : Y) (hy : IsClosed ({y} : Set Y)) :
    Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩

/-- The support of `pointIdeal Y y hy` is `{y}`. -/
@[simp]
theorem support_pointIdeal (Y : Scheme.{u}) (y : Y) (hy : IsClosed ({y} : Set Y)) :
    ((pointIdeal Y y hy).support : Set Y) = {y} := by
  simp [pointIdeal]

/-- At `y`, the stalk ideal of `pointIdeal Y y hy` is `maximalIdeal (𝒪_{Y, y})`. -/
theorem stalkIdeal_pointIdeal_self (Y : Scheme.{u}) (y : Y) (hy : IsClosed ({y} : Set Y)) :
    (pointIdeal Y y hy).stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  rw [(pointIdeal Y y hy).stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU]
  let P := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  have hid : (pointIdeal Y y hy).ideal ⟨U, hU⟩ = P := by
    rw [pointIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    ext a
    rw [PrimeSpectrum.mem_vanishingIdeal]
    constructor
    · intro ha
      exact ha (hU.primeIdealOf ⟨y, hyU⟩) (by
        change hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) ∈ ({y} : Set Y)
        rw [hU.fromSpec_primeIdealOf ⟨y, hyU⟩]; rfl)
    · intro ha p hp
      have hp_eq : hU.fromSpec p = y := hp
      have hpeq : p = hU.primeIdealOf ⟨y, hyU⟩ :=
        hU.fromSpec.isOpenEmbedding.injective
          (hp_eq.trans (hU.fromSpec_primeIdealOf ⟨y, hyU⟩).symm)
      exact hpeq ▸ ha
  rw [hid]
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hyU).hom.toAlgebra
  have : IsLocalization P.primeCompl (Y.presheaf.stalk y) := hU.isLocalization_stalk ⟨y, hyU⟩
  exact IsLocalization.AtPrime.map_eq_maximalIdeal P (Y.presheaf.stalk y)

/-- At any `z ≠ y`, the stalk ideal of `pointIdeal Y y hy` is `⊤`. -/
theorem stalkIdeal_pointIdeal_ne (Y : Scheme.{u}) {y z : Y} (hy : IsClosed ({y} : Set Y))
    (hne : z ≠ y) : (pointIdeal Y y hy).stalkIdeal z = ⊤ := by
  have hz : z ∈ ({y} : Set Y)ᶜ := hne
  obtain ⟨U, hU, hzU, hUsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨({y} : Set Y)ᶜ, hy.isOpen_compl⟩) hz
  rw [(pointIdeal Y y hy).stalkIdeal_eq_map_germ ⟨U, hU⟩ z hzU]
  have hid : (pointIdeal Y y hy).ideal ⟨U, hU⟩ = ⊤ := by
    rw [pointIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal, eq_top_iff]
    intro a _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    let p' : Spec Γ(Y, U) := p
    have hmem : hU.fromSpec p' ∈ (U : Set Y) := by
      rw [← hU.range_fromSpec]; exact Set.mem_range_self p'
    exact False.elim (hUsub hmem hp)
  rw [hid, Ideal.map_top]

/-- Wrapper transporting `isRegularLocalRing_and_dim_stalk_proj_maximalIdeal` across `J = 𝔪`. -/
private lemma isRegularLocalRing_and_dim_proj_of_eq {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {J : Ideal A}
    (hJ : J = maximalIdeal A) (w : Proj (grade J)) :
    IsRegularLocalRing ((Proj (grade J)).presheaf.stalk w) ∧
      ringKrullDim ((Proj (grade J)).presheaf.stalk w) ≤ 2 := by
  subst hJ
  exact isRegularLocalRing_and_dim_stalk_proj_maximalIdeal hdim w

/-- Wrapper transporting `exists_ne_proj_maximalIdeal_over_maximalIdeal` across `J = 𝔪`. -/
private lemma exists_ne_proj_of_eq {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {J : Ideal A} (hJ : J = maximalIdeal A) :
    ∃ w₁ w₂ : Proj (grade J), w₁ ≠ w₂ ∧
      Proj.toSpecCoeff (grade J) w₁ =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ ∧
      Proj.toSpecCoeff (grade J) w₂ =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
  subst hJ
  exact exists_ne_proj_maximalIdeal_over_maximalIdeal hdim

/-- The blowup of a Noetherian regular surface `Y` at a closed point `y` of coheight `2` is
regular and has topological Krull dimension at most `2`. -/
theorem isRegular_and_dim_pointBlowup {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    let hyc : IsClosed ({y} : Set Y) := isClosed_singleton_of_coheight_eq_two hdim hy
    IsRegular (pointIdeal Y y hyc).blowup ∧
      topologicalKrullDim (pointIdeal Y y hyc).blowup ≤ 2 := by
  intro hyc
  let I := pointIdeal Y y hyc
  let π := I.blowupToBase
  let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
    rw [support_pointIdeal]; exact disjoint_compl_left
  have : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hstalk : ∀ z : I.blowup, IsRegularLocalRing (I.blowup.presheaf.stalk z) ∧
      ringKrullDim (I.blowup.presheaf.stalk z) ≤ 2 := by
    intro z
    by_cases hzy : π z = y
    · obtain ⟨w, hw, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hzy
      have hdimA : ringKrullDim (Y.presheaf.stalk y) = 2 := by
        rw [ringKrullDim_stalk_eq_coheight, hy]; rfl
      have hst : I.stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) :=
        stalkIdeal_pointIdeal_self Y y hyc
      have : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
      have hloc := isRegularLocalRing_and_dim_proj_of_eq hdimA hst w
      have : IsRegularLocalRing ((Proj (grade (I.stalkIdeal y))).presheaf.stalk w) := hloc.1
      have hiso_w : IsIso ((blowupStalkChart I y).stalkMap w) :=
        isIso_stalkMap_blowupStalkChart I y w
      let e := (@asIso _ _ _ _ _ hiso_w).commRingCatIsoToRingEquiv
      rw [← hw]
      refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
      rw [ringKrullDim_eq_of_ringEquiv e]
      exact hloc.2
    · have hiso_z : IsIso (π.stalkMap z) :=
        isIso_stalkMap_of_isIso_morphismRestrict π (U := Ucompl) hzy
      let e := (@asIso _ _ _ _ _ hiso_z).commRingCatIsoToRingEquiv
      have : IsRegularLocalRing (Y.presheaf.stalk (π z)) :=
        ‹IsRegular Y›.isRegularLocalRing_stalk (π z)
      refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
      rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_stalk_eq_coheight]
      calc (Order.coheight (π z) : WithBot ℕ∞)
          ≤ ⨆ x : Y, (Order.coheight x : WithBot ℕ∞) :=
            le_iSup (fun x : Y ↦ (Order.coheight x : WithBot ℕ∞)) (π z)
        _ = topologicalKrullDim Y := (TauCeti.topologicalKrullDim_eq_iSup_coheight Y).symm
        _ ≤ 2 := hdim
  have hreg : IsRegular I.blowup := by
    have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian π
    exact ⟨fun z ↦ (hstalk z).1⟩
  have hdim_bl : topologicalKrullDim I.blowup ≤ 2 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun z ↦ (ringKrullDim_stalk_eq_coheight z ▸ (hstalk z).2)
  exact ⟨hreg, hdim_bl⟩

/-- The blowup of a Noetherian regular surface `Y` at a closed point `y` of coheight `2` is a
modification (proper birational morphism). -/
theorem isModification_pointBlowupToBase {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    IsModification
      (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase := by
  let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
  refine (pointIdeal Y y hyc).isModification_blowupToBase_of_isLocallyNoetherian ?_
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨z, hzU⟩ := hUne
  by_cases hzy : z = y
  · subst hzy
    have hnotmax : ¬ IsMax z := Order.coheight_ne_zero.mp (by rw [hy]; decide)
    obtain ⟨η, hle, hnotle⟩ : ∃ η : Y, z ≤ η ∧ ¬ η ≤ z := by
      rw [IsMax] at hnotmax; push Not at hnotmax; exact hnotmax
    have hne : η ≠ z := fun h ↦ hnotle (h ▸ le_rfl)
    have hηz : η ⤳ z := hle
    refine ⟨η, hηz.mem_open hU hzU, ?_⟩
    rw [Closeds.coe_compl, support_pointIdeal]
    exact hne
  · refine ⟨z, hzU, ?_⟩
    rw [Closeds.coe_compl, support_pointIdeal]
    exact hzy

/-- The fiber of a point blowup on a regular surface over the blown-up point `y` contains at least
two distinct points. -/
theorem exists_ne_pointBlowupToBase_eq {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    ∃ z₁ z₂ : I.blowup, z₁ ≠ z₂ ∧ I.blowupToBase z₁ = y ∧ I.blowupToBase z₂ = y := by
  intro hyc I
  let π := I.blowupToBase
  have hdimA : ringKrullDim (Y.presheaf.stalk y) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hy]; rfl
  have : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hst : I.stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) :=
    stalkIdeal_pointIdeal_self Y y hyc
  obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_ne_proj_of_eq hdimA hst
  refine ⟨blowupStalkChart I y w₁, blowupStalkChart I y w₂,
    fun heq ↦ hne (blowupStalkChart_injective I y heq), ?_, ?_⟩
  · have h1 : π (blowupStalkChart I y w₁) =
        Y.fromSpecStalk y (Proj.toSpecCoeff (grade (I.stalkIdeal y)) w₁) :=
      congrArg (fun g : Proj (grade (I.stalkIdeal y)) ⟶ Y ↦ g w₁)
        (blowupStalkChart_comp_blowupToBase I y)
    rw [h1, hw₁]
    exact Scheme.fromSpecStalk_closedPoint
  · have h1 : π (blowupStalkChart I y w₂) =
        Y.fromSpecStalk y (Proj.toSpecCoeff (grade (I.stalkIdeal y)) w₂) :=
      congrArg (fun g : Proj (grade (I.stalkIdeal y)) ⟶ Y ↦ g w₂)
        (blowupStalkChart_comp_blowupToBase I y)
    rw [h1, hw₂]
    exact Scheme.fromSpecStalk_closedPoint

/-- A point blowup on a regular surface is surjective on underlying topological spaces. -/
theorem surjective_pointBlowupToBase {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    Function.Surjective (pointIdeal Y y hyc).blowupToBase := by
  intro hyc x
  let I := pointIdeal Y y hyc
  let π := I.blowupToBase
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨z₁, -, -, hz₁, -⟩ := exists_ne_pointBlowupToBase_eq hdim hy
    exact ⟨z₁, hz₁⟩
  · let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
    have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
      rw [support_pointIdeal]; exact disjoint_compl_left
    have hiso : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
    let u : Ucompl.toScheme := ⟨x, hxy⟩
    let v : (π ⁻¹ᵁ Ucompl).toScheme := (@inv _ _ _ _ (π ∣_ Ucompl) hiso) u
    refine ⟨v.1, ?_⟩
    have hfac : ((π ∣_ Ucompl) v).1 = π v.1 :=
      congrArg (fun g : (π ⁻¹ᵁ Ucompl).toScheme ⟶ Y ↦ g v) (morphismRestrict_ι π Ucompl)
    have hinv : (π ∣_ Ucompl) v = u :=
      congrArg (fun g : Ucompl.toScheme ⟶ Ucompl.toScheme ↦ g u)
        (@IsIso.inv_hom_id _ _ _ _ (π ∣_ Ucompl) hiso)
    rw [← hfac, hinv]

/-- The exceptional locus of a point blowup on a regular surface equals the support of the
exceptional divisor `((pointIdeal Y y hyc).comap π).support`. -/
theorem exceptionalLocus_pointBlowupToBase {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    I.blowupToBase.exceptionalLocus = ((I.comap I.blowupToBase).support : Set I.blowup) := by
  intro hyc I
  let π := I.blowupToBase
  let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
    rw [support_pointIdeal]; exact disjoint_compl_left
  have hiso : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have htwo := exists_ne_pointBlowupToBase_eq hdim hy
  have hy_not_max : y ∉ π.maxIsoOpen := by
    intro hmem
    have h_iso_max : IsIso (π ∣_ π.maxIsoOpen) := π.isIso_morphismRestrict_maxIsoOpen
    obtain ⟨z₁, z₂, hne, hz₁, hz₂⟩ := htwo
    have hinj : Function.Injective (π ∣_ π.maxIsoOpen) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (@asIso _ _ _ _ _ h_iso_max))).injective
    let u₁ : (π ⁻¹ᵁ π.maxIsoOpen).toScheme := ⟨z₁, by change π z₁ ∈ π.maxIsoOpen; rwa [hz₁]⟩
    let u₂ : (π ⁻¹ᵁ π.maxIsoOpen).toScheme := ⟨z₂, by change π z₂ ∈ π.maxIsoOpen; rwa [hz₂]⟩
    have hval (u : (π ⁻¹ᵁ π.maxIsoOpen).toScheme) : ((π ∣_ π.maxIsoOpen) u).1 = π u.1 :=
      congrArg (fun g : (π ⁻¹ᵁ π.maxIsoOpen).toScheme ⟶ Y ↦ g u)
        (morphismRestrict_ι π π.maxIsoOpen)
    have heq_sub : (π ∣_ π.maxIsoOpen) u₁ = (π ∣_ π.maxIsoOpen) u₂ := by
      apply Subtype.ext
      rw [hval u₁, hval u₂]
      exact hz₁.trans hz₂.symm
    exact hne (congrArg Subtype.val (hinj heq_sub))
  have hmax_eq : π.maxIsoOpen = Ucompl := by
    refine le_antisymm ?_ (le_sSup hiso)
    intro x hx
    change x ≠ y
    intro hxy
    exact hy_not_max (hxy ▸ hx)
  ext z
  rw [Scheme.Hom.mem_exceptionalLocus_iff, hmax_eq]
  change (¬ π z ≠ y) ↔ z ∈ ((I.comap π).support : Set I.blowup)
  have hsupp : ((I.comap π).support : Set I.blowup) = π ⁻¹' (I.support : Set Y) := by
    have h := congrArg (fun U : I.blowup.Opens ↦ (U : Set I.blowup)ᶜ) (I.compl_support_comap π)
    rw [Closeds.coe_compl, compl_compl] at h
    rw [h]
    ext w
    simp
  rw [not_not, hsupp, support_pointIdeal, Set.mem_preimage, Set.mem_singleton_iff]

end GlobalPointBlowup

/-! ### 2. Regular Normal Crossings Stability under Point Blowups -/

section PointBlowupRNC

/-- Radical commutes with ring isomorphisms. -/
private lemma map_radical_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (L : Ideal R₁) :
    L.radical.map e.toRingHom = (L.map e.toRingHom).radical := by
  ext b
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨a, ⟨n, han⟩, rfl⟩
    exact ⟨n, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ han⟩
  · rintro ⟨n, hbn⟩
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hbn
    obtain ⟨c, hc, hce⟩ := hbn
    refine ⟨e.symm b, ⟨n, ?_⟩, e.apply_symm_apply b⟩
    have heq : e.symm b ^ n = c :=
      e.injective (by rw [map_pow, e.apply_symm_apply]; exact hce.symm)
    exact heq.symm ▸ hc

/-- Radical of an RNC stalk ideal in a regular local ring of dimension `≤ 2` is the ideal itself. -/
private lemma isRadical_span_prod_of_linearIndependent {A : Type*} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 2) {r : ℕ} {u : Fin r → A}
    (hu : ∀ i, u i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨u i, hu i⟩)) :
    (Ideal.span {∏ i, u i}).IsRadical := by
  have hr : r ≤ 2 := card_le_two_of_linearIndependent_cotangentSpace hdim hu hli
  have hu_prime (i : Fin r) : (Ideal.span {u i}).IsPrime := by
    have hnot : u i ∉ maximalIdeal A ^ 2 := fun hsq ↦
      hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr hsq)
    exact TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq (hu i) hnot
  match r with
  | 0 =>
    rw [Fin.prod_univ_zero, Ideal.span_singleton_one]
    exact fun _ _ ↦ trivial
  | 1 =>
    rw [Fin.prod_univ_one]
    exact (hu_prime 0).isRadical
  | 2 =>
    rw [Fin.prod_univ_two]
    have hnot_mem : u 0 ∉ Ideal.span {u 1} := by
      intro hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have hcot : toCotangentSpace A ⟨u 0, hu 0⟩ =
          residue A c • toCotangentSpace A ⟨u 1, hu 1⟩ := by
        have hvec : (⟨u 0, hu 0⟩ : maximalIdeal A) = c • ⟨u 1, hu 1⟩ := by
          ext; exact hc.symm
        change (maximalIdeal A).toCotangent ⟨u 0, hu 0⟩ = _
        rw [hvec, map_smul]; rfl
      have h0 : (1 : ResidueField A) • toCotangentSpace A ⟨u 0, hu 0⟩ +
          (-residue A c) • toCotangentSpace A ⟨u 1, hu 1⟩ = 0 := by
        rw [one_smul, hcot, neg_smul, add_neg_cancel]
      have hlin := (Fintype.linearIndependent_iff.mp hli) ![1, -residue A c] (by
        rw [Fin.sum_univ_two]; exact h0) 0
      exact one_ne_zero hlin
    rintro z ⟨n, hzn⟩
    have h0 : z ^ n ∈ Ideal.span {u 0} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right (u 0) (u 1)) hzn
    have hz0 : z ∈ Ideal.span {u 0} := (hu_prime 0).mem_of_pow_mem n h0
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz0
    have h1 : (a * u 0) ^ n ∈ Ideal.span {u 1} := by
      rw [ha]
      exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left (u 1) (u 0)) hzn
    have ha1 : a * u 0 ∈ Ideal.span {u 1} := (hu_prime 1).mem_of_pow_mem n h1
    have ha' : a ∈ Ideal.span {u 1} := ((hu_prime 1).mem_or_mem ha1).resolve_right hnot_mem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha'
    exact Ideal.mem_span_singleton'.mpr ⟨b, by rw [← ha, ← hb]; ring⟩

/-- If `(a * b)` is radical, then `(a^k * b).radical = (a * b)` for any `k ≥ 1`. -/
private lemma radical_span_pow_mul_eq {R : Type*} [CommRing R] {a b : R} {k : ℕ} (hk : 1 ≤ k)
    (hrad : (Ideal.span {a * b}).IsRadical) :
    (Ideal.span {a ^ k * b}).radical = Ideal.span {a * b} := by
  refine le_antisymm ?_ ?_
  · rw [← Ideal.radical_eq_iff.mpr hrad]
    refine Ideal.radical_mono (Ideal.span_singleton_le_span_singleton.mpr ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨a ^ m, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨k, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact Ideal.mem_span_singleton'.mpr ⟨b ^ m, by ring⟩

/-- Stalk ideal of `I.radical` equals `(I.stalkIdeal x).radical`. -/
theorem stalkIdeal_radical {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    I.radical.stalkIdeal x = (I.stalkIdeal x).radical := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [I.radical.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU, I.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU]
  exact I.map_radical_ideal_germ ⟨U, hU⟩ x hxU

/-- Local regular normal crossings predicate on an ideal `I` of a local ring `R`:
`I` is generated by a product of finitely many elements of `𝔪_R` whose images in the
cotangent space `𝔪_R / 𝔪_R²` are linearly independent over the residue field. -/
private def IsLocalRNC {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (r : ℕ) (t : Fin r → R) (ht : ∀ i, t i ∈ maximalIdeal R),
    LinearIndependent (ResidueField R) (fun i ↦ toCotangentSpace R ⟨t i, ht i⟩) ∧
    I = Ideal.span {∏ i, t i}

/-- Transport the local RNC stalk criterion across a ring isomorphism `e : R₁ ≃+* R₂`. -/
private lemma localRNC_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (hI : I₁.map e.toRingHom = I₂) (h₁ : IsLocalRNC I₁) : IsLocalRNC I₂ := by
  obtain ⟨r, t, ht, hli, hspan⟩ := h₁
  have : IsLocalHom e.toRingHom := ⟨fun a ha ↦ by simpa using ha.map e.symm.toRingHom⟩
  have ht₂ : ∀ i, e (t i) ∈ maximalIdeal R₂ := fun i ↦ by
    rw [IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦
      (IsLocalRing.mem_maximalIdeal _).mp (ht i) (by simpa using hu.map e.symm.toRingHom)
  have hli₂ : LinearIndependent (ResidueField R₂)
      (fun i ↦ toCotangentSpace R₂ ⟨e (t i), ht₂ i⟩) := by
    let eRes : ResidueField R₁ ≃+* ResidueField R₂ :=
      IsLocalRing.ResidueField.mapEquiv e
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    have hg' : ∑ j, eRes.symm (g j) • toCotangentSpace R₁ ⟨t j, ht j⟩ = 0 := by
      have hzero : ∀ j, ∃ a : R₂, residue R₂ a = g j := fun j ↦
        Ideal.Quotient.mk_surjective (g j)
      choose a ha using hzero
      have hsum_sq : ∑ j, a j * e (t j) ∈ maximalIdeal R₂ ^ 2 := by
        have hcot : (maximalIdeal R₂).toCotangent
            ⟨∑ j, a j * e (t j), Ideal.sum_mem _ fun j _ ↦
              Ideal.mul_mem_left _ _ (ht₂ j)⟩ = 0 := by
          have hvec : (⟨∑ j, a j * e (t j), Ideal.sum_mem _ fun j _ ↦
              Ideal.mul_mem_left _ _ (ht₂ j)⟩ : maximalIdeal R₂) =
              ∑ j, a j • ⟨e (t j), ht₂ j⟩ := by
            ext; simp [smul_eq_mul]
          rw [hvec, map_sum]
          convert hg using 2 with j
          rw [map_smul, ← ha j]; rfl
        exact (Ideal.toCotangent_eq_zero _ _).mp hcot
      have hmap_max : (maximalIdeal R₂).map e.symm.toRingHom = maximalIdeal R₁ := by
        ext z
        rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [IsLocalRing.mem_maximalIdeal] at hw ⊢
          exact fun hu ↦ hw (by simpa using hu.map e.toRingHom)
        · intro hz
          refine ⟨e z, ?_, e.symm_apply_apply z⟩
          rw [IsLocalRing.mem_maximalIdeal] at hz ⊢
          exact fun hu ↦ hz (by simpa using hu.map e.symm.toRingHom)
      have hsum_sq₁ : ∑ j, e.symm (a j) * t j ∈ maximalIdeal R₁ ^ 2 := by
        have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hsum_sq
        rw [Ideal.map_pow, hmap_max] at hmem
        simpa [map_sum, map_mul] using hmem
      have hcot₁ : (maximalIdeal R₁).toCotangent
          ⟨∑ j, e.symm (a j) * t j, Ideal.sum_mem _ fun j _ ↦
            Ideal.mul_mem_left _ _ (ht j)⟩ = 0 :=
        (Ideal.toCotangent_eq_zero _ _).mpr hsum_sq₁
      have hvec₁ : (⟨∑ j, e.symm (a j) * t j, Ideal.sum_mem _ fun j _ ↦
          Ideal.mul_mem_left _ _ (ht j)⟩ : maximalIdeal R₁) =
          ∑ j, e.symm (a j) • ⟨t j, ht j⟩ := by
        ext; simp [smul_eq_mul]
      rw [hvec₁, map_sum] at hcot₁
      rw [← hcot₁]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      change eRes.symm (g j) • toCotangentSpace R₁ ⟨t j, ht j⟩ =
        residue R₁ (e.symm (a j)) • toCotangentSpace R₁ ⟨t j, ht j⟩
      congr 1
      apply eRes.injective
      rw [RingEquiv.apply_symm_apply, ← ha j]
      have hres := IsLocalRing.ResidueField.map_residue e.toRingHom (e.symm (a j))
      change residue R₂ (a j) =
        (IsLocalRing.ResidueField.map e.toRingHom) (residue R₁ (e.symm (a j)))
      rw [hres]
      change residue R₂ (a j) = residue R₂ (e (e.symm (a j)))
      rw [e.apply_symm_apply]
    have hi0 := hli (fun j ↦ eRes.symm (g j)) hg' i
    exact eRes.symm.injective (hi0.trans (map_zero _).symm)
  refine ⟨r, fun i ↦ e (t i), ht₂, hli₂, ?_⟩
  rw [← hI, hspan, Ideal.map_span, Set.image_singleton]
  change Ideal.span {e (∏ i, t i)} = _
  rw [map_prod]

/-- On a locally Noetherian regular scheme `X`, any ideal sheaf whose stalk ideals are locally
RNC (products of cotangent-linearly-independent parameters) is automatically an effective Cartier
divisor. -/
theorem isEffectiveCartier_of_forall_localRNC {X : Scheme.{u}} [IsRegular X]
    {D : X.IdealSheafData}
    (hD : ∀ x : X, ∃ (r : ℕ) (t : Fin r → X.presheaf.stalk x)
      (ht : ∀ i, t i ∈ maximalIdeal (X.presheaf.stalk x)),
      LinearIndependent (ResidueField (X.presheaf.stalk x))
        (fun i ↦ toCotangentSpace (X.presheaf.stalk x) ⟨t i, ht i⟩) ∧
      D.stalkIdeal x = Ideal.span {∏ i, t i}) :
    D.IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff_forall_exists_map_germ_eq_span_singleton]
  intro U x hxU
  obtain ⟨r, t, ht, hli, hspan⟩ := hD x
  have : IsRegularLocalRing (X.presheaf.stalk x) := ‹IsRegular X›.isRegularLocalRing_stalk x
  have hne : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have hzero : (⟨t i, ht i⟩ : maximalIdeal (X.presheaf.stalk x)) = 0 := Subtype.ext h0
    exact hli.ne_zero i (by
      change (maximalIdeal _).toCotangent _ = 0
      rw [hzero, map_zero])
  refine ⟨∏ i, t i, (isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero hne)).isSMulRegular, ?_⟩
  rw [← D.stalkIdeal_eq_map_germ U x hxU, hspan]

/-- Any stalk isomorphism `ψ.stalkMap w` yields an opaque `RingEquiv` whose underlying `RingHom`
equals `(ψ.stalkMap w).hom`, isolating downstream proofs from unfolding `asIso`/`inv`. -/
private lemma exists_ringEquiv_stalkMap {X Z : Scheme.{u}} (ψ : X ⟶ Z) (w : X)
    (hiso : IsIso (ψ.stalkMap w)) :
    ∃ e : Z.presheaf.stalk (ψ w) ≃+* X.presheaf.stalk w,
      e.toRingHom = (ψ.stalkMap w).hom :=
  ⟨(@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv, rfl⟩

/-- On `Spec R`, `(ofIdealTop K).ideal ⟨⊤, isAffineOpen_top _⟩ = K`. -/
private lemma ofIdealTop_ideal_top {R : CommRingCat.{u}} (K : Ideal Γ(Spec R, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top _⟩ = K := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hid : (Spec R).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hid]
  exact Ideal.map_id K

/-- Pulling back `ofIdealTop L` along `Spec.map φ` yields `ofIdealTop (L.map φ)`. -/
private lemma comap_ofIdealTop_SpecMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTop
      (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap (Spec.map (CommRingCat.ofHom φ)) =
    Scheme.IdealSheafData.ofIdealTop
      ((L.map φ).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
  let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let f := Spec.map (CommRingCat.ofHom φ)
  refine idealSheafData_eq_of_ideal_top ?_
  rw [Scheme.IdealSheafData.ideal_comap_of_le J f ⟨⊤, isAffineOpen_top _⟩
    ⟨⊤, isAffineOpen_top _⟩ le_top, ofIdealTop_ideal_top, ofIdealTop_ideal_top]
  have happ : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app (U := ⊤)
  rw [happ, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · L) ?_
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv).hom
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

/-- Stalk ideal of `ofIdealTop K` on `Spec S` at `p` matches `K · S_p` via `Spec.stalkIso`. -/
private lemma stalkIdeal_ofIdealTop_Spec {S : Type u} [CommRing S] (K : Ideal S)
    (p : Spec (.of S)) [p.asIdeal.IsPrime] :
    ∃ e : Localization.AtPrime p.asIdeal ≃+* (Spec (.of S)).presheaf.stalk p,
      (K.map (algebraMap S (Localization.AtPrime p.asIdeal))).map e.toRingHom =
        (Scheme.IdealSheafData.ofIdealTop
          (K.map (Scheme.ΓSpecIso (.of S)).inv.hom)).stalkIdeal p := by
  refine ⟨(Spec.stalkIso (.of S) p).symm.commRingCatIsoToRingEquiv, ?_⟩
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ p
    (Opens.mem_top _), ofIdealTop_ideal_top, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · K) ?_
  exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := .of S) p)

/-- Identification of the stalk ideal of the pullback of `ofIdealTop L` along `π : Z ⟶ Spec R`
at `ι p`, given an open immersion `ι : Spec S ⟶ Z` with `ι ≫ π = Spec.map φ`. -/
private lemma stalkIdeal_comap_via_openChart {R S : Type u} [CommRing R] [CommRing S]
    {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (ι : Spec (.of S) ⟶ Z) [IsOpenImmersion ι]
    (φ : R →+* S) (hcomp : ι ≫ π = Spec.map (CommRingCat.ofHom φ))
    (L : Ideal R) (p : Spec (.of S)) [p.asIdeal.IsPrime] :
    ∃ e : Localization.AtPrime p.asIdeal ≃+* Z.presheaf.stalk (ι p),
      ((L.map φ).map (algebraMap S (Localization.AtPrime p.asIdeal))).map e.toRingHom =
        ((Scheme.IdealSheafData.ofIdealTop
          (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap π).stalkIdeal (ι p) := by
  obtain ⟨e₁, he₁⟩ := stalkIdeal_ofIdealTop_Spec (L.map φ) p
  have hiso_ι : IsIso (ι.stalkMap p) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := ι)).mp inferInstance).2 p
  obtain ⟨eι, heι⟩ := exists_ringEquiv_stalkMap ι p hiso_ι
  let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  have hinv : (((J.comap π).comap ι).stalkIdeal p).map eι.symm.toRingHom =
      (J.comap π).stalkIdeal (ι p) := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, ← heι, Ideal.map_map]
    have hcomp_id : eι.symm.toRingHom.comp eι.toRingHom = RingHom.id _ := by
      ext z; exact eι.symm_apply_apply z
    rw [hcomp_id, Ideal.map_id]
  have hcomap_eq : (J.comap π).comap ι =
      Scheme.IdealSheafData.ofIdealTop ((L.map φ).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
    exact comap_ofIdealTop_SpecMap φ L
  refine ⟨e₁.trans eι.symm, ?_⟩
  have htr : (e₁.trans eι.symm).toRingHom = eι.symm.toRingHom.comp e₁.toRingHom := rfl
  rw [htr, ← Ideal.map_map, he₁, ← hcomap_eq, hinv]

/-- Purely algebraic RNC transport: if `K = (a^m * b)` in a regular ring `B` of dim `≤ 2`,
`e : B_p ≃+* R` sends `K · B_p` to `I_R`, and `(a * b) · B_p` is locally RNC, then `I_R.radical`
is locally RNC (and when `m = 1`, `I_R` itself is already radical). -/
private lemma localRNC_of_stalk_equiv_pow_mul {B R : Type u} [CommRing B] [IsRegularRing B]
    [CommRing R] [IsLocalRing R] (hdimB : ringKrullDim B ≤ 2)
    (p : PrimeSpectrum B) [p.asIdeal.IsPrime] (e : Localization.AtPrime p.asIdeal ≃+* R)
    {K : Ideal B} {I_R : Ideal R}
    (hK : (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e.toRingHom = I_R)
    {a b : B} {m : ℕ} (hm : 1 ≤ m) (hKab : K = Ideal.span {a ^ m * b})
    (hloc : IsLocalRNC ((Ideal.span {a * b}).map (algebraMap B (Localization.AtPrime p.asIdeal)))) :
    IsLocalRNC I_R.radical ∧ (m = 1 → I_R.IsRadical) := by
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := isRegularRing_iff.mp ‹_› p.asIdeal
  have hdimP : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal _]
    exact (ringKrullDim_le_iff_height_le 2).mp hdimB p.isPrime
  obtain ⟨r, v, hv, hli_v, hvspan⟩ := hloc
  let aP : Localization.AtPrime p.asIdeal := algebraMap B (Localization.AtPrime p.asIdeal) a
  let bP : Localization.AtPrime p.asIdeal := algebraMap B (Localization.AtPrime p.asIdeal) b
  have hv_eq : Ideal.span {aP * bP} = Ideal.span {∏ i, v i} := by
    simpa [aP, bP, Ideal.map_span, map_mul] using hvspan
  have hv_rad : (Ideal.span {aP * bP}).IsRadical :=
    hv_eq ▸ isRadical_span_prod_of_linearIndependent hdimP hv hli_v
  have hrad_loc : (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).radical =
      Ideal.span {∏ i, v i} := by
    rw [hKab, Ideal.map_span, Set.image_singleton, map_mul, map_pow]
    exact (radical_span_pow_mul_eq hm hv_rad).trans hv_eq
  have hmap_rad : (Ideal.span {∏ i, v i}).map e.toRingHom = I_R.radical := by
    rw [← hrad_loc, map_radical_ringEquiv, hK]
  refine ⟨localRNC_of_ringEquiv e hmap_rad ⟨r, v, hv, hli_v, rfl⟩, fun hm1 ↦ ?_⟩
  have hrad_eq : I_R.radical = I_R := by
    rw [← hmap_rad, ← hK, hKab, hm1, pow_one, hvspan]
  rw [← hrad_eq]
  exact Ideal.radical_isRadical I_R

/-- Every point of `Proj (grade (maximalIdeal A))` lies in one of the two charts for `{a, b}`. -/
private lemma proj_maximalIdeal_cover {A : Type u} [CommRing A] [IsLocalRing A]
    {a b : A} (hab : Ideal.span {a, b} = maximalIdeal A) (w : Proj (grade (maximalIdeal A))) :
    let ham : a ∈ maximalIdeal A := hab ▸ Ideal.subset_span (by simp)
    let hbm : b ∈ maximalIdeal A := hab ▸ Ideal.subset_span (by simp)
    (∃ p, affineBlowupι (Localization.Away a) ham p = w) ∨
      (∃ p, affineBlowupι (Localization.Away b) hbm p = w) := by
  intro ham hbm
  let s : Fin 2 → A := ![a, b]
  have hs : Ideal.span (Set.range s) = maximalIdeal A := by
    rw [show Set.range s = {a, b} by ext z; simp [s, or_comm]]; exact hab
  have hw : w ∈ ⨆ i : Fin 2,
      (affineBlowupι (Localization.Away (s i))
        (hs ▸ Ideal.subset_span (Set.mem_range_self i))).opensRange := by
    rw [iSup_opensRange_affineBlowupι (I := maximalIdeal A) hs]; trivial
  rw [Opens.mem_iSup] at hw
  obtain ⟨i, p, hp⟩ := hw
  fin_cases i
  · exact Or.inl ⟨p, hp⟩
  · exact Or.inr ⟨p, hp⟩

/-- On the `a`-chart `B = A[𝔪/a]` for `{a, b}` generating `𝔪`, `𝔪 · B = (a)`. -/
private lemma map_maximalIdeal_affineBlowup {A : Type u} [CommRing A] [IsLocalRing A]
    {a b : A} (hab : Ideal.span {a, b} = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    (maximalIdeal A).map (algebraMap A B) = Ideal.span {algebraMap A B a} := by
  intro B
  have ham : a ∈ maximalIdeal A := hab ▸ Ideal.subset_span (by simp)
  have hbm : b ∈ maximalIdeal A := hab ▸ Ideal.subset_span (by simp)
  let t : B := ⟨divBy b a, Ideal.divBy_mem_affineBlowup hbm⟩
  have hbt : algebraMap A B b = algebraMap A B a * t := by
    ext; exact (algebraMap_mul_divBy b a).symm
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, ← hab, Ideal.span_le]
    rintro z (hz | hz)
    · rw [hz]; exact Ideal.mem_span_singleton_self _
    · rw [hz]; change algebraMap A B b ∈ Ideal.span {algebraMap A B a}
      rw [hbt]; exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem (algebraMap A B) ham

/-- Chart-level RNC conclusion when `L · B = (a^m * b')` with `b' = 1` or `b' = b/a`. -/
private lemma localRNC_proj_chart {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) (L : Ideal A) {a b : A} (hab : Ideal.span {a, b} = maximalIdeal A)
    (ham : a ∈ maximalIdeal A)
    (p : Spec (.of ((maximalIdeal A).affineBlowup a (Localization.Away a)))) [p.asIdeal.IsPrime]
    {b' : (maximalIdeal A).affineBlowup a (Localization.Away a)} {m : ℕ} (hm : 1 ≤ m)
    (hmap : L.map (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a))) =
      Ideal.span {algebraMap A _ a ^ m * b'})
    (hloc : IsLocalRNC ((Ideal.span
      {algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)) a * b'}).map
      (algebraMap _ (Localization.AtPrime p.asIdeal)))) :
    let ι := affineBlowupι (Localization.Away a) ham
    let πA := Proj.toSpecCoeff (grade (maximalIdeal A))
    let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of A)).inv.hom)
    IsLocalRNC ((J.comap πA).stalkIdeal (ι p)).radical ∧
      (m = 1 → ((J.comap πA).stalkIdeal (ι p)).IsRadical) := by
  intro ι πA J
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  have hcomp : ι ≫ πA = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    dsimp only [πA]; rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  have hregB : IsRegularRing B := isRegularRing_affineBlowup_maximalIdeal hdim hab
  have hdimB : ringKrullDim B ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdim hab
  obtain ⟨e, he⟩ := @stalkIdeal_comap_via_openChart A B _ _ (Proj (grade (maximalIdeal A)))
    πA ι _ (algebraMap A B) hcomp L p _
  exact @localRNC_of_stalk_equiv_pow_mul B ((Proj (grade (maximalIdeal A))).presheaf.stalk (ι p))
    _ hregB _ _ hdimB p _ e _ _ he (algebraMap A B a) b' m hm hmap hloc

/-- On a 2-dim regular local ring `A`, for any ideal `K = (∏_{i < k} u_i)` generated by
cotangent-linearly-independent parameters `u_i ∈ 𝔪_A`, the radical of the pullback stalk ideal
of `K * 𝔪_A` to `Proj (grade (maximalIdeal A))` is locally RNC at every point `w`; and when
`k = 0`, the pullback stalk ideal of `𝔪_A` is already radical. -/
private lemma localRNC_proj_maximalIdeal_mul_radical {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {k : ℕ} {u : Fin k → A}
    (hu : ∀ i, u i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨u i, hu i⟩))
    (w : Proj (grade (maximalIdeal A))) :
    let πA := Proj.toSpecCoeff (grade (maximalIdeal A))
    let K : Ideal A := Ideal.span {∏ i, u i}
    let J := Scheme.IdealSheafData.ofIdealTop
      ((K * maximalIdeal A).map (Scheme.ΓSpecIso (.of A)).inv.hom)
    IsLocalRNC ((J.comap πA).stalkIdeal w).radical ∧
      (k = 0 → ((J.comap πA).stalkIdeal w).IsRadical) := by
  have hk : k ≤ 2 := card_le_two_of_linearIndependent_cotangentSpace hdim.le hu hli
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
    have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
    have hKeq : (Ideal.span {∏ i : Fin 0, u i} : Ideal A) * maximalIdeal A = maximalIdeal A := by
      rw [Fin.prod_univ_zero, Ideal.span_singleton_one, Ideal.top_mul]
    have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    rcases proj_maximalIdeal_cover hxy w with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 0, u i} * maximalIdeal A) hxy hxm p
        (b' := 1) (m := 1) le_rfl
        (by rw [hKeq, map_maximalIdeal_affineBlowup hxy, pow_one, mul_one])
        (by
          obtain ⟨r₀, v₀, hv₀, hli₀, hsp₀⟩ := localRNC_span_x_atPrime hdim hxy p.asIdeal
          exact ⟨r₀, v₀, hv₀, hli₀, by rwa [mul_one]⟩)
      exact ⟨h.1, fun _ ↦ h.2 rfl⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 0, u i} * maximalIdeal A) hyx hym p
        (b' := 1) (m := 1) le_rfl
        (by rw [hKeq, map_maximalIdeal_affineBlowup hyx, pow_one, mul_one])
        (by
          obtain ⟨r₀, v₀, hv₀, hli₀, hsp₀⟩ := localRNC_span_x_atPrime hdim hyx p.asIdeal
          exact ⟨r₀, v₀, hv₀, hli₀, by rwa [mul_one]⟩)
      exact ⟨h.1, fun _ ↦ h.2 rfl⟩
  · have hu0_not : u 0 ∉ maximalIdeal A ^ 2 := fun hsq ↦
      hli.ne_zero 0 ((Ideal.toCotangent_eq_zero _ _).mpr hsq)
    obtain ⟨v, huv⟩ := exists_span_pair_eq_maximalIdeal_of_notMem_sq hdim (hu 0) hu0_not
    have hvu : Ideal.span {v, u 0} = maximalIdeal A := by rw [Set.pair_comm]; exact huv
    have hvm : v ∈ maximalIdeal A := huv ▸ Ideal.subset_span (by simp)
    have hKeq : (Ideal.span {∏ i : Fin 1, u i} : Ideal A) = Ideal.span {u 0} := by simp
    rcases proj_maximalIdeal_cover huv w with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 1, u i} * maximalIdeal A) huv
        (hu 0) p (b' := 1) (m := 2) (by decide)
        (by rw [hKeq, Ideal.map_mul, map_maximalIdeal_affineBlowup huv, Ideal.map_span,
          Set.image_singleton, Ideal.span_singleton_mul_span_singleton, sq, mul_one])
        (by
          obtain ⟨r₀, v₀, hv₀, hli₀, hsp₀⟩ := localRNC_span_x_atPrime hdim huv p.asIdeal
          exact ⟨r₀, v₀, hv₀, hli₀, by rwa [mul_one]⟩)
      exact ⟨h.1, fun h0 ↦ absurd h0 (by decide)⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      let B := (maximalIdeal A).affineBlowup v (Localization.Away v)
      let t_u : B := ⟨divBy (u 0) v, Ideal.divBy_mem_affineBlowup (hu 0)⟩
      have hut : algebraMap A B (u 0) = algebraMap A B v * t_u := by
        ext; exact (algebraMap_mul_divBy (u 0) v).symm
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 1, u i} * maximalIdeal A) hvu hvm p
        (b' := t_u) (m := 2) (by decide)
        (by
          rw [hKeq, Ideal.map_mul, map_maximalIdeal_affineBlowup hvu, Ideal.map_span,
            Set.image_singleton, Ideal.span_singleton_mul_span_singleton, hut]
          congr 1; congr 1; ring)
        (by dsimp only [t_u]; exact localRNC_span_x_mul_t_atPrime hdim hvu p.asIdeal)
      exact ⟨h.1, fun h0 ↦ absurd h0 (by decide)⟩
  · have huv : Ideal.span {u 0, u 1} = maximalIdeal A :=
      span_pair_eq_maximalIdeal_of_linearIndependent hdim hu hli
    have hvu : Ideal.span {u 1, u 0} = maximalIdeal A := by rw [Set.pair_comm]; exact huv
    have hKeq : (Ideal.span {∏ i : Fin 2, u i} : Ideal A) = Ideal.span {u 0 * u 1} := by
      simp [Fin.prod_univ_two]
    rcases proj_maximalIdeal_cover huv w with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      let B := (maximalIdeal A).affineBlowup (u 0) (Localization.Away (u 0))
      let t_1 : B := ⟨divBy (u 1) (u 0), Ideal.divBy_mem_affineBlowup (hu 1)⟩
      have hu1 : algebraMap A B (u 1) = algebraMap A B (u 0) * t_1 := by
        ext; exact (algebraMap_mul_divBy (u 1) (u 0)).symm
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 2, u i} * maximalIdeal A) huv
        (hu 0) p (b' := t_1) (m := 3) (by decide)
        (by
          rw [hKeq, Ideal.map_mul, map_maximalIdeal_affineBlowup huv, Ideal.map_span,
            Set.image_singleton, Ideal.span_singleton_mul_span_singleton, map_mul, hu1]
          congr 1; congr 1; ring)
        (by dsimp only [t_1]; exact localRNC_span_x_mul_t_atPrime hdim huv p.asIdeal)
      exact ⟨h.1, fun h0 ↦ absurd h0 (by decide)⟩
    · have : p.asIdeal.IsPrime := p.isPrime
      let B := (maximalIdeal A).affineBlowup (u 1) (Localization.Away (u 1))
      let t_0 : B := ⟨divBy (u 0) (u 1), Ideal.divBy_mem_affineBlowup (hu 0)⟩
      have hu0 : algebraMap A B (u 0) = algebraMap A B (u 1) * t_0 := by
        ext; exact (algebraMap_mul_divBy (u 0) (u 1)).symm
      have h := localRNC_proj_chart hdim (Ideal.span {∏ i : Fin 2, u i} * maximalIdeal A) hvu
        (hu 1) p (b' := t_0) (m := 3) (by decide)
        (by
          rw [hKeq, Ideal.map_mul, map_maximalIdeal_affineBlowup hvu, Ideal.map_span,
            Set.image_singleton, Ideal.span_singleton_mul_span_singleton, map_mul, hu0]
          congr 1; congr 1; ring)
        (by dsimp only [t_0]; exact localRNC_span_x_mul_t_atPrime hdim hvu p.asIdeal)
      exact ⟨h.1, fun h0 ↦ absurd h0 (by decide)⟩

/-- Wrapper transporting `localRNC_proj_maximalIdeal_mul_radical` across `M = maximalIdeal R`
for any `R : CommRingCat.{u}`. -/
private lemma localRNC_proj_of_eq {R : CommRingCat.{u}} [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {M : Ideal R} (hM : M = maximalIdeal R)
    {k : ℕ} {u : Fin k → R} (hu : ∀ i, u i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i ↦ toCotangentSpace R ⟨u i, hu i⟩))
    (w : Proj (grade M)) :
    let πM := Proj.toSpecCoeff (grade M)
    let K : Ideal R := Ideal.span {∏ i, u i}
    let J := Scheme.IdealSheafData.ofIdealTop ((K * M).map (Scheme.ΓSpecIso R).inv.hom)
    IsLocalRNC ((J.comap πM).stalkIdeal w).radical ∧
      (k = 0 → ((J.comap πM).stalkIdeal w).IsRadical) := by
  cases R
  subst hM
  exact localRNC_proj_maximalIdeal_mul_radical hdim hu hli w

/-- On a 2-dim regular local ring `R`, the pullback stalk ideal of `M = maximalIdeal R` to
`Proj (grade M)` is already radical at every point `w`. -/
private lemma isRadical_proj_of_eq {R : CommRingCat.{u}} [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {M : Ideal R} (hM : M = maximalIdeal R) (w : Proj (grade M)) :
    (((Scheme.IdealSheafData.ofIdealTop
      (M.map (Scheme.ΓSpecIso R).inv.hom)).comap
      (Proj.toSpecCoeff (grade M))).stalkIdeal w).IsRadical := by
  have h := (localRNC_proj_of_eq hdim hM (k := 0) (u := Fin.elim0)
    (fun i ↦ i.elim0) linearIndependent_empty_type w).2 rfl
  simpa [Fin.prod_univ_zero, Ideal.span_singleton_one, Ideal.top_mul] using h

/-- Helper: transporting an ideal sheaf `D` via `blowupStalkChart I y` matches the stalk pullback
on `Proj (grade (I.stalkIdeal y))`. -/
private lemma comap_blowupStalkChart_eq {Y : Scheme.{u}} (I D : Y.IdealSheafData) (y : Y) :
    (D.comap I.blowupToBase).comap (blowupStalkChart I y) =
      (Scheme.IdealSheafData.ofIdealTop
        ((D.stalkIdeal y).map (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom)).comap
        (Proj.toSpecCoeff (grade (I.stalkIdeal y))) := by
  rw [← Scheme.IdealSheafData.comap_comp, blowupStalkChart_comp_blowupToBase,
    Scheme.IdealSheafData.comap_comp, comap_fromSpecStalk_eq_ofIdealTop]

/-- Transport `(K.comap ψ).stalkIdeal w` and its radical across a stalk isomorphism
`e : 𝒪_{Z, ψ w} ≃+* 𝒪_{X, w}` matching `(ψ.stalkMap w).hom`. -/
private lemma map_stalkIdeal_comap_symm {X Z : Scheme.{u}} (ψ : X ⟶ Z) (K : Z.IdealSheafData)
    (w : X) (e : Z.presheaf.stalk (ψ w) ≃+* X.presheaf.stalk w)
    (he : e.toRingHom = (ψ.stalkMap w).hom) :
    ((K.comap ψ).stalkIdeal w).map e.symm.toRingHom = K.stalkIdeal (ψ w) ∧
    (((K.comap ψ).stalkIdeal w).radical).map e.symm.toRingHom = K.radical.stalkIdeal (ψ w) := by
  have hcomp_id : e.symm.toRingHom.comp (ψ.stalkMap w).hom = RingHom.id _ := by
    rw [← he]; ext a; exact e.symm_apply_apply a
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map, hcomp_id, Ideal.map_id]
  · rw [stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap,
      map_radical_ringEquiv, Ideal.map_map, hcomp_id, Ideal.map_id]

/-- Local RNC stalk criterion at a point `z` of `Bl_y(Y)` lying over `y`. -/
private lemma localRNC_pointBlowup_over_y {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2)
    {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings)
    {z : (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowup}
    (hzy : (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase z = y) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    let π := I.blowupToBase
    IsLocalRNC (((D.comap π) * (I.comap π)).radical.stalkIdeal z) := by
  intro hyc I π
  obtain ⟨w, hw, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hzy
  have : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim (Y.presheaf.stalk y) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hy]; rfl
  have hstI : I.stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) :=
    stalkIdeal_pointIdeal_self Y y hyc
  obtain ⟨k, u, hu, hli_u, hDspan⟩ := hD.2.2.2 y
  let ψ := blowupStalkChart I y
  obtain ⟨eψ, heψ⟩ := exists_ringEquiv_stalkMap ψ w (isIso_stalkMap_blowupStalkChart I y w)
  subst hw
  have hcomap : (((D.comap π) * (I.comap π)).comap ψ) =
      (Scheme.IdealSheafData.ofIdealTop
        (((Ideal.span {∏ i, u i} * I.stalkIdeal y)).map
          (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom)).comap
        (Proj.toSpecCoeff (grade (I.stalkIdeal y))) := by
    rw [← Scheme.IdealSheafData.comap_mul, comap_blowupStalkChart_eq I (D * I) y,
      Scheme.IdealSheafData.stalkIdeal_mul, hDspan]
  have hrnc := (localRNC_proj_of_eq hdimA hstI hu hli_u w).1
  have hrnc' : IsLocalRNC ((((D.comap π) * (I.comap π)).comap ψ).stalkIdeal w).radical := by
    rw [hcomap]; exact hrnc
  exact localRNC_of_ringEquiv eψ.symm
    (map_stalkIdeal_comap_symm ψ ((D.comap π) * (I.comap π)) w eψ heψ).2 hrnc'

/-- **RNC stability under point blowups on a regular surface**: if `D` is a regular normal
crossings divisor on a regular surface `Y`, and `π : Bl_y(Y) ⟶ Y` is the blowup at a closed point
`y` of coheight `2`, then `((D.comap π) * ((pointIdeal Y y hyc).comap π)).radical` is a regular
normal crossings divisor on `Bl_y(Y)`. -/
theorem isRegularNormalCrossings_pointBlowup_mul_radical {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2)
    {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    let π := I.blowupToBase
    ((D.comap π) * (I.comap π)).radical.IsRegularNormalCrossings := by
  intro hyc I π
  have ⟨hreg_bl, _⟩ := isRegular_and_dim_pointBlowup hdim hy
  have hred : IsReduced ((D.comap π) * (I.comap π)).radical.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_radical _
  let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
    rw [support_pointIdeal]; exact disjoint_compl_left
  have : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hstalk : ∀ z : I.blowup,
      IsLocalRNC (((D.comap π) * (I.comap π)).radical.stalkIdeal z) := by
    intro z
    by_cases hzy : π z = y
    · exact localRNC_pointBlowup_over_y hdim hy hD hzy
    · obtain ⟨e, he⟩ := exists_ringEquiv_stalkMap π z
        (isIso_stalkMap_of_isIso_morphismRestrict π (U := Ucompl) hzy)
      have hEq : (D.stalkIdeal (π z)).map e.toRingHom =
          ((D.comap π) * (I.comap π)).radical.stalkIdeal z := by
        rw [stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_mul,
          Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_comap,
          stalkIdeal_pointIdeal_ne Y hyc hzy, Ideal.map_top, Ideal.mul_top, ← he]
        have hDrad : D.radical = D :=
          D.isReduced_subscheme_iff_radical_eq.mp hD.isReduced_subscheme
        have hst_rad : (D.stalkIdeal (π z)).radical = D.stalkIdeal (π z) := by
          rw [← stalkIdeal_radical, hDrad]
        rw [← map_radical_ringEquiv, hst_rad]
      exact localRNC_of_ringEquiv e hEq (hD.2.2.2 (π z))
  exact ⟨hreg_bl, isEffectiveCartier_of_forall_localRNC hstalk, hred, hstalk⟩

/-- Transport `Ideal.IsRadical` across a ring isomorphism `e : R₁ ≃+* R₂`. -/
private lemma isRadical_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂} (hI : I₁.map e.toRingHom = I₂)
    (h₁ : I₁.IsRadical) : I₂.IsRadical := by
  rw [← Ideal.radical_eq_iff, ← hI, ← map_radical_ringEquiv, Ideal.radical_eq_iff.mpr h₁]

/-- On a point blowup of a regular surface, the exceptional divisor stalk ideal over `y` is
already radical. -/
private lemma stalkIdeal_radical_pointBlowup_over_y {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2)
    {z : (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowup}
    (hzy : (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase z = y) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    (I.comap I.blowupToBase).radical.stalkIdeal z = (I.comap I.blowupToBase).stalkIdeal z := by
  intro hyc I
  let π := I.blowupToBase
  obtain ⟨w, hw, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I y hzy
  have : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim (Y.presheaf.stalk y) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hy]; rfl
  have hstI : I.stalkIdeal y = maximalIdeal (Y.presheaf.stalk y) :=
    stalkIdeal_pointIdeal_self Y y hyc
  let ψ := blowupStalkChart I y
  obtain ⟨eψ, heψ⟩ := exists_ringEquiv_stalkMap ψ w (isIso_stalkMap_blowupStalkChart I y w)
  subst hw
  have hrad0 := isRadical_proj_of_eq hdimA hstI w
  have hrad' : (((I.comap π).comap ψ).stalkIdeal w).IsRadical := by
    rw [comap_blowupStalkChart_eq I I y]; exact hrad0
  have hrad_z : ((I.comap π).stalkIdeal (ψ w)).IsRadical :=
    isRadical_of_ringEquiv eψ.symm (map_stalkIdeal_comap_symm ψ (I.comap π) w eψ heψ).1 hrad'
  exact (stalkIdeal_radical (I.comap π) (ψ w)).trans hrad_z.radical

/-- The exceptional divisor `(pointIdeal Y y hyc).comap π` of a point blowup on a regular surface
is reduced and is a regular normal crossings divisor. -/
theorem isRegularNormalCrossings_pointBlowup_exceptional {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let I := pointIdeal Y y hyc
    (I.comap I.blowupToBase).IsRegularNormalCrossings := by
  intro hyc I
  let π := I.blowupToBase
  have htop := isRegularNormalCrossings_pointBlowup_mul_radical hdim hy
    (Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular Y)
  have htop_eq : ((⊤ : Y.IdealSheafData).comap π) * (I.comap π) = I.comap π :=
    Scheme.IdealSheafData.ext <| funext fun U ↦ by simp
  have heq : (((⊤ : Y.IdealSheafData).comap π) * (I.comap π)).radical = I.comap π := by
    rw [htop_eq]
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← (I.comap π).radical.stalkIdeal_eq_map_germ U z hzU,
      ← (I.comap π).stalkIdeal_eq_map_germ U z hzU]
    by_cases hzy : π z = y
    · exact stalkIdeal_radical_pointBlowup_over_y hdim hy hzy
    · rw [stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap,
        stalkIdeal_pointIdeal_ne Y hyc hzy, Ideal.map_top, Ideal.radical_top]
  exact heq ▸ htop

end PointBlowupRNC

/-! ### 3. Iterated Point-Blowup Towers on Regular Surfaces -/

section SurfacePointBlowupTower

/-- `IsPointBlowupTower n f` states that `f : Z ⟶ Y` factors as a tower of `n` point blowups at
closed points of coheight `2` on regular surfaces, followed at the top by an isomorphism. -/
inductive IsPointBlowupTower : ℕ → ∀ {Z Y : Scheme.{u}}, (Z ⟶ Y) → Prop
  | zero {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsIso f] : IsPointBlowupTower 0 f
  | succ {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
      (y : Y) (hy : Order.coheight y = 2)
      (g : Z ⟶ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowup)
      (hg : IsPointBlowupTower n g) :
      IsPointBlowupTower (n + 1)
        (g ≫ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase)

/-- The identity morphism is a `0`-step point-blowup tower. -/
theorem IsPointBlowupTower.id (Y : Scheme.{u}) : IsPointBlowupTower 0 (𝟙 Y) := .zero (𝟙 Y)

/-- A single point blowup at a closed point of coheight `2` on a regular surface is a `1`-step
point-blowup tower. -/
theorem IsPointBlowupTower.single {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) (y : Y) (hy : Order.coheight y = 2) :
    IsPointBlowupTower 1
      (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase := by
  simpa only [Category.id_comp] using
    IsPointBlowupTower.succ hdim y hy (𝟙 _) (IsPointBlowupTower.id _)

/-- Precomposing a point-blowup tower with an isomorphism preserves `IsPointBlowupTower n`. -/
theorem IsPointBlowupTower.comp_iso_left {n : ℕ} {W Z Y : Scheme.{u}} (e : W ⟶ Z) [IsIso e]
    {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) : IsPointBlowupTower n (e ≫ f) := by
  induction hf generalizing W with
  | zero f => exact .zero (e ≫ f)
  | succ hdim y hy g _ ih =>
    rw [← Category.assoc]
    exact .succ hdim y hy (e ≫ g) (ih e)

/-- Transport regularity and dimension bound `≤ 2` along a scheme isomorphism. -/
private lemma isRegular_and_dim_of_iso {Z Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) (e : Z ⟶ Y) [IsIso e] :
    IsRegular Z ∧ topologicalKrullDim Z ≤ 2 := by
  have hstalk : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z) ∧
      ringKrullDim (Z.presheaf.stalk z) ≤ 2 := by
    intro z
    have hiso : IsIso (e.stalkMap z) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := e)).mp inferInstance).2 z
    obtain ⟨ez, -⟩ := exists_ringEquiv_stalkMap e z hiso
    have : IsRegularLocalRing (Y.presheaf.stalk (e z)) := ‹IsRegular Y›.isRegularLocalRing_stalk _
    refine ⟨IsRegularLocalRing.of_ringEquiv ez, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv ez, ringKrullDim_stalk_eq_coheight]
    calc (Order.coheight (e z) : WithBot ℕ∞)
        ≤ ⨆ x : Y, (Order.coheight x : WithBot ℕ∞) :=
          le_iSup (fun x : Y ↦ (Order.coheight x : WithBot ℕ∞)) (e z)
      _ = topologicalKrullDim Y := (TauCeti.topologicalKrullDim_eq_iSup_coheight Y).symm
      _ ≤ 2 := hdim
  have hreg : IsRegular Z := by
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian e
    exact ⟨fun z ↦ (hstalk z).1⟩
  have hdimZ : topologicalKrullDim Z ≤ 2 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun z ↦ (ringKrullDim_stalk_eq_coheight z ▸ (hstalk z).2)
  exact ⟨hreg, hdimZ⟩

/-- Every scheme isomorphism preserves point coheight. -/
private lemma coheight_eq_of_iso {Z Y : Scheme.{u}} (e : Z ⟶ Y) [IsIso e] (z : Z) :
    Order.coheight (e z) = Order.coheight z := by
  have hiso : IsIso (e.stalkMap z) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := e)).mp inferInstance).2 z
  obtain ⟨ez, -⟩ := exists_ringEquiv_stalkMap e z hiso
  have h := (ringKrullDim_stalk_eq_coheight (e z)).symm.trans
    ((ringKrullDim_eq_of_ringEquiv ez).trans (ringKrullDim_stalk_eq_coheight z))
  exact WithBot.coe_injective h

/-- Pulling back `pointIdeal Y (e z)` along an isomorphism `e : Z ⟶ Y` recovers `pointIdeal Z z`. -/
private lemma comap_pointIdeal_of_iso {Z Y : Scheme.{u}} (e : Z ⟶ Y) [IsIso e]
    {z : Z} (hzc : IsClosed ({z} : Set Z)) (hyc : IsClosed ({e z} : Set Y)) :
    (pointIdeal Y (e z) hyc).comap e = pointIdeal Z z hzc := by
  refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun w hwU ↦ ?_
  rw [← ((pointIdeal Y (e z) hyc).comap e).stalkIdeal_eq_map_germ U w hwU,
    ← (pointIdeal Z z hzc).stalkIdeal_eq_map_germ U w hwU,
    Scheme.IdealSheafData.stalkIdeal_comap]
  have hiso : IsIso (e.stalkMap w) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := e)).mp inferInstance).2 w
  obtain ⟨ew, hew⟩ := exists_ringEquiv_stalkMap e w hiso
  rw [← hew]
  by_cases hwz : w = z
  · subst hwz
    rw [stalkIdeal_pointIdeal_self, stalkIdeal_pointIdeal_self]
    ext a
    rw [Ideal.mem_map_iff_of_surjective ew.toRingHom ew.surjective]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal] at hb ⊢
      exact fun hu ↦ hb (by simpa using hu.map ew.symm.toRingHom)
    · intro ha
      refine ⟨ew.symm a, ?_, ew.apply_symm_apply a⟩
      rw [IsLocalRing.mem_maximalIdeal] at ha ⊢
      exact fun hu ↦ ha (by simpa using hu.map ew.toRingHom)
  · have hinj : Function.Injective e :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso e))).injective
    have hne : e w ≠ e z := fun h ↦ hwz (hinj h)
    rw [stalkIdeal_pointIdeal_ne Y hyc hne, stalkIdeal_pointIdeal_ne Z hzc hwz, Ideal.map_top]

/-- Postcomposing a point-blowup tower with an isomorphism preserves `IsPointBlowupTower n`. -/
theorem IsPointBlowupTower.comp_iso_right {n : ℕ} {Z Y W : Scheme.{u}} {f : Z ⟶ Y}
    (hf : IsPointBlowupTower n f) (e : Y ⟶ W) [IsIso e] : IsPointBlowupTower n (f ≫ e) := by
  induction hf generalizing W with
  | zero f => exact .zero (f ≫ e)
  | @succ m Z' Y' _ hdim y hy g hg ih =>
    have ⟨hregW, hdimW⟩ := isRegular_and_dim_of_iso hdim (inv e)
    have hyW : Order.coheight (e y) = 2 := (coheight_eq_of_iso e y).trans hy
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let hyWc := isClosed_singleton_of_coheight_eq_two hdimW hyW
    let Iy := pointIdeal Y' y hyc
    let Iw := pointIdeal W (e y) hyWc
    have hcomap : Iw.comap e = Iy := comap_pointIdeal_of_iso e hyc hyWc
    have hcart_inv : ((Iw.comap e).comap (Iw.blowupToBase ≫ inv e)).IsEffectiveCartier := by
      rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact Iw.isEffectiveCartier_comap_blowupToBase
    let invMap : Iw.blowup ⟶ (Iw.comap e).blowup :=
      (Iw.comap e).blowupLift (Iw.blowupToBase ≫ inv e) hcart_inv
    have hiso_map : IsIso (Iw.blowupMap e) := ⟨⟨invMap,
      ((Iw.comap e).eq_blowupLift _ (by
        rw [Category.assoc, Scheme.IdealSheafData.blowupLift_blowupToBase,
          ← Category.assoc, Iw.blowupMap_blowupToBase, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id])).trans (Iw.comap e).blowupLift_eq_id,
      (Iw.eq_blowupLift _ (by
        rw [Category.assoc, Iw.blowupMap_blowupToBase, ← Category.assoc,
          Scheme.IdealSheafData.blowupLift_blowupToBase, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id])).trans Iw.blowupLift_eq_id⟩⟩
    have heq_bl : ∀ {I₁ I₂ : Y'.IdealSheafData} (_ : I₁ = I₂),
        ∃ (ψ : I₂.blowup ⟶ I₁.blowup), IsIso ψ ∧ ψ ≫ I₁.blowupToBase = I₂.blowupToBase := by
      rintro I₁ _ rfl; exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩
    obtain ⟨ψ, hψ_iso, hψ_fac⟩ := heq_bl hcomap
    have hcomp_eq : (g ≫ Iy.blowupToBase) ≫ e = (g ≫ (ψ ≫ Iw.blowupMap e)) ≫ Iw.blowupToBase := by
      rw [← hψ_fac]; simp [Category.assoc, Iw.blowupMap_blowupToBase]
    rw [hcomp_eq]
    have : IsIso (ψ ≫ Iw.blowupMap e) := inferInstance
    exact @IsPointBlowupTower.succ _ _ _ hregW hdimW (e y) hyW
      (g ≫ (ψ ≫ Iw.blowupMap e)) (ih (ψ ≫ Iw.blowupMap e))

/-- Composing two point-blowup towers yields a point-blowup tower of length `n + m`. -/
theorem IsPointBlowupTower.comp {n m : ℕ} {W Z Y : Scheme.{u}} {g : W ⟶ Z} {f : Z ⟶ Y}
    (hg : IsPointBlowupTower n g) (hf : IsPointBlowupTower m f) :
    IsPointBlowupTower (n + m) (g ≫ f) := by
  induction hf generalizing W n with
  | zero f => simpa using hg.comp_iso_right f
  | succ hdim y hy f' _ ih =>
    rw [← Category.assoc]
    simpa only [Nat.add_assoc] using IsPointBlowupTower.succ hdim y hy (g ≫ f') (ih hg)

/-- The top scheme of a point-blowup tower over a regular surface is a regular surface. -/
theorem IsPointBlowupTower.isRegular_and_dim {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) :
    IsRegular Z ∧ topologicalKrullDim Z ≤ 2 := by
  have aux : ∀ {m : ℕ} {A B : Scheme.{u}} {h : A ⟶ B},
      IsPointBlowupTower m h → IsRegular B → topologicalKrullDim B ≤ 2 →
      IsRegular A ∧ topologicalKrullDim A ≤ 2 := by
    intro m A B h hh
    induction hh with
    | zero f =>
      intro hregB hdimB
      have : IsRegular _ := hregB
      exact isRegular_and_dim_of_iso hdimB f
    | succ hdim' y hy g _ ih =>
      intro _ _
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim' hy
      exact ih hreg_bl hdim_bl
  exact aux hf inferInstance hdim

/-- Extending a point-blowup tower `f : Z ⟶ Y` by blowing up a closed point `z` of coheight `2`
on `Z` yields an `(n + 1)`-step point-blowup tower. -/
theorem IsPointBlowupTower.step {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {f : Z ⟶ Y} (hf : IsPointBlowupTower n f)
    (z : Z) (hz : Order.coheight z = 2) :
    have ⟨_, hdimZ⟩ := hf.isRegular_and_dim hdim
    IsPointBlowupTower (n + 1)
      ((pointIdeal Z z (isClosed_singleton_of_coheight_eq_two hdimZ hz)).blowupToBase ≫ f) := by
  have ⟨hregZ, hdimZ⟩ := hf.isRegular_and_dim hdim
  simpa only [Nat.add_comm] using (IsPointBlowupTower.single hdimZ z hz).comp hf

/-- Every point-blowup tower on a regular surface is a `IsBlowupTower n f`. -/
theorem IsPointBlowupTower.isBlowupTower {n : ℕ} {Z Y : Scheme.{u}} {f : Z ⟶ Y}
    (hf : IsPointBlowupTower n f) : IsBlowupTower n f := by
  induction hf with
  | zero f => exact .zero f
  | succ hdim y hy g _ ih =>
    have : IsModification
        (pointIdeal _ y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowupToBase :=
      isModification_pointBlowupToBase hdim hy
    exact .succ _ g ih

/-- Every point-blowup tower on a regular surface is a proper birational modification. -/
theorem IsPointBlowupTower.isModification {n : ℕ} {Z Y : Scheme.{u}} {f : Z ⟶ Y}
    (hf : IsPointBlowupTower n f) : IsModification f :=
  hf.isBlowupTower.isModification

/-- Every point-blowup tower over a Noetherian regular surface is projective. -/
theorem IsPointBlowupTower.isProjective_of_isNoetherian {n : ℕ} {Z Y : Scheme.{u}}
    [IsNoetherian Y] {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) : IsProjective f :=
  hf.isBlowupTower.isProjective_of_isNoetherian

/-- Every point-blowup tower over a Noetherian regular surface collapses to a single blowup. -/
theorem IsPointBlowupTower.exists_single_blowup_iso {n : ℕ} {Z Y : Scheme.{u}}
    [IsNoetherian Y] {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) :
    ∃ (C : Y.IdealSheafData) (e : Z ≅ C.blowup), e.hom ≫ C.blowupToBase = f :=
  hf.isBlowupTower.exists_single_blowup_iso

/-- Every point-blowup tower on a regular surface is surjective on underlying spaces. -/
theorem IsPointBlowupTower.surjective {n : ℕ} {Z Y : Scheme.{u}} {f : Z ⟶ Y}
    (hf : IsPointBlowupTower n f) : Function.Surjective f := by
  induction hf with
  | zero f => exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso f))).surjective
  | succ hdim y hy g _ ih =>
    exact (surjective_pointBlowupToBase hdim hy).comp ih

/-- An isomorphism has empty exceptional locus. -/
private lemma exceptionalLocus_eq_empty_of_isIso {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsIso f] :
    f.exceptionalLocus = ∅ := by
  rw [f.exceptionalLocus_eq_preimage_compl, f.maxIsoOpen_eq_top_iff.mpr inferInstance]
  simp

/-- Transport `IsRegularNormalCrossings` backward along a scheme isomorphism. -/
private lemma isRegularNormalCrossings_comap_of_iso {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsIso f]
    {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings) :
    (D.comap f).IsRegularNormalCrossings := by
  have : IsRegular Y := hD.isRegular
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have hstIso (z : Z) : IsIso (f.stalkMap z) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance).2 z
  have hregZ : IsRegular Z := ⟨fun z ↦ by
    obtain ⟨ez, -⟩ := exists_ringEquiv_stalkMap f z (hstIso z)
    have : IsRegularLocalRing (Y.presheaf.stalk (f z)) := ‹IsRegular Y›.isRegularLocalRing_stalk _
    exact IsRegularLocalRing.of_ringEquiv ez⟩
  have hstalk : ∀ z : Z, IsLocalRNC ((D.comap f).stalkIdeal z) := fun z ↦ by
    obtain ⟨ez, hez⟩ := exists_ringEquiv_stalkMap f z (hstIso z)
    exact localRNC_of_ringEquiv ez (by rw [Scheme.IdealSheafData.stalkIdeal_comap, hez])
      (hD.2.2.2 (f z))
  have hrad : (D.comap f).radical = D.comap f := by
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← (D.comap f).radical.stalkIdeal_eq_map_germ U z hzU,
      ← (D.comap f).stalkIdeal_eq_map_germ U z hzU, stalkIdeal_radical]
    obtain ⟨ez, hez⟩ := exists_ringEquiv_stalkMap f z (hstIso z)
    have hDrad : D.radical = D := D.isReduced_subscheme_iff_radical_eq.mp hD.isReduced_subscheme
    have hst_rad : (D.stalkIdeal (f z)).radical = D.stalkIdeal (f z) := by
      rw [← stalkIdeal_radical, hDrad]
    rw [Scheme.IdealSheafData.stalkIdeal_comap, ← hez, ← map_radical_ringEquiv, hst_rad]
  exact ⟨hregZ, isEffectiveCartier_of_forall_localRNC hstalk,
    (D.comap f).isReduced_subscheme_iff_radical_eq.mpr hrad, hstalk⟩

/-- Exceptional locus of `g ≫ π` where `π` is a point blowup on a regular surface and `g` is
surjective equals `g ⁻¹' π.exceptionalLocus ∪ g.exceptionalLocus`. -/
private lemma exceptionalLocus_comp_pointBlowup {Y Z : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy : Order.coheight y = 2)
    (g : Z ⟶ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy)).blowup)
    (hg : Function.Surjective g) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let π := (pointIdeal Y y hyc).blowupToBase
    (g ≫ π).exceptionalLocus = g ⁻¹' π.exceptionalLocus ∪ g.exceptionalLocus := by
  intro hyc π
  let I := pointIdeal Y y hyc
  let Ucompl : Y.Opens := ⟨({y} : Set Y)ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (I.support : Set Y) := by
    rw [support_pointIdeal]; exact disjoint_compl_left
  have hiso_π : IsIso (π ∣_ Ucompl) := I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hπ_exc : π.exceptionalLocus = π ⁻¹' {y} := by
    rw [exceptionalLocus_pointBlowupToBase hdim hy, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, support_pointIdeal]
  have hy_not_max : y ∉ (g ≫ π).maxIsoOpen := by
    intro hmem
    have hiso_max : IsIso ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) :=
      (g ≫ π).isIso_morphismRestrict_maxIsoOpen
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_ne_pointBlowupToBase_eq hdim hy
    obtain ⟨z₁, hz₁⟩ := hg w₁
    obtain ⟨z₂, hz₂⟩ := hg w₂
    have hne_z : z₁ ≠ z₂ := fun h ↦ hne (by rw [← hz₁, ← hz₂, h])
    have hinj : Function.Injective ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (@asIso _ _ _ _ _ hiso_max))).injective
    let u₁ : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme :=
      ⟨z₁, by change π (g z₁) ∈ (g ≫ π).maxIsoOpen; rw [hz₁, hw₁]; exact hmem⟩
    let u₂ : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme :=
      ⟨z₂, by change π (g z₂) ∈ (g ≫ π).maxIsoOpen; rw [hz₂, hw₂]; exact hmem⟩
    have hval (u : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme) :
        (((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u).1 = π (g u.1) :=
      congrArg (fun h : ((g ≫ π) ⁻¹ᵁ (g ≫ π).maxIsoOpen).toScheme ⟶ Y ↦ h u)
        (morphismRestrict_ι (g ≫ π) (g ≫ π).maxIsoOpen)
    have heq : ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u₁ = ((g ≫ π) ∣_ (g ≫ π).maxIsoOpen) u₂ :=
      Subtype.ext ((hval u₁).trans
        ((show π (g z₁) = π (g z₂) by rw [hz₁, hw₁, hz₂, hw₂]).trans (hval u₂).symm))
    exact hne_z (congrArg Subtype.val (hinj heq))
  let eπ := @asIso _ _ _ _ (π ∣_ Ucompl) hiso_π
  have heπ_inv : ∀ (w : (π ⁻¹ᵁ Ucompl).toScheme) (u : Ucompl.toScheme),
      u.1 = π w.1 → eπ.inv u = w := fun w u hwu ↦ by
    have hfac : ((π ∣_ Ucompl) w).1 = π w.1 :=
      congrArg (fun h : (π ⁻¹ᵁ Ucompl).toScheme ⟶ Y ↦ h w) (morphismRestrict_ι π Ucompl)
    have heq_u : (π ∣_ Ucompl) w = u := Subtype.ext (hfac.trans hwu.symm)
    rw [← heq_u]
    exact congrArg (fun h : (π ⁻¹ᵁ Ucompl).toScheme ⟶ (π ⁻¹ᵁ Ucompl).toScheme ↦ h w) eπ.hom_inv_id
  ext z
  simp only [Set.mem_union, Set.mem_preimage, hπ_exc, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hgy : π (g z) = y
    · exact Or.inl hgy
    · refine Or.inr ?_
      rw [Scheme.Hom.mem_exceptionalLocus_iff] at hz ⊢
      intro hgz
      let W₀ : Ucompl.toScheme.Opens := (eπ.inv ≫ (π ⁻¹ᵁ Ucompl).ι) ⁻¹ᵁ g.maxIsoOpen
      let W : Y.Opens := ⟨Ucompl.ι '' (W₀ : Set Ucompl.toScheme),
        Ucompl.ι.isOpenEmbedding.isOpenMap _ W₀.isOpen⟩
      have hWU : W ≤ Ucompl := by rintro _ ⟨u, -, rfl⟩; exact u.2
      have hπW : IsIso (π ∣_ W) :=
        IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) hiso_π hWU
      have hpreW : π ⁻¹ᵁ W ≤ g.maxIsoOpen := by
        intro w hw
        obtain ⟨u, huW₀, huw⟩ := hw
        have hwU : w ∈ π ⁻¹ᵁ Ucompl := hWU ⟨u, huW₀, huw⟩
        change (π ⁻¹ᵁ Ucompl).ι (eπ.inv u) ∈ g.maxIsoOpen at huW₀
        rwa [heπ_inv ⟨w, hwU⟩ u huw] at huW₀
      have hgW : IsIso (g ∣_ π ⁻¹ᵁ W) :=
        IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
          g.isIso_morphismRestrict_maxIsoOpen hpreW
      have hcompW : IsIso ((g ≫ π) ∣_ W) := by
        rw [morphismRestrict_comp]; exact IsIso.comp_isIso' hgW hπW
      have hmemW : π (g z) ∈ W := by
        refine ⟨⟨π (g z), hgy⟩, ?_, rfl⟩
        change (π ⁻¹ᵁ Ucompl).ι (eπ.inv ⟨π (g z), hgy⟩) ∈ g.maxIsoOpen
        rw [heπ_inv ⟨g z, hgy⟩ ⟨π (g z), hgy⟩ rfl]
        exact hgz
      exact hz (((g ≫ π).le_maxIsoOpen_iff.mpr hcompW) hmemW)
  · rintro (hgy | hgz)
    · rw [Scheme.Hom.mem_exceptionalLocus_iff]
      intro hmem; change π (g z) ∈ (g ≫ π).maxIsoOpen at hmem
      rw [hgy] at hmem; exact hy_not_max hmem
    · by_cases hgy : π (g z) = y
      · rw [Scheme.Hom.mem_exceptionalLocus_iff]
        intro hmem; change π (g z) ∈ (g ≫ π).maxIsoOpen at hmem
        rw [hgy] at hmem; exact hy_not_max hmem
      · rw [Scheme.Hom.mem_exceptionalLocus_iff] at hgz ⊢
        intro hmem
        let V : Y.Opens := (g ≫ π).maxIsoOpen ⊓ Ucompl
        have hV₁ : IsIso ((g ≫ π) ∣_ V) :=
          IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
            (g ≫ π).isIso_morphismRestrict_maxIsoOpen inf_le_left
        have hV₂ : IsIso (π ∣_ V) :=
          IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
            hiso_π inf_le_right
        rw [morphismRestrict_comp] at hV₁
        have : IsIso (g ∣_ π ⁻¹ᵁ V ≫ π ∣_ V) := hV₁
        have : IsIso (π ∣_ V) := hV₂
        have hgV : IsIso (g ∣_ π ⁻¹ᵁ V) := IsIso.of_isIso_comp_right (g ∣_ π ⁻¹ᵁ V) (π ∣_ V)
        exact hgz ((g.le_maxIsoOpen_iff.mpr hgV) ⟨hmem, hgy⟩)

/-- **RNC stability along any point-blowup tower on a regular surface**: for any regular normal
crossings divisor `D` on a regular surface `Y` and any point-blowup tower `f : Z ⟶ Y`, there
exists a regular normal crossings divisor `E` on `Z` whose support equals
`f ⁻¹' D.support ∪ f.exceptionalLocus`. -/
theorem IsPointBlowupTower.exists_isRegularNormalCrossings_preimage_union_exceptional
    {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    {f : Z ⟶ Y} (hf : IsPointBlowupTower n f)
    {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings) :
    ∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
      (E.support : Set Z) = f ⁻¹' (D.support : Set Y) ∪ f.exceptionalLocus := by
  have aux : ∀ {m : ℕ} {A B : Scheme.{u}} {h : A ⟶ B},
      IsPointBlowupTower m h → IsRegular B → topologicalKrullDim B ≤ 2 →
      ∀ {DB : B.IdealSheafData}, DB.IsRegularNormalCrossings →
      ∃ E : A.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set A) = h ⁻¹' (DB.support : Set B) ∪ h.exceptionalLocus := by
    intro m A B h hh
    induction hh with
    | zero f =>
      intro _ _ DB hDB
      refine ⟨DB.comap f, isRegularNormalCrossings_comap_of_iso f hDB, ?_⟩
      rw [exceptionalLocus_eq_empty_of_isIso f, Set.union_empty,
        Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    | succ hdim' y hy g hg ih =>
      intro _ _ DB hDB
      let hyc := isClosed_singleton_of_coheight_eq_two hdim' hy
      let I := pointIdeal _ y hyc
      let π := I.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim' hy
      let D₁ := ((DB.comap π) * (I.comap π)).radical
      have hD₁ : D₁.IsRegularNormalCrossings :=
        isRegularNormalCrossings_pointBlowup_mul_radical hdim' hy hDB
      obtain ⟨E, hE, hEsupp⟩ := ih hreg_bl hdim_bl hD₁
      refine ⟨E, hE, ?_⟩
      have hD₁_supp : (D₁.support : Set I.blowup) =
          π ⁻¹' (DB.support : Set _) ∪ π.exceptionalLocus := by
        dsimp only [D₁]
        rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_mul,
          Closeds.coe_sup, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
          exceptionalLocus_pointBlowupToBase hdim' hy]
      rw [hEsupp, hD₁_supp, Set.preimage_union, Set.union_assoc,
        ← exceptionalLocus_comp_pointBlowup hdim' hy g hg.surjective]
      rfl
  exact aux hf inferInstance hdim hD

/-- **RNC exceptional divisor of any point-blowup tower on a regular surface**: the reduced
exceptional locus of any point-blowup tower `f : Z ⟶ Y` on a regular surface `Y` is the support
of a regular normal crossings divisor `E` on `Z`. -/
theorem IsPointBlowupTower.exists_isRegularNormalCrossings_exceptional
    {n : ℕ} {Z Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    {f : Z ⟶ Y} (hf : IsPointBlowupTower n f) :
    ∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
      (E.support : Set Z) = f.exceptionalLocus := by
  obtain ⟨E, hE, hsupp⟩ := hf.exists_isRegularNormalCrossings_preimage_union_exceptional hdim
    (Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular Y)
  refine ⟨E, hE, ?_⟩
  rw [hsupp, Scheme.IdealSheafData.support_top]
  simp

end SurfacePointBlowupTower

end AlgebraicGeometry
