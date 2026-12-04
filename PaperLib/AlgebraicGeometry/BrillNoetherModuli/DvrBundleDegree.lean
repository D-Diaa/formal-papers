/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurveDetDegree
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.SpecialFiber.EffectiveCartier
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Flat invariance of vector-bundle degree over a DVR

For a prestable curve family `π : 𝒳 ⟶ Spec R` over a discrete valuation ring `R` whose generic
fiber `𝒳_η` and special fiber `𝒳_0` are regular proper curves, this module proves:

1. `𝒳` is Noetherian, regular, and integral (`isNoetherian_of_prestableFamily_dvr`,
   `isRegular_of_prestableFamily_dvr`, `isIntegral_of_prestableFamily_dvr`).
2. Every line bundle class on `𝒳` has the same Euler-characteristic degree on `𝒳_η` and
   `𝒳_0` (`eulerDegree_pullback_genericFiber_eq_specialFiber`), proved by reducing via the
   Picard–class group isomorphism `weilClassGroupEquivLineBundleClass` to prime divisors: the
   special fiber is principal
   (`mk_toInvertibleSheaf_ker_specialFiberι_of_isDiscreteValuationRing`), while every horizontal
   prime divisor is a finite flat relative effective Cartier divisor whose rank is locally constant
   on `Spec R`.
3. Every constant-rank vector bundle `ℰ` on `𝒳` satisfies
   `deg(ℰ_η) = deg(ℰ_0)` (`vectorBundleDegree_genericFiber_eq_specialFiber`), via
   `vectorBundleDegree_eq_eulerDegree_determinant` and `pullbackDeterminantIso`.

## Main declarations

* `TauCeti.AlgebraicGeometry.isNoetherian_of_prestableFamily_dvr`,
  `TauCeti.AlgebraicGeometry.isRegular_of_prestableFamily_dvr`,
  `TauCeti.AlgebraicGeometry.isIntegral_of_prestableFamily_dvr`.
* `TauCeti.AlgebraicGeometry.eulerDegree_pullback_genericFiber_eq_specialFiber`: flat invariance
  of line-bundle Euler degree over a DVR.
* `TauCeti.AlgebraicGeometry.vectorBundleDegree_genericFiber_eq_specialFiber`: flat invariance of
  vector-bundle degree over a DVR.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Every stalk of a regular proper curve over a field is a regular local ring. -/
private lemma isRegularLocalRing_stalk_of_isCurveOver (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.1)] (x : C) :
    IsRegularLocalRing (C.presheaf.stalk x) := by
  by_cases hx : x = genericPoint C
  · subst hx
    let : Field (C.presheaf.stalk (genericPoint C)) := inferInstanceAs (Field C.functionField)
    exact inferInstance
  · have hco : Order.coheight x = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le).mpr hx
    have : IsDiscreteValuationRing (C.presheaf.stalk x) :=
      ‹∀ y : CodimensionOnePoint C,
        IsDiscreteValuationRing (C.presheaf.stalk y.1)› ⟨x, hco⟩
    exact inferInstance

/-- In `Spec R` for a DVR `R`, every point other than the closed point is the generic point. -/
private lemma eq_genericPoint_of_ne_closedPoint_dvr (R : CommRingCat.{u})
    [IsDomain R] [IsDiscreteValuationRing R] {p : Spec R}
    (hp : p ≠ IsLocalRing.closedPoint (R := R)) :
    p = genericPoint (Spec R) := by
  rw [genericPoint_eq_bot_of_affine R]
  refine PrimeSpectrum.ext ?_
  by_contra hne
  have hmax : p.asIdeal.IsMaximal := p.isPrime.isMaximal hne
  exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax))

/-- The total space of a prestable family over a discrete valuation ring is Noetherian. -/
theorem isNoetherian_of_prestableFamily_dvr
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π] :
    IsNoetherian 𝒳 := by
  have : IsLocallyNoetherian 𝒳 := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace 𝒳 := ⟨by
    have hcomp : IsCompact (π ⁻¹' (Set.univ : Set (Spec R))) :=
      QuasiCompact.isCompact_preimage (f := π) (Set.univ : Set (Spec R)) isOpen_univ isCompact_univ
    simpa using hcomp⟩
  exact {}

/-- The total space of a prestable DVR family with regular proper fibers is regular. -/
theorem isRegular_of_prestableFamily_dvr
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)] :
    TauCeti.AlgebraicGeometry.IsRegular 𝒳 := by
  have : IsNoetherian 𝒳 := isNoetherian_of_prestableFamily_dvr R π
  rw [TauCeti.AlgebraicGeometry.isRegular_iff_forall_stalk]
  refine ⟨inferInstance, fun x ↦ ?_⟩
  by_cases hx : π x = IsLocalRing.closedPoint (R := R)
  · have hI₀ : (specialFiberι R π).ker.IsEffectiveCartier :=
      TauCeti.isEffectiveCartier_ker_specialFiberι_of_isDiscreteValuationRing π
    have hx_mem : x ∈ (specialFiberι R π).ker.support := by
      change x ∈ ((specialFiberι R π).ker.support : Set 𝒳)
      rw [Scheme.Hom.support_ker, TauCeti.range_specialFiberι]
      exact subset_closure hx
    rw [TauCeti.ker_specialFiberι R π] at hI₀ hx_mem
    let e := TauCeti.specialFiberIsoSubscheme R π
    refine hI₀.isRegularLocalRing_stalk_of_mem_support (fun y ↦ ?_) hx_mem
    have : IsRegularLocalRing ((specialFiber R π).left.presheaf.stalk (e.inv y)) :=
      isRegularLocalRing_stalk_of_isCurveOver (IsLocalRing.ResidueField R) (e.inv y)
    exact IsRegularLocalRing.of_ringEquiv
      (asIso (e.inv.stalkMap y)).commRingCatIsoToRingEquiv
  · have hgen : π x = genericPoint (Spec R) :=
      eq_genericPoint_of_ne_closedPoint_dvr R hx
    have hx_range : x ∈ Set.range (genericFiberι R (FractionRing R) π) := by
      have hfib : x ∈ Set.range (π.fiberι (genericPoint (Spec R))) := by
        rw [Scheme.Hom.range_fiberι]
        exact hgen
      obtain ⟨z, hz⟩ := hfib
      refine ⟨(TauCeti.genericFiberIsoFiberGenericPoint (K := FractionRing R) π).inv z, ?_⟩
      rw [← TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberι (K := FractionRing R) π,
        ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
      exact hz
    obtain ⟨y, hy⟩ := hx_range
    have : IsOpenImmersion (genericFiberι R (FractionRing R) π) :=
      TauCeti.isOpenImmersion_genericFiberι R (FractionRing R) π
    have hreg : IsRegularLocalRing
        ((genericFiber R (FractionRing R) π).left.presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_isCurveOver (FractionRing R) y
    have hst : IsRegularLocalRing (𝒳.presheaf.stalk (genericFiberι R (FractionRing R) π y)) :=
      IsRegularLocalRing.of_ringEquiv
        (asIso ((genericFiberι R (FractionRing R) π).stalkMap y)).commRingCatIsoToRingEquiv.symm
    rwa [hy] at hst

/-- The total space of a prestable DVR family with regular proper fibers is integral. -/
theorem isIntegral_of_prestableFamily_dvr
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)] :
    IsIntegral 𝒳 := by
  have : IsNoetherian 𝒳 := isNoetherian_of_prestableFamily_dvr R π
  have hreg : TauCeti.AlgebraicGeometry.IsRegular 𝒳 := isRegular_of_prestableFamily_dvr R π
  have : ∀ x : 𝒳, IsRegularLocalRing (𝒳.presheaf.stalk x) :=
    (TauCeti.AlgebraicGeometry.isRegular_iff_forall_stalk.mp hreg).2
  let j := genericFiberι R (FractionRing R) π
  have : IsOpenImmersion j := TauCeti.isOpenImmersion_genericFiberι R (FractionRing R) π
  have : IsNoetherian (genericFiber R (FractionRing R) π).left :=
    Scheme.IsCurveOver.isNoetherian (FractionRing R) _
  have : QuasiCompact j :=
    ⟨fun U _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact (j ⁻¹' U)⟩
  have : IsSchemeTheoreticallyDominant j :=
    TauCeti.isSchemeTheoreticallyDominant_genericFiberι R (FractionRing R)
      (FaithfulSMul.algebraMap_injective R (FractionRing R)) π
  have hdom : IsDominant j := inferInstance
  have hirr_range : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
  have hirr_univ : IsIrreducible (Set.univ : Set 𝒳) := by
    rw [← hdom.denseRange.closure_eq]
    exact hirr_range.closure
  have : IrreducibleSpace 𝒳 :=
    { isPreirreducible_univ := hirr_univ.isPreirreducible
      toNonempty := by obtain ⟨x, -⟩ := hirr_univ.nonempty; exact ⟨x⟩ }
  have : ConnectedSpace 𝒳 := inferInstance
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk 𝒳

/-- Every point of a prestable curve family over a discrete valuation ring has coheight at most 2.
-/
private lemma coheight_le_two_of_prestableFamily_dvr
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π] (x : 𝒳) :
    Order.coheight x ≤ 2 := by
  have : IsLocallyNoetherian 𝒳 := LocallyOfFiniteType.isLocallyNoetherian π
  have h1 : topologicalKrullDim 𝒳 ≤ topologicalKrullDim (Spec R) + (1 : ℕ) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) π
  have hR : topologicalKrullDim (Spec R) ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum R) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.mp inferInstance
  have h2 : topologicalKrullDim 𝒳 ≤ ((2 : ℕ∞) : WithBot ℕ∞) := by
    rw [Nat.cast_one] at h1
    exact h1.trans ((add_le_add hR le_rfl).trans (le_of_eq rfl))
  exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans h2)

/-- For any codimension-one point `η` of a regular integral Noetherian scheme `X` of dimension at
most 2, the effective Cartier divisor associated with the vanishing ideal of `closure {η}` maps to
the prime Weil divisor `WeilDivisor.ofPoint η`. -/
private lemma toWeilDivisor_toCartierDivisor_vanishingIdeal
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X]
    (hdim : ∀ x : X, Order.coheight x ≤ 2) (η : CodimensionOnePoint X) :
    (Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
      hdim η.2).toCartierDivisor.toWeilDivisor = WeilDivisor.ofPoint η := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {η.1}, isClosed_closure⟩
  have hI : I.IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
      hdim η.2
  apply WeilDivisor.ext
  intro η'
  obtain ⟨U, hη'U, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI η'.1
  have : Nonempty U.1 := ⟨⟨η'.1, hη'U⟩⟩
  let f : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.1 a)
    (hI.germToFunctionField_ne_zero_of_ideal_eq_span hUa)
  have hord : WeilDivisor.coeff hI.toCartierDivisor.toWeilDivisor η' =
      X.ord (algebraMap (X.presheaf.stalk η'.1) X.functionField
        (X.presheaf.germ U.1 η'.1 hη'U a)) η'.1 := by
    rw [TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
      hI.toCartierDivisor η' hη'U f
      (hI.toCartierDivisor_restrict_of_ideal_eq_span U hUa).symm]
    change X.ord (X.germToFunctionField U.1 a) η'.1 = _
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hη'U]
  rw [hord]
  by_cases heq : η' = η
  · subst heq
    rw [WeilDivisor.coeff_ofPoint_self]
    have hmap : (I.ideal U).map (X.presheaf.germ U.1 η'.1 hη'U).hom =
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η'.1)).comap
          (X.presheaf.stalkSpecializes specializes_rfl).hom :=
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
        hη'U specializes_rfl
    rw [hUa, Ideal.map_span, Set.image_singleton] at hmap
    exact Scheme.ord_algebraMap_stalk_eq_one η'.2 specializes_rfl hmap.symm
  · rw [WeilDivisor.coeff_ofPoint_of_ne heq]
    have hnotsp : ¬ (η.1 ⤳ η'.1) := by
      intro hsp
      have hne_pt : η.1 ≠ η'.1 := fun h ↦ heq (Subtype.ext h.symm)
      have hlt : η'.1 < η.1 := ⟨hsp, fun hba ↦ hne_pt (Specializes.antisymm hsp hba).eq⟩
      have hco : Order.coheight η.1 < Order.coheight η'.1 :=
        Order.coheight_strictAnti hlt
          (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top η.1)
      rw [η.2, η'.2] at hco
      exact lt_irrefl _ hco
    have hmap : (I.ideal U).map (X.presheaf.germ U.1 η'.1 hη'U).hom = ⊤ :=
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes
        hη'U hnotsp
    rw [hUa, Ideal.map_span, Set.image_singleton] at hmap
    have hunit : IsUnit (X.presheaf.germ U.1 η'.1 hη'U a) :=
      Ideal.span_singleton_eq_top.mp hmap
    have hne0 : X.presheaf.germ U.1 η'.1 hη'U a ≠ 0 := hunit.ne_zero
    have hnotmem : X.presheaf.germ U.1 η'.1 hη'U a ∉
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η'.1)).comap
          (X.presheaf.stalkSpecializes specializes_rfl).hom := by
      intro hmem
      have hmem' : X.presheaf.germ U.1 η'.1 hη'U a ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk η'.1) := by
        simpa using hmem
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem' hunit
    exact (Scheme.ord_algebraMap_stalk_eq_zero_iff η'.2 specializes_rfl hne0).mpr hnotmem

/-- The unique point of `Spec (FractionRing R)` maps to `genericPoint (Spec R)`. -/
private lemma specMap_fractionRing_apply (R : CommRingCat.{u}) [IsDomain R]
    (s : Spec (.of (FractionRing R))) :
    Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) s = genericPoint (Spec R) := by
  rw [genericPoint_eq_bot_of_affine R]
  refine PrimeSpectrum.ext ?_
  have := s.isPrime
  have hsbot : s.asIdeal = ⊥ := Ideal.eq_bot_of_prime s.asIdeal
  ext r
  change algebraMap R (FractionRing R) r ∈ s.asIdeal ↔ r ∈ (⊥ : Ideal R)
  rw [hsbot, Ideal.mem_bot, Ideal.mem_bot]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R (FractionRing R))

/-- The unique point of `Spec (ResidueField R)` maps to `closedPoint R`. -/
private lemma specMap_residueField_apply (R : CommRingCat.{u}) [IsLocalRing R]
    (s : Spec (.of (IsLocalRing.ResidueField R))) :
    Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) s =
      IsLocalRing.closedPoint (R := R) := by
  refine PrimeSpectrum.ext ?_
  have := s.isPrime
  have hsbot : s.asIdeal = ⊥ := Ideal.eq_bot_of_prime s.asIdeal
  ext r
  change algebraMap R (IsLocalRing.ResidueField R) r ∈ s.asIdeal ↔
    r ∈ IsLocalRing.maximalIdeal R
  rw [hsbot, Ideal.mem_bot, IsLocalRing.ResidueField.algebraMap_eq,
    IsLocalRing.residue_eq_zero_iff]

/-- A vertical codimension-one point of `𝒳` has vanishing ideal equal to
`(specialFiberι R π).ker`, so its ideal sheaf is trivial in `Pic(𝒳)`. -/
private lemma vanishingIdeal_eq_ker_specialFiberι_of_vertical
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [IsIntegral 𝒳] [IsNoetherian 𝒳]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    {η : CodimensionOnePoint 𝒳} (hη : π η.1 = IsLocalRing.closedPoint (R := R)) :
    Scheme.IdealSheafData.vanishingIdeal ⟨closure {η.1}, isClosed_closure⟩ =
      (specialFiberι R π).ker := by
  have hle : (specialFiberι R π).ker ≤
      Scheme.IdealSheafData.vanishingIdeal ⟨closure {η.1}, isClosed_closure⟩ :=
    π.ker_specialFiberι_le_vanishingIdeal_closure_singleton hη
  refine le_antisymm ?_ hle
  let i := specialFiberι R π
  have : IsClosedImmersion i := TauCeti.isClosedImmersion_specialFiberι R π
  let η₀ : (specialFiber R π).left := genericPoint (specialFiber R π).left
  have hrange : Set.range i = closure {i η₀} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [← Set.image_univ, ← genericPoint_spec (specialFiber R π).left]
      exact (image_closure_subset_closure_image i.continuous).trans (by rw [Set.image_singleton])
    · exact i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨η₀, rfl⟩)
  have hη_in : η.1 ∈ closure {i η₀} := by
    rw [← hrange, TauCeti.range_specialFiberι]
    exact hη
  have hsp : i η₀ ⤳ η.1 := specializes_iff_mem_closure.mpr hη_in
  have hπ0 : π (i η₀) = IsLocalRing.closedPoint (R := R) := by
    have : i η₀ ∈ Set.range i := ⟨η₀, rfl⟩
    rwa [TauCeti.range_specialFiberι] at this
  have hne_gen : i η₀ ≠ genericPoint 𝒳 := by
    intro heq
    have hmax_ne : IsLocalRing.maximalIdeal R ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field R
    exact π.base_genericPoint_ne_closedPoint hmax_ne (heq ▸ hπ0)
  have hco_pos : 0 < Order.coheight (i η₀) := by
    have hsp0 : genericPoint 𝒳 ⤳ i η₀ := genericPoint_specializes (i η₀)
    have hlt0 : i η₀ < genericPoint 𝒳 :=
      ⟨hsp0, fun hba ↦ hne_gen (Specializes.antisymm hsp0 hba).eq.symm⟩
    have hlt : Order.coheight (genericPoint 𝒳) < Order.coheight (i η₀) :=
      Order.coheight_strictAnti hlt0
        (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top (genericPoint 𝒳))
    exact lt_of_le_of_lt bot_le hlt
  have hη_eq : i η₀ = η.1 := by
    by_contra hne
    have hlt1 : η.1 < i η₀ := ⟨hsp, fun hba ↦ hne (Specializes.antisymm hsp hba).eq⟩
    have hlt : Order.coheight (i η₀) < Order.coheight η.1 :=
      Order.coheight_strictAnti hlt1
        (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top (i η₀))
    rw [η.2] at hlt
    have h1le : (1 : ℕ∞) ≤ Order.coheight (i η₀) := Order.one_le_iff_pos.mpr hco_pos
    exact not_lt_of_ge h1le hlt
  have hsub :
      Set.range i ⊆ (⟨closure {η.1}, isClosed_closure⟩ : TopologicalSpace.Closeds 𝒳) := by
    change Set.range i ⊆ closure {η.1}
    rw [hrange, hη_eq]
  exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hsub

/-- For any horizontal codimension-one point `η` of `𝒳`, the vanishing ideal of `closure {η}`
is a relative effective Cartier divisor over `Spec R`. -/
private lemma isRelativeEffectiveCartier_vanishingIdeal_of_horizontal
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [TauCeti.AlgebraicGeometry.IsRegular 𝒳]
    {η : CodimensionOnePoint 𝒳} (hη : π η.1 ≠ IsLocalRing.closedPoint (R := R)) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {η.1}, isClosed_closure⟩).IsRelativeEffectiveCartier π := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {η.1}, isClosed_closure⟩
  have hI : I.IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
      (coheight_le_two_of_prestableFamily_dvr R π) η.2
  refine (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff I π).mpr ⟨hI, ?_⟩
  let Z := I.subscheme
  let fZ : Z ⟶ Spec R := I.subschemeι ≫ π
  let gZ := genericFiberι R (FractionRing R) fZ
  have hgenZ : fZ (genericPoint Z) = genericPoint (Spec R) := by
    have hpt : fZ (genericPoint Z) = π η.1 := by
      dsimp only [fZ]
      rw [Scheme.Hom.comp_apply,
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    rw [hpt]
    exact eq_genericPoint_of_ne_closedPoint_dvr R hη
  have hmem : genericPoint Z ∈ Set.range gZ := by
    have hfib : genericPoint Z ∈ Set.range (fZ.fiberι (genericPoint (Spec R))) := by
      rw [Scheme.Hom.range_fiberι]
      exact hgenZ
    obtain ⟨w, hw⟩ := hfib
    refine ⟨(TauCeti.genericFiberIsoFiberGenericPoint (K := FractionRing R) fZ).inv w, ?_⟩
    dsimp only [gZ]
    rw [← TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberι (K := FractionRing R) fZ,
      ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    exact hw
  have hdense : DenseRange gZ := by
    rw [DenseRange, dense_iff_closure_eq]
    refine Set.eq_univ_of_subset ?_ (genericPoint_spec Z)
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  have : IsDominant gZ := ⟨hdense⟩
  have : IsSchemeTheoreticallyDominant gZ := IsSchemeTheoreticallyDominant.of_isDominant gZ
  exact TauCeti.flat_of_isSchemeTheoreticallyDominant_genericFiberι (FractionRing R) fZ

/-- For a prime divisor `I_η` on `𝒳`, the Euler degrees of the pullbacks of `[I_η]` to the
generic and special fibers coincide. -/
private lemma eulerDegree_pullback_vanishingIdeal_eq
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [IsIntegral 𝒳] [IsNoetherian 𝒳] [TauCeti.AlgebraicGeometry.IsRegular 𝒳]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    (hη_hom : (genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)) =
      (genericFiber R (FractionRing R) π).hom)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    (h0_hom : (specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)) =
      (specialFiber R π).hom)
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    (η : CodimensionOnePoint 𝒳) :
    let hI :=
      Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
        (coheight_le_two_of_prestableFamily_dvr R π) η.2
    (LineBundleClass.pullback (genericFiberι R (FractionRing R) π)
        (LineBundleClass.mk hI.toInvertibleSheaf)).eulerDegree (FractionRing R) =
      (LineBundleClass.pullback (specialFiberι R π)
        (LineBundleClass.mk hI.toInvertibleSheaf)).eulerDegree (IsLocalRing.ResidueField R) := by
  intro hI
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {η.1}, isClosed_closure⟩
  let j := genericFiberι R (FractionRing R) π
  let i := specialFiberι R π
  by_cases hvert : π η.1 = IsLocalRing.closedPoint (R := R)
  · have hIeq : I = i.ker := vanishingIdeal_eq_ker_specialFiberι_of_vertical R π hvert
    have hI0 : i.ker.IsEffectiveCartier :=
      TauCeti.isEffectiveCartier_ker_specialFiberι_of_isDiscreteValuationRing π
    have htriv : LineBundleClass.mk hI.toInvertibleSheaf = 1 := by
      rw [LineBundleClass.mk_toInvertibleSheaf_congr hI hI0 hIeq,
        TauCeti.mk_toInvertibleSheaf_ker_specialFiberι_of_isDiscreteValuationRing π hI0]
    rw [htriv, LineBundleClass.pullback_one, LineBundleClass.pullback_one,
      LineBundleClass.eulerDegree_one, LineBundleClass.eulerDegree_one]
  · have hrel : I.IsRelativeEffectiveCartier π :=
      isRelativeEffectiveCartier_vanishingIdeal_of_horizontal R π hvert
    have hfin : IsFinite (I.subschemeι ≫ π) := hrel.isFinite
    have hflat : Flat (I.subschemeι ≫ π) := hrel.flat
    have hloc : IsLocallyConstant (I.subschemeι ≫ π).finrank := hrel.isLocallyConstant_finrank
    have hconn : ConnectedSpace (Spec R) := inferInstance
    have hrk_eq : (I.subschemeι ≫ π).finrank (genericPoint (Spec R)) =
        (I.subschemeι ≫ π).finrank (IsLocalRing.closedPoint (R := R)) :=
      hloc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    have hI_K : (I.comap j).IsEffectiveCartier :=
      (hrel.comap_of_isPullback
        (TauCeti.isPullback_genericFiber R (FractionRing R) π)).isEffectiveCartier
    have hI_0 : (I.comap i).IsEffectiveCartier :=
      (hrel.comap_of_isPullback (TauCeti.isPullback_specialFiber R π)).isEffectiveCartier
    have hfin_K : IsFinite ((I.comap j).subschemeι ≫
        ((genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)))) := by
      have : RelativeDimensionLE 1
          ((genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R))) :=
        (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field _).mpr
          (by exact_mod_cast
            (Scheme.IsCurveOver.topologicalKrullDim_eq_one (FractionRing R)).le)
      exact hI_K.isFinite_subschemeι_comp
    have hfin_0 : IsFinite ((I.comap i).subschemeι ≫
        ((specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)))) := by
      have : RelativeDimensionLE 1
          ((specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R))) :=
        (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field _).mpr
          (by exact_mod_cast
            (Scheme.IsCurveOver.topologicalKrullDim_eq_one (IsLocalRing.ResidueField R)).le)
      exact hI_0.isFinite_subschemeι_comp
    have : IsNoetherian (genericFiber R (FractionRing R) π).left :=
      Scheme.IsCurveOver.isNoetherian (FractionRing R) _
    have : IsNoetherian (specialFiber R π).left :=
      Scheme.IsCurveOver.isNoetherian (IsLocalRing.ResidueField R) _
    have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
      (FractionRing R) (X := (genericFiber R (FractionRing R) π).left) 0
    have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
      (FractionRing R) (X := (genericFiber R (FractionRing R) π).left) 1
    have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
      (IsLocalRing.ResidueField R) (X := (specialFiber R π).left) 0
    have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
      (IsLocalRing.ResidueField R) (X := (specialFiber R π).left) 1
    rw [hI.pullback_mk_toInvertibleSheaf hI_K, hI.pullback_mk_toInvertibleSheaf hI_0,
      LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
      hI_K.eulerDegree_toInvertibleSheaf (FractionRing R) _ default,
      hI_0.eulerDegree_toInvertibleSheaf (IsLocalRing.ResidueField R) _ default]
    have hK_rk : ((I.comap j).subschemeι ≫
        ((genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)))).finrank
          default = (I.subschemeι ≫ π).finrank (genericPoint (Spec R)) := by
      rw [hη_hom, I.finrank_comap_of_isPullback π j _ _
        (TauCeti.isPullback_genericFiber R (FractionRing R) π) default,
        specMap_fractionRing_apply R default]
    have h0_rk : ((I.comap i).subschemeι ≫
        ((specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)))).finrank
          default = (I.subschemeι ≫ π).finrank (IsLocalRing.closedPoint (R := R)) := by
      rw [h0_hom, I.finrank_comap_of_isPullback π i _ _
        (TauCeti.isPullback_specialFiber R π) default,
        specMap_residueField_apply R default]
    rw [hK_rk, h0_rk, hrk_eq]

/-- **Flat invariance of line-bundle Euler degree over a DVR**: every line bundle class on the
total space of a prestable DVR family with regular proper fibers has the same Euler-characteristic
degree on the generic and special fibers. -/
theorem eulerDegree_pullback_genericFiber_eq_specialFiber
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    (hη_hom : (genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)) =
      (genericFiber R (FractionRing R) π).hom)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    (h0_hom : (specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)) =
      (specialFiber R π).hom)
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    (L : LineBundleClass 𝒳) :
    (LineBundleClass.pullback (genericFiberι R (FractionRing R) π) L).eulerDegree
        (FractionRing R) =
      (LineBundleClass.pullback (specialFiberι R π) L).eulerDegree
        (IsLocalRing.ResidueField R) := by
  have : IsNoetherian 𝒳 := isNoetherian_of_prestableFamily_dvr R π
  have : TauCeti.AlgebraicGeometry.IsRegular 𝒳 := isRegular_of_prestableFamily_dvr R π
  have : IsIntegral 𝒳 := isIntegral_of_prestableFamily_dvr R π
  have : IsNoetherian (genericFiber R (FractionRing R) π).left :=
    Scheme.IsCurveOver.isNoetherian (FractionRing R) _
  have : IsNoetherian (specialFiber R π).left :=
    Scheme.IsCurveOver.isNoetherian (IsLocalRing.ResidueField R) _
  have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
    (FractionRing R) (X := (genericFiber R (FractionRing R) π).left) 1
  have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
    (IsLocalRing.ResidueField R) (X := (specialFiber R π).left) 1
  let j := genericFiberι R (FractionRing R) π
  let i := specialFiberι R π
  let Δ : Additive (LineBundleClass 𝒳) →+ ℤ :=
    { toFun := fun a ↦
        (LineBundleClass.pullback j a.toMul).eulerDegree (FractionRing R) -
          (LineBundleClass.pullback i a.toMul).eulerDegree (IsLocalRing.ResidueField R)
      map_zero' := by
        change (LineBundleClass.pullback j 1).eulerDegree (FractionRing R) -
            (LineBundleClass.pullback i 1).eulerDegree (IsLocalRing.ResidueField R) = 0
        rw [LineBundleClass.pullback_one, LineBundleClass.pullback_one,
          LineBundleClass.eulerDegree_one, LineBundleClass.eulerDegree_one, sub_self]
      map_add' := fun a b ↦ by
        change (LineBundleClass.pullback j (a.toMul * b.toMul)).eulerDegree (FractionRing R) -
            (LineBundleClass.pullback i (a.toMul * b.toMul)).eulerDegree
              (IsLocalRing.ResidueField R) = _
        rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
          LineBundleClass.eulerDegree_mul (FractionRing R)
            (Scheme.IsCurveOver.coheight_le_one (k := FractionRing R)),
          LineBundleClass.eulerDegree_mul (IsLocalRing.ResidueField R)
            (Scheme.IsCurveOver.coheight_le_one (k := IsLocalRing.ResidueField R))]
        ring }
  have : ∀ x : 𝒳, UniqueFactorizationMonoid (𝒳.presheaf.stalk x) :=
    fun x ↦ IsRegular.uniqueFactorizationMonoid_stalk x
      (coheight_le_two_of_prestableFamily_dvr R π x)
  let Ψ : SchemeWeilDivisor 𝒳 →+ ℤ :=
    Δ.comp ((TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass
      𝒳).toAddMonoidHom.comp (WeilDivisor.OrderSystem.ofScheme 𝒳).divisorClass)
  have hΨ_zero : ∀ D : SchemeWeilDivisor 𝒳, Ψ D = 0 := by
    intro D
    rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D, map_sum]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [map_zsmul]
    suffices h1 : Ψ (WeilDivisor.ofPoint η) = 0 by rw [h1, smul_zero]
    let hI :=
      Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
        (coheight_le_two_of_prestableFamily_dvr R π) η.2
    have hdiv : WeilDivisor.ofPoint η = hI.toCartierDivisor.toWeilDivisor :=
      (toWeilDivisor_toCartierDivisor_vanishingIdeal
        (coheight_le_two_of_prestableFamily_dvr R π) η).symm
    dsimp only [Ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hdiv,
      Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass_divisorClass,
      hI.toLineBundleClass_toCartierDivisor]
    dsimp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
    rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
      LineBundleClass.eulerDegree_inv (FractionRing R)
        (Scheme.IsCurveOver.coheight_le_one (k := FractionRing R)),
      LineBundleClass.eulerDegree_inv (IsLocalRing.ResidueField R)
        (Scheme.IsCurveOver.coheight_le_one (k := IsLocalRing.ResidueField R)),
      eulerDegree_pullback_vanishingIdeal_eq R π hη_hom h0_hom η, sub_self]
  let c := (TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass
    𝒳).symm (Additive.ofMul L)
  obtain ⟨D, hD⟩ := (WeilDivisor.OrderSystem.ofScheme 𝒳).divisorClass_surjective c
  have hΔL : Δ (Additive.ofMul L) = 0 := by
    have hL : Additive.ofMul L =
        TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass 𝒳
          ((WeilDivisor.OrderSystem.ofScheme 𝒳).divisorClass D) := by
      rw [hD, AddEquiv.apply_symm_apply]
    rw [hL]
    exact hΨ_zero D
  exact sub_eq_zero.mp hΔL

/-- **Flat invariance of vector-bundle degree over a DVR**: for any rank-`r` vector bundle `ℰ`
on a prestable DVR family with regular proper fibers, `deg(ℰ_η) = deg(ℰ_0)`. -/
theorem vectorBundleDegree_genericFiber_eq_specialFiber
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    (hη_hom : (genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)) =
      (genericFiber R (FractionRing R) π).hom)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    (h0_hom : (specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)) =
      (specialFiber R π).hom)
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    {r : ℕ} (ℰ : FixedRank 𝒳 r) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).vectorBundleDegree
        (FractionRing R) =
      ((FixedRank.pullback (specialFiberι R π)).obj ℰ).vectorBundleDegree
        (IsLocalRing.ResidueField R) := by
  let j := genericFiberι R (FractionRing R) π
  let i := specialFiberι R π
  rw [vectorBundleDegree_eq_eulerDegree_determinant (FractionRing R),
    vectorBundleDegree_eq_eulerDegree_determinant (IsLocalRing.ResidueField R)]
  have hK : ((determinant _ r).obj ((FixedRank.pullback j).obj ℰ)).eulerDegree
        (FractionRing R) =
      ((InvertibleSheaf.pullback j).obj ((determinant 𝒳 r).obj ℰ)).eulerDegree
        (FractionRing R) :=
    InvertibleSheaf.eulerDegree_congr (FractionRing R)
      ((SheafOfModules.isInvertible _).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso j r).symm.app ℰ))
  have h0 : ((determinant _ r).obj ((FixedRank.pullback i).obj ℰ)).eulerDegree
        (IsLocalRing.ResidueField R) =
      ((InvertibleSheaf.pullback i).obj ((determinant 𝒳 r).obj ℰ)).eulerDegree
        (IsLocalRing.ResidueField R) :=
    InvertibleSheaf.eulerDegree_congr (IsLocalRing.ResidueField R)
      ((SheafOfModules.isInvertible _).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso i r).symm.app ℰ))
  rw [hK, h0, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk]
  exact eulerDegree_pullback_genericFiber_eq_specialFiber R π hη_hom h0_hom
    (LineBundleClass.mk ((determinant 𝒳 r).obj ℰ))

end

end TauCeti.AlgebraicGeometry
