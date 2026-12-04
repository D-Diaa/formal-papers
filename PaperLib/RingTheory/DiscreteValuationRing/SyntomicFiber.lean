/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.RingHom.StandardSyntomic

import PaperLib.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.Extension.Presentation.Fiber
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.Syntomic.Fiber

/-!
# Local Syntomicity from Fiberwise Conditions over Dimension-One Local Domains

Over a local integral domain `R` of Krull dimension at most one (in particular, any discrete
valuation ring) with maximal ideal `𝔪`, this module proves that a flat, finitely presented
`R`-algebra `B` whose special fiber `𝔪.Fiber B` is locally standard syntomic of relative
dimension `d` and whose generic fiber `(⊥ : Ideal R).Fiber B` has Krull dimension at most `d`
admits a standard syntomic principal open neighborhood `Localization.Away g` of relative
dimension `d` around every prime ideal `q` of `B` lying over `𝔪`.

## Main results

* `exists_notMem_isStandardSyntomicOfRelativeDimension_of_krullDimLE_one`
* `exists_notMem_isStandardSyntomicOfRelativeDimension_of_isDiscreteValuationRing`

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  doi:10.1007/bf02684747.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
-/

namespace PaperLib.RingTheory.DiscreteValuationRing

open TensorProduct IsLocalRing
open PaperLib.RingTheory.KrullDimension

universe u

/-- Over a local integral domain `R` of Krull dimension at most `1`, if `B` is a flat finitely
presented `R`-algebra whose special fiber is locally standard syntomic of relative dimension `d`
and whose generic fiber has Krull dimension `≤ d`, then every prime `q` of `B` lying over
`IsLocalRing.maximalIdeal R` has a standard syntomic neighborhood `Localization.Away g` of
relative dimension `d`. -/
public theorem exists_notMem_isStandardSyntomicOfRelativeDimension_of_krullDimLE_one
    (d : ℕ) {R B : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    [CommRing B] [Algebra R B] [Module.Flat R B] [Algebra.FinitePresentation R B]
    (hspec : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension d)
      (algebraMap (IsLocalRing.maximalIdeal R).ResidueField
        ((IsLocalRing.maximalIdeal R).Fiber B)))
    (hgen : ringKrullDim ((⊥ : Ideal R).Fiber B) ≤ d)
    (q : Ideal B) [q.IsPrime] [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    ∃ g ∉ q,
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d R (Localization.Away g) := by
  let p₀ : Ideal R := IsLocalRing.maximalIdeal R
  -- Step 1: Pick a standard syntomic chart `(p₀.Fiber B)[1/t]` around `q` and lift `t` to `a ∉ q`.
  let Q := PrimeSpectrum.primesOverOrderIsoFiber R B p₀ ⟨q, inferInstance, inferInstance⟩
  have hQ : Q.asIdeal.comap Algebra.TensorProduct.includeRight = q := by
    rw [← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, OrderIso.symm_apply_apply]
  have ⟨s, hs, hst⟩ := hspec
  obtain ⟨t, hts, hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs _ Q.isPrime.ne_top
  have htQ : t ∉ Q.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem t Q.isPrime.isRadical).mp hdisj.symm
  obtain ⟨r₀, hr₀, a, hra⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p₀ t
  have hunit : IsUnit (algebraMap R (p₀.Fiber B) r₀) := by
    rw [IsScalarTower.algebraMap_apply R p₀.ResidueField]
    refine (IsUnit.mk0 _ fun h0 => hr₀ ?_).map _
    rwa [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at h0
  have hta : Associated t ((1 : p₀.ResidueField) ⊗ₜ[R] a) :=
    ⟨hunit.unit, by rw [IsUnit.unit_spec, mul_comm, ← Algebra.smul_def, hra]⟩
  have haq : a ∉ q := by
    rw [← hQ, Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply, ← hra, Algebra.smul_def,
      Ideal.unit_mul_mem_iff_mem _ hunit]
    exact htQ
  have _ : IsLocalization.Away ((1 : p₀.ResidueField) ⊗ₜ[R] a) (Localization.Away t) :=
    IsLocalization.Away.of_associated hta
  let e_fib : p₀.Fiber (Localization.Away a) ≃ₐ[p₀.ResidueField] Localization.Away t :=
    (IsLocalization.Away.tensorProductEquivTMulRight R p₀.ResidueField a _).trans
      ((IsLocalization.algEquiv (.powers ((1 : p₀.ResidueField) ⊗ₜ[R] a)) _ _).restrictScalars _)
  have hstd_t : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d p₀.ResidueField
      (Localization.Away t) := by
    rw [← TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap,
      IsScalarTower.algebraMap_eq p₀.ResidueField (p₀.Fiber B)]
    exact hst t hts
  have hfib : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d p₀.ResidueField
      (p₀.Fiber (Localization.Away a)) := hstd_t.of_algEquiv e_fib.symm
  -- Step 2: Lift a presentation of `p₀.Fiber (B[1/a])` to `B' = B[1/a][1/g']`.
  obtain ⟨ι, σ, _, _, P, hP⟩ := hfib.exists_presentation
  let B₁ := Localization.Away a
  let q' := q.map (algebraMap B B₁)
  have hdisj_a : Disjoint (Submonoid.powers a : Set B) q :=
    (Ideal.disjoint_powers_iff_notMem a ‹q.IsPrime›.isRadical).mpr haq
  have _ : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ q inferInstance hdisj_a
  have hq' : q'.comap (algebraMap B B₁) = q :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj_a
  have _ : q'.LiesOver q := ⟨hq'.symm⟩
  have _ : q'.LiesOver p₀ := .trans q' q p₀
  obtain ⟨g', hg'q, ι', σ', _, _, P', hP'⟩ :=
    Algebra.Presentation.exists_presentation_localizationAway_of_fiber P hP q'
  let B' := Localization.Away g'
  have _ : Module.Flat R B' := .trans R B₁ B'
  -- Step 3: Verify Krull dimension = `d` on both fibers of `B'` over `R`.
  have hloc_away : ∀ {C D : Type u} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
      [Algebra C D] [IsScalarTower R C D] (x : C) [IsLocalization.Away x D] (p : Ideal R)
      [p.IsPrime],
      RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension d)
        (algebraMap p.ResidueField (p.Fiber C)) →
      RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension d)
        (algebraMap p.ResidueField (p.Fiber D)) := by
    intro C D _ _ _ _ _ _ x _ p _ hC
    have hloc := TauCeti.locally_isStandardSyntomicOfRelativeDimension_propertyIsLocal d
    let e := IsLocalization.Away.tensorProductEquivTMulRight R p.ResidueField x D
    have h' := hloc.StableUnderCompositionWithLocalizationAwayTarget
      (Localization.Away ((1 : p.ResidueField) ⊗ₜ[R] x)) ((1 : p.ResidueField) ⊗ₜ[R] x) _ hC
    rw [← IsScalarTower.algebraMap_eq] at h'
    have he : e.symm.toRingEquiv.toRingHom.comp (algebraMap p.ResidueField _) =
        algebraMap p.ResidueField (p.Fiber D) := RingHom.ext e.symm.commutes
    exact he ▸ hloc.respectsIso.left _ e.symm.toRingEquiv h'
  have hB' : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d R B' := by
    refine P'.isStandardSyntomicOfRelativeDimension hP' fun p _ _ => le_antisymm ?_ ?_
    · rcases isPrime_eq_bot_or_maximalIdeal_of_krullDimLE_one p with rfl | rfl
      · let e1 := IsLocalization.Away.tensorProductEquivTMulRight R (⊥ : Ideal R).ResidueField a B₁
        let e2 := IsLocalization.Away.tensorProductEquivTMulRight R (⊥ : Ideal R).ResidueField g' B'
        have hd2 : ringKrullDim ((⊥ : Ideal R).Fiber B') ≤
            ringKrullDim ((⊥ : Ideal R).Fiber B₁) := by
          rw [ringKrullDim_eq_of_ringEquiv e2.toRingEquiv]
          exact ringKrullDim_le_of_isLocalization (.powers ((1 : (⊥ : Ideal R).ResidueField) ⊗ₜ g'))
        have hd1 : ringKrullDim ((⊥ : Ideal R).Fiber B₁) ≤
            ringKrullDim ((⊥ : Ideal R).Fiber B) := by
          rw [ringKrullDim_eq_of_ringEquiv e1.toRingEquiv]
          exact ringKrullDim_le_of_isLocalization (.powers ((1 : (⊥ : Ideal R).ResidueField) ⊗ₜ a))
        exact hd2.trans (hd1.trans hgen)
      · exact TauCeti.ringKrullDim_le_of_locally_isStandardSyntomicOfRelativeDimension
          (hloc_away g' p₀ (hloc_away a p₀ hspec))
    · obtain ⟨m, hm⟩ := Ideal.exists_maximal (p.Fiber B')
      have hdim : (P'.baseChange p.ResidueField).dimension = d := by
        simp [Algebra.Presentation.dimension, hP']
      have h1 := (P'.baseChange p.ResidueField).dimension_le_height_of_isMaximal m
      rw [hdim] at h1
      exact (WithBot.coe_le_coe.mpr h1).trans Ideal.height_le_ringKrullDim_of_isPrime
  -- Step 4: Identify `B' = B[1/a][1/g']` with `Localization.Away (a * g₀)` for `g₀ ∉ q`.
  obtain ⟨m, g₀, hg₀⟩ := IsLocalization.Away.surj a g'
  have hg₀' : Associated (algebraMap B B₁ g₀) g' :=
    ⟨((IsLocalization.Away.algebraMap_isUnit a).pow m).unit⁻¹, by
      rw [Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, hg₀]⟩
  have _ : IsLocalization.Away (a * g₀) B' := IsLocalization.Away.mul_of_associated a g₀ g' hg₀'
  have hg₀q : g₀ ∉ q := by
    rw [← hq', Ideal.mem_comap, ← hg₀,
      Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit a).pow m)]
    exact hg'q
  refine ⟨a * g₀, fun hmem => ?_, hB'.of_algEquiv
    ((IsLocalization.algEquiv (.powers (a * g₀)) B' (Localization.Away (a * g₀))).restrictScalars
      R)⟩
  rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h' | h'
  · exact haq h'
  · exact hg₀q h'

/-- Discrete-valuation-ring specialization of
`exists_notMem_isStandardSyntomicOfRelativeDimension_of_krullDimLE_one`. -/
public theorem exists_notMem_isStandardSyntomicOfRelativeDimension_of_isDiscreteValuationRing
    (d : ℕ) {R B : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B] [Algebra.FinitePresentation R B]
    (hspec : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension d)
      (algebraMap (IsLocalRing.maximalIdeal R).ResidueField
        ((IsLocalRing.maximalIdeal R).Fiber B)))
    (hgen : ringKrullDim ((⊥ : Ideal R).Fiber B) ≤ d)
    (q : Ideal B) [q.IsPrime] [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    ∃ g ∉ q,
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d R (Localization.Away g) :=
  exists_notMem_isStandardSyntomicOfRelativeDimension_of_krullDimLE_one d hspec hgen q

end PaperLib.RingTheory.DiscreteValuationRing
