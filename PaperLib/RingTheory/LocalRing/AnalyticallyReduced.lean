module

public import PaperLib.RingTheory.LocalRing.ZariskiSubspace
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.Henselian.LocalAlgebra.Basic
import PaperLib.RingTheory.UnimodularRow.MonomialSubalgebra
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.Pi
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Analytically Reduced Local Rings and One-Dimensional Normalizations

This module develops:
1. `IsLocalRing.IsAnalyticallyReduced` (reducedness of `AdicCompletion (maximalIdeal R) R`), its
   API, and Cohen–Macaulayness of reduced Noetherian rings of Krull dimension at most `1`.
2. Finite-product decompositions `FractionRing.equivPiMinimalPrimes` and
   `integralClosure.equivPiMinimalPrimes` for reduced Noetherian rings.
3. A principal-ideal complete Nakayama criterion and characteristic-free module-finite
   normalization for complete Noetherian local domains of Krull dimension at most `1`.
4. Faithfully flat descent to analytically reduced Noetherian local rings of Krull dimension at
   most `1` (finite, Noetherian, reduced, semilocal, principal-ideal normalization), DVR
   localizations at maximal ideals when `ringKrullDim R = 1`, and the canonical bijection
   `MaximalSpectrum S ≃ minimalPrimes R` for reduced Noetherian Henselian (e.g. complete) rings.
5. Concrete `[Nontrivial]` witnesses: `PowerSeries ℚ` and `ZMod 4`.

## Main declarations

- `IsLocalRing.IsAnalyticallyReduced`, `IsLocalRing.isAnalyticallyReduced_def`,
  `IsLocalRing.isAnalyticallyReduced_iff`, `IsLocalRing.IsAnalyticallyReduced.isReduced`,
  `IsLocalRing.isAnalyticallyReduced_of_isAdicComplete_of_isReduced`,
  `IsLocalRing.IsAnalyticallyIrreducible.isAnalyticallyReduced`,
  `IsLocalRing.isAnalyticallyReduced_of_ringEquiv`, `IsLocalRing.isAnalyticallyReduced_congr`
- `TauCeti.Ring.isCohenMacaulay_of_isReduced_of_krullDimLE_one`,
  `TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one`
- `FractionRing.equivPiMinimalPrimes`, `FractionRing.equivPiMinimalPrimes_algebraMap`,
  `integralClosure.equivPiMinimalPrimes`, `integralClosure.coe_equivPiMinimalPrimes_apply`,
  `integralClosure.equivPiMinimalPrimes_symm_apply_coe`,
  `integralClosure.isDomain_localization_atPrime`
- `Module.finite_of_finite_quotient_span_singleton_of_isAdicComplete`,
  `Module.finite_integralClosure_of_isAdicComplete_of_krullDimLE_one`
- `IsLocalRing.IsAnalyticallyReduced.finite_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isNoetherianRing_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isReduced_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.finite_maximalSpectrum_integralClosure`,
  `IsLocalRing.nonempty_maximalSpectrum_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isPrincipalIdealRing_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isDomain_localization_atPrime_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isDiscreteValuationRing_localization_atPrime_integralClosure`,
  `integralClosure.maximalSpectrumEquivMinimalPrimes`,
  `integralClosure.mem_maximalSpectrumEquivMinimalPrimes_symm_iff`,
  `IsLocalRing.nonempty_maximalSpectrum_integralClosure_equiv_minimalPrimes`
- `IsLocalRing.isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat`,
  `IsLocalRing.not_isAnalyticallyReduced_zmod_four`
-/

public section

open scoped nonZeroDivisors TensorProduct

/-! ### 1. Analytic reducedness and Cohen–Macaulayness of reduced dimension-one rings -/

namespace IsLocalRing

section AnalyticReducedness

/-- A local ring `R` is analytically reduced if its maximal-ideal adic completion
`AdicCompletion (maximalIdeal R) R` is reduced. -/
@[expose] def IsAnalyticallyReduced (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsReduced (AdicCompletion (maximalIdeal R) R)

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- Definitional unfolding of `IsLocalRing.IsAnalyticallyReduced`. -/
lemma isAnalyticallyReduced_def :
    IsAnalyticallyReduced R = IsReduced (AdicCompletion (maximalIdeal R) R) := rfl

/-- Logical characterization of `IsLocalRing.IsAnalyticallyReduced`. -/
@[simp, grind =]
lemma isAnalyticallyReduced_iff :
    IsAnalyticallyReduced R ↔ IsReduced (AdicCompletion (maximalIdeal R) R) := Iff.rfl

variable {R}

/-- Every Noetherian analytically reduced local ring is reduced. -/
theorem IsAnalyticallyReduced.isReduced [IsNoetherianRing R]
    (h : IsAnalyticallyReduced R) : IsReduced R := by
  have : IsReduced (AdicCompletion (maximalIdeal R) R) := h
  exact isReduced_of_injective (algebraMap R (AdicCompletion (maximalIdeal R) R))
    (AdicCompletion.of_injective (maximalIdeal R) R)

/-- Every complete reduced local ring is analytically reduced. -/
theorem isAnalyticallyReduced_of_isAdicComplete_of_isReduced [IsReduced R]
    [IsAdicComplete (maximalIdeal R) R] : IsAnalyticallyReduced R := by
  let e : R ≃+* AdicCompletion (maximalIdeal R) R :=
    RingEquiv.ofBijective (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (AdicCompletion.of_bijective (maximalIdeal R) R)
  exact isReduced_of_injective e.symm.toRingHom e.symm.injective

/-- Every analytically irreducible local ring is analytically reduced. -/
theorem IsAnalyticallyIrreducible.isAnalyticallyReduced
    (h : IsAnalyticallyIrreducible R) : IsAnalyticallyReduced R := by
  have : IsDomain (AdicCompletion (maximalIdeal R) R) := h
  exact (inferInstance : IsReduced (AdicCompletion (maximalIdeal R) R))

/-- Analytic reducedness transfers along a ring equivalence between local rings. -/
theorem isAnalyticallyReduced_of_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) (h : IsAnalyticallyReduced R) : IsAnalyticallyReduced S := by
  have : IsReduced (AdicCompletion (maximalIdeal R) R) := h
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ e.surjective
  let _ : Algebra S R := e.symm.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap S R) := IsLocalHom.of_surjective _ e.symm.surjective
  have hcomp : (adicCompletionMap R S).comp (adicCompletionMap S R) = RingHom.id _ := by
    refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S) n x)
    rw [RingHom.comp_apply, evalₐ_adicCompletionMap, evalₐ_adicCompletionMap, ← hy,
      Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.id_apply]
    change Ideal.Quotient.mk (maximalIdeal S ^ n) (e (e.symm y)) = _
    rw [e.apply_symm_apply]; exact hy
  exact isReduced_of_injective (adicCompletionMap S R) <|
    Function.LeftInverse.injective (f := adicCompletionMap S R) (g := adicCompletionMap R S)
      (fun x ↦ congrArg (fun f ↦ f x) hcomp)

/-- Analytic reducedness is preserved by ring equivalences between local rings. -/
theorem isAnalyticallyReduced_congr {S : Type*} [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) : IsAnalyticallyReduced R ↔ IsAnalyticallyReduced S :=
  ⟨isAnalyticallyReduced_of_ringEquiv e, isAnalyticallyReduced_of_ringEquiv e.symm⟩

end AnalyticReducedness

end IsLocalRing

namespace TauCeti.Ring

universe u

/-- Every reduced Noetherian commutative ring of Krull dimension at most `1` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_isReduced_of_krullDimLE_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] [Ring.KrullDimLE 1 R] : IsCohenMacaulay R := by
  have hS1 : Module.SatisfiesSerreS 1 R R :=
    ((TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one (R := R)).mp
      inferInstance).2
  refine isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Module.satisfiesSerreS_zero
  · rw [Module.satisfiesSerreS_self_iff] at hS1 ⊢
    intro p _
    have hdim_le : ringKrullDim (Localization.AtPrime p) ≤ 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact Ideal.height_le_ringKrullDim_of_isPrime.trans (Ring.krullDimLE_iff.mp inferInstance)
    have h1n : (1 : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [min_eq_right (hdim_le.trans h1n)]
    simpa only [Nat.cast_one, min_eq_right hdim_le] using hS1 p

/-- Every reduced Noetherian commutative ring of Krull dimension `1` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (hdim : ringKrullDim R = 1) : IsCohenMacaulay R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  exact isCohenMacaulay_of_isReduced_of_krullDimLE_one

end TauCeti.Ring

/-! ### 2. Finite-product decompositions of total rings of fractions and normalizations -/

section ProductDecomposition

private lemma minimalPrimes_isUnit_algebraMap_fractionRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (p : minimalPrimes R) (s : R⁰) :
    IsUnit (algebraMap R (FractionRing (R ⧸ p.1)) s.1) := by
  have : p.1.IsPrime := p.2.1.1
  have hdisj : Disjoint (R⁰ : Set R) (p.1 : Set R) :=
    ((Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors
      (minimalPrimes.finite_of_isNoetherianRing R)).mp p.2).symm
  have hmk_ne : Ideal.Quotient.mk p.1 s.1 ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp (Set.disjoint_left.mp hdisj s.2)
  rw [IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))]
  exact IsLocalization.map_units (FractionRing (R ⧸ p.1))
    ⟨Ideal.Quotient.mk p.1 s.1, mem_nonZeroDivisors_of_ne_zero hmk_ne⟩

private noncomputable def fractionRingToMinimalPrimeAlgHom {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (p : minimalPrimes R) :
    FractionRing R →ₐ[R] FractionRing (R ⧸ p.1) :=
  IsLocalization.liftAlgHom (M := R⁰) (f := Algebra.ofId R (FractionRing (R ⧸ p.1)))
    (minimalPrimes_isUnit_algebraMap_fractionRing p)

private lemma mem_nonZeroDivisors_of_forall_minimalPrimes_notMem {R : Type*} [CommRing R]
    [IsReduced R] {a : R} (ha : ∀ p ∈ minimalPrimes R, a ∉ p) : a ∈ R⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hba
  apply Ideal.injective_pi_quotient_mk_minimalPrimes R
  ext p
  change Ideal.Quotient.mk p.1 b = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hp : p.1.IsPrime := p.2.1.1
  exact (hp.mem_or_mem (hba ▸ p.1.zero_mem)).resolve_left (ha p.1 p.2)

private lemma exists_minimalPrime_separators {R : Type*} [CommRing R] [IsNoetherianRing R] :
    ∃ t : minimalPrimes R → R,
      (∀ p, t p ∉ p.1) ∧ ∀ p q : minimalPrimes R, q ≠ p → t p ∈ q.1 := by
  classical
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let _ : Fintype (minimalPrimes R) := Fintype.ofFinite _
  have hsep (p : minimalPrimes R) :
      ∃ t : R, t ∉ p.1 ∧ ∀ q : minimalPrimes R, q ≠ p → t ∈ q.1 := by
    have hpair (q : minimalPrimes R) (hqp : q ≠ p) : ∃ a : R, a ∈ q.1 ∧ a ∉ p.1 := by
      by_contra hle; push Not at hle
      exact hqp (Subtype.ext (le_antisymm hle (p.2.2 ⟨q.2.1.1, bot_le⟩ hle)))
    choose a ha using fun q : {q : minimalPrimes R // q ≠ p} ↦ hpair q.1 q.2
    let t : R := ∏ q ∈ (Finset.univ.erase p).attach, a ⟨q.1, (Finset.mem_erase.mp q.2).1⟩
    refine ⟨t, fun ht ↦ ?_, fun q hqp ↦ ?_⟩
    · obtain ⟨q, _, hq⟩ := p.2.1.1.prod_mem_iff.mp ht
      exact (ha ⟨q.1, (Finset.mem_erase.mp q.2).1⟩).2 hq
    · have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hsplit := Finset.mul_prod_erase (Finset.univ.erase p).attach
        (fun r ↦ a ⟨r.1, (Finset.mem_erase.mp r.2).1⟩) (Finset.mem_attach _ ⟨q, hq_mem⟩)
      dsimp only [t]; rw [← hsplit]
      exact q.1.mul_mem_right _ (ha ⟨q, hqp⟩).1
  choose t ht_not ht_mem using hsep
  exact ⟨t, ht_not, ht_mem⟩

private lemma fractionRingToPiMinimalPrimes_bijective (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsReduced R] :
    Function.Bijective (AlgHom.pi (fractionRingToMinimalPrimeAlgHom (R := R))) := by
  classical
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let _ : Fintype (minimalPrimes R) := Fintype.ofFinite _
  have hprime (p : minimalPrimes R) : p.1.IsPrime := p.2.1.1
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
    have ha0 : a = 0 := by
      apply Ideal.injective_pi_quotient_mk_minimalPrimes R
      ext p
      have hxp : fractionRingToMinimalPrimeAlgHom p
          (IsLocalization.mk' (FractionRing R) a s) = 0 := congrFun hx p
      have hmul := congrArg
        (fun z ↦ fractionRingToMinimalPrimeAlgHom p (algebraMap R (FractionRing R) s.1) * z) hxp
      rw [mul_zero, ← map_mul, IsLocalization.mk'_spec', AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))] at hmul
      exact IsFractionRing.injective (R ⧸ p.1) (FractionRing (R ⧸ p.1))
        (hmul.trans (map_zero _).symm)
    rw [ha0, IsLocalization.mk'_zero]
  · obtain ⟨t, ht_not, ht_mem⟩ := exists_minimalPrime_separators (R := R)
    intro f
    have hcoord (p : minimalPrimes R) :
        ∃ x : FractionRing R, fractionRingToMinimalPrimeAlgHom p x = f p ∧
          ∀ r : minimalPrimes R, r ≠ p → fractionRingToMinimalPrimeAlgHom r x = 0 := by
      obtain ⟨a', ⟨b', hb'⟩, hfp⟩ := IsLocalization.exists_mk'_eq (R ⧸ p.1)⁰ (f p)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨b, hb_eq⟩ := Ideal.Quotient.mk_surjective b'
      have hb_not : b ∉ p.1 := fun hbp ↦
        nonZeroDivisors.coe_ne_zero ⟨b', hb'⟩ (hb_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hbp)
      let d : R := t p * b + ∑ q ∈ Finset.univ.erase p, t q
      have hd : d ∈ R⁰ := mem_nonZeroDivisors_of_forall_minimalPrimes_notMem fun r hr hdm ↦ by
        let r' : minimalPrimes R := ⟨r, hr⟩
        by_cases hrp : r' = p
        · subst hrp
          have hsum : ∑ q ∈ Finset.univ.erase r', t q ∈ r'.1 :=
            Ideal.sum_mem _ fun q hq ↦ ht_mem q r' (Finset.mem_erase.mp hq).1.symm
          exact ((hprime r').mem_or_mem (by simpa [d] using r'.1.sub_mem hdm hsum)).elim
            (ht_not r') hb_not
        · have htb : t p * b ∈ r'.1 := r'.1.mul_mem_right b (ht_mem p r' hrp)
          have hrem : ∑ q ∈ (Finset.univ.erase p).erase r', t q ∈ r'.1 :=
            Ideal.sum_mem _ fun q hq ↦ ht_mem q r' (Finset.mem_erase.mp hq).1.symm
          have hsplit : d = t r' + (t p * b + ∑ q ∈ (Finset.univ.erase p).erase r', t q) := by
            dsimp only [d]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp, Finset.mem_univ _⟩)]; ring
          have htr := r'.1.sub_mem hdm (r'.1.add_mem htb hrem)
          rw [hsplit, add_sub_cancel_right] at htr; exact ht_not r' htr
      let d' : R⁰ := ⟨d, hd⟩
      refine ⟨IsLocalization.mk' (FractionRing R) (t p * a) d', ?_, fun r hrp ↦ ?_⟩
      · have hsum0 : Ideal.Quotient.mk p.1 (∑ q ∈ Finset.univ.erase p, t q) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.sum_mem _ fun q hq ↦ ht_mem q p (Finset.mem_erase.mp hq).1.symm)
        have hd_mk : Ideal.Quotient.mk p.1 d = Ideal.Quotient.mk p.1 (t p) * b' := by
          simp only [d, map_add, map_mul, hsum0, add_zero, hb_eq]
        refine (minimalPrimes_isUnit_algebraMap_fractionRing p d').mul_left_cancel ?_
        rw [← AlgHom.commutes (fractionRingToMinimalPrimeAlgHom p) d', ← map_mul,
          IsLocalization.mk'_spec', AlgHom.commutes, AlgHom.commutes, ← hfp,
          IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1)),
          IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))]
        change algebraMap (R ⧸ p.1) _ (Ideal.Quotient.mk p.1 (t p * a)) =
          algebraMap (R ⧸ p.1) _ (Ideal.Quotient.mk p.1 d) *
            IsLocalization.mk' (FractionRing (R ⧸ p.1)) (Ideal.Quotient.mk p.1 a) ⟨b', hb'⟩
        rw [hd_mk, map_mul, map_mul, map_mul, mul_assoc,
          IsLocalization.mk'_spec' (FractionRing (R ⧸ p.1)) (Ideal.Quotient.mk p.1 a) ⟨b', hb'⟩]
      · refine (minimalPrimes_isUnit_algebraMap_fractionRing r d').mul_left_cancel ?_
        rw [mul_zero, ← AlgHom.commutes (fractionRingToMinimalPrimeAlgHom r) d', ← map_mul,
          IsLocalization.mk'_spec', AlgHom.commutes,
          IsScalarTower.algebraMap_apply R (R ⧸ r.1) (FractionRing (R ⧸ r.1))]
        change algebraMap (R ⧸ r.1) _ (Ideal.Quotient.mk r.1 (t p * a)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (r.1.mul_mem_right a (ht_mem p r hrp)), map_zero]
    choose x hx_eq hx_ne using hcoord
    refine ⟨∑ p : minimalPrimes R, x p, ?_⟩
    ext r
    rw [AlgHom.pi_apply, map_sum, Finset.sum_eq_single r]
    · exact hx_eq r
    · exact fun p _ hpr ↦ hx_ne p r hpr.symm
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- For a reduced Noetherian commutative ring `R`, the total ring of fractions `FractionRing R`
decomposes canonically as the finite product of the fraction fields `FractionRing (R ⧸ p.1)` over
the minimal primes `p : minimalPrimes R`. -/
noncomputable def FractionRing.equivPiMinimalPrimes (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsReduced R] : FractionRing R ≃ₐ[R] ∀ p : minimalPrimes R, FractionRing (R ⧸ p.1) :=
  AlgEquiv.ofBijective (AlgHom.pi (fractionRingToMinimalPrimeAlgHom (R := R)))
    (fractionRingToPiMinimalPrimes_bijective R)

/-- Evaluating `FractionRing.equivPiMinimalPrimes R` on `algebraMap R (FractionRing R) r` at a
minimal prime `p` yields `algebraMap R (FractionRing (R ⧸ p.1)) r`. -/
@[simp, grind =]
lemma FractionRing.equivPiMinimalPrimes_algebraMap {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsReduced R] (r : R) (p : minimalPrimes R) :
    FractionRing.equivPiMinimalPrimes R (algebraMap R (FractionRing R) r) p =
      algebraMap R (FractionRing (R ⧸ p.1)) r := by
  change (AlgHom.pi (fractionRingToMinimalPrimeAlgHom (R := R)))
    (algebraMap R (FractionRing R) r) p = _
  simp [fractionRingToMinimalPrimeAlgHom]

private lemma integralClosure_quotient_eq_restrictScalars {R : Type*} [CommRing R]
    (p : Ideal R) :
    integralClosure R (FractionRing (R ⧸ p)) =
      (integralClosure (R ⧸ p) (FractionRing (R ⧸ p))).restrictScalars R := by
  have : Algebra.IsIntegral R (R ⧸ p) :=
    Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective
  ext x
  exact ⟨fun hx ↦ hx.tower_top, fun hx ↦ isIntegral_trans x hx⟩

/-- For a reduced Noetherian commutative ring `R`, the integral closure
`integralClosure R (FractionRing R)` decomposes canonically as the finite product of the
normalizations `integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))` over the minimal primes
`p : minimalPrimes R`. -/
noncomputable def integralClosure.equivPiMinimalPrimes (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsReduced R] :
    integralClosure R (FractionRing R) ≃ₐ[R]
      ∀ p : minimalPrimes R, integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1)) := by
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have hprime (p : minimalPrimes R) : p.1.IsPrime := p.2.1.1
  refine (FractionRing.equivPiMinimalPrimes R).mapIntegralClosure.trans
    ((TauCeti.integralClosurePiAlgEquiv R
      (fun p : minimalPrimes R ↦ FractionRing (R ⧸ p.1))).trans ?_)
  exact AlgEquiv.piCongrRight fun p ↦
    Subalgebra.equivOfEq _ _ (integralClosure_quotient_eq_restrictScalars p.1)

/-- Underlying value of `integralClosure.equivPiMinimalPrimes R x p` in `FractionRing (R ⧸ p.1)`. -/
@[simp, grind =]
lemma integralClosure.coe_equivPiMinimalPrimes_apply {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsReduced R] (x : integralClosure R (FractionRing R)) (p : minimalPrimes R) :
    (integralClosure.equivPiMinimalPrimes R x p : FractionRing (R ⧸ p.1)) =
      FractionRing.equivPiMinimalPrimes R x.1 p := by
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have hprime (q : minimalPrimes R) : q.1.IsPrime := q.2.1.1
  change ((TauCeti.integralClosurePiAlgEquiv R
    (fun q : minimalPrimes R ↦ FractionRing (R ⧸ q.1))
    ((FractionRing.equivPiMinimalPrimes R).mapIntegralClosure x)) p : FractionRing (R ⧸ p.1)) = _
  rw [TauCeti.integralClosurePiAlgEquiv_apply]
  rfl

/-- Evaluating `FractionRing.equivPiMinimalPrimes` on the inverse image of a tuple under
`integralClosure.equivPiMinimalPrimes` recovers each coordinate. -/
@[simp, grind =]
lemma integralClosure.equivPiMinimalPrimes_symm_apply_coe {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsReduced R]
    (y : ∀ p : minimalPrimes R, integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1)))
    (p : minimalPrimes R) :
    FractionRing.equivPiMinimalPrimes R
        ((integralClosure.equivPiMinimalPrimes R).symm y : FractionRing R) p =
      (y p : FractionRing (R ⧸ p.1)) := by
  have h := congrArg (fun z ↦ (z p : FractionRing (R ⧸ p.1)))
    ((integralClosure.equivPiMinimalPrimes R).apply_symm_apply y)
  simpa only [coe_equivPiMinimalPrimes_apply] using h

/-- For a reduced Noetherian ring `R`, the localization of `integralClosure R (FractionRing R)` at
any prime ideal `P` is an integral domain. -/
theorem integralClosure.isDomain_localization_atPrime {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (P : Ideal ↥(integralClosure R (FractionRing R)))
    [P.IsPrime] : IsDomain (Localization.AtPrime P) := by
  have : IsArtinianRing (FractionRing R) := IsFractionRing.isArtinianRing_of_isReduced R _
  have : IsReduced (FractionRing R) := IsLocalization.isReduced R⁰ (FractionRing R)
  exact IsIntegrallyClosedIn.isDomain_localization_atPrime (FractionRing R) P

end ProductDecomposition

/-! ### 3. Complete Nakayama criterion and finite normalization of complete local domains -/

section CompleteDomainNormalization

private lemma span_singleton_smul_top_eq_range {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (x : A) :
    (Ideal.span {x} • (⊤ : Submodule A M)) = LinearMap.range (LinearMap.lsmul A M x) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.smul_le.mpr fun r hr m _ ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨a • m, by rw [LinearMap.lsmul_apply, mul_comm, mul_smul]⟩
  · rintro _ ⟨m, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top

/-- **Complete Nakayama criterion for principal ideals**: if `A` is `(x)`-adically complete, `M`
is an `(x)`-adically Hausdorff `A`-module, and `M ⧸ (x) • ⊤` is a finite `A`-module, then `M` is
a finite `A`-module. -/
theorem Module.finite_of_finite_quotient_span_singleton_of_isAdicComplete {A M : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] {x : A}
    [IsAdicComplete (Ideal.span {x}) A] [IsHausdorff (Ideal.span {x}) M]
    [Module.Finite A (M ⧸ (Ideal.span {x} • (⊤ : Submodule A M)))] :
    Module.Finite A M := by
  let I : Ideal A := Ideal.span {x}
  let Q := M ⧸ (I • (⊤ : Submodule A M))
  obtain ⟨m, fQ, hfQ⟩ := Module.Finite.exists_fin' A Q
  have hlift (i : Fin m) : ∃ u : M, Submodule.Quotient.mk u = fQ (Pi.single i 1) :=
    Submodule.Quotient.mk_surjective _ _
  choose u hu using hlift
  let φ : (Fin m → A) →ₗ[A] M := LinearMap.lsum A (fun _ : Fin m ↦ A) A fun i ↦
    LinearMap.toSpanSingleton A M (u i)
  have hφ_apply (c : Fin m → A) : φ c = ∑ i : Fin m, c i • u i := by
    simp [φ, LinearMap.lsum_apply]
  have hstep (y : M) : ∃ (c : Fin m → A) (y' : M), y = φ c + x • y' := by
    obtain ⟨c, hc⟩ := hfQ (Submodule.Quotient.mk y)
    have hdiff : y - φ c ∈ I • (⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero,
        Submodule.mkQ_apply, ← hc, hφ_apply, map_sum]
      have hcf : c = ∑ i : Fin m, c i • Pi.single i (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hcf, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, Submodule.mkQ_apply, hu i]
    rw [show I = Ideal.span {x} from rfl, span_singleton_smul_top_eq_range] at hdiff
    obtain ⟨y', hy'⟩ := hdiff
    exact ⟨c, y', by change y = φ c + LinearMap.lsmul A M x y'; rw [hy']; abel⟩
  have hφ_surj : Function.Surjective φ := by
    intro y
    choose stepC stepR hstepEq using hstep
    let r : ℕ → M := Nat.rec y (fun _ prev ↦ stepR prev)
    let c : ℕ → Fin m → A := fun n ↦ stepC (r n)
    have hr0 : r 0 = y := rfl
    have hr_succ (n : ℕ) : r n = φ (c n) + x • r (n + 1) := hstepEq (r n)
    let a : ℕ → Fin m → A := fun n i ↦ ∑ j ∈ Finset.range n, x ^ j * c j i
    have happrox (n : ℕ) : y = φ (a n) + x ^ n • r n := by
      induction n with
      | zero => simp [a, hr0, hφ_apply]
      | succ n ih =>
        have ha_succ : a (n + 1) = a n + x ^ n • c n := by
          ext i; simp [a, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ha_succ, map_add, map_smul, ih, hr_succ n, smul_add, pow_succ, mul_smul, add_assoc]
    have hlim (i : Fin m) : ∃ L : A, ∀ n,
        (∑ j ∈ Finset.range n, x ^ j • c j i) ≡ L [SMOD (I ^ n • ⊤ : Submodule A A)] :=
      IsAdicComplete.exists_smodEq_sum_range (Ideal.mem_span_singleton_self x) (fun j ↦ c j i)
    choose L hL using hlim
    refine ⟨L, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
    rw [SModEq.sub_mem, happrox n]
    have hsplit : φ L - (φ (a n) + x ^ n • r n) = φ (L - a n) - x ^ n • r n := by
      rw [map_sub]; abel
    rw [hsplit]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [hφ_apply]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hLi : L i - a n i ∈ I ^ n := by
        simpa only [a, smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top] using
          SModEq.sub_mem.mp (hL i n).symm
      exact Submodule.smul_mem_smul hLi Submodule.mem_top
    · exact Submodule.smul_mem_smul
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n) Submodule.mem_top
  exact Module.Finite.of_surjective φ hφ_surj

/-- Every complete Noetherian local domain of Krull dimension at most `1` has module-finite
normalization (`integralClosure A (FractionRing A)`). -/
theorem Module.finite_integralClosure_of_isAdicComplete_of_krullDimLE_one {A : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Ring.KrullDimLE 1 A] :
    Module.Finite A ↥(integralClosure A (FractionRing A)) := by
  let S := integralClosure A (FractionRing A)
  by_cases hfield : IsLocalRing.maximalIdeal A = ⊥
  · let _ : Field A := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hfield).toField
    let e := IsLocalization.atUnits A A⁰ (S := FractionRing A)
      (fun s hs ↦ isUnit_iff_ne_zero.mpr (nonZeroDivisors.coe_ne_zero ⟨s, hs⟩))
    have hsurj : Function.Surjective (algebraMap A S) := by
      intro ⟨y, _⟩; obtain ⟨a, ha⟩ := e.surjective y; exact ⟨a, Subtype.ext ha⟩
    exact Module.Finite.of_surjective (Algebra.linearMap A S) hsurj
  · obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfield
    have : IsAdicComplete (Ideal.span {x}) A :=
      IsAdicComplete.span_singleton_of_mem (I := IsLocalRing.maximalIdeal A) hx_mem
    have : IsNoetherianRing S :=
      TauCeti.integralClosure.isNoetherianRing (A := A) (L := FractionRing A) (FractionRing A)
    have hfinlen :=
      TauCeti.isFiniteLength_quotient_lsmul (A := A) (K := FractionRing A) (V := FractionRing A)
        (integralClosure A (FractionRing A)).toSubmodule x hx_ne
    have hnoethQ : IsNoetherian A (↥S ⧸ LinearMap.range (LinearMap.lsmul A ↥S x)) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinlen).1
    have hfinQ : Module.Finite A (↥S ⧸ (Ideal.span {x} • (⊤ : Submodule A ↥S))) := by
      rw [span_singleton_smul_top_eq_range]; exact Module.finite_def.mpr (hnoethQ.noetherian ⊤)
    have hx_jac : Ideal.span {algebraMap A ↥S x} ≤ Ring.jacobson ↥S := by
      rw [Ideal.span_singleton_le_iff_mem, ← Ideal.jacobson_bot, Ideal.jacobson, Ideal.mem_sInf]
      rintro M ⟨_, hM⟩
      have hunder_eq : M.under A = IsLocalRing.maximalIdeal A :=
        IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
      have hx_under : x ∈ M.under A := hunder_eq.symm ▸ hx_mem
      exact hx_under
    have hhausS : IsHausdorff (Ideal.span {algebraMap A ↥S x}) ↥S :=
      IsHausdorff.of_le_jacobson (Ideal.span {algebraMap A ↥S x}) ↥S hx_jac
    have hhausA : IsHausdorff (Ideal.span {x}) ↥S := by
      refine ⟨fun y hy ↦ hhausS.haus' y fun n ↦ ?_⟩
      have hyn := SModEq.sub_mem.mp (hy n)
      rw [SModEq.sub_mem]
      rw [sub_zero, Ideal.span_singleton_pow, span_singleton_smul_top_eq_range] at hyn ⊢
      obtain ⟨z, hz⟩ := hyn
      exact ⟨z, by
        simpa only [LinearMap.lsmul_apply, Algebra.smul_def, Algebra.algebraMap_self,
          RingHom.id_apply, map_pow] using hz⟩
    exact Module.finite_of_finite_quotient_span_singleton_of_isAdicComplete (x := x)

end CompleteDomainNormalization

/-! ### 4. Analytically reduced normalization, PIR structure, DVR branches, and Henselian bijection
-/

section AnalyticallyReducedNormalization

private lemma isAdicComplete_quotient_maximalIdeal {B : Type*} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (q : Ideal B) [q.IsPrime] :
    let _ : IsLocalRing (B ⧸ q) := .of_surjective' _ Ideal.Quotient.mk_surjective
    IsAdicComplete (IsLocalRing.maximalIdeal (B ⧸ q)) (B ⧸ q) := by
  let _ : IsLocalRing (B ⧸ q) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsAdicComplete (IsLocalRing.maximalIdeal B) (B ⧸ q) :=
    IsAdicComplete.of_finite (IsLocalRing.maximalIdeal B) (B ⧸ q)
  have hmax : IsLocalRing.maximalIdeal (B ⧸ q) =
      (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk q) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hpow (n : ℕ) (z : B ⧸ q) :
      z ∈ (IsLocalRing.maximalIdeal (B ⧸ q) ^ n • (⊤ : Submodule (B ⧸ q) (B ⧸ q))) ↔
        z ∈ (IsLocalRing.maximalIdeal B ^ n • (⊤ : Submodule B (B ⧸ q))) := by
    rw [hmax, ← Ideal.map_pow]
    change z ∈ ((IsLocalRing.maximalIdeal B ^ n).map (algebraMap B (B ⧸ q)) •
      (⊤ : Submodule (B ⧸ q) (B ⧸ q))).restrictScalars B ↔ _
    rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]
  exact
    { toIsHausdorff := ⟨fun y hy ↦ IsHausdorff.haus' (I := IsLocalRing.maximalIdeal B) y fun n ↦
        SModEq.sub_mem.mpr ((hpow n _).mp (SModEq.sub_mem.mp (hy n)))⟩
      toIsPrecomplete := ⟨fun f hf ↦ by
        obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal B) f
          fun hmn ↦ SModEq.sub_mem.mpr ((hpow _ _).mp (SModEq.sub_mem.mp (hf hmn)))
        exact ⟨L, fun n ↦ SModEq.sub_mem.mpr ((hpow n _).mpr (SModEq.sub_mem.mp (hL n)))⟩⟩ }

private lemma finite_integralClosure_of_isAdicComplete_of_isReduced_of_krullDimLE_one {B : Type*}
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsReduced B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] [Ring.KrullDimLE 1 B] :
    Module.Finite B ↥(integralClosure B (FractionRing B)) := by
  have : Finite (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  have hfactor (q : minimalPrimes B) :
      Module.Finite B ↥(integralClosure (B ⧸ q.1) (FractionRing (B ⧸ q.1))) := by
    have : q.1.IsPrime := q.2.1.1
    let _ : IsLocalRing (B ⧸ q.1) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsAdicComplete (IsLocalRing.maximalIdeal (B ⧸ q.1)) (B ⧸ q.1) :=
      isAdicComplete_quotient_maximalIdeal q.1
    have : Ring.KrullDimLE 1 (B ⧸ q.1) := Ring.krullDimLE_iff.mpr <|
      (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans
        (Ring.krullDimLE_iff.mp inferInstance)
    have : Module.Finite (B ⧸ q.1) ↥(integralClosure (B ⧸ q.1) (FractionRing (B ⧸ q.1))) :=
      Module.finite_integralClosure_of_isAdicComplete_of_krullDimLE_one
    have : Module.Finite B (B ⧸ q.1) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ B q.1).toLinearMap
        Ideal.Quotient.mk_surjective
    exact Module.Finite.trans (B ⧸ q.1) _
  exact Module.Finite.equiv (integralClosure.equivPiMinimalPrimes B).symm.toLinearEquiv

private lemma tensorProduct_fractionRing_map_injective {R Rhat : Type*} [CommRing R]
    [CommRing Rhat] [Algebra R Rhat] [Module.Flat R Rhat] :
    ∃ Φ : Rhat ⊗[R] FractionRing R →ₐ[Rhat] FractionRing Rhat, Function.Injective Φ := by
  have hmem (s : R⁰) : algebraMap R Rhat s.1 ∈ Rhat⁰ := mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    Module.Flat.isSMulRegular_of_nonZeroDivisors s.2
      (show s.1 • x = s.1 • (0 : Rhat) by rw [smul_zero, Algebra.smul_def]; exact hx)
  have hunit (s : R⁰) : IsUnit (Algebra.ofId R (FractionRing Rhat) s.1) := by
    change IsUnit (algebraMap R (FractionRing Rhat) s.1)
    rw [IsScalarTower.algebraMap_apply R Rhat (FractionRing Rhat)]
    exact IsLocalization.map_units (FractionRing Rhat) ⟨algebraMap R Rhat s.1, hmem s⟩
  let g : FractionRing R →ₐ[R] FractionRing Rhat :=
    IsLocalization.liftAlgHom (M := R⁰) (f := Algebra.ofId R (FractionRing Rhat)) hunit
  let Φ : Rhat ⊗[R] FractionRing R →ₐ[Rhat] FractionRing Rhat :=
    Algebra.TensorProduct.lift (Algebra.ofId Rhat (FractionRing Rhat))
      { toRingHom := g.toRingHom, commutes' := fun r ↦ by simp [g] } (fun _ _ ↦ mul_comm _ _)
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).mpr fun z hz ↦ ?_⟩
  have hrepr : ∀ w : Rhat ⊗[R] FractionRing R,
      ∃ (r : Rhat) (s : R⁰), w = r ⊗ₜ[R] IsLocalization.mk' (FractionRing R) 1 s := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
      exact ⟨a • r, s, by
        rw [TensorProduct.smul_tmul, IsLocalization.mk'_eq_mul_mk'_one, ← Algebra.smul_def]⟩
    | add w₁ w₂ ih₁ ih₂ =>
      obtain ⟨r₁, s₁, rfl⟩ := ih₁; obtain ⟨r₂, s₂, rfl⟩ := ih₂
      refine ⟨s₂.1 • r₁ + s₁.1 • r₂, s₁ * s₂, ?_⟩
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
      congr 1 <;> [rw [Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one];
        rw [Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one]] <;>
        · congr 1; rw [IsLocalization.mk'_eq_iff_eq]; simp [mul_comm]
  obtain ⟨r, s, rfl⟩ := hrepr z
  have hmul : algebraMap Rhat (FractionRing Rhat) r = 0 := by
    have hspec : algebraMap R (FractionRing Rhat) s.1 *
        Φ (r ⊗ₜ[R] IsLocalization.mk' (FractionRing R) 1 s) =
        algebraMap Rhat (FractionRing Rhat) r := by
      have hΦ : Φ (r ⊗ₜ[R] IsLocalization.mk' (FractionRing R) 1 s) =
          algebraMap Rhat (FractionRing Rhat) r * g (IsLocalization.mk' (FractionRing R) 1 s) :=
        Algebra.TensorProduct.lift_tmul ..
      rw [hΦ, mul_left_comm, ← AlgHom.commutes g s.1, ← map_mul, IsLocalization.mk'_spec',
        map_one, map_one, mul_one]
    rw [hz, mul_zero] at hspec; exact hspec.symm
  rw [IsFractionRing.injective Rhat (FractionRing Rhat) (hmul.trans (map_zero _).symm),
    TensorProduct.zero_tmul]

private lemma isIntegral_tensorProduct_left {R Rhat S : Type*} [CommRing R] [CommRing Rhat]
    [CommRing S] [Algebra R Rhat] [Algebra R S] [Algebra.IsIntegral R S] :
    Algebra.IsIntegral Rhat (Rhat ⊗[R] S) := ⟨fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul r s =>
    have hr : IsIntegral Rhat (r ⊗ₜ[R] (1 : S)) :=
      show IsIntegral Rhat (algebraMap Rhat (Rhat ⊗[R] S) r) from isIntegral_algebraMap
    have hs : IsIntegral Rhat ((1 : Rhat) ⊗ₜ[R] s) :=
      ((Algebra.IsIntegral.isIntegral (R := R) s).map
        (Algebra.TensorProduct.includeRight (R := R) (A := Rhat) (B := S))).tower_top
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hr.mul hs
  | add _ _ hx hy => exact hx.add hy⟩

private lemma existsUnique_single_one_notMem_of_isMaximal {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] {Q : Ideal (∀ i, B i)} (hQ : Q.IsMaximal) :
    ∃! i : ι, Pi.single i (1 : B i) ∉ Q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ i : ι, Pi.single i (1 : B i) ∉ Q := by
    by_contra hall; push Not at hall
    have h1 : (1 : ∀ i, B i) ∈ Q := by
      have : (1 : ∀ i, B i) = ∑ i : ι, Pi.single i 1 := by ext j; simp [Finset.sum_apply]
      rw [this]; exact Ideal.sum_mem _ fun i _ ↦ hall i
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
  have hmul : Pi.single j (1 : B j) * Pi.single i (1 : B i) = 0 := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hji]
    · simp [Pi.single_eq_of_ne hkj]
  exact (hQ.isPrime.mem_or_mem (hmul ▸ Q.zero_mem)).elim hj hi

/-- The normalization of any local ring has a nonempty maximal spectrum. -/
theorem IsLocalRing.nonempty_maximalSpectrum_integralClosure (R : Type*) [CommRing R]
    [IsLocalRing R] : Nonempty (MaximalSpectrum ↥(integralClosure R (FractionRing R))) := by
  have hinj : Function.Injective (algebraMap R ↥(integralClosure R (FractionRing R))) :=
    Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R (FractionRing R))
  have : Nontrivial ↥(integralClosure R (FractionRing R)) := hinj.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal ↥(integralClosure R (FractionRing R))
  exact ⟨⟨M, hM⟩⟩

namespace IsLocalRing.IsAnalyticallyReduced

/-- Every analytically reduced Noetherian local ring of Krull dimension at most `1` has
module-finite normalization (`integralClosure R (FractionRing R)`). -/
theorem finite_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    Module.Finite R ↥(integralClosure R (FractionRing R)) := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  let S := integralClosure R (FractionRing R)
  have : IsReduced Rhat := hred
  have : Ring.KrullDimLE 1 Rhat := Ring.krullDimLE_iff.mpr <| by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq]; exact Ring.krullDimLE_iff.mp inferInstance
  have : Module.Finite Rhat ↥(integralClosure Rhat (FractionRing Rhat)) :=
    finite_integralClosure_of_isAdicComplete_of_isReduced_of_krullDimLE_one
  have : IsNoetherian Rhat ↥(integralClosure Rhat (FractionRing Rhat)) :=
    isNoetherian_of_isNoetherianRing_of_finite Rhat _
  obtain ⟨Φ, hΦ_inj⟩ := tensorProduct_fractionRing_map_injective (R := R) (Rhat := Rhat)
  let ι : Rhat ⊗[R] S →ₐ[Rhat] Rhat ⊗[R] FractionRing R :=
    Algebra.TensorProduct.map (AlgHom.id Rhat Rhat) S.val
  have hι_inj : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
  have : Algebra.IsIntegral Rhat (Rhat ⊗[R] S) := isIntegral_tensorProduct_left
  have : Module.Finite Rhat (Rhat ⊗[R] S) :=
    TauCeti.IsIntegralClosure.finite_of_injective
      (C' := ↥(integralClosure Rhat (FractionRing Rhat))) (Φ.comp ι) (hΦ_inj.comp hι_inj)
  exact (AdicCompletion.finite_tensorProduct_iff_of_le_jacobson
    (maximalIdeal_le_jacobson ⊥) S).mp this

/-- The normalization of an analytically reduced Noetherian local ring of Krull dimension at most
`1` is a Noetherian ring. -/
theorem isNoetherianRing_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    IsNoetherianRing ↥(integralClosure R (FractionRing R)) := by
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := hred.finite_integralClosure
  exact IsNoetherianRing.of_finite R _

/-- The normalization of a Noetherian analytically reduced local ring is reduced. -/
theorem isReduced_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) : IsReduced ↥(integralClosure R (FractionRing R)) := by
  have : IsReduced R := hred.isReduced
  have : IsReduced (FractionRing R) := IsLocalization.isReduced R⁰ (FractionRing R)
  exact isReduced_of_injective (integralClosure R (FractionRing R)).val Subtype.val_injective

/-- The normalization of an analytically reduced Noetherian local ring of Krull dimension at most
`1` is semilocal (has finite maximal spectrum). -/
theorem finite_maximalSpectrum_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    Finite (MaximalSpectrum ↥(integralClosure R (FractionRing R))) := by
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := hred.finite_integralClosure
  exact Module.Finite.finite_maximalSpectrum R ↥(integralClosure R (FractionRing R))

/-- The normalization of an analytically reduced Noetherian local ring of Krull dimension at most
`1` is a principal ideal ring. -/
theorem isPrincipalIdealRing_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) := by
  have : IsReduced R := hred.isReduced
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := hred.finite_integralClosure
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let e := integralClosure.equivPiMinimalPrimes R
  have hpi : IsPrincipalIdealRing
      (∀ p : minimalPrimes R, integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))) := by
    refine isPrincipalIdealRing_pi_iff.mpr fun p ↦ ?_
    have : p.1.IsPrime := p.2.1.1
    let A := R ⧸ p.1
    let Sₚ := integralClosure A (FractionRing A)
    have hsurj : Function.Surjective
        (fun x : ↥(integralClosure R (FractionRing R)) ↦ e x p) := fun y ↦ by
      classical
      exact ⟨e.symm (Pi.single p y), by simp⟩
    have : Module.Finite R ↥Sₚ :=
      Module.Finite.of_surjective
        ((Pi.evalAlgHom R (fun q : minimalPrimes R ↦
          ↥(integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))) p).comp e.toAlgHom).toLinearMap
        hsurj
    have : IsNoetherianRing ↥Sₚ := IsNoetherianRing.of_finite R ↥Sₚ
    have : Finite (MaximalSpectrum ↥Sₚ) := Module.Finite.finite_maximalSpectrum R ↥Sₚ
    have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr <|
      (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans
        (Ring.krullDimLE_iff.mp inferInstance)
    have : Ring.KrullDimLE 1 ↥Sₚ := Ring.krullDimLE_iff.mpr <|
      (TauCeti.ringKrullDim_le_of_isIntegral (R := A) (S := ↥Sₚ)).trans
        (Ring.krullDimLE_iff.mp inferInstance)
    have : IsIntegrallyClosed ↥Sₚ :=
      IsIntegrallyClosed.of_isIntegrallyClosedIn ↥Sₚ (FractionRing A)
    have : Ring.DimensionLEOne ↥Sₚ :=
      ⟨fun {P} ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance P⟩
    have : IsDedekindDomain ↥Sₚ := {}
    have hfin_max : {I : Ideal ↥Sₚ | I.IsMaximal}.Finite := by
      rw [← MaximalSpectrum.range_asIdeal]; exact Set.finite_range MaximalSpectrum.asIdeal
    exact IsPrincipalIdealRing.of_finite_maximals hfin_max
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

/-- For an analytically reduced Noetherian local ring `R`, the localization of its normalization
`integralClosure R (FractionRing R)` at any prime ideal `P` is an integral domain. -/
theorem isDomain_localization_atPrime_integralClosure {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hred : IsAnalyticallyReduced R)
    (P : Ideal ↥(integralClosure R (FractionRing R))) [P.IsPrime] :
    IsDomain (Localization.AtPrime P) := by
  have : IsReduced R := hred.isReduced
  exact integralClosure.isDomain_localization_atPrime P

/-- For an analytically reduced one-dimensional Noetherian local ring `R`, the localization of its
normalization `S = integralClosure R (FractionRing R)` at every maximal ideal `M` is a discrete
valuation ring. -/
theorem isDiscreteValuationRing_localization_atPrime_integralClosure {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1)
    (M : MaximalSpectrum ↥(integralClosure R (FractionRing R))) :
    let _ : IsDomain (Localization.AtPrime M.asIdeal) :=
      hred.isDomain_localization_atPrime_integralClosure M.asIdeal
    IsDiscreteValuationRing (Localization.AtPrime M.asIdeal) := by
  have : IsReduced R := hred.isReduced
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsNoetherianRing ↥(integralClosure R (FractionRing R)) :=
    hred.isNoetherianRing_integralClosure
  have : IsArtinianRing (FractionRing R) := IsFractionRing.isArtinianRing_of_isReduced R _
  have : IsReduced (FractionRing R) := IsLocalization.isReduced R⁰ (FractionRing R)
  have : IsDomain (Localization.AtPrime M.asIdeal) :=
    hred.isDomain_localization_atPrime_integralClosure M.asIdeal
  have : IsIntegrallyClosed (Localization.AtPrime M.asIdeal) :=
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime (FractionRing R) M.asIdeal
  have : IsNoetherianRing (Localization.AtPrime M.asIdeal) :=
    IsLocalization.isNoetherianRing M.asIdeal.primeCompl _ inferInstance
  have : Ring.KrullDimLE 1 (Localization.AtPrime M.asIdeal) := Ring.krullDimLE_iff.mpr <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.asIdeal]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans <|
      (TauCeti.ringKrullDim_le_of_isIntegral (R := R)
        (S := ↥(integralClosure R (FractionRing R)))).trans hdim.le
  refine IsDiscreteValuationRing.of_krullDimLE_one fun hfield ↦ ?_
  classical
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let e := integralClosure.equivPiMinimalPrimes R
  let B := ∀ q : minimalPrimes R, integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1))
  let Q : Ideal B := M.asIdeal.map e.toRingHom
  have hQmax : Q.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le e.surjective
    ((RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective ▸ bot_le)
  obtain ⟨p, hpQ, _⟩ := existsUnique_single_one_notMem_of_isMaximal hQmax
  have : p.1.IsPrime := p.2.1.1
  let Sₚ := integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))
  let K : Ideal B := (⊥ : Ideal Sₚ).comap (Pi.evalRingHom _ p)
  have hKprime : K.IsPrime := Ideal.IsPrime.comap _
  have hKQ : K ≤ Q := fun y hy ↦ by
    have hmul : y * Pi.single p 1 = 0 := by
      funext q; by_cases hqp : q = p
      · subst hqp; rw [Pi.mul_apply, Pi.single_eq_same, mul_one]; exact hy
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hqp, mul_zero]; rfl
    exact (hQmax.isPrime.mem_or_mem (hmul ▸ Q.zero_mem)).resolve_right hpQ
  have hp_lt_max : p.1 < maximalIdeal R :=
    lt_of_le_of_ne (le_maximalIdeal p.2.1.1.ne_top) fun h ↦ by
    have h0 : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun q hq ↦ by
      have hqp : q ≤ p.1 := h.symm ▸ le_maximalIdeal hq.ne_top
      rw [le_antisymm hqp (p.2.2 ⟨hq, bot_le⟩ hqp), h]; exact maximalIdeal.isMaximal R
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp h0] at hdim; exact zero_ne_one hdim
  obtain ⟨a, ha_max, ha_notp⟩ := IsConcreteLE.exists_of_lt hp_lt_max
  have ha_notK : algebraMap R B a ∉ K := fun h0 ↦ by
    have hval := congrArg Subtype.val (show algebraMap R Sₚ a = 0 from h0)
    rw [Subalgebra.coe_zero, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply R (R ⧸ p.1) (FractionRing (R ⧸ p.1))] at hval
    exact ha_notp <| Ideal.Quotient.eq_zero_iff_mem.mp <|
      IsFractionRing.injective (R ⧸ p.1) (FractionRing (R ⧸ p.1)) (hval.trans (map_zero _).symm)
  let P : Ideal ↥(integralClosure R (FractionRing R)) := K.comap e.toRingHom
  have hPprime : P.IsPrime := Ideal.IsPrime.comap _
  have hPM_le : P ≤ M.asIdeal := fun x hx ↦ by
    obtain ⟨y, hyM, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp (hKQ hx)
    exact e.injective hyx ▸ hyM
  have hPM_lt : P < M.asIdeal := lt_of_le_of_ne hPM_le fun hPeq ↦ by
    have haP : algebraMap R ↥(integralClosure R (FractionRing R)) a ∈ P := by
      rw [hPeq]
      have hunder : M.asIdeal.under R = maximalIdeal R :=
        eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M.asIdeal)
      exact show a ∈ M.asIdeal.under R from hunder.symm ▸ ha_max
    exact ha_notK (by change e (algebraMap R _ a) ∈ K at haP; rwa [AlgEquiv.commutes] at haP)
  obtain ⟨y, hyM, hyP⟩ := IsConcreteLE.exists_of_lt hPM_lt
  have hy_loc0 : algebraMap ↥(integralClosure R (FractionRing R))
      (Localization.AtPrime M.asIdeal) y = 0 := by
    have hmem : algebraMap ↥(integralClosure R (FractionRing R))
        (Localization.AtPrime M.asIdeal) y ∈ maximalIdeal (Localization.AtPrime M.asIdeal) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M.asIdeal]; exact Ideal.mem_map_of_mem _ hyM
    rwa [isField_iff_maximalIdeal_eq.mp hfield, Ideal.mem_bot] at hmem
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M.asIdeal.primeCompl _ _).mp hy_loc0
  exact (hPprime.mem_or_mem (hs ▸ P.zero_mem)).elim (fun hsP ↦ s.2 (hPM_le hsP)) hyP

end IsLocalRing.IsAnalyticallyReduced

section HenselianBranchBijection

private noncomputable def maximalSpectrumPiLocalEquiv {ι : Type*} [Finite ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)] :
    MaximalSpectrum (∀ i, B i) ≃ ι := by
  classical
  have huniq (M : MaximalSpectrum (∀ i, B i)) :=
    existsUnique_single_one_notMem_of_isMaximal M.isMaximal
  let inv : ι → MaximalSpectrum (∀ i, B i) := fun i ↦
    ⟨(IsLocalRing.maximalIdeal (B i)).comap (Pi.evalRingHom B i),
      Ideal.comap_isMaximal_of_surjective _ fun b ↦ ⟨Pi.single i b, by simp⟩⟩
  refine { toFun := fun M ↦ (huniq M).choose, invFun := inv, left_inv := ?_, right_inv := ?_ }
  · intro M
    set i := (huniq M).choose
    refine MaximalSpectrum.ext <|
      (M.isMaximal.eq_of_le (inv i).isMaximal.ne_top fun x hx ↦ by_contra fun hxnot ↦ ?_).symm
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hxnot
    have hprod : Pi.single i (u⁻¹ : (B i)ˣ).1 * x = Pi.single i (1 : B i) := by
      ext j; by_cases hji : j = i
      · subst hji; change (u : B i) = x i at hu; simp [← hu]
      · simp [Pi.single_eq_of_ne hji]
    exact (huniq M).choose_spec.1 (hprod ▸ M.asIdeal.mul_mem_left _ hx)
  · intro i
    refine ((huniq (inv i)).choose_spec.2 i ?_).symm
    change (Pi.single i (1 : B i) : ∀ j, B j) i ∉ IsLocalRing.maximalIdeal (B i); simp

/-- For a reduced Noetherian Henselian local ring `R` (in particular, any reduced complete
Noetherian local ring), the maximal ideals of its normalization `integralClosure R (FractionRing R)`
are in canonical bijection with the minimal prime ideals of `R`. -/
noncomputable def integralClosure.maximalSpectrumEquivMinimalPrimes (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsReduced R] [HenselianLocalRing R] :
    MaximalSpectrum ↥(integralClosure R (FractionRing R)) ≃ minimalPrimes R := by
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have hloc (p : minimalPrimes R) :
      IsLocalRing ↥(integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))) := by
    have : p.1.IsPrime := p.2.1.1
    have : HenselianLocalRing (R ⧸ p.1) :=
      (Ideal.Quotient.mk p.1).henselianLocalRing_of_surjective Ideal.Quotient.mk_surjective
    exact TauCeti.HenselianLocalRing.isLocalRing_integralClosure (R ⧸ p.1) _
  let e := integralClosure.equivPiMinimalPrimes R
  let eSpec : MaximalSpectrum ↥(integralClosure R (FractionRing R)) ≃
      MaximalSpectrum (∀ p : minimalPrimes R,
        integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))) :=
    { toFun := fun M ↦ ⟨M.asIdeal.comap e.symm.toRingHom,
        Ideal.comap_isMaximal_of_surjective _ e.symm.surjective⟩
      invFun := fun N ↦ ⟨N.asIdeal.comap e.toRingHom,
        Ideal.comap_isMaximal_of_surjective _ e.surjective⟩
      left_inv := fun M ↦ MaximalSpectrum.ext (Ideal.ext fun x ↦ by simp)
      right_inv := fun N ↦ MaximalSpectrum.ext (Ideal.ext fun x ↦ by simp) }
  exact eSpec.trans (maximalSpectrumPiLocalEquiv
    (fun p : minimalPrimes R ↦ ↥(integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1)))))

/-- Under `integralClosure.maximalSpectrumEquivMinimalPrimes`, an element `x` belongs to the maximal
ideal corresponding to a minimal prime `p` if and only if its `p`-coordinate under
`integralClosure.equivPiMinimalPrimes` is a nonunit. -/
@[simp, grind =]
lemma integralClosure.mem_maximalSpectrumEquivMinimalPrimes_symm_iff (R : Type*)
    [CommRing R] [IsNoetherianRing R] [IsReduced R] [HenselianLocalRing R]
    (p : minimalPrimes R) (x : integralClosure R (FractionRing R)) :
    x ∈ ((integralClosure.maximalSpectrumEquivMinimalPrimes R).symm p).asIdeal ↔
      ¬ IsUnit (integralClosure.equivPiMinimalPrimes R x p) := by
  have : p.1.IsPrime := p.2.1.1
  have : HenselianLocalRing (R ⧸ p.1) :=
    (Ideal.Quotient.mk p.1).henselianLocalRing_of_surjective Ideal.Quotient.mk_surjective
  have : IsLocalRing ↥(integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1))) :=
    TauCeti.HenselianLocalRing.isLocalRing_integralClosure (R ⧸ p.1) _
  exact IsLocalRing.mem_maximalIdeal (integralClosure.equivPiMinimalPrimes R x p)

/-- For a reduced complete Noetherian local ring `R`, there is a bijection between the maximal
ideals of `integralClosure R (FractionRing R)` and `minimalPrimes R`. -/
theorem IsLocalRing.nonempty_maximalSpectrum_integralClosure_equiv_minimalPrimes {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsReduced R]
    [IsAdicComplete (maximalIdeal R) R] :
    Nonempty (MaximalSpectrum ↥(integralClosure R (FractionRing R)) ≃ minimalPrimes R) :=
  ⟨integralClosure.maximalSpectrumEquivMinimalPrimes R⟩

end HenselianBranchBijection

end AnalyticallyReducedNormalization

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

namespace IsLocalRing

section Witnesses

/-- Positive `[Nontrivial]` witness: `PowerSeries ℚ` is a nontrivial, analytically reduced,
one-dimensional Noetherian local ring. -/
theorem isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat :
    Nontrivial (PowerSeries ℚ) ∧
      IsAnalyticallyReduced (PowerSeries ℚ) ∧ ringKrullDim (PowerSeries ℚ) = 1 := by
  have : IsAdicComplete (maximalIdeal ℚ) ℚ := by
    rw [maximalIdeal_eq_bot]; exact IsAdicComplete.bot ℚ
  exact ⟨inferInstance, isAnalyticallyReduced_of_isAdicComplete_of_isReduced,
    IsPrincipalIdealRing.ringKrullDim_eq_one (PowerSeries ℚ)
      (IsDiscreteValuationRing.not_isField (PowerSeries ℚ))⟩

/-- Negative `[Nontrivial]` witness: `ZMod 4` is a nontrivial Noetherian local ring that is not
analytically reduced. -/
theorem not_isAnalyticallyReduced_zmod_four :
    ∃ (_ : IsLocalRing (ZMod 4)),
      Nontrivial (ZMod 4) ∧ IsNoetherianRing (ZMod 4) ∧ ¬ IsAnalyticallyReduced (ZMod 4) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hloc : IsLocalRing (ZMod 4) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self <| by decide
  have hnoeth : IsNoetherianRing (ZMod 4) :=
    isNoetherianRing_of_surjective ℤ (ZMod 4) (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective
  refine ⟨hloc, inferInstance, hnoeth, fun hred ↦ ?_⟩
  have : IsReduced (ZMod 4) := hred.isReduced
  exact (by decide : (2 : ZMod 4) ≠ 0) (IsNilpotent.eq_zero ⟨2, by decide⟩)

end Witnesses

end IsLocalRing
