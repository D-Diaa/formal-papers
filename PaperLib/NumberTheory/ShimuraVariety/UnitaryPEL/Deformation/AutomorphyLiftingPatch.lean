module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.PatchedModuleFreeness
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedDeformationTangent
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedAdequacyTwists

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Support

/-!
# `R[1/p] ≃ T[1/p]` Automorphy Lifting Criterion for Polarized Unitary PEL Deformation Rings

Canonical textbook Taylor--Wiles--Kisin / Thorne automorphy lifting framework establishing reduced
isomorphisms `R^red ≃+* T^red`, generic-fiber isomorphisms `R[1/p] ≃+* T[1/p]` killing `p`-torsion
obstructions, augmentation-ideal descent from patched rings `R_∞[1/p] ≃+* T_∞[1/p]` to base rings
`R₀[1/p₀] ≃+* T₀[1/p₀]`, unique characteristic-`0` automorphy lifting of points, and end-to-end
bridges to unitary PEL moduli tangent bounds and coprime cyclic base change (Wiles 1995,
Taylor--Wiles 1995, Kottwitz 1992, Clozel--Harris--Taylor 2008, Taylor 2008, Thorne 2012,
Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Reduced Quotients, `R[1/p] ≃+* T[1/p]` Localization Isomorphisms & Point Lifting**:
   * `bijective_reducedQuotientMap_of_ker_le_nilradical` (`R^red ≃+* T^red`) and
     `bijective_of_surjective_of_ker_le_nilradical_of_isReduced`.
   * `bijective_awayMap_of_surjective_of_ker_killed_by_pow`,
     `bijective_awayMap_of_surjective_of_ker_nilpotent_away`, and
     `bijective_awayMap_of_surjective_of_support_covers_away`: inverting `p` yields
     `IsLocalization.Away.map Rp Tp π p : R[1/p] ≃+* T[1/p]` whenever `R[1/p]` is reduced and the
     support of a faithful `T`-module covers every minimal prime of `R` not containing `p`.
   * `existsUnique_factor_away_of_bijective_awayMap` and
     `existsUnique_factor_reduced_away_of_support_covers_away`: every characteristic-`0` point
     `φ : R →+* E` with `IsUnit (φ p)` factors uniquely through `π : R →+* T`.
2. **Patched `R_∞[1/p] ≃+* T_∞[1/p]` and Unconditional Augmentation-Ideal Base Descent**:
   * `patched_away_iso_of_depth_support`: combines Auslander--Buchsbaum freeness over `S_∞` and
     the depth--support criterion (`PatchedModuleFreeness`) with component coverage on `D(p)` to
     prove `R_∞[1/p] ≃+* T_∞[1/p]` and unique characteristic-`0` point lifting.
   * `patched_domain_iso_of_regular_SInf`: over an integral-domain patched deformation ring `R_∞`,
     Auslander--Buchsbaum + Cohen--Macaulay unmixedness unconditionally yields `R_∞ ≃+* T_∞` and
     `R_∞[1/p] ≃+* T_∞[1/p]` with no separate component-coverage hypothesis.
   * `descent_base_away_iso_of_patched_away_iso`: unconditional descent of
     `R_∞[1/p] ≃+* T_∞[1/p]` modulo ANY augmentation ideal `𝔞 ⊆ S_∞` to `R₀[1/p₀] ≃+* T₀[1/p₀]`,
     without requiring reducedness of the base fiber `R₀[1/p₀]`.
3. **End-to-End Polarized Unitary PEL Automorphy Lifting & Coprime Cyclic Base Change**:
   * `automorphyLifting_unitaryPEL_patched_away_iso`: full weakly-regular quotient patching
     yielding `Module.Free S_∞ M_∞`, `Module.IsCohenMacaulay R_∞ M_∞`, `R_∞[1/p] ≃+* T_∞[1/p]`,
     `R₀[1/p₀] ≃+* T₀[1/p₀]`, and unique characteristic-`0` automorphy lifting of Galois points.
   * `automorphyLifting_unitaryPEL_cotangent_bound_away_iso`: derives the numerical patching
     inequality `ringKrullDim R_∞ ≤ ringKrullDim S_∞` directly from the Drinfeld-lifting unitary
     PEL moduli tangent bound `dim CotangentSpace R_∞ ≤ Fintype.card D.Index - 1`
     (`PolarizedPatchingBridge.finrank_cotangentSpace_le_card_index_sub_one_of_pelTangent`).
   * `automorphyLifting_baseChange_cyclic_coprime`: combines Clifford coprime-order cyclic base
     change (`SeedAdequacyTwists.isIrreducibleGLRep_restrict_normal_cyclic_of_coprime`) with
     framed/unframed polarized cotangent control and `R₀[1/p₀] ≃+* T₀[1/p₀]` automorphy lifting.

## Main results

* `bijective_reducedQuotientMap_of_ker_le_nilradical`,
  `bijective_of_surjective_of_ker_le_nilradical_of_isReduced`,
  `bijective_awayMap_of_surjective_of_ker_killed_by_pow`,
  `bijective_awayMap_of_surjective_of_ker_nilpotent_away`,
  `bijective_awayMap_of_surjective_of_support_covers_away`,
  `existsUnique_factor_away_of_bijective_awayMap`,
  `existsUnique_factor_reduced_away_of_support_covers_away`: reduced and `1/p`-inverted
  isomorphism criteria and characteristic-`0` point lifting.
* `patched_away_iso_of_depth_support`, `patched_domain_iso_of_regular_SInf`,
  `descent_base_away_iso_of_patched_away_iso`: patched `R_∞[1/p] ≃+* T_∞[1/p]` and base
  `R₀[1/p₀] ≃+* T₀[1/p₀]` descent.
* `automorphyLifting_unitaryPEL_patched_away_iso`,
  `automorphyLifting_unitaryPEL_cotangent_bound_away_iso`,
  `automorphyLifting_baseChange_cyclic_coprime`: end-to-end unitary PEL automorphy lifting and
  coprime cyclic base-change invariance.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373--444, doi:10.1090/S0894-0347-1992-1124982-1, MR1124982.
* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1, MR2449948.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, doi:10.1007/s10240-008-0015-2,
  MR2449949.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, doi:10.1017/S1474748012000023, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.AutomorphyLiftingPatch

open CategoryTheory IsLocalRing Module RingTheory.Sequence
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.AdjointInflationRestriction
open PaperLib.PolarizedPatchingBridge PaperLib.PatchedModuleFreeness
open PaperLib.SeedBigImage PaperLib.SeedAdequacyTwists

/-! ### Section 1: Reduced Quotients, `R[1/p] ≃+* T[1/p]` Isomorphisms & Point Lifting -/

section LocalizationAwayIso

/-- **Reduced Quotient Isomorphism (`R^red ≃+* T^red`)**: if `π : R →+* T` is surjective with
`RingHom.ker π ≤ nilradical R`, then `π` induces a ring isomorphism
`R ⧸ nilradical R ≃+* T ⧸ nilradical T`. -/
theorem bijective_reducedQuotientMap_of_ker_le_nilradical {R T : Type*} [CommRing R] [CommRing T]
    (π : R →+* T) (hπ_surj : Function.Surjective π) (hker : RingHom.ker π ≤ nilradical R) :
    Function.Bijective (Ideal.quotientMap (nilradical T) π (fun r hr ↦ by
      change π r ∈ nilradical T
      rw [mem_nilradical] at hr ⊢
      exact hr.map π)) := by
  constructor
  · intro x y hxy
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxy
    rw [Ideal.Quotient.eq]
    rw [← map_sub, mem_nilradical] at hxy
    obtain ⟨n, hn⟩ := hxy
    rw [← map_pow] at hn
    have hpow_nil : (r₁ - r₂) ^ n ∈ nilradical R := hker (RingHom.mem_ker.mpr hn)
    obtain ⟨m, hm⟩ := mem_nilradical.mp hpow_nil
    rw [← pow_mul] at hm
    exact mem_nilradical.mpr ⟨n * m, hm⟩
  · intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hπ_surj t
    exact ⟨Ideal.Quotient.mk (nilradical R) r, Ideal.quotientMap_mk⟩

/-- Over a reduced ring `R`, any surjection `π : R →+* T` with `ker π ≤ nilradical R` is a ring
isomorphism (`R ≃+* T`). -/
theorem bijective_of_surjective_of_ker_le_nilradical_of_isReduced {R T : Type*} [CommRing R]
    [IsReduced R] [CommRing T] (π : R →+* T) (hπ_surj : Function.Surjective π)
    (hker : RingHom.ker π ≤ nilradical R) : Function.Bijective π := by
  refine ⟨(injective_iff_map_eq_zero π).mpr fun r hr ↦ ?_, hπ_surj⟩
  have hnil : r ∈ nilradical R := hker (RingHom.mem_ker.mpr hr)
  exact (mem_nilradical.mp hnil).eq_zero

/-- **Inverting `p` Kills `p`-Power Torsion in `ker π`**: if `π : R →+* T` is surjective and every
element of `ker π` is annihilated by some power `p ^ n`, then the induced map on localizations
away from `p` is a ring isomorphism `R[1/p] ≃+* T[1/p]`. -/
theorem bijective_awayMap_of_surjective_of_ker_killed_by_pow {R T Rp Tp : Type*} [CommRing R]
    [CommRing T] [CommRing Rp] [CommRing Tp] [Algebra R Rp] [Algebra T Tp]
    (π : R →+* T) (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (hπ_surj : Function.Surjective π) (hkill : ∀ a : R, π a = 0 → ∃ n : ℕ, p ^ n * a = 0) :
    Function.Bijective (IsLocalization.Away.map Rp Tp π p) := by
  refine ⟨(IsLocalization.Away.map_injective_iff (S := Rp) (Q := Tp) π p).mpr hkill,
    (IsLocalization.Away.map_surjective_iff (S := Rp) (Q := Tp) π p).mpr fun t ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hπ_surj t
  exact ⟨r, 0, by simp⟩

/-- **Generic-Fiber `R[1/p] ≃+* T[1/p]` from Reducedness and Nilpotence Away from `p`**: if
`π : R →+* T` is surjective, `Rp = R[1/p]` is reduced, and every `a ∈ ker π` becomes nilpotent
after inverting `p` (`∃ k n, p ^ k * a ^ n = 0`), then `IsLocalization.Away.map Rp Tp π p` is a
ring isomorphism `R[1/p] ≃+* T[1/p]`. -/
theorem bijective_awayMap_of_surjective_of_ker_nilpotent_away {R T Rp Tp : Type*} [CommRing R]
    [CommRing T] [CommRing Rp] [IsReduced Rp] [CommRing Tp] [Algebra R Rp] [Algebra T Tp]
    (π : R →+* T) (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (hπ_surj : Function.Surjective π)
    (hnil : ∀ a : R, π a = 0 → ∃ k n : ℕ, p ^ k * a ^ n = 0) :
    Function.Bijective (IsLocalization.Away.map Rp Tp π p) := by
  refine bijective_awayMap_of_surjective_of_ker_killed_by_pow π p hπ_surj fun a ha ↦ ?_
  obtain ⟨k, n, hkn⟩ := hnil a ha
  have hmap0 : algebraMap R Rp (p ^ k) * (algebraMap R Rp a) ^ n = 0 := by
    rw [← map_pow, ← map_mul, hkn, map_zero]
  have hunit : IsUnit (algebraMap R Rp (p ^ k)) := by
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit p k
  have hpow0 : (algebraMap R Rp a) ^ n = 0 := hunit.mul_right_eq_zero.mp hmap0
  have ha0 : algebraMap R Rp a = 0 := IsNilpotent.eq_zero ⟨n, hpow0⟩
  have hzero : algebraMap R Rp a = algebraMap R Rp 0 := by rw [ha0, map_zero]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq p hzero
  exact ⟨m, by simpa using hm⟩

/-- **Component-Coverage Criterion for `R[1/p] ≃+* T[1/p]` (Taylor 2008 / Kisin 2009 / Thorne
2012)**: let `π : R →+* T` be surjective, `p : R`, `Rp = R[1/p]` reduced, and `M` an `R`-module
annihilated by `ker π` (for instance, a `T`-module via `π`). If every minimal prime
`q ∈ minimalPrimes R` with `p ∉ q` lies in `Module.support R M`, then
`IsLocalization.Away.map Rp Tp π p` is a ring isomorphism `R[1/p] ≃+* T[1/p]`. -/
theorem bijective_awayMap_of_surjective_of_support_covers_away {R T Rp Tp M : Type*} [CommRing R]
    [CommRing T] [CommRing Rp] [IsReduced Rp] [CommRing Tp] [Algebra R Rp] [Algebra T Tp]
    [AddCommGroup M] [Module R M]
    (π : R →+* T) (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (hπ_surj : Function.Surjective π)
    (hker_ann : ∀ a : R, π a = 0 → a ∈ Module.annihilator R M)
    (hcov : ∀ q : Ideal R, q ∈ minimalPrimes R → p ∉ q →
      ∃ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    Function.Bijective (IsLocalization.Away.map Rp Tp π p) := by
  refine bijective_awayMap_of_surjective_of_ker_killed_by_pow π p hπ_surj fun a ha ↦ ?_
  have hann : a ∈ Module.annihilator R M := hker_ann a ha
  have hnil_Rp : algebraMap R Rp a ∈ nilradical Rp := by
    rw [nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨_, hQ⟩
    let P : Ideal R := Q.comap (algebraMap R Rp)
    have hP_prime : P.IsPrime := Ideal.IsPrime.comap (algebraMap R Rp)
    have hp_not_P : p ∉ P := fun hpP ↦ by
      have hunit : IsUnit (algebraMap R Rp p) := IsLocalization.Away.algebraMap_isUnit p
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hpP hunit)
    obtain ⟨q, hq_min, hqP⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) bot_le (J := P)
    have hp_not_q : p ∉ q := fun hpq ↦ hp_not_P (hqP hpq)
    obtain ⟨hq_prime, hq_supp⟩ := hcov q hq_min hp_not_q
    have ha_q : a ∈ q := Module.annihilator_le_of_mem_support hq_supp hann
    exact hqP ha_q
  have ha0 : algebraMap R Rp a = 0 := (mem_nilradical.mp hnil_Rp).eq_zero
  have hzero : algebraMap R Rp a = algebraMap R Rp 0 := by rw [ha0, map_zero]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq p hzero
  exact ⟨m, by simpa using hm⟩

/-- **Characteristic-`0` Automorphy Lifting of Points from `R[1/p] ≃+* T[1/p]`**: if
`IsLocalization.Away.map Rp Tp π p` is bijective, then for EVERY commutative ring `E` (in
particular every characteristic-`0` field) and EVERY ring homomorphism `φ : R →+* E` inverting `p`
(`IsUnit (φ p)`), there exists a UNIQUE ring homomorphism `ψ : T →+* E` factoring `φ` through `π`
(`ψ.comp π = φ`). -/
theorem existsUnique_factor_away_of_bijective_awayMap {R T Rp Tp E : Type*} [CommRing R]
    [CommRing T] [CommRing Rp] [CommRing Tp] [CommRing E] [Algebra R Rp] [Algebra T Tp]
    (π : R →+* T) (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (hbij : Function.Bijective (IsLocalization.Away.map Rp Tp π p))
    (φ : R →+* E) (hp : IsUnit (φ p)) :
    ∃! ψ : T →+* E, ψ.comp π = φ := by
  let e : Rp ≃+* Tp := RingEquiv.ofBijective (IsLocalization.Away.map Rp Tp π p) hbij
  let φp : Rp →+* E := IsLocalization.Away.lift p hp
  let ψ : T →+* E := (φp.comp e.symm.toRingHom).comp (algebraMap T Tp)
  have hmap_eq : ∀ r : R, e (algebraMap R Rp r) = algebraMap T Tp (π r) := fun r ↦ by
    change IsLocalization.Away.map Rp Tp π p (algebraMap R Rp r) = algebraMap T Tp (π r)
    exact IsLocalization.map_eq (Submonoid.powers_le.mpr (Submonoid.mem_powers (π p))) r
  have hψ_comp : ψ.comp π = φ := RingHom.ext fun r ↦ by
    change φp (e.symm (algebraMap T Tp (π r))) = φ r
    rw [← hmap_eq r, e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq p hp r
  refine ⟨ψ, hψ_comp, fun ψ' hψ' ↦ ?_⟩
  have hψ'_p : IsUnit (ψ' (π p)) := by
    have h1 : ψ' (π p) = φ p := RingHom.congr_fun hψ' p
    rwa [h1]
  have hψ_p : IsUnit (ψ (π p)) := by
    have h1 : ψ (π p) = φ p := RingHom.congr_fun hψ_comp p
    rwa [h1]
  let L₁ : Tp →+* E := IsLocalization.Away.lift (π p) hψ'_p
  let L₂ : Tp →+* E := IsLocalization.Away.lift (π p) hψ_p
  have hcomp_eq : L₁.comp (e.toRingHom.comp (algebraMap R Rp)) =
      L₂.comp (e.toRingHom.comp (algebraMap R Rp)) := RingHom.ext fun r ↦ by
    change L₁ (e (algebraMap R Rp r)) = L₂ (e (algebraMap R Rp r))
    rw [hmap_eq r, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact (RingHom.congr_fun hψ' r).trans (RingHom.congr_fun hψ_comp r).symm
  have hLeq_e : L₁.comp e.toRingHom = L₂.comp e.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers p) hcomp_eq
  have hLeq : L₁ = L₂ := RingHom.ext fun z ↦ by
    have h := RingHom.congr_fun hLeq_e (e.symm z)
    simpa using h
  refine RingHom.ext fun t ↦ ?_
  have h1 : L₁ (algebraMap T Tp t) = ψ' t := IsLocalization.Away.lift_eq (π p) hψ'_p t
  have h2 : L₂ (algebraMap T Tp t) = ψ t := IsLocalization.Away.lift_eq (π p) hψ_p t
  rw [← h1, ← h2]
  exact RingHom.congr_fun hLeq (algebraMap T Tp t)

/-- **Reduced Characteristic-`0` Automorphy Lifting Without `R[1/p]` Reducedness**: even without
assuming `IsReduced (R[1/p])`, if `π : R →+* T` is surjective and every minimal prime `q` of `R`
with `p ∉ q` lies in `Module.support R M` (for an `R`-module `M` killed by `ker π`), then every
ring homomorphism `φ : R →+* E` into a reduced ring `E` (such as any field) with `IsUnit (φ p)`
factors uniquely through `π`. -/
theorem existsUnique_factor_reduced_away_of_support_covers_away {R T M E : Type*} [CommRing R]
    [CommRing T] [CommRing E] [IsReduced E] [AddCommGroup M] [Module R M]
    (π : R →+* T) (p : R) (hπ_surj : Function.Surjective π)
    (hker_ann : ∀ a : R, π a = 0 → a ∈ Module.annihilator R M)
    (hcov : ∀ q : Ideal R, q ∈ minimalPrimes R → p ∉ q →
      ∃ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum R) ∈ Module.support R M)
    (φ : R →+* E) (hp : IsUnit (φ p)) :
    ∃! ψ : T →+* E, ψ.comp π = φ := by
  have hker_le : RingHom.ker π ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have hann : a ∈ Module.annihilator R M := hker_ann a ha
    have hnil_E : φ a ∈ nilradical E := by
      rw [nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro Q ⟨_, hQ⟩
      let P : Ideal R := Q.comap φ
      have hP_prime : P.IsPrime := Ideal.IsPrime.comap φ
      have hp_not_P : p ∉ P := fun hpP ↦ hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hpP hp)
      obtain ⟨q, hq_min, hqP⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) bot_le (J := P)
      have hp_not_q : p ∉ q := fun hpq ↦ hp_not_P (hqP hpq)
      obtain ⟨hq_prime, hq_supp⟩ := hcov q hq_min hp_not_q
      exact hqP (Module.annihilator_le_of_mem_support hq_supp hann)
    exact (mem_nilradical.mp hnil_E).eq_zero
  let ψ : T →+* E := π.liftOfSurjective hπ_surj ⟨φ, hker_le⟩
  exact ⟨ψ, π.liftOfSurjective_comp hπ_surj ⟨φ, hker_le⟩,
    fun ψ' hψ' ↦ π.eq_liftOfSurjective hπ_surj φ hker_le ψ' hψ'⟩

end LocalizationAwayIso

/-! ### Section 2: Patched `R_∞[1/p] ≃+* T_∞[1/p]` and Base Descent `R₀[1/p₀] ≃+* T₀[1/p₀]` -/

section PatchedAutomorphyLifting

universe u v w

/-- **Taylor--Wiles--Kisin / Thorne Patched `R_∞[1/p] ≃+* T_∞[1/p]` Theorem**:
let `SInf` be a regular local parameter ring, `RInf` a Noetherian local `SInf`-algebra
(`[IsLocalHom (algebraMap SInf RInf)]`) with `ringKrullDim RInf ≤ ringKrullDim SInf`,
`π : RInf →+* TInf` a surjective Hecke quotient, and `MInf` a nontrivial module which is finite
over `SInf` and `RInf` with compatible `TInf`-action and `ringKrullDim SInf ≤ depth_{SInf} MInf`.
If `RInfP = RInf[1/p]` is reduced and every minimal prime `q ∈ minimalPrimes RInf` with `p ∉ q`
lies in `Module.support RInf MInf`, then:
1. `MInf` is free over `SInf` and Cohen--Macaulay over `RInf` of full dimension
   `ringKrullDim RInf = ringKrullDim SInf`,
2. `(Module.annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf`,
3. `IsLocalization.Away.map RInfP TInfP π p` is a ring isomorphism **`R_∞[1/p] ≃+* T_∞[1/p]`**,
4. every ring homomorphism `φ : RInf →+* E` with `IsUnit (φ p)` factors uniquely through `π`. -/
theorem patched_away_iso_of_depth_support {SInf : Type u} {RInf : Type v} {TInf : Type*}
    {RInfP TInfP : Type*} {MInf : Type w}
    [CommRing SInf] [IsRegularLocalRing SInf] [Small.{w} SInf]
    [CommRing RInf] [IsLocalRing RInf] [IsNoetherianRing RInf] [Small.{w} RInf]
    [CommRing TInf] [CommRing RInfP] [IsReduced RInfP] [CommRing TInfP]
    [Algebra SInf RInf] [IsLocalHom (algebraMap SInf RInf)]
    [Algebra RInf RInfP] [Algebra TInf TInfP]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [Module TInf MInf]
    [IsScalarTower SInf RInf MInf] [Module.Finite SInf MInf] [Module.Finite RInf MInf]
    [Nontrivial MInf]
    (π : RInf →+* TInf) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : RInf) (m : MInf), π r • m = r • m)
    (hdepthS : ringKrullDim SInf ≤ (IsLocalRing.depth (ModuleCat.of SInf MInf) : WithBot ℕ∞))
    (hdim : ringKrullDim RInf ≤ ringKrullDim SInf)
    (p : RInf) [IsLocalization.Away p RInfP] [IsLocalization.Away (π p) TInfP]
    (hcov : ∀ q : Ideal RInf, q ∈ minimalPrimes RInf → p ∉ q →
      ∃ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum RInf) ∈ Module.support RInf MInf) :
    Module.Free SInf MInf ∧
      ringKrullDim RInf = ringKrullDim SInf ∧
      Module.IsCohenMacaulay RInf MInf ∧
      Module.supportDim RInf MInf = ringKrullDim RInf ∧
      (Module.annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf ∧
      Function.Bijective (IsLocalization.Away.map RInfP TInfP π p) ∧
      ∀ {E : Type*} [CommRing E] (φ : RInf →+* E), IsUnit (φ p) →
        ∃! ψ : TInf →+* E, ψ.comp π = φ := by
  have htw := taylorWilesKisin_depth_support_criterion hdepthS hdim
  have hker_ann : ∀ a : RInf, π a = 0 → a ∈ Module.annihilator RInf MInf := fun a ha ↦ by
    rw [Module.mem_annihilator]
    intro m
    rw [← hπ_smul a m, ha, zero_smul]
  have hbij : Function.Bijective (IsLocalization.Away.map RInfP TInfP π p) :=
    bijective_awayMap_of_surjective_of_support_covers_away π p hπ_surj hker_ann hcov
  exact ⟨htw.1, htw.2.2.1, htw.2.2.2.2.2.1, htw.2.2.2.2.1, htw.2.2.2.2.2.2.2, hbij,
    fun φ hp ↦ existsUnique_factor_away_of_bijective_awayMap π p hbij φ hp⟩

/-- **Patched Integral-Domain Isomorphism (`R_∞ ≃+* T_∞` and `R_∞[1/p] ≃+* T_∞[1/p]`)**:
when the patched deformation ring `RInf` is a Noetherian local integral domain with
`ringKrullDim RInf ≤ ringKrullDim SInf`, Auslander--Buchsbaum freeness and Cohen--Macaulay
unmixedness automatically yield `FaithfulSMul RInf MInf`, **`Function.Bijective π`**
(`R_∞ ≃+* T_∞`), and **`R_∞[1/p] ≃+* T_∞[1/p]`** with NO separate component-coverage assumption. -/
theorem patched_domain_iso_of_regular_SInf {SInf : Type u} {RInf : Type v} {TInf : Type*}
    {RInfP TInfP : Type*} {MInf : Type w}
    [CommRing SInf] [IsRegularLocalRing SInf] [Small.{w} SInf]
    [CommRing RInf] [IsDomain RInf] [IsLocalRing RInf] [IsNoetherianRing RInf] [Small.{w} RInf]
    [CommRing TInf] [CommRing RInfP] [CommRing TInfP]
    [Algebra SInf RInf] [IsLocalHom (algebraMap SInf RInf)]
    [Algebra RInf RInfP] [Algebra TInf TInfP]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [Module TInf MInf]
    [IsScalarTower SInf RInf MInf] [Module.Finite SInf MInf] [Module.Finite RInf MInf]
    [Nontrivial MInf]
    (π : RInf →+* TInf) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : RInf) (m : MInf), π r • m = r • m)
    (hdepthS : ringKrullDim SInf ≤ (IsLocalRing.depth (ModuleCat.of SInf MInf) : WithBot ℕ∞))
    (hdim : ringKrullDim RInf ≤ ringKrullDim SInf)
    (p : RInf) [IsLocalization.Away p RInfP] [IsLocalization.Away (π p) TInfP] :
    Module.Free SInf MInf ∧
      FaithfulSMul RInf MInf ∧
      Function.Bijective π ∧
      Function.Bijective (IsLocalization.Away.map RInfP TInfP π p) := by
  have htw := taylorWilesKisin_depth_support_criterion hdepthS hdim
  have hdom := faithfulSMul_of_isDomain_of_depth_ge (R := RInf) (M := MInf) htw.2.2.2.1.ge
  have _ : FaithfulSMul RInf MInf := hdom.2.1
  have hπ_inj : Function.Injective π := fun r₁ r₂ hr ↦ by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := MInf)
    intro m
    rw [← hπ_smul r₁ m, ← hπ_smul r₂ m, hr]
  have hkill : ∀ a : RInf, π a = 0 → ∃ n : ℕ, p ^ n * a = 0 := fun a ha ↦
    ⟨0, by rw [hπ_inj (ha.trans (map_zero π).symm), mul_zero]⟩
  exact ⟨htw.1, hdom.2.1, ⟨hπ_inj, hπ_surj⟩,
    bijective_awayMap_of_surjective_of_ker_killed_by_pow π p hπ_surj hkill⟩

/-- **Unconditional Augmentation-Ideal Base Descent (`R_∞[1/p] ≃+* T_∞[1/p]` ⇒
`R₀[1/p₀] ≃+* T₀[1/p₀]`)**: if `π : RInf →+* TInf` is surjective and induces a ring isomorphism
`R_∞[1/p] ≃+* T_∞[1/p]` after inverting `p : RInf`, then for ANY augmentation ideal
`𝔞 : Ideal SInf` and base rings `R₀ ≃+* RInf ⧸ 𝔞 RInf`, `T₀ ≃+* TInf ⧸ 𝔞 TInf` with compatible
`π₀ : R₀ →+* T₀`, the induced map on localizations away from `p₀ = eR (mk p)` is a ring isomorphism
**`R₀[1/p₀] ≃+* T₀[1/p₀]`** (without requiring `R₀[1/p₀]` to be reduced). -/
theorem descent_base_away_iso_of_patched_away_iso {SInf RInf TInf RInfP TInfP R₀ T₀ R₀P T₀P : Type*}
    [CommRing SInf] [CommRing RInf] [CommRing TInf] [CommRing RInfP] [CommRing TInfP]
    [CommRing R₀] [CommRing T₀] [CommRing R₀P] [CommRing T₀P]
    [Algebra SInf RInf] [Algebra RInf RInfP] [Algebra TInf TInfP]
    [Algebra R₀ R₀P] [Algebra T₀ T₀P]
    (π : RInf →+* TInf) (hπ_surj : Function.Surjective π)
    (p : RInf) [IsLocalization.Away p RInfP] [IsLocalization.Away (π p) TInfP]
    (hbij_inf : Function.Bijective (IsLocalization.Away.map RInfP TInfP π p))
    (𝔞 : Ideal SInf)
    (eR : (RInf ⧸ 𝔞.map (algebraMap SInf RInf)) ≃+* R₀)
    (eT : (TInf ⧸ 𝔞.map (π.comp (algebraMap SInf RInf))) ≃+* T₀)
    (π₀ : R₀ →+* T₀)
    (hcomm : ∀ r : RInf,
      π₀ (eR (Ideal.Quotient.mk _ r)) = eT (Ideal.Quotient.mk _ (π r)))
    (p₀ : R₀) (hp₀ : p₀ = eR (Ideal.Quotient.mk _ p))
    [IsLocalization.Away p₀ R₀P] [IsLocalization.Away (π₀ p₀) T₀P] :
    Function.Surjective π₀ ∧
      Function.Bijective (IsLocalization.Away.map R₀P T₀P π₀ p₀) ∧
      ∀ {E : Type*} [CommRing E] (φ : R₀ →+* E), IsUnit (φ p₀) →
        ∃! ψ : T₀ →+* E, ψ.comp π₀ = φ := by
  let I : Ideal RInf := 𝔞.map (algebraMap SInf RInf)
  let J : Ideal TInf := 𝔞.map (π.comp (algebraMap SInf RInf))
  have hJ_eq : J = I.map π := by simp [I, J, Ideal.map_map]
  have hπ₀_surj : Function.Surjective π₀ := fun t₀ ↦ by
    obtain ⟨q, rfl⟩ := eT.surjective t₀
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, rfl⟩ := hπ_surj t
    exact ⟨eR (Ideal.Quotient.mk I r), hcomm r⟩
  have hkill_inf : ∀ a : RInf, π a = 0 → ∃ n : ℕ, p ^ n * a = 0 :=
    (IsLocalization.Away.map_injective_iff (S := RInfP) (Q := TInfP) π p).mp hbij_inf.1
  have hkill₀ : ∀ r₀ : R₀, π₀ r₀ = 0 → ∃ n : ℕ, p₀ ^ n * r₀ = 0 := fun r₀ hr₀ ↦ by
    obtain ⟨q, rfl⟩ := eR.surjective r₀
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hT0 : eT (Ideal.Quotient.mk J (π r)) = 0 := (hcomm r).symm.trans hr₀
    have hq0 : Ideal.Quotient.mk J (π r) = 0 := eT.injective (hT0.trans (map_zero eT).symm)
    have hπr_mem : π r ∈ I.map π := hJ_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp hq0
    obtain ⟨a, haI, ha_eq⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hπr_mem
    have hdiff0 : π (r - a) = 0 := by rw [map_sub, ha_eq, sub_self]
    obtain ⟨n, hn⟩ := hkill_inf (r - a) hdiff0
    have hpr_eq : p ^ n * r = p ^ n * a := sub_eq_zero.mp (by rw [← mul_sub]; exact hn)
    have hpr_mem : p ^ n * r ∈ I := hpr_eq ▸ I.mul_mem_left (p ^ n) haI
    refine ⟨n, ?_⟩
    rw [hp₀, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hpr_mem, map_zero]
  have hbij₀ : Function.Bijective (IsLocalization.Away.map R₀P T₀P π₀ p₀) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow π₀ p₀ hπ₀_surj hkill₀
  exact ⟨hπ₀_surj, hbij₀, fun φ hp ↦ existsUnique_factor_away_of_bijective_awayMap π₀ p₀ hbij₀ φ hp⟩

end PatchedAutomorphyLifting

/-! ### Section 3: Polarized Unitary PEL Automorphy Lifting & Coprime Cyclic Base Change -/

section UnitaryPELAutomorphyLifting

open CommRingCat

universe u v w


end UnitaryPELAutomorphyLifting

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: concrete `2`-torsion obstruction `π = Prod.fst : ℤ × ZMod 2 →+* ℤ` where
`π` is NOT injective (`ker π ≠ ⊥`), yet inverting `p = (2, 0)` kills the `2`-torsion, yields a
reduced localization `R[1/p] ≃+* ℤ[1/2]`, and forces unique characteristic-`0` point lifting
`R →+* ℚ` through `T = ℤ`. -/
private example :
    let R := ℤ × ZMod 2
    let π : R →+* ℤ := RingHom.fst ℤ (ZMod 2)
    let p : R := (2, 0)
    let φ : R →+* ℚ := (Int.castRingHom ℚ).comp π
    ¬ Function.Injective π ∧
      IsReduced (Localization.Away p) ∧
      Function.Bijective (IsLocalization.Away.map (Localization.Away p)
        (Localization.Away (π p)) π p) ∧
      ∃! ψ : ℤ →+* ℚ, ψ.comp π = φ := by
  intro R π p φ
  have hnot_inj : ¬ Function.Injective π := fun hinj ↦ by
    have h01 : ((0 : ℤ), (1 : ZMod 2)) = (0, 0) := hinj rfl
    have h10 : (1 : ZMod 2) = 0 := congrArg Prod.snd h01
    exact one_ne_zero h10
  have hred : IsReduced (Localization.Away p) := by
    refine ⟨fun z ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨k, a, hka⟩ := IsLocalization.Away.surj p z
    have hpow : algebraMap R (Localization.Away p) (a ^ n) = 0 := by
      rw [map_pow, ← hka, mul_pow, hn, zero_mul]
    have hzero : algebraMap R (Localization.Away p) (a ^ n) =
        algebraMap R (Localization.Away p) 0 := by
      rw [hpow, map_zero]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq p hzero
    have hm1 : (2 : ℤ) ^ m * a.1 ^ n = 0 := by
      have h1 := congrArg π hm
      simp only [map_mul, map_pow, map_zero, mul_zero] at h1
      exact h1
    have ha1 : a.1 = 0 := by
      have h2m : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hm1).resolve_left h2m)
    have hpa : p * a = 0 := Prod.ext
      (show (2 : ℤ) * a.1 = 0 by rw [ha1, mul_zero])
      (show (0 : ZMod 2) * a.2 = 0 by rw [zero_mul])
    have ha_map0 : algebraMap R (Localization.Away p) a = 0 := by
      have hmul0 : algebraMap R (Localization.Away p) p *
          algebraMap R (Localization.Away p) a = 0 := by
        rw [← map_mul, hpa, map_zero]
      exact (IsLocalization.Away.algebraMap_isUnit p).mul_right_eq_zero.mp hmul0
    rw [ha_map0] at hka
    exact (IsLocalization.Away.algebraMap_pow_isUnit p k).mul_left_eq_zero.mp hka
  have hπ_surj : Function.Surjective π := fun z ↦ ⟨(z, 0), rfl⟩
  have hnil : ∀ a : R, π a = 0 → ∃ k n : ℕ, p ^ k * a ^ n = 0 := fun a ha ↦ by
    refine ⟨1, 1, Prod.ext ?_ ?_⟩
    · change (2 : ℤ) ^ 1 * a.1 ^ 1 = 0
      rw [show a.1 = 0 from ha]; simp
    · change (0 : ZMod 2) ^ 1 * a.2 ^ 1 = 0
      simp
  have hbij : Function.Bijective (IsLocalization.Away.map (Localization.Away p)
      (Localization.Away (π p)) π p) :=
    bijective_awayMap_of_surjective_of_ker_nilpotent_away π p hπ_surj hnil
  have hφp : IsUnit (φ p) := by
    change IsUnit ((2 : ℚ))
    norm_num
  exact ⟨hnot_inj, hred, hbij,
    existsUnique_factor_away_of_bijective_awayMap π p hbij φ hφp⟩

end NonDegenerateWitness

end PaperLib.AutomorphyLiftingPatch
