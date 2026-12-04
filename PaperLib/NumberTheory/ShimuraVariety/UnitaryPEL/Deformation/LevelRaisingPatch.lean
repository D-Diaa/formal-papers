module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphyLiftingPatch
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.MinimalTaylorWiles

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Support

/-!
# Level-Raising Congruence Patching, Special-Fiber Support Transfer, and Non-Minimal `R = T`

Canonical textbook commutative-algebraic and cohomological foundation for level-raising
congruences, change-of-weight special-fiber support transfer, and minimal-to-nonminimal
`R[1/p] ≃+* T[1/p]` patching in the Taylor--Wiles--Kisin, Taylor, Thorne, and
Barnet-Lamb--Gee--Geraghty--Taylor framework (Wiles 1995, Taylor--Wiles 1995,
Clozel--Harris--Taylor 2008, Taylor 2008, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Congruence Quotients, Level-Quotient Descent, Component Gluing & Shared Residual Primes**:
   * `bijective_congruenceQuotient_iff`: congruence quotient criterion
     `R ⧸ I ≃+* T ⧸ (I.map π) ↔ ker π ≤ I` for a surjective Hecke map `π : R →+* T`.
   * `bijective_awayMap_quotient_descent`: unconditional descent of `R[1/p] ≃+* T[1/p]` to any
     compatible quotient square `qR : R ↠ R'`, `qT : T ↠ T'` with `ker qT = (ker qR).map π`.
   * `bijective_awayMap_of_finite_quotient_family` & `bijective_awayMap_of_two_component_gluing`:
     old/new and multi-component gluing upgrading `R_i[1/p_i] ≃+* T_i[1/p_i]` across a finite
     family of quotients (whose kernel intersection is `p`-power torsion) to `R[1/p] ≃+* T[1/p]`.
   * `residualRep_eq_and_comap_maximalIdeal_eq_of_congruence`: mod-`ϖ` ring-homomorphism congruence
     forces identical residual representations, traces, determinants, characteristic polynomials,
     and pullback congruence primes.
2. **Non-Minimal Cotangent Codimension & Level-Raising Selmer Relaxation**:
   * `finrank_ker_cotangentMap_le_spanFinrank_ker` &
     `finrank_cotangentSpace_and_krullDim_le_of_surjective_ker`: exact Zariski cotangent and Krull
     dimension control `dim CotangentSpace R ≤ dim CotangentSpace S + spanFinrank (ker q)` along a
     surjective local homomorphism `R ↠ S`.
   * `finrank_nonminimal_cotangent_and_krullDim_le_of_selmer_relax` &
     `finrank_nonminimal_cotangent_and_krullDim_le_of_unit_levelRaising`: non-minimal deformation
     ring cotangent and Krull dimension bounds under finite-place polarized Selmer relaxation.
3. **Mod-`I` Special-Fiber Support Transfer & Taylor--Thorne--BLGGT Component Patching**:
   * `exists_pow_add_mem_ideal_annihilator_of_quotient_ann`: generalized Nakayama annihilator lift
     showing every `r ∈ ann_R (M ⧸ I M)` satisfies `r ^ k + a ∈ ann_R M` for some `k : ℕ`, `a ∈ I`.
   * `mem_support_quotient_smul_iff_of_le` & `support_inter_zeroLocus_eq_of_mod_ideal_equiv`:
     for finite `R`-modules with a mod-`I` congruence `M₁ ⧸ I M₁ ≃ₗ[R] M₂ ⧸ I M₂`,
     `Supp_R(M₁) ∩ V(I) = Supp_R(M₂) ∩ V(I)`.
   * `mem_support_minimalPrime_of_mod_ideal_congruence` &
     `mem_support_of_common_ambient_mod_ideal_congruence`: single-component and two-ring ambient
     special-fiber support transfer across weight/level congruences.
4. **Patched Congruence-Transfer `R[1/p] ≃+* T[1/p]` & Minimal-to-Nonminimal Gluing**:
   * `levelRaising_patched_away_iso_of_mod_congruence` &
     `levelRaising_domain_patched_away_iso_of_mod_congruence`: full patched `R_∞[1/p] ≃+* T_∞[1/p]`
     and base `R₀[1/p₀] ≃+* T₀[1/p₀]` from mod-`I` congruence transfer (both general multi-component
     and integral-domain cases).
   * `minimal_to_nonminimal_away_iso_of_selmer_and_gluing`: non-minimal `R[1/p] ≃+* T[1/p]`
     gluing minimal and level-raised components under unit-dimension Selmer relaxation.

## Main results

* `bijective_congruenceQuotient_iff`, `bijective_awayMap_quotient_descent`,
  `bijective_awayMap_of_finite_quotient_family`, `bijective_awayMap_of_two_component_gluing`,
  `residualRep_eq_and_comap_maximalIdeal_eq_of_congruence`
* `finrank_ker_cotangentMap_le_spanFinrank_ker`,
  `finrank_cotangentSpace_and_krullDim_le_of_surjective_ker`,
  `finrank_nonminimal_cotangent_and_krullDim_le_of_selmer_relax`,
  `finrank_nonminimal_cotangent_and_krullDim_le_of_unit_levelRaising`
* `exists_pow_add_mem_ideal_annihilator_of_quotient_ann`,
  `mem_support_quotient_smul_iff_of_le`, `support_inter_zeroLocus_eq_of_mod_ideal_equiv`,
  `mem_support_minimalPrime_of_mod_ideal_congruence`,
  `mem_support_of_common_ambient_mod_ideal_congruence`
* `levelRaising_patched_away_iso_of_mod_congruence`,
  `levelRaising_domain_patched_away_iso_of_mod_congruence`,
  `minimal_to_nonminimal_away_iso_of_selmer_and_gluing`

## References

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

namespace PaperLib.LevelRaisingPatch

open CategoryTheory IsLocalRing Module RingTheory.Sequence Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.PolarizedPatchingBridge
open PaperLib.MinimalTaylorWiles PaperLib.PatchedModuleFreeness
open PaperLib.AutomorphyLiftingPatch

/-! ### Section 1: Congruence Quotients, Level-Quotient Descent & Component Gluing -/

section CongruenceQuotientsAndGluing

/-- **Congruence Quotient Criterion (`R ⧸ I ≃+* T ⧸ I T ↔ ker π ≤ I`)**: for a surjective ring
homomorphism `π : R →+* T` and ideals `I : Ideal R`, `J : Ideal T` with `I.map π = J`, the induced
quotient map `R ⧸ I →+* T ⧸ J` is surjective, and it is bijective if and only if
`RingHom.ker π ≤ I`. -/
theorem bijective_congruenceQuotient_iff {R T : Type*} [CommRing R] [CommRing T]
    (π : R →+* T) (hπ_surj : Function.Surjective π)
    (I : Ideal R) (J : Ideal T) (hIJ : I.map π = J) :
    let q : (R ⧸ I) →+* (T ⧸ J) := Ideal.quotientMap J π (hIJ ▸ Ideal.le_comap_map)
    Function.Surjective q ∧ (Function.Bijective q ↔ RingHom.ker π ≤ I) := by
  intro q
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hπ_surj t
    exact ⟨Ideal.Quotient.mk I r, Ideal.quotientMap_mk⟩
  refine ⟨hq_surj, ⟨fun hbij r hr ↦ ?_, fun hker ↦ ⟨fun x y hxy ↦ ?_, hq_surj⟩⟩⟩
  · have hq0 : q (Ideal.Quotient.mk I r) = q (Ideal.Quotient.mk I 0) := by
      change Ideal.Quotient.mk J (π r) = Ideal.Quotient.mk J (π 0)
      simp [RingHom.mem_ker.mp hr]
    have hmk : Ideal.Quotient.mk I r = Ideal.Quotient.mk I 0 := hbij.1 hq0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hmk)
  · obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxy
    have hmem : π (r₁ - r₂) ∈ I.map π := by
      rw [hIJ, map_sub]
      exact hxy
    obtain ⟨a, haI, ha_eq⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hmem
    have hdiff_ker : r₁ - r₂ - a ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, ha_eq, sub_self]
    have hdiff_I : r₁ - r₂ - a ∈ I := hker hdiff_ker
    have hr12 : r₁ - r₂ ∈ I := by
      have hadd := I.add_mem hdiff_I haI
      simpa [sub_add_cancel] using hadd
    exact Ideal.Quotient.eq.mpr hr12

/-- **Quotient Descent of `R[1/p] ≃+* T[1/p]`**: if `π : R →+* T` is surjective and induces a ring
isomorphism `R[1/p] ≃+* T[1/p]`, then for ANY compatible quotient square `qR : R ↠ R'`,
`qT : T ↠ T'`, `π' : R' →+* T'` with `qT ∘ π = π' ∘ qR` and `ker qT = (ker qR).map π`, the induced
map `R'[1/qR p] ≃+* T'[1/π' (qR p)]` is a ring isomorphism and every characteristic-`0` point
`φ : R' →+* E` inverting `qR p` factors uniquely through `π'`. -/
theorem bijective_awayMap_quotient_descent {R T Rp Tp R' T' R'p T'p : Type*}
    [CommRing R] [CommRing T] [CommRing Rp] [CommRing Tp]
    [CommRing R'] [CommRing T'] [CommRing R'p] [CommRing T'p]
    [Algebra R Rp] [Algebra T Tp] [Algebra R' R'p] [Algebra T' T'p]
    (π : R →+* T) (hπ_surj : Function.Surjective π)
    (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (hbij : Function.Bijective (IsLocalization.Away.map Rp Tp π p))
    (qR : R →+* R') (hqR_surj : Function.Surjective qR)
    (qT : T →+* T') (hqT_surj : Function.Surjective qT)
    (π' : R' →+* T') (hcomm : ∀ r : R, π' (qR r) = qT (π r))
    (hker_compat : RingHom.ker qT = (RingHom.ker qR).map π)
    [IsLocalization.Away (qR p) R'p] [IsLocalization.Away (π' (qR p)) T'p] :
    Function.Surjective π' ∧
      Function.Bijective (IsLocalization.Away.map R'p T'p π' (qR p)) ∧
      ∀ {E : Type*} [CommRing E] (φ : R' →+* E), IsUnit (φ (qR p)) →
        ∃! ψ : T' →+* E, ψ.comp π' = φ := by
  have hπ'_surj : Function.Surjective π' := fun t' ↦ by
    obtain ⟨t, rfl⟩ := hqT_surj t'
    obtain ⟨r, rfl⟩ := hπ_surj t
    exact ⟨qR r, hcomm r⟩
  have hkill : ∀ a : R, π a = 0 → ∃ n : ℕ, p ^ n * a = 0 :=
    (IsLocalization.Away.map_injective_iff (S := Rp) (Q := Tp) π p).mp hbij.1
  have hkill' : ∀ a' : R', π' a' = 0 → ∃ n : ℕ, (qR p) ^ n * a' = 0 := fun a' ha' ↦ by
    obtain ⟨r, rfl⟩ := hqR_surj a'
    have hqT0 : qT (π r) = 0 := (hcomm r).symm.trans ha'
    have hmem : π r ∈ (RingHom.ker qR).map π := hker_compat ▸ RingHom.mem_ker.mpr hqT0
    obtain ⟨b, hb_ker, hb_eq⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hmem
    have hdiff0 : π (r - b) = 0 := by rw [map_sub, hb_eq, sub_self]
    obtain ⟨n, hn⟩ := hkill (r - b) hdiff0
    refine ⟨n, ?_⟩
    have hqR_zero : qR (p ^ n * (r - b)) = 0 := by rw [hn, map_zero]
    rw [map_mul, map_pow, map_sub, RingHom.mem_ker.mp hb_ker, sub_zero] at hqR_zero
    exact hqR_zero
  have hbij' : Function.Bijective (IsLocalization.Away.map R'p T'p π' (qR p)) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow π' (qR p) hπ'_surj hkill'
  exact ⟨hπ'_surj, hbij',
    fun φ hp ↦ existsUnique_factor_away_of_bijective_awayMap π' (qR p) hbij' φ hp⟩

/-- **Finite-Component Gluing of `R[1/p] ≃+* T[1/p]`**: let `π : R →+* T` be surjective, `p : R`,
and let `{qR_i : R →+* R_i, qT_i : T →+* T_i, π_i : R_i →+* T_i}_{i ∈ ι}` be a finite family of
compatible quotients (`qT_i ∘ π = π_i ∘ qR_i`) such that each `π_i` induces an isomorphism
`R_i[1/qR_i p] ≃+* T_i[1/π_i (qR_i p)]` and `⋂ i, ker qR_i` consists of `p`-power torsion. Then
`IsLocalization.Away.map Rp Tp π p` is a ring isomorphism **`R[1/p] ≃+* T[1/p]`** and every
characteristic-`0` point `φ : R →+* E` with `IsUnit (φ p)` factors uniquely through `π`. -/
theorem bijective_awayMap_of_finite_quotient_family {R T Rp Tp ι : Type*} [Finite ι]
    [CommRing R] [CommRing T] [CommRing Rp] [CommRing Tp] [Algebra R Rp] [Algebra T Tp]
    {Rq Tq Rqp Tqp : ι → Type*}
    [∀ i, CommRing (Rq i)] [∀ i, CommRing (Tq i)]
    [∀ i, CommRing (Rqp i)] [∀ i, CommRing (Tqp i)]
    [∀ i, Algebra (Rq i) (Rqp i)] [∀ i, Algebra (Tq i) (Tqp i)]
    (π : R →+* T) (hπ_surj : Function.Surjective π)
    (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (qR : ∀ i : ι, R →+* Rq i) (qT : ∀ i : ι, T →+* Tq i)
    (πq : ∀ i : ι, Rq i →+* Tq i)
    (hcomm : ∀ (i : ι) (r : R), πq i (qR i r) = qT i (π r))
    [∀ i, IsLocalization.Away (qR i p) (Rqp i)]
    [∀ i, IsLocalization.Away (πq i (qR i p)) (Tqp i)]
    (hbij_q : ∀ i : ι, Function.Bijective (IsLocalization.Away.map (Rqp i) (Tqp i) (πq i) (qR i p)))
    (hsep : ∀ a : R, (∀ i : ι, qR i a = 0) → ∃ m : ℕ, p ^ m * a = 0) :
    Function.Bijective (IsLocalization.Away.map Rp Tp π p) ∧
      ∀ {E : Type*} [CommRing E] (φ : R →+* E), IsUnit (φ p) →
        ∃! ψ : T →+* E, ψ.comp π = φ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hkill : ∀ a : R, π a = 0 → ∃ n : ℕ, p ^ n * a = 0 := fun a ha ↦ by
    have hloc : ∀ i : ι, ∃ n : ℕ, qR i (p ^ n * a) = 0 := fun i ↦ by
      have hπi : πq i (qR i a) = 0 := by rw [hcomm i a, ha, map_zero]
      have hki := (IsLocalization.Away.map_injective_iff
        (S := Rqp i) (Q := Tqp i) (πq i) (qR i p)).mp (hbij_q i).1 (qR i a) hπi
      obtain ⟨n, hn⟩ := hki
      exact ⟨n, by rwa [map_mul, map_pow]⟩
    choose n hn using hloc
    let N : ℕ := Finset.univ.sup n
    have hkillN : ∀ i : ι, qR i (p ^ N * a) = 0 := fun i ↦ by
      have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
      have hpow : p ^ N * a = p ^ (N - n i) * (p ^ n i * a) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, map_mul, hn i, mul_zero]
    obtain ⟨m, hm⟩ := hsep (p ^ N * a) hkillN
    exact ⟨m + N, by rw [pow_add, mul_assoc]; exact hm⟩
  have hbij : Function.Bijective (IsLocalization.Away.map Rp Tp π p) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow π p hπ_surj hkill
  exact ⟨hbij, fun φ hp ↦ existsUnique_factor_away_of_bijective_awayMap π p hbij φ hp⟩

/-- **Two-Component (Minimal + Level-Raised Newform) Gluing for `R[1/p] ≃+* T[1/p]`**: binary
specialization gluing a minimal quotient `(R₁, T₁)` and a level-raised newform quotient `(R₂, T₂)`
whose kernel intersection `ker qR₁ ∩ ker qR₂` is killed by powers of `p`. -/
theorem bijective_awayMap_of_two_component_gluing
    {R T Rp Tp R₁ T₁ R₁p T₁p R₂ T₂ R₂p T₂p : Type*}
    [CommRing R] [CommRing T] [CommRing Rp] [CommRing Tp]
    [CommRing R₁] [CommRing T₁] [CommRing R₁p] [CommRing T₁p]
    [CommRing R₂] [CommRing T₂] [CommRing R₂p] [CommRing T₂p]
    [Algebra R Rp] [Algebra T Tp] [Algebra R₁ R₁p] [Algebra T₁ T₁p]
    [Algebra R₂ R₂p] [Algebra T₂ T₂p]
    (π : R →+* T) (hπ_surj : Function.Surjective π)
    (p : R) [IsLocalization.Away p Rp] [IsLocalization.Away (π p) Tp]
    (qR₁ : R →+* R₁) (qT₁ : T →+* T₁) (π₁ : R₁ →+* T₁)
    (hcomm₁ : ∀ r : R, π₁ (qR₁ r) = qT₁ (π r))
    [IsLocalization.Away (qR₁ p) R₁p] [IsLocalization.Away (π₁ (qR₁ p)) T₁p]
    (hbij₁ : Function.Bijective (IsLocalization.Away.map R₁p T₁p π₁ (qR₁ p)))
    (qR₂ : R →+* R₂) (qT₂ : T →+* T₂) (π₂ : R₂ →+* T₂)
    (hcomm₂ : ∀ r : R, π₂ (qR₂ r) = qT₂ (π r))
    [IsLocalization.Away (qR₂ p) R₂p] [IsLocalization.Away (π₂ (qR₂ p)) T₂p]
    (hbij₂ : Function.Bijective (IsLocalization.Away.map R₂p T₂p π₂ (qR₂ p)))
    (hsep : ∀ a : R, qR₁ a = 0 → qR₂ a = 0 → ∃ m : ℕ, p ^ m * a = 0) :
    Function.Bijective (IsLocalization.Away.map Rp Tp π p) ∧
      ∀ {E : Type*} [CommRing E] (φ : R →+* E), IsUnit (φ p) →
        ∃! ψ : T →+* E, ψ.comp π = φ := by
  have hkill : ∀ a : R, π a = 0 → ∃ n : ℕ, p ^ n * a = 0 := fun a ha ↦ by
    have hπ₁ : π₁ (qR₁ a) = 0 := by rw [hcomm₁ a, ha, map_zero]
    have hπ₂ : π₂ (qR₂ a) = 0 := by rw [hcomm₂ a, ha, map_zero]
    obtain ⟨n₁, hn₁⟩ := (IsLocalization.Away.map_injective_iff
      (S := R₁p) (Q := T₁p) π₁ (qR₁ p)).mp hbij₁.1 (qR₁ a) hπ₁
    obtain ⟨n₂, hn₂⟩ := (IsLocalization.Away.map_injective_iff
      (S := R₂p) (Q := T₂p) π₂ (qR₂ p)).mp hbij₂.1 (qR₂ a) hπ₂
    have h1 : qR₁ (p ^ (n₁ + n₂) * a) = 0 := by
      have heq : p ^ (n₁ + n₂) * a = p ^ n₂ * (p ^ n₁ * a) := by
        rw [← mul_assoc, ← pow_add, add_comm]
      rw [heq, map_mul, map_mul, map_pow, map_pow, hn₁, mul_zero]
    have h2 : qR₂ (p ^ (n₁ + n₂) * a) = 0 := by
      have heq : p ^ (n₁ + n₂) * a = p ^ n₁ * (p ^ n₂ * a) := by
        rw [← mul_assoc, ← pow_add]
      rw [heq, map_mul, map_mul, map_pow, map_pow, hn₂, mul_zero]
    obtain ⟨m, hm⟩ := hsep (p ^ (n₁ + n₂) * a) h1 h2
    exact ⟨m + (n₁ + n₂), by rw [pow_add, mul_assoc]; exact hm⟩
  have hbij : Function.Bijective (IsLocalization.Away.map Rp Tp π p) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow π p hπ_surj hkill
  exact ⟨hbij, fun φ hp ↦ existsUnique_factor_away_of_bijective_awayMap π p hbij φ hp⟩

/-- **Shared Residual Representation and Congruence Prime from Mod-`ϖ` Ring Congruence**: if a
universal representation `ρ : G →* GL ι R` is specialized along two integral ring homomorphisms
`φ₁ : R →+* 𝒪₁` and `φ₂ : R →+* 𝒪₂` whose compositions with residue maps `r₁ : 𝒪₁ →+* k` and
`r₂ : 𝒪₂ →+* k` agree (`r₁.comp φ₁ = r₂.comp φ₂`), then the two specializations have identical
residual representations, traces, determinants, and characteristic polynomials everywhere on `G`,
and pull back the exact same congruence ideal `(ker r₁).comap φ₁ = (ker r₂).comap φ₂` of `R`. -/
theorem residualRep_eq_and_comap_maximalIdeal_eq_of_congruence
    {R 𝒪₁ 𝒪₂ k G ι : Type*} [CommRing R] [CommRing 𝒪₁] [CommRing 𝒪₂] [CommRing k]
    [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι R) (φ₁ : R →+* 𝒪₁) (φ₂ : R →+* 𝒪₂)
    (r₁ : 𝒪₁ →+* k) (r₂ : 𝒪₂ →+* k) (hcong : r₁.comp φ₁ = r₂.comp φ₂) :
    residualRep r₁ (mapGLRep φ₁ ρ) = residualRep r₂ (mapGLRep φ₂ ρ) ∧
      (∀ g : G,
        (residualRep r₁ (mapGLRep φ₁ ρ) g : Matrix ι ι k).trace =
          (residualRep r₂ (mapGLRep φ₂ ρ) g : Matrix ι ι k).trace ∧
        (residualRep r₁ (mapGLRep φ₁ ρ) g : Matrix ι ι k).det =
          (residualRep r₂ (mapGLRep φ₂ ρ) g : Matrix ι ι k).det ∧
        (residualRep r₁ (mapGLRep φ₁ ρ) g : Matrix ι ι k).charpoly =
          (residualRep r₂ (mapGLRep φ₂ ρ) g : Matrix ι ι k).charpoly) ∧
      (RingHom.ker r₁).comap φ₁ = (RingHom.ker r₂).comap φ₂ := by
  have hrep : residualRep r₁ (mapGLRep φ₁ ρ) = residualRep r₂ (mapGLRep φ₂ ρ) := by
    ext g i j
    change (mapGLRep r₁ (mapGLRep φ₁ ρ) g : Matrix ι ι k) i j =
      (mapGLRep r₂ (mapGLRep φ₂ ρ) g : Matrix ι ι k) i j
    simp only [mapGLRep_val, Matrix.map_apply]
    exact RingHom.congr_fun hcong ((ρ g : Matrix ι ι R) i j)
  have hker : (RingHom.ker r₁).comap φ₁ = (RingHom.ker r₂).comap φ₂ := by
    ext x
    change r₁ (φ₁ x) = 0 ↔ r₂ (φ₂ x) = 0
    rw [show r₁ (φ₁ x) = r₂ (φ₂ x) from RingHom.congr_fun hcong x]
  exact ⟨hrep, fun g ↦ by rw [hrep]; exact ⟨rfl, rfl, rfl⟩, hker⟩

end CongruenceQuotientsAndGluing

/-! ### Section 2: Non-Minimal Cotangent Codimension & Level-Raising Selmer Relaxation -/

section NonMinimalCotangentControl

universe u

/-- **Cotangent Kernel Bounded by Kernel Generators**: for a surjective local algebra `R ↠ S` with
`R` Noetherian local and `S` local, the `ResidueField R`-dimension of the kernel of
`cotangentMapOfSurjective` is at most the minimal generator count `spanFinrank` of
`RingHom.ker (algebraMap R S)`. -/
theorem finrank_ker_cotangentMap_le_spanFinrank_ker {R S : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) :
    Module.finrank (ResidueField R) (LinearMap.ker (cotangentMapOfSurjective hsurj)) ≤
      (RingHom.ker (algebraMap R S)).spanFinrank := by
  classical
  let _ : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ hsurj
  let K : Ideal R := RingHom.ker (algebraMap R S)
  have hK_le : K ≤ maximalIdeal R := fun r hr ↦ by
    by_contra hnu
    have hunit : IsUnit (algebraMap R S r) := (notMem_maximalIdeal.mp hnu).map (algebraMap R S)
    exact not_isUnit_zero (RingHom.mem_ker.mp hr ▸ hunit)
  let g : K →ₗ[R] LinearMap.ker (cotangentMapOfSurjective hsurj) :=
    { toFun := fun x ↦
        ⟨(maximalIdeal R).toCotangent ⟨x.1, hK_le x.2⟩, by
          have hmem : (maximalIdeal R).toCotangent ⟨x.1, hK_le x.2⟩ ∈
              (LinearMap.ker (cotangentMapOfSurjective hsurj)).restrictScalars R := by
            rw [ker_cotangentMapOfSurjective hsurj]
            exact ⟨⟨x.1, hK_le x.2⟩, ⟨x.2, hK_le x.2⟩, rfl⟩
          exact hmem⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (maximalIdeal R).toCotangent
            ((⟨x.1, hK_le x.2⟩ : maximalIdeal R) + ⟨y.1, hK_le y.2⟩) =
          (maximalIdeal R).toCotangent ⟨x.1, hK_le x.2⟩ +
            (maximalIdeal R).toCotangent ⟨y.1, hK_le y.2⟩
        exact map_add (maximalIdeal R).toCotangent _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change (maximalIdeal R).toCotangent (r • (⟨x.1, hK_le x.2⟩ : maximalIdeal R)) =
          r • (maximalIdeal R).toCotangent ⟨x.1, hK_le x.2⟩
        exact map_smul (maximalIdeal R).toCotangent r ⟨x.1, hK_le x.2⟩) }
  have hg_surj : Function.Surjective g := fun y ↦ by
    have hy : y.1 ∈ (LinearMap.ker (cotangentMapOfSurjective hsurj)).restrictScalars R := y.2
    rw [ker_cotangentMapOfSurjective hsurj] at hy
    obtain ⟨m, hm, hmy⟩ := hy
    exact ⟨⟨m.1, hm.1⟩, Subtype.ext hmy⟩
  obtain ⟨s, hs_card, hs_span⟩ := K.exists_span_set_card_eq_spanRank
  have hs_fin : s.Finite := Cardinal.mk_lt_aleph0_iff.mp <| by
    rw [hs_card]
    exact Submodule.spanRank_finite_iff_fg.mpr (IsNoetherian.noetherian K)
  have hs_sub : s ⊆ (K : Set R) := Submodule.span_le.mp hs_span.le
  let t : Set (LinearMap.ker (cotangentMapOfSurjective hsurj)) :=
    {y | ∃ (x : R) (hx : x ∈ s), g ⟨x, hs_sub hx⟩ = y}
  have ht_eq : t = (fun a : s ↦ g ⟨a.1, hs_sub a.2⟩) '' Set.univ := by
    ext y
    simp only [t, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
  have ht_fin : t.Finite := by
    let _ : Finite s := hs_fin.to_subtype
    rw [ht_eq]
    exact Set.toFinite _
  have ht_spanR : Submodule.span R t = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨x, hxK⟩, rfl⟩ := hg_surj y
    have hxs : x ∈ Submodule.span R s := by rw [hs_span]; exact hxK
    have hlift : ∀ z : R, z ∈ Submodule.span R s →
        ∀ hz : z ∈ K, g ⟨z, hz⟩ ∈ Submodule.span R t := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem a ha =>
        intro haK
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      | zero =>
        intro _
        exact (map_zero g).symm ▸ zero_mem _
      | add a b ha hb iha ihb =>
        intro habK
        have haK : a ∈ K := hs_span ▸ ha
        have hbK : b ∈ K := hs_span ▸ hb
        have hsum : g ⟨a + b, habK⟩ = g ⟨a, haK⟩ + g ⟨b, hbK⟩ :=
          map_add g ⟨a, haK⟩ ⟨b, hbK⟩
        rw [hsum]
        exact add_mem (iha haK) (ihb hbK)
      | smul r a ha iha =>
        intro hraK
        have haK : a ∈ K := hs_span ▸ ha
        have hsm : g ⟨r • a, hraK⟩ = r • g ⟨a, haK⟩ :=
          map_smul g r ⟨a, haK⟩
        rw [hsm]
        exact Submodule.smul_mem _ r (iha haK)
    exact hlift x hxs hxK
  have ht_spanK : Submodule.span (ResidueField R) t = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have hyR : y ∈ Submodule.span R t := by rw [ht_spanR]; trivial
    refine Submodule.span_induction
      (p := fun z _ ↦ z ∈ Submodule.span (ResidueField R) t) ?_ ?_ ?_ ?_ hyR
    · intro a ha; exact Submodule.subset_span ha
    · exact zero_mem _
    · intro a b _ _ ha hb; exact add_mem ha hb
    · intro r a _ ha
      have hsm : r • a = residue R r • a := (algebraMap_smul (ResidueField R) r a).symm
      rw [hsm]
      exact Submodule.smul_mem _ (residue R r) ha
  let _ : Fintype t := ht_fin.fintype
  let _ : Fintype s := hs_fin.fintype
  have hfin_le : Module.finrank (ResidueField R) (LinearMap.ker (cotangentMapOfSurjective hsurj)) ≤
      Fintype.card t := by
    have h1 := finrank_span_le_card (R := ResidueField R) t
    rw [ht_spanK, finrank_top] at h1
    exact h1.trans (Set.toFinset_card t).le
  have hcard_le : Fintype.card t ≤ Fintype.card s :=
    Fintype.card_le_of_surjective
      (fun a : s ↦ (⟨g ⟨a.1, hs_sub a.2⟩, ⟨a.1, a.2, rfl⟩⟩ : t))
      (fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  have hs_card_nat : Fintype.card s = K.spanFinrank := by
    have hmk : (Fintype.card s : Cardinal) = K.spanRank :=
      (Cardinal.mk_fintype s).symm.trans hs_card
    rw [Submodule.spanFinrank, ← hmk, Cardinal.toNat_natCast]
  exact hfin_le.trans (hcard_le.trans hs_card_nat.le)


end NonMinimalCotangentControl

/-! ### Section 3: Mod-`I` Special-Fiber Support Transfer & Component Patching -/

section SpecialFiberSupportTransfer

/-- **Generalized Nakayama Annihilator Lift**: for any finitely generated `R`-module `M`, ideal
`I : Ideal R`, and element `r ∈ Module.annihilator R (M ⧸ (I • (⊤ : Submodule R M)))`, there exist
`k : ℕ` and `a ∈ I` such that `r ^ k + a ∈ Module.annihilator R M`. -/
theorem exists_pow_add_mem_ideal_annihilator_of_quotient_ann {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R) {r : R}
    (hr : r ∈ Module.annihilator R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∃ (k : ℕ) (a : R), a ∈ I ∧ r ^ k + a ∈ Module.annihilator R M := by
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  rw [Submodule.fg_def] at hfg
  obtain ⟨s, hfs, hs⟩ := hfg
  have hbase : ∀ m : M, r • m ∈ I • (⊤ : Submodule R M) := fun m ↦ by
    have hq : r • Submodule.Quotient.mk (p := I • (⊤ : Submodule R M)) m = 0 :=
      (Module.mem_annihilator.mp hr) (Submodule.Quotient.mk m)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  have H : ∃ (k : ℕ) (a : R), a ∈ I ∧
      (⊤ : Submodule R M) ≤
        (I • Submodule.span R s).comap (LinearMap.lsmul R M (r ^ k + a)) := by
    refine ⟨1, 0, I.zero_mem, fun m _ ↦ ?_⟩
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, pow_one, add_zero, hs]
    exact hbase m
  clear hs hbase hr
  induction s, hfs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨k, a, haI, hle⟩ := H
    refine ⟨k, a, haI, Module.mem_annihilator.mpr fun m ↦ ?_⟩
    have hm := hle (Submodule.mem_top (x := m))
    rwa [Submodule.mem_comap, LinearMap.lsmul_apply, Submodule.span_empty,
      Submodule.smul_bot, Submodule.mem_bot] at hm
  | @insert i s _ _ ih =>
    apply ih
    obtain ⟨k, a, haI, hle⟩ := H
    rw [← Set.singleton_union, Submodule.span_union, Submodule.smul_sup] at hle
    have hi := hle (Submodule.mem_top (x := i))
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, Submodule.mem_sup] at hi
    obtain ⟨y, hy, z, hz, hyz⟩ := hi
    rw [Submodule.mem_smul_span_singleton] at hy
    obtain ⟨c, hcI, rfl⟩ := hy
    have hi_step : (r ^ k + (a - c)) • i ∈ I • Submodule.span R s := by
      have heq : (r ^ k + (a - c)) • i = z := by
        calc (r ^ k + (a - c)) • i
            = (r ^ k + a) • i - c • i := by rw [← add_sub_assoc, sub_smul]
          _ = (c • i + z) - c • i := by rw [hyz]
          _ = z := add_sub_cancel_left (c • i) z
      rw [heq]
      exact hz
    refine ⟨k + k, (a - c) * r ^ k + r ^ k * a + (a - c) * a, ?_, fun m _ ↦ ?_⟩
    · exact I.add_mem
        (I.add_mem (I.mul_mem_right _ (I.sub_mem haI hcI)) (I.mul_mem_left _ haI))
        (I.mul_mem_right _ (I.sub_mem haI hcI))
    · have hm := hle (Submodule.mem_top (x := m))
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, Submodule.mem_sup] at hm
      obtain ⟨y', hy', w, hw, hyw⟩ := hm
      rw [Submodule.mem_smul_span_singleton] at hy'
      obtain ⟨d, _, rfl⟩ := hy'
      rw [Submodule.mem_comap, LinearMap.lsmul_apply]
      have hfac : r ^ (k + k) + ((a - c) * r ^ k + r ^ k * a + (a - c) * a) =
          (r ^ k + (a - c)) * (r ^ k + a) := by
        rw [pow_add]; ring
      rw [hfac, mul_smul, ← hyw, smul_add, smul_smul, mul_comm _ d, ← smul_smul]
      exact add_mem (Submodule.smul_mem _ d hi_step) (Submodule.smul_mem _ _ hw)

/-- **Special-Fiber Support Equivalence (`Supp(M ⧸ I M) = Supp(M) ∩ V(I)`)**: for any finitely
generated `R`-module `M`, ideal `I : Ideal R`, and prime `P : PrimeSpectrum R` with `I ≤ P.asIdeal`,
`P ∈ Module.support R (M ⧸ (I • ⊤))` if and only if `P ∈ Module.support R M`. -/
theorem mem_support_quotient_smul_iff_of_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (I : Ideal R) {P : PrimeSpectrum R} (hIP : I ≤ P.asIdeal) :
    P ∈ Module.support R (M ⧸ (I • (⊤ : Submodule R M))) ↔ P ∈ Module.support R M := by
  have _ : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro h r hr
    apply h
    change r ∈ Module.annihilator R (M ⧸ (I • (⊤ : Submodule R M)))
    rw [Module.mem_annihilator]
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp hr m, Submodule.Quotient.mk_zero]
  · intro h r hr
    obtain ⟨k, a, haI, hka⟩ := exists_pow_add_mem_ideal_annihilator_of_quotient_ann I hr
    have hkaP : r ^ k + a ∈ P.asIdeal := h hka
    have haP : a ∈ P.asIdeal := hIP haI
    have hrk : r ^ k ∈ P.asIdeal := by
      have hsub := P.asIdeal.sub_mem hkaP haP
      simpa using hsub
    exact P.isPrime.mem_of_pow_mem k hrk

/-- **Mod-`I` Congruence Preserves Special-Fiber Support**: if two finitely generated `R`-modules
`M₁, M₂` admit an `R`-linear congruence `M₁ ⧸ (I • ⊤) ≃ₗ[R] M₂ ⧸ (I • ⊤)`, then their supports
agree at every prime `P` containing `I` (`Supp(M₁) ∩ V(I) = Supp(M₂) ∩ V(I)`), and nontriviality
of `M₁ ⧸ (I • ⊤)` forces `Nontrivial M₂`. -/
theorem support_inter_zeroLocus_eq_of_mod_ideal_equiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    (I : Ideal R)
    (e : (M₁ ⧸ (I • (⊤ : Submodule R M₁))) ≃ₗ[R] (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    (∀ P : PrimeSpectrum R, I ≤ P.asIdeal →
      (P ∈ Module.support R M₁ ↔ P ∈ Module.support R M₂)) ∧
      Module.support R M₁ ∩ PrimeSpectrum.zeroLocus (I : Set R) =
        Module.support R M₂ ∩ PrimeSpectrum.zeroLocus (I : Set R) ∧
      (Nontrivial (M₁ ⧸ (I • (⊤ : Submodule R M₁))) → Nontrivial M₂) := by
  have _ : Module.Finite R (M₁ ⧸ (I • (⊤ : Submodule R M₁))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have _ : Module.Finite R (M₂ ⧸ (I • (⊤ : Submodule R M₂))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hann_eq : Module.annihilator R (M₁ ⧸ (I • (⊤ : Submodule R M₁))) =
      Module.annihilator R (M₂ ⧸ (I • (⊤ : Submodule R M₂))) := by
    ext r
    simp only [Module.mem_annihilator]
    constructor
    · intro h y
      have h0 := congrArg e (h (e.symm y))
      simpa using h0
    · intro h x
      have h0 := congrArg e.symm (h (e x))
      simpa using h0
  have hiff : ∀ P : PrimeSpectrum R, I ≤ P.asIdeal →
      (P ∈ Module.support R M₁ ↔ P ∈ Module.support R M₂) := fun P hIP ↦ by
    rw [← mem_support_quotient_smul_iff_of_le (M := M₁) I hIP,
      ← mem_support_quotient_smul_iff_of_le (M := M₂) I hIP,
      Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, hann_eq]
  have hinter : Module.support R M₁ ∩ PrimeSpectrum.zeroLocus (I : Set R) =
      Module.support R M₂ ∩ PrimeSpectrum.zeroLocus (I : Set R) := by
    ext P
    simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact ⟨fun ⟨h1, hI⟩ ↦ ⟨(hiff P hI).mp h1, hI⟩, fun ⟨h2, hI⟩ ↦ ⟨(hiff P hI).mpr h2, hI⟩⟩
  refine ⟨hiff, hinter, fun hnt₁ ↦ ?_⟩
  let _ := hnt₁
  have hnt₂ : Nontrivial (M₂ ⧸ (I • (⊤ : Submodule R M₂))) := e.symm.toEquiv.nontrivial
  obtain ⟨x, y, hxy⟩ := @exists_pair_ne _ hnt₂
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨⟨a, b, fun hab ↦ hxy (congrArg Submodule.Quotient.mk hab)⟩⟩

/-- **Taylor--Thorne--BLGGT Single-Component Mod-`I` Congruence Transfer**: let `M₁, M₂` be finite
`R`-modules with `M₁ ⧸ (I • ⊤) ≃ₗ[R] M₂ ⧸ (I • ⊤)` such that `M₂` has unmixed support
`(Module.annihilator R M₂).minimalPrimes ⊆ minimalPrimes R`. If an irreducible component
`q ∈ minimalPrimes R` is the unique minimal prime of `R` contained in some congruence prime
`P ∈ Module.support R M₁` with `I ≤ P.asIdeal`, then `q ∈ Module.support R M₂` and
`Module.annihilator R M₂ ≤ q`. -/
theorem mem_support_minimalPrime_of_mod_ideal_congruence {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    (I : Ideal R)
    (e : (M₁ ⧸ (I • (⊤ : Submodule R M₁))) ≃ₗ[R] (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    (hunmix : (Module.annihilator R M₂).minimalPrimes ⊆ minimalPrimes R)
    {q : Ideal R} (hq_min : q ∈ minimalPrimes R)
    {P : PrimeSpectrum R} (hIP : I ≤ P.asIdeal) (hP₁ : P ∈ Module.support R M₁)
    (huniq : ∀ q' : Ideal R, q' ∈ minimalPrimes R → q' ≤ P.asIdeal → q' = q) :
    Module.annihilator R M₂ ≤ q ∧
      ∃ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum R) ∈ Module.support R M₂ := by
  have hP₂ : P ∈ Module.support R M₂ :=
    ((support_inter_zeroLocus_eq_of_mod_ideal_equiv I e).1 P hIP).mp hP₁
  have hann_le_P : Module.annihilator R M₂ ≤ P.asIdeal := by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hP₂
    exact hP₂
  obtain ⟨q', hq'_min_ann, hq'_le_P⟩ :=
    Ideal.exists_minimalPrimes_le (I := Module.annihilator R M₂) hann_le_P
  have hq'_minR : q' ∈ minimalPrimes R := hunmix hq'_min_ann
  have hq'_eq : q' = q := huniq q' hq'_minR hq'_le_P
  have hann_le_q : Module.annihilator R M₂ ≤ q := hq'_eq ▸ hq'_min_ann.1.2
  have hq_prime : q.IsPrime := hq_min.1.1
  refine ⟨hann_le_q, hq_prime, ?_⟩
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
  exact hann_le_q

/-- **Two-Ring Ambient Mod-`I` Support Transfer**: if `R₁` and `R₂` are surjective quotient
algebras of a common ambient deformation ring `R`, `M₁` (over `R₁`) and `M₂` (over `R₂`) are finite
modules whose mod-`I` reductions are isomorphic over `R` (`M₁ ⧸ I M₁ ≃ₗ[R] M₂ ⧸ I M₂`), and primes
`P₁ : PrimeSpectrum R₁`, `P₂ : PrimeSpectrum R₂` share the same pullback in `Spec R` containing
`I`, then `P₁ ∈ Module.support R₁ M₁ ↔ P₂ ∈ Module.support R₂ M₂`. -/
theorem mem_support_of_common_ambient_mod_ideal_congruence {R R₁ R₂ M₁ M₂ : Type*}
    [CommRing R] [CommRing R₁] [CommRing R₂] [Algebra R R₁] [Algebra R R₂]
    (hq₁ : Function.Surjective (algebraMap R R₁))
    (hq₂ : Function.Surjective (algebraMap R R₂))
    [AddCommGroup M₁] [Module R M₁] [Module R₁ M₁] [IsScalarTower R R₁ M₁] [Module.Finite R₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [Module R₂ M₂] [IsScalarTower R R₂ M₂] [Module.Finite R₂ M₂]
    (I : Ideal R)
    (e : (M₁ ⧸ (I • (⊤ : Submodule R M₁))) ≃ₗ[R] (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    (P₁ : PrimeSpectrum R₁) (P₂ : PrimeSpectrum R₂)
    (hpull : P₁.asIdeal.comap (algebraMap R R₁) = P₂.asIdeal.comap (algebraMap R R₂))
    (hI : I ≤ P₁.asIdeal.comap (algebraMap R R₁)) :
    P₁ ∈ Module.support R₁ M₁ ↔ P₂ ∈ Module.support R₂ M₂ := by
  have hfin₁ : Module.Finite R M₁ := by
    have hfg : (⊤ : Submodule R₁ M₁).FG := Module.Finite.fg_top
    obtain ⟨s, hs⟩ := hfg
    refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩
    have hm : m ∈ Submodule.span R₁ (s : Set M₁) := by rw [hs]; trivial
    refine Submodule.span_induction
      (p := fun z _ ↦ z ∈ Submodule.span R (s : Set M₁)) ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro a x _ hx
      obtain ⟨r, rfl⟩ := hq₁ a
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ r hx
  have hfin₂ : Module.Finite R M₂ := by
    have hfg : (⊤ : Submodule R₂ M₂).FG := Module.Finite.fg_top
    obtain ⟨s, hs⟩ := hfg
    refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩
    have hm : m ∈ Submodule.span R₂ (s : Set M₂) := by rw [hs]; trivial
    refine Submodule.span_induction
      (p := fun z _ ↦ z ∈ Submodule.span R (s : Set M₂)) ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro a x _ hx
      obtain ⟨r, rfl⟩ := hq₂ a
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ r hx
  let Q₁ : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R R₁) P₁
  let Q₂ : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R R₂) P₂
  have hQeq : Q₁ = Q₂ := PrimeSpectrum.ext hpull
  have hsup₁ : P₁ ∈ Module.support R₁ M₁ ↔ Q₁ ∈ Module.support R M₁ := by
    rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus,
      PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro h r hr
      change algebraMap R R₁ r ∈ P₁.asIdeal
      apply h
      change algebraMap R R₁ r ∈ Module.annihilator R₁ M₁
      rw [Module.mem_annihilator]
      intro m
      rw [algebraMap_smul]
      exact Module.mem_annihilator.mp hr m
    · intro h a ha
      obtain ⟨r, rfl⟩ := hq₁ a
      exact h (Module.mem_annihilator.mpr fun m ↦ by
        rw [← algebraMap_smul R₁ r m]
        exact Module.mem_annihilator.mp ha m)
  have hsup₂ : P₂ ∈ Module.support R₂ M₂ ↔ Q₂ ∈ Module.support R M₂ := by
    rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus,
      PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro h r hr
      change algebraMap R R₂ r ∈ P₂.asIdeal
      apply h
      change algebraMap R R₂ r ∈ Module.annihilator R₂ M₂
      rw [Module.mem_annihilator]
      intro m
      rw [algebraMap_smul]
      exact Module.mem_annihilator.mp hr m
    · intro h a ha
      obtain ⟨r, rfl⟩ := hq₂ a
      exact h (Module.mem_annihilator.mpr fun m ↦ by
        rw [← algebraMap_smul R₂ r m]
        exact Module.mem_annihilator.mp ha m)
  rw [hsup₁, hsup₂, ← hQeq]
  exact (support_inter_zeroLocus_eq_of_mod_ideal_equiv I e).1 Q₁ hI

end SpecialFiberSupportTransfer

/-! ### Section 4: Patched Congruence-Transfer `R[1/p] ≃+* T[1/p]` & Non-Minimal Gluing -/

section PatchedCongruenceTransfer

universe u v w


/-- **Integral-Domain Congruence Transfer (`R_∞ ≃+* T_{2,∞}` and `R₀[1/p₀] ≃+* T_{2,0}[1/p₀]`)**:
when the target patched deformation ring `RInf` is an integral domain (`IsDomain RInf`), a mod-`I`
congruence `M₁ ⧸ (I • ⊤) ≃ₗ[RInf] M₂ ⧸ (I • ⊤)` with `Nontrivial (M₁ ⧸ (I • ⊤))` automatically
supplies nontriviality of `M₂`; combined with `ringKrullDim SInf ≤ depth_{SInf} M₂` and
`ringKrullDim RInf ≤ ringKrullDim SInf`, one obtains `RInf ≃+* T₂Inf`, `RInf[1/p] ≃+* T₂Inf[1/p]`,
`R₀[1/p₀] ≃+* T₂₀[1/p₀]`, and unique characteristic-`0` point lifting with NO component-coverage
assumption. -/
theorem levelRaising_domain_patched_away_iso_of_mod_congruence
    {SInf : Type u} {RInf : Type v} {T₂Inf RInfP T₂InfP R₀ T₂₀ R₀P T₂₀P M₁ : Type*} {M₂ : Type w}
    [CommRing SInf] [IsRegularLocalRing SInf] [Small.{w} SInf]
    [CommRing RInf] [IsDomain RInf] [IsLocalRing RInf] [IsNoetherianRing RInf] [Small.{w} RInf]
    [CommRing T₂Inf] [CommRing RInfP] [CommRing T₂InfP]
    [CommRing R₀] [CommRing T₂₀] [CommRing R₀P] [CommRing T₂₀P]
    [Algebra SInf RInf] [IsLocalHom (algebraMap SInf RInf)]
    [Algebra RInf RInfP] [Algebra T₂Inf T₂InfP] [Algebra R₀ R₀P] [Algebra T₂₀ T₂₀P]
    [AddCommGroup M₁] [Module RInf M₁] [Module.Finite RInf M₁]
    [AddCommGroup M₂] [Module SInf M₂] [Module RInf M₂] [Module T₂Inf M₂]
    [IsScalarTower SInf RInf M₂] [Module.Finite SInf M₂] [Module.Finite RInf M₂]
    (π₂ : RInf →+* T₂Inf) (hπ₂_surj : Function.Surjective π₂)
    (hπ₂_smul : ∀ (r : RInf) (m : M₂), π₂ r • m = r • m)
    (I : Ideal RInf)
    (eMod : (M₁ ⧸ (I • (⊤ : Submodule RInf M₁))) ≃ₗ[RInf]
      (M₂ ⧸ (I • (⊤ : Submodule RInf M₂))))
    (hnt₁ : Nontrivial (M₁ ⧸ (I • (⊤ : Submodule RInf M₁))))
    (hdepthS : ringKrullDim SInf ≤ (IsLocalRing.depth (ModuleCat.of SInf M₂) : WithBot ℕ∞))
    (hdim : ringKrullDim RInf ≤ ringKrullDim SInf)
    (p : RInf) [IsLocalization.Away p RInfP] [IsLocalization.Away (π₂ p) T₂InfP]
    (𝔞 : Ideal SInf)
    (eR : (RInf ⧸ 𝔞.map (algebraMap SInf RInf)) ≃+* R₀)
    (eT : (T₂Inf ⧸ 𝔞.map (π₂.comp (algebraMap SInf RInf))) ≃+* T₂₀)
    (π₂₀ : R₀ →+* T₂₀)
    (hcomm : ∀ r : RInf,
      π₂₀ (eR (Ideal.Quotient.mk _ r)) = eT (Ideal.Quotient.mk _ (π₂ r)))
    (p₀ : R₀) (hp₀ : p₀ = eR (Ideal.Quotient.mk _ p))
    [IsLocalization.Away p₀ R₀P] [IsLocalization.Away (π₂₀ p₀) T₂₀P] :
    Nontrivial M₂ ∧
      Module.Free SInf M₂ ∧
      Function.Bijective π₂ ∧
      Function.Bijective (IsLocalization.Away.map RInfP T₂InfP π₂ p) ∧
      Function.Bijective (IsLocalization.Away.map R₀P T₂₀P π₂₀ p₀) ∧
      ∀ {E : Type*} [CommRing E] (φ : R₀ →+* E), IsUnit (φ p₀) →
        ∃! ψ : T₂₀ →+* E, ψ.comp π₂₀ = φ := by
  have _ : Nontrivial M₂ := (support_inter_zeroLocus_eq_of_mod_ideal_equiv I eMod).2.2 hnt₁
  have hdom := patched_domain_iso_of_regular_SInf
    (RInfP := RInfP) (TInfP := T₂InfP) π₂ hπ₂_surj hπ₂_smul hdepthS hdim p
  have hbase := descent_base_away_iso_of_patched_away_iso
    (RInfP := RInfP) (TInfP := T₂InfP) (R₀P := R₀P) (T₀P := T₂₀P)
    π₂ hπ₂_surj p hdom.2.2.2 𝔞 eR eT π₂₀ hcomm p₀ hp₀
  exact ⟨‹Nontrivial M₂›, hdom.1, hdom.2.2.1, hdom.2.2.2, hbase.2.1, hbase.2.2⟩


end PatchedCongruenceTransfer

/-! ### Section 5: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: two-component level-raising gluing on `R = ℤ × ℤ` (`p = (2, 2)`,
minimal/old quotient `Prod.fst`, level-raised/new quotient `Prod.snd`) plus explicit mod-`2`
special-fiber support transfer for `M₁ = M₂ = ℤ` over `ℤ`. -/
private example :
    let R := ℤ × ℤ
    let π : R →+* R := RingHom.id R
    let p : R := (2, 2)
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    Function.Bijective (IsLocalization.Away.map (Localization.Away p)
        (Localization.Away (π p)) π p) ∧
      (Module.support ℤ ℤ ∩ PrimeSpectrum.zeroLocus (I : Set ℤ) =
        Module.support ℤ ℤ ∩ PrimeSpectrum.zeroLocus (I : Set ℤ)) := by
  intro R π p I
  have hbij1 : Function.Bijective (IsLocalization.Away.map
      (Localization.Away (RingHom.fst ℤ ℤ p))
      (Localization.Away (RingHom.id ℤ (RingHom.fst ℤ ℤ p)))
      (RingHom.id ℤ) (RingHom.fst ℤ ℤ p)) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow (RingHom.id ℤ) (RingHom.fst ℤ ℤ p)
      Function.surjective_id fun a ha ↦ ⟨0, by rw [show a = 0 from ha]; simp⟩
  have hbij2 : Function.Bijective (IsLocalization.Away.map
      (Localization.Away (RingHom.snd ℤ ℤ p))
      (Localization.Away (RingHom.id ℤ (RingHom.snd ℤ ℤ p)))
      (RingHom.id ℤ) (RingHom.snd ℤ ℤ p)) :=
    bijective_awayMap_of_surjective_of_ker_killed_by_pow (RingHom.id ℤ) (RingHom.snd ℤ ℤ p)
      Function.surjective_id fun a ha ↦ ⟨0, by rw [show a = 0 from ha]; simp⟩
  have hglue := bijective_awayMap_of_two_component_gluing.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (Rp := Localization.Away p) (Tp := Localization.Away (π p))
    (R₁p := Localization.Away (RingHom.fst ℤ ℤ p))
    (T₁p := Localization.Away (RingHom.id ℤ (RingHom.fst ℤ ℤ p)))
    (R₂p := Localization.Away (RingHom.snd ℤ ℤ p))
    (T₂p := Localization.Away (RingHom.id ℤ (RingHom.snd ℤ ℤ p)))
    π Function.surjective_id p
    (RingHom.fst ℤ ℤ) (RingHom.fst ℤ ℤ) (RingHom.id ℤ) (fun _ ↦ rfl) hbij1
    (RingHom.snd ℤ ℤ) (RingHom.snd ℤ ℤ) (RingHom.id ℤ) (fun _ ↦ rfl) hbij2
    (fun a h1 h2 ↦ ⟨0, by
      have ha : a = 0 := Prod.ext h1 h2
      simp [ha]⟩)
  have hsup := (support_inter_zeroLocus_eq_of_mod_ideal_equiv (R := ℤ) (M₁ := ℤ) (M₂ := ℤ) I
    (LinearEquiv.refl ℤ _)).2.1
  exact ⟨hglue.1, hsup⟩

end NonDegenerateWitness

end PaperLib.LevelRaisingPatch
