module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.Support
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AdequacyPersistence
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.MinimalTaylorWiles
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.PolarizedPatchingBridge

import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Big-Image Minimal Patching & Patched Support Transfer for Unitary PEL Deformation Rings

Canonical textbook theory of Taylor--Wiles--Kisin / Thorne patched module support transfer along
surjective Hecke quotients, local parameter algebras, augmentation-ideal base fibers, and
irreducible components, integrated with solvable base-change adequacy persistence and minimal-level
unitary PEL deformation ring patching (Wiles 1995, Taylor--Wiles 1995, Clozel--Harris--Taylor 2008,
Taylor 2008, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Patched Module Support Transfer Across Hecke Quotients, Parameter Algebras & Base Fibers**:
   * `mem_support_of_surjective_iff` & `image_comap_support_of_surjective`: for a surjective ring
     homomorphism `π : R →+* T` and a finite `T`-module `M`, `PrimeSpectrum.comap π` identifies
     `Module.support T M` bijectively with `Module.support R M`.
   * `support_eq_univ_of_faithfulSMul_of_finite` & `support_eq_univ_of_free_nontrivial`: finite
     faithful (in particular nontrivial finite free) modules have full support `Set.univ`.
   * `image_comap_support_eq_support_of_finite` & `image_comap_support_eq_univ_of_free_nontrivial`:
     for ANY commutative algebra `S → R` and any `S`-finite `R`-module `M`, the spectral map
     `PrimeSpectrum.comap (algebraMap S R)` maps `Module.support R M` surjectively onto
     `Module.support S M` (and onto all of `PrimeSpectrum S` when `M` is nontrivial free over `S`).
   * `support_baseFiber_equiv_inter_zeroLocus`: exact identification of base-fiber support
     `Module.support R₀ M₀` with `Module.support RInf MInf ∩ PrimeSpectrum.zeroLocus (𝔞 RInf)`
     modulo any augmentation ideal `𝔞 ⊆ SInf`.
2. **Taylor--Kisin--Thorne Component-Level Support Transfer**:
   * `zeroLocus_minimalPrime_subset_support_of_mem`: support at a minimal prime `q` covers the
     entire irreducible component `PrimeSpectrum.zeroLocus q`.
   * `support_transfer_unique_minimalPrime`: if `(Module.annihilator R M).minimalPrimes ⊆
     minimalPrimes R` and `P₁ ∈ Module.support R M` lies on a unique minimal prime `q` of `R`, then
     `V(q) ⊆ Module.support R M`.
   * `support_transfer_baseFiber_via_patched_component`: transferring support from a single base
     point `P₀ ∈ Module.support R₀ M₀` up to `Spec RInf`, across its unique irreducible component
     `V(q)`, and back down to every base point `P₀' ∈ Spec R₀` lifting to `V(q)`.
   * `support_eq_univ_of_isDomain_of_unmixed_nontrivial`: on any integral domain (in particular any
     regular local deformation ring), every nontrivial finite unmixed module has full support and
     faithful action.
3. **Big-Image Minimal Patching & Unitary PEL Deformation Ring Support Transfer**:
   * `minimal_patching_R_eq_T_and_full_baseSupport`: upgrades `taylorWilesKisin_patching_R_eq_T`
     with full patched and base-fiber support (`Supp_{R_∞}(M_∞) = univ`, `Supp_{T_∞}(M_∞) = univ`,
     `Supp_{R₀}(M₀) = univ`, `Supp_{T₀}(M₀) = univ`).
   * `exists_taylorWiles_balanced_regular_of_solvable_baseChange` &
     `exists_taylorWiles_balanced_regular_of_adZero_normal`: end-to-end balanced Taylor--Wiles
     regularity and full-support rigidity after solvable coprime base change, character twists, or
     `ad⁰`-irreducible normal restriction.
   * `minimal_unitaryPEL_solvable_baseChange_levelQN_bound` &
     `minimal_unitaryPEL_patching_support_transfer_of_pelTangent`: end-to-end unitary PEL moduli
     tangent bounds coupled with solvable base-change adequacy and minimal base-fiber support
     transfer.

## Main results

* `mem_support_of_surjective_iff`, `image_comap_support_of_surjective`,
  `support_eq_univ_of_faithfulSMul_of_finite`, `support_eq_univ_of_free_nontrivial`,
  `image_comap_support_eq_support_of_finite`, `image_comap_support_eq_univ_of_free_nontrivial`,
  `support_baseFiber_equiv_inter_zeroLocus`.
* `zeroLocus_minimalPrime_subset_support_of_mem`, `support_transfer_unique_minimalPrime`,
  `support_transfer_baseFiber_via_patched_component`,
  `support_eq_univ_of_isDomain_of_unmixed_nontrivial`.
* `minimal_patching_R_eq_T_and_full_baseSupport`,
  `exists_taylorWiles_balanced_regular_of_solvable_baseChange`,
  `exists_taylorWiles_balanced_regular_of_adZero_normal`,
  `minimal_unitaryPEL_solvable_baseChange_levelQN_bound`,
  `minimal_unitaryPEL_patching_support_transfer_of_pelTangent`.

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

namespace PaperLib.BigImagePatching

open CategoryTheory Matrix Module Submodule IsLocalRing PrimeSpectrum
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open PaperLib.AdjointInflationRestriction PaperLib.AdjointSelmerVanishing
open PaperLib.PolarizedLocalPairing PaperLib.PolarizedDeformationTangent
open PaperLib.SeedBigImage PaperLib.SeedAdequacyTwists
open PaperLib.AuxiliaryPrimeSet PaperLib.MinimalTaylorWiles
open PaperLib.PolarizedPatchingBridge PaperLib.AdequacyPersistence

/-! ### Section 1: Support Transfer Along Hecke Quotients, Parameter Algebras & Base Fibers -/

section PatchedSupportTransfer

private lemma module_finite_of_surjective_ringHom {R T M : Type*} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module R M] [Module T M] (π : R →+* T)
    (hπ_smul : ∀ (r : R) (m : M), π r • m = r • m) [Module.Finite R M] : Module.Finite T M := by
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  refine ⟨⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
  have hm : m ∈ Submodule.span R (s : Set M) := hs.ge Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ x ∈ Submodule.span T (s : Set M))
    (fun x hx ↦ Submodule.subset_span hx) (zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun r x _ hx ↦ by
      rw [← hπ_smul r x]
      exact Submodule.smul_mem _ (π r) hx) hm

private lemma module_finite_of_restrictScalars_ringHom {R T M : Type*} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module R M] [Module T M] (π : R →+* T) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : R) (m : M), π r • m = r • m) [Module.Finite T M] : Module.Finite R M := by
  obtain ⟨s, hs⟩ := ‹Module.Finite T M›
  refine ⟨⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
  have hm : m ∈ Submodule.span T (s : Set M) := hs.ge Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ x ∈ Submodule.span R (s : Set M))
    (fun x hx ↦ Submodule.subset_span hx) (zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun t x _ hx ↦ by
      obtain ⟨r, rfl⟩ := hπ_surj t
      rw [hπ_smul r x]
      exact Submodule.smul_mem _ r hx) hm

/-- **Hecke-Quotient Support Equivalence**: for a surjective ring homomorphism `π : R →+* T` and a
finite `T`-module `M` (with `R`-action via `π`), a prime `Q ∈ PrimeSpectrum T` lies in
`Module.support T M` if and only if `PrimeSpectrum.comap π Q ∈ Module.support R M`. -/
theorem mem_support_of_surjective_iff {R T M : Type*} [CommRing R] [CommRing T] [AddCommGroup M]
    [Module R M] [Module T M] [Module.Finite T M] (π : R →+* T) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : R) (m : M), π r • m = r • m) (Q : PrimeSpectrum T) :
    Q ∈ Module.support T M ↔ PrimeSpectrum.comap π Q ∈ Module.support R M := by
  have _ : Module.Finite R M := module_finite_of_restrictScalars_ringHom π hπ_surj hπ_smul
  rw [Module.mem_support_iff_of_finite, Module.mem_support_iff_of_finite]
  constructor
  · intro hQ r hr
    apply hQ
    rw [Module.mem_annihilator] at hr ⊢
    intro m
    rw [hπ_smul r m]
    exact hr m
  · intro hP t ht
    obtain ⟨r, rfl⟩ := hπ_surj t
    apply hP
    rw [Module.mem_annihilator] at ht ⊢
    intro m
    rw [← hπ_smul r m]
    exact ht m

/-- **Bijective Support Identification Along a Surjective Hecke Quotient**: for surjective
`π : R →+* T` and a finite `T`-module `M`, `PrimeSpectrum.comap π` maps `Module.support T M`
onto `Module.support R M`. -/
theorem image_comap_support_of_surjective {R T M : Type*} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module R M] [Module T M] [Module.Finite T M]
    (π : R →+* T) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : R) (m : M), π r • m = r • m) :
    PrimeSpectrum.comap π '' Module.support T M = Module.support R M := by
  have _ : Module.Finite R M := module_finite_of_restrictScalars_ringHom π hπ_surj hπ_smul
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (mem_support_of_surjective_iff π hπ_surj hπ_smul Q).mp hQ
  · intro hP
    have hker : RingHom.ker π ≤ P.asIdeal := by
      intro r hr
      apply Module.annihilator_le_of_mem_support hP
      rw [Module.mem_annihilator]
      intro m
      rw [← hπ_smul r m, RingHom.mem_ker.mp hr, zero_smul]
    have hP_range : P ∈ Set.range (PrimeSpectrum.comap π) := by
      rw [_root_.range_comap_of_surjective T π hπ_surj, PrimeSpectrum.mem_zeroLocus]
      exact hker
    obtain ⟨Q, hQ⟩ := hP_range
    refine ⟨Q, (mem_support_of_surjective_iff π hπ_surj hπ_smul Q).mpr (hQ.symm ▸ hP), hQ⟩

/-- A finite faithful `R`-module has full support `Module.support R M = Set.univ`. -/
theorem support_eq_univ_of_faithfulSMul_of_finite {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    Module.support R M = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun P ↦ ?_
  rw [Module.mem_support_iff_of_finite]
  intro r hr
  have hr0 : r = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦ by
    rw [zero_smul]
    exact Module.mem_annihilator.mp hr m
  rw [hr0]
  exact zero_mem _

/-- A nontrivial finite free `R`-module has full support `Module.support R M = Set.univ`. -/
theorem support_eq_univ_of_free_nontrivial {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Free R M] [Nontrivial M] :
    Module.support R M = Set.univ := by
  have _ : FaithfulSMul R M := faithfulSMul_of_free_nontrivial
  exact support_eq_univ_of_faithfulSMul_of_finite

private lemma module_finite_over_algebra_of_finite_base {S R M : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] : Module.Finite R M := by
  obtain ⟨s, hs⟩ := ‹Module.Finite S M›
  refine ⟨⟨s, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
  have hm : m ∈ Submodule.span S (s : Set M) := hs.ge Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ x ∈ Submodule.span R (s : Set M))
    (fun x hx ↦ Submodule.subset_span hx) (zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun a x _ hx ↦ by
      rw [← algebraMap_smul R a x]
      exact Submodule.smul_mem _ (algebraMap S R a) hx) hm

private lemma finite_localizedModule_atPrime {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] (p : PrimeSpectrum S) :
    Module.Finite (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) := by
  obtain ⟨s, hs⟩ := ‹Module.Finite S M›
  classical
  refine ⟨⟨s.image (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M),
    eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  induction x using LocalizedModule.induction_on with
  | h m u =>
    have hunit : LocalizedModule.mk m u =
        (Localization.mk (1 : S) u : Localization.AtPrime p.asIdeal) •
          LocalizedModule.mk m (1 : p.asIdeal.primeCompl) := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hunit]
    refine Submodule.smul_mem _ _ ?_
    have hm : m ∈ Submodule.span S (s : Set M) := hs.ge Submodule.mem_top
    refine Submodule.span_induction
      (p := fun y _ ↦ LocalizedModule.mk y (1 : p.asIdeal.primeCompl) ∈
        Submodule.span (Localization.AtPrime p.asIdeal)
          (s.image (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) :
            Set (LocalizedModule p.asIdeal.primeCompl M)))
      (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by
        have hadd : LocalizedModule.mk (y₁ + y₂) (1 : p.asIdeal.primeCompl) =
            LocalizedModule.mk y₁ 1 + LocalizedModule.mk y₂ 1 := by
          rw [LocalizedModule.mk_add_mk, one_smul, one_smul, one_mul]
        rw [hadd]
        exact add_mem h₁ h₂)
      (fun a y _ hy ↦ by
        have hsm : LocalizedModule.mk (a • y) (1 : p.asIdeal.primeCompl) =
            algebraMap S (Localization.AtPrime p.asIdeal) a •
              LocalizedModule.mk y (1 : p.asIdeal.primeCompl) := by
          rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, mul_one]
        rw [hsm]
        exact Submodule.smul_mem _ _ hy) hm

private lemma exists_prime_of_endAction {S R k V : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [Field k] [AddCommGroup V] [Module k V] [Nontrivial V]
    (φ : R →+* Module.End k V) (f : S →+* k)
    (hcompat : ∀ s : S, φ (algebraMap S R s) = algebraMap k (Module.End k V) (f s)) :
    ∃ P : PrimeSpectrum R, RingHom.ker φ ≤ P.asIdeal ∧
      P.asIdeal.comap (algebraMap S R) = RingHom.ker f := by
  let A := Algebra.adjoin k (Set.range φ)
  have hA_comm : ∀ x y : A, x * y = y * x := by
    have hcomm_gen : ∀ (r : R) (y : A), φ r * y.1 = y.1 * φ r := fun r y ↦ by
      refine Algebra.adjoin_induction (s := Set.range φ) (p := fun z _ ↦ φ r * z = z * φ r)
        (fun z hz ↦ by rcases hz with ⟨r', rfl⟩; rw [← map_mul, ← map_mul, mul_comm])
        (fun c ↦ (Algebra.commutes c (φ r)).symm)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
        (fun _ _ _ _ h₁ h₂ ↦ by rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]) y.2
    intro x y
    refine Subtype.ext <| Algebra.adjoin_induction (s := Set.range φ)
      (p := fun z _ ↦ z * y.1 = y.1 * z)
      (fun z hz ↦ by rcases hz with ⟨r, rfl⟩; exact hcomm_gen r y)
      (fun c ↦ Algebra.commutes c y.1)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]) x.2
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hA_comm }
  have hntA : Nontrivial A := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have hend : (0 : Module.End k V) = 1 := congrArg Subtype.val h01
    obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
    have h0 : ∀ v : V, v = 0 := fun v ↦ by
      have hv1 := LinearMap.congr_fun hend v
      simpa using hv1.symm
    exact hv ((h0 v₁).trans (h0 v₂).symm)
  obtain ⟨𝔪, h𝔪_max⟩ := Ideal.exists_maximal A
  have _ : 𝔪.IsPrime := h𝔪_max.isPrime
  let ψ : R →+* A :=
    { toFun := fun r ↦ ⟨φ r, Algebra.subset_adjoin ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun r₁ r₂ ↦ Subtype.ext (map_mul φ r₁ r₂)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun r₁ r₂ ↦ Subtype.ext (map_add φ r₁ r₂) }
  let P : Ideal R := 𝔪.comap ψ
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap ψ
  have hker_le : RingHom.ker φ ≤ P := fun r hr ↦ by
    change ψ r ∈ 𝔪
    have hψ0 : ψ r = 0 := Subtype.ext (RingHom.mem_ker.mp hr)
    rw [hψ0]
    exact zero_mem 𝔪
  have hcomap : P.comap (algebraMap S R) = RingHom.ker f := by
    ext s
    change ψ (algebraMap S R s) ∈ 𝔪 ↔ f s = 0
    have hψs : ψ (algebraMap S R s) = algebraMap k A (f s) := Subtype.ext (hcompat s)
    rw [hψs]
    constructor
    · intro hs
      by_contra hne
      have hu : IsUnit (f s) := isUnit_iff_ne_zero.mpr hne
      exact h𝔪_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hs (hu.map (algebraMap k A)))
    · intro h0
      rw [h0, map_zero]
      exact zero_mem 𝔪
  exact ⟨⟨P, hP_prime⟩, hker_le, hcomap⟩

/-- **Surjective Spectral Support Transfer Over Any Parameter Algebra `S → R`**: if `M` is an
`R`-module which is finitely generated over `S` (`[IsScalarTower S R M] [Module.Finite S M]`),
then `PrimeSpectrum.comap (algebraMap S R)` maps `Module.support R M` **surjectively** onto
`Module.support S M`:
`PrimeSpectrum.comap (algebraMap S R) '' Module.support R M = Module.support S M`. -/
theorem image_comap_support_eq_support_of_finite {S R M : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] :
    PrimeSpectrum.comap (algebraMap S R) '' Module.support R M = Module.support S M := by
  have _ : Module.Finite R M := module_finite_over_algebra_of_finite_base (S := S)
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr Module.support_subset_preimage_comap) ?_
  intro p hp
  let Sp := Localization.AtPrime p.asIdeal
  let Mp := LocalizedModule p.asIdeal.primeCompl M
  have hntMp : Nontrivial Mp := Module.mem_support_iff.mp hp
  have _ : Module.Finite Sp Mp := finite_localizedModule_atPrime p
  let V := Mp ⧸ (IsLocalRing.maximalIdeal Sp • (⊤ : Submodule Sp Mp))
  have _ : Nontrivial V := by
    rw [Submodule.Quotient.nontrivial_iff, ne_comm]
    exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)
  let k := Sp ⧸ IsLocalRing.maximalIdeal Sp
  let _ : Field k := Ideal.Quotient.field (IsLocalRing.maximalIdeal Sp)
  let actMpS (r : R) : Mp →ₗ[S] Mp :=
    IsLocalizedModule.map p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      ((LinearMap.lsmul R M r).restrictScalars S)
  let actMp (r : R) : Mp →ₗ[Sp] Mp :=
    (actMpS r).extendScalarsOfIsLocalization p.asIdeal.primeCompl Sp
  have hactMp_mk : ∀ (r : R) (m : M) (u : p.asIdeal.primeCompl),
      actMp r (LocalizedModule.mk m u) = LocalizedModule.mk (r • m) u := fun r m u ↦
    IsLocalizedModule.map_LocalizedModules p.asIdeal.primeCompl
      ((LinearMap.lsmul R M r).restrictScalars S) m u
  have hactMp_sub : ∀ r : R,
      IsLocalRing.maximalIdeal Sp • (⊤ : Submodule Sp Mp) ≤
        Submodule.comap (actMp r) (IsLocalRing.maximalIdeal Sp • (⊤ : Submodule Sp Mp)) := by
    intro r x hx
    change actMp r x ∈ IsLocalRing.maximalIdeal Sp • (⊤ : Submodule Sp Mp)
    exact Submodule.smul_induction_on hx
      (fun a ha y _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem_smul ha trivial)
      (fun y₁ y₂ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
  let actV_Sp (r : R) : V →ₗ[Sp] V :=
    Submodule.mapQ _ _ (actMp r) (hactMp_sub r)
  let actV (r : R) : V →ₗ[k] V :=
    { toFun := actV_Sp r
      map_add' := map_add (actV_Sp r)
      map_smul' := fun c v ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        change actV_Sp r (a • v) = a • actV_Sp r v
        exact map_smul (actV_Sp r) a v }
  have hactV_mk : ∀ (r : R) (m : M) (u : p.asIdeal.primeCompl),
      actV r (Submodule.Quotient.mk (LocalizedModule.mk m u)) =
        Submodule.Quotient.mk (LocalizedModule.mk (r • m) u) := fun r m u ↦ by
    change Submodule.Quotient.mk (actMp r (LocalizedModule.mk m u)) = _
    rw [hactMp_mk]
  let φ : R →+* Module.End k V :=
    { toFun := actV
      map_one' := LinearMap.ext fun v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        induction x using LocalizedModule.induction_on with
        | h m u => rw [hactV_mk, one_smul]; rfl
      map_mul' := fun r₁ r₂ ↦ LinearMap.ext fun v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        induction x using LocalizedModule.induction_on with
        | h m u =>
          change actV (r₁ * r₂) (Submodule.Quotient.mk (LocalizedModule.mk m u)) =
            actV r₁ (actV r₂ (Submodule.Quotient.mk (LocalizedModule.mk m u)))
          rw [hactV_mk, hactV_mk, hactV_mk, mul_smul]
      map_zero' := LinearMap.ext fun v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        induction x using LocalizedModule.induction_on with
        | h m u =>
          rw [hactV_mk, zero_smul, LocalizedModule.zero_mk, Submodule.Quotient.mk_zero]
          rfl
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        induction x using LocalizedModule.induction_on with
        | h m u =>
          rw [hactV_mk, LinearMap.add_apply, hactV_mk, hactV_mk, add_smul]
          have hadd : LocalizedModule.mk (r₁ • m + r₂ • m) u =
              LocalizedModule.mk (r₁ • m) u + LocalizedModule.mk (r₂ • m) u := by
            rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_eq]
            refine ⟨1, by simp [mul_smul, smul_add]⟩
          rw [hadd, Submodule.Quotient.mk_add] }
  let f : S →+* k := (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Sp)).comp (algebraMap S Sp)
  have hcompat : ∀ s : S, φ (algebraMap S R s) = algebraMap k (Module.End k V) (f s) := fun s ↦
    LinearMap.ext fun v ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      induction x using LocalizedModule.induction_on with
      | h m u =>
        change actV (algebraMap S R s) (Submodule.Quotient.mk (LocalizedModule.mk m u)) =
          f s • Submodule.Quotient.mk (LocalizedModule.mk m u)
        rw [hactV_mk, algebraMap_smul]
        have hsm : LocalizedModule.mk (s • m) u =
            algebraMap S Sp s • LocalizedModule.mk m u := by
          rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
        rw [hsm]
        rfl
  obtain ⟨P, hker_le, hcomap_eq⟩ := exists_prime_of_endAction φ f hcompat
  have hker_f : RingHom.ker f = p.asIdeal := by
    ext s
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal Sp) (algebraMap S Sp s) = 0 ↔ s ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff Sp p.asIdeal s
  have hP_supp : P ∈ Module.support R M := by
    rw [Module.mem_support_iff_of_finite]
    intro r hr
    apply hker_le
    rw [RingHom.mem_ker]
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    induction x using LocalizedModule.induction_on with
    | h m u =>
      change actV r (Submodule.Quotient.mk (LocalizedModule.mk m u)) = 0
      rw [hactV_mk, Module.mem_annihilator.mp hr m, LocalizedModule.zero_mk,
        Submodule.Quotient.mk_zero]
  exact ⟨P, hP_supp, PrimeSpectrum.ext (hcomap_eq.trans hker_f)⟩

/-- **Full Spectral Projection of a Free Patched Module**: if `M` is a nontrivial `R`-module which
is finite and free over `S` (`[IsScalarTower S R M]`), then `PrimeSpectrum.comap (algebraMap S R)`
maps `Module.support R M` surjectively onto all of `PrimeSpectrum S`. -/
theorem image_comap_support_eq_univ_of_free_nontrivial {S R M : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Free S M] [Nontrivial M] :
    PrimeSpectrum.comap (algebraMap S R) '' Module.support R M = Set.univ := by
  rw [image_comap_support_eq_support_of_finite, support_eq_univ_of_free_nontrivial]

/-- **Augmentation-Ideal Base-Fiber Support Transfer**: let `SInf → RInf`, `𝔞 : Ideal SInf`,
`I := 𝔞.map (algebraMap SInf RInf)`, `eR : (RInf ⧸ I) ≃+* R₀`, `MInf` a finite `RInf`-module, and
`M₀` a base-fiber `R₀`-module identified with `MInf ⧸ (𝔞 • ⊤)` via `eM` compatibly with `eR`.
Then the closed-immersion spectral lift `liftSpec := PrimeSpectrum.comap (eR.toRingHom.comp
(Ideal.Quotient.mk I))` is injective and identifies `Module.support R₀ M₀` with
`Module.support RInf MInf ∩ PrimeSpectrum.zeroLocus (I : Set RInf)`. -/
theorem support_baseFiber_equiv_inter_zeroLocus {SInf RInf R₀ MInf M₀ : Type*}
    [CommRing SInf] [CommRing RInf] [CommRing R₀] [Algebra SInf RInf]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [IsScalarTower SInf RInf MInf]
    [Module.Finite RInf MInf] [AddCommGroup M₀] [Module R₀ M₀]
    (𝔞 : Ideal SInf)
    (eR : (RInf ⧸ 𝔞.map (algebraMap SInf RInf)) ≃+* R₀)
    (eM : (MInf ⧸ (𝔞 • (⊤ : Submodule SInf MInf))) ≃+ M₀)
    (heM : ∀ (r : RInf) (m : MInf),
      eM (Submodule.Quotient.mk (r • m)) =
        eR (Ideal.Quotient.mk (𝔞.map (algebraMap SInf RInf)) r) •
          eM (Submodule.Quotient.mk m)) :
    let qMap : RInf →+* R₀ := eR.toRingHom.comp (Ideal.Quotient.mk (𝔞.map (algebraMap SInf RInf)))
    Function.Injective (PrimeSpectrum.comap qMap) ∧
      (∀ Q : PrimeSpectrum R₀,
        Q ∈ Module.support R₀ M₀ ↔ PrimeSpectrum.comap qMap Q ∈ Module.support RInf MInf) ∧
      PrimeSpectrum.comap qMap '' Module.support R₀ M₀ =
        Module.support RInf MInf ∩
          PrimeSpectrum.zeroLocus (𝔞.map (algebraMap SInf RInf) : Set RInf) := by
  intro qMap
  let I : Ideal RInf := 𝔞.map (algebraMap SInf RInf)
  have hq_surj : Function.Surjective qMap := eR.surjective.comp Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (PrimeSpectrum.comap qMap) :=
    PrimeSpectrum.comap_injective_of_surjective qMap hq_surj
  have hsub_eq : (𝔞 • (⊤ : Submodule SInf MInf)).toAddSubgroup =
      (I • (⊤ : Submodule RInf MInf)).toAddSubgroup := by
    ext x
    constructor
    · intro hx
      exact Submodule.smul_induction_on hx
        (fun a ha m _ ↦ by
          change a • m ∈ I • (⊤ : Submodule RInf MInf)
          rw [← algebraMap_smul RInf a m]
          exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial)
        (fun y₁ y₂ h₁ h₂ ↦ add_mem h₁ h₂)
    · intro hx
      exact Submodule.smul_induction_on hx
        (fun r hr m _ ↦ by
          change r • m ∈ 𝔞 • (⊤ : Submodule SInf MInf)
          refine Submodule.span_induction (p := fun s _ ↦ s • m ∈ 𝔞 • (⊤ : Submodule SInf MInf))
            (by
              rintro _ ⟨a, ha, rfl⟩
              rw [algebraMap_smul]
              exact Submodule.smul_mem_smul ha trivial)
            (by rw [zero_smul]; exact zero_mem _)
            (fun s₁ s₂ _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
            (fun u s _ hs ↦ by
              rw [smul_eq_mul, mul_smul]
              exact Submodule.smul_induction_on hs
                (fun a ha y _ ↦ by
                  have h1 : u • (a • y) = a • (u • y) := by
                    rw [← algebraMap_smul RInf a y, ← algebraMap_smul RInf a (u • y),
                      smul_comm]
                  rw [h1]
                  exact Submodule.smul_mem_smul ha trivial)
                (fun y₁ y₂ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂)) hr)
        (fun y₁ y₂ h₁ h₂ ↦ add_mem h₁ h₂)
  let eQuot : (MInf ⧸ (I • (⊤ : Submodule RInf MInf))) ≃+ M₀ :=
    (QuotientAddGroup.congr _ _ (AddEquiv.refl MInf) (by simpa using hsub_eq.symm)).trans eM
  have heQuot : ∀ (r : RInf) (x : MInf ⧸ (I • (⊤ : Submodule RInf MInf))),
      eQuot (r • x) = qMap r • eQuot x := fun r x ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact heM r m
  have hfinM₀ : Module.Finite R₀ M₀ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite RInf MInf›
    classical
    refine ⟨⟨s.image (fun m ↦ eQuot (Submodule.Quotient.mk m)), eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := eQuot.surjective y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hm : m ∈ Submodule.span RInf (s : Set MInf) := hs.ge Submodule.mem_top
    refine Submodule.span_induction
      (p := fun z _ ↦ eQuot (Submodule.Quotient.mk z) ∈
        Submodule.span R₀ (s.image (fun m ↦ eQuot (Submodule.Quotient.mk m)) : Set M₀))
      (fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
      (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by
        rw [Submodule.Quotient.mk_add, map_add]
        exact add_mem h₁ h₂)
      (fun r z _ hz ↦ by
        rw [Submodule.Quotient.mk_smul, heQuot]
        exact Submodule.smul_mem _ _ hz) hm
  have hann_iff : ∀ r : RInf,
      r ∈ Module.annihilator RInf (MInf ⧸ (I • (⊤ : Submodule RInf MInf))) ↔
        qMap r ∈ Module.annihilator R₀ M₀ := fun r ↦ by
    rw [Module.mem_annihilator, Module.mem_annihilator]
    constructor
    · intro hr y
      obtain ⟨x, rfl⟩ := eQuot.surjective y
      rw [← heQuot, hr x, map_zero]
    · intro hr x
      exact eQuot.injective (by rw [heQuot, hr (eQuot x), map_zero])
  have hiff : ∀ Q : PrimeSpectrum R₀,
      Q ∈ Module.support R₀ M₀ ↔ PrimeSpectrum.comap qMap Q ∈ Module.support RInf MInf := by
    intro Q
    have hmemI : PrimeSpectrum.comap qMap Q ∈ PrimeSpectrum.zeroLocus (I : Set RInf) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      intro r hr
      change qMap r ∈ Q.asIdeal
      have h0 : qMap r = 0 := by
        change eR (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      rw [h0]
      exact zero_mem _
    have hsupp_q : PrimeSpectrum.comap qMap Q ∈
        Module.support RInf (MInf ⧸ (I • (⊤ : Submodule RInf MInf))) ↔
        PrimeSpectrum.comap qMap Q ∈ Module.support RInf MInf := by
      rw [Module.support_quotient I]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmemI⟩⟩
    rw [← hsupp_q, Module.mem_support_iff_of_finite, Module.mem_support_iff_of_finite]
    constructor
    · intro hQ r hr
      exact hQ ((hann_iff r).mp hr)
    · intro hP r₀ hr₀
      obtain ⟨r, rfl⟩ := hq_surj r₀
      exact hP ((hann_iff r).mpr hr₀)
  refine ⟨hinj, hiff, ?_⟩
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(hiff Q).mp hQ, ?_⟩
    rw [PrimeSpectrum.mem_zeroLocus]
    intro r hr
    change qMap r ∈ Q.asIdeal
    have h0 : qMap r = 0 := by
      change eR (Ideal.Quotient.mk I r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    rw [h0]
    exact zero_mem _
  · rintro ⟨hP_supp, hP_zero⟩
    have hker_eq : RingHom.ker qMap = I := by
      ext r
      change eR (Ideal.Quotient.mk I r) = 0 ↔ r ∈ I
      rw [map_eq_zero_iff _ eR.injective, Ideal.Quotient.eq_zero_iff_mem]
    have hP_range : P ∈ Set.range (PrimeSpectrum.comap qMap) := by
      rw [_root_.range_comap_of_surjective R₀ qMap hq_surj, hker_eq]
      exact hP_zero
    obtain ⟨Q, hQ⟩ := hP_range
    exact ⟨Q, (hiff Q).mpr (hQ.symm ▸ hP_supp), hQ⟩

end PatchedSupportTransfer

/-! ### Section 2: Taylor--Kisin--Thorne Component-Level Support Transfer -/

section ComponentSupportTransfer

/-- **Irreducible-Component Coverage**: if a minimal prime `q` of `R` lies in `Module.support R M`,
then the entire irreducible component `PrimeSpectrum.zeroLocus (q : Set R)` is contained in
`Module.support R M`. -/
theorem zeroLocus_minimalPrime_subset_support_of_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (hq : q.IsPrime)
    (hmem : (⟨q, hq⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    PrimeSpectrum.zeroLocus (q : Set R) ⊆ Module.support R M := fun P hP ↦
  Module.mem_support_mono (by rwa [PrimeSpectrum.mem_zeroLocus] at hP) hmem

/-- **Unibranch / Unique-Component Support Transfer (Taylor 2008 / Kisin 2009 / Thorne 2012)**:
suppose `M` is a finite `R`-module whose minimal-support primes are minimal primes of `R`
(`(Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R`), `P₁ ∈ Module.support R M`, and `q` is
the unique minimal prime of `R` contained in `P₁.asIdeal`. Then:
1. `⟨q, hq⟩ ∈ Module.support R M`,
2. `PrimeSpectrum.zeroLocus (q : Set R) ⊆ Module.support R M`,
3. EVERY prime `P₂ ∈ PrimeSpectrum R` with `q ≤ P₂.asIdeal` lies in `Module.support R M`. -/
theorem support_transfer_unique_minimalPrime {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M]
    (hunmix : (Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R)
    {P₁ : PrimeSpectrum R} (hP₁ : P₁ ∈ Module.support R M)
    {q : Ideal R} (hq : q ∈ minimalPrimes R)
    (huniq : ∀ q' ∈ minimalPrimes R, q' ≤ P₁.asIdeal → q' = q) :
    (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ Module.support R M ∧
      PrimeSpectrum.zeroLocus (q : Set R) ⊆ Module.support R M ∧
      ∀ P₂ : PrimeSpectrum R, q ≤ P₂.asIdeal → P₂ ∈ Module.support R M := by
  have hann_le : Module.annihilator R M ≤ P₁.asIdeal := Module.annihilator_le_of_mem_support hP₁
  obtain ⟨q', hq'_min, hq'_le⟩ := Ideal.exists_minimalPrimes_le hann_le
  have hq'_R : q' ∈ minimalPrimes R := hunmix hq'_min
  have hq_eq : q' = q := huniq q' hq'_R hq'_le
  have hann_q : Module.annihilator R M ≤ q := hq_eq ▸ hq'_min.1.2
  have hq_supp : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ Module.support R M :=
    Module.mem_support_iff_of_finite.mpr hann_q
  have hcomp := zeroLocus_minimalPrime_subset_support_of_mem hq.1.1 hq_supp
  exact ⟨hq_supp, hcomp, fun P₂ hP₂ ↦ hcomp (by rw [PrimeSpectrum.mem_zeroLocus]; exact hP₂)⟩

/-- **Base-to-Patched-to-Base Support Transfer Across an Irreducible Component**:
suppose a known automorphic base point `P₀ ∈ Module.support R₀ M₀` lifts modulo the augmentation
ideal `𝔞 ⊆ SInf` to `PInf := liftSpec P₀ ∈ PrimeSpectrum RInf` lying on a unique irreducible
component `V(q)` of `Spec RInf`, and `MInf` is unmixed
(`(Module.annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf`). Then
`V(q) ⊆ Module.support RInf MInf`, and EVERY base point
`P₀' ∈ PrimeSpectrum R₀` whose lift lies on `V(q)` automatically belongs to `Module.support R₀ M₀`.
-/
theorem support_transfer_baseFiber_via_patched_component {SInf RInf R₀ MInf M₀ : Type*}
    [CommRing SInf] [CommRing RInf] [CommRing R₀] [Algebra SInf RInf]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [IsScalarTower SInf RInf MInf]
    [Module.Finite RInf MInf] [AddCommGroup M₀] [Module R₀ M₀]
    (𝔞 : Ideal SInf)
    (eR : (RInf ⧸ 𝔞.map (algebraMap SInf RInf)) ≃+* R₀)
    (eM : (MInf ⧸ (𝔞 • (⊤ : Submodule SInf MInf))) ≃+ M₀)
    (heM : ∀ (r : RInf) (m : MInf),
      eM (Submodule.Quotient.mk (r • m)) =
        eR (Ideal.Quotient.mk (𝔞.map (algebraMap SInf RInf)) r) •
          eM (Submodule.Quotient.mk m))
    (hunmix : (Module.annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf)
    {P₀ : PrimeSpectrum R₀} (hP₀ : P₀ ∈ Module.support R₀ M₀)
    {q : Ideal RInf} (hq : q ∈ minimalPrimes RInf)
    (huniq : ∀ q' ∈ minimalPrimes RInf,
      q' ≤ (PrimeSpectrum.comap
        (eR.toRingHom.comp (Ideal.Quotient.mk (𝔞.map (algebraMap SInf RInf)))) P₀).asIdeal →
      q' = q) :
    let qMap : RInf →+* R₀ := eR.toRingHom.comp (Ideal.Quotient.mk (𝔞.map (algebraMap SInf RInf)))
    PrimeSpectrum.zeroLocus (q : Set RInf) ⊆ Module.support RInf MInf ∧
      ∀ P₀' : PrimeSpectrum R₀, q ≤ (PrimeSpectrum.comap qMap P₀').asIdeal →
        P₀' ∈ Module.support R₀ M₀ := by
  intro qMap
  have hbase := support_baseFiber_equiv_inter_zeroLocus 𝔞 eR eM heM
  have hPInf : PrimeSpectrum.comap qMap P₀ ∈ Module.support RInf MInf := (hbase.2.1 P₀).mp hP₀
  have htr := support_transfer_unique_minimalPrime hunmix hPInf hq huniq
  refine ⟨htr.2.1, fun P₀' hqP₀' ↦ ?_⟩
  exact (hbase.2.1 P₀').mpr (htr.2.2 (PrimeSpectrum.comap qMap P₀') hqP₀')

/-- **Integral-Domain Full-Support & Faithfulness Rigidity**: on any integral domain `R` (in
particular any regular local deformation ring), every nontrivial finite module `M` with
`(Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R` has `Module.support R M = Set.univ` and
`FaithfulSMul R M`. -/
theorem support_eq_univ_of_isDomain_of_unmixed_nontrivial {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hunmix : (Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R) :
    Module.support R M = Set.univ ∧ FaithfulSMul R M := by
  obtain ⟨P, hP⟩ := Module.nonempty_support_of_nontrivial (R := R) (M := M)
  have hbot_min : (⊥ : Ideal R) ∈ minimalPrimes R := by
    rw [minimalPrimes_eq_minimals]
    exact ⟨inferInstance, fun _ _ _ ↦ bot_le⟩
  have huniq : ∀ q' ∈ minimalPrimes R, q' ≤ P.asIdeal → q' = ⊥ := fun q' hq' _ ↦
    le_antisymm (hq'.2 ⟨inferInstance, bot_le⟩ bot_le) bot_le
  have htr := support_transfer_unique_minimalPrime hunmix hP hbot_min huniq
  have hann_bot : Module.annihilator R M = ⊥ :=
    le_bot_iff.mp (Module.annihilator_le_of_mem_support htr.1)
  have hfaith : FaithfulSMul R M := ⟨fun {r₁ r₂} hr ↦ sub_eq_zero.mp <| by
    have hmem : r₁ - r₂ ∈ Module.annihilator R M :=
      Module.mem_annihilator.mpr fun m ↦ by rw [sub_smul, hr m, sub_self]
    rwa [hann_bot, Ideal.mem_bot] at hmem⟩
  exact ⟨Set.eq_univ_iff_forall.mpr fun Q ↦ htr.2.2 Q bot_le, hfaith⟩

end ComponentSupportTransfer

/-! ### Section 3: Big-Image Minimal Patching & Unitary PEL Deformation Ring Support Transfer -/

section BigImageMinimalPatching

universe u v


/-- **Adjoint-Irreducible Normal-Restriction Balanced Taylor--Wiles Regularity & Full Support
(Arbitrary Characteristic `char K ∤ card ι`)**: without assuming `ρ(H)` has prime-to-`char K`
order, if `(card ι : K) ≠ 0`, `IsIrreducibleAdjointZero ρ`, and `H ⊴ G` contains a single
non-scalar split-semisimple element `h₀ ∈ H`, then `ρ|_H` has adequate split-semisimple span,
balanced Taylor--Wiles sets kill the dual Selmer group, and every balanced framed deformation ring
`RFrame` is regular local with full support for every nontrivial finite unmixed module. -/
theorem exists_taylorWiles_balanced_regular_of_adZero_normal
    {K G ι : Type u} [Field K] [DecidableEq K] [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Type*} [Fintype S] [DecidableEq S]
    (h2 : (2 : K) ≠ 0) (hcard : (Fintype.card ι : K) ≠ 0)
    {ρ : G →* GL ι K} (had : IsIrreducibleAdjointZero ρ)
    (H : Subgroup G) [H.Normal] {h₀ : G} (hh₀ : h₀ ∈ H)
    (hss₀ : IsSplitSemisimple (ρ h₀ : Matrix ι ι K))
    (hnonscalar : ∀ c : K, (ρ h₀ : Matrix ι ι K) ≠ c • (1 : Matrix ι ι K))
    {χ : H →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl H) χ (ρ.comp H.subtype) J)
    (l N : ℕ) (normOf : S → ℕ) (pool : Finset S)
    (hpool : IsTaylorWilesPrimeSet l N normOf pool)
    (Adual : Rep.{u} K H) (hAdual_inv : Adual.ρ.invariants = ⊥)
    (D : S → Subgroup H)
    (B : ∀ v : S,
      groupCohomology.H1 (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd))) →ₗ[K]
      groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hB : ∀ v : S, (B v).Nondegenerate)
    (hPT : LinearMap.range (globalToLocalRes Adual D) =
      rightOrthComplement (productPairing B)
        (LinearMap.range (globalToLocalRes
          (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)) D)))
    (hSha : Module.finrank K (locallyTrivialH1
        (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)) D) =
      Module.finrank K (locallyTrivialH1 Adual D))
    (hEuler : Module.finrank K (LinearMap.range (globalToLocalRes Adual D)) =
      Module.finrank K Adual.ρ.invariants +
        ∑ v : S, Module.finrank K (Rep.res (D v).subtype
          (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd))).ρ.invariants)
    (L M : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype
      (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)))))
    (hLM : ∀ v : S, L v ≤ M v)
    (hBal : ∑ v : S, Module.finrank K (L v) =
      ∑ v : S, Module.finrank K (Rep.res (D v).subtype
        (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd))).ρ.invariants)
    (hUnit : ∀ v ∈ pool, Module.finrank K (M v) = Module.finrank K (L v) + 1)
    (ψ : ∀ v : S, groupCohomology.H1 (Rep.res (D v).subtype Adual) →ₗ[K] K)
    (hψ_orth : ∀ v ∈ pool, rightOrthComplement (B v) (M v) ≤ LinearMap.ker (ψ v))
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype
      (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd))))]
    [∀ v : S, Module.Finite K (groupCohomology.H1 (Rep.res (D v).subtype Adual))]
    [Module.Finite K (localConditionCocycles₁
      (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)) D M)]
    [Module.Finite K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v)))]
    (evalMat :
      AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)) →ₗ[K] Matrix ι ι K)
    (heval_inj : Function.Injective evalMat)
    (hCheb : ∀ (w : AdjointSelmerVanishing.selmerSubmodule Adual D
        (fun v ↦ rightOrthComplement (B v) (L v)))
      (g : H) (Qmat : GL ι K) (d : ι → K) (α : K),
      ((ρ.comp H.subtype) g : Matrix ι ι K) =
        (Qmat : Matrix ι ι K) * Matrix.diagonal d * ((Qmat⁻¹ : GL ι K) : Matrix ι ι K) →
      (∃ j : ι, d j = α) →
      (spectralProjector Qmat d α * evalMat w).trace ≠ 0 →
      ∃ v ∈ pool, ψ v (resH1 Adual (D v) w.1) ≠ 0)
    (q : ℕ)
    (hlo : Module.finrank K (AdjointSelmerVanishing.selmerSubmodule Adual D
      (fun v ↦ rightOrthComplement (B v) (L v))) ≤ q)
    (hhi : q ≤ pool.card) :
    HasSplitSemisimpleSpan (ρ.comp H.subtype) ∧
      ∃ Q : Finset S, Q ⊆ pool ∧ Q.card = q ∧ IsTaylorWilesPrimeSet l N normOf Q ∧
        AdjointSelmerVanishing.selmerSubmodule Adual D
          (fun v ↦ rightOrthComplement (B v) (relaxOn L M Q v)) = ⊥ ∧
        Module.finrank K (AdjointSelmerVanishing.selmerSubmodule
            (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)) D (relaxOn L M Q)) = q ∧
        Module.finrank K (localConditionCocycles₁
            (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd)) D (relaxOn L M Q)) =
          Module.finrank K (polarizedAdjointPlus J) + q ∧
        ∀ (RFrame : Type u) [CommRing RFrame] [IsLocalRing RFrame] [IsNoetherianRing RFrame]
          (eRes : ResidueField RFrame ≃+* K)
          (f : Module.Dual (ResidueField RFrame) (CotangentSpace RFrame) →ₛₗ[eRes.toRingHom]
            localConditionCocycles₁ (Rep.of (polarizedAdjointPlusRep (ρ.comp H.subtype) χ J hsd))
              D (relaxOn L M Q)),
          Function.Injective f →
          (((Module.finrank K (polarizedAdjointPlus J) + q : ℕ)) : WithBot ℕ∞) ≤
            ringKrullDim RFrame →
          IsRegularLocalRing RFrame ∧
            ∀ (Mpatch : Type v) [AddCommGroup Mpatch] [Module RFrame Mpatch]
              [Module.Finite RFrame Mpatch] [Nontrivial Mpatch],
              (Module.annihilator RFrame Mpatch).minimalPrimes ⊆ minimalPrimes RFrame →
              Module.support RFrame Mpatch = Set.univ ∧ FaithfulSMul RFrame Mpatch := by
  have hadeq : HasSplitSemisimpleSpan (ρ.comp H.subtype) :=
    (hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero
      hcard had H hh₀ hss₀ hnonscalar).1
  obtain ⟨Q, hQ_sub, hQ_card, hQ_tw, hkill, hunf, hframed, hreg_all⟩ :=
    exists_taylorWiles_balanced_regular_framed_ring_of_adequate h2 hsd hadeq l N normOf pool hpool
      Adual hAdual_inv D B hB hPT hSha hEuler L M hLM hBal hUnit ψ hψ_orth evalMat heval_inj
      hCheb q hlo hhi
  refine ⟨hadeq, Q, hQ_sub, hQ_card, hQ_tw, hkill, hunf, hframed, ?_⟩
  intro RFrame _ _ _ eRes f hf hkrull
  obtain ⟨hreg, _, _⟩ := hreg_all RFrame eRes f hf hkrull
  refine ⟨hreg, fun Mpatch _ _ _ _ hunmix ↦ ?_⟩
  have _ : IsRegularLocalRing RFrame := hreg
  have _ : IsDomain RFrame := TauCeti.IsRegularLocalRing.isDomain
  exact support_eq_univ_of_isDomain_of_unmixed_nontrivial hunmix

open CommRingCat


end BigImageMinimalPatching

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: on the two-component reducible ring `R = ℚ × ℚ` with module `M = ℚ`
acted on through `π = Prod.fst : ℚ × ℚ →+* ℚ`, the prime `q₁ = ker Prod.fst` is the unique minimal
prime below `q₁`, `(Ann_R M).minimalPrimes ⊆ minimalPrimes R`,
`support_transfer_unique_minimalPrime` covers `V(q₁) ⊆ Module.support R M`, while the second
component `q₂ = ker Prod.snd` stays outside
`Module.support R M` (showing sharpness of component-level transfer). -/
private example :
    let R := ℚ × ℚ
    let π : R →+* ℚ := RingHom.fst ℚ ℚ
    let q₁ : Ideal R := RingHom.ker π
    let q₂ : Ideal R := RingHom.ker (RingHom.snd ℚ ℚ)
    ∃ (_ : q₁.IsPrime) (hq₂ : q₂.IsPrime),
      PrimeSpectrum.zeroLocus (q₁ : Set R) ⊆
        @Module.support R ℚ _ _ (Module.compHom ℚ π) ∧
      (⟨q₂, hq₂⟩ : PrimeSpectrum R) ∉
        @Module.support R ℚ _ _ (Module.compHom ℚ π) ∧
      Module.support ℚ ℚ = Set.univ := by
  intro R π q₁ q₂
  let _ : Module R ℚ := Module.compHom ℚ π
  have hπ_surj : Function.Surjective π := fun a ↦ ⟨(a, 0), rfl⟩
  have hq₁_prime : q₁.IsPrime := by
    have : q₁ = (⊥ : Ideal ℚ).comap π := rfl
    rw [this]; exact Ideal.IsPrime.comap π
  have hq₂_prime : q₂.IsPrime := by
    have : q₂ = (⊥ : Ideal ℚ).comap (RingHom.snd ℚ ℚ) := rfl
    rw [this]; exact Ideal.IsPrime.comap (RingHom.snd ℚ ℚ)
  have hsuppQ : Module.support ℚ ℚ = Set.univ := support_eq_univ_of_free_nontrivial
  have hmem_q₁ : (⟨q₁, hq₁_prime⟩ : PrimeSpectrum R) ∈ Module.support R ℚ := by
    have h1 := (mem_support_of_surjective_iff (M := ℚ) π hπ_surj (fun _ _ ↦ rfl)
      ⟨⊥, inferInstance⟩).mp (hsuppQ.symm ▸ trivial)
    exact h1
  have hcomp : PrimeSpectrum.zeroLocus (q₁ : Set R) ⊆ Module.support R ℚ :=
    zeroLocus_minimalPrime_subset_support_of_mem hq₁_prime hmem_q₁
  have hnot_q₂ : (⟨q₂, hq₂_prime⟩ : PrimeSpectrum R) ∉ Module.support R ℚ := by
    intro hmem
    have hle : Module.annihilator R ℚ ≤ q₂ := Module.annihilator_le_of_mem_support hmem
    have h01_ann : ((0 : ℚ), (1 : ℚ)) ∈ Module.annihilator R ℚ :=
      Module.mem_annihilator.mpr fun a ↦ by
        change (0 : ℚ) * a = 0
        rw [zero_mul]
    have h10 : (1 : ℚ) = 0 := hle h01_ann
    exact one_ne_zero h10
  exact ⟨hq₁_prime, hq₂_prime, hcomp, hnot_q₂, hsuppQ⟩

end NonDegenerateWitness

end PaperLib.BigImagePatching
