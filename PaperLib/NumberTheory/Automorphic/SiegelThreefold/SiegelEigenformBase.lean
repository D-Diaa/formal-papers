/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Free DVR Extensions, Univariate Gauss Localization, and Left-Multiplication Norms

This module develops the foundational commutative algebra over discrete valuation rings (DVRs)
needed for unconditional multi-eigenform congruence lifting without rank-$1$ localization
hypotheses:

1. **Finite Free DVR Extension Identities**: exact ramification--residue relation
   $e \cdot f = \mathrm{finrank}_{\mathcal{O}}(S)$ for any finite free integral-domain DVR
   extension $S / \mathcal{O}$, residue-field length tower multiplicativity, and product colength
   additivity over DVRs.
2. **Univariate Gauss Localization $\mathcal{O}[X]_{(\varpi)}$**: primality of
   $\varpi \mathcal{O}[X]$, unit reflection for primitive polynomials, and Gauss divisibility
   reflection from $\mathcal{O}[X]_{(\varpi)}$ down to $\mathcal{O}$.
3. **Polynomial Left-Multiplication Norm Matrix**: the injective ring homomorphism
   `polyLeftMulMatrix b : S[X] →+* Matrix (Fin d) (Fin d) 𝒪[X]` and the Gauss-lemma determinant
   unit theorem proving that the norm polynomial $\det(m_Q) \in \mathcal{O}[X]$ of any primitive
   polynomial $Q \in S[X]$ has a unit coefficient in $\mathcal{O}$ and hence becomes a unit in
   $\mathcal{O}[X]_{(\varpi)}$.

## Main definitions

* `gaussPrimeIdeal`, `GaussLocalRing`: the prime ideal $\varpi \mathcal{O}[X] \subset
  \mathcal{O}[X]$ and the univariate Gauss-valuation localization $R = \mathcal{O}[X]_{(\varpi)}$.
* `polyLeftMulMatrix`: ring homomorphism $S[X] \to M_d(\mathcal{O}[X])$ realizing left
  multiplication on a finite free DVR extension $S / \mathcal{O}$ with basis $b$.

## Main results

* `dvr_length_quot_span_pow`, `dvr_length_quot_uniformizer_eq_finrank`,
  `dvr_length_quot_span_prod`: exact DVR quotient colength formulas.
* `dvr_extension_ramification_residue_identity`, `dvr_residue_length_tower`: exact
  $e \cdot f = \mathrm{finrank}_{\mathcal{O}}(S)$ and residue-length tower multiplicativity.
* `isPrime_gaussPrimeIdeal`, `isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff`,
  `gauss_dvd_reflection`: primality and divisibility reflection in $\mathcal{O}[X]_{(\varpi)}$.
* `polyLeftMulMatrix_laws`, `exists_isUnit_coeff_det_polyLeftMulMatrix`: structural laws and
  primitive determinant unit theorem.

## Source Correspondence

* `\label{thm:seb-dvr-ef}` — `dvr_length_quot_span_pow`, `dvr_length_quot_uniformizer_eq_finrank`,
  `dvr_extension_ramification_residue_identity`, `dvr_residue_length_tower`,
  `dvr_length_quot_span_prod`.
* `\label{thm:seb-gauss-loc}` — `mem_gaussPrimeIdeal_iff`, `isPrime_gaussPrimeIdeal`,
  `isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff`, `gauss_dvd_reflection`.
* `\label{thm:seb-leftmul-det}` — `coeff_polyLeftMulMatrix`, `polyLeftMulMatrix_laws`,
  `exists_isUnit_coeff_det_polyLeftMulMatrix`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987, §11.
* D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976, Chapter 3.
-/

public section

noncomputable section

open IsDiscreteValuationRing Matrix Polynomial
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformBase

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem coeff_sum_monomial_of_support {R : Type*} [Semiring R] (s : Finset ℕ) (g : ℕ → R)
    (k : ℕ) :
    (∑ n ∈ s, Polynomial.monomial n (g n)).coeff k = if k ∈ s then g k else 0 := by
  rw [finset_sum_coeff]
  by_cases hk : k ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · exact Polynomial.coeff_monomial_same k (g k)
    · intro n _ hnk; exact Polynomial.coeff_monomial_of_ne _ hnk.symm
    · intro hnot; exact absurd hk hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Finset.sum_eq_zero]
    intro n hn; exact Polynomial.coeff_monomial_of_ne _ (fun heq ↦ hk (heq ▸ hn))

/-! ### 1. Finite Free DVR Extensions: Ramification Index, Residue Degree, and Tower Law -/

section DvrExtensionRamificationResidue

/-- Over a DVR `𝒪` with uniformizer `ϖ`, the quotient `𝒪 ⧸ Ideal.span {ϖ ^ k}` has exact
`𝒪`-length `k`. -/
theorem dvr_length_quot_span_pow {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (k : ℕ) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ k}) = (k : ℕ∞) := by
  have hEq : Ideal.span {ϖ ^ k} = IsLocalRing.maximalIdeal 𝒪 ^ k := by
    rw [(irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  rw [(Submodule.quotEquivOfEq _ _ hEq).length_eq,
    DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k,
    DvrFittingTransfer.dvr_length_quot_maximalIdeal 𝒪, mul_one]

/-- Over a DVR `𝒪`, the colength of a principal ideal generated by a finite product equals the
sum of the colengths of its factors. -/
theorem dvr_length_quot_span_prod {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ι : Type*} (s : Finset ι) (f : ι → 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {∏ i ∈ s, f i}) =
      ∑ i ∈ s, Module.length 𝒪 (𝒪 ⧸ Ideal.span {f i}) := by
  classical
  have hbot_top : Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) = ⊤ := by
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    by_contra hne
    let k : ℕ := (Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪))).toNat + 1
    have hle : Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ k}) ≤
        Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) :=
      Module.length_le_of_surjective (Submodule.factor bot_le) (Submodule.factor_surjective bot_le)
    rw [dvr_length_quot_span_pow hϖ k, ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
    omega
  have hmul : ∀ x y : 𝒪,
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {x * y}) =
        Module.length 𝒪 (𝒪 ⧸ Ideal.span {x}) + Module.length 𝒪 (𝒪 ⧸ Ideal.span {y}) := by
    intro x y
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    by_cases hx : x = 0
    · subst hx; rw [zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, hbot_top, top_add]
    · by_cases hy : y = 0
      · subst hy; rw [mul_zero, Ideal.span_singleton_eq_bot.mpr rfl, hbot_top, add_top]
      · obtain ⟨a, ha⟩ := ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hx) hϖ
        obtain ⟨b, hb⟩ := ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hy) hϖ
        have hxy : Ideal.span {x * y} = Ideal.span {ϖ ^ (a + b)} := by
          rw [← Ideal.span_singleton_mul_span_singleton, ha, hb,
            Ideal.span_singleton_mul_span_singleton, ← pow_add]
        rw [(Submodule.quotEquivOfEq _ _ hxy).length_eq,
          (Submodule.quotEquivOfEq _ _ ha).length_eq,
          (Submodule.quotEquivOfEq _ _ hb).length_eq,
          dvr_length_quot_span_pow hϖ (a + b), dvr_length_quot_span_pow hϖ a,
          dvr_length_quot_span_pow hϖ b, Nat.cast_add]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Ideal.span_singleton_one]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hmul, Finset.sum_insert ha, ih]

/-- Over a DVR `𝒪` with uniformizer `ϖ`, any finite free `𝒪`-module `S` satisfies
`Module.length 𝒪 (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) = Module.finrank 𝒪 S`. -/
theorem dvr_length_quot_uniformizer_eq_finrank {𝒪 S : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing S] [Algebra 𝒪 S] [Module.Finite 𝒪 S] [Module.Free 𝒪 S]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Module.length 𝒪 (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) = (Module.finrank 𝒪 S : ℕ∞) := by
  set d := Module.finrank 𝒪 S
  let b : Module.Basis (Fin d) 𝒪 S := Module.finBasis 𝒪 S
  let pI : Ideal 𝒪 := Ideal.span {ϖ}
  have hp_max : IsLocalRing.maximalIdeal 𝒪 = pI := (irreducible_iff_uniformizer ϖ).mp hϖ
  let toPi : S →ₗ[𝒪] (Fin d → (𝒪 ⧸ pI)) :=
    { toFun := fun s j ↦ Ideal.Quotient.mk pI (b.repr s j)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by
        ext j
        change Ideal.Quotient.mk pI (b.repr (r • x) j) =
          Ideal.Quotient.mk pI r * Ideal.Quotient.mk pI (b.repr x j)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
  have hSurj : Function.Surjective toPi := fun q ↦ by
    let v : Fin d → 𝒪 := fun j ↦ Quotient.out (q j)
    refine ⟨b.equivFun.symm v, ?_⟩
    ext j
    change Ideal.Quotient.mk pI (b.repr (b.equivFun.symm v) j) = q j
    have hv : b.repr (b.equivFun.symm v) j = v j := by
      change b.equivFun (b.equivFun.symm v) j = v j
      rw [LinearEquiv.apply_symm_apply]
    rw [hv]
    exact Ideal.Quotient.mk_out (q j)
  have hKer : LinearMap.ker toPi = (Ideal.span {algebraMap 𝒪 S ϖ}).restrictScalars 𝒪 := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · intro hx0
      have hcoord : ∀ j : Fin d, b.repr x j ∈ pI := fun j ↦
        (Ideal.Quotient.eq_zero_iff_mem).mp (congrFun hx0 j)
      let w : Fin d → 𝒪 := fun j ↦ (Ideal.mem_span_singleton.mp (hcoord j)).choose
      have hw : ∀ j : Fin d, b.repr x j = ϖ * w j := fun j ↦
        (Ideal.mem_span_singleton.mp (hcoord j)).choose_spec
      refine ⟨b.equivFun.symm w, ?_⟩
      have hx_sum : x = ∑ j : Fin d, b.repr x j • b j := (b.sum_repr x).symm
      have hy_sum : b.equivFun.symm w = ∑ j : Fin d, w j • b j := b.equivFun_symm_apply w
      rw [hx_sum, hy_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j, mul_smul, Algebra.smul_def]
    · rintro ⟨y, rfl⟩
      ext j
      change Ideal.Quotient.mk pI (b.repr (algebraMap 𝒪 S ϖ * y) j) = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨b.repr y j, rfl⟩
  let mkO : S →ₗ[𝒪] (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) :=
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {algebraMap 𝒪 S ϖ})).toLinearMap
  have hKerMk : LinearMap.ker mkO = (Ideal.span {algebraMap 𝒪 S ϖ}).restrictScalars 𝒪 := by
    ext x; exact Ideal.Quotient.eq_zero_iff_mem
  let eQ : (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) ≃ₗ[𝒪] (Fin d → (𝒪 ⧸ pI)) :=
    (LinearMap.quotKerEquivOfSurjective mkO Ideal.Quotient.mk_surjective).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hKerMk.trans hKer.symm)).trans
        (LinearMap.quotKerEquivOfSurjective toPi hSurj))
  have hLenP : Module.length 𝒪 (𝒪 ⧸ pI) = 1 := by
    rw [← (Submodule.quotEquivOfEq _ _ hp_max).length_eq]
    exact DvrFittingTransfer.dvr_length_quot_maximalIdeal 𝒪
  rw [eQ.length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hLenP, nsmul_eq_mul, mul_one]

/-- **DVR Extension Ramification--Residue Fundamental Identity ($e \cdot f = [S : \mathcal{O}]$)**:
for any DVR `𝒪` with uniformizer `ϖ` and any finite free integral-domain DVR extension `S / 𝒪`:
1. `algebraMap 𝒪 S ϖ ≠ 0`;
2. There exist positive integers `e ≥ 1` (ramification index) and `f ≥ 1` (residue degree) such
   that `Ideal.span {algebraMap 𝒪 S ϖ} = IsLocalRing.maximalIdeal S ^ e`,
   `Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) = (f : ℕ∞)`, and
   `e * f = Module.finrank 𝒪 S`. -/
theorem dvr_extension_ramification_residue_identity {𝒪 S : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra 𝒪 S] [Module.Finite 𝒪 S] [Module.Free 𝒪 S]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    algebraMap 𝒪 S ϖ ≠ 0 ∧
      ∃ e f : ℕ, 1 ≤ e ∧ 1 ≤ f ∧
        Ideal.span {algebraMap 𝒪 S ϖ} = IsLocalRing.maximalIdeal S ^ e ∧
        Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) = (f : ℕ∞) ∧
        e * f = Module.finrank 𝒪 S := by
  have hϖS_ne : algebraMap 𝒪 S ϖ ≠ 0 := by
    intro h0
    have hsm : ϖ • (1 : S) = 0 := by rw [Algebra.smul_def, mul_one]; exact h0
    exact smul_ne_zero hϖ.ne_zero (one_ne_zero : (1 : S) ≠ 0) hsm
  obtain ⟨ϖS, hϖS⟩ := exists_irreducible S
  have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {ϖS} :=
    (irreducible_iff_uniformizer ϖS).mp hϖS
  have hspan_ne : Ideal.span {algebraMap 𝒪 S ϖ} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hϖS_ne
  obtain ⟨e, he_span⟩ := ideal_eq_span_pow_irreducible hspan_ne hϖS
  have he_max : Ideal.span {algebraMap 𝒪 S ϖ} = IsLocalRing.maximalIdeal S ^ e := by
    rw [he_span, hmaxS, Ideal.span_singleton_pow]
  have hlen_tot :
      (e : ℕ∞) * Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) = (Module.finrank 𝒪 S : ℕ∞) := by
    rw [← DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow 𝒪 S e,
      ← ((Submodule.quotEquivOfEq _ _ he_max).restrictScalars 𝒪).length_eq,
      dvr_length_quot_uniformizer_eq_finrank hϖ]
  have hfin_pos : 0 < Module.finrank 𝒪 S := Module.finrank_pos
  have he_pos : 1 ≤ e := by
    by_contra he0
    have h0 : e = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hlen_tot
    have h0' : ((0 : ℕ) : ℕ∞) = (Module.finrank 𝒪 S : ℕ∞) := by simpa using hlen_tot
    rw [ENat.natCast_inj] at h0'
    omega
  have hres_pos : 1 ≤ Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) := by
    calc (1 : ℕ∞) = Module.length S (S ⧸ IsLocalRing.maximalIdeal S) :=
          (DvrFittingTransfer.dvr_length_quot_maximalIdeal S).symm
      _ ≤ Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) :=
          DvrFittingTransfer.module_length_le_of_algebra 𝒪 S _
  have hres_lt : Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) < ⊤ := by
    by_contra htop
    have hEqTop : Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) = ⊤ :=
      top_le_iff.mp (le_of_not_gt htop)
    rw [hEqTop, ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))] at hlen_tot
    exact ENat.top_ne_natCast (Module.finrank 𝒪 S) hlen_tot
  set f := (Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S)).toNat
  have hf_eq : Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) = (f : ℕ∞) :=
    (ENat.natCast_toNat (ne_of_lt hres_lt)).symm
  have hf_pos : 1 ≤ f := by
    rw [hf_eq] at hres_pos
    exact ENat.natCast_le_natCast.mp hres_pos
  have hef : e * f = Module.finrank 𝒪 S := by
    rw [hf_eq, ← Nat.cast_mul, ENat.natCast_inj] at hlen_tot
    exact hlen_tot
  exact ⟨hϖS_ne, e, f, he_pos, hf_pos, he_max, hf_eq, hef⟩

/-- **Tower Multiplicativity of DVR Residue-Field Lengths**: for a tower of DVRs `R → 𝒪 → S` with
`S / 𝒪` finite free, the `R`-length of `S ⧸ maximalIdeal S` equals
`length_𝒪(S / 𝔪_S) * length_R(𝒪 / 𝔪_𝒪)`. -/
theorem dvr_residue_length_tower {R 𝒪 S : Type*} [CommRing R] [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R 𝒪] [Algebra 𝒪 S] [Algebra R S] [IsScalarTower R 𝒪 S]
    [Module.Finite 𝒪 S] [Module.Free 𝒪 S] :
    Module.length R (S ⧸ IsLocalRing.maximalIdeal S) =
      Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) *
        Module.length R (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨_, e, f, he1, _, he_max, _, _⟩ :=
    dvr_extension_ramification_residue_identity (S := S) hϖ
  set 𝔪O := IsLocalRing.maximalIdeal 𝒪
  set 𝔪S := IsLocalRing.maximalIdeal S
  have hle_max : Ideal.map (algebraMap 𝒪 S) 𝔪O ≤ 𝔪S := by
    dsimp only [𝔪O, 𝔪S]
    rw [(irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span, Set.image_singleton, he_max]
    exact Ideal.pow_le_self (by omega)
  let _ : Field (𝒪 ⧸ 𝔪O) := Ideal.Quotient.field 𝔪O
  let fBar : (𝒪 ⧸ 𝔪O) →+* (S ⧸ 𝔪S) :=
    Ideal.Quotient.lift 𝔪O ((Ideal.Quotient.mk 𝔪S).comp (algebraMap 𝒪 S)) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hle_max (Ideal.mem_map_of_mem (algebraMap 𝒪 S) ha)
  let _ : Algebra (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S) := RingHom.toAlgebra fBar
  have _ : IsScalarTower 𝒪 (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hFin_k : Module.Finite (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S) := by
    have _ : Module.Finite 𝒪 (S ⧸ 𝔪S) := Module.Finite.of_surjective
      ((Ideal.Quotient.mkₐ 𝒪 𝔪S).toLinearMap) Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite 𝒪 (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S)
  have _ : FiniteDimensional (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S) := hFin_k
  set d := Module.finrank (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S)
  let eK : (S ⧸ 𝔪S) ≃ₗ[𝒪 ⧸ 𝔪O] (Fin d → (𝒪 ⧸ 𝔪O)) := (Module.finBasis (𝒪 ⧸ 𝔪O) (S ⧸ 𝔪S)).equivFun
  let eO : (S ⧸ 𝔪S) ≃ₗ[𝒪] (Fin d → (𝒪 ⧸ 𝔪O)) := eK.restrictScalars 𝒪
  let eR : (S ⧸ 𝔪S) ≃ₗ[R] (Fin d → (𝒪 ⧸ 𝔪O)) := eO.restrictScalars R
  have hd_eq : Module.length 𝒪 (S ⧸ 𝔪S) = (d : ℕ∞) := by
    rw [eO.length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, DvrFittingTransfer.dvr_length_quot_maximalIdeal 𝒪, nsmul_eq_mul, mul_one]
  rw [hd_eq, eR.length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end DvrExtensionRamificationResidue

/-! ### 2. Univariate Gauss Localization `𝒪[X]_{(ϖ)}` and Primitive Determinant Unit Lemma -/

section GaussLocalizationAndLeftMulDet

/-- The prime ideal $\varpi \mathcal{O}[X] \subset \mathcal{O}[X]$ defining the univariate
Gauss-valuation localization $R = \mathcal{O}[X]_{(\varpi)}$. -/
@[expose]
def gaussPrimeIdeal (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] :
    Ideal 𝒪[X] :=
  RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪)))

/-- Membership in `gaussPrimeIdeal 𝒪` holds iff every coefficient lies in `maximalIdeal 𝒪`. -/
theorem mem_gaussPrimeIdeal_iff {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (f : 𝒪[X]) :
    f ∈ gaussPrimeIdeal 𝒪 ↔ ∀ d : ℕ, f.coeff d ∈ IsLocalRing.maximalIdeal 𝒪 := by
  change Polynomial.mapRingHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪)) f = 0 ↔ _
  constructor
  · intro hf d
    have hd := congrArg (fun p ↦ p.coeff d) hf
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hd
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hd
  · intro h
    rw [Polynomial.coe_mapRingHom]
    ext d
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (h d)

/-- `gaussPrimeIdeal 𝒪` is a prime ideal of `𝒪[X]` (since `(𝒪 ⧸ maximalIdeal 𝒪)[X]` is a domain)
and coincides with `Ideal.map Polynomial.C (maximalIdeal 𝒪)`. -/
theorem isPrime_gaussPrimeIdeal (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] :
    (gaussPrimeIdeal 𝒪).IsPrime ∧
      gaussPrimeIdeal 𝒪 = Ideal.map Polynomial.C (IsLocalRing.maximalIdeal 𝒪) := by
  let _ : Field (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := Ideal.Quotient.field _
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} := (irreducible_iff_uniformizer ϖ).mp hϖ
  apply le_antisymm
  · intro f hf
    rw [mem_gaussPrimeIdeal_iff] at hf
    have hdiv : ∀ d : ℕ, ϖ ∣ f.coeff d := fun d ↦ Ideal.mem_span_singleton.mp (hmax ▸ hf d)
    let g : 𝒪[X] := ∑ d ∈ f.support, Polynomial.monomial d (hdiv d).choose
    have hfg : f = Polynomial.C ϖ * g := by
      ext d
      rw [Polynomial.coeff_C_mul, coeff_sum_monomial_of_support]
      split_ifs with hd
      · exact (hdiv d).choose_spec
      · rw [mul_zero, Polynomial.notMem_support_iff.mp hd]
    rw [hfg, hmax, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton.mpr ⟨g, rfl⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_gaussPrimeIdeal_iff]
    intro d
    rw [Polynomial.coeff_C]
    split_ifs
    · exact ha
    · exact Submodule.zero_mem _

/-- Global `IsPrime` instance for `gaussPrimeIdeal 𝒪` enabling `Localization.AtPrime`. -/
instance instIsPrimeGaussPrimeIdeal (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] :
    (gaussPrimeIdeal 𝒪).IsPrime :=
  (isPrime_gaussPrimeIdeal 𝒪).1

/-- The univariate Gauss-valuation localization ring $R := \mathcal{O}[X]_{(\varpi)}$. -/
abbrev GaussLocalRing (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] : Type _ :=
  Localization.AtPrime (gaussPrimeIdeal 𝒪)

/-- Any primitive polynomial `Q : 𝒪[X]` (`∃ d, IsUnit (Q.coeff d)`) lies outside `gaussPrimeIdeal 𝒪`
and maps to a unit in `GaussLocalRing 𝒪`. -/
theorem isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {Q : 𝒪[X]} {d : ℕ} (hQ : IsUnit (Q.coeff d)) :
    Q ∉ gaussPrimeIdeal 𝒪 ∧ IsUnit (algebraMap 𝒪[X] (GaussLocalRing 𝒪) Q) := by
  have hnot : Q ∉ gaussPrimeIdeal 𝒪 := by
    intro hmem
    have hd := (mem_gaussPrimeIdeal_iff Q).mp hmem d
    exact (Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal 𝒪) inferInstance)
      (Ideal.eq_top_of_isUnit_mem _ hd hQ)
  exact ⟨hnot,
    IsLocalization.map_units (GaussLocalRing 𝒪) (⟨Q, hnot⟩ : (gaussPrimeIdeal 𝒪).primeCompl)⟩

/-- **Gauss Divisibility Reflection**: if `Q : 𝒪[X]` has a unit coefficient and
`C (ϖ ^ k) ∣ C a * Q` in `GaussLocalRing 𝒪`, then `ϖ ^ k ∣ a` in `𝒪`. -/
theorem gauss_dvd_reflection {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (k : ℕ) {a : 𝒪} {Q : 𝒪[X]}
    {d : ℕ} (hQ : IsUnit (Q.coeff d))
    (hdvd : algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C (ϖ ^ k)) ∣
      algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C a * Q)) :
    ϖ ^ k ∣ a := by
  obtain ⟨z, hz⟩ := hdvd
  obtain ⟨⟨num, den⟩, hEq⟩ := IsLocalization.surj (gaussPrimeIdeal 𝒪).primeCompl z
  have hEq' :
      algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C a * Q * (den : 𝒪[X])) =
        algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C (ϖ ^ k) * num) := by
    rw [map_mul (algebraMap 𝒪[X] (GaussLocalRing 𝒪)) (Polynomial.C a * Q) (den : 𝒪[X]),
      hz, mul_assoc, hEq, ← map_mul]
  have hinj : Function.Injective (algebraMap 𝒪[X] (GaussLocalRing 𝒪)) :=
    IsLocalization.injective (GaussLocalRing 𝒪)
      (Ideal.primeCompl_le_nonZeroDivisors (gaussPrimeIdeal 𝒪))
  have hpoly : Polynomial.C a * (Q * (den : 𝒪[X])) = Polynomial.C (ϖ ^ k) * num := by
    apply hinj
    simpa [mul_assoc] using hEq'
  have hQnot : Q ∉ gaussPrimeIdeal 𝒪 := (isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff hQ).1
  have hProdNot : Q * (den : 𝒪[X]) ∉ gaussPrimeIdeal 𝒪 := fun hmem ↦ by
    rcases (isPrime_gaussPrimeIdeal 𝒪).1.mem_or_mem hmem with h1 | h2
    · exact hQnot h1
    · exact den.2 h2
  have hExUnit : ∃ n : ℕ, IsUnit ((Q * (den : 𝒪[X])).coeff n) := by
    by_contra hno
    push Not at hno
    apply hProdNot
    rw [mem_gaussPrimeIdeal_iff]
    intro n
    exact by_contra fun hnot ↦ hno n (IsLocalRing.notMem_maximalIdeal.mp hnot)
  obtain ⟨n, ⟨u, hu⟩⟩ := hExUnit
  have hn := congrArg (fun p : 𝒪[X] ↦ p.coeff n) hpoly
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← hu] at hn
  refine ⟨num.coeff n * (↑u⁻¹ : 𝒪), ?_⟩
  calc a = (a * (u : 𝒪)) * (↑u⁻¹ : 𝒪) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (ϖ ^ k * num.coeff n) * (↑u⁻¹ : 𝒪) := by rw [hn]
    _ = ϖ ^ k * (num.coeff n * (↑u⁻¹ : 𝒪)) := by ring

/-- Polynomial left-multiplication ring homomorphism `S[X] →+* Matrix (Fin d) (Fin d) 𝒪[X]`
relative to an `𝒪`-basis `b : Module.Basis (Fin d) 𝒪 S`. -/
@[expose]
def polyLeftMulMatrix {𝒪 S : Type*} [CommRing 𝒪] [CommRing S] [Algebra 𝒪 S]
    {d : ℕ} (b : Module.Basis (Fin d) 𝒪 S) : S[X] →+* Matrix (Fin d) (Fin d) 𝒪[X] where
  toFun P := Matrix.of fun α β ↦
    ∑ n ∈ P.support, Polynomial.monomial n (((Algebra.leftMulMatrix b) (P.coeff n)) α β)
  map_zero' := by ext α β k; simp [Matrix.of_apply]
  map_one' := by
    ext α β k
    rw [Matrix.of_apply, coeff_sum_monomial_of_support]
    split_ifs with hk
    · have hk0 : k = 0 := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hk
        by_contra hne; simp [hne] at hk
      subst hk0
      have hc0 : (1 : S[X]).coeff 0 = 1 := by simp
      rw [hc0, map_one]
      by_cases hab : α = β
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    · have hc : (1 : S[X]).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        have h10 : (1 : S) = 0 := by simpa using hc
        have _ : Subsingleton S := subsingleton_of_zero_eq_one h10.symm
        have _ : Subsingleton 𝒪 := by
          refine subsingleton_of_zero_eq_one ?_
          have hb0 : b α = 0 := Subsingleton.elim _ _
          have h0 : b.repr (b α) α = 0 := by rw [hb0, map_zero, Finsupp.zero_apply]
          rw [b.repr_self α, Finsupp.single_eq_same] at h0
          exact h0.symm
        exact Subsingleton.elim _ _
      · by_cases hab : α = β
        · subst hab; simp [Matrix.one_apply_eq, Polynomial.coeff_one, hk0]
        · simp [Matrix.one_apply_ne hab]
  map_add' P₁ P₂ := by
    ext α β k
    rw [Matrix.of_apply, Matrix.add_apply, Polynomial.coeff_add, Matrix.of_apply, Matrix.of_apply,
      coeff_sum_monomial_of_support, coeff_sum_monomial_of_support, coeff_sum_monomial_of_support]
    have hq : ∀ Q : S[X],
        (if k ∈ Q.support then ((Algebra.leftMulMatrix b) (Q.coeff k)) α β else 0) =
          ((Algebra.leftMulMatrix b) (Q.coeff k)) α β := fun Q ↦ by
      split_ifs with hk
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hk, map_zero, Matrix.zero_apply]
    rw [hq (P₁ + P₂), hq P₁, hq P₂, Polynomial.coeff_add, map_add, Matrix.add_apply]
  map_mul' P₁ P₂ := by
    ext α β k
    have hq : ∀ (Q : S[X]) (i j : Fin d) (m : ℕ),
        (∑ n ∈ Q.support,
            Polynomial.monomial n (((Algebra.leftMulMatrix b) (Q.coeff n)) i j)).coeff m =
          ((Algebra.leftMulMatrix b) (Q.coeff m)) i j := fun Q i j m ↦ by
      rw [coeff_sum_monomial_of_support]
      split_ifs with hm
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hm, map_zero, Matrix.zero_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [hq (P₁ * P₂) α β k, Polynomial.coeff_mul, map_sum, Matrix.sum_apply, finset_sum_coeff]
    calc (∑ p ∈ Finset.antidiagonal k,
          ((Algebra.leftMulMatrix b) (P₁.coeff p.1 * P₂.coeff p.2)) α β)
        = ∑ p ∈ Finset.antidiagonal k, ∑ γ : Fin d,
            ((Algebra.leftMulMatrix b) (P₁.coeff p.1)) α γ *
              ((Algebra.leftMulMatrix b) (P₂.coeff p.2)) γ β := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul, Matrix.mul_apply]
      _ = ∑ γ : Fin d, ∑ p ∈ Finset.antidiagonal k,
            ((Algebra.leftMulMatrix b) (P₁.coeff p.1)) α γ *
              ((Algebra.leftMulMatrix b) (P₂.coeff p.2)) γ β := Finset.sum_comm
      _ = ∑ γ : Fin d,
            ((∑ n ∈ P₁.support,
                Polynomial.monomial n (((Algebra.leftMulMatrix b) (P₁.coeff n)) α γ)) *
              (∑ n ∈ P₂.support,
                Polynomial.monomial n (((Algebra.leftMulMatrix b) (P₂.coeff n)) γ β))).coeff k := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hq P₁ α γ p.1, hq P₂ γ β p.2]

/-- Entrywise coefficient readout of `polyLeftMulMatrix b P`. -/
@[simp]
theorem coeff_polyLeftMulMatrix {𝒪 S : Type*} [CommRing 𝒪] [CommRing S] [Algebra 𝒪 S]
    {d : ℕ} (b : Module.Basis (Fin d) 𝒪 S) (P : S[X]) (α β : Fin d) (k : ℕ) :
    ((polyLeftMulMatrix b P) α β).coeff k = ((Algebra.leftMulMatrix b) (P.coeff k)) α β := by
  change (∑ n ∈ P.support,
      Polynomial.monomial n (((Algebra.leftMulMatrix b) (P.coeff n)) α β)).coeff k = _
  rw [coeff_sum_monomial_of_support]
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero, Matrix.zero_apply]

/-- Injectivity, constant-polynomial evaluation, and scalar-polynomial compatibility of
`polyLeftMulMatrix b`. -/
theorem polyLeftMulMatrix_laws {𝒪 S : Type*} [CommRing 𝒪] [CommRing S] [Algebra 𝒪 S]
    {d : ℕ} (b : Module.Basis (Fin d) 𝒪 S) :
    Function.Injective (polyLeftMulMatrix b) ∧
      (∀ s : S, polyLeftMulMatrix b (Polynomial.C s) =
        (Polynomial.C : 𝒪 →+* 𝒪[X]).mapMatrix ((Algebra.leftMulMatrix b) s)) ∧
      (∀ f : 𝒪[X], polyLeftMulMatrix b (f.map (algebraMap 𝒪 S)) =
        algebraMap 𝒪[X] (Matrix (Fin d) (Fin d) 𝒪[X]) f) := by
  refine ⟨fun P₁ P₂ heq ↦ ?_, fun s ↦ ?_, fun f ↦ ?_⟩
  · ext k
    apply Algebra.leftMulMatrix_injective b
    ext α β
    have h := congrArg (fun M ↦ (M α β).coeff k) heq
    rwa [coeff_polyLeftMulMatrix, coeff_polyLeftMulMatrix] at h
  · ext α β k
    rw [coeff_polyLeftMulMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_C, hk]
  · ext α β k
    rw [coeff_polyLeftMulMatrix, Polynomial.coeff_map, AlgHom.commutes]
    by_cases hab : α = β
    · subst hab; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hab]

/-- **Primitive Left-Multiplication Determinant Unit Theorem (Gauss Lemma for DVR Extensions)**:
for any finite free integral-domain DVR extension `S / 𝒪` with basis `b` and any primitive
polynomial `Q : S[X]` (`IsUnit (Q.coeff i₀)`), the norm polynomial
`(polyLeftMulMatrix b Q).det ∈ 𝒪[X]` has a unit coefficient in `𝒪`, hence is a unit in the
univariate Gauss localization `GaussLocalRing 𝒪`. -/
theorem exists_isUnit_coeff_det_polyLeftMulMatrix {𝒪 S : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra 𝒪 S] {d : ℕ} (b : Module.Basis (Fin d) 𝒪 S) {Q : S[X]} {i₀ : ℕ}
    (hQ : IsUnit (Q.coeff i₀)) :
    (∃ n : ℕ, IsUnit (((polyLeftMulMatrix b Q).det).coeff n)) ∧
      IsUnit (algebraMap 𝒪[X] (GaussLocalRing 𝒪) (polyLeftMulMatrix b Q).det) := by
  classical
  have hEx : ∃ n : ℕ, IsUnit (((polyLeftMulMatrix b Q).det).coeff n) := by
    by_contra hno_unit
    push Not at hno_unit
    set 𝔪O := IsLocalRing.maximalIdeal 𝒪
    set 𝔪S := IsLocalRing.maximalIdeal S
    have hmem_𝔪O : ∀ n : ℕ, (((polyLeftMulMatrix b Q).det).coeff n) ∈ 𝔪O := fun n ↦
      by_contra fun hnot ↦ hno_unit n (IsLocalRing.notMem_maximalIdeal.mp hnot)
    let _ : Field (𝒪 ⧸ 𝔪O) := Ideal.Quotient.field 𝔪O
    let πO : 𝒪 →+* (𝒪 ⧸ 𝔪O) := Ideal.Quotient.mk 𝔪O
    let πOX : 𝒪[X] →+* (𝒪 ⧸ 𝔪O)[X] := Polynomial.mapRingHom πO
    let Mk : Matrix (Fin d) (Fin d) (𝒪 ⧸ 𝔪O)[X] := πOX.mapMatrix (polyLeftMulMatrix b Q)
    have hdet0 : Mk.det = 0 := by
      dsimp only [Mk]
      rw [← RingHom.map_det πOX]
      ext n
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem_𝔪O n)
    obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mk)).mpr hdet0
    let w : Fin d → 𝒪[X] := fun α ↦
      ∑ n ∈ (v α).support, Polynomial.monomial n (Quotient.out ((v α).coeff n))
    have hw_map : ∀ α : Fin d, πOX (w α) = v α := fun α ↦ by
      ext n
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, coeff_sum_monomial_of_support]
      split_ifs with hn
      · exact Ideal.Quotient.mk_out ((v α).coeff n)
      · rw [map_zero, Polynomial.notMem_support_iff.mp hn]
    obtain ⟨α₀, d₀, hvd₀⟩ : ∃ (α₀ : Fin d) (d₀ : ℕ), (v α₀).coeff d₀ ≠ 0 := by
      by_contra hall0; push Not at hall0; apply hv0; ext α n; exact hall0 α n
    have hwd₀_not : (w α₀).coeff d₀ ∉ 𝔪O := fun hmem ↦ hvd₀ <| by
      rw [← hw_map α₀, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    let W : S[X] := ∑ β : Fin d, (w β).map (algebraMap 𝒪 S) * Polynomial.C (b β)
    have hW_d : ∀ m : ℕ, W.coeff m = ∑ β : Fin d, ((w β).coeff m) • b β := fun m ↦ by
      simp only [W, finset_sum_coeff]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
    have hW_coeff : ∀ (n : ℕ) (α : Fin d), b.repr (W.coeff n) α = (w α).coeff n := fun n α ↦ by
      change b.coord α (W.coeff n) = (w α).coeff n
      rw [hW_d n, map_sum, Finset.sum_eq_single α]
      · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
          Finsupp.single_eq_same, mul_one]
      · intro β _ hβα
        rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
          Finsupp.single_eq_of_ne hβα.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ α) hnot
    have hQW_repr : ∀ (n : ℕ) (α : Fin d),
        b.repr ((Q * W).coeff n) α = (((polyLeftMulMatrix b Q).mulVec w) α).coeff n := fun n α ↦ by
      rw [Polynomial.coeff_mul]
      have hexp : (∑ p ∈ Finset.antidiagonal n, Q.coeff p.1 * W.coeff p.2) =
          ∑ p ∈ Finset.antidiagonal n, ∑ β : Fin d, (w β).coeff p.2 • (Q.coeff p.1 * b β) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hW_d p.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ mul_smul_comm _ _ _
      rw [hexp]
      change b.coord α _ = _
      rw [map_sum]
      have hterm : ∀ p : ℕ × ℕ,
          b.coord α (∑ β : Fin d, (w β).coeff p.2 • (Q.coeff p.1 * b β)) =
            ∑ β : Fin d, ((polyLeftMulMatrix b Q) α β).coeff p.1 * (w β).coeff p.2 := fun p ↦ by
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smul, smul_eq_mul, coeff_polyLeftMulMatrix, mul_comm]
        congr 1
        rw [← Algebra.toMatrix_lmul_eq, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
          Module.Basis.coord_apply]
      simp only [hterm, Matrix.mulVec, dotProduct]
      rw [finset_sum_coeff, Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ (Polynomial.coeff_mul _ _ _).symm
    have hQW_𝔪O : ∀ (n : ℕ) (α : Fin d), b.repr ((Q * W).coeff n) α ∈ 𝔪O := fun n α ↦ by
      rw [hQW_repr, ← Ideal.Quotient.eq_zero_iff_mem]
      have hmap_mv : πO ((((polyLeftMulMatrix b Q).mulVec w) α).coeff n) =
          ((Mk.mulVec v) α).coeff n := by
        have heq_poly : πOX (((polyLeftMulMatrix b Q).mulVec w) α) = (Mk.mulVec v) α := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hw_map β]; rfl
        have hn_eq := congrArg (fun p ↦ p.coeff n) heq_poly
        rwa [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hn_eq
      rw [hmap_mv, hMv, Pi.zero_apply, Polynomial.coeff_zero]
    obtain ⟨ϖO, hϖO⟩ := exists_irreducible 𝒪
    have hmaxO : 𝔪O = Ideal.span {ϖO} := (irreducible_iff_uniformizer ϖO).mp hϖO
    obtain ⟨ϖS, hϖS⟩ := exists_irreducible S
    have hmaxS : 𝔪S = Ideal.span {ϖS} := (irreducible_iff_uniformizer ϖS).mp hϖS
    have hϖOS_ne : algebraMap 𝒪 S ϖO ≠ 0 := by
      intro h0
      have hrepr1 : b.repr (1 : S) ≠ 0 := fun hr0 ↦
        one_ne_zero (b.repr.injective (hr0.trans (map_zero b.repr).symm))
      obtain ⟨α₁, hα₁⟩ : ∃ α₁ : Fin d, b.repr 1 α₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact hrepr1 (Finsupp.ext hall)
      have hsmul0 : ϖO • (1 : S) = 0 := by rw [Algebra.smul_def, mul_one]; exact h0
      have hmul0 : ϖO * b.repr 1 α₁ = 0 := by
        simpa using congrArg (fun f ↦ f α₁) (congrArg b.repr hsmul0)
      exact (mul_ne_zero hϖO.ne_zero hα₁) hmul0
    obtain ⟨e', he'⟩ := ideal_eq_span_pow_irreducible
      (mt Ideal.span_singleton_eq_bot.mp hϖOS_ne) hϖS
    have hQW_pow : ∀ n : ℕ, (Q * W).coeff n ∈ Ideal.span {ϖS ^ e'} := fun n ↦ by
      rw [← he', ← b.sum_repr ((Q * W).coeff n)]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmaxO ▸ hQW_𝔪O n α)
      rw [hc, Algebra.smul_def, map_mul, mul_assoc]
      exact Ideal.mem_span_singleton.mpr ⟨algebraMap 𝒪 S c * b α, rfl⟩
    have hW_not_pow : W.coeff d₀ ∉ Ideal.span {ϖS ^ e'} := by
      rw [← he', Ideal.mem_span_singleton]
      rintro ⟨y, hy⟩
      apply hwd₀_not
      rw [← hW_coeff d₀ α₀, hy, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        hmaxO, Ideal.mem_span_singleton]
      exact ⟨b.repr y α₀, rfl⟩
    let _ : Field (S ⧸ 𝔪S) := Ideal.Quotient.field 𝔪S
    let πS : S →+* (S ⧸ 𝔪S) := Ideal.Quotient.mk 𝔪S
    have hall_pow : ∀ t : ℕ, t ≤ e' → ∀ n : ℕ, W.coeff n ∈ Ideal.span {ϖS ^ t} := by
      intro t
      induction t with
      | zero => intro _ n; rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
      | succ t ih =>
        intro ht1 n
        have iht := ih (Nat.le_of_succ_le ht1)
        let u : ℕ → S := fun m ↦
          if m ∈ W.support then (Ideal.mem_span_singleton.mp (iht m)).choose else 0
        have hu : ∀ m : ℕ, W.coeff m = ϖS ^ t * u m := fun m ↦ by
          by_cases hm : m ∈ W.support
          · rw [show u m = (Ideal.mem_span_singleton.mp (iht m)).choose by
              exact ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot]
            exact (Ideal.mem_span_singleton.mp (iht m)).choose_spec
          · rw [show u m = 0 by exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm,
              mul_zero, Polynomial.notMem_support_iff.mp hm]
        let W₀ : S[X] := ∑ m ∈ W.support, Polynomial.monomial m (u m)
        have hW₀_coeff : ∀ m : ℕ, W₀.coeff m = u m := fun m ↦ by
          dsimp only [W₀]
          rw [coeff_sum_monomial_of_support]
          by_cases hm : m ∈ W.support
          · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot
          · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm]
            exact (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm).symm
        have hW_fac : W = Polynomial.C (ϖS ^ t) * W₀ := by
          ext m; rw [Polynomial.coeff_C_mul, hW₀_coeff, hu]
        have hQW₀_mem : ∀ m : ℕ, (Q * W₀).coeff m ∈ 𝔪S := fun m ↦ by
          have hmul_eq : ϖS ^ t * (Q * W₀).coeff m = (Q * W).coeff m := by
            rw [hW_fac, ← mul_left_comm, Polynomial.coeff_C_mul]
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hQW_pow m)
          let krem : ℕ := e' - t - 1
          have hexp_eq : e' = t + (1 + krem) := by omega
          have hcancel : (Q * W₀).coeff m = ϖS * (ϖS ^ krem * z) := by
            apply mul_left_cancel₀ (pow_ne_zero t hϖS.ne_zero)
            rw [hmul_eq, hz, hexp_eq, pow_add, pow_add, pow_one]; ring
          rw [hmaxS, Ideal.mem_span_singleton]
          exact ⟨ϖS ^ krem * z, hcancel⟩
        have hprod_bar : Q.map πS * W₀.map πS = 0 := by
          rw [← Polynomial.map_mul]; ext m
          rw [Polynomial.coeff_map, Polynomial.coeff_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hQW₀_mem m)
        have hQ_bar_ne : Q.map πS ≠ 0 := fun h0 ↦ by
          have hc0 : πS (Q.coeff i₀) = 0 := by simpa using congrArg (fun p ↦ p.coeff i₀) h0
          exact (Ideal.IsPrime.ne_top inferInstance)
            (Ideal.eq_top_of_isUnit_mem 𝔪S ((Ideal.Quotient.eq_zero_iff_mem).mp hc0) hQ)
        have hW₀_bar0 : W₀.map πS = 0 := (mul_eq_zero.mp hprod_bar).resolve_left hQ_bar_ne
        have hu_mem : u n ∈ 𝔪S := by
          rw [← hW₀_coeff n, ← Ideal.Quotient.eq_zero_iff_mem]
          simpa using congrArg (fun p ↦ p.coeff n) hW₀_bar0
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hmaxS ▸ hu_mem)
        exact Ideal.mem_span_singleton.mpr ⟨z, by rw [hu n, hz, pow_succ]; ring⟩
    exact hW_not_pow (hall_pow e' le_rfl d₀)
  obtain ⟨n, hn⟩ := hEx
  exact ⟨⟨n, hn⟩, (isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff hn).2⟩

end GaussLocalizationAndLeftMulDet

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformBase
