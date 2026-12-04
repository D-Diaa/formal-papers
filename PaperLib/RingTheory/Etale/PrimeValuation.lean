/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.RingTheory.Etale.Discriminant
import PaperLib.RingTheory.IntegralClosure.SquareDescent
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Unramified Prime Valuation Non-Power and Non-Square Criteria

This module assembles the Dedekind discriminant ramification theory of
`PaperLib.RingTheory.Etale.Discriminant` and the integrally closed power-descent and
radical principal ideal criteria of `PaperLib.RingTheory.IntegralClosure.SquareDescent` to
establish characteristic-free unramified prime non-power theorems over Dedekind domains and $p$-adic
valuation non-square theorems over $\mathbb{Q}$:

1. **Unramified Prime Element Non-Power Criterion over Dedekind Domains**:
   In any scalar tower $D \to K \to L$ where $D$ is a Dedekind domain with fraction field $K$ and
   $L / K$ is a field extension, if $f \in D[X]$ satisfies $0 < \deg f$ and $\pi \in D$ is a prime
   element dividing neither $\ell(f)$ nor $\mathrm{discr}(f)$, localizing $D$ at $\mathfrak{p} =
   (\pi)$ inside $K$ produces a local Dedekind subalgebra $A = D_{\mathfrak{p}} \subseteq K$ over
   which $\ell(f)$ and $\mathrm{discr}(f)$ become units while $(\pi) A[S]$ remains proper and
   radical. Consequently, for every integer $n \ge 2$, every $k \in \mathbb{N}$, and every $m \in D$
   with $\pi \nmid m$, the image of $\pi^{n k + 1} m$ is not an $n$-th power in $K[S]$ for finite
   root sets $S \subseteq L$, nor in any intermediate field $E \le K(S)$ for arbitrary root sets
   $S \subseteq L$.
2. **Unramified Prime Valuation Non-Square Theorem over $\mathbb{Q}$ and Sharpness Witnesses**:
   Every integer $c \in \mathbb{Z}$ with odd $p$-adic valuation $v_p(c)$ factors as $c = p^{2 k + 1}
   m$ with $p \nmid m$, so at any prime $p$ dividing neither $\ell(f)$ nor $\mathrm{discr}(f)$ for
   $f \in \mathbb{Z}[X]$ ($0 < \deg f$), $c$ is not a square in $\mathbb{Q}[S]$ (for finite $S$) or
   in any intermediate field $E \le \mathbb{Q}(S)$ (for arbitrary $S$). For $f(X) = X^2 + 1$ with
   $\mathrm{discr}(f) = -4$, the unramified prime $3$ is neither a square nor a cube in
   $\mathbb{Q}(i) \subseteq \mathbb{C}$; conversely, for $g(X) = X^2 - 2$ with $\mathrm{discr}(g) =
   8$, the ramified prime $2$ divides $\mathrm{discr}(g)$ and becomes a square in the field
   extension $\mathbb{Q}[X] / (X^2 - 2)$.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_adjoin_of_finite_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_adjoin_finset_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_isSquare_prime_mul_adjoin_finset_of_not_dvd_discr_of_isDedekindDomain`,
  `PaperLib.Polynomial.not_isSquare_prime_pow_odd_mul_adjoin_finset_of_not_dvd_discr`:
  non-$n$-th-power and non-square criteria in finite root subalgebras $K[S]$ over a Dedekind
  domain $D$.
- `PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_intermediateFieldAdjoin_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_isSquare_prime_pow_odd_mul_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_isSquare_prime_pow_odd_mul_intermediateFieldAdjoin_of_not_dvd_discr`:
  non-$n$-th-power and non-square criteria in intermediate fields $E \le K(S)$ for arbitrary root
  sets $S \subseteq L$ over a Dedekind domain $D$.
- `PaperLib.Int.exists_eq_pow_odd_mul_of_odd_padicValInt`: odd $p$-adic valuation factorization
  $c = p^{2 k + 1} m$ with $p \nmid m$.
- `PaperLib.Polynomial.not_isSquare_prime_mul_adjoin_finset_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_isSquare_intCast_adjoin_finset_of_odd_padicValInt_of_not_dvd_discr`,
  `PaperLib.Polynomial.not_isSquare_intCast_intermediateFieldAdjoin_finset_of_odd_padicValInt`,
  `PaperLib.Polynomial.not_isSquare_intCast_of_odd_padicValInt_of_not_dvd_discr`, and in
  `PaperLib.Polynomial`,
  `not_isSquare_intCast_intermediateFieldAdjoin_of_odd_padicValInt_of_not_dvd_discr`:
  unramified prime valuation non-square criteria over $\mathbb{Q}$.
- `PaperLib.Polynomial.discr_X_sq_add_one`, `PaperLib.Polynomial.not_isSquare_three_gaussianRat`,
  `PaperLib.Polynomial.not_exists_cube_eq_three_gaussianRat`,
  `PaperLib.Polynomial.discr_X_sq_sub_two`, `PaperLib.Polynomial.irreducible_X_sq_sub_two_rat`,
  `PaperLib.Polynomial.isSquare_two_adjoinRoot_X_sq_sub_two`,
  `PaperLib.Polynomial.dvd_discr_and_isSquare_two_adjoinRoot_X_sq_sub_two`,
  `PaperLib.Polynomial.exists_field_isSquare_two_of_ramified_X_sq_sub_two`: Gaussian rational
  non-square and non-cube evaluations at $p = 3$ and ramified prime sharpness for $X^2 - 2$ at
  $p = 2$.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 3, 5, 9,
  MR242802.
* [K. Ireland and M. Rosen, *A classical introduction to modern number theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 1, 5, 13, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.
* [J. Neukirch, *Algebraic number theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, §§8–9; Ch. III, §2, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

Dedekind domain, discriminant, unramified prime, p-adic valuation, non-square, localization
-/

public section

open _root_.Polynomial

namespace PaperLib

/-! ### Unramified Prime Element Non-Power Criteria over Dedekind Domains -/

section DedekindPrimeNonPower

namespace Polynomial

variable {D K L : Type*} [CommRing D] [IsDedekindDomain D] [Field K] [Field L]
  [Algebra D K] [Algebra D L] [Algebra K L] [IsScalarTower D K L] [IsFractionRing D K]

/-- Let $D \to K \to L$ be a scalar tower where $D$ is a Dedekind domain with fraction field $K$
and $L / K$ is a field extension. If $f \in D[X]$ has $0 < \deg f$ and $\pi \in D$ is a prime
element dividing neither `f.leadingCoeff` nor `f.discr`, then for any finite set $S \subseteq L$ of
roots of $f$, any $n \ge 2$, any $k \in \mathbb{N}$, and any $m \in D$ with $\pi \nmid m$, the image
of $\pi^{n k + 1} m$ in $K[S]$ (`Algebra.adjoin`) is not an $n$-th power in $K[S]$. -/
theorem not_exists_pow_eq_prime_pow_mul_adjoin_of_finite_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Set L} (hS_fin : S.Finite) (hS : ∀ β ∈ S, aeval β f = 0)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ ∃ z : Algebra.adjoin K S,
      z ^ n = algebraMap D (Algebra.adjoin K S) (π ^ (n * k + 1) * m) := by
  rintro ⟨z, hz⟩
  -- Step 1: Localize `D` at `(π)` inside `K` so `f.leadingCoeff` and `f.discr` become units
  -- and `A[S]` is integrally closed.
  let P : Ideal D := Ideal.span {π}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hπ
  have : P.IsMaximal := this.isMaximal (Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero)
  let A := Localization.subalgebra K P.primeCompl (Ideal.primeCompl_le_nonZeroDivisors P)
  have : FaithfulSMul A L := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact (algebraMap K L).injective.comp Subtype.val_injective
  have : IsDedekindDomain A := IsLocalization.AtPrime.isDedekindDomain D P A
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A P
  have unitOfNotDvd : ∀ {x : D}, ¬ (π ∣ x) → IsUnit (algebraMap D A x) := fun {x} hx ↦
    IsLocalization.map_units A (⟨x, by
      rwa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]⟩ : P.primeCompl)
  have hlc_unit : IsUnit (algebraMap D A f.leadingCoeff) := unitOfNotDvd hlc
  have hdiscr_unit : IsUnit (algebraMap D A f.discr) := unitOfNotDvd hdiscr
  have : IsIntegrallyClosed (Algebra.adjoin A S) :=
    isIntegrallyClosed_adjoin_of_finite_of_forall_aeval_eq_zero hf hlc_unit hdiscr_unit hS_fin hS
  -- Step 2: Clear `π ^ k` in `K[S]` and descend the `n`-th power from `K[S]` into `A[S]`.
  have hπK_ne : algebraMap D K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hπ.ne_zero
  have hπ_unit : IsUnit ((algebraMap D (Algebra.adjoin K S) π) ^ k) := by
    rw [IsScalarTower.algebraMap_apply D K (Algebra.adjoin K S)]
    exact ((IsUnit.mk0 (algebraMap D K π) hπK_ne).map _).pow k
  obtain ⟨u, hu⟩ := hπ_unit
  let z₀ : Algebra.adjoin K S := z * ↑u⁻¹
  have hz₀ : z₀ ^ n = algebraMap A (Algebra.adjoin K S) (algebraMap D A (π * m)) := by
    have hz₀_D : z₀ ^ n = algebraMap D (Algebra.adjoin K S) (π * m) := by
      apply mul_right_cancel₀ (pow_ne_zero n (hu ▸ u.ne_zero))
      calc
        z₀ ^ n * ((algebraMap D (Algebra.adjoin K S) π) ^ k) ^ n
            = (z * (↑u⁻¹ * ↑u)) ^ n := by rw [← hu, ← mul_pow, mul_assoc]
        _ = z ^ n := by rw [u.inv_mul, mul_one]
        _ = algebraMap D (Algebra.adjoin K S) (π ^ (n * k + 1) * m) := hz
        _ = algebraMap D (Algebra.adjoin K S) (π * m) *
              ((algebraMap D (Algebra.adjoin K S) π) ^ k) ^ n := by
            rw [← map_pow, ← map_pow, ← map_mul, ← pow_mul]
            congr 1
            ring
    rw [hz₀_D]
    apply Subtype.ext
    change algebraMap D L (π * m) = algebraMap A L (algebraMap D A (π * m))
    rw [← IsScalarTower.algebraMap_apply D A L]
  obtain ⟨b, hb⟩ :=
    Algebra.exists_pow_eq_algebraMap_adjoin_of_isFractionRing (A := A) (K := K) n ⟨z₀, hz₀⟩
  -- Step 3: Show `(π) A[S]` is proper and radical while `m` is a unit in `A[S]`, contradicting
  -- the radical non-power criterion.
  set mA : Ideal A := P.map (algebraMap D A) with hmA_def
  have hmA_eq : mA = IsLocalRing.maximalIdeal A := by
    rw [hmA_def, ← IsLocalization.AtPrime.under_maximalIdeal A P,
      IsLocalization.map_under P.primeCompl]
  have hmA_max : mA.IsMaximal := hmA_eq ▸ IsLocalRing.maximalIdeal.isMaximal A
  have hmB_span : mA.map (algebraMap A (Algebra.adjoin A S)) =
      Ideal.span {algebraMap D (Algebra.adjoin A S) π} := by
    rw [hmA_def, Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_span, Set.image_singleton]
  have hrad_span : (Ideal.span {algebraMap D (Algebra.adjoin A S) π}).IsRadical :=
    hmB_span ▸
      isRadical_map_adjoin_of_finite_of_forall_aeval_eq_zero hf hlc_unit hdiscr_unit hS_fin hS mA
  have htop_span : Ideal.span {algebraMap D (Algebra.adjoin A S) π} ≠ ⊤ :=
    hmB_span ▸ map_ne_top_adjoin_of_forall_aeval_eq_zero hlc_unit hS hmA_max.ne_top
  have hπ_ne_B : algebraMap D (Algebra.adjoin A S) π ≠ 0 := by
    intro h0
    have h0L : algebraMap D L π = 0 := congrArg Subtype.val h0
    rw [IsScalarTower.algebraMap_apply D K L] at h0L
    exact hπK_ne ((map_eq_zero_iff _ (algebraMap K L).injective).mp h0L)
  have hm_unit_B : IsUnit (algebraMap D (Algebra.adjoin A S) m) := by
    rw [IsScalarTower.algebraMap_apply D A (Algebra.adjoin A S)]
    exact (unitOfNotDvd hπm).map _
  rw [← IsScalarTower.algebraMap_apply D A (Algebra.adjoin A S), map_mul] at hb
  exact Ideal.IsRadical.not_exists_pow_eq_mul_of_isUnit hπ_ne_B hrad_span htop_span hm_unit_B hn
    ⟨b, hb⟩

/-- `Finset` specialization of
`PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_adjoin_of_finite_of_not_dvd_discr`: over a
Dedekind domain $D$ with fraction field $K$ inside $L$, if $0 < \deg f$ and a prime $\pi \in D$
divides neither `f.leadingCoeff` nor `f.discr`, then $\pi^{n k + 1} m$ ($\pi \nmid m$, $n \ge 2$)
is not an $n$-th power in $K[S]$ for any `S : Finset L` of roots of $f$. -/
theorem not_exists_pow_eq_prime_pow_mul_adjoin_finset_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ ∃ z : Algebra.adjoin K (S : Set L),
      z ^ n = algebraMap D (Algebra.adjoin K (S : Set L)) (π ^ (n * k + 1) * m) :=
  not_exists_pow_eq_prime_pow_mul_adjoin_of_finite_of_not_dvd_discr hf hπ hlc hdiscr
    S.finite_toSet hS hn k hπm

/-- Over a Dedekind domain $D$ with fraction field $K$ inside $L$, if $0 < \deg f$ and a prime
$\pi \in D$ divides neither `f.leadingCoeff` nor `f.discr`, then for any `S : Finset L` of roots of
$f$ and any $m \in D$ with $\pi \nmid m$, the image of $\pi m$ is not a square in $K[S]$. -/
theorem not_isSquare_prime_mul_adjoin_finset_of_not_dvd_discr_of_isDedekindDomain
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ IsSquare (algebraMap D (Algebra.adjoin K (S : Set L)) (π * m)) := by
  rintro ⟨z, hz⟩
  refine not_exists_pow_eq_prime_pow_mul_adjoin_finset_of_not_dvd_discr hf hπ hlc hdiscr hS
    (le_refl 2) 0 hπm ⟨z, ?_⟩
  rw [sq, ← hz, mul_zero, zero_add, pow_one]

/-- Over a Dedekind domain $D$ with fraction field $K$ inside $L$, if $0 < \deg f$ and a prime
$\pi \in D$ divides neither `f.leadingCoeff` nor `f.discr`, then for any `S : Finset L` of roots of
$f$, any $k \in \mathbb{N}$, and any $m \in D$ with $\pi \nmid m$, the image of $\pi^{2 k + 1} m$ is
not a square in $K[S]$. -/
theorem not_isSquare_prime_pow_odd_mul_adjoin_finset_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ IsSquare (algebraMap D (Algebra.adjoin K (S : Set L)) (π ^ (2 * k + 1) * m)) := by
  rintro ⟨z, hz⟩
  exact not_exists_pow_eq_prime_pow_mul_adjoin_finset_of_not_dvd_discr hf hπ hlc hdiscr hS
    (le_refl 2) k hπm ⟨z, by rw [sq, ← hz]⟩

/-- **Unramified Prime Element Non-Power Criterion over Dedekind Domains**:
Let $D \to K \to L$ be a scalar tower where $D$ is a Dedekind domain with fraction field $K$ and
$L / K$ is a field extension. If $f \in D[X]$ satisfies $0 < \deg f$ and $\pi \in D$ is a prime
element dividing neither `f.leadingCoeff` nor `f.discr`, then for any (not necessarily finite) set
$S \subseteq L$ of roots of $f$, any intermediate field $E$ of $L / K$ with $E \le K(S)$
(`IntermediateField.adjoin`), any $n \ge 2$, any $k \in \mathbb{N}$, and any $m \in D$ with
$\pi \nmid m$, the image of $\pi^{n k + 1} m$ in $E$ is not an $n$-th power in $E$. -/
theorem not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0) {E : IntermediateField K L}
    (hE : E ≤ IntermediateField.adjoin K S)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ ∃ w : E, w ^ n = algebraMap D E (π ^ (n * k + 1) * m) := by
  classical
  rintro ⟨w, hw⟩
  -- Step 1: Replace `S` by the finite root set `S₀` of `f` in `L`.
  have hf_ne : f ≠ 0 := ne_zero_of_degree_gt hf
  have hinj_DL : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  have hfL_ne : f.map (algebraMap D L) ≠ 0 :=
    (_root_.Polynomial.map_eq_zero_iff hinj_DL).not.mpr hf_ne
  let S₀ : Finset L := (f.map (algebraMap D L)).roots.toFinset
  have hS₀_roots : ∀ β ∈ S₀, aeval β f = 0 := fun β hβ ↦ by
    have hmem := (mem_roots hfL_ne).mp (Multiset.mem_toFinset.mp hβ)
    rwa [IsRoot.def, eval_map_algebraMap] at hmem
  have hS_sub : S ⊆ (S₀ : Set L) := fun β hβ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfL_ne, IsRoot.def, eval_map_algebraMap]
    exact hS β hβ
  -- Step 2: Since `S₀` is algebraic over `K`, `K(S₀) = K[S₀]`, so `E ⊆ K[S₀]`.
  have hS₀_alg : ∀ β ∈ (S₀ : Set L), IsAlgebraic K β := fun β hβ ↦ by
    refine ⟨f.map (algebraMap D K),
      (_root_.Polynomial.map_eq_zero_iff (IsFractionRing.injective D K)).not.mpr hf_ne, ?_⟩
    rw [aeval_map_algebraMap]
    exact hS₀_roots β hβ
  have hsub_eq : (IntermediateField.adjoin K (S₀ : Set L)).toSubalgebra =
      Algebra.adjoin K (S₀ : Set L) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hS₀_alg
  have hE_le_S₀ : E ≤ IntermediateField.adjoin K (S₀ : Set L) :=
    hE.trans (IntermediateField.adjoin_le_iff.mpr
      (hS_sub.trans (IntermediateField.subset_adjoin K (S₀ : Set L))))
  have hE_sub : E.toSubalgebra ≤ Algebra.adjoin K (S₀ : Set L) :=
    hsub_eq ▸ fun x hx ↦ hE_le_S₀ hx
  have hwL : (w : L) ^ n = algebraMap D L (π ^ (n * k + 1) * m) := congrArg Subtype.val hw
  refine not_exists_pow_eq_prime_pow_mul_adjoin_finset_of_not_dvd_discr hf hπ hlc hdiscr hS₀_roots
    hn k hπm ⟨Subalgebra.inclusion hE_sub w, Subtype.ext hwL⟩

/-- Specialization of `PaperLib.Polynomial.not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr` to the
full root-generated intermediate field $K(S)$ (`IntermediateField.adjoin`). -/
theorem not_exists_pow_eq_prime_pow_mul_intermediateFieldAdjoin_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ ∃ w : IntermediateField.adjoin K S,
      w ^ n = algebraMap D (IntermediateField.adjoin K S) (π ^ (n * k + 1) * m) :=
  not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr hf hπ hlc hdiscr hS le_rfl hn k hπm

/-- Over a Dedekind domain $D$ with fraction field $K$ inside $L$, if $0 < \deg f$ and a prime
$\pi \in D$ divides neither `f.leadingCoeff` nor `f.discr`, then for any set $S \subseteq L$ of
roots of $f$, any intermediate field $E \le K(S)$, any $k \in \mathbb{N}$, and any $m \in D$ with
$\pi \nmid m$, the image of $\pi^{2 k + 1} m$ in $E$ is not a square in $E$. -/
theorem not_isSquare_prime_pow_odd_mul_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0) {E : IntermediateField K L}
    (hE : E ≤ IntermediateField.adjoin K S) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ IsSquare (algebraMap D E (π ^ (2 * k + 1) * m)) := by
  rintro ⟨w, hw⟩
  exact not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr hf hπ hlc hdiscr hS hE (le_refl 2) k hπm
    ⟨w, by rw [sq, ← hw]⟩

/-- Specialization of `PaperLib.Polynomial.not_isSquare_prime_pow_odd_mul_of_not_dvd_discr` to the
intermediate field $K(S)$ (`IntermediateField.adjoin`). -/
theorem not_isSquare_prime_pow_odd_mul_intermediateFieldAdjoin_of_not_dvd_discr
    {f : D[X]} (hf : 0 < f.degree) {π : D} (hπ : Prime π)
    (hlc : ¬ (π ∣ f.leadingCoeff)) (hdiscr : ¬ (π ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0) (k : ℕ) {m : D} (hπm : ¬ (π ∣ m)) :
    ¬ IsSquare (algebraMap D (IntermediateField.adjoin K S) (π ^ (2 * k + 1) * m)) :=
  not_isSquare_prime_pow_odd_mul_of_not_dvd_discr hf hπ hlc hdiscr hS le_rfl k hπm

end Polynomial

end DedekindPrimeNonPower

/-! ### Odd `p`-adic Valuation Factorization and Non-Square Criteria over `ℚ` -/

section IntOddPadicVal

namespace Int

/-- If $p \in \mathbb{N}$ is prime and $c \in \mathbb{Z}$ has odd $p$-adic valuation
(`padicValInt`), then there exist $k \in \mathbb{N}$ and $m \in \mathbb{Z}$ with $p \nmid m$ such
that $c = p^{2 k + 1} m$. -/
theorem exists_eq_pow_odd_mul_of_odd_padicValInt {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hodd : Odd (padicValInt p c)) :
    ∃ (k : ℕ) (m : ℤ), ¬ ((p : ℤ) ∣ m) ∧ c = (p : ℤ) ^ (2 * k + 1) * m := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [padicValInt.zero] at hodd
    exact Nat.not_odd_zero hodd
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := p) c
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k, m, ?_, by rw [← hk]; exact hm⟩
  rintro ⟨m', rfl⟩
  have hdvd : (p : ℤ) ^ (padicValInt p c + 1) ∣ c := by
    refine ⟨m', ?_⟩
    rw [pow_succ, mul_assoc, ← hm]
  rcases (padicValInt_dvd_iff (p := p) (padicValInt p c + 1) c).mp hdvd with rfl | hle
  · exact hc0 rfl
  · omega

end Int

end IntOddPadicVal

section RatPrimeValuationNonSquare

namespace Polynomial

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- Let $L / \mathbb{Q}$ be a field extension, $f \in \mathbb{Z}[X]$ a polynomial with
$0 < \deg f$, and $p \in \mathbb{N}$ a prime dividing neither `f.leadingCoeff` nor `f.discr` in
$\mathbb{Z}$. For any finite set $S$ of roots of $f$ in $L$ and any integer $m \in \mathbb{Z}$ with
$p \nmid m$, the product $p m$ is not a square in $\mathbb{Q}[S]$ (`Algebra.adjoin`). -/
theorem not_isSquare_prime_mul_adjoin_finset_of_not_dvd_discr
    {f : ℤ[X]} (hf : 0 < f.degree) {p : ℕ} (hp : p.Prime)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff)) (hdiscr : ¬ ((p : ℤ) ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0) {m : ℤ} (hpm : ¬ ((p : ℤ) ∣ m)) :
    ¬ IsSquare (((p : ℤ) * m : ℤ) : Algebra.adjoin ℚ (S : Set L)) := by
  simpa using not_isSquare_prime_mul_adjoin_finset_of_not_dvd_discr_of_isDedekindDomain
    (D := ℤ) (K := ℚ) hf (Nat.prime_iff_prime_int.mp hp) hlc hdiscr hS hpm

/-- **Unramified Prime Valuation Non-Square Theorem for Finite Root Subalgebras**:
Let $L / \mathbb{Q}$ be a field extension, $f \in \mathbb{Z}[X]$ a polynomial with $0 < \deg f$,
and $p \in \mathbb{N}$ a prime dividing neither `f.leadingCoeff` nor `f.discr` in $\mathbb{Z}$. For
any finite set $S$ of roots of $f$ in $L$ and any $c \in \mathbb{Z}$ with odd $p$-adic valuation
(`padicValInt`), $c$ is not a square in $\mathbb{Q}[S]$ (`Algebra.adjoin`). -/
theorem not_isSquare_intCast_adjoin_finset_of_odd_padicValInt_of_not_dvd_discr
    {f : ℤ[X]} (hf : 0 < f.degree) {p : ℕ} (hp : p.Prime)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff)) (hdiscr : ¬ ((p : ℤ) ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0) {c : ℤ} (hodd : Odd (padicValInt p c)) :
    ¬ IsSquare (c : Algebra.adjoin ℚ (S : Set L)) := by
  obtain ⟨k, m, hpm, rfl⟩ := Int.exists_eq_pow_odd_mul_of_odd_padicValInt hp hodd
  simpa using not_isSquare_prime_pow_odd_mul_adjoin_finset_of_not_dvd_discr
    (D := ℤ) (K := ℚ) hf (Nat.prime_iff_prime_int.mp hp) hlc hdiscr hS k hpm

/-- **Unramified Prime Valuation Non-Square Theorem for Finite Root Intermediate Fields**:
Let $L / \mathbb{Q}$ be a field extension, $f \in \mathbb{Z}[X]$ a polynomial with $0 < \deg f$,
and $p \in \mathbb{N}$ a prime dividing neither `f.leadingCoeff` nor `f.discr` in $\mathbb{Z}$. For
any finite set $S$ of roots of $f$ in $L$ and any $c \in \mathbb{Z}$ with odd $p$-adic valuation
(`padicValInt`), $c$ is not a square in $\mathbb{Q}(S)$ (`IntermediateField.adjoin`). -/
theorem not_isSquare_intCast_intermediateFieldAdjoin_finset_of_odd_padicValInt
    {f : ℤ[X]} (hf : 0 < f.degree) {p : ℕ} (hp : p.Prime)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff)) (hdiscr : ¬ ((p : ℤ) ∣ f.discr))
    {S : Finset L} (hS : ∀ β ∈ S, aeval β f = 0) {c : ℤ} (hodd : Odd (padicValInt p c)) :
    ¬ IsSquare (c : IntermediateField.adjoin ℚ (S : Set L)) := by
  obtain ⟨k, m, hpm, rfl⟩ := Int.exists_eq_pow_odd_mul_of_odd_padicValInt hp hodd
  simpa using not_isSquare_prime_pow_odd_mul_intermediateFieldAdjoin_of_not_dvd_discr
    (D := ℤ) (K := ℚ) hf (Nat.prime_iff_prime_int.mp hp) hlc hdiscr (S := (S : Set L)) hS k hpm

/-- **Unramified Prime Valuation Non-Square Theorem over $\mathbb{Q}$**:
Let $L / \mathbb{Q}$ be a field extension, $f \in \mathbb{Z}[X]$ a polynomial with $0 < \deg f$,
and $p \in \mathbb{N}$ a prime dividing neither `f.leadingCoeff` nor `f.discr` in $\mathbb{Z}$. For
any set $S \subseteq L$ of roots of $f$ in $L$, any intermediate field $E$ of $L / \mathbb{Q}$ with
$E \le \mathbb{Q}(S)$ (`IntermediateField.adjoin`), and any integer $c \in \mathbb{Z}$ with odd
$p$-adic valuation (`padicValInt`), $c$ is not a square in $E$. -/
theorem not_isSquare_intCast_of_odd_padicValInt_of_not_dvd_discr
    {f : ℤ[X]} (hf : 0 < f.degree) {p : ℕ} (hp : p.Prime)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff)) (hdiscr : ¬ ((p : ℤ) ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0) {E : IntermediateField ℚ L}
    (hE : E ≤ IntermediateField.adjoin ℚ S) {c : ℤ} (hodd : Odd (padicValInt p c)) :
    ¬ IsSquare (c : E) := by
  obtain ⟨k, m, hpm, rfl⟩ := Int.exists_eq_pow_odd_mul_of_odd_padicValInt hp hodd
  simpa using not_isSquare_prime_pow_odd_mul_of_not_dvd_discr
    (D := ℤ) (K := ℚ) hf (Nat.prime_iff_prime_int.mp hp) hlc hdiscr hS hE k hpm

/-- Let $L / \mathbb{Q}$ be a field extension, $f \in \mathbb{Z}[X]$ a polynomial with
$0 < \deg f$, and $p \in \mathbb{N}$ a prime dividing neither `f.leadingCoeff` nor `f.discr` in
$\mathbb{Z}$. For any set $S \subseteq L$ of roots of $f$ in $L$ and any integer $c \in \mathbb{Z}$
with odd $p$-adic valuation (`padicValInt`), $c$ is not a square in $\mathbb{Q}(S)$
(`IntermediateField.adjoin`). -/
theorem not_isSquare_intCast_intermediateFieldAdjoin_of_odd_padicValInt_of_not_dvd_discr
    {f : ℤ[X]} (hf : 0 < f.degree) {p : ℕ} (hp : p.Prime)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff)) (hdiscr : ¬ ((p : ℤ) ∣ f.discr))
    {S : Set L} (hS : ∀ β ∈ S, aeval β f = 0) {c : ℤ} (hodd : Odd (padicValInt p c)) :
    ¬ IsSquare (c : IntermediateField.adjoin ℚ S) :=
  not_isSquare_intCast_of_odd_padicValInt_of_not_dvd_discr hf hp hlc hdiscr hS le_rfl hodd

end Polynomial

end RatPrimeValuationNonSquare

/-! ### Gaussian Rational Non-Power Witnesses and Ramified Prime Sharpness -/

section ArithmeticWitnesses

namespace Polynomial

private lemma degree_X_sq_add_one_int : (X ^ 2 + 1 : ℤ[X]).degree = 2 := by
  compute_degree!

private lemma leadingCoeff_X_sq_add_one_int : (X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 := by
  have hm : (X ^ 2 + C 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  rwa [map_one] at hm

private lemma forall_mem_singleton_I_aeval_X_sq_add_one :
    ∀ β ∈ ({Complex.I} : Set ℂ), aeval β (X ^ 2 + 1 : ℤ[X]) = 0 := by
  intro β hβ
  rcases Set.mem_singleton_iff.mp hβ with rfl
  simp

/-- The discriminant of the quadratic polynomial $X^2 + 1 \in \mathbb{Z}[X]$ is $-4$. -/
theorem discr_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).discr = -4 := by
  rw [discr_of_degree_eq_two degree_X_sq_add_one_int]
  simp [coeff_one]

/-- The integer $3$ is not a square in the Gaussian rational field
$\mathbb{Q}(i) \subseteq \mathbb{C}$. -/
theorem not_isSquare_three_gaussianRat :
    ¬ IsSquare (((3 : ℕ) : ℤ) : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) := by
  have hdeg : 0 < (X ^ 2 + 1 : ℤ[X]).degree := by rw [degree_X_sq_add_one_int]; decide
  refine not_isSquare_intCast_intermediateFieldAdjoin_of_odd_padicValInt_of_not_dvd_discr
    hdeg (p := 3) (by decide) ?_ ?_ forall_mem_singleton_I_aeval_X_sq_add_one ?_
  · rw [leadingCoeff_X_sq_add_one_int]; decide
  · rw [discr_X_sq_add_one]; decide
  · rw [padicValInt.self (by decide)]; exact odd_one

/-- The integer $3$ is not a cube in the Gaussian rational field
$\mathbb{Q}(i) \subseteq \mathbb{C}$. -/
theorem not_exists_cube_eq_three_gaussianRat :
    ¬ ∃ w : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ), w ^ 3 = ((3 : ℕ) : ℤ) := by
  have hdeg : 0 < (X ^ 2 + 1 : ℤ[X]).degree := by rw [degree_X_sq_add_one_int]; decide
  have hlc : ¬ ((3 : ℤ) ∣ (X ^ 2 + 1 : ℤ[X]).leadingCoeff) := by
    rw [leadingCoeff_X_sq_add_one_int]; decide
  have hdiscr : ¬ ((3 : ℤ) ∣ (X ^ 2 + 1 : ℤ[X]).discr) := by
    rw [discr_X_sq_add_one]; decide
  have h := not_exists_pow_eq_prime_pow_mul_intermediateFieldAdjoin_of_not_dvd_discr
    (D := ℤ) (K := ℚ) (L := ℂ) hdeg (π := 3) (Nat.prime_iff_prime_int.mp (by decide))
    hlc hdiscr forall_mem_singleton_I_aeval_X_sq_add_one (n := 3) (by decide) 0 (m := 1) (by decide)
  simpa using h

private lemma degree_X_sq_sub_two_int : (X ^ 2 - 2 : ℤ[X]).degree = 2 := by
  compute_degree!

private lemma aeval_root_X_sq_sub_two :
    aeval (AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])) (X ^ 2 - 2 : ℤ[X]) = 0 := by
  have hmap : (X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ 2 - 2 : ℚ[X]) := by simp
  rw [← aeval_map_algebraMap ℚ, hmap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- The discriminant of the quadratic polynomial $X^2 - 2 \in \mathbb{Z}[X]$ is $8$. -/
theorem discr_X_sq_sub_two : (X ^ 2 - 2 : ℤ[X]).discr = 8 := by
  rw [discr_of_degree_eq_two degree_X_sq_sub_two_int]
  simp

/-- Because $2$ is prime, the quadratic polynomial $X^2 - 2 \in \mathbb{Q}[X]$ is irreducible
over $\mathbb{Q}$. -/
theorem irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - 2 : ℚ[X]) := by
  have h := TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two
  rwa [Nat.cast_ofNat, map_ofNat] at h

/-- In the quotient algebra $\mathbb{Q}[X] / (X^2 - 2)$ (`AdjoinRoot`), the integer $2$ becomes a
square, witnessed by the canonical root $\bar{X}$. -/
theorem isSquare_two_adjoinRoot_X_sq_sub_two :
    IsSquare (((2 : ℕ) : ℤ) : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) := by
  refine ⟨AdjoinRoot.root (X ^ 2 - 2 : ℚ[X]), ?_⟩
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 - 2 : ℚ[X])
  have hsq : AdjoinRoot.root (X ^ 2 - 2 : ℚ[X]) ^ 2 = 2 := by
    simpa [sub_eq_zero] using h0
  rw [← sq, hsq]
  norm_num

/-- Sharpness witness for the unramified hypothesis $p \nmid \mathrm{discr}(f)$ on $g(X) = X^2 - 2$
at $p = 2$: $0 < \deg g$, $2 \nmid \ell(g)$, $2 \mid \mathrm{discr}(g) = 8$, $v_2(2) = 1$ is odd,
and $2$ becomes a square in $\mathbb{Q}[X] / (X^2 - 2)$ at the root $\bar{X}$ of $g$. -/
theorem dvd_discr_and_isSquare_two_adjoinRoot_X_sq_sub_two :
    0 < (X ^ 2 - 2 : ℤ[X]).degree ∧
      ¬ (((2 : ℕ) : ℤ) ∣ (X ^ 2 - 2 : ℤ[X]).leadingCoeff) ∧
      (((2 : ℕ) : ℤ) ∣ (X ^ 2 - 2 : ℤ[X]).discr) ∧
      Odd (padicValInt 2 2) ∧
      aeval (AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])) (X ^ 2 - 2 : ℤ[X]) = 0 ∧
      IsSquare (((2 : ℕ) : ℤ) : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) := by
  refine ⟨by rw [degree_X_sq_sub_two_int]; decide, ?_, ?_, ?_, aeval_root_X_sq_sub_two,
    isSquare_two_adjoinRoot_X_sq_sub_two⟩
  · have hm : (X ^ 2 - C 2 : ℤ[X]).Monic := monic_X_pow_sub_C 2 two_ne_zero
    have hlc : (X ^ 2 - 2 : ℤ[X]).leadingCoeff = 1 := by simpa using hm.leadingCoeff
    rw [hlc]; decide
  · rw [discr_X_sq_sub_two]; decide
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, padicValInt.self (by decide)]; exact odd_one

/-- Field-level sharpness witness for the arbitrary-root intermediate-field criterion
(`not_isSquare_intCast_intermediateFieldAdjoin_of_odd_padicValInt_of_not_dvd_discr` in
`PaperLib.Polynomial`): equipping $L = \mathbb{Q}[X] / (X^2 - 2)$ with its field structure via
`PaperLib.Polynomial.irreducible_X_sq_sub_two_rat`, the root $\beta = \bar{X} \in L$ of
$X^2 - 2$ makes $2$ a square in $\mathbb{Q}(\beta)$ when $2 \mid \mathrm{discr}(X^2 - 2)$. -/
theorem exists_field_isSquare_two_of_ramified_X_sq_sub_two :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (β : L),
      aeval β (X ^ 2 - 2 : ℤ[X]) = 0 ∧
        IsSquare (((2 : ℕ) : ℤ) : IntermediateField.adjoin ℚ ({β} : Set L)) := by
  have : Fact (Irreducible (X ^ 2 - 2 : ℚ[X])) := ⟨irreducible_X_sq_sub_two_rat⟩
  let β : AdjoinRoot (X ^ 2 - 2 : ℚ[X]) := AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])
  refine ⟨AdjoinRoot (X ^ 2 - 2 : ℚ[X]), inferInstance, inferInstance, β,
    aeval_root_X_sq_sub_two, ?_⟩
  refine ⟨⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩, ?_⟩
  apply Subtype.ext
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 - 2 : ℚ[X])
  have hsq : β ^ 2 = 2 := by simpa [β, sub_eq_zero] using h0
  change ((2 : ℤ) : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) = β * β
  rw [← sq, hsq]
  norm_num

-- Joint non-vacuity sanity check: hypotheses of `not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr`
-- are jointly inhabited on `ℤ → ℚ → ℂ`, `f = X ^ 2 + 1`, `π = 3`, `S = {Complex.I}`.
example : ¬ ∃ w : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ),
    w ^ 5 =
      algebraMap ℤ (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) (3 ^ (5 * 2 + 1) * 7) := by
  have hdeg : 0 < (X ^ 2 + 1 : ℤ[X]).degree := by rw [degree_X_sq_add_one_int]; decide
  have hlc : ¬ ((3 : ℤ) ∣ (X ^ 2 + 1 : ℤ[X]).leadingCoeff) := by
    rw [leadingCoeff_X_sq_add_one_int]; decide
  have hdiscr : ¬ ((3 : ℤ) ∣ (X ^ 2 + 1 : ℤ[X]).discr) := by
    rw [discr_X_sq_add_one]; decide
  exact not_exists_pow_eq_prime_pow_mul_of_not_dvd_discr
    (D := ℤ) (K := ℚ) (L := ℂ) hdeg (Nat.prime_iff_prime_int.mp (by decide)) hlc hdiscr
    forall_mem_singleton_I_aeval_X_sq_add_one le_rfl (n := 5) (by decide) 2 (m := 7) (by decide)

end Polynomial

end ArithmeticWitnesses

end PaperLib
