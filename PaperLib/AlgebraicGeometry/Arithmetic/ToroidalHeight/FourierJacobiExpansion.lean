/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.KoecherPrinciplePel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Fourier--Jacobi Expansions on PEL Shimura Varieties

Formalizes arithmetic Fourier--Jacobi expansions `FJ(f) = ∑_{β ≥ 0} a_β(f) q^β` along toroidal
boundary cusps over `𝓞 K[1/N]`, building on `KoecherPrinciplePel`. Covers:
(1) `integralAway` / `numberFieldIntegralAway` and the `S`-integer valuation criterion;
(2) `PelFJSeries`, `HermitianFJSeries`, Koecher PSD support, and finite Cauchy convolution
`pelFJMul`; (3) Krull-intersection boundary injectivity and `ToroidalCuspAtlas`;
(4) the Dedekind / `𝓞 K[1/N]` Arithmetic Fourier--Jacobi Integrality Principle;
(5) flat/localization base-change and Hecke (`U_p` / Koecher) compatibility;
(6) genus-`2` Siegel & `U(2, 2)` (Witt index `2`) ground realizations and counterexamples.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Springer, 1990, Ch. V §1.5--1.6.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, Princeton Univ. Press,
  2013, Ch. 7.
* M. Harris, *Automorphic forms of `∂̄`-cohomology type as coherent cohomology classes*,
  J. Differential Geom. 32 (1990), 1--63.
-/

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight

open scoped Matrix NumberField TensorProduct nonZeroDivisors ComplexOrder

public section

/-! ### Section 1: Arithmetic Base Ring `𝓞 K[1/N]` and Valuation Criterion -/

/-- The `R`-subalgebra `R[1/N]` inside `K`, consisting of elements cleared by some power of `N`. -/
@[expose] def integralAway (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (N : R) : Subalgebra R K where
  carrier := {x : K | ∃ (k : ℕ) (a : R), algebraMap R K a = (algebraMap R K N) ^ k * x}
  mul_mem' := by
    rintro x y ⟨kx, ax, hax⟩ ⟨ky, ay, hay⟩
    exact ⟨kx + ky, ax * ay, by rw [map_mul, hax, hay, pow_add]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨kx, ax, hax⟩ ⟨ky, ay, hay⟩
    exact ⟨kx + ky, N ^ ky * ax + N ^ kx * ay, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hax, hay, pow_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' r := ⟨0, r, by simp⟩

/-- The arithmetic base ring `𝓞 K[1/N]` inside a field `K` (e.g., a number field). -/
@[expose] noncomputable def numberFieldIntegralAway (K : Type*) [Field K]
    (N : ℕ) : Subalgebra (𝓞 K) K :=
  integralAway (𝓞 K) K (N : 𝓞 K)
section ArithmeticBaseRing
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
/-- Membership characterization for `integralAway R K N`. -/
theorem mem_integralAway_iff {N : R} {x : K} :
    x ∈ integralAway R K N ↔
      ∃ (k : ℕ) (a : R), algebraMap R K a = (algebraMap R K N) ^ k * x := Iff.rfl
/-- Every element in the image of `R → K` lies in `integralAway R K N`. -/
theorem algebraMap_mem_integralAway (N a : R) :
    algebraMap R K a ∈ integralAway R K N := ⟨0, a, by simp⟩
@[simp] theorem inv_mem_integralAway {N : R} (hN : algebraMap R K N ≠ 0) :
    (algebraMap R K N)⁻¹ ∈ integralAway R K N := ⟨1, 1, by simp [mul_inv_cancel₀ hN]⟩

/-- Every element of `R[1/N]` has `v`-adic valuation `≤ 1` at all primes `v` not containing `N`. -/
theorem valuation_le_one_of_mem_integralAway [IsDedekindDomain R] [IsFractionRing R K]
    {N : R} {x : K} (hx : x ∈ integralAway R K N)
    (v : IsDedekindDomain.HeightOneSpectrum R) (hv : N ∉ v.asIdeal) : v.valuation K x ≤ 1 := by
  obtain ⟨k, a, ha⟩ := hx; have hval := congrArg (v.valuation K) ha
  rw [map_mul, map_pow, (v.valuation_eq_one_iff_notMem (K := K)).2 hv, one_pow, one_mul] at hval
  exact hval ▸ v.valuation_le_one a

/-- For any Dedekind domain `R` with fraction field `K` and `N : R`, `R[1/N]` equals the ring of
`S`-integers away from primes dividing `N`. -/
theorem integralAway_eq_sInteger [IsDedekindDomain R] [IsFractionRing R K] (N : R) :
    integralAway R K N =
      ({v : IsDedekindDomain.HeightOneSpectrum R | N ∈ v.asIdeal} : Set _).integer K := by
  ext x
  refine ⟨fun hx v hv => valuation_le_one_of_mem_integralAway hx v hv, fun hx => ?_⟩
  obtain ⟨⟨n, d, hd⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hx_mk := IsLocalization.eq_mk'_iff_mul_eq.mpr hnd
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hspan0 : (Ideal.span {d} : Ideal R) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hd0
  let k : ℕ := (Associates.factors' (Ideal.span {d} : Ideal R)).card
  have hval_all : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      v.valuation K ((algebraMap R K N) ^ k * x) ≤ 1 := fun v => by
    by_cases hv : N ∈ v.asIdeal
    · have hN_le : v.valuation K (algebraMap R K N) ≤ WithZero.exp (-1 : ℤ) := by
        rw [v.valuation_of_algebraMap]
        exact (v.intValuation_le_pow_iff_mem N 1).2 (by simpa using hv)
      have hNk_le : v.valuation K ((algebraMap R K N) ^ k) ≤ WithZero.exp (-(k : ℤ)) := by
        rw [map_pow]
        exact (pow_le_pow_left' hN_le k).trans_eq
          (by rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one])
      by_cases hn0 : n = 0
      · simp [show x = 0 by rw [hx_mk, hn0, IsLocalization.mk'_zero]]
      · have hc_le : (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {d} : Ideal R)).factors ≤ k := by
          rw [Associates.factors_mk _ hspan0, Associates.count_some v.associates_irreducible]
          exact Multiset.count_le_card _ _
        have hx_val : v.valuation K x ≤ WithZero.exp (k : ℤ) := by
          rw [hx_mk, v.valuation_of_mk']
          refine (div_le_div_of_nonneg_right (v.intValuation_le_one n) zero_le).trans ?_
          rw [v.intValuation_if_neg hd0, one_div, ← WithZero.exp_neg, neg_neg]
          exact WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr hc_le)
        rw [map_mul]
        exact (mul_le_mul' hNk_le hx_val).trans_eq
          (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    · rw [map_mul, map_pow, (v.valuation_eq_one_iff_notMem (K := K)).2 hv, one_pow, one_mul]
      exact hx v hv
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hval_all
  exact ⟨k, a, ha⟩

/-- Valuation criterion for `R[1/N]`: `x ∈ R[1/N]` iff `v(x) ≤ 1` for all `v ∤ N`. -/
theorem mem_integralAway_iff_valuation_le_one [IsDedekindDomain R] [IsFractionRing R K]
    {N : R} {x : K} :
    x ∈ integralAway R K N ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum R, N ∉ v.asIdeal → v.valuation K x ≤ 1 := by
  rw [integralAway_eq_sInteger N]; rfl
/-- Valuation criterion for `𝓞 K[1/N]` in any number field `K`. -/
theorem mem_numberFieldIntegralAway_iff_valuation_le_one {L : Type*} [Field L] [NumberField L]
    {N : ℕ} {x : L} :
    x ∈ numberFieldIntegralAway L N ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        (N : 𝓞 L) ∉ v.asIdeal → v.valuation L x ≤ 1 :=
  mem_integralAway_iff_valuation_le_one (R := 𝓞 L) (K := L)

/-- `integralAway R K N` is the localization of `R` away from `N`. -/
theorem isLocalization_away_integralAway [IsDomain R] [IsFractionRing R K]
    {N : R} (hN : N ≠ 0) :
    IsLocalization.Away N (integralAway R K N) := by
  have hN_K : algebraMap R K N ≠ 0 := fun h0 =>
    hN (IsFractionRing.injective R K (by simpa using h0))
  refine ⟨?_, ?_, fun h => ⟨1, by simp [IsFractionRing.injective R K (congrArg Subtype.val h)]⟩⟩
  · rintro ⟨_, k, rfl⟩
    refine ⟨⟨⟨(algebraMap R K N) ^ k, ⟨0, N ^ k, by simp⟩⟩,
        ⟨((algebraMap R K N) ^ k)⁻¹, ⟨k, 1, by simp [mul_inv_cancel₀ (pow_ne_zero k hN_K)]⟩⟩,
        Subtype.ext (mul_inv_cancel₀ (pow_ne_zero k hN_K)),
        Subtype.ext (inv_mul_cancel₀ (pow_ne_zero k hN_K))⟩, by ext; simp⟩
  · rintro ⟨x, k, a, ha⟩
    refine ⟨(a, ⟨N ^ k, k, rfl⟩), Subtype.ext ?_⟩
    simp [mul_comm, ha]

/-- For any Dedekind domain `R` and nonzero `N : R`, `R[1/N]` is a Dedekind domain. -/
theorem isDedekindDomain_integralAway [IsDedekindDomain R] [IsFractionRing R K]
    {N : R} (hN : N ≠ 0) :
    IsDedekindDomain (integralAway R K N) := by
  let _ : IsLocalization (Submonoid.powers N) (integralAway R K N) :=
    isLocalization_away_integralAway hN
  have hsub : Submonoid.powers N ≤ nonZeroDivisors R := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hN)
  exact IsLocalization.isDedekindDomain R hsub (integralAway R K N)

/-- `R[1/N]` is integrally closed inside its fraction field `K`. -/
theorem isIntegrallyClosed_integralAway [IsDedekindDomain R] [IsFractionRing R K]
    {N : R} (hN : N ≠ 0) :
    IsIntegrallyClosed (integralAway R K N) := by
  let _ : IsDedekindDomain (integralAway R K N) := isDedekindDomain_integralAway hN
  infer_instance

/-- `K` is the fraction field of `R[1/N]`. -/
theorem isFractionRing_integralAway [IsDomain R] [IsFractionRing R K] {N : R} :
    IsFractionRing (integralAway R K N) K := by
  refine ⟨fun ⟨_, hx⟩ => isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero hx (Subtype.ext h0),
    fun x => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb0 : algebraMap R (integralAway R K N) b ∈ nonZeroDivisors (integralAway R K N) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective R K (by simpa using congrArg Subtype.val h0))
  exact ⟨(algebraMap R (integralAway R K N) a, ⟨algebraMap R (integralAway R K N) b, hb0⟩), hab⟩

/-- For any number field `K` and `N ≠ 0`, `𝓞 K[1/N]` is a Dedekind domain. -/
theorem isDedekindDomain_numberFieldIntegralAway {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (hN : N ≠ 0) :
    IsDedekindDomain (numberFieldIntegralAway L N) :=
  isDedekindDomain_integralAway (R := 𝓞 L) (K := L) (Nat.cast_ne_zero.mpr hN)

end ArithmeticBaseRing

/-! ### Section 2: Fourier--Jacobi Series, Koecher PSD Support, and Cauchy Product -/

/-- Formal Fourier--Jacobi expansion `∑_β a_β q^β` indexed by `g × g` integer matrices. -/
structure PelFJSeries (g : ℕ) (M : Type*) where
  /-- Fourier--Jacobi coefficient `a_β` indexed by a `g × g` integer matrix `β`. -/
  coeff : Matrix (Fin g) (Fin g) ℤ → M
/-- Formal Hermitian Fourier--Jacobi expansion `∑_H a_H q^H` over `g × g` Gaussian matrices. -/
structure HermitianFJSeries (g : ℕ) (M : Type*) where
  /-- Hermitian Fourier--Jacobi coefficient `a_H` indexed by a `g × g` Gaussian matrix `H`. -/
  coeff : Matrix (Fin g) (Fin g) GaussianInt → M
section FJSeriesAlgebra
@[ext] theorem PelFJSeries.ext {g : ℕ} {M : Type*} {F G : PelFJSeries g M}
    (h : ∀ β, F.coeff β = G.coeff β) : F = G := by cases F; cases G; congr; exact funext h
@[ext] theorem HermitianFJSeries.ext {g : ℕ} {M : Type*} {F G : HermitianFJSeries g M}
    (h : ∀ H, F.coeff H = G.coeff H) : F = G := by cases F; cases G; congr; exact funext h

instance {g : ℕ} {M : Type*} [AddCommGroup M] : AddCommGroup (PelFJSeries g M) where
  add F G := ⟨fun β => F.coeff β + G.coeff β⟩; zero := ⟨fun _ => 0⟩
  neg F := ⟨fun β => -F.coeff β⟩; sub F G := ⟨fun β => F.coeff β - G.coeff β⟩
  nsmul n F := ⟨fun β => n • F.coeff β⟩; zsmul n F := ⟨fun β => n • F.coeff β⟩
  add_assoc _ _ _ := PelFJSeries.ext fun _ => add_assoc _ _ _
  zero_add _ := PelFJSeries.ext fun _ => zero_add _
  add_zero _ := PelFJSeries.ext fun _ => add_zero _
  nsmul_zero _ := PelFJSeries.ext fun _ => AddMonoid.nsmul_zero _
  nsmul_succ n _ := PelFJSeries.ext fun _ => AddMonoid.nsmul_succ n _
  zsmul_zero' _ := PelFJSeries.ext fun _ => SubNegMonoid.zsmul_zero' _
  zsmul_succ' n _ := PelFJSeries.ext fun _ => SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := PelFJSeries.ext fun _ => SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := PelFJSeries.ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := PelFJSeries.ext fun _ => neg_add_cancel _
  add_comm _ _ := PelFJSeries.ext fun _ => add_comm _ _

instance {R : Type*} [Semiring R] {g : ℕ} {M : Type*} [AddCommGroup M] [Module R M] :
    Module R (PelFJSeries g M) where
  smul r F := ⟨fun β => r • F.coeff β⟩
  one_smul _ := PelFJSeries.ext fun _ => one_smul R _
  mul_smul _ _ _ := PelFJSeries.ext fun _ => mul_smul _ _ _
  smul_zero _ := PelFJSeries.ext fun _ => smul_zero _
  smul_add _ _ _ := PelFJSeries.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := PelFJSeries.ext fun _ => add_smul _ _ _
  zero_smul _ := PelFJSeries.ext fun _ => zero_smul R _

@[simp] theorem PelFJSeries.zero_coeff {g : ℕ} {M : Type*} [AddCommGroup M]
    (β : Matrix (Fin g) (Fin g) ℤ) : (0 : PelFJSeries g M).coeff β = 0 := rfl
@[simp] theorem PelFJSeries.add_coeff {g : ℕ} {M : Type*} [AddCommGroup M]
    (F G : PelFJSeries g M) (β : Matrix (Fin g) (Fin g) ℤ) :
    (F + G).coeff β = F.coeff β + G.coeff β := rfl
@[simp] theorem PelFJSeries.neg_coeff {g : ℕ} {M : Type*} [AddCommGroup M]
    (F : PelFJSeries g M) (β : Matrix (Fin g) (Fin g) ℤ) : (-F).coeff β = -F.coeff β := rfl
@[simp] theorem PelFJSeries.sub_coeff {g : ℕ} {M : Type*} [AddCommGroup M]
    (F G : PelFJSeries g M) (β : Matrix (Fin g) (Fin g) ℤ) :
    (F - G).coeff β = F.coeff β - G.coeff β := rfl
@[simp] theorem PelFJSeries.smul_coeff {R : Type*} [Semiring R] {g : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (r : R) (F : PelFJSeries g M)
    (β : Matrix (Fin g) (Fin g) ℤ) : (r • F).coeff β = r • F.coeff β := rfl

/-- Coefficient-wise functoriality of `PelFJSeries`. -/
@[expose] def PelFJSeries.map {g : ℕ} {M₁ M₂ : Type*} (φ : M₁ → M₂)
    (F : PelFJSeries g M₁) : PelFJSeries g M₂ := ⟨fun β => φ (F.coeff β)⟩
@[simp] theorem PelFJSeries.map_coeff {g : ℕ} {M₁ M₂ : Type*} (φ : M₁ → M₂)
    (F : PelFJSeries g M₁) (β : Matrix (Fin g) (Fin g) ℤ) :
    (F.map φ).coeff β = φ (F.coeff β) := rfl
/-- Linear map on Fourier--Jacobi series induced by an `R`-linear coefficient map. -/
@[expose] def PelFJSeries.mapLinear {R : Type*} [Semiring R] {g : ℕ} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) : PelFJSeries g M₁ →ₗ[R] PelFJSeries g M₂ where
  toFun := PelFJSeries.map φ
  map_add' F G := PelFJSeries.ext fun β => map_add φ (F.coeff β) (G.coeff β)
  map_smul' r F := PelFJSeries.ext fun β => map_smul φ r (F.coeff β)
@[simp] theorem PelFJSeries.mapLinear_coeff {R : Type*} [Semiring R] {g : ℕ} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) (F : PelFJSeries g M₁) (β : Matrix (Fin g) (Fin g) ℤ) :
    (PelFJSeries.mapLinear φ F).coeff β = φ (F.coeff β) := rfl
/-- Coefficient-wise functoriality of `HermitianFJSeries`. -/
@[expose] def HermitianFJSeries.map {g : ℕ} {M₁ M₂ : Type*} (φ : M₁ → M₂)
    (F : HermitianFJSeries g M₁) : HermitianFJSeries g M₂ := ⟨fun H => φ (F.coeff H)⟩
@[simp] theorem HermitianFJSeries.map_coeff {g : ℕ} {M₁ M₂ : Type*} (φ : M₁ → M₂)
    (F : HermitianFJSeries g M₁) (H : Matrix (Fin g) (Fin g) GaussianInt) :
    (F.map φ).coeff H = φ (F.coeff H) := rfl
/-- The `β`-th Fourier--Jacobi coefficient extraction as an `R`-linear map. -/
@[expose] def PelFJSeries.coeffLinear {R : Type*} [Semiring R] {g : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (β : Matrix (Fin g) (Fin g) ℤ) : PelFJSeries g M →ₗ[R] M where
  toFun F := F.coeff β; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem PelFJSeries.coeffLinear_apply {R : Type*} [Semiring R] {g : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (β : Matrix (Fin g) (Fin g) ℤ) (F : PelFJSeries g M) :
    PelFJSeries.coeffLinear (R := R) β F = F.coeff β := rfl

/-- Symmetric PSD support predicate: every nonzero coefficient lies on `β ≥ 0`. -/
@[expose] def IsPosSemidefSupported {g : ℕ} {M : Type*} [Zero M]
    (F : PelFJSeries g M) : Prop := ∀ β, F.coeff β ≠ 0 → IsPosSemidefIntMatrix β

/-- Hermitian PSD support predicate: every nonzero coefficient lies on `H ≥ 0`. -/
@[expose] def IsHermitianPsdSupported {g : ℕ} {M : Type*} [Zero M]
    (F : HermitianFJSeries g M) : Prop := ∀ H, F.coeff H ≠ 0 → IsPosSemidefGaussianMatrix H

/-- Direct Koecher support bridge (Type C, `g ≥ 2`). -/
theorem isPosSemidefSupported_of_koecher {g N : ℕ} {M : Type*} [Zero M]
    (hg : 2 ≤ g) (hN : 1 ≤ N) {Y₀ : Matrix (Fin g) (Fin g) ℝ} (hY₀ : Y₀.PosDef)
    (F : PelFJSeries g M)
    (hsymm : ∀ β, F.coeff β ≠ 0 → β.IsSymm)
    (hinv : ∀ U : Matrix (Fin g) (Fin g) ℤ, U.det = 1 →
      (∀ i j, (N : ℤ) ∣ (U - 1) i j) → ∀ β, F.coeff β ≠ 0 → F.coeff (Uᵀ * β * U) ≠ 0)
    (hbdd : ∃ L : ℝ, ∀ β, F.coeff β ≠ 0 →
      L ≤ Matrix.trace (β.map (Int.cast : ℤ → ℝ) * Y₀)) :
    IsPosSemidefSupported F :=
  fun _ hβ => koecher_symm_support_posSemidef hg hN hY₀ hsymm hinv hbdd hβ

/-- Direct Koecher support bridge (Type A over `ℤ[i]`, `g ≥ 2`). -/
theorem isHermitianPsdSupported_of_koecher {g N : ℕ} {M : Type*} [Zero M]
    (hg : 2 ≤ g) (hN : 1 ≤ N) {Y₀ : Matrix (Fin g) (Fin g) ℂ} (hY₀ : Y₀.PosDef)
    (F : HermitianFJSeries g M)
    (hherm : ∀ H, F.coeff H ≠ 0 → (H.map GaussianInt.toComplex).IsHermitian)
    (hinv : ∀ U : Matrix (Fin g) (Fin g) GaussianInt, U.det = 1 →
      (∀ i j, (N : GaussianInt) ∣ (U - 1) i j) →
      ∀ H, F.coeff H ≠ 0 → F.coeff (Uᴴ * H * U) ≠ 0)
    (hbdd : ∃ L : ℝ, ∀ H, F.coeff H ≠ 0 →
      L ≤ (Matrix.trace (H.map GaussianInt.toComplex * Y₀)).re) :
    IsHermitianPsdSupported F :=
  fun _ hH => koecher_hermitian_support_posSemidef hg hN hY₀ hherm hinv hbdd hH

/-- The zero integer matrix is positive semidefinite. -/
theorem isPosSemidefIntMatrix_zero (g : ℕ) :
    IsPosSemidefIntMatrix (0 : Matrix (Fin g) (Fin g) ℤ) :=
  ⟨Matrix.isSymm_zero, by
    simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin g) (Fin g) ℝ))⟩

/-- The sum of two positive-semidefinite integer matrices is positive semidefinite. -/
theorem isPosSemidefIntMatrix_add {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℤ}
    (hA : IsPosSemidefIntMatrix A) (hB : IsPosSemidefIntMatrix B) :
    IsPosSemidefIntMatrix (A + B) :=
  ⟨hA.1.add hB.1, by
    rw [show (A + B).map (Int.cast : ℤ → ℝ) = A.map Int.cast + B.map Int.cast by ext i j; simp]
    exact hA.2.add hB.2⟩

/-- If `(p : ℤ) • A` is PSD with `1 ≤ p`, then `A` is PSD. -/
theorem isPosSemidefIntMatrix_of_nsmul {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ} {p : ℕ}
    (hp : 1 ≤ p) (h : IsPosSemidefIntMatrix ((p : ℤ) • A)) : IsPosSemidefIntMatrix A := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (by omega)
  have hsymm : A.IsSymm := Matrix.ext fun i j => by
    have hij := congrArg (fun M => M i j) h.1.eq
    simp only [Matrix.transpose_smul, Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hpZ.ne' hij
  refine ⟨hsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j => by simp [hsymm.apply i j]))
    fun v => ?_⟩
  have hv := h.2.dotProduct_mulVec_nonneg v
  rw [show ((p : ℤ) • A).map (Int.cast : ℤ → ℝ) = (p : ℝ) • A.map Int.cast by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast], Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hv
  exact nonneg_of_mul_nonneg_right hv (Nat.cast_pos.mpr (by omega))

/-- Every positive-semidefinite integer matrix has nonnegative trace. -/
theorem isPosSemidefIntMatrix_trace_nonneg {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : IsPosSemidefIntMatrix A) : 0 ≤ A.trace :=
  Finset.sum_nonneg fun i _ => by
    change 0 ≤ A i i; have hi : (0 : ℝ) ≤ (A.map (Int.cast : ℤ → ℝ)) i i := hA.2.diag_nonneg
    simp only [Matrix.map_apply] at hi; exact_mod_cast hi

/-- A positive-semidefinite integer matrix of trace `0` is the zero matrix. -/
theorem eq_zero_of_isPosSemidefIntMatrix_of_trace_eq_zero {g : ℕ}
    {A : Matrix (Fin g) (Fin g) ℤ} (hA : IsPosSemidefIntMatrix A) (htr : A.trace = 0) : A = 0 :=
  Matrix.ext fun i j => abs_nonpos_iff.mp (htr ▸ abs_entry_le_trace_of_isPosSemidefIntMatrix hA i j)

/-- For any integer matrix `γ`, there are only finitely many PSD decompositions `γ = α + β`. -/
theorem finite_psd_add_decomp {g : ℕ} (γ : Matrix (Fin g) (Fin g) ℤ) :
    {α : Matrix (Fin g) (Fin g) ℤ |
      IsPosSemidefIntMatrix α ∧ IsPosSemidefIntMatrix (γ - α)}.Finite := by
  let B : ℤ := γ.trace
  let e : Matrix (Fin g) (Fin g) ℤ ≃ (Fin g × Fin g → ℤ) :=
    ⟨fun M p => M p.1 p.2, fun f => Matrix.of fun i j => f (i, j),
     fun _ => by ext i j; rfl, fun _ => by ext ⟨i, j⟩; rfl⟩
  have hbox_fin : ({α : Matrix (Fin g) (Fin g) ℤ | ∀ i j, α i j ∈ Set.Icc (-B) B}).Finite :=
    Set.Finite.of_finite_image ((Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset
      fun _ ⟨_, hM, hEq⟩ ⟨i, j⟩ _ => hEq ▸ hM i j) e.injective.injOn
  refine hbox_fin.subset fun α ⟨hα, hβα⟩ i j => ?_
  have hnonneg : 0 ≤ (γ - α).trace := isPosSemidefIntMatrix_trace_nonneg hβα
  rw [Matrix.trace_sub] at hnonneg
  exact abs_le.mp ((abs_entry_le_trace_of_isPosSemidefIntMatrix hα i j).trans (by linarith))

/-- Cauchy convolution product of Fourier--Jacobi series over PSD decompositions `α + β = γ`. -/
@[expose] noncomputable def pelFJMul {g : ℕ} {A : Type*} [Ring A]
    (F G : PelFJSeries g A) : PelFJSeries g A :=
  ⟨fun γ => ∑ α ∈ (finite_psd_add_decomp γ).toFinset, F.coeff α * G.coeff (γ - α)⟩

/-- The Cauchy product of any two Fourier--Jacobi series is PSD-supported. -/
theorem pelFJMul_isPosSemidefSupported {g : ℕ} {A : Type*} [Ring A]
    (F G : PelFJSeries g A) : IsPosSemidefSupported (pelFJMul F G) := fun γ hγ => by
  by_contra hnot
  have hempty : (finite_psd_add_decomp γ).toFinset = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun α hα => by
      rw [Set.Finite.mem_toFinset] at hα
      have hsum := isPosSemidefIntMatrix_add hα.1 hα.2; rw [add_sub_cancel] at hsum; exact hnot hsum
  exact hγ (by simp [pelFJMul, hempty])

/-- Constant-term multiplicativity of Cauchy convolution. -/
theorem pelFJMul_coeff_zero {g : ℕ} {A : Type*} [Ring A] (F G : PelFJSeries g A) :
    (pelFJMul F G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  have hset : (finite_psd_add_decomp (0 : Matrix (Fin g) (Fin g) ℤ)).toFinset = {0} := by
    ext α; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    refine ⟨fun ⟨hα, hneg⟩ => ?_, fun h0 => by
      subst h0; exact ⟨isPosSemidefIntMatrix_zero g, by simpa using isPosSemidefIntMatrix_zero g⟩⟩
    have h1 := isPosSemidefIntMatrix_trace_nonneg hα
    have h2 := isPosSemidefIntMatrix_trace_nonneg hneg; rw [zero_sub, Matrix.trace_neg] at h2
    exact eq_zero_of_isPosSemidefIntMatrix_of_trace_eq_zero hα (by linarith)
  change (∑ α ∈ (finite_psd_add_decomp (0 : Matrix (Fin g) (Fin g) ℤ)).toFinset,
    F.coeff α * G.coeff (0 - α)) = F.coeff 0 * G.coeff 0
  rw [hset]; simp

/-- Commutativity of Cauchy convolution over a commutative ring `A`. -/
theorem pelFJMul_comm {g : ℕ} {A : Type*} [CommRing A] (F G : PelFJSeries g A) :
    pelFJMul F G = pelFJMul G F := by
  ext γ
  change (∑ α ∈ (finite_psd_add_decomp γ).toFinset, F.coeff α * G.coeff (γ - α)) =
    ∑ α ∈ (finite_psd_add_decomp γ).toFinset, G.coeff α * F.coeff (γ - α)
  refine Finset.sum_bij (fun α _ => γ - α)
    (fun α hα => by rw [Set.Finite.mem_toFinset] at hα ⊢; exact ⟨hα.2, by simpa using hα.1⟩)
    (fun _ _ _ _ h => sub_right_inj.mp h)
    (fun β hβ => by
      rw [Set.Finite.mem_toFinset] at hβ
      exact ⟨γ - β, (Set.Finite.mem_toFinset _).2 ⟨hβ.2, by simpa using hβ.1⟩, sub_sub_cancel γ β⟩)
    (fun _ _ => by rw [sub_sub_cancel, mul_comm])

/-- Functoriality of Cauchy convolution under ring homomorphisms. -/
theorem pelFJMul_map {g : ℕ} {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F G : PelFJSeries g A) : (pelFJMul F G).map φ = pelFJMul (F.map φ) (G.map φ) :=
  PelFJSeries.ext fun _ => by simp [pelFJMul, map_sum, map_mul]

/-- PSD-supported Fourier--Jacobi series are closed under addition. -/
theorem isPosSemidefSupported_add {g : ℕ} {M : Type*} [AddCommGroup M]
    {F G : PelFJSeries g M} (hF : IsPosSemidefSupported F) (hG : IsPosSemidefSupported G) :
    IsPosSemidefSupported (F + G) := fun β hβ => by
  by_cases h1 : F.coeff β = 0
  · exact hG β fun h2 => hβ (by simp [h1, h2])
  · exact hF β h1

/-- PSD support is preserved by any zero-preserving coefficient map. -/
theorem isPosSemidefSupported_map {g : ℕ} {M₁ M₂ : Type*} [Zero M₁] [Zero M₂]
    {φ : M₁ → M₂} (hφ0 : φ 0 = 0) {F : PelFJSeries g M₁}
    (hF : IsPosSemidefSupported F) : IsPosSemidefSupported (F.map φ) := fun β hβ =>
  hF β fun h0 => hβ (by simp [h0, hφ0])

end FJSeriesAlgebra

/-! ### Section 3: Connected-Component Formal Boundary Injectivity & Cusp Principle -/

section BoundaryKrullInjectivity

variable {R₀ K ι : Type*} [CommRing R₀] [Field K] [Algebra R₀ K]

/-- Predicate that a compact section `s` vanishes modulo `(boundaryIdeal i₀) ^ n` on chart `i₀`. -/
@[expose] def VanishesModBoundaryPow {r : ℕ} (C : ToroidalBundleCover R₀ K ι r)
    (i₀ : ι) (s : SectionSpace (compactSections C)) (n : ℕ) : Prop :=
  ∀ a : Fin r,
    (⟨s.toSubtype.val i₀ a, s.toSubtype.property.1 i₀ a⟩ : C.chart i₀) ∈ C.boundaryIdeal i₀ ^ n
/-- **Formal Boundary Expansion Injectivity (Krull Intersection)**: a compact section vanishing
to all formal orders along one proper boundary chart `i₀` vanishes identically everywhere. -/
theorem compactSection_eq_zero_of_vanishes_all_boundary_pows {r : ℕ}
    {C : ToroidalBundleCover R₀ K ι r} (hnorm : IsNormalNoetherianCover C)
    {i₀ : ι} (hproper : C.boundaryIdeal i₀ ≠ ⊤) {s : SectionSpace (compactSections C)}
    (hvan : ∀ n : ℕ, VanishesModBoundaryPow C i₀ s n) : s = 0 := by
  let _ : IsNoetherianRing (C.chart i₀) := (hnorm i₀).1
  have hchart_zero : ∀ a : Fin r, s.toSubtype.val i₀ a = 0 := fun a => by
    let x : C.chart i₀ := ⟨s.toSubtype.val i₀ a, s.toSubtype.property.1 i₀ a⟩
    have hmem : x ∈ ⨅ n : ℕ, C.boundaryIdeal i₀ ^ n := Ideal.mem_iInf.mpr fun n => hvan n a
    rw [Ideal.iInf_pow_eq_bot_of_isDomain (C.boundaryIdeal i₀) hproper] at hmem
    exact congrArg Subtype.val (Ideal.mem_bot.mp hmem)
  have hopen : (⟨⟨s.toSubtype.val, compactSections_le_openSections C s.toSubtype.property⟩⟩ :
      SectionSpace (openSections C)) = 0 :=
    openSections_eq_of_chart_eq i₀ (funext hchart_zero)
  exact SectionSpace.ext (Subtype.ext (congrArg (fun u => u.toSubtype.val) hopen))
/-- Two compact sections agreeing to all orders along one proper boundary chart are equal. -/
theorem compactSection_eq_of_same_formal_expansion {r : ℕ} {C : ToroidalBundleCover R₀ K ι r}
    (hnorm : IsNormalNoetherianCover C) {i₀ : ι} (hproper : C.boundaryIdeal i₀ ≠ ⊤)
    {s₁ s₂ : SectionSpace (compactSections C)}
    (hvan : ∀ n : ℕ, VanishesModBoundaryPow C i₀ (s₁ - s₂) n) : s₁ = s₂ :=
  sub_eq_zero.mp (compactSection_eq_zero_of_vanishes_all_boundary_pows hnorm hproper hvan)
/-- **Combined Koecher + Formal Boundary Injectivity** on a codimension-`≥ 2` compactification
cover (such as `M^min`, distinct from codimension-`1` toroidal boundary divisors `∂M̄_Σ`). -/
theorem openSection_eq_zero_of_formal_boundary_vanishing_codimGeTwo {r : ℕ}
    {C : ToroidalBundleCover R₀ K ι r} (hnorm : IsNormalNoetherianCover C)
    (hcodim : HasBoundaryCodimGeTwo C) {i₀ : ι} (hproper : C.boundaryIdeal i₀ ≠ ⊤)
    {t : SectionSpace (openSections C)} (hvan : ∀ n : ℕ,
      VanishesModBoundaryPow C i₀ ((koecherRestrictionEquiv C hnorm hcodim).symm t) n) :
    t = 0 := by
  have hs0 := compactSection_eq_zero_of_vanishes_all_boundary_pows hnorm hproper hvan
  simpa using congrArg (koecherRestrictionEquiv C hnorm hcodim) hs0

end BoundaryKrullInjectivity
/-- Multi-component toroidal boundary cusp atlas for Fourier--Jacobi expansions. -/
structure ToroidalCuspAtlas (R V Comp Cusp : Type*) (g : ℕ) (M : Type*)
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] where
  /-- Connected component to which each boundary cusp belongs. -/
  compOf : Cusp → Comp
  /-- Chosen representative boundary cusp on each connected component. -/
  repCusp : Comp → Cusp
  /-- `R`-linear Fourier--Jacobi expansion map at each boundary cusp. -/
  fjAt : Cusp → V →ₗ[R] PelFJSeries g M
section CuspAtlasTheory
variable {R V Comp Cusp M : Type*} {g : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
/-- Combined Fourier--Jacobi expansion at the chosen representative cusp of every component. -/
@[expose] def ToroidalCuspAtlas.repExpansion (S : ToroidalCuspAtlas R V Comp Cusp g M) :
    V →ₗ[R] (Comp → PelFJSeries g M) := LinearMap.pi fun c => S.fjAt (S.repCusp c)
@[simp] theorem ToroidalCuspAtlas.repExpansion_apply (S : ToroidalCuspAtlas R V Comp Cusp g M)
    (f : V) (c : Comp) : S.repExpansion f c = S.fjAt (S.repCusp c) f := rfl
/-- Combined Fourier--Jacobi expansion simultaneously at all boundary cusps. -/
@[expose] def ToroidalCuspAtlas.allCuspExpansion (S : ToroidalCuspAtlas R V Comp Cusp g M) :
    V →ₗ[R] (Cusp → PelFJSeries g M) := LinearMap.pi fun ι => S.fjAt ι
@[simp] theorem ToroidalCuspAtlas.allCuspExpansion_apply (S : ToroidalCuspAtlas R V Comp Cusp g M)
    (f : V) (ι : Cusp) : S.allCuspExpansion f ι = S.fjAt ι f := rfl
/-- Predicate that `repCusp c` lies on connected component `c` for every `c`. -/
@[expose] def HasComponentRepCusps (S : ToroidalCuspAtlas R V Comp Cusp g M) : Prop :=
  ∀ c : Comp, S.compOf (S.repCusp c) = c
/-- Connected-component injectivity: one representative cusp per component detects sections. -/
@[expose] def IsComponentInjective (S : ToroidalCuspAtlas R V Comp Cusp g M) : Prop :=
  Function.Injective S.repExpansion
/-- Predicate that every cusp expansion of every section is PSD-supported. -/
@[expose] def IsCuspPsdSupported (S : ToroidalCuspAtlas R V Comp Cusp g M) : Prop :=
  ∀ (ι : Cusp) (f : V), IsPosSemidefSupported (S.fjAt ι f)
/-- Connected-component kernel invariance: cusps on the same component share vanishing kernels. -/
@[expose] def IsComponentDetermined (S : ToroidalCuspAtlas R V Comp Cusp g M) : Prop :=
  ∀ ι₁ ι₂ : Cusp, S.compOf ι₁ = S.compOf ι₂ → LinearMap.ker (S.fjAt ι₁) = LinearMap.ker (S.fjAt ι₂)

/-- **Independence of Representative Cusp Choice**: when cusps on the same connected component
share kernels (`IsComponentDetermined`), injectivity at `repCusp` transfers to EVERY section
`rep' : Comp → Cusp` selecting one cusp per connected component (`compOf (rep' c) = c`). -/
theorem isComponentInjective_of_any_cusp_section {S : ToroidalCuspAtlas R V Comp Cusp g M}
    (hrep : HasComponentRepCusps S) (hdet : IsComponentDetermined S)
    (hinj : IsComponentInjective S) (rep' : Comp → Cusp)
    (hrep' : ∀ c : Comp, S.compOf (rep' c) = c) :
    Function.Injective (LinearMap.pi fun c => S.fjAt (rep' c)) :=
  (injective_iff_map_eq_zero _).mpr fun f hf =>
    (injective_iff_map_eq_zero S.repExpansion).mp hinj f (funext fun c => by
      have hker : LinearMap.ker (S.fjAt (S.repCusp c)) = LinearMap.ker (S.fjAt (rep' c)) :=
        hdet (S.repCusp c) (rep' c) ((hrep c).trans (hrep' c).symm)
      exact LinearMap.mem_ker.mp (hker.symm ▸ (congrFun hf c : f ∈ (S.fjAt (rep' c)).ker)))
/-- Injectivity at one cusp per component implies injectivity of the full multi-cusp map. -/
theorem allCuspExpansion_injective_of_componentInjective
    {S : ToroidalCuspAtlas R V Comp Cusp g M} (hinj : IsComponentInjective S) :
    Function.Injective S.allCuspExpansion := fun _ _ h =>
  hinj (funext fun c => congrFun h (S.repCusp c))
/-- **Connected-Component Determination Principle**: equality of Fourier--Jacobi coefficients at
one representative cusp per component forces global equality and equality at all cusps. -/
theorem eq_of_repCusp_fj_eq {S : ToroidalCuspAtlas R V Comp Cusp g M}
    (hinj : IsComponentInjective S) {f₁ f₂ : V}
    (hcoeff : ∀ (c : Comp) (β : Matrix (Fin g) (Fin g) ℤ),
      (S.fjAt (S.repCusp c) f₁).coeff β = (S.fjAt (S.repCusp c) f₂).coeff β) :
    f₁ = f₂ ∧ ∀ ι : Cusp, S.fjAt ι f₁ = S.fjAt ι f₂ := by
  have heq : f₁ = f₂ := hinj (funext fun c => PelFJSeries.ext fun β => hcoeff c β)
  exact ⟨heq, fun _ => by rw [heq]⟩
/-- Direct-product construction of a component-injective `ToroidalCuspAtlas`. -/
theorem componentInjective_of_pi_components
    {Vcomp : Comp → Type*} [∀ c, AddCommGroup (Vcomp c)] [∀ c, Module R (Vcomp c)]
    (fjComp : ∀ c : Comp, Vcomp c →ₗ[R] PelFJSeries g M)
    (hinjComp : ∀ c : Comp, Function.Injective (fjComp c)) :
    IsComponentInjective
      ({ compOf := id, repCusp := id, fjAt := fun c => (fjComp c).comp (LinearMap.proj c) } :
        ToroidalCuspAtlas R (∀ c, Vcomp c) Comp Comp g M) := fun _ _ h =>
  funext fun c => hinjComp c (congrFun h c)

/-- **Toroidal Cover to Cusp-Atlas Injectivity Bridge**:
If vanishing of the cusp expansion at `repCusp c` forces vanishing to all orders along a proper
boundary chart `i₀ c` on each component cover `C c`, then `S` is component-injective. -/
theorem componentInjective_of_toroidalCover_krull
    {K : Type*} [Field K] [Algebra R K] {ιc : Comp → Type*} {r : ℕ}
    (C : ∀ c : Comp, ToroidalBundleCover R K (ιc c) r)
    (hnorm : ∀ c, IsNormalNoetherianCover (C c))
    (i₀ : ∀ c : Comp, ιc c)
    (hproper : ∀ c, (C c).boundaryIdeal (i₀ c) ≠ ⊤)
    (S : ToroidalCuspAtlas R (∀ c, SectionSpace (compactSections (C c))) Comp Cusp g M)
    (hformal : ∀ (f : ∀ c, SectionSpace (compactSections (C c))) (c : Comp),
      S.fjAt (S.repCusp c) f = 0 → ∀ n : ℕ, VanishesModBoundaryPow (C c) (i₀ c) (f c) n) :
    IsComponentInjective S :=
  (injective_iff_map_eq_zero S.repExpansion).mpr fun f hf =>
    funext fun c => compactSection_eq_zero_of_vanishes_all_boundary_pows
      (hnorm c) (hproper c) (hformal f c (congrFun hf c))

end CuspAtlasTheory

/-! ### Section 4: Arithmetic Fourier--Jacobi Integrality Principle over `𝓞 K[1/N]` -/

section ArithmeticIntegralityPrinciple

private theorem exists_uniformizer_multiplier {A : Type*} [CommRing A] [IsDedekindDomain A]
    (p : IsDedekindDomain.HeightOneSpectrum A) :
    ∃ π t : A, p.intValuation π = WithZero.exp (-1 : ℤ) ∧ π ≠ 0 ∧ t ∉ p.asIdeal ∧
      ∀ a ∈ p.asIdeal, ∃ q : A, t * a = π * q := by
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  have hπ0 : π ≠ 0 := fun h0 => WithZero.coe_ne_zero (by rw [h0, map_zero] at hπ; exact hπ.symm)
  have hπ_mem : π ∈ p.asIdeal := by
    rw [← p.intValuation_lt_one_iff_mem, hπ]; exact WithZero.exp_lt_exp.mpr (by decide)
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem p.asIdeal).2 hπ_mem)
  have hL_not_le : ¬ L ≤ p.asIdeal := fun hle => by
    have hπ2 : π ∈ p.asIdeal ^ 2 :=
      (by rw [hL, sq]; exact Ideal.mul_mono_right hle : Ideal.span ({π} : Set A) ≤ p.asIdeal ^ 2)
        (Ideal.subset_span (Set.mem_singleton π))
    have hle2 := (p.intValuation_le_pow_iff_mem π 2).2 hπ2
    rw [hπ, WithZero.exp_le_exp] at hle2; norm_num at hle2
  have hex : ∃ t ∈ L, t ∉ p.asIdeal := by by_contra h; push Not at h; exact hL_not_le h
  obtain ⟨t, htL, htp⟩ := hex
  refine ⟨π, t, hπ, hπ0, htp, fun a ha => ?_⟩
  exact Ideal.mem_span_singleton.mp (by rw [hL, mul_comm]; exact Ideal.mul_mem_mul htL ha)

section DedekindIntegrality

variable {A K V_K M_K Comp Cusp : Type*} {g : ℕ}
variable [CommRing A] [Field K]
variable [AddCommGroup V_K] [Module K V_K] [Module A V_K]
variable [AddCommGroup M_K] [Module K M_K] [Module A M_K]

/-- Mod-`p` injectivity predicate on an `A`-lattice `V_A ⊆ V_K` with target lattice `M_A ⊆ M_K`. -/
@[expose] def IsModPrimeInjective (S : ToroidalCuspAtlas K V_K Comp Cusp g M_K)
    (V_A : Submodule A V_K) (M_A : Submodule A M_K) (p : Ideal A) : Prop :=
  ∀ f ∈ V_A, (∀ (c : Comp) (β : Matrix (Fin g) (Fin g) ℤ),
      (S.fjAt (S.repCusp c) f).coeff β ∈ p • M_A) → f ∈ p • V_A

/-- Quotient-map characterization of `IsModPrimeInjective`. -/
theorem isModPrimeInjective_iff_quotient_injective (S : ToroidalCuspAtlas K V_K Comp Cusp g M_K)
    (V_A : Submodule A V_K) (M_A : Submodule A M_K) (p : Ideal A) :
    IsModPrimeInjective S V_A M_A p ↔
      ∀ f₁ ∈ V_A, ∀ f₂ ∈ V_A,
        (∀ (c : Comp) (β : Matrix (Fin g) (Fin g) ℤ),
          (S.fjAt (S.repCusp c) f₁).coeff β - (S.fjAt (S.repCusp c) f₂).coeff β ∈ p • M_A) →
        f₁ - f₂ ∈ p • V_A :=
  ⟨fun hinj f₁ hf₁ f₂ hf₂ hdiff => hinj (f₁ - f₂) (V_A.sub_mem hf₁ hf₂) fun c β => by
      simpa [map_sub] using hdiff c β,
   fun h f hf hcoeff => by simpa using h f hf 0 V_A.zero_mem (by simpa using hcoeff)⟩

variable [Algebra A K] [IsScalarTower A K V_K] [IsScalarTower A K M_K]

/-- **Arithmetic Fourier--Jacobi Integrality Principle (General Dedekind Domain)**:
Over any Dedekind domain `A` with fraction field `K`, if `V_A ⊆ V_K` spans `V_K`, `S` preserves
`A`-integrality, and `IsModPrimeInjective` holds at every height-one prime `p`, then `f ∈ V_A`
iff every representative-cusp coefficient lies in `M_A`, iff every cusp coefficient does. -/
theorem fj_integrality_principle_dedekind [IsDedekindDomain A] [IsFractionRing A K]
    (S : ToroidalCuspAtlas K V_K Comp Cusp g M_K) (V_A : Submodule A V_K) (M_A : Submodule A M_K)
    (hspan : ∀ f : V_K, ∃ d : A, d ≠ 0 ∧ d • f ∈ V_A)
    (hpres : ∀ f ∈ V_A, ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ), (S.fjAt ι f).coeff β ∈ M_A)
    (hmod : ∀ p : IsDedekindDomain.HeightOneSpectrum A, IsModPrimeInjective S V_A M_A p.asIdeal)
    (f : V_K) :
    (f ∈ V_A ↔ ∀ c β, (S.fjAt (S.repCusp c) f).coeff β ∈ M_A) ∧
    (f ∈ V_A ↔ ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ), (S.fjAt ι f).coeff β ∈ M_A) := by
  have hmain : (∀ (c : Comp) (β : Matrix (Fin g) (Fin g) ℤ),
      (S.fjAt (S.repCusp c) f).coeff β ∈ M_A) → f ∈ V_A := fun hcoeff => by
    let I : Ideal A :=
      { carrier := {s : A | s • f ∈ V_A}
        add_mem' := fun ha hb => by change _ • f ∈ V_A; rw [add_smul]; exact V_A.add_mem ha hb
        zero_mem' := by change (0 : A) • f ∈ V_A; simp
        smul_mem' := fun c _ hx => by
          change _ • f ∈ V_A; rw [smul_eq_mul, mul_smul]; exact V_A.smul_mem c hx }
    suffices htop : I = ⊤ by simpa [I] using (htop ▸ trivial : (1 : A) ∈ I)
    by_contra hne_top
    obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne_top
    obtain ⟨d, hd0, hd_mem⟩ := hspan f
    let p : IsDedekindDomain.HeightOneSpectrum A :=
      ⟨m, hm_max.isPrime, fun hbot => hd0 (Ideal.mem_bot.mp (hbot ▸ hIm hd_mem))⟩
    obtain ⟨π, t, hπ_val, hπ0, ht_not_mem, ht_mul⟩ := exists_uniformizer_multiplier p
    have ht_val := (p.intValuation_eq_one_iff_mem_primeCompl t).2 ht_not_mem
    have hsmul_div : ∀ w ∈ p.asIdeal • V_A, ∃ v ∈ V_A, t • w = π • v := fun w hw =>
      Submodule.smul_induction_on hw
        (fun a ha u hu => by obtain ⟨q, hq⟩ := ht_mul a ha
                             exact ⟨q • u, V_A.smul_mem q hu, by rw [← mul_smul, hq, mul_smul]⟩)
        (fun _ _ ⟨vx, hvx, hx⟩ ⟨vy, hvy, hy⟩ =>
          ⟨vx + vy, V_A.add_mem hvx hvy, by rw [smul_add, hx, hy, smul_add]⟩)
    have hdesc : ∀ k : ℕ, ∀ x ∈ I, x ≠ 0 →
        p.intValuation x = WithZero.exp (-(k : ℤ)) → False := fun k => by
      induction k with
      | zero =>
        intro x hxI _ hx_val
        exact (by rw [← p.intValuation_lt_one_iff_mem, hx_val]; simp : x ∉ p.asIdeal) (hIm hxI)
      | succ k ih =>
        intro x hxI _ hx_val
        have hx_p : x ∈ p.asIdeal := by
          rw [← p.intValuation_lt_one_iff_mem, hx_val]; exact WithZero.exp_lt_exp.mpr (by omega)
        have hxf_p : x • f ∈ p.asIdeal • V_A := hmod p (x • f) hxI fun c β => by
          rw [show (S.fjAt (S.repCusp c) (x • f)).coeff β =
              x • (S.fjAt (S.repCusp c) f).coeff β by
            rw [← algebraMap_smul K x f, map_smul, PelFJSeries.smul_coeff, algebraMap_smul]]
          exact Submodule.smul_mem_smul hx_p (hcoeff c β)
        obtain ⟨v, hvA, htv⟩ := hsmul_div (x • f) hxf_p
        obtain ⟨z, hz⟩ := ht_mul x hx_p
        have hπK : algebraMap A K π ≠ 0 := fun h0 =>
          hπ0 (IsFractionRing.injective A K (by simpa using h0))
        have hzf : z • f = v := smul_right_injective V_K hπK (by
          have hπz : π • (z • f) = π • v := by rw [← mul_smul, ← hz, mul_smul, htv]
          simpa [algebraMap_smul] using hπz)
        have hz_val : p.intValuation z = WithZero.exp (-(k : ℤ)) := by
          have hmul := congrArg p.intValuation hz
          rw [map_mul, map_mul, ht_val, one_mul, hx_val, hπ_val,
            show WithZero.exp (-((k + 1 : ℕ) : ℤ)) =
              WithZero.exp (-1 : ℤ) * WithZero.exp (-(k : ℤ)) by
              rw [← WithZero.exp_add]; congr 1; push_cast; ring] at hmul
          exact mul_left_cancel₀ WithZero.coe_ne_zero hmul.symm
        exact ih z (by change z • f ∈ V_A; rw [hzf]; exact hvA)
          (fun h0 => WithZero.coe_ne_zero (by rw [h0, map_zero] at hz_val; exact hz_val.symm))
          hz_val
    exact hdesc _ d hd_mem hd0 (p.intValuation_if_neg hd0)
  exact ⟨⟨fun hf c β => hpres f hf (S.repCusp c) β, hmain⟩,
    ⟨fun hf ι β => hpres f hf ι β, fun hall => hmain fun c β => hall (S.repCusp c) β⟩⟩

/-- **Unimodular Sampling Criterion for Mod-`p` Injectivity** on a free `A`-span of a finite
`K`-basis `b`. -/
theorem modPrime_injective_of_unit_det_sampling {n : ℕ}
    (hinjA : Function.Injective (algebraMap A K))
    (S : ToroidalCuspAtlas K V_K Comp Cusp g K) (b : Module.Basis (Fin n) K V_K)
    (cIdx : Fin n → Comp) (βIdx : Fin n → Matrix (Fin g) (Fin g) ℤ) (T : Matrix (Fin n) (Fin n) A)
    (hT : ∀ j i, (S.fjAt (S.repCusp (cIdx j)) (b i)).coeff (βIdx j) = algebraMap A K (T j i))
    (hunit : IsUnit T.det) (p : Ideal A) :
    IsModPrimeInjective S (Submodule.span A (Set.range b)) (1 : Submodule A K) p := by
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hunit
  intro f hf hcoeff
  rw [Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨a, rfl⟩ := hf
  have hval_p : ∀ j : Fin n, (T.mulVec a) j ∈ p := fun j => by
    have hj := hcoeff (cIdx j) (βIdx j)
    have heval : (S.fjAt (S.repCusp (cIdx j)) (∑ i : Fin n, a i • b i)).coeff (βIdx j) =
        algebraMap A K ((T.mulVec a) j) := by
      rw [← PelFJSeries.coeffLinear_apply (R := K), map_sum, map_sum,
        Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PelFJSeries.coeffLinear_apply, ← algebraMap_smul K (a i) (b i), map_smul,
        PelFJSeries.smul_coeff, hT j i, smul_eq_mul, map_mul, mul_comm]
    rw [heval] at hj
    have hsmul : ∀ y ∈ p • (1 : Submodule A K), ∃ r ∈ p, y = algebraMap A K r := fun y hy =>
      Submodule.smul_induction_on hy
        (fun r hr u hu => by obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hu
                             exact ⟨r * c, p.mul_mem_right c hr, by rw [Algebra.smul_def, map_mul]⟩)
        (fun _ _ ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩ =>
          ⟨r₁ + r₂, p.add_mem hr₁ hr₂, by rw [h1, h2, map_add]⟩)
    obtain ⟨r, hrp, hr_eq⟩ := hsmul _ hj; exact hinjA hr_eq ▸ hrp
  have ha_p : ∀ i : Fin n, a i ∈ p := fun i => by
    rw [show a = T⁻¹.mulVec (T.mulVec a) by rw [Matrix.mulVec_mulVec, hTinv, Matrix.one_mulVec]]
    change ∑ j : Fin n, T⁻¹ i j * (T.mulVec a) j ∈ p
    exact p.sum_mem fun j _ => p.mul_mem_left (T⁻¹ i j) (hval_p j)
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (ha_p i) (Submodule.subset_span (Set.mem_range_self i))

end DedekindIntegrality

/-- **Arithmetic Fourier--Jacobi Integrality Principle over `R[1/N]`**. -/
theorem fj_integrality_principle_away {R K V_K M_K Comp Cusp : Type*} {g : ℕ}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {N : R} (hN : N ≠ 0) [AddCommGroup V_K] [Module K V_K] [AddCommGroup M_K] [Module K M_K]
    (S : ToroidalCuspAtlas K V_K Comp Cusp g M_K)
    (V_A : Submodule (integralAway R K N) V_K) (M_A : Submodule (integralAway R K N) M_K)
    (hspan : ∀ f : V_K, ∃ d : integralAway R K N, d ≠ 0 ∧ d • f ∈ V_A)
    (hpres : ∀ f ∈ V_A, ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ), (S.fjAt ι f).coeff β ∈ M_A)
    (hmod : ∀ p : IsDedekindDomain.HeightOneSpectrum (integralAway R K N),
      IsModPrimeInjective S V_A M_A p.asIdeal) (f : V_K) :
    (f ∈ V_A ↔ ∀ c β, (S.fjAt (S.repCusp c) f).coeff β ∈ M_A) ∧
    (f ∈ V_A ↔ ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ), (S.fjAt ι f).coeff β ∈ M_A) := by
  let _ : IsDedekindDomain (integralAway R K N) := isDedekindDomain_integralAway hN
  let _ : IsFractionRing (integralAway R K N) K := isFractionRing_integralAway
  exact fj_integrality_principle_dedekind S V_A M_A hspan hpres hmod f

/-- **Arithmetic Fourier--Jacobi Integrality Principle over `𝓞 K[1/N]` (Scalar Coefficients)**. -/
theorem fj_integrality_principle_numberField {K V_K Comp Cusp : Type*} {g : ℕ}
    [Field K] [NumberField K] {N : ℕ} (hN : N ≠ 0) [AddCommGroup V_K] [Module K V_K]
    (S : ToroidalCuspAtlas K V_K Comp Cusp g K) (V_A : Submodule (numberFieldIntegralAway K N) V_K)
    (hspan : ∀ f : V_K, ∃ d : numberFieldIntegralAway K N, d ≠ 0 ∧ d • f ∈ V_A)
    (hpres : ∀ f ∈ V_A, ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ),
      (S.fjAt ι f).coeff β ∈ numberFieldIntegralAway K N)
    (hmod : ∀ p : IsDedekindDomain.HeightOneSpectrum (numberFieldIntegralAway K N),
      IsModPrimeInjective S V_A (1 : Submodule (numberFieldIntegralAway K N) K) p.asIdeal)
    (f : V_K) :
    (f ∈ V_A ↔ ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ),
      (S.fjAt ι f).coeff β ∈ numberFieldIntegralAway K N) ∧
    (f ∈ V_A ↔ ∀ (c : Comp) (β : Matrix (Fin g) (Fin g) ℤ)
      (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      (N : 𝓞 K) ∉ v.asIdeal → v.valuation K ((S.fjAt (S.repCusp c) f).coeff β) ≤ 1) := by
  have hmem1 : ∀ x : K, x ∈ (1 : Submodule (numberFieldIntegralAway K N) K) ↔
      x ∈ numberFieldIntegralAway K N := fun x =>
    ⟨fun h => by obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mem_one.mp h; exact hy,
     fun hx => Submodule.mem_one.mpr ⟨⟨x, hx⟩, rfl⟩⟩
  have hbase := fj_integrality_principle_away (R := 𝓞 K) (K := K) (Nat.cast_ne_zero.mpr hN) S V_A
    (1 : Submodule (numberFieldIntegralAway K N) K) hspan
    (fun u hu ι β => (hmem1 _).mpr (hpres u hu ι β)) hmod f
  refine ⟨hbase.2.trans (forall₂_congr fun _ _ => hmem1 _),
    hbase.1.trans (forall₂_congr fun _ _ =>
      (hmem1 _).trans mem_numberFieldIntegralAway_iff_valuation_le_one)⟩

end ArithmeticIntegralityPrinciple

/-! ### Section 5: Base-Change and Hecke Action Compatibility -/

section BaseChangeAndHecke

/-- Base change of a `ToroidalCuspAtlas` along an `R`-algebra `S`. -/
@[expose] noncomputable def baseChangeCuspAtlas {R V Comp Cusp M : Type*} {g : ℕ}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
    (S_sys : ToroidalCuspAtlas R V Comp Cusp g M) (S : Type*) [CommRing S] [Algebra R S] :
    ToroidalCuspAtlas S (S ⊗[R] V) Comp Cusp g (S ⊗[R] M) where
  compOf := S_sys.compOf
  repCusp := S_sys.repCusp
  fjAt ι :=
    { toFun := fun x =>
        ⟨fun β => ((PelFJSeries.coeffLinear (R := R) β).comp (S_sys.fjAt ι)).baseChange S x⟩
      map_add' := fun x y => PelFJSeries.ext fun _ => map_add _ x y
      map_smul' := fun s x => PelFJSeries.ext fun _ => map_smul _ s x }

section BaseChangeSection

variable {R V Comp Cusp M S : Type*} {g : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
variable [CommRing S] [Algebra R S]

@[simp] theorem baseChangeCuspAtlas_tmul (S_sys : ToroidalCuspAtlas R V Comp Cusp g M)
    (ι : Cusp) (s : S) (f : V) (β : Matrix (Fin g) (Fin g) ℤ) :
    ((baseChangeCuspAtlas S_sys S).fjAt ι (s ⊗ₜ[R] f)).coeff β =
      s ⊗ₜ[R] (S_sys.fjAt ι f).coeff β := rfl

/-- Base change preserves PSD support of all Fourier--Jacobi expansions. -/
theorem baseChangeCuspAtlas_isCuspPsdSupported
    {S_sys : ToroidalCuspAtlas R V Comp Cusp g M} (hpsd : IsCuspPsdSupported S_sys) :
    IsCuspPsdSupported (baseChangeCuspAtlas S_sys S) := fun ι x => by
  induction x using TensorProduct.inductionOn with
  | tmul s f =>
    intro β hβ; rw [baseChangeCuspAtlas_tmul] at hβ; exact hpsd ι f β fun h0 => hβ (by simp [h0])
  | add _ _ hx hy => rw [map_add]; exact isPosSemidefSupported_add hx hy

/-- **Flat Base-Change Injectivity Preservation**: flat base change preserves componentwise
injectivity whenever sections are detected by a finite set `F` of `(c, β)` pairs. -/
theorem isComponentInjective_baseChange_of_flat_of_finite_detect [Module.Flat R S]
    (S_sys : ToroidalCuspAtlas R V Comp Cusp g M)
    (F : Finset (Comp × Matrix (Fin g) (Fin g) ℤ))
    (hdet : ∀ f : V,
      (∀ idx ∈ F, (S_sys.fjAt (S_sys.repCusp idx.1) f).coeff idx.2 = 0) → f = 0) :
    IsComponentInjective (baseChangeCuspAtlas S_sys S) := by
  classical
  let evalF : V →ₗ[R] (F → M) := LinearMap.pi fun idx =>
    (PelFJSeries.coeffLinear (R := R) idx.1.2).comp (S_sys.fjAt (S_sys.repCusp idx.1.1))
  have hbc_inj : Function.Injective (evalF.baseChange S) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap evalF
      ((injective_iff_map_eq_zero evalF).mpr fun f hf =>
        hdet f fun idx hidx => congrFun hf ⟨idx, hidx⟩)
  let piEquiv := TensorProduct.piRight R S S (fun _ : F => M)
  have hcomp_eq : ∀ (x : S ⊗[R] V) (idx : F),
      piEquiv (evalF.baseChange S x) idx =
        ((baseChangeCuspAtlas S_sys S).fjAt (S_sys.repCusp idx.1.1) x).coeff idx.1.2 := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => intro _; rfl
    | add _ _ hx hy => intro idx; simp [hx idx, hy idx]
  exact (injective_iff_map_eq_zero (baseChangeCuspAtlas S_sys S).repExpansion).mpr fun x hx =>
    hbc_inj (by
      rw [map_zero]
      exact piEquiv.injective (by
        rw [map_zero]; funext idx; rw [hcomp_eq x idx]
        exact congrArg (fun F => F.coeff idx.1.2) (congrFun hx idx.1.1)))

/-- **Localization Base-Change Injectivity Preservation**: any localization where `m ↦ 1 ⊗ₜ m`
is injective on `M` preserves componentwise injectivity without finiteness hypotheses. -/
theorem isComponentInjective_localization (M_sub : Submonoid R) [IsLocalization M_sub S]
    {S_sys : ToroidalCuspAtlas R V Comp Cusp g M} (hinj : IsComponentInjective S_sys)
    (hM_inj : Function.Injective (fun m : M => (1 : S) ⊗ₜ[R] m)) :
    IsComponentInjective (baseChangeCuspAtlas S_sys S) := by
  have hexists_frac : ∀ x : S ⊗[R] V,
      ∃ (s : M_sub) (v : V), x = (IsLocalization.mk' S (1 : R) s) ⊗ₜ[R] v := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M_sub a
      have ha : a = algebraMap R S r * IsLocalization.mk' S 1 s :=
        (IsLocalization.map_units S s).mul_right_cancel (by
          rw [hrs, mul_assoc, IsLocalization.mk'_spec S 1 s, map_one, mul_one])
      exact ⟨s, r • v, by rw [ha, ← Algebra.smul_def, TensorProduct.smul_tmul]⟩
    | add _ _ hx hy =>
      obtain ⟨s₁, v₁, rfl⟩ := hx; obtain ⟨s₂, v₂, rfl⟩ := hy
      have hmk : ∀ a b : M_sub,
          algebraMap R S b * IsLocalization.mk' S (1 : R) (a * b) =
            IsLocalization.mk' S (1 : R) a := fun a b =>
        (IsLocalization.map_units S (a * b)).mul_right_cancel (by
          rw [mul_assoc, IsLocalization.mk'_spec S 1 (a * b), map_one, mul_one,
            Submonoid.coe_mul, map_mul, ← mul_assoc, IsLocalization.mk'_spec S 1 a,
            map_one, one_mul])
      refine ⟨s₁ * s₂, (s₂ : R) • v₁ + (s₁ : R) • v₂, ?_⟩
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, Algebra.smul_def, hmk s₁ s₂,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm s₁ s₂, hmk s₂ s₁]
  refine (injective_iff_map_eq_zero (baseChangeCuspAtlas S_sys S).repExpansion).mpr fun x hx => ?_
  obtain ⟨s, v, rfl⟩ := hexists_frac x
  have hv0 : v = 0 := hinj (funext fun c => PelFJSeries.ext fun β => by
    have hcoeff0 : ((baseChangeCuspAtlas S_sys S).fjAt (S_sys.repCusp c)
        ((IsLocalization.mk' S (1 : R) s) ⊗ₜ[R] v)).coeff β = 0 :=
      congrArg (fun F => F.coeff β) (congrFun hx c)
    rw [baseChangeCuspAtlas_tmul] at hcoeff0
    have hmul : (algebraMap R S s) • ((IsLocalization.mk' S (1 : R) s) ⊗ₜ[R]
        (S_sys.fjAt (S_sys.repCusp c) v).coeff β) = 0 := by rw [hcoeff0, smul_zero]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, IsLocalization.mk'_spec S 1 s,
      map_one] at hmul
    exact hM_inj (by simpa using hmul))
  simp [hv0]

end BaseChangeSection

section HeckeSection

variable {R V Comp Cusp M : Type*} {g : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]

/-- Hecke operator compatibility between `T_V` on sections and `T_FJ` on cusp expansions. -/
@[expose] def IsHeckeCompatible (S_sys : ToroidalCuspAtlas R V Comp Cusp g M) (T_V : V →ₗ[R] V)
    (T_FJ : (Comp → PelFJSeries g M) →ₗ[R] (Comp → PelFJSeries g M)) : Prop :=
  ∀ f : V, S_sys.repExpansion (T_V f) = T_FJ (S_sys.repExpansion f)

/-- The arithmetic `U_p` index-scaling operator `(U_p F).coeff β = F.coeff (p • β)`. -/
@[expose] def PelFJSeries.heckeScale {R' : Type*} [Semiring R'] {g' : ℕ} {M' : Type*}
    [AddCommGroup M'] [Module R' M'] (p : ℕ) : PelFJSeries g' M' →ₗ[R'] PelFJSeries g' M' where
  toFun F := ⟨fun β => F.coeff ((p : ℤ) • β)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem PelFJSeries.heckeScale_coeff {R' : Type*} [Semiring R'] {g' : ℕ} {M' : Type*}
    [AddCommGroup M'] [Module R' M'] (p : ℕ) (F : PelFJSeries g' M')
    (β : Matrix (Fin g') (Fin g') ℤ) :
    (PelFJSeries.heckeScale (R' := R') p F).coeff β = F.coeff ((p : ℤ) • β) := rfl

/-- For `1 ≤ p`, the `U_p` scaling operator preserves PSD support. -/
theorem heckeScale_isPosSemidefSupported {p : ℕ} (hp : 1 ≤ p)
    {F : PelFJSeries g M} (hF : IsPosSemidefSupported F) :
    IsPosSemidefSupported (PelFJSeries.heckeScale (R' := R) p F) := fun β hβ =>
  isPosSemidefIntMatrix_of_nsmul hp (hF ((p : ℤ) • β) hβ)

/-- Multiplicativity of `U_p` scaling operators: `U_p ∘ U_q = U_{p * q}`. -/
theorem heckeScale_mul (p q : ℕ) (F : PelFJSeries g M) :
    PelFJSeries.heckeScale (R' := R) p (PelFJSeries.heckeScale (R' := R) q F) =
      PelFJSeries.heckeScale (R' := R) (p * q) F :=
  PelFJSeries.ext fun β => by
    simp only [PelFJSeries.heckeScale_coeff, smul_smul, Nat.cast_mul, mul_comm]

/-- `U_p` commutes with every `R`-linear coefficient base-change map. -/
theorem heckeScale_comm_mapLinear {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    (p : ℕ) (φ : M →ₗ[R] M₂) (F : PelFJSeries g M) :
    PelFJSeries.mapLinear φ (PelFJSeries.heckeScale (R' := R) p F) =
      PelFJSeries.heckeScale (R' := R) p (PelFJSeries.mapLinear φ F) := rfl

/-- Componentwise injectivity transfers Hecke commutativity from FJ expansions to modular forms. -/
theorem hecke_commute_of_fj_commute {S_sys : ToroidalCuspAtlas R V Comp Cusp g M}
    (hinj : IsComponentInjective S_sys) {T₁ T₂ : V →ₗ[R] V}
    {U₁ U₂ : (Comp → PelFJSeries g M) →ₗ[R] (Comp → PelFJSeries g M)}
    (h₁ : IsHeckeCompatible S_sys T₁ U₁) (h₂ : IsHeckeCompatible S_sys T₂ U₂)
    (hcomm : U₁.comp U₂ = U₂.comp U₁) : T₁.comp T₂ = T₂.comp T₁ :=
  LinearMap.ext fun f => hinj (by
    have hc := congrArg (fun L => L (S_sys.repExpansion f)) hcomm
    simp only [LinearMap.comp_apply] at hc ⊢
    rw [h₁, h₂, hc, ← h₁, ← h₂])

/-- Hecke eigenform detection via Fourier--Jacobi expansions. -/
theorem hecke_eigenform_iff_fj_eigen {S_sys : ToroidalCuspAtlas R V Comp Cusp g M}
    (hinj : IsComponentInjective S_sys) {T_V : V →ₗ[R] V}
    {T_FJ : (Comp → PelFJSeries g M) →ₗ[R] (Comp → PelFJSeries g M)}
    (hcompat : IsHeckeCompatible S_sys T_V T_FJ) (f : V) (lam : R) :
    T_V f = lam • f ↔ T_FJ (S_sys.repExpansion f) = lam • S_sys.repExpansion f :=
  ⟨fun h => by rw [← hcompat f, h, map_smul], fun h => hinj (by rw [hcompat f, h, map_smul])⟩

/-- Base change preserves compatibility with the componentwise `U_p` scaling operator. -/
theorem heckeScale_baseChange_compatible {S : Type*} [CommRing S] [Algebra R S]
    (S_sys : ToroidalCuspAtlas R V Comp Cusp g M) (p : ℕ) {T_V : V →ₗ[R] V}
    (hcompat : IsHeckeCompatible S_sys T_V
      (LinearMap.pi fun c => (PelFJSeries.heckeScale (R' := R) p).comp (LinearMap.proj c))) :
    IsHeckeCompatible (baseChangeCuspAtlas S_sys S) (T_V.baseChange S)
      (LinearMap.pi fun c => (PelFJSeries.heckeScale (R' := S) p).comp (LinearMap.proj c)) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s f =>
    funext c; ext β
    change s ⊗ₜ[R] (S_sys.fjAt (S_sys.repCusp c) (T_V f)).coeff β =
      s ⊗ₜ[R] (S_sys.fjAt (S_sys.repCusp c) f).coeff ((p : ℤ) • β)
    exact congrArg (fun m => s ⊗ₜ[R] m) (congrArg (fun F => F.coeff β) (congrFun (hcompat f) c))
  | add _ _ hx hy =>
    funext c; ext β
    have h1 := congrArg (fun F => F.coeff β) (congrFun hx c)
    have h2 := congrArg (fun F => F.coeff β) (congrFun hy c)
    simp only [map_add, Pi.add_apply, PelFJSeries.add_coeff] at h1 h2 ⊢; rw [h1, h2]

end HeckeSection

/-- **Hecke Invariance of Integral Sections via the Arithmetic FJ Integrality Principle**. -/
theorem hecke_preserves_integral_sections {A K V_K M_K Comp Cusp : Type*} {g : ℕ}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [AddCommGroup V_K] [Module K V_K] [Module A V_K] [IsScalarTower A K V_K]
    [AddCommGroup M_K] [Module K M_K] [Module A M_K] [IsScalarTower A K M_K]
    (S : ToroidalCuspAtlas K V_K Comp Cusp g M_K) (V_A : Submodule A V_K) (M_A : Submodule A M_K)
    (hspan : ∀ f : V_K, ∃ d : A, d ≠ 0 ∧ d • f ∈ V_A)
    (hpres : ∀ f ∈ V_A, ∀ (ι : Cusp) (β : Matrix (Fin g) (Fin g) ℤ), (S.fjAt ι f).coeff β ∈ M_A)
    (hmod : ∀ p : IsDedekindDomain.HeightOneSpectrum A, IsModPrimeInjective S V_A M_A p.asIdeal)
    {T_V : V_K →ₗ[K] V_K} {T_FJ : (Comp → PelFJSeries g M_K) →ₗ[K] (Comp → PelFJSeries g M_K)}
    (hcompat : IsHeckeCompatible S T_V T_FJ)
    (hTFJ_int : ∀ F : Comp → PelFJSeries g M_K,
      (∀ c β, (F c).coeff β ∈ M_A) → ∀ c β, (T_FJ F c).coeff β ∈ M_A)
    {f : V_K} (hf : f ∈ V_A) : T_V f ∈ V_A := by
  rw [(fj_integrality_principle_dedekind S V_A M_A hspan hpres hmod (T_V f)).1]
  intro c β; change (S.repExpansion (T_V f) c).coeff β ∈ M_A; rw [congrFun (hcompat f) c]
  exact hTFJ_int (S.repExpansion f) (fun c' β' => hpres f hf (S.repCusp c') β') c β

/-- **Hecke Eigenvalue Integrality over `R[1/N]`**. -/
theorem hecke_eigenvalue_mem_integralAway {R K V_K Comp Cusp : Type*} {g : ℕ}
    [CommRing R] [Field K] [Algebra R K] (N : R) [AddCommGroup V_K] [Module K V_K]
    (S : ToroidalCuspAtlas K V_K Comp Cusp g K) {T_V : V_K →ₗ[K] V_K}
    {T_FJ : (Comp → PelFJSeries g K) →ₗ[K] (Comp → PelFJSeries g K)}
    (hcompat : IsHeckeCompatible S T_V T_FJ)
    (hTFJ_int : ∀ F : Comp → PelFJSeries g K,
      (∀ c β, (F c).coeff β ∈ integralAway R K N) →
      ∀ c β, (T_FJ F c).coeff β ∈ integralAway R K N)
    {f : V_K} {lam : K} (heig : T_V f = lam • f)
    (hint : ∀ c β, (S.fjAt (S.repCusp c) f).coeff β ∈ integralAway R K N)
    {c₀ : Comp} {β₀ : Matrix (Fin g) (Fin g) ℤ}
    (hnorm : (S.fjAt (S.repCusp c₀) f).coeff β₀ = 1) : lam ∈ integralAway R K N := by
  have hmem := hTFJ_int (S.repExpansion f) hint c₀ β₀
  have heq : (T_FJ (S.repExpansion f) c₀).coeff β₀ = lam := by
    have h1 := congrFun (hcompat f) c₀; rw [heig, map_smul] at h1
    simpa [hnorm] using congrArg (fun F => F.coeff β₀) h1.symm
  rwa [heq] at hmem

/-- **Compatibility of Hecke Operators with the Koecher Extension Isomorphism** on a
codimension-`≥ 2` normal integral compactification cover (e.g., `M^min`). -/
theorem hecke_comm_koecherRestrictionEquiv {R₀ K ι : Type*} {r : ℕ}
    [CommRing R₀] [Field K] [Algebra R₀ K] (C : ToroidalBundleCover R₀ K ι r)
    (hnorm : IsNormalNoetherianCover C) (hcodim : HasBoundaryCodimGeTwo C)
    (T_open : SectionSpace (openSections C) →ₗ[R₀] SectionSpace (openSections C)) :
    ∃! T_compact : SectionSpace (compactSections C) →ₗ[R₀] SectionSpace (compactSections C),
      (koecherRestrictionEquiv C hnorm hcodim).toLinearMap.comp T_compact =
        T_open.comp (koecherRestrictionEquiv C hnorm hcodim).toLinearMap := by
  let e := koecherRestrictionEquiv C hnorm hcodim
  exact ⟨e.symm.toLinearMap.comp (T_open.comp e.toLinearMap), LinearMap.ext fun s => by simp [e],
    fun T' hT' => LinearMap.ext fun s => e.injective (by simpa [e] using congrArg (· s) hT')⟩

end BaseChangeAndHecke

/-! ### Section 6: Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

private theorem one_div_five_not_mem_integralAway_six :
    (1 / 5 : ℚ) ∉ integralAway ℤ ℚ 6 := by
  rintro ⟨k, a, ha⟩
  simp only [eq_intCast, Int.cast_ofNat] at ha
  have h5 : (5 : ℚ) * (a : ℚ) = (6 : ℚ) ^ k := by
    have := congrArg (fun q : ℚ => q * 5) ha; field_simp at this; linarith
  have hZ : (5 : ℤ) * a = (6 : ℤ) ^ k := by exact_mod_cast h5
  have hcop : IsCoprime (5 : ℤ) (6 : ℤ) := ⟨-1, 1, by norm_num⟩
  have h5abs : |(5 : ℤ)| = 1 := Int.isUnit_iff_abs_eq.mp
    ((hcop.pow_right (n := k)).isUnit_of_dvd' dvd_rfl ⟨a, hZ.symm⟩)
  norm_num at h5abs

private theorem one_div_two_mem_integralAway_six : (1 / 2 : ℚ) ∈ integralAway ℤ ℚ 6 :=
  ⟨1, 3, by norm_num⟩
private theorem one_div_three_mem_integralAway_six : (1 / 3 : ℚ) ∈ integralAway ℤ ℚ 6 :=
  ⟨1, 2, by norm_num⟩
private theorem one_div_six_mem_integralAway_six : (1 / 6 : ℚ) ∈ integralAway ℤ ℚ 6 :=
  ⟨1, 1, by norm_num⟩

private theorem siegelTwoGramMatrix_ne_zero : siegelTwoGramMatrix ≠ 0 := fun h0 =>
  (by decide : siegelTwoGramMatrix 0 0 ≠ 0) (congrArg (fun M => M 0 0) h0)

/-- **Concrete Ground Realization 1 (Genus `g = 2` Siegel Fourier--Jacobi Integrality over
`ℤ[1/6]`)**: on a 2-component, 3-cusp (`compOf = ![0, 1, 0]`) genus-2 Siegel cusp atlas over
`ℚ` at level `N = 6`, verifies `ℤ[1/6]` membership/non-membership, componentwise injectivity,
independence of representative cusp choice, PSD support, the Arithmetic FJ Integrality
Principle, Cauchy product closure, and `U_2`-action compatibility. -/
theorem siegelGenusTwo_fj_integrality_realization :
    ((1 / 2 : ℚ) ∈ integralAway ℤ ℚ 6 ∧ (1 / 3 : ℚ) ∈ integralAway ℤ ℚ 6 ∧
     (1 / 5 : ℚ) ∉ integralAway ℤ ℚ 6) ∧
    ∃ (S : ToroidalCuspAtlas ℚ (Fin 2 → ℚ) (Fin 2) (Fin 3) 2 ℚ)
      (V_A : Submodule (integralAway ℤ ℚ 6) (Fin 2 → ℚ)),
      HasComponentRepCusps S ∧ IsComponentDetermined S ∧ IsComponentInjective S ∧
      IsCuspPsdSupported S ∧
      Function.Injective (LinearMap.pi fun c : Fin 2 => S.fjAt ((![2, 1] : Fin 2 → Fin 3) c)) ∧
      (∀ f : Fin 2 → ℚ, f ∈ V_A ↔ ∀ (ι : Fin 3) (β : Matrix (Fin 2) (Fin 2) ℤ),
          (S.fjAt ι f).coeff β ∈ integralAway ℤ ℚ 6) ∧
      ((![1 / 2, 1 / 3] : Fin 2 → ℚ) ∈ V_A) ∧ ((![1 / 5, 0] : Fin 2 → ℚ) ∉ V_A) ∧
      (∀ f g : Fin 2 → ℚ,
        IsPosSemidefSupported (pelFJMul (S.fjAt 0 f) (S.fjAt 1 g)) ∧
        (pelFJMul (S.fjAt 0 f) (S.fjAt 1 g)).coeff 0 =
          (S.fjAt 0 f).coeff 0 * (S.fjAt 1 g).coeff 0) ∧
      (∀ f ∈ V_A, ∀ c : Fin 3,
        IsPosSemidefSupported (PelFJSeries.heckeScale (R' := ℚ) 2 (S.fjAt c f)) ∧
        ∀ β, (PelFJSeries.heckeScale (R' := ℚ) 2 (S.fjAt c f)).coeff β ∈
          integralAway ℤ ℚ 6) := by
  classical
  let A := integralAway ℤ ℚ 6
  let mkFJ (c₀ c₁ : ℚ) (idx : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] PelFJSeries 2 ℚ :=
    { toFun := fun f =>
        ⟨fun β => if β = 0 then c₀ * f idx else if β = siegelTwoGramMatrix then c₁ * f idx else 0⟩
      map_add' := fun f g => PelFJSeries.ext fun β => by
        dsimp only [PelFJSeries.add_coeff, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r f => PelFJSeries.ext fun β => by
        dsimp only [PelFJSeries.smul_coeff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  let S : ToroidalCuspAtlas ℚ (Fin 2 → ℚ) (Fin 2) (Fin 3) 2 ℚ :=
    { compOf := ![0, 1, 0], repCusp := ![0, 1]
      fjAt := ![mkFJ (1 / 2) (1 / 3) 0, mkFJ (1 / 3) (1 / 6) 1, mkFJ (1 / 6) (1 / 2) 0] }
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let V_A : Submodule A (Fin 2 → ℚ) := Submodule.span A (Set.range b)
  have hV_A_mem : ∀ f : Fin 2 → ℚ, f ∈ V_A ↔ ∀ i : Fin 2, f i ∈ A := fun f =>
    ⟨fun hf i => by
      rw [Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨a, rfl⟩ := hf
      have hfi : (∑ j : Fin 2, a j • b j) i = (a i : ℚ) := by
        fin_cases i <;> simp [b, Fin.sum_univ_two, Subalgebra.smul_def]
      exact hfi ▸ (a i).property,
     fun hf => by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩
      ext i; fin_cases i <;> simp [b, Fin.sum_univ_two, Subalgebra.smul_def]⟩
  have hker_mk : ∀ c₀ c₁ idx, c₀ ≠ 0 →
      LinearMap.ker (mkFJ c₀ c₁ idx) = {f : Fin 2 → ℚ | f idx = 0} := fun c₀ c₁ idx hc₀ => by
    ext f; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => ?_, fun hf => PelFJSeries.ext fun β => by simp [mkFJ, hf]⟩
    have h0 := congrArg (fun F => F.coeff 0) h
    simp only [mkFJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, PelFJSeries.zero_coeff] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc₀
  have hdet : IsComponentDetermined S := fun ι₁ ι₂ hcomp => by
    have hker02 : (mkFJ (1 / 2) (1 / 3) 0).ker = (mkFJ (1 / 6) (1 / 2) 0).ker :=
      SetLike.coe_injective ((hker_mk _ _ _ (by norm_num)).trans (hker_mk _ _ _ (by norm_num)).symm)
    fin_cases ι₁ <;> fin_cases ι₂ <;>
      first | rfl | exact hker02 | exact hker02.symm | simp [S] at hcomp
  have hpsd : IsCuspPsdSupported S := fun ι f β hβ => by
    have hmk : ∀ c₀ c₁ idx, (mkFJ c₀ c₁ idx f).coeff β ≠ 0 → IsPosSemidefIntMatrix β :=
      fun c₀ c₁ idx h => by
        dsimp only [mkFJ, LinearMap.coe_mk, AddHom.coe_mk] at h
        by_cases h0 : β = 0
        · exact h0 ▸ isPosSemidefIntMatrix_zero 2
        · by_cases h1 : β = siegelTwoGramMatrix
          · exact h1 ▸ siegelGenusTwo_koecher_ground_realization.2.2.2.2.2
          · simp [h0, h1] at h
    fin_cases ι <;> [exact hmk _ _ 0 hβ; exact hmk _ _ 1 hβ; exact hmk _ _ 0 hβ]
  have hinj : IsComponentInjective S := fun f₁ f₂ h => by
    ext i; fin_cases i
    · have h0 := congrArg (fun F => F.coeff 0) (congrFun h 0)
      change (1 / 2 : ℚ) * f₁ 0 = (1 / 2 : ℚ) * f₂ 0 at h0; change f₁ 0 = f₂ 0; linarith
    · have h1 := congrArg (fun F => F.coeff 0) (congrFun h 1)
      change (1 / 3 : ℚ) * f₁ 1 = (1 / 3 : ℚ) * f₂ 1 at h1; change f₁ 1 = f₂ 1; linarith
  have hspan : ∀ f : Fin 2 → ℚ, ∃ d : A, d ≠ 0 ∧ d • f ∈ V_A := fun f => by
    let dInt : ℤ := (f 0).den * (f 1).den
    have hdInt : dInt ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (f 0).den_nz)
      (Int.natCast_ne_zero.mpr (f 1).den_nz)
    refine ⟨algebraMap ℤ A dInt, fun h0 => hdInt (Int.cast_eq_zero.mp (congrArg Subtype.val h0)),
      (hV_A_mem _).mpr fun i => ?_⟩
    fin_cases i
    · exact ⟨0, (f 0).num * (f 1).den, by
        simp only [dInt, pow_zero, one_mul, map_mul, eq_intCast, Int.cast_natCast]
        change ((f 0).num : ℚ) * ((f 1).den : ℚ) = ((f 0).den : ℚ) * ((f 1).den : ℚ) * f 0
        rw [← Rat.mul_den_eq_num (f 0)]; ring⟩
    · exact ⟨0, (f 1).num * (f 0).den, by
        simp only [dInt, pow_zero, one_mul, map_mul, eq_intCast, Int.cast_natCast]
        change ((f 1).num : ℚ) * ((f 0).den : ℚ) = ((f 0).den : ℚ) * ((f 1).den : ℚ) * f 1
        rw [← Rat.mul_den_eq_num (f 1)]; ring⟩
  have hpres : ∀ f ∈ V_A, ∀ (ι : Fin 3) (β : Matrix (Fin 2) (Fin 2) ℤ),
      (S.fjAt ι f).coeff β ∈ (1 : Submodule A ℚ) := fun f hf ι β => by
    rw [hV_A_mem] at hf
    have hmkA : ∀ c₀ c₁ idx, c₀ ∈ A → c₁ ∈ A → (mkFJ c₀ c₁ idx f).coeff β ∈ A :=
      fun c₀ c₁ idx h₀ h₁ => by
        dsimp only [mkFJ, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> [exact A.mul_mem h₀ (hf idx); exact A.mul_mem h₁ (hf idx); exact A.zero_mem]
    refine Submodule.mem_one.mpr ⟨⟨_, ?_⟩, rfl⟩
    fin_cases ι <;>
      [exact hmkA _ _ 0 one_div_two_mem_integralAway_six one_div_three_mem_integralAway_six;
       exact hmkA _ _ 1 one_div_three_mem_integralAway_six one_div_six_mem_integralAway_six;
       exact hmkA _ _ 0 one_div_six_mem_integralAway_six one_div_two_mem_integralAway_six]
  have hmod : ∀ p : IsDedekindDomain.HeightOneSpectrum A,
      IsModPrimeInjective S V_A (1 : Submodule A ℚ) p.asIdeal := fun p => by
    let aHalf : A := ⟨1 / 2, one_div_two_mem_integralAway_six⟩
    let aThird : A := ⟨1 / 3, one_div_three_mem_integralAway_six⟩
    let T : Matrix (Fin 2) (Fin 2) A := Matrix.of ![![aHalf, 0], ![0, aThird]]
    exact modPrime_injective_of_unit_det_sampling Subtype.val_injective S b id (fun _ => 0) T
      (fun j i => by fin_cases j <;> fin_cases i <;>
        simp [S, b, mkFJ, T, aHalf, aThird, Pi.basisFun_apply])
      (by rw [show T.det = aHalf * aThird by simp [T, Matrix.det_fin_two]]
          exact isUnit_iff_exists_inv.mpr ⟨⟨6, ⟨0, 6, by norm_num⟩⟩,
            Subtype.ext (by change (1 / 2 : ℚ) * (1 / 3 : ℚ) * 6 = 1; norm_num)⟩) p.asIdeal
  have hiff : ∀ f : Fin 2 → ℚ,
      f ∈ V_A ↔ ∀ (ι : Fin 3) (β : Matrix (Fin 2) (Fin 2) ℤ), (S.fjAt ι f).coeff β ∈ A :=
    fun f => (fj_integrality_principle_away (R := ℤ) (K := ℚ) (by norm_num : (6 : ℤ) ≠ 0)
        S V_A (1 : Submodule A ℚ) hspan hpres hmod f).2.trans
      (forall₂_congr fun _ _ =>
        ⟨fun h => by obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mem_one.mp h; exact hy,
         fun hx => Submodule.mem_one.mpr ⟨⟨_, hx⟩, rfl⟩⟩)
  have hrep : HasComponentRepCusps S := fun c => by fin_cases c <;> rfl
  exact ⟨⟨one_div_two_mem_integralAway_six, one_div_three_mem_integralAway_six,
      one_div_five_not_mem_integralAway_six⟩, S, V_A, hrep, hdet, hinj, hpsd,
    isComponentInjective_of_any_cusp_section hrep hdet hinj ![2, 1]
      (fun c => by fin_cases c <;> rfl), hiff,
    (hV_A_mem _).mpr fun i => by fin_cases i <;>
      [exact one_div_two_mem_integralAway_six; exact one_div_three_mem_integralAway_six],
    fun h => one_div_five_not_mem_integralAway_six ((hV_A_mem _).mp h 0),
    fun _ _ => ⟨pelFJMul_isPosSemidefSupported _ _, pelFJMul_coeff_zero _ _⟩,
    fun f hf c => ⟨heckeScale_isPosSemidefSupported (by norm_num) (hpsd c f),
      fun β => (hiff f).mp hf c ((2 : ℤ) • β)⟩⟩

/-- **Concrete Ground Realization 2 (`U(2, 2)` Rank-2 Hermitian Fourier--Jacobi Expansion over
`𝓞 ℚ[1/6]`)**: `U(2, 2)` has Witt index `min 2 2 = 2`, matching `HermitianFJSeries 2`. -/
theorem unitaryTwoTwo_fj_gaussian_realization :
    ((1 / 6 : ℚ) ∈ numberFieldIntegralAway ℚ 6 ∧ (1 / 5 : ℚ) ∉ numberFieldIntegralAway ℚ 6) ∧
    (min (2 : ℕ) 2 = 2 ∧ unitaryMinBoundaryCodim 2 2 = 3) ∧
    ∃ F : HermitianFJSeries 2 (integralAway ℤ ℚ 6),
      IsHermitianPsdSupported F ∧
      IsHermitianPsdSupported (F.map (algebraMap (integralAway ℤ ℚ 6) ℚ)) ∧
      (F.map (algebraMap (integralAway ℤ ℚ 6) ℚ)).coeff unitaryTwoHermMatrix = 1 / 6 := by
  have h16_nf : (1 / 6 : ℚ) ∈ numberFieldIntegralAway ℚ 6 := ⟨1, 1, by simp [map_ofNat]⟩
  have h15_nf : (1 / 5 : ℚ) ∉ numberFieldIntegralAway ℚ 6 := fun ⟨k, a, ha⟩ => by
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.property
    have hza : algebraMap (𝓞 ℚ) ℚ a = (z : ℚ) := by change (a : ℚ) = (z : ℚ); exact hz.symm
    rw [hza, show algebraMap (𝓞 ℚ) ℚ ((6 : ℕ) : 𝓞 ℚ) = (6 : ℚ) by rw [map_natCast]; norm_num] at ha
    exact one_div_five_not_mem_integralAway_six ⟨k, z, by simpa using ha⟩
  classical
  let F : HermitianFJSeries 2 (integralAway ℤ ℚ 6) := ⟨fun H => if H = 0 then 1
    else if H = unitaryTwoHermMatrix then ⟨1 / 6, one_div_six_mem_integralAway_six⟩ else 0⟩
  have hF_psd : IsHermitianPsdSupported F := fun H hH => by
    by_cases h0 : H = 0
    · rw [h0]; change ((0 : Matrix _ _ GaussianInt).map GaussianInt.toComplex).PosSemidef
      simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin 2) (Fin 2) ℂ))
    · by_cases h1 : H = unitaryTwoHermMatrix
      · exact h1 ▸ unitaryTwoTwo_koecher_ground_realization.2.2.2.2.2.2.2
      · exfalso; exact hH (by simp [F, h0, h1])
  have hne0 : unitaryTwoHermMatrix ≠ 0 := fun h0 =>
    (by decide : (unitaryTwoHermMatrix 0 0).re ≠ 0) (congrArg (fun M => (M 0 0).re) h0)
  exact ⟨⟨h16_nf, h15_nf⟩, ⟨rfl, rfl⟩, F, hF_psd,
    fun H hH => hF_psd H fun h0 => hH (by simp [h0]), by simp [F, hne0]⟩

/-- **Sharpness Counterexample 1 (Missing Connected Component Breaks Injectivity/Integrality)**. -/
theorem missingComponent_fj_injectivity_failure :
    ∃ (S : ToroidalCuspAtlas ℚ (Fin 2 → ℚ) (Fin 2) (Fin 2) 2 ℚ),
      Function.Injective S.allCuspExpansion ∧ ¬ IsComponentInjective S ∧
      ∃ f : Fin 2 → ℚ, (∀ c β, (S.fjAt (S.repCusp c) f).coeff β ∈ integralAway ℤ ℚ 6) ∧
        f 1 ∉ integralAway ℤ ℚ 6 := by
  classical
  let fjConst : Fin 2 → (Fin 2 → ℚ) →ₗ[ℚ] PelFJSeries 2 ℚ := fun i =>
    { toFun := fun f => ⟨fun β => if β = 0 then f i else 0⟩
      map_add' := fun _ _ => PelFJSeries.ext fun _ => by
        dsimp only [PelFJSeries.add_coeff, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ => PelFJSeries.ext fun _ => by
        dsimp only [PelFJSeries.smul_coeff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  let S : ToroidalCuspAtlas ℚ (Fin 2 → ℚ) (Fin 2) (Fin 2) 2 ℚ :=
    { compOf := id, repCusp := fun _ => 0, fjAt := fjConst }
  refine ⟨S, fun f₁ f₂ h => funext fun i => by
      simpa [S, fjConst] using congrArg (fun F => F.coeff 0) (congrFun h i),
    fun hinj => ?_, ![0, 1 / 5], fun _ β => ?_, one_div_five_not_mem_integralAway_six⟩
  · have heq : (![0, 1] : Fin 2 → ℚ) = ![0, 0] := hinj (funext fun _ => PelFJSeries.ext fun β => by
      change (if β = 0 then (![0, 1] : Fin 2 → ℚ) 0 else 0) =
        (if β = 0 then (![0, 0] : Fin 2 → ℚ) 0 else 0); simp)
    have h1 := congrFun heq 1; norm_num at h1
  · change (if β = 0 then (![0, 1 / 5] : Fin 2 → ℚ) 0 else 0) ∈ integralAway ℤ ℚ 6; simp

/-- **Sharpness Counterexample 2 (Good-Prime Denominator at Higher Fourier Index)**. -/
theorem goodPrimeDenominator_fj_integrality_failure :
    ∃ F : PelFJSeries 2 ℚ, IsPosSemidefSupported F ∧ F.coeff 0 ∈ integralAway ℤ ℚ 6 ∧
      F.coeff siegelTwoGramMatrix ∉ integralAway ℤ ℚ 6 := by
  classical
  let F : PelFJSeries 2 ℚ :=
    ⟨fun β => if β = 0 then 1 else if β = siegelTwoGramMatrix then 1 / 5 else 0⟩
  refine ⟨F, fun β hβ => ?_, by simp [F], ?_⟩
  · change (if β = 0 then (1 : ℚ) else if β = siegelTwoGramMatrix then 1 / 5 else 0) ≠ 0 at hβ
    by_cases h0 : β = 0
    · exact h0 ▸ isPosSemidefIntMatrix_zero 2
    · by_cases h1 : β = siegelTwoGramMatrix
      · exact h1 ▸ siegelGenusTwo_koecher_ground_realization.2.2.2.2.2
      · simp [h0, h1] at hβ
  · rw [show F.coeff siegelTwoGramMatrix = 1 / 5 by simp [F, siegelTwoGramMatrix_ne_zero]]
    exact one_div_five_not_mem_integralAway_six

/-- **Sharpness Counterexample 3 (Necessity of Mod-`p` Injectivity)**: scaling by `5 ∤ 6`
preserves rational injectivity over `ℚ`, yet fails mod-`(5)` injectivity and breaks integrality. -/
theorem nonSaturatedCusp_fj_integrality_failure :
    ∃ (S : ToroidalCuspAtlas ℚ ℚ Unit Unit 2 ℚ), IsComponentInjective S ∧
      (∃ p : Ideal (integralAway ℤ ℚ 6), p.IsPrime ∧
        ¬ IsModPrimeInjective S (1 : Submodule (integralAway ℤ ℚ 6) ℚ)
          (1 : Submodule (integralAway ℤ ℚ 6) ℚ) p) ∧
      ∃ f : ℚ, f ∉ integralAway ℤ ℚ 6 ∧
        ∀ (ι : Unit) (β : Matrix (Fin 2) (Fin 2) ℤ), (S.fjAt ι f).coeff β ∈ integralAway ℤ ℚ 6 := by
  classical
  let A := integralAway ℤ ℚ 6
  let fj5 : ℚ →ₗ[ℚ] PelFJSeries 2 ℚ :=
    { toFun := fun q => ⟨fun β => if β = 0 then 5 * q else 0⟩
      map_add' := fun _ _ => PelFJSeries.ext fun _ => by
        dsimp only [PelFJSeries.add_coeff]; split_ifs <;> ring
      map_smul' := fun _ _ => PelFJSeries.ext fun _ => by
        dsimp only [PelFJSeries.smul_coeff, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
  let S : ToroidalCuspAtlas ℚ ℚ Unit Unit 2 ℚ := ⟨id, id, fun _ => fj5⟩
  have hinj : IsComponentInjective S := fun x y h => by
    have h0 := congrArg (fun F => F.coeff 0) (congrFun h ()); change 5 * x = 5 * y at h0; linarith
  let fiveA : A := ⟨5, ⟨0, 5, by norm_num⟩⟩
  let p5 : Ideal A := Ideal.span {fiveA}
  have h5_ne_top : p5 ≠ ⊤ := fun htop => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ p5)
    have hq_val : (1 : ℚ) = 5 * (q : ℚ) := by simpa [fiveA] using congrArg Subtype.val hq
    exact one_div_five_not_mem_integralAway_six ((by linarith : (1 / 5 : ℚ) = (q : ℚ)) ▸ q.property)
  have hp5_prime : p5.IsPrime := ⟨h5_ne_top, fun {x y} hxy => by
    obtain ⟨k₁, a₁, h₁⟩ := x.2; obtain ⟨k₂, a₂, h₂⟩ := y.2
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hxy; obtain ⟨k₃, a₃, h₃⟩ := q.2
    have hQ : (6 : ℚ) ^ k₃ * ((a₁ : ℚ) * a₂) = 5 * ((6 : ℚ) ^ (k₁ + k₂) * a₃) := by
      have hval : (x : ℚ) * (y : ℚ) = 5 * (q : ℚ) := by simpa [fiveA] using congrArg Subtype.val hq
      simp only [eq_intCast, Int.cast_ofNat] at h₁ h₂ h₃
      rw [h₁, h₂, h₃, pow_add]; linear_combination (6 : ℚ) ^ k₁ * (6 : ℚ) ^ k₂ * (6 : ℚ) ^ k₃ * hval
    have hZ : (6 : ℤ) ^ k₃ * (a₁ * a₂) = 5 * ((6 : ℤ) ^ (k₁ + k₂) * a₃) := by exact_mod_cast hQ
    have h5nat : 5 ∣ (a₁.natAbs * a₂.natAbs) := by
      have hd : 5 ∣ 6 ^ k₃ * (a₁.natAbs * a₂.natAbs) := by
        have hna := congrArg Int.natAbs hZ
        simp only [Int.natAbs_mul, Int.natAbs_pow] at hna
        exact ⟨6 ^ (k₁ + k₂) * a₃.natAbs, hna⟩
      exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd |>.resolve_left fun h56 => by
        have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h56; omega
    have hmem : ∀ (u : A) (k : ℕ) (a : ℤ),
        algebraMap ℤ ℚ a = (algebraMap ℤ ℚ 6) ^ k * (u : ℚ) → 5 ∣ a.natAbs → u ∈ p5 :=
      fun u k a hu h5a => by
        obtain ⟨d, hd⟩ := Int.ofNat_dvd_left.mpr h5a
        refine Ideal.mem_span_singleton.mpr ⟨⟨(u : ℚ) / 5, ⟨k, d, by
          simp only [eq_intCast, Int.cast_ofNat] at hu ⊢
          have hdQ : (a : ℚ) = 5 * (d : ℚ) := by exact_mod_cast hd
          linarith⟩⟩, Subtype.ext (by change (u : ℚ) = 5 * ((u : ℚ) / 5); ring)⟩
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5nat).imp
      (hmem x k₁ a₁ h₁) (hmem y k₂ a₂ h₂)⟩
  have hnot_mod : ¬ IsModPrimeInjective S (1 : Submodule A ℚ) 1 p5 := fun hmod => by
    have h1_mem : (1 : ℚ) ∈ (1 : Submodule A ℚ) := Submodule.mem_one.mpr ⟨1, rfl⟩
    have h1_p5 : (1 : ℚ) ∈ p5 • (1 : Submodule A ℚ) := hmod 1 h1_mem fun _ β => by
      by_cases h0 : β = 0
      · rw [h0]; change (5 : ℚ) * 1 ∈ p5 • (1 : Submodule A ℚ); rw [mul_one]
        simpa [fiveA, Algebra.smul_def] using Submodule.smul_mem_smul
          (Ideal.subset_span (Set.mem_singleton fiveA) : fiveA ∈ p5) h1_mem
      · change (if β = 0 then (5 : ℚ) * 1 else 0) ∈ p5 • (1 : Submodule A ℚ); simp [h0]
    have hex : ∃ r ∈ p5, (1 : ℚ) = (r : ℚ) := Submodule.smul_induction_on h1_p5
      (fun r hr u hu => by obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hu
                           exact ⟨r * c, p5.mul_mem_right c hr, rfl⟩)
      (fun _ _ ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩ => ⟨r₁ + r₂, p5.add_mem hr₁ hr₂, by simp [h1, h2]⟩)
    obtain ⟨r, hrp, hr1⟩ := hex
    exact h5_ne_top (Ideal.eq_top_of_isUnit_mem p5 ((Subtype.ext hr1.symm : r = 1) ▸ hrp)
      isUnit_one)
  refine ⟨S, hinj, ⟨p5, hp5_prime, hnot_mod⟩, 1 / 5, one_div_five_not_mem_integralAway_six,
    fun _ β => ?_⟩
  change (if β = 0 then (5 : ℚ) * (1 / 5) else 0) ∈ A
  split_ifs <;> [exact (by rw [show (5 : ℚ) * (1 / 5) = 1 by norm_num]; exact A.one_mem);
    exact A.zero_mem]

/-- **Sharpness Counterexample 4 (Genus `g = 1` Polar Fourier Series Fails PSD Support)**. -/
theorem genusOne_polar_fj_support_failure :
    ∃ F : PelFJSeries 1 ℚ, F.coeff (Matrix.of ![![-1]]) ≠ 0 ∧ ¬ IsPosSemidefSupported F := by
  classical
  let βneg : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![-1]]
  let F : PelFJSeries 1 ℚ := ⟨fun β => if β = βneg then 1 else 0⟩
  refine ⟨F, by change (if βneg = βneg then (1 : ℚ) else 0) ≠ 0; norm_num, fun hpsd => ?_⟩
  have hdiag : (0 : ℝ) ≤ (βneg.map (Int.cast : ℤ → ℝ)) 0 0 :=
    (hpsd βneg (by change (if βneg = βneg then (1 : ℚ) else 0) ≠ 0; norm_num)).2.diag_nonneg
  simp [βneg] at hdiag; norm_num at hdiag

end GroundRealizationsAndSharpness

end

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight
