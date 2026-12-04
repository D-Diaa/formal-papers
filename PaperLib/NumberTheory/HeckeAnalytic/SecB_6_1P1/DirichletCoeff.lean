/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Dirichlet coefficients, von Mangoldt series, and Euler logarithm of unitary Hecke L-series

For a number field `K` and a unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`), this
module develops the basic coefficient, summatory, logarithmic-derivative, and Euler-logarithm
estimates on the half-plane `Re s > 1`:

1. **Dirichlet coefficients, real-indexed coefficients, and summatory function**:
   `unitaryHeckeCoeff`, `unitaryHeckeRealCoeff`, `unitaryHeckeSummatory`, the ideal-indexed
   Dirichlet series representation `LSeries_unitaryHeckeCoeff_eq_tsum`, and multiplicativity
   `unitaryHeckeCoeff_isMultiplicative`.
2. **Divisor and growth bounds**: `card_normFiber_le_card_divisors_pow`,
   `norm_unitaryHeckeCoeff_le_card_divisors_pow`, `card_divisors_isBigO_rpow`,
   `unitaryHeckeCoeff_isBigO_rpow`, `unitaryHeckeSummatory_isBigO_id`, and
   `unitaryHeckeSummatory_isBigO_rpow`.
3. **Von Mangoldt coefficients**: `unitaryHeckeVonMangoldtCoeff`, its prime-power support,
   logarithmic norm bounds, and `LSeriesHasSum_unitaryHeckeVonMangoldtCoeff`.
4. **Log-derivative and Euler-product logarithm bounds on `Re s > 1`**:
   `norm_logDeriv_unitaryHeckeLSeries_le`, `exists_bound_neg_logDeriv_dedekindZeta`,
   `exists_bound_norm_logDeriv_unitaryHeckeLSeries`, `unitaryHeckeLogSeries`, its exponential,
   holomorphy, derivative, and logarithmic growth bound `exists_bound_norm_unitaryHeckeLogSeries`.

## Main declarations

* `HeckeAnalytic.unitaryHeckeCoeff`
* `HeckeAnalytic.unitaryHeckeRealCoeff`
* `HeckeAnalytic.unitaryHeckeSummatory`
* `HeckeAnalytic.LSeries_unitaryHeckeCoeff_eq_tsum`
* `HeckeAnalytic.unitaryHeckeCoeff_isMultiplicative`
* `HeckeAnalytic.norm_unitaryHeckeCoeff_le_card_divisors_pow`
* `HeckeAnalytic.unitaryHeckeCoeff_isBigO_rpow`
* `HeckeAnalytic.unitaryHeckeSummatory_isBigO_id`
* `HeckeAnalytic.unitaryHeckeSummatory_isBigO_rpow`
* `HeckeAnalytic.unitaryHeckeVonMangoldtCoeff`
* `HeckeAnalytic.norm_unitaryHeckeVonMangoldtCoeff_le_finrank_mul_log`
* `HeckeAnalytic.norm_unitaryHeckeVonMangoldtCoeff_le_finrank_sq_mul_log`
* `HeckeAnalytic.unitaryHeckeVonMangoldtCoeff_isBigO_log`
* `HeckeAnalytic.LSeriesHasSum_unitaryHeckeVonMangoldtCoeff`
* `HeckeAnalytic.exists_bound_norm_logDeriv_unitaryHeckeLSeries`
* `HeckeAnalytic.unitaryHeckeLogSeries`
* `HeckeAnalytic.exists_bound_norm_unitaryHeckeLogSeries`
-/

open Asymptotics Complex Filter IsDedekindDomain NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField Topology nonZeroDivisors

namespace HeckeAnalytic

public noncomputable section

attribute [local instance] Classical.propDecidable

section

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Dirichlet coefficients, real-indexed coefficients, and summatory function -/

/-- The Dirichlet coefficient sequence `a_m = ∑_{N(I) = m} χ(I)` of a unitary Hecke character `χ`,
packaged as a complex `ArithmeticFunction`. -/
def unitaryHeckeCoeff (χ : HeckeCharacter K) (hχ : χ.shift = 0) : ArithmeticFunction ℂ :=
  TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction

/-- Defining equation of `unitaryHeckeCoeff`. -/
theorem unitaryHeckeCoeff_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeCoeff χ hχ =
      TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction :=
  (rfl)

/-- The real-indexed Dirichlet coefficient `a_x`, equal to `unitaryHeckeCoeff χ hχ m` when `x = m`
for a positive integer `m` and `0` otherwise. -/
def unitaryHeckeRealCoeff (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) : ℂ :=
  if h : ∃ m : ℕ, 0 < m ∧ (m : ℝ) = x then unitaryHeckeCoeff χ hχ h.choose else 0

/-- Defining equation of `unitaryHeckeRealCoeff`. -/
theorem unitaryHeckeRealCoeff_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) :
    unitaryHeckeRealCoeff χ hχ x =
      if h : ∃ m : ℕ, 0 < m ∧ (m : ℝ) = x then unitaryHeckeCoeff χ hχ h.choose else 0 :=
  (rfl)

/-- At a positive integer `m`, `unitaryHeckeRealCoeff` agrees with `unitaryHeckeCoeff`. -/
@[simp]
theorem unitaryHeckeRealCoeff_natCast (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {m : ℕ} (hm : 0 < m) :
    unitaryHeckeRealCoeff χ hχ (m : ℝ) = unitaryHeckeCoeff χ hχ m := by
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (m : ℝ) := ⟨m, hm, rfl⟩
  rw [unitaryHeckeRealCoeff, dite_eq_left hex]
  congr 1
  exact Nat.cast_injective hex.choose_spec.2

/-- At `0`, `unitaryHeckeRealCoeff` vanishes. -/
@[simp]
theorem unitaryHeckeRealCoeff_zero (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeRealCoeff χ hχ 0 = 0 := by
  rw [unitaryHeckeRealCoeff, dite_eq_right]
  rintro ⟨m, hm, hmeq⟩
  have hm0 : m = 0 := by exact_mod_cast hmeq
  omega

/-- Away from the positive integers, `unitaryHeckeRealCoeff` vanishes. -/
theorem unitaryHeckeRealCoeff_eq_zero_of_not_pos_nat (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {x : ℝ} (hx : ∀ m : ℕ, 0 < m → (m : ℝ) ≠ x) :
    unitaryHeckeRealCoeff χ hχ x = 0 := by
  rw [unitaryHeckeRealCoeff, dite_eq_right]
  rintro ⟨m, hm, hmeq⟩
  exact hx m hm hmeq

/-- At a positive integer `m`, `unitaryHeckeRealCoeff` is the sum of the unitary Hecke weight over
the absolute-norm fibre of `m`. -/
theorem unitaryHeckeRealCoeff_eq_sum_normFiber (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {m : ℕ} (hm : 0 < m) :
    unitaryHeckeRealCoeff χ hχ (m : ℝ) =
      ∑ I ∈ TauCeti.normFiber K m, (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) := by
  rw [unitaryHeckeRealCoeff_natCast χ hχ hm, unitaryHeckeCoeff, TauCeti.normCoeff_eq_sum_normFiber]
  exact Finset.sum_congr rfl fun I _ ↦ UnitaryIdealWeight.toIdealArithmeticFunction_apply _ I

/-- The summatory function `A(x) = ∑_{N(I) ≤ x} χ(I)` of a unitary Hecke character `χ`. -/
def unitaryHeckeSummatory (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) : ℂ :=
  TauCeti.idealSummatory K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x

/-- Defining equation of `unitaryHeckeSummatory`. -/
theorem unitaryHeckeSummatory_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) :
    unitaryHeckeSummatory χ hχ x =
      TauCeti.idealSummatory K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x :=
  (rfl)

/-- `unitaryHeckeSummatory` is the partial sum of `unitaryHeckeCoeff` over `1 ≤ m ≤ ⌊x⌋₊`. -/
theorem unitaryHeckeSummatory_eq_sum_Icc (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) :
    unitaryHeckeSummatory χ hχ x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, unitaryHeckeCoeff χ hχ m :=
  TauCeti.idealSummatory_eq_sum_Icc_normCoeff K _ x

/-- `unitaryHeckeSummatory` is the sum of the unitary Hecke weight over `idealsLE K x`. -/
theorem unitaryHeckeSummatory_eq_sum_idealsLE (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) :
    unitaryHeckeSummatory χ hχ x =
      ∑ I ∈ TauCeti.idealsLE K x, (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) := by
  rw [unitaryHeckeSummatory, TauCeti.idealSummatory_apply]
  exact Finset.sum_congr rfl fun I _ ↦ UnitaryIdealWeight.toIdealArithmeticFunction_apply _ I

/-- On `Re s > 1`, the `LSeries` of `unitaryHeckeCoeff` equals the ideal-indexed Dirichlet series
`∑' I, χ(I) / N(I) ^ s`. -/
theorem LSeries_unitaryHeckeCoeff_eq_tsum (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (unitaryHeckeCoeff χ hχ) s =
      ∑' I : (Ideal (𝓞 K))⁰,
        (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := by
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
  rw [unitaryHeckeCoeff, TauCeti.LSeries_normCoeff K hsum]
  exact tsum_congr fun I ↦ by
    rw [TauCeti.idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_apply]

/-- The Dirichlet coefficient sequence `unitaryHeckeCoeff` is multiplicative. -/
theorem unitaryHeckeCoeff_isMultiplicative (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (unitaryHeckeCoeff χ hχ).IsMultiplicative :=
  (unitaryHeckeWeight χ hχ).isMultiplicative_toIdealArithmeticFunction.normCoeff

/-- Multiplicativity of `unitaryHeckeCoeff` on coprime natural numbers. -/
theorem unitaryHeckeCoeff_mul_of_coprime (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {m n : ℕ} (hmn : Nat.Coprime m n) :
    unitaryHeckeCoeff χ hχ (m * n) = unitaryHeckeCoeff χ hχ m * unitaryHeckeCoeff χ hχ n :=
  (unitaryHeckeCoeff_isMultiplicative χ hχ).map_mul_of_coprime hmn

/-! ### 2. Divisor bound and growth estimates -/

private theorem card_normFiber_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (TauCeti.normFiber K (p ^ k)).card ≤ (k + 1) ^ Module.finrank ℚ K := by
  classical
  have hpZ_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hpZ_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hpZ_prime.isMaximal hpZ_ne
  set S : Finset (Ideal (𝓞 K)) :=
    IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hScard : S.card ≤ Module.finrank ℚ K :=
    TauCeti.NumberField.card_primesOverFinset_le_finrank (K := K) (p := Ideal.span {(p : ℤ)})
  -- Every prime ideal dividing an ideal `I` of norm `p ^ k` belongs to `S`.
  have hmemS : ∀ I ∈ TauCeti.normFiber K (p ^ k),
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)), P ∈ S := by
    intro I hI P hP
    have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    have hPprime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI0).mp hP |>.1
    have hIleP : (I : Ideal (𝓞 K)) ≤ P := (Ideal.mem_normalizedFactors_iff hI0).mp hP |>.2
    have hP0 : P ≠ ⊥ := by
      have hp_irred := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      exact hp_irred.ne_zero
    have hPdvdI : P ∣ (I : Ideal (𝓞 K)) := Ideal.dvd_iff_le.mpr hIleP
    have hNdvd : Ideal.absNorm P ∣ p ^ k := by
      rw [← (TauCeti.mem_normFiber K).mp hI]
      exact map_dvd Ideal.absNorm hPdvdI
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hNdvd
    have hmemP : (p : 𝓞 K) ∈ P := by
      have h1 := Ideal.absNorm_mem P
      rw [hj, Nat.cast_pow] at h1
      exact hPprime.mem_of_pow_mem j h1
    have hLies : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff hPprime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hmemP)
    exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 K)).mpr ⟨hPprime, hLies⟩
  -- Each prime `P ∈ S` divides `I` with multiplicity at most `k`.
  have hcount_le : ∀ I ∈ TauCeti.normFiber K (p ^ k),
      ∀ P ∈ S, Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))) ≤
        k := by
    intro I hI P hP
    have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    have hPmem := (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 K)).mp hP
    have hPprime : P.IsPrime := hPmem.1
    have hPover : P.LiesOver (Ideal.span {(p : ℤ)}) := hPmem.2
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ_ne P
    have hP_irred : Prime P := Ideal.prime_of_isPrime hP0 hPprime
    set c := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)))
    have hpow_dvd : P ^ c ∣ (I : Ideal (𝓞 K)) := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI0]
      have hle : Multiset.replicate c P ≤
          UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)) :=
        Multiset.le_iff_count.mpr fun Q ↦ by
          by_cases hQ : Q = P
          · subst hQ; simp [c]
          · simp [Multiset.count_replicate, Ne.symm hQ]
      simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hle
    have hNdvd : Ideal.absNorm P ^ c ∣ p ^ k := by
      rw [← (TauCeti.mem_normFiber K).mp hI, ← map_pow]
      exact map_dvd Ideal.absNorm hpow_dvd
    by_cases hc0 : c = 0
    · omega
    · have hp_le_NP : p ≤ Ideal.absNorm P := by
        have hP_le : Ideal.absNorm P = p ^ Ideal.inertiaDeg P ℤ := by
          have := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) P
          rw [Ideal.absNorm_span_singleton] at this
          simpa using this.symm
        rw [hP_le]
        exact Nat.le_self_pow (Ideal.inertiaDeg_pos P ℤ).ne' p
      have hle_pow : p ^ c ≤ p ^ k :=
        (Nat.pow_le_pow_left hp_le_NP c).trans
          (Nat.le_of_dvd (pow_pos hp.pos k) hNdvd)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
  -- Define an injection from `normFiber K (p ^ k)` into `S → Fin (k + 1)`.
  let f : {I // I ∈ TauCeti.normFiber K (p ^ k)} → ({P // P ∈ S} → Fin (k + 1)) :=
    fun I P ↦
      ⟨Multiset.count P.1 (UniqueFactorizationMonoid.normalizedFactors (I.1 : Ideal (𝓞 K))),
        Nat.lt_succ_of_le (hcount_le I.1 I.2 P.1 P.2)⟩
  have hfinj : Function.Injective f := by
    intro I J hIJ
    apply Subtype.ext
    apply Subtype.ext
    have hI0 : (I.1 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I.1
    have hJ0 : (J.1 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J.1
    rw [← Ideal.prod_normalizedFactors_eq_self hI0, ← Ideal.prod_normalizedFactors_eq_self hJ0]
    congr 1
    ext P
    by_cases hP : P ∈ S
    · exact congrArg Fin.val (congrFun hIJ ⟨P, hP⟩)
    · have h1 : Multiset.count P
          (UniqueFactorizationMonoid.normalizedFactors (I.1 : Ideal (𝓞 K))) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hP (hmemS I.1 I.2 P hmem)
      have h2 : Multiset.count P
          (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal (𝓞 K))) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hP (hmemS J.1 J.2 P hmem)
      rw [h1, h2]
  calc (TauCeti.normFiber K (p ^ k)).card
      = Fintype.card {I // I ∈ TauCeti.normFiber K (p ^ k)} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ({P // P ∈ S} → Fin (k + 1)) := Fintype.card_le_of_injective f hfinj
    _ = (k + 1) ^ S.card := by simp
    _ ≤ (k + 1) ^ Module.finrank ℚ K := Nat.pow_le_pow_right (Nat.succ_pos k) hScard

end

/-- The number of integral ideals of `𝓞 K` with absolute norm `m` is bounded by
`d(m) ^ [K : ℚ]`, where `d(m)` is the number of divisors of `m`. -/
theorem card_normFiber_le_card_divisors_pow (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    (TauCeti.normFiber K m).card ≤ (Nat.divisors m).card ^ Module.finrank ℚ K := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp _ =>
    have hdiv : (Nat.divisors (p ^ k)).card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hdiv]
    exact card_normFiber_prime_pow_le hp k
  | coprime a b ha hb hcop iha ihb =>
    have hmult : (TauCeti.normCoeff K (1 : IdealArithmeticFunction K)).IsMultiplicative :=
      IdealArithmeticFunction.isMultiplicative_one.normCoeff
    have hmul_c :
        ((TauCeti.normFiber K (a * b)).card : ℂ) =
          ((TauCeti.normFiber K a).card : ℂ) * ((TauCeti.normFiber K b).card : ℂ) := by
      have hab0 : a * b ≠ 0 := mul_ne_zero (by omega) (by omega)
      have h1 := hmult.map_mul_of_coprime hcop
      simp only [TauCeti.normCoeff_one_apply, hab0, (show a ≠ 0 by omega),
        (show b ≠ 0 by omega), ↓reduceIte,
        ← TauCeti.card_normFiber_eq_dedekindZetaCoeff K hab0,
        ← TauCeti.card_normFiber_eq_dedekindZetaCoeff K (show a ≠ 0 by omega),
        ← TauCeti.card_normFiber_eq_dedekindZetaCoeff K (show b ≠ 0 by omega)] at h1
      exact h1
    have hmul : (TauCeti.normFiber K (a * b)).card =
        (TauCeti.normFiber K a).card * (TauCeti.normFiber K b).card := by
      exact_mod_cast hmul_c
    rw [hmul, hcop.card_divisors_mul, mul_pow]
    exact Nat.mul_le_mul iha ihb

section

variable {K : Type*} [Field K] [NumberField K]

/-- The modulus of `unitaryHeckeCoeff χ hχ m` is bounded by the cardinality of the norm fibre
`normFiber K m`. -/
theorem norm_unitaryHeckeCoeff_le_card_normFiber (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (m : ℕ) :
    ‖unitaryHeckeCoeff χ hχ m‖ ≤ (TauCeti.normFiber K m).card := by
  have h1 := TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K
    (unitaryHeckeWeight χ hχ) m
  rwa [TauCeti.norm_normCoeff_one K m] at h1

/-- The modulus of `unitaryHeckeCoeff χ hχ m` is bounded by `d(m) ^ [K : ℚ]`. -/
theorem norm_unitaryHeckeCoeff_le_card_divisors_pow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (m : ℕ) :
    ‖unitaryHeckeCoeff χ hχ m‖ ≤ ((Nat.divisors m).card : ℝ) ^ Module.finrank ℚ K := by
  refine (norm_unitaryHeckeCoeff_le_card_normFiber χ hχ m).trans ?_
  exact_mod_cast card_normFiber_le_card_divisors_pow K m

private theorem card_divisors_prime_pow_div_rpow_le {ε : ℝ} (hε : 0 < ε) (p k : ℕ) (hp : p.Prime) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ ε ≤
      if 2 ^ ⌈1 / ε⌉₊ ≤ p then 1 else 1 + 1 / (ε * Real.log 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos k)
  have hpow_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ ε := Real.rpow_pos_of_pos hpk_pos ε
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  split_ifs with hlarge
  · rw [div_le_one hpow_pos]
    have h2_le_pe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have h2pow : ((2 : ℕ) ^ ⌈1 / ε⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlarge
      have h1 : (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
      have h2 : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        calc (2 : ℝ) ^ (1 / ε)
            ≤ (2 : ℝ) ^ (⌈1 / ε⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
          _ = ((2 : ℕ) ^ ⌈1 / ε⌉₊ : ℝ) := by rw [Real.rpow_natCast]; norm_cast
          _ ≤ (p : ℝ) := h2pow
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) h2 hε.le
    calc ((k + 1 : ℕ) : ℝ)
        ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      _ = (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_pe k
      _ = (p : ℝ) ^ (ε * (k : ℝ)) := (Real.rpow_mul_natCast hp_pos.le ε k).symm
      _ = ((p : ℝ) ^ (k : ℝ)) ^ ε := by
            rw [← Real.rpow_mul hp_pos.le, mul_comm]
      _ = ((p ^ k : ℕ) : ℝ) ^ ε := by rw [Real.rpow_natCast]; norm_cast
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (1 : ℝ) + (k : ℝ) * (ε * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
      calc (1 : ℝ) + (k : ℝ) * (ε * Real.log 2)
          ≤ Real.exp ((k : ℝ) * (ε * Real.log 2)) := by
              linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log 2))]
        _ = (2 : ℝ) ^ ((k : ℝ) * ε) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
        _ ≤ (p : ℝ) ^ ((k : ℝ) * ε) :=
              Real.rpow_le_rpow (by positivity) hp2 (by positivity)
        _ = ((p : ℝ) ^ (k : ℝ)) ^ ε := Real.rpow_mul hp_pos.le (k : ℝ) ε
        _ = ((p ^ k : ℕ) : ℝ) ^ ε := by rw [Real.rpow_natCast]; norm_cast
    rw [div_le_iff₀ hpow_pos]
    have hεl : 0 < ε * Real.log 2 := mul_pos hε hlog2
    have hbound : ((k + 1 : ℕ) : ℝ) ≤
        (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * (ε * Real.log 2)) := by
      push_cast
      have hmul : (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * (ε * Real.log 2)) =
          (k : ℝ) + 1 + 1 / (ε * Real.log 2) + (k : ℝ) * (ε * Real.log 2) := by
        field_simp [hεl.ne']
        ring
      rw [hmul]
      have hpos1 : 0 ≤ 1 / (ε * Real.log 2) := by positivity
      have hpos2 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := by positivity
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- The divisor function satisfies `d(n) = O(n ^ ε)` for every `ε > 0`. -/
theorem card_divisors_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ ((Nat.divisors n).card : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ε := by
  set B : ℕ := 2 ^ ⌈1 / ε⌉₊
  set M : ℝ := 1 + 1 / (ε * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  set C : ℝ := M ^ B
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hdiv : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hne : ((n : ℝ) ^ ε) =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun p _ ↦ Nat.cast_nonneg _)]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hn_pos ε), hdiv, hne, ← Finset.prod_div_distrib]
  calc ∏ p ∈ n.primeFactors,
          ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ ε
      ≤ ∏ p ∈ n.primeFactors, (if B ≤ p then (1 : ℝ) else M) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) (fun p hp ↦ ?_)
          exact card_divisors_prime_pow_div_rpow_le hε p (n.factorization p)
            (Nat.prime_of_mem_primeFactors hp)
    _ ≤ ∏ p ∈ n.primeFactors.filter (· < B), M := by
          rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < B)]
          have h1 : ∏ p ∈ n.primeFactors.filter (· < B), (if B ≤ p then (1 : ℝ) else M) =
              ∏ p ∈ n.primeFactors.filter (· < B), M :=
            Finset.prod_congr rfl fun p hp ↦ by
              have hlt : p < B := (Finset.mem_filter.mp hp).2
              rw [ite_eq_right (not_le.mpr hlt)]
          have h2 : ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p < B),
              (if B ≤ p then (1 : ℝ) else M) = 1 :=
            Finset.prod_eq_one fun p hp ↦ by
              have hge : B ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
              rw [ite_eq_left hge]
          rw [h1, h2, mul_one]
    _ = M ^ (n.primeFactors.filter (· < B)).card := Finset.prod_const M
    _ ≤ M ^ B := by
          refine pow_le_pow_right₀ hM1 ?_
          calc (n.primeFactors.filter (· < B)).card
              ≤ (Finset.range B).card := Finset.card_le_card fun p hp ↦
                  Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            _ = B := Finset.card_range B

/-- The Dirichlet coefficients of a unitary Hecke character satisfy `a_m = O(m ^ ε)` for every
`ε > 0`. -/
theorem unitaryHeckeCoeff_isBigO_rpow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (fun m : ℕ ↦ unitaryHeckeCoeff χ hχ m) =O[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ ε := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hεd : 0 < ε / (d : ℝ) := div_pos hε (Nat.cast_pos.mpr hd_pos)
  obtain ⟨C, hC⟩ := (card_divisors_isBigO_rpow hεd).bound
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine Asymptotics.IsBigO.of_bound ((max C 0) ^ d) ?_
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with m hm hm1
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm_nonneg _)] at hm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hm_nonneg _)]
  have hm' : ((Nat.divisors m).card : ℝ) ≤ max C 0 * (m : ℝ) ^ (ε / (d : ℝ)) :=
    hm.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hm_nonneg _))
  calc ‖unitaryHeckeCoeff χ hχ m‖
      ≤ ((Nat.divisors m).card : ℝ) ^ d := norm_unitaryHeckeCoeff_le_card_divisors_pow χ hχ m
    _ ≤ (max C 0 * (m : ℝ) ^ (ε / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm' d
    _ = (max C 0) ^ d * ((m : ℝ) ^ (ε / (d : ℝ))) ^ d := mul_pow _ _ d
    _ = (max C 0) ^ d * (m : ℝ) ^ ε := by
          congr 1
          rw [← Real.rpow_mul_natCast hm_nonneg,
            div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd_pos.ne')]

/-- The summatory function of a unitary Hecke character satisfies `A(x) = O(x)`. -/
theorem unitaryHeckeSummatory_isBigO_id (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (fun x : ℝ ↦ unitaryHeckeSummatory χ hχ x) =O[Filter.atTop] fun x : ℝ ↦ x := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds K
  refine Asymptotics.IsBigO.of_bound b.upper ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Real.norm_of_nonneg hx0, unitaryHeckeSummatory_eq_sum_idealsLE]
  calc ‖∑ I ∈ TauCeti.idealsLE K x, (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K))‖
      ≤ ∑ I ∈ TauCeti.idealsLE K x, ‖(unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _I ∈ TauCeti.idealsLE K x, (1 : ℝ) :=
          Finset.sum_le_sum fun I _ ↦ (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))
    _ = ((TauCeti.idealsLE K x).card : ℝ) := by simp
    _ ≤ b.upper * x := by
          have hcard_eq : (TauCeti.idealsLE K x).card =
              Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
            rw [← Nat.card_eq_finsetCard (TauCeti.idealsLE K x)]
            exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ TauCeti.mem_normLE _)
          rw [hcard_eq]
          exact b.card_le x hx

/-- The summatory function of a unitary Hecke character satisfies `A(x) = O(x ^ (1 + ε))` for
every `ε > 0`. -/
theorem unitaryHeckeSummatory_isBigO_rpow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ unitaryHeckeSummatory χ hχ x) =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 + ε) := by
  refine (unitaryHeckeSummatory_isBigO_id χ hχ).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [one_mul, Real.norm_of_nonneg (zero_le_one.trans hx),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-! ### 3. Von Mangoldt coefficients -/

/-- The von Mangoldt Dirichlet coefficients `A_m = ∑_{N(I) = m} χ(I) Λ_K(I)` of a unitary Hecke
character `χ`. -/
def unitaryHeckeVonMangoldtCoeff (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ArithmeticFunction ℂ :=
  TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform

/-- Defining equation of `unitaryHeckeVonMangoldtCoeff`. -/
theorem unitaryHeckeVonMangoldtCoeff_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeVonMangoldtCoeff χ hχ =
      TauCeti.normCoeff K
        (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform :=
  (rfl)

/-- `unitaryHeckeVonMangoldtCoeff` vanishes at every natural number that is not a prime power. -/
theorem unitaryHeckeVonMangoldtCoeff_eq_zero_of_not_isPrimePow
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {m : ℕ} (hm : ¬ IsPrimePow m) :
    unitaryHeckeVonMangoldtCoeff χ hχ m = 0 := by
  rw [unitaryHeckeVonMangoldtCoeff, TauCeti.normCoeff_eq_sum_normFiber]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  by_contra hne
  have hIpp : IsPrimePow (I : Ideal (𝓞 K)) :=
    ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1
  obtain ⟨P, e, hP, he, hpow⟩ := hIpp
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hP0 : P ≠ ⊥ := hP.ne_zero
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hP0⟩
  have hN : Ideal.absNorm (I : Ideal (𝓞 K)) =
      (TauCeti.rationalPrimeBelow v) ^ (Ideal.inertiaDeg P ℤ * e) := by
    rw [← hpow, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow v, ← pow_mul]
  have hm_eq : m = (TauCeti.rationalPrimeBelow v) ^ (Ideal.inertiaDeg P ℤ * e) := by
    rw [← (TauCeti.mem_normFiber K).mp hI, hN]
  have hm_pp : IsPrimePow m := by
    rw [hm_eq]
    exact (TauCeti.prime_rationalPrimeBelow v).isPrimePow.pow
      (mul_ne_zero (Ideal.inertiaDeg_pos P ℤ).ne' he.ne')
  exact hm hm_pp

/-- The modulus of `unitaryHeckeVonMangoldtCoeff χ hχ m` is bounded by `[K : ℚ] * log m`. -/
theorem norm_unitaryHeckeVonMangoldtCoeff_le_finrank_mul_log
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (m : ℕ) :
    ‖unitaryHeckeVonMangoldtCoeff χ hχ m‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  classical
  by_cases hm : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := hm
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    rw [unitaryHeckeVonMangoldtCoeff, TauCeti.normCoeff_eq_sum_normFiber]
    set F : Finset ((Ideal (𝓞 K))⁰) :=
      (TauCeti.normFiber K (p ^ k)).filter (fun I ↦ IsPrimePow (I : Ideal (𝓞 K)))
    have hsum_eq : ∑ I ∈ TauCeti.normFiber K (p ^ k),
        (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform I =
        ∑ I ∈ F,
          (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform I := by
      refine (Finset.sum_filter_of_ne fun I _ hne ↦ ?_).symm
      exact ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1
    rw [hsum_eq]
    -- Every `I ∈ F` is a power of a unique height-one prime lying over `p`.
    have hpZ_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hp_nat.ne_zero
    have hpZ_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_nat.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_nat)
    have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hpZ_prime.isMaximal hpZ_ne
    set S : Finset (Ideal (𝓞 K)) :=
      IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
    -- Map each `I ∈ F` to its prime base `hI.choose` in `S`.
    let base : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K) := fun I ↦
      if h : IsPrimePow (I : Ideal (𝓞 K)) then h.choose else ⊥
    have hbase_mem : ∀ I ∈ F, base I ∈ S := by
      intro I hI
      have hIpp : IsPrimePow (I : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI).2
      have hIfib : I ∈ TauCeti.normFiber K (p ^ k) := (Finset.mem_filter.mp hI).1
      set P : Ideal (𝓞 K) := hIpp.choose
      set e : ℕ := hIpp.choose_spec.choose
      have hP : Prime P := hIpp.choose_spec.choose_spec.1
      have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
      have he : 0 < e := hIpp.choose_spec.choose_spec.2.1
      have hpow : P ^ e = (I : Ideal (𝓞 K)) := hIpp.choose_spec.choose_spec.2.2
      have hNdvd : Ideal.absNorm P ∣ p ^ k := by
        have h1 : Ideal.absNorm (P ^ e) = p ^ k := by
          rw [hpow, (TauCeti.mem_normFiber K).mp hIfib]
        rw [← h1, map_pow]
        exact dvd_pow_self _ he.ne'
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp_nat).mp hNdvd
      have hmemP : (p : 𝓞 K) ∈ P := by
        have h1 := Ideal.absNorm_mem P
        rw [hj, Nat.cast_pow] at h1
        exact hPprime.mem_of_pow_mem j h1
      have hLies : P.LiesOver (Ideal.span {(p : ℤ)}) :=
        (Ideal.liesOver_span_iff hPprime.ne_top (Nat.prime_iff_prime_int.mp hp_nat)).mpr
          (by simpa using hmemP)
      change (if h : IsPrimePow (I : Ideal (𝓞 K)) then h.choose else ⊥) ∈ S
      rw [dite_eq_left hIpp]
      exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 K)).mpr ⟨hPprime, hLies⟩
    -- `base` is injective on `F`: powers of the same prime of norm `p ^ k` have the same exponent.
    have hbase_inj : Set.InjOn base (F : Set ((Ideal (𝓞 K))⁰)) := by
      intro I hI J hJ hbase_eq
      have hIpp : IsPrimePow (I : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI).2
      have hJpp : IsPrimePow (J : Ideal (𝓞 K)) := (Finset.mem_filter.mp hJ).2
      have hIfib : I ∈ TauCeti.normFiber K (p ^ k) := (Finset.mem_filter.mp hI).1
      have hJfib : J ∈ TauCeti.normFiber K (p ^ k) := (Finset.mem_filter.mp hJ).1
      set P₁ : Ideal (𝓞 K) := hIpp.choose
      set e₁ : ℕ := hIpp.choose_spec.choose
      set P₂ : Ideal (𝓞 K) := hJpp.choose
      set e₂ : ℕ := hJpp.choose_spec.choose
      have hP₁ : Prime P₁ := hIpp.choose_spec.choose_spec.1
      have hpowI : P₁ ^ e₁ = (I : Ideal (𝓞 K)) := hIpp.choose_spec.choose_spec.2.2
      have hpowJ : P₂ ^ e₂ = (J : Ideal (𝓞 K)) := hJpp.choose_spec.choose_spec.2.2
      have hPeq : P₁ = P₂ := by
        simpa [base, dite_eq_left hIpp, dite_eq_left hJpp, P₁, P₂] using hbase_eq
      have hNP_gt : 1 < Ideal.absNorm P₁ := TauCeti.one_lt_absNorm_of_prime hP₁
      have hNpow : Ideal.absNorm P₁ ^ e₁ = Ideal.absNorm P₁ ^ e₂ := by
        calc Ideal.absNorm P₁ ^ e₁
            = Ideal.absNorm (P₁ ^ e₁) := (map_pow _ _ _).symm
          _ = Ideal.absNorm (I : Ideal (𝓞 K)) := by rw [hpowI]
          _ = p ^ k := (TauCeti.mem_normFiber K).mp hIfib
          _ = Ideal.absNorm (J : Ideal (𝓞 K)) := ((TauCeti.mem_normFiber K).mp hJfib).symm
          _ = Ideal.absNorm (P₂ ^ e₂) := by rw [hpowJ]
          _ = Ideal.absNorm P₁ ^ e₂ := by rw [← hPeq, map_pow]
      have he_eq : e₁ = e₂ := Nat.pow_right_injective hNP_gt hNpow
      apply Subtype.ext
      rw [← hpowI, ← hpowJ, hPeq, he_eq]
    have hFcard : F.card ≤ Module.finrank ℚ K :=
      (Finset.card_le_card_of_injOn base (fun I hI ↦ hbase_mem I hI) hbase_inj).trans
        (TauCeti.NumberField.card_primesOverFinset_le_finrank (K := K) (p := Ideal.span {(p : ℤ)}))
    have hlog_nn : 0 ≤ Real.log ((p ^ k : ℕ) : ℝ) := Real.log_natCast_nonneg _
    calc ‖∑ I ∈ F, (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform I‖
        ≤ ∑ I ∈ F, ‖(unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform I‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _I ∈ F, Real.log ((p ^ k : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hIfib : I ∈ TauCeti.normFiber K (p ^ k) := (Finset.mem_filter.mp hI).1
            rw [IdealArithmeticFunction.vonMangoldtTransform_apply, norm_mul,
              UnitaryIdealWeight.toIdealArithmeticFunction_apply]
            calc ‖(unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K))‖ *
                    ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖
                ≤ 1 * Real.log (Ideal.absNorm (I : Ideal (𝓞 K))) :=
                    mul_le_mul ((unitaryHeckeWeight χ hχ).norm_le_one _)
                      (IdealArithmeticFunction.norm_vonMangoldt_le_log I)
                      (norm_nonneg _) zero_le_one
              _ = Real.log ((p ^ k : ℕ) : ℝ) := by
                    rw [one_mul, (TauCeti.mem_normFiber K).mp hIfib]
      _ = (F.card : ℝ) * Real.log ((p ^ k : ℕ) : ℝ) := by simp
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log ((p ^ k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFcard) hlog_nn
  · rw [unitaryHeckeVonMangoldtCoeff_eq_zero_of_not_isPrimePow χ hχ hm, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg m)

/-- The modulus of `unitaryHeckeVonMangoldtCoeff χ hχ m` is bounded by `[K : ℚ] ^ 2 * log m`. -/
theorem norm_unitaryHeckeVonMangoldtCoeff_le_finrank_sq_mul_log
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (m : ℕ) :
    ‖unitaryHeckeVonMangoldtCoeff χ hχ m‖ ≤ (Module.finrank ℚ K : ℝ) ^ 2 * Real.log (m : ℝ) := by
  refine (norm_unitaryHeckeVonMangoldtCoeff_le_finrank_mul_log χ hχ m).trans ?_
  have hd : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsq : (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (Real.log_natCast_nonneg m)

/-- The von Mangoldt coefficients satisfy `A_m = O(log m)`. -/
theorem unitaryHeckeVonMangoldtCoeff_isBigO_log (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (fun m : ℕ ↦ unitaryHeckeVonMangoldtCoeff χ hχ m) =O[Filter.atTop]
      fun m : ℕ ↦ Real.log (m : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (Module.finrank ℚ K : ℝ) ?_
  filter_upwards with m
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact norm_unitaryHeckeVonMangoldtCoeff_le_finrank_mul_log χ hχ m

private theorem idealAbscissaOfAbsConv_unitaryHeckeWeight_lt_re
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    TauCeti.idealAbscissaOfAbsConv K
      (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction < s.re :=
  TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded
    (f := (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction) (C := 1)
    (fun I ↦ by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact (unitaryHeckeWeight χ hχ).norm_le_one _)
    hs

/-- On `Re s > 1`, the Dirichlet series of `unitaryHeckeVonMangoldtCoeff` converges to
`-logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s`. -/
theorem LSeriesHasSum_unitaryHeckeVonMangoldtCoeff (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (unitaryHeckeVonMangoldtCoeff χ hχ) s
      (-logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s) := by
  set w := unitaryHeckeWeight χ hχ
  have habs := idealAbscissaOfAbsConv_unitaryHeckeWeight_lt_re χ hχ hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.1 habs
  have hhas : HasSum (TauCeti.idealTerm K w.toIdealArithmeticFunction.vonMangoldtTransform s)
      (-logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s) := by
    rw [unitaryHeckeCoeff, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hlog, neg_neg]
    exact hsum.hasSum
  exact TauCeti.regroupByNorm K hhas

/-! ### 4. Log-derivative bound on `Re s > 1` and Euler-product logarithm -/

/-- On `Re s > 1`, `‖logDeriv L(s, χ)‖ ≤ (-logDeriv ζ_K (Re s)).re`. -/
theorem norm_logDeriv_unitaryHeckeLSeries_le (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s‖ ≤
      (-logDeriv (dedekindZeta K) (s.re : ℂ)).re := by
  set w := unitaryHeckeWeight χ hχ
  have habs := idealAbscissaOfAbsConv_unitaryHeckeWeight_lt_re χ hχ hs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.1 habs
  have hsum_w := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hhas_ζ := TauCeti.hasSum_idealTerm_vonMangoldt (K := K) (s := (s.re : ℂ)) (by simpa using hs)
  have hnorm_term (A : (Ideal (𝓞 K))⁰) :
      ‖TauCeti.idealTerm K w.1.toIdealArithmeticFunction.vonMangoldtTransform s A‖ ≤
        (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (s.re : ℂ) A).re := by
    have hre_eq : (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (s.re : ℂ) A).re =
        ‖TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (s.re : ℂ) A‖ := by
      have hNpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
      have hcpow : ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (s.re : ℂ)) =
          (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ s.re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hNpos.le]
      rw [TauCeti.norm_idealTerm, TauCeti.idealTerm_def, Complex.ofReal_re, hcpow,
        Complex.div_ofReal_re]
      congr 1
      have him : ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).im = 0 :=
        IdealArithmeticFunction.vonMangoldt_im
      have hre_nn : 0 ≤ ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).re :=
        IdealArithmeticFunction.vonMangoldt_re_nonneg
      have heq : (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A =
          (((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      conv_rhs => rw [heq, Complex.norm_real, Real.norm_of_nonneg hre_nn]
    rw [hre_eq, TauCeti.norm_idealTerm, TauCeti.norm_idealTerm, Complex.ofReal_re,
      IdealArithmeticFunction.vonMangoldtTransform_apply, norm_mul,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
    have hle : ‖w.1 (A : Ideal (𝓞 K))‖ *
        ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A‖ ≤
        ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (w.norm_le_one _)
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hre_ζ : (-logDeriv (dedekindZeta K) (s.re : ℂ)).re =
      ∑' A : (Ideal (𝓞 K))⁰,
        (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (s.re : ℂ) A).re := by
    have h1 := (Complex.reCLM.hasSum hhas_ζ).tsum_eq
    simpa [logDeriv_apply, neg_div] using h1.symm
  rw [unitaryHeckeCoeff, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hlog, norm_neg, hre_ζ]
  exact (norm_tsum_le_tsum_norm hsum_w.norm).trans
    (hsum_w.norm.tsum_le_tsum hnorm_term (Complex.reCLM.hasSum hhas_ζ).summable)

end

/-- Uniformly over all `σ > 1`, `(-logDeriv ζ_K σ).re ≤ A / min (σ - 1) 1` for a constant
`A > 0` depending only on `K`. -/
theorem exists_bound_neg_logDeriv_dedekindZeta (K : Type*) [Field K] [NumberField K] :
    ∃ A > (0 : ℝ), ∀ σ : ℝ, 1 < σ →
      (-logDeriv (dedekindZeta K) (σ : ℂ)).re ≤ A / min (σ - 1) 1 := by
  obtain ⟨G, hG_cont, hG_eq⟩ := TauCeti.exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub K
  set S : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2
  have hS_comp : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hS_sub : S ⊆ {s : ℂ | 1 ≤ s.re} := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hσ.1
  have hnorm_cont : ContinuousOn (fun s ↦ ‖G s‖) S :=
    (hG_cont.mono hS_sub).norm
  have hS_ne : S.Nonempty := ⟨(1 : ℂ), ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩⟩
  obtain ⟨s₀, -, hs₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hnorm_cont
  set M : ℝ := max ‖G s₀‖ 0
  have hA_Ioc : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-logDeriv (dedekindZeta K) (σ : ℂ)).re ≤ (1 + M) / (σ - 1) := by
    intro σ hσ1 hσ2
    have hG_σ : G (σ : ℂ) = -logDeriv (dedekindZeta K) (σ : ℂ) - 1 / ((σ : ℂ) - 1) := by
      simpa [logDeriv_apply, neg_div] using hG_eq (σ : ℂ) (by simpa using hσ1)
    have hre_eq : (-logDeriv (dedekindZeta K) (σ : ℂ)).re =
        (G (σ : ℂ)).re + 1 / (σ - 1) := by
      have h1 := congrArg Complex.re hG_σ
      have h2 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
        have : (1 : ℂ) / ((σ : ℂ) - 1) = (((1 : ℝ) / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      simp only [Complex.sub_re, h2] at h1
      linarith
    have hG_bound : (G (σ : ℂ)).re ≤ M := by
      calc (G (σ : ℂ)).re ≤ ‖G (σ : ℂ)‖ := Complex.re_le_norm _
        _ ≤ ‖G s₀‖ := hs₀_max ⟨σ, ⟨hσ1.le, hσ2⟩, rfl⟩
        _ ≤ M := le_max_left _ _
    have hσ_sub_pos : 0 < σ - 1 := sub_pos.mpr hσ1
    have hσ_sub_le : σ - 1 ≤ 1 := by linarith
    have hM_le : M ≤ M / (σ - 1) := by
      rw [le_div_iff₀ hσ_sub_pos]
      nlinarith [le_max_right ‖G s₀‖ 0]
    rw [hre_eq, add_div]
    linarith
  refine ⟨1 + M, by positivity, fun σ hσ ↦ ?_⟩
  by_cases hσ2 : σ ≤ 2
  · rw [min_eq_left (by linarith)]
    exact hA_Ioc σ hσ hσ2
  · push Not at hσ2
    rw [min_eq_right (by linarith), div_one]
    have hhas_s := TauCeti.hasSum_idealTerm_vonMangoldt (K := K) (s := (σ : ℂ))
      (by simpa using hσ)
    have hhas_2 := TauCeti.hasSum_idealTerm_vonMangoldt (K := K) (s := (2 : ℂ))
      (by norm_num)
    have hre_eq (x : ℝ) (hx : 1 < x) :
        (-logDeriv (dedekindZeta K) (x : ℂ)).re =
          ∑' A : (Ideal (𝓞 K))⁰,
            ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).re /
              (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ x := by
      have hhas := TauCeti.hasSum_idealTerm_vonMangoldt (K := K) (s := (x : ℂ))
        (by simpa using hx)
      have h1 : (-logDeriv (dedekindZeta K) (x : ℂ)).re =
          ∑' I : (Ideal (𝓞 K))⁰,
            (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (x : ℂ) I).re := by
        simpa [logDeriv_apply, neg_div] using (Complex.reCLM.hasSum hhas).tsum_eq.symm
      rw [h1]
      refine tsum_congr fun I ↦ ?_
      have hNpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
      have hcpow : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (x : ℂ)) =
          (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hNpos.le]
      rw [TauCeti.idealTerm_def, hcpow, Complex.div_ofReal_re]
    have hmono : (-logDeriv (dedekindZeta K) (σ : ℂ)).re ≤
        (-logDeriv (dedekindZeta K) ((2 : ℝ) : ℂ)).re := by
      rw [hre_eq σ hσ, hre_eq 2 one_lt_two]
      have hsum_s : Summable fun I : (Ideal (𝓞 K))⁰ ↦
          ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ σ := by
        refine (Complex.reCLM.hasSum hhas_s).summable.congr fun I ↦ ?_
        have hNpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
          Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
        have hcpow : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (σ : ℂ)) =
            (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hNpos.le]
        change (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (σ : ℂ) I).re = _
        rw [TauCeti.idealTerm_def, hcpow, Complex.div_ofReal_re]
      have hsum_2 : Summable fun I : (Ideal (𝓞 K))⁰ ↦
          ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ) := by
        refine (Complex.reCLM.hasSum hhas_2).summable.congr fun I ↦ ?_
        have hNpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
          Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
        have hcpow : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (2 : ℂ)) =
            (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.ofReal_cpow hNpos.le]
        change (TauCeti.idealTerm K IdealArithmeticFunction.vonMangoldt (2 : ℂ) I).re = _
        rw [TauCeti.idealTerm_def, hcpow, Complex.div_ofReal_re]
      refine hsum_s.tsum_le_tsum (fun I ↦ ?_) hsum_2
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
        exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
      exact div_le_div_of_nonneg_left IdealArithmeticFunction.vonMangoldt_re_nonneg
        (Real.rpow_pos_of_pos (by linarith) 2)
        (Real.rpow_le_rpow_of_exponent_le hN1 hσ2.le)
    refine hmono.trans ?_
    have h2 := hA_Ioc 2 one_lt_two le_rfl
    norm_num at h2
    exact h2

/-- Uniformly over all unitary Hecke characters `χ` of `K` and all `s` with `Re s > 1`,
`‖logDeriv L(s, χ)‖ ≤ A / min (Re s - 1) 1`. -/
theorem exists_bound_norm_logDeriv_unitaryHeckeLSeries (K : Type*) [Field K] [NumberField K] :
    ∃ A > (0 : ℝ), ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ}, 1 < s.re →
      ‖logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s‖ ≤ A / min (s.re - 1) 1 := by
  obtain ⟨A, hA_pos, hA⟩ := exists_bound_neg_logDeriv_dedekindZeta K
  exact ⟨A, hA_pos, fun χ hχ {s} hs ↦
    (norm_logDeriv_unitaryHeckeLSeries_le χ hχ hs).trans (hA s.re hs)⟩

section

variable {K : Type*} [Field K] [NumberField K]

/-- The Euler-product logarithm series `Z_{F,χ}(s) = ∑_{P, m ≥ 1} (χ(P) / N(P) ^ s) ^ m / m`
for a unitary Hecke character `χ`. -/
def unitaryHeckeLogSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0) (s : ℂ) : ℂ :=
  ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
    ((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) /
      ((pe.2 : ℂ) + 1)

/-- Defining equation of `unitaryHeckeLogSeries`. -/
theorem unitaryHeckeLogSeries_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) (s : ℂ) :
    unitaryHeckeLogSeries χ hχ s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        ((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1) :=
  (rfl)

/-- On `Re s > 1`, `Complex.exp (unitaryHeckeLogSeries χ hχ s)` equals
`LSeries (unitaryHeckeCoeff χ hχ) s`. -/
theorem exp_unitaryHeckeLogSeries_eq (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (unitaryHeckeLogSeries χ hχ s) = LSeries (unitaryHeckeCoeff χ hχ) s := by
  have hsum : Summable
      (TauCeti.idealTerm K (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction s) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
  rw [unitaryHeckeCoeff, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  exact (unitaryHeckeWeight χ hχ).1.exp_tsum_prime_pow_eq_LSeries hsum

/-- `unitaryHeckeLogSeries χ hχ` is holomorphic on `{s : ℂ | 1 < s.re}`. -/
theorem differentiableOn_unitaryHeckeLogSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    DifferentiableOn ℂ (unitaryHeckeLogSeries χ hχ) {s : ℂ | 1 < s.re} := by
  intro s hs
  have habs := idealAbscissaOfAbsConv_unitaryHeckeWeight_lt_re χ hχ hs
  exact ((unitaryHeckeWeight χ hχ).1.hasDerivAt_tsum_prime_pow
    habs).differentiableAt.differentiableWithinAt

/-- On `Re s > 1`, the derivative of `unitaryHeckeLogSeries χ hχ` equals the logarithmic
derivative of `LSeries (unitaryHeckeCoeff χ hχ)`. -/
theorem deriv_unitaryHeckeLogSeries_eq_logDeriv (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (unitaryHeckeLogSeries χ hχ) s = logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s := by
  set w := unitaryHeckeWeight χ hχ
  have habs := idealAbscissaOfAbsConv_unitaryHeckeWeight_lt_re χ hχ hs
  have hderiv : HasDerivAt (unitaryHeckeLogSeries χ hχ) _ s :=
    w.1.hasDerivAt_tsum_prime_pow habs
  rw [hderiv.deriv, unitaryHeckeCoeff,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    w.1.logDeriv_LSeries_eq_tsum_prime_pow habs]

/-- On `Re s > 1`, `‖unitaryHeckeLogSeries χ hχ s‖` is dominated by
`Real.log (dedekindZeta K (s.re : ℂ)).re`. -/
theorem norm_unitaryHeckeLogSeries_le (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    ‖unitaryHeckeLogSeries χ hχ s‖ ≤ Real.log (dedekindZeta K (s.re : ℂ)).re := by
  set w := unitaryHeckeWeight χ hχ
  set w₁ := unitaryHeckeWeight (1 : HeckeCharacter K) HeckeCharacter.shift_one
  have hsum_w : Summable (TauCeti.idealTerm K w.1.toIdealArithmeticFunction s) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w hs
  have hsum_1 : Summable (TauCeti.idealTerm K w₁.1.toIdealArithmeticFunction (s.re : ℂ)) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w₁ (s := (s.re : ℂ))
      (by simpa using hs)
  have hlog1 : (unitaryHeckeLogSeries (1 : HeckeCharacter K)
      HeckeCharacter.shift_one (s.re : ℂ)).re =
      Real.log (dedekindZeta K (s.re : ℂ)).re := by
    have htaylor := w₁.1.tsum_prime_pow_eq_tsum_neg_log_one_sub hsum_1
    rw [unitaryHeckeLogSeries, htaylor, TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs]
    have hcongr (P : HeightOneSpectrum (𝓞 K)) :
        -Complex.log (1 - w₁.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ)) =
        ((-Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re)) : ℝ) : ℂ) := by
      have hpos : 0 ≤ 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      rw [Complex.ofReal_neg, Complex.ofReal_log hpos, show w₁ = 1 from unitaryHeckeWeight_one,
        UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, ite_eq_right P.ne_bot]
      push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      rw [Complex.cpow_neg, one_div]
    rw [tsum_congr hcongr, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [← hlog1]
  have htsum_w := Complex.summable_taylorSeries_neg_log
    (r := fun P : HeightOneSpectrum (𝓞 K) ↦ w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)
    (w.1.summable_div_of_summable_idealTerm hsum_w)
    (w.1.norm_div_lt_one_of_summable_idealTerm hsum_w)
  have htsum_1 := Complex.summable_taylorSeries_neg_log
    (r := fun P : HeightOneSpectrum (𝓞 K) ↦
      w₁.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ))
    (w₁.1.summable_div_of_summable_idealTerm hsum_1)
    (w₁.1.norm_div_lt_one_of_summable_idealTerm hsum_1)
  have hre_1 : (unitaryHeckeLogSeries (1 : HeckeCharacter K)
      HeckeCharacter.shift_one (s.re : ℂ)).re =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        ((w₁.1 pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (s.re : ℂ)) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1)).re :=
    (Complex.reCLM.hasSum htsum_1.hasSum).tsum_eq.symm
  rw [unitaryHeckeLogSeries, hre_1]
  refine (norm_tsum_le_tsum_norm htsum_w.norm).trans ?_
  refine htsum_w.norm.tsum_le_tsum (fun pe ↦ ?_) (Complex.reCLM.hasSum htsum_1.hasSum).summable
  have h1val : w₁.1 pe.1.asIdeal = 1 := by
    rw [show w₁ = 1 from unitaryHeckeWeight_one, UnitaryIdealWeight.val_one,
      MultiplicativeIdealWeight.one_apply, ite_eq_right pe.1.ne_bot]
  have hNpos_nat : 0 < Ideal.absNorm pe.1.asIdeal :=
    Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm pe.1)
  have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hcpow : ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (s.re : ℂ)) =
      (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ s.re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hNpos.le]
  have hrhs : ((w₁.1 pe.1.asIdeal /
      (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (s.re : ℂ)) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1)).re =
      (1 / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ s.re) ^ (pe.2 + 1) / ((pe.2 : ℝ) + 1) := by
    rw [h1val, hcpow]
    have hcast : ((((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ s.re) ^ (pe.2 + 1) /
        ((pe.2 : ℝ) + 1) : ℝ) : ℂ) =
        ((1 : ℂ) / (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ s.re : ℝ) : ℂ)) ^ (pe.2 + 1) /
          ((pe.2 : ℂ) + 1) := by
      push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  rw [hrhs, norm_div, norm_pow, norm_div, Complex.norm_natCast_cpow_of_pos hNpos_nat]
  have hdenom : ‖((pe.2 : ℂ) + 1)‖ = (pe.2 : ℝ) + 1 := by
    have : ((pe.2 : ℂ) + 1) = (((pe.2 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hdenom]
  gcongr
  exact w.norm_le_one _

end

/-- Uniformly over all unitary Hecke characters `χ` of `K` and all `s` with `Re s > 1`,
`‖unitaryHeckeLogSeries χ hχ s‖ ≤ log (C / min (Re s - 1) 1)`. -/
theorem exists_bound_norm_unitaryHeckeLogSeries (K : Type*) [Field K] [NumberField K] :
    ∃ C > (0 : ℝ), ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ}, 1 < s.re →
      ‖unitaryHeckeLogSeries χ hχ s‖ ≤ Real.log (C / min (s.re - 1) 1) := by
  -- Bound `(dedekindZeta K σ).re ≤ C / (σ - 1)` on `1 < σ ≤ 2`, and monotone for `σ > 2`.
  obtain ⟨G, hG_diff, hG_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  set S : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2
  have hS_comp : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hS_sub : S ⊆ {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hσ.1
  have hS_ne : S.Nonempty := ⟨(1 : ℂ), ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩⟩
  obtain ⟨s₀, -, hs₀_max⟩ := hS_comp.exists_isMaxOn hS_ne ((hG_diff.continuousOn.mono hS_sub).norm)
  set ρ : ℝ := NumberField.dedekindZeta_residue K
  have hρ_pos : 0 < ρ := NumberField.dedekindZeta_residue_pos K
  set C : ℝ := max (ρ + max ‖G s₀‖ 0) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun χ hχ {s} hs ↦ ?_⟩
  refine (norm_unitaryHeckeLogSeries_le χ hχ hs).trans ?_
  have hζ_le (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
      (dedekindZeta K (σ : ℂ)).re ≤ C / (σ - 1) := by
    have h1 := congrArg Complex.re (hG_eq (σ : ℂ) (by simpa using hσ1))
    have h2 : ((ρ : ℂ) / ((σ : ℂ) - 1)).re = ρ / (σ - 1) := by
      have : (ρ : ℂ) / ((σ : ℂ) - 1) = ((ρ / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp only [Complex.sub_re, h2] at h1
    have hG_le : (G (σ : ℂ)).re ≤ max ‖G s₀‖ 0 := by
      calc (G (σ : ℂ)).re ≤ ‖G (σ : ℂ)‖ := Complex.re_le_norm _
        _ ≤ ‖G s₀‖ := hs₀_max ⟨σ, ⟨hσ1.le, hσ2⟩, rfl⟩
        _ ≤ max ‖G s₀‖ 0 := le_max_left _ _
    have hσ_sub_pos : 0 < σ - 1 := sub_pos.mpr hσ1
    have hσ_sub_le : σ - 1 ≤ 1 := by linarith
    have hM_le : max ‖G s₀‖ 0 ≤ max ‖G s₀‖ 0 / (σ - 1) := by
      rw [le_div_iff₀ hσ_sub_pos]
      nlinarith [le_max_right ‖G s₀‖ 0]
    have hρM_le : (ρ + max ‖G s₀‖ 0) / (σ - 1) ≤ C / (σ - 1) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hσ_sub_pos.le
    rw [add_div] at hρM_le
    linarith
  by_cases hs2 : s.re ≤ 2
  · rw [min_eq_left (by linarith)]
    exact Real.log_le_log (TauCeti.dedekindZeta_re_pos hs) (hζ_le s.re hs hs2)
  · push Not at hs2
    rw [min_eq_right (by linarith), div_one]
    -- Monotonicity of `Real.log (dedekindZeta K σ).re` in `σ > 1` via its prime-log sum.
    have hmono : Real.log (dedekindZeta K (s.re : ℂ)).re ≤
        Real.log (dedekindZeta K ((2 : ℝ) : ℂ)).re := by
      rw [TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs,
        TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub one_lt_two]
      refine (TauCeti.summable_neg_log_one_sub_absNorm_rpow hs).tsum_le_tsum (fun P ↦ ?_)
        (TauCeti.summable_neg_log_one_sub_absNorm_rpow one_lt_two)
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).le
      have hpow_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤
          (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hpos2 : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
        linarith [P.absNorm_rpow_neg_le_half (by norm_num : (1 : ℝ) ≤ 2)]
      exact neg_le_neg (Real.log_le_log hpos2 (by linarith))
    have hlog2_le : Real.log (dedekindZeta K ((2 : ℝ) : ℂ)).re ≤ Real.log C := by
      refine Real.log_le_log (TauCeti.dedekindZeta_re_pos one_lt_two) ?_
      have h2 := hζ_le 2 one_lt_two le_rfl
      norm_num at h2
      exact h2
    exact hmono.trans hlog2_le

end

end HeckeAnalytic
