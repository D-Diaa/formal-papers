/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.RankOneHecke
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
public import TauCeti.NumberTheory.LSeries.Landau

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Dedekind Rankin–Selberg Convolution Inversion and Landau Abscissa Reduction

Building on `PaperLib.NumberTheory.Automorphic.SatakeMultiplicity`,
`PaperLib.NumberTheory.AutomorphicForm.RankinSelbergSchur`, and `TauCeti`'s Dedekind-domain
ideal Dirichlet series and Landau abscissa machinery, this module develops the ideal-level
Rankin–Selberg convolution algebra, dual-Schur AM–GM bounds, Möbius inversion, and abscissa
reduction over arbitrary number fields $F$:

1. **Dedekind Rankin–Selberg ideal arithmetic functions and prime-power series**:
   `AutomorphicForm.partialRankinIdealFun`, `AutomorphicForm.partialRankinMoebiusIdealFun`,
   `AutomorphicForm.partialSelfRankinIdealFun`, coprime multiplicativity, prime-power formal power
   series factorizations (`AutomorphicForm.mk_partialRankinIdealFun_primeIdealPow_of_mem`,
   `AutomorphicForm.mk_partialRankinIdealFun_primeIdealPow_of_notMem`,
   `AutomorphicForm.mk_convolution_primeIdealPow`), and exact Dirichlet convolution inversion
   `AutomorphicForm.partialRankinIdealFun_convolution_moebius`.
2. **Dual-Schur AM–GM domination and automatic half-plane nonvanishing**:
   `AutomorphicForm.norm_partialRankinIdealFun_le_half_add`,
   `AutomorphicForm.norm_partialRankinMoebiusIdealFun_le_half_add`,
   `AutomorphicForm.conjugate_LSeries_partialStandardL`, and
   `AutomorphicForm.summable_and_LSeries_ne_zero_of_selfRankin_summable`, showing that summability
   of the self-Rankin–Selberg ideal series at $s$ ($\mathrm{Re}(s) > 1$) forces convergence and
   nonvanishing of $L^S(s, \pi)$.
3. **Polynomial Satake abscissa finiteness and Landau abscissa drop**:
   `AutomorphicForm.idealAbscissaOfAbsConv_partialSelfRankinIdealFun_ne_top` and
   `AutomorphicForm.abscissaOfAbsConv_partialSelfRankin_le_one_of_continuation`, proving that any
   analytic continuation of the nonnegative self-Rankin–Selberg `LSeries` to `{s : ℂ | 1 < s.re}`
   automatically lowers `idealAbscissaOfAbsConv` and `LSeries.abscissaOfAbsConv` to $\le 1$.

## Main declarations

- `AutomorphicForm.partialRankinIdealFun`,
  `AutomorphicForm.partialRankinMoebiusIdealFun`,
  `AutomorphicForm.partialSelfRankinIdealFun`,
  `AutomorphicForm.partialStandardLIdealCoeff_eq_partialRankinIdealFun`.
- `AutomorphicForm.eq_of_mk_primeIdealPow_eq`,
  `AutomorphicForm.mk_convolution_primeIdealPow`,
  `AutomorphicForm.mk_partialRankinIdealFun_primeIdealPow_of_mem`,
  `AutomorphicForm.mk_partialRankinIdealFun_primeIdealPow_of_notMem`,
  `AutomorphicForm.partialRankinIdealFun_convolution_moebius`.
- `AutomorphicForm.norm_partialRankinIdealFun_le_half_add`,
  `AutomorphicForm.norm_partialRankinMoebiusIdealFun_le_half_add`,
  `AutomorphicForm.conjugate_LSeries_partialStandardL`,
  `AutomorphicForm.summable_and_LSeries_ne_zero_of_selfRankin_summable`.
- `AutomorphicForm.idealAbscissaOfAbsConv_partialSelfRankinIdealFun_ne_top`,
  `AutomorphicForm.abscissaOfAbsConv_partialSelfRankin_le_one_of_continuation`.
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open Complex Filter IsDedekindDomain Matrix _root_.NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder _root_.NumberField nonZeroDivisors Topology

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.IsobaricKernel

section DedekindRankinInversion

variable {F : Type*} [Field F] [NumberField F]

/-! ### 1. Dedekind Rankin–Selberg Ideal Functions and Möbius Inversion -/

/-- Partial unramified Rankin–Selberg ideal arithmetic function outside a finite set `S` of finite
places of `F`, sending a nonzero integral ideal `I` to `unramifiedRankinCoeff` with Satake tuples
zeroed on `S`. -/
def partialRankinIdealFun {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) : IdealArithmeticFunction F :=
  fun I ↦ unramifiedRankinCoeff
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
    (I : Ideal (𝓞 F))

theorem partialRankinIdealFun_def {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    partialRankinIdealFun S A B =
      fun (I : (Ideal (𝓞 F))⁰) ↦ unramifiedRankinCoeff
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
        (I : Ideal (𝓞 F)) := by
  rfl

@[simp, grind =]
theorem partialRankinIdealFun_apply {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (I : (Ideal (𝓞 F))⁰) :
    partialRankinIdealFun S A B I =
      unramifiedRankinCoeff
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
        (I : Ideal (𝓞 F)) := by
  rfl

/-- Partial unramified Rankin–Selberg Möbius (inverse-Euler) ideal arithmetic function outside `S`.
-/
def partialRankinMoebiusIdealFun {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) : IdealArithmeticFunction F :=
  fun I ↦ unramifiedRankinMoebius
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
    (I : Ideal (𝓞 F))

theorem partialRankinMoebiusIdealFun_def {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    partialRankinMoebiusIdealFun S A B =
      fun (I : (Ideal (𝓞 F))⁰) ↦ unramifiedRankinMoebius
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
        (I : Ideal (𝓞 F)) := by
  rfl

@[simp, grind =]
theorem partialRankinMoebiusIdealFun_apply {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (I : (Ideal (𝓞 F))⁰) :
    partialRankinMoebiusIdealFun S A B I =
      unramifiedRankinMoebius
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v))
        (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v))
        (I : Ideal (𝓞 F)) := by
  rfl

/-- Partial self-conjugate Rankin–Selberg ideal arithmetic function outside `S`. -/
def partialSelfRankinIdealFun {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) : IdealArithmeticFunction F :=
  partialRankinIdealFun S A (fun v j ↦ star (A v j))

theorem partialSelfRankinIdealFun_def {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) :
    partialSelfRankinIdealFun S A = partialRankinIdealFun S A (fun v j ↦ star (A v j)) := by
  rfl

@[simp, grind =]
theorem partialSelfRankinIdealFun_apply {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (I : (Ideal (𝓞 F))⁰) :
    partialSelfRankinIdealFun S A I =
      partialRankinIdealFun S A (fun v j ↦ star (A v j)) I := by
  rfl

omit [NumberField F] in
private lemma restrict_star_eq {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) :
    (fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j ↦ star (A v j))) =
      fun v j ↦ star (@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ) (A v) j) := by
  ext v j
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv]

private lemma eq_of_isMultiplicative_primeIdealPow {f g : IdealArithmeticFunction F}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ (v : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      f (v.primeIdealPow k) = g (v.primeIdealPow k)) :
    f = g := by
  ext A
  obtain ⟨T, e, hA⟩ := Ideal.exists_eq_prod_pow (I := (A : Ideal (𝓞 F)))
    (nonZeroDivisors.coe_ne_zero A)
  rw [hf.map_prod_pow T e A hA, hg.map_prod_pow T e A hA]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hpow : (⟨P.asIdeal ^ e P,
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩ : (Ideal (𝓞 F))⁰) =
      P.primeIdealPow (e P) := by
    apply Subtype.ext
    exact (P.coe_primeIdealPow (e P)).symm
  rw [hpow]
  exact h P (e P)

/-- Two multiplicative Dedekind ideal arithmetic functions coincide whenever their prime-power
generating formal power series agree at every finite place `v`. -/
theorem eq_of_mk_primeIdealPow_eq {f g : IdealArithmeticFunction F}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      PowerSeries.mk (fun e ↦ f (v.primeIdealPow e)) =
        PowerSeries.mk (fun e ↦ g (v.primeIdealPow e))) :
    f = g :=
  eq_of_isMultiplicative_primeIdealPow hf hg fun v k ↦ by
    have hk := congrArg (PowerSeries.coeff k) (h v)
    simpa using hk

/-- Multiplicativity of `partialRankinIdealFun S A B` on coprime nonzero integral ideals. -/
theorem isMultiplicative_partialRankinIdealFun {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinIdealFun S A B).IsMultiplicative := by
  refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
  · rw [partialRankinIdealFun_apply, Submonoid.coe_one, Ideal.one_eq_top,
      unramifiedRankinCoeff_top]
  · rw [partialRankinIdealFun_apply, partialRankinIdealFun_apply,
      partialRankinIdealFun_apply, Submonoid.coe_mul]
    exact unramifiedRankinCoeff_mul_of_isCoprime _ _
      (AdelicRankinSelberg.QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)

/-- Multiplicativity of `partialRankinMoebiusIdealFun S A B` on coprime nonzero integral ideals. -/
theorem isMultiplicative_partialRankinMoebiusIdealFun {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinMoebiusIdealFun S A B).IsMultiplicative := by
  refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
  · rw [partialRankinMoebiusIdealFun_apply, Submonoid.coe_one, Ideal.one_eq_top,
      unramifiedRankinMoebius_top]
  · rw [partialRankinMoebiusIdealFun_apply, partialRankinMoebiusIdealFun_apply,
      partialRankinMoebiusIdealFun_apply, Submonoid.coe_mul]
    exact unramifiedRankinMoebius_mul_of_isCoprime _ _
      (AdelicRankinSelberg.QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)

/-- Multiplicativity of `partialSelfRankinIdealFun S A`. -/
theorem isMultiplicative_partialSelfRankinIdealFun {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) :
    (partialSelfRankinIdealFun S A).IsMultiplicative :=
  isMultiplicative_partialRankinIdealFun S A (fun v j ↦ star (A v j))

/-- `partialStandardLIdealCoeff S α` coincides with `partialRankinIdealFun` against the trivial
rank-$1$ Satake family `fun _ _ ↦ 1`. -/
theorem partialStandardLIdealCoeff_eq_partialRankinIdealFun {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) :
    partialStandardLIdealCoeff S α =
      partialRankinIdealFun S (fun v j ↦ (α v j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) := by
  have hmult₁ : (partialStandardLIdealCoeff S α).IsMultiplicative := by
    refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
    · rw [partialStandardLIdealCoeff_apply, Submonoid.coe_one, Ideal.one_eq_top,
        unramifiedRankinCoeff_top]
    · rw [partialStandardLIdealCoeff_apply, partialStandardLIdealCoeff_apply,
        partialStandardLIdealCoeff_apply, Submonoid.coe_mul]
      exact unramifiedRankinCoeff_mul_of_isCoprime _ _
        (AdelicRankinSelberg.QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)
  refine eq_of_isMultiplicative_primeIdealPow hmult₁
    (isMultiplicative_partialRankinIdealFun S _ _) fun v k ↦ ?_
  rw [partialStandardLIdealCoeff_apply, partialRankinIdealFun_apply, v.coe_primeIdealPow,
    unramifiedRankinCoeff_prime_pow, unramifiedRankinCoeff_prime_pow]
  congr 1
  ext pq
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv]

private lemma primeIdealPow_ne_one_of_pos (v : HeightOneSpectrum (𝓞 F)) {k : ℕ} (hk : k ≠ 0) :
    v.primeIdealPow k ≠ 1 := by
  intro h1
  have h0 : v.primeIdealPow k = v.primeIdealPow 0 := by
    rw [h1, v.primeIdealPow_zero]
  exact hk (v.primeIdealPow_injective h0)

/-- Formal power series multiplication corresponds to Dedekind Dirichlet convolution along
`v.primeIdealPow`. -/
theorem mk_convolution_primeIdealPow (f g : IdealArithmeticFunction F)
    (v : HeightOneSpectrum (𝓞 F)) :
    PowerSeries.mk (fun e ↦ (f.convolution g) (v.primeIdealPow e)) =
      PowerSeries.mk (fun e ↦ f (v.primeIdealPow e)) *
        PowerSeries.mk (fun e ↦ g (v.primeIdealPow e)) := by
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    IdealArithmeticFunction.convolution_primeIdealPow]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- At any excluded place `v ∈ S`, positive prime powers vanish under `partialRankinIdealFun`. -/
theorem partialRankinIdealFun_primeIdealPow_succ_of_mem {n m : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) (e : ℕ) :
    partialRankinIdealFun S A B (v.primeIdealPow (e + 1)) = 0 := by
  rw [partialRankinIdealFun_apply, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]
  have hz : (fun q : Fin n × Fin m ↦
      (@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ) (A v)) q.1 *
        (@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin m → ℂ) (B v)) q.2) = 0 := by
    ext q
    simp [hv]
  rw [hz, TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [Finset.mem_piAntidiag] at hγ
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin n × Fin m, γ q₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ q : Fin n × Fin m, γ q = 0 := Finset.sum_eq_zero fun q _ ↦ hall q
    exact Nat.succ_ne_zero e (hγ.1.symm.trans h0)
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
  simp [hq₀]

/-- At any excluded place `v ∈ S`, the prime-power formal power series of `partialRankinIdealFun`
is identically `1`. -/
theorem mk_partialRankinIdealFun_primeIdealPow_of_mem {n m : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) :
    PowerSeries.mk (fun e ↦ partialRankinIdealFun S A B (v.primeIdealPow e)) = 1 := by
  ext d
  rcases d with _ | d
  · rw [PowerSeries.coeff_mk, v.primeIdealPow_zero,
      (isMultiplicative_partialRankinIdealFun S A B).1,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one]
  · rw [PowerSeries.coeff_mk, partialRankinIdealFun_primeIdealPow_succ_of_mem A B hv d]
    simp

/-- At any unramified place `v ∉ S`, the prime-power formal power series of `partialRankinIdealFun`
factors into geometric power series over `Fin n × Fin m`. -/
theorem mk_partialRankinIdealFun_primeIdealPow_of_notMem {n m : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    PowerSeries.mk (fun e ↦ partialRankinIdealFun S A B (v.primeIdealPow e)) =
      ∏ q : Fin n × Fin m, PowerSeries.mk (fun e ↦ (A v q.1 * B v q.2) ^ e) := by
  have hfn : (fun e ↦ partialRankinIdealFun S A B (v.primeIdealPow e)) =
      fun e ↦ MvPolynomial.aeval (fun q : Fin n × Fin m ↦ A v q.1 * B v q.2)
        (MvPolynomial.hsymm (Fin n × Fin m) ℂ e) := by
    ext e
    rw [partialRankinIdealFun_apply, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]
    congr 1
    ext q
    simp [hv]
  rw [hfn]
  exact TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun q : Fin n × Fin m ↦ A v q.1 * B v q.2)

/-- **Dedekind Rankin–Selberg Möbius Convolution Inversion**: for every finite set `S` of finite
places and every pair of Satake families `A, B`, the ideal Dirichlet convolution of
`partialRankinIdealFun S A B` and `partialRankinMoebiusIdealFun S A B` equals
`IdealArithmeticFunction.delta`. -/
theorem partialRankinIdealFun_convolution_moebius {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinIdealFun S A B).convolution (partialRankinMoebiusIdealFun S A B) =
      IdealArithmeticFunction.delta := by
  let f := partialRankinIdealFun S A B
  let g := partialRankinMoebiusIdealFun S A B
  have hmult_conv : (f.convolution g).IsMultiplicative :=
    (isMultiplicative_partialRankinIdealFun S A B).convolution
      (isMultiplicative_partialRankinMoebiusIdealFun S A B)
  refine eq_of_mk_primeIdealPow_eq hmult_conv IdealArithmeticFunction.isMultiplicative_delta
    fun v ↦ ?_
  rw [mk_convolution_primeIdealPow]
  have hdelta_ps : PowerSeries.mk
      (fun e ↦ (IdealArithmeticFunction.delta : IdealArithmeticFunction F) (v.primeIdealPow e)) =
      1 := by
    ext d
    rcases d with _ | d
    · rw [PowerSeries.coeff_mk, v.primeIdealPow_zero, IdealArithmeticFunction.delta_one,
        PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    · rw [PowerSeries.coeff_mk,
        IdealArithmeticFunction.delta_of_ne_one
          (primeIdealPow_ne_one_of_pos v (Nat.succ_ne_zero d))]
      simp
  rw [hdelta_ps]
  let A' : HeightOneSpectrum (𝓞 F) → Fin n → ℂ :=
    fun w ↦ @ite _ (w ∈ S) (Classical.propDecidable _) 0 (A w)
  let B' : HeightOneSpectrum (𝓞 F) → Fin m → ℂ :=
    fun w ↦ @ite _ (w ∈ S) (Classical.propDecidable _) 0 (B w)
  have hf_ps : PowerSeries.mk (fun e ↦ f (v.primeIdealPow e)) =
      ∏ q : Fin n × Fin m, PowerSeries.mk (fun e ↦ (A' v q.1 * B' v q.2) ^ e) := by
    have hfun : (fun e ↦ f (v.primeIdealPow e)) =
        fun e ↦ MvPolynomial.aeval (fun q : Fin n × Fin m ↦ A' v q.1 * B' v q.2)
          (MvPolynomial.hsymm (Fin n × Fin m) ℂ e) := by
      ext e
      dsimp only [f]
      rw [partialRankinIdealFun_apply, v.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]
    rw [hfun]
    exact TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) _
  have hg_ps : PowerSeries.mk (fun e ↦ g (v.primeIdealPow e)) =
      ∏ q : Fin n × Fin m, (1 - PowerSeries.C (A' v q.1 * B' v q.2) * PowerSeries.X) := by
    have hfun : (fun e ↦ g (v.primeIdealPow e)) =
        fun e ↦ unramifiedRankinMoebius A' B' (v.asIdeal ^ e) := by
      ext e
      dsimp only [g]
      rw [partialRankinMoebiusIdealFun_apply, v.coe_primeIdealPow]
    rw [hfun, mk_unramifiedRankinMoebius_prime_pow A' B' v, ← Finset.univ_product_univ,
      Finset.prod_product]
  have hgeom : ∀ c : ℂ,
      PowerSeries.mk (fun e ↦ c ^ e) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
    intro c
    ext d
    rcases d with _ | d
    · simp
    · have hmulX : PowerSeries.coeff (d + 1)
          (PowerSeries.mk (fun e ↦ c ^ e) * (PowerSeries.C c * PowerSeries.X)) =
          c ^ (d + 1) := by
        rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
          PowerSeries.coeff_mk, pow_succ]
      have h1 : PowerSeries.coeff (d + 1) (PowerSeries.mk (fun e ↦ c ^ e) * 1) =
          c ^ (d + 1) := by
        rw [mul_one, PowerSeries.coeff_mk]
      have h2 : PowerSeries.mk (fun e ↦ c ^ e) * (1 - PowerSeries.C c * PowerSeries.X) =
          PowerSeries.mk (fun e ↦ c ^ e) * 1 -
            PowerSeries.mk (fun e ↦ c ^ e) * (PowerSeries.C c * PowerSeries.X) :=
        mul_sub _ _ _
      rw [h2, map_sub, h1, hmulX, sub_self]
      simp
  rw [hf_ps, hg_ps, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q _ ↦ hgeom (A' v q.1 * B' v q.2)

/-! ### 2. Dual-Schur AM–GM Bounds and Half-Plane Nonvanishing -/

/-- Pointwise nonnegativity (in the complex order `0 ≤ z`) of `partialSelfRankinIdealFun S A`. -/
theorem partialSelfRankinIdealFun_nonneg {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (I : (Ideal (𝓞 F))⁰) :
    0 ≤ partialSelfRankinIdealFun S A I := by
  rw [partialSelfRankinIdealFun_apply, partialRankinIdealFun_apply, restrict_star_eq]
  rw [Complex.nonneg_iff]
  exact ⟨unramifiedRankinCoeff_self_star_nonneg _ (I : Ideal (𝓞 F)),
    (unramifiedRankinCoeff_self_star_im _ (I : Ideal (𝓞 F))).symm⟩

/-- Pointwise nonnegativity of `normCoeff F (partialSelfRankinIdealFun S A)` on `ℕ`. -/
theorem normCoeff_partialSelfRankinIdealFun_nonneg {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (m : ℕ) :
    0 ≤ normCoeff F (partialSelfRankinIdealFun S A) m := by
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  exact Finset.sum_nonneg fun I _ ↦ partialSelfRankinIdealFun_nonneg S A I

/-- Leading coefficient `(normCoeff F (partialSelfRankinIdealFun S A)) 1 = 1`. -/
theorem normCoeff_partialSelfRankinIdealFun_one {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) :
    normCoeff F (partialSelfRankinIdealFun S A) 1 = 1 := by
  rw [TauCeti.normCoeff_apply_one, partialSelfRankinIdealFun_apply, partialRankinIdealFun_apply,
    Submonoid.coe_one, Ideal.one_eq_top, unramifiedRankinCoeff_top]

/-- **Schur AM–GM Bound for `partialRankinIdealFun`**:
`‖partialRankinIdealFun S A B I‖ ≤ ((partialSelfRankinIdealFun S A I).re +
(partialSelfRankinIdealFun S B I).re) / 2`. -/
theorem norm_partialRankinIdealFun_le_half_add {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (I : (Ideal (𝓞 F))⁰) :
    ‖partialRankinIdealFun S A B I‖ ≤
      ((partialSelfRankinIdealFun S A I).re + (partialSelfRankinIdealFun S B I).re) / 2 := by
  rw [partialRankinIdealFun_apply, partialSelfRankinIdealFun_apply,
    partialSelfRankinIdealFun_apply, partialRankinIdealFun_apply, partialRankinIdealFun_apply,
    restrict_star_eq, restrict_star_eq,
    unramifiedRankinCoeff_eq_sum_schur,
    unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq,
    unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
  let A' : HeightOneSpectrum (𝓞 F) → Fin n → ℂ :=
    fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (A v)
  let B' : HeightOneSpectrum (𝓞 F) → Fin m → ℂ :=
    fun v ↦ @ite _ (v ∈ S) (Classical.propDecidable _) 0 (B v)
  calc
    ‖∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
        satakeSchurProd (I : Ideal (𝓞 F)) A' μ * satakeSchurProd (I : Ideal (𝓞 F)) B' μ‖
      ≤ ∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
          ‖satakeSchurProd (I : Ideal (𝓞 F)) A' μ‖ *
            ‖satakeSchurProd (I : Ideal (𝓞 F)) B' μ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])
    _ ≤ ∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
          (‖satakeSchurProd (I : Ideal (𝓞 F)) A' μ‖ ^ 2 +
            ‖satakeSchurProd (I : Ideal (𝓞 F)) B' μ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun μ _ ↦ by
          have hsq : 0 ≤ (‖satakeSchurProd (I : Ideal (𝓞 F)) A' μ‖ -
              ‖satakeSchurProd (I : Ideal (𝓞 F)) B' μ‖) ^ 2 := sq_nonneg _
          linarith
    _ = ((∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
            ‖satakeSchurProd (I : Ideal (𝓞 F)) A' μ‖ ^ 2) +
          ∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
            ‖satakeSchurProd (I : Ideal (𝓞 F)) B' μ‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- **Dual-Schur AM–GM Bound for `partialRankinMoebiusIdealFun`**:
`‖partialRankinMoebiusIdealFun S A B I‖ ≤ ((partialSelfRankinIdealFun S A I).re +
(partialSelfRankinIdealFun S B I).re) / 2`. -/
theorem norm_partialRankinMoebiusIdealFun_le_half_add {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (I : (Ideal (𝓞 F))⁰) :
    ‖partialRankinMoebiusIdealFun S A B I‖ ≤
      ((partialSelfRankinIdealFun S A I).re + (partialSelfRankinIdealFun S B I).re) / 2 := by
  rw [partialRankinMoebiusIdealFun_apply, partialSelfRankinIdealFun_apply,
    partialSelfRankinIdealFun_apply, partialRankinIdealFun_apply, partialRankinIdealFun_apply,
    restrict_star_eq, restrict_star_eq]
  exact norm_unramifiedRankinMoebius_le_half_add _ _ (I : Ideal (𝓞 F))

/-- The trivial rank-$1$ partial Dedekind zeta coefficient satisfies
`(partialSelfRankinIdealFun S (fun _ _ ↦ 1) I).re ≤ 1` on every nonzero integral ideal `I`. -/
theorem partialSelfRankinIdealFun_const_one_re_le_one
    (S : Finset (HeightOneSpectrum (𝓞 F))) (I : (Ideal (𝓞 F))⁰) :
    (partialSelfRankinIdealFun S
      (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I).re ≤ 1 := by
  classical
  have hmult := isMultiplicative_partialSelfRankinIdealFun S
    (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
  obtain ⟨T, e, hI⟩ := Ideal.exists_eq_prod_pow (I := (I : Ideal (𝓞 F)))
    (nonZeroDivisors.coe_ne_zero I)
  rw [hmult.map_prod_pow T e I hI]
  have hfac : ∀ P : HeightOneSpectrum (𝓞 F), ∀ k : ℕ,
      partialSelfRankinIdealFun S
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
        ⟨P.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k P.ne_bot)⟩ =
      if k = 0 ∨ P ∉ S then 1 else 0 := by
    intro P k
    have hpow : (⟨P.asIdeal ^ k,
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k P.ne_bot)⟩ : (Ideal (𝓞 F))⁰) =
        P.primeIdealPow k := by
      apply Subtype.ext
      exact (P.coe_primeIdealPow k).symm
    rw [hpow]
    rcases k with _ | d
    · rw [P.primeIdealPow_zero, hmult.1]
      simp
    · by_cases hP : P ∈ S
      · rw [partialSelfRankinIdealFun_apply,
          partialRankinIdealFun_primeIdealPow_succ_of_mem _ _ hP d]
        simp [hP]
      · have hps := congrArg (PowerSeries.coeff (d + 1))
          (mk_partialRankinIdealFun_primeIdealPow_of_notMem
            (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
            (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) hP)
        rw [Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_one] at hps
        simp only [mul_one, one_pow, PowerSeries.coeff_mk] at hps
        rw [partialSelfRankinIdealFun_apply]
        simp only [star_one]
        rw [hps]
        simp [hP]
  have hprod_01 : (∏ P ∈ T, partialSelfRankinIdealFun (n := 1) S (fun _ _ ↦ (1 : ℂ))
      ⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩) = 1 ∨
      (∏ P ∈ T, partialSelfRankinIdealFun (n := 1) S (fun _ _ ↦ (1 : ℂ))
      ⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩) = 0 := by
    by_cases hall : ∀ P ∈ T, e P = 0 ∨ P ∉ S
    · left
      refine Finset.prod_eq_one fun P hP ↦ ?_
      rw [hfac P (e P)]
      simp [hall P hP]
    · right
      push Not at hall
      obtain ⟨P, hPT, he0, hPS⟩ := hall
      refine Finset.prod_eq_zero hPT ?_
      rw [hfac P (e P)]
      simp [he0, hPS]
  rcases hprod_01 with h1 | h0
  · rw [h1, one_re]
  · rw [h0, zero_re]
    exact zero_le_one

/-- Pointwise bound `‖partialStandardLIdealCoeff S α I‖ ≤
((partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I).re + 1) / 2`. -/
theorem norm_partialStandardLIdealCoeff_le_selfRankin {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (I : (Ideal (𝓞 F))⁰) :
    ‖partialStandardLIdealCoeff S α I‖ ≤
      ((partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I).re + 1) / 2 := by
  rw [partialStandardLIdealCoeff_eq_partialRankinIdealFun]
  have h1 := norm_partialRankinIdealFun_le_half_add S
    (fun v j ↦ (α v j : ℂ)) (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I
  have h2 := partialSelfRankinIdealFun_const_one_re_le_one S I
  linarith

/-- Pointwise bound `‖partialRankinMoebiusIdealFun S (fun v j ↦ (α v j : ℂ)) (fun _ _ ↦ 1) I‖ ≤
((partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I).re + 1) / 2`. -/
theorem norm_partialStandardMoebius_le_selfRankin {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (I : (Ideal (𝓞 F))⁰) :
    ‖partialRankinMoebiusIdealFun S (fun v j ↦ (α v j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I‖ ≤
      ((partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I).re + 1) / 2 := by
  have h1 := norm_partialRankinMoebiusIdealFun_le_half_add S
    (fun v j ↦ (α v j : ℂ)) (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) I
  have h2 := partialSelfRankinIdealFun_const_one_re_le_one S I
  linarith

/-- Conjugation symmetry of the partial standard `LSeries` under Satake complex conjugation. -/
theorem conjugate_LSeries_partialStandardL {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (z : ℂ) :
    LSeries (normCoeff F (partialRankinIdealFun S
        (fun v j ↦ star (α v j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))) z =
      star (LSeries (normCoeff F (partialStandardLIdealCoeff S α)) (star z)) := by
  have hstar_f : partialRankinIdealFun S (fun v j ↦ star (α v j : ℂ))
      (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)) =
      star (partialStandardLIdealCoeff S α) := by
    rw [partialStandardLIdealCoeff_eq_partialRankinIdealFun]
    have hmult₁ := isMultiplicative_partialRankinIdealFun S
      (fun v j ↦ star (α v j : ℂ))
      (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
    have hmult₂ : (star (partialRankinIdealFun S (fun v j ↦ (α v j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))).IsMultiplicative := by
      have hm := isMultiplicative_partialRankinIdealFun S (fun v j ↦ (α v j : ℂ))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
      refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
      · change star _ = 1
        rw [hm.1, star_one]
      · change star _ = star _ * star _
        rw [hm.2 hIJ, star_mul']
    refine eq_of_isMultiplicative_primeIdealPow hmult₁ hmult₂ fun v k ↦ ?_
    change partialRankinIdealFun S (fun w j ↦ star (α w j : ℂ)) (fun _ _ ↦ (1 : ℂ))
        (v.primeIdealPow k) =
      star (partialRankinIdealFun S (fun w j ↦ (α w j : ℂ)) (fun _ _ ↦ (1 : ℂ))
        (v.primeIdealPow k))
    rw [partialRankinIdealFun_apply, partialRankinIdealFun_apply, v.coe_primeIdealPow,
      unramifiedRankinCoeff_prime_pow, unramifiedRankinCoeff_prime_pow,
      TauCeti.hsymm_eq_sum_piAntidiag, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_prod, map_prod, star_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv]
  rw [hstar_f]
  have h := TauCeti.LSeries_normCoeff_star F (partialStandardLIdealCoeff S α) (star z)
  simpa using h

private lemma norm_idealTerm_eq (f : IdealArithmeticFunction F) (s : ℂ) (I : (Ideal (𝓞 F))⁰) :
    ‖TauCeti.idealTerm F f s I‖ = ‖f I‖ * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-s.re) := by
  have hpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 F)))).not.mpr
        (nonZeroDivisors.coe_ne_zero I)))
  rw [TauCeti.idealTerm_def, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le, div_eq_mul_inv]

/-- **Automatic Half-Plane Convergence and Nonvanishing from Self-Rankin–Selberg Summability**:
for any `s : ℂ` with `1 < s.re`, if `Summable (idealTerm F (partialSelfRankinIdealFun S α_ℂ) s)`
holds, then `LSeries (normCoeff F (partialStandardLIdealCoeff S α))` is `LSeriesSummable` at `s`,
its product with the Möbius `LSeries` equals `1`, and it is nonzero at `s`. -/
theorem summable_and_LSeries_ne_zero_of_selfRankin_summable {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) {s : ℂ} (hs : 1 < s.re)
    (hsum_rs : Summable (TauCeti.idealTerm F
      (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ))) s)) :
    LSeriesSummable (normCoeff F (partialStandardLIdealCoeff S α)) s ∧
      LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s *
        LSeries (normCoeff F (partialRankinMoebiusIdealFun S (fun v j ↦ (α v j : ℂ))
          (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ)))) s = 1 ∧
      LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s ≠ 0 := by
  have hsum_one : Summable (TauCeti.idealTerm F (1 : IdealArithmeticFunction F) s) :=
    TauCeti.summable_idealTerm_one_iff.mpr hs
  let dom : (Ideal (𝓞 F))⁰ → ℝ := fun I ↦
    ((‖TauCeti.idealTerm F (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ))) s I‖ +
      ‖TauCeti.idealTerm F (1 : IdealArithmeticFunction F) s I‖) / 2)
  have hdom_sum : Summable dom := (hsum_rs.norm.add hsum_one.norm).div_const 2
  have hre_le_norm : ∀ I : (Ideal (𝓞 F))⁰,
      (partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I).re ≤
        ‖partialSelfRankinIdealFun S (fun v j ↦ (α v j : ℂ)) I‖ :=
    fun I ↦ Complex.re_le_norm _
  have hsum_std : Summable (TauCeti.idealTerm F (partialStandardLIdealCoeff S α) s) := by
    refine Summable.of_norm_bounded hdom_sum fun I ↦ ?_
    have hpos : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-s.re) := by positivity
    rw [norm_idealTerm_eq]
    dsimp only [dom]
    rw [norm_idealTerm_eq, norm_idealTerm_eq]
    have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
    rw [h1_val, one_mul]
    have hbnd := norm_partialStandardLIdealCoeff_le_selfRankin S α I
    have hr := hre_le_norm I
    nlinarith
  let μ_fn := partialRankinMoebiusIdealFun S (fun v j ↦ (α v j : ℂ))
    (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
  have hsum_moeb : Summable (TauCeti.idealTerm F μ_fn s) := by
    refine Summable.of_norm_bounded hdom_sum fun I ↦ ?_
    have hpos : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-s.re) := by positivity
    rw [norm_idealTerm_eq]
    dsimp only [dom]
    rw [norm_idealTerm_eq, norm_idealTerm_eq]
    have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
    rw [h1_val, one_mul]
    have hbnd := norm_partialStandardMoebius_le_selfRankin S α I
    have hr := hre_le_norm I
    nlinarith
  have hL_sum : LSeriesSummable (normCoeff F (partialStandardLIdealCoeff S α)) s :=
    TauCeti.LSeriesSummable_normCoeff F hsum_std
  have hprod :
      LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s *
        LSeries (normCoeff F μ_fn) s = 1 := by
    have hconv_eq : (partialStandardLIdealCoeff S α).convolution μ_fn =
        IdealArithmeticFunction.delta := by
      rw [partialStandardLIdealCoeff_eq_partialRankinIdealFun,
        partialRankinIdealFun_convolution_moebius]
    have hsum_delta : Summable (TauCeti.idealTerm F IdealArithmeticFunction.delta s) :=
      hconv_eq ▸ TauCeti.summable_idealTerm_convolution hsum_std hsum_moeb
    rw [TauCeti.LSeries_normCoeff F hsum_std, TauCeti.LSeries_normCoeff F hsum_moeb,
      ← TauCeti.tsum_idealTerm_convolution hsum_std hsum_moeb, hconv_eq,
      ← TauCeti.LSeries_normCoeff F hsum_delta, TauCeti.normCoeff_delta]
    have h1_eq : (⇑(1 : ArithmeticFunction ℂ) : ℕ → ℂ) = LSeries.delta := by
      ext m
      rcases eq_or_ne m 1 with rfl | hm
      · simp [LSeries.delta]
      · simp [LSeries.delta, hm]
    rw [congrArg (fun fn ↦ LSeries fn s) h1_eq, LSeries_delta]
    rfl
  refine ⟨hL_sum, hprod, fun h0 ↦ ?_⟩
  rw [h0, zero_mul] at hprod
  exact zero_ne_one hprod

/-! ### 3. Polynomial Satake Abscissa Finiteness and Landau Abscissa Drop -/

private lemma card_piAntidiag_le_two_pow_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset ι) k).card ≤ (2 ^ Fintype.card ι) ^ k := by
  rcases eq_or_ne k 0 with rfl | _
  · have hsub : (Finset.piAntidiag (Finset.univ : Finset ι) 0).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
      rw [Finset.mem_piAntidiag] at hf₁ hf₂
      ext i
      have h1 : f₁ i = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hf₁.1.le)
      have h2 : f₂ i = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hf₂.1.le)
      exact h1.trans h2.symm
    exact hsub.trans (by simp)
  · have hinj : ∀ f ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
        ∀ i : ι, f i < k + 1 := fun f hf i ↦
      Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (Finset.mem_piAntidiag.mp hf).1.le)
    let emb : {f // f ∈ Finset.piAntidiag (Finset.univ : Finset ι) k} → (ι → Fin (k + 1)) :=
      fun f i ↦ ⟨f.1 i, hinj f.1 f.2 i⟩
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ h
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (congrFun h i)
    have hcard_le : (Finset.piAntidiag (Finset.univ : Finset ι) k).card ≤
        (k + 1) ^ Fintype.card ι := by
      have h1 := Fintype.card_le_of_injective emb hemb_inj
      simpa [Fintype.card_pi, Fintype.card_fin] using h1
    have hk_le : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc
      (Finset.piAntidiag (Finset.univ : Finset ι) k).card ≤ (k + 1) ^ Fintype.card ι := hcard_le
      _ ≤ (2 ^ k) ^ Fintype.card ι := Nat.pow_le_pow_left hk_le _
      _ = (2 ^ Fintype.card ι) ^ k := by rw [← pow_mul, mul_comm, pow_mul]

/-- Under any uniform polynomial Satake bound `‖A v j‖ ≤ N(v) ^ θ` outside `S`, the Dedekind ideal
abscissa of absolute convergence of `partialSelfRankinIdealFun S A` is finite (`≠ ⊤`). -/
theorem idealAbscissaOfAbsConv_partialSelfRankinIdealFun_ne_top {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) {θ : ℝ}
    (hA : ∀ v ∉ S, ∀ j : Fin n, ‖A v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ) :
    TauCeti.idealAbscissaOfAbsConv F (partialSelfRankinIdealFun S A) ≠ ⊤ := by
  classical
  let M : ℕ := n * n + Nat.ceil (max 0 (2 * θ))
  have h2θ_le : 2 * θ ≤ (Nat.ceil (max 0 (2 * θ)) : ℝ) :=
    (le_max_right 0 (2 * θ)).trans (Nat.le_ceil _)
  have hfac_bound : ∀ (v : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      ‖partialSelfRankinIdealFun S A (v.primeIdealPow k)‖ ≤
        ((Ideal.absNorm v.asIdeal : ℝ) ^ M) ^ k := by
    intro v k
    rcases k with _ | d
    · rw [v.primeIdealPow_zero, (isMultiplicative_partialSelfRankinIdealFun S A).1,
        norm_one, pow_zero]
    · by_cases hv : v ∈ S
      · rw [partialSelfRankinIdealFun_apply,
          partialRankinIdealFun_primeIdealPow_succ_of_mem A (fun w j ↦ star (A w j)) hv d,
          norm_zero]
        positivity
      · rw [partialSelfRankinIdealFun_apply, partialRankinIdealFun_apply, v.coe_primeIdealPow,
          unramifiedRankinCoeff_prime_pow]
        have hnotS : (fun q : Fin n × Fin n ↦
            (@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ) (A v)) q.1 *
              (@ite _ (v ∈ S) (Classical.propDecidable _) (0 : Fin n → ℂ)
                (fun j ↦ star (A v j))) q.2) =
            fun q : Fin n × Fin n ↦ A v q.1 * star (A v q.2) := by
          ext q
          simp [hv]
        let ev := MvPolynomial.aeval (R := ℂ) (fun q : Fin n × Fin n ↦ A v q.1 * star (A v q.2))
        rw [hnotS, TauCeti.hsymm_eq_sum_piAntidiag (R := ℂ), map_sum ev]
        have hv_ge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
          have h1c := v.one_lt_norm_absNorm_cpow (s := 1) (by simp)
          rw [Complex.cpow_one, Complex.norm_natCast] at h1c
          have h1n : 1 < Ideal.absNorm v.asIdeal := by exact_mod_cast h1c
          exact_mod_cast h1n
        have hv_ge1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by linarith
        have hterm : ∀ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) (d + 1),
            ‖ev (∏ q : Fin n × Fin n, MvPolynomial.X q ^ γ q)‖ ≤
              ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (d + 1) := by
          intro γ hγ
          rw [Finset.mem_piAntidiag] at hγ
          rw [map_prod, norm_prod]
          have hq_le : ∀ q : Fin n × Fin n,
              ‖ev (MvPolynomial.X q ^ γ q)‖ ≤
                ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (γ q) := by
            intro q
            rw [map_pow]
            dsimp only [ev]
            rw [MvPolynomial.aeval_X, norm_pow, norm_mul, norm_star]
            refine pow_le_pow_left₀ (by positivity) ?_ (γ q)
            calc
              ‖A v q.1‖ * ‖A v q.2‖
                ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ * (Ideal.absNorm v.asIdeal : ℝ) ^ θ :=
                  mul_le_mul (hA v hv q.1) (hA v hv q.2) (norm_nonneg _) (by positivity)
              _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * θ) := by
                  rw [← Real.rpow_add (by linarith), two_mul]
              _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ ((Nat.ceil (max 0 (2 * θ)) : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hv_ge1 h2θ_le
              _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ))) :=
                  Real.rpow_natCast _ _
          calc
            (∏ q : Fin n × Fin n, ‖ev (MvPolynomial.X q ^ γ q)‖)
              ≤ ∏ q : Fin n × Fin n,
                  ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (γ q) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ hq_le q
            _ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^
                  (∑ q : Fin n × Fin n, γ q) :=
                Finset.prod_pow_eq_pow_sum _ _ _
            _ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (d + 1) := by
                rw [hγ.1]
        have hcard := card_piAntidiag_le_two_pow_mul (ι := Fin n × Fin n) (d + 1)
        simp only [Fintype.card_prod, Fintype.card_fin] at hcard
        have hcard_real :
            ((Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) (d + 1)).card : ℝ) ≤
              ((Ideal.absNorm v.asIdeal : ℝ) ^ (n * n)) ^ (d + 1) := by
          have hcast : (((2 ^ (n * n)) ^ (d + 1) : ℕ) : ℝ) = ((2 : ℝ) ^ (n * n)) ^ (d + 1) := by
            norm_cast
          calc
            ((Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) (d + 1)).card : ℝ)
              ≤ (((2 ^ (n * n)) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
            _ = ((2 : ℝ) ^ (n * n)) ^ (d + 1) := hcast
            _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n * n)) ^ (d + 1) :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ zero_le_two hv_ge2 _) (d + 1)
        calc
          ‖∑ γ ∈ Finset.piAntidiag Finset.univ (d + 1),
              ev (∏ q : Fin n × Fin n, MvPolynomial.X q ^ γ q)‖
            ≤ ∑ γ ∈ Finset.piAntidiag Finset.univ (d + 1),
                ‖ev (∏ q : Fin n × Fin n, MvPolynomial.X q ^ γ q)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) (d + 1),
                ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (d + 1) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) (d + 1)).card : ℝ) *
                ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (d + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n * n)) ^ (d + 1) *
                ((Ideal.absNorm v.asIdeal : ℝ) ^ (Nat.ceil (max 0 (2 * θ)))) ^ (d + 1) :=
              mul_le_mul_of_nonneg_right hcard_real (by positivity)
          _ = ((Ideal.absNorm v.asIdeal : ℝ) ^ M) ^ (d + 1) := by
              rw [← mul_pow, ← pow_add]
  have hI_bound : ∀ I : (Ideal (𝓞 F))⁰,
      ‖partialSelfRankinIdealFun S A I‖ ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ M := by
    intro I
    have hmult := isMultiplicative_partialSelfRankinIdealFun S A
    obtain ⟨T, e, hI⟩ := Ideal.exists_eq_prod_pow (I := (I : Ideal (𝓞 F)))
      (nonZeroDivisors.coe_ne_zero I)
    rw [hmult.map_prod_pow T e I hI, norm_prod]
    have hnorm_prod : Ideal.absNorm (I : Ideal (𝓞 F)) =
        ∏ P ∈ T, Ideal.absNorm P.asIdeal ^ e P := by
      rw [hI, map_prod]
      exact Finset.prod_congr rfl fun P _ ↦ map_pow Ideal.absNorm P.asIdeal (e P)
    rw [hnorm_prod, Nat.cast_prod, ← Finset.prod_pow]
    have hP_le : ∀ P ∈ T,
        ‖partialSelfRankinIdealFun S A
          ⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩‖ ≤
          ((Ideal.absNorm P.asIdeal ^ e P : ℕ) : ℝ) ^ M := by
      intro P _
      have hpow_eq : (⟨P.asIdeal ^ e P,
          mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e P) P.ne_bot)⟩ : (Ideal (𝓞 F))⁰) =
          P.primeIdealPow (e P) := by
        apply Subtype.ext
        exact (P.coe_primeIdealPow (e P)).symm
      rw [hpow_eq, Nat.cast_pow, pow_right_comm]
      exact hfac_bound P (e P)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hP_le
  let σ₀ : ℝ := (M : ℝ) + 2
  have hsum_σ₀ : Summable (TauCeti.idealTerm F (partialSelfRankinIdealFun S A) (σ₀ : ℂ)) := by
    have hsum_zeta : Summable (TauCeti.idealTerm F (1 : IdealArithmeticFunction F) (2 : ℂ)) :=
      TauCeti.summable_idealTerm_one_iff.mpr (by norm_num)
    refine Summable.of_norm_bounded hsum_zeta.norm fun I ↦ ?_
    rw [norm_idealTerm_eq, norm_idealTerm_eq]
    have h1_val : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
    rw [h1_val, one_mul, Complex.ofReal_re]
    have hpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 F)))).not.mpr
          (nonZeroDivisors.coe_ne_zero I)))
    have hexp : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ M *
        (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-σ₀) =
        (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(2 : ℂ).re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      congr 1
      dsimp only [σ₀]
      norm_num
    calc
      ‖partialSelfRankinIdealFun S A I‖ * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-σ₀)
        ≤ (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ M *
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-σ₀) :=
          mul_le_mul_of_nonneg_right (hI_bound I) (by positivity)
      _ = (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(2 : ℂ).re) := hexp
  have hle := TauCeti.idealAbscissaOfAbsConv_le F hsum_σ₀
  intro htop
  rw [htop] at hle
  exact not_le_of_gt (EReal.coe_lt_top σ₀) hle

/-- **Landau Abscissa Drop for Self-Rankin–Selberg Ideal Series**: under any polynomial Satake
growth bound `‖A v j‖ ≤ N(v) ^ θ` outside `S`, if an analytic function `L_rs` on `{1 < s.re}`
agrees with `LSeries (normCoeff F (partialSelfRankinIdealFun S A))` on some right half-plane
`{M₀ < s.re}`, then `idealAbscissaOfAbsConv ≤ 1`, `abscissaOfAbsConv ≤ 1`, and `L_rs` agrees with
that `LSeries` across the entire open half-plane `{1 < s.re}`. -/
theorem abscissaOfAbsConv_partialSelfRankin_le_one_of_continuation {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) {θ M₀ : ℝ}
    (hA : ∀ v ∉ S, ∀ j : Fin n, ‖A v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ)
    {L_rs : ℂ → ℂ}
    (hL_an : AnalyticOnNhd ℂ L_rs {s : ℂ | 1 < s.re})
    (hL_eq : Set.EqOn L_rs (LSeries (normCoeff F (partialSelfRankinIdealFun S A)))
      {s : ℂ | M₀ < s.re}) :
    TauCeti.idealAbscissaOfAbsConv F (partialSelfRankinIdealFun S A) ≤ 1 ∧
      LSeries.abscissaOfAbsConv (normCoeff F (partialSelfRankinIdealFun S A)) ≤ 1 ∧
      Set.EqOn L_rs (LSeries (normCoeff F (partialSelfRankinIdealFun S A)))
        {s : ℂ | 1 < s.re} := by
  let f_rs := partialSelfRankinIdealFun S A
  have hnn_ideal : ∀ I : (Ideal (𝓞 F))⁰, 0 ≤ f_rs I := partialSelfRankinIdealFun_nonneg S A
  have hnn_arith : 0 ≤ (⇑(normCoeff F f_rs) : ℕ → ℂ) :=
    normCoeff_partialSelfRankinIdealFun_nonneg S A
  have habs_eq : TauCeti.idealAbscissaOfAbsConv F f_rs =
      LSeries.abscissaOfAbsConv (normCoeff F f_rs) :=
    TauCeti.idealAbscissaOfAbsConv_eq_abscissaOfAbsConv F f_rs hnn_ideal
  have hne_top : LSeries.abscissaOfAbsConv (normCoeff F f_rs) ≠ ⊤ := by
    rw [← habs_eq]
    exact idealAbscissaOfAbsConv_partialSelfRankinIdealFun_ne_top S A hA
  let σ_top : ℝ := (LSeries.abscissaOfAbsConv (normCoeff F f_rs)).toReal
  have h_agree_conv : ∀ s : ℂ, 1 < s.re →
      LSeries.abscissaOfAbsConv (normCoeff F f_rs) < (s.re : EReal) →
      L_rs s = LSeries (normCoeff F f_rs) s := by
    let U : Set ℂ := {z : ℂ | 1 < z.re ∧ LSeries.abscissaOfAbsConv (normCoeff F f_rs) < z.re}
    have hU_eq_half : ∃ B : ℝ, U = {z : ℂ | B < z.re} := by
      rcases eq_or_ne (LSeries.abscissaOfAbsConv (normCoeff F f_rs)) ⊥ with hbot | hnbot
      · refine ⟨1, ?_⟩
        ext z
        simp [U, hbot, EReal.bot_lt_coe]
      · refine ⟨max 1 σ_top, ?_⟩
        have hcoe : (σ_top : EReal) = LSeries.abscissaOfAbsConv (normCoeff F f_rs) :=
          EReal.coe_toReal hne_top hnbot
        ext z
        simp [U, ← hcoe, EReal.coe_lt_coe_iff, max_lt_iff]
    obtain ⟨B, hU_B⟩ := hU_eq_half
    have hU_open : IsOpen U := by
      rw [hU_B]
      exact isOpen_lt continuous_const Complex.continuous_re
    have hU_conv : Convex ℝ U := by
      rw [hU_B]
      exact convex_halfSpace_gt Complex.reLm.isLinear B
    have hLSeries_an : AnalyticOnNhd ℂ (LSeries (normCoeff F f_rs)) U :=
      ((LSeries_differentiableOn (normCoeff F f_rs)).mono
        (fun _ (hz : _ ∈ U) ↦ hz.2)).analyticOnNhd hU_open
    have hL_rs_an_U : AnalyticOnNhd ℂ L_rs U := fun z hz ↦ hL_an z hz.1
    let x₀ : ℝ := max (max 1 M₀) σ_top + 2
    let z₀ : ℂ := (x₀ : ℂ)
    have hx₀_gt1 : 1 < x₀ := by
      have h1 : 1 ≤ max 1 M₀ := le_max_left _ _
      have h2 : max 1 M₀ ≤ max (max 1 M₀) σ_top := le_max_left _ _
      linarith
    have hx₀_gtM : M₀ < x₀ := by
      have h1 : M₀ ≤ max 1 M₀ := le_max_right _ _
      have h2 : max 1 M₀ ≤ max (max 1 M₀) σ_top := le_max_left _ _
      linarith
    have hx₀_gt_abs : LSeries.abscissaOfAbsConv (normCoeff F f_rs) < (x₀ : EReal) := by
      rcases eq_or_ne (LSeries.abscissaOfAbsConv (normCoeff F f_rs)) ⊥ with hbot | hnbot
      · rw [hbot]
        exact EReal.bot_lt_coe x₀
      · have hcoe : (σ_top : EReal) = LSeries.abscissaOfAbsConv (normCoeff F f_rs) :=
          EReal.coe_toReal hne_top hnbot
        rw [← hcoe]
        exact EReal.coe_lt_coe_iff.mpr (by
          have h1 : σ_top ≤ max (max 1 M₀) σ_top := le_max_right _ _
          linarith)
    have hz₀_mem : z₀ ∈ U := by
      refine ⟨by simpa [z₀] using hx₀_gt1, by simpa [z₀] using hx₀_gt_abs⟩
    have hev : L_rs =ᶠ[𝓝 z₀] LSeries (normCoeff F f_rs) := by
      have hopenM : IsOpen {z : ℂ | M₀ < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : ℂ | M₀ < z.re}, hopenM.mem_nhds (by simpa [z₀] using hx₀_gtM),
          fun z hz ↦ hL_eq hz⟩
    have heq_U := hL_rs_an_U.eqOn_of_preconnected_of_eventuallyEq hLSeries_an
      hU_conv.isPreconnected hz₀_mem hev
    exact fun s hs1 hs2 ↦ heq_U ⟨hs1, hs2⟩
  have habs_le : LSeries.abscissaOfAbsConv (normCoeff F f_rs) ≤ (1 : EReal) :=
    TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn hnn_arith hne_top
      hL_an.differentiableOn h_agree_conv
  have hideal_le : TauCeti.idealAbscissaOfAbsConv F f_rs ≤ (1 : EReal) := by
    rwa [habs_eq]
  refine ⟨hideal_le, habs_le, fun s hs ↦ ?_⟩
  have hs_gt : (1 : EReal) < (s.re : EReal) := EReal.coe_lt_coe_iff.mpr hs
  exact h_agree_conv s hs (lt_of_le_of_lt habs_le hs_gt)

end DedekindRankinInversion

end AutomorphicForm.RankinSelberg.IsobaricKernel

end PaperLib
