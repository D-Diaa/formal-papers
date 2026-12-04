/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.EffectivePerron
public import PaperLib.NumberTheory.LSeries.UniformConvergence
public import PaperLib.NumberTheory.Hecke.HeckeBoundary

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckePNT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem

/-!
# Dirichlet Polynomials of `-L_f'(s, χ) / L_f(s, χ)` on the 1-Line

This module assembles the boundary analytic theory on the 1-line `Re s = 1` for truncated
logarithmic-derivative Dirichlet polynomials of finite Hecke `L`-functions for every number field
`K` (universe-polymorphic) and every continuous unitary Hecke character
`χ : GlobalNumberFields.HeckeCharacter K` (`χ.shift = 0`), combining
`PaperLib.NumberTheory.LSeries.EffectivePerron`,
`PaperLib.NumberTheory.LSeries.UniformConvergence`, and `PaperLib.NumberTheory.Hecke.HeckeBoundary`:

1. **Perron-safe cutoffs**: `PaperLib.NumberTheory.Hecke.perronSafeSet`, the cofinal set
   `J_b = ℤ ∪ {x : ℝ | ∀ n : ℤ, b ≤ |x - n|}` of cutoffs at distance `0` or at least `b` from `ℤ`.
2. **Convergence and oscillation on the 1-line (trivial on `C_K¹`)**: for `χ = |·|_K^{-i t₀}`,
   `∑_{N(I) ≤ x} Λ_{K, χ}(I) / N(I)^s = -ζ_K'(s - i t₀) / ζ_K(s - i t₀) +`
   `x^{1 + i t₀ - s} / (1 + i t₀ - s) + f_x(s)` (`s ≠ 1 + i t₀`), where `f_x`
   (`PaperLib.NumberTheory.Hecke.heckeLogDerivTrivialRem`) is analytic on `Re s = 1` and converges
   uniformly to `0` on every compact subset `S ⊆ {s : ℂ | s.re = 1}`, together with Mertens'
   estimate `O(1)` at `s = 1 + i t₀`.
3. **Convergence on the 1-line (nontrivial on `C_K¹`)**: for unitary `χ` nontrivial on `C_K¹`,
   `∑_{N(I) ≤ x} Λ_{K, χ}(I) / N(I)^s = -L_f'(s, χ) / L_f(s, χ) + f_x(s)`, where `f_x`
   (`PaperLib.NumberTheory.Hecke.heckeLogDerivNontrivialRem`) is analytic on `Re s ≥ 1` and
   converges uniformly to `0` on every compact subset `S ⊆ {s : ℂ | s.re = 1}`.
4. **Effective Perron specialization on the 1-line**: quantitative finite-height Perron estimates
   for `heckeCharVonMangoldtPoly χ s x` at both non-integer and integer cutoffs.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Hecke.perronSafeSet`: the set
  `J_b = {x : ℝ | (∃ n : ℤ, (n : ℝ) = x) ∨ ∀ n : ℤ, b ≤ |x - n|}`.
* `PaperLib.NumberTheory.Hecke.heckeLogDerivTrivialRem`: explicit analytic remainder `f_x(s)` for
  `χ = HeckeCharacter.normPow K (-(Complex.I * t₀))`.
* `PaperLib.NumberTheory.Hecke.heckeLogDerivNontrivialRem`: explicit analytic remainder `f_x(s)` for
  unitary `χ` nontrivial on `C_K¹`.

## Main results

* `PaperLib.NumberTheory.Hecke.neBot_atTop_inf_perronSafeSet`: cofinality of `perronSafeSet b`.
* `PaperLib.NumberTheory.Hecke.tendstoUniformlyOn_heckeLogDerivTrivialRem` and
  `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_trivial_on_normOne`: convergence and
  oscillation on the 1-line when `χ` is trivial on `C_K¹`.
* `PaperLib.NumberTheory.Hecke.tendstoUniformlyOn_heckeCharVonMangoldtPoly` and
  `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_nontrivial_on_normOne`: uniform
  convergence on the 1-line when `χ` is nontrivial on `C_K¹`.
* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_perron_nonInt` and
  `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_perron_nat`: effective Perron estimates on
  `Re s = 1`.

## References

* E. C. Titchmarsh, revised by D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*,
  2nd ed., Oxford University Press, 1986, Chapter III, Lemma 3.12 and §3.14,
  ISBN `0-19-853369-1`.
* D. J. Newman, *Simple Analytic Proof of the Prime Number Theorem*, Amer. Math. Monthly **87**
  (1980), no. 9, 693–696, `doi:10.1080/00029890.1980.11995126`.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen:
  Zweite Mitteilung*, Math. Z. **6** (1920), 11–51, `doi:10.1007/bf01202991`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField
  PaperLib.LSeries Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions TauCeti.LSeries
  Topology
open scoped BigOperators NNReal NumberField nonZeroDivisors Real

namespace PaperLib.NumberTheory.Hecke

/-! ### 1. Perron-Safe Cutoffs `J_b` -/

/-- The subset `J_b ⊆ ℝ` consisting of integers together with real numbers at distance at least
`b` from every integer. -/
def perronSafeSet (b : ℝ) : Set ℝ :=
  {x : ℝ | (∃ n : ℤ, (n : ℝ) = x) ∨ ∀ n : ℤ, b ≤ |x - n|}

/-- Defining equation of `perronSafeSet`. -/
theorem perronSafeSet_def (b : ℝ) :
    perronSafeSet b = {x : ℝ | (∃ n : ℤ, (n : ℝ) = x) ∨ ∀ n : ℤ, b ≤ |x - n|} :=
  (rfl)

/-- Membership characterization of `perronSafeSet b`. -/
theorem mem_perronSafeSet_iff {b x : ℝ} :
    x ∈ perronSafeSet b ↔ (∃ n : ℤ, (n : ℝ) = x) ∨ ∀ n : ℤ, b ≤ |x - n| :=
  (Iff.rfl)

/-- Every integer belongs to `perronSafeSet b`. -/
@[simp]
theorem intCast_mem_perronSafeSet (b : ℝ) (n : ℤ) : (n : ℝ) ∈ perronSafeSet b :=
  Or.inl ⟨n, rfl⟩

/-- Every natural number belongs to `perronSafeSet b`. -/
@[simp]
theorem natCast_mem_perronSafeSet (b : ℝ) (n : ℕ) : (n : ℝ) ∈ perronSafeSet b :=
  Or.inl ⟨(n : ℤ), by simp⟩

/-- `perronSafeSet b` is cofinal in `ℝ`, so `atTop ⊓ 𝓟 (perronSafeSet b)` is nontrivial. -/
theorem neBot_atTop_inf_perronSafeSet (b : ℝ) :
    (atTop ⊓ 𝓟 (perronSafeSet b)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  refine ⟨((⌈max M 0⌉₊ : ℕ) : ℝ), hM _ ?_, natCast_mem_perronSafeSet b _⟩
  exact (le_max_left M 0).trans (Nat.le_ceil _)

/-! ### 2. Convergence and Oscillation on the 1-Line (Trivial on `C_K¹`) -/

section OneLine

variable {K : Type*} [Field K] [NumberField K]

/-- Helper: the partial sum of `normCoeff K IdealArithmeticFunction.vonMangoldt` up to `⌊x⌋₊` is
the complex cast of Chebyshev's `primePsi K Set.univ x`. -/
private theorem sum_Icc_normCoeff_vonMangoldt_eq_primePsi (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K IdealArithmeticFunction.vonMangoldt n =
      (primePsi K Set.univ x : ℂ) := by
  rw [← idealSummatory_eq_sum_Icc_normCoeff]
  have hpsi : idealSummatory K IdealArithmeticFunction.vonMangoldt x =
      primePowerSummatory K (fun A ↦ (primePowerWeight A : ℂ)) x :=
    idealSummatory_eq_primePowerSummatory K _ _
      (fun A ↦ vonMangoldt_eq_primePowerWeight A)
      (fun I hI ↦ IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI) x
  rw [hpsi, primePsi_apply, primePowerSummatory_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp

/-- From the Prime Ideal Theorem `primePsi K Set.univ ~ id`, the ratio
`(∑_{1 ≤ n ≤ x} Λ_K(n)) / x` converges to `1` in `ℂ` as `x → ∞`. -/
private theorem tendsto_sum_Icc_vonMangoldt_div_one :
    Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K IdealArithmeticFunction.vonMangoldt n) / (x : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
  have hpit : Tendsto (fun x : ℝ ↦ primePsi K Set.univ x / x) atTop (𝓝 (1 : ℝ)) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Filter.eventually_atTop.mpr ⟨1, fun x hx h0 ↦ by linarith⟩)).mp (primeIdealTheorem K).1
  have hc : Tendsto (fun x : ℝ ↦ ((primePsi K Set.univ x / x : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hpit
    simpa [Function.comp_def, Complex.ofReal_one] using h1
  refine hc.congr fun x ↦ ?_
  rw [sum_Icc_normCoeff_vonMangoldt_eq_primePsi, Complex.ofReal_div]

variable (K) in
/-- The explicit analytic remainder `f_x(s)` in the 1-line expansion for a character
`χ = |·|_K^{-i t₀}` trivial on `C_K¹`, satisfying
`heckeCharVonMangoldtPoly χ s x = -ζ_K'(s - i t₀) / ζ_K(s - i t₀) +`
`x^{1 + i t₀ - s} / (1 + i t₀ - s) + f_x(s)`. -/
def heckeLogDerivTrivialRem (t₀ : ℝ) (x : ℝ) (s : ℂ) : ℂ :=
  poleRemainder (normCoeff K IdealArithmeticFunction.vonMangoldt)
    (fun z ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z) 1 x (s - Complex.I * t₀)

/-- Defining equation of `heckeLogDerivTrivialRem`. -/
theorem heckeLogDerivTrivialRem_def (t₀ : ℝ) (x : ℝ) (s : ℂ) :
    heckeLogDerivTrivialRem K t₀ x s =
      poleRemainder (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (fun z ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z) 1 x
        (s - Complex.I * t₀) :=
  (rfl)

/-- For every `x > 0`, `heckeLogDerivTrivialRem K t₀ x` is analytic at every point of `Re s = 1`
(including `s = 1 + i t₀`). -/
theorem analyticAt_heckeLogDerivTrivialRem (t₀ : ℝ) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : s.re = 1) :
    AnalyticAt ℂ (heckeLogDerivTrivialRem K t₀ x) s := by
  have hs' : 1 ≤ (s - Complex.I * t₀).re := by simp [hs]
  have hbase := analyticAt_poleRemainder
    (normCoeff K IdealArithmeticFunction.vonMangoldt) 1 hx
    (analyticAt_neg_logDeriv_dedekindZetaMulSubOne (K := K) hs')
  exact AnalyticAt.comp (f := fun z : ℂ ↦ z - Complex.I * t₀) hbase
    (analyticAt_id.sub analyticAt_const)

/-- Exact 1-line oscillation identity for `χ = |·|_K^{-i t₀}`: for every `x ≥ 1` and
`s` with `1 ≤ s.re` and `s ≠ 1 + i t₀`,
`heckeCharVonMangoldtPoly χ s x` equals
`-ζ_K'(s - i t₀) / ζ_K(s - i t₀) + x^{1 + i t₀ - s} / (1 + i t₀ - s) +`
`heckeLogDerivTrivialRem K t₀ x s`. -/
theorem heckeCharVonMangoldtPoly_normPow_neg_I_eq (t₀ : ℝ) {x : ℝ} (hx : 1 ≤ x)
    {s : ℂ} (hs : 1 ≤ s.re) (hne : s ≠ 1 + Complex.I * t₀) :
    heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀))) s x =
      -logDeriv (dedekindZetaC K) (s - Complex.I * t₀) +
        (x : ℂ) ^ (1 + Complex.I * t₀ - s) / (1 + Complex.I * t₀ - s) +
        heckeLogDerivTrivialRem K t₀ x s := by
  have hs' : 1 ≤ (s - Complex.I * t₀).re := by simpa using hs
  have hne' : s - Complex.I * t₀ ≠ 1 := fun h ↦ hne (by linear_combination h)
  have hpoly : heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀))) s x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        normCoeff K IdealArithmeticFunction.vonMangoldt n / (n : ℂ) ^ (s - Complex.I * t₀) := by
    rw [heckeCharVonMangoldtPoly_normPow_neg_I]
    have hsum : (∑ I ∈ idealsLE K x,
          IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (s - Complex.I * t₀)) =
        idealSummatory K (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (s - Complex.I * t₀)) x :=
      (idealSummatory_apply K _ x).symm
    rw [hsum, idealSummatory_eq_sum_Icc_normCoeff]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(mem_normFiber K).mp hI]
  rw [hpoly, sum_Icc_div_cpow_eq_pole_add_poleRemainder
    (normCoeff K IdealArithmeticFunction.vonMangoldt)
    (fun z ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z) 1 hx hne',
    ← neg_logDeriv_dedekindZetaC_eq_add_pole hs' hne',
    ← heckeLogDerivTrivialRem_def]
  have hexp : 1 - (s - Complex.I * t₀) = 1 + Complex.I * t₀ - s := by ring
  rw [hexp, one_mul]

/-- `heckeLogDerivTrivialRem K t₀ x` converges uniformly to `0` on every compact subset `S` of the
line `{s : ℂ | s.re = 1}` as `x → ∞`. -/
theorem tendstoUniformlyOn_heckeLogDerivTrivialRem (t₀ : ℝ) {S : Set ℂ}
    (hS_compact : IsCompact S) (hS_sub : S ⊆ {s : ℂ | s.re = 1}) :
    TendstoUniformlyOn (heckeLogDerivTrivialRem K t₀) (fun _ ↦ 0) atTop S := by
  let S' : Set ℂ := (fun s : ℂ ↦ s - Complex.I * t₀) '' S
  have hS'_compact : IsCompact S' := hS_compact.image (continuous_id.sub continuous_const)
  have hS'_sub : S' ⊆ {z : ℂ | z.re = 1} := by
    rintro _ ⟨s, hs, rfl⟩
    have hs_re : s.re = 1 := hS_sub hs
    simp [hs_re]
  have hbase := tendstoUniformlyOn_poleRemainder
    (a := normCoeff K IdealArithmeticFunction.vonMangoldt)
    (H := fun z ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z)
    (κ := 1) (K := S')
    (tendsto_sum_Icc_vonMangoldt_div_one (K := K))
    (fun z hz ↦ analyticAt_neg_logDeriv_dedekindZetaMulSubOne (K := K) hz.ge)
    (fun z hz ↦ by
      have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
      rw [← neg_logDeriv_dedekindZetaC_eq_add_pole hz.le hz1]
      exact LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC hz)
    hS'_compact hS'_sub
  rw [Metric.tendstoUniformlyOn_iff] at hbase ⊢
  intro ε hε
  filter_upwards [hbase ε hε] with x hx s hs
  exact hx (s - Complex.I * t₀) ⟨s, hs, rfl⟩

/-- **Convergence and oscillation on the 1-line (trivial on `C_K¹`)**: for a unitary Hecke
character `χ` trivial on `C_K¹` (`χ = normPow K (-(I * t₀))`) and any compact subset
`S ⊆ {s : ℂ | s.re = 1}`:
1. There exist `t₀ : ℝ` and a family of functions `f : ℝ → ℂ → ℂ` such that
   `χ = HeckeCharacter.normPow K (-(Complex.I * t₀))` and for all `x > 1`, `f x` is analytic at
   every point of `Re s = 1`;
2. For every `x > 1` and `s` with `Re s = 1` and `s ≠ 1 + i t₀`,
   `heckeCharVonMangoldtPoly χ s x =`
   `-ζ_K'(s - i t₀) / ζ_K(s - i t₀) + x^{1 + i t₀ - s} / (1 + i t₀ - s) + f x s`;
3. `f x s → 0` uniformly for `s ∈ S` as `x → ∞`;
4. At `s = 1 + i t₀`, `heckeCharVonMangoldtPoly χ (1 + i t₀) x - log x = O(1)` as `x → ∞`. -/
theorem heckeCharVonMangoldtPoly_trivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1)
    {S : Set ℂ} (hS_compact : IsCompact S) (hS_sub : S ⊆ {s : ℂ | s.re = 1}) :
    ∃ (t₀ : ℝ) (f : ℝ → ℂ → ℂ),
      χ = HeckeCharacter.normPow K (-(Complex.I * t₀)) ∧
      (∀ x : ℝ, 1 < x → ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ (f x) s) ∧
      (∀ x : ℝ, 1 < x → ∀ s : ℂ, s.re = 1 → s ≠ 1 + Complex.I * t₀ →
        heckeCharVonMangoldtPoly χ s x =
          -logDeriv (dedekindZetaC K) (s - Complex.I * t₀) +
            (x : ℂ) ^ (1 + Complex.I * t₀ - s) / (1 + Complex.I * t₀ - s) + f x s) ∧
      TendstoUniformlyOn f (fun _ ↦ 0) atTop S ∧
      (fun x : ℝ ↦ heckeCharVonMangoldtPoly χ (1 + Complex.I * t₀) x - (Real.log x : ℂ))
        =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨t₀, rfl⟩ := (unitaryHeckeCharacter_trivial_on_normOne_iff hχ).mp htriv
  refine ⟨t₀, heckeLogDerivTrivialRem K t₀, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx s hs
    exact analyticAt_heckeLogDerivTrivialRem t₀ (zero_lt_one.trans hx) hs
  · intro x hx s hs hne
    exact heckeCharVonMangoldtPoly_normPow_neg_I_eq t₀ hx.le hs.ge hne
  · exact tendstoUniformlyOn_heckeLogDerivTrivialRem t₀ hS_compact hS_sub
  · exact isBigO_heckeCharVonMangoldtPoly_normPow_sub_log t₀

/-! ### 3. Convergence on the 1-Line (Nontrivial on `C_K¹`) -/

/-- The explicit analytic remainder `f_x(s)` in the 1-line expansion for a unitary Hecke character
`χ` nontrivial on `C_K¹`:
`heckeCharVonMangoldtPoly χ s x = -L_f'(s, χ) / L_f(s, χ) + f_x(s)`. -/
def heckeLogDerivNontrivialRem (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) (s : ℂ) : ℂ :=
  heckeCharVonMangoldtPoly χ s x - (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s)

/-- Defining equation of `heckeLogDerivNontrivialRem`. -/
theorem heckeLogDerivNontrivialRem_def (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) (s : ℂ) :
    heckeLogDerivNontrivialRem χ hχ x s =
      heckeCharVonMangoldtPoly χ s x - (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) :=
  (rfl)

/-- Exact algebraic rearrangement for `heckeLogDerivNontrivialRem`:
`heckeCharVonMangoldtPoly χ s x` equals
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s + heckeLogDerivNontrivialRem χ hχ x s`. -/
theorem heckeCharVonMangoldtPoly_eq_neg_logDeriv_add_rem (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) (s : ℂ) :
    heckeCharVonMangoldtPoly χ s x =
      -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s +
        heckeLogDerivNontrivialRem χ hχ x s := by
  rw [heckeLogDerivNontrivialRem_def]
  ring

/-- The partial Dirichlet polynomial `s ↦ heckeCharVonMangoldtPoly χ s x` is entire in `s`. -/
theorem analyticAt_heckeCharVonMangoldtPoly (χ : HeckeCharacter K) (x : ℝ) (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ heckeCharVonMangoldtPoly χ z x) s := by
  have hfun : (fun z : ℂ ↦ heckeCharVonMangoldtPoly χ z x) =
      fun z ↦ ∑ I ∈ idealsLE K x,
        heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ z :=
    funext fun z ↦ heckeCharVonMangoldtPoly_def χ z x
  rw [hfun]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ ∑ I ∈ idealsLE K x,
      heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ z) := by
    refine Differentiable.fun_sum fun I _ ↦ ?_
    have hN0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    exact (differentiable_const _).div
      (differentiable_id.const_cpow (Or.inl hN0))
      (fun z ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hN0))
  exact hdiff.analyticAt s

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, the remainder
`heckeLogDerivNontrivialRem χ hχ x` is analytic at every point `s` with `1 ≤ s.re`. -/
theorem analyticAt_heckeLogDerivNontrivialRem {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) (x : ℝ) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (heckeLogDerivNontrivialRem χ hχ x) s := by
  have hfun : heckeLogDerivNontrivialRem χ hχ x =
      fun z ↦ heckeCharVonMangoldtPoly χ z x -
        (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) z) :=
    funext fun z ↦ heckeLogDerivNontrivialRem_def χ hχ x z
  rw [hfun]
  exact (analyticAt_heckeCharVonMangoldtPoly χ x s).sub
    (analyticAt_neg_logDeriv_unitaryHeckeLFunction hχ hnt hs)

/-- From `UnitaryHeckePNT`, for a unitary Hecke character `χ` nontrivial on `C_K¹`,
`(∑_{1 ≤ n ≤ x} a_n) / x → 0` as `x → ∞`. -/
private theorem tendsto_sum_Icc_heckeCharVonMangoldt_div_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) :
    Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K (heckeCharVonMangoldt χ) n) / (x : ℂ))
      atTop (𝓝 (0 : ℂ)) := by
  have hnt' := (unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ).mp hnt
  have ho := isLittleO_idealSummatory_vonMangoldtTransform_unitaryHeckeWeight hχ hnt'
  have heq : ∀ x : ℝ,
      idealSummatory K
        (IdealArithmeticFunction.vonMangoldtTransform
          (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K (heckeCharVonMangoldt χ) n := fun x ↦ by
    rw [← idealSummatory_eq_sum_Icc_normCoeff]
    congr 1
    rw [heckeCharVonMangoldt_def, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      val_unitaryHeckeWeight]
  have hlim : Tendsto (fun x : ℝ ↦
      ‖idealSummatory K
        (IdealArithmeticFunction.vonMangoldtTransform
          (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) x‖ / ‖x‖) atTop (𝓝 0) :=
    ho.norm_norm.tendsto_div_nhds_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [heq x, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le]

/-- **Uniform convergence of Dirichlet polynomials on the 1-line (nontrivial on `C_K¹`)**:
for a unitary Hecke character `χ` nontrivial on `C_K¹`, `heckeCharVonMangoldtPoly χ s x`
converges uniformly to `-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s` on every compact
subset `S ⊆ {s : ℂ | s.re = 1}` as `x → ∞`. -/
theorem tendstoUniformlyOn_heckeCharVonMangoldtPoly
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1)
    {S : Set ℂ} (hS_compact : IsCompact S) (hS_sub : S ⊆ {s : ℂ | s.re = 1}) :
    TendstoUniformlyOn (fun (x : ℝ) (s : ℂ) ↦ heckeCharVonMangoldtPoly χ s x)
      (fun s ↦ -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) atTop S := by
  have hbase := tendstoUniformlyOn_sum_Icc_div_cpow_of_tendsto_zero
    (a := normCoeff K (heckeCharVonMangoldt χ))
    (F := fun s ↦ -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s)
    (K := S)
    (tendsto_sum_Icc_heckeCharVonMangoldt_div_zero hχ hnt)
    (fun s hs ↦ analyticAt_neg_logDeriv_unitaryHeckeLFunction hχ hnt hs.ge)
    (fun s hs ↦ LSeriesHasSum_heckeCharVonMangoldt hχ hs)
    hS_compact hS_sub
  refine hbase.congr ?_
  filter_upwards with x s _
  exact (heckeCharVonMangoldtPoly_eq_sum_Icc_normCoeff χ s x).symm

/-- **Convergence on the 1-line (nontrivial on `C_K¹`)**: for a unitary Hecke character `χ`
nontrivial on `C_K¹` and any compact subset `S ⊆ {s : ℂ | s.re = 1}`:
1. There exists `f : ℝ → ℂ → ℂ` such that `f x` is analytic on `Re s = 1` for every `x > 1`;
2. `heckeCharVonMangoldtPoly χ s x = -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s + f x s`
   for all `x > 1` and `s` with `Re s = 1`;
3. `f x s → 0` uniformly on `S` as `x → ∞`. -/
theorem heckeCharVonMangoldtPoly_nontrivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1)
    {S : Set ℂ} (hS_compact : IsCompact S) (hS_sub : S ⊆ {s : ℂ | s.re = 1}) :
    ∃ f : ℝ → ℂ → ℂ,
      (∀ x : ℝ, 1 < x → ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ (f x) s) ∧
      (∀ x : ℝ, 1 < x → ∀ s : ℂ, s.re = 1 →
        heckeCharVonMangoldtPoly χ s x =
          -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s + f x s) ∧
      TendstoUniformlyOn f (fun _ ↦ 0) atTop S := by
  have hunif : TendstoUniformlyOn (heckeLogDerivNontrivialRem χ hχ) (fun _ ↦ 0) atTop S := by
    have hpoly := tendstoUniformlyOn_heckeCharVonMangoldtPoly hχ hnt hS_compact hS_sub
    rw [Metric.tendstoUniformlyOn_iff] at hpoly ⊢
    intro ε hε
    filter_upwards [hpoly ε hε] with x hx s hs
    have hdist := hx s hs
    rw [dist_zero_left, heckeLogDerivNontrivialRem_def]
    rwa [dist_eq_norm'] at hdist
  refine ⟨heckeLogDerivNontrivialRem χ hχ, ?_, ?_, hunif⟩
  · intro x _ s hs
    exact analyticAt_heckeLogDerivNontrivialRem hχ hnt x hs.ge
  · intro x _ s _
    exact heckeCharVonMangoldtPoly_eq_neg_logDeriv_add_rem χ hχ x s

/-! ### 4. Effective Perron Specialization for `heckeCharVonMangoldt` on the 1-Line -/

/-- Monotone nonnegative logarithm majorant `y ↦ log (max y 1)` used to specialize the effective
Perron formula to `heckeCharVonMangoldt χ`. -/
private def logMajorant (y : ℝ) : ℝ := Real.log (max y 1)

private theorem logMajorant_nonneg (y : ℝ) : 0 ≤ logMajorant y :=
  Real.log_nonneg (le_max_right y 1)

private theorem logMajorant_mono : Monotone logMajorant := fun _ _ h ↦
  Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) (max_le_max_right 1 h)

private theorem logMajorant_eq_log {y : ℝ} (hy : 1 ≤ y) : logMajorant y = Real.log y := by
  rw [logMajorant, max_eq_left hy]

/-- Specialization of the non-integer effective Perron formula to `heckeCharVonMangoldt χ` on the
1-line `Re s = 1` with `0 < c ≤ 1`, `x ≥ 2`, nearest integer `N ≠ x`, and `T > 0`. -/
theorem heckeCharVonMangoldtPoly_perron_nonInt
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ C > 0, ∀ {s : ℂ} {x c T : ℝ} {N : ℕ},
      s.re = 1 → 2 ≤ x → 0 < c → c ≤ 1 → 0 < T →
      (N : ℝ) ≠ x → |x - N| ≤ 1 / 2 →
      ‖perronIntegral (normCoeff K (heckeCharVonMangoldt χ)) s x c T -
          heckeCharVonMangoldtPoly χ s x‖ ≤
        (x ^ c / (π * Real.log 2 * T)) * (C / c) +
          (96 / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * x) * Real.log x / T +
          (8 / π) * (Module.finrank ℚ K : ℝ) * Real.log (max (N : ℝ) 1) / (T * |x - N|) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le (K := K) hχ
  refine ⟨C, hC_pos, fun {s x c T N} hs hx hc hc1 hT hN_ne hN_near ↦ ?_⟩
  have hσc_gt : 1 < s.re + c := by linarith
  have hσc_le : s.re + c ≤ 2 := by linarith
  obtain ⟨hsum, habsc⟩ := hC (s.re + c) hσc_gt hσc_le
  have habsc1 : ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ))
      ((s.re + c : ℝ) : ℂ) n‖ ≤ C / (s.re + c - 1) ^ (1 : ℝ) := by
    simpa [Real.rpow_one, hs] using habsc
  have ha : ∀ n : ℕ, 1 ≤ n →
      ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ (Module.finrank ℚ K : ℝ) * logMajorant n := by
    intro n hn
    rw [logMajorant_eq_log (by exact_mod_cast hn)]
    exact norm_normCoeff_heckeCharVonMangoldt_le hχ hn
  have hper := effectivePerron_nonInt
    (a := normCoeff K (heckeCharVonMangoldt χ)) (ψ := logMajorant)
    (C₁ := (Module.finrank ℚ K : ℝ)) (C₂ := C) (α := 1)
    (Nat.cast_nonneg _) logMajorant_nonneg logMajorant_mono ha
    hx hc hT hσc_gt hsum habsc1 hN_ne hN_near
  have hnot : ∀ m : ℕ, (m : ℝ) ≠ x := by
    intro m
    by_cases hm : m = N
    · exact hm ▸ hN_ne
    · intro hmx
      have hdist : (1 : ℝ) ≤ |(m : ℝ) - N| := by
        have hne : (m : ℤ) ≠ N := by exact_mod_cast hm
        have habs : (1 : ℤ) ≤ |(m : ℤ) - N| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast habs
      rw [hmx] at hdist
      linarith
  have hpoly_eq : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s n =
      heckeCharVonMangoldtPoly χ s x := by
    rw [Ico_one_ceil_eq_Icc_floor (by linarith) hnot, heckeCharVonMangoldtPoly_eq_sum_Icc_normCoeff]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact LSeries.term_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1) _ _
  rw [hpoly_eq] at hper
  have h2pow : (2 : ℝ) ^ (s.re + c) ≤ 4 := by
    calc (2 : ℝ) ^ (s.re + c) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσc_le
      _ = 4 := by norm_num
  have hx1 : (x : ℝ) ^ (1 - s.re) = 1 := by rw [hs, sub_self, Real.rpow_zero]
  have h2x1 : 1 ≤ 2 * x := by linarith
  have hlog2x : logMajorant (2 * x) = Real.log (2 * x) := logMajorant_eq_log h2x1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg h2x1
  have hlogN_nn : 0 ≤ logMajorant N := logMajorant_nonneg N
  have hsc : (s.re + c - 1) ^ (1 : ℝ) = c := by rw [hs, add_sub_cancel_left, Real.rpow_one]
  rw [hx1, mul_one, mul_one, hlog2x, hsc] at hper
  have hterm2 : (24 * 2 ^ (s.re + c) / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * x) *
      Real.log x / T ≤
      (96 / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * x) * Real.log x / T := by
    have hcoeff : 24 * (2 : ℝ) ^ (s.re + c) / π ≤ 96 / π := by
      have : 24 * (2 : ℝ) ^ (s.re + c) ≤ 96 := by linarith
      exact div_le_div_of_nonneg_right this Real.pi_pos.le
    gcongr
  have hterm3 : (2 * 2 ^ (s.re + c) / π) * (Module.finrank ℚ K : ℝ) * logMajorant N /
      (T * |x - N|) ≤
      (8 / π) * (Module.finrank ℚ K : ℝ) * Real.log (max (N : ℝ) 1) / (T * |x - N|) := by
    have hcoeff : 2 * (2 : ℝ) ^ (s.re + c) / π ≤ 8 / π := by
      have : 2 * (2 : ℝ) ^ (s.re + c) ≤ 8 := by linarith
      exact div_le_div_of_nonneg_right this Real.pi_pos.le
    change (2 * 2 ^ (s.re + c) / π) * (Module.finrank ℚ K : ℝ) * Real.log (max (N : ℝ) 1) /
        (T * |x - N|) ≤ _
    gcongr
  linarith

/-- Specialization of the integer-endpoint effective Perron formula to `heckeCharVonMangoldt χ`
on the 1-line `Re s = 1` with `0 < c ≤ 1`, `2 ≤ N`, and `T > 0`. -/
theorem heckeCharVonMangoldtPoly_perron_nat
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ C > 0, ∀ {s : ℂ} {N : ℕ} {c T : ℝ},
      s.re = 1 → 2 ≤ N → 0 < c → c ≤ 1 → 0 < T →
      ‖perronIntegral (normCoeff K (heckeCharVonMangoldt χ)) s N c T -
          (heckeCharVonMangoldtPoly χ s N -
            LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s N / 2)‖ ≤
        ((N : ℝ) ^ c / (π * Real.log 2 * T)) * (C / c) +
          (96 / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * N) * Real.log N / T +
          (1 / π) * (Module.finrank ℚ K : ℝ) * c * Real.log N * (N : ℝ) ^ (-1 : ℝ) / T := by
  obtain ⟨C, hC_pos, hC⟩ := exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le (K := K) hχ
  refine ⟨C, hC_pos, fun {s N c T} hs hN hc hc1 hT ↦ ?_⟩
  have hσc_gt : 1 < s.re + c := by linarith
  have hσc_le : s.re + c ≤ 2 := by linarith
  obtain ⟨hsum, habsc⟩ := hC (s.re + c) hσc_gt hσc_le
  have habsc1 : ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ))
      ((s.re + c : ℝ) : ℂ) n‖ ≤ C / (s.re + c - 1) ^ (1 : ℝ) := by
    simpa [Real.rpow_one, hs] using habsc
  have ha : ∀ n : ℕ, 1 ≤ n →
      ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ (Module.finrank ℚ K : ℝ) * logMajorant n := by
    intro n hn
    rw [logMajorant_eq_log (by exact_mod_cast hn)]
    exact norm_normCoeff_heckeCharVonMangoldt_le hχ hn
  have hper := effectivePerron_nat
    (a := normCoeff K (heckeCharVonMangoldt χ)) (ψ := logMajorant)
    (C₁ := (Module.finrank ℚ K : ℝ)) (C₂ := C) (α := 1)
    (Nat.cast_nonneg _) logMajorant_nonneg logMajorant_mono ha
    hN hc hT hσc_gt hsum habsc1
  have hN1 : 1 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  have hN_cast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2N_cast : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hpoly_eq :
      (∑ n ∈ Finset.Ico 1 N, LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s n) +
        LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s N / 2 =
      heckeCharVonMangoldtPoly χ s N -
        LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s N / 2 := by
    rw [heckeCharVonMangoldtPoly_eq_sum_Icc_normCoeff, Nat.floor_natCast]
    have hsplit : ∑ n ∈ Finset.Icc 1 N,
        normCoeff K (heckeCharVonMangoldt χ) n / (n : ℂ) ^ s =
        (∑ n ∈ Finset.Ico 1 N, LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s n) +
          LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) s N := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hN1]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hn).1
        exact (LSeries.term_of_ne_zero hn0 _ _).symm
      · exact (LSeries.term_of_ne_zero hN0 _ _).symm
    rw [hsplit]
    ring
  rw [hpoly_eq] at hper
  have h2pow : (2 : ℝ) ^ (s.re + c) ≤ 4 := by
    calc (2 : ℝ) ^ (s.re + c) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσc_le
      _ = 4 := by norm_num
  have hNpow1 : (N : ℝ) ^ (1 - s.re) = 1 := by rw [hs, sub_self, Real.rpow_zero]
  have hsc : (s.re + c - 1) ^ (1 : ℝ) = c := by rw [hs, add_sub_cancel_left, Real.rpow_one]
  rw [hNpow1, mul_one, logMajorant_eq_log h2N_cast, logMajorant_eq_log hN_cast, hsc, hs] at hper
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN_cast
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N_cast
  have hterm2 : (24 * 2 ^ (1 + c) / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * N) *
      Real.log N / T ≤
      (96 / π) * (Module.finrank ℚ K : ℝ) * Real.log (2 * N) * Real.log N / T := by
    have hcoeff : 24 * (2 : ℝ) ^ (1 + c) / π ≤ 96 / π := by
      have hle : (2 : ℝ) ^ (1 + c) ≤ 4 := by simpa [hs] using h2pow
      have : 24 * (2 : ℝ) ^ (1 + c) ≤ 96 := by linarith
      exact div_le_div_of_nonneg_right this Real.pi_pos.le
    gcongr
  linarith

end OneLine

end PaperLib.NumberTheory.Hecke
