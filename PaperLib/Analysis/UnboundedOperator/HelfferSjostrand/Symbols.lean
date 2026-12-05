/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Japanese Bracket and Helffer–Sjöstrand Decay Symbols

This module develops the one-dimensional Japanese bracket `LinearPMap.realBracket` and the
decay-class symbol spaces `LinearPMap.IsHelfferSjostrandSymbol f ρ n` (`S^{ρ, n}(ℝ)`) used in
the Helffer–Sjöstrand almost-analytic functional calculus.

## Main declarations

* **Bracket & helpers:** `LinearPMap.realBracket`, `LinearPMap.realBracket_def`,
  `LinearPMap.sq_realBracket`, `LinearPMap.realBracket_zero`, `LinearPMap.realBracket_neg`,
  `LinearPMap.one_le_realBracket`, `LinearPMap.realBracket_pos`, `LinearPMap.realBracket_ne_zero`,
  `LinearPMap.abs_le_realBracket`, `LinearPMap.realBracket_le_one_add_abs`,
  `LinearPMap.realBracket_le_of_abs_le`, `LinearPMap.hasDerivAt_realBracket`,
  `LinearPMap.contDiff_realBracket`, `LinearPMap.integrable_realBracket_rpow`,
  `LinearPMap.iteratedDeriv_comp_iteratedDeriv`, `LinearPMap.hasCompactSupport_iteratedDeriv`,
  `LinearPMap.hasDerivAt_ofReal_iteratedDeriv`.
* **Decay symbols:** `LinearPMap.IsHelfferSjostrandSymbol`,
  `LinearPMap.isHelfferSjostrandSymbol_def`,
  `LinearPMap.IsHelfferSjostrandSymbol.exists_uniform_bound`,
  `LinearPMap.IsHelfferSjostrandSymbol.exists_bound_iteratedDeriv`,
  `LinearPMap.IsHelfferSjostrandSymbol.toBoundedBorelFunction`,
  `LinearPMap.IsHelfferSjostrandSymbol.toBoundedBorelFunction_apply`,
  `LinearPMap.IsHelfferSjostrandSymbol.mono_order`,
  `LinearPMap.IsHelfferSjostrandSymbol.mono_decay`,
  `LinearPMap.IsHelfferSjostrandSymbol.zero`, `LinearPMap.IsHelfferSjostrandSymbol.const_mul`,
  `LinearPMap.IsHelfferSjostrandSymbol.add`, `LinearPMap.IsHelfferSjostrandSymbol.neg`,
  `LinearPMap.IsHelfferSjostrandSymbol.sub`, `LinearPMap.IsHelfferSjostrandSymbol.mul`,
  `LinearPMap.IsHelfferSjostrandSymbol.iteratedDeriv`,
  `LinearPMap.ContDiff.isHelfferSjostrandSymbol_of_hasCompactSupport`.
* **Rational symbols:** `LinearPMap.invOneAddSqSymbol`, `LinearPMap.invOneAddSqSymbol_def`,
  `LinearPMap.invOneAddSqSymbol_zero`, `LinearPMap.invOneAddSqSymbol_neg`,
  `LinearPMap.isHelfferSjostrandSymbol_invOneAddSqSymbol`.

## References

* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex MeasureTheory Set TauCeti
open scoped ContDiff

namespace LinearPMap

section Bracket

/-- The 1D Japanese bracket `⟨x⟩ := √(1 + x ^ 2)` on `ℝ`. -/
@[expose] def realBracket (x : ℝ) : ℝ := √(1 + x ^ 2)

lemma realBracket_def (x : ℝ) : realBracket x = √(1 + x ^ 2) := rfl

@[simp] lemma sq_realBracket (x : ℝ) : realBracket x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)

@[simp] lemma realBracket_zero : realBracket 0 = 1 := by simp [realBracket_def]

@[simp] lemma realBracket_neg (x : ℝ) : realBracket (-x) = realBracket x := by
  simp [realBracket_def]

/-- Lower bound `1 ≤ ⟨x⟩` on `ℝ`. -/
lemma one_le_realBracket (x : ℝ) : 1 ≤ realBracket x :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])

/-- Strict positivity `0 < ⟨x⟩` on `ℝ`. -/
lemma realBracket_pos (x : ℝ) : 0 < realBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_realBracket x)

/-- Nonvanishing `⟨x⟩ ≠ 0` on `ℝ`. -/
lemma realBracket_ne_zero (x : ℝ) : realBracket x ≠ 0 := (realBracket_pos x).ne'

/-- Comparison `|x| ≤ ⟨x⟩` on `ℝ`. -/
lemma abs_le_realBracket (x : ℝ) : |x| ≤ realBracket x := by
  rw [← Real.sqrt_sq_eq_abs, realBracket_def]; exact Real.sqrt_le_sqrt (by linarith)

/-- Subadditive upper bound `⟨x⟩ ≤ 1 + |x|` on `ℝ`. -/
lemma realBracket_le_one_add_abs (x : ℝ) : realBracket x ≤ 1 + |x| := by
  rw [realBracket_def, Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs x, abs_nonneg x]

/-- Monotonicity of `realBracket` from `|x| ≤ R`: `⟨x⟩ ≤ ⟨R⟩`. -/
lemma realBracket_le_of_abs_le {x R : ℝ} (hx : |x| ≤ R) :
    realBracket x ≤ realBracket R := by
  rw [realBracket_def, realBracket_def]
  have hsq : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg x, sq_abs x, hx]
  exact Real.sqrt_le_sqrt (by linarith)

@[fun_prop] lemma continuous_realBracket : Continuous realBracket :=
  (continuous_const.add (continuous_id.pow 2)).sqrt

@[fun_prop] lemma measurable_realBracket : Measurable realBracket :=
  continuous_realBracket.measurable

/-- First derivative of `realBracket`: `(d/dx) ⟨x⟩ = x / ⟨x⟩`. -/
lemma hasDerivAt_realBracket (x : ℝ) : HasDerivAt realBracket (x / realBracket x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  exact (h1.sqrt (by positivity)).congr_deriv (by
    rw [realBracket_def]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + x ^ 2)])

/-- Smoothness `ContDiff ℝ ∞ realBracket` on `ℝ`. -/
lemma contDiff_realBracket : ContDiff ℝ ∞ realBracket :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity

/-- Integrability of `x ↦ realBracket x ^ r` on `ℝ` whenever `r < -1`. -/
theorem integrable_realBracket_rpow {r : ℝ} (hr : r < -1) :
    Integrable (fun x : ℝ ↦ realBracket x ^ r) := by
  have h1 : (Module.finrank ℝ ℝ : ℝ) < -r := by simpa using neg_lt_neg hr
  have heq : (fun x : ℝ ↦ realBracket x ^ r) = fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(-r) / 2) := by
    ext x
    rw [realBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.norm_eq_abs,
      sq_abs, one_div, inv_mul_eq_div, neg_neg]
  rw [heq]; exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := -r) h1

end Bracket

section IteratedDerivHelpers

/-- Composition of iterated derivatives: `iteratedDeriv k (iteratedDeriv p f) =
iteratedDeriv (k + p) f`. -/
lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) (k p : ℕ) :
    _root_.iteratedDeriv k (_root_.iteratedDeriv p f) = _root_.iteratedDeriv (k + p) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- Iterated derivatives preserve compact support for real functions. -/
lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (_root_.iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

/-- Real-to-complex derivative of `t ↦ (iteratedDeriv k f t : ℂ)` when `f` is `C^n` and
`k < n`. -/
lemma hasDerivAt_ofReal_iteratedDeriv {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    {k : ℕ} (hk : k < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((_root_.iteratedDeriv k f t : ℝ) : ℂ))
      ((_root_.iteratedDeriv (k + 1) f x : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (_root_.iteratedDeriv k f) (_root_.iteratedDeriv (k + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt
  exact h1.ofReal_comp

end IteratedDerivHelpers

section Symbols

/-- Decay-class symbol space `S^{ρ, n}`: `f : ℝ → ℝ` is `C^n` and every derivative `f^(k)` for
`k ≤ n` satisfies `|f^(k)(x)| ≤ C_k ⟨x⟩^(ρ - k)`. -/
def IsHelfferSjostrandSymbol (f : ℝ → ℝ) (ρ : ℝ) (n : ℕ) : Prop :=
  ContDiff ℝ n f ∧
    ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ C * realBracket x ^ (ρ - k)

lemma isHelfferSjostrandSymbol_def (f : ℝ → ℝ) (ρ : ℝ) (n : ℕ) :
    IsHelfferSjostrandSymbol f ρ n ↔
      ContDiff ℝ n f ∧
        ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ C * realBracket x ^ (ρ - k) :=
  Iff.rfl

namespace IsHelfferSjostrandSymbol

lemma contDiff {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ} (hf : IsHelfferSjostrandSymbol f ρ n) :
    ContDiff ℝ n f := hf.1

lemma deriv_bound {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ} (hf : IsHelfferSjostrandSymbol f ρ n)
    {k : ℕ} (hk : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |_root_.iteratedDeriv k f x| ≤ C * realBracket x ^ (ρ - k) := hf.2 k hk

lemma continuous_iteratedDeriv {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) {k : ℕ} (hk : k ≤ n) :
    Continuous (_root_.iteratedDeriv k f) :=
  hf.contDiff.continuous_iteratedDeriv k (by exact_mod_cast hk)

lemma differentiable_iteratedDeriv {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) {k : ℕ} (hk : k < n) :
    Differentiable ℝ (_root_.iteratedDeriv k f) :=
  hf.contDiff.differentiable_iteratedDeriv k (by exact_mod_cast hk)

@[fun_prop] lemma continuous {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ} (hf : IsHelfferSjostrandSymbol f ρ n) :
    Continuous f := hf.contDiff.continuous

@[fun_prop] lemma measurable {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ} (hf : IsHelfferSjostrandSymbol f ρ n) :
    Measurable f := hf.continuous.measurable

@[fun_prop] lemma measurable_iteratedDeriv {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) {k : ℕ} (hk : k ≤ n) :
    Measurable (_root_.iteratedDeriv k f) :=
  (hf.continuous_iteratedDeriv hk).measurable

/-- A single uniform constant `C ≥ 0` valid for all derivative orders `k ≤ n`. -/
lemma exists_uniform_bound {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k ≤ n, ∀ x : ℝ, |_root_.iteratedDeriv k f x| ≤ C * realBracket x ^ (ρ - k) := by
  have h : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (k ≤ n → ∀ x : ℝ, |_root_.iteratedDeriv k f x| ≤ C * realBracket x ^ (ρ - k)) := fun k ↦ by
    by_cases hk : k ≤ n
    · obtain ⟨C, hC0, hC⟩ := hf.deriv_bound hk; exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun hle ↦ absurd hle hk⟩
  choose C hC0 hC using h
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun k hk x ↦ ?_⟩
  exact (hC k hk x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (Real.rpow_nonneg (realBracket_pos x).le _))

/-- If `ρ ≤ 0`, every derivative of order `k ≤ n` is globally bounded on `ℝ`. -/
lemma exists_bound_iteratedDeriv {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ ≤ 0) {k : ℕ} (hk : k ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |_root_.iteratedDeriv k f x| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hf.deriv_bound hk
  refine ⟨C, hC0, fun x ↦ (hC x).trans ?_⟩
  simpa using mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_realBracket x) (by linarith)) hC0

/-- Bundle `r ↦ (iteratedDeriv k f r : ℂ)` as a `BoundedBorelFunction ℝ` when `ρ ≤ 0` and
`k ≤ n`. -/
def toBoundedBorelFunction {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ ≤ 0) {k : ℕ} (hk : k ≤ n) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((_root_.iteratedDeriv k f r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hf.measurable_iteratedDeriv hk))
    (by
      obtain ⟨M, hM0, hM⟩ := hf.exists_bound_iteratedDeriv hρ hk
      exact ⟨M, hM0, fun r ↦ by simpa [Complex.norm_real] using hM r⟩)

@[simp]
lemma toBoundedBorelFunction_apply {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ ≤ 0) {k : ℕ} (hk : k ≤ n) (r : ℝ) :
    hf.toBoundedBorelFunction hρ hk r = ((_root_.iteratedDeriv k f r : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Monotonicity of symbol spaces in the regularity order: `S^{ρ, n} ⊆ S^{ρ, m}` for
`m ≤ n`. -/
lemma mono_order {f : ℝ → ℝ} {ρ : ℝ} {m n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hmn : m ≤ n) :
    IsHelfferSjostrandSymbol f ρ m :=
  ⟨hf.contDiff.of_le (by exact_mod_cast hmn), fun k hk ↦ hf.deriv_bound (hk.trans hmn)⟩

/-- Monotonicity of symbol spaces in the decay order: `S^{ρ₁, n} ⊆ S^{ρ₂, n}` for
`ρ₁ ≤ ρ₂`. -/
lemma mono_decay {f : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ₁ n) (hρ : ρ₁ ≤ ρ₂) :
    IsHelfferSjostrandSymbol f ρ₂ n := by
  refine ⟨hf.contDiff, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.deriv_bound hk
  refine ⟨C, hC0, fun x ↦ (hC x).trans ?_⟩
  gcongr; exact one_le_realBracket x

/-- The zero function belongs to `S^{ρ, n}` for every `ρ` and `n`. -/
@[simp]
lemma zero (ρ : ℝ) (n : ℕ) : IsHelfferSjostrandSymbol 0 ρ n :=
  ⟨contDiff_const, fun k _ ↦ ⟨0, le_rfl, fun x ↦ by simp [iteratedDeriv_const_zero]⟩⟩

/-- Closure of `S^{ρ, n}` under real scalar multiplication. -/
lemma const_mul {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (c : ℝ) :
    IsHelfferSjostrandSymbol (fun x ↦ c * f x) ρ n := by
  refine ⟨contDiff_const.mul hf.contDiff, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.deriv_bound hk
  refine ⟨|c| * C, by positivity, fun x ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Closure of `S^{ρ, n}` under pointwise addition. -/
lemma add {f g : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hg : IsHelfferSjostrandSymbol g ρ n) :
    IsHelfferSjostrandSymbol (fun x ↦ f x + g x) ρ n := by
  refine ⟨hf.contDiff.add hg.contDiff, fun k hk ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.deriv_bound hk
  obtain ⟨C₂, hC₂0, hC₂⟩ := hg.deriv_bound hk
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun x ↦ ?_⟩
  rw [show (fun x ↦ f x + g x) = f + g from rfl,
    iteratedDeriv_add (hf.contDiff.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.contDiff.of_le (by exact_mod_cast hk)).contDiffAt]
  calc |_root_.iteratedDeriv k f x + _root_.iteratedDeriv k g x|
      ≤ |_root_.iteratedDeriv k f x| + |_root_.iteratedDeriv k g x| := abs_add_le _ _
    _ ≤ C₁ * realBracket x ^ (ρ - k) + C₂ * realBracket x ^ (ρ - k) := add_le_add (hC₁ x) (hC₂ x)
    _ = (C₁ + C₂) * realBracket x ^ (ρ - k) := by ring

/-- Closure of `S^{ρ, n}` under negation. -/
lemma neg {f : ℝ → ℝ} {ρ : ℝ} {n : ℕ} (hf : IsHelfferSjostrandSymbol f ρ n) :
    IsHelfferSjostrandSymbol (fun x ↦ -f x) ρ n := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

/-- Closure of `S^{ρ, n}` under pointwise subtraction. -/
lemma sub {f g : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hg : IsHelfferSjostrandSymbol g ρ n) :
    IsHelfferSjostrandSymbol (fun x ↦ f x - g x) ρ n := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of decay symbols under pointwise multiplication:
`S^{ρ₁, n} × S^{ρ₂, n} → S^{ρ₁ + ρ₂, n}`. -/
lemma mul {f g : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ₁ n) (hg : IsHelfferSjostrandSymbol g ρ₂ n) :
    IsHelfferSjostrandSymbol (fun x ↦ f x * g x) (ρ₁ + ρ₂) n := by
  refine ⟨hf.contDiff.mul hg.contDiff, fun k hk ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.exists_uniform_bound
  obtain ⟨C₂, hC₂0, hC₂⟩ := hg.exists_uniform_bound
  refine ⟨(∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (C₁ * C₂), by positivity, fun x ↦ ?_⟩
  rw [show (fun x ↦ f x * g x) = f * g from rfl,
    iteratedDeriv_mul (hf.contDiff.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.contDiff.of_le (by exact_mod_cast hk)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hpow : realBracket x ^ (ρ₁ - j) * realBracket x ^ (ρ₂ - ((k - j : ℕ) : ℝ)) =
      realBracket x ^ ((ρ₁ + ρ₂) - k) := by
    rw [← Real.rpow_add (realBracket_pos x), Nat.cast_sub hjk]; congr 1; ring
  have hk1 := hC₁ j (hjk.trans hk) x
  have hk2 := hC₂ (k - j) ((Nat.sub_le k j).trans hk) x
  have hmul : |_root_.iteratedDeriv j f x| * |_root_.iteratedDeriv (k - j) g x| ≤
      (C₁ * realBracket x ^ (ρ₁ - j)) * (C₂ * realBracket x ^ (ρ₂ - ((k - j : ℕ) : ℝ))) :=
    mul_le_mul hk1 hk2 (abs_nonneg _) (mul_nonneg hC₁0 (Real.rpow_nonneg (realBracket_pos x).le _))
  calc (k.choose j : ℝ) * |_root_.iteratedDeriv j f x| * |_root_.iteratedDeriv (k - j) g x|
      = (k.choose j : ℝ) * (|_root_.iteratedDeriv j f x| * |_root_.iteratedDeriv (k - j) g x|) := by
        ring
    _ ≤ (k.choose j : ℝ) * ((C₁ * realBracket x ^ (ρ₁ - j)) *
          (C₂ * realBracket x ^ (ρ₂ - ((k - j : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
    _ = (k.choose j : ℝ) * (C₁ * C₂ * realBracket x ^ ((ρ₁ + ρ₂) - k)) := by
        rw [← hpow]; ring

/-- Closure of decay symbols under differentiation:
if `f ∈ S^{ρ, n}` and `p ≤ n`, then `f^(p) ∈ S^{ρ - p, n - p}`. -/
lemma iteratedDeriv {f : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hp : p ≤ n) :
    IsHelfferSjostrandSymbol (_root_.iteratedDeriv p f) (ρ - p) (n - p) := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rw [iteratedDeriv_comp_iteratedDeriv]; exact hf.continuous_iteratedDeriv (by omega)
    · rw [iteratedDeriv_comp_iteratedDeriv]; exact hf.differentiable_iteratedDeriv (by omega)
  · obtain ⟨C, hC0, hC⟩ := hf.deriv_bound (show k + p ≤ n by omega)
    refine ⟨C, hC0, fun x ↦ ?_⟩
    rw [iteratedDeriv_comp_iteratedDeriv]
    refine (hC x).trans_eq ?_
    congr 2; push_cast; ring

end IsHelfferSjostrandSymbol

/-- Every `C^n` compactly supported function belongs to `IsHelfferSjostrandSymbol f ρ n` for
every real order `ρ`. -/
theorem ContDiff.isHelfferSjostrandSymbol_of_hasCompactSupport {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) (hsupp : HasCompactSupport f) (ρ : ℝ) :
    IsHelfferSjostrandSymbol f ρ n := by
  refine ⟨hf, fun k hk ↦ ?_⟩
  have hcont_k : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hsupp_k : HasCompactSupport (iteratedDeriv k f) := hasCompactSupport_iteratedDeriv hsupp k
  by_cases hne : (tsupport (iteratedDeriv k f)).Nonempty
  · obtain ⟨M, hM⟩ := hcont_k.bounded_above_of_compact_support hsupp_k
    obtain ⟨x₀, _, hx₀⟩ := hsupp_k.isCompact.exists_isMinOn hne
      (continuous_realBracket.rpow_const fun x ↦ Or.inl (realBracket_ne_zero x)).continuousOn
    have hm_pos : 0 < realBracket x₀ ^ (ρ - k) := Real.rpow_pos_of_pos (realBracket_pos x₀) _
    refine ⟨max M 0 / realBracket x₀ ^ (ρ - k), by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (iteratedDeriv k f)
    · calc |iteratedDeriv k f x| ≤ max M 0 := (hM x).trans (le_max_left _ _)
        _ = (max M 0 / realBracket x₀ ^ (ρ - k)) * realBracket x₀ ^ (ρ - k) :=
            (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (max M 0 / realBracket x₀ ^ (ρ - k)) * realBracket x ^ (ρ - k) :=
            mul_le_mul_of_nonneg_left (hx₀ hx) (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (realBracket_pos x).le _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport (iteratedDeriv k f) := by simp [hne]
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]

end Symbols

section RationalSymbols

/-- The rational Cauchy symbol `x ↦ (1 + x ^ 2)⁻¹`, a non-compactly-supported member of
`S^{-2, n}(ℝ)` for every `n : ℕ`. -/
@[expose] def invOneAddSqSymbol (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

lemma invOneAddSqSymbol_def (x : ℝ) : invOneAddSqSymbol x = (1 + x ^ 2)⁻¹ := rfl

@[simp]
lemma invOneAddSqSymbol_zero : invOneAddSqSymbol 0 = 1 := by simp [invOneAddSqSymbol_def]

@[simp]
lemma invOneAddSqSymbol_neg (x : ℝ) : invOneAddSqSymbol (-x) = invOneAddSqSymbol x := by
  simp [invOneAddSqSymbol_def]

private lemma exists_poly_iteratedDeriv_invOneAddSqSymbol (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      ∀ x : ℝ, iteratedDeriv k invOneAddSqSymbol x = P.eval x / (1 + x ^ 2) ^ (k + 1) := by
  induction k with
  | zero => exact ⟨1, by simp, fun x ↦ by simp [invOneAddSqSymbol_def]⟩
  | succ k ih =>
    obtain ⟨P, hdeg, hP⟩ := ih
    let Q : Polynomial ℝ :=
      Polynomial.derivative P * (1 + Polynomial.X ^ 2) -
        Polynomial.C (2 * ((k + 1 : ℕ) : ℝ)) * (Polynomial.X * P)
    refine ⟨Q, ?_, fun x ↦ ?_⟩
    · have h1 : (Polynomial.derivative P * (1 + Polynomial.X ^ 2)).natDegree ≤ k + 1 := by
        rcases eq_or_ne (Polynomial.derivative P) 0 with hz | hnz
        · simp [hz]
        · have hk1 : 1 ≤ k := by
            by_contra hk0
            obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : P.natDegree = 0)
            exact hnz Polynomial.derivative_C
          have h2 : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by compute_degree!
          exact (Polynomial.natDegree_mul_le).trans (by
            have hd := (Polynomial.natDegree_derivative_le (p := P)).trans
              (Nat.sub_le_sub_right hdeg 1)
            omega)
      have h2 : (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ)) *
          (Polynomial.X * P)).natDegree ≤ k + 1 :=
        (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_mul_le).trans
            (by rw [Polynomial.natDegree_X, add_comm]; exact Nat.add_le_add_right hdeg 1))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    · rw [iteratedDeriv_succ, show iteratedDeriv k invOneAddSqSymbol =
        fun t ↦ P.eval t / (1 + t ^ 2) ^ (k + 1) from funext hP]
      have hnum : HasDerivAt (fun t ↦ P.eval t) ((Polynomial.derivative P).eval x) x :=
        P.hasDerivAt x
      have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (1 + x ^ 2) ^ k * (2 * x)) x :=
        (by simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ) :
          HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x).pow (k + 1)
      have hpos : (1 + x ^ 2) ^ (k + 1) ≠ 0 := by positivity
      rw [(hnum.fun_div hden hpos).deriv]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hpos1 : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hpos1, hpos]
      rw [show (1 + x ^ 2) ^ (k + 1 + 1) = (1 + x ^ 2) ^ (k + 1) * (1 + x ^ 2) by rw [pow_succ]]
      ring

/-- The rational Cauchy symbol `x ↦ (1 + x ^ 2)⁻¹` belongs to `S^{-2, n}(ℝ)` for every
`n : ℕ`. -/
theorem isHelfferSjostrandSymbol_invOneAddSqSymbol (n : ℕ) :
    IsHelfferSjostrandSymbol invOneAddSqSymbol (-2) n := by
  have hinf : ContDiff ℝ ∞ invOneAddSqSymbol :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity
  refine ⟨hinf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)), fun k _ ↦ ?_⟩
  obtain ⟨P, hdeg, hP⟩ := exists_poly_iteratedDeriv_invOneAddSqSymbol k
  refine ⟨∑ j ∈ Finset.range (k + 1), |P.coeff j|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [hP x, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ (k + 1))]
  have heval : |P.eval x| ≤ (∑ j ∈ Finset.range (k + 1), |P.coeff j|) * realBracket x ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_mul, abs_pow]
    have hpow_le : |x| ^ j ≤ realBracket x ^ k :=
      (pow_le_pow_left₀ (abs_nonneg x) (abs_le_realBracket x) j).trans
        (pow_le_pow_right₀ (one_le_realBracket x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
  have hden : (1 + x ^ 2) ^ (k + 1) = realBracket x ^ (2 * k + 2) := by
    rw [← sq_realBracket x, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
  have hdiv : realBracket x ^ k / realBracket x ^ (2 * k + 2) = realBracket x ^ ((-2 : ℝ) - k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (realBracket_pos x)]
    congr 1; push_cast; ring
  calc |P.eval x| / (1 + x ^ 2) ^ (k + 1)
      ≤ (∑ j ∈ Finset.range (k + 1), |P.coeff j|) * realBracket x ^ k /
          realBracket x ^ (2 * k + 2) := by
        rw [hden]
        exact div_le_div_of_nonneg_right heval (pow_nonneg (realBracket_pos x).le _)
    _ = (∑ j ∈ Finset.range (k + 1), |P.coeff j|) * realBracket x ^ ((-2 : ℝ) - k) := by
        rw [mul_div_assoc, hdiv]

end RationalSymbols

end LinearPMap

end
