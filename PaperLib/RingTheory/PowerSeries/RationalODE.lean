/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.Eisenstein

/-!
# Formal Solutions of First-Order Rational ODEs and Arithmetic Growth Bounds

This module develops the formal power-series theory of first-order algebraic differential
equations $Q(X, y) y' = P(X, y)$ with initial value $y(0) = y_0$, bounded-prime-denominator and
geometric arithmetic growth classes on $\mathbb{Q}\llbracket X \rrbracket$, base-field descent of
algebraicity over $k[X]$, the open Dodokhtar algebraic-ODE conjectures, and concrete algebraic
and transcendental ODE examples:

1. **Formal rational ODE solutions (`PowerSeries.IsRationalODESolution`)**:
   `y : K⟦X⟧` satisfies `y(0) = algebraMap R K y₀` and `Q(X, y) * d⁄dX y = P(X, y)` for bivariate
   polynomials `P, Q : MvPolynomial (Fin 2) R`, compatible with base-ring specialization
   (`PowerSeries.isRationalODESolution_algebraMap_iff`) and `R`-algebra pushforward
   (`PowerSeries.IsRationalODESolution.map`).
2. **Bounded prime denominators and geometric boundedness**:
   `PowerSeries.HasBoundedPrimeDenom` (`∃ N ≥ 1, ∀ n, ∃ z k, N^k aₙ = z`, equivalently
   `den(aₙ) ∣ N^k`), closed under ring operations and containing `PowerSeries.IsEisensteinBounded`;
   and `PowerSeries.IsGeometricBounded` (`∃ N ≥ 1, ∀ n, ∃ z, N^n aₙ = z`), satisfied by every
   algebraic series in `ℚ⟦X⟧` with integer constant term by Eisenstein's theorem.
3. **Existence and uniqueness of formal Taylor solutions**:
   explicit recursive jet construction `PowerSeries.rationalODETrunc` and limit series
   `PowerSeries.rationalODESol`, proving `PowerSeries.existsUnique_isRationalODESolution` over any
   characteristic-zero field `K` whenever `Q(0, y₀) ≠ 0`.
4. **Base-field descent of algebraicity**:
   `PowerSeries.isAlgebraic_map_iff` shows `PowerSeries.map φ y` is algebraic over `K[X]` if and
   only if `y` is algebraic over `k[X]` for any field homomorphism `φ : k →+* K`.
5. **Open Dodokhtar algebraic-ODE conjectures and examples**:
   `PowerSeries.DodokhtarAlgebraicODEConjecture` and `PowerSeries.DodokhtarGeometricODEConjecture`,
   paired with the Catalan solution `(1 - 2 Y) y' = 1` (`PowerSeries.catalanODESol`, algebraic and
   geometrically bounded) and the formal logarithm `(1 + X) y' = 1` (`PowerSeries.logOneAddSeries`,
   violating `HasBoundedPrimeDenom`).

## Main definitions

* `PowerSeries.IsRationalODESolution`: formal power-series solution predicate for
  `Q(X, y) * y' = P(X, y)` with `y(0) = algebraMap R K y₀`.
* `PowerSeries.HasBoundedPrimeDenom`: bounded-prime-denominator condition on `ℚ⟦X⟧`.
* `PowerSeries.IsGeometricBounded`: geometric denominator bound `∃ N ≥ 1, ∀ n, N^n * aₙ ∈ ℤ`.
* `PowerSeries.rationalODETrunc`, `PowerSeries.rationalODESol`: recursive Taylor jets and limit
  formal solution for `Q(X, y) * y' = P(X, y)`, `y(0) = y₀`.
* `PowerSeries.DodokhtarAlgebraicODEConjecture`, `PowerSeries.DodokhtarGeometricODEConjecture`:
  open conjectures predicting algebraicity over `ℚ[X]` for bounded-denominator rational-ODE
  solutions with `y(0) = 0` and `Q(0, 0) ≠ 0`.
* `PowerSeries.catalanODESol`: shifted Catalan series solving `(1 - 2 Y) y' = 1`, `y(0) = 0`.
* `PowerSeries.logOneAddSeries`: formal series `log(1 + X)` solving `(1 + X) y' = 1`, `y(0) = 0`.

## Main results

* `PowerSeries.isRationalODESolution_def`, `PowerSeries.isRationalODESolution_iff`,
  `PowerSeries.isRationalODESolution_algebraMap_iff`, `PowerSeries.IsRationalODESolution.map`:
  base-change and functoriality for `IsRationalODESolution`.
* `PowerSeries.hasBoundedPrimeDenom_def`, `PowerSeries.hasBoundedPrimeDenom_iff`,
  `PowerSeries.hasBoundedPrimeDenom_iff_exists_dvd`, `PowerSeries.hasBoundedPrimeDenom_zero`,
  `PowerSeries.hasBoundedPrimeDenom_one`, `PowerSeries.hasBoundedPrimeDenom_C`,
  `PowerSeries.hasBoundedPrimeDenom_X`, `PowerSeries.hasBoundedPrimeDenom_map_intCast`,
  `PowerSeries.hasBoundedPrimeDenom_polynomial`, `PowerSeries.HasBoundedPrimeDenom.add`,
  `PowerSeries.HasBoundedPrimeDenom.neg`, `PowerSeries.HasBoundedPrimeDenom.sub`,
  `PowerSeries.HasBoundedPrimeDenom.smul`, `PowerSeries.HasBoundedPrimeDenom.mul`,
  `PowerSeries.IsEisensteinBounded.hasBoundedPrimeDenom`: characterizations and closure laws for
  `HasBoundedPrimeDenom`.
* `PowerSeries.isGeometricBounded_def`, `PowerSeries.isGeometricBounded_iff`,
  `PowerSeries.isGeometricBounded_zero`, `PowerSeries.isGeometricBounded_one`,
  `PowerSeries.isGeometricBounded_X`, `PowerSeries.isGeometricBounded_map_intCast`,
  `PowerSeries.IsGeometricBounded.add`, `PowerSeries.IsGeometricBounded.neg`,
  `PowerSeries.IsGeometricBounded.sub`, `PowerSeries.IsGeometricBounded.mul`,
  `PowerSeries.IsGeometricBounded.isEisensteinBounded`,
  `PowerSeries.IsGeometricBounded.hasBoundedPrimeDenom`,
  `PowerSeries.IsAlgebraic.isGeometricBounded_of_int_const`,
  `PowerSeries.IsAlgebraic.isGeometricBounded_of_constantCoeff_zero`: arithmetic closure and
  Eisenstein's theorem for `IsGeometricBounded`.
* `PowerSeries.rationalODETrunc_def`, `PowerSeries.rationalODETrunc_zero`,
  `PowerSeries.rationalODETrunc_succ`, `PowerSeries.rationalODESol_def`,
  `PowerSeries.coeff_rationalODESol`, `PowerSeries.constantCoeff_rationalODESol`,
  `PowerSeries.trunc_succ_rationalODESol`, `PowerSeries.isRationalODESolution_rationalODESol`,
  `PowerSeries.eq_rationalODESol_of_isRationalODESolution`,
  `PowerSeries.existsUnique_isRationalODESolution`: existence and uniqueness of formal Taylor
  solutions in characteristic zero when `Q(0, y₀) ≠ 0`.
* `PowerSeries.isAlgebraic_map_iff`: base-field descent of algebraicity over `k[X]`.
* `PowerSeries.dodokhtarAlgebraicODEConjecture_def`,
  `PowerSeries.dodokhtarAlgebraicODEConjecture_iff`,
  `PowerSeries.dodokhtarGeometricODEConjecture_def`,
  `PowerSeries.dodokhtarGeometricODEConjecture_iff`,
  `PowerSeries.DodokhtarAlgebraicODEConjecture.dodokhtarGeometricODEConjecture`: conjecture
  unfoldings and implication between the two forms.
* `PowerSeries.catalanODESol_def`, `PowerSeries.constantCoeff_catalanODESol`,
  `PowerSeries.coeff_succ_catalanODESol`, `PowerSeries.isRationalODESolution_catalanODESol`,
  `PowerSeries.isAlgebraic_catalanODESol`, `PowerSeries.isGeometricBounded_catalanODESol`,
  `PowerSeries.hasBoundedPrimeDenom_catalanODESol`, `PowerSeries.catalanODESol_eq_rationalODESol`,
  `PowerSeries.logOneAddSeries_def`, `PowerSeries.constantCoeff_logOneAddSeries`,
  `PowerSeries.coeff_logOneAddSeries`, `PowerSeries.isRationalODESolution_logOneAddSeries`,
  `PowerSeries.not_hasBoundedPrimeDenom_logOneAddSeries`,
  `PowerSeries.not_isGeometricBounded_logOneAddSeries`,
  `PowerSeries.not_isAlgebraic_logOneAddSeries`: algebraic Catalan and transcendental logarithmic
  ODE examples.

## References

* Y. André, *G-Functions and Geometry*, Vieweg, Braunschweig, 1989,
  `doi:10.1007/978-3-663-14108-2`.
* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the Grothendieck
  conjecture on linear differential equations*, Number Theory (New York, 1983–84), Springer,
  Berlin, 1985, `doi:10.1007/bfb0074601`.
* J. Denef and L. Lipshitz, *Power series solutions of algebraic differential equations*,
  Math. Ann. **267** (1984), 213–238, `doi:10.1007/bf01579200`.
* W. M. Schmidt, *Eisenstein's theorem on power series expansions of algebraic functions*,
  Acta Arith. **56** (1990), no. 2, 161–179, `doi:10.4064/aa-56-2-161-179`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511609589`.

## Tags

formal power series, rational differential equation, Eisenstein bounded, bounded prime
denominators, geometric boundedness, base-field descent, Dodokhtar conjecture
-/

public section

open scoped Polynomial PowerSeries

namespace PowerSeries

private theorem algebraMap_poly_eq_coe {R : Type*} [CommSemiring R] (p : R[X]) :
    algebraMap R[X] R⟦X⟧ p = (p : R⟦X⟧) := by
  rw [algebraMap_apply', Algebra.algebraMap_self, map_id]
  rfl

/-! ### 1. Formal Rational ODE Solutions -/

section RationalODEDef

/-- A formal power series `y : K⟦X⟧` solves the first-order rational differential equation
`Q(X, y) * y' = P(X, y)` with initial value `y(0) = algebraMap R K y₀`. -/
@[expose] def IsRationalODESolution {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (P Q : MvPolynomial (Fin 2) R) (y₀ : R) (y : K⟦X⟧) : Prop :=
  constantCoeff y = algebraMap R K y₀ ∧
    MvPolynomial.aeval ![X, y] Q * d⁄dX y = MvPolynomial.aeval ![X, y] P

/-- Definitional unfolding of `PowerSeries.IsRationalODESolution`. -/
theorem isRationalODESolution_def {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (P Q : MvPolynomial (Fin 2) R) (y₀ : R) (y : K⟦X⟧) :
    IsRationalODESolution P Q y₀ y ↔
      constantCoeff y = algebraMap R K y₀ ∧
        MvPolynomial.aeval ![X, y] Q * d⁄dX y = MvPolynomial.aeval ![X, y] P :=
  Iff.rfl

/-- Simp/grind characterization of `PowerSeries.IsRationalODESolution`. -/
@[simp, grind =]
theorem isRationalODESolution_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (P Q : MvPolynomial (Fin 2) R) (y₀ : R) (y : K⟦X⟧) :
    IsRationalODESolution P Q y₀ y ↔
      constantCoeff y = algebraMap R K y₀ ∧
        MvPolynomial.aeval ![X, y] Q * d⁄dX y = MvPolynomial.aeval ![X, y] P :=
  Iff.rfl

/-- Base-ring specialization of `PowerSeries.IsRationalODESolution`: an ODE over `R` induces the
same relation over `K` via `MvPolynomial.map (algebraMap R K)`. -/
theorem isRationalODESolution_algebraMap_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (P Q : MvPolynomial (Fin 2) R) (y₀ : R) (y : K⟦X⟧) :
    IsRationalODESolution P Q y₀ y ↔
      IsRationalODESolution (MvPolynomial.map (algebraMap R K) P)
        (MvPolynomial.map (algebraMap R K) Q) (algebraMap R K y₀) y := by
  simp only [isRationalODESolution_iff, Algebra.algebraMap_self, RingHom.id_apply,
    MvPolynomial.aeval_map_algebraMap]

/-- Pushforward of `PowerSeries.IsRationalODESolution` along an `R`-algebra homomorphism
`φ : K →ₐ[R] L`. -/
theorem IsRationalODESolution.map {R K L : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L) {P Q : MvPolynomial (Fin 2) R} {y₀ : R}
    {y : K⟦X⟧} (hy : IsRationalODESolution P Q y₀ y) :
    IsRationalODESolution P Q y₀ (PowerSeries.map φ.toRingHom y) := by
  rw [isRationalODESolution_iff] at hy ⊢
  let Φ : K⟦X⟧ →ₐ[R] L⟦X⟧ :=
    { toRingHom := PowerSeries.map φ.toRingHom
      commutes' := fun r ↦ by
        ext n
        cases n <;> simp [algebraMap_apply, φ.commutes] }
  have hmap_aeval : ∀ F : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![X, PowerSeries.map φ.toRingHom y] F =
        Φ (MvPolynomial.aeval ![X, y] F) := fun F ↦ by
    change MvPolynomial.aeval ![X, PowerSeries.map φ.toRingHom y] F =
      (Φ.comp (MvPolynomial.aeval ![X, y])) F
    rw [MvPolynomial.comp_aeval]
    congr 1
    ext i
    fin_cases i <;> simp [Φ]
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hy.1,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes]
  · rw [hmap_aeval Q, hmap_aeval P, derivative_map]
    change PowerSeries.map φ.toRingHom (MvPolynomial.aeval ![X, y] Q) *
        PowerSeries.map φ.toRingHom (d⁄dX y) =
      PowerSeries.map φ.toRingHom (MvPolynomial.aeval ![X, y] P)
    rw [← map_mul, hy.2]

end RationalODEDef

/-! ### 2. Bounded Prime Denominators and Geometric Boundedness -/

section ArithmeticGrowth

/-- A rational formal power series `f : ℚ⟦X⟧` has *bounded prime denominators* if there exists an
integer `N ≥ 1` such that for every `n : ℕ`, `(N : ℚ) ^ k * coeff n f ∈ ℤ` for some `k : ℕ`. -/
@[expose] def HasBoundedPrimeDenom (f : ℚ⟦X⟧) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ (z : ℤ) (k : ℕ), (N : ℚ) ^ k * coeff n f = (z : ℚ)

/-- Definitional unfolding of `PowerSeries.HasBoundedPrimeDenom`. -/
theorem hasBoundedPrimeDenom_def {f : ℚ⟦X⟧} :
    HasBoundedPrimeDenom f ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ (z : ℤ) (k : ℕ), (N : ℚ) ^ k * coeff n f = (z : ℚ) :=
  Iff.rfl

/-- Characterization of `PowerSeries.HasBoundedPrimeDenom`. -/
theorem hasBoundedPrimeDenom_iff {f : ℚ⟦X⟧} :
    HasBoundedPrimeDenom f ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ (z : ℤ) (k : ℕ), (N : ℚ) ^ k * coeff n f = (z : ℚ) :=
  Iff.rfl

/-- Divisibility characterization of bounded prime denominators: `HasBoundedPrimeDenom f` holds if
and only if some positive integer `N ≥ 1` has a power divisible by `(coeff n f).den` for all `n`.
-/
theorem hasBoundedPrimeDenom_iff_exists_dvd {f : ℚ⟦X⟧} :
    HasBoundedPrimeDenom f ↔ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ k : ℕ, (coeff n f).den ∣ N ^ k := by
  rw [hasBoundedPrimeDenom_def]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨z, k, hzk⟩ := h n
    refine ⟨k, ?_⟩
    have hmul : (N : ℚ) ^ k * ((coeff n f).num : ℚ) / ((coeff n f).den : ℚ) = (z : ℚ) := by
      rwa [mul_div_assoc, Rat.num_div_den]
    have hden_ne : ((coeff n f).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (coeff n f).pos.ne'
    have hint : ((N ^ k : ℕ) : ℤ) * (coeff n f).num = z * ((coeff n f).den : ℤ) := by
      have hq : (((N ^ k : ℕ) : ℤ) * (coeff n f).num : ℚ) = (z * ((coeff n f).den : ℤ) : ℚ) := by
        push_cast
        exact (div_eq_iff hden_ne).mp hmul
      exact_mod_cast hq
    have hdvd_abs : (coeff n f).den ∣ N ^ k * (coeff n f).num.natAbs := by
      refine Int.ofNat_dvd.mp ⟨z.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hint
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact_mod_cast habs.trans (Nat.mul_comm _ _)
    exact (coeff n f).reduced.symm.dvd_of_dvd_mul_right hdvd_abs
  · obtain ⟨k, m, hm⟩ := h n
    refine ⟨(m : ℤ) * (coeff n f).num, k, ?_⟩
    calc (N : ℚ) ^ k * coeff n f
        = (m : ℚ) * (((coeff n f).den : ℚ) * coeff n f) := by
          rw [← Nat.cast_pow, hm]; push_cast; ring
      _ = (((m : ℤ) * (coeff n f).num : ℤ) : ℚ) := by
          rw [Rat.den_mul_eq_num]; push_cast; rfl

/-- The zero power series has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_zero : HasBoundedPrimeDenom 0 :=
  ⟨1, le_rfl, fun _ ↦ ⟨0, 0, by simp⟩⟩

/-- The constant power series `1` has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_one : HasBoundedPrimeDenom 1 :=
  ⟨1, le_rfl, fun n ↦ by
    rcases eq_or_ne n 0 with rfl | h
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp [h]⟩⟩

/-- Every constant rational power series `C r` has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_C (r : ℚ) : HasBoundedPrimeDenom (C r) := by
  refine ⟨r.den, Nat.succ_le_of_lt r.pos, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨r.num, 1, by rw [pow_one, coeff_zero_C, Rat.den_mul_eq_num]⟩
  | succ n => exact ⟨0, 0, by simp⟩

/-- The indeterminate `X : ℚ⟦X⟧` has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_X : HasBoundedPrimeDenom X :=
  ⟨1, le_rfl, fun n ↦ by
    rcases eq_or_ne n 1 with rfl | h
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp [coeff_X, h]⟩⟩

/-- Every power series with integer coefficients has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_map_intCast (g : ℤ⟦X⟧) :
    HasBoundedPrimeDenom (map (Int.castRingHom ℚ) g) :=
  ⟨1, le_rfl, fun n ↦ ⟨coeff n g, 0, by simp⟩⟩

/-- Every Eisenstein bounded power series has bounded prime denominators. -/
theorem IsEisensteinBounded.hasBoundedPrimeDenom {f : ℚ⟦X⟧} (hf : IsEisensteinBounded f) :
    HasBoundedPrimeDenom f := by
  obtain ⟨c, hc, hz⟩ := hf
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  exact ⟨z, n + 1, hzn⟩

/-- Every rational polynomial coerced into `ℚ⟦X⟧` has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_polynomial (p : ℚ[X]) : HasBoundedPrimeDenom (p : ℚ⟦X⟧) :=
  (isEisensteinBounded_polynomial p).hasBoundedPrimeDenom

namespace HasBoundedPrimeDenom

/-- The sum of two power series with bounded prime denominators has bounded prime denominators. -/
protected theorem add {f g : ℚ⟦X⟧} (hf : HasBoundedPrimeDenom f) (hg : HasBoundedPrimeDenom g) :
    HasBoundedPrimeDenom (f + g) := by
  obtain ⟨N₁, hN₁, hz₁⟩ := hf
  obtain ⟨N₂, hN₂, hz₂⟩ := hg
  refine ⟨N₁ * N₂, Nat.mul_le_mul hN₁ hN₂, fun n ↦ ?_⟩
  obtain ⟨z₁, k₁, h₁⟩ := hz₁ n
  obtain ⟨z₂, k₂, h₂⟩ := hz₂ n
  let k : ℕ := max k₁ k₂
  refine ⟨(N₁ : ℤ) ^ (k - k₁) * (N₂ : ℤ) ^ k * z₁ +
    (N₁ : ℤ) ^ k * (N₂ : ℤ) ^ (k - k₂) * z₂, k, ?_⟩
  rw [map_add, Nat.cast_mul, mul_pow, mul_add]
  have hk₁ : (N₁ : ℚ) ^ k = (N₁ : ℚ) ^ (k - k₁) * (N₁ : ℚ) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
  have hk₂ : (N₂ : ℚ) ^ k = (N₂ : ℚ) ^ (k - k₂) * (N₂ : ℚ) ^ k₂ := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
  push_cast
  calc (N₁ : ℚ) ^ k * (N₂ : ℚ) ^ k * coeff n f + (N₁ : ℚ) ^ k * (N₂ : ℚ) ^ k * coeff n g
      = (N₁ : ℚ) ^ (k - k₁) * (N₂ : ℚ) ^ k * ((N₁ : ℚ) ^ k₁ * coeff n f) +
          (N₁ : ℚ) ^ k * (N₂ : ℚ) ^ (k - k₂) * ((N₂ : ℚ) ^ k₂ * coeff n g) := by
        rw [hk₁, hk₂]
        ring
    _ = (N₁ : ℚ) ^ (k - k₁) * (N₂ : ℚ) ^ k * (z₁ : ℚ) +
          (N₁ : ℚ) ^ k * (N₂ : ℚ) ^ (k - k₂) * (z₂ : ℚ) := by rw [h₁, h₂]

/-- The negation of a power series with bounded prime denominators has bounded prime
denominators. -/
protected theorem neg {f : ℚ⟦X⟧} (hf : HasBoundedPrimeDenom f) : HasBoundedPrimeDenom (-f) := by
  obtain ⟨N, hN, hz⟩ := hf
  refine ⟨N, hN, fun n ↦ ?_⟩
  obtain ⟨z, k, hzk⟩ := hz n
  exact ⟨-z, k, by rw [map_neg, mul_neg, hzk, Int.cast_neg]⟩

/-- The difference of two power series with bounded prime denominators has bounded prime
denominators. -/
protected theorem sub {f g : ℚ⟦X⟧} (hf : HasBoundedPrimeDenom f) (hg : HasBoundedPrimeDenom g) :
    HasBoundedPrimeDenom (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The product of two power series with bounded prime denominators has bounded prime
denominators. -/
protected theorem mul {f g : ℚ⟦X⟧} (hf : HasBoundedPrimeDenom f) (hg : HasBoundedPrimeDenom g) :
    HasBoundedPrimeDenom (f * g) := by
  obtain ⟨N₁, hN₁, hz₁⟩ := hf
  obtain ⟨N₂, hN₂, hz₂⟩ := hg
  refine ⟨N₁ * N₂, Nat.mul_le_mul hN₁ hN₂, fun n ↦ ?_⟩
  choose z₁ k₁ hz₁' using hz₁
  choose z₂ k₂ hz₂' using hz₂
  let K : ℕ := (Finset.range (n + 1)).sup fun i ↦ max (k₁ i) (k₂ (n - i))
  refine ⟨∑ i ∈ Finset.range (n + 1),
    ((N₁ : ℤ) ^ (K - k₁ i) * z₁ i) * ((N₂ : ℤ) ^ (K - k₂ (n - i)) * z₂ (n - i)), K, ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Nat.cast_mul,
    mul_pow]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : max (k₁ i) (k₂ (n - i)) ≤ K :=
    Finset.le_sup (f := fun j ↦ max (k₁ j) (k₂ (n - j))) hi
  have hk₁ : (N₁ : ℚ) ^ K = (N₁ : ℚ) ^ (K - k₁ i) * (N₁ : ℚ) ^ k₁ i := by
    rw [← pow_add, Nat.sub_add_cancel ((le_max_left _ _).trans hle)]
  have hk₂ : (N₂ : ℚ) ^ K = (N₂ : ℚ) ^ (K - k₂ (n - i)) * (N₂ : ℚ) ^ k₂ (n - i) := by
    rw [← pow_add, Nat.sub_add_cancel ((le_max_right _ _).trans hle)]
  calc (N₁ : ℚ) ^ K * (N₂ : ℚ) ^ K * (coeff i f * coeff (n - i) g)
      = ((N₁ : ℚ) ^ (K - k₁ i) * ((N₁ : ℚ) ^ k₁ i * coeff i f)) *
          ((N₂ : ℚ) ^ (K - k₂ (n - i)) * ((N₂ : ℚ) ^ k₂ (n - i) * coeff (n - i) g)) := by
        rw [hk₁, hk₂]
        ring
    _ = ((N₁ : ℚ) ^ (K - k₁ i) * (z₁ i : ℚ)) *
          ((N₂ : ℚ) ^ (K - k₂ (n - i)) * (z₂ (n - i) : ℚ)) := by
        rw [hz₁' i, hz₂' (n - i)]

/-- Scalar multiplication by any rational number preserves bounded prime denominators. -/
protected theorem smul (r : ℚ) {f : ℚ⟦X⟧} (hf : HasBoundedPrimeDenom f) :
    HasBoundedPrimeDenom (r • f) := by
  rw [show r • f = C r * f by ext n; simp]
  exact (hasBoundedPrimeDenom_C r).mul hf

end HasBoundedPrimeDenom

/-- A rational formal power series `f : ℚ⟦X⟧` is *geometrically bounded* if there exists an integer
`N ≥ 1` such that `(N : ℚ) ^ n * coeff n f` is an integer for every `n : ℕ`. -/
@[expose] def IsGeometricBounded (f : ℚ⟦X⟧) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ z : ℤ, (N : ℚ) ^ n * coeff n f = (z : ℚ)

/-- Definitional unfolding of `PowerSeries.IsGeometricBounded`. -/
theorem isGeometricBounded_def {f : ℚ⟦X⟧} :
    IsGeometricBounded f ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ z : ℤ, (N : ℚ) ^ n * coeff n f = (z : ℚ) :=
  Iff.rfl

/-- Characterization of `PowerSeries.IsGeometricBounded`. -/
theorem isGeometricBounded_iff {f : ℚ⟦X⟧} :
    IsGeometricBounded f ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ z : ℤ, (N : ℚ) ^ n * coeff n f = (z : ℚ) :=
  Iff.rfl

/-- Every geometrically bounded power series is Eisenstein bounded. -/
theorem IsGeometricBounded.isEisensteinBounded {f : ℚ⟦X⟧} (hf : IsGeometricBounded f) :
    IsEisensteinBounded f := by
  obtain ⟨N, hN, hz⟩ := hf
  refine ⟨N, hN, fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  exact ⟨(N : ℤ) * z, by rw [pow_succ', mul_assoc, hzn]; push_cast; rfl⟩

/-- Every geometrically bounded power series has bounded prime denominators. -/
theorem IsGeometricBounded.hasBoundedPrimeDenom {f : ℚ⟦X⟧} (hf : IsGeometricBounded f) :
    HasBoundedPrimeDenom f := by
  obtain ⟨N, hN, hz⟩ := hf
  refine ⟨N, hN, fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  exact ⟨z, n, hzn⟩

/-- By Eisenstein's theorem, every algebraic power series `f : ℚ⟦X⟧` with integer constant term is
geometrically bounded. -/
theorem IsAlgebraic.isGeometricBounded_of_int_const {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f)
    (h0 : ∃ z₀ : ℤ, constantCoeff f = (z₀ : ℚ)) : IsGeometricBounded f :=
  exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff hf h0

/-- By Eisenstein's theorem, every algebraic power series `f : ℚ⟦X⟧` with vanishing constant term
is geometrically bounded. -/
theorem IsAlgebraic.isGeometricBounded_of_constantCoeff_zero {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f)
    (h0 : constantCoeff f = 0) : IsGeometricBounded f :=
  IsAlgebraic.isGeometricBounded_of_int_const hf ⟨0, by simpa using h0⟩

/-- The zero power series is geometrically bounded. -/
theorem isGeometricBounded_zero : IsGeometricBounded 0 :=
  ⟨1, le_rfl, fun _ ↦ ⟨0, by simp⟩⟩

/-- The constant power series `1` is geometrically bounded. -/
theorem isGeometricBounded_one : IsGeometricBounded 1 :=
  ⟨1, le_rfl, fun n ↦ by
    rcases eq_or_ne n 0 with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩⟩

/-- The indeterminate `X : ℚ⟦X⟧` is geometrically bounded. -/
theorem isGeometricBounded_X : IsGeometricBounded X :=
  ⟨1, le_rfl, fun n ↦ by
    rcases eq_or_ne n 1 with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [coeff_X, h]⟩⟩

/-- Every integer-coefficient power series is geometrically bounded. -/
theorem isGeometricBounded_map_intCast (g : ℤ⟦X⟧) :
    IsGeometricBounded (map (Int.castRingHom ℚ) g) :=
  ⟨1, le_rfl, fun n ↦ ⟨coeff n g, by simp⟩⟩

namespace IsGeometricBounded

/-- The sum of two geometrically bounded power series is geometrically bounded. -/
protected theorem add {f g : ℚ⟦X⟧} (hf : IsGeometricBounded f) (hg : IsGeometricBounded g) :
    IsGeometricBounded (f + g) := by
  obtain ⟨N₁, hN₁, hz₁⟩ := hf
  obtain ⟨N₂, hN₂, hz₂⟩ := hg
  refine ⟨N₁ * N₂, Nat.mul_le_mul hN₁ hN₂, fun n ↦ ?_⟩
  obtain ⟨z₁, h₁⟩ := hz₁ n
  obtain ⟨z₂, h₂⟩ := hz₂ n
  refine ⟨(N₂ : ℤ) ^ n * z₁ + (N₁ : ℤ) ^ n * z₂, ?_⟩
  rw [map_add, Nat.cast_mul, mul_pow]
  push_cast
  linear_combination (N₂ : ℚ) ^ n * h₁ + (N₁ : ℚ) ^ n * h₂

/-- The negation of a geometrically bounded power series is geometrically bounded. -/
protected theorem neg {f : ℚ⟦X⟧} (hf : IsGeometricBounded f) : IsGeometricBounded (-f) := by
  obtain ⟨N, hN, hz⟩ := hf
  refine ⟨N, hN, fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  exact ⟨-z, by rw [map_neg, mul_neg, hzn, Int.cast_neg]⟩

/-- The difference of two geometrically bounded power series is geometrically bounded. -/
protected theorem sub {f g : ℚ⟦X⟧} (hf : IsGeometricBounded f) (hg : IsGeometricBounded g) :
    IsGeometricBounded (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The product of two geometrically bounded power series is geometrically bounded. -/
protected theorem mul {f g : ℚ⟦X⟧} (hf : IsGeometricBounded f) (hg : IsGeometricBounded g) :
    IsGeometricBounded (f * g) := by
  obtain ⟨N₁, hN₁, hz₁⟩ := hf
  obtain ⟨N₂, hN₂, hz₂⟩ := hg
  refine ⟨N₁ * N₂, Nat.mul_le_mul hN₁ hN₂, fun n ↦ ?_⟩
  choose z₁ hz₁' using hz₁
  choose z₂ hz₂' using hz₂
  refine ⟨∑ i ∈ Finset.range (n + 1),
    ((N₁ : ℤ) ^ (n - i) * z₁ i) * ((N₂ : ℤ) ^ i * z₂ (n - i)), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Nat.cast_mul,
    mul_pow]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hN₁n : (N₁ : ℚ) ^ n = (N₁ : ℚ) ^ (n - i) * (N₁ : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  have hN₂n : (N₂ : ℚ) ^ n = (N₂ : ℚ) ^ i * (N₂ : ℚ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  calc (N₁ : ℚ) ^ n * (N₂ : ℚ) ^ n * (coeff i f * coeff (n - i) g)
      = ((N₁ : ℚ) ^ (n - i) * ((N₁ : ℚ) ^ i * coeff i f)) *
          ((N₂ : ℚ) ^ i * ((N₂ : ℚ) ^ (n - i) * coeff (n - i) g)) := by
        rw [hN₁n, hN₂n]
        ring
    _ = ((N₁ : ℚ) ^ (n - i) * (z₁ i : ℚ)) * ((N₂ : ℚ) ^ i * (z₂ (n - i) : ℚ)) := by
        rw [hz₁' i, hz₂' (n - i)]

end IsGeometricBounded

end ArithmeticGrowth

/-! ### 3. Existence and Uniqueness of Formal Taylor Solutions -/

section FormalTaylorSolution

variable {K : Type*} [Field K]

/-- Recursive degree-`n` Taylor polynomial jet `rationalODETrunc P Q y₀ n : K[X]` solving
`Q(X, y) * y' = P(X, y)` with `y(0) = y₀` up to order `X ^ n`. -/
@[expose] noncomputable def rationalODETrunc (P Q : MvPolynomial (Fin 2) K) (y₀ : K) : ℕ → K[X]
  | 0 => Polynomial.C y₀
  | n + 1 =>
    let p := rationalODETrunc P Q y₀ n
    let R := MvPolynomial.aeval ![Polynomial.X, p] P -
      MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative
    let c := R.coeff n / (MvPolynomial.eval ![0, y₀] Q * ((n : K) + 1))
    p + Polynomial.monomial (n + 1) c

/-- Definitional unfolding of `PowerSeries.rationalODETrunc`. -/
theorem rationalODETrunc_def (P Q : MvPolynomial (Fin 2) K) (y₀ : K) (n : ℕ) :
    rationalODETrunc P Q y₀ n =
      match n with
      | 0 => Polynomial.C y₀
      | k + 1 =>
        let p := rationalODETrunc P Q y₀ k
        let R := MvPolynomial.aeval ![Polynomial.X, p] P -
          MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative
        let c := R.coeff k / (MvPolynomial.eval ![0, y₀] Q * ((k : K) + 1))
        p + Polynomial.monomial (k + 1) c := by
  cases n <;> rfl

/-- Base case `rationalODETrunc P Q y₀ 0 = Polynomial.C y₀`. -/
@[simp, grind =]
theorem rationalODETrunc_zero (P Q : MvPolynomial (Fin 2) K) (y₀ : K) :
    rationalODETrunc P Q y₀ 0 = Polynomial.C y₀ := by
  rfl

/-- Recursive step for `PowerSeries.rationalODETrunc`. -/
@[grind =]
theorem rationalODETrunc_succ (P Q : MvPolynomial (Fin 2) K) (y₀ : K) (n : ℕ) :
    rationalODETrunc P Q y₀ (n + 1) =
      let p := rationalODETrunc P Q y₀ n
      let R := MvPolynomial.aeval ![Polynomial.X, p] P -
        MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative
      let c := R.coeff n / (MvPolynomial.eval ![0, y₀] Q * ((n : K) + 1))
      p + Polynomial.monomial (n + 1) c := by
  rfl

private theorem coeff_rationalODETrunc_of_lt (P Q : MvPolynomial (Fin 2) K) (y₀ : K) :
    ∀ n m : ℕ, n < m → (rationalODETrunc P Q y₀ n).coeff m = 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [rationalODETrunc_zero, Polynomial.coeff_C, ite_eq_right fun h ↦ by omega]
  | succ n ih =>
    intro m hm
    rw [rationalODETrunc_succ, Polynomial.coeff_add, Polynomial.coeff_monomial,
      Finsupp.single_apply, ih m (by omega), zero_add, ite_eq_right fun h ↦ by omega]

private theorem coeff_rationalODETrunc_of_le (P Q : MvPolynomial (Fin 2) K) (y₀ : K)
    {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (rationalODETrunc P Q y₀ k).coeff m = (rationalODETrunc P Q y₀ n).coeff m := by
  induction hnk with
  | refl => rfl
  | @step k hle ih =>
    have hnk' : n ≤ k := hle
    rw [rationalODETrunc_succ, Polynomial.coeff_add, Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_right (by omega), add_zero, ih]

/-- Formal Taylor series solution `rationalODESol P Q y₀ : K⟦X⟧` attached to the first-order
rational differential equation `Q(X, y) * y' = P(X, y)` with initial condition `y(0) = y₀`. -/
@[expose] noncomputable def rationalODESol (P Q : MvPolynomial (Fin 2) K) (y₀ : K) : K⟦X⟧ :=
  mk fun n ↦ (rationalODETrunc P Q y₀ n).coeff n

/-- Definitional unfolding of `PowerSeries.rationalODESol`. -/
theorem rationalODESol_def (P Q : MvPolynomial (Fin 2) K) (y₀ : K) :
    rationalODESol P Q y₀ = mk fun n ↦ (rationalODETrunc P Q y₀ n).coeff n := by
  rfl

/-- Coefficient evaluation of `PowerSeries.rationalODESol`. -/
@[simp, grind =]
theorem coeff_rationalODESol (P Q : MvPolynomial (Fin 2) K) (y₀ : K) (n : ℕ) :
    coeff n (rationalODESol P Q y₀) = (rationalODETrunc P Q y₀ n).coeff n := by
  rw [rationalODESol_def, coeff_mk]

/-- The constant coefficient of `rationalODESol P Q y₀` equals `y₀`. -/
@[simp, grind =]
theorem constantCoeff_rationalODESol (P Q : MvPolynomial (Fin 2) K) (y₀ : K) :
    constantCoeff (rationalODESol P Q y₀) = y₀ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rationalODESol, rationalODETrunc_zero,
    Polynomial.coeff_C_zero]

/-- Truncating `rationalODESol P Q y₀` at order `n + 1` recovers `rationalODETrunc P Q y₀ n`. -/
theorem trunc_succ_rationalODESol (P Q : MvPolynomial (Fin 2) K) (y₀ : K) (n : ℕ) :
    trunc (n + 1) (rationalODESol P Q y₀) = rationalODETrunc P Q y₀ n := by
  ext m
  rw [coeff_trunc]
  split_ifs with hm
  · rw [coeff_rationalODESol]
    exact (coeff_rationalODETrunc_of_le P Q y₀ le_rfl (Nat.lt_succ_iff.mp hm)).symm
  · exact (coeff_rationalODETrunc_of_lt P Q y₀ n m (by omega)).symm

private theorem coeff_mul_congr_le {R : Type*} [CommSemiring R] {f₁ g₁ f₂ g₂ : R⟦X⟧} {m : ℕ}
    (h₁ : ∀ k ≤ m, coeff k f₁ = coeff k g₁) (h₂ : ∀ k ≤ m, coeff k f₂ = coeff k g₂) :
    ∀ k ≤ m, coeff k (f₁ * f₂) = coeff k (g₁ * g₂) := by
  intro k hk
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [h₁ i (hik.trans hk), h₂ (k - i) ((Nat.sub_le k i).trans hk)]

private theorem coeff_aeval_fin2_congr_le {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R)
    {y z : R⟦X⟧} {m : ℕ} (hyz : ∀ k ≤ m, coeff k y = coeff k z) :
    ∀ k ≤ m, coeff k (MvPolynomial.aeval ![X, y] F) = coeff k (MvPolynomial.aeval ![X, z] F) := by
  induction F using MvPolynomial.induction_on with
  | C a => intro k _; simp
  | add f g hf hg =>
    intro k hk
    simp only [map_add, hf k hk, hg k hk]
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    refine coeff_mul_congr_le hp fun k hk ↦ ?_
    fin_cases i
    · rfl
    · exact hyz k hk

private theorem coe_aeval_fin2_poly (F : MvPolynomial (Fin 2) K) (p : K[X]) :
    ((MvPolynomial.aeval ![Polynomial.X, p] F : K[X]) : K⟦X⟧) =
      MvPolynomial.aeval ![X, (p : K⟦X⟧)] F := by
  change (Polynomial.coeToPowerSeries.algHom K) (MvPolynomial.aeval ![Polynomial.X, p] F) =
    MvPolynomial.aeval ![X, (p : K⟦X⟧)] F
  have hcomp := MvPolynomial.comp_aeval ![Polynomial.X, p]
    (Polynomial.coeToPowerSeries.algHom K)
  have hF := AlgHom.congr_fun hcomp F
  dsimp only [AlgHom.comp_apply] at hF
  rw [hF]
  congr 1
  ext i
  fin_cases i <;> simp [Polynomial.coe_X]

private theorem constantCoeff_aeval_fin2 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (F : MvPolynomial (Fin 2) R) (y : S⟦X⟧) :
    constantCoeff (MvPolynomial.aeval ![X, y] F) =
      MvPolynomial.aeval ![0, constantCoeff y] F := by
  rw [MvPolynomial.aeval_def, ← RingHom.coe_coe, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem coeff_aeval_fin2_mul_derivative_split {y : K⟦X⟧} {p : K[X]} {n : ℕ}
    (Q : MvPolynomial (Fin 2) K) (hp : ∀ k ≤ n, coeff k y = coeff k (p : K⟦X⟧))
    (hp_lt : p.coeff (n + 1) = 0) :
    coeff n (MvPolynomial.aeval ![X, y] Q * d⁄dX y) =
      MvPolynomial.eval ![0, constantCoeff y] Q * ((n : K) + 1) * coeff (n + 1) y +
        (MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative).coeff n := by
  have hq0 :
      coeff 0 (MvPolynomial.aeval ![X, y] Q) = MvPolynomial.eval ![0, constantCoeff y] Q := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_fin2]
    rfl
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  have hsum : (∑ k ∈ Finset.range n,
      coeff (k + 1) (MvPolynomial.aeval ![X, y] Q) * coeff (n - (k + 1)) (d⁄dX y)) =
      (MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative).coeff n := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul, coe_aeval_fin2_poly, ← derivative_coe,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    dsimp only [Nat.sub_zero]
    have hzero : coeff 0 (MvPolynomial.aeval ![X, (p : K⟦X⟧)] Q) *
        coeff n (d⁄dX (p : K⟦X⟧)) = 0 := by
      rw [coeff_derivative, Polynomial.coeff_coe, hp_lt, zero_mul, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hq_eq : coeff (k + 1) (MvPolynomial.aeval ![X, y] Q) =
        coeff (k + 1) (MvPolynomial.aeval ![X, (p : K⟦X⟧)] Q) :=
      coeff_aeval_fin2_congr_le Q hp (k + 1) (by omega)
    have hd_eq : coeff (n - (k + 1)) (d⁄dX y) = coeff (n - (k + 1)) (d⁄dX (p : K⟦X⟧)) := by
      rw [coeff_derivative, coeff_derivative, hp (n - (k + 1) + 1) (by omega)]
    rw [hq_eq, hd_eq]
  dsimp only [Nat.sub_zero]
  rw [hsum, add_comm, hq0, coeff_derivative]
  ring

/-- **Existence of formal Taylor solutions**: over a field `K` of characteristic zero, if
`MvPolynomial.eval ![0, y₀] Q ≠ 0`, then `rationalODESol P Q y₀` is a formal solution of
`Q(X, y) * y' = P(X, y)` with `y(0) = y₀`. -/
theorem isRationalODESolution_rationalODESol [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {y₀ : K} (hQ : MvPolynomial.eval ![0, y₀] Q ≠ 0) :
    IsRationalODESolution P Q y₀ (rationalODESol P Q y₀) := by
  rw [isRationalODESolution_iff, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨constantCoeff_rationalODESol P Q y₀, PowerSeries.ext fun n ↦ ?_⟩
  set y := rationalODESol P Q y₀
  set p := rationalODETrunc P Q y₀ n
  have hp_agree : ∀ k ≤ n, coeff k y = coeff k (p : K⟦X⟧) := fun k hk ↦ by
    dsimp only [p]
    rw [Polynomial.coeff_coe, ← trunc_succ_rationalODESol P Q y₀ n, coeff_trunc,
      ite_eq_left (Nat.lt_succ_of_le hk)]
  have hp_lt : p.coeff (n + 1) = 0 := coeff_rationalODETrunc_of_lt P Q y₀ n (n + 1) (by omega)
  have hcy : coeff (n + 1) y =
      ((MvPolynomial.aeval ![Polynomial.X, p] P -
        MvPolynomial.aeval ![Polynomial.X, p] Q * p.derivative).coeff n) /
        (MvPolynomial.eval ![0, y₀] Q * ((n : K) + 1)) := by
    rw [coeff_rationalODESol, rationalODETrunc_succ]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte, p]
    rw [hp_lt, zero_add]
  have hsplit := coeff_aeval_fin2_mul_derivative_split Q hp_agree hp_lt
  rw [constantCoeff_rationalODESol] at hsplit
  have hden_ne : MvPolynomial.eval ![0, y₀] Q * ((n : K) + 1) ≠ 0 :=
    mul_ne_zero hQ (by exact_mod_cast Nat.succ_ne_zero n)
  rw [hsplit, hcy, mul_div_cancel₀ _ hden_ne, Polynomial.coeff_sub, sub_add_cancel]
  have hP_eq : coeff n (MvPolynomial.aeval ![X, y] P) =
      (MvPolynomial.aeval ![Polynomial.X, p] P).coeff n := by
    rw [coeff_aeval_fin2_congr_le P hp_agree n le_rfl, ← coe_aeval_fin2_poly, Polynomial.coeff_coe]
  exact hP_eq.symm

/-- **Uniqueness of formal Taylor solutions**: over a field `K` of characteristic zero, if
`MvPolynomial.eval ![0, y₀] Q ≠ 0`, any formal solution `y : K⟦X⟧` of `Q(X, y) * y' = P(X, y)` with
`y(0) = y₀` coincides with `rationalODESol P Q y₀`. -/
theorem eq_rationalODESol_of_isRationalODESolution [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {y₀ : K} (hQ : MvPolynomial.eval ![0, y₀] Q ≠ 0) {y : K⟦X⟧}
    (hy : IsRationalODESolution P Q y₀ y) : y = rationalODESol P Q y₀ := by
  have hsol := isRationalODESolution_rationalODESol (P := P) (Q := Q) hQ
  rw [isRationalODESolution_iff, Algebra.algebraMap_self, RingHom.id_apply] at hy hsol
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hy.1, hsol.1]
    | succ m =>
      set p := rationalODETrunc P Q y₀ m
      have hp_lt : p.coeff (m + 1) = 0 := coeff_rationalODETrunc_of_lt P Q y₀ m (m + 1) (by omega)
      have hp_y : ∀ k ≤ m, coeff k y = coeff k (p : K⟦X⟧) := fun k hk ↦ by
        dsimp only [p]
        rw [ih k (by omega), Polynomial.coeff_coe, ← trunc_succ_rationalODESol P Q y₀ m,
          coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hk)]
      have hp_s : ∀ k ≤ m, coeff k (rationalODESol P Q y₀) = coeff k (p : K⟦X⟧) := fun k hk ↦ by
        dsimp only [p]
        rw [Polynomial.coeff_coe, ← trunc_succ_rationalODESol P Q y₀ m, coeff_trunc,
          ite_eq_left (Nat.lt_succ_of_le hk)]
      have hy_eq := congrArg (coeff m) hy.2
      have hs_eq := congrArg (coeff m) hsol.2
      rw [coeff_aeval_fin2_mul_derivative_split Q hp_y hp_lt, hy.1] at hy_eq
      rw [coeff_aeval_fin2_mul_derivative_split Q hp_s hp_lt, hsol.1] at hs_eq
      have hP_y : coeff m (MvPolynomial.aeval ![X, y] P) =
          (MvPolynomial.aeval ![Polynomial.X, p] P).coeff m := by
        rw [coeff_aeval_fin2_congr_le P hp_y m le_rfl, ← coe_aeval_fin2_poly, Polynomial.coeff_coe]
      have hP_s : coeff m (MvPolynomial.aeval ![X, rationalODESol P Q y₀] P) =
          (MvPolynomial.aeval ![Polynomial.X, p] P).coeff m := by
        rw [coeff_aeval_fin2_congr_le P hp_s m le_rfl, ← coe_aeval_fin2_poly, Polynomial.coeff_coe]
      rw [hP_y] at hy_eq
      rw [hP_s] at hs_eq
      have hmul : MvPolynomial.eval ![0, y₀] Q * ((m : K) + 1) * coeff (m + 1) y =
          MvPolynomial.eval ![0, y₀] Q * ((m : K) + 1) * coeff (m + 1) (rationalODESol P Q y₀) := by
        linear_combination hy_eq - hs_eq
      have hden_ne : MvPolynomial.eval ![0, y₀] Q * ((m : K) + 1) ≠ 0 :=
        mul_ne_zero hQ (by exact_mod_cast Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hden_ne hmul

/-- **Existence and uniqueness** of formal Taylor solutions for `Q(X, y) * y' = P(X, y)`,
`y(0) = y₀` whenever `MvPolynomial.eval ![0, y₀] Q ≠ 0` over a field `K` of characteristic zero. -/
theorem existsUnique_isRationalODESolution [CharZero K] {P Q : MvPolynomial (Fin 2) K} {y₀ : K}
    (hQ : MvPolynomial.eval ![0, y₀] Q ≠ 0) :
    ∃! y : K⟦X⟧, IsRationalODESolution P Q y₀ y :=
  ⟨rationalODESol P Q y₀, isRationalODESolution_rationalODESol hQ,
    fun _ hy ↦ eq_rationalODESol_of_isRationalODESolution hQ hy⟩

end FormalTaylorSolution

/-! ### 4. Base-Field Descent of Algebraicity over `k[X]` -/

section BaseFieldDescent

/-- **Base-field descent of algebraicity**: for any field homomorphism `φ : k →+* K` and formal
power series `y : k⟦X⟧`, `PowerSeries.map φ y` is algebraic over `K[X]` if and only if `y` is
algebraic over `k[X]`. -/
theorem isAlgebraic_map_iff {k K : Type*} [Field k] [Field K] (φ : k →+* K) (y : k⟦X⟧) :
    IsAlgebraic K[X] (map φ y) ↔ IsAlgebraic k[X] y := by
  classical
  constructor
  · rintro ⟨P, hP_ne, hP_ev⟩
    -- Step 1: Pick a Hamel-basis coordinate `ψ : K →ₗ[k] k` nonzero on a top coefficient of `P`.
    let _ : Algebra k K := φ.toAlgebra
    let i₀ : ℕ := P.natDegree
    have hPi_ne : P.coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    let j₀ : ℕ := (P.coeff i₀).natDegree
    have hPij_ne : (P.coeff i₀).coeff j₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPi_ne
    let b := Module.Basis.ofVectorSpace k K
    obtain ⟨ν, hν⟩ : ∃ ν, b.repr ((P.coeff i₀).coeff j₀) ν ≠ 0 := by
      by_contra h
      push Not at h
      exact hPij_ne (b.repr.injective ((Finsupp.ext h).trans (map_zero _).symm))
    let ψ : K →ₗ[k] k := b.coord ν
    -- Step 2: Project `P ∈ (K[X])[X]` coefficientwise via `ψ` to a nonzero `p ∈ (k[X])[X]`.
    let p_coeff : ℕ → k[X] := fun i ↦
      ∑ j ∈ (P.coeff i).support, Polynomial.monomial j (ψ ((P.coeff i).coeff j))
    have hp_coeff : ∀ i j : ℕ, (p_coeff i).coeff j = ψ ((P.coeff i).coeff j) := fun i j ↦ by
      simp only [p_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      by_cases hj : j ∈ (P.coeff i).support
      · rw [Finset.sum_eq_single j (fun _ _ hkj ↦ ite_eq_right hkj) (fun h ↦ absurd hj h),
          ite_eq_left rfl]
      · rw [Finset.sum_eq_zero fun l hl ↦ ite_eq_right fun h : l = j ↦ hj (h ▸ hl),
          Polynomial.notMem_support_iff.mp hj, map_zero]
    let p : (k[X])[X] := ∑ i ∈ P.support, Polynomial.monomial i (p_coeff i)
    have hp_i : ∀ i : ℕ, p.coeff i = p_coeff i := fun i ↦ by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hi : i ∈ P.support
      · rw [Finset.sum_eq_single i (fun _ _ hki ↦ ite_eq_right hki) (fun h ↦ absurd hi h),
          ite_eq_left rfl]
      · rw [Finset.sum_eq_zero fun l hl ↦ ite_eq_right fun h : l = i ↦ hi (h ▸ hl)]
        ext j
        rw [Polynomial.coeff_zero, hp_coeff, Polynomial.notMem_support_iff.mp hi,
          Polynomial.coeff_zero, map_zero]
    have hp_ne : p ≠ 0 := fun hp0 ↦ hν <| by
      have h0 := congrArg (fun q : (k[X])[X] ↦ (q.coeff i₀).coeff j₀) hp0
      rwa [hp_i, hp_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero] at h0
    -- Step 3: Show `p(y) = 0` coefficientwise by `k`-linearity of `ψ`.
    refine ⟨p, hp_ne, PowerSeries.ext fun n ↦ ?_⟩
    rw [map_zero]
    have hcoeff_P : coeff n (Polynomial.aeval (map φ y) P) = 0 := by
      rw [hP_ev, map_zero]
    have hψ_P : ψ (coeff n (Polynomial.aeval (map φ y) P)) = 0 := by
      rw [hcoeff_P, map_zero]
    rw [← hψ_P, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_sum,
      map_sum]
    have hp_sub : p.support ⊆ P.support := by
      intro i hi
      by_contra hiP
      have h0 : p.coeff i = 0 := by
        rw [hp_i]
        ext j
        rw [hp_coeff, Polynomial.notMem_support_iff.mp hiP, Polynomial.coeff_zero, map_zero,
          Polynomial.coeff_zero]
      exact (Polynomial.mem_support_iff.mp hi) h0
    have hcoeff_i : ∀ i : ℕ,
        ψ (coeff n (algebraMap K[X] K⟦X⟧ (P.coeff i) * (map φ y) ^ i)) =
          coeff n (algebraMap k[X] k⟦X⟧ (p.coeff i) * y ^ i) := fun i ↦ by
      rw [hp_i, algebraMap_poly_eq_coe, algebraMap_poly_eq_coe, ← map_pow, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_map, hp_coeff]
      have hterm : (P.coeff i).coeff j * φ (coeff (n - j) (y ^ i)) =
          coeff (n - j) (y ^ i) • (P.coeff i).coeff j := by
        rw [Algebra.smul_def, mul_comm]
        rfl
      rw [hterm, ψ.map_smul, smul_eq_mul, mul_comm]
    rw [← Finset.sum_subset hp_sub]
    · refine Finset.sum_congr rfl fun i _ ↦ (hcoeff_i i).symm
    · intro i _ hi
      have hpi : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      have h0 : coeff n (algebraMap k[X] k⟦X⟧ (p.coeff i) * y ^ i) = 0 := by
        rw [hpi, map_zero, zero_mul, map_zero]
      rw [hcoeff_i i, h0]
  · rintro ⟨p, hp_ne, hp_ev⟩
    let Φ : k[X] →+* K[X] := Polynomial.mapRingHom φ
    refine ⟨p.map Φ,
      (Polynomial.map_ne_zero_iff (Polynomial.map_injective φ φ.injective)).mpr hp_ne, ?_⟩
    have hmap : ∀ q : (k[X])[X],
        Polynomial.aeval (map φ y) (q.map Φ) = map φ (Polynomial.aeval y q) := fun q ↦ by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp only [Polynomial.eval₂_add, map_add, hf, hg]
      | monomial i a =>
        simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, Φ, Polynomial.coe_mapRingHom,
          map_mul, map_pow]
        congr 1
        ext m
        simp [algebraMap_poly_eq_coe, Polynomial.coeff_coe, coeff_map]
    rw [hmap p, hp_ev, map_zero]

end BaseFieldDescent

/-! ### 5. Open Dodokhtar Algebraic-ODE Conjectures -/

section Conjectures

/-- **Dodokhtar algebraic-ODE conjecture (bounded prime denominators form)**: if `P, Q ∈ ℤ[X, Y]`
satisfy `Q(0, 0) ≠ 0`, and `y ∈ ℚ⟦X⟧` solves `Q(X, y) y' = P(X, y)` with `y(0) = 0` and has
bounded prime denominators (`PowerSeries.HasBoundedPrimeDenom y`), then `y` is algebraic over
`ℚ[X]`. -/
@[expose] def DodokhtarAlgebraicODEConjecture : Prop :=
  ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
    MvPolynomial.eval 0 Q ≠ 0 →
    IsRationalODESolution P Q 0 y →
    HasBoundedPrimeDenom y →
    IsAlgebraic ℚ[X] y

/-- Definitional unfolding of `PowerSeries.DodokhtarAlgebraicODEConjecture`. -/
theorem dodokhtarAlgebraicODEConjecture_def :
    DodokhtarAlgebraicODEConjecture ↔
      ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
        MvPolynomial.eval 0 Q ≠ 0 →
        IsRationalODESolution P Q 0 y →
        HasBoundedPrimeDenom y →
        IsAlgebraic ℚ[X] y :=
  Iff.rfl

/-- Logical equivalence expanding `PowerSeries.DodokhtarAlgebraicODEConjecture`. -/
theorem dodokhtarAlgebraicODEConjecture_iff :
    DodokhtarAlgebraicODEConjecture ↔
      ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
        MvPolynomial.eval 0 Q ≠ 0 →
        IsRationalODESolution P Q 0 y →
        HasBoundedPrimeDenom y →
        IsAlgebraic ℚ[X] y :=
  Iff.rfl

/-- **Dodokhtar algebraic-ODE conjecture (geometric denominator bound form)**: if `P, Q ∈ ℤ[X, Y]`
satisfy `Q(0, 0) ≠ 0`, and `y ∈ ℚ⟦X⟧` solves `Q(X, y) y' = P(X, y)` with `y(0) = 0` and is
geometrically bounded (`PowerSeries.IsGeometricBounded y`), then `y` is algebraic over `ℚ[X]`. -/
@[expose] def DodokhtarGeometricODEConjecture : Prop :=
  ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
    MvPolynomial.eval 0 Q ≠ 0 →
    IsRationalODESolution P Q 0 y →
    IsGeometricBounded y →
    IsAlgebraic ℚ[X] y

/-- Definitional unfolding of `PowerSeries.DodokhtarGeometricODEConjecture`. -/
theorem dodokhtarGeometricODEConjecture_def :
    DodokhtarGeometricODEConjecture ↔
      ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
        MvPolynomial.eval 0 Q ≠ 0 →
        IsRationalODESolution P Q 0 y →
        IsGeometricBounded y →
        IsAlgebraic ℚ[X] y :=
  Iff.rfl

/-- Logical equivalence expanding `PowerSeries.DodokhtarGeometricODEConjecture`. -/
theorem dodokhtarGeometricODEConjecture_iff :
    DodokhtarGeometricODEConjecture ↔
      ∀ (P Q : MvPolynomial (Fin 2) ℤ) (y : ℚ⟦X⟧),
        MvPolynomial.eval 0 Q ≠ 0 →
        IsRationalODESolution P Q 0 y →
        IsGeometricBounded y →
        IsAlgebraic ℚ[X] y :=
  Iff.rfl

/-- The bounded-prime-denominators Dodokhtar ODE conjecture implies the geometric-boundedness
Dodokhtar ODE conjecture. -/
theorem DodokhtarAlgebraicODEConjecture.dodokhtarGeometricODEConjecture
    (h : DodokhtarAlgebraicODEConjecture) : DodokhtarGeometricODEConjecture :=
  fun P Q y hQ hy hgeom ↦ h P Q y hQ hy hgeom.hasBoundedPrimeDenom

end Conjectures

/-! ### 6. Concrete Algebraic and Transcendental ODE Examples -/

section Examples

/-- Shifted Catalan generating series `X * C(X) = ∑_{n ≥ 0} C_n X^(n + 1) ∈ ℚ⟦X⟧` solving the
rational ODE `(1 - 2 Y) y' = 1`, `y(0) = 0`. -/
@[expose] noncomputable def catalanODESol : ℚ⟦X⟧ :=
  X * catalanSeries.map (Nat.castRingHom ℚ)

/-- Definitional unfolding of `PowerSeries.catalanODESol`. -/
theorem catalanODESol_def :
    catalanODESol = X * catalanSeries.map (Nat.castRingHom ℚ) := by
  rfl

/-- Constant coefficient of `catalanODESol` is `0`. -/
@[simp, grind =]
theorem constantCoeff_catalanODESol : constantCoeff catalanODESol = 0 := by
  rw [catalanODESol_def, map_mul, constantCoeff_X, zero_mul]

/-- Shifted coefficients of `catalanODESol` are the Catalan numbers `(catalan n : ℚ)`. -/
@[simp, grind =]
theorem coeff_succ_catalanODESol (n : ℕ) :
    coeff (n + 1) catalanODESol = (catalan n : ℚ) := by
  rw [catalanODESol_def, coeff_succ_X_mul, coeff_map, catalanSeries_coeff, Nat.coe_castRingHom]

private theorem catalanODESol_sq_sub : catalanODESol ^ 2 - catalanODESol + X = 0 := by
  have hcat := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  have hmul := congrArg (X * ·) hcat
  rw [catalanODESol_def]
  calc (X * catalanSeries.map (Nat.castRingHom ℚ)) ^ 2 -
          X * catalanSeries.map (Nat.castRingHom ℚ) + X
      = X * (catalanSeries.map (Nat.castRingHom ℚ) ^ 2 * X + 1) -
          X * catalanSeries.map (Nat.castRingHom ℚ) := by ring
    _ = 0 := by rw [hmul, sub_self]

/-- `catalanODESol` solves `(1 - 2 Y) y' = 1` with `y(0) = 0`. -/
theorem isRationalODESolution_catalanODESol :
    IsRationalODESolution (1 : MvPolynomial (Fin 2) ℤ) (1 - 2 * MvPolynomial.X 1) 0
      catalanODESol := by
  rw [isRationalODESolution_iff, map_zero, map_one, map_sub, map_one, map_mul, map_ofNat,
    MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨constantCoeff_catalanODESol, ?_⟩
  have hder := congrArg (d⁄dX) catalanODESol_sq_sub
  rw [map_zero, map_add, map_sub, derivative_pow, derivative_X] at hder
  norm_num at hder
  linear_combination -hder

/-- `catalanODESol` is algebraic over `ℚ[X]` (annihilated by `T^2 - T + X`). -/
theorem isAlgebraic_catalanODESol : IsAlgebraic ℚ[X] catalanODESol := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C Polynomial.X, fun h0 ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : (ℚ[X])[X] ↦ p.coeff 2) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
      Polynomial.coeff_X, Polynomial.coeff_C, OfNat.ofNat_ne_zero, ite_false,
      add_zero, Polynomial.coeff_zero] at h2
    norm_num at h2
  · simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [show algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = X by
      rw [algebraMap_poly_eq_coe, Polynomial.coe_X]]
    exact catalanODESol_sq_sub

/-- `catalanODESol` is geometrically bounded (`N = 1`, integer coefficients). -/
theorem isGeometricBounded_catalanODESol : IsGeometricBounded catalanODESol :=
  IsAlgebraic.isGeometricBounded_of_constantCoeff_zero isAlgebraic_catalanODESol
    constantCoeff_catalanODESol

/-- `catalanODESol` has bounded prime denominators. -/
theorem hasBoundedPrimeDenom_catalanODESol : HasBoundedPrimeDenom catalanODESol :=
  isGeometricBounded_catalanODESol.hasBoundedPrimeDenom

/-- `catalanODESol` coincides with the formal Taylor solution `rationalODESol` of
`(1 - 2 Y) y' = 1`, `y(0) = 0`. -/
theorem catalanODESol_eq_rationalODESol :
    catalanODESol =
      rationalODESol (1 : MvPolynomial (Fin 2) ℚ) (1 - 2 * MvPolynomial.X 1) 0 := by
  refine eq_rationalODESol_of_isRationalODESolution (by simp) ?_
  have h1 := (isRationalODESolution_algebraMap_iff (R := ℤ) (K := ℚ)
    1 (1 - 2 * MvPolynomial.X 1) 0 catalanODESol).mp isRationalODESolution_catalanODESol
  simpa using h1

/-- Formal logarithm series `log(1 + X) = ∑_{n ≥ 1} (-1)^(n - 1) / n * X^n ∈ ℚ⟦X⟧` solving
`(1 + X) y' = 1`, `y(0) = 0`. -/
@[expose] noncomputable def logOneAddSeries : ℚ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / (n : ℚ)

/-- Definitional unfolding of `PowerSeries.logOneAddSeries`. -/
theorem logOneAddSeries_def :
    logOneAddSeries = mk fun n ↦ if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / (n : ℚ) := by
  rfl

/-- Constant coefficient of `logOneAddSeries` is `0`. -/
@[simp, grind =]
theorem constantCoeff_logOneAddSeries : constantCoeff logOneAddSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, logOneAddSeries_def, coeff_mk, ite_eq_left rfl]

/-- Coefficient formula for `logOneAddSeries`. -/
@[simp, grind =]
theorem coeff_logOneAddSeries (n : ℕ) :
    coeff n logOneAddSeries = if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / (n : ℚ) := by
  rw [logOneAddSeries_def, coeff_mk]

/-- `logOneAddSeries` solves `(1 + X) y' = 1` with `y(0) = 0` (whose denominator `Q = 1 + X`
satisfies `MvPolynomial.eval 0 Q = 1 ≠ 0`). -/
theorem isRationalODESolution_logOneAddSeries :
    MvPolynomial.eval 0 (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
      IsRationalODESolution (1 : MvPolynomial (Fin 2) ℤ) (1 + MvPolynomial.X 0) 0
        logOneAddSeries := by
  refine ⟨by simp, ?_⟩
  rw [isRationalODESolution_iff, map_zero, map_one, map_add, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero]
  refine ⟨constantCoeff_logOneAddSeries, PowerSeries.ext fun n ↦ ?_⟩
  have hderiv : ∀ m : ℕ, coeff m (d⁄dX logOneAddSeries) = (-1 : ℚ) ^ m := fun m ↦ by
    rw [coeff_derivative, coeff_logOneAddSeries, ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    exact div_mul_cancel₀ _ hm1
  rw [add_mul, one_mul, map_add, coeff_one]
  cases n with
  | zero => simp [hderiv]
  | succ n =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, coeff_succ_X_mul, hderiv]
    rw [pow_succ']
    ring

/-- `logOneAddSeries` does not have bounded prime denominators (every prime `p` divides the
denominator of `coeff p logOneAddSeries`). -/
theorem not_hasBoundedPrimeDenom_logOneAddSeries : ¬ HasBoundedPrimeDenom logOneAddSeries := by
  rintro ⟨N, hN, hz⟩
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨z, k, hzk⟩ := hz p
  rw [coeff_logOneAddSeries, ite_eq_right hp_prime.ne_zero] at hzk
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hq : ((N ^ k : ℕ) : ℚ) * (-1 : ℚ) ^ (p - 1) = ((z * (p : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (N : ℚ) ^ k * (-1 : ℚ) ^ (p - 1)
        = ((N : ℚ) ^ k * ((-1 : ℚ) ^ (p - 1) / (p : ℚ))) * (p : ℚ) := by field_simp [hp_ne]
      _ = (z : ℚ) * (p : ℚ) := by rw [hzk]
  have hint : ((N ^ k : ℕ) : ℤ) * (-1 : ℤ) ^ (p - 1) = z * (p : ℤ) := by exact_mod_cast hq
  have hp_dvd_pow : p ∣ N ^ k := by
    refine Int.ofNat_dvd.mp ⟨z * (-1 : ℤ) ^ (p - 1), ?_⟩
    calc ((N ^ k : ℕ) : ℤ)
        = ((N ^ k : ℕ) : ℤ) * ((-1 : ℤ) ^ (p - 1) * (-1 : ℤ) ^ (p - 1)) := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), mul_one]
      _ = (z * (p : ℤ)) * (-1 : ℤ) ^ (p - 1) := by rw [← mul_assoc, hint]
      _ = (p : ℤ) * (z * (-1 : ℤ) ^ (p - 1)) := by ring
  have hp_le : p ≤ N := Nat.le_of_dvd (by omega) (hp_prime.dvd_of_dvd_pow hp_dvd_pow)
  omega

/-- `logOneAddSeries` is not geometrically bounded. -/
theorem not_isGeometricBounded_logOneAddSeries : ¬ IsGeometricBounded logOneAddSeries :=
  fun h ↦ not_hasBoundedPrimeDenom_logOneAddSeries h.hasBoundedPrimeDenom

/-- Transcendence of `logOneAddSeries` over `ℚ[X]` (by Eisenstein's theorem). -/
theorem not_isAlgebraic_logOneAddSeries : ¬ IsAlgebraic ℚ[X] logOneAddSeries :=
  fun h ↦ not_hasBoundedPrimeDenom_logOneAddSeries
    (IsAlgebraic.isEisensteinBounded h).hasBoundedPrimeDenom

end Examples

end PowerSeries
