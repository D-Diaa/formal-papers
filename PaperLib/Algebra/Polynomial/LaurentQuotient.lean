/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Laurent Quotient Dimensions, Span Formulas, and Skew Presentation Cokernels

General algebraic infrastructure for univariate Laurent polynomial rings `R[T;T⁻¹]` and `K[T;T⁻¹]`,
extending `PaperLib.LaurentPolynomial.maxExp`, `PaperLib.LaurentPolynomial.minExp`, and
`PaperLib.LaurentPolynomial.expSpan`:

1. **Extremal-support dominance and span formulas**: strictly-dominant sum laws for `maxExp`,
   `minExp`, and `expSpan`; shift-binomial products `(T a + T b) * h`; two- and three-factor
   dominant span formulas; and span `2 * k + 2 * ℓ + 2` for `symmetricTriFactorPoly k ℓ`.
2. **Polynomial normalization and quotient dimensions**: `normalizeToPoly f : R[X]` shifts `f` by
   `T (-minExp f)` to degree `expSpan f`; when `f.coeff (minExp f)` is a unit,
   `(R[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₐ[R] (R[X] ⧸ Ideal.span {normalizeToPoly f})`. Over a field `K`,
   every nonzero `f` gives `(K[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₗ[K] (Fin (expSpan f) → K)`, hence
   `FiniteDimensional` and `Module.finrank = expSpan f` (while the zero quotient is infinite).
3. **Off-diagonal `2 × 2` presentation cokernels and annihilators**: over a commutative ring `A`,
   the cokernel of `Matrix.offDiagMatrix a b` splits as
   `(A ⧸ Ideal.span {a}) × (A ⧸ Ideal.span {b})` with annihilator
   `Ideal.span {a} ⊓ Ideal.span {b}`. Over `ℤ[T;T⁻¹]`, `skewDiffMatrix k` has `invert`-invariant
   annihilator `Ideal.span {k * (T 1 - 1)}`, classifying cokernels by `k : ℕ`.
-/

public section

namespace LaurentPolynomial

open PaperLib.LaurentPolynomial

/-! ### Extremal-Support Dominance and Laurent Span Formulas -/

section DominantSpan

variable {R : Type*} [CommSemiring R]

private lemma coeff_add_apply (a b : R[T;T⁻¹]) (m : ℤ) : (a + b).coeff m = a.coeff m + b.coeff m :=
  rfl

private lemma invert_ne_zero {P : R[T;T⁻¹]} (hP : P ≠ 0) : invert P ≠ 0 :=
  fun h ↦ hP (invert.injective (by simpa using h))

/-- The trailing coefficient `P.coeff (minExp P)` of a nonzero Laurent polynomial `P` is nonzero. -/
theorem coeff_minExp_ne_zero {P : R[T;T⁻¹]} (hP : P ≠ 0) : P.coeff (minExp P) ≠ 0 :=
  ((minExp_eq_iff hP (minExp P)).mp rfl).1

/-- Every coefficient strictly below `minExp P` vanishes. -/
theorem coeff_eq_zero_of_lt_minExp (P : R[T;T⁻¹]) {m : ℤ} (hm : m < minExp P) : P.coeff m = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · exact ((minExp_eq_iff hP (minExp P)).mp rfl).2 m hm

/-- If `b ≠ 0` and either `a = 0` or `maxExp a < maxExp b`, then `a + b ≠ 0`. -/
theorem add_ne_zero_of_maxExp_lt {a b : R[T;T⁻¹]} (hb : b ≠ 0)
    (h : a = 0 ∨ maxExp a < maxExp b) : a + b ≠ 0 := by
  rcases h with rfl | hlt
  · simpa using hb
  · intro h0
    have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff (maxExp b)) h0
    rw [coeff_add_apply, coeff_eq_zero_of_maxExp_lt a hlt, zero_add] at hc
    exact coeff_maxExp_ne_zero hb (by simpa using hc)

/-- Strictly-dominant sum rule for `maxExp`: `maxExp (a + b) = maxExp b`. -/
theorem maxExp_add_eq_right {a b : R[T;T⁻¹]} (hb : b ≠ 0)
    (h : a = 0 ∨ maxExp a < maxExp b) : maxExp (a + b) = maxExp b := by
  rcases h with rfl | hlt
  · simp
  · refine (maxExp_eq_iff (add_ne_zero_of_maxExp_lt hb (.inr hlt)) (maxExp b)).mpr ⟨?_, ?_⟩
    · rw [coeff_add_apply, coeff_eq_zero_of_maxExp_lt a hlt, zero_add]
      exact coeff_maxExp_ne_zero hb
    · intro m hm
      rw [coeff_add_apply, coeff_eq_zero_of_maxExp_lt a (lt_trans hlt hm),
        coeff_eq_zero_of_maxExp_lt b hm, add_zero]

/-- If `b ≠ 0` and either `a = 0` or `minExp b < minExp a`, then `a + b ≠ 0`. -/
theorem add_ne_zero_of_lt_minExp {a b : R[T;T⁻¹]} (hb : b ≠ 0)
    (h : a = 0 ∨ minExp b < minExp a) : a + b ≠ 0 := fun h0 ↦
  add_ne_zero_of_maxExp_lt (a := invert a) (b := invert b) (invert_ne_zero hb)
    (h.imp (fun ha ↦ by simp [ha]) fun hlt ↦ by rw [maxExp_invert, maxExp_invert]; omega)
    (by rw [← map_add, h0, map_zero])

/-- Strictly-dominant sum rule for `minExp`: `minExp (a + b) = minExp b`. -/
theorem minExp_add_eq_right {a b : R[T;T⁻¹]} (hb : b ≠ 0)
    (h : a = 0 ∨ minExp b < minExp a) : minExp (a + b) = minExp b := by
  rw [minExp_def, minExp_def, map_add, maxExp_add_eq_right (invert_ne_zero hb)]
  exact h.imp (fun ha ↦ by simp [ha]) fun hlt ↦ by rw [maxExp_invert, maxExp_invert]; omega

/-- Strictly-dominant sum rule for `expSpan`: `expSpan (a + b) = expSpan b`. -/
theorem expSpan_add_eq_right {a b : R[T;T⁻¹]} (hb : b ≠ 0)
    (h : a = 0 ∨ (minExp b < minExp a ∧ maxExp a < maxExp b)) : expSpan (a + b) = expSpan b := by
  rcases h with rfl | ⟨hmin, hmax⟩
  · simp
  · rw [expSpan_def, expSpan_def, maxExp_add_eq_right hb (.inr hmax),
      minExp_add_eq_right hb (.inr hmin)]

/-- Upper bound on `maxExp` of a nonzero sum `a + b`. -/
theorem maxExp_add_le {a b : R[T;T⁻¹]} (hab : a + b ≠ 0) :
    maxExp (a + b) ≤ max (maxExp a) (maxExp b) :=
  not_lt.mp fun hlt ↦ coeff_maxExp_ne_zero hab <| by
    rw [coeff_add_apply, coeff_eq_zero_of_maxExp_lt a (lt_of_le_of_lt (le_max_left _ _) hlt),
      coeff_eq_zero_of_maxExp_lt b (lt_of_le_of_lt (le_max_right _ _) hlt), add_zero]

/-- Lower bound on `minExp` of a nonzero sum `a + b`. -/
theorem min_minExp_le_minExp_add {a b : R[T;T⁻¹]} (hab : a + b ≠ 0) :
    min (minExp a) (minExp b) ≤ minExp (a + b) := by
  have hle := maxExp_add_le (a := invert a) (b := invert b)
    (by rw [← map_add]; exact invert_ne_zero hab)
  rw [← map_add, maxExp_invert, maxExp_invert, maxExp_invert] at hle; omega

private lemma T_mul_ne_zero (s : ℤ) {h : R[T;T⁻¹]} (hh : h ≠ 0) : T s * h ≠ 0 := fun h0 ↦
  hh <| by
    have h1 := congrArg (T (-s) * ·) h0
    rwa [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, mul_zero] at h1

private lemma maxExp_T_mul (s : ℤ) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    maxExp (T s * h) = maxExp h + s := by rw [T_mul, maxExp_mul_T hh s]

/-- Multiplying any nonzero `h : R[T;T⁻¹]` by `T a + T b` (`a < b`) is nonzero. -/
theorem T_add_T_mul_ne_zero {a b : ℤ} (hab : a < b) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    (T a + T b) * h ≠ 0 := by
  rw [add_mul]
  exact add_ne_zero_of_maxExp_lt (T_mul_ne_zero b hh)
    (.inr (by rw [maxExp_T_mul a hh, maxExp_T_mul b hh]; omega))

/-- Multiplying a nonzero `h` by `T a + T b` (`a < b`) shifts `maxExp` by `b`. -/
theorem maxExp_T_add_T_mul {a b : ℤ} (hab : a < b) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    maxExp ((T a + T b) * h) = maxExp h + b := by
  rw [add_mul, maxExp_add_eq_right (T_mul_ne_zero b hh)
    (.inr (by rw [maxExp_T_mul a hh, maxExp_T_mul b hh]; omega)), maxExp_T_mul b hh]

/-- Multiplying a nonzero `h` by `T a + T b` (`a < b`) shifts `minExp` by `a`. -/
theorem minExp_T_add_T_mul {a b : ℤ} (hab : a < b) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    minExp ((T a + T b) * h) = minExp h + a := by
  rw [minExp_def, map_mul, map_add, invert_T, invert_T, add_comm,
    maxExp_T_add_T_mul (by omega : -b < -a) (invert_ne_zero hh), maxExp_invert]; omega

/-- Multiplying a nonzero `h` by `T a + T b` (`a < b`) adds `(b - a).toNat` to `expSpan h`. -/
theorem expSpan_T_add_T_mul {a b : ℤ} (hab : a < b) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    expSpan ((T a + T b) * h) = (b - a).toNat + expSpan h := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_expSpan, coe_expSpan, maxExp_T_add_T_mul hab hh, minExp_T_add_T_mul hab hh,
    Int.toNat_of_nonneg (by omega)]; omega

/-- The symmetric tri-factor Laurent polynomial
`1 + (T 1 + T (-1)) * (T k + T (-k)) * (T ℓ + T (-ℓ))` over a commutative semiring `R`. -/
noncomputable def symmetricTriFactorPoly (k ℓ : ℕ) : R[T;T⁻¹] :=
  1 + (T 1 + T (-1)) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ)))

/-- Unfolded definition of `LaurentPolynomial.symmetricTriFactorPoly`. -/
theorem symmetricTriFactorPoly_def (k ℓ : ℕ) :
    symmetricTriFactorPoly (R := R) k ℓ =
      1 + (T 1 + T (-1)) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) := by rfl

/-- `symmetricTriFactorPoly k ℓ` is invariant under reciprocal inversion `T ↦ T⁻¹`. -/
@[simp, grind =] theorem invert_symmetricTriFactorPoly (k ℓ : ℕ) :
    invert (symmetricTriFactorPoly (R := R) k ℓ) = symmetricTriFactorPoly k ℓ := by
  rw [symmetricTriFactorPoly_def]; simp only [map_add, map_one, map_mul, invert_T, neg_neg]
  rw [add_comm (T (-1) : R[T;T⁻¹]) (T 1), add_comm (T (-(k : ℤ)) : R[T;T⁻¹]) (T (k : ℤ)),
    add_comm (T (-(ℓ : ℤ)) : R[T;T⁻¹]) (T (ℓ : ℤ))]

private lemma symBin_ne {k : ℕ} (hk : 1 ≤ k) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    (T (k : ℤ) + T (-(k : ℤ))) * h ≠ 0 := by
  rw [add_comm]; exact T_add_T_mul_ne_zero (by omega : -(k : ℤ) < k) hh

private lemma symBin_max {k : ℕ} (hk : 1 ≤ k) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    maxExp ((T (k : ℤ) + T (-(k : ℤ))) * h) = maxExp h + k := by
  rw [add_comm]; exact maxExp_T_add_T_mul (by omega : -(k : ℤ) < k) hh

private lemma symBin_min {k : ℕ} (hk : 1 ≤ k) {h : R[T;T⁻¹]} (hh : h ≠ 0) :
    minExp ((T (k : ℤ) + T (-(k : ℤ))) * h) = minExp h - k := by
  rw [add_comm, minExp_T_add_T_mul (by omega : -(k : ℤ) < k) hh, sub_eq_add_neg]

private lemma triFactor_mul_data {a b : ℤ} (hab : a < b) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {v : R[T;T⁻¹]} (hv : v ≠ 0) :
    let P := (T b + T a) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v
    P ≠ 0 ∧ maxExp P = maxExp v + k + ℓ + b ∧ minExp P = minExp v - k - ℓ + a := by
  have h1 := symBin_ne hℓ hv; have h2 := symBin_ne hk h1
  have hrw : (T b + T a) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v =
      (T a + T b) * ((T (k : ℤ) + T (-(k : ℤ))) * ((T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v)) := by
    rw [add_comm (T a) (T b), mul_assoc, mul_assoc]
  refine ⟨by rw [hrw]; exact T_add_T_mul_ne_zero hab h2, ?_, ?_⟩
  · rw [hrw, maxExp_T_add_T_mul hab h2, symBin_max hk h1, symBin_max hℓ hv]; omega
  · rw [hrw, minExp_T_add_T_mul hab h2, symBin_min hk h1, symBin_min hℓ hv]; omega

/-- Nonvanishing of `g + (T k + T (-k)) * h` under strict support dominance. -/
theorem add_symmetricBinomial_mul_ne_zero {k : ℕ} (hk : 1 ≤ k) {g h : R[T;T⁻¹]} (hh : h ≠ 0)
    (hdom : g = 0 ∨ (minExp h - k < minExp g ∧ maxExp g < maxExp h + k)) :
    g + (T (k : ℤ) + T (-(k : ℤ))) * h ≠ 0 :=
  add_ne_zero_of_maxExp_lt (symBin_ne hk hh) <|
    hdom.imp_right fun ⟨_, hmax⟩ ↦ by rwa [symBin_max hk hh]

/-- Span formula for `g + (T k + T (-k)) * h` under strict support dominance. -/
theorem expSpan_add_symmetricBinomial_mul {k : ℕ} (hk : 1 ≤ k) {g h : R[T;T⁻¹]} (hh : h ≠ 0)
    (hdom : g = 0 ∨ (minExp h - k < minExp g ∧ maxExp g < maxExp h + k)) :
    expSpan (g + (T (k : ℤ) + T (-(k : ℤ))) * h) = 2 * k + expSpan h := by
  rw [expSpan_add_eq_right (symBin_ne hk hh)
    (hdom.imp_right fun ⟨hmin, hmax⟩ ↦ ⟨by rwa [symBin_min hk hh], by rwa [symBin_max hk hh]⟩)]
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_expSpan, coe_expSpan, symBin_max hk hh, symBin_min hk hh]; omega

/-- Nonvanishing of `g + (T b + T a) * (T k + T (-k)) * (T ℓ + T (-ℓ)) * v` under dominance. -/
theorem add_triFactor_mul_ne_zero {a b : ℤ} (hab : a < b) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {g v : R[T;T⁻¹]} (hv : v ≠ 0)
    (hdom : g = 0 ∨ (minExp v - k - ℓ + a < minExp g ∧ maxExp g < maxExp v + k + ℓ + b)) :
    g + (T b + T a) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v ≠ 0 := by
  obtain ⟨hP, hPmax, _⟩ := triFactor_mul_data hab hk hℓ hv
  exact add_ne_zero_of_maxExp_lt hP (hdom.imp_right fun ⟨_, hmax⟩ ↦ by rwa [hPmax])

/-- General tri-factor dominant span formula (specializing to `1 + T (-1)` at `a = -1, b = 0` and
`T 1 + T (-1)` at `a = -1, b = 1`). -/
theorem expSpan_add_triFactor_mul {a b : ℤ} (hab : a < b) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {g v : R[T;T⁻¹]} (hv : v ≠ 0)
    (hdom : g = 0 ∨ (minExp v - k - ℓ + a < minExp g ∧ maxExp g < maxExp v + k + ℓ + b)) :
    expSpan (g + (T b + T a) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v) =
      2 * k + 2 * ℓ + (b - a).toNat + expSpan v := by
  obtain ⟨hP, hPmax, hPmin⟩ := triFactor_mul_data hab hk hℓ hv
  rw [expSpan_add_eq_right hP
    (hdom.imp_right fun ⟨hmin, hmax⟩ ↦ ⟨by rwa [hPmin], by rwa [hPmax]⟩)]
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_expSpan, coe_expSpan, hPmax, hPmin, Int.toNat_of_nonneg (by omega)]; omega

private lemma add_symBin_dom {k ℓ : ℕ} (hk : 1 ≤ k) {b h v : R[T;T⁻¹]}
    (hb : b = 0 ∨ (minExp v - k - ℓ - 1 < minExp b ∧ maxExp b < maxExp v + k + ℓ))
    (hh : h = 0 ∨ (minExp v - ℓ - 1 < minExp h ∧ maxExp h < maxExp v + ℓ)) :
    b + (T (k : ℤ) + T (-(k : ℤ))) * h = 0 ∨
      (minExp v - k - ℓ + (-1) < minExp (b + (T (k : ℤ) + T (-(k : ℤ))) * h) ∧
        maxExp (b + (T (k : ℤ) + T (-(k : ℤ))) * h) < maxExp v + k + ℓ + 0) := by
  by_cases hg : b + (T (k : ℤ) + T (-(k : ℤ))) * h = 0
  · exact .inl hg
  · refine .inr ?_
    rcases eq_or_ne h 0 with rfl | hh0
    · simp only [mul_zero, add_zero] at hg ⊢; obtain ⟨h1, h2⟩ := hb.resolve_left hg; omega
    · obtain ⟨hhmin, hhmax⟩ := hh.resolve_left hh0
      have hkh_min : minExp v - k - ℓ - 1 < minExp ((T (k : ℤ) + T (-(k : ℤ))) * h) := by
        rw [symBin_min hk hh0]; omega
      have hkh_max : maxExp ((T (k : ℤ) + T (-(k : ℤ))) * h) < maxExp v + k + ℓ := by
        rw [symBin_max hk hh0]; omega
      rcases eq_or_ne b 0 with rfl | hb0
      · simp only [zero_add]; omega
      · obtain ⟨hbmin, hbmax⟩ := hb.resolve_left hb0
        have hmin := lt_of_lt_of_le (lt_min hbmin hkh_min) (min_minExp_le_minExp_add hg)
        have hmax := lt_of_le_of_lt (maxExp_add_le hg) (max_lt hbmax hkh_max); omega

/-- Nonvanishing of `b + (T k + T (-k)) * h + (1 + T (-1)) * (T k + T (-k)) * (T ℓ + T (-ℓ)) * v`.
-/
theorem add_symmetricBinomial_add_shiftedTriFactor_mul_ne_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {b h v : R[T;T⁻¹]} (hv : v ≠ 0)
    (hb : b = 0 ∨ (minExp v - k - ℓ - 1 < minExp b ∧ maxExp b < maxExp v + k + ℓ))
    (hh : h = 0 ∨ (minExp v - ℓ - 1 < minExp h ∧ maxExp h < maxExp v + ℓ)) :
    b + (T (k : ℤ) + T (-(k : ℤ))) * h +
      (1 + T (-1)) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v ≠ 0 := by
  simpa [T_zero] using add_triFactor_mul_ne_zero (by omega : (-1 : ℤ) < 0) hk hℓ hv
    (add_symBin_dom hk hb hh)

/-- Exact span of `b + (T k + T (-k)) * h + (1 + T (-1)) * (T k + T (-k)) * (T ℓ + T (-ℓ)) * v`. -/
theorem expSpan_add_symmetricBinomial_add_shiftedTriFactor_mul {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {b h v : R[T;T⁻¹]} (hv : v ≠ 0)
    (hb : b = 0 ∨ (minExp v - k - ℓ - 1 < minExp b ∧ maxExp b < maxExp v + k + ℓ))
    (hh : h = 0 ∨ (minExp v - ℓ - 1 < minExp h ∧ maxExp h < maxExp v + ℓ)) :
    expSpan (b + (T (k : ℤ) + T (-(k : ℤ))) * h +
      (1 + T (-1)) * (T (k : ℤ) + T (-(k : ℤ))) * (T (ℓ : ℤ) + T (-(ℓ : ℤ))) * v) =
      2 * k + 2 * ℓ + 1 + expSpan v := by
  simpa [T_zero] using expSpan_add_triFactor_mul (by omega : (-1 : ℤ) < 0) hk hℓ hv
    (add_symBin_dom hk hb hh)

section Nontrivial
variable [Nontrivial R]

/-- Over a nontrivial commutative semiring, `symmetricTriFactorPoly k ℓ ≠ 0` for `1 ≤ k`, `1 ≤ ℓ`.
-/
theorem symmetricTriFactorPoly_ne_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    symmetricTriFactorPoly (R := R) k ℓ ≠ 0 := by
  simpa [symmetricTriFactorPoly_def] using add_triFactor_mul_ne_zero (R := R) (g := 1) (v := 1)
    (by omega : (-1 : ℤ) < 1) hk hℓ one_ne_zero (.inr ⟨by simp; omega, by simp; omega⟩)

/-- Over a nontrivial commutative semiring, `maxExp (symmetricTriFactorPoly k ℓ) = k + ℓ + 1`. -/
theorem maxExp_symmetricTriFactorPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    maxExp (symmetricTriFactorPoly (R := R) k ℓ) = (k : ℤ) + ℓ + 1 := by
  obtain ⟨hP, hPmax, _⟩ := triFactor_mul_data (R := R) (v := 1) (by omega : (-1 : ℤ) < 1) hk hℓ
    one_ne_zero
  simp only [mul_one, maxExp_one, zero_add] at hP hPmax
  rw [symmetricTriFactorPoly_def,
    maxExp_add_eq_right hP (.inr (by rw [maxExp_one, hPmax]; omega)), hPmax]

/-- Over a nontrivial commutative semiring, `minExp (symmetricTriFactorPoly k ℓ) = -(k + ℓ + 1)`. -/
theorem minExp_symmetricTriFactorPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    minExp (symmetricTriFactorPoly (R := R) k ℓ) = -((k : ℤ) + ℓ + 1) := by
  rw [minExp_def, invert_symmetricTriFactorPoly, maxExp_symmetricTriFactorPoly hk hℓ]

/-- Over a nontrivial commutative semiring, `expSpan (symmetricTriFactorPoly k ℓ) = 2k + 2ℓ + 2`. -/
theorem expSpan_symmetricTriFactorPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    expSpan (symmetricTriFactorPoly (R := R) k ℓ) = 2 * k + 2 * ℓ + 2 := by
  simpa [symmetricTriFactorPoly_def] using expSpan_add_triFactor_mul (R := R) (g := 1) (v := 1)
    (by omega : (-1 : ℤ) < 1) hk hℓ one_ne_zero (.inr ⟨by simp; omega, by simp; omega⟩)

end Nontrivial
end DominantSpan

/-! ### Polynomial Normalization and Principal Laurent Quotient Dimensions -/

section NormalizeToPoly
variable {R : Type*} [CommSemiring R]

/-- Shift `f : R[T;T⁻¹]` by `T (-minExp f)` and view the nonnegatively-supported result in `R[X]`.
-/
noncomputable def normalizeToPoly (f : R[T;T⁻¹]) : Polynomial R :=
  id (.ofCoeff
    (Finsupp.comapDomain (Nat.cast : ℕ → ℤ) (f * T (-minExp f)).coeff Nat.cast_injective.injOn))

/-- Unfolded definition of `LaurentPolynomial.normalizeToPoly`. -/
theorem normalizeToPoly_def (f : R[T;T⁻¹]) :
    normalizeToPoly f = id (.ofCoeff
      (Finsupp.comapDomain (Nat.cast : ℕ → ℤ) (f * T (-minExp f)).coeff
        Nat.cast_injective.injOn)) := by rfl

@[simp, grind =] theorem normalizeToPoly_zero : normalizeToPoly (0 : R[T;T⁻¹]) = 0 := by
  ext n; simp [normalizeToPoly_def]

@[simp, grind =] theorem coeff_normalizeToPoly (f : R[T;T⁻¹]) (n : ℕ) :
    (normalizeToPoly f).coeff n = f.coeff ((n : ℤ) + minExp f) := by
  rw [normalizeToPoly_def, id_eq, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.comapDomain_apply, ← T_mul, coeff_T_mul, sub_neg_eq_add]

/-- Re-embedding `normalizeToPoly f` into `R[T;T⁻¹]` recovers `f * T (-minExp f)`. -/
@[simp, grind =] theorem toLaurent_normalizeToPoly (f : R[T;T⁻¹]) :
    (normalizeToPoly f).toLaurent = f * T (-minExp f) := by
  ext m; rw [← T_mul, coeff_T_mul, sub_neg_eq_add, coeff_toLaurent]
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    change (Finsupp.mapDomain (Nat.cast : ℕ → ℤ) (normalizeToPoly f).coeff) (m : ℤ) = _
    rw [Finsupp.mapDomain_apply_of_injective Nat.cast_injective]; exact coeff_normalizeToPoly f m
  · push Not at hm; rw [coeff_eq_zero_of_lt_minExp f (by omega : m + minExp f < minExp f)]
    change (Finsupp.mapDomain (Nat.cast : ℕ → ℤ) (normalizeToPoly f).coeff) m = 0
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨n, hn⟩; exact absurd hn (by omega)

/-- For nonzero `f`, the constant coefficient of `normalizeToPoly f` is nonzero. -/
theorem coeff_zero_normalizeToPoly_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    (normalizeToPoly f).coeff 0 ≠ 0 := by simpa using coeff_minExp_ne_zero hf

/-- For nonzero `f`, `normalizeToPoly f` is nonzero. -/
theorem normalizeToPoly_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) : normalizeToPoly f ≠ 0 := fun h0 ↦
  coeff_zero_normalizeToPoly_ne_zero hf (by simp [h0])

/-- The polynomial degree of `normalizeToPoly f` equals `expSpan f`. -/
@[simp, grind =] theorem natDegree_normalizeToPoly (f : R[T;T⁻¹]) :
    (normalizeToPoly f).natDegree = expSpan f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
    · rw [coeff_normalizeToPoly]; have hspan := coe_expSpan f
      exact coeff_eq_zero_of_maxExp_lt f (by omega)
    · rw [coeff_normalizeToPoly, coe_expSpan, sub_add_cancel]; exact coeff_maxExp_ne_zero hf

end NormalizeToPoly

section QuotientAlgEquiv
variable {R : Type*} [CommRing R]

/-- The principal ideal generated by `(normalizeToPoly f).toLaurent` equals `Ideal.span {f}`. -/
theorem span_toLaurent_normalizeToPoly (f : R[T;T⁻¹]) :
    Ideal.span {(normalizeToPoly f).toLaurent} = Ideal.span {f} := by
  rw [toLaurent_normalizeToPoly, mul_comm]
  exact Ideal.span_singleton_mul_left_unit (isUnit_T (-minExp f)) f

private lemma isUnit_mk_X_of_isUnit_coeff_zero {p : Polynomial R} (hp : IsUnit (p.coeff 0)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X) := by
  obtain ⟨u, hu⟩ := hp
  refine isUnit_iff_exists_inv.mpr
    ⟨Ideal.Quotient.mk (Ideal.span {p}) (-(Polynomial.C (↑u⁻¹ : R) * p.divX)), ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {p})), Ideal.Quotient.eq]
  have hdiv : Polynomial.X * p.divX + Polynomial.C (u : R) = p := by
    rw [hu]; exact Polynomial.X_mul_divX_add p
  have hmul : Polynomial.C (↑u⁻¹ : R) * Polynomial.C (u : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hEq :
      Polynomial.X * -(Polynomial.C (↑u⁻¹ : R) * p.divX) - 1 = -(Polynomial.C (↑u⁻¹ : R)) * p := by
    linear_combination -(Polynomial.C (↑u⁻¹ : R)) * hdiv + hmul
  rw [hEq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton p))

private noncomputable def evalQuotientAlgHom {p : Polynomial R} (hp : IsUnit (p.coeff 0)) :
    R[T;T⁻¹] →ₐ[R] (Polynomial R ⧸ Ideal.span {p}) :=
  { eval₂ (algebraMap R (Polynomial R ⧸ Ideal.span {p}))
      (isUnit_mk_X_of_isUnit_coeff_zero hp).unit with
    commutes' := fun r ↦ by
      change eval₂ (algebraMap R _) _ (algebraMap R R[T;T⁻¹] r) = _
      rw [← C_eq_algebraMap, eval₂_C] }

private lemma evalQuotientAlgHom_toLaurent {p : Polynomial R} (hp : IsUnit (p.coeff 0))
    (g : Polynomial R) :
    evalQuotientAlgHom hp g.toLaurent = Ideal.Quotient.mk (Ideal.span {p}) g := by
  change eval₂ (algebraMap R (Polynomial R ⧸ Ideal.span {p}))
      (isUnit_mk_X_of_isUnit_coeff_zero hp).unit g.toLaurent = _
  rw [eval₂_toLaurent]
  have hX : ((isUnit_mk_X_of_isUnit_coeff_zero hp).unit : Polynomial R ⧸ Ideal.span {p}) =
      Ideal.Quotient.mk (Ideal.span {p}) Polynomial.X := rfl
  rw [hX]
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => simp [Polynomial.eval₂_add, map_add, h₁, h₂]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl

/-- If `p : R[X]` has unit constant coefficient, then `Polynomial.toLaurent` induces an `R`-algebra
isomorphism `(R[X] ⧸ Ideal.span {p}) ≃ₐ[R] (R[T;T⁻¹] ⧸ Ideal.span {p.toLaurent})`. -/
noncomputable def polynomialQuotientEquivLaurentQuotient {p : Polynomial R}
    (hp : IsUnit (p.coeff 0)) :
    (Polynomial R ⧸ Ideal.span {p}) ≃ₐ[R] (R[T;T⁻¹] ⧸ Ideal.span {p.toLaurent}) := by
  let I : Ideal (Polynomial R) := Ideal.span {p}; let J : Ideal R[T;T⁻¹] := Ideal.span {p.toLaurent}
  let fwd : (Polynomial R ⧸ I) →ₐ[R] (R[T;T⁻¹] ⧸ J) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R J).comp Polynomial.toLaurentAlg) fun g hg ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg; simp [J]
  let inv : (R[T;T⁻¹] ⧸ J) →ₐ[R] (Polynomial R ⧸ I) :=
    Ideal.Quotient.liftₐ J (evalQuotientAlgHom hp) fun q hq ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul, evalQuotientAlgHom_toLaurent hp p,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p)), zero_mul]
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply AlgHom.ext; intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwd (inv (Ideal.Quotient.mk J q)) = Ideal.Quotient.mk J q
    induction q using LaurentPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | C_mul_T n r =>
      have hT1 : fwd (inv (Ideal.Quotient.mk J (T 1))) = Ideal.Quotient.mk J (T 1) := by
        rw [show (T 1 : R[T;T⁻¹]) = Polynomial.X.toLaurent by simp]
        change fwd (evalQuotientAlgHom hp Polynomial.X.toLaurent) = _
        rw [evalQuotientAlgHom_toLaurent hp Polynomial.X]; rfl
      have hinv_T1 : fwd (inv (Ideal.Quotient.mk J (T (-1)))) = Ideal.Quotient.mk J (T (-1)) := by
        have h1 : Ideal.Quotient.mk J (T 1) * fwd (inv (Ideal.Quotient.mk J (T (-1)))) = 1 := by
          rw [← hT1, ← map_mul, ← map_mul, ← map_mul, ← T_add, add_neg_cancel, T_zero,
            map_one, map_one, map_one]
        have h2 : Ideal.Quotient.mk J (T (-1)) * Ideal.Quotient.mk J (T 1) = 1 := by
          rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
        rw [← one_mul (fwd _), ← h2, mul_assoc, h1, mul_one]
      have hT : fwd (inv (Ideal.Quotient.mk J (T n))) = Ideal.Quotient.mk J (T n) := by
        induction n using Int.induction_on with
        | zero => rw [T_zero, map_one, map_one, map_one]
        | succ k hk => rw [T_add, map_mul, map_mul, map_mul, hk, hT1]
        | pred k hk => rw [sub_eq_add_neg, T_add, map_mul, map_mul, map_mul, hk, hinv_T1]
      have hC : fwd (inv (Ideal.Quotient.mk J (C r))) = Ideal.Quotient.mk J (C r) := by
        rw [C_eq_algebraMap]
        change fwd (inv (algebraMap R (R[T;T⁻¹] ⧸ J) r)) = algebraMap R (R[T;T⁻¹] ⧸ J) r
        rw [inv.commutes r, fwd.commutes r]
      rw [map_mul, map_mul, map_mul, hC, hT]
  · apply AlgHom.ext; intro x; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact evalQuotientAlgHom_toLaurent hp g

@[simp] theorem polynomialQuotientEquivLaurentQuotient_mk {p : Polynomial R}
    (hp : IsUnit (p.coeff 0)) (g : Polynomial R) :
    polynomialQuotientEquivLaurentQuotient hp (Ideal.Quotient.mk (Ideal.span {p}) g) =
      Ideal.Quotient.mk (Ideal.span {p.toLaurent}) g.toLaurent := by rfl

@[simp] theorem polynomialQuotientEquivLaurentQuotient_symm_mk_toLaurent {p : Polynomial R}
    (hp : IsUnit (p.coeff 0)) (g : Polynomial R) :
    (polynomialQuotientEquivLaurentQuotient hp).symm
        (Ideal.Quotient.mk (Ideal.span {p.toLaurent}) g.toLaurent) =
      Ideal.Quotient.mk (Ideal.span {p}) g := by
  rw [← polynomialQuotientEquivLaurentQuotient_mk hp g, AlgEquiv.symm_apply_apply]

/-- For `f : R[T;T⁻¹]` with unit trailing coefficient `f.coeff (minExp f)`,
`R[T;T⁻¹] ⧸ Ideal.span {f}` is `R`-algebra isomorphic to `R[X] ⧸ Ideal.span {normalizeToPoly f}`. -/
noncomputable def laurentQuotientEquivPolynomialQuotient {f : R[T;T⁻¹]}
    (hf : IsUnit (f.coeff (minExp f))) :
    (R[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₐ[R] (Polynomial R ⧸ Ideal.span {normalizeToPoly f}) :=
  (Ideal.quotientEquivAlgOfEq R (span_toLaurent_normalizeToPoly f).symm).trans
    (polynomialQuotientEquivLaurentQuotient (p := normalizeToPoly f) (by simpa using hf)).symm

@[simp] theorem laurentQuotientEquivPolynomialQuotient_mk_toLaurent {f : R[T;T⁻¹]}
    (hf : IsUnit (f.coeff (minExp f))) (g : Polynomial R) :
    laurentQuotientEquivPolynomialQuotient hf (Ideal.Quotient.mk (Ideal.span {f}) g.toLaurent) =
      Ideal.Quotient.mk (Ideal.span {normalizeToPoly f}) g := by
  have hp : IsUnit ((normalizeToPoly f).coeff 0) := by simpa using hf
  change (polynomialQuotientEquivLaurentQuotient hp).symm
      (Ideal.Quotient.mk (Ideal.span {(normalizeToPoly f).toLaurent}) g.toLaurent) = _
  exact polynomialQuotientEquivLaurentQuotient_symm_mk_toLaurent hp g

@[simp] theorem laurentQuotientEquivPolynomialQuotient_symm_mk {f : R[T;T⁻¹]}
    (hf : IsUnit (f.coeff (minExp f))) (g : Polynomial R) :
    (laurentQuotientEquivPolynomialQuotient hf).symm
        (Ideal.Quotient.mk (Ideal.span {normalizeToPoly f}) g) =
      Ideal.Quotient.mk (Ideal.span {f}) g.toLaurent := by rfl

end QuotientAlgEquiv

section FieldDimension
variable {K : Type*} [Field K]

/-- Over a field `K`, every nonzero `f : K[T;T⁻¹]` induces an explicit `K`-linear equivalence
`(K[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₗ[K] (Fin (expSpan f) → K)`. -/
noncomputable def laurentQuotientEquivFun {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    (K[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₗ[K] (Fin (expSpan f) → K) :=
  ((laurentQuotientEquivPolynomialQuotient (coeff_minExp_ne_zero hf).isUnit).toLinearEquiv).trans
    (((AdjoinRoot.powerBasisAux (normalizeToPoly_ne_zero hf)).equivFun).trans
      (LinearEquiv.funCongrLeft K K (finCongr (natDegree_normalizeToPoly f)).symm))

/-- Over a field `K`, `K[T;T⁻¹] ⧸ Ideal.span {f}` is finite-dimensional whenever `f ≠ 0`. -/
theorem finiteDimensional_laurentQuotient {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    FiniteDimensional K (K[T;T⁻¹] ⧸ Ideal.span {f}) :=
  Module.Finite.equiv (laurentQuotientEquivFun hf).symm

/-- Over a field `K`, the zero quotient `K[T;T⁻¹] ⧸ Ideal.span {0}` is infinite-dimensional. -/
theorem not_finiteDimensional_laurentQuotient_zero :
    ¬ FiniteDimensional K (K[T;T⁻¹] ⧸ Ideal.span {(0 : K[T;T⁻¹])}) := by
  intro hfin
  have hfinL : FiniteDimensional K K[T;T⁻¹] :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot (Ideal.span {(0 : K[T;T⁻¹])})
      (by simp)).restrictScalars K)
  exact Polynomial.not_finite
    (Module.Finite.of_injective (Polynomial.toLaurentAlg (R := K)).toLinearMap
      Polynomial.toLaurent_injective)

/-- Over a field `K`, `Module.finrank K (K[T;T⁻¹] ⧸ Ideal.span {f}) = expSpan f` for `f ≠ 0`. -/
theorem finrank_laurentQuotient {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    Module.finrank K (K[T;T⁻¹] ⧸ Ideal.span {f}) = expSpan f := by
  rw [(laurentQuotientEquivFun hf).finrank_eq, Module.finrank_fin_fun]

/-- `expSpan` is a `K`-linear isomorphism invariant of principal quotients `K[T;T⁻¹] ⧸ (f)`. -/
theorem expSpan_eq_of_laurentQuotient_linearEquiv {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (e : (K[T;T⁻¹] ⧸ Ideal.span {f}) ≃ₗ[K] (K[T;T⁻¹] ⧸ Ideal.span {g})) :
    expSpan f = expSpan g := by
  rw [← finrank_laurentQuotient hf, ← finrank_laurentQuotient hg, e.finrank_eq]

/-- Over a field `K`, the quotient modulo `symmetricTriFactorPoly k ℓ` has `finrank 2k + 2ℓ + 2`. -/
theorem finrank_laurentQuotient_symmetricTriFactorPoly {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    Module.finrank K (K[T;T⁻¹] ⧸ Ideal.span {symmetricTriFactorPoly (R := K) k ℓ}) =
      2 * k + 2 * ℓ + 2 := by
  rw [finrank_laurentQuotient (symmetricTriFactorPoly_ne_zero hk hℓ),
    expSpan_symmetricTriFactorPoly hk hℓ]

end FieldDimension
end LaurentPolynomial

/-! ### Off-Diagonal `2 × 2` Presentation Cokernels and Annihilators -/

namespace Matrix

/-- The `2 × 2` off-diagonal matrix with `(0, 1)`-entry `a` and `(1, 0)`-entry `b`. -/
def offDiagMatrix {A : Type*} [Zero A] (a b : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 0 then b else 0

/-- Unfolded definition of `Matrix.offDiagMatrix`. -/
theorem offDiagMatrix_def {A : Type*} [Zero A] (a b : A) :
    offDiagMatrix a b =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 0 then b else 0 := by rfl

@[simp, grind =] theorem offDiagMatrix_apply_zero_zero {A : Type*} [Zero A] (a b : A) :
    offDiagMatrix a b 0 0 = 0 := by simp [offDiagMatrix_def]

@[simp, grind =] theorem offDiagMatrix_apply_zero_one {A : Type*} [Zero A] (a b : A) :
    offDiagMatrix a b 0 1 = a := by simp [offDiagMatrix_def]

@[simp, grind =] theorem offDiagMatrix_apply_one_zero {A : Type*} [Zero A] (a b : A) :
    offDiagMatrix a b 1 0 = b := by simp [offDiagMatrix_def]

@[simp, grind =] theorem offDiagMatrix_apply_one_one {A : Type*} [Zero A] (a b : A) :
    offDiagMatrix a b 1 1 = 0 := by simp [offDiagMatrix_def]

@[simp, grind =] theorem offDiagMatrix_mulVec_zero {A : Type*} [NonUnitalNonAssocSemiring A]
    (a b : A) (v : Fin 2 → A) : (offDiagMatrix a b).mulVec v 0 = a * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem offDiagMatrix_mulVec_one {A : Type*} [NonUnitalNonAssocSemiring A]
    (a b : A) (v : Fin 2 → A) : (offDiagMatrix a b).mulVec v 1 = b * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

section CommRing
variable {A : Type*} [CommRing A]

/-- A vector `w : Fin 2 → A` lies in `LinearMap.range (Matrix.toLin' (offDiagMatrix a b))` iff
`w 0 ∈ Ideal.span {a}` and `w 1 ∈ Ideal.span {b}`. -/
theorem mem_range_toLin'_offDiagMatrix_iff (a b : A) (w : Fin 2 → A) :
    w ∈ LinearMap.range (Matrix.toLin' (offDiagMatrix a b)) ↔
      w 0 ∈ Ideal.span {a} ∧ w 1 ∈ Ideal.span {b} := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨by rw [Matrix.toLin'_apply, offDiagMatrix_mulVec_zero, Ideal.mem_span_singleton]
              exact dvd_mul_right a (v 1),
           by rw [Matrix.toLin'_apply, offDiagMatrix_mulVec_one, Ideal.mem_span_singleton]
              exact dvd_mul_right b (v 0)⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp h0
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h1
    refine ⟨![y, x], ?_⟩; ext i; fin_cases i <;> simp [Matrix.toLin'_apply, hx, hy]

/-- Canonical `A`-linear isomorphism identifying the cokernel of `offDiagMatrix a b` with
`(A ⧸ Ideal.span {a}) × (A ⧸ Ideal.span {b})`. -/
noncomputable def offDiagCokerEquiv (a b : A) :
    ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' (offDiagMatrix a b))) ≃ₗ[A]
      (A ⧸ Ideal.span {a}) × (A ⧸ Ideal.span {b}) := by
  let φ : (Fin 2 → A) →ₗ[A] (A ⧸ Ideal.span {a}) × (A ⧸ Ideal.span {b}) :=
    { toFun := fun w ↦
        (Ideal.Quotient.mk (Ideal.span {a}) (w 0), Ideal.Quotient.mk (Ideal.span {b}) (w 1))
      map_add' := fun _ _ ↦ by simp [Prod.mk_add_mk], map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := fun ⟨x, y⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨![r, s], rfl⟩
  have hker : LinearMap.ker φ = LinearMap.range (Matrix.toLin' (offDiagMatrix a b)) := by
    ext w; rw [LinearMap.mem_ker, mem_range_toLin'_offDiagMatrix_iff]
    change (Ideal.Quotient.mk (Ideal.span {a}) (w 0), Ideal.Quotient.mk (Ideal.span {b}) (w 1)) =
        (0, 0) ↔ _
    rw [Prod.mk.injEq, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

@[simp] theorem offDiagCokerEquiv_mk (a b : A) (w : Fin 2 → A) :
    offDiagCokerEquiv a b (Submodule.Quotient.mk w) =
      (Ideal.Quotient.mk (Ideal.span {a}) (w 0), Ideal.Quotient.mk (Ideal.span {b}) (w 1)) := by rfl

/-- Canonical `A`-linear isomorphism identifying the cokernel of `offDiagMatrix c (↑u * c)` with
`(A ⧸ Ideal.span {c}) × (A ⧸ Ideal.span {c})`. -/
noncomputable def skewOffDiagCokerEquiv (c : A) (u : Aˣ) :
    ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' (offDiagMatrix c ((u : A) * c)))) ≃ₗ[A]
      (A ⧸ Ideal.span {c}) × (A ⧸ Ideal.span {c}) :=
  (offDiagCokerEquiv c ((u : A) * c)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl A _)
      (Ideal.quotientEquivAlgOfEq A (Ideal.span_singleton_mul_left_unit u.isUnit c)).toLinearEquiv)

@[simp] theorem skewOffDiagCokerEquiv_mk (c : A) (u : Aˣ) (w : Fin 2 → A) :
    skewOffDiagCokerEquiv c u (Submodule.Quotient.mk w) =
      (Ideal.Quotient.mk (Ideal.span {c}) (w 0), Ideal.Quotient.mk (Ideal.span {c}) (w 1)) := by rfl

/-- The annihilator of `(A ⧸ I) × (A ⧸ J)` as an `A`-module is `I ⊓ J`. -/
theorem annihilator_quotient_prod (I J : Ideal A) :
    Module.annihilator A ((A ⧸ I) × (A ⧸ J)) = I ⊓ J := by
  ext r; rw [Module.mem_annihilator, Ideal.mem_inf]
  constructor
  · intro hr
    have h1 := hr (Ideal.Quotient.mk I 1, 0); have h2 := hr (0, Ideal.Quotient.mk J 1)
    rw [Prod.smul_mk, Prod.mk_eq_zero] at h1 h2
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def, mul_one] using h1.1),
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def, mul_one] using h2.2)⟩
  · rintro ⟨hrI, hrJ⟩ ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; rw [Prod.smul_mk, Prod.mk_eq_zero]
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right a hrI),
      Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right b hrJ)⟩

/-- The annihilator of the cokernel of `offDiagMatrix a b` is `Ideal.span {a} ⊓ Ideal.span {b}`. -/
theorem annihilator_offDiagCoker (a b : A) :
    Module.annihilator A ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' (offDiagMatrix a b))) =
      Ideal.span {a} ⊓ Ideal.span {b} := by
  rw [(offDiagCokerEquiv a b).annihilator_eq, annihilator_quotient_prod]

/-- The annihilator of the cokernel of `offDiagMatrix c (↑u * c)` is `Ideal.span {c}`. -/
theorem annihilator_skewOffDiagCoker (c : A) (u : Aˣ) :
    Module.annihilator A
        ((Fin 2 → A) ⧸ LinearMap.range (Matrix.toLin' (offDiagMatrix c ((u : A) * c)))) =
      Ideal.span {c} := by
  rw [(skewOffDiagCokerEquiv c u).annihilator_eq, annihilator_quotient_prod, inf_idem]

/-- A `σ`-semilinear equivalence along inverse ring homomorphisms transports annihilators. -/
theorem annihilator_map_of_semilinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] {σ σ' : A →+* A} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : M ≃ₛₗ[σ] N) :
    Ideal.map σ (Module.annihilator A M) = Module.annihilator A N := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro r hr; rw [Ideal.mem_comap, Module.mem_annihilator]
    intro y
    rw [← e.apply_symm_apply y, ← e.map_smulₛₗ, Module.mem_annihilator.mp hr (e.symm y), map_zero]
  · intro s hs
    have hs' : σ' s ∈ Module.annihilator A M := by
      rw [Module.mem_annihilator]; intro x; apply e.injective
      rw [e.map_smulₛₗ, RingHomInvPair.comp_apply_eq₂, Module.mem_annihilator.mp hs (e x), map_zero]
    rw [← RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := σ') (x := s)]
    exact Ideal.mem_map_of_mem σ hs'

end CommRing
end Matrix

/-! ### Skew Difference Presentations over `R[T;T⁻¹]` and `ℤ[T;T⁻¹]` Classification -/

namespace LaurentPolynomial

open PaperLib.LaurentPolynomial

/-- `invert` on `R[T;T⁻¹]` is its own inverse as a ring homomorphism pair. -/
instance instRingHomInvPairInvert (R : Type*) [CommSemiring R] :
    RingHomInvPair (invert (R := R)).toRingEquiv.toRingHom
      (invert (R := R)).toRingEquiv.toRingHom where
  comp_eq := RingHom.ext fun p ↦ involutive_invert p
  comp_eq₂ := RingHom.ext fun p ↦ involutive_invert p

section SkewDiffCommRing
variable {R : Type*} [CommRing R]

/-- The `2 × 2` skew-symmetric difference matrix `[[0, k*(1 - T(-1))], [-(k*(1 - T(-1))), 0]]`. -/
noncomputable def skewDiffMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) R[T;T⁻¹] :=
  Matrix.offDiagMatrix ((k : R[T;T⁻¹]) * (1 - T (-1))) (-((k : R[T;T⁻¹]) * (1 - T (-1))))

/-- Unfolded definition of `LaurentPolynomial.skewDiffMatrix`. -/
theorem skewDiffMatrix_def (k : ℕ) :
    skewDiffMatrix (R := R) k =
      Matrix.offDiagMatrix ((k : R[T;T⁻¹]) * (1 - T (-1))) (-((k : R[T;T⁻¹]) * (1 - T (-1)))) := by
  rfl

@[simp, grind =] theorem skewDiffMatrix_apply_zero_zero (k : ℕ) :
    skewDiffMatrix (R := R) k 0 0 = 0 := by simp [skewDiffMatrix_def]

@[simp, grind =] theorem skewDiffMatrix_apply_zero_one (k : ℕ) :
    skewDiffMatrix (R := R) k 0 1 = (k : R[T;T⁻¹]) * (1 - T (-1)) := by simp [skewDiffMatrix_def]

@[simp, grind =] theorem skewDiffMatrix_apply_one_zero (k : ℕ) :
    skewDiffMatrix (R := R) k 1 0 = -((k : R[T;T⁻¹]) * (1 - T (-1))) := by simp [skewDiffMatrix_def]

@[simp, grind =] theorem skewDiffMatrix_apply_one_one (k : ℕ) :
    skewDiffMatrix (R := R) k 1 1 = 0 := by simp [skewDiffMatrix_def]

/-- The principal ideal generated by `k * (1 - T (-1))` equals `Ideal.span {k * (T 1 - 1)}`. -/
theorem span_natCast_mul_one_sub_T_neg_one (k : ℕ) :
    Ideal.span {((k : R[T;T⁻¹]) * (1 - T (-1)))} = Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))} := by
  have h1 : (T (-1) : R[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hmul : (k : R[T;T⁻¹]) * (1 - T (-1)) = T (-1) * ((k : R[T;T⁻¹]) * (T 1 - 1)) := by
    linear_combination -(k : R[T;T⁻¹]) * h1
  rw [hmul]; exact Ideal.span_singleton_mul_left_unit (isUnit_T (-1)) _

/-- Canonical `R[T;T⁻¹]`-linear isomorphism identifying the cokernel of `skewDiffMatrix k` with
`(R[T;T⁻¹] ⧸ Ideal.span {k * (T 1 - 1)}) × (R[T;T⁻¹] ⧸ Ideal.span {k * (T 1 - 1)})`. -/
noncomputable def skewDiffCokerEquiv (k : ℕ) :
    ((Fin 2 → R[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := R) k))) ≃ₗ[R[T;T⁻¹]]
      (R[T;T⁻¹] ⧸ Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))}) ×
        (R[T;T⁻¹] ⧸ Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))}) :=
  have hmat : skewDiffMatrix (R := R) k = Matrix.offDiagMatrix ((k : R[T;T⁻¹]) * (1 - T (-1)))
      (((-1 : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) * ((k : R[T;T⁻¹]) * (1 - T (-1)))) := by
    simp [skewDiffMatrix_def]
  let eIdeal := (Ideal.quotientEquivAlgOfEq R[T;T⁻¹]
    (span_natCast_mul_one_sub_T_neg_one (R := R) k)).toLinearEquiv
  (Submodule.quotEquivOfEq _ _ (by rw [hmat])).trans
    ((Matrix.skewOffDiagCokerEquiv ((k : R[T;T⁻¹]) * (1 - T (-1))) (-1 : (R[T;T⁻¹])ˣ)).trans
      (LinearEquiv.prodCongr eIdeal eIdeal))

@[simp] theorem skewDiffCokerEquiv_mk (k : ℕ) (w : Fin 2 → R[T;T⁻¹]) :
    skewDiffCokerEquiv (R := R) k (Submodule.Quotient.mk w) =
      (Ideal.Quotient.mk (Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))}) (w 0),
        Ideal.Quotient.mk (Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))}) (w 1)) := by rfl

/-- At `k = 0`, the cokernel of `skewDiffMatrix 0` is isomorphic to `R[T;T⁻¹] × R[T;T⁻¹]`. -/
noncomputable def skewDiffCokerZeroEquiv :
    ((Fin 2 → R[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := R) 0))) ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] × R[T;T⁻¹] :=
  (skewDiffCokerEquiv (R := R) 0).trans
    (LinearEquiv.prodCongr (Submodule.quotEquivOfEqBot _ (by simp))
      (Submodule.quotEquivOfEqBot _ (by simp)))

/-- The annihilator of the cokernel of `skewDiffMatrix k` is `Ideal.span {k * (T 1 - 1)}`. -/
theorem annihilator_skewDiffCoker (k : ℕ) :
    Module.annihilator R[T;T⁻¹]
        ((Fin 2 → R[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := R) k))) =
      Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))} := by
  rw [(skewDiffCokerEquiv (R := R) k).annihilator_eq, Matrix.annihilator_quotient_prod, inf_idem]

/-- Reciprocal inversion `T ↦ T⁻¹` fixes the ideal `Ideal.span {k * (T 1 - 1)}`. -/
theorem map_invert_span_natCast_mul_T_sub_one (k : ℕ) :
    Ideal.map (invert (R := R)).toRingEquiv.toRingHom
        (Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))}) =
      Ideal.span {((k : R[T;T⁻¹]) * (T 1 - 1))} := by
  rw [Ideal.map_span, Set.image_singleton]
  have h1 : (T (-1) : R[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hinv : (invert (R := R)).toRingEquiv.toRingHom ((k : R[T;T⁻¹]) * (T 1 - 1)) =
      (-T (-1)) * ((k : R[T;T⁻¹]) * (T 1 - 1)) := by
    change invert ((k : R[T;T⁻¹]) * (T 1 - 1)) = _
    rw [map_mul, map_natCast, map_sub, invert_T, map_one]; linear_combination (k : R[T;T⁻¹]) * h1
  rw [hinv]; exact Ideal.span_singleton_mul_left_unit (isUnit_T (R := R) (-1)).neg _

end SkewDiffCommRing

section IntClassification

private lemma T_one_sub_one_ne_zero : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h0; simp [coeff_one] at hc

/-- Over `ℤ[T;T⁻¹]`, the ideals `Ideal.span {k * (T 1 - 1)}` for `k : ℕ` are pairwise distinct. -/
theorem span_natCast_mul_T_sub_one_eq_iff (k k' : ℕ) :
    Ideal.span {((k : ℤ[T;T⁻¹]) * (T 1 - 1))} = Ideal.span {((k' : ℤ[T;T⁻¹]) * (T 1 - 1))} ↔
      k = k' := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
    have hu' : (k : ℤ[T;T⁻¹]) * (u : ℤ[T;T⁻¹]) = (k' : ℤ[T;T⁻¹]) := by
      apply mul_right_cancel₀ T_one_sub_one_ne_zero; linear_combination hu
    have hev := congrArg (eval₂ (RingHom.id ℤ) 1) hu'
    simp only [map_mul, map_natCast] at hev
    obtain ⟨n, hn | hn⟩ := isUnit_iff_exists_eq_T_or_neg_T.mp u.isUnit
    · rw [hn, eval₂_T, one_zpow, Units.val_one, mul_one] at hev; omega
    · rw [hn, map_neg, eval₂_T, one_zpow, Units.val_one, mul_neg_one] at hev; omega
  · rintro rfl; rfl

/-- Over `ℤ[T;T⁻¹]`, the cokernels of `skewDiffMatrix k` and `skewDiffMatrix k'` are linearly
isomorphic if and only if `k = k'`. -/
theorem nonempty_skewDiffCoker_linearEquiv_iff (k k' : ℕ) :
    Nonempty
        (((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k)))
          ≃ₗ[ℤ[T;T⁻¹]]
          ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k')))) ↔
      k = k' := by
  constructor
  · rintro ⟨e⟩
    have hann := e.annihilator_eq
    rw [annihilator_skewDiffCoker, annihilator_skewDiffCoker] at hann
    exact (span_natCast_mul_T_sub_one_eq_iff k k').mp hann
  · rintro rfl; exact ⟨LinearEquiv.refl _ _⟩

private noncomputable def skewDiffCokerInvertSelf (k : ℕ) :
    ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k)))
      ≃ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k))) := by
  let σ := (invert (R := ℤ)).toRingEquiv.toRingHom
  let I : Ideal ℤ[T;T⁻¹] := Ideal.span {((k : ℤ[T;T⁻¹]) * (T 1 - 1))}
  have hI : Ideal.map σ I = I := map_invert_span_natCast_mul_T_sub_one (R := ℤ) k
  let q : (ℤ[T;T⁻¹] ⧸ I) →+* (ℤ[T;T⁻¹] ⧸ I) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp σ) fun r hr ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.mem_map_of_mem σ hr)
  have hqInv : Function.Involutive q := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (invert (invert a)) = Ideal.Quotient.mk I a; rw [involutive_invert]
  have hqSmul : ∀ r x, q (r • x) = σ r • q x := fun r x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (σ (r * a)) = σ r • Ideal.Quotient.mk I (σ a); rw [map_mul]; rfl
  let prodE : ((ℤ[T;T⁻¹] ⧸ I) × (ℤ[T;T⁻¹] ⧸ I)) ≃ₛₗ[σ] ((ℤ[T;T⁻¹] ⧸ I) × (ℤ[T;T⁻¹] ⧸ I)) :=
    { toFun := fun p ↦ (q p.1, q p.2), invFun := fun p ↦ (q p.1, q p.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (hqInv x) (hqInv y)
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (hqInv x) (hqInv y)
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Prod.ext (q.map_add x₁ x₂) (q.map_add y₁ y₂)
      map_smul' := fun r ⟨x, y⟩ ↦ Prod.ext (hqSmul r x) (hqSmul r y) }
  exact ((skewDiffCokerEquiv (R := ℤ) k).trans prodE).trans (skewDiffCokerEquiv (R := ℤ) k).symm

/-- Over `ℤ[T;T⁻¹]`, the cokernels of `skewDiffMatrix k` and `skewDiffMatrix k'` are
`invert`-semilinearly isomorphic (under `T ↦ T⁻¹`) if and only if `k = k'`. -/
theorem nonempty_skewDiffCoker_invertSemilinearEquiv_iff (k k' : ℕ) :
    Nonempty
        (((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k)))
          ≃ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
          ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) k')))) ↔
      k = k' := by
  constructor
  · rintro ⟨e⟩
    have hann := Matrix.annihilator_map_of_semilinearEquiv e
    rw [annihilator_skewDiffCoker, annihilator_skewDiffCoker,
      map_invert_span_natCast_mul_T_sub_one] at hann
    exact (span_natCast_mul_T_sub_one_eq_iff k k').mp hann
  · rintro rfl; exact ⟨skewDiffCokerInvertSelf k⟩

end IntClassification

/-! ### Nontriviality and Sharpness Witnesses -/

section Witnesses

/-- Witness over `ZMod 2`: `expSpan (symmetricTriFactorPoly 1 1) = 6`. -/
theorem expSpan_symmetricTriFactorPoly_zmod2_one_one :
    expSpan (symmetricTriFactorPoly (R := ZMod 2) 1 1) = 6 := by
  simpa using expSpan_symmetricTriFactorPoly (R := ZMod 2) (k := 1) (ℓ := 1) le_rfl le_rfl

/-- Witness over `ZMod 2`: quotient modulo `symmetricTriFactorPoly 1 1` has `finrank 6`. -/
theorem finrank_laurentQuotient_symmetricTriFactorPoly_zmod2_one_one :
    Module.finrank (ZMod 2)
        ((ZMod 2)[T;T⁻¹] ⧸ Ideal.span {symmetricTriFactorPoly (R := ZMod 2) 1 1}) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using finrank_laurentQuotient_symmetricTriFactorPoly (K := ZMod 2) (k := 1) (ℓ := 1)
    le_rfl le_rfl

/-- Characteristic-2 sharpness witness: `symmetricTriFactorPoly 0 ℓ = 1` over `ZMod 2`. -/
theorem symmetricTriFactorPoly_zmod2_zero_left (ℓ : ℕ) :
    symmetricTriFactorPoly (R := ZMod 2) 0 ℓ = 1 := by
  have htwo : (2 : (ZMod 2)[T;T⁻¹]) = 0 := by rw [← map_ofNat C 2]; exact map_zero C
  rw [symmetricTriFactorPoly_def]; simp only [Nat.cast_zero, neg_zero, T_zero]
  rw [one_add_one_eq_two, htwo, mul_zero, zero_mul, add_zero]

/-- Sharpness witness over `ZMod 2`: `expSpan (symmetricTriFactorPoly 0 1) = 0`. -/
theorem expSpan_symmetricTriFactorPoly_zmod2_zero_one :
    expSpan (symmetricTriFactorPoly (R := ZMod 2) 0 1) = 0 := by
  rw [symmetricTriFactorPoly_zmod2_zero_left 1, expSpan_one]

/-- Witness over `ℚ`: quotient modulo `symmetricTriFactorPoly 1 1` has `finrank 6`. -/
theorem finrank_laurentQuotient_symmetricTriFactorPoly_rat_one_one :
    Module.finrank ℚ (ℚ[T;T⁻¹] ⧸ Ideal.span {symmetricTriFactorPoly (R := ℚ) 1 1}) = 6 := by
  simpa using finrank_laurentQuotient_symmetricTriFactorPoly (K := ℚ) (k := 1) (ℓ := 1)
    le_rfl le_rfl

/-- Separation witness: `skewDiffMatrix 1` and `skewDiffMatrix 2` have non-isomorphic cokernels. -/
theorem isEmpty_skewDiffCoker_linearEquiv_one_two :
    IsEmpty (((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) 1)))
      ≃ₗ[ℤ[T;T⁻¹]]
      ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) 2)))) := by
  rw [← not_nonempty_iff, nonempty_skewDiffCoker_linearEquiv_iff]; decide

/-- Separation witness: `skewDiffMatrix 0` and `skewDiffMatrix 1` have non-isomorphic cokernels. -/
theorem isEmpty_skewDiffCoker_linearEquiv_zero_one :
    IsEmpty (((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) 0)))
      ≃ₗ[ℤ[T;T⁻¹]]
      ((Fin 2 → ℤ[T;T⁻¹]) ⧸ LinearMap.range (Matrix.toLin' (skewDiffMatrix (R := ℤ) 1)))) := by
  rw [← not_nonempty_iff, nonempty_skewDiffCoker_linearEquiv_iff]; decide

end Witnesses
end LaurentPolynomial
