/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.DFinite

import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Eisenstein's Theorem on Algebraic Formal Power Series

This module formalizes Eisenstein's arithmetic boundedness theorem (1852) and Cauchy–Eisenstein
Archimedean geometric growth bounds for formal power series `f ∈ ℚ⟦X⟧` algebraic over `ℚ[X]`,
together with rescaling permanence of algebraicity over arbitrary fields and transcendence of the
formal exponential series `exp ℚ`.

1. **Eisenstein boundedness (`PowerSeries.IsEisensteinBounded`)**: a rational formal power series
   `f = ∑ aₙ Xⁿ ∈ ℚ⟦X⟧` is Eisenstein bounded if there exists an integer `c ≥ 1` such that
   `c ^ (n + 1) * aₙ ∈ ℤ` for all `n : ℕ` (equivalently, `((c : ℚ) ^ (n + 1) * aₙ).den = 1` for
   all `n`, or `C (c : ℚ) * rescale (c : ℚ) f` lies in the image of `ℤ⟦X⟧`). We establish ring,
   scalar, polynomial, rescaling, and `X`-shift closure properties.
2. **Rescaling and monomial-shift permanence of algebraicity**: over any field `k` and nonzero
   scalar `c ∈ kˣ`, `f(c X)` is algebraic over `k[X]` if and only if `f(X)` is algebraic over
   `k[X]`, and similarly for `X * f` and `C c * f`.
3. **Eisenstein's theorem**: for every `f ∈ ℚ⟦X⟧` algebraic over `ℚ[X]`:
   * **(a)** `f` is Eisenstein bounded (`PowerSeries.IsAlgebraic.isEisensteinBounded`), proved by
     clearing denominators of a minimal-degree annihilating polynomial into `ℤ[X][Y]`, expanding at
     a finite jet `A(X) + X^(m + 1) w(X)` via formal Hasse–Taylor polynomials, and rescaling to an
     integral polynomial fixed-point equation for `v(X) = b₀ X w(b₀² X)`.
   * **(b)** When `constantCoeff f ∈ ℤ`, there exists `c ≥ 1` such that `c ^ n * aₙ ∈ ℤ` for all
     `n : ℕ`, i.e. `rescale (c : ℚ) f` has integer coefficients.
   * **(c)** There exist `A ≥ 1` and `B ≥ 1` such that `|aₙ| ≤ A * B ^ n` for all `n : ℕ`, proved
     from the integral polynomial fixed-point equation via a Lax–Cauchy `B ^ (n - 1) / n²`
     majorant induction.
4. **Transcendence and sharpness witnesses**: `exp ℚ` is not Eisenstein bounded and hence
   transcendental over `ℚ[X]` and over `RatFunc ℚ` in `ℚ⸨X⸩`; `sqrtOneAddFourQ` and
   `(1 - C (1 / 2) * X)⁻¹` witness positive algebraic Eisenstein boundedness (with genuine
   non-integer denominators in the latter); `superExpSeries = ∑ 2^(n²) Xⁿ` is Eisenstein bounded
   with `c = 1` yet transcendental over `ℚ[X]`, showing the converse of Eisenstein's theorem fails.

## Main declarations

* `PowerSeries.IsEisensteinBounded`, `PowerSeries.isEisensteinBounded_def`,
  `PowerSeries.isEisensteinBounded_iff`, `PowerSeries.isEisensteinBounded_iff_den_eq_one`,
  `PowerSeries.isEisensteinBounded_iff_exists_C_mul_rescale_eq_map`,
  `PowerSeries.isEisensteinBounded_zero`, `PowerSeries.isEisensteinBounded_one`,
  `PowerSeries.isEisensteinBounded_C`, `PowerSeries.isEisensteinBounded_X`,
  `PowerSeries.isEisensteinBounded_map_intCast`, `PowerSeries.isEisensteinBounded_polynomial`,
  `PowerSeries.IsEisensteinBounded.add`, `PowerSeries.IsEisensteinBounded.neg`,
  `PowerSeries.IsEisensteinBounded.sub`, `PowerSeries.IsEisensteinBounded.smul`,
  `PowerSeries.IsEisensteinBounded.mul`, `PowerSeries.IsEisensteinBounded.rescale`,
  `PowerSeries.isEisensteinBounded_X_mul_iff`.
* `PowerSeries.isAlgebraic_rescale_of_ne_zero`, `PowerSeries.isAlgebraic_rescale_iff`,
  `PowerSeries.isAlgebraic_X_mul_iff`, `PowerSeries.isAlgebraic_C_mul_iff`.
* `PowerSeries.IsAlgebraic.isEisensteinBounded`,
  `PowerSeries.exists_pos_C_mul_rescale_eq_map_intCast`,
  `PowerSeries.exists_pos_pow_succ_mul_coeff_eq_intCast`,
  `PowerSeries.exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff`,
  `PowerSeries.exists_pos_rescale_eq_map_intCast_of_constantCoeff`,
  `PowerSeries.exists_abs_coeff_le_mul_pow_of_isAlgebraic`.
* `PowerSeries.not_isEisensteinBounded_exp`, `PowerSeries.not_isAlgebraic_exp`,
  `LaurentSeries.not_isAlgebraic_exp`, `PowerSeries.isEisensteinBounded_sqrtOneAddFourQ`,
  `PowerSeries.isAlgebraic_inv_one_sub_half_X`,
  `PowerSeries.isEisensteinBounded_inv_one_sub_half_X`,
  `PowerSeries.not_exists_map_intCast_eq_inv_one_sub_half_X`,
  `PowerSeries.isEisensteinBounded_superExpSeries`,
  `PowerSeries.not_isAlgebraic_superExpSeries`,
  `LaurentSeries.not_isAlgebraic_superExpSeries`.
-/

@[expose] public section

open scoped Polynomial PowerSeries LaurentSeries

namespace PowerSeries

private theorem algebraMap_poly_self {R : Type*} [CommSemiring R] (p : R[X]) :
    algebraMap R[X] R⟦X⟧ p = (p : R⟦X⟧) := by
  rw [algebraMap_apply', Algebra.algebraMap_self, map_id]; rfl

/-! ### Part 1: Arithmetic Eisenstein boundedness -/

section EisensteinBounded

/-- A rational formal power series `f : ℚ⟦X⟧` is *Eisenstein bounded* if there exists an integer
`c ≥ 1` such that `(c : ℚ) ^ (n + 1) * coeff n f` is an integer for every `n : ℕ`. -/
def IsEisensteinBounded (f : ℚ⟦X⟧) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∃ z : ℤ, (c : ℚ) ^ (n + 1) * coeff n f = (z : ℚ)

/-- Unfolding lemma for `PowerSeries.IsEisensteinBounded`. -/
theorem isEisensteinBounded_def {f : ℚ⟦X⟧} :
    IsEisensteinBounded f ↔
      ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∃ z : ℤ, (c : ℚ) ^ (n + 1) * coeff n f = (z : ℚ) :=
  Iff.rfl

/-- Simp/grind characterization of `PowerSeries.IsEisensteinBounded`. -/
@[simp, grind =]
theorem isEisensteinBounded_iff {f : ℚ⟦X⟧} :
    IsEisensteinBounded f ↔
      ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∃ z : ℤ, (c : ℚ) ^ (n + 1) * coeff n f = (z : ℚ) :=
  Iff.rfl

private theorem rat_exists_intCast_iff_den_eq_one (q : ℚ) :
    (∃ z : ℤ, q = (z : ℚ)) ↔ q.den = 1 := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ Rat.den_intCast z, fun h ↦ ⟨q.num, ?_⟩⟩
  simpa [h] using q.num_div_den.symm

private theorem rat_den_mul_eq_intCast (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [q.num_div_den]
    _ = (q.num : ℚ) := mul_div_cancel₀ _ hden

/-- Denominator characterization of Eisenstein boundedness: `f : ℚ⟦X⟧` is Eisenstein bounded if
and only if some positive integer `c ≥ 1` clears the denominator of `(c : ℚ) ^ (n + 1) * coeff n f`
for every `n : ℕ`. -/
theorem isEisensteinBounded_iff_den_eq_one {f : ℚ⟦X⟧} :
    IsEisensteinBounded f ↔
      ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ((c : ℚ) ^ (n + 1) * coeff n f).den = 1 := by
  rw [isEisensteinBounded_def]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ rat_exists_intCast_iff_den_eq_one ((c : ℚ) ^ (n + 1) * coeff n f)

/-- Rescaled integer power series characterization: `f : ℚ⟦X⟧` is Eisenstein bounded if and only if
there exist `c ≥ 1` and `g : ℤ⟦X⟧` such that `C (c : ℚ) * rescale (c : ℚ) f` is the image of `g`
under `Int.castRingHom ℚ`. -/
theorem isEisensteinBounded_iff_exists_C_mul_rescale_eq_map {f : ℚ⟦X⟧} :
    IsEisensteinBounded f ↔ ∃ c : ℕ, 1 ≤ c ∧
      ∃ g : ℤ⟦X⟧, C (c : ℚ) * rescale (c : ℚ) f = map (Int.castRingHom ℚ) g := by
  rw [isEisensteinBounded_def]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun ⟨g, hg⟩ n ↦ ?_⟩
  · choose z hz using hz
    exact ⟨mk z, PowerSeries.ext fun n ↦ by
      rw [coeff_C_mul, coeff_rescale, ← mul_assoc, ← pow_succ', hz n, coeff_map, coeff_mk,
        Int.coe_castRingHom]⟩
  · refine ⟨coeff n g, ?_⟩
    have hn := congrArg (coeff (R := ℚ) n) hg
    rwa [coeff_C_mul, coeff_rescale, ← mul_assoc, ← pow_succ', coeff_map,
      Int.coe_castRingHom] at hn

private theorem rescale_intCast_map (c : ℤ) (g : ℤ⟦X⟧) :
    rescale (c : ℚ) (map (Int.castRingHom ℚ) g) = map (Int.castRingHom ℚ) (rescale c g) := by
  ext n; simp

private theorem exists_C_mul_rescale_mul_nat {f : ℚ⟦X⟧} {c : ℕ} {g : ℤ⟦X⟧}
    (hg : C (c : ℚ) * rescale (c : ℚ) f = map (Int.castRingHom ℚ) g) (k : ℕ) :
    ∃ h : ℤ⟦X⟧,
      C ((k * c : ℕ) : ℚ) * rescale ((k * c : ℕ) : ℚ) f = map (Int.castRingHom ℚ) h := by
  refine ⟨C (k : ℤ) * rescale (k : ℤ) g, ?_⟩
  have hres := congrArg (fun p : ℚ⟦X⟧ ↦ C (k : ℚ) * rescale (k : ℚ) p) hg
  rw [map_mul, rescale_C, rescale_rescale, ← mul_assoc, ← map_mul, mul_comm (c : ℚ) (k : ℚ),
    ← Nat.cast_mul, show (k : ℚ) = ((k : ℤ) : ℚ) by push_cast; rfl, rescale_intCast_map] at hres
  exact hres.trans (by simp [map_mul])

/-- The zero power series is Eisenstein bounded. -/
theorem isEisensteinBounded_zero : IsEisensteinBounded 0 :=
  ⟨1, le_rfl, fun _ ↦ ⟨0, by simp⟩⟩

/-- The constant power series `1` is Eisenstein bounded. -/
theorem isEisensteinBounded_one : IsEisensteinBounded 1 :=
  isEisensteinBounded_iff_exists_C_mul_rescale_eq_map.mpr ⟨1, le_rfl, 1, by simp⟩

/-- Every constant rational power series `C r` is Eisenstein bounded. -/
theorem isEisensteinBounded_C (r : ℚ) : IsEisensteinBounded (C r) := by
  refine ⟨r.den, Nat.succ_le_of_lt r.pos, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨r.num, by rw [pow_one, coeff_zero_C, rat_den_mul_eq_intCast]⟩
  | succ n => exact ⟨0, by simp⟩

/-- The indeterminate `X : ℚ⟦X⟧` is Eisenstein bounded. -/
theorem isEisensteinBounded_X : IsEisensteinBounded X :=
  isEisensteinBounded_iff_exists_C_mul_rescale_eq_map.mpr ⟨1, le_rfl, X, by ext n; simp⟩

/-- Every power series with integer coefficients is Eisenstein bounded (with `c = 1`). -/
theorem isEisensteinBounded_map_intCast (g : ℤ⟦X⟧) :
    IsEisensteinBounded (map (Int.castRingHom ℚ) g) :=
  isEisensteinBounded_iff_exists_C_mul_rescale_eq_map.mpr ⟨1, le_rfl, g, by simp⟩

private theorem exists_pos_nat_C_mul_eq_map_intCast (p : ℚ[X]) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ q : ℤ[X], Polynomial.C (m : ℚ) * p = q.map (Int.castRingHom ℚ) := by
  set m : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den with hm_def
  have hm : 1 ≤ m := Finset.one_le_prod fun i _ ↦ Nat.succ_le_of_lt (p.coeff i).pos
  have hint : ∀ i : ℕ, ∃ z : ℤ, (m : ℚ) * p.coeff i = (z : ℚ) := fun i ↦ by
    by_cases hi : i < p.natDegree + 1
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (p.coeff j).den) (Finset.mem_range.mpr hi)
      refine ⟨(k : ℤ) * (p.coeff i).num, ?_⟩
      calc (m : ℚ) * p.coeff i
          = (k : ℚ) * (((p.coeff i).den : ℚ) * p.coeff i) := by rw [hm_def, hk]; push_cast; ring
        _ = (((k : ℤ) * (p.coeff i).num : ℤ) : ℚ) := by rw [rat_den_mul_eq_intCast]; push_cast; rfl
    · exact ⟨0, by rw [p.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Int.cast_zero]⟩
  choose z hz using hint
  refine ⟨m, hm, ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (z i), ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Int.coe_castRingHom]
  by_cases hi : i < p.natDegree + 1
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hji)
      (fun h ↦ absurd (Finset.mem_range.mpr hi) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hz i]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Finset.mem_range.mp hj; omega,
      p.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Int.cast_zero]

/-- Every polynomial `p : ℚ[X]` coerced into `ℚ⟦X⟧` is Eisenstein bounded. -/
theorem isEisensteinBounded_polynomial (p : ℚ[X]) : IsEisensteinBounded (p : ℚ⟦X⟧) := by
  obtain ⟨m, hm, q, hq⟩ := exists_pos_nat_C_mul_eq_map_intCast p
  refine ⟨m, hm, fun n ↦ ⟨(m : ℤ) ^ n * q.coeff n, ?_⟩⟩
  have hn := congrArg (fun r : ℚ[X] ↦ r.coeff n) hq
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom] at hn
  rw [Polynomial.coeff_coe, pow_succ, mul_assoc, hn]; push_cast; rfl

namespace IsEisensteinBounded

/-- The sum of two Eisenstein bounded power series is Eisenstein bounded. -/
protected theorem add {f g : ℚ⟦X⟧} (hf : IsEisensteinBounded f) (hg : IsEisensteinBounded g) :
    IsEisensteinBounded (f + g) := by
  obtain ⟨c₁, hc₁, hz₁⟩ := hf
  obtain ⟨c₂, hc₂, hz₂⟩ := hg
  refine ⟨c₁ * c₂, Nat.mul_le_mul hc₁ hc₂, fun n ↦ ?_⟩
  obtain ⟨z₁, h₁⟩ := hz₁ n
  obtain ⟨z₂, h₂⟩ := hz₂ n
  refine ⟨(c₂ : ℤ) ^ (n + 1) * z₁ + (c₁ : ℤ) ^ (n + 1) * z₂, ?_⟩
  rw [map_add]; push_cast
  linear_combination (c₂ : ℚ) ^ (n + 1) * h₁ + (c₁ : ℚ) ^ (n + 1) * h₂

/-- The negation of an Eisenstein bounded power series is Eisenstein bounded. -/
protected theorem neg {f : ℚ⟦X⟧} (hf : IsEisensteinBounded f) : IsEisensteinBounded (-f) := by
  obtain ⟨c, hc, hz⟩ := hf
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  exact ⟨-z, by rw [map_neg, mul_neg, hzn, Int.cast_neg]⟩

/-- The difference of two Eisenstein bounded power series is Eisenstein bounded. -/
protected theorem sub {f g : ℚ⟦X⟧} (hf : IsEisensteinBounded f) (hg : IsEisensteinBounded g) :
    IsEisensteinBounded (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The product of two Eisenstein bounded power series is Eisenstein bounded. -/
protected theorem mul {f g : ℚ⟦X⟧} (hf : IsEisensteinBounded f) (hg : IsEisensteinBounded g) :
    IsEisensteinBounded (f * g) := by
  rw [isEisensteinBounded_iff_exists_C_mul_rescale_eq_map] at hf hg ⊢
  obtain ⟨c₁, hc₁, g₁, hg₁⟩ := hf
  obtain ⟨c₂, hc₂, g₂, hg₂⟩ := hg
  have hc : 1 ≤ c₁ * c₂ := Nat.mul_le_mul hc₁ hc₂
  obtain ⟨h₁, hh₁⟩ := exists_C_mul_rescale_mul_nat hg₁ c₂
  obtain ⟨h₂, hh₂⟩ := exists_C_mul_rescale_mul_nat hg₂ c₁
  rw [Nat.mul_comm c₂ c₁] at hh₁
  set c : ℕ := c₁ * c₂
  refine ⟨c * c, Nat.mul_le_mul hc hc, rescale (c : ℤ) (h₁ * h₂), ?_⟩
  have hprod : C ((c * c : ℕ) : ℚ) * rescale (c : ℚ) (f * g) =
      map (Int.castRingHom ℚ) (h₁ * h₂) := by
    calc C ((c * c : ℕ) : ℚ) * rescale (c : ℚ) (f * g)
        = (C (c : ℚ) * rescale (c : ℚ) f) * (C (c : ℚ) * rescale (c : ℚ) g) := by
          rw [map_mul, Nat.cast_mul, map_mul]; ring
      _ = map (Int.castRingHom ℚ) (h₁ * h₂) := by rw [hh₁, hh₂, map_mul]
  have hres := congrArg (PowerSeries.rescale (c : ℚ)) hprod
  rw [map_mul, rescale_C, rescale_rescale, ← Nat.cast_mul,
    show (c : ℚ) = ((c : ℤ) : ℚ) by push_cast; rfl, rescale_intCast_map] at hres
  exact hres

/-- Scalar multiplication by any rational number preserves Eisenstein boundedness. -/
protected theorem smul (r : ℚ) {f : ℚ⟦X⟧} (hf : IsEisensteinBounded f) :
    IsEisensteinBounded (r • f) := by
  rw [show r • f = C r * f by ext n; simp]
  exact (isEisensteinBounded_C r).mul hf

/-- Rescaling the variable by any rational number `r : ℚ` preserves Eisenstein boundedness. -/
protected theorem rescale (r : ℚ) {f : ℚ⟦X⟧} (hf : IsEisensteinBounded f) :
    IsEisensteinBounded (PowerSeries.rescale r f) := by
  obtain ⟨c, hc, hz⟩ := hf
  refine ⟨c * r.den, Nat.mul_le_mul hc (Nat.succ_le_of_lt r.pos), fun n ↦ ?_⟩
  obtain ⟨z, hzn⟩ := hz n
  refine ⟨(r.den : ℤ) * r.num ^ n * z, ?_⟩
  rw [coeff_rescale]; push_cast
  calc ((c : ℚ) * (r.den : ℚ)) ^ (n + 1) * (r ^ n * coeff n f)
      = (r.den : ℚ) * ((r.den : ℚ) * r) ^ n * ((c : ℚ) ^ (n + 1) * coeff n f) := by ring
    _ = (r.den : ℚ) * (r.num : ℚ) ^ n * (z : ℚ) := by rw [rat_den_mul_eq_intCast, hzn]

end IsEisensteinBounded

/-- Multiplying by `X` preserves and reflects Eisenstein boundedness. -/
theorem isEisensteinBounded_X_mul_iff {f : ℚ⟦X⟧} :
    IsEisensteinBounded (X * f) ↔ IsEisensteinBounded f := by
  refine ⟨fun ⟨c, hc, hz⟩ ↦ ⟨c * c, Nat.mul_le_mul hc hc, fun n ↦ ?_⟩,
    fun hf ↦ isEisensteinBounded_X.mul hf⟩
  obtain ⟨z, hzn⟩ := hz (n + 1)
  rw [coeff_succ_X_mul] at hzn
  refine ⟨(c : ℤ) ^ n * z, ?_⟩
  push_cast
  linear_combination (c : ℚ) ^ n * hzn

end EisensteinBounded

/-! ### Part 2: Rescaling and shift permanence of algebraicity over any field -/

section RescaleAlgebraic

variable {k : Type*} [Field k]

private noncomputable def polyRescaleRingHom (c : k) : k[X] →+* k[X] :=
  (Polynomial.aeval (Polynomial.C c * Polynomial.X : k[X])).toRingHom

private theorem polyRescaleRingHom_monomial (c : k) (n : ℕ) (a : k) :
    polyRescaleRingHom c (Polynomial.monomial n a) = Polynomial.monomial n (a * c ^ n) := by
  simp only [polyRescaleRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial]

private theorem polyRescaleRingHom_comp (c d : k) (p : k[X]) :
    polyRescaleRingHom c (polyRescaleRingHom d p) = polyRescaleRingHom (d * c) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | monomial n a =>
    simp only [polyRescaleRingHom_monomial, mul_pow]
    congr 1; ring

private theorem polyRescaleRingHom_one (p : k[X]) : polyRescaleRingHom 1 p = p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, ihp, ihq]
  | monomial n a => simp [polyRescaleRingHom_monomial]

private theorem polyRescaleRingHom_injective {c : k} (hc : c ≠ 0) :
    Function.Injective (polyRescaleRingHom c) := fun p q hpq ↦ by
  have h := congrArg (polyRescaleRingHom c⁻¹) hpq
  rwa [polyRescaleRingHom_comp, polyRescaleRingHom_comp, mul_inv_cancel₀ hc,
    polyRescaleRingHom_one, polyRescaleRingHom_one] at h

private theorem algebraMap_polyRescaleRingHom (c : k) (p : k[X]) :
    algebraMap k[X] k⟦X⟧ (polyRescaleRingHom c p) = rescale c (algebraMap k[X] k⟦X⟧ p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial n a =>
    ext m
    rw [polyRescaleRingHom_monomial, algebraMap_poly_self, algebraMap_poly_self, coeff_rescale,
      Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; ring
    · simp

private theorem aeval_rescale_map_polyRescale (c : k) (f : k⟦X⟧) (P : (k[X])[X]) :
    Polynomial.aeval (rescale c f) (P.map (polyRescaleRingHom c)) =
      rescale c (Polynomial.aeval f P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [Polynomial.map_add, map_add, map_add, map_add, ihP, ihQ]
  | monomial j p =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      algebraMap_polyRescaleRingHom, map_mul, map_pow]

/-- Over any field `k`, rescaling by a nonzero scalar `c : k` preserves algebraicity over `k[X]`. -/
theorem isAlgebraic_rescale_of_ne_zero {c : k} (hc : c ≠ 0) {f : k⟦X⟧}
    (hf : IsAlgebraic k[X] f) : IsAlgebraic k[X] (rescale c f) := by
  obtain ⟨P, hP, heval⟩ := hf
  refine ⟨P.map (polyRescaleRingHom c),
    (Polynomial.map_ne_zero_iff (polyRescaleRingHom_injective hc)).mpr hP, ?_⟩
  rw [aeval_rescale_map_polyRescale, heval, map_zero]

/-- Over any field `k` and nonzero scalar `c : k`, `rescale c f` is algebraic over `k[X]` if and
only if `f` is algebraic over `k[X]`. -/
theorem isAlgebraic_rescale_iff {c : k} (hc : c ≠ 0) (f : k⟦X⟧) :
    IsAlgebraic k[X] (rescale c f) ↔ IsAlgebraic k[X] f := by
  refine ⟨fun h ↦ ?_, isAlgebraic_rescale_of_ne_zero hc⟩
  have hinv := isAlgebraic_rescale_of_ne_zero (inv_ne_zero hc) h
  rwa [rescale_rescale, mul_inv_cancel₀ hc, rescale_one] at hinv

/-- Over any field `k`, `X * f` is algebraic over `k[X]` if and only if `f` is algebraic over
`k[X]`. -/
theorem isAlgebraic_X_mul_iff (f : k⟦X⟧) :
    IsAlgebraic k[X] (X * f) ↔ IsAlgebraic k[X] f := by
  have hX_alg : algebraMap k[X] k⟦X⟧ Polynomial.X = (X : k⟦X⟧) := by
    rw [algebraMap_poly_self, Polynomial.coe_X]
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · rw [← isAlgebraic_coe_iff (k := k)] at h ⊢
    let r : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
    have hr : r ≠ 0 :=
      ((IsFractionRing.injective k[X] (RatFunc k)).ne_iff' (map_zero _)).mpr Polynomial.X_ne_zero
    have hr_coe : algebraMap (RatFunc k) k⸨X⸩ r = ((X : k⟦X⟧) : k⸨X⸩) := by
      rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩]
      exact congrArg (HahnSeries.ofPowerSeries ℤ k) hX_alg
    have hf_eq : (f : k⸨X⸩) =
        algebraMap (RatFunc k) k⸨X⸩ r⁻¹ * (((X * f : k⟦X⟧) : k⸨X⸩)) := by
      rw [coe_mul, ← hr_coe, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
    rw [hf_eq]
    exact (isAlgebraic_algebraMap r⁻¹).mul h
  · rw [← hX_alg]
    exact isAlgebraic_mul_of_isAlgebraic (isAlgebraic_algebraMap Polynomial.X) hf

/-- Over any field `k` and nonzero scalar `c : k`, `C c * f` is algebraic over `k[X]` if and only
if `f` is algebraic over `k[X]`. -/
theorem isAlgebraic_C_mul_iff {c : k} (hc : c ≠ 0) (f : k⟦X⟧) :
    IsAlgebraic k[X] (C c * f) ↔ IsAlgebraic k[X] f := by
  have hC : ∀ d : k, algebraMap k[X] k⟦X⟧ (Polynomial.C d) = C d := fun d ↦ by
    rw [algebraMap_poly_self, Polynomial.coe_C]
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · have h1 : IsAlgebraic k[X] (C c⁻¹ * (C c * f)) := by
      rw [← hC c⁻¹]
      exact isAlgebraic_mul_of_isAlgebraic (isAlgebraic_algebraMap (Polynomial.C c⁻¹)) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1
  · rw [← hC c]
    exact isAlgebraic_mul_of_isAlgebraic (isAlgebraic_algebraMap (Polynomial.C c)) hf

end RescaleAlgebraic

/-! ### Part 3: Eisenstein's theorem via Hasse–Taylor reduction and Lax–Cauchy majorants -/

section EisensteinTheorem

private theorem exists_pos_nat_C_mul_family {ι : Type*} [Finite ι] (p : ι → ℚ[X]) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i : ι, ∃ q : ℤ[X],
      Polynomial.C (M : ℚ) * p i = q.map (Int.castRingHom ℚ) := by
  classical
  cases nonempty_fintype ι
  choose m hm q hq using fun i ↦ exists_pos_nat_C_mul_eq_map_intCast (p i)
  refine ⟨∏ i : ι, m i, Finset.one_le_prod fun i _ ↦ hm i, fun i ↦ ?_⟩
  let k : ℕ := ∏ j ∈ Finset.univ.erase i, m j
  have hM : ∏ j : ι, m j = k * m i :=
    (Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)).symm.trans (Nat.mul_comm _ _)
  refine ⟨Polynomial.C (k : ℤ) * q i, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, ← hq i, hM]
  push_cast
  rw [Polynomial.C_mul, mul_assoc]

private theorem exists_int_poly_annihilator {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    ∃ P : Polynomial ℤ[X],
      let P_Q := P.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
      P ≠ 0 ∧ Polynomial.aeval f P_Q = 0 ∧ Polynomial.aeval f P_Q.derivative ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ Q : (ℚ[X])[X], Q ≠ 0 ∧ Q.natDegree = d ∧ Polynomial.aeval f Q = 0 := by
    obtain ⟨Q, hQ, hev⟩ := hf
    exact ⟨Q.natDegree, Q, hQ, rfl, hev⟩
  set d₀ : ℕ := Nat.find hex
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_ev⟩ := Nat.find_spec hex
  have hd₀_ne : P₀.natDegree ≠ 0 := by
    intro hdeg0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hevC := hP₀_ev
    rw [hC, Polynomial.aeval_C, algebraMap_poly_self] at hevC
    have hc0 : P₀.coeff 0 = 0 := Polynomial.coe_injective ℚ hevC
    exact hP₀_ne (hC.trans (by simp [hc0]))
  have : CharZero ℚ[X] := charZero_of_inj_zero fun n hn ↦ by
    have h0 := congrArg (Polynomial.eval (0 : ℚ)) hn
    simpa using h0
  have hder_ne : P₀.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hd₀_ne
  have hder_lt : P₀.derivative.natDegree < d₀ :=
    (Polynomial.natDegree_derivative_lt hd₀_ne).trans_eq hP₀_deg
  have hder_ev : Polynomial.aeval f P₀.derivative ≠ 0 := fun h0 ↦
    Nat.find_min hex hder_lt ⟨P₀.derivative, hder_ne, rfl, h0⟩
  obtain ⟨M, hM, hfam⟩ :=
    exists_pos_nat_C_mul_family (fun i : Fin (P₀.natDegree + 1) ↦ P₀.coeff i)
  choose q hq using hfam
  let φ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  let P : Polynomial ℤ[X] := ∑ i : Fin (P₀.natDegree + 1), Polynomial.monomial (i : ℕ) (q i)
  have hP_map : P.map φ = Polynomial.C (Polynomial.C (M : ℚ)) * P₀ := by
    ext j : 2
    simp only [P, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_C_mul]
    by_cases hj : j < P₀.natDegree + 1
    · have hfin : ∀ b : Fin (P₀.natDegree + 1), ((b : ℕ) = j) ↔ b = ⟨j, hj⟩ :=
        fun b ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp only [hfin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hq ⟨j, hj⟩).symm
    · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega,
        P₀.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hM_ps_ne : algebraMap ℚ[X] ℚ⟦X⟧ (Polynomial.C (M : ℚ)) ≠ 0 := by
    intro h0
    have h0' := congrArg (constantCoeff (R := ℚ)) h0
    rw [algebraMap_poly_self, Polynomial.coe_C, constantCoeff_C, map_zero, Nat.cast_eq_zero] at h0'
    omega
  refine ⟨P, fun hP0 ↦ ?_, ?_, ?_⟩
  · rw [hP0, Polynomial.map_zero] at hP_map
    have hCM_ne : (Polynomial.C (M : ℚ) : ℚ[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hCM_ne) hP₀_ne) hP_map.symm
  · rw [hP_map, map_mul, Polynomial.aeval_C, hP₀_ev, mul_zero]
  · change Polynomial.aeval f (P.map φ).derivative ≠ 0
    rw [hP_map, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    exact mul_ne_zero hM_ps_ne hder_ev

private theorem exists_eq_X_pow_mul_of_coeff_eq_zero {R : Type*} [Semiring R]
    {p : R[X]} {N : ℕ} (hp : ∀ i < N, p.coeff i = 0) :
    ∃ q : R[X], p = Polynomial.X ^ N * q ∧ ∀ j : ℕ, q.coeff j = p.coeff (N + j) := by
  let q : R[X] := ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (p.coeff (N + j))
  have hq : ∀ j : ℕ, q.coeff j = p.coeff (N + j) := fun j ↦ by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    by_cases hj : j < p.natDegree + 1
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbj)
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hb; omega,
        p.coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨q, AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_), hq⟩
  by_cases hi : i < N
  · rw [hp i hi, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ by omega, hq (i - N),
      Nat.add_sub_of_le (not_lt.mp hi)]

private theorem aeval_taylor_expand {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Polynomial R) (A : R) (y : S) :
    Polynomial.aeval (algebraMap R S A + y) P =
      algebraMap R S (P.eval A) + algebraMap R S (P.derivative.eval A) * y +
        ∑ j ∈ Finset.range P.natDegree,
          algebraMap R S ((Polynomial.hasseDeriv (j + 2) P).eval A) * y ^ (j + 2) := by
  have hcomp : Polynomial.aeval y (Polynomial.taylor A P) =
      Polynomial.aeval (algebraMap R S A + y) P := by
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [add_comm]
  rw [← hcomp]
  have hdeg : (Polynomial.taylor A P).natDegree < P.natDegree + 2 := by
    rw [Polynomial.natDegree_taylor]; omega
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hdeg,
    Finset.sum_range_succ', Finset.sum_range_succ', Polynomial.taylor_coeff_zero,
    Polynomial.taylor_coeff_one, pow_zero, mul_one, pow_one]
  have hsum : (∑ k ∈ Finset.range P.natDegree,
      algebraMap R S ((Polynomial.taylor A P).coeff (k + 1 + 1)) * y ^ (k + 1 + 1)) =
      ∑ j ∈ Finset.range P.natDegree,
        algebraMap R S ((Polynomial.hasseDeriv (j + 2) P).eval A) * y ^ (j + 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.taylor_coeff]
  rw [hsum]; ring

private noncomputable def intPolyToRatSeries (q : ℤ[X]) : ℚ⟦X⟧ :=
  map (Int.castRingHom ℚ) (q : ℤ⟦X⟧)

private theorem coeff_intPolyToRatSeries (q : ℤ[X]) (n : ℕ) :
    coeff n (intPolyToRatSeries q) = (q.coeff n : ℚ) := by
  rw [intPolyToRatSeries, coeff_map, Polynomial.coeff_coe, Int.coe_castRingHom]

private theorem rescale_intCast_intPolyToRatSeries (s : ℤ) (q : ℤ[X]) :
    rescale (s : ℚ) (intPolyToRatSeries q) =
      intPolyToRatSeries (q.comp (Polynomial.C s * Polynomial.X)) := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [intPolyToRatSeries, Polynomial.add_comp, Polynomial.coe_add, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial n a =>
    ext m
    rw [coeff_rescale, coeff_intPolyToRatSeries, Polynomial.monomial_comp, mul_pow,
      ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial,
      coeff_intPolyToRatSeries, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; push_cast; ring
    · simp

private theorem exists_divided_taylor_eq_of_isAlgebraic {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    ∃ (m d : ℕ) (B C_poly : ℚ[X]) (H_poly : Fin d → ℚ[X]),
      B.coeff 0 ≠ 0 ∧
      let w : ℚ⟦X⟧ := mk fun n ↦ coeff (m + 1 + n) f
      algebraMap ℚ[X] ℚ⟦X⟧ C_poly + algebraMap ℚ[X] ℚ⟦X⟧ B * w +
        ∑ j : Fin d, X ^ (m * (j : ℕ) + (j : ℕ) + 1) *
          algebraMap ℚ[X] ℚ⟦X⟧ (H_poly j) * w ^ ((j : ℕ) + 2) = 0 := by
  classical
  obtain ⟨P, _, hP_ev, hP_der_ne⟩ := exists_int_poly_annihilator hf
  set P_Q : (ℚ[X])[X] := P.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
  set h : ℚ⟦X⟧ := Polynomial.aeval f P_Q.derivative
  have hh_ex : ∃ m : ℕ, coeff m h ≠ 0 := by
    by_contra! hall; exact hP_der_ne (PowerSeries.ext hall)
  set m : ℕ := Nat.find hh_ex
  have hm_ne : coeff m h ≠ 0 := Nat.find_spec hh_ex
  have hm_min : ∀ i < m, coeff i h = 0 := fun i hi ↦ not_not.mp (Nat.find_min hh_ex hi)
  let A : ℚ[X] := trunc (m + 1) f
  let w : ℚ⟦X⟧ := mk fun n ↦ coeff (m + 1 + n) f
  have hf_decomp : f = algebraMap ℚ[X] ℚ⟦X⟧ A + X ^ (m + 1) * w := by
    ext i
    rw [map_add, algebraMap_poly_self, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul']
    by_cases hi : i < m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_right_iff.mpr (fun hle ↦ by omega), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_left_iff.mpr (fun hle ↦ by omega), zero_add, coeff_mk,
        Nat.add_sub_of_le (not_lt.mp hi)]
  have hder_congr : ∀ i < m + 1, (P_Q.derivative.eval A).coeff i = coeff i h := fun i hi ↦ by
    have hexp := aeval_taylor_expand P_Q.derivative A (X ^ (m + 1) * w)
    rw [← hf_decomp] at hexp
    have hci := congrArg (coeff i) hexp
    have hy0 : ∀ g : ℚ⟦X⟧, coeff i (X ^ (m + 1) * g) = 0 := fun g ↦ by
      rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ by omega]
    have h1 : coeff i (algebraMap ℚ[X] ℚ⟦X⟧ (P_Q.derivative.derivative.eval A) *
        (X ^ (m + 1) * w)) = 0 := by
      rw [mul_comm, mul_assoc]; exact hy0 _
    have h2 : coeff i (∑ j ∈ Finset.range P_Q.derivative.natDegree,
        algebraMap ℚ[X] ℚ⟦X⟧ ((Polynomial.hasseDeriv (j + 2) P_Q.derivative).eval A) *
          (X ^ (m + 1) * w) ^ (j + 2)) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pow_succ', show algebraMap ℚ[X] ℚ⟦X⟧
          ((Polynomial.hasseDeriv (j + 2) P_Q.derivative).eval A) *
          (X ^ (m + 1) * w * (X ^ (m + 1) * w) ^ (j + 1)) =
          X ^ (m + 1) * (algebraMap ℚ[X] ℚ⟦X⟧
            ((Polynomial.hasseDeriv (j + 2) P_Q.derivative).eval A) *
            w * (X ^ (m + 1) * w) ^ (j + 1)) by ring]
      exact hy0 _
    rw [map_add, map_add, h1, h2, add_zero, add_zero, algebraMap_poly_self,
      Polynomial.coeff_coe] at hci
    exact hci.symm
  obtain ⟨B, hB_eq, hB_coeff⟩ := exists_eq_X_pow_mul_of_coeff_eq_zero (p := P_Q.derivative.eval A)
    (N := m) (fun i hi ↦ (hder_congr i (by omega)).trans (hm_min i hi))
  have hB0_ne : B.coeff 0 ≠ 0 := by
    rw [hB_coeff 0, add_zero, hder_congr m (by omega)]; exact hm_ne
  set d : ℕ := P_Q.natDegree with hd_def
  have hX_alg : algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = (X : ℚ⟦X⟧) := by
    rw [algebraMap_poly_self, Polynomial.coe_X]
  have htaylor0 : algebraMap ℚ[X] ℚ⟦X⟧ (P_Q.eval A) +
      X ^ (2 * m + 1) * (algebraMap ℚ[X] ℚ⟦X⟧ B * w +
        ∑ j ∈ Finset.range d,
          X ^ (m * j + j + 1) *
            algebraMap ℚ[X] ℚ⟦X⟧ ((Polynomial.hasseDeriv (j + 2) P_Q).eval A) *
            w ^ (j + 2)) = 0 := by
    have hexp := aeval_taylor_expand P_Q A (X ^ (m + 1) * w)
    rw [← hf_decomp, hP_ev, ← hd_def, add_assoc] at hexp
    rw [hexp, hB_eq, map_mul, map_pow, hX_alg, mul_add, Finset.mul_sum]
    congr 1
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, show (m + 1) * (j + 2) = (2 * m + 1) + (m * j + j + 1) by ring,
        pow_add]
      ring
  obtain ⟨C_poly, hC_eq, _⟩ := exists_eq_X_pow_mul_of_coeff_eq_zero (p := P_Q.eval A)
    (N := 2 * m + 1) fun i hi ↦ by
      have hci := congrArg (coeff i) htaylor0
      rw [map_add, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun hle ↦ by omega), add_zero,
        map_zero, algebraMap_poly_self, Polynomial.coeff_coe] at hci
      exact hci
  refine ⟨m, d, B, C_poly, fun j ↦ (Polynomial.hasseDeriv ((j : ℕ) + 2) P_Q).eval A, hB0_ne, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range] at htaylor0
  rw [hC_eq, map_mul, map_pow, hX_alg, ← mul_add] at htaylor0
  ext n
  have hn := congrArg (coeff (n + (2 * m + 1))) htaylor0
  rw [coeff_X_pow_mul, map_zero, ← add_assoc] at hn
  rw [map_zero]
  exact hn

private theorem exists_integral_fixed_point_of_isAlgebraic {f : ℚ⟦X⟧}
    (hf : IsAlgebraic ℚ[X] f) :
    ∃ (m d : ℕ) (b₀ : ℤ) (v : ℚ⟦X⟧) (Q_C Q_B : ℤ[X]) (Q_R : Fin d → ℤ[X]),
      b₀ ≠ 0 ∧ coeff 0 v = 0 ∧ Q_B.coeff 0 = 0 ∧
      (∀ n : ℕ, coeff (n + 1) v = (b₀ : ℚ) ^ (2 * n + 1) * coeff (m + 1 + n) f) ∧
      v = intPolyToRatSeries Q_C - intPolyToRatSeries Q_B * v +
        ∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2) := by
  obtain ⟨m, d, B, C_poly, H_poly, hB0_ne, hdiv⟩ :=
    exists_divided_taylor_eq_of_isAlgebraic hf
  let w : ℚ⟦X⟧ := mk fun n ↦ coeff (m + 1 + n) f
  obtain ⟨M, hM, hfam⟩ := exists_pos_nat_C_mul_family
    (Sum.elim (fun b : Bool ↦ if b then B else C_poly) H_poly)
  obtain ⟨B_Z, hB_Z⟩ := hfam (Sum.inl true)
  obtain ⟨C_Z, hC_Z⟩ := hfam (Sum.inl false)
  choose R_Z hR_Z using fun j : Fin d ↦ hfam (Sum.inr j)
  dsimp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at hB_Z hC_Z hR_Z
  obtain ⟨B₁, hB₁_eq, _⟩ := exists_eq_X_pow_mul_of_coeff_eq_zero
    (p := B_Z - Polynomial.C (B_Z.coeff 0)) (N := 1) fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; simp
  set b₀ : ℤ := B_Z.coeff 0
  have hB_Z_decomp : B_Z = Polynomial.C b₀ + Polynomial.X * B₁ := by
    rw [pow_one] at hB₁_eq; exact eq_add_of_sub_eq' hB₁_eq
  have hb₀_ne : b₀ ≠ 0 := by
    intro hb0
    have h0 := congrArg (fun r : ℚ[X] ↦ r.coeff 0) hB_Z
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom] at h0
    rw [show B_Z.coeff 0 = 0 from hb0, Int.cast_zero] at h0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hB0_ne h0
  have hmap_intPoly : ∀ (p : ℚ[X]) (q : ℤ[X]),
      Polynomial.C (M : ℚ) * p = q.map (Int.castRingHom ℚ) →
      C (M : ℚ) * algebraMap ℚ[X] ℚ⟦X⟧ p = intPolyToRatSeries q := fun p q hpq ↦ by
    ext n
    have hn := congrArg (fun r : ℚ[X] ↦ r.coeff n) hpq
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom] at hn
    simpa [coeff_intPolyToRatSeries, algebraMap_poly_self] using hn
  let v : ℚ⟦X⟧ := C (b₀ : ℚ) * X * rescale ((b₀ : ℚ) ^ 2) w
  let Q_B : ℤ[X] := Polynomial.C b₀ * Polynomial.X *
    (B₁.comp (Polynomial.C (b₀ ^ 2) * Polynomial.X))
  let Q_C : ℤ[X] := -(Polynomial.X * (C_Z.comp (Polynomial.C (b₀ ^ 2) * Polynomial.X)))
  let Q_R : Fin d → ℤ[X] := fun j ↦
    -(Polynomial.X ^ (m * (j : ℕ)) * Polynomial.C (b₀ ^ ((2 * m + 1) * (j : ℕ))) *
      ((R_Z j).comp (Polynomial.C (b₀ ^ 2) * Polynomial.X)))
  refine ⟨m, d, b₀, v, Q_C, Q_B, Q_R, hb₀_ne, by simp [v], by simp [Q_B], fun n ↦ ?_, ?_⟩
  · have hv_eq : v = X * (C (b₀ : ℚ) * rescale ((b₀ : ℚ) ^ 2) w) := by simp only [v]; ring
    rw [hv_eq, coeff_succ_X_mul, coeff_C_mul, coeff_rescale, coeff_mk]
    rw [← pow_mul, ← mul_assoc, ← pow_succ', show 2 * n + 1 = n * 2 + 1 by ring]
  · have hM_div := congrArg (fun g : ℚ⟦X⟧ ↦ C (M : ℚ) * g) hdiv
    rw [mul_zero, mul_add, mul_add, ← mul_assoc (C (M : ℚ)), hmap_intPoly C_poly C_Z hC_Z,
      hmap_intPoly B B_Z hB_Z, Finset.mul_sum] at hM_div
    have hres := congrArg (fun g : ℚ⟦X⟧ ↦ X * rescale ((b₀ : ℚ) ^ 2) g) hM_div
    rw [map_zero, mul_zero, map_add, map_add, mul_add, mul_add, map_mul (rescale ((b₀ : ℚ) ^ 2)),
      map_sum, Finset.mul_sum] at hres
    have hC_term : X * rescale ((b₀ : ℚ) ^ 2) (intPolyToRatSeries C_Z) =
        -intPolyToRatSeries Q_C := by
      rw [show ((b₀ : ℚ) ^ 2) = ((b₀ ^ 2 : ℤ) : ℚ) by push_cast; rfl,
        rescale_intCast_intPolyToRatSeries]
      simp [Q_C, intPolyToRatSeries]
    have hB_term : X * (rescale ((b₀ : ℚ) ^ 2) (intPolyToRatSeries B_Z) *
        rescale ((b₀ : ℚ) ^ 2) w) = v + intPolyToRatSeries Q_B * v := by
      rw [show ((b₀ : ℚ) ^ 2) = ((b₀ ^ 2 : ℤ) : ℚ) by push_cast; rfl, hB_Z_decomp]
      simp only [intPolyToRatSeries, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, map_add, map_mul, map_C, map_X, Int.coe_castRingHom, rescale_C,
        rescale_X]
      change X * ((C (b₀ : ℚ) + C ((b₀ ^ 2 : ℤ) : ℚ) * X *
        rescale ((b₀ ^ 2 : ℤ) : ℚ) (intPolyToRatSeries B₁)) *
          rescale ((b₀ ^ 2 : ℤ) : ℚ) w) = _
      rw [rescale_intCast_intPolyToRatSeries]
      simp only [v, Q_B, intPolyToRatSeries, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, map_mul, map_C, map_X, Int.coe_castRingHom]
      push_cast; rw [map_pow]; ring
    have hR_term : ∀ j : Fin d,
        X * rescale ((b₀ : ℚ) ^ 2) (C (M : ℚ) *
          (X ^ (m * (j : ℕ) + (j : ℕ) + 1) * algebraMap ℚ[X] ℚ⟦X⟧ (H_poly j) *
            w ^ ((j : ℕ) + 2))) =
        -intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2) := fun j ↦ by
      have hj_alg : C (M : ℚ) *
          (X ^ (m * (j : ℕ) + (j : ℕ) + 1) * algebraMap ℚ[X] ℚ⟦X⟧ (H_poly j) *
            w ^ ((j : ℕ) + 2)) =
          X ^ (m * (j : ℕ) + (j : ℕ) + 1) * intPolyToRatSeries (R_Z j) *
            w ^ ((j : ℕ) + 2) := by
        rw [← hmap_intPoly _ (R_Z j) (hR_Z j)]; ring
      rw [hj_alg, map_mul, map_mul, map_pow, map_pow, rescale_X,
        show ((b₀ : ℚ) ^ 2) = ((b₀ ^ 2 : ℤ) : ℚ) by push_cast; rfl,
        rescale_intCast_intPolyToRatSeries]
      simp only [Q_R, v, intPolyToRatSeries, Polynomial.coe_neg, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, map_neg, map_mul, map_pow,
        map_X, map_C, Int.coe_castRingHom, neg_neg]
      push_cast
      rw [map_pow C (b₀ : ℚ) 2, mul_pow, mul_pow, mul_pow, ← pow_mul (C (b₀ : ℚ)) 2]
      have hexp_b : 2 * (m * (j : ℕ) + (j : ℕ) + 1) =
          (2 * m + 1) * (j : ℕ) + ((j : ℕ) + 2) := by ring
      have hexp_X : m * (j : ℕ) + (j : ℕ) + 1 + 1 =
          m * (j : ℕ) + ((j : ℕ) + 2) := by ring
      rw [hexp_b, pow_add (C (b₀ : ℚ))]
      calc X * (C (b₀ : ℚ) ^ ((2 * m + 1) * (j : ℕ)) * C (b₀ : ℚ) ^ ((j : ℕ) + 2) *
              X ^ (m * (j : ℕ) + (j : ℕ) + 1) *
              map (Int.castRingHom ℚ) ↑((R_Z j).comp (Polynomial.C b₀ ^ 2 * Polynomial.X)) *
              rescale ((b₀ : ℚ) ^ 2) w ^ ((j : ℕ) + 2))
          = (X * X ^ (m * (j : ℕ) + (j : ℕ) + 1)) *
              (C (b₀ : ℚ) ^ ((2 * m + 1) * (j : ℕ)) * C (b₀ : ℚ) ^ ((j : ℕ) + 2) *
              map (Int.castRingHom ℚ) ↑((R_Z j).comp (Polynomial.C b₀ ^ 2 * Polynomial.X)) *
              rescale ((b₀ : ℚ) ^ 2) w ^ ((j : ℕ) + 2)) := by ring
        _ = X ^ (m * (j : ℕ)) * C (b₀ : ℚ) ^ ((2 * m + 1) * (j : ℕ)) *
              map (Int.castRingHom ℚ) ↑((R_Z j).comp (Polynomial.C b₀ ^ 2 * Polynomial.X)) *
              (C (b₀ : ℚ) ^ ((j : ℕ) + 2) * X ^ ((j : ℕ) + 2) *
                rescale ((b₀ : ℚ) ^ 2) w ^ ((j : ℕ) + 2)) := by
            rw [← pow_succ', hexp_X, pow_add]; ring
    rw [hC_term, hB_term, Finset.sum_congr rfl fun j _ ↦ hR_term j] at hres
    simp only [neg_mul, Finset.sum_neg_distrib] at hres
    linear_combination hres

private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {v : R⟦X⟧}
    (hv0 : coeff 0 v = 0) : ∀ (k r : ℕ), r < k → coeff r (v ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro _ hr; omega
  | succ k ih =>
    intro r hr
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hal : a < r + 1 := Finset.mem_range.mp ha
    by_cases ha0 : a = 0
    · rw [ha0, hv0, zero_mul]
    · rw [ih (r - a) (by omega), mul_zero]

private theorem coeff_pow_mem_intRange_of_lt {v : ℚ⟦X⟧} {n : ℕ}
    (ih : ∀ i < n, coeff i v ∈ (Int.castRingHom ℚ).range) :
    ∀ (k r : ℕ), r < n → coeff r (v ^ k) ∈ (Int.castRingHom ℚ).range := by
  intro k
  induction k with
  | zero =>
    intro r _
    rw [pow_zero, coeff_one]
    split_ifs <;>
      [exact (Int.castRingHom ℚ).range.one_mem; exact (Int.castRingHom ℚ).range.zero_mem]
  | succ k ihk =>
    intro r hr
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Int.castRingHom ℚ).range.sum_mem fun a ha ↦ ?_
    have hal : a < r + 1 := Finset.mem_range.mp ha
    exact (Int.castRingHom ℚ).range.mul_mem (ih a (by omega)) (ihk (r - a) (by omega))

private theorem coeff_pow_succ_succ_mem_intRange_of_le {v : ℚ⟦X⟧} (hv0 : coeff 0 v = 0) {n : ℕ}
    (ih : ∀ i < n, coeff i v ∈ (Int.castRingHom ℚ).range) (k : ℕ) {r : ℕ} (hr : r ≤ n) :
    coeff r (v ^ (k + 2)) ∈ (Int.castRingHom ℚ).range := by
  rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Int.castRingHom ℚ).range.sum_mem fun a ha ↦ ?_
  have hal : a < r + 1 := Finset.mem_range.mp ha
  by_cases ha0 : a = 0
  · rw [ha0, hv0, zero_mul]; exact (Int.castRingHom ℚ).range.zero_mem
  · by_cases hb0 : r - a = 0
    · rw [hb0, coeff_pow_eq_zero_of_lt hv0 (k + 1) 0 (by omega), mul_zero]
      exact (Int.castRingHom ℚ).range.zero_mem
    · exact (Int.castRingHom ℚ).range.mul_mem (ih a (by omega))
        (coeff_pow_mem_intRange_of_lt ih (k + 1) (r - a) (by omega))

private theorem coeff_mem_intRange_of_fixed_point {d : ℕ} {v : ℚ⟦X⟧} {Q_C Q_B : ℤ[X]}
    {Q_R : Fin d → ℤ[X]} (hv0 : coeff 0 v = 0) (hQB0 : Q_B.coeff 0 = 0)
    (hfp : v = intPolyToRatSeries Q_C - intPolyToRatSeries Q_B * v +
      ∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2)) (n : ℕ) :
    coeff n v ∈ (Int.castRingHom ℚ).range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hcn := congrArg (coeff n) hfp
  rw [hcn, map_add, map_sub, coeff_intPolyToRatSeries, map_sum]
  refine (Int.castRingHom ℚ).range.add_mem ((Int.castRingHom ℚ).range.sub_mem ⟨Q_C.coeff n, rfl⟩ ?_)
    ((Int.castRingHom ℚ).range.sum_mem fun j _ ↦ ?_)
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Int.castRingHom ℚ).range.sum_mem fun a ha ↦ ?_
    have hal : a < n + 1 := Finset.mem_range.mp ha
    rw [coeff_intPolyToRatSeries]
    by_cases ha0 : a = 0
    · rw [ha0, hQB0, Int.cast_zero, zero_mul]; exact (Int.castRingHom ℚ).range.zero_mem
    · exact (Int.castRingHom ℚ).range.mul_mem ⟨Q_B.coeff a, rfl⟩ (ih (n - a) (by omega))
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Int.castRingHom ℚ).range.sum_mem fun a ha ↦ ?_
    have hal : a < n + 1 := Finset.mem_range.mp ha
    rw [coeff_intPolyToRatSeries]
    exact (Int.castRingHom ℚ).range.mul_mem ⟨(Q_R j).coeff a, rfl⟩
      (coeff_pow_succ_succ_mem_intRange_of_le hv0 ih (j : ℕ) (by omega))

/-- **Eisenstein's theorem (part (a), Eisenstein boundedness).** Every formal power series
`f : ℚ⟦X⟧` algebraic over `ℚ[X]` is Eisenstein bounded. -/
theorem IsAlgebraic.isEisensteinBounded {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    IsEisensteinBounded f := by
  obtain ⟨m, d, b₀, v, Q_C, Q_B, Q_R, hb₀_ne, hv0, hQB0, hv_coeff, hfp⟩ :=
    exists_integral_fixed_point_of_isAlgebraic hf
  have hv_int : ∀ n : ℕ, coeff n v ∈ (Int.castRingHom ℚ).range :=
    coeff_mem_intRange_of_fixed_point hv0 hQB0 hfp
  set d₀ : ℕ := ∏ i ∈ Finset.range (m + 1), (coeff i f).den with hd₀_def
  have hd₀ : 1 ≤ d₀ := Finset.one_le_prod fun i _ ↦ Nat.succ_le_of_lt (coeff i f).pos
  have hb_pos : 1 ≤ b₀.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hb₀_ne)
  let c : ℕ := d₀ * (b₀.natAbs * b₀.natAbs)
  refine ⟨c, Nat.mul_le_mul hd₀ (Nat.mul_le_mul hb_pos hb_pos), fun i ↦ ?_⟩
  have hb_sq : ((b₀.natAbs * b₀.natAbs : ℕ) : ℚ) = (b₀ : ℚ) ^ 2 := by
    rw [Nat.cast_mul, ← sq, show ((b₀.natAbs : ℕ) : ℚ) = |(b₀ : ℚ)| by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], sq_abs]
  by_cases hi : i < m + 1
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (coeff j f).den) (Finset.mem_range.mpr hi)
    refine ⟨(c : ℤ) ^ i * (k : ℤ) * b₀ ^ 2 * (coeff i f).num, ?_⟩
    have hc_eq : (c : ℚ) * coeff i f =
        (k : ℚ) * (b₀ : ℚ) ^ 2 * ((coeff i f).num : ℚ) := by
      calc (c : ℚ) * coeff i f
          = (d₀ : ℚ) * ((b₀.natAbs * b₀.natAbs : ℕ) : ℚ) * coeff i f := by
            simp only [c, Nat.cast_mul]
        _ = (k : ℚ) * (b₀ : ℚ) ^ 2 * (((coeff i f).den : ℚ) * coeff i f) := by
            rw [hb_sq, hd₀_def, hk]; push_cast; ring
        _ = (k : ℚ) * (b₀ : ℚ) ^ 2 * ((coeff i f).num : ℚ) := by rw [rat_den_mul_eq_intCast]
    rw [pow_succ, mul_assoc, hc_eq]; push_cast; ring
  · set n : ℕ := i - (m + 1)
    have hi_eq : i = m + 1 + n := (Nat.add_sub_of_le (not_lt.mp hi)).symm
    obtain ⟨z, hz⟩ := hv_int (n + 1)
    rw [Int.coe_castRingHom] at hz
    refine ⟨(d₀ : ℤ) ^ (i + 1) * b₀ ^ (2 * m + 3) * z, ?_⟩
    have hzv : (b₀ : ℚ) ^ (2 * n + 1) * coeff i f = (z : ℚ) := by
      rw [hi_eq, ← hv_coeff n, ← hz]
    have hc_pow : (c : ℚ) ^ (i + 1) =
        (d₀ : ℚ) ^ (i + 1) * (b₀ : ℚ) ^ (2 * (i + 1)) := by
      simp only [c, Nat.cast_mul, hb_sq, mul_pow, ← pow_mul]
    have hexp : 2 * (i + 1) = (2 * m + 3) + (2 * n + 1) := by omega
    rw [hc_pow, hexp, pow_add (b₀ : ℚ)]
    calc (d₀ : ℚ) ^ (i + 1) * ((b₀ : ℚ) ^ (2 * m + 3) * (b₀ : ℚ) ^ (2 * n + 1)) * coeff i f
        = (d₀ : ℚ) ^ (i + 1) * (b₀ : ℚ) ^ (2 * m + 3) *
            ((b₀ : ℚ) ^ (2 * n + 1) * coeff i f) := by ring
      _ = (((d₀ : ℤ) ^ (i + 1) * b₀ ^ (2 * m + 3) * z : ℤ) : ℚ) := by
          rw [hzv]; push_cast; rfl

/-- **Eisenstein's theorem (rescaled integer series form).** For any `f : ℚ⟦X⟧` algebraic over
`ℚ[X]`, there exist `c ≥ 1` and `g : ℤ⟦X⟧` such that `C (c : ℚ) * rescale (c : ℚ) f` is the
coefficientwise cast of `g`. -/
theorem exists_pos_C_mul_rescale_eq_map_intCast {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ g : ℤ⟦X⟧, C (c : ℚ) * rescale (c : ℚ) f = map (Int.castRingHom ℚ) g :=
  isEisensteinBounded_iff_exists_C_mul_rescale_eq_map.mp (IsAlgebraic.isEisensteinBounded hf)

/-- **Eisenstein's theorem (explicit coefficient form).** For any `f : ℚ⟦X⟧` algebraic over `ℚ[X]`,
there exists an integer `c ≥ 1` such that `(c : ℚ) ^ (n + 1) * coeff n f` is an integer for every
`n : ℕ`. -/
theorem exists_pos_pow_succ_mul_coeff_eq_intCast {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∃ z : ℤ, (c : ℚ) ^ (n + 1) * coeff n f = (z : ℚ) :=
  IsAlgebraic.isEisensteinBounded hf

/-- **Eisenstein's theorem (part (b), integral constant term refinement).** If `f : ℚ⟦X⟧` is
algebraic over `ℚ[X]` and `constantCoeff f` is an integer, there exists `c ≥ 1` such that
`(c : ℚ) ^ n * coeff n f` is an integer for every `n : ℕ`. -/
theorem exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff {f : ℚ⟦X⟧}
    (hf : IsAlgebraic ℚ[X] f) (h0 : ∃ z₀ : ℤ, constantCoeff f = (z₀ : ℚ)) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∃ z : ℤ, (c : ℚ) ^ n * coeff n f = (z : ℚ) := by
  obtain ⟨z₀, hz₀⟩ := h0
  let f₁ : ℚ⟦X⟧ := mk fun n ↦ coeff (n + 1) f
  have hf_eq : X * f₁ = f + C (-constantCoeff f) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [f₁]
  have hC_alg : IsAlgebraic ℚ[X] (C (-constantCoeff f)) := by
    rw [show C (-constantCoeff f) = algebraMap ℚ[X] ℚ⟦X⟧ (Polynomial.C (-constantCoeff f)) by
      rw [algebraMap_poly_self, Polynomial.coe_C]]
    exact isAlgebraic_algebraMap _
  have hf₁_alg : IsAlgebraic ℚ[X] f₁ :=
    (isAlgebraic_X_mul_iff f₁).mp (hf_eq ▸ isAlgebraic_add_of_isAlgebraic hf hC_alg)
  obtain ⟨c, hc, hz⟩ := IsAlgebraic.isEisensteinBounded hf₁_alg
  refine ⟨c, hc, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨z₀, by simpa using hz₀⟩
  | succ n => simpa [f₁] using hz n

/-- **Eisenstein's theorem (part (b), rescaled integer series form).** If `f : ℚ⟦X⟧` is algebraic
over `ℚ[X]` and `constantCoeff f` is an integer, there exist `c ≥ 1` and `g : ℤ⟦X⟧` such that
`rescale (c : ℚ) f = map (Int.castRingHom ℚ) g`. -/
theorem exists_pos_rescale_eq_map_intCast_of_constantCoeff {f : ℚ⟦X⟧}
    (hf : IsAlgebraic ℚ[X] f) (h0 : ∃ z₀ : ℤ, constantCoeff f = (z₀ : ℚ)) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ g : ℤ⟦X⟧, rescale (c : ℚ) f = map (Int.castRingHom ℚ) g := by
  obtain ⟨c, hc, hz⟩ := exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff hf h0
  choose z hzn using hz
  exact ⟨c, hc, mk z, PowerSeries.ext fun n ↦ by
    rw [coeff_rescale, hzn n, coeff_map, coeff_mk, Int.coe_castRingHom]⟩

/-! #### Part 3(c): Lax–Cauchy majorant inequalities for Archimedean geometric bounds -/

private theorem sum_range_inv_succ_sq_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℚ) / ((j : ℚ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ k =>
    suffices h : ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / ((j : ℚ) + 1) ^ 2 ≤
        2 - 1 / ((k : ℚ) + 1) by
      have hk1 : (0 : ℚ) ≤ 1 / ((k : ℚ) + 1) := by positivity
      linarith
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]; push_cast
      have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      have hk2 : (0 : ℚ) < (k : ℚ) + 1 + 1 := by positivity
      have hstep : 1 / ((k : ℚ) + 1 + 1) ^ 2 ≤
          1 / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 1 + 1) := by
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (pow_pos hk2 2) (mul_pos hk1 hk2)]
        nlinarith
      linarith

private theorem sum_range_inv_sq_mul_le (r : ℕ) :
    ∑ a ∈ Finset.range (r + 1),
      (if 1 ≤ a ∧ 1 ≤ r - a then (1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2) else 0) ≤
        8 / (r : ℚ) ^ 2 := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr_pos : (0 : ℚ) < (r : ℚ) ^ 2 := by positivity
  let f : ℕ → ℚ := fun i ↦ if 1 ≤ i then (1 : ℚ) / (i : ℚ) ^ 2 else 0
  have hf_sum : ∑ i ∈ Finset.range (r + 1), f i ≤ 2 := by
    rw [Finset.sum_range_succ']
    simp only [f, show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.le_add_left 1]
    exact (Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl).trans_le
      (sum_range_inv_succ_sq_le_two r)
  have hrefl : ∑ a ∈ Finset.range (r + 1), f (r - a) = ∑ a ∈ Finset.range (r + 1), f a :=
    Finset.sum_range_reflect f (r + 1)
  have hpt : ∀ a ∈ Finset.range (r + 1),
      (if 1 ≤ a ∧ 1 ≤ r - a then (1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2) else 0) ≤
        2 / (r : ℚ) ^ 2 * (f a + f (r - a)) := fun a ha ↦ by
    have hal : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hab : 1 ≤ a ∧ 1 ≤ r - a
    · obtain ⟨ha1, hb1⟩ := hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb1⟩ h]
      simp only [f, ha1, hb1, ↓reduceIte]
      have ha_pos : (0 : ℚ) < (a : ℚ) ^ 2 := by positivity
      have hb_pos : (0 : ℚ) < ((r - a : ℕ) : ℚ) ^ 2 := by positivity
      rw [div_add_div _ _ ha_pos.ne' hb_pos.ne', one_mul, mul_one, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos ha_pos hb_pos) (mul_pos hr_pos (mul_pos ha_pos hb_pos))]
      have hsum : (a : ℚ) + ((r - a : ℕ) : ℚ) = (r : ℚ) := by exact_mod_cast Nat.add_sub_of_le hal
      have hsq : (r : ℚ) ^ 2 ≤ 2 * (((r - a : ℕ) : ℚ) ^ 2 + (a : ℚ) ^ 2) := by
        rw [← hsum]; nlinarith [sq_nonneg ((a : ℚ) - ((r - a : ℕ) : ℚ))]
      have hab_pos : (0 : ℚ) ≤ (a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2 := by positivity
      nlinarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by dsimp only [f]; split_ifs <;> positivity
      exact mul_nonneg (by positivity) (add_nonneg (hf_nn a) (hf_nn (r - a)))
  calc ∑ a ∈ Finset.range (r + 1),
        (if 1 ≤ a ∧ 1 ≤ r - a then (1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2) else 0)
      ≤ ∑ a ∈ Finset.range (r + 1), 2 / (r : ℚ) ^ 2 * (f a + f (r - a)) := Finset.sum_le_sum hpt
    _ = 2 / (r : ℚ) ^ 2 * ((∑ a ∈ Finset.range (r + 1), f a) +
          ∑ a ∈ Finset.range (r + 1), f (r - a)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 / (r : ℚ) ^ 2 * (2 + 2) := by
        rw [hrefl]; exact mul_le_mul_of_nonneg_left (add_le_add hf_sum hf_sum) (by positivity)
    _ = 8 / (r : ℚ) ^ 2 := by ring

private theorem abs_coeff_mul_lax_cauchy {f g : ℚ⟦X⟧} (hf0 : coeff 0 f = 0)
    (hg0 : coeff 0 g = 0) {C₁ C₂ B : ℚ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 < B) {r : ℕ}
    (hf : ∀ a : ℕ, 1 ≤ a → a < r → |coeff a f| ≤ C₁ * B ^ (a - 1) / (a : ℚ) ^ 2)
    (hg : ∀ b : ℕ, 1 ≤ b → b < r → |coeff b g| ≤ C₂ * B ^ (b - 1) / (b : ℚ) ^ 2) :
    |coeff r (f * g)| ≤ (8 * C₁ * C₂ / B) * B ^ (r - 1) / (r : ℚ) ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ Finset.range (r + 1),
      |coeff a f * coeff (r - a) g| ≤ (C₁ * C₂ / B * B ^ (r - 1)) *
        (if 1 ≤ a ∧ 1 ≤ r - a then
          (1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2) else 0) := fun a ha ↦ by
    have hal : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hab : 1 ≤ a ∧ 1 ≤ r - a
    · obtain ⟨ha1, hb1⟩ := hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb1⟩ h, abs_mul]
      have hpow : B ^ (a - 1) * B ^ (r - a - 1) = B ^ (r - 1) / B := by
        rw [← pow_add, show a - 1 + (r - a - 1) = r - 2 by omega,
          eq_div_iff hB.ne', ← pow_succ, show r - 2 + 1 = r - 1 by omega]
      calc |coeff a f| * |coeff (r - a) g|
          ≤ (C₁ * B ^ (a - 1) / (a : ℚ) ^ 2) *
              (C₂ * B ^ (r - a - 1) / ((r - a : ℕ) : ℚ) ^ 2) :=
            mul_le_mul (hf a ha1 (by omega)) (hg (r - a) hb1 (by omega))
              (abs_nonneg _) (by positivity)
        _ = C₁ * C₂ * (B ^ (a - 1) * B ^ (r - a - 1)) *
              ((1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2)) := by ring
        _ = (C₁ * C₂ / B * B ^ (r - 1)) *
              ((1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2)) := by rw [hpow]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, mul_zero]
      rcases eq_or_ne a 0 with ha0 | ha0
      · rw [ha0, hf0, zero_mul, abs_zero]
      · rw [show r - a = 0 by omega, hg0, mul_zero, abs_zero]
  calc ∑ a ∈ Finset.range (r + 1), |coeff a f * coeff (r - a) g|
      ≤ (C₁ * C₂ / B * B ^ (r - 1)) * ∑ a ∈ Finset.range (r + 1),
          (if 1 ≤ a ∧ 1 ≤ r - a then
            (1 : ℚ) / ((a : ℚ) ^ 2 * ((r - a : ℕ) : ℚ) ^ 2) else 0) :=
        (Finset.sum_le_sum hterm).trans (Finset.mul_sum _ _ _).symm.le
    _ ≤ (C₁ * C₂ / B * B ^ (r - 1)) * (8 / (r : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_sq_mul_le r) (by positivity)
    _ = (8 * C₁ * C₂ / B) * B ^ (r - 1) / (r : ℚ) ^ 2 := by ring

private theorem abs_coeff_pow_succ_succ_le {v : ℚ⟦X⟧} (hv0 : coeff 0 v = 0)
    {M B n : ℕ} (hM : 1 ≤ M) (hBM : 8 * M ≤ B)
    (ih : ∀ i : ℕ, 1 ≤ i → i < n → |coeff i v| ≤ (M : ℚ) * (B : ℚ) ^ (i - 1) / (i : ℚ) ^ 2) :
    ∀ (k r : ℕ), r ≤ n →
      |coeff r (v ^ (k + 2))| ≤
        (8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (r - 1) / (r : ℚ) ^ 2 := by
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℚ) < (B : ℚ) := by positivity
  intro k
  induction k with
  | zero =>
    intro r hr
    rw [sq]
    simpa [sq, mul_assoc] using abs_coeff_mul_lax_cauchy hv0 hv0 (by positivity) (by positivity)
      hB_pos (fun a ha1 har ↦ ih a ha1 (har.trans_le hr))
      (fun b hb1 hbr ↦ ih b hb1 (hbr.trans_le hr))
  | succ k ihk =>
    intro r hr
    rw [pow_succ']
    have h8MB : 8 * (M : ℚ) / (B : ℚ) ≤ 1 := (div_le_one hB_pos).mpr (by exact_mod_cast hBM)
    have hconv := abs_coeff_mul_lax_cauchy hv0
      (coeff_pow_eq_zero_of_lt hv0 (k + 2) 0 (by omega))
      (by positivity) (by positivity) hB_pos
      (fun a ha1 har ↦ ih a ha1 (har.trans_le hr))
      (fun b _ hbr ↦ ihk b (hbr.le.trans hr))
    refine hconv.trans ?_
    calc (8 * (M : ℚ) * (8 * (M : ℚ) ^ 2 / (B : ℚ)) / (B : ℚ)) *
            (B : ℚ) ^ (r - 1) / (r : ℚ) ^ 2
        = (8 * (M : ℚ) / (B : ℚ)) *
            ((8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (r - 1) / (r : ℚ) ^ 2) := by ring
      _ ≤ 1 * ((8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (r - 1) / (r : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right h8MB (by positivity)
      _ = (8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (r - 1) / (r : ℚ) ^ 2 := one_mul _

private theorem sum_range_abs_poly_le (q : ℤ[X]) {D n : ℕ} (hqD : q.natDegree ≤ D)
    {C_val : ℚ} (hC_nonneg : 0 ≤ C_val) {g : ℕ → ℚ}
    (hg : ∀ a : ℕ, a ≤ n → a ≤ D → |(q.coeff a : ℚ) * g (n - a)| ≤ |(q.coeff a : ℚ)| * C_val) :
    |∑ a ∈ Finset.range (n + 1), (q.coeff a : ℚ) * g (n - a)| ≤
      (∑ a ∈ Finset.range (D + 1), |(q.coeff a : ℚ)|) * C_val := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  by_cases hnD : n ≤ D
  · have h1 : ∑ a ∈ Finset.range (n + 1), |(q.coeff a : ℚ) * g (n - a)| ≤
        ∑ a ∈ Finset.range (n + 1), |(q.coeff a : ℚ)| * C_val :=
      Finset.sum_le_sum fun a ha ↦ by
        have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact hg a han (han.trans hnD)
    have h2 : ∑ a ∈ Finset.range (n + 1), |(q.coeff a : ℚ)| * C_val ≤
        ∑ a ∈ Finset.range (D + 1), |(q.coeff a : ℚ)| * C_val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hC_nonneg
    exact (h1.trans h2).trans (Finset.sum_mul _ _ _).symm.le
  · have hsub : ∑ a ∈ Finset.range (n + 1), |(q.coeff a : ℚ) * g (n - a)| =
        ∑ a ∈ Finset.range (D + 1), |(q.coeff a : ℚ) * g (n - a)| :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ haD ↦ by
        have hgt : D < a := by have := mt Finset.mem_range.mpr haD; omega
        rw [q.coeff_eq_zero_of_natDegree_lt (hqD.trans_lt hgt), Int.cast_zero, zero_mul,
          abs_zero]).symm
    rw [hsub]
    exact (Finset.sum_le_sum fun a ha ↦ by
      have haD : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact hg a (by omega) haD).trans (Finset.sum_mul _ _ _).symm.le

private theorem lax_cauchy_step {d D H M B n : ℕ} {v : ℚ⟦X⟧} {Q_C Q_B : ℤ[X]}
    {Q_R : Fin d → ℤ[X]} (hv0 : coeff 0 v = 0) (hQB0 : Q_B.coeff 0 = 0)
    (hQC_deg : Q_C.natDegree ≤ D) (hQB_deg : Q_B.natDegree ≤ D)
    (hQR_deg : ∀ j : Fin d, (Q_R j).natDegree ≤ D)
    (hM_eq : M = 3 * H * D ^ 2) (hB_eq : B = 24 * H * M * (D + 1) ^ 2)
    (hM1 : 1 ≤ M) (hB1 : 1 ≤ B) (hBM : 8 * M ≤ B)
    (hQC_H : ∑ a ∈ Finset.range (D + 1), |(Q_C.coeff a : ℚ)| ≤ (H : ℚ))
    (hQB_H : ∑ a ∈ Finset.range (D + 1), |(Q_B.coeff a : ℚ)| ≤ (H : ℚ))
    (hQR_H : ∑ j : Fin d, ∑ a ∈ Finset.range (D + 1), |((Q_R j).coeff a : ℚ)| ≤ (H : ℚ))
    (hfp : v = intPolyToRatSeries Q_C - intPolyToRatSeries Q_B * v +
      ∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2))
    (hn1 : 1 ≤ n)
    (ih : ∀ m < n, 1 ≤ m → |coeff m v| ≤ (M : ℚ) * (B : ℚ) ^ (m - 1) / (m : ℚ) ^ 2) :
    |coeff n v| ≤ (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hB_pos : (0 : ℚ) < (B : ℚ) := by positivity
  have h1 : |coeff n (intPolyToRatSeries Q_C)| ≤
      (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 / 3 := by
    rw [coeff_intPolyToRatSeries]
    by_cases hnD : D < n
    · rw [Q_C.coeff_eq_zero_of_natDegree_lt (hQC_deg.trans_lt hnD), Int.cast_zero, abs_zero]
      positivity
    · have hc_le_H : |(Q_C.coeff n : ℚ)| ≤ (H : ℚ) :=
        (Finset.single_le_sum (fun a _ ↦ abs_nonneg (Q_C.coeff a : ℚ))
          (Finset.mem_range.mpr (by omega))).trans hQC_H
      rw [div_div, le_div_iff₀ (by positivity)]
      have hnD_q : (n : ℚ) ^ 2 ≤ (D : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ n) (by exact_mod_cast not_lt.mp hnD) 2
      have hB_pow : (1 : ℚ) ≤ (B : ℚ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast hB1)
      calc |(Q_C.coeff n : ℚ)| * ((n : ℚ) ^ 2 * 3)
          ≤ (H : ℚ) * ((D : ℚ) ^ 2 * 3) :=
            mul_le_mul hc_le_H (by linarith) (by positivity) (by positivity)
        _ = (M : ℚ) * 1 := by rw [hM_eq]; push_cast; ring
        _ ≤ (M : ℚ) * (B : ℚ) ^ (n - 1) := mul_le_mul_of_nonneg_left hB_pow (by positivity)
  have hinv_transfer : ∀ a b : ℕ, a + b = n → a ≤ D → 1 ≤ b →
      (1 : ℚ) / (b : ℚ) ^ 2 ≤ ((D : ℚ) + 1) ^ 2 / (n : ℚ) ^ 2 := fun a b hab ha hb ↦ by
    have hb_pos : (0 : ℚ) < (b : ℚ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hb_pos hn_pos, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ n) (by
      have hnat : n ≤ (D + 1) * b := by nlinarith
      exact_mod_cast hnat) 2
  have h2 : |coeff n (intPolyToRatSeries Q_B * v)| ≤
      (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 / 3 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_intPolyToRatSeries]
    let C₂ : ℚ := (((D : ℚ) + 1) ^ 2 / (B : ℚ)) *
      ((M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2)
    have hsum2 := sum_range_abs_poly_le Q_B hQB_deg (C_val := C₂) (by positivity)
      (g := fun b ↦ coeff b v) fun a han haD ↦ by
        rcases eq_or_ne a 0 with ha0 | ha0
        · rw [ha0, hQB0, Int.cast_zero, zero_mul, abs_zero, zero_mul]
        · rcases eq_or_ne (n - a) 0 with hb0 | hb0
          · rw [hb0, hv0, mul_zero, abs_zero]; positivity
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb1 : 1 ≤ n - a := by omega
            have hib := ih (n - a) (by omega) hb1
            have hB_step : (B : ℚ) ^ (n - a - 1) ≤ (B : ℚ) ^ (n - 1) / (B : ℚ) := by
              rw [le_div_iff₀ hB_pos, ← pow_succ]
              exact pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
            have htr := hinv_transfer a (n - a) (Nat.add_sub_of_le han) haD hb1
            calc |coeff (n - a) v|
                ≤ (M : ℚ) * (B : ℚ) ^ (n - a - 1) * ((1 : ℚ) / ((n - a : ℕ) : ℚ) ^ 2) := by
                  simpa [div_eq_mul_inv] using hib
              _ ≤ (M : ℚ) * ((B : ℚ) ^ (n - 1) / (B : ℚ)) * (((D : ℚ) + 1) ^ 2 / (n : ℚ) ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hB_step (by positivity)) htr
                    (by positivity) (by positivity)
              _ = C₂ := by simp only [C₂]; ring
    have hHB : (H : ℚ) * (((D : ℚ) + 1) ^ 2 / (B : ℚ)) ≤ 1 / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ hB_pos (by norm_num)]
      have : H * (D + 1) ^ 2 * 3 ≤ 1 * B := by
        calc H * (D + 1) ^ 2 * 3 = 3 * (H * (D + 1) ^ 2) := by ring
          _ ≤ 24 * M * (H * (D + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 1 * B := by rw [hB_eq]; ring
      exact_mod_cast this
    calc |∑ a ∈ Finset.range (n + 1), (Q_B.coeff a : ℚ) * coeff (n - a) v|
        ≤ (H : ℚ) * C₂ := hsum2.trans (mul_le_mul_of_nonneg_right hQB_H (by positivity))
      _ = ((H : ℚ) * (((D : ℚ) + 1) ^ 2 / (B : ℚ))) *
            ((M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2) := by simp only [C₂]; ring
      _ ≤ (1 / 3) * ((M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hHB (by positivity)
      _ = (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 / 3 := by ring
  have h3 : |coeff n (∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2))| ≤
      (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 / 3 := by
    rw [map_sum]
    let C₃ : ℚ := (8 * (M : ℚ) * ((D : ℚ) + 1) ^ 2 / (B : ℚ)) *
      ((M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2)
    have hj_le : ∀ j : Fin d,
        |coeff n (intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2))| ≤
          (∑ a ∈ Finset.range (D + 1), |((Q_R j).coeff a : ℚ)|) * C₃ := fun j ↦ by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [coeff_intPolyToRatSeries]
      exact sum_range_abs_poly_le (Q_R j) (hQR_deg j) (C_val := C₃) (by positivity)
        (g := fun b ↦ coeff b (v ^ ((j : ℕ) + 2))) fun a han haD ↦ by
          by_cases hbk : n - a < (j : ℕ) + 2
          · rw [coeff_pow_eq_zero_of_lt hv0 ((j : ℕ) + 2) (n - a) hbk, mul_zero, abs_zero]
            positivity
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb1 : 1 ≤ n - a := by omega
            have hconv := abs_coeff_pow_succ_succ_le hv0 hM1 hBM
              (fun i hi1 hin ↦ ih i hin hi1) (j : ℕ) (n - a) (by omega)
            have hB_mono : (B : ℚ) ^ (n - a - 1) ≤ (B : ℚ) ^ (n - 1) :=
              pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
            have htr := hinv_transfer a (n - a) (Nat.add_sub_of_le han) haD hb1
            calc |coeff (n - a) (v ^ ((j : ℕ) + 2))|
                ≤ (8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (n - a - 1) *
                    ((1 : ℚ) / ((n - a : ℕ) : ℚ) ^ 2) := by simpa [div_eq_mul_inv] using hconv
              _ ≤ (8 * (M : ℚ) ^ 2 / (B : ℚ)) * (B : ℚ) ^ (n - 1) *
                    (((D : ℚ) + 1) ^ 2 / (n : ℚ) ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hB_mono (by positivity)) htr
                    (by positivity) (by positivity)
              _ = C₃ := by simp only [C₃]; ring
    have hsum3 : |∑ j : Fin d, coeff n (intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2))| ≤
        (H : ℚ) * C₃ :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hj_le j)).trans
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hQR_H (by positivity)))
    have hHBM : (H : ℚ) * (8 * (M : ℚ) * ((D : ℚ) + 1) ^ 2 / (B : ℚ)) = 1 / 3 := by
      rw [mul_div_assoc', div_eq_div_iff hB_pos.ne' (by norm_num), hB_eq]; push_cast; ring
    calc |∑ j : Fin d, coeff n (intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2))|
        ≤ ((H : ℚ) * (8 * (M : ℚ) * ((D : ℚ) + 1) ^ 2 / (B : ℚ))) *
            ((M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2) := by
          simpa only [C₃, mul_assoc] using hsum3
      _ = (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 / 3 := by rw [hHBM]; ring
  have hcn := congrArg (coeff n) hfp
  rw [hcn, map_add, map_sub]
  have htri1 := abs_add_le
    (coeff n (intPolyToRatSeries Q_C) - coeff n (intPolyToRatSeries Q_B * v))
    (coeff n (∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2)))
  have htri2 := abs_sub (coeff n (intPolyToRatSeries Q_C))
    (coeff n (intPolyToRatSeries Q_B * v))
  linarith

private theorem exists_lax_cauchy_bound_of_fixed_point {d : ℕ} {v : ℚ⟦X⟧} {Q_C Q_B : ℤ[X]}
    {Q_R : Fin d → ℤ[X]} (hv0 : coeff 0 v = 0) (hQB0 : Q_B.coeff 0 = 0)
    (hfp : v = intPolyToRatSeries Q_C - intPolyToRatSeries Q_B * v +
      ∑ j : Fin d, intPolyToRatSeries (Q_R j) * v ^ ((j : ℕ) + 2)) :
    ∃ M B : ℕ, 1 ≤ M ∧ 1 ≤ B ∧ ∀ n : ℕ, |coeff (n + 1) v| ≤ (M : ℚ) * (B : ℚ) ^ n := by
  let D : ℕ := max 1 (max (max Q_C.natDegree Q_B.natDegree)
    (Finset.univ.sup fun j : Fin d ↦ (Q_R j).natDegree))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hQC_deg : Q_C.natDegree ≤ D :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hQB_deg : Q_B.natDegree ≤ D :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hQR_deg : ∀ j : Fin d, (Q_R j).natDegree ≤ D := fun j ↦
    (Finset.le_sup (f := fun j : Fin d ↦ (Q_R j).natDegree) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let H : ℕ := 1 + (∑ a ∈ Finset.range (D + 1), (Q_C.coeff a).natAbs) +
    (∑ a ∈ Finset.range (D + 1), (Q_B.coeff a).natAbs) +
    ∑ j : Fin d, ∑ a ∈ Finset.range (D + 1), ((Q_R j).coeff a).natAbs
  have hH1 : 1 ≤ H := by omega
  let M : ℕ := 3 * H * D ^ 2
  have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
  let B : ℕ := 24 * H * M * (D + 1) ^ 2
  have hBM : 8 * M ≤ B := by
    have hHD : 1 ≤ H * (D + 1) ^ 2 := by
      simpa using Nat.mul_le_mul hH1 (show 1 ≤ (D + 1) ^ 2 by nlinarith)
    calc 8 * M ≤ 24 * M * 1 := by omega
      _ ≤ 24 * M * (H * (D + 1) ^ 2) := Nat.mul_le_mul_left _ hHD
      _ = B := by dsimp only [B]; ring
  have hB1 : 1 ≤ B := by omega
  have habs_int : ∀ z : ℤ, |(z : ℚ)| = (z.natAbs : ℚ) := fun z ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hQC_H : ∑ a ∈ Finset.range (D + 1), |(Q_C.coeff a : ℚ)| ≤ (H : ℚ) := by
    simp_rw [habs_int]; exact_mod_cast (by omega : ∑ a ∈ Finset.range (D + 1),
      (Q_C.coeff a).natAbs ≤ H)
  have hQB_H : ∑ a ∈ Finset.range (D + 1), |(Q_B.coeff a : ℚ)| ≤ (H : ℚ) := by
    simp_rw [habs_int]; exact_mod_cast (by omega : ∑ a ∈ Finset.range (D + 1),
      (Q_B.coeff a).natAbs ≤ H)
  have hQR_H : ∑ j : Fin d, ∑ a ∈ Finset.range (D + 1), |((Q_R j).coeff a : ℚ)| ≤ (H : ℚ) := by
    simp_rw [habs_int]; exact_mod_cast (by omega : ∑ j : Fin d, ∑ a ∈ Finset.range (D + 1),
      ((Q_R j).coeff a).natAbs ≤ H)
  have hmain : ∀ n : ℕ, 1 ≤ n →
      |coeff n v| ≤ (M : ℚ) * (B : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    exact fun hn1 ↦ lax_cauchy_step hv0 hQB0 hQC_deg hQB_deg hQR_deg rfl rfl hM1 hB1 hBM
      hQC_H hQB_H hQR_H hfp hn1 ih
  refine ⟨M, B, hM1, hB1, fun n ↦ ?_⟩
  have hn := hmain (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hn
  have hdiv_le : (M : ℚ) * (B : ℚ) ^ n / ((n : ℚ) + 1) ^ 2 ≤ (M : ℚ) * (B : ℚ) ^ n := by
    refine div_le_self (by positivity) ?_
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith
  exact hn.trans (by simpa [Nat.cast_add, Nat.cast_one] using hdiv_le)

/-- **Eisenstein's theorem (part (c), Archimedean geometric coefficient bound).** For every
`f : ℚ⟦X⟧` algebraic over `ℚ[X]`, there exist integers `A ≥ 1` and `B ≥ 1` such that
`|coeff n f| ≤ (A : ℚ) * (B : ℚ) ^ n` for all `n : ℕ`. -/
theorem exists_abs_coeff_le_mul_pow_of_isAlgebraic {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ n : ℕ, |coeff n f| ≤ (A : ℚ) * (B : ℚ) ^ n := by
  obtain ⟨m, d, b₀, v, Q_C, Q_B, Q_R, hb₀_ne, hv0, hQB0, hv_coeff, hfp⟩ :=
    exists_integral_fixed_point_of_isAlgebraic hf
  obtain ⟨M, B, hM1, hB1, hv_bound⟩ := exists_lax_cauchy_bound_of_fixed_point hv0 hQB0 hfp
  obtain ⟨A₀, hA₀⟩ := exists_nat_ge (∑ i ∈ Finset.range (m + 1), |coeff i f|)
  let A : ℕ := max A₀ M
  have hA1 : 1 ≤ A := le_trans hM1 (le_max_right _ _)
  refine ⟨A, B, hA1, hB1, fun i ↦ ?_⟩
  have hB_pow_one : ∀ k : ℕ, (1 : ℚ) ≤ (B : ℚ) ^ k := fun k ↦
    one_le_pow₀ (by exact_mod_cast hB1)
  by_cases hi : i < m + 1
  · have hi_le : |coeff i f| ≤ (A₀ : ℚ) :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (coeff j f))
        (Finset.mem_range.mpr hi)).trans hA₀
    have hA₀_le : (A₀ : ℚ) ≤ (A : ℚ) := by exact_mod_cast le_max_left A₀ M
    exact (hi_le.trans hA₀_le).trans (le_mul_of_one_le_right (by positivity) (hB_pow_one i))
  · set n : ℕ := i - (m + 1)
    have hi_eq : i = m + 1 + n := (Nat.add_sub_of_le (not_lt.mp hi)).symm
    have hb_ge1 : (1 : ℚ) ≤ |(b₀ : ℚ)| ^ (2 * n + 1) := by
      refine one_le_pow₀ ?_
      have hb_abs : 1 ≤ b₀.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hb₀_ne)
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hb_abs
    have hf_le_v : |coeff i f| ≤ |coeff (n + 1) v| := by
      rw [hi_eq, hv_coeff n, abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) hb_ge1
    have hMA : (M : ℚ) ≤ (A : ℚ) := by exact_mod_cast le_max_right A₀ M
    have hB_mono : (B : ℚ) ^ n ≤ (B : ℚ) ^ i :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
    exact (hf_le_v.trans (hv_bound n)).trans
      (mul_le_mul hMA hB_mono (by positivity) (by positivity))

end EisensteinTheorem

/-! ### Part 4: Transcendence of `exp ℚ` and non-vacuity / sharpness witnesses -/

section Witnesses

/-- The formal exponential series `exp ℚ` is not Eisenstein bounded: for any candidate integer
`c ≥ 1`, choosing a prime `p > c` gives `p ∣ p! ∣ c ^ (p + 1)`, hence `p ∣ c`, contradiction. -/
theorem not_isEisensteinBounded_exp : ¬ IsEisensteinBounded (exp ℚ) := by
  rintro ⟨c, hc, hz⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (c + 1)
  obtain ⟨z, hzp⟩ := hz p
  rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div] at hzp
  have hfact_ne : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hmul : ((c ^ (p + 1) : ℕ) : ℚ) = ((z * (p.factorial : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (c : ℚ) ^ (p + 1)
        = (c : ℚ) ^ (p + 1) * (p.factorial : ℚ)⁻¹ * (p.factorial : ℚ) :=
          (inv_mul_cancel_right₀ hfact_ne _).symm
      _ = (z : ℚ) * (p.factorial : ℚ) := by rw [hzp]
  have hint : (c ^ (p + 1) : ℤ) = z * (p.factorial : ℤ) := by exact_mod_cast hmul
  have hdvd_fact : p.factorial ∣ c ^ (p + 1) :=
    Int.ofNat_dvd.mp ⟨z, by rw [mul_comm]; exact_mod_cast hint⟩
  have hp_dvd_pow : p ∣ c ^ (p + 1) :=
    (Nat.dvd_factorial hp_prime.pos le_rfl).trans hdvd_fact
  have hp_le_c : p ≤ c := Nat.le_of_dvd (by omega) (hp_prime.dvd_of_dvd_pow hp_dvd_pow)
  omega

/-- **Transcendence of the formal exponential series.** `exp ℚ ∈ ℚ⟦X⟧` is not algebraic over
`ℚ[X]`. -/
theorem not_isAlgebraic_exp : ¬ IsAlgebraic ℚ[X] (exp ℚ) :=
  fun h ↦ not_isEisensteinBounded_exp (IsAlgebraic.isEisensteinBounded h)

/-- Positive witness: `sqrtOneAddFourQ = (1 + 4 X)^(1/2) ∈ ℚ⟦X⟧` is Eisenstein bounded. -/
theorem isEisensteinBounded_sqrtOneAddFourQ : IsEisensteinBounded sqrtOneAddFourQ :=
  IsAlgebraic.isEisensteinBounded isAlgebraic_sqrtOneAddFourQ

/-- Positive algebraic witness with genuinely non-integer rational coefficients:
`(1 - C (1 / 2 : ℚ) * X)⁻¹ ∈ ℚ⟦X⟧` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_inv_one_sub_half_X :
    IsAlgebraic ℚ[X] (1 - C (1 / 2 : ℚ) * X)⁻¹ := by
  have hpoly : (1 - C (1 / 2 : ℚ) * X : ℚ⟦X⟧) =
      algebraMap ℚ[X] ℚ⟦X⟧ (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
    rw [algebraMap_poly_self, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
  refine isAlgebraic_inv_of_isAlgebraic (k := ℚ) (hpoly ▸ isAlgebraic_algebraMap _) ?_
  simp

/-- Positive non-integer witness: `(1 - C (1 / 2 : ℚ) * X)⁻¹` is Eisenstein bounded by
Eisenstein's theorem. -/
theorem isEisensteinBounded_inv_one_sub_half_X :
    IsEisensteinBounded (1 - C (1 / 2 : ℚ) * X)⁻¹ :=
  IsAlgebraic.isEisensteinBounded isAlgebraic_inv_one_sub_half_X

/-- Non-triviality of the rescaling parameter `c` in Eisenstein's theorem:
`(1 - C (1 / 2 : ℚ) * X)⁻¹` does not have integer coefficients prior to rescaling (`c = 1`
fails). -/
theorem not_exists_map_intCast_eq_inv_one_sub_half_X :
    ¬ ∃ g : ℤ⟦X⟧, map (Int.castRingHom ℚ) g = (1 - C (1 / 2 : ℚ) * X)⁻¹ := by
  rintro ⟨g, hg⟩
  have hmul : (1 - C (1 / 2 : ℚ) * X) * (1 - C (1 / 2 : ℚ) * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [← hg] at hmul
  have hc0 : coeff 0 (map (Int.castRingHom ℚ) g) = 1 := by
    have h0 := congrArg (coeff 0) hmul
    simpa [coeff_mul] using h0
  have hc1 : ((coeff (R := ℤ) 1 g : ℤ) : ℚ) = 1 / 2 := by
    have h1 := congrArg (coeff 1) hmul
    rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one] at h1
    simp [hc0] at h1
    norm_num at h1 ⊢
    linarith
  have hden := congrArg Rat.den hc1
  rw [Rat.den_intCast] at hden
  norm_num at hden

/-- Sharpness witness (positive direction): `superExpSeries = ∑ 2^(n²) Xⁿ` is Eisenstein bounded
(with `c = 1`, as all its coefficients are integers). -/
theorem isEisensteinBounded_superExpSeries : IsEisensteinBounded superExpSeries := by
  refine ⟨1, le_rfl, fun n ↦ ⟨(2 : ℤ) ^ (n ^ 2), ?_⟩⟩
  simp

/-- **Sharpness of Eisenstein's theorem (converse fails).** `superExpSeries = ∑ 2^(n²) Xⁿ` is
Eisenstein bounded yet transcendental over `ℚ[X]` (since it is not D-finite over `ℚ`). -/
theorem not_isAlgebraic_superExpSeries : ¬ IsAlgebraic ℚ[X] superExpSeries :=
  fun h ↦ not_isDFinite_superExpSeries (isDFinite_of_isAlgebraic h)

end Witnesses

end PowerSeries

namespace LaurentSeries

/-- **Transcendence of the formal exponential Laurent series.** `exp ℚ` viewed in `ℚ⸨X⸩` is not
algebraic over `RatFunc ℚ`. -/
theorem not_isAlgebraic_exp :
    ¬ IsAlgebraic (RatFunc ℚ) ((PowerSeries.exp ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  fun h ↦ PowerSeries.not_isAlgebraic_exp (PowerSeries.isAlgebraic_coe_iff.mp h)

/-- `superExpSeries` viewed in `ℚ⸨X⸩` is not algebraic over `RatFunc ℚ`. -/
theorem not_isAlgebraic_superExpSeries :
    ¬ IsAlgebraic (RatFunc ℚ) (PowerSeries.superExpSeries : ℚ⸨X⸩) :=
  fun h ↦ PowerSeries.not_isAlgebraic_superExpSeries (PowerSeries.isAlgebraic_coe_iff.mp h)

end LaurentSeries
