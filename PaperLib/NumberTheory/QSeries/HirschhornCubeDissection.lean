module

public import PaperLib.NumberTheory.ModularForms.EtaQuotient.Dissection
public import PaperLib.NumberTheory.QSeries.JacobiCubeDissection

import Mathlib.Algebra.QuadraticAlgebra.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Eisenstein Cubic Identity and Hirschhorn's Cube Dissection Recurrence

This module develops the Eisenstein-norm cubic identity for Jacobi's cube series $E(X)^3$ and
Hirschhorn's $3$-dissection recurrence for powers of the ratio $u(X) = X f_9^3 / f_1^3$:

1. **Eisenstein cubic pentagonal identity**: over any commutative ring `R`,
   $P(X)^3 E(X^3)^3 = E(X)^{12} + 27 X E(X^3)^{12}$, where $P(X)$ is
   `PowerSeries.jacobiCubeModThreeZero R`.
2. **Cubic dissection ratio `u` and modular parameter `v`**:
   `PowerSeries.jacobiCubeRatio R` ($u = X f_9^3 / f_1^3$) and
   `PowerSeries.jacobiCubeModThreeParam R` ($v = X^3 f_9^{12} / f_3^{12} =
   (X f_3^{12} / f_1^{12})|_{X \mapsto X^3}$), together with the cubic equation
   $u^3 = 27 v u^2 + 9 v u + v$.
3. **Hirschhorn's matrix `(m_{i, j})` and $3$-adic divisibility bounds**:
   `PowerSeries.jacobiCubeDissectCoeff`, vanishing off $j \le i \le 3j$, the explicit
   $3$-adic valuation bound $3^{\max(0, \lfloor (9 j - 3 i - 1)/2 \rfloor)} \mid m_{i, j}$, and
   exact finite expansions for $H_3(u^i)$ and $D_{3,0}(u^i)$.

## Main declarations

* `PowerSeries.jacobiCubeModThreeZero_cube_mul_expand_three_cube`: the cubic identity
  $P(X)^3 E(X^3)^3 = E(X)^{12} + 27 X E(X^3)^{12}$.
* `PowerSeries.jacobiCubeRatio`, `PowerSeries.jacobiCubeRatio_def`,
  `PowerSeries.jacobiCubeRatio_mul_etaFactor_cube`, `PowerSeries.map_jacobiCubeRatio`,
  `PowerSeries.constantCoeff_jacobiCubeRatio`, `PowerSeries.X_dvd_jacobiCubeRatio`.
* `PowerSeries.jacobiCubeModThreeParam`, `PowerSeries.jacobiCubeModThreeParam_def`,
  `PowerSeries.jacobiCubeModThreeParam_eq_expand`,
  `PowerSeries.jacobiCubeModThreeParam_mul_etaFactor_pow`,
  `PowerSeries.map_jacobiCubeModThreeParam`, `PowerSeries.constantCoeff_jacobiCubeModThreeParam`,
  `PowerSeries.X_pow_three_dvd_jacobiCubeModThreeParam`.
* `PowerSeries.jacobiCubeRatio_cubic_eq`, `PowerSeries.huffing_three_jacobiCubeRatio_one`,
  `PowerSeries.huffing_three_jacobiCubeRatio_sq`, `PowerSeries.huffing_three_jacobiCubeRatio_cube`,
  `PowerSeries.huffing_three_jacobiCubeRatio_pow_add_three`.
* `PowerSeries.jacobiCubeDissectCoeff`, `PowerSeries.jacobiCubeDissectCoeff_def`,
  `PowerSeries.jacobiCubeDissectCoeff_zero_left`, `PowerSeries.jacobiCubeDissectCoeff_zero_right`,
  `PowerSeries.jacobiCubeDissectCoeff_gt_three_one`,
  `PowerSeries.jacobiCubeDissectCoeff_gt_three_ge_two`,
  `PowerSeries.jacobiCubeDissectCoeff_eq_zero_of_lt`,
  `PowerSeries.jacobiCubeDissectCoeff_eq_zero_of_three_mul_lt`,
  `PowerSeries.jacobiCubeDissectCoeff_first_five_rows`,
  `PowerSeries.three_pow_dvd_jacobiCubeDissectCoeff`,
  `PowerSeries.huffing_three_jacobiCubeRatio_pow`,
  `PowerSeries.dissect_three_zero_jacobiCubeRatio_pow`.
-/

public section

namespace PowerSeries

open QAnalogue _root_.PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Eisenstein Integer Algebra and Cubic Pentagonal Identity -/

section EisensteinCubic

private abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)

private def omegaE : EisensteinInt := QuadraticAlgebra.omega

private lemma omegaE_sq : omegaE ^ 2 + omegaE + 1 = 0 := by
  have h := QuadraticAlgebra.omega_pow_two_eq_add (R := ℤ) (a := (-1 : ℤ)) (b := (-1 : ℤ))
  change omegaE ^ 2 = (-1 : ℤ) • 1 + (-1 : ℤ) • omegaE at h
  simp only [neg_one_smul] at h
  linear_combination h

private lemma omegaE_cube : omegaE ^ 3 = 1 := by
  have h : omegaE ^ 2 + omegaE + 1 = 0 := omegaE_sq
  linear_combination (omegaE - 1) * h

private lemma omegaE_sq_cube : (omegaE ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm 2, pow_mul, omegaE_cube, one_pow]

private lemma one_add_omegaE_add_omegaE_sq : 1 + omegaE + omegaE ^ 2 = 0 := by
  linear_combination omegaE_sq

private lemma three_nsmul_eq_zero_iff_eisenstein (x : EisensteinInt) :
    3 • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    change 3 * x.re = 0 at hre
    change 3 * x.im = 0 at him
    have hxre : x.re = 0 := by omega
    have hxim : x.im = 0 := by omega
    exact QuadraticAlgebra.ext (by simpa using hxre) (by simpa using hxim)
  · rintro rfl; simp

private lemma intCast_injective_eisenstein :
    Function.Injective (Int.castRingHom EisensteinInt) := by
  intro a b h
  simpa using congrArg QuadraticAlgebra.re h

private lemma rescale_expand_three_of_pow_three {a : EisensteinInt} (ha : a ^ 3 = 1)
    (f : EisensteinInt⟦X⟧) :
    rescale a (expand 3 (NeZero.ne 3) f) = expand 3 (NeZero.ne 3) f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_rescale]
  by_cases hd : 3 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, ha, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) f hd, mul_zero]

private lemma three_nsmul_huffing_three (f : EisensteinInt⟦X⟧) :
    3 • huffing 3 f = f + rescale omegaE f + rescale (omegaE ^ 2) f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_nsmul, map_add, map_add, coeff_rescale, coeff_rescale]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hn | hn | hn
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    simp only [coeff_huffing_mul (NeZero.ne 3), pow_mul, omegaE_cube, omegaE_sq_cube, one_pow,
      one_mul, nsmul_eq_mul]
    ring
  · have hnd : ¬ 3 ∣ n := fun h ↦ by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show (n - 1) % 3 = 0 by omega)
    have hn1 : n = 3 * k + 1 := by omega
    rw [coeff_huffing_of_not_dvd (NeZero.ne 3) hnd, smul_zero, hn1, pow_add, pow_mul, pow_add,
      pow_mul, omegaE_cube, omegaE_sq_cube, one_pow, one_mul, one_mul, pow_one]
    linear_combination -(coeff (3 * k + 1) f) * one_add_omegaE_add_omegaE_sq
  · have hnd : ¬ 3 ∣ n := fun h ↦ by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show (n - 2) % 3 = 0 by omega)
    have hn2 : n = 3 * k + 2 := by omega
    rw [coeff_huffing_of_not_dvd (NeZero.ne 3) hnd, smul_zero, hn2, pow_add, pow_mul, pow_add,
      pow_mul, omegaE_cube, omegaE_sq_cube, one_pow, one_mul, one_mul, ← pow_mul,
      show 2 * 2 = 3 * 1 + 1 by decide, pow_add, pow_mul, omegaE_cube, one_pow, one_mul, pow_one]
    linear_combination -(coeff (3 * k + 2) f) * one_add_omegaE_add_omegaE_sq

private lemma cube_factor_omega {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (a b : R⟦X⟧) :
    (a - C w * b) * (a - C (w ^ 2) * b) * (a - b) = a ^ 3 - b ^ 3 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h1 : C w + C (w ^ 2) + 1 = (0 : R⟦X⟧) := by
    rw [← map_one (C : R →+* R⟦X⟧), ← map_add, ← map_add,
      show w + w ^ 2 + 1 = 0 by linear_combination hw, map_zero]
  have hmul : C w * C (w ^ 2) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← pow_succ', hw3, map_one]
  linear_combination -(a ^ 2 * b - a * b ^ 2) * h1 + (a * b ^ 2 - b ^ 3) * hmul

private lemma one_sub_triple_omega {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (y : R⟦X⟧) : (1 - y) * (1 - C w * y) * (1 - C (w ^ 2) * y) = 1 - y ^ 3 := by
  simpa [mul_comm, mul_assoc, mul_left_comm] using cube_factor_omega hw 1 y

private lemma cube_factor_omegaE (a b : EisensteinInt⟦X⟧) :
    (a - C omegaE * b) * (a - C (omegaE ^ 2) * b) * (a - b) = a ^ 3 - b ^ 3 :=
  cube_factor_omega omegaE_sq a b

private lemma tprod_one_sub_mod_three_triple {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {w : R} (hw : w ^ 2 + w + 1 = 0) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + r))) *
        rescale w (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + r))) *
        rescale (w ^ 2) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + r))) =
      expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + r))) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hwsq3 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2, pow_mul, hw3, one_pow]
  have h_dvd : ∀ c : R, ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - C (c ^ (3 * i + r)) * (X : R⟦X⟧) ^ (3 * i + r)) - 1 :=
    fun c d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)⟩
  have h_m : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (3 * n + r)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      have hdi : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))).multipliable
  have h_res : ∀ c : R,
      rescale c (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + r))) =
        ∏' n : ℕ, (1 - C (c ^ (3 * n + r)) * (X : R⟦X⟧) ^ (3 * n + r)) := fun c ↦ by
    rw [rescale_tprod h_m]
    congr 1; funext n
    rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow]
  have h_w0 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (3 * i + r)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))⟩
  have h_m1 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣
      ((1 - (X : R⟦X⟧) ^ (3 * i + r)) *
        (1 - C (w ^ (3 * i + r)) * (X : R⟦X⟧) ^ (3 * i + r))) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      set y := (X : R⟦X⟧) ^ (3 * i + r)
      have hy : (X : R⟦X⟧) ^ (d + 1) ∣ y := pow_dvd_pow _ (by omega)
      rw [show (1 - y) * (1 - C (w ^ (3 * i + r)) * y) - 1 =
        (-1 - C (w ^ (3 * i + r)) + C (w ^ (3 * i + r)) * y) * y by ring]
      exact dvd_mul_of_dvd_right hy _⟩
  rw [h_res w, h_res (w ^ 2),
    tprod_mul_tprod h_w0 (h_dvd w), tprod_mul_tprod h_m1 (h_dvd (w ^ 2)),
    expand_tprod h_m 3 (NeZero.ne 3)]
  congr 1; funext n
  have ho1 : w ^ (3 * n + r) = w ^ r := by rw [pow_add, pow_mul, hw3, one_pow, one_mul]
  have ho2 : (w ^ 2) ^ (3 * n + r) = (w ^ 2) ^ r := by
    rw [pow_add, pow_mul, hwsq3, one_pow, one_mul]
  rw [ho1, ho2, map_sub, map_one, map_pow (expand 3 (NeZero.ne 3)) X, expand_X]
  rcases hr with rfl | rfl
  · rw [pow_one, pow_one, one_sub_triple_omega hw, ← pow_mul, ← pow_mul]; ring
  · have h22 : (w ^ 2) ^ 2 = w := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, hw3, one_mul, pow_one]
    rw [h22, show (1 - X ^ (3 * n + 2)) * (1 - C (w ^ 2) * X ^ (3 * n + 2)) *
        (1 - C w * X ^ (3 * n + 2)) =
      (1 - X ^ (3 * n + 2)) * (1 - C w * X ^ (3 * n + 2)) *
        (1 - C (w ^ 2) * X ^ (3 * n + 2)) by ring,
      one_sub_triple_omega hw, ← pow_mul, ← pow_mul]; ring

private lemma etaFactor_norm_eisenstein :
    etaFactor EisensteinInt 1 * rescale omegaE (etaFactor EisensteinInt 1) *
        rescale (omegaE ^ 2) (etaFactor EisensteinInt 1) * etaFactor EisensteinInt 9 =
      etaFactor EisensteinInt 3 ^ 4 := by
  let _ : TopologicalSpace EisensteinInt := ⊥
  have _ : DiscreteTopology EisensteinInt := ⟨rfl⟩
  set A₁ : EisensteinInt⟦X⟧ := ∏' n : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 1))
  set A₂ : EisensteinInt⟦X⟧ := ∏' n : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 2))
  have hsplit : A₁ * A₂ * etaFactor EisensteinInt 3 = etaFactor EisensteinInt 1 := by
    simpa only [etaFactor_one, etaFactor_eq_expand (NeZero.ne 3)] using
      tprod_one_sub_mod_three_mul_expand_three (R := EisensteinInt)
  have hA1_prod := tprod_one_sub_mod_three_triple omegaE_sq 1 (Or.inl rfl)
  have hA2_prod := tprod_one_sub_mod_three_triple omegaE_sq 2 (Or.inr rfl)
  have hf3_w1 : rescale omegaE (etaFactor EisensteinInt 3) = etaFactor EisensteinInt 3 := by
    rw [etaFactor_eq_expand (NeZero.ne 3)]
    exact rescale_expand_three_of_pow_three omegaE_cube _
  have hf3_w2 : rescale (omegaE ^ 2) (etaFactor EisensteinInt 3) = etaFactor EisensteinInt 3 := by
    rw [etaFactor_eq_expand (NeZero.ne 3)]
    exact rescale_expand_three_of_pow_three omegaE_sq_cube _
  have h9 : etaFactor EisensteinInt 9 = expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 3) := by
    rw [expand_etaFactor (NeZero.ne 3)]
  have h1_w1 : rescale omegaE (etaFactor EisensteinInt 1) =
      rescale omegaE A₁ * rescale omegaE A₂ * etaFactor EisensteinInt 3 := by
    rw [← hsplit, map_mul, map_mul, hf3_w1]
  have h1_w2 : rescale (omegaE ^ 2) (etaFactor EisensteinInt 1) =
      rescale (omegaE ^ 2) A₁ * rescale (omegaE ^ 2) A₂ * etaFactor EisensteinInt 3 := by
    rw [← hsplit, map_mul, map_mul, hf3_w2]
  have he3_exp :
      expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 1) = etaFactor EisensteinInt 3 := by
    rw [expand_etaFactor (NeZero.ne 3), mul_one]
  calc etaFactor EisensteinInt 1 * rescale omegaE (etaFactor EisensteinInt 1) *
        rescale (omegaE ^ 2) (etaFactor EisensteinInt 1) * etaFactor EisensteinInt 9
      = (A₁ * A₂ * etaFactor EisensteinInt 3) *
          (rescale omegaE A₁ * rescale omegaE A₂ * etaFactor EisensteinInt 3) *
          (rescale (omegaE ^ 2) A₁ * rescale (omegaE ^ 2) A₂ * etaFactor EisensteinInt 3) *
          expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 3) := by
          rw [h1_w1, h1_w2, h9]; nth_rw 1 [← hsplit]
    _ = (A₁ * rescale omegaE A₁ * rescale (omegaE ^ 2) A₁) *
          (A₂ * rescale omegaE A₂ * rescale (omegaE ^ 2) A₂) *
          expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 3) * etaFactor EisensteinInt 3 ^ 3 := by
          ring
    _ = (expand 3 (NeZero.ne 3) A₁ * expand 3 (NeZero.ne 3) A₂ *
          expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 3)) * etaFactor EisensteinInt 3 ^ 3 := by
          rw [hA1_prod, hA2_prod]
    _ = expand 3 (NeZero.ne 3) (A₁ * A₂ * etaFactor EisensteinInt 3) *
          etaFactor EisensteinInt 3 ^ 3 := by simp only [map_mul]
    _ = etaFactor EisensteinInt 3 ^ 4 := by rw [hsplit, he3_exp]; ring

private lemma etaFactor_one_cube_eq_three_dissect (R : Type*) [CommRing R] :
    etaFactor R 1 ^ 3 = expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R) -
      3 • (X * etaFactor R 9 ^ 3) := by
  rw [etaFactor_one, pentagonalSeries_cube_three_dissect R, ← etaFactor_eq_expand (NeZero.ne 9)]

private lemma etaFactor_one_eisenstein_D (j : ℕ) :
    rescale (omegaE ^ j) (etaFactor EisensteinInt 1 ^ 3) =
      expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
        3 * C (omegaE ^ j) * X * etaFactor EisensteinInt 9 ^ 3 := by
  have hd := etaFactor_one_cube_eq_three_dissect EisensteinInt
  have hw : (omegaE ^ j) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm j 3, pow_mul, omegaE_cube, one_pow]
  have hP := rescale_expand_three_of_pow_three hw (jacobiCubeModThreeZero EisensteinInt)
  have hf9 : rescale (omegaE ^ j) (etaFactor EisensteinInt 9) = etaFactor EisensteinInt 9 := by
    rw [← expand_etaFactor (R := EisensteinInt) (NeZero.ne 3) (m := 3)]
    exact rescale_expand_three_of_pow_three hw _
  rw [hd, map_sub, hP, nsmul_eq_mul, map_mul, map_natCast, map_mul, rescale_X,
    map_pow (rescale (omegaE ^ j)), hf9]
  ring

private lemma etaFactor_one_cube_triple_eisenstein :
    etaFactor EisensteinInt 1 ^ 3 * rescale omegaE (etaFactor EisensteinInt 1 ^ 3) *
        rescale (omegaE ^ 2) (etaFactor EisensteinInt 1 ^ 3) =
      expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt ^ 3 -
        27 * X * etaFactor EisensteinInt 3 ^ 9) := by
  have hD0 := etaFactor_one_eisenstein_D 0
  have hD1 := etaFactor_one_eisenstein_D 1
  have hD2 := etaFactor_one_eisenstein_D 2
  simp only [pow_zero, rescale_one, RingHom.id_apply, map_one, mul_one, pow_one] at hD0 hD1 hD2
  rw [hD1, hD2, hD0]
  have hcub := cube_factor_omegaE
    (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt))
    (3 * X * etaFactor EisensteinInt 9 ^ 3)
  calc (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          3 * X * etaFactor EisensteinInt 9 ^ 3) *
        (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          3 * C omegaE * X * etaFactor EisensteinInt 9 ^ 3) *
        (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          3 * C (omegaE ^ 2) * X * etaFactor EisensteinInt 9 ^ 3)
      = (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          C omegaE * (3 * X * etaFactor EisensteinInt 9 ^ 3)) *
        (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          C (omegaE ^ 2) * (3 * X * etaFactor EisensteinInt 9 ^ 3)) *
        (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) -
          3 * X * etaFactor EisensteinInt 9 ^ 3) := by ring
    _ = expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt) ^ 3 -
          (3 * X * etaFactor EisensteinInt 9 ^ 3) ^ 3 := hcub
    _ = expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt ^ 3 -
          27 * X * etaFactor EisensteinInt 3 ^ 9) := by
        rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, expand_X, map_pow,
          expand_etaFactor (NeZero.ne 3)]
        ring

/-- **Eisenstein cubic pentagonal identity**: over any commutative ring `R`,
$P(X)^3 E(X^3)^3 = E(X)^{12} + 27 X E(X^3)^{12}$ in `R⟦X⟧`. -/
theorem jacobiCubeModThreeZero_cube_mul_expand_three_cube (R : Type*) [CommRing R] :
    jacobiCubeModThreeZero R ^ 3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      pentagonalSeries R ^ 12 + 27 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 12 := by
  have hE : jacobiCubeModThreeZero EisensteinInt ^ 3 * etaFactor EisensteinInt 3 ^ 3 =
      etaFactor EisensteinInt 1 ^ 12 + 27 * X * etaFactor EisensteinInt 3 ^ 12 := by
    have hnorm := congrArg (· ^ 3) etaFactor_norm_eisenstein
    have hmul : etaFactor EisensteinInt 1 ^ 3 * rescale omegaE (etaFactor EisensteinInt 1 ^ 3) *
        rescale (omegaE ^ 2) (etaFactor EisensteinInt 1 ^ 3) * etaFactor EisensteinInt 9 ^ 3 =
        etaFactor EisensteinInt 3 ^ 12 := by
      simpa only [mul_pow, ← map_pow, show (4 * 3 : ℕ) = 12 by decide, ← pow_mul] using hnorm
    have h3 : etaFactor EisensteinInt 3 =
        expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 1) := by
      rw [expand_etaFactor (NeZero.ne 3), mul_one]
    rw [etaFactor_one_cube_triple_eisenstein,
      show etaFactor EisensteinInt 9 = expand 3 (NeZero.ne 3) (etaFactor EisensteinInt 3) from
        (expand_etaFactor (NeZero.ne 3) (m := 3)).symm, ← map_pow (expand 3 (NeZero.ne 3)),
      ← map_mul (expand 3 (NeZero.ne 3))] at hmul
    conv_rhs at hmul => rw [h3, ← map_pow (expand 3 (NeZero.ne 3))]
    have hinj := expand_injective (R := EisensteinInt) 3 (NeZero.ne 3) hmul
    linear_combination hinj
  have hZ : jacobiCubeModThreeZero ℤ ^ 3 * etaFactor ℤ 3 ^ 3 =
      etaFactor ℤ 1 ^ 12 + 27 * X * etaFactor ℤ 3 ^ 12 := by
    refine map_injective (Int.castRingHom EisensteinInt) intCast_injective_eisenstein ?_
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_X, map_jacobiCubeModThreeZero,
      map_etaFactor] using hE
  have hR := congrArg (map (Int.castRingHom R)) hZ
  simp only [map_add, map_mul, map_pow, map_ofNat, map_X, map_jacobiCubeModThreeZero,
    map_etaFactor] at hR
  rwa [etaFactor_eq_expand (NeZero.ne 3), etaFactor_one] at hR

end EisensteinCubic

/-! ### Part 2: Cubic Ratio `u` and Modular Parameter `v` -/

section RatioAndParam

/-- Cubic dissection ratio $u(X) = X \frac{f_9^3}{f_1^3} \in R[\![X]\!]$. -/
noncomputable def jacobiCubeRatio (R : Type*) [CommRing R] : R⟦X⟧ :=
  X * etaFactor R 9 ^ 3 * invEtaFactor R 1 ^ 3

/-- Unfolding definition for `PowerSeries.jacobiCubeRatio`. -/
lemma jacobiCubeRatio_def (R : Type*) [CommRing R] :
    jacobiCubeRatio R = X * etaFactor R 9 ^ 3 * invEtaFactor R 1 ^ 3 := (rfl)

/-- Cubic modular parameter $v(X) = X^3 \frac{f_9^{12}}{f_3^{12}} \in R[\![X]\!]$. -/
noncomputable def jacobiCubeModThreeParam (R : Type*) [CommRing R] : R⟦X⟧ :=
  X ^ 3 * etaFactor R 9 ^ 12 * invEtaFactor R 3 ^ 12

/-- Unfolding definition for `PowerSeries.jacobiCubeModThreeParam`. -/
lemma jacobiCubeModThreeParam_def (R : Type*) [CommRing R] :
    jacobiCubeModThreeParam R = X ^ 3 * etaFactor R 9 ^ 12 * invEtaFactor R 3 ^ 12 := (rfl)

section RatioParamAPI
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Denominator-cleared identity $u(X) f_1^3 = X f_9^3$. -/
theorem jacobiCubeRatio_mul_etaFactor_cube :
    jacobiCubeRatio R * etaFactor R 1 ^ 3 = X * etaFactor R 9 ^ 3 := by
  rw [jacobiCubeRatio_def, mul_assoc, invEtaFactor_pow_mul_etaFactor_pow, mul_one]

@[simp, grind =] lemma map_jacobiCubeRatio (φ : R →+* S) :
    map φ (jacobiCubeRatio R) = jacobiCubeRatio S := by
  simp [jacobiCubeRatio_def]

@[simp, grind =] lemma constantCoeff_jacobiCubeRatio :
    constantCoeff (jacobiCubeRatio R) = 0 := by
  simp [jacobiCubeRatio_def]

/-- `X` divides `PowerSeries.jacobiCubeRatio R`. -/
theorem X_dvd_jacobiCubeRatio : (X : R⟦X⟧) ∣ jacobiCubeRatio R := by
  rw [jacobiCubeRatio_def, mul_assoc]
  exact dvd_mul_right _ _

/-- Expansion characterization $v(X) = \bigl(X f_3^{12} / f_1^{12}\bigr)|_{X \mapsto X^3}$. -/
theorem jacobiCubeModThreeParam_eq_expand :
    jacobiCubeModThreeParam R =
      expand 3 (NeZero.ne 3) (X * etaFactor R 3 ^ 12 * invEtaFactor R 1 ^ 12) := by
  rw [jacobiCubeModThreeParam_def, map_mul, map_mul, map_pow, map_pow, expand_X,
    expand_etaFactor (NeZero.ne 3), expand_invEtaFactor (NeZero.ne 3)]

/-- Denominator-cleared identity $v(X) f_3^{12} = X^3 f_9^{12}$. -/
theorem jacobiCubeModThreeParam_mul_etaFactor_pow :
    jacobiCubeModThreeParam R * etaFactor R 3 ^ 12 = X ^ 3 * etaFactor R 9 ^ 12 := by
  rw [jacobiCubeModThreeParam_def, mul_assoc, invEtaFactor_pow_mul_etaFactor_pow, mul_one]

@[simp, grind =] lemma map_jacobiCubeModThreeParam (φ : R →+* S) :
    map φ (jacobiCubeModThreeParam R) = jacobiCubeModThreeParam S := by
  simp [jacobiCubeModThreeParam_def]

@[simp, grind =] lemma constantCoeff_jacobiCubeModThreeParam :
    constantCoeff (jacobiCubeModThreeParam R) = 0 := by
  simp [jacobiCubeModThreeParam_def]

/-- `X ^ 3` divides `PowerSeries.jacobiCubeModThreeParam R`. -/
theorem X_pow_three_dvd_jacobiCubeModThreeParam :
    (X : R⟦X⟧) ^ 3 ∣ jacobiCubeModThreeParam R := by
  rw [jacobiCubeModThreeParam_def, mul_assoc]
  exact dvd_mul_right _ _

end RatioParamAPI

/-- **Hirschhorn's cubic relation**: over any commutative ring `R`, $u^3 = 27 v u^2 + 9 v u + v$. -/
theorem jacobiCubeRatio_cubic_eq (R : Type*) [CommRing R] :
    jacobiCubeRatio R ^ 3 =
      27 * jacobiCubeModThreeParam R * jacobiCubeRatio R ^ 2 +
        9 * jacobiCubeModThreeParam R * jacobiCubeRatio R +
        jacobiCubeModThreeParam R := by
  set u := jacobiCubeRatio R
  set v := jacobiCubeModThreeParam R
  set f1 := etaFactor R 1
  set f3 := etaFactor R 3
  set f9 := etaFactor R 9
  set P3 := expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R)
  have hu : u * f1 ^ 3 = X * f9 ^ 3 := jacobiCubeRatio_mul_etaFactor_cube
  have hv : v * f3 ^ 12 = X ^ 3 * f9 ^ 12 := jacobiCubeModThreeParam_mul_etaFactor_pow
  have hP3 : P3 = f1 ^ 3 + 3 * (X * f9 ^ 3) := by
    have hd := etaFactor_one_cube_eq_three_dissect R
    dsimp only [P3, f1, f9]
    rw [nsmul_eq_mul] at hd
    linear_combination -hd
  have hP3_u : P3 = (1 + 3 * u) * f1 ^ 3 := by
    rw [hP3, ← hu]; ring
  have hnorm3 : P3 ^ 3 * f9 ^ 3 = f3 ^ 12 + 27 * X ^ 3 * f9 ^ 12 := by
    have h := congrArg (expand 3 (NeZero.ne 3))
      (jacobiCubeModThreeZero_cube_mul_expand_three_cube R)
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X] at h
    rw [← etaFactor_one (R := R), expand_etaFactor (NeZero.ne 3),
      expand_etaFactor (NeZero.ne 3)] at h
    simpa only [P3, f3, f9, mul_assoc] using h
  have hclear : (v * (1 + 3 * u) ^ 3 - u ^ 3 * (1 + 27 * v)) * (f1 ^ 9 * f3 ^ 12) = 0 := by
    calc (v * (1 + 3 * u) ^ 3 - u ^ 3 * (1 + 27 * v)) * (f1 ^ 9 * f3 ^ 12)
        = v * f3 ^ 12 * ((1 + 3 * u) * f1 ^ 3) ^ 3 -
            (u * f1 ^ 3) ^ 3 * (f3 ^ 12 + 27 * (v * f3 ^ 12)) := by ring
      _ = (X ^ 3 * f9 ^ 12) * P3 ^ 3 - (X * f9 ^ 3) ^ 3 * (f3 ^ 12 + 27 * X ^ 3 * f9 ^ 12) := by
          rw [hv, hP3_u, hu]; ring
      _ = X ^ 3 * f9 ^ 9 * (P3 ^ 3 * f9 ^ 3 - (f3 ^ 12 + 27 * X ^ 3 * f9 ^ 12)) := by ring
      _ = 0 := by rw [hnorm3, sub_self, mul_zero]
  have hunit : IsUnit (f1 ^ 9 * f3 ^ 12) :=
    ((isUnit_etaFactor R 1).pow 9).mul ((isUnit_etaFactor R 3).pow 12)
  have hrel : v * (1 + 3 * u) ^ 3 - u ^ 3 * (1 + 27 * v) = 0 :=
    hunit.mul_left_eq_zero.mp hclear
  linear_combination -hrel

end RatioAndParam

/-! ### Part 3: Huffing of `u^i` and Hirschhorn's Matrix `(m_{i, j})` -/

section HuffingAndMatrix

private lemma base_huffing_eisenstein :
    huffing 3 (jacobiCubeRatio EisensteinInt) = 9 * jacobiCubeModThreeParam EisensteinInt ∧
      huffing 3 (jacobiCubeRatio EisensteinInt ^ 2) =
        6 * jacobiCubeModThreeParam EisensteinInt +
          243 * jacobiCubeModThreeParam EisensteinInt ^ 2 := by
  set u := jacobiCubeRatio EisensteinInt
  set v := jacobiCubeModThreeParam EisensteinInt
  set u0 := u
  set u1 := rescale omegaE u
  set u2 := rescale (omegaE ^ 2) u
  set P3 := expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero EisensteinInt)
  set B := X * etaFactor EisensteinInt 9 ^ 3
  set f3 := etaFactor EisensteinInt 3
  set f9 := etaFactor EisensteinInt 9
  set D0 := etaFactor EisensteinInt 1 ^ 3
  set D1 := rescale omegaE (etaFactor EisensteinInt 1 ^ 3)
  set D2 := rescale (omegaE ^ 2) (etaFactor EisensteinInt 1 ^ 3)
  have hD0 : D0 = P3 - 3 * B := by
    have h := etaFactor_one_eisenstein_D 0
    simp only [pow_zero, rescale_one, RingHom.id_apply, map_one, mul_one] at h
    simpa only [D0, P3, B, mul_assoc] using h
  have hD1 : D1 = P3 - 3 * C omegaE * B := by
    have h := etaFactor_one_eisenstein_D 1
    simp only [pow_one] at h
    simpa only [D1, P3, B, mul_assoc] using h
  have hD2 : D2 = P3 - 3 * C (omegaE ^ 2) * B := by
    simpa only [D2, P3, B, mul_assoc] using etaFactor_one_eisenstein_D 2
  have hu0 : u0 * D0 = B := jacobiCubeRatio_mul_etaFactor_cube
  have hu_res : ∀ c : EisensteinInt, c ^ 3 = 1 →
      rescale c u * rescale c D0 = C c * B := fun c hc ↦ by
    have h := congrArg (rescale c) (jacobiCubeRatio_mul_etaFactor_cube (R := EisensteinInt))
    have hf9 : rescale c (etaFactor EisensteinInt 9) = etaFactor EisensteinInt 9 := by
      rw [← expand_etaFactor (R := EisensteinInt) (NeZero.ne 3) (m := 3)]
      exact rescale_expand_three_of_pow_three hc _
    have hp9 : rescale c (etaFactor EisensteinInt 9 ^ 3) = etaFactor EisensteinInt 9 ^ 3 := by
      rw [map_pow, hf9]
    rw [map_mul, map_mul, rescale_X, hp9] at h
    simpa only [u, D0, B, mul_assoc] using h
  have hu1 : u1 * D1 = C omegaE * B := hu_res omegaE omegaE_cube
  have hu2 : u2 * D2 = C (omegaE ^ 2) * B := hu_res (omegaE ^ 2) omegaE_sq_cube
  have hDprod : D0 * D1 * D2 * f9 ^ 3 = f3 ^ 12 := by
    have hnorm := congrArg (· ^ 3) etaFactor_norm_eisenstein
    simpa only [D0, D1, D2, f9, f3, mul_pow, ← map_pow, ← pow_mul] using hnorm
  have hB3 : B ^ 3 * f9 ^ 3 = v * f3 ^ 12 := by
    have hv := jacobiCubeModThreeParam_mul_etaFactor_pow (R := EisensteinInt)
    dsimp only [v]
    rw [show B ^ 3 * f9 ^ 3 = X ^ 3 * f9 ^ 12 by dsimp only [B, f9]; ring]
    exact hv.symm
  have hc1 : C omegaE + C (omegaE ^ 2) + 1 = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one (C : EisensteinInt →+* EisensteinInt⟦X⟧), ← map_add, ← map_add,
      show omegaE + omegaE ^ 2 + 1 = 0 by linear_combination omegaE_sq, map_zero]
  have hcm : C omegaE * C (omegaE ^ 2) = (1 : EisensteinInt⟦X⟧) := by
    rw [← map_mul, ← pow_succ', omegaE_cube, map_one]
  have hs1_alg : B * D1 * D2 + C omegaE * B * D0 * D2 +
      C (omegaE ^ 2) * B * D0 * D1 = 27 * B ^ 3 := by
    rw [hD0, hD1, hD2]
    linear_combination P3 ^ 2 * B * hc1 - 6 * P3 * B ^ 2 * (hc1 + hcm) + 27 * B ^ 3 * hcm
  have hs1 : (u0 + u1 + u2) * f3 ^ 12 = (27 * v) * f3 ^ 12 := by
    calc (u0 + u1 + u2) * f3 ^ 12
        = (u0 + u1 + u2) * (D0 * D1 * D2 * f9 ^ 3) := by rw [hDprod]
      _ = ((u0 * D0) * D1 * D2 + (u1 * D1) * D0 * D2 + (u2 * D2) * D0 * D1) * f9 ^ 3 := by ring
      _ = (B * D1 * D2 + C omegaE * B * D0 * D2 + C (omegaE ^ 2) * B * D0 * D1) * f9 ^ 3 := by
          rw [hu0, hu1, hu2]
      _ = 27 * (B ^ 3 * f9 ^ 3) := by rw [hs1_alg]; ring
      _ = (27 * v) * f3 ^ 12 := by rw [hB3]; ring
  have hunit12 : IsUnit (f3 ^ 12) := (isUnit_etaFactor EisensteinInt 3).pow 12
  have he1 : u0 + u1 + u2 = 27 * v := hunit12.mul_right_cancel hs1
  have hs2_alg : C omegaE * B ^ 2 * D2 + C omegaE * C (omegaE ^ 2) * B ^ 2 * D0 +
      C (omegaE ^ 2) * B ^ 2 * D1 = -(9 * B ^ 3) := by
    rw [hD0, hD1, hD2]
    linear_combination P3 * B ^ 2 * (hc1 + hcm) - 9 * B ^ 3 * hcm
  have hs2 : (u0 * u1 + u1 * u2 + u2 * u0) * f3 ^ 12 = (-(9 * v)) * f3 ^ 12 := by
    calc (u0 * u1 + u1 * u2 + u2 * u0) * f3 ^ 12
        = (u0 * u1 + u1 * u2 + u2 * u0) * (D0 * D1 * D2 * f9 ^ 3) := by rw [hDprod]
      _ = ((u0 * D0) * (u1 * D1) * D2 + (u1 * D1) * (u2 * D2) * D0 +
            (u2 * D2) * (u0 * D0) * D1) * f9 ^ 3 := by ring
      _ = (C omegaE * B ^ 2 * D2 + C omegaE * C (omegaE ^ 2) * B ^ 2 * D0 +
            C (omegaE ^ 2) * B ^ 2 * D1) * f9 ^ 3 := by rw [hu0, hu1, hu2]; ring
      _ = -(9 * (B ^ 3 * f9 ^ 3)) := by rw [hs2_alg]; ring
      _ = (-(9 * v)) * f3 ^ 12 := by rw [hB3]; ring
  have he2 : u0 * u1 + u1 * u2 + u2 * u0 = -(9 * v) := hunit12.mul_right_cancel hs2
  have hh1 : 3 • huffing 3 u = 3 • (9 * v) := by
    rw [three_nsmul_huffing_three]
    change u0 + u1 + u2 = _
    rw [he1, nsmul_eq_mul]; ring
  have hh2 : 3 • huffing 3 (u ^ 2) = 3 • (6 * v + 243 * v ^ 2) := by
    rw [three_nsmul_huffing_three, map_pow, map_pow]
    change u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = _
    have hnewton : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 =
        (u0 + u1 + u2) ^ 2 - 2 * (u0 * u1 + u1 * u2 + u2 * u0) := by ring
    rw [hnewton, he1, he2, nsmul_eq_mul]; ring
  have hcancel : ∀ x y : EisensteinInt⟦X⟧, 3 • x = 3 • y → x = y := by
    intro x y hxy
    rw [← sub_eq_zero]
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_zero]
    exact (three_nsmul_eq_zero_iff_eisenstein _).mp <| by
      have hn := congrArg (coeff n) (show 3 • (x - y) = 0 by rw [smul_sub, hxy, sub_self])
      simpa only [map_nsmul, map_zero] using hn
  exact ⟨hcancel _ _ hh1, hcancel _ _ hh2⟩

/-- First huffing power $H_3(u) = 9 v$. -/
theorem huffing_three_jacobiCubeRatio_one (R : Type*) [CommRing R] :
    huffing 3 (jacobiCubeRatio R) = 9 * jacobiCubeModThreeParam R := by
  have hZ : huffing 3 (jacobiCubeRatio ℤ) = 9 * jacobiCubeModThreeParam ℤ := by
    refine map_injective (Int.castRingHom EisensteinInt) intCast_injective_eisenstein ?_
    rw [← huffing_map, map_jacobiCubeRatio, map_mul, map_ofNat, map_jacobiCubeModThreeParam]
    exact base_huffing_eisenstein.1
  have hR := congrArg (map (Int.castRingHom R)) hZ
  rwa [← huffing_map, map_jacobiCubeRatio, map_mul, map_ofNat, map_jacobiCubeModThreeParam] at hR

/-- Second huffing power $H_3(u^2) = 6 v + 243 v^2$. -/
theorem huffing_three_jacobiCubeRatio_sq (R : Type*) [CommRing R] :
    huffing 3 (jacobiCubeRatio R ^ 2) =
      6 * jacobiCubeModThreeParam R + 243 * jacobiCubeModThreeParam R ^ 2 := by
  have hZ : huffing 3 (jacobiCubeRatio ℤ ^ 2) =
      6 * jacobiCubeModThreeParam ℤ + 243 * jacobiCubeModThreeParam ℤ ^ 2 := by
    refine map_injective (Int.castRingHom EisensteinInt) intCast_injective_eisenstein ?_
    rw [← huffing_map, map_pow, map_jacobiCubeRatio, map_add, map_mul, map_ofNat, map_mul,
      map_pow, map_ofNat, map_jacobiCubeModThreeParam]
    exact base_huffing_eisenstein.2
  have hR := congrArg (map (Int.castRingHom R)) hZ
  rwa [← huffing_map, map_pow, map_jacobiCubeRatio, map_add, map_mul, map_ofNat, map_mul,
    map_pow, map_ofNat, map_jacobiCubeModThreeParam] at hR

/-- Three-term recurrence $H_3(u^{i+3}) = 27 v H_3(u^{i+2}) + 9 v H_3(u^{i+1}) + v H_3(u^i)$
for all $i \in \mathbb{N}$. -/
theorem huffing_three_jacobiCubeRatio_pow_add_three (R : Type*) [CommRing R] (i : ℕ) :
    huffing 3 (jacobiCubeRatio R ^ (i + 3)) =
      27 * jacobiCubeModThreeParam R * huffing 3 (jacobiCubeRatio R ^ (i + 2)) +
        9 * jacobiCubeModThreeParam R * huffing 3 (jacobiCubeRatio R ^ (i + 1)) +
        jacobiCubeModThreeParam R * huffing 3 (jacobiCubeRatio R ^ i) := by
  set u := jacobiCubeRatio R
  set v := jacobiCubeModThreeParam R
  have hpow : u ^ (i + 3) = 27 * v * u ^ (i + 2) + 9 * v * u ^ (i + 1) + v * u ^ i := by
    calc u ^ (i + 3) = u ^ 3 * u ^ i := by ring
      _ = (27 * v * u ^ 2 + 9 * v * u + v) * u ^ i := by rw [jacobiCubeRatio_cubic_eq]
      _ = 27 * v * u ^ (i + 2) + 9 * v * u ^ (i + 1) + v * u ^ i := by ring
  obtain ⟨g, hg⟩ : ∃ g : R⟦X⟧, v = expand 3 (NeZero.ne 3) g :=
    ⟨X * etaFactor R 3 ^ 12 * invEtaFactor R 1 ^ 12, jacobiCubeModThreeParam_eq_expand⟩
  have h27 : (27 : R⟦X⟧) = C 27 := map_ofNat C 27 |>.symm
  have h9 : (9 : R⟦X⟧) = C 9 := map_ofNat C 9 |>.symm
  rw [hpow, huffing_add, huffing_add, hg, mul_assoc (27 : R⟦X⟧), mul_assoc (9 : R⟦X⟧),
    h27, h9, huffing_C_mul, huffing_C_mul, huffing_expand_mul, huffing_expand_mul,
    huffing_expand_mul]
  rw [← h27, ← h9, ← hg]
  ring

/-- Third huffing power $H_3(u^3) = v + 243 v^2 + 6561 v^3$. -/
theorem huffing_three_jacobiCubeRatio_cube (R : Type*) [CommRing R] :
    huffing 3 (jacobiCubeRatio R ^ 3) =
      jacobiCubeModThreeParam R + 243 * jacobiCubeModThreeParam R ^ 2 +
        6561 * jacobiCubeModThreeParam R ^ 3 := by
  have h := huffing_three_jacobiCubeRatio_pow_add_three R 0
  rw [zero_add, zero_add, zero_add, pow_zero, pow_one, huffing_one (NeZero.ne 3),
    huffing_three_jacobiCubeRatio_one, huffing_three_jacobiCubeRatio_sq] at h
  rw [h]; ring

/-- Hirschhorn's cubic $3$-dissection coefficient matrix $(m_{i, j})_{i, j \ge 0}$, zero-padded
at row `0` and column `0`, with $m_{i, j} = 27 m_{i-1, j-1} + 9 m_{i-2, j-1} + m_{i-3, j-1}$
for $i \ge 4$ and $j \ge 2$. -/
@[expose] def jacobiCubeDissectCoeff : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => 9
  | 1, _ + 2 => 0
  | 2, 1 => 6
  | 2, 2 => 243
  | 2, _ + 3 => 0
  | 3, 1 => 1
  | 3, 2 => 243
  | 3, 3 => 6561
  | 3, _ + 4 => 0
  | _ + 4, 1 => 0
  | i + 4, j + 2 =>
      27 * jacobiCubeDissectCoeff (i + 3) (j + 1) +
        9 * jacobiCubeDissectCoeff (i + 2) (j + 1) +
        jacobiCubeDissectCoeff (i + 1) (j + 1)

/-- Definitional unfolding of `PowerSeries.jacobiCubeDissectCoeff`. -/
lemma jacobiCubeDissectCoeff_def (i j : ℕ) :
    jacobiCubeDissectCoeff i j = match i, j with
      | 0, _ => 0
      | _, 0 => 0
      | 1, 1 => 9
      | 1, _ + 2 => 0
      | 2, 1 => 6
      | 2, 2 => 243
      | 2, _ + 3 => 0
      | 3, 1 => 1
      | 3, 2 => 243
      | 3, 3 => 6561
      | 3, _ + 4 => 0
      | _ + 4, 1 => 0
      | a + 4, b + 2 =>
          27 * jacobiCubeDissectCoeff (a + 3) (b + 1) +
            9 * jacobiCubeDissectCoeff (a + 2) (b + 1) +
            jacobiCubeDissectCoeff (a + 1) (b + 1) := by
  cases i with
  | zero => rfl
  | succ i' =>
    rcases i' with _ | _ | _ | i'' <;> rcases j with _ | _ | _ | _ | j' <;> rfl

@[simp, grind =] lemma jacobiCubeDissectCoeff_zero_left (j : ℕ) :
    jacobiCubeDissectCoeff 0 j = 0 := rfl

@[simp, grind =] lemma jacobiCubeDissectCoeff_zero_right (i : ℕ) :
    jacobiCubeDissectCoeff i 0 = 0 := by cases i <;> rfl

/-- First column vanishes for `i ≥ 4`. -/
@[simp, grind =] lemma jacobiCubeDissectCoeff_gt_three_one {i : ℕ} (hi : 4 ≤ i) :
    jacobiCubeDissectCoeff i 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Recurrence relation for `4 ≤ i` and `2 ≤ j`. -/
lemma jacobiCubeDissectCoeff_gt_three_ge_two {i j : ℕ} (hi : 4 ≤ i) (hj : 2 ≤ j) :
    jacobiCubeDissectCoeff i j =
      27 * jacobiCubeDissectCoeff (i - 1) (j - 1) +
        9 * jacobiCubeDissectCoeff (i - 2) (j - 1) +
        jacobiCubeDissectCoeff (i - 3) (j - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

/-- Entries above the main diagonal (`i < j`) vanish. -/
theorem jacobiCubeDissectCoeff_eq_zero_of_lt :
    ∀ {i j : ℕ}, i < j → jacobiCubeDissectCoeff i j = 0 := by
  intro i j hij
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rcases i with _ | _ | _ | _ | k
    · rfl
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j); rfl
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ j); rfl
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ j); rfl
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
      rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega, show b + 1 + 1 = b + 2 by omega,
        jacobiCubeDissectCoeff]
      rw [ih (by omega), ih (by omega), ih (by omega)]
      ring

/-- Entries below the `1/3`-slope line (`3 * j < i`) vanish. -/
theorem jacobiCubeDissectCoeff_eq_zero_of_three_mul_lt :
    ∀ {i j : ℕ}, 3 * j < i → jacobiCubeDissectCoeff i j = 0 := by
  intro i j hij
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rcases j with _ | b
    · exact jacobiCubeDissectCoeff_gt_three_one (by omega : 4 ≤ i)
    · rcases i with _ | _ | _ | _ | k
      · omega
      · omega
      · omega
      · omega
      · rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega, show b + 1 + 1 = b + 2 by omega,
          jacobiCubeDissectCoeff]
        rw [ih (by omega), ih (by omega), ih (by omega)]
        ring

/-- First five rows (`1 ≤ i ≤ 5`, columns `1 ≤ j ≤ 5`) of `PowerSeries.jacobiCubeDissectCoeff`. -/
theorem jacobiCubeDissectCoeff_first_five_rows :
    (jacobiCubeDissectCoeff 1 1 = 9 ∧ jacobiCubeDissectCoeff 1 2 = 0) ∧
      (jacobiCubeDissectCoeff 2 1 = 6 ∧ jacobiCubeDissectCoeff 2 2 = 243 ∧
        jacobiCubeDissectCoeff 2 3 = 0) ∧
      (jacobiCubeDissectCoeff 3 1 = 1 ∧ jacobiCubeDissectCoeff 3 2 = 243 ∧
        jacobiCubeDissectCoeff 3 3 = 6561 ∧ jacobiCubeDissectCoeff 3 4 = 0) ∧
      (jacobiCubeDissectCoeff 4 1 = 0 ∧ jacobiCubeDissectCoeff 4 2 = 90 ∧
        jacobiCubeDissectCoeff 4 3 = 8748 ∧ jacobiCubeDissectCoeff 4 4 = 177147 ∧
        jacobiCubeDissectCoeff 4 5 = 0) ∧
      (jacobiCubeDissectCoeff 5 1 = 0 ∧ jacobiCubeDissectCoeff 5 2 = 15 ∧
        jacobiCubeDissectCoeff 5 3 = 4860 ∧ jacobiCubeDissectCoeff 5 4 = 295245 ∧
        jacobiCubeDissectCoeff 5 5 = 4782969) := by
  decide

/-- **$3$-adic divisibility bound**: for all `i, j : ℕ`,
$3^{\max(0, \lfloor (9 j - 3 i - 1) / 2 \rfloor)} \mid m_{i, j}$. -/
theorem three_pow_dvd_jacobiCubeDissectCoeff :
    ∀ i j : ℕ,
      (3 : ℤ) ^ ((9 * (j : ℤ) - 3 * (i : ℤ) - 1) / 2).toNat ∣ jacobiCubeDissectCoeff i j := by
  intro i j
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rcases j with _ | b
    · rcases i with _ | _ | _ | _ | k
      · simp
      · decide
      · decide
      · decide
      · simp [jacobiCubeDissectCoeff_gt_three_one (by omega : 4 ≤ k + 4)]
    · rcases i with _ | _ | _ | _ | k
      · simp
      · rw [show jacobiCubeDissectCoeff 1 (b + 2) = 0 from rfl]; simp
      · rcases b with _ | b'
        · decide
        · rw [show jacobiCubeDissectCoeff 2 (b' + 3) = 0 from rfl]; simp
      · rcases b with _ | _ | b'
        · decide
        · decide
        · rw [show jacobiCubeDissectCoeff 3 (b' + 4) = 0 from rfl]; simp
      · rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega, show b + 1 + 1 = b + 2 by omega,
          jacobiCubeDissectCoeff]
        have h1 := ih (k + 3)
        have h2 := ih (k + 2)
        have h3 := ih (k + 1)
        set e : ℕ := ((9 * ((b + 2 : ℕ) : ℤ) - 3 * ((k + 4 : ℕ) : ℤ) - 1) / 2).toNat
        set e1 : ℕ := ((9 * ((b + 1 : ℕ) : ℤ) - 3 * ((k + 3 : ℕ) : ℤ) - 1) / 2).toNat
        set e2 : ℕ := ((9 * ((b + 1 : ℕ) : ℤ) - 3 * ((k + 2 : ℕ) : ℤ) - 1) / 2).toNat
        set e3 : ℕ := ((9 * ((b + 1 : ℕ) : ℤ) - 3 * ((k + 1 : ℕ) : ℤ) - 1) / 2).toNat
        have he1 : e ≤ e1 + 3 := by omega
        have he2 : e ≤ e2 + 2 := by omega
        have he3 : e ≤ e3 := by omega
        refine dvd_add (dvd_add ?_ ?_) ?_
        · calc (3 : ℤ) ^ e ∣ (3 : ℤ) ^ (e1 + 3) := pow_dvd_pow 3 he1
            _ = 27 * (3 : ℤ) ^ e1 := by rw [pow_add]; ring
            _ ∣ 27 * jacobiCubeDissectCoeff (k + 3) (b + 1) := mul_dvd_mul_left 27 h1
        · calc (3 : ℤ) ^ e ∣ (3 : ℤ) ^ (e2 + 2) := pow_dvd_pow 3 he2
            _ = 9 * (3 : ℤ) ^ e2 := by rw [pow_add]; ring
            _ ∣ 9 * jacobiCubeDissectCoeff (k + 2) (b + 1) := mul_dvd_mul_left 9 h2
        · exact (pow_dvd_pow 3 he3).trans h3

/-- Exact huffing power expansion $H_3(u^i) = \sum_{j=1}^{i} m_{i, j} v^j$ for all `i ≥ 1`. -/
theorem huffing_three_jacobiCubeRatio_pow (R : Type*) [CommRing R] :
    ∀ {i : ℕ}, 1 ≤ i →
      huffing 3 (jacobiCubeRatio R ^ i) =
        ∑ j ∈ Finset.Icc 1 i,
          (jacobiCubeDissectCoeff i j : R⟦X⟧) * jacobiCubeModThreeParam R ^ j := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | _ | _ | k
    · omega
    · rw [zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one,
        show jacobiCubeDissectCoeff 1 1 = 9 from rfl, huffing_three_jacobiCubeRatio_one]
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton,
        show jacobiCubeDissectCoeff 2 1 = 6 from rfl,
        show jacobiCubeDissectCoeff 2 2 = 243 from rfl, huffing_three_jacobiCubeRatio_sq]
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.Icc_self, Finset.sum_singleton, show jacobiCubeDissectCoeff 3 1 = 1 from rfl,
        show jacobiCubeDissectCoeff 3 2 = 243 from rfl,
        show jacobiCubeDissectCoeff 3 3 = 6561 from rfl, huffing_three_jacobiCubeRatio_cube]
      norm_num
    · set n := k + 1
      have hn1 : 1 ≤ n := by omega
      have hrec := huffing_three_jacobiCubeRatio_pow_add_three R n
      change huffing 3 (jacobiCubeRatio R ^ (n + 3)) =
        ∑ j ∈ Finset.Icc 1 (n + 3),
          (jacobiCubeDissectCoeff (n + 3) j : R⟦X⟧) * jacobiCubeModThreeParam R ^ j
      rw [hrec, ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega),
        ih n (by omega) hn1]
      set v := jacobiCubeModThreeParam R
      have reidx : ∀ a : ℕ, 1 ≤ a → a ≤ n + 2 →
          ∑ j ∈ Finset.Icc 1 a, (jacobiCubeDissectCoeff a j : R⟦X⟧) * v ^ (j + 1) =
            ∑ j ∈ Finset.Icc 2 (n + 3), (jacobiCubeDissectCoeff a (j - 1) : R⟦X⟧) * v ^ j := by
        intro a ha1 han
        have hsub : ∑ j ∈ Finset.Icc 1 a, (jacobiCubeDissectCoeff a j : R⟦X⟧) * v ^ (j + 1) =
            ∑ j ∈ Finset.Icc 2 (a + 1), (jacobiCubeDissectCoeff a (j - 1) : R⟦X⟧) * v ^ j := by
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro x _ y _ h; dsimp only at h; omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
          · intro j _; simp
        rw [hsub]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hjn ↦ ?_
        simp only [Finset.mem_Icc] at hj hjn
        rw [jacobiCubeDissectCoeff_eq_zero_of_lt (by omega : a < j - 1), Int.cast_zero, zero_mul]
      have mul_reidx : ∀ c : R⟦X⟧, ∀ a : ℕ, 1 ≤ a → a ≤ n + 2 →
          c * v * ∑ j ∈ Finset.Icc 1 a, (jacobiCubeDissectCoeff a j : R⟦X⟧) * v ^ j =
            ∑ j ∈ Finset.Icc 2 (n + 3),
              c * (jacobiCubeDissectCoeff a (j - 1) : R⟦X⟧) * v ^ j := by
        intro c a ha1 han
        have hpow : c * v * ∑ j ∈ Finset.Icc 1 a, (jacobiCubeDissectCoeff a j : R⟦X⟧) * v ^ j =
            c * ∑ j ∈ Finset.Icc 1 a, (jacobiCubeDissectCoeff a j : R⟦X⟧) * v ^ (j + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpow, reidx a ha1 han, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [mul_reidx 27 (n + 2) (by omega) le_rfl, mul_reidx 9 (n + 1) (by omega) (by omega),
        show v * ∑ j ∈ Finset.Icc 1 n, (jacobiCubeDissectCoeff n j : R⟦X⟧) * v ^ j =
          1 * v * ∑ j ∈ Finset.Icc 1 n, (jacobiCubeDissectCoeff n j : R⟦X⟧) * v ^ j by ring,
        mul_reidx 1 n hn1 (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      symm
      have hIcc : Finset.Icc 1 (n + 3) = insert 1 (Finset.Icc 2 (n + 3)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp),
        jacobiCubeDissectCoeff_gt_three_one (by omega), Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [jacobiCubeDissectCoeff_gt_three_ge_two (by omega) hj.1]
      push_cast
      ring

/-- Exact $0$-residue $3$-dissection of $u^i$:
$D_{3,0}(u^i) = \sum_{j=1}^{i} m_{i, j} (X f_3^{12} / f_1^{12})^j$ for all `i ≥ 1`. -/
theorem dissect_three_zero_jacobiCubeRatio_pow (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    dissect 3 0 (jacobiCubeRatio R ^ i) =
      ∑ j ∈ Finset.Icc 1 i,
        (jacobiCubeDissectCoeff i j : R⟦X⟧) *
          (X * etaFactor R 3 ^ 12 * invEtaFactor R 1 ^ 12) ^ j := by
  have hexp := huffing_three_jacobiCubeRatio_pow R hi
  rw [huffing_eq_expand_dissect (NeZero.ne 3)] at hexp
  have hrhs : ∑ j ∈ Finset.Icc 1 i,
      (jacobiCubeDissectCoeff i j : R⟦X⟧) * jacobiCubeModThreeParam R ^ j =
      expand 3 (NeZero.ne 3) (∑ j ∈ Finset.Icc 1 i,
        (jacobiCubeDissectCoeff i j : R⟦X⟧) *
          (X * etaFactor R 3 ^ 12 * invEtaFactor R 1 ^ 12) ^ j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, jacobiCubeModThreeParam_eq_expand]
    congr 1
    exact (map_intCast (expand (R := R) 3 (NeZero.ne 3)) (jacobiCubeDissectCoeff i j)).symm
  rw [hrhs] at hexp
  exact PowerSeries.expand_injective 3 (NeZero.ne 3) hexp

end HuffingAndMatrix

end PowerSeries
