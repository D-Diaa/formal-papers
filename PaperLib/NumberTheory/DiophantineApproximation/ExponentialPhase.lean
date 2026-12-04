/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Simultaneous Dirichlet Exponential Phase Approximation

This module proves a continuous-multiplier exponential-phase form of Dirichlet's simultaneous
Diophantine approximation theorem, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given any finite family of real frequencies `r : ι → ℝ`, threshold `M > 0`, and parameter `N > 1`,
applying `TauCeti.simultaneous_dirichlet` to the scaled frequencies `j ↦ M * r j / (2 * π)` with
`Q = 2 * π * N` yields a real multiplier `R ∈ [M, M * (2 * π * N) ^ Fintype.card ι]` such that
`‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N` simultaneously for all `j : ι`.

## Main results

- `PaperLib.DiophantineApproximation.exists_mul_exp_sub_one_lt`: general finite-index simultaneous
  exponential phase approximation.
- `PaperLib.DiophantineApproximation.exists_mul_exp_sub_one_lt_fin`: specialization to
  `Fin m → ℝ` with upper bound `M * (2 * Real.pi * N) ^ m`.
- `PaperLib.DiophantineApproximation.not_exists_mul_exp_sub_one_lt_of_bound_lt`: sharpness of the
  upper window bound at the degenerate endpoint `[1, 1]`.
- `PaperLib.DiophantineApproximation.not_exists_mul_exp_sub_one_lt_short_interval`: quantitative
  sharpness showing `[1, π * N - 1]` is too short for `r = ![2 / N]` when `N ≥ 2`.

## References

- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin–Heidelberg–New York, 1980, `doi:10.1007/bfb0087376`.
- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer-Verlag, Berlin, 1959,
  `doi:10.1007/978-3-642-62035-5`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., revised by
  D. R. Heath-Brown and J. H. Silverman, Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.

## Tags

Diophantine approximation, Dirichlet approximation, exponential phase, simultaneous approximation
-/

public section

namespace PaperLib.DiophantineApproximation

private lemma abs_sin_lt_abs {x : ℝ} (hx : x ≠ 0) : |Real.sin x| < |x| := by
  have hpos : ∀ {y : ℝ}, 0 < y → |Real.sin y| < y := fun {y} hy ↦ abs_lt.mpr
    ⟨by by_cases hpi : y ≤ Real.pi
        · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hy.le hpi]
        · linarith [Real.neg_one_le_sin y, Real.two_le_pi], Real.sin_lt hy⟩
  rcases lt_or_gt_of_ne hx with hneg | hpos'
  · have h := hpos (neg_pos.mpr hneg)
    rwa [Real.sin_neg, abs_neg, ← abs_of_neg hneg] at h
  · simpa [abs_of_pos hpos'] using hpos hpos'

/-- **Simultaneous Dirichlet Exponential Phase Approximation:**
Given a finite family of real frequencies `r : ι → ℝ` and real parameters `M > 0` and `N > 1`,
there exists a real multiplier `R` with `M ≤ R ≤ M * (2 * Real.pi * N) ^ Fintype.card ι` such
that `‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N` simultaneously for all `j : ι`. -/
theorem exists_mul_exp_sub_one_lt {ι : Type*} [Fintype ι] (r : ι → ℝ) {M N : ℝ}
    (hM : 0 < M) (hN : 1 < N) :
    ∃ R : ℝ, M ≤ R ∧ R ≤ M * (2 * Real.pi * N) ^ Fintype.card ι ∧
      ∀ j : ι, ‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N := by
  have hQ : 1 < 2 * Real.pi * N := by nlinarith [Real.two_le_pi]
  obtain ⟨x, y, hy0, hyQ, hx⟩ :=
    TauCeti.simultaneous_dirichlet (fun j : ι ↦ M * r j / (2 * Real.pi)) hQ
  refine ⟨(y : ℝ) * M,
    le_mul_of_one_le_left hM.le (by exact_mod_cast Int.add_one_le_iff.mpr hy0),
    (mul_le_mul_of_nonneg_right hyQ hM.le).trans_eq (mul_comm _ _), fun j ↦ ?_⟩
  set θ : ℝ := M * r j / (2 * Real.pi) * y - x j
  have hθ : |θ| ≤ (2 * Real.pi * N)⁻¹ := by simpa [θ, abs_sub_comm] using hx j
  set φ : ℝ := 2 * Real.pi * θ
  have hφ : |φ| ≤ 1 / N := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_le_mul_of_nonneg_left hθ Real.two_pi_pos.le).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hre : r j * ((y : ℝ) * M) = φ + (x j : ℝ) * (2 * Real.pi) := by
    simp only [φ, θ]
    field_simp [Real.two_pi_pos.ne']
    ring
  have hexp :
      Complex.exp (Complex.I * (r j : ℂ) * (((y : ℝ) * M : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    have hmul :
        Complex.I * (r j : ℂ) * (((y : ℝ) * M : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + (x j : ℤ) * (2 * Real.pi * Complex.I) := by
      calc
        Complex.I * (r j : ℂ) * (((y : ℝ) * M : ℝ) : ℂ)
            = Complex.I * ((r j * ((y : ℝ) * M) : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((φ + (x j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hre]
        _ = Complex.I * (φ : ℂ) + (x j : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  by_cases hφ0 : φ = 0
  · simp only [hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero,
      one_div, inv_pos]
    linarith
  · have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ = 2 * |Real.sin (φ / 2)| := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (zero_lt_two' ℝ)]
    rw [hnorm]
    have hsin : 2 * |Real.sin (φ / 2)| < |φ| := by
      have hlt := abs_sin_lt_abs (div_ne_zero hφ0 two_ne_zero)
      rw [abs_div, abs_of_pos (zero_lt_two' ℝ)] at hlt
      linarith
    exact hsin.trans_le hφ

/-- **Simultaneous Dirichlet Exponential Phase Approximation on `Fin m`:**
For any `m`-tuple of real frequencies `r : Fin m → ℝ` and real parameters `M > 0`, `N > 1`, there
exists `R ∈ [M, M * (2 * Real.pi * N) ^ m]` with `‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N`
for every `j : Fin m`. -/
theorem exists_mul_exp_sub_one_lt_fin {m : ℕ} (r : Fin m → ℝ) {M N : ℝ}
    (hM : 0 < M) (hN : 1 < N) :
    ∃ R : ℝ, M ≤ R ∧ R ≤ M * (2 * Real.pi * N) ^ m ∧
      ∀ j : Fin m, ‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N := by
  simpa only [Fintype.card_fin] using exists_mul_exp_sub_one_lt r hM hN

/-- Concrete non-vacuity check for `exists_mul_exp_sub_one_lt_fin`: for `m = 1`, `r = ![1]`,
`M = 1`, and `N = 2`, the multiplier `R = 2 * Real.pi` lies in `[1, 1 * (2 * Real.pi * 2) ^ 1]`
and satisfies `‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / 2`. -/
example : ∃ R : ℝ, 1 ≤ R ∧ R ≤ 1 * (2 * Real.pi * 2) ^ 1 ∧
    ∀ j : Fin 1, ‖Complex.exp (Complex.I * (![1] j : ℝ) * R) - 1‖ < 1 / 2 := by
  refine ⟨2 * Real.pi, ?_, ?_, fun j ↦ ?_⟩
  · nlinarith [Real.two_le_pi]
  · nlinarith [Real.two_le_pi]
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hmul : Complex.I * ((![1] (0 : Fin 1) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      simp only [Matrix.cons_val_zero, Complex.ofReal_one, mul_one]
      push_cast
      ring
    rw [hmul, Complex.exp_two_pi_mul_I, sub_self, norm_zero]
    norm_num

/-- **Sharpness of the upper window bound (degenerate `[1, 1]` endpoint):**
At frequency `r = ![Real.pi]` on `Fin 1`, replacing the upper bound `M * (2 * π * N) ^ 1` by the
unexpanded unit interval `[1, 1]` fails for every `N ≥ 1 / 2`. -/
theorem not_exists_mul_exp_sub_one_lt_of_bound_lt {N : ℝ} (hN : (1 / 2 : ℝ) ≤ N) :
    ¬ ∃ R : ℝ, 1 ≤ R ∧ R ≤ 1 ∧
      ∀ j : Fin 1, ‖Complex.exp (Complex.I * (![Real.pi] j) * R) - 1‖ < 1 / N := by
  intro ⟨R, h1R, hR1, hbound⟩
  have hR : R = 1 := le_antisymm hR1 h1R
  have h0 := hbound 0
  rw [hR] at h0
  have hexp : ‖Complex.exp (Complex.I * (![Real.pi] 0 : ℂ) * (1 : ℝ)) - 1‖ = 2 := by
    simp only [Matrix.cons_val_zero, Complex.ofReal_one, mul_one, mul_comm Complex.I,
      Complex.exp_pi_mul_I]
    norm_num
  rw [hexp] at h0
  have hNpos : 0 < N := by linarith
  have hinv : 1 / N ≤ 2 := by
    rw [div_le_iff₀ hNpos]
    linarith
  linarith

/-- **Quantitative interval-length sharpness:**
For every real `N ≥ 2` and `r = ![2 / N] : Fin 1 → ℝ`, no multiplier `R` in the sub-period window
`[1, Real.pi * N - 1]` satisfies `‖Complex.exp (Complex.I * r j * R) - 1‖ < 1 / N`. -/
theorem not_exists_mul_exp_sub_one_lt_short_interval {N : ℝ} (hN : 2 ≤ N) :
    ¬ ∃ R : ℝ, 1 ≤ R ∧ R ≤ Real.pi * N - 1 ∧
      ∀ j : Fin 1, ‖Complex.exp (Complex.I * (![2 / N] j) * R) - 1‖ < 1 / N := by
  intro ⟨R, h1R, hRpi, hbound⟩
  have hNpos : 0 < N := by linarith
  have h0 := hbound 0
  have hre : Complex.I * ((![2 / N] (0 : Fin 1) : ℝ) : ℂ) * (R : ℂ) =
      Complex.I * ((2 * R / N : ℝ) : ℂ) := by
    simp only [Matrix.cons_val_zero]
    push_cast
    ring
  rw [hre, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two' ℝ)] at h0
  have hdiv2 : 2 * R / N / 2 = R / N := by ring
  rw [hdiv2] at h0
  have hlo : 1 / N ≤ R / N := div_le_div_of_nonneg_right h1R hNpos.le
  have hhi : R / N ≤ Real.pi - 1 / N := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hNpos]
    linarith
  have h1N_pos : 0 < 1 / N := by positivity
  have h1N_le_half : 1 / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN
  have h1N_le_pi_div_two : 1 / N ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hsin_ge : Real.sin (1 / N) ≤ Real.sin (R / N) := by
    rcases le_total (R / N) (Real.pi / 2) with hle | hge
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], h1N_le_pi_div_two⟩
        ⟨by linarith [Real.pi_pos], hle⟩ hlo
    · rw [← Real.sin_pi_sub (R / N)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], h1N_le_pi_div_two⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩
        (by linarith)
  have hcube : 1 / (2 * N) < Real.sin (1 / N) := by
    have hgt := Real.sin_gt_sub_cube h1N_pos
    have hsq : (1 / N) ^ 3 ≤ (1 / 4 : ℝ) * (1 / N) := by
      have hsq' : (1 / N) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hhalf_eq : 1 / (2 * N) = (1 / 2 : ℝ) * (1 / N) := by ring
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (R / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (h1N_pos.le.trans hlo) (hhi.trans (by linarith))
  rw [abs_of_nonneg hsin_nonneg] at h0
  have hdouble : 2 * (1 / (2 * N)) = 1 / N := by field_simp
  linarith

end PaperLib.DiophantineApproximation
