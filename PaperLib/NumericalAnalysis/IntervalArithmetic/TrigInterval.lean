/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric Interval Arithmetic and Binary Divide-and-Conquer Iteration

Analytic Taylor polynomial remainder bounds for `Real.sin` and `Real.cos`, quadrant reduction,
20-decimal-digit bounds on `Real.pi / 2`, computable fixed-point trigonometric and
angle-normalization evaluators (`ScaledInterval.sin`, `ScaledInterval.cos`,
`ScaledInterval.angleNorm`), lifted `RatInterval` and `RealInterval` trigonometric operations, and
binary divide-and-conquer iteration and range-verification combinators (`strictIterProdAux`,
`iterProdAux`, `checkRangeAux`) for fast kernel reduction (`by decide`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `NumericalAnalysis.sinTaylor13`, `NumericalAnalysis.cosTaylor14`: degree-13 odd and degree-14
  even Maclaurin polynomials for `Real.sin` and `Real.cos`.
- `NumericalAnalysis.pi2Scale52Lo`, `NumericalAnalysis.pi2Scale52Hi`,
  `NumericalAnalysis.piDivTwoScale52`: tight `2 ^ 52`-scaled enclosure of `Real.pi / 2`.
- `ScaledInterval.hull`, `ScaledInterval.scaleInt`, `ScaledInterval.rescale`,
  `ScaledInterval.liftScale`, `ScaledInterval.projScale`, `ScaledInterval.clampBounds`,
  `ScaledInterval.forceInt`, `ScaledInterval.force`, `ScaledInterval.bindStrict`,
  `ScaledInterval.invNatScaled`, `ScaledInterval.hornerStepPos`, `ScaledInterval.hornerStepNeg`,
  `ScaledInterval.sinTaylor13Scaled`, `ScaledInterval.cosTaylor14Scaled`,
  `ScaledInterval.finishTrig`, `ScaledInterval.quadrantIndex`, `ScaledInterval.evalQuad`,
  `ScaledInterval.sin`, `ScaledInterval.cos`, `ScaledInterval.angleNorm`: computable fixed-point
  trigonometric and principal-angle evaluators on `ScaledInterval`.
- `RatInterval.toScaled`, `RatInterval.ofScaled`, `RatInterval.sin`, `RatInterval.cos`,
  `RatInterval.angleNorm`, `NumericalAnalysis.RealInterval.sin`,
  `NumericalAnalysis.RealInterval.cos`, `NumericalAnalysis.RealInterval.angleNorm`: lifted
  trigonometric enclosures on `RatInterval` and `RealInterval`.
- `NumericalAnalysis.strictIterProdAux`, `NumericalAnalysis.iterProdAux`,
  `NumericalAnalysis.strictIterProd`, `NumericalAnalysis.iterProd`,
  `NumericalAnalysis.checkRangeAux`, `NumericalAnalysis.checkRange`,
  `ScaledInterval.iterProdAux`, `ScaledInterval.iterProd`: binary divide-and-conquer iteration and
  range-verification combinators.

## Main results

- `NumericalAnalysis.norm_iteratedDeriv_sin_le`, `NumericalAnalysis.norm_iteratedDeriv_cos_le`,
  `NumericalAnalysis.sinTaylor13_eq_horner`, `NumericalAnalysis.cosTaylor14_eq_horner`,
  `NumericalAnalysis.abs_sin_sub_sinTaylor13_le`, `NumericalAnalysis.abs_cos_sub_cosTaylor14_le`,
  `NumericalAnalysis.abs_sin_sub_sinTaylor13_le_of_abs_le_one`,
  `NumericalAnalysis.abs_cos_sub_cosTaylor14_le_of_abs_le_one`: uniform derivative bounds, Horner
  factorizations, and Lagrange remainder bounds.
- `NumericalAnalysis.sin_add_int_mul_pi_div_two`, `NumericalAnalysis.cos_add_int_mul_pi_div_two`,
  `NumericalAnalysis.mem_piDivTwoScale52`: quadrant-reduction identities and `2 ^ 52`-scaled
  `Real.pi / 2` soundness.
- `ScaledInterval.mem_hull`, `ScaledInterval.mem_scaleInt`, `ScaledInterval.mem_rescale`,
  `ScaledInterval.mem_liftScale`, `ScaledInterval.mem_projScale`,
  `ScaledInterval.mem_clampBounds`, `ScaledInterval.forceInt_eq`, `ScaledInterval.force_eq`,
  `ScaledInterval.bindStrict_eq`, `ScaledInterval.mem_invNatScaled`,
  `ScaledInterval.mem_hornerStepPos`, `ScaledInterval.mem_hornerStepNeg`,
  `ScaledInterval.mem_sinTaylor13Scaled`, `ScaledInterval.mem_cosTaylor14Scaled`,
  `ScaledInterval.mem_finishTrig`, `ScaledInterval.mem_evalQuad`, `ScaledInterval.mem_sin`,
  `ScaledInterval.mem_cos`, `ScaledInterval.mem_angleNorm`: soundness of fixed-point interval
  helpers and trigonometric evaluators.
- `RatInterval.mem_toScaled`, `RatInterval.mem_ofScaled`, `RatInterval.mem_sin`,
  `RatInterval.mem_cos`, `RatInterval.mem_angleNorm`, `NumericalAnalysis.RealInterval.mem_sin`,
  `NumericalAnalysis.RealInterval.mem_cos`, `NumericalAnalysis.RealInterval.mem_angleNorm`:
  soundness of lifted `RatInterval` and `RealInterval` operations.
- `NumericalAnalysis.strictIterProdAux_eq_iterate`, `NumericalAnalysis.iterProdAux_eq_iterate`,
  `NumericalAnalysis.strictIterProd_eq_iterate`, `NumericalAnalysis.iterProd_eq_iterate`,
  `NumericalAnalysis.strictIterProdAux_invariant`,
  `NumericalAnalysis.forall_lt_of_checkRangeAux`, `NumericalAnalysis.forall_lt_of_checkRange`,
  `ScaledInterval.iterProdAux_eq_iterate`, `ScaledInterval.iterProd_eq_iterate`,
  `ScaledInterval.mem_iterProdAux`, `ScaledInterval.mem_iterProd`: correctness of binary
  divide-and-conquer iteration and range checking.

## References

- R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*, Cambridge University Press, 2010,
  `doi:10.1017/cbo9780511921698`.
- J.-M. Muller, *Elementary Functions: Algorithms and Implementation*, Birkhäuser, 2016,
  `doi:10.1007/978-1-4899-7983-4`.
- S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*,
  Acta Numerica (2010), `doi:10.1017/s096249291000005x`.
-/

public section

open scoped Nat

namespace NumericalAnalysis

/-! ### Part A: Analytic Taylor Polynomials & Remainder Bounds for `sin` and `cos` -/

private lemma iteratedDeriv_sin_succ (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) Real.sin x = iteratedDeriv n Real.cos x := by
  rw [iteratedDeriv_succ', Real.deriv_sin]

private lemma iteratedDeriv_cos_succ (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) Real.cos x = -iteratedDeriv n Real.sin x := by
  have h : deriv Real.cos = -Real.sin := by
    ext y
    exact Real.deriv_cos
  rw [iteratedDeriv_succ', h, iteratedDeriv_neg]

private lemma iteratedDeriv_sin_cos_norm_le :
    ∀ (n : ℕ) (x : ℝ),
      ‖iteratedDeriv n Real.sin x‖ ≤ 1 ∧ ‖iteratedDeriv n Real.cos x‖ ≤ 1
  | 0, x => by
    simp only [iteratedDeriv_zero, Real.norm_eq_abs]
    exact ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩
  | n + 1, x => by
    rw [iteratedDeriv_sin_succ, iteratedDeriv_cos_succ, norm_neg]
    exact ⟨(iteratedDeriv_sin_cos_norm_le n x).2, (iteratedDeriv_sin_cos_norm_le n x).1⟩

/-- Uniform unit bound on every iterated derivative of `Real.sin`. -/
theorem norm_iteratedDeriv_sin_le (n : ℕ) (x : ℝ) : ‖iteratedDeriv n Real.sin x‖ ≤ 1 :=
  (iteratedDeriv_sin_cos_norm_le n x).1

/-- Uniform unit bound on every iterated derivative of `Real.cos`. -/
theorem norm_iteratedDeriv_cos_le (n : ℕ) (x : ℝ) : ‖iteratedDeriv n Real.cos x‖ ≤ 1 :=
  (iteratedDeriv_sin_cos_norm_le n x).2

private lemma iteratedDeriv_sin_add_four (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 4) Real.sin x = iteratedDeriv k Real.sin x := by
  rw [iteratedDeriv_sin_succ, iteratedDeriv_cos_succ, iteratedDeriv_sin_succ,
    iteratedDeriv_cos_succ, neg_neg]

private lemma iteratedDeriv_cos_add_four (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 4) Real.cos x = iteratedDeriv k Real.cos x := by
  rw [iteratedDeriv_cos_succ, iteratedDeriv_sin_succ, iteratedDeriv_cos_succ,
    iteratedDeriv_sin_succ, neg_neg]

private lemma iteratedDeriv_sin_zero_mod4 :
    iteratedDeriv 0 Real.sin 0 = 0 ∧
    iteratedDeriv 1 Real.sin 0 = 1 ∧
    iteratedDeriv 2 Real.sin 0 = 0 ∧
    iteratedDeriv 3 Real.sin 0 = -1 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, Real.deriv_sin, Real.cos_zero]
  · rw [iteratedDeriv_sin_succ, iteratedDeriv_cos_succ, iteratedDeriv_zero, Real.sin_zero,
      neg_zero]
  · rw [iteratedDeriv_sin_succ, iteratedDeriv_cos_succ, iteratedDeriv_one, Real.deriv_sin,
      Real.cos_zero]

private lemma iteratedDeriv_cos_zero_mod4 :
    iteratedDeriv 0 Real.cos 0 = 1 ∧
    iteratedDeriv 1 Real.cos 0 = 0 ∧
    iteratedDeriv 2 Real.cos 0 = -1 ∧
    iteratedDeriv 3 Real.cos 0 = 0 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  rw [← iteratedDeriv_sin_succ, iteratedDeriv_sin_add_four]
  simp

/-- Degree-13 odd Maclaurin polynomial of `Real.sin`:
`x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800`. -/
@[expose] noncomputable def sinTaylor13 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
    x ^ 11 / 39916800 + x ^ 13 / 6227020800

/-- Degree-14 even Maclaurin polynomial of `Real.cos`:
`1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200`. -/
@[expose] noncomputable def cosTaylor14 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
    x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200

/-- Evaluation of `sinTaylor13` at `0`. -/
@[simp] theorem sinTaylor13_zero : sinTaylor13 0 = 0 := by simp [sinTaylor13]

/-- Evaluation of `cosTaylor14` at `0`. -/
@[simp] theorem cosTaylor14_zero : cosTaylor14 0 = 1 := by simp [cosTaylor14]

/-- Horner factorization of `sinTaylor13` in `x ^ 2`. -/
theorem sinTaylor13_eq_horner (x : ℝ) :
    sinTaylor13 x =
      x * (x ^ 2 * (x ^ 2 * (x ^ 2 * (x ^ 2 * (x ^ 2 *
        (x ^ 2 * (1 / (6227020800 : ℕ) : ℝ) + (-(1 / (39916800 : ℕ) : ℝ))) +
        1 / (362880 : ℕ)) + (-(1 / (5040 : ℕ) : ℝ))) + 1 / (120 : ℕ)) +
        (-(1 / (6 : ℕ) : ℝ))) + 1) := by
  rw [sinTaylor13]; norm_num; ring

/-- Horner factorization of `cosTaylor14` in `x ^ 2`. -/
theorem cosTaylor14_eq_horner (x : ℝ) :
    cosTaylor14 x =
      x ^ 2 * (x ^ 2 * (x ^ 2 * (x ^ 2 * (x ^ 2 * (x ^ 2 *
        (x ^ 2 * (-(1 / (87178291200 : ℕ) : ℝ)) + 1 / (479001600 : ℕ)) +
        (-(1 / (3628800 : ℕ) : ℝ))) + 1 / (40320 : ℕ)) + (-(1 / (720 : ℕ) : ℝ))) +
        1 / (24 : ℕ)) + (-(1 / (2 : ℕ) : ℝ))) + 1 := by
  rw [cosTaylor14]; norm_num; ring

private lemma taylorWithinEval_sin_14_eq {x : ℝ} (hx : (0 : ℝ) ≠ x) :
    taylorWithinEval Real.sin 14 (Set.uIcc 0 x) 0 x = sinTaylor13 x := by
  rw [taylor_within_apply]
  have hderiv : ∀ k : ℕ, iteratedDerivWithin k Real.sin (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.sin 0 := fun k ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_sin.contDiffAt.contDiffWithinAt Set.left_mem_uIcc
  simp_rw [hderiv, sub_zero, smul_eq_mul]
  obtain ⟨h0, h1, h2, h3⟩ := iteratedDeriv_sin_zero_mod4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [iteratedDeriv_sin_add_four, h0, h1, h2, h3]
  rw [sinTaylor13]
  norm_num [Nat.factorial]
  ring

private lemma taylorWithinEval_cos_15_eq {x : ℝ} (hx : (0 : ℝ) ≠ x) :
    taylorWithinEval Real.cos 15 (Set.uIcc 0 x) 0 x = cosTaylor14 x := by
  rw [taylor_within_apply]
  have hderiv : ∀ k : ℕ, iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.cos 0 := fun k ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt.contDiffWithinAt Set.left_mem_uIcc
  simp_rw [hderiv, sub_zero, smul_eq_mul]
  obtain ⟨h0, h1, h2, h3⟩ := iteratedDeriv_cos_zero_mod4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [iteratedDeriv_cos_add_four, h0, h1, h2, h3]
  rw [cosTaylor14]
  norm_num [Nat.factorial]
  ring

private lemma abs_sub_taylor_le {f p : ℝ → ℝ} {n : ℕ} {x R : ℝ}
    (hx : |x| ≤ R) (hf : ContDiff ℝ (n + 1) f) (hp0 : p 0 = f 0)
    (hp : ∀ y : ℝ, (0 : ℝ) ≠ y → taylorWithinEval f n (Set.uIcc 0 y) 0 y = p y)
    (hnd : ∀ y : ℝ, ‖iteratedDeriv (n + 1) f y‖ ≤ 1) :
    |f x - p x| ≤ R ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  rcases eq_or_ne 0 x with rfl | hx0
  · rw [hp0, sub_self, abs_zero]
    positivity
  · obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx0
      hf.contDiffOn
    rw [hp x hx0, sub_zero] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |iteratedDeriv (n + 1) f x'| ≤ 1 := by
      simpa [Real.norm_eq_abs] using hnd x'
    have h2 : |x| ^ (n + 1) ≤ R ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg x) hx (n + 1)
    calc |iteratedDeriv (n + 1) f x'| * |x| ^ (n + 1) / ((n + 1)! : ℝ)
        ≤ 1 * R ^ (n + 1) / ((n + 1)! : ℝ) := by gcongr
      _ = R ^ (n + 1) / ((n + 1)! : ℝ) := by rw [one_mul]

/-- Taylor remainder bound for `Real.sin` against `sinTaylor13`:
`|Real.sin x - sinTaylor13 x| ≤ R ^ 15 / 15!` whenever `|x| ≤ R`. -/
theorem abs_sin_sub_sinTaylor13_le {x R : ℝ} (hx : |x| ≤ R) :
    |Real.sin x - sinTaylor13 x| ≤ R ^ 15 / (15 ! : ℝ) :=
  abs_sub_taylor_le hx Real.contDiff_sin (by simp) (fun _ hy ↦ taylorWithinEval_sin_14_eq hy)
    (norm_iteratedDeriv_sin_le 15)

/-- Taylor remainder bound for `Real.cos` against `cosTaylor14`:
`|Real.cos x - cosTaylor14 x| ≤ R ^ 16 / 16!` whenever `|x| ≤ R`. -/
theorem abs_cos_sub_cosTaylor14_le {x R : ℝ} (hx : |x| ≤ R) :
    |Real.cos x - cosTaylor14 x| ≤ R ^ 16 / (16 ! : ℝ) :=
  abs_sub_taylor_le hx Real.contDiff_cos (by simp) (fun _ hy ↦ taylorWithinEval_cos_15_eq hy)
    (norm_iteratedDeriv_cos_le 16)

/-- Uniform `2 ^ (-40)` remainder bound for `sinTaylor13` on `[-1, 1]`. -/
theorem abs_sin_sub_sinTaylor13_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - sinTaylor13 x| ≤ 1 / (2 ^ 40 : ℝ) :=
  le_trans (abs_sin_sub_sinTaylor13_le hx) (by norm_num [Nat.factorial])

/-- Uniform `2 ^ (-40)` remainder bound for `cosTaylor14` on `[-1, 1]`. -/
theorem abs_cos_sub_cosTaylor14_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosTaylor14 x| ≤ 1 / (2 ^ 40 : ℝ) :=
  le_trans (abs_cos_sub_cosTaylor14_le hx) (by norm_num [Nat.factorial])

/-! ### Part B: Quadrant Reduction and 20-Decimal-Digit Bounds on `π / 2` -/

private lemma emod_four_cases (k : ℤ) :
    k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  omega

private lemma add_int_mul_pi_div_two_decomp (y : ℝ) (k : ℤ) :
    y + (k : ℝ) * (Real.pi / 2) =
      (y + ((k % 4 : ℤ) : ℝ) * (Real.pi / 2)) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
  have hk : (k : ℝ) = ((k % 4 : ℤ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : k = k % 4 + 4 * (k / 4))
  rw [hk]
  ring

/-- Quadrant-reduction identity for `Real.sin (y + k * (π / 2))` indexed by `k % 4`. -/
theorem sin_add_int_mul_pi_div_two (y : ℝ) (k : ℤ) :
    Real.sin (y + (k : ℝ) * (Real.pi / 2)) =
      if k % 4 = 0 then Real.sin y
      else if k % 4 = 1 then Real.cos y
      else if k % 4 = 2 then -Real.sin y
      else -Real.cos y := by
  rw [add_int_mul_pi_div_two_decomp, Real.sin_add_int_mul_two_pi]
  rcases emod_four_cases k with h | h | h | h <;> simp only [h]
  · simp
  · simp [Real.sin_add_pi_div_two]
  · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_add_pi]
  · rw [show y + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (y + Real.pi) + Real.pi / 2 by push_cast; ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi]
    simp

/-- Quadrant-reduction identity for `Real.cos (y + k * (π / 2))` indexed by `k % 4`. -/
theorem cos_add_int_mul_pi_div_two (y : ℝ) (k : ℤ) :
    Real.cos (y + (k : ℝ) * (Real.pi / 2)) =
      if k % 4 = 0 then Real.cos y
      else if k % 4 = 1 then -Real.sin y
      else if k % 4 = 2 then -Real.cos y
      else Real.sin y := by
  have h : y + (k : ℝ) * (Real.pi / 2) + Real.pi / 2 =
      y + ((k + 1 : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
  rw [← Real.sin_add_pi_div_two, h, sin_add_int_mul_pi_div_two]
  rcases emod_four_cases k with hk | hk | hk | hk <;> simp [hk, Int.add_emod]

/-- Lower `2 ^ 52`-scaled integer bound for `Real.pi / 2`. -/
@[expose] def pi2Scale52Lo : ℤ := 7074237752028440

/-- Upper `2 ^ 52`-scaled integer bound for `Real.pi / 2`. -/
@[expose] def pi2Scale52Hi : ℤ := 7074237752028441

/-- Tight `2 ^ 52`-scaled interval enclosing `Real.pi / 2`. -/
@[expose] def piDivTwoScale52 : ScaledInterval := ⟨pi2Scale52Lo, pi2Scale52Hi⟩

/-- Soundness of `piDivTwoScale52` at scale `2 ^ 52` via 20-decimal-digit bounds on `Real.pi`. -/
theorem mem_piDivTwoScale52 : piDivTwoScale52.mem (2 ^ 52) (Real.pi / 2) := by
  rw [ScaledInterval.mem_mk]
  dsimp only [piDivTwoScale52, pi2Scale52Lo, pi2Scale52Hi]
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  constructor <;> norm_num <;> linarith

end NumericalAnalysis

/-! ### Part C: Computable `ScaledInterval` Trigonometric Evaluators -/

namespace ScaledInterval

/-- Convex hull `[min I.lo J.lo, max I.hi J.hi]` of two scaled intervals. -/
@[expose] def hull (I J : ScaledInterval) : ScaledInterval :=
  ⟨Min.min I.lo J.lo, Max.max I.hi J.hi⟩

/-- Soundness of `ScaledInterval.hull`. -/
theorem mem_hull {S : ℕ} {I J : ScaledInterval} {x : ℝ}
    (h : I.mem S x ∨ J.mem S x) : (I.hull J).mem S x := by
  rcases h with hx | hx
  · exact mem_of_le (min_le_left _ _) (le_max_left _ _) hx
  · exact mem_of_le (min_le_right _ _) (le_max_right _ _) hx

/-- Exact integer scalar multiplication `k * I` on `ScaledInterval`. -/
@[expose] def scaleInt (k : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- Soundness of `ScaledInterval.scaleInt` at any scale `S`. -/
theorem mem_scaleInt {S : ℕ} (k : ℤ) {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    (I.scaleInt k).mem S ((k : ℝ) * x) := by
  rw [scaleInt, mem_def]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hkR, mul_le_mul_of_nonneg_left hx.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hkR, mul_le_mul_of_nonpos_left hx.1 hkR⟩

/-- Outward rescaling of a `ScaledInterval` from scale `S₁` to scale `S₂`. -/
@[expose] def rescale (S₁ S₂ : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨floorDiv (I.lo * S₂) S₁, ceilDiv (I.hi * S₂) S₁⟩

/-- Soundness of `ScaledInterval.rescale` for positive scales `S₁, S₂`. -/
theorem mem_rescale {S₁ S₂ : ℕ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S₁ x) : (I.rescale S₁ S₂).mem S₂ x := by
  have h1 : (0 : ℝ) < S₁ := Nat.cast_pos.mpr hS₁
  have h2 : (0 : ℝ) < S₂ := Nat.cast_pos.mpr hS₂
  rw [rescale, mem_def]
  refine ⟨le_trans (div_le_div_of_nonneg_right (floorDiv_le_div hS₁) h2.le) ?_,
    le_trans ?_ (div_le_div_of_nonneg_right (div_le_ceilDiv hS₁) h2.le)⟩
  · convert hx.1 using 1; push_cast; field_simp
  · convert hx.2 using 1; push_cast; field_simp

/-- Exact scale lifting `I ↦ K * I` from scale `S` to scale `S * K`. -/
@[expose] def liftScale (K : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨I.lo * K, I.hi * K⟩

/-- Soundness of `ScaledInterval.liftScale` for positive multiplier `K`. -/
theorem mem_liftScale {S K : ℕ} (hK : 0 < K) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : (liftScale K I).mem (S * K) x := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simpa [liftScale, mem_def, mul_div_mul_right _ _ hKR.ne'] using hx

/-- Outward scale projection from scale `S * K` to scale `S`. -/
@[expose] def projScale (K : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨floorDiv I.lo K, ceilDiv I.hi K⟩

/-- Soundness of `ScaledInterval.projScale` for positive scales `S` and `K`. -/
theorem mem_projScale {S K : ℕ} (hS : 0 < S) (hK : 0 < K) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem (S * K) x) : (projScale K I).mem S x := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [projScale, mem_def]
  refine ⟨le_trans (div_le_div_of_nonneg_right (floorDiv_le_div hK) hSR.le) ?_,
    le_trans ?_ (div_le_div_of_nonneg_right (div_le_ceilDiv hK) hSR.le)⟩
  · convert hx.1 using 1; push_cast; rw [div_div, mul_comm (K : ℝ) (S : ℝ)]
  · convert hx.2 using 1; push_cast; rw [div_div, mul_comm (K : ℝ) (S : ℝ)]

/-- Endpoint clamping to `[lo, hi]` on `ScaledInterval`. -/
@[expose] def clampBounds (lo hi : ℤ) (I : ScaledInterval) : ScaledInterval :=
  ⟨Max.max lo I.lo, Min.min hi I.hi⟩

/-- Soundness of `ScaledInterval.clampBounds` for positive scale `S`. -/
theorem mem_clampBounds {S : ℕ} (hS : 0 < S) {lo hi : ℤ} {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) (hlo : (lo : ℝ) / S ≤ x) (hhi : x ≤ (hi : ℝ) / S) :
    (clampBounds lo hi I).mem S x := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [clampBounds, mem_def, Int.cast_max, Int.cast_min, div_le_iff₀ hSR, le_div_iff₀ hSR]
  exact ⟨max_le ((div_le_iff₀ hSR).mp hlo) ((div_le_iff₀ hSR).mp hx.1),
    le_min ((le_div_iff₀ hSR).mp hhi) ((le_div_iff₀ hSR).mp hx.2)⟩

/-- Kernel WHNF-forcing identity on `ℤ` that reduces an integer expression to an explicit
`Int.ofNat` or `Int.negSucc` constructor value. -/
@[expose] def forceInt : ℤ → ℤ
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.negSucc n

/-- `forceInt` is extensionally the identity on `ℤ`. -/
@[simp]
theorem forceInt_eq (z : ℤ) : forceInt z = z := by
  cases z <;> rfl

/-- WHNF-forcing identity on `ScaledInterval` reducing both integer endpoints to explicit
constructor normal form during kernel evaluation (`by decide`). -/
@[expose] def force (I : ScaledInterval) : ScaledInterval :=
  ⟨forceInt I.lo, forceInt I.hi⟩

/-- `ScaledInterval.force` is extensionally the identity. -/
@[simp]
theorem force_eq (I : ScaledInterval) : I.force = I := by
  rcases I with ⟨lo, hi⟩
  simp [force]

/-- Strict continuation-passing combinator on `ScaledInterval` that reduces both integer
endpoints of `I` to constructor normal form and pops their stack frames before evaluating `k`. -/
@[expose, inline]
def bindStrict {β : Type*} (I : ScaledInterval) (k : ScaledInterval → β) : β :=
  match I.lo, I.hi with
  | Int.ofNat l, Int.ofNat h => k ⟨Int.ofNat l, Int.ofNat h⟩
  | Int.ofNat l, Int.negSucc h => k ⟨Int.ofNat l, Int.negSucc h⟩
  | Int.negSucc l, Int.ofNat h => k ⟨Int.negSucc l, Int.ofNat h⟩
  | Int.negSucc l, Int.negSucc h => k ⟨Int.negSucc l, Int.negSucc h⟩

/-- `ScaledInterval.bindStrict` is extensionally function application `k I`. -/
@[simp]
theorem bindStrict_eq {β : Type*} (I : ScaledInterval) (k : ScaledInterval → β) :
    I.bindStrict k = k I := by
  rcases I with ⟨⟨l⟩ | ⟨l⟩, ⟨h⟩ | ⟨h⟩⟩ <;> rfl

/-- Pure-integer outward enclosure of `1 / d` at scale `W` for kernel-primitive evaluation. -/
@[expose] def invNatScaled (W d : ℕ) : ScaledInterval :=
  (⟨floorDiv (W : ℤ) d, ceilDiv (W : ℤ) d⟩ : ScaledInterval).force

/-- Soundness of `ScaledInterval.invNatScaled` for positive scale `W` and denominator `d`. -/
theorem mem_invNatScaled {W d : ℕ} (hW : 0 < W) (hd : 0 < d) :
    (invNatScaled W d).mem W (1 / (d : ℝ)) := by
  have hWR : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [invNatScaled, force_eq, mem_def, div_le_iff₀ hWR, le_div_iff₀ hWR, one_div_mul_eq_div]
  exact ⟨by simpa using floorDiv_le_div (a := (W : ℤ)) hd,
    by simpa using div_le_ceilDiv (a := (W : ℤ)) hd⟩

/-- Single positive Horner step `T * acc + invNatScaled W d` at scale `W`. -/
@[expose] def hornerStepPos (W : ℕ) (T acc : ScaledInterval) (d : ℕ) : ScaledInterval :=
  (T.mul W acc).add (invNatScaled W d)

/-- Single negative Horner step `T * acc - invNatScaled W d` at scale `W`. -/
@[expose] def hornerStepNeg (W : ℕ) (T acc : ScaledInterval) (d : ℕ) : ScaledInterval :=
  (T.mul W acc).add (invNatScaled W d).neg

/-- Soundness of `ScaledInterval.hornerStepPos`. -/
theorem mem_hornerStepPos {W d : ℕ} (hW : 0 < W) (hd : 0 < d)
    {T acc : ScaledInterval} {t a : ℝ} (hT : T.mem W t) (ha : acc.mem W a) :
    (hornerStepPos W T acc d).mem W (t * a + 1 / (d : ℝ)) :=
  mem_add (mem_mul hW hT ha) (mem_invNatScaled hW hd)

/-- Soundness of `ScaledInterval.hornerStepNeg`. -/
theorem mem_hornerStepNeg {W d : ℕ} (hW : 0 < W) (hd : 0 < d)
    {T acc : ScaledInterval} {t a : ℝ} (hT : T.mem W t) (ha : acc.mem W a) :
    (hornerStepNeg W T acc d).mem W (t * a + (-(1 / (d : ℝ)))) :=
  mem_add (mem_mul hW hT ha) (mem_neg (mem_invNatScaled hW hd))

/-- Pure-integer Horner evaluation of `sinTaylor13` at scale `W` using strict CPS reduction. -/
@[expose] def sinTaylor13Scaled (W : ℕ) (Y : ScaledInterval) : ScaledInterval :=
  (Y.sq W).bindStrict fun T ↦
  (invNatScaled W 6227020800).bindStrict fun a6 ↦
  (hornerStepNeg W T a6 39916800).bindStrict fun a5 ↦
  (hornerStepPos W T a5 362880).bindStrict fun a4 ↦
  (hornerStepNeg W T a4 5040).bindStrict fun a3 ↦
  (hornerStepPos W T a3 120).bindStrict fun a2 ↦
  (hornerStepNeg W T a2 6).bindStrict fun a1 ↦
  ((T.mul W a1).add (ofInt W 1)).bindStrict fun a0 ↦
  (Y.mul W a0).force

/-- Soundness of `ScaledInterval.sinTaylor13Scaled` for positive scale `W`. -/
theorem mem_sinTaylor13Scaled {W : ℕ} (hW : 0 < W) {Y : ScaledInterval} {y : ℝ}
    (hy : Y.mem W y) :
    (sinTaylor13Scaled W Y).mem W (NumericalAnalysis.sinTaylor13 y) := by
  unfold sinTaylor13Scaled
  simp only [bindStrict_eq, force_eq]
  rw [NumericalAnalysis.sinTaylor13_eq_horner]
  have hT := mem_sq hW hy
  have hOne : (ofInt W 1).mem W 1 := by simpa using mem_ofInt hW 1
  exact mem_mul hW hy (mem_add (mem_mul hW hT
    (mem_hornerStepNeg hW (by positivity) hT
      (mem_hornerStepPos hW (by positivity) hT
        (mem_hornerStepNeg hW (by positivity) hT
          (mem_hornerStepPos hW (by positivity) hT
            (mem_hornerStepNeg hW (by positivity) hT
              (mem_invNatScaled hW (by positivity)))))))) hOne)

/-- Pure-integer Horner evaluation of `cosTaylor14` at scale `W` using strict CPS reduction. -/
@[expose] def cosTaylor14Scaled (W : ℕ) (Y : ScaledInterval) : ScaledInterval :=
  (Y.sq W).bindStrict fun T ↦
  (invNatScaled W 87178291200).neg.bindStrict fun a7 ↦
  (hornerStepPos W T a7 479001600).bindStrict fun a6 ↦
  (hornerStepNeg W T a6 3628800).bindStrict fun a5 ↦
  (hornerStepPos W T a5 40320).bindStrict fun a4 ↦
  (hornerStepNeg W T a4 720).bindStrict fun a3 ↦
  (hornerStepPos W T a3 24).bindStrict fun a2 ↦
  (hornerStepNeg W T a2 2).bindStrict fun a1 ↦
  ((T.mul W a1).add (ofInt W 1)).force

/-- Soundness of `ScaledInterval.cosTaylor14Scaled` for positive scale `W`. -/
theorem mem_cosTaylor14Scaled {W : ℕ} (hW : 0 < W) {Y : ScaledInterval} {y : ℝ}
    (hy : Y.mem W y) :
    (cosTaylor14Scaled W Y).mem W (NumericalAnalysis.cosTaylor14 y) := by
  unfold cosTaylor14Scaled
  simp only [bindStrict_eq, force_eq]
  rw [NumericalAnalysis.cosTaylor14_eq_horner]
  have hT := mem_sq hW hy
  have hOne : (ofInt W 1).mem W 1 := by simpa using mem_ofInt hW 1
  exact mem_add (mem_mul hW hT
    (mem_hornerStepNeg hW (by positivity) hT
      (mem_hornerStepPos hW (by positivity) hT
        (mem_hornerStepNeg hW (by positivity) hT
          (mem_hornerStepPos hW (by positivity) hT
            (mem_hornerStepNeg hW (by positivity) hT
              (mem_hornerStepPos hW (by positivity) hT
                (mem_neg (mem_invNatScaled hW (by positivity)))))))))) hOne

/-- Widen by Taylor remainder `remW`, project from `S * K` to `S`, and clamp to `[-S, S]`. -/
@[expose] def finishTrig (S K : ℕ) (remW : ℤ) (A : ScaledInterval) : ScaledInterval :=
  A.bindStrict fun B ↦
  (clampBounds (-(S : ℤ)) (S : ℤ) (projScale K ⟨B.lo - remW, B.hi + remW⟩)).force

/-- Soundness of `ScaledInterval.finishTrig` for positive `S` and `K`. -/
theorem mem_finishTrig {S K : ℕ} (hS : 0 < S) (hK : 0 < K)
    {A : ScaledInterval} {v u : ℝ} (hA : A.mem (S * K) v)
    (huv : |u - v| ≤ 1 / (2 ^ 40 : ℝ)) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    (finishTrig S K (ceilDiv ((S * K : ℕ) : ℤ) (2 ^ 40)) A).mem S u := by
  rw [finishTrig, bindStrict_eq, force_eq]
  set W : ℕ := S * K
  have hW : 0 < W := Nat.mul_pos hS hK
  have hWR : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set remW : ℤ := ceilDiv (W : ℤ) (2 ^ 40)
  have hrem : 1 / (2 ^ 40 : ℝ) ≤ (remW : ℝ) / W := by
    have h0 := div_le_ceilDiv (a := (W : ℤ)) (b := 2 ^ 40) (by positivity)
    have h1 : (W : ℝ) ≤ (remW : ℝ) * ((2 ^ 40 : ℕ) : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (by simpa [remW] using h0)
    have hpow : ((2 ^ 40 : ℕ) : ℝ) = (2 : ℝ) ^ 40 := by norm_num
    rw [div_le_div_iff₀ (by positivity) hWR, one_mul, ← hpow]
    exact h1
  have hwid : (⟨A.lo - remW, A.hi + remW⟩ : ScaledInterval).mem W u := by
    rw [mem_mk, Int.cast_sub, Int.cast_add, sub_div, add_div]
    obtain ⟨hsub1, hsub2⟩ := abs_sub_le_iff.mp huv
    exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
  refine mem_clampBounds hS (mem_projScale hS hK hwid) ?_ ?_
  · push_cast; rw [neg_div, div_self hSR.ne']; exact hu1
  · push_cast; rw [div_self hSR.ne']; exact hu2

/-- Quadrant index `k ≈ round(mid(I) / (π / 2))` clamped to `|k| ≤ 2 ^ 20`. -/
@[expose] def quadrantIndex (S : ℕ) (I : ScaledInterval) : ℤ :=
  let num : ℤ := (I.lo + I.hi) * (2 ^ 52 : ℤ)
  let den : ℕ := 2 * S * NumericalAnalysis.pi2Scale52Lo.toNat
  let kRaw := floorDiv (2 * num + (den : ℤ)) (2 * den)
  forceInt (Max.max (-(2 ^ 20 : ℤ)) (Min.min (2 ^ 20 : ℤ) kRaw))

/-- Unified quadrant-reduced Taylor evaluator for `sin (x + shift * π / 2)` at scale `S`. -/
@[expose] def evalQuad (S : ℕ) (I : ScaledInterval) (shift : ℤ) : ScaledInterval :=
  if S = 0 then ⟨0, 0⟩
  else
    let K : ℕ := 2 ^ 20
    let W : ℕ := S * K
    let k := quadrantIndex S I
    (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) W).bindStrict fun pi2W ↦
    ((liftScale K I).sub (pi2W.scaleInt k)).bindStrict fun Y ↦
    if -(W : ℤ) ≤ Y.lo ∧ Y.hi ≤ (W : ℤ) then
      let remW := forceInt (ceilDiv (W : ℤ) (2 ^ 40))
      let q := (k + shift) % 4
      if q = 0 then finishTrig S K remW (sinTaylor13Scaled W Y)
      else if q = 1 then finishTrig S K remW (cosTaylor14Scaled W Y)
      else if q = 2 then (finishTrig S K remW (sinTaylor13Scaled W Y)).neg
      else (finishTrig S K remW (cosTaylor14Scaled W Y)).neg
    else ⟨-(S : ℤ), (S : ℤ)⟩

/-- Soundness of `ScaledInterval.evalQuad` at any positive scale `S`. -/
theorem mem_evalQuad {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) (shift : ℤ) :
    (evalQuad S I shift).mem S (Real.sin (x + (shift : ℝ) * (Real.pi / 2))) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [evalQuad]
  simp only [hS.ne', ↓reduceIte, bindStrict_eq]
  set K : ℕ := 2 ^ 20
  have hK : 0 < K := by positivity
  set W : ℕ := S * K
  have hW : 0 < W := Nat.mul_pos hS hK
  have hWR : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  set k : ℤ := quadrantIndex S I
  set pi2W := NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) W
  set Y := (liftScale K I).sub (pi2W.scaleInt k)
  set y : ℝ := x - (k : ℝ) * (Real.pi / 2)
  have hxEq : x + (shift : ℝ) * (Real.pi / 2) = y + ((k + shift : ℤ) : ℝ) * (Real.pi / 2) := by
    push_cast; ring
  have hY : Y.mem W y :=
    mem_sub (mem_liftScale hK hx) (mem_scaleInt k (mem_rescale (by positivity) hW
      NumericalAnalysis.mem_piDivTwoScale52))
  by_cases hRange : -(W : ℤ) ≤ Y.lo ∧ Y.hi ≤ (W : ℤ)
  · simp only [hRange]
    have hyAbs : |y| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_trans (by rw [le_div_iff₀ hWR, neg_one_mul]; exact_mod_cast hRange.1) hY.1,
        le_trans hY.2 (by rw [div_le_one hWR]; exact_mod_cast hRange.2)⟩
    have hSinY : (finishTrig S K (forceInt (ceilDiv (W : ℤ) (2 ^ 40)))
        (sinTaylor13Scaled W Y)).mem S (Real.sin y) :=
      forceInt_eq _ ▸ mem_finishTrig hS hK (mem_sinTaylor13Scaled hW hY)
        (NumericalAnalysis.abs_sin_sub_sinTaylor13_le_of_abs_le_one hyAbs)
        (Real.neg_one_le_sin y) (Real.sin_le_one y)
    have hCosY : (finishTrig S K (forceInt (ceilDiv (W : ℤ) (2 ^ 40)))
        (cosTaylor14Scaled W Y)).mem S (Real.cos y) :=
      forceInt_eq _ ▸ mem_finishTrig hS hK (mem_cosTaylor14Scaled hW hY)
        (NumericalAnalysis.abs_cos_sub_cosTaylor14_le_of_abs_le_one hyAbs)
        (Real.neg_one_le_cos y) (Real.cos_le_one y)
    rw [hxEq, NumericalAnalysis.sin_add_int_mul_pi_div_two]
    rcases NumericalAnalysis.emod_four_cases (k + shift) with h | h | h | h <;> simp only [h]
    · exact hSinY
    · exact hCosY
    · exact mem_neg hSinY
    · exact mem_neg hCosY
  · simp only [hRange, ↓reduceIte, mem_mk]
    push_cast; rw [neg_div, div_self hSR.ne']
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

/-- Fast computable `ScaledInterval` sine evaluator at scale `S`. -/
@[expose] def sin (S : ℕ) (I : ScaledInterval) : ScaledInterval := evalQuad S I 0

/-- Soundness of `ScaledInterval.sin` at any positive scale `S`. -/
theorem mem_sin {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) : (I.sin S).mem S (Real.sin x) := by
  simpa [sin] using mem_evalQuad hS hx 0

/-- Fast computable `ScaledInterval` cosine evaluator at scale `S`. -/
@[expose] def cos (S : ℕ) (I : ScaledInterval) : ScaledInterval := evalQuad S I 1

/-- Soundness of `ScaledInterval.cos` at any positive scale `S`. -/
theorem mem_cos {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) : (I.cos S).mem S (Real.cos x) := by
  have h := mem_evalQuad hS hx 1
  rw [Int.cast_one, one_mul, Real.sin_add_pi_div_two] at h
  exact h

private lemma arccos_cos_eq_abs_of_abs_le_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    Real.arccos (Real.cos y) = |y| := by
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    exact Real.arccos_cos hy0 (le_trans (le_abs_self y) hy)
  · rw [abs_of_nonpos hy0, ← Real.cos_neg]
    exact Real.arccos_cos (neg_nonneg.mpr hy0) (le_trans (neg_le_abs y) hy)

private lemma arccos_cos_eq_of_nonneg_le_two_pi {y : ℝ} (hy0 : 0 ≤ y)
    (hy2 : y ≤ 2 * Real.pi) :
    Real.arccos (Real.cos y) = if y ≤ Real.pi then y else 2 * Real.pi - y := by
  split_ifs with hypi
  · exact Real.arccos_cos hy0 hypi
  · have hlt : Real.pi < y := lt_of_not_ge hypi
    rw [← Real.cos_two_pi_sub]
    exact Real.arccos_cos (by linarith) (by linarith)

private lemma arccos_cos_eq_of_neg_ge_neg_two_pi {y : ℝ} (hy2 : -(2 * Real.pi) ≤ y)
    (hy0 : y ≤ 0) :
    Real.arccos (Real.cos y) = if -Real.pi ≤ y then -y else 2 * Real.pi + y := by
  split_ifs with hypi
  · rw [← Real.cos_neg]
    exact Real.arccos_cos (by linarith) (by linarith)
  · have hlt : y < -Real.pi := lt_of_not_ge hypi
    have hcos : Real.cos (2 * Real.pi + y) = Real.cos y := by simp [add_comm]
    rw [← hcos]
    exact Real.arccos_cos (by linarith) (by linarith)

private lemma mul_cast_div_le {a b : ℤ} {c : ℕ} {x : ℝ}
    (h : (b : ℝ) / c ≤ x) (ha : 0 ≤ a) : ((a * b : ℤ) : ℝ) / c ≤ a * x := by
  rw [Int.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by exact_mod_cast ha)

private lemma le_mul_cast_div {a b : ℤ} {c : ℕ} {x : ℝ}
    (h : x ≤ (b : ℝ) / c) (ha : 0 ≤ a) : a * x ≤ ((a * b : ℤ) : ℝ) / c := by
  rw [Int.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by exact_mod_cast ha)

private lemma piTwoW_bounds {S K : ℕ} (hS : 0 < S) (hK : 0 < K) :
    (2 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).lo : ℝ) / (S * K) ≤
      Real.pi ∧
    (⟨4 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).lo,
      4 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).hi⟩ :
      ScaledInterval).mem (S * K) (2 * Real.pi) ∧
    Real.pi ≤ (ceilDiv (2 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).hi)
      K : ℝ) / S := by
  have hpi2 := mem_rescale (by positivity) (Nat.mul_pos hS hK) NumericalAnalysis.mem_piDivTwoScale52
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hlo : (2 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).lo : ℝ) /
      (S * K) ≤ Real.pi := by
    have h := mul_cast_div_le hpi2.1 (by decide : (0 : ℤ) ≤ 2)
    rw [Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, h2pi] at h; exact h
  have hhi : Real.pi ≤
      (2 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).hi : ℝ) / (S * K) := by
    have h := le_mul_cast_div hpi2.2 (by decide : (0 : ℤ) ≤ 2)
    rw [Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, h2pi] at h; exact h
  refine ⟨hlo, ⟨?_, ?_⟩, ?_⟩
  · have h := mul_cast_div_le hpi2.1 (by decide : (0 : ℤ) ≤ 4)
    rwa [show ((4 : ℤ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by norm_num; ring] at h
  · have h := le_mul_cast_div hpi2.2 (by decide : (0 : ℤ) ≤ 4)
    rwa [show ((4 : ℤ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by norm_num; ring] at h
  · have hc := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := 2 * (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) (S * K)).hi)
        hK) hSR.le
    refine le_trans hhi (le_trans ?_ hc)
    rw [Int.cast_mul, Int.cast_ofNat, div_div, mul_comm (K : ℝ) (S : ℝ)]

/-- Fast computable `ScaledInterval` principal-angle evaluator enclosing
`Real.arccos (Real.cos x)` in `[0, π]` at scale `S`. -/
@[expose] def angleNorm (S : ℕ) (I : ScaledInterval) : ScaledInterval :=
  if S = 0 then ⟨0, 0⟩
  else
    let K : ℕ := 2 ^ 20
    let W : ℕ := S * K
    (NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) W).bindStrict fun pi2W ↦
    let piLoW : ℤ := 2 * pi2W.lo
    let piHiW : ℤ := 2 * pi2W.hi
    let twoPiW : ScaledInterval := ⟨4 * pi2W.lo, 4 * pi2W.hi⟩
    let piHiS : ℤ := ceilDiv piHiW K
    let num : ℤ := (I.lo + I.hi) * (2 ^ 52 : ℤ)
    let den : ℕ := 8 * S * NumericalAnalysis.pi2Scale52Lo.toNat
    let kRaw := floorDiv (2 * num + (den : ℤ)) (2 * den)
    let k := Max.max (-(2 ^ 20 : ℤ)) (Min.min (2 ^ 20 : ℤ) kRaw)
    ((liftScale K I).sub (twoPiW.scaleInt k)).bindStrict fun Y ↦
    let finish := fun (A : ScaledInterval) ↦ (clampBounds 0 piHiS (projScale K A)).force
    if -piLoW ≤ Y.lo ∧ Y.hi ≤ piLoW then finish Y.abs
    else if 0 ≤ Y.lo ∧ Y.hi ≤ 2 * piLoW then finish (Y.hull (twoPiW.sub Y))
    else if -(2 * piLoW) ≤ Y.lo ∧ Y.hi ≤ 0 then finish (Y.neg.hull (twoPiW.add Y))
    else ⟨0, piHiS⟩

/-- Soundness of `ScaledInterval.angleNorm` at any positive scale `S`. -/
theorem mem_angleNorm {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) :
    (I.angleNorm S).mem S (Real.arccos (Real.cos x)) := by
  rw [angleNorm]
  simp only [hS.ne', ↓reduceIte, bindStrict_eq, force_eq]
  set K : ℕ := 2 ^ 20
  have hK : 0 < K := by positivity
  set W : ℕ := S * K
  have hW : 0 < W := Nat.mul_pos hS hK
  have hWR : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  set pi2W := NumericalAnalysis.piDivTwoScale52.rescale (2 ^ 52) W
  set piLoW : ℤ := 2 * pi2W.lo
  set piHiW : ℤ := 2 * pi2W.hi
  set twoPiW : ScaledInterval := ⟨4 * pi2W.lo, 4 * pi2W.hi⟩
  set piHiS : ℤ := ceilDiv piHiW K
  obtain ⟨hpiLoW0, htwoPiW0, hpiHiS0⟩ := piTwoW_bounds hS hK
  have hpiLoW : (piLoW : ℝ) / W ≤ Real.pi := by
    simpa only [piLoW, pi2W, W, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul] using hpiLoW0
  have htwoPiW : twoPiW.mem W (2 * Real.pi) := by
    simpa only [twoPiW, pi2W, W, Nat.cast_mul] using htwoPiW0
  have hpiHiS : Real.pi ≤ (piHiS : ℝ) / S := by
    simpa only [piHiS, piHiW, pi2W, W] using hpiHiS0
  have h0S : ((0 : ℤ) : ℝ) / S ≤ Real.arccos (Real.cos x) := by
    rw [Int.cast_zero, zero_div]; exact Real.arccos_nonneg _
  have hpiS : Real.arccos (Real.cos x) ≤ (piHiS : ℝ) / S :=
    le_trans (Real.arccos_le_pi _) hpiHiS
  set num : ℤ := (I.lo + I.hi) * (2 ^ 52 : ℤ)
  set den : ℕ := 8 * S * NumericalAnalysis.pi2Scale52Lo.toNat
  set kRaw := floorDiv (2 * num + (den : ℤ)) (2 * den)
  set k := Max.max (-(2 ^ 20 : ℤ)) (Min.min (2 ^ 20 : ℤ) kRaw)
  set Y := (liftScale K I).sub (twoPiW.scaleInt k)
  set y : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hY : Y.mem W y := mem_sub (mem_liftScale hK hx) (mem_scaleInt k htwoPiW)
  have hcos : Real.cos x = Real.cos y := by
    rw [show x = y + (k : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [hcos] at h0S hpiS ⊢
  split_ifs with h1 h2 h3
  · have hyAbs : |y| ≤ Real.pi := by
      rw [abs_le]
      have hlo : -Real.pi ≤ (Y.lo : ℝ) / W := by
        have := div_le_div_of_nonneg_right (by exact_mod_cast h1.1 : -(piLoW : ℝ) ≤ Y.lo) hWR.le
        rw [neg_div] at this; linarith
      exact ⟨le_trans hlo hY.1,
        le_trans hY.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h1.2) hWR.le) hpiLoW)⟩
    rw [arccos_cos_eq_abs_of_abs_le_pi hyAbs] at h0S hpiS ⊢
    exact mem_clampBounds hS (mem_projScale hS hK (mem_abs hY)) h0S hpiS
  · have hy0 : 0 ≤ y := le_trans (div_nonneg (by exact_mod_cast h2.1) hWR.le) hY.1
    have hy2 : y ≤ 2 * Real.pi := by
      have := div_le_div_of_nonneg_right (Int.cast_le.mpr h2.2) hWR.le
      simp only [Int.cast_mul, Int.cast_ofNat, mul_div_assoc] at this; linarith [hY.2]
    have hmem : (Y.hull (twoPiW.sub Y)).mem W (Real.arccos (Real.cos y)) := by
      rw [arccos_cos_eq_of_nonneg_le_two_pi hy0 hy2]
      split_ifs <;> [exact mem_hull (Or.inl hY); exact mem_hull (Or.inr (mem_sub htwoPiW hY))]
    exact mem_clampBounds hS (mem_projScale hS hK hmem) h0S hpiS
  · have hy0 : y ≤ 0 :=
      le_trans hY.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3.2) hWR.le)
    have hy2 : -(2 * Real.pi) ≤ y := by
      have := div_le_div_of_nonneg_right
        (by exact_mod_cast h3.1 : -(2 * (piLoW : ℝ)) ≤ Y.lo) hWR.le
      rw [neg_div, mul_div_assoc] at this; linarith [hY.1]
    have hmem : (Y.neg.hull (twoPiW.add Y)).mem W (Real.arccos (Real.cos y)) := by
      rw [arccos_cos_eq_of_neg_ge_neg_two_pi hy2 hy0]
      split_ifs
      · exact mem_hull (Or.inl (mem_neg hY))
      · exact mem_hull (Or.inr (mem_add htwoPiW hY))
    exact mem_clampBounds hS (mem_projScale hS hK hmem) h0S hpiS
  · exact ⟨h0S, hpiS⟩

end ScaledInterval

/-! ### Part D: Lifted `RatInterval` and `RealInterval` Trigonometric Operations -/

namespace RatInterval

/-- Outward conversion from a `RatInterval` to a `ScaledInterval` at scale `S`. -/
@[expose] def toScaled (S : ℕ) (I : RatInterval) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (I.lo.num * S) I.lo.den,
   ScaledInterval.ceilDiv (I.hi.num * S) I.hi.den⟩

/-- Soundness of `RatInterval.toScaled` for positive scale `S`. -/
theorem mem_toScaled {S : ℕ} (hS : 0 < S) {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    (I.toScaled S).mem S x := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [toScaled, ScaledInterval.mem_mk, div_le_iff₀ hSR, le_div_iff₀ hSR]
  have hlo := ScaledInterval.floorDiv_le_div (a := I.lo.num * S) I.lo.pos
  have hhi := ScaledInterval.div_le_ceilDiv (a := I.hi.num * S) I.hi.pos
  simp only [Int.cast_mul, Int.cast_natCast] at hlo hhi
  have h1 := mul_le_mul_of_nonneg_right hx.1 hSR.le
  have h2 := mul_le_mul_of_nonneg_right hx.2 hSR.le
  rw [Rat.cast_def I.lo, div_mul_eq_mul_div] at h1
  rw [Rat.cast_def I.hi, div_mul_eq_mul_div] at h2
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

/-- Conversion from a `ScaledInterval` at scale `S` back to `RatInterval`. -/
@[expose] def ofScaled (S : ℕ) (I : ScaledInterval) : RatInterval :=
  ⟨(I.lo : ℚ) / S, (Max.max I.lo I.hi : ℚ) / S,
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left I.lo I.hi) (Nat.cast_nonneg S)⟩

/-- Soundness of `RatInterval.ofScaled` for positive scale `S`. -/
theorem mem_ofScaled {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : (ofScaled S I).mem x := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hle : (I.lo : ℚ) ≤ (I.hi : ℚ) := Int.cast_le.mpr
    (Int.cast_le.mp ((div_le_div_iff_of_pos_right hSR).mp (le_trans hx.1 hx.2)))
  rw [ofScaled, mem_def]
  dsimp only
  rw [max_eq_right hle]
  push_cast
  exact hx

/-- Computable `RatInterval` sine enclosure evaluated at internal scale `2 ^ 52`. -/
@[expose] def sin (I : RatInterval) : RatInterval :=
  ofScaled (2 ^ 52) ((I.toScaled (2 ^ 52)).sin (2 ^ 52))

/-- Soundness of `RatInterval.sin`. -/
theorem mem_sin {I : RatInterval} {x : ℝ} (hx : I.mem x) : I.sin.mem (Real.sin x) :=
  mem_ofScaled (by positivity)
    (ScaledInterval.mem_sin (by positivity) (mem_toScaled (by positivity) hx))

/-- Computable `RatInterval` cosine enclosure evaluated at internal scale `2 ^ 52`. -/
@[expose] def cos (I : RatInterval) : RatInterval :=
  ofScaled (2 ^ 52) ((I.toScaled (2 ^ 52)).cos (2 ^ 52))

/-- Soundness of `RatInterval.cos`. -/
theorem mem_cos {I : RatInterval} {x : ℝ} (hx : I.mem x) : I.cos.mem (Real.cos x) :=
  mem_ofScaled (by positivity)
    (ScaledInterval.mem_cos (by positivity) (mem_toScaled (by positivity) hx))

/-- Computable `RatInterval` principal-angle enclosure `Real.arccos (Real.cos x)` at scale
`2 ^ 52`. -/
@[expose] def angleNorm (I : RatInterval) : RatInterval :=
  ofScaled (2 ^ 52) ((I.toScaled (2 ^ 52)).angleNorm (2 ^ 52))

/-- Soundness of `RatInterval.angleNorm`. -/
theorem mem_angleNorm {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    I.angleNorm.mem (Real.arccos (Real.cos x)) :=
  mem_ofScaled (by positivity)
    (ScaledInterval.mem_angleNorm (by positivity) (mem_toScaled (by positivity) hx))

end RatInterval

namespace NumericalAnalysis

noncomputable section

namespace RealInterval

/-- Lipschitz-clamped sine enclosure on `RealInterval`. -/
@[expose] def sin (I : RealInterval) : RealInterval :=
  ⟨Max.max (-1) (Real.sin I.mid - I.rad), Min.min 1 (Real.sin I.mid + I.rad), by
    have hr := I.rad_nonneg
    exact le_min (max_le (by norm_num) (by linarith [Real.sin_le_one I.mid]))
      (max_le (by linarith [Real.neg_one_le_sin I.mid]) (by linarith))⟩

/-- Soundness of `RealInterval.sin`. -/
theorem mem_sin {I : RealInterval} {x : ℝ} (hx : I.mem x) : I.sin.mem (Real.sin x) := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp
    (le_trans (Real.abs_sin_sub_sin_le x I.mid) (abs_sub_mid_le_rad hx))
  exact ⟨max_le (Real.neg_one_le_sin x) (by linarith), le_min (Real.sin_le_one x) (by linarith)⟩

/-- Lipschitz-clamped cosine enclosure on `RealInterval`. -/
@[expose] def cos (I : RealInterval) : RealInterval :=
  ⟨Max.max (-1) (Real.cos I.mid - I.rad), Min.min 1 (Real.cos I.mid + I.rad), by
    have hr := I.rad_nonneg
    exact le_min (max_le (by norm_num) (by linarith [Real.cos_le_one I.mid]))
      (max_le (by linarith [Real.neg_one_le_cos I.mid]) (by linarith))⟩

/-- Soundness of `RealInterval.cos`. -/
theorem mem_cos {I : RealInterval} {x : ℝ} (hx : I.mem x) : I.cos.mem (Real.cos x) := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp
    (le_trans (Real.abs_cos_sub_cos_le x I.mid) (abs_sub_mid_le_rad hx))
  exact ⟨max_le (Real.neg_one_le_cos x) (by linarith), le_min (Real.cos_le_one x) (by linarith)⟩

/-- Principal-angle enclosure `[arccos(I.cos.hi), arccos(I.cos.lo)]` on `RealInterval`. -/
@[expose] def angleNorm (I : RealInterval) : RealInterval :=
  ⟨Real.arccos I.cos.hi, Real.arccos I.cos.lo, Real.arccos_le_arccos I.cos.le⟩

/-- Soundness of `RealInterval.angleNorm`. -/
theorem mem_angleNorm {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    I.angleNorm.mem (Real.arccos (Real.cos x)) := by
  have hcos := mem_cos hx; rw [mem_mk]
  exact ⟨Real.arccos_le_arccos hcos.2, Real.arccos_le_arccos hcos.1⟩

end RealInterval

end

/-! ### Part E: Fast Binary Divide-and-Conquer Iteration & Range Verification -/

private lemma le_two_pow_log2_add_one (n : ℕ) : n ≤ 2 ^ (Nat.log2 n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.log2_eq_log_two]; exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- Binary divide-and-conquer iteration with continuation-passing strictness hook `bind`
reducing intermediate states in `O(1)` kernel stack depth. -/
@[expose] def strictIterProdAux {α : Type*} (f : α → α) (bind : α → (α → α) → α) :
    ℕ → ℕ → α → α
  | 0, n, x => if n = 1 then bind (f x) id else x
  | _ + 1, 0, x => x
  | fuel + 1, n + 1, x =>
    if n + 1 = 1 then bind (f x) id
    else
      let h := (n + 1) / 2
      bind (strictIterProdAux f bind fuel h x) (strictIterProdAux f bind fuel (n + 1 - h))

/-- Binary divide-and-conquer iteration `f^[n] x` bounded by `2 ^ fuel`. -/
@[expose] def iterProdAux {α : Type*} (f : α → α) : ℕ → ℕ → α → α :=
  strictIterProdAux f fun x k ↦ k x

/-- Top-level binary divide-and-conquer iteration with strictness hook `bind`. -/
@[expose] def strictIterProd {α : Type*} (f : α → α) (bind : α → (α → α) → α) (n : ℕ) (x : α) :
    α :=
  strictIterProdAux f bind (Nat.log2 n + 1) n x

/-- Top-level binary divide-and-conquer iteration computing `f^[n] x` in `O(log n)` call depth. -/
@[expose] def iterProd {α : Type*} (f : α → α) (n : ℕ) (x : α) : α :=
  iterProdAux f (Nat.log2 n + 1) n x

/-- Exact equivalence between `strictIterProdAux` and `Function.iterate` whenever `n ≤ 2 ^ fuel`
and `bind x k = k x`. -/
theorem strictIterProdAux_eq_iterate {α : Type*} (f : α → α)
    (bind : α → (α → α) → α) (hbind : ∀ (x : α) (k : α → α), bind x k = k x) :
    ∀ (fuel n : ℕ) (x : α), n ≤ 2 ^ fuel → strictIterProdAux f bind fuel n x = f^[n] x
  | 0, n, x, hn => by
    simp only [Nat.pow_zero] at hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [strictIterProdAux, hbind]
  | _ + 1, 0, x, _ => by simp [strictIterProdAux]
  | fuel + 1, n + 1, x, hn => by
    dsimp only [strictIterProdAux]
    split_ifs with hn1
    · rw [hn1]; simp [hbind]
    · set h := (n + 1) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      rw [hbind, strictIterProdAux_eq_iterate f bind hbind fuel h x (by omega),
        strictIterProdAux_eq_iterate f bind hbind fuel (n + 1 - h) (f^[h] x) (by omega),
        ← Function.iterate_add_apply]
      congr 1; omega

/-- Exact equivalence between `iterProdAux` and `Function.iterate` whenever `n ≤ 2 ^ fuel`. -/
theorem iterProdAux_eq_iterate {α : Type*} (f : α → α) (fuel n : ℕ) (x : α)
    (hn : n ≤ 2 ^ fuel) : iterProdAux f fuel n x = f^[n] x :=
  strictIterProdAux_eq_iterate f (fun x k ↦ k x) (fun _ _ ↦ rfl) fuel n x hn

/-- Exact equivalence between `strictIterProd` and `Function.iterate`. -/
theorem strictIterProd_eq_iterate {α : Type*} (f : α → α)
    (bind : α → (α → α) → α) (hbind : ∀ (x : α) (k : α → α), bind x k = k x)
    (n : ℕ) (x : α) : strictIterProd f bind n x = f^[n] x :=
  strictIterProdAux_eq_iterate f bind hbind (Nat.log2 n + 1) n x (le_two_pow_log2_add_one n)

/-- Exact equivalence between `iterProd` and `Function.iterate`. -/
theorem iterProd_eq_iterate {α : Type*} (f : α → α) (n : ℕ) (x : α) : iterProd f n x = f^[n] x :=
  strictIterProd_eq_iterate f (fun x k ↦ k x) (fun _ _ ↦ rfl) n x

/-- Invariant preservation under `strictIterProdAux`. -/
theorem strictIterProdAux_invariant {α : Type*} (P : α → Prop) (f : α → α)
    (bind : α → (α → α) → α) (hbind : ∀ (x : α) (k : α → α), bind x k = k x)
    (hf : ∀ x, P x → P (f x)) {fuel n : ℕ} {x : α} (hn : n ≤ 2 ^ fuel) (hx : P x) :
    P (strictIterProdAux f bind fuel n x) := by
  rw [strictIterProdAux_eq_iterate f bind hbind fuel n x hn]; clear hn
  induction n generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hf x hx)

/-- Binary divide-and-conquer Boolean range checker over `[lo, lo + len)` bounded by `2 ^ fuel`. -/
@[expose] def checkRangeAux (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else p lo
  | _ + 1, _, 0 => true
  | fuel + 1, lo, len + 1 =>
    if len + 1 = 1 then p lo
    else
      let h := (len + 1) / 2
      checkRangeAux p fuel lo h && checkRangeAux p fuel (lo + h) (len + 1 - h)

/-- Top-level binary divide-and-conquer Boolean range checker over `[lo, lo + len)`. -/
@[expose] def checkRange (p : ℕ → Bool) (lo len : ℕ) : Bool :=
  checkRangeAux p (Nat.log2 len + 1) lo len

/-- Soundness of `checkRangeAux`: if `len ≤ 2 ^ fuel` and `checkRangeAux p fuel lo len = true`,
then `p k = true` for all `lo ≤ k < lo + len`. -/
theorem forall_lt_of_checkRangeAux (p : ℕ → Bool) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel → checkRangeAux p fuel lo len = true →
      ∀ k : ℕ, lo ≤ k → k < lo + len → p k = true
  | 0, lo, len, hlen, hp, k, hk1, hk2 => by
    simp only [Nat.pow_zero] at hlen
    rcases (by omega : len = 0 ∨ len = 1) with rfl | rfl
    · omega
    · simp only [checkRangeAux, one_ne_zero, ↓reduceIte] at hp; obtain rfl : k = lo := (by omega)
      exact hp
  | _ + 1, _, 0, _, _, _, hk1, hk2 => by omega
  | fuel + 1, lo, len + 1, hlen, hp, k, hk1, hk2 => by
    dsimp only [checkRangeAux] at hp
    split_ifs at hp with h1
    · obtain rfl : k = lo := (by omega)
      exact hp
    · set h := (len + 1) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hp
      rcases lt_or_ge k (lo + h) with hlt | hge
      · exact forall_lt_of_checkRangeAux p fuel lo h (by omega) hp1 k hk1 hlt
      · exact forall_lt_of_checkRangeAux p fuel (lo + h) (len + 1 - h) (by omega) hp2 k hge
          (by omega)

/-- Soundness of `checkRange`: if `checkRange p lo len = true`, then `p k = true` for all
`lo ≤ k < lo + len`. -/
theorem forall_lt_of_checkRange (p : ℕ → Bool) (lo len : ℕ) (h : checkRange p lo len = true) :
    ∀ k : ℕ, lo ≤ k → k < lo + len → p k = true :=
  forall_lt_of_checkRangeAux p (Nat.log2 len + 1) lo len (le_two_pow_log2_add_one len) h

end NumericalAnalysis

namespace ScaledInterval

/-- Specialized binary divide-and-conquer iteration on `ScaledInterval` forcing WHNF at every
midpoint join. -/
@[expose] def iterProdAux (f : ScaledInterval → ScaledInterval) (fuel n : ℕ)
    (I : ScaledInterval) : ScaledInterval :=
  NumericalAnalysis.strictIterProdAux f bindStrict fuel n I

/-- Top-level binary divide-and-conquer iteration on `ScaledInterval`. -/
@[expose] def iterProd (f : ScaledInterval → ScaledInterval) (n : ℕ) (I : ScaledInterval) :
    ScaledInterval :=
  NumericalAnalysis.strictIterProd f bindStrict n I

/-- Equivalence between `ScaledInterval.iterProdAux` and `Function.iterate`. -/
theorem iterProdAux_eq_iterate (f : ScaledInterval → ScaledInterval) (fuel n : ℕ)
    (I : ScaledInterval) (hn : n ≤ 2 ^ fuel) : iterProdAux f fuel n I = f^[n] I :=
  NumericalAnalysis.strictIterProdAux_eq_iterate f bindStrict (fun _ _ ↦ bindStrict_eq _ _)
    fuel n I hn

/-- Equivalence between `ScaledInterval.iterProd` and `Function.iterate`. -/
theorem iterProd_eq_iterate (f : ScaledInterval → ScaledInterval) (n : ℕ)
    (I : ScaledInterval) : iterProd f n I = f^[n] I :=
  NumericalAnalysis.strictIterProd_eq_iterate f bindStrict (fun _ _ ↦ bindStrict_eq _ _) n I

/-- Inclusion soundness for `ScaledInterval.iterProdAux`. -/
theorem mem_iterProdAux {S : ℕ} {f : ScaledInterval → ScaledInterval} {g : ℝ → ℝ}
    (hfg : ∀ I x, I.mem S x → (f I).mem S (g x)) {fuel n : ℕ} {I : ScaledInterval} {x : ℝ}
    (hn : n ≤ 2 ^ fuel) (hx : I.mem S x) : (iterProdAux f fuel n I).mem S (g^[n] x) := by
  rw [iterProdAux_eq_iterate f fuel n I hn]; clear hn
  induction n generalizing I x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (hfg I x hx)

/-- Inclusion soundness for `ScaledInterval.iterProd`. -/
theorem mem_iterProd {S : ℕ} {f : ScaledInterval → ScaledInterval} {g : ℝ → ℝ}
    (hfg : ∀ I x, I.mem S x → (f I).mem S (g x)) (n : ℕ) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : (iterProd f n I).mem S (g^[n] x) :=
  mem_iterProdAux hfg (NumericalAnalysis.le_two_pow_log2_add_one n) hx

end ScaledInterval

/-! ### Part F: Kernel Reduction (`by decide`) Smoke Tests -/

namespace NumericalAnalysis

private theorem trig_scale30_smoke :
    let s1 := (ScaledInterval.ofInt (2 ^ 30) 1).sin (2 ^ 30)
    let c1 := (ScaledInterval.ofInt (2 ^ 30) 1).cos (2 ^ 30)
    let s10 := (ScaledInterval.ofInt (2 ^ 30) 10).sin (2 ^ 30)
    let c10 := (ScaledInterval.ofInt (2 ^ 30) (-10)).cos (2 ^ 30)
    let a10 := (ScaledInterval.ofInt (2 ^ 30) 10).angleNorm (2 ^ 30)
    let a0 := (⟨-1, 1⟩ : ScaledInterval).angleNorm (2 ^ 30)
    s1.lo ≤ s1.hi ∧ s1.hi - s1.lo ≤ 4 ∧ 903522585 ≤ s1.lo ∧ s1.hi ≤ 903522595 ∧
      c1.lo ≤ c1.hi ∧ c1.hi - c1.lo ≤ 4 ∧ 580145180 ≤ c1.lo ∧ c1.hi ≤ 580145190 ∧
      s10.lo ≤ s10.hi ∧ s10.hi - s10.lo ≤ 4 ∧ c10.lo ≤ c10.hi ∧ c10.hi - c10.lo ≤ 4 ∧
      a10.lo ≤ a10.hi ∧ a10.hi - a10.lo ≤ 4 ∧ a0.lo = 0 ∧ a0.hi ≤ 2 := by
  decide

private theorem iterProd_checkRange_scale30_smoke :
    let half := ScaledInterval.invNatScaled (2 ^ 30) 2
    let step : ScaledInterval → ScaledInterval := fun I ↦ (I.cos (2 ^ 30)).mul (2 ^ 30) half
    let res := ScaledInterval.iterProd step 64 (ScaledInterval.ofInt (2 ^ 30) 0)
    res.lo ≤ res.hi ∧ res.hi - res.lo ≤ 4 ∧
      checkRange (fun k ↦
        let num : ℤ := (k : ℤ) * (2 ^ 30 : ℤ)
        let I : ScaledInterval := ⟨ScaledInterval.floorDiv num 100, ScaledInterval.ceilDiv num 100⟩
        let s := I.sin (2 ^ 30)
        let c := I.cos (2 ^ 30)
        decide (s.lo ≤ s.hi && c.lo ≤ c.hi)) 0 64 = true := by
  decide

end NumericalAnalysis
