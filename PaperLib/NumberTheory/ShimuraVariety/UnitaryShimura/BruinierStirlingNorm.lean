/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruinier–Stirling Archimedean Green Normalization and Polydisc Jet Envelopes

Develops the classical archimedean Green-current normalization, incomplete-Gamma singularity
constant-term decomposition, quantitative Stirling–Binet factorial discrepancy theory, exact
Chowla–Selberg period cancellation, and unit-polydisc star-product sandwich bounds underlying
Jan Hendrik Bruinier's regularized Borcherds lift calculus (*Borcherds Products on O(2, l) and
Chern Classes of Heegner Divisors*, Lecture Notes in Mathematics **1780**, Springer, 2002,
Chapters 2–3) and Bruinier, Howard, Kudla, Rapoport, and Yang (*Modularity of Generating Series
of Divisors on Unitary Shimura Varieties*, *Astérisque* **421**, 2020, Theorem B and Section 7.2):

1. **Stirling–Binet Factorial Defect and Quantitative Logarithmic Growth**:
   defines `stirlingEntropy`, `stirlingFactorialDefect`, and `tensorStirlingDefect`, establishing
   strict Bregman convexity, rational step bounds `1 / (4 * k + 3) ≤ δ(k + 1) - δ(k) ≤ 1 / (k + 1)`,
   strict monotonicity on `Ici 1`, and quantitative logarithmic divergence.
2. **Bruinier Green Singularity Constant and Universal Chowla–Selberg Discrepancy**:
   defines `bruinierRegConst` as the `r → 0⁺` constant term of `kudlaRadialGreen y r + log r`,
   proves degree-zero scale homogeneity and discrete step-convexity of `stirlingNormFunctional`,
   and proves `normMain - stirlingNormFunctional = tensorStirlingDefect R_ten K_ord`.
3. **Main Theorem (`stirlingNormFunctional_le_normMain_and_le_add_error`) and Step-Gap Sandwich
  Bridges**:
   proves `stirlingNormFunctional_le_normMain_and_le_add_error` matching `main_theorem`,
   compact-polydisc tensor scaling on `r ^ 2 ≤ 3 / 4`, and two-sided bounds on `stepGap`.
4. **Equipped Archimedean Stirling Pairs and Closed Ground Realizations**:
   defines `ArchStirlingPair`, `archStirlingEval`, `archStirlingUpper`, and `BoundedArchStirling`,
   with constant-metric shift invariance and closed evaluations over `Unit`, `Fin 2`, `ℚ`, and
   `CyclotomicField 12 ℚ`.
5. **Single-Hypothesis Sharpness and Boundary Obstructions**:
   establishes five sharpness theorems proving the necessity of `1 ≤ ν σ`, `htensor` (and
   `rad σ < 1`), nonzero remainder allowance, `K_ord`-dependent logarithmic growth, and
   `R_ten ≤ K_ord`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Filter Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open scoped BigOperators NumberField Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm

/-! ### 1. Classical Stirling–Binet Factorial Defect and Bregman Entropy Convexity -/

section StirlingBinetDefect

/-- Continuous Stirling entropy function `x ↦ x * log x - x` forming the leading order-slope term
of `stirlingNormFunctional`. -/
@[expose] noncomputable def stirlingEntropy (x : ℝ) : ℝ :=
  x * Real.log x - x

/-- Definitional unfolding of `stirlingEntropy`. -/
theorem stirlingEntropy_def (x : ℝ) : stirlingEntropy x = x * Real.log x - x := by
  rw [stirlingEntropy]

/-- At `x = 0`, `stirlingEntropy 0 = 0`. -/
@[scoped simp]
theorem stirlingEntropy_zero : stirlingEntropy 0 = 0 := by
  rw [stirlingEntropy_def]
  simp

/-- At `x = 1`, `stirlingEntropy 1 = -1`. -/
@[scoped simp]
theorem stirlingEntropy_one : stirlingEntropy 1 = -1 := by
  rw [stirlingEntropy_def]
  simp

/-- At `x = exp 1`, `stirlingEntropy (exp 1) = 0`. -/
@[scoped simp]
theorem stirlingEntropy_exp_one : stirlingEntropy (Real.exp 1) = 0 := by
  rw [stirlingEntropy_def, Real.log_exp]
  ring

/-- **Bregman Supporting-Hyperplane Inequality** for `stirlingEntropy` on `(0, ∞)`. -/
theorem stirlingEntropy_bregman_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    stirlingEntropy y + Real.log y * (x - y) ≤ stirlingEntropy x := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have hsimp : x * (y / x - 1) = y - x := by field_simp [hx.ne']
  rw [stirlingEntropy_def, stirlingEntropy_def]
  nlinarith

/-- **Strict Bregman Convexity** of `stirlingEntropy` for distinct positive `x ≠ y`. -/
theorem stirlingEntropy_bregman_gt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    stirlingEntropy y + Real.log y * (x - y) < stirlingEntropy x := by
  have hdiv_ne : y / x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx.ne').mp h1).symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hx) hdiv_ne
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hx
  have hsimp : x * (y / x - 1) = y - x := by field_simp [hx.ne']
  rw [stirlingEntropy_def, stirlingEntropy_def]
  nlinarith

/-- Classical Stirling–Binet logarithmic factorial defect `log(n!) - (n * log n - n)`. -/
@[expose] noncomputable def stirlingFactorialDefect (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - stirlingEntropy (n : ℝ)

/-- Definitional unfolding of `stirlingFactorialDefect`. -/
theorem stirlingFactorialDefect_def (n : ℕ) :
    stirlingFactorialDefect n =
      Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) := by
  rw [stirlingFactorialDefect, stirlingEntropy]

/-- At `n = 0`, `stirlingFactorialDefect 0 = 0`. -/
@[scoped simp]
theorem stirlingFactorialDefect_zero : stirlingFactorialDefect 0 = 0 := by
  rw [stirlingFactorialDefect_def]
  simp

/-- At `n = 1`, `stirlingFactorialDefect 1 = 1`. -/
@[scoped simp]
theorem stirlingFactorialDefect_one : stirlingFactorialDefect 1 = 1 := by
  rw [stirlingFactorialDefect_def]
  simp

/-- Exact closed value at `n = 2`: `stirlingFactorialDefect 2 = 2 - log 2`. -/
theorem stirlingFactorialDefect_two : stirlingFactorialDefect 2 = 2 - Real.log 2 := by
  rw [stirlingFactorialDefect_def, show (2 : ℕ).factorial = 2 by norm_num]
  push_cast
  ring

/-- Nonnegativity `0 ≤ stirlingFactorialDefect n` for all `n : ℕ`. -/
theorem stirlingFactorialDefect_nonneg (n : ℕ) : 0 ≤ stirlingFactorialDefect n := by
  rw [stirlingFactorialDefect_def]
  linarith [factorial_log_ge n]

/-- Forward difference identity `δ(k + 1) - δ(k) = 1 - k * log((k + 1) / k)` for `1 ≤ k`. -/
theorem stirlingFactorialDefect_succ_sub {k : ℕ} (hk : 1 ≤ k) :
    stirlingFactorialDefect (k + 1) - stirlingFactorialDefect k =
      1 - (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hsucc_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [stirlingFactorialDefect_def, stirlingFactorialDefect_def, Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul hsucc_ne hfac_ne, Real.log_div hk1_pos.ne' hk_pos.ne']
  push_cast
  ring

/-- **Two-Sided Rational Step Bounds**: for `1 ≤ k`,
`1 / (4 * k + 3) ≤ stirlingFactorialDefect (k + 1) - stirlingFactorialDefect k ≤ 1 / (k + 1)`. -/
theorem stirlingFactorialDefect_step_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ) + 3) ≤ stirlingFactorialDefect (k + 1) - stirlingFactorialDefect k ∧
      stirlingFactorialDefect (k + 1) - stirlingFactorialDefect k ≤ 1 / ((k : ℝ) + 1) := by
  have hx : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h2x1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  have h4x3 : (0 : ℝ) < 4 * (k : ℝ) + 3 := by linarith
  rw [stirlingFactorialDefect_succ_sub hk]
  refine ⟨?_, ?_⟩
  · set r : ℝ := ((k : ℝ) + 1) / (k : ℝ)
    have hr_pos : 0 < r := div_pos hx1 hx
    set y : ℝ := Real.sqrt r
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hr_pos
    have hy_sq : y ^ 2 = r := Real.sq_sqrt hr_pos.le
    have hlow_sq : ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) ^ 2 ≤ r := by
      dsimp only [r]
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos h2x1) hx]
      nlinarith
    have hlow_y : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) ≤ y := Real.le_sqrt_of_sq_le hlow_sq
    have hy_ge_one : 1 ≤ y :=
      ((le_div_iff₀ h2x1).mpr (by linarith)).trans hlow_y
    have hy_plus : (4 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) ≤ y + 1 := by
      have hadd : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) + 1 =
          (4 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) := by
        field_simp [h2x1.ne']
        ring
      linarith
    have hdiff_prod : (y - 1) * (y + 1) = 1 / (k : ℝ) := by
      rw [show (y - 1) * (y + 1) = y ^ 2 - 1 by ring, hy_sq]
      dsimp only [r]
      field_simp [hx.ne']
      ring
    have hprod_le : (y - 1) * ((4 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1)) ≤ 1 / (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hy_plus (by linarith : 0 ≤ y - 1)
      linarith
    have h2xy : 2 * (k : ℝ) * (y - 1) ≤ (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) := by
      rw [le_div_iff₀ h4x3]
      have hmul := mul_le_mul_of_nonneg_right hprod_le (mul_pos hx h2x1).le
      have hlhs : (y - 1) * ((4 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1)) *
          ((k : ℝ) * (2 * (k : ℝ) + 1)) = (y - 1) * (4 * (k : ℝ) + 3) * (k : ℝ) := by
        field_simp [h2x1.ne']
      have hrhs : 1 / (k : ℝ) * ((k : ℝ) * (2 * (k : ℝ) + 1)) = 2 * (k : ℝ) + 1 := by
        field_simp [hx.ne']
      linarith
    have hlog_le : (k : ℝ) * Real.log r ≤ 2 * (k : ℝ) * (y - 1) := by
      have hlog_y : Real.log r = 2 * Real.log y := by
        dsimp only [y]
        rw [Real.log_sqrt hr_pos.le]
        ring
      rw [hlog_y]
      nlinarith [Real.log_le_sub_one_of_pos hy_pos]
    have hcomb := hlog_le.trans h2xy
    have h1_sub : 1 - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) = 1 / (4 * (k : ℝ) + 3) := by
      field_simp [h4x3.ne']
      ring
    linarith
  · have hlog_inv := Real.log_le_sub_one_of_pos (div_pos hx hx1)
    rw [Real.log_div hx.ne' hx1.ne'] at hlog_inv
    have hlog_ge : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      rw [Real.log_div hx1.ne' hx.ne']
      have hsimpl : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hx1.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hx.le
    have h1_sub : 1 - (k : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp [hx1.ne']
      ring
    linarith

/-- Monotonicity of `stirlingFactorialDefect` across `1 ≤ m ≤ n`. -/
theorem stirlingFactorialDefect_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    stirlingFactorialDefect m ≤ stirlingFactorialDefect n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have hstep := (stirlingFactorialDefect_step_bounds (hm.trans hmk)).1
    have hpos : (0 : ℝ) < 1 / (4 * (k : ℝ) + 3) := by positivity
    linarith

/-- Strict monotonicity of `stirlingFactorialDefect` on `{n : ℕ | 1 ≤ n}`. -/
theorem stirlingFactorialDefect_strictMonoOn :
    StrictMonoOn stirlingFactorialDefect (Set.Ici 1) := by
  intro m hm n _ hmn
  have hm1 : 1 ≤ m := hm
  have hstep := (stirlingFactorialDefect_step_bounds hm1).1
  have hpos : (0 : ℝ) < 1 / (4 * (m : ℝ) + 3) := by positivity
  have hmono := stirlingFactorialDefect_mono (by omega : 1 ≤ m + 1) (Nat.succ_le_of_lt hmn)
  linarith

/-- Uniform positive lower bound `1 ≤ stirlingFactorialDefect n` for all `1 ≤ n`. -/
theorem one_le_stirlingFactorialDefect {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ stirlingFactorialDefect n := by
  have h := stirlingFactorialDefect_mono le_rfl hn
  rwa [stirlingFactorialDefect_one] at h

/-- **Quantitative Logarithmic Lower Bound**: for all `1 ≤ n`,
`1 + (1 / 4) * log((n + 1) / 2) ≤ stirlingFactorialDefect n`. -/
theorem stirlingFactorialDefect_log_lower {n : ℕ} (hn : 1 ≤ n) :
    1 + (1 / 4 : ℝ) * Real.log (((n : ℝ) + 1) / 2) ≤ stirlingFactorialDefect n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [stirlingFactorialDefect_one]
    norm_num
  | succ k hk1 ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    have hstep := (stirlingFactorialDefect_step_bounds hk1).1
    have hden : 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / (4 * (k : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hlog_step : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    have hlog_split : Real.log ((((k + 1 : ℕ) : ℝ) + 1) / 2) =
        Real.log (((k : ℝ) + 1) / 2) + Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have hprod : (((k + 1 : ℕ) : ℝ) + 1) / 2 =
          (((k : ℝ) + 1) / 2) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      rw [hprod, Real.log_mul (by positivity) (by positivity)]
    have hquarter : (1 / 4 : ℝ) * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
        1 / (4 * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_step (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have heq : (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (4 * ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']
      linarith
    rw [hlog_split]
    linarith

/-- Upper Stirling–Binet bound `stirlingFactorialDefect n ≤ 2 * (1 + log(1 + n))` for `1 ≤ n`. -/
theorem stirlingFactorialDefect_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    stirlingFactorialDefect n ≤ 2 * (1 + Real.log (1 + (n : ℝ))) := by
  rw [stirlingFactorialDefect_def]
  linarith [factorial_log_le hn]

/-- **Unboundedness of `stirlingFactorialDefect`**: for every `B : ℝ`, there exists `1 ≤ n` with
`B < stirlingFactorialDefect n`. -/
theorem exists_stirlingFactorialDefect_gt (B : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ B < stirlingFactorialDefect n := by
  set M : ℝ := max 1 B
  have hM1 : 1 ≤ M := le_max_left 1 B
  have hMB : B ≤ M := le_max_right 1 B
  set T : ℝ := 2 * Real.exp (4 * M)
  have hexp_gt1 : 1 < Real.exp (4 * M) := Real.one_lt_exp_iff.mpr (by linarith)
  obtain ⟨n, hnT⟩ := exists_nat_gt T
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn_gt2
    linarith
  refine ⟨n, hn1, ?_⟩
  have hdiv : Real.exp (4 * M) < ((n : ℝ) + 1) / 2 := by
    dsimp only [T] at hnT
    linarith
  have hlog : 4 * M < Real.log (((n : ℝ) + 1) / 2) := by
    have h := Real.log_lt_log (Real.exp_pos (4 * M)) hdiv
    rwa [Real.log_exp] at h
  linarith [stirlingFactorialDefect_log_lower hn1]

/-- Tensor-power-normalized Stirling–Binet discrepancy `stirlingFactorialDefect K_ord / R_ten`. -/
@[expose] noncomputable def tensorStirlingDefect (R_ten K_ord : ℕ) : ℝ :=
  stirlingFactorialDefect K_ord / (R_ten : ℝ)

/-- Definitional unfolding of `tensorStirlingDefect`. -/
theorem tensorStirlingDefect_def (R_ten K_ord : ℕ) :
    tensorStirlingDefect R_ten K_ord = stirlingFactorialDefect K_ord / (R_ten : ℝ) := by
  rw [tensorStirlingDefect]

/-- At `R_ten = 0`, `tensorStirlingDefect 0 K_ord = 0`. -/
@[scoped simp]
theorem tensorStirlingDefect_zero_left (K_ord : ℕ) : tensorStirlingDefect 0 K_ord = 0 := by
  rw [tensorStirlingDefect_def]
  simp

/-- At `K_ord = 0`, `tensorStirlingDefect R_ten 0 = 0`. -/
@[scoped simp]
theorem tensorStirlingDefect_zero_right (R_ten : ℕ) : tensorStirlingDefect R_ten 0 = 0 := by
  rw [tensorStirlingDefect_def, stirlingFactorialDefect_zero, zero_div]

/-- At `(R_ten, K_ord) = (1, 1)`, `tensorStirlingDefect 1 1 = 1`. -/
@[scoped simp]
theorem tensorStirlingDefect_one_one : tensorStirlingDefect 1 1 = 1 := by
  rw [tensorStirlingDefect_def, stirlingFactorialDefect_one]
  norm_num

/-- Nonnegativity of `tensorStirlingDefect` for all `R_ten, K_ord : ℕ`. -/
theorem tensorStirlingDefect_nonneg (R_ten K_ord : ℕ) : 0 ≤ tensorStirlingDefect R_ten K_ord := by
  rw [tensorStirlingDefect_def]
  exact div_nonneg (stirlingFactorialDefect_nonneg K_ord) (Nat.cast_nonneg R_ten)

/-- Uniform reciprocal lower bound `(R_ten : ℝ)⁻¹ ≤ tensorStirlingDefect R_ten K_ord` for
`1 ≤ R_ten` and `1 ≤ K_ord`. -/
theorem inv_le_tensorStirlingDefect {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord) :
    (R_ten : ℝ)⁻¹ ≤ tensorStirlingDefect R_ten K_ord := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  rw [tensorStirlingDefect_def, ← one_div]
  exact div_le_div_of_nonneg_right (one_le_stirlingFactorialDefect hK) hR_pos.le

/-- Upper bound `tensorStirlingDefect R_ten K_ord ≤ 2 * ((1 + log(1 + K_ord)) / R_ten)` for
`1 ≤ R_ten` and `1 ≤ K_ord`. -/
theorem tensorStirlingDefect_le_two_scale {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord) :
    tensorStirlingDefect R_ten K_ord ≤ 2 * ((1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  rw [tensorStirlingDefect_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (stirlingFactorialDefect_le_two_log hK) hR_pos.le

/-- Ratio-logarithm bound `tensorStirlingDefect R_ten K_ord ≤ 2 * (1 + log(1 + K_ord / R_ten))`
for `1 ≤ R_ten` and `1 ≤ K_ord`. -/
theorem tensorStirlingDefect_le_two_ratio_log {R_ten K_ord : ℕ}
    (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord) :
    tensorStirlingDefect R_ten K_ord ≤ 2 * (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) := by
  linarith [tensorStirlingDefect_le_two_scale hR hK, log_ord_scale hR K_ord]

/-- Antitonicity of `tensorStirlingDefect R_ten K_ord` in the tensor rank `1 ≤ R₁ ≤ R₂`. -/
theorem tensorStirlingDefect_antitone_left {R₁ R₂ : ℕ} (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (K_ord : ℕ) : tensorStirlingDefect R₂ K_ord ≤ tensorStirlingDefect R₁ K_ord := by
  rw [tensorStirlingDefect_def, tensorStirlingDefect_def]
  exact div_le_div_of_nonneg_left (stirlingFactorialDefect_nonneg K_ord)
    (Nat.cast_pos.mpr hR₁) (Nat.cast_le.mpr hR₁₂)

end StirlingBinetDefect

/-! ### 2. Bruinier Green Singularity Constant and Universal Chowla–Selberg Discrepancy -/

section UniversalDiscrepancy

/-- Bruinier's regularized archimedean Green constant term `c_Bru(y) = -γ - log y`, equal to the
`r → 0⁺` asymptotic constant term of `kudlaRadialGreen y r + log r`. -/
@[expose] noncomputable def bruinierRegConst (y : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - Real.log y

/-- Definitional unfolding of `bruinierRegConst`. -/
theorem bruinierRegConst_def (y : ℝ) :
    bruinierRegConst y = -Real.eulerMascheroniConstant - Real.log y := by
  rw [bruinierRegConst]

/-- At `y = 1`, `bruinierRegConst 1 = -eulerMascheroniConstant`. -/
@[scoped simp]
theorem bruinierRegConst_one : bruinierRegConst 1 = -Real.eulerMascheroniConstant := by
  rw [bruinierRegConst_def]
  simp

/-- Multiplicative shift law `bruinierRegConst (x * y) = bruinierRegConst x - log y`. -/
theorem bruinierRegConst_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bruinierRegConst (x * y) = bruinierRegConst x - Real.log y := by
  rw [bruinierRegConst_def, bruinierRegConst_def, Real.log_mul hx.ne' hy.ne']
  ring

/-- **Incomplete-Gamma Singularity Constant-Term Bridge**: for `0 < y`,
`kudlaRadialGreen y r + log r → bruinierRegConst y` as `r → 0⁺`. -/
theorem tendsto_kudlaGreen_bruinierRegConst {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r : ℝ ↦ kudlaRadialGreen y r + Real.log r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bruinierRegConst y)) := by
  rw [bruinierRegConst_def]
  exact tendsto_kudlaRadialGreen_add_log_nhdsGT_zero hy

/-- **Bruinier–Chowla–Selberg Singularity Cancellation**: for `0 < w`, subtracting
`chowlaSelbergLogPeriod D hD` and `log(w * √D / (2π))` yields
`bruinierRegConst w + Re(L'/L(1, χ_{-D}))`. -/
theorem bruinierRegConst_siegel_cancel (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {w : ℝ} (hw : 0 < w) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    bruinierRegConst w + (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re =
      -chowlaSelbergLogPeriod D hD -
        Real.log (w * (Real.sqrt (D : ℝ) / (2 * Real.pi))) := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hcancel := chowlaSelberg_siegel_log_cancel D hD hw
  rw [bruinierRegConst_def]
  linarith

/-- Definitional unfolding of `stirlingNormFunctional`. -/
theorem stirlingNormFunctional_def.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    stirlingNormFunctional D hD ιK R_ten K_ord ν =
      A * Real.log A - A -
        A * (((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) -
        A * Real.eulerMascheroniConstant +
        A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re :=
  rfl

/-- Decomposition of `stirlingNormFunctional` into `stirlingEntropy A`, the Galois average of
`bruinierRegConst (ν σ / R_ten)`, and `(logDeriv (quadChar D hD).LFunction 1).re`. -/
theorem stirlingNormFunctional_bruinier_eq.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    stirlingNormFunctional D hD ιK R_ten K_ord ν =
      stirlingEntropy A +
        A * (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ))) +
        A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hsum : ∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ)) =
      -((cmSet ιK).card : ℝ) * Real.eulerMascheroniConstant -
        ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ)) := by
    simp_rw [bruinierRegConst_def, sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib]
    ring
  dsimp only
  rw [stirlingNormFunctional_def, stirlingEntropy_def, hsum]
  field_simp [hcard_pos.ne']
  ring

/-- Vanishing of `stirlingNormFunctional` at derivation order `K_ord = 0`. -/
@[scoped simp]
theorem stirlingNormFunctional_zero_ord.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    stirlingNormFunctional D hD ιK R_ten 0 ν = 0 := by
  rw [stirlingNormFunctional_def]
  simp

/-- Vanishing of `stirlingNormFunctional` at tensor rank `R_ten = 0`. -/
@[scoped simp]
theorem stirlingNormFunctional_zero_ten.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    stirlingNormFunctional D hD ιK 0 K_ord ν = 0 := by
  rw [stirlingNormFunctional_def]
  simp

/-- Constant-cutoff simplification of `stirlingNormFunctional` when `ν σ = ν₀` on `Φ_K`. -/
theorem stirlingNormFunctional_const_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → ν σ = ν₀) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    stirlingNormFunctional D hD ιK R_ten K_ord ν =
      A * Real.log A - A - A * Real.log ((ν₀ : ℝ) / (R_ten : ℝ)) -
        A * Real.eulerMascheroniConstant +
        A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hsum : ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ)) =
      ((cmSet ιK).card : ℝ) * Real.log ((ν₀ : ℝ) / (R_ten : ℝ)) := by
    have hcongr : ∀ σ ∈ cmSet ιK,
        Real.log ((ν σ : ℝ) / (R_ten : ℝ)) = Real.log ((ν₀ : ℝ) / (R_ten : ℝ)) :=
      fun σ hσ ↦ by rw [hν σ ((mem_cmSet ιK σ).mp hσ)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [stirlingNormFunctional_def]
  dsimp only
  rw [hsum, inv_mul_cancel_left₀ hcard_pos.ne']

/-- **Degree-Zero Homogeneity of `stirlingNormFunctional`** under `(c * R_ten, c * K_ord, c • ν)`
for `1 ≤ c`. -/
theorem stirlingNormFunctional_scale_inv.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {c : ℕ} (hc : 1 ≤ c) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    stirlingNormFunctional D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) =
      stirlingNormFunctional D hD ιK R_ten K_ord ν := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [stirlingNormFunctional_def, stirlingNormFunctional_def]
  have hA : ((c * K_ord : ℕ) : ℝ) / ((c * R_ten : ℕ) : ℝ) = (K_ord : ℝ) / (R_ten : ℝ) := by
    push_cast
    exact mul_div_mul_left (K_ord : ℝ) (R_ten : ℝ) hc_ne
  have hsum : ∑ σ ∈ cmSet ιK, Real.log (((c * ν σ : ℕ) : ℝ) / ((c * R_ten : ℕ) : ℝ)) =
      ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.log ?_
    push_cast
    exact mul_div_mul_left (ν σ : ℝ) (R_ten : ℝ) hc_ne
  rw [hA, hsum]

/-- Antitonicity of `stirlingNormFunctional` in positive jet cutoffs on `cmInflatedSubgroup ιK`. -/
theorem stirlingNormFunctional_anti_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ) {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν₁ : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν₁ σ)
    (hle : ∀ σ, σ ∈ cmInflatedSubgroup ιK → ν₁ σ ≤ ν₂ σ) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν₂ ≤
      stirlingNormFunctional D hD ιK R_ten K_ord ν₁ := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hA_nn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
  have hsum_le : ∑ σ ∈ cmSet ιK, Real.log ((ν₁ σ : ℝ) / (R_ten : ℝ)) ≤
      ∑ σ ∈ cmSet ιK, Real.log ((ν₂ σ : ℝ) / (R_ten : ℝ)) := by
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hmem : σ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK σ).mp hσ
    exact Real.log_le_log (div_pos (Nat.cast_pos.mpr (hν₁ σ hmem)) hR_pos)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle σ hmem)) hR_pos.le)
  have havg_le := mul_le_mul_of_nonneg_left hsum_le
    (inv_nonneg.mpr (Nat.cast_nonneg (cmSet ιK).card))
  have hmul_le := mul_le_mul_of_nonneg_left havg_le hA_nn
  rw [stirlingNormFunctional_def, stirlingNormFunctional_def]
  linarith

/-- **Discrete Step-Convexity of `stirlingNormFunctional` in `K_ord`** across `1 ≤ K₁ ≤ K₂`. -/
theorem stirlingNormFunctional_step_mono.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K₁ K₂ : ℕ} (hR : 1 ≤ R_ten) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    stirlingNormFunctional D hD ιK R_ten (K₁ + 1) ν -
        stirlingNormFunctional D hD ιK R_ten K₁ ν ≤
      stirlingNormFunctional D hD ιK R_ten (K₂ + 1) ν -
        stirlingNormFunctional D hD ιK R_ten K₂ ν := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  induction K₂, hK₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk_ge ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hK₁.trans hk_ge)
    set y : ℝ := ((k + 1 : ℕ) : ℝ) / (R_ten : ℝ)
    set x₁ : ℝ := (k : ℝ) / (R_ten : ℝ)
    set x₂ : ℝ := ((k + 1 + 1 : ℕ) : ℝ) / (R_ten : ℝ)
    have hb₁ := stirlingEntropy_bregman_ge (div_pos hk_pos hR_pos) (by positivity : 0 < y)
    have hb₂ := stirlingEntropy_bregman_ge (by positivity : 0 < x₂) (by positivity : 0 < y)
    have hmid : (x₁ - y) + (x₂ - y) = 0 := by
      dsimp only [x₁, x₂, y]
      push_cast
      field_simp [hR_pos.ne']
      ring
    have hent : 2 * stirlingEntropy y ≤ stirlingEntropy x₁ + stirlingEntropy x₂ := by
      have hlin : Real.log y * (x₁ - y) + Real.log y * (x₂ - y) = 0 := by
        rw [← mul_add, hmid, mul_zero]
      linarith
    have hstep_k : stirlingNormFunctional D hD ιK R_ten (k + 1) ν -
          stirlingNormFunctional D hD ιK R_ten k ν ≤
        stirlingNormFunctional D hD ιK R_ten (k + 1 + 1) ν -
          stirlingNormFunctional D hD ιK R_ten (k + 1) ν := by
      rw [stirlingNormFunctional_bruinier_eq D hD ιK R_ten (k + 1 + 1) ν,
        stirlingNormFunctional_bruinier_eq D hD ιK R_ten (k + 1) ν,
        stirlingNormFunctional_bruinier_eq D hD ιK R_ten k ν]
      have hlin_eq : ∀ C : ℝ,
          (((k + 1 + 1 : ℕ) : ℝ) / (R_ten : ℝ)) * C + ((k : ℝ) / (R_ten : ℝ)) * C =
            2 * ((((k + 1 : ℕ) : ℝ) / (R_ten : ℝ)) * C) := fun C ↦ by
        push_cast
        field_simp [hR_pos.ne']
        ring
      have hc1 := hlin_eq (((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ)))
      have hc2 := hlin_eq
        (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)
      dsimp only at hc2
      dsimp only [x₁, x₂, y] at hent
      linarith
    exact ih.trans hstep_k

/-- Constant-profile closed formula for `cauchyTaylorRemainder` across arbitrary `(K, E, ιK)`. -/
theorem cauchyTaylorRemainder_const.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord ν₀ : ℕ) (r₀ : ℝ) :
    cauchyTaylorRemainder ιK R_ten K_ord (fun _ ↦ ν₀) (fun _ ↦ r₀) =
      (((ν₀ : ℝ) / (R_ten : ℝ)) + (1 - r₀ ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight r₀ := by
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  rw [cauchyTaylorRemainder_def]
  change ((cmSet ιK).card : ℝ)⁻¹ * ∑ _σ ∈ cmSet ιK,
      (((ν₀ : ℝ) / (R_ten : ℝ)) + (1 - r₀ ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight r₀ = _
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Constant-profile closed formula for `bergmanCurvatureScale` across arbitrary `(K, E, ιK)`. -/
theorem bergmanCurvatureScale_const.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord ν₀ : ℕ) (r₀ : ℝ) :
    bergmanCurvatureScale ιK R_ten K_ord (fun _ ↦ ν₀) (fun _ ↦ r₀) =
      cauchyTaylorRemainder ιK R_ten K_ord (fun _ ↦ ν₀) (fun _ ↦ r₀) +
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight r₀) := by
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  rw [bergmanCurvatureScale_def]
  change cauchyTaylorRemainder ιK R_ten K_ord (fun _ ↦ ν₀) (fun _ ↦ r₀) +
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ _σ ∈ cmSet ιK,
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight r₀) = _
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- **Universal Stirling–Binet Archimedean Discrepancy Identity**: for `1 ≤ R_ten` and `1 ≤ ν σ`
on `cmInflatedSubgroup ιK`, `normMain - stirlingNormFunctional = tensorStirlingDefect R_ten K_ord`.
-/
theorem normMain_sub_stirling_eq.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    normMain D hD ιK R_ten K_ord ν - stirlingNormFunctional D hD ιK R_ten K_ord ν =
      tensorStirlingDefect R_ten K_ord := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rcases eq_or_ne K_ord 0 with rfl | hK_ne
  · rw [stirlingNormFunctional_zero_ord, tensorStirlingDefect_zero_right, normMain_def]
    simp
  · have hK1 : 1 ≤ K_ord := Nat.one_le_iff_ne_zero.mpr hK_ne
    have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
    have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK1
    rw [normMain_cancel D hD ιK hR hν_pos, stirlingNormFunctional_def, tensorStirlingDefect_def,
      stirlingFactorialDefect_def]
    have hlogA : ((K_ord : ℝ) / (R_ten : ℝ)) * Real.log ((K_ord : ℝ) / (R_ten : ℝ)) -
        (K_ord : ℝ) / (R_ten : ℝ) =
        ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ) -
          (K_ord : ℝ) * Real.log (R_ten : ℝ)) / (R_ten : ℝ) := by
      rw [Real.log_div hK_pos.ne' hR_pos.ne']
      field_simp [hR_pos.ne']
      ring
    rw [hlogA]
    field_simp [hR_pos.ne']
    ring

/-- **Exact Bruinier–Stirling Decomposition of `normMain`**: expresses `normMain` as
`stirlingNormFunctional + tensorStirlingDefect R_ten K_ord` for `1 ≤ R_ten` and `1 ≤ ν σ`. -/
theorem normMain_eq_stirling_add_defect.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    normMain D hD ιK R_ten K_ord ν =
      stirlingNormFunctional D hD ιK R_ten K_ord ν + tensorStirlingDefect R_ten K_ord := by
  linarith [normMain_sub_stirling_eq D hD ιK hR K_ord hν_pos]

/-- **Discriminant and CM-Field Invariance of the Archimedean Stirling Discrepancy** across any two
discriminants `(D₁, hD₁)`, `(D₂, hD₂)` and embeddings `ιK₁`, `ιK₂` at common `(R_ten, K_ord)`. -/
theorem normMain_sub_stirling_indep.{u, v}
    {K₁ E₁ : Type u} [Field K₁] [Field E₁] [NumberField E₁] [Algebra ℚ K₁]
    {K₂ E₂ : Type v} [Field K₂] [Field E₂] [NumberField E₂] [Algebra ℚ K₂]
    (D₁ : ℕ) (hD₁ : Int.IsFundamentalDiscr (-(D₁ : ℤ))) (ιK₁ : K₁ →ₐ[ℚ] E₁)
    (D₂ : ℕ) (hD₂ : Int.IsFundamentalDiscr (-(D₂ : ℤ))) (ιK₂ : K₂ →ₐ[ℚ] E₂)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν₁ : (E₁ ≃ₐ[ℚ] E₁) → ℕ} (hν₁ : ∀ σ, σ ∈ cmInflatedSubgroup ιK₁ → 1 ≤ ν₁ σ)
    {ν₂ : (E₂ ≃ₐ[ℚ] E₂) → ℕ} (hν₂ : ∀ σ, σ ∈ cmInflatedSubgroup ιK₂ → 1 ≤ ν₂ σ) :
    normMain D₁ hD₁ ιK₁ R_ten K_ord ν₁ - stirlingNormFunctional D₁ hD₁ ιK₁ R_ten K_ord ν₁ =
      normMain D₂ hD₂ ιK₂ R_ten K_ord ν₂ - stirlingNormFunctional D₂ hD₂ ιK₂ R_ten K_ord ν₂ := by
  rw [normMain_sub_stirling_eq D₁ hD₁ ιK₁ hR K_ord hν₁,
    normMain_sub_stirling_eq D₂ hD₂ ιK₂ hR K_ord hν₂]

/-- **Tensor-Power Asymptotic Convergence** of `normMain` to `stirlingNormFunctional` under joint
scaling `(c * R_ten, c * K_ord, c • ν)` (`1 ≤ c`, `1 ≤ R_ten`, `1 ≤ K_ord`). -/
theorem normMain_scale_convergence.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {c R_ten K_ord : ℕ} (hc : 1 ≤ c) (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν ≤
        normMain D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) ∧
      normMain D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) -
          stirlingNormFunctional D hD ιK R_ten K_ord ν ≤
        2 * ((1 + Real.log (1 + ((c * K_ord : ℕ) : ℝ))) / ((c * R_ten : ℕ) : ℝ)) := by
  have hcR : 1 ≤ c * R_ten := Nat.mul_pos hc hR
  have hcK : 1 ≤ c * K_ord := Nat.mul_pos hc hK
  have hcν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ c * ν σ :=
    fun σ hσ ↦ Nat.mul_pos hc (hν_pos σ hσ)
  have hdiff := normMain_sub_stirling_eq D hD ιK hcR (c * K_ord) hcν
  rw [stirlingNormFunctional_scale_inv D hD ιK hc R_ten K_ord ν] at hdiff
  have hnn := tensorStirlingDefect_nonneg (c * R_ten) (c * K_ord)
  have hup := tensorStirlingDefect_le_two_scale hcR hcK
  exact ⟨by linarith, by linarith⟩

end UniversalDiscrepancy

/-! ### 3. Proof of Main Theorem (`stirlingNormFunctional_le_normMain_and_le_add_error`) and
Step-Gap Sandwich Bridges -/

section BruinierStirlingSynthesis

/-- Unit-polydisc Stirling upper remainder envelope
`8 * cauchyTaylorRemainder * (1 + log(1 + K_ord / R_ten))` appearing in `main_theorem`. -/
@[expose] noncomputable def polydiscStirlingError.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) : ℝ :=
  8 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
    (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))

/-- Definitional unfolding of `polydiscStirlingError`. -/
theorem polydiscStirlingError_def.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    polydiscStirlingError ιK R_ten K_ord ν rad =
      8 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) := by
  rw [polydiscStirlingError]

/-- Nonnegativity of `polydiscStirlingError` on the open unit polydisc `rad σ ∈ [0, 1)`. -/
theorem polydiscStirlingError_nonneg.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    0 ≤ polydiscStirlingError ιK R_ten K_ord ν rad := by
  rw [polydiscStirlingError_def]
  have hdiv_nn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := Real.log_nonneg (by linarith)
  have hcauchy_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    rw [cauchyTaylorRemainder_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ hσ ↦ ?_)
    have hmem : σ ∈ cmInflatedSubgroup ιK :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
    obtain ⟨hr0, hr1⟩ := hrad σ hmem
    have hbw : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 hr1
    have hcoef : 0 ≤ ((ν σ : ℝ) / (R_ten : ℝ)) +
        (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) :=
      add_nonneg (by positivity) (mul_nonneg (by nlinarith) (by positivity))
    exact mul_nonneg hcoef (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) hcauchy_nn) (by linarith)

/-- Lower bound `8 / R_ten ≤ polydiscStirlingError` under `1 ≤ R_ten`, `1 ≤ ν σ`, and
`rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`. -/
theorem eight_div_le_polydiscStirlingError.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    8 / (R_ten : ℝ) ≤ polydiscStirlingError ιK R_ten K_ord ν rad := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hcauchy := inv_le_cauchy ιK (K_ord := K_ord) hR hν_pos hrad
  have hcauchy_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    le_trans (inv_nonneg.mpr hR_pos.le) hcauchy
  have hdiv_nn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ 1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
    have hnn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  rw [polydiscStirlingError_def, div_eq_mul_inv]
  nlinarith

/-- Dominance `tensorStirlingDefect R_ten K_ord ≤ polydiscStirlingError` under `htensor`. -/
theorem tensorDefect_le_polydiscError.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (htensor : (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))) :
    tensorStirlingDefect R_ten K_ord ≤ polydiscStirlingError ιK R_ten K_ord ν rad := by
  have hup := tensorStirlingDefect_le_two_scale hR (hR.trans hRK)
  rw [polydiscStirlingError_def]
  linarith

/-- **Main Theorem (`BruinierStirlingArchNorm`)**: two-sided Stirling–Chowla–Selberg comparison
sandwiching `normMain` between `stirlingNormFunctional` and
`stirlingNormFunctional + 8 * cauchyTaylorRemainder * (1 + log(1 + K_ord / R_ten))`. -/
theorem stirlingNormFunctional_le_normMain_and_le_add_error.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (htensor : (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν ≤ normMain D hD ιK R_ten K_ord ν ∧
      normMain D hD ιK R_ten K_ord ν ≤
        stirlingNormFunctional D hD ιK R_ten K_ord ν +
          8 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) := by
  have hdiff := normMain_sub_stirling_eq D hD ιK hR K_ord hν_pos
  have hnn := tensorStirlingDefect_nonneg R_ten K_ord
  have hdom := tensorDefect_le_polydiscError ιK hR hRK htensor
  rw [polydiscStirlingError_def] at hdom
  exact ⟨by linarith, by linarith⟩

/-- Interior compact-polydisc tensor scaling: on any concentric polydisc with `0 ≤ rad σ` and
`(rad σ) ^ 2 ≤ 3 / 4` across `cmInflatedSubgroup ιK`, `1 ≤ R_ten ≤ K_ord` unconditionally implies
`1 ≤ 4 * cauchyTaylorRemainder` and `htensor`. -/
theorem compact_polydisc_tensor_scale.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ (rad σ) ^ 2 ≤ 3 / 4) :
    (1 : ℝ) ≤ 4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad ∧
      (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
        4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
          (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hA1 : (1 : ℝ) ≤ (K_ord : ℝ) / (R_ten : ℝ) :=
    (one_le_div hR_pos).mpr (Nat.cast_le.mpr hRK)
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hquarter : (1 / 4 : ℝ) ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    rw [cauchyTaylorRemainder_def]
    change (1 / 4 : ℝ) ≤ ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
      (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight (rad σ)
    have hterm : ∀ σ ∈ cmSet ιK, (1 / 4 : ℝ) ≤
        (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad σ) := fun σ hσ ↦ by
      obtain ⟨hr0, hrsq⟩ := hrad σ ((mem_cmSet ιK σ).mp hσ)
      have hr1 : rad σ < 1 := by nlinarith
      have hbw : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 hr1
      have hν_nn : 0 ≤ (ν σ : ℝ) / (R_ten : ℝ) := by positivity
      have hprod : (1 / 4 : ℝ) ≤ (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) := by nlinarith
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul
  have h1le : (1 : ℝ) ≤ 4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad := by linarith
  refine ⟨h1le, ?_⟩
  have hscale := log_ord_scale hR K_ord
  have hlog_nn : 0 ≤ 1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (K_ord : ℝ) / (R_ten : ℝ))]
  linarith [mul_le_mul_of_nonneg_right h1le hlog_nn]

/-- **Two-Sided `stepGap` vs. Continuous Stirling Discrepancy Bridge**: translates
`stirlingNormFunctional_le_normMain_and_le_add_error` into two-sided bounds on `stepGap`. -/
theorem stepGap_stirling_bounds.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (N_cut : ℕ)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (htensor : (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))) :
    jetAvg ιK H_sub N_cut K_ord ν / (R_ten : ℝ) -
        stirlingNormFunctional D hD ιK R_ten K_ord ν -
        polydiscStirlingError ιK R_ten K_ord ν rad ≤
      stepGap D hD ιK H_sub R_ten K_ord N_cut ν ∧
    stepGap D hD ιK H_sub R_ten K_ord N_cut ν ≤
      jetAvg ιK H_sub N_cut K_ord ν / (R_ten : ℝ) -
        stirlingNormFunctional D hD ιK R_ten K_ord ν := by
  obtain ⟨hlo, hhi⟩ :=
    stirlingNormFunctional_le_normMain_and_le_add_error D hD ιK hR hRK hν_pos htensor
  change _ ≤ jetAvg ιK H_sub N_cut K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν ∧
    jetAvg ιK H_sub N_cut K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν ≤ _
  rw [polydiscStirlingError_def]
  exact ⟨by linarith, by linarith⟩

end BruinierStirlingSynthesis

/-! ### 4. Equipped Archimedean Stirling Pairs and Closed Ground Realizations -/

section EquippedStirlingPairs

/-- Pure-data carrier (`0` `: Prop` fields) coupling an `EquippedDivisorClass Cycle`, a
$1$-dimensional test cycle `testCycle`, integer tensor rank `tensorRank`, integer derivation order
`jetOrder`, and Cauchy–Bergman remainder bound `cauchyRem`. -/
structure ArchStirlingPair.{u} (Cycle : Type u) where
  /-- Underlying equipped arithmetic Kudla–Rapoport divisor class. -/
  divisor : EquippedDivisorClass Cycle
  /-- Distinguished $1$-dimensional test cycle. -/
  testCycle : Cycle
  /-- Positive integer tensor power `R_ten`. -/
  tensorRank : ℕ
  /-- Integer formal-group Taylor jet derivation order `K_ord`. -/
  jetOrder : ℕ
  /-- Unit-polydisc Cauchy–Bergman remainder scale. -/
  cauchyRem : ℝ

/-- Componentwise extensionality for `ArchStirlingPair`. -/
@[scoped ext]
theorem archStirlingPair_ext.{u} {Cycle : Type u} {P₁ P₂ : ArchStirlingPair Cycle}
    (hd : P₁.divisor = P₂.divisor) (ht : P₁.testCycle = P₂.testCycle)
    (hr : P₁.tensorRank = P₂.tensorRank) (hj : P₁.jetOrder = P₂.jetOrder)
    (hc : P₁.cauchyRem = P₂.cauchyRem) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

/-- Combined arithmetic cycle height plus discrete Stirling–Binet tensor defect
`arithCyclePairing P.divisor P.testCycle + tensorStirlingDefect P.tensorRank P.jetOrder`. -/
@[expose] noncomputable def archStirlingEval.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle)
  : ℝ :=
  arithCyclePairing P.divisor P.testCycle +
    tensorStirlingDefect P.tensorRank P.jetOrder

/-- Definitional unfolding of `archStirlingEval`. -/
theorem archStirlingEval_def.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle) :
    archStirlingEval P =
      arithCyclePairing P.divisor P.testCycle +
        tensorStirlingDefect P.tensorRank P.jetOrder := by
  rw [archStirlingEval]

/-- Polydisc upper envelope
`arithCyclePairing + 8 * P.cauchyRem * (1 + log(1 + P.jetOrder / P.tensorRank))`
associated to `P : ArchStirlingPair Cycle`. -/
@[expose] noncomputable def archStirlingUpper.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle)
  : ℝ :=
  arithCyclePairing P.divisor P.testCycle +
    8 * P.cauchyRem * (1 + Real.log (1 + (P.jetOrder : ℝ) / (P.tensorRank : ℝ)))

/-- Definitional unfolding of `archStirlingUpper`. -/
theorem archStirlingUpper_def.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle) :
    archStirlingUpper P =
      arithCyclePairing P.divisor P.testCycle +
        8 * P.cauchyRem * (1 + Real.log (1 + (P.jetOrder : ℝ) / (P.tensorRank : ℝ))) := by
  rw [archStirlingUpper]

/-- Admissibility predicate for `P : ArchStirlingPair Cycle`: `1 ≤ P.tensorRank ≤ P.jetOrder`,
generic-fiber degree-zero orthogonality `P.divisor.chernDeg P.testCycle = 0`, and the tensor
logarithmic scaling bound against `P.cauchyRem`. -/
@[expose] def BoundedArchStirling.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle) : Prop :=
  1 ≤ P.tensorRank ∧
    P.tensorRank ≤ P.jetOrder ∧
    P.divisor.chernDeg P.testCycle = 0 ∧
    (1 + Real.log (1 + (P.jetOrder : ℝ))) / (P.tensorRank : ℝ) ≤
      4 * P.cauchyRem * (1 + Real.log (1 + (P.jetOrder : ℝ) / (P.tensorRank : ℝ)))

/-- Unfolding characterization of `BoundedArchStirling`. -/
theorem boundedArchStirling_iff.{u} {Cycle : Type u} (P : ArchStirlingPair Cycle) :
    BoundedArchStirling P ↔
      1 ≤ P.tensorRank ∧
        P.tensorRank ≤ P.jetOrder ∧
        P.divisor.chernDeg P.testCycle = 0 ∧
        (1 + Real.log (1 + (P.jetOrder : ℝ))) / (P.tensorRank : ℝ) ≤
          4 * P.cauchyRem * (1 + Real.log (1 + (P.jetOrder : ℝ) / (P.tensorRank : ℝ))) :=
  Iff.rfl

/-- **Two-Sided Sandwich for `BoundedArchStirling` Pairs**: every `BoundedArchStirling` pair
satisfies `arithCyclePairing + tensorRank⁻¹ ≤ archStirlingEval ≤ archStirlingUpper`. -/
theorem archStirlingEval_sandwich.{u} {Cycle : Type u} {P : ArchStirlingPair Cycle}
    (hP : BoundedArchStirling P) :
    arithCyclePairing P.divisor P.testCycle + (P.tensorRank : ℝ)⁻¹ ≤
        archStirlingEval P ∧
      archStirlingEval P ≤ archStirlingUpper P := by
  rw [boundedArchStirling_iff] at hP
  obtain ⟨hR, hRK, _, hten⟩ := hP
  have hK : 1 ≤ P.jetOrder := hR.trans hRK
  have hlo := inv_le_tensorStirlingDefect hR hK
  have hhi := tensorStirlingDefect_le_two_scale hR hK
  rw [archStirlingEval_def, archStirlingUpper_def]
  exact ⟨by linarith, by linarith⟩

/-- **Constant-Metric Shift Invariance of `ArchStirlingPair`**: on any `BoundedArchStirling` pair,
adding `constMetricEquipped P.divisor.chernDeg κ` preserves `BoundedArchStirling`,
`archStirlingEval`, and `archStirlingUpper`. -/
theorem archStirlingPair_constMetric_shift.{u} {Cycle : Type u} {P : ArchStirlingPair Cycle}
    (hP : BoundedArchStirling P) (κ : ℝ) :
    let P' : ArchStirlingPair Cycle :=
      { P with divisor := P.divisor + constMetricEquipped P.divisor.chernDeg κ }
    BoundedArchStirling P' ∧
      archStirlingEval P' = archStirlingEval P ∧
      archStirlingUpper P' = archStirlingUpper P := by
  rw [boundedArchStirling_iff] at hP
  obtain ⟨hR, hRK, hdeg, hten⟩ := hP
  have hpair : arithCyclePairing
      (P.divisor + constMetricEquipped P.divisor.chernDeg κ) P.testCycle =
      arithCyclePairing P.divisor P.testCycle :=
    arithCyclePairing_add_constMetricEquipped_of_deg_zero P.divisor κ hdeg
  refine ⟨?_, ?_, ?_⟩
  · rw [boundedArchStirling_iff]
    refine ⟨hR, hRK, ?_, hten⟩
    simp [hdeg]
  · rw [archStirlingEval_def, archStirlingEval_def]
    simp only [hpair]
  · rw [archStirlingUpper_def, archStirlingUpper_def]
    simp only [hpair]

/-- Canonical unit-polydisc constructor packaging a divisor class `Z`, test cycle `C`, and
`cauchyTaylorRemainder ιK R_ten K_ord ν rad` into an `ArchStirlingPair Cycle`. -/
@[expose] noncomputable def polydiscArchStirlingPair.{u, v}
    {Cycle : Type u} {K E : Type v} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (Z : EquippedDivisorClass Cycle) (C : Cycle)
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) : ArchStirlingPair Cycle where
  divisor := Z
  testCycle := C
  tensorRank := R_ten
  jetOrder := K_ord
  cauchyRem := cauchyTaylorRemainder ιK R_ten K_ord ν rad

/-- Producer and evaluation bridge for `polydiscArchStirlingPair` on compact concentric polydiscs
`(rad σ) ^ 2 ≤ 3 / 4` and degree-zero test cycles. -/
theorem boundedArchStirling_polydisc.{u, v}
    {Cycle : Type u} {K E : Type v} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    {Z : EquippedDivisorClass Cycle} {C : Cycle}
    (hdeg : Z.chernDeg C = 0) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ (rad σ) ^ 2 ≤ 3 / 4) :
    BoundedArchStirling (polydiscArchStirlingPair Z C ιK R_ten K_ord ν rad) ∧
      archStirlingUpper (polydiscArchStirlingPair Z C ιK R_ten K_ord ν rad) =
        arithCyclePairing Z C + polydiscStirlingError ιK R_ten K_ord ν rad := by
  have hten := (compact_polydisc_tensor_scale ιK hR hRK ν hrad).2
  refine ⟨?_, ?_⟩
  · rw [boundedArchStirling_iff]
    exact ⟨hR, hRK, hdeg, hten⟩
  · rw [archStirlingUpper_def, polydiscArchStirlingPair, polydiscStirlingError_def]

/-- Closed `0`-binder ground `ArchStirlingPair Unit` at `(tensorRank, jetOrder) = (1, 1)`. -/
@[expose] noncomputable def archStirlingOne : ArchStirlingPair Unit where
  divisor := pureArchEquipped (fun _ ↦ 6)
  testCycle := ()
  tensorRank := 1
  jetOrder := 1
  cauchyRem := 2

/-- Closed `0`-binder ground `ArchStirlingPair (Fin 2)` at `(tensorRank, jetOrder) = (2, 2)`. -/
@[expose] noncomputable def archStirlingTwo : ArchStirlingPair (Fin 2) where
  divisor := pureArchEquipped ![10, 4]
  testCycle := 0
  tensorRank := 2
  jetOrder := 2
  cauchyRem := 2

/-- Closed `0`-binder zero-remainder boundary `ArchStirlingPair Unit` violating `htensor`. -/
@[expose] noncomputable def badArchStirlingZeroRem : ArchStirlingPair Unit where
  divisor := pureArchEquipped (fun _ ↦ 6)
  testCycle := ()
  tensorRank := 1
  jetOrder := 1
  cauchyRem := 0

/-- Ground verification of exact `archStirlingEval` and `archStirlingUpper` values and
`BoundedArchStirling` admissibility on `archStirlingOne` and `archStirlingTwo`. -/
theorem archStirling_ground_eval :
    archStirlingEval archStirlingOne = 4 ∧
      archStirlingUpper archStirlingOne = 3 + 16 * (1 + Real.log 2) ∧
      BoundedArchStirling archStirlingOne ∧
      archStirlingEval archStirlingTwo = 5 + (2 - Real.log 2) / 2 ∧
      archStirlingUpper archStirlingTwo = 5 + 16 * (1 + Real.log 2) ∧
      BoundedArchStirling archStirlingTwo := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [archStirlingEval_def]
    simp only [archStirlingOne, arithCyclePairing_pureArchEquipped,
      tensorStirlingDefect_one_one]
    norm_num
  · rw [archStirlingUpper_def]
    simp only [archStirlingOne, arithCyclePairing_pureArchEquipped]
    norm_num
  · rw [boundedArchStirling_iff]
    refine ⟨le_rfl, le_rfl, rfl, ?_⟩
    simp only [archStirlingOne]
    norm_num
    linarith
  · rw [archStirlingEval_def]
    simp only [archStirlingTwo, arithCyclePairing_pureArchEquipped,
      tensorStirlingDefect_def, stirlingFactorialDefect_two]
    norm_num
  · rw [archStirlingUpper_def]
    simp only [archStirlingTwo, arithCyclePairing_pureArchEquipped]
    norm_num
  · rw [boundedArchStirling_iff]
    refine ⟨by norm_num [archStirlingTwo], le_rfl, rfl, ?_⟩
    simp only [archStirlingTwo]
    norm_num
    linarith

/-- Ground evaluation on `badArchStirlingZeroRem` exhibiting strict inversion
`archStirlingUpper < archStirlingEval`. -/
theorem badArchStirlingZeroRem_eval_gt_upper :
    archStirlingEval badArchStirlingZeroRem = 4 ∧
      archStirlingUpper badArchStirlingZeroRem = 3 ∧
      archStirlingUpper badArchStirlingZeroRem < archStirlingEval badArchStirlingZeroRem := by
  have hev : archStirlingEval badArchStirlingZeroRem = 4 := by
    rw [archStirlingEval_def]
    simp only [badArchStirlingZeroRem, arithCyclePairing_pureArchEquipped,
      tensorStirlingDefect_one_one]
    norm_num
  have hup : archStirlingUpper badArchStirlingZeroRem = 3 := by
    rw [archStirlingUpper_def]
    simp only [badArchStirlingZeroRem, arithCyclePairing_pureArchEquipped]
    norm_num
  exact ⟨hev, hup, by linarith⟩

/-- Refutation of `BoundedArchStirling` on `badArchStirlingZeroRem`. -/
theorem not_boundedArchStirling_zeroRem :
    ¬ BoundedArchStirling badArchStirlingZeroRem := by
  intro hP
  linarith [(archStirlingEval_sandwich hP).2, badArchStirlingZeroRem_eval_gt_upper.2.2]

/-- **Closed Ground Realization over `ℚ` and `QuadNeg3 ↪ CyclotomicField 12 ℚ`**: verifies closed
evaluations of `cauchyTaylorRemainder`, `polydiscStirlingError`, and
`normMain - stirlingNormFunctional`,
  together with both bounds of `stirlingNormFunctional_le_normMain_and_le_add_error`. -/
theorem rat_cyclotomicTwelve_stirling_ground :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let ιQ : ℚ →ₐ[ℚ] ℚ := AlgHom.id ℚ ℚ
    cauchyTaylorRemainder ιQ 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 2 ∧
      polydiscStirlingError ιQ 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 16 * (1 + Real.log 2) ∧
      normMain 3 hD3 ιQ 1 1 (fun _ ↦ 1) - stirlingNormFunctional 3 hD3 ιQ 1 1 (fun _ ↦ 1) = 1 ∧
      (∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ,
        cauchyTaylorRemainder ιK 1 2 (fun _ ↦ 1) (fun _ ↦ 0) = 3 ∧
          normMain 3 hD3 ιK 1 2 (fun _ ↦ 1) -
            stirlingNormFunctional 3 hD3 ιK 1 2 (fun _ ↦ 1) = 2 - Real.log 2 ∧
          stirlingNormFunctional 3 hD3 ιK 1 2 (fun _ ↦ 1) ≤
            normMain 3 hD3 ιK 1 2 (fun _ ↦ 1) ∧
          normMain 3 hD3 ιK 1 2 (fun _ ↦ 1) ≤
            stirlingNormFunctional 3 hD3 ιK 1 2 (fun _ ↦ 1) +
              polydiscStirlingError ιK 1 2 (fun _ ↦ 1) (fun _ ↦ 0)) := by
  set hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  set ιQ : ℚ →ₐ[ℚ] ℚ := AlgHom.id ℚ ℚ
  have hcQ : cauchyTaylorRemainder ιQ 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 2 := by
    rw [cauchyTaylorRemainder_const, bergmanLogWeight_zero]
    norm_num
  have heQ : polydiscStirlingError ιQ 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 16 * (1 + Real.log 2) := by
    rw [polydiscStirlingError_def, hcQ]
    norm_num
  have hdQ : normMain 3 hD3 ιQ 1 1 (fun _ ↦ 1) -
      stirlingNormFunctional 3 hD3 ιQ 1 1 (fun _ ↦ 1) = 1 := by
    rw [normMain_sub_stirling_eq 3 hD3 ιQ le_rfl 1 (fun _ _ ↦ le_rfl),
      tensorStirlingDefect_one_one]
  let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ :=
    quadNeg3ToCyclotomicTwelve
  have hcK : cauchyTaylorRemainder ιK 1 2 (fun _ ↦ 1) (fun _ ↦ 0) = 3 := by
    rw [cauchyTaylorRemainder_const, bergmanLogWeight_zero]
    norm_num
  have hdK : normMain 3 hD3 ιK 1 2 (fun _ ↦ 1) -
      stirlingNormFunctional 3 hD3 ιK 1 2 (fun _ ↦ 1) = 2 - Real.log 2 := by
    rw [normMain_sub_stirling_eq 3 hD3 ιK le_rfl 2 (fun _ _ ↦ le_rfl),
      tensorStirlingDefect_def, stirlingFactorialDefect_two]
    norm_num
  have htenK := (compact_polydisc_tensor_scale ιK (R_ten := 1) (K_ord := 2) le_rfl
    (by norm_num) (fun _ ↦ 1) (rad := fun _ ↦ 0) (fun _ _ ↦ ⟨le_rfl, by norm_num⟩)).2
  obtain ⟨hloK, hhiK⟩ :=
    stirlingNormFunctional_le_normMain_and_le_add_error 3 hD3 ιK le_rfl (by norm_num)
      (fun _ _ ↦ le_rfl) htenK
  refine ⟨hcQ, heQ, hdQ, ιK, hcK, hdK, hloK, ?_⟩
  rwa [← polydiscStirlingError_def] at hhiK

end EquippedStirlingPairs

/-! ### 5. Single-Hypothesis Sharpness and Boundary Obstruction Theorems -/

section Sharpness

private theorem exp_one_lt_two_pi_div_sqrt_three :
    Real.exp 1 < 2 * Real.pi / Real.sqrt 3 := by
  have hstep : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hcube : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hstep 3
  have hexp_m1 : (8 / 27 : ℝ) ≤ Real.exp (-1) := by
    have hpow : (Real.exp (-(1 / 3 : ℝ))) ^ 3 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      norm_num
    norm_num at hcube
    linarith
  have hexp1_le : Real.exp 1 ≤ 27 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_m1 (Real.exp_pos 1).le
    rw [← Real.exp_add, show (-1 : ℝ) + 1 = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < (7 / 4 : ℝ) ^ 2)
  have hratio_gt : (24 / 7 : ℝ) < 2 * Real.pi / Real.sqrt 3 := by
    rw [lt_div_iff₀ hsqrt3_pos]
    nlinarith [Real.pi_gt_three]
  linarith

/-- **Sharpness 1 (Necessity of Positive Jet Cutoffs `hν_pos : ∀ σ ∈ Φ_K, 1 ≤ ν σ`)**:
at `D = 3`, `R_ten = 1`, `K_ord = 1`, `ν = 0`, and `rad = 0`, `1 ≤ R_ten`, `R_ten ≤ K_ord`,
`rad σ ∈ [0, 1)`, and `htensor` all hold, yet `normMain < stirlingNormFunctional`. -/
theorem sharpness_zero_cutoff_breaks_lower.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    ((1 + Real.log (1 + ((1 : ℕ) : ℝ))) / ((1 : ℕ) : ℝ) ≤
      4 * cauchyTaylorRemainder ιK 1 1 (fun _ ↦ 0) (fun _ ↦ 0) *
        (1 + Real.log (1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) ∧
      normMain 3 hD3 ιK 1 1 (fun _ ↦ 0) < stirlingNormFunctional 3 hD3 ιK 1 1 (fun _ ↦ 0) := by
  set hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  have _instNZ : NeZero (3 : ℕ) := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD3
  refine ⟨?_, ?_⟩
  · exact (compact_polydisc_tensor_scale ιK (R_ten := 1) (K_ord := 1) le_rfl le_rfl (fun _ ↦ 0)
      (rad := fun _ ↦ 0) (fun _ _ ↦ ⟨le_rfl, by norm_num⟩)).2
  · rw [normMain_def, stirlingNormFunctional_def, chowlaSelbergLogPeriod_def]
    simp only [Nat.factorial_one, Nat.cast_one, Nat.cast_zero, Real.log_one, zero_mul,
      Real.log_zero, Finset.sum_const_zero, mul_zero, sub_zero, one_mul, div_one]
    have hgt : 1 < Real.log (2 * Real.pi / Real.sqrt ((3 : ℕ) : ℝ)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_two_pi_div_sqrt_three
      rw [Real.log_exp] at h
      simpa using h
    linarith

/-- **Sharpness 2 (Necessity of `htensor` and Open-Polydisc Radius Bound `rad σ < 1`)**:
at `R_ten = 1`, `K_ord = 1`, `ν = 1`, and exterior radius `rad = √2`, `1 ≤ R_ten ≤ K_ord` and
`1 ≤ ν σ` hold, yet `cauchyTaylorRemainder = 0` violates `htensor` and the upper bound. -/
theorem sharpness_exterior_rad_breaks_upper.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E) :
    cauchyTaylorRemainder ιK 1 1 (fun _ ↦ 1) (fun _ ↦ Real.sqrt 2) = 0 ∧
      ¬ ((1 + Real.log (1 + ((1 : ℕ) : ℝ))) / ((1 : ℕ) : ℝ) ≤
        4 * cauchyTaylorRemainder ιK 1 1 (fun _ ↦ 1) (fun _ ↦ Real.sqrt 2) *
          (1 + Real.log (1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) ∧
      stirlingNormFunctional D hD ιK 1 1 (fun _ ↦ 1) +
          8 * cauchyTaylorRemainder ιK 1 1 (fun _ ↦ 1) (fun _ ↦ Real.sqrt 2) *
            (1 + Real.log (1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) <
        normMain D hD ιK 1 1 (fun _ ↦ 1) := by
  have hc0 : cauchyTaylorRemainder ιK 1 1 (fun _ ↦ 1) (fun _ ↦ Real.sqrt 2) = 0 := by
    rw [cauchyTaylorRemainder_const, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiff := normMain_sub_stirling_eq D hD ιK (R_ten := 1) le_rfl 1
    (ν := fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  rw [tensorStirlingDefect_one_one] at hdiff
  refine ⟨hc0, ?_, ?_⟩
  · rw [hc0]
    norm_num
    linarith
  · rw [hc0]
    norm_num
    linarith

/-- **Sharpness 3 (Strict Positivity of the Stirling–Binet Gap)**:
for `1 ≤ R_ten ≤ K_ord` and `1 ≤ ν σ`, `stirlingNormFunctional + R_ten⁻¹ ≤ normMain`, refuting
`normMain ≤ stirlingNormFunctional`. -/
theorem sharpness_strict_gap_pos.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν + (R_ten : ℝ)⁻¹ ≤
        normMain D hD ιK R_ten K_ord ν ∧
      ¬ (normMain D hD ιK R_ten K_ord ν ≤ stirlingNormFunctional D hD ιK R_ten K_ord ν) := by
  have hinv_pos : (0 : ℝ) < (R_ten : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hR)
  have hdiff := normMain_sub_stirling_eq D hD ιK hR K_ord hν_pos
  have hlo := inv_le_tensorStirlingDefect hR (hR.trans hRK)
  exact ⟨by linarith, by linarith⟩

/-- **Sharpness 4 (Necessity of `K_ord`-Dependent Remainder Growth)**:
for fixed `(D, hD, ιK)`, `1 ≤ R_ten`, `1 ≤ ν σ`, and any constant `B : ℝ`, there exists
`K_ord ≥ R_ten` with `stirlingNormFunctional + B < normMain`. -/
theorem sharpness_unbounded_constant_gap.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) (B : ℝ) :
    ∃ K_ord : ℕ, R_ten ≤ K_ord ∧
      stirlingNormFunctional D hD ιK R_ten K_ord ν + B < normMain D hD ιK R_ten K_ord ν := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  obtain ⟨n, hn1, hn_gt⟩ := exists_stirlingFactorialDefect_gt
    (max ((R_ten : ℝ) * B) (stirlingFactorialDefect R_ten))
  have hRB_lt : (R_ten : ℝ) * B < stirlingFactorialDefect n :=
    lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hdef_lt : stirlingFactorialDefect R_ten < stirlingFactorialDefect n :=
    lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hRK : R_ten ≤ n := by
    by_contra hlt
    linarith [stirlingFactorialDefect_mono hn1 (by omega : n ≤ R_ten)]
  refine ⟨n, hRK, ?_⟩
  have hdiff := normMain_sub_stirling_eq D hD ιK hR n hν_pos
  rw [tensorStirlingDefect_def] at hdiff
  have hdiv_gt : B < stirlingFactorialDefect n / (R_ten : ℝ) :=
    (lt_div_iff₀ hR_pos).mpr (by linarith)
  linarith

/-- **Sharpness 5 (Threshold Role of `hRK : R_ten ≤ K_ord`)**:
at `K_ord = 0 < R_ten` the positive gap `(R_ten : ℝ)⁻¹` fails, while for `1 ≤ K_ord < R_ten` the
leading entropy term `(K_ord / R_ten) * log(K_ord / R_ten)` is strictly negative. -/
theorem sharpness_subthreshold_entropy_sign.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    ¬ ((R_ten : ℝ)⁻¹ ≤ normMain D hD ιK R_ten 0 ν - stirlingNormFunctional D hD ιK R_ten 0 ν) ∧
      (∀ {K_ord : ℕ}, 1 ≤ K_ord → K_ord < R_ten →
        ((K_ord : ℝ) / (R_ten : ℝ)) * Real.log ((K_ord : ℝ) / (R_ten : ℝ)) < 0) ∧
      (∀ {K_ord : ℕ}, R_ten ≤ K_ord →
        0 ≤ ((K_ord : ℝ) / (R_ten : ℝ)) * Real.log ((K_ord : ℝ) / (R_ten : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  refine ⟨?_, fun {K_ord} hK1 hKR ↦ ?_, fun {K_ord} hRK ↦ ?_⟩
  · rw [normMain_sub_stirling_eq D hD ιK hR 0 hν_pos, tensorStirlingDefect_zero_right]
    linarith [inv_pos.mpr hR_pos]
  · have hA_pos : 0 < (K_ord : ℝ) / (R_ten : ℝ) := div_pos (Nat.cast_pos.mpr hK1) hR_pos
    have hA_lt1 : (K_ord : ℝ) / (R_ten : ℝ) < 1 :=
      (div_lt_one hR_pos).mpr (Nat.cast_lt.mpr hKR)
    exact mul_neg_of_pos_of_neg hA_pos (Real.log_neg hA_pos hA_lt1)
  · have hA_ge1 : 1 ≤ (K_ord : ℝ) / (R_ten : ℝ) :=
      (one_le_div hR_pos).mpr (Nat.cast_le.mpr hRK)
    exact mul_nonneg (by linarith) (Real.log_nonneg hA_ge1)

end Sharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
