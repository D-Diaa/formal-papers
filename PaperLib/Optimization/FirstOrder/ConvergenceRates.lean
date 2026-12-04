module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear, Superlinear, Quadratic, and Cubic Sequence Convergence Rates

This module defines classical global step-wise convergence rates for real sequences
`a : ℕ → ℝ` converging to a limit `aStar : ℝ` and establishes the fundamental implications,
tail estimates, and strict separation witnesses between them:

1. **Convergence rate predicates (`Optimization.ConvergesLinearly`,
   `Optimization.ConvergesSuperlinearly`, `Optimization.ConvergesQuadratically`,
   `Optimization.ConvergesCubically`)**: ratio-free global contraction inequalities avoiding
   division by zero when iterates attain `aStar`, with explicit limit convergence `a k → aStar`
   for quadratic and cubic rates (matching linear and superlinear convergence, where limit
   convergence follows from contraction).
2. **Geometric bounds and convergence**: `ConvergesLinearly.abs_sub_le_pow`,
   `ConvergesLinearly.tendsto`, `ConvergesSuperlinearly.tendsto`,
   `ConvergesQuadratically.tendsto`, and `ConvergesCubically.tendsto`.
3. **Quadratic and cubic hierarchy**: `ConvergesQuadratically.convergesSuperlinearly`
   (handling zero-error iterates cleanly via `c k = c * |a k - aStar| + 1 / (k + 1)`),
   `ConvergesQuadratically.convergesLinearly_of_mul_lt_one`,
   `ConvergesQuadratically.tendsto_of_mul_lt_one`,
   `ConvergesQuadratically.of_mul_lt_one`,
   `ConvergesQuadratically.abs_sub_le_pow_two_pow`, and
   `ConvergesCubically.convergesQuadratically`.
4. **Strict separation witnesses**: `(1 / 2) ^ k` converges linearly and not superlinearly;
   `(1 / 2) ^ (2 ^ k)` converges quadratically (and superlinearly) and not cubically;
   `(1 / 2) ^ (3 ^ k)` converges cubically; the constant sequence `1` converges neither
   quadratically nor cubically to `0`.

## Main declarations

* `Optimization.ConvergesLinearly`, `Optimization.convergesLinearly_def`,
  `Optimization.convergesLinearly_iff`, `Optimization.ConvergesLinearly.abs_sub_le_pow`,
  `Optimization.ConvergesLinearly.tendsto`.
* `Optimization.ConvergesSuperlinearly`, `Optimization.convergesSuperlinearly_def`,
  `Optimization.convergesSuperlinearly_iff`, `Optimization.ConvergesSuperlinearly.tendsto`.
* `Optimization.ConvergesQuadratically`, `Optimization.convergesQuadratically_def`,
  `Optimization.convergesQuadratically_iff`, `Optimization.ConvergesQuadratically.tendsto`,
  `Optimization.ConvergesQuadratically.convergesSuperlinearly`,
  `Optimization.ConvergesQuadratically.convergesLinearly_of_mul_lt_one`,
  `Optimization.ConvergesQuadratically.tendsto_of_mul_lt_one`,
  `Optimization.ConvergesQuadratically.of_mul_lt_one`,
  `Optimization.ConvergesQuadratically.abs_sub_le_pow_two_pow`.
* `Optimization.ConvergesCubically`, `Optimization.convergesCubically_def`,
  `Optimization.convergesCubically_iff`, `Optimization.ConvergesCubically.tendsto`,
  `Optimization.ConvergesCubically.convergesQuadratically`.
* `Optimization.convergesLinearly_half_pow`, `Optimization.not_convergesSuperlinearly_half_pow`,
  `Optimization.convergesQuadratically_half_pow_two_pow`,
  `Optimization.convergesSuperlinearly_half_pow_two_pow`,
  `Optimization.not_convergesCubically_half_pow_two_pow`,
  `Optimization.convergesCubically_half_pow_three_pow`,
  `Optimization.not_convergesQuadratically_const_one`,
  `Optimization.not_convergesCubically_const_one`.
-/

public section

open Filter
open scoped Topology

namespace Optimization

private lemma abs_sub_le_pow_mul_of_step {a : ℕ → ℝ} {aStar c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar|) (k : ℕ) :
    |a k - aStar| ≤ c ^ k * |a 0 - aStar| := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      |a (k + 1) - aStar| ≤ c * |a k - aStar| := hstep k
      _ ≤ c * (c ^ k * |a 0 - aStar|) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (k + 1) * |a 0 - aStar| := by ring

private lemma tendsto_of_abs_sub_tendsto_zero {a : ℕ → ℝ} {aStar : ℝ}
    (h : Tendsto (fun k : ℕ ↦ |a k - aStar|) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 aStar) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with k hk
  simpa [Real.dist_eq] using hk

private lemma tendsto_abs_sub_zero_of_tendsto {a : ℕ → ℝ} {aStar : ℝ}
    (h : Tendsto a atTop (𝓝 aStar)) :
    Tendsto (fun k : ℕ ↦ |a k - aStar|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with k hk
  simpa [Real.dist_eq] using hk

private lemma tendsto_of_mul_lt_one_tail {a : ℕ → ℝ} {aStar c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar|) :
    Tendsto a atTop (𝓝 aStar) := by
  have hpow : Tendsto (fun k : ℕ ↦ c ^ k * |a 0 - aStar|) atTop (𝓝 (0 * |a 0 - aStar|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const |a 0 - aStar|
  rw [zero_mul] at hpow
  exact tendsto_of_abs_sub_tendsto_zero
    (squeeze_zero (fun _ ↦ abs_nonneg _) (abs_sub_le_pow_mul_of_step hc0 hstep) hpow)

/-! ### Definitions of convergence rates -/

section Definitions

/-- A sequence `a : ℕ → ℝ` converges linearly to `aStar` if there exists `c ∈ (0, 1)` such that
`|a (k + 1) - aStar| ≤ c * |a k - aStar|` for all `k : ℕ`. -/
def ConvergesLinearly (a : ℕ → ℝ) (aStar : ℝ) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar|

/-- Definitional equality for `Optimization.ConvergesLinearly`. -/
theorem convergesLinearly_def (a : ℕ → ℝ) (aStar : ℝ) :
    ConvergesLinearly a aStar =
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar|) := by
  rfl

/-- Characterization of `Optimization.ConvergesLinearly`. -/
theorem convergesLinearly_iff {a : ℕ → ℝ} {aStar : ℝ} :
    ConvergesLinearly a aStar ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| :=
  Iff.rfl

/-- A sequence `a : ℕ → ℝ` converges superlinearly to `aStar` if there exists a positive
vanishing sequence `c : ℕ → ℝ` (`c k > 0`, `c k → 0`) with
`|a (k + 1) - aStar| ≤ c k * |a k - aStar|` for all `k : ℕ`. -/
def ConvergesSuperlinearly (a : ℕ → ℝ) (aStar : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k : ℕ, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
    ∀ k : ℕ, |a (k + 1) - aStar| ≤ c k * |a k - aStar|

/-- Definitional equality for `Optimization.ConvergesSuperlinearly`. -/
theorem convergesSuperlinearly_def (a : ℕ → ℝ) (aStar : ℝ) :
    ConvergesSuperlinearly a aStar =
      (∃ c : ℕ → ℝ, (∀ k : ℕ, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ k : ℕ, |a (k + 1) - aStar| ≤ c k * |a k - aStar|) := by
  rfl

/-- Characterization of `Optimization.ConvergesSuperlinearly`. -/
theorem convergesSuperlinearly_iff {a : ℕ → ℝ} {aStar : ℝ} :
    ConvergesSuperlinearly a aStar ↔
      ∃ c : ℕ → ℝ, (∀ k : ℕ, 0 < c k) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ k : ℕ, |a (k + 1) - aStar| ≤ c k * |a k - aStar| :=
  Iff.rfl

/-- A sequence `a : ℕ → ℝ` converges quadratically to `aStar` if `a` converges to `aStar` and
there exists `c > 0` such that `|a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2` for all `k : ℕ`. -/
def ConvergesQuadratically (a : ℕ → ℝ) (aStar : ℝ) : Prop :=
  Tendsto a atTop (𝓝 aStar) ∧
    ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2

/-- Definitional equality for `Optimization.ConvergesQuadratically`. -/
theorem convergesQuadratically_def (a : ℕ → ℝ) (aStar : ℝ) :
    ConvergesQuadratically a aStar =
      (Tendsto a atTop (𝓝 aStar) ∧
        ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2) := by
  rfl

/-- Characterization of `Optimization.ConvergesQuadratically`. -/
theorem convergesQuadratically_iff {a : ℕ → ℝ} {aStar : ℝ} :
    ConvergesQuadratically a aStar ↔
      Tendsto a atTop (𝓝 aStar) ∧
        ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2 :=
  Iff.rfl

/-- A sequence `a : ℕ → ℝ` converges cubically to `aStar` if `a` converges to `aStar` and
there exists `c > 0` such that `|a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 3` for all `k : ℕ`. -/
def ConvergesCubically (a : ℕ → ℝ) (aStar : ℝ) : Prop :=
  Tendsto a atTop (𝓝 aStar) ∧
    ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 3

/-- Definitional equality for `Optimization.ConvergesCubically`. -/
theorem convergesCubically_def (a : ℕ → ℝ) (aStar : ℝ) :
    ConvergesCubically a aStar =
      (Tendsto a atTop (𝓝 aStar) ∧
        ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 3) := by
  rfl

/-- Characterization of `Optimization.ConvergesCubically`. -/
theorem convergesCubically_iff {a : ℕ → ℝ} {aStar : ℝ} :
    ConvergesCubically a aStar ↔
      Tendsto a atTop (𝓝 aStar) ∧
        ∃ c > (0 : ℝ), ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 3 :=
  Iff.rfl

end Definitions

/-! ### Geometric bounds, limit convergence, and hierarchy theorems -/

section Hierarchy

/-- Every linearly convergent sequence admits `c ∈ (0, 1)` such that
`|a k - aStar| ≤ c ^ k * |a 0 - aStar|` for all `k : ℕ`. -/
theorem ConvergesLinearly.abs_sub_le_pow {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesLinearly a aStar) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |a k - aStar| ≤ c ^ k * |a 0 - aStar| := by
  rcases h with ⟨c, hc, hstep⟩
  exact ⟨c, hc, abs_sub_le_pow_mul_of_step hc.1.le hstep⟩

/-- Linear convergence implies convergence to `aStar`. -/
theorem ConvergesLinearly.tendsto {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesLinearly a aStar) :
    Tendsto a atTop (𝓝 aStar) := by
  rcases h with ⟨c, hc, hstep⟩
  exact tendsto_of_mul_lt_one_tail hc.1.le hc.2 hstep

/-- Superlinear convergence implies convergence to `aStar`. -/
theorem ConvergesSuperlinearly.tendsto {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesSuperlinearly a aStar) :
    Tendsto a atTop (𝓝 aStar) := by
  rcases h with ⟨c, _, hc0, hstep⟩
  have hev : ∀ᶠ k in atTop, c k < 1 / 2 := hc0.eventually (Iio_mem_nhds (by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← tendsto_add_atTop_iff_nat N]
  refine tendsto_of_mul_lt_one_tail (a := fun m ↦ a (m + N))
    (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num) fun m ↦ ?_
  have hcm : c (m + N) ≤ 1 / 2 := (hN (m + N) (Nat.le_add_left N m)).le
  calc
    |a (m + 1 + N) - aStar|
        = |a (m + N + 1) - aStar| := by ring_nf
    _ ≤ c (m + N) * |a (m + N) - aStar| := hstep (m + N)
    _ ≤ (1 / 2 : ℝ) * |a (m + N) - aStar| :=
        mul_le_mul_of_nonneg_right hcm (abs_nonneg _)

/-- Quadratic convergence implies convergence to `aStar`. -/
theorem ConvergesQuadratically.tendsto {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesQuadratically a aStar) :
    Tendsto a atTop (𝓝 aStar) :=
  h.1

/-- Cubic convergence implies convergence to `aStar`. -/
theorem ConvergesCubically.tendsto {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesCubically a aStar) :
    Tendsto a atTop (𝓝 aStar) :=
  h.1

/-- Every quadratically convergent sequence converges superlinearly (including when some iterates
satisfy `a k = aStar`), witnessed by `c k = c * |a k - aStar| + 1 / (k + 1)`. -/
theorem ConvergesQuadratically.convergesSuperlinearly {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesQuadratically a aStar) :
    ConvergesSuperlinearly a aStar := by
  rcases h with ⟨htend, c, hc, hstep⟩
  let d : ℕ → ℝ := fun k ↦ c * |a k - aStar| + 1 / ((k : ℝ) + 1)
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦ by
    have h1 : 0 ≤ c * |a k - aStar| := mul_nonneg hc.le (abs_nonneg _)
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ |a k - aStar|) atTop (𝓝 0) :=
      tendsto_abs_sub_zero_of_tendsto htend
    have hmul : Tendsto (fun k : ℕ ↦ c * |a k - aStar|) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul hsub
    rw [mul_zero] at hmul
    simpa [d] using hmul.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨d, hd_pos, hd_tend, fun k ↦ ?_⟩
  have h1 : c * |a k - aStar| ^ 2 = (c * |a k - aStar|) * |a k - aStar| := by ring
  have h2 : c * |a k - aStar| ≤ d k := by
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith [show d k = c * |a k - aStar| + 1 / ((k : ℝ) + 1) from rfl]
  exact (hstep k).trans (h1.symm ▸ mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- Under quadratic contraction `|a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2` with `c > 0`,
the doubly-exponential bound `c * |a k - aStar| ≤ (c * |a 0 - aStar|) ^ (2 ^ k)` holds for all
`k : ℕ`. -/
theorem ConvergesQuadratically.abs_sub_le_pow_two_pow {a : ℕ → ℝ} {aStar c : ℝ} (hc : 0 < c)
    (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2) (k : ℕ) :
    c * |a k - aStar| ≤ (c * |a 0 - aStar|) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hck : 0 ≤ c * |a k - aStar| := mul_nonneg hc.le (abs_nonneg _)
    calc
      c * |a (k + 1) - aStar|
          ≤ c * (c * |a k - aStar| ^ 2) := mul_le_mul_of_nonneg_left (hstep k) hc.le
      _ = (c * |a k - aStar|) ^ 2 := by ring
      _ ≤ ((c * |a 0 - aStar|) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ hck ih 2
      _ = (c * |a 0 - aStar|) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, Nat.pow_succ]

/-- Under quadratic contraction with `c > 0` and initial contraction condition
`c * |a 0 - aStar| < 1`, the sequence converges linearly to `aStar`. -/
theorem ConvergesQuadratically.convergesLinearly_of_mul_lt_one {a : ℕ → ℝ} {aStar c : ℝ}
    (hc : 0 < c) (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2)
    (hinit : c * |a 0 - aStar| < 1) :
    ConvergesLinearly a aStar := by
  by_cases ha0 : a 0 = aStar
  · refine ⟨1 / 2, by norm_num, fun k ↦ ?_⟩
    have hzero : ∀ j : ℕ, |a j - aStar| = 0 := fun j ↦ by
      induction j with
      | zero => simp [ha0]
      | succ j ih =>
        have hle := hstep j
        rw [ih, zero_pow two_ne_zero, mul_zero] at hle
        exact le_antisymm hle (abs_nonneg _)
    rw [hzero (k + 1), hzero k, mul_zero]
  · set r : ℝ := c * |a 0 - aStar|
    have hr_pos : 0 < r := mul_pos hc (abs_sub_pos.mpr ha0)
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hinit⟩
    have hle : ∀ k : ℕ, c * |a k - aStar| ≤ r := fun k ↦ by
      have hpow := abs_sub_le_pow_two_pow hc hstep k
      exact hpow.trans (pow_le_of_le_one hr_pos.le hinit.le (pow_ne_zero k two_ne_zero))
    refine ⟨r, hr_mem, fun k ↦ ?_⟩
    calc
      |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2 := hstep k
      _ = (c * |a k - aStar|) * |a k - aStar| := by ring
      _ ≤ r * |a k - aStar| := mul_le_mul_of_nonneg_right (hle k) (abs_nonneg _)

/-- Under quadratic contraction with `c > 0` and initial condition `c * |a 0 - aStar| < 1`,
the sequence converges to `aStar`. -/
theorem ConvergesQuadratically.tendsto_of_mul_lt_one {a : ℕ → ℝ} {aStar c : ℝ}
    (hc : 0 < c) (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2)
    (hinit : c * |a 0 - aStar| < 1) :
    Tendsto a atTop (𝓝 aStar) :=
  (convergesLinearly_of_mul_lt_one hc hstep hinit).tendsto

/-- Under quadratic contraction with `c > 0` and initial condition `c * |a 0 - aStar| < 1`,
the sequence converges quadratically to `aStar`. -/
theorem ConvergesQuadratically.of_mul_lt_one {a : ℕ → ℝ} {aStar c : ℝ}
    (hc : 0 < c) (hstep : ∀ k : ℕ, |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 2)
    (hinit : c * |a 0 - aStar| < 1) :
    ConvergesQuadratically a aStar :=
  ⟨tendsto_of_mul_lt_one hc hstep hinit, c, hc, hstep⟩

/-- Every cubically convergent sequence converges quadratically. -/
theorem ConvergesCubically.convergesQuadratically {a : ℕ → ℝ} {aStar : ℝ}
    (h : ConvergesCubically a aStar) :
    ConvergesQuadratically a aStar := by
  rcases h with ⟨htend, c, hc, hstep⟩
  have hev : ∀ᶠ k in atTop, |a k - aStar| < 1 :=
    (tendsto_abs_sub_zero_of_tendsto htend).eventually (Iio_mem_nhds one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℝ := ((Finset.range (N + 1)).image (fun k ↦ |a k - aStar|)).max'
    ⟨|a 0 - aStar|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos N))⟩
  have hbdd : ∀ k : ℕ, |a k - aStar| ≤ max M 1 := fun k ↦ by
    rcases lt_or_ge k (N + 1) with hk | hk
    · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))).trans
        (le_max_left M 1)
    · exact (hN k (Nat.le_of_succ_le hk)).le.trans (le_max_right M 1)
  have hc' : 0 < c * (max M 1 + 1) := by
    have hM0 : 0 ≤ max M 1 := (abs_nonneg (a 0 - aStar)).trans (hbdd 0)
    positivity
  refine ⟨htend, c * (max M 1 + 1), hc', fun k ↦ ?_⟩
  have hk : c * |a k - aStar| ≤ c * (max M 1 + 1) :=
    mul_le_mul_of_nonneg_left ((hbdd k).trans (by linarith)) hc.le
  calc
    |a (k + 1) - aStar| ≤ c * |a k - aStar| ^ 3 := hstep k
    _ = (c * |a k - aStar|) * |a k - aStar| ^ 2 := by ring
    _ ≤ (c * (max M 1 + 1)) * |a k - aStar| ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg _)

end Hierarchy

/-! ### Separation witnesses -/

section Witnesses

/-- The geometric sequence `k ↦ (1 / 2) ^ k` converges linearly to `0`. -/
theorem convergesLinearly_half_pow :
    ConvergesLinearly (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 := by
  refine ⟨1 / 2, by norm_num, fun k ↦ ?_⟩
  simp only [sub_zero, abs_pow]
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf, pow_succ']

/-- The geometric sequence `k ↦ (1 / 2) ^ k` does not converge superlinearly to `0`. -/
theorem not_convergesSuperlinearly_half_pow :
    ¬ ConvergesSuperlinearly (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 := by
  rintro ⟨c, _, hc0, hstep⟩
  have hev : ∀ᶠ k in atTop, c k < 1 / 2 := hc0.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  have hle := hstep k
  simp only [sub_zero, abs_pow] at hle
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf, pow_succ'] at hle
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hlt : c k * (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    mul_lt_mul_of_pos_right hk hpos
  linarith

/-- The doubly-exponential sequence `k ↦ (1 / 2) ^ (2 ^ k)` converges quadratically to `0`. -/
theorem convergesQuadratically_half_pow_two_pow :
    ConvergesQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ k)) 0 := by
  refine ConvergesQuadratically.of_mul_lt_one one_pos (fun k ↦ ?_) (by norm_num)
  simp only [sub_zero, abs_pow, one_mul]
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf, ← pow_mul, Nat.pow_succ]

/-- The doubly-exponential sequence `k ↦ (1 / 2) ^ (2 ^ k)` converges superlinearly to `0`. -/
theorem convergesSuperlinearly_half_pow_two_pow :
    ConvergesSuperlinearly (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ k)) 0 :=
  convergesQuadratically_half_pow_two_pow.convergesSuperlinearly

/-- The doubly-exponential sequence `k ↦ (1 / 2) ^ (2 ^ k)` does not converge cubically to `0`.
-/
theorem not_convergesCubically_half_pow_two_pow :
    ¬ ConvergesCubically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ k)) 0 := by
  rintro ⟨_, c, hc, hstep⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hle := hstep k
  simp only [sub_zero, abs_pow] at hle
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf] at hle
  have hexp : (1 / 2 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := by
    rw [← pow_mul, Nat.pow_succ]
  rw [hexp] at hle
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ k) := by positivity
  have hmul : 1 ≤ c * (1 / 2 : ℝ) ^ (2 ^ k) := by
    nlinarith [sq_pos_of_pos hp]
  have hpow : (2 : ℝ) ^ (2 ^ k) ≤ c := by
    have hinv : ((1 / 2 : ℝ) ^ (2 ^ k))⁻¹ = (2 : ℝ) ^ (2 ^ k) := by
      rw [one_div, inv_pow, inv_inv]
    calc
      (2 : ℝ) ^ (2 ^ k) = 1 * ((1 / 2 : ℝ) ^ (2 ^ k))⁻¹ := by rw [one_mul, hinv]
      _ ≤ (c * (1 / 2 : ℝ) ^ (2 ^ k)) * ((1 / 2 : ℝ) ^ (2 ^ k))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = c := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ (2 ^ k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k < 2 ^ (2 ^ k) := Nat.lt_two_pow_self
    exact_mod_cast h1.trans h2
  linarith

/-- The triply-exponential sequence `k ↦ (1 / 2) ^ (3 ^ k)` converges cubically to `0`. -/
theorem convergesCubically_half_pow_three_pow :
    ConvergesCubically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (3 ^ k)) 0 := by
  refine ⟨?_, 1, one_pos, fun k ↦ ?_⟩
  · have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hpow
    have hk_le : k ≤ 3 ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        calc k + 1 ≤ 3 ^ k + 1 := Nat.add_le_add_right ih 1
          _ ≤ 3 ^ k + 2 * 3 ^ k := Nat.add_le_add_left (by omega) _
          _ = 3 ^ (k + 1) := by ring
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
  · simp only [sub_zero, abs_pow, one_mul]
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf, ← pow_mul, Nat.pow_succ]

/-- The constant sequence `k ↦ 1` does not converge quadratically to `0`. -/
theorem not_convergesQuadratically_const_one :
    ¬ ConvergesQuadratically (fun _ : ℕ ↦ (1 : ℝ)) 0 := by
  rintro ⟨htend, _⟩
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend
  norm_num at h1

/-- The constant sequence `k ↦ 1` does not converge cubically to `0`. -/
theorem not_convergesCubically_const_one :
    ¬ ConvergesCubically (fun _ : ℕ ↦ (1 : ℝ)) 0 := by
  rintro ⟨htend, _⟩
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend
  norm_num at h1

end Witnesses

end Optimization
