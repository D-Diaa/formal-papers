/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Composite Midpoint Quadrature

Numerical integration infrastructure for composite midpoint quadrature on compact real intervals
$[a, b]$ ($a \le b$), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Composite midpoint sums**: `PaperLib.Quadrature.compositeMidpointSum` on $[a, b]$, with
   algebraic, congruence, monotonicity, and uniform perturbation stability APIs.
2. **Lipschitz and $C^1$ error bounds**: single-panel and composite $O(N^{-1})$ bounds with sharp
   constant $1/4$ on $[a, b]$.
3. **Peano kernel and $C^2$ error bounds**: `PaperLib.Quadrature.midpointPeanoKernel`, the exact
   integral identity `PaperLib.Quadrature.midpoint_peano_representation`, the Hermite–Hadamard lower
   bound, single-panel and composite $O(N^{-2})$ bounds under `HasDerivAt` and `ContDiffOn ℝ 2`
   (sharp constant $1/24$ on $[a, b]$), combined `min` bounds, and step-count threshold
   corollaries.
4. **Exactness and sharpness**: degree-$1$ affine exactness, exact quadratic error
   $(b - a)^3 / (12 N^2)$ saturating $1/24$, exact Lipschitz saturation via $|x - (a + b)/2|$,
   and smooth $C^1$ asymptotic sharpness of $1/4$.

## Main definitions

- `PaperLib.Quadrature.compositeMidpointSum`: $N$-panel composite midpoint quadrature sum on
  $[a, b]$.
- `PaperLib.Quadrature.midpointPeanoKernel`: second-order Peano kernel for the single-panel
  midpoint rule on $[u, v]$.

## Main results

- `PaperLib.Quadrature.abs_compositeMidpointSum_le`,
  `PaperLib.Quadrature.abs_compositeMidpointSum_sub_le`.
- `PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_lip`,
  `PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_lip`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_one`.
- `PaperLib.Quadrature.midpoint_peano_representation`,
  `PaperLib.Quadrature.integral_midpointPeanoKernel`,
  `PaperLib.Quadrature.compositeMidpointSum_le_integral_of_secondDeriv_nonneg`,
  `PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt_second`,
  `PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_contDiffOn_two`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_min`,
  `PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_threshold`.
- `PaperLib.Quadrature.compositeMidpointSum_affine`,
  `PaperLib.Quadrature.integral_sq_sub_compositeMidpointSum_sq`,
  `PaperLib.Quadrature.integral_abs_sub_mid_sub_compositeMidpointSum_one`,
  `PaperLib.Quadrature.exists_hasDerivAt_midpoint_error_gt`.

## References

- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984,
  ISBN `9780122063602`, `doi:10.1016/c2013-0-10566-1`.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, ISBN `9780511801181`, `doi:10.1017/cbo9780511801181`.
- J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, Springer, 2002,
  ISBN `9781441930064`, `doi:10.1007/978-0-387-21738-3`.
- H. Braß and K. Petras, *Quadrature Theory*, American Mathematical Society, 2011,
  `doi:10.1090/surv/178`.
-/

public section

noncomputable section

namespace PaperLib.Quadrature

open scoped BigOperators Nat
open MeasureTheory Set

/-! ### Composite Midpoint Quadrature Sums -/

/-- The $N$-panel composite midpoint quadrature sum of $f$ over $[a, b]$:
$\frac{b - a}{N} \sum_{j = 0}^{N - 1} f(a + (j + 1/2)(b - a)/N)$, vanishing at $N = 0$. -/
def compositeMidpointSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / N) * ∑ j ∈ Finset.range N, f (a + ((j : ℝ) + 1 / 2) * ((b - a) / N))

theorem compositeMidpointSum_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSum f a b N =
      ((b - a) / N) * ∑ j ∈ Finset.range N, f (a + ((j : ℝ) + 1 / 2) * ((b - a) / N)) := by rfl

@[simp] theorem compositeMidpointSum_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeMidpointSum f a b 0 = 0 := by simp [compositeMidpointSum_def]

@[simp] theorem compositeMidpointSum_self (f : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    compositeMidpointSum f a a N = 0 := by simp [compositeMidpointSum_def]

@[simp] theorem compositeMidpointSum_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeMidpointSum f a b 1 = (b - a) * f ((a + b) / 2) := by
  rw [compositeMidpointSum_def]
  simp only [Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
  congr 2; ring

@[simp] theorem compositeMidpointSum_zero (a b : ℝ) (N : ℕ) :
    compositeMidpointSum (fun _ ↦ 0) a b N = 0 := by simp [compositeMidpointSum_def]

/-- The $N$-panel composite midpoint rule integrates constants exactly for $N \ge 1$. -/
theorem compositeMidpointSum_const (c a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    compositeMidpointSum (fun _ ↦ c) a b N = (b - a) * c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [compositeMidpointSum_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN0]

theorem compositeMidpointSum_add (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSum (fun x ↦ f x + g x) a b N =
      compositeMidpointSum f a b N + compositeMidpointSum g a b N := by
  simp only [compositeMidpointSum_def, Finset.sum_add_distrib, mul_add]

theorem compositeMidpointSum_sub (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSum (fun x ↦ f x - g x) a b N =
      compositeMidpointSum f a b N - compositeMidpointSum g a b N := by
  simp only [compositeMidpointSum_def, Finset.sum_sub_distrib, mul_sub]

theorem compositeMidpointSum_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSum (fun x ↦ c * f x) a b N = c * compositeMidpointSum f a b N := by
  rw [compositeMidpointSum_def, compositeMidpointSum_def, ← Finset.mul_sum]; ring

@[simp] theorem compositeMidpointSum_neg (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSum (fun x ↦ -f x) a b N = -compositeMidpointSum f a b N := by
  simp only [compositeMidpointSum_def, Finset.sum_neg_distrib, mul_neg]

private lemma midpoint_node_mem_Icc {a b : ℝ} {N j : ℕ} (hab : a ≤ b) (hj : j < N) :
    a + ((j : ℝ) + 1 / 2) * ((b - a) / N) ∈ Icc a b := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) hN.le
  have hj1 : (j : ℝ) + 1 / 2 ≤ N := by linarith [show (j : ℝ) + 1 ≤ N by exact_mod_cast hj]
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hj1 hh
  rw [mul_div_cancel₀ _ hN.ne'] at hmul; linarith

/-- Two functions agreeing on $[a, b]$ have equal composite midpoint sums on $[a, b]$. -/
theorem compositeMidpointSum_congr {f g : ℝ → ℝ} {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x = g x) :
    compositeMidpointSum f a b N = compositeMidpointSum g a b N := by
  rw [compositeMidpointSum_def, compositeMidpointSum_def]
  exact congrArg _ (Finset.sum_congr rfl fun _ hj ↦
    hfg _ (midpoint_node_mem_Icc hab (Finset.mem_range.mp hj)))

/-- Monotonicity of the composite midpoint sum for $a \le b$. -/
theorem compositeMidpointSum_mono {f g : ℝ → ℝ} {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    compositeMidpointSum f a b N ≤ compositeMidpointSum g a b N := by
  rw [compositeMidpointSum_def, compositeMidpointSum_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hj ↦ hfg _ (midpoint_node_mem_Icc hab (Finset.mem_range.mp hj)))
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))

/-- Uniform magnitude bound for the composite midpoint sum on $[a, b]$. -/
theorem abs_compositeMidpointSum_le {f : ℝ → ℝ} {a b M : ℝ} {N : ℕ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ M) : |compositeMidpointSum f a b N| ≤ M * (b - a) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf a (left_mem_Icc.mpr hab))
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [compositeMidpointSum_zero_steps, abs_zero]; exact mul_nonneg hM (sub_nonneg.mpr hab)
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    rw [compositeMidpointSum_def, abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun _ hj ↦ hf _ (midpoint_node_mem_Icc hab (Finset.mem_range.mp hj)))) hh).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN0]

/-- Uniform perturbation stability of the composite midpoint sum on $[a, b]$. -/
theorem abs_compositeMidpointSum_sub_le {f g : ℝ → ℝ} {a b ε : ℝ} {N : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, |f x - g x| ≤ ε) :
    |compositeMidpointSum f a b N - compositeMidpointSum g a b N| ≤ ε * (b - a) := by
  rw [← compositeMidpointSum_sub]; exact abs_compositeMidpointSum_le hab hfg

/-! ### Panel Decomposition Helpers -/

private lemma panel_endpoints_bounds {a b : ℝ} {N j : ℕ} (hab : a ≤ b) (hj : j < N) :
    a ≤ a + (j : ℝ) * ((b - a) / N) ∧
      a + (j : ℝ) * ((b - a) / N) ≤ a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N) ∧
      a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N) ≤ b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne'
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hkN : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], by push_cast; nlinarith, ?_⟩
  have hle : a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N) ≤ a + (N : ℝ) * ((b - a) / N) := by nlinarith
  rw [mul_div_cancel₀ _ hN0] at hle; linarith

private lemma panel_Icc_subset {a b : ℝ} {N j : ℕ} (hab : a ≤ b) (hj : j < N) :
    Icc (a + (j : ℝ) * ((b - a) / N)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)) ⊆ Icc a b :=
  let ⟨h1, _, h3⟩ := panel_endpoints_bounds hab hj; Icc_subset_Icc h1 h3

private lemma panel_Ioo_subset {a b : ℝ} {N j : ℕ} (hab : a ≤ b) (hj : j < N) :
    Ioo (a + (j : ℝ) * ((b - a) / N)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)) ⊆ Ioo a b :=
  let ⟨h1, _, h3⟩ := panel_endpoints_bounds hab hj; Ioo_subset_Ioo h1 h3

private lemma panel_width_eq (a b : ℝ) (N j : ℕ) :
    a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N) - (a + (j : ℝ) * ((b - a) / N)) = (b - a) / N := by
  push_cast; ring

private lemma integral_sub_compositeMidpointSum_eq_sum {f : ℝ → ℝ} {a b : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) - compositeMidpointSum f a b N =
      ∑ j ∈ Finset.range N,
        ((∫ x in (a + (j : ℝ) * ((b - a) / N))..(a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)), f x) -
          ((b - a) / N) * f (a + ((j : ℝ) + 1 / 2) * ((b - a) / N))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / N)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := N)
    fun k hk ↦ (hcont.mono (by
      rw [uIcc_of_le (panel_endpoints_bounds hab hk).2.1]; exact panel_Icc_subset hab hk)
    ).intervalIntegrable
  rw [show x 0 = a by simp [x], show x N = b by simp only [x]; rw [mul_div_cancel₀ _ hN0]; ring]
    at hsum
  rw [← hsum, compositeMidpointSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma abs_integral_sub_compositeMidpointSum_le_of_panel {f : ℝ → ℝ} {a b : ℝ} (B : ℝ)
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hpanel : ∀ j < N,
      |(∫ x in (a + (j : ℝ) * ((b - a) / N))..(a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)), f x) -
        ((a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)) - (a + (j : ℝ) * ((b - a) / N))) *
          f (((a + (j : ℝ) * ((b - a) / N)) + (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N))) / 2)| ≤ B) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤ (N : ℝ) * B := by
  rw [integral_sub_compositeMidpointSum_eq_sum hab hN hcont]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hp := hpanel j (Finset.mem_range.mp hj)
  have hmid : (a + (j : ℝ) * ((b - a) / N) + (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N))) / 2 =
      a + ((j : ℝ) + 1 / 2) * ((b - a) / N) := by push_cast; ring
  rwa [hmid, panel_width_eq] at hp

/-! ### Single-Panel and Composite Lipschitz and $C^1$ Error Bounds -/

private lemma integral_abs_sub_midpoint {u v : ℝ} (huv : u ≤ v) :
    ∫ x in u..v, |x - (u + v) / 2| = (v - u) ^ 2 / 4 := by
  set m : ℝ := (u + v) / 2 with hm
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  have hcont : Continuous (fun x : ℝ ↦ |x - m|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable u m) (hcont.intervalIntegrable m v)]
  have hleft : ∫ x in u..m, |x - m| = (m - u) ^ 2 / 2 := by
    have hc : ∫ x in u..m, |x - m| = ∫ x in u..m, (m - x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hum] at hx; rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    have hs := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) m (a := u) (b := m)
    rw [sub_self] at hs; rw [hc, hs, integral_id]; ring
  have hright : ∫ x in m..v, |x - m| = (v - m) ^ 2 / 2 := by
    have hc : ∫ x in m..v, |x - m| = ∫ x in m..v, (x - m) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hmv] at hx; exact abs_of_nonneg (sub_nonneg.mpr hx.1)
    have hs := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) m (a := m) (b := v)
    rw [sub_self] at hs; rw [hc, hs, integral_id]; ring
  rw [hleft, hright, hm]; ring

/-- Single-panel Lipschitz midpoint error bound on $[u, v]$ ($u \le v$):
$|\int_u^v f(x)\,dx - (v - u) f((u + v)/2)| \le L (v - u)^2 / 4$. -/
theorem abs_integral_sub_midpoint_le_of_lip {f : ℝ → ℝ} {u v L : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hlip : ∀ x ∈ Icc u v, |f x - f ((u + v) / 2)| ≤ L * |x - (u + v) / 2|) :
    |(∫ x in u..v, f x) - (v - u) * f ((u + v) / 2)| ≤ L * (v - u) ^ 2 / 4 := by
  set m : ℝ := (u + v) / 2
  have hint_f : IntervalIntegrable f volume u v := by
    rw [← uIcc_of_le huv] at hcont; exact hcont.intervalIntegrable
  rw [show (∫ x in u..v, f x) - (v - u) * f m = ∫ x in u..v, (f x - f m) by
    rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]]
  exact ((intervalIntegral.abs_integral_le_integral_abs huv).trans
    (intervalIntegral.integral_mono_on huv (hint_f.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun x : ℝ ↦ L * |x - m|)).intervalIntegrable u v) hlip)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, integral_abs_sub_midpoint huv]; ring)

/-- Single-panel $C^1$ midpoint error bound on $[u, v]$ ($u \le v$) via `HasDerivAt`:
$|\int_u^v f(x)\,dx - (v - u) f((u + v)/2)| \le M_1 (v - u)^2 / 4$. -/
theorem abs_integral_sub_midpoint_le_of_hasDerivAt {f f' : ℝ → ℝ} {u v M₁ : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hderiv : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo u v, |f' x| ≤ M₁) :
    |(∫ x in u..v, f x) - (v - u) * f ((u + v) / 2)| ≤ M₁ * (v - u) ^ 2 / 4 := by
  refine abs_integral_sub_midpoint_le_of_lip huv hcont fun x hx ↦ ?_
  set m : ℝ := (u + v) / 2 with hm
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxm
      (hcont.mono (Icc_subset_Icc hx.1 hmv)) (fun t ht ↦ hderiv t (Ioo_subset_Ioo hx.1 hmv ht))
    rw [abs_sub_comm, show f m - f x = f' c * (m - x) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxm.ne')], abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo hx.1 hmv hc)) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hmx
      (hcont.mono (Icc_subset_Icc hum hx.2)) (fun t ht ↦ hderiv t (Ioo_subset_Ioo hum hx.2 ht))
    rw [show f x - f m = f' c * (x - m) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hmx.ne')], abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo hum hx.2 hc)) (abs_nonneg _)

/-- Composite Lipschitz midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$). -/
theorem abs_integral_sub_compositeMidpointSum_le_of_lip {f : ℝ → ℝ} {a b L : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤ L * (b - a) ^ 2 / (4 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (abs_integral_sub_compositeMidpointSum_le_of_panel (L * ((b - a) / N) ^ 2 / 4) hab hN
    hcont fun j hj ↦ ?_).trans_eq (by field_simp [hN0])
  obtain ⟨_, huv, _⟩ := panel_endpoints_bounds hab hj
  have hsub := panel_Icc_subset hab hj
  exact (abs_integral_sub_midpoint_le_of_lip huv (hcont.mono hsub)
    (fun x hx ↦ hlip x (hsub hx) _ (hsub ⟨by linarith, by linarith⟩))).trans_eq
    (by rw [panel_width_eq])

/-- Composite $C^1$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via `HasDerivAt`:
$|\int_a^b f(x)\,dx - M_N(f; a, b)| \le M_1 (b - a)^2 / (4 N)$. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b M₁ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f' x| ≤ M₁) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤ M₁ * (b - a) ^ 2 / (4 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (abs_integral_sub_compositeMidpointSum_le_of_panel (M₁ * ((b - a) / N) ^ 2 / 4) hab hN
    hcont fun j hj ↦ ?_).trans_eq (by field_simp [hN0])
  exact (abs_integral_sub_midpoint_le_of_hasDerivAt (panel_endpoints_bounds hab hj).2.1
    (hcont.mono (panel_Icc_subset hab hj)) (fun x hx ↦ hderiv x (panel_Ioo_subset hab hj hx))
    (fun x hx ↦ hbound x (panel_Ioo_subset hab hj hx))).trans_eq (by rw [panel_width_eq])

/-- Composite $C^1$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via `ContDiffOn ℝ 1`. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_one {f : ℝ → ℝ} {a b M₁ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ x ∈ Ioo a b, |deriv f x| ≤ M₁) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤ M₁ * (b - a) ^ 2 / (4 * N) :=
  abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt hab hN hf.continuousOn
    (fun _ hx ↦ ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt)
    hbound

/-! ### Peano Kernel and $C^2$ Error Bounds -/

/-- The Peano kernel for the single-panel midpoint rule on $[u, v]$:
$\frac{1}{2}(t - u)^2$ for $t \le (u + v)/2$ and $\frac{1}{2}(v - t)^2$ for $t > (u + v)/2$. -/
def midpointPeanoKernel (u v t : ℝ) : ℝ :=
  if t ≤ (u + v) / 2 then (t - u) ^ 2 / 2 else (v - t) ^ 2 / 2

theorem midpointPeanoKernel_def (u v t : ℝ) :
    midpointPeanoKernel u v t =
      if t ≤ (u + v) / 2 then (t - u) ^ 2 / 2 else (v - t) ^ 2 / 2 := by rfl

theorem midpointPeanoKernel_nonneg (u v t : ℝ) : 0 ≤ midpointPeanoKernel u v t := by
  rw [midpointPeanoKernel_def]; split_ifs <;> positivity

@[simp] theorem midpointPeanoKernel_mid (u v : ℝ) :
    midpointPeanoKernel u v ((u + v) / 2) = (v - u) ^ 2 / 8 := by
  rw [midpointPeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring

theorem midpointPeanoKernel_left {u v : ℝ} (huv : u ≤ v) : midpointPeanoKernel u v u = 0 := by
  rw [midpointPeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]; ring

theorem midpointPeanoKernel_right {u v : ℝ} (huv : u ≤ v) : midpointPeanoKernel u v v = 0 := by
  rw [midpointPeanoKernel_def]; split_ifs with h
  · have : u = v := by linarith
    subst this; ring
  · ring

/-- The midpoint Peano kernel is continuous on all of $\mathbb{R}$. -/
theorem continuous_midpointPeanoKernel (u v : ℝ) : Continuous (midpointPeanoKernel u v) :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ ht ↦ by
    rw [ht]; ring

/-- **Peano kernel representation for the single-panel midpoint rule**: for $u \le v$ and $f$ twice
differentiable on $[u, v]$ with integrable $f''$,
$\int_u^v f(x)\,dx - (v - u) f((u + v)/2) = \int_u^v K_{u, v}(t) f''(t)\,dt$. -/
theorem midpoint_peano_representation {f f' f'' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc u v, HasDerivAt f' (f'' x) x)
    (hint'' : IntervalIntegrable f'' volume u v) :
    (∫ x in u..v, f x) - (v - u) * f ((u + v) / 2) =
      ∫ t in u..v, midpointPeanoKernel u v t * f'' t := by
  set m : ℝ := (u + v) / 2 with hm
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  have hint_f : IntervalIntegrable f volume u v := (show ContinuousOn f (uIcc u v) by
    rw [uIcc_of_le huv]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  ).intervalIntegrable
  have hsub_l : uIcc u m ⊆ uIcc u v := by
    rw [uIcc_of_le hum, uIcc_of_le huv]; exact Icc_subset_Icc_right hmv
  have hsub_r : uIcc m v ⊆ uIcc u v := by
    rw [uIcc_of_le hmv, uIcc_of_le huv]; exact Icc_subset_Icc_left hum
  have hKcont := continuous_midpointPeanoKernel u v
  have hleft : ∫ t in u..m, (midpointPeanoKernel u v t * f'' t - f t) =
      (m - u) ^ 2 / 2 * f' m - (m - u) * f m := by
    have hc : ∫ t in u..m, (midpointPeanoKernel u v t * f'' t - f t) =
        ∫ t in u..m, ((t - u) ^ 2 / 2 * f'' t - f t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hum] at ht
        rw [midpointPeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
    have hF1 : ∀ t ∈ uIcc u m, HasDerivAt (fun s ↦ (s - u) ^ 2 / 2 * f' s - (s - u) * f s)
        ((t - u) ^ 2 / 2 * f'' t - f t) t := fun t ht ↦ by
      rw [uIcc_of_le hum] at ht
      have hsub : HasDerivAt (fun s ↦ s - u) 1 t := (hasDerivAt_id' t).sub_const u
      have hsq : HasDerivAt (fun s ↦ (s - u) ^ 2 / 2) (t - u) t := by
        convert (hsub.pow 2).div_const 2 using 1; ring
      convert (hsq.mul (hf' t ⟨ht.1, ht.2.trans hmv⟩)).sub
        (hsub.mul (hf t ⟨ht.1, ht.2.trans hmv⟩)) using 1; ring
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
      (((hint''.mono_set hsub_l).continuousOn_mul
        (by fun_prop : Continuous (fun t ↦ (t - u) ^ 2 / 2)).continuousOn).sub
        (hint_f.mono_set hsub_l))]; ring
  have hright : ∫ t in m..v, (midpointPeanoKernel u v t * f'' t - f t) =
      -((v - m) ^ 2 / 2 * f' m + (v - m) * f m) := by
    have hc : ∫ t in m..v, (midpointPeanoKernel u v t * f'' t - f t) =
        ∫ t in m..v, ((v - t) ^ 2 / 2 * f'' t - f t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hmv] at ht; rw [midpointPeanoKernel_def]
        split_ifs with hle
        · have htm : t = m := le_antisymm hle ht.1
          subst htm
          rw [show (m - u) ^ 2 / 2 = (v - m) ^ 2 / 2 by rw [hm]; ring]
        · rfl
    have hF2 : ∀ t ∈ uIcc m v, HasDerivAt (fun s ↦ (v - s) ^ 2 / 2 * f' s + (v - s) * f s)
        ((v - t) ^ 2 / 2 * f'' t - f t) t := fun t ht ↦ by
      rw [uIcc_of_le hmv] at ht
      have hsub : HasDerivAt (fun s ↦ v - s) (-1) t := (hasDerivAt_id' t).const_sub v
      have hsq : HasDerivAt (fun s ↦ (v - s) ^ 2 / 2) (-(v - t)) t := by
        convert (hsub.pow 2).div_const 2 using 1; ring
      convert (hsq.mul (hf' t ⟨hum.trans ht.1, ht.2⟩)).add
        (hsub.mul (hf t ⟨hum.trans ht.1, ht.2⟩)) using 1; ring
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
      (((hint''.mono_set hsub_r).continuousOn_mul
        (by fun_prop : Continuous (fun t ↦ (v - t) ^ 2 / 2)).continuousOn).sub
        (hint_f.mono_set hsub_r))]; ring
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (((hint''.mono_set hsub_l).continuousOn_mul hKcont.continuousOn).sub (hint_f.mono_set hsub_l))
    (((hint''.mono_set hsub_r).continuousOn_mul hKcont.continuousOn).sub (hint_f.mono_set hsub_r))
  rw [intervalIntegral.integral_sub (hint''.continuousOn_mul hKcont.continuousOn) hint_f] at hsum
  have hcomb : (∫ t in u..v, midpointPeanoKernel u v t * f'' t) - (∫ t in u..v, f t) =
      -(v - u) * f m := by rw [← hsum, hleft, hright, hm]; ring
  linarith

/-- The midpoint Peano kernel on $[u, v]$ ($u \le v$) has total integral $(v - u)^3 / 24$. -/
theorem integral_midpointPeanoKernel {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, midpointPeanoKernel u v t = (v - u) ^ 3 / 24 := by
  have hrep := midpoint_peano_representation (f := fun x ↦ x ^ 2 / 2) (f' := fun x ↦ x)
    (f'' := fun _ ↦ 1) huv
    (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
    (fun x _ ↦ hasDerivAt_id' x) intervalIntegrable_const
  simp only [mul_one] at hrep
  rw [← hrep, intervalIntegral.integral_div, integral_pow]; norm_num; ring

/-- **Hermite–Hadamard lower bound**: if $f$ is twice differentiable on $[a, b]$ with integrable
nonnegative $f'' \ge 0$, then $M_N(f; a, b) \le \int_a^b f(x)\,dx$ for every $N \ge 1$. -/
theorem compositeMidpointSum_le_integral_of_secondDeriv_nonneg {f f' f'' : ℝ → ℝ} {a b : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hint'' : IntervalIntegrable f'' volume a b)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ f'' x) :
    compositeMidpointSum f a b N ≤ ∫ x in a..b, f x := by
  suffices h0 : 0 ≤ (∫ x in a..b, f x) - compositeMidpointSum f a b N by linarith
  rw [integral_sub_compositeMidpointSum_eq_sum hab hN
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjlt : j < N := Finset.mem_range.mp hj
  set u := a + (j : ℝ) * ((b - a) / N)
  set v := a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)
  obtain ⟨_, huv, _⟩ := panel_endpoints_bounds hab hjlt
  have hmid : (u + v) / 2 = a + ((j : ℝ) + 1 / 2) * ((b - a) / N) := by
    simp only [u, v]; push_cast; ring
  have hsub := panel_Icc_subset hab hjlt
  rw [← hmid, ← panel_width_eq a b N j, midpoint_peano_representation huv
    (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf' x (hsub hx))
    (hint''.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hab]; exact hsub))]
  exact intervalIntegral.integral_nonneg huv fun t ht ↦
    mul_nonneg (midpointPeanoKernel_nonneg u v t) (hnonneg t (hsub ht))

private lemma abs_symm_second_diff_le {f f' f'' : ℝ → ℝ} {u v M₂ t : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hf : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo u v, |f'' x| ≤ M₂)
    (ht : t ∈ Icc 0 ((v - u) / 2)) :
    |f ((u + v) / 2 + t) + f ((u + v) / 2 - t) - 2 * f ((u + v) / 2)| ≤ M₂ * t ^ 2 := by
  set m : ℝ := (u + v) / 2 with hm
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp [sub_eq_zero]; ring
  · let g : ℝ → ℝ := fun s ↦ f (m + s) + f (m - s) - 2 * f m
    let g' : ℝ → ℝ := fun s ↦ f' (m + s) - f' (m - s)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((hcont.comp (by fun_prop : Continuous (fun s ↦ m + s)).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, hs.2, ht.2, hm], by linarith [hs.1, hs.2, ht.2, hm]⟩).add
        (hcont.comp (by fun_prop : Continuous (fun s ↦ m - s)).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, hs.2, ht.2, hm], by linarith [hs.1, hs.2, ht.2, hm]⟩)).sub
        continuousOn_const
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ f (m + r)) (f' (m + s) * 1) s :=
        (hf (m + s) ⟨by linarith [hs.1, hs.2, ht.2, hm],
          by linarith [hs.1, hs.2, ht.2, hm]⟩).comp s ((hasDerivAt_id' s).const_add m)
      have hd2 : HasDerivAt (fun r ↦ f (m - r)) (f' (m - s) * (-1)) s :=
        (hf (m - s) ⟨by linarith [hs.1, hs.2, ht.2, hm],
          by linarith [hs.1, hs.2, ht.2, hm]⟩).comp s ((hasDerivAt_id' s).const_sub m)
      convert (hd1.add hd2).sub (hasDerivAt_const s (2 * f m)) using 1; simp only [g']; ring
    obtain ⟨s, hs, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' htpos hg_cont hg_deriv
      (fun r ↦ r ^ 2) (fun r ↦ 2 * r) (by fun_prop) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    have hsub : Icc (m - s) (m + s) ⊆ Ioo u v := fun _ hx ↦
      ⟨by linarith [hx.1, hs.2, ht.2, hm], by linarith [hx.2, hs.2, ht.2, hm]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith [hs.1])
      (fun x hx ↦ (hf' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf' x (hsub (Ioo_subset_Icc_self hx)))
    have hgs : g' s = f'' ξ * (2 * s) := by
      rw [show (m + s) - (m - s) = 2 * s by ring] at hslope
      change f' (m + s) - f' (m - s) = f'' ξ * (2 * s)
      rw [hslope, div_mul_cancel₀ _ (by linarith [hs.1])]
    have hgt : g t = f'' ξ * t ^ 2 := by
      rw [show g 0 = 0 by simp [g]; ring, sub_zero, zero_pow two_ne_zero, sub_zero, hgs] at hratio
      exact mul_right_cancel₀ (by linarith [hs.1] : (2 * s : ℝ) ≠ 0) (by linarith)
    change |g t| ≤ M₂ * t ^ 2
    rw [hgt, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hbound ξ (hsub (Ioo_subset_Icc_self hξ))) (sq_nonneg t)

/-- Single-panel $C^2$ midpoint error bound on $[u, v]$ ($u \le v$) via `HasDerivAt`:
$|\int_u^v f(x)\,dx - (v - u) f((u + v)/2)| \le M_2 (v - u)^3 / 24$.
Continuity or integrability of $f''$ is not required. -/
theorem abs_integral_sub_midpoint_le_of_hasDerivAt_second {f f' f'' : ℝ → ℝ} {u v M₂ : ℝ}
    (huv : u ≤ v) (hcont : ContinuousOn f (Icc u v))
    (hf : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo u v, |f'' x| ≤ M₂) :
    |(∫ x in u..v, f x) - (v - u) * f ((u + v) / 2)| ≤ M₂ * (v - u) ^ 3 / 24 := by
  set m : ℝ := (u + v) / 2 with hm
  set h : ℝ := (v - u) / 2 with hh_def
  have hh : 0 ≤ h := by linarith
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  have hint_f : IntervalIntegrable f volume u v := by
    rw [← uIcc_of_le huv] at hcont; exact hcont.intervalIntegrable
  have hplus_int : IntervalIntegrable (fun t ↦ f (m + t)) volume 0 h :=
    (hcont.comp (by fun_prop : Continuous (fun t ↦ m + t)).continuousOn fun _ ht ↦ by
      rw [uIcc_of_le hh] at ht
      exact ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    ).intervalIntegrable
  have hminus_int : IntervalIntegrable (fun t ↦ f (m - t)) volume 0 h :=
    (hcont.comp (by fun_prop : Continuous (fun t ↦ m - t)).continuousOn fun _ ht ↦ by
      rw [uIcc_of_le hh] at ht
      exact ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    ).intervalIntegrable
  have hr_eq : ∫ x in m..v, f x = ∫ t in (0 : ℝ)..h, f (m + t) := by
    have hc := intervalIntegral.integral_comp_add_left f m (a := (0 : ℝ)) (b := h)
    rw [add_zero, show m + h = v by rw [hm, hh_def]; ring] at hc; exact hc.symm
  have hl_eq : ∫ x in u..m, f x = ∫ t in (0 : ℝ)..h, f (m - t) := by
    have hc := intervalIntegral.integral_comp_sub_left f m (a := (0 : ℝ)) (b := h)
    rw [sub_zero, show m - h = u by rw [hm, hh_def]; ring] at hc; exact hc.symm
  rw [show (∫ x in u..v, f x) - (v - u) * f m =
      ∫ t in (0 : ℝ)..h, (f (m + t) + f (m - t) - 2 * f m) by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (by rw [uIcc_of_le hum, uIcc_of_le huv]; exact Icc_subset_Icc_right hmv))
      (hint_f.mono_set (by rw [uIcc_of_le hmv, uIcc_of_le huv]; exact Icc_subset_Icc_left hum)),
      hl_eq, hr_eq,
      intervalIntegral.integral_sub (hplus_int.add hminus_int) intervalIntegrable_const,
      intervalIntegral.integral_add hplus_int hminus_int, intervalIntegral.integral_const,
      smul_eq_mul, hh_def]; ring]
  exact ((intervalIntegral.abs_integral_le_integral_abs hh).trans
    (intervalIntegral.integral_mono_on hh ((hplus_int.add hminus_int).sub
      intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ M₂ * t ^ 2)).intervalIntegrable 0 h)
      fun _ ht ↦ abs_symm_second_diff_le huv hcont hf hf' hbound ht)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, integral_pow, hh_def]; norm_num; ring)

private lemma hasDerivAt_of_contDiffOn_two {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    (∀ x ∈ Ioo a b, HasDerivAt f (deriv f x) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have hderiv_oo : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
    (hf.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨fun _ hx ↦
      ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)).hasDerivAt,
    fun x hx ↦ ?_⟩
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    ((hderiv_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

/-- Single-panel $C^2$ midpoint error bound on $[u, v]$ ($u \le v$) via `ContDiffOn ℝ 2`. -/
theorem abs_integral_sub_midpoint_le_of_contDiffOn_two {f : ℝ → ℝ} {u v M₂ : ℝ} (huv : u ≤ v)
    (hf : ContDiffOn ℝ 2 f (Icc u v)) (hbound : ∀ x ∈ Ioo u v, |iteratedDeriv 2 f x| ≤ M₂) :
    |(∫ x in u..v, f x) - (v - u) * f ((u + v) / 2)| ≤ M₂ * (v - u) ^ 3 / 24 :=
  let ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffOn_two hf
  abs_integral_sub_midpoint_le_of_hasDerivAt_second huv hf.continuousOn hd1 hd2 hbound

/-- Composite $C^2$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via `HasDerivAt`:
$|\int_a^b f(x)\,dx - M_N(f; a, b)| \le M_2 (b - a)^3 / (24 N^2)$. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second {f f' f'' : ℝ → ℝ}
    {a b M₂ : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (abs_integral_sub_compositeMidpointSum_le_of_panel (M₂ * ((b - a) / N) ^ 3 / 24) hab hN
    hcont fun j hj ↦ ?_).trans_eq (by field_simp [hN0])
  exact (abs_integral_sub_midpoint_le_of_hasDerivAt_second (panel_endpoints_bounds hab hj).2.1
    (hcont.mono (panel_Icc_subset hab hj)) (fun x hx ↦ hf x (panel_Ioo_subset hab hj hx))
    (fun x hx ↦ hf' x (panel_Ioo_subset hab hj hx))
    (fun x hx ↦ hbound x (panel_Ioo_subset hab hj hx))).trans_eq (by rw [panel_width_eq])

/-- Composite $C^2$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via `ContDiffOn ℝ 2`. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two {f : ℝ → ℝ} {a b M₂ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hbound : ∀ x ∈ Ioo a b, |iteratedDeriv 2 f x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) :=
  let ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffOn_two hf
  abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second hab hN hf.continuousOn hd1 hd2
    hbound

/-- Combined $C^1$/$C^2$ composite midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$). -/
theorem abs_integral_sub_compositeMidpointSum_le_min {f f' f'' : ℝ → ℝ} {a b M₁ M₂ : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound₁ : ∀ x ∈ Ioo a b, |f' x| ≤ M₁) (hbound₂ : ∀ x ∈ Ioo a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤
      min (M₁ * (b - a) ^ 2 / (4 * N)) (M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2)) :=
  le_min (abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt hab hN hcont hf hbound₁)
    (abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second hab hN hcont hf hf' hbound₂)

/-- Step-count threshold criterion on $[a, b]$: if $M_2 (b - a)^3 \le 24 \delta N^2$ ($N \ge 1$),
then the $N$-panel midpoint quadrature error on $[a, b]$ is at most $\delta$. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_threshold {f f' f'' : ℝ → ℝ} {a b M₂ δ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f'' x| ≤ M₂) (hthresh : M₂ * (b - a) ^ 3 ≤ 24 * δ * (N : ℝ) ^ 2) :
    |(∫ x in a..b, f x) - compositeMidpointSum f a b N| ≤ δ := by
  have hden : 0 < 24 * (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); positivity
  exact (abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second hab hN hcont hf hf'
    hbound).trans ((div_le_iff₀ hden).mpr (by linarith))

/-! ### Exactness and Sharpness Witnesses -/

private lemma sum_range_add_half (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1 / 2) = (N : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_add_half_sq (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1 / 2) ^ 2 = (4 * (N : ℝ) ^ 3 - (N : ℝ)) / 12 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- The $N$-panel composite midpoint rule ($N \ge 1$) integrates every affine function $cx + d$
exactly on $[a, b]$. -/
theorem compositeMidpointSum_affine (c d a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    compositeMidpointSum (fun x ↦ c * x + d) a b N = ∫ x in a..b, (c * x + d) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∫ x in a..b, (c * x + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ ↦ c * x)).intervalIntegrable a b)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsum : ∑ j ∈ Finset.range N, (c * (a + ((j : ℝ) + 1 / 2) * ((b - a) / N)) + d) =
      (N : ℝ) * (c * a + d) + c * ((b - a) / N) * ((N : ℝ) ^ 2 / 2) := by
    have h1 : ∑ j ∈ Finset.range N, (c * (a + ((j : ℝ) + 1 / 2) * ((b - a) / N)) + d) =
        ∑ j ∈ Finset.range N, ((c * a + d) + (c * ((b - a) / N)) * ((j : ℝ) + 1 / 2)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_add_half]
  rw [hint, compositeMidpointSum_def, hsum]; field_simp [hN0]; ring

/-- **Sharpness of the $C^2$ constant $1/24$**: for $f(x) = x^2$ ($f'' \equiv 2$) and $N \ge 1$,
$\int_a^b x^2\,dx - M_N(x^2; a, b) = (b - a)^3 / (12 N^2) = 2 (b - a)^3 / (24 N^2)$. -/
theorem integral_sq_sub_compositeMidpointSum_sq (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in a..b, x ^ 2) - compositeMidpointSum (fun x ↦ x ^ 2) a b N =
      (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_pow, compositeMidpointSum_def]
  set h : ℝ := (b - a) / N
  have h1 : ∑ j ∈ Finset.range N, (a + ((j : ℝ) + 1 / 2) * h) ^ 2 =
      ∑ j ∈ Finset.range N,
        (a ^ 2 + (2 * a * h) * ((j : ℝ) + 1 / 2) + h ^ 2 * ((j : ℝ) + 1 / 2) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_add_half, sum_range_add_half_sq]
  simp only [h]; norm_num; field_simp [hN0]; ring

/-- **Sharpness of the Lipschitz constant $1/4$**: $f(x) = |x - (a + b)/2|$ attains exact error
$(b - a)^2 / 4$ in the single-panel midpoint rule on $[a, b]$ ($a \le b$). -/
theorem integral_abs_sub_mid_sub_compositeMidpointSum_one {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, |x - (a + b) / 2|) - compositeMidpointSum (fun x ↦ |x - (a + b) / 2|) a b 1 =
      (b - a) ^ 2 / 4 := by
  rw [compositeMidpointSum_one, sub_self, abs_zero, mul_zero, sub_zero]
  exact integral_abs_sub_midpoint hab

/-- **Smooth $C^1$ sharpness of the constant $1/4$**: for any $a < b$ and $c < 1/4$, there exists
an everywhere-differentiable $f$ with $|f'| \le 1$ whose single-panel midpoint error on $[a, b]$
strictly exceeds $c (b - a)^2$. -/
theorem exists_hasDerivAt_midpoint_error_gt {a b c : ℝ} (hab : a < b) (hc : c < 1 / 4) :
    ∃ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ (∀ x, |f' x| ≤ 1) ∧
      c * (b - a) ^ 2 < |(∫ x in a..b, f x) - compositeMidpointSum f a b 1| := by
  set m : ℝ := (a + b) / 2 with hm
  set ε : ℝ := (1 / 4 - c) * (b - a) / 2 with hε_def
  have hba : 0 < b - a := sub_pos.mpr hab
  have h14 : 0 < 1 / 4 - c := sub_pos.mpr hc
  have hε : 0 < ε := by positivity
  let f : ℝ → ℝ := fun x ↦ Real.sqrt ((x - m) ^ 2 + ε ^ 2)
  refine ⟨f, fun x ↦ (x - m) / Real.sqrt ((x - m) ^ 2 + ε ^ 2), ?_, ?_, ?_⟩
  · intro x
    have h1 : HasDerivAt (fun t ↦ (t - m) ^ 2 + ε ^ 2) (2 * (x - m)) x := by
      simpa [mul_comm] using (((hasDerivAt_id' x).sub_const m).pow 2).add_const (ε ^ 2)
    convert h1.sqrt (ne_of_gt (by positivity)) using 1; field_simp
  · intro x
    have hpos : 0 < Real.sqrt ((x - m) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  · have hint_ge : (b - a) ^ 2 / 4 ≤ ∫ x in a..b, f x := by
      rw [← integral_abs_sub_midpoint hab.le]
      exact intervalIntegral.integral_mono_on hab.le
        ((by fun_prop : Continuous (fun x : ℝ ↦ |x - (a + b) / 2|)).intervalIntegrable a b)
        ((by fun_prop : Continuous f).intervalIntegrable a b) fun x _ ↦ by
          rw [← hm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hfm : f m = ε := by
      simp only [f, sub_self, zero_pow two_ne_zero, zero_add]; exact Real.sqrt_sq hε.le
    refine (lt_of_lt_of_le ?_ (le_abs_self _))
    rw [compositeMidpointSum_one]; change c * (b - a) ^ 2 < (∫ x in a..b, f x) - (b - a) * f m
    rw [hfm]
    have hgap : (b - a) ^ 2 / 4 - (b - a) * ε - c * (b - a) ^ 2 =
        (1 / 4 - c) * (b - a) ^ 2 / 2 := by rw [hε_def]; ring
    nlinarith [sq_pos_of_pos hba]

end PaperLib.Quadrature
