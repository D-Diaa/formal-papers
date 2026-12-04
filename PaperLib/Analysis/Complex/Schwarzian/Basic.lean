/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Foundations of the Complex Schwarzian Derivative

Defines the complex Schwarzian derivative `PaperLib.Complex.schwarzian` on `ℂ → ℂ` and establishes
its basic algebraic, local-germ, pre-Schwarzian logarithmic-derivative, cocycle chain-rule, and
Möbius-invariance properties from Mathlib under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Complex.schwarzian`: the complex Schwarzian derivative
  `(2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) / (2 * deriv f z ^ 2)`,
  totalized to `0` at critical or non-differentiable points where `deriv f z = 0`.

## Main results

- `PaperLib.Complex.schwarzian_def`, `PaperLib.Complex.schwarzian_apply`,
  `PaperLib.Complex.schwarzian_eq_div_sub_sq`, `PaperLib.Complex.schwarzian_of_deriv_eq_zero`,
  `PaperLib.Complex.schwarzian_congr_nhds`, `PaperLib.Complex.schwarzian_id`,
  `PaperLib.Complex.schwarzian_const`: unfolding, quotient-difference form, critical-point
  vanishing, neighborhood congruence, and vanishing on `id` and constant maps.
- `PaperLib.Complex.schwarzian_eq_deriv_logDeriv_deriv_sub`: Riccati / pre-Schwarzian
  representation `deriv (logDeriv (deriv f)) z - logDeriv (deriv f) z ^ 2 / 2` for locally
  analytic functions with nonvanishing derivative.
- `PaperLib.Complex.schwarzian_comp`: the cocycle chain rule
  `schwarzian (f ∘ g) z = schwarzian f (g z) * deriv g z ^ 2 + schwarzian g z`, valid both when
  `deriv g z ≠ 0` and (under totalization) when `deriv g z = 0`.
- `PaperLib.Complex.schwarzian_const_mul_add`, `PaperLib.Complex.schwarzian_affine`,
  `PaperLib.Complex.schwarzian_zpow`, `PaperLib.Complex.schwarzian_pow`,
  `PaperLib.Complex.schwarzian_inv`, `PaperLib.Complex.schwarzian_fun_inv`,
  `PaperLib.Complex.schwarzian_moebius`, `PaperLib.Complex.schwarzian_moebius_id`: affine
  invariance, power-function evaluation `(1 - m ^ 2) / (2 * z ^ 2)`, inversion invariance, and
  Möbius invariance and vanishing.
- `PaperLib.Complex.schwarzian_exp`, `PaperLib.Complex.schwarzian_exp_ne_zero`: exact value
  `-1 / 2` and non-vanishing witness for `Complex.exp`.

## References

- Einar Hille, *Ordinary Differential Equations in the Complex Domain*, John Wiley & Sons,
  New York (1976), Chapter 10.
- Olli Lehto, *Univalent Functions and Teichmüller Spaces*, Graduate Texts in Mathematics
  **109**, Springer-Verlag, New York (1987), `doi:10.1007/978-1-4613-8652-0`,
  ISBN `978-1-4613-8652-0`.
- Zeev Nehari, *The Schwarzian derivative and schlicht functions*, Bull. Amer. Math. Soc. **55**
  (1949), no. 6, 545–551, `doi:10.1090/s0002-9904-1949-09241-8`.

## Tags

complex analysis, Schwarzian derivative, Mobius transformation, cocycle
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter Topology

/-! ### Definition and elementary properties -/

/-- The complex Schwarzian derivative of `f : ℂ → ℂ` at `z : ℂ`:
`S(f)(z) = (2 * f'''(z) * f'(z) - 3 * f''(z)^2) / (2 * f'(z)^2)`.
At critical or non-differentiable points (`deriv f z = 0`), field division by zero totalizes
this expression to `0`. -/
@[expose] noncomputable def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) / (2 * deriv f z ^ 2)

/-- Function-level unfolding of `PaperLib.Complex.schwarzian`. -/
theorem schwarzian_def (f : ℂ → ℂ) :
    schwarzian f = fun z ↦
      (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) /
        (2 * deriv f z ^ 2) := by
  funext z
  rw [schwarzian]

/-- Pointwise unfolding of `PaperLib.Complex.schwarzian`. -/
@[grind =]
theorem schwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    schwarzian f z =
      (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) /
        (2 * deriv f z ^ 2) := by
  rw [schwarzian]

/-- Equivalent quotient-difference formula `f'''(z)/f'(z) - (3/2) * (f''(z)/f'(z))^2`, valid
unconditionally (including at critical points by division totalization). -/
theorem schwarzian_eq_div_sub_sq (f : ℂ → ℂ) (z : ℂ) :
    schwarzian f z =
      iteratedDeriv 3 f z / deriv f z - (3 / 2 : ℂ) * (iteratedDeriv 2 f z / deriv f z) ^ 2 := by
  rw [schwarzian_apply]
  by_cases h : deriv f z = 0
  · simp [h]
  · field_simp [h]

/-- At any point where `deriv f z = 0`, the totalized Schwarzian derivative vanishes. -/
theorem schwarzian_of_deriv_eq_zero {f : ℂ → ℂ} {z : ℂ} (h : deriv f z = 0) :
    schwarzian f z = 0 := by
  simp [schwarzian_apply, h]

/-- Germ invariance: if `f` and `g` agree on a neighborhood of `z`, then
`schwarzian f z = schwarzian g z`. -/
theorem schwarzian_congr_nhds {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    schwarzian f z = schwarzian g z := by
  rw [schwarzian_apply, schwarzian_apply, h.deriv_eq, h.iteratedDeriv_eq 2,
    h.iteratedDeriv_eq 3]

/-- The Schwarzian derivative of the identity map vanishes everywhere. -/
theorem schwarzian_id (z : ℂ) : schwarzian id z = 0 := by
  have h1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := deriv_id''
  have h2 : iteratedDeriv 2 (id : ℂ → ℂ) z = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
  have h3 : iteratedDeriv 3 (id : ℂ → ℂ) z = 0 := by
    have h2fun : iteratedDeriv 2 (id : ℂ → ℂ) = fun _ ↦ 0 := by
      funext w
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
    rw [iteratedDeriv_succ, h2fun, deriv_const]
  simp [schwarzian_apply, h2, h3]

/-- The Schwarzian derivative of any constant map vanishes everywhere. -/
theorem schwarzian_const (c z : ℂ) : schwarzian (fun _ ↦ c) z = 0 :=
  schwarzian_of_deriv_eq_zero (deriv_const z c)

/-! ### Pre-Schwarzian logarithmic-derivative representation -/

/-- For `f : ℂ → ℂ` analytic at `z` with `deriv f z ≠ 0`, the Schwarzian derivative satisfies
`schwarzian f z = deriv (logDeriv (deriv f)) z - logDeriv (deriv f) z ^ 2 / 2`. -/
theorem schwarzian_eq_deriv_logDeriv_deriv_sub {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf' : deriv f z ≠ 0) :
    schwarzian f z = deriv (logDeriv (deriv f)) z - logDeriv (deriv f) z ^ 2 / 2 := by
  have hd1 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    hf.deriv.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) z) z :=
    hf.deriv.deriv.differentiableAt.hasDerivAt
  have hlog_eq : logDeriv (deriv f) = fun w ↦ deriv (deriv f) w / deriv f w := by
    funext w
    exact logDeriv_apply (deriv f) w
  have hlog_deriv : HasDerivAt (logDeriv (deriv f))
      ((deriv (deriv (deriv f)) z * deriv f z - deriv (deriv f) z * deriv (deriv f) z) /
        deriv f z ^ 2) z := by
    rw [hlog_eq]
    exact hd2.fun_div hd1 hf'
  rw [hlog_deriv.deriv, hlog_eq]
  dsimp only
  rw [schwarzian_apply,
    show iteratedDeriv 2 f z = deriv (deriv f) z by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 3 f z = deriv (deriv (deriv f)) z by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
  field_simp [hf']
  ring

/-! ### Cocycle chain rule -/

private lemma deriv_comp_of_analyticAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z :=
  (hf.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt).deriv

private lemma eventually_deriv_comp_of_analyticAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) :
    deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
  have hfg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w) ∧ AnalyticAt ℂ g w :=
    (hg.continuousAt.eventually hf.eventually_analyticAt).and hg.eventually_analyticAt
  filter_upwards [hfg] with w hw
  exact deriv_comp_of_analyticAt hw.1 hw.2

private lemma eventually_iteratedDeriv_two_comp_of_analyticAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) :
    deriv (deriv (f ∘ g)) =ᶠ[𝓝 z] fun w ↦
      iteratedDeriv 2 f (g w) * deriv g w ^ 2 + deriv f (g w) * iteratedDeriv 2 g w := by
  have hfg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w) ∧ AnalyticAt ℂ g w :=
    (hg.continuousAt.eventually hf.eventually_analyticAt).and hg.eventually_analyticAt
  have hev1 := eventually_deriv_comp_of_analyticAt hf hg
  filter_upwards [hev1.eventuallyEq_nhds, hfg] with w hw1 hw_an
  have hf'w : HasDerivAt (fun u ↦ deriv f (g u)) (iteratedDeriv 2 f (g w) * deriv g w) w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hw_an.1.deriv.differentiableAt.hasDerivAt.comp w hw_an.2.differentiableAt.hasDerivAt
  have hg'w : HasDerivAt (deriv g) (iteratedDeriv 2 g w) w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hw_an.2.deriv.differentiableAt.hasDerivAt
  have hprod := hf'w.fun_mul hg'w
  rw [hw1.deriv_eq, hprod.deriv]
  ring

/-- **Cocycle chain rule** for the complex Schwarzian derivative: if `f` is analytic at `g z`,
`g` is analytic at `z`, and `deriv f (g z) ≠ 0`, then
`schwarzian (f ∘ g) z = schwarzian f (g z) * deriv g z ^ 2 + schwarzian g z`
(holding both when `deriv g z ≠ 0` and under critical-point totalization when `deriv g z = 0`). -/
theorem schwarzian_comp {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z) (hf' : deriv f (g z) ≠ 0) :
    schwarzian (f ∘ g) z = schwarzian f (g z) * deriv g z ^ 2 + schwarzian g z := by
  by_cases hg' : deriv g z = 0
  · have hcomp' : deriv (f ∘ g) z = 0 := by
      rw [deriv_comp_of_analyticAt hf hg, hg', mul_zero]
    rw [schwarzian_of_deriv_eq_zero hcomp', schwarzian_of_deriv_eq_zero hg', hg']
    ring
  · have hd1 : deriv (f ∘ g) z = deriv f (g z) * deriv g z :=
      deriv_comp_of_analyticAt hf hg
    have hev2 := eventually_iteratedDeriv_two_comp_of_analyticAt hf hg
    have hd2 : iteratedDeriv 2 (f ∘ g) z =
        iteratedDeriv 2 f (g z) * deriv g z ^ 2 + deriv f (g z) * iteratedDeriv 2 g z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hev2.eq_of_nhds
    have hd3 : iteratedDeriv 3 (f ∘ g) z =
        iteratedDeriv 3 f (g z) * deriv g z ^ 3 +
          3 * iteratedDeriv 2 f (g z) * deriv g z * iteratedDeriv 2 g z +
          deriv f (g z) * iteratedDeriv 3 g z := by
      have hf2 : HasDerivAt (fun u ↦ iteratedDeriv 2 f (g u))
          (iteratedDeriv 3 f (g z) * deriv g z) z := by
        have hcomp : HasDerivAt (deriv (deriv f) ∘ g)
            (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
          hf.deriv.deriv.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Function.comp_def] using hcomp
      have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hg.deriv.differentiableAt.hasDerivAt
      have hg1_sq : HasDerivAt (fun u ↦ deriv g u ^ 2)
          (2 * deriv g z * iteratedDeriv 2 g z) z := by
        have hsq := (hg1.fun_mul hg1).congr_deriv (by ring :
          iteratedDeriv 2 g z * deriv g z + deriv g z * iteratedDeriv 2 g z =
            2 * deriv g z * iteratedDeriv 2 g z)
        simpa only [sq] using hsq
      have hf1 : HasDerivAt (fun u ↦ deriv f (g u)) (iteratedDeriv 2 f (g z) * deriv g z) z := by
        have hcomp := hf.deriv.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Function.comp_def] using hcomp
      have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z := by
        have h := hg.deriv.deriv.differentiableAt.hasDerivAt
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h
      have hsum := (hf2.fun_mul hg1_sq).fun_add (hf1.fun_mul hg2)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev2.deriv_eq, hsum.deriv]
      ring
    rw [schwarzian_eq_div_sub_sq, schwarzian_eq_div_sub_sq, schwarzian_eq_div_sub_sq,
      hd1, hd2, hd3]
    field_simp [hf', hg']
    ring

/-! ### Affine, power, inversion, and Möbius invariance -/

private lemma iteratedDeriv_two_const_mul_add (f : ℂ → ℂ) (a b z : ℂ) :
    iteratedDeriv 2 (fun w ↦ a * f w + b) z = a * iteratedDeriv 2 f z := by
  have h1 : deriv (fun w ↦ a * f w + b) = fun w ↦ a * deriv f w := by
    funext w
    rw [deriv_add_const, deriv_const_mul_field]
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const_mul_field]
  rw [show deriv (deriv f) z = iteratedDeriv 2 f z by rw [iteratedDeriv_succ, iteratedDeriv_one]]

private lemma iteratedDeriv_three_const_mul_add (f : ℂ → ℂ) (a b z : ℂ) :
    iteratedDeriv 3 (fun w ↦ a * f w + b) z = a * iteratedDeriv 3 f z := by
  have h2 : iteratedDeriv 2 (fun w ↦ a * f w + b) = fun w ↦ a * iteratedDeriv 2 f w := by
    funext w
    exact iteratedDeriv_two_const_mul_add f a b w
  rw [iteratedDeriv_succ, h2, deriv_const_mul_field, ← iteratedDeriv_succ]

/-- Invariance of the complex Schwarzian derivative under nondegenerate affine post-composition
`w ↦ a * f w + b` (`a ≠ 0`). -/
theorem schwarzian_const_mul_add {f : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    schwarzian (fun w ↦ a * f w + b) z = schwarzian f z := by
  have h1 : deriv (fun w ↦ a * f w + b) z = a * deriv f z := by
    rw [deriv_add_const, deriv_const_mul_field]
  have h2 := iteratedDeriv_two_const_mul_add f a b z
  have h3 := iteratedDeriv_three_const_mul_add f a b z
  rw [schwarzian_apply, schwarzian_apply, h1, h2, h3]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  calc
    (2 * (a * iteratedDeriv 3 f z) * (a * deriv f z) - 3 * (a * iteratedDeriv 2 f z) ^ 2) /
        (2 * (a * deriv f z) ^ 2)
      = (a ^ 2 * (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2)) /
          (a ^ 2 * (2 * deriv f z ^ 2)) := by ring
    _ = (2 * iteratedDeriv 3 f z * deriv f z - 3 * iteratedDeriv 2 f z ^ 2) /
          (2 * deriv f z ^ 2) := mul_div_mul_left _ _ ha2

/-- Vanishing of the complex Schwarzian derivative on every affine function `w ↦ a * w + b`
(including `a = 0`). -/
theorem schwarzian_affine (a b z : ℂ) : schwarzian (fun w ↦ a * w + b) z = 0 := by
  by_cases ha : a = 0
  · subst ha
    simpa only [zero_mul, zero_add] using schwarzian_const b z
  · exact (schwarzian_const_mul_add (f := id) ha b z).trans (schwarzian_id z)

/-- Explicit Schwarzian derivative of the integer power function `w ↦ w ^ m` (`m ≠ 0`):
`schwarzian (fun w ↦ w ^ m) z = (1 - (m : ℂ) ^ 2) / (2 * z ^ 2)`. -/
theorem schwarzian_zpow {m : ℤ} (hm : m ≠ 0) (z : ℂ) :
    schwarzian (fun w ↦ w ^ m) z = (1 - (m : ℂ) ^ 2) / (2 * z ^ 2) := by
  have h1 : deriv (fun w : ℂ ↦ w ^ m) = fun w ↦ (m : ℂ) * w ^ (m - 1) := by
    funext w
    exact deriv_zpow m w
  have h2 : iteratedDeriv 2 (fun w : ℂ ↦ w ^ m) =
      fun w ↦ (m : ℂ) * ((m - 1 : ℤ) : ℂ) * w ^ (m - 2) := by
    funext w
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const_mul_field, deriv_zpow,
      show m - 1 - 1 = m - 2 by ring, mul_assoc]
  have h3 : iteratedDeriv 3 (fun w : ℂ ↦ w ^ m) z =
      (m : ℂ) * ((m - 1 : ℤ) : ℂ) * ((m - 2 : ℤ) : ℂ) * z ^ (m - 3) := by
    rw [iteratedDeriv_succ, h2,
      show (fun w : ℂ ↦ (m : ℂ) * ((m - 1 : ℤ) : ℂ) * w ^ (m - 2)) =
        (fun w ↦ ((m : ℂ) * ((m - 1 : ℤ) : ℂ)) * w ^ (m - 2)) by funext w; ring,
      deriv_const_mul_field, deriv_zpow, show m - 2 - 1 = m - 3 by ring]
    ring
  by_cases hz : z = 0
  · subst hz
    by_cases hm1 : m = 1
    · subst hm1
      have hfun : (fun w : ℂ ↦ w ^ (1 : ℤ)) = id := funext zpow_one
      rw [hfun, schwarzian_id]
      simp
    · have hm1' : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
      have hd0 : deriv (fun w : ℂ ↦ w ^ m) 0 = 0 := by
        rw [h1]
        simp [zero_zpow _ hm1']
      rw [schwarzian_of_deriv_eq_zero hd0]
      simp
  · have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hz1_ne : z ^ (m - 1) ≠ 0 := zpow_ne_zero _ hz
    have hz2 : z ^ (m - 2) = z ^ (m - 1) * z⁻¹ := by
      rw [show m - 2 = (m - 1) + (-1) by ring, zpow_add₀ hz, zpow_neg_one]
    have hz3 : z ^ (m - 3) = z ^ (m - 1) * (z⁻¹) ^ 2 := by
      rw [show m - 3 = (m - 1) + (-2) by ring, zpow_add₀ hz,
        show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
    rw [schwarzian_apply, h1, h2, h3]
    dsimp only
    rw [hz2, hz3]
    push_cast
    field_simp [hm_ne, hz, hz1_ne]
    ring

/-- Explicit Schwarzian derivative of the natural-power function `w ↦ w ^ n` (`n ≠ 0`):
`schwarzian (fun w ↦ w ^ n) z = (1 - (n : ℂ) ^ 2) / (2 * z ^ 2)`. -/
theorem schwarzian_pow {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    schwarzian (fun w ↦ w ^ n) z = (1 - (n : ℂ) ^ 2) / (2 * z ^ 2) := by
  have hm : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  simpa only [zpow_natCast, Int.cast_natCast] using schwarzian_zpow hm z

/-- Vanishing of the complex Schwarzian derivative on the inversion map `w ↦ w⁻¹`. -/
theorem schwarzian_inv (z : ℂ) : schwarzian (fun w ↦ w⁻¹) z = 0 := by
  have h := schwarzian_zpow (m := -1) (by decide) z
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_sq, one_pow, sub_self, zero_div]
    using h

/-- Invariance of the complex Schwarzian derivative under inversion: if `f` is analytic at `z`
and `f z ≠ 0`, then `schwarzian (fun w ↦ (f w)⁻¹) z = schwarzian f z`. -/
theorem schwarzian_fun_inv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    schwarzian (fun w ↦ (f w)⁻¹) z = schwarzian f z := by
  have hinv_an : AnalyticAt ℂ (fun y : ℂ ↦ y⁻¹) (f z) := analyticAt_inv hfz
  have hinv_deriv : deriv (fun y : ℂ ↦ y⁻¹) (f z) ≠ 0 := by
    rw [deriv_inv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hfz))
  have hcomp := schwarzian_comp hinv_an hf hinv_deriv
  change schwarzian (fun w ↦ (f w)⁻¹) z =
      schwarzian (fun y ↦ y⁻¹) (f z) * deriv f z ^ 2 + schwarzian f z at hcomp
  rw [hcomp, schwarzian_inv, zero_mul, zero_add]

/-- **Möbius post-composition invariance** of the complex Schwarzian derivative: if
`a * d - b * c ≠ 0`, `f` is analytic at `z`, and `c * f z + d ≠ 0`, then
`schwarzian (fun w ↦ (a * f w + b) / (c * f w + d)) z = schwarzian f z`. -/
theorem schwarzian_moebius {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hden : c * f z + d ≠ 0) :
    schwarzian (fun w ↦ (a * f w + b) / (c * f w + d)) z = schwarzian f z := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_mul, zero_add] at hden
    rw [mul_zero, sub_zero] at hD
    have had : a / d ≠ 0 := div_ne_zero (left_ne_zero_of_mul hD) hden
    have heq : (fun w ↦ (a * f w + b) / (0 * f w + d)) =
        (fun w ↦ (a / d) * f w + (b / d)) := by
      funext w
      rw [zero_mul, zero_add]
      ring
    rw [heq]
    exact schwarzian_const_mul_add had (b / d) z
  · have hcont : ContinuousAt (fun w ↦ c * f w + d) z :=
      (continuousAt_const.mul hf.continuousAt).add continuousAt_const
    have hev_ne : ∀ᶠ w in 𝓝 z, c * f w + d ≠ 0 := hcont.eventually_ne hden
    have hev_eq : (fun w ↦ (a * f w + b) / (c * f w + d)) =ᶠ[𝓝 z]
        fun w ↦ ((b * c - a * d) / c) * (c * f w + d)⁻¹ + (a / c) := by
      filter_upwards [hev_ne] with w hw
      calc (a * f w + b) / (c * f w + d)
          = (c * (a * f w + b)) / (c * (c * f w + d)) := (mul_div_mul_left _ _ hc).symm
        _ = (a * (c * f w + d) + (b * c - a * d)) / (c * (c * f w + d)) := by ring_nf
        _ = (a * (c * f w + d)) / (c * (c * f w + d)) +
              (b * c - a * d) / (c * (c * f w + d)) := add_div _ _ _
        _ = a / c + ((b * c - a * d) / c) * (c * f w + d)⁻¹ := by
            rw [mul_div_mul_right _ _ hw, ← div_div, div_eq_mul_inv ((b * c - a * d) / c)]
        _ = ((b * c - a * d) / c) * (c * f w + d)⁻¹ + (a / c) := add_comm _ _
    have hcoeff : (b * c - a * d) / c ≠ 0 := by
      refine div_ne_zero ?_ hc
      intro h0
      exact hD (by linear_combination -h0)
    have han_lin : AnalyticAt ℂ (fun w ↦ c * f w + d) z :=
      (analyticAt_const.mul hf).add analyticAt_const
    rw [schwarzian_congr_nhds hev_eq, schwarzian_const_mul_add hcoeff (a / c) z,
      schwarzian_fun_inv han_lin hden, schwarzian_const_mul_add hc d z]

/-- Vanishing of the complex Schwarzian derivative on every nondegenerate Möbius transformation
`w ↦ (a * w + b) / (c * w + d)` away from its pole `c * z + d = 0`. -/
theorem schwarzian_moebius_id {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    {z : ℂ} (hz : c * z + d ≠ 0) :
    schwarzian (fun w ↦ (a * w + b) / (c * w + d)) z = 0 :=
  (schwarzian_moebius hD analyticAt_id hz).trans (schwarzian_id z)

/-! ### Concrete non-vanishing witness (`Complex.exp`) -/

/-- Exact Schwarzian derivative of `Complex.exp`: `schwarzian Complex.exp z = -(1 / 2 : ℂ)`. -/
theorem schwarzian_exp (z : ℂ) : schwarzian Complex.exp z = -(1 / 2 : ℂ) := by
  have h1 : deriv Complex.exp z = Complex.exp z := by rw [Complex.deriv_exp]
  have h2 : iteratedDeriv 2 Complex.exp z = Complex.exp z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp, Complex.deriv_exp]
  have h3 : iteratedDeriv 3 Complex.exp z = Complex.exp z := by
    have h2fun : iteratedDeriv 2 Complex.exp = Complex.exp := by
      funext w
      rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp, Complex.deriv_exp]
    rw [iteratedDeriv_succ, h2fun, Complex.deriv_exp]
  rw [schwarzian_eq_div_sub_sq, h1, h2, h3, div_self (Complex.exp_ne_zero z)]
  ring

/-- Non-vanishing witness: `Complex.exp` has nonzero Schwarzian derivative everywhere on `ℂ`. -/
theorem schwarzian_exp_ne_zero (z : ℂ) : schwarzian Complex.exp z ≠ 0 := by
  rw [schwarzian_exp]
  norm_num

/-! ### Joint-hypothesis non-vacuity check -/

example :
    schwarzian (Complex.exp ∘ fun w : ℂ ↦ w ^ 2) 1 =
      schwarzian Complex.exp ((1 : ℂ) ^ 2) * deriv (fun w : ℂ ↦ w ^ 2) 1 ^ 2 +
        schwarzian (fun w : ℂ ↦ w ^ 2) 1 := by
  have h1 : AnalyticAt ℂ Complex.exp ((1 : ℂ) ^ 2) := analyticAt_cexp
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) 1 := analyticAt_id.pow 2
  have h3 : deriv Complex.exp ((1 : ℂ) ^ 2) ≠ 0 := by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  exact schwarzian_comp h1 h2 h3

example :
    schwarzian (Complex.exp ∘ fun w : ℂ ↦ w ^ 2) 0 =
      schwarzian Complex.exp ((0 : ℂ) ^ 2) * deriv (fun w : ℂ ↦ w ^ 2) 0 ^ 2 +
        schwarzian (fun w : ℂ ↦ w ^ 2) 0 := by
  have h1 : AnalyticAt ℂ Complex.exp ((0 : ℂ) ^ 2) := analyticAt_cexp
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) 0 := analyticAt_id.pow 2
  have h3 : deriv Complex.exp ((0 : ℂ) ^ 2) ≠ 0 := by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  exact schwarzian_comp h1 h2 h3

example :
    schwarzian (fun w : ℂ ↦ (1 * Complex.exp w + 2) / (3 * Complex.exp w + 4)) 0 =
      -(1 / 2 : ℂ) := by
  have hD : (1 : ℂ) * 4 - 2 * 3 ≠ 0 := by norm_num
  have hden : (3 : ℂ) * Complex.exp 0 + 4 ≠ 0 := by
    rw [Complex.exp_zero]
    norm_num
  exact (schwarzian_moebius hD analyticAt_cexp hden).trans (schwarzian_exp 0)

end PaperLib.Complex
