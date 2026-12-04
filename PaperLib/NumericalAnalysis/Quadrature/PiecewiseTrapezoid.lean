/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Order.Interval.Finite

/-!
# Piecewise-$C^2$ Composite Trapezoidal Quadrature and Lipschitz Error Bounds

Reusable numerical quadrature infrastructure extending
`PaperLib.NumericalAnalysis.Approximation.Trapezoidal` to Lipschitz and piecewise-$C^2$
integrands on compact real intervals $[a, b]$ ($a \le b$), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-panel Lipschitz error bound and automatic Lipschitz regularity**:
   `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitz` establishes the
   $O(h^2)$ single-panel error bound $(L / 2)(b - a)^2$ for $L$-Lipschitz integrands on $[a, b]$,
   and `Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset` recovers the global
   $L$-Lipschitz bound on $[a, b]$ from continuity on $[a, b]$ together with $|f'| \le L$ off a
   finite breakpoint set $F$.
2. **Interior-$C^2$ Peano representation and single-panel bound**:
   `Quadrature.integral_sub_trapezoidalRule_eq_peano_of_Ioo` and
   `Quadrature.abs_integral_sub_trapezoidalRule_le_of_Ioo` relax the two-sided endpoint
   differentiability hypotheses of `intervalIntegral.abs_integral_sub_trapezoidalRule_le` to
   continuity of $f, f'$ on $[a, b]$ and differentiability on $(a, b)$, permitting corners at
   grid nodes.
3. **Piecewise-$C^2$ composite $O(n^{-2})$ convergence and nodal stability**:
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2` decomposes the
   uniform $n$-panel grid into regular panels disjoint from $F$ (bounded by
   $M (b - a)^3 / (12 n^2)$) and at most $|F|$ irregular panels containing a breakpoint
   (bounded by $|F| (L / 2) (b - a)^2 / n^2$), yielding
   `Quadrature.tendsto_compositeTrapezoidal_of_piecewise_C2`;
   `Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound` establishes stability under
   nodal perturbations bounded at the $n + 1$ grid points.
4. **Sharpness and discontinuous counterexamples**:
   positive evaluations on $[0, 1]$ for the piecewise-quadratic/affine $C^1$ integrand
   $t \mapsto \mathbf{1}_{t \le 1/2}\,t^2 + \mathbf{1}_{t > 1/2}\,(t - 1/4)$ (second-derivative
   jump $2$ at $1/2$) and the kinked integrand $t \mapsto |t - 1/2|$ (exact $\Theta(n^{-2})$ error
   $1 / (4 n^2)$ on odd grids), together with jump-discontinuity counterexamples
   $t \mapsto \mathbf{1}_{t \ge 1/2}$ (exact error $1 / (2 n)$ on even grids $n = 2 m$, failing
   $O(n^{-2})$, while symmetrically canceling to $0$ on odd grids) and
   $t \mapsto \mathbf{1}_{t > 0}$ (exact error $1 / (2 n)$ for every $n \ge 1$, including all odd
   grids).

## Main results

- `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitz`
- `Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset`
- `Quadrature.integral_sub_trapezoidalRule_eq_peano_of_Ioo`
- `Quadrature.abs_integral_sub_trapezoidalRule_le_of_Ioo`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2`
- `Quadrature.tendsto_compositeTrapezoidal_of_piecewise_C2`
- `Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_pwQuad_le`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_abs_sub_half_le`
- `Quadrature.integral_sub_compositeTrapezoidal_abs_sub_half_odd`
- `Quadrature.integral_step_half_unit`
- `Quadrature.integral_sub_compositeTrapezoidal_step_half_even`
- `Quadrature.integral_sub_compositeTrapezoidal_step_half_odd`
- `Quadrature.not_inv_sq_bound_compositeTrapezoidal_step_half`
- `Quadrature.integral_sub_compositeTrapezoidal_step_zero_unit`

## References

- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, `doi:10.1017/cbo9780511801181`, ISBN `9780511801181`.
- H. Braß and K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs **178**,
  American Mathematical Society, 2011, `doi:10.1090/surv/178`.

## Tags

numerical quadrature, composite trapezoidal rule, Peano kernel, Lipschitz, piecewise C2
-/

public section

namespace Quadrature

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### 1. Single-Panel Lipschitz Bound and Automatic Lipschitz Regularity -/

section Lipschitz

/-- **Single-panel Lipschitz error bound** for `intervalIntegral.trapezoidalRule`: if `a ≤ b`,
`0 ≤ L`, and `f` is `L`-Lipschitz on `Icc a b`, then
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (L / 2) * (b - a) ^ 2`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_lipschitz
    {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (L / 2) * (b - a) ^ 2 := by
  have hLip : LipschitzOnWith ⟨L, hL⟩ f (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact hlip x hx y hy
  have hf_cont : ContinuousOn f (Icc a b) := hLip.continuousOn
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (f a + f b) / 2) volume a b :=
    intervalIntegrable_const
  have hsub : (∫ x in a..b, f x) - trapezoidalRule f a b =
      ∫ x in a..b, (f x - (f a + f b) / 2) := by
    rw [intervalIntegral.integral_sub hf_int hconst, intervalIntegral.integral_const,
      smul_eq_mul, trapezoidalRule_def]
    ring
  rw [hsub]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab (hf_int.sub hconst).abs
    (intervalIntegrable_const (c := (L / 2) * (b - a))) fun x hx ↦ ?_).trans_eq ?_
  · have hxa : |f x - f a| ≤ L * (x - a) := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hx.1)] using
        hlip x hx a (left_mem_Icc.mpr hab)
    have hxb : |f x - f b| ≤ L * (b - x) := by
      have h := hlip x hx b (right_mem_Icc.mpr hab)
      have hdist : |x - b| = b - x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hx.2)
      rwa [hdist] at h
    calc
      |f x - (f a + f b) / 2|
          = |(f x - f a) / 2 + (f x - f b) / 2| := by ring_nf
      _ ≤ |(f x - f a) / 2| + |(f x - f b) / 2| := abs_add_le _ _
      _ = |f x - f a| / 2 + |f x - f b| / 2 := by rw [abs_div, abs_div, abs_two]
      _ ≤ (L * (x - a)) / 2 + (L * (b - x)) / 2 := by linarith
      _ = (L / 2) * (b - a) := by ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- **Automatic Lipschitz bound from bounded derivative off a finite breakpoint set**: if `a ≤ b`,
`f` is continuous on `Icc a b`, and on `Ioo a b \ (F : Set ℝ)` `f` has derivative `f'` satisfying
`|f' t| ≤ L`, then `f` is `L`-Lipschitz on `Icc a b`. -/
theorem lipschitzOn_of_continuousOn_hasDerivAt_off_finset
    {f f' : ℝ → ℝ} {a b L : ℝ} {F : Finset ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b \ (F : Set ℝ), |f' t| ≤ L) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y| := by
  rcases hab.eq_or_lt with rfl | _
  · intro x hx y hy
    rw [Icc_self, mem_singleton_iff] at hx hy
    simp [hx, hy]
  have hmono : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → |f d - f c| ≤ L * (d - c) := by
    intro c d hcd hsub
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F) (s := Icc a b)
      (Q := fun u v ↦ |f v - f u| ≤ L * (v - u)) ?_ ?_ hcd hsub
    · intro u v huv huv_sub hdisj
      rcases huv.eq_or_lt with rfl | huv_lt
      · simp
      · have hIoo : Ioo u v ⊆ Ioo a b \ (F : Set ℝ) := fun t ht ↦
          ⟨⟨(huv_sub (left_mem_Icc.mpr huv)).1.trans_lt ht.1,
            ht.2.trans_le (huv_sub (right_mem_Icc.mpr huv)).2⟩,
            Set.disjoint_right.mp hdisj ht⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv_lt
          (hcont.mono huv_sub) (fun t ht ↦ hderiv t (hIoo ht))
        have hdiff : f v - f u = f' ξ * (v - u) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv_lt.ne')]
        rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact mul_le_mul_of_nonneg_right (hbound ξ (hIoo hξ)) (sub_nonneg.mpr huv)
    · intro u m v _ _ _ hum hmv
      calc
        |f v - f u| = |(f v - f m) + (f m - f u)| := by ring_nf
        _ ≤ |f v - f m| + |f m - f u| := abs_add_le _ _
        _ ≤ L * (v - m) + L * (m - u) := add_le_add hmv hum
        _ = L * (v - u) := by ring
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmono x y hxy (Icc_subset_Icc hx.1 hy.2)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmono y x hyx (Icc_subset_Icc hy.1 hx.2)

end Lipschitz

/-! ### 2. Interior-`C²` Peano Kernel Identity and Single-Panel Bound -/

section InteriorPeano

private lemma integral_peano_kernel_of_le (a b : ℝ) :
    ∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6 := by
  have heq : ∫ x in a..b, (b - x) * (x - a) =
      ∫ x in a..b, (-x ^ 2 + (a + b) * x - a * b) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have h1 : IntervalIntegrable (fun x : ℝ ↦ -x ^ 2) volume a b :=
    (continuous_pow 2).neg.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (a + b) * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [heq, intervalIntegral.integral_sub (h1.add h2) intervalIntegrable_const,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Interior-$C^2$ Peano kernel error identity** for `intervalIntegral.trapezoidalRule`: if
`a ≤ b`, `f` and `f'` are continuous on `Icc a b`, `f` has derivative `f'` on `Ioo a b`, `f'` has
derivative `f''` on `Ioo a b`, and `f''` is interval-integrable on `a..b`, then
`(∫ x in a..b, f x) - trapezoidalRule f a b = (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x`.
Endpoint derivatives at `a` and `b` are not required. -/
theorem integral_sub_trapezoidalRule_eq_peano_of_Ioo {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - trapezoidalRule f a b =
      (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x := by
  let K : ℝ → ℝ := fun x ↦ (1 / 2) * ((x - a) * (x - b))
  let K' : ℝ → ℝ := fun x ↦ x - (a + b) / 2
  let G : ℝ → ℝ := fun x ↦ K x * f' x - K' x * f x
  have hK_cont : Continuous K := by fun_prop
  have hK'_cont : Continuous K' := by fun_prop
  have hG_cont : ContinuousOn G (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hK_cont.continuousOn.mul hf'_cont).sub (hK'_cont.continuousOn.mul hf_cont)
  have hG_deriv : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt G (K x * f'' x - f x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    have hK : HasDerivAt K (K' x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 : HasDerivAt (fun t : ℝ ↦ t - b) 1 x := (hasDerivAt_id x).sub_const b
      convert ((h1.mul h2).const_mul (1 / 2 : ℝ)) using 1
      dsimp only [K']
      ring
    have hK' : HasDerivAt K' 1 x := (hasDerivAt_id x).sub_const ((a + b) / 2)
    have hG_at : HasDerivAt G (K x * f'' x - f x) x := by
      convert (hK.mul (hf' x hx)).sub (hK'.mul (hf x hx)) using 1
      ring
    exact hG_at.hasDerivWithinAt
  have hKf'' : IntervalIntegrable (fun x ↦ K x * f'' x) volume a b := by
    simpa only [mul_comm] using hf''.continuousOn_mul hK_cont.continuousOn
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    hG_cont hG_deriv (hKf''.sub hf_int)
  rw [intervalIntegral.integral_sub hKf'' hf_int] at hftc
  have hGb : G b = -((b - a) / 2 * f b) := by
    dsimp only [G, K, K']
    ring
  have hGa : G a = (b - a) / 2 * f a := by
    dsimp only [G, K, K']
    ring
  have hpull : (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x =
      ∫ x in a..b, K x * f'' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [K]
    ring
  rw [hpull]
  rw [hGb, hGa] at hftc
  rw [trapezoidalRule_def]
  linarith

/-- **Sharp single-panel interior-$C^2$ error bound** for `intervalIntegral.trapezoidalRule`:
if `a ≤ b`, `f` and `f'` are continuous on `Icc a b`, `f` has derivative `f'` on `Ioo a b`, `f'`
has derivative `f''` on `Ioo a b`, `f''` is interval-integrable on `a..b`, and `|f'' x| ≤ M` on
`Ioo a b`, then `|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_Ioo {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Ioo a b, |f'' x| ≤ M) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12 := by
  rw [integral_sub_trapezoidalRule_eq_peano_of_Ioo hab hf_cont hf'_cont hf hf' hf'', abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbound : |∫ x in a..b, (x - a) * (x - b) * f'' x| ≤
      ∫ x in a..b, M * ((b - x) * (x - a)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab ?_ ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ (x - a) * (x - b)) [[a, b]] :=
        (by fun_prop : Continuous fun x : ℝ ↦ (x - a) * (x - b)).continuousOn
      exact (hf''.continuousOn_mul hcont).abs
    · exact (by fun_prop : Continuous fun x : ℝ ↦ M * ((b - x) * (x - a))).intervalIntegrable a b
    · intro x hx
      have hx1 : 0 ≤ x - a := sub_nonneg.mpr hx.1.le
      have hx2 : 0 ≤ b - x := sub_nonneg.mpr hx.2.le
      have hker : |(x - a) * (x - b)| = (b - x) * (x - a) := by
        rw [show (x - a) * (x - b) = -((b - x) * (x - a)) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hx2 hx1)]
      rw [abs_mul, hker, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (mul_nonneg hx2 hx1)
  calc
    (1 / 2) * |∫ x in a..b, (x - a) * (x - b) * f'' x|
        ≤ (1 / 2) * ∫ x in a..b, M * ((b - x) * (x - a)) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (1 / 2) * (M * ∫ x in a..b, (b - x) * (x - a)) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (1 / 2) * (M * ((b - a) ^ 3 / 6)) := by
          rw [integral_peano_kernel_of_le]
    _ = M * (b - a) ^ 3 / 12 := by ring

end InteriorPeano

/-! ### 3. Piecewise-`C²` Composite Error Bound and Nodal Perturbation Stability -/

section CompositePiecewise

/-- **Piecewise-$C^2$ composite trapezoidal $O(h^2)$ error theorem**: suppose `a ≤ b`, `0 < n`,
`0 ≤ L`, `0 ≤ M`, `f` is continuous and `L`-Lipschitz on `Icc a b`, and on every closed subinterval
`[c, d] ⊆ Icc a b` (`c ≤ d`) whose open interior `Ioo c d` is disjoint from a finite breakpoint set
`F`, `f` admits local `C^2` derivatives `f', f''` with `ContinuousOn f' (Icc c d)`,
`HasDerivAt f (f' x) x` and `HasDerivAt f' (f'' x) x` on `Ioo c d`,
`IntervalIntegrable f'' volume c d`, and `|f'' x| ≤ M` on `Ioo c d`. Splitting the `n`
uniform panels into regular panels (avoiding `F`)
and at most `F.card` irregular panels (straddling a breakpoint in `F`) gives
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
  M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) + (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    {f : ℝ → ℝ} {a b L M : ℝ} {n : ℕ} {F : Finset ℝ}
    (hab : a ≤ b) (hn : 0 < n) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → Disjoint (F : Set ℝ) (Ioo c d) →
      ∃ f' f'' : ℝ → ℝ, ContinuousOn f' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f' (f'' x) x) ∧
        IntervalIntegrable f'' volume c d ∧
        (∀ x ∈ Ioo c d, |f'' x| ≤ M)) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
        (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hsub_Icc : ∀ k < n,
      Icc (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) ⊆ Icc a b := by
    intro k hk
    exact Icc_subset_Icc (trapezoidalNode_mem_Icc hab hn0 hk.le).1
      (trapezoidalNode_mem_Icc hab hn0 hk).2
  -- Step 1: decompose the global quadrature error across the `n` uniform panels.
  have hsplit : ∫ x in a..b, f x =
      ∑ k ∈ Finset.range n,
        ∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := trapezoidalNode a b n) (n := n) (f := f) fun k hk ↦
        (hcont.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (μ := volume)
          (trapezoidalNode_mono hab n (Nat.le_succ k))
    rw [trapezoidalNode_zero, trapezoidalNode_self a b hn0] at h
    exact h.symm
  let err : ℕ → ℝ := fun k ↦
    (∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x) -
      trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))
  let reg : Finset ℕ := (Finset.range n).filter
    (fun k ↦ Disjoint (F : Set ℝ) (Ioo (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))))
  let irreg : Finset ℕ := (Finset.range n).filter (fun k ↦
    ¬ Disjoint (F : Set ℝ) (Ioo (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))))
  have hsum_split : ∑ k ∈ Finset.range n, |err k| =
      (∑ k ∈ reg, |err k|) + ∑ k ∈ irreg, |err k| :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun k ↦ Disjoint (F : Set ℝ)
        (Ioo (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))))
      (fun k ↦ |err k|)).symm
  -- Step 2: apply interior-`C²` Peano bound on regular panels and Lipschitz on irregular ones.
  have hreg_bound : ∀ k ∈ reg, |err k| ≤ M * trapezoidalStep a b n ^ 3 / 12 := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hdisj := (Finset.mem_filter.mp hk).2
    have hle : trapezoidalNode a b n k ≤ trapezoidalNode a b n (k + 1) :=
      trapezoidalNode_mono hab n (Nat.le_succ k)
    have hsub := hsub_Icc k hk_lt
    obtain ⟨f', f'', hf'_cont, hf_deriv, hf'_deriv, hf''_int, hf''_bound⟩ :=
      hC2 _ _ hle hsub hdisj
    simpa only [err, trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le_of_Ioo hle (hcont.mono hsub)
        hf'_cont hf_deriv hf'_deriv hf''_int hf''_bound
  have hirreg_bound : ∀ k ∈ irreg, |err k| ≤ (L / 2) * trapezoidalStep a b n ^ 2 := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hle : trapezoidalNode a b n k ≤ trapezoidalNode a b n (k + 1) :=
      trapezoidalNode_mono hab n (Nat.le_succ k)
    have hsub := hsub_Icc k hk_lt
    simpa only [err, trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le_of_lipschitz hle hL
        (fun x hx y hy ↦ hlip x (hsub hx) y (hsub hy))
  -- Step 3: inject irregular panel indices into the finite breakpoint set `F`.
  have hirreg_card : irreg.card ≤ F.card := by
    have hex : ∀ k ∈ irreg, ∃ p ∈ F,
        p ∈ Ioo (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) := by
      intro k hk
      have hnd := (Finset.mem_filter.mp hk).2
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨p, hpF, hpIoo⟩ := hnd
      exact ⟨p, Finset.mem_coe.mp hpF, hpIoo⟩
    let φ : ℕ → ℝ := fun k ↦
      if h : ∃ p ∈ F, p ∈ Ioo (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) then
        h.choose
      else 0
    refine Finset.card_le_card_of_injOn φ (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    · have h := hex k hk
      simp only [φ, h, ↓reduceDIte]
      exact h.choose_spec.1
    · have h1 := hex k₁ hk₁
      have h2 := hex k₂ hk₂
      have hp1 : φ k₁ ∈ Ioo (trapezoidalNode a b n k₁) (trapezoidalNode a b n (k₁ + 1)) := by
        simp only [φ, h1, ↓reduceDIte]
        exact h1.choose_spec.2
      have hp2 : φ k₂ ∈ Ioo (trapezoidalNode a b n k₂) (trapezoidalNode a b n (k₂ + 1)) := by
        simp only [φ, h2, ↓reduceDIte]
        exact h2.choose_spec.2
      rw [← hEq] at hp2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hmid : trapezoidalNode a b n (k₁ + 1) ≤ trapezoidalNode a b n k₂ :=
          trapezoidalNode_mono hab n hlt
        exact absurd (hp1.2.trans_le hmid |>.trans hp2.1) (lt_irrefl _)
      · rfl
      · have hmid : trapezoidalNode a b n (k₂ + 1) ≤ trapezoidalNode a b n k₁ :=
          trapezoidalNode_mono hab n hgt
        exact absurd (hp2.2.trans_le hmid |>.trans hp1.1) (lt_irrefl _)
  -- Step 4: sum both panel contributions and combine via the triangle inequality.
  have hstep_nn : 0 ≤ trapezoidalStep a b n := trapezoidalStep_nonneg hab n
  have hreg_sum : ∑ k ∈ reg, |err k| ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
    have hcard : (reg.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range n)
    calc
      ∑ k ∈ reg, |err k|
          ≤ ∑ _k ∈ reg, (M * trapezoidalStep a b n ^ 3 / 12) := Finset.sum_le_sum hreg_bound
      _ = (reg.card : ℝ) * (M * trapezoidalStep a b n ^ 3 / 12) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (M * trapezoidalStep a b n ^ 3 / 12) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
            rw [trapezoidalStep_def]
            field_simp
  have hirreg_sum : ∑ k ∈ irreg, |err k| ≤
      (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
    have hcard : (irreg.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hirreg_card
    calc
      ∑ k ∈ irreg, |err k|
          ≤ ∑ _k ∈ irreg, ((L / 2) * trapezoidalStep a b n ^ 2) := Finset.sum_le_sum hirreg_bound
      _ = (irreg.card : ℝ) * ((L / 2) * trapezoidalStep a b n ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F.card : ℝ) * ((L / 2) * trapezoidalStep a b n ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
            rw [trapezoidalStep_def]
            field_simp
  rw [hsplit, compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range n, err k|
        ≤ ∑ k ∈ Finset.range n, |err k| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ k ∈ reg, |err k|) + ∑ k ∈ irreg, |err k| := hsum_split
    _ ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
          (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := add_le_add hreg_sum hirreg_sum

/-- **Asymptotic convergence for piecewise-$C^2$ integrands**: under the hypotheses of
`abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2`,
`compositeTrapezoidal f a b n → ∫ x in a..b, f x` as `n → ∞`. -/
theorem tendsto_compositeTrapezoidal_of_piecewise_C2
    {f : ℝ → ℝ} {a b L M : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → Disjoint (F : Set ℝ) (Ioo c d) →
      ∃ f' f'' : ℝ → ℝ, ContinuousOn f' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f' (f'' x) x) ∧
        IntervalIntegrable f'' volume c d ∧
        (∀ x ∈ Ioo c d, |f'' x| ≤ M)) :
    Tendsto (fun n ↦ compositeTrapezoidal f a b n) atTop (nhds (∫ x in a..b, f x)) := by
  let C : ℝ := M * (b - a) ^ 3 / 12 + (F.card : ℝ) * (L / 2) * (b - a) ^ 2
  have hC_nn : 0 ≤ C := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    exact add_nonneg (div_nonneg (mul_nonneg hM (pow_nonneg hba 3)) (by norm_num))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL zero_le_two)) (pow_nonneg hba 2))
  have hzero : Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, div_eq_mul_inv] using hinv.const_mul C
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hle := abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    hab hn_pos hL hM hcont hlip hC2
  have hbound_eq : M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
      (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 = C / (n : ℝ) ^ 2 := by
    dsimp only [C]
    ring
  have hN_n := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nn (sq_nonneg _))] at hN_n
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbound_eq ▸ hle) hN_n

/-- **Nodal perturbation stability** for `intervalIntegral.compositeTrapezoidal`: if `a ≤ b`,
`0 < n`, and `|f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)| ≤ ε` at every grid
node `0 ≤ k ≤ n`, then
`|compositeTrapezoidal f a b n - compositeTrapezoidal g a b n| ≤ (b - a) * ε`. -/
theorem abs_compositeTrapezoidal_sub_le_of_nodal_bound
    {f g : ℝ → ℝ} {a b ε : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hfg : ∀ k ≤ n, |f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)| ≤ ε) :
    |compositeTrapezoidal f a b n - compositeTrapezoidal g a b n| ≤ (b - a) * ε := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hstep_nn : 0 ≤ trapezoidalStep a b n := trapezoidalStep_nonneg hab n
  rw [← compositeTrapezoidal_sub, compositeTrapezoidal_def]
  have hpanel : ∀ k ∈ Finset.range n,
      |trapezoidalRule (fun x ↦ f x - g x)
        (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| ≤
        trapezoidalStep a b n * ε := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [trapezoidalRule_def, trapezoidalNode_succ_sub, abs_mul,
      abs_of_nonneg (div_nonneg hstep_nn zero_le_two)]
    have htri : |(f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)) +
        (f (trapezoidalNode a b n (k + 1)) - g (trapezoidalNode a b n (k + 1)))| ≤ ε + ε :=
      (abs_add_le _ _).trans (add_le_add (hfg k hk_lt.le) (hfg (k + 1) hk_lt))
    calc
      (trapezoidalStep a b n / 2) *
          |(f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)) +
            (f (trapezoidalNode a b n (k + 1)) - g (trapezoidalNode a b n (k + 1)))|
          ≤ (trapezoidalStep a b n / 2) * (ε + ε) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg hstep_nn zero_le_two)
      _ = trapezoidalStep a b n * ε := by ring
  calc
    |∑ k ∈ Finset.range n,
        trapezoidalRule (fun x ↦ f x - g x)
          (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))|
        ≤ ∑ k ∈ Finset.range n,
            |trapezoidalRule (fun x ↦ f x - g x)
              (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (trapezoidalStep a b n * ε) := Finset.sum_le_sum hpanel
    _ = (n : ℝ) * (trapezoidalStep a b n * ε) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (b - a) * ε := by
          rw [trapezoidalStep_def]
          field_simp

end CompositePiecewise

/-! ### 4. Non-Vacuity, Sharpness, and Counterexample Witnesses -/

section Witnesses

private lemma le_or_ge_of_notMem_Ioo {c d p : ℝ} (hp : p ∉ Ioo c d) : d ≤ p ∨ p ≤ c := by
  by_contra hcon
  push Not at hcon
  exact hp ⟨hcon.2, hcon.1⟩

private lemma compositeTrapezoidal_unit_eq (g : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal g 0 1 n =
      (1 / (n : ℝ)) *
        ((g 0 + g 1) / 2 + ∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ))) := by
  rw [compositeTrapezoidal_eq_step_mul_sum_Ico g 0 1 hn, trapezoidalStep_def, sub_zero]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [trapezoidalNode_def, trapezoidalStep_def, sub_zero, zero_add, mul_one_div]

private lemma sum_range_nat_cast (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Positive piecewise-$C^2$ witness on `[0, 1]`**: the continuous piecewise quadratic/affine
function `f(t) = if t ≤ 1 / 2 then t ^ 2 else t - 1 / 4` (with `f'(t) = 2 * t` on `[0, 1 / 2]` and
`f'(t) = 1` on `[1 / 2, 1]`, and a second-derivative jump of `2` at `t = 1 / 2`) satisfies
`abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2` with `F = {1 / 2}`, `L = 1`, `M = 2`,
yielding the $O(n^{-2})$ composite trapezoidal error bound `2 / (3 * (n : ℝ) ^ 2)` for every
`0 < n`. -/
theorem abs_integral_sub_compositeTrapezoidal_pwQuad_le {n : ℕ} (hn : 0 < n) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t ^ 2 else t - 1 / 4
    |(∫ t in (0 : ℝ)..1, f t) - compositeTrapezoidal f 0 1 n| ≤ 2 / (3 * (n : ℝ) ^ 2) := by
  intro f
  have hcont : ContinuousOn f (Icc 0 1) :=
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
      dsimp only [id] at ht
      rw [ht]
      norm_num).continuousOn
  let f' : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 2 * t else 1
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1 \ (({1 / 2} : Finset ℝ) : Set ℝ),
      HasDerivAt f (f' t) t := by
    intro t ht
    have hne : t ≠ 1 / 2 := by simpa using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf'_eq : f' t = 2 * t := ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      rw [hf'_eq]
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        ring
      refine hsq.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
    · have hf'_eq : f' t = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
      rw [hf'_eq]
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 4) 1 t :=
        (hasDerivAt_id t).sub_const (1 / 4 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1 \ (({1 / 2} : Finset ℝ) : Set ℝ), |f' t| ≤ 1 := by
    intro t ht
    dsimp only [f']
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith [ht.1.1])]
      linarith
    · norm_num
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ 1 * |x - y| :=
    lipschitzOn_of_continuousOn_hasDerivAt_off_finset zero_le_one hcont hderiv hbound
  have hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (0 : ℝ) 1 →
      Disjoint (({1 / 2} : Finset ℝ) : Set ℝ) (Ioo c d) →
      ∃ g' g'' : ℝ → ℝ, ContinuousOn g' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (g' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt g' (g'' x) x) ∧
        IntervalIntegrable g'' volume c d ∧
        (∀ x ∈ Ioo c d, |g'' x| ≤ 2) := by
    intro c d _ _ hdisj
    have hnot : (1 / 2 : ℝ) ∉ Ioo c d := Set.disjoint_left.mp hdisj (by simp)
    rcases le_or_ge_of_notMem_Ioo hnot with hd | hc
    · refine ⟨fun x ↦ 2 * x, fun _ ↦ 2, (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).continuousOn,
        fun x hx ↦ ?_, fun x _ ↦ ?_, intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      · have hx_lt : x < 1 / 2 := hx.2.trans_le hd
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
          convert hasDerivAt_pow 2 x using 1
          ring
        refine hsq.congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hx_lt] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
      · simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    · refine ⟨fun _ ↦ 1, fun _ ↦ 0, continuousOn_const, fun x hx ↦ ?_,
        fun x _ ↦ hasDerivAt_const x 1, intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      have hx_gt : 1 / 2 < x := hc.trans_lt hx.1
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 4) 1 x :=
        (hasDerivAt_id x).sub_const (1 / 4 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx_gt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)
  have hpw := abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    (F := ({1 / 2} : Finset ℝ)) zero_le_one hn zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hcont hlip hC2
  refine hpw.trans_eq ?_
  simp only [Finset.card_singleton, Nat.cast_one]
  ring

/-- **Positive kinked sharpness witness on `[0, 1]`**: the piecewise-affine function
`t ↦ |t - 1 / 2|` (which has `L = 1` and `M = 0` off `F = {1 / 2}`) satisfies the $O(n^{-2})$
bound `|(∫ t in 0..1, |t - 1 / 2|) - compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n| ≤
  1 / (2 * (n : ℝ) ^ 2)` for every `0 < n`. -/
theorem abs_integral_sub_compositeTrapezoidal_abs_sub_half_le {n : ℕ} (hn : 0 < n) :
    |(∫ t in (0 : ℝ)..1, |t - 1 / 2|) -
        compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n| ≤
      1 / (2 * (n : ℝ) ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ |t - 1 / 2|
  have hcont : ContinuousOn f (Icc 0 1) := (continuous_id.sub continuous_const).abs.continuousOn
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ 1 * |x - y| := by
    intro x _ y _
    simpa only [f, one_mul, show (x - 1 / 2) - (y - 1 / 2) = x - y by ring] using
      abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)
  have hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (0 : ℝ) 1 →
      Disjoint (({1 / 2} : Finset ℝ) : Set ℝ) (Ioo c d) →
      ∃ g' g'' : ℝ → ℝ, ContinuousOn g' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (g' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt g' (g'' x) x) ∧
        IntervalIntegrable g'' volume c d ∧
        (∀ x ∈ Ioo c d, |g'' x| ≤ 0) := by
    intro c d _ _ hdisj
    have hnot : (1 / 2 : ℝ) ∉ Ioo c d := Set.disjoint_left.mp hdisj (by simp)
    rcases le_or_ge_of_notMem_Ioo hnot with hd | hc
    · refine ⟨fun _ ↦ -1, fun _ ↦ 0, continuousOn_const, fun x hx ↦ ?_,
        fun x _ ↦ hasDerivAt_const x (-1), intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      have hx_lt : x < 1 / 2 := hx.2.trans_le hd
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - s) (-1) x := by
        convert (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id' x) using 1
        ring
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hx_lt] with s hs
      dsimp only [f]
      rw [abs_of_neg (sub_neg.mpr hs), neg_sub]
    · refine ⟨fun _ ↦ 1, fun _ ↦ 0, continuousOn_const, fun x hx ↦ ?_,
        fun x _ ↦ hasDerivAt_const x 1, intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      have hx_gt : 1 / 2 < x := hc.trans_lt hx.1
      have hlin : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ)) 1 x :=
        (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx_gt] with s hs
      dsimp only [f]
      rw [abs_of_pos (sub_pos.mpr hs)]
  have hpw := abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    (F := ({1 / 2} : Finset ℝ)) zero_le_one hn zero_le_one le_rfl hcont hlip hC2
  refine hpw.trans_eq ?_
  simp only [Finset.card_singleton, Nat.cast_one]
  ring

/-- **Exact $\Theta(n^{-2})$ kink saturation on odd grids**: on `[0, 1]` with `n = 2 * m + 1`, the
kinked function `t ↦ |t - 1 / 2|` (which has `M = 0` off `F = {1 / 2}`) has exact composite
trapezoidal error `-(1 / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2))`, matching the $O(n^{-2})$ rate up to
a constant factor of `2`. -/
theorem integral_sub_compositeTrapezoidal_abs_sub_half_odd (m : ℕ) :
    (∫ t in (0 : ℝ)..1, |t - 1 / 2|) -
        compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 (2 * m + 1) =
      -(1 / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hint : ∫ t in (0 : ℝ)..1, |t - 1 / 2| = 1 / 4 := by
    have hcont : Continuous (fun t : ℝ ↦ |t - 1 / 2|) :=
      (continuous_id.sub continuous_const).abs
    have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume (0 : ℝ) (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _
    have hid2 : IntervalIntegrable (fun t : ℝ ↦ t) volume (1 / 2 : ℝ) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _
    have hL : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = 1 / 8 := by
      have hc : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      rw [hc, intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      norm_num
    have hR : ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = 1 / 8 := by
      have hc : ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1)
      rw [hc, intervalIntegral.integral_sub hid2 intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hL, hR]
    norm_num
  let n : ℕ := 2 * m + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero (2 * m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    dsimp only [n]
    positivity
  have hcomp_eq : compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n =
      (1 / (n : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 n, |(k : ℝ) / (n : ℝ) - 1 / 2|) := by
    rw [compositeTrapezoidal_unit_eq _ hn]
    have h01 : (|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 = 1 / 2 := by norm_num
    rw [h01]
  have hsum_split : ∑ k ∈ Finset.Ico 1 n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
      (∑ k ∈ Finset.Ico 1 (m + 1), |(k : ℝ) / (n : ℝ) - 1 / 2|) +
        ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| :=
    (Finset.sum_Ico_consecutive (fun k ↦ |(k : ℝ) / (n : ℝ) - 1 / 2|)
      (Nat.succ_le_succ (Nat.zero_le m)) (by dsimp only [n]; omega)).symm
  have hleft_sum : ∑ k ∈ Finset.Ico 1 (m + 1), |(k : ℝ) / (n : ℝ) - 1 / 2| =
      ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    have hlt : (k : ℝ) / (n : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hn_pos two_pos, mul_comm (k : ℝ) 2, one_mul]
      exact_mod_cast (by omega : 2 * k < 2 * m + 1)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hright_sum : ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
      ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) := by
    have hcongr : ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
        ∑ k ∈ Finset.Ico (m + 1) n, ((k : ℝ) / (n : ℝ) - 1 / 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hge : 1 / 2 < (k : ℝ) / (n : ℝ) := by
        rw [div_lt_div_iff₀ two_pos hn_pos, one_mul, mul_comm (k : ℝ) 2]
        exact_mod_cast (by omega : 2 * m + 1 < 2 * k)
      exact abs_of_nonneg (sub_nonneg.mpr hge.le)
    rw [hcongr]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_Ico.mpr
        ⟨by dsimp only [n] at hk2 ⊢; omega, by dsimp only [n] at hk1 ⊢; omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rcases Finset.mem_Ico.mp hk₁ with ⟨_, h1⟩
      rcases Finset.mem_Ico.mp hk₂ with ⟨_, h2⟩
      omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      exact ⟨n - j, Finset.mem_Ico.mpr ⟨by dsimp only [n] at hj2 ⊢; omega,
        by dsimp only [n] at hj1 ⊢; omega⟩, by dsimp only [n] at hj2 ⊢; omega⟩
    · intro k hk
      have hk_le : k ≤ n := (Finset.mem_Ico.mp hk).2.le
      rw [Nat.cast_sub hk_le, sub_div, div_self hn_pos.ne']
      ring
  have hIco_eval : ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) =
      (m : ℝ) / 2 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) := by
    have hsplit_range : ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
        (0 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)]
      simp
    have hsum_k : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      linarith [sum_range_nat_cast m]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_right,
      nsmul_eq_mul, ← Finset.sum_div, hsum_k]
    ring
  rw [hint, hcomp_eq, hsum_split, hleft_sum, hright_sum, hIco_eval]
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by
    dsimp only [n]
    push_cast
    ring
  rw [hn_cast]
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp
  ring

/-- Exact unit-interval integral of the Heaviside step function `t ↦ if t < 1 / 2 then 0 else 1`:
`∫ t in 0..1, (if t < 1 / 2 then 0 else 1) = 1 / 2`. -/
theorem integral_step_half_unit :
    ∫ t in (0 : ℝ)..1, (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) = 1 / 2 := by
  let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    simp
  have hg_left : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) (1 / 2) → g t = 0 := by
    filter_upwards [hne] with t ht_ne ht_mem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht_mem
    exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne ht_mem.2 ht_ne) h
  have hg_right : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (1 / 2 : ℝ) 1 → g t = 1 :=
    Filter.Eventually.of_forall fun t ht_mem ↦ by
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht_mem
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_mem.1.le)
  have hint_left : IntervalIntegrable g volume 0 (1 / 2) :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hg_left.mono fun _ ht hmem ↦ (ht hmem).symm))
  have hint_right : IntervalIntegrable g volume (1 / 2) 1 :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hg_right.mono fun _ ht hmem ↦ (ht hmem).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr_ae hg_left,
    intervalIntegral.integral_congr_ae hg_right,
    intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **Negative jump-discontinuity witness on even grids**: for `0 < m` (`n = 2 * m`), the
discontinuous step function `g(t) = if t < 1 / 2 then 0 else 1` evaluates to `1` at the midpoint
node `k = m` (`m / (2 * m) = 1 / 2`), yielding exact composite trapezoidal error
`-(1 / (2 * ((2 * m : ℕ) : ℝ)))` (magnitude `1 / (2 * n)`). -/
theorem integral_sub_compositeTrapezoidal_step_half_even {m : ℕ} (hm : 0 < m) :
    let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
    (∫ t in (0 : ℝ)..1, g t) - compositeTrapezoidal g 0 1 (2 * m) =
      -(1 / (2 * ((2 * m : ℕ) : ℝ))) := by
  intro g
  have hn : 2 * m ≠ 0 := by omega
  have hcomp : compositeTrapezoidal g 0 1 (2 * m) =
      (1 / ((2 * m : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ))) := by
    rw [compositeTrapezoidal_unit_eq g hn]
    have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
    have hg1 : g 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    rw [hg0, hg1, zero_add]
  have hsum_split : ∑ k ∈ Finset.Ico 1 (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / ((2 * m : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) :=
    (Finset.sum_Ico_consecutive (fun k ↦ g ((k : ℝ) / ((2 * m : ℕ) : ℝ)))
      hm (by omega)).symm
  have hsum_left : ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    push_cast
    linarith [show (k : ℝ) < (m : ℝ) by exact_mod_cast hk_lt]
  have hsum_right : ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) = (m : ℝ) := by
    have h1 : ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) =
        ∑ _k ∈ Finset.Ico m (2 * m), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      rw [not_lt, div_le_div_iff₀ two_pos (by positivity)]
      push_cast
      linarith [show (m : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge]
    rw [h1, Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul, mul_one]
  rw [integral_step_half_unit, hcomp, hsum_split, hsum_left, hsum_right, zero_add]
  push_cast
  field_simp
  ring

/-- **Odd-grid symmetry cancellation for `if t < 1 / 2 then 0 else 1`**: on `[0, 1]` with
`n = 2 * m + 1`, no grid node hits the discontinuity at `1 / 2`, and the `m` zeros and `m` ones
among interior nodes cancel symmetrically, giving zero composite trapezoidal error. -/
theorem integral_sub_compositeTrapezoidal_step_half_odd (m : ℕ) :
    let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
    (∫ t in (0 : ℝ)..1, g t) - compositeTrapezoidal g 0 1 (2 * m + 1) = 0 := by
  intro g
  have hn : 2 * m + 1 ≠ 0 := Nat.succ_ne_zero (2 * m)
  have hcomp : compositeTrapezoidal g 0 1 (2 * m + 1) =
      (1 / ((2 * m + 1 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
    rw [compositeTrapezoidal_unit_eq g hn]
    have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
    have hg1 : g 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    rw [hg0, hg1, zero_add]
  have hsum_split : ∑ k ∈ Finset.Ico 1 (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 1 (m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) :=
    (Finset.sum_Ico_consecutive (fun k ↦ g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))
      (Nat.succ_le_succ (Nat.zero_le m)) (by omega)).symm
  have hsum_left : ∑ k ∈ Finset.Ico 1 (m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    rw [div_lt_div_iff₀ (by positivity) two_pos, mul_comm (k : ℝ) 2, one_mul]
    exact_mod_cast (by omega : 2 * k < 2 * m + 1)
  have hsum_right : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
      (m : ℝ) := by
    have h1 : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
        ∑ _k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      rw [not_lt, div_le_div_iff₀ two_pos (by positivity), one_mul, mul_comm (k : ℝ) 2]
      exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * k)
    rw [h1, Finset.sum_const, Nat.card_Ico, show 2 * m + 1 - (m + 1) = m by omega, nsmul_eq_mul,
      mul_one]
  rw [integral_step_half_unit, hcomp, hsum_split, hsum_left, hsum_right, zero_add]
  push_cast
  have hne : (2 * (m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp
  ring

/-- **Failure of $O(n^{-2})$ convergence for `if t < 1 / 2 then 0 else 1`**: no constant `C` can
bound the composite trapezoidal error by `C / n ^ 2` for all `0 < n`. -/
theorem not_inv_sq_bound_compositeTrapezoidal_step_half :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |(∫ t in (0 : ℝ)..1, (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1)) -
          compositeTrapezoidal (fun t ↦ if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) 0 1 n| ≤
        C / (n : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hm_pos : 0 < max m 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  have h2m_pos : 0 < 2 * max m 1 := Nat.mul_pos two_pos hm_pos
  have herr := integral_sub_compositeTrapezoidal_step_half_even hm_pos
  have hbound := hC (2 * max m 1) h2m_pos
  rw [herr, abs_neg, abs_of_nonneg (by positivity)] at hbound
  have h2m_cast : (0 : ℝ) < ((2 * max m 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h2m_pos
  have hmul : 1 / (2 * ((2 * max m 1 : ℕ) : ℝ)) * ((2 * max m 1 : ℕ) : ℝ) ^ 2 ≤ C :=
    (le_div_iff₀ (sq_pos_of_pos h2m_cast)).mp hbound
  have hsimp : 1 / (2 * ((2 * max m 1 : ℕ) : ℝ)) * ((2 * max m 1 : ℕ) : ℝ) ^ 2 =
      ((max m 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsimp] at hmul
  have hm_le : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
  linarith

/-- **Negative jump-discontinuity witness on all grids (including odd grids)**: the step function
`h(t) = if t ≤ 0 then 0 else 1` on `[0, 1]` has integral `1` and composite trapezoidal error
`1 / (2 * (n : ℝ))` for every `0 < n` (both odd and even), violating $O(n^{-2})$. -/
theorem integral_sub_compositeTrapezoidal_step_zero_unit {n : ℕ} (hn : 0 < n) :
    let h : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1
    (∫ t in (0 : ℝ)..1, h t) - compositeTrapezoidal h 0 1 n = 1 / (2 * (n : ℝ)) := by
  intro h
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hh_ae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) 1 → h t = 1 := by
    filter_upwards [hne] with t _ ht_mem
    rw [uIoc_of_le zero_le_one] at ht_mem
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht_mem.1)
  have hint : ∫ t in (0 : ℝ)..1, h t = 1 := by
    rw [intervalIntegral.integral_congr_ae hh_ae, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hcomp : compositeTrapezoidal h 0 1 n =
      (1 / (n : ℝ)) * ((1 / 2 : ℝ) + ∑ _k ∈ Finset.Ico 1 n, (1 : ℝ)) := by
    rw [compositeTrapezoidal_unit_eq h hn.ne']
    have hh0 : h 0 = 0 := ite_eq_left_iff.mpr fun hle ↦ absurd le_rfl hle
    have hh1 : h 1 = 1 := ite_eq_right_iff.mpr fun hle ↦ absurd hle (by norm_num)
    rw [hh0, hh1, zero_add]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Ico.mp hk).1
    have hdiv_pos : 0 < (k : ℝ) / (n : ℝ) := by positivity
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hdiv_pos)
  rw [hint, hcomp, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]
  field_simp
  ring

end Witnesses

end Quadrature
