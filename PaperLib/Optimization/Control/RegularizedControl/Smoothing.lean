module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $L^2$-Norm Regularization of Sign, Bang-Bang, and Positive-Part Switches

This module formalizes (without `sorry`, under standard Lean axioms) the scalar $L^2$-norm
smoothing family used in smooth continuation methods for bang-bang and
complementarity-constrained optimal control:

1. **Smoothed signum (`PaperLib.Optimization.l2Sign`)**:
   $\sigma_\rho(s) = s / \sqrt{s^2 + \rho^2}$, its oddness in $s$, evenness in $\rho$, exact
   signum evaluation at $\rho = 0$, strict interior bounds $(-1, 1)$ for $\rho \neq 0$, global
   bounds $[-1, 1]$, infinite differentiability, exact first derivative
   $\rho^2 / (s^2 + \rho^2)^{3/2}$, strict monotonicity for $\rho \neq 0$, parameter-contraction
   monotonicity in $|\rho|$, and punctured/one-sided limits as $\rho \to 0$.
2. **Smoothed bang-bang control (`PaperLib.Optimization.l2BangBang`)**: affine rescaling
   $u_\rho(s) = ((u_{\max} + u_{\min}) + (u_{\max} - u_{\min}) \sigma_\rho(s)) / 2$, switch-point
   midpoint evaluation, strict interior containment in $(u_{\min}, u_{\max})$ for $u_{\min} <
   u_{\max}$ and $\rho \neq 0$, closed box containment in $[u_{\min}, u_{\max}]$, $C^\infty$
   regularity, strict monotonicity, and convergence to $u_{\max}$ ($s > 0$) and $u_{\min}$
   ($s < 0$) as $\rho \to 0$.
3. **Smoothed positive part (`PaperLib.Optimization.l2PosPart`)**:
   $\psi_\rho(s) = (s / 2)(1 + \sigma_\rho(s))$, exact recovery of $\max(0, s)$ at $\rho = 0$,
   global domination $\psi_\rho(s) \le \max(0, s)$, uniform approximation bound
   $|\psi_\rho(s) - \max(0, s)| \le |\rho| / 2$ (strict for $\rho \neq 0$), convergence
   $\psi_\rho(s) \to \max(0, s)$ as $\rho \to 0$, and $C^\infty$ regularity for $\rho \neq 0$.

## Main definitions

- `PaperLib.Optimization.l2Sign`: $L^2$-norm smoothed signum
  $\sigma_\rho(s) = s / \sqrt{s^2 + \rho^2}$.
- `PaperLib.Optimization.l2BangBang`: affine smoothed bang-bang control switch $u_\rho(s)$.
- `PaperLib.Optimization.l2PosPart`: $L^2$-norm smoothed positive part
  $\psi_\rho(s) = (s / 2)(1 + \sigma_\rho(s))$.

## Main results

- Signum properties: `PaperLib.Optimization.l2Sign_def`, `PaperLib.Optimization.l2Sign_zero`,
  `PaperLib.Optimization.l2Sign_neg`, `PaperLib.Optimization.l2Sign_neg_left`,
  `PaperLib.Optimization.l2Sign_zero_left`, `PaperLib.Optimization.l2Sign_zero_left_of_pos`,
  `PaperLib.Optimization.l2Sign_zero_left_of_neg`, `PaperLib.Optimization.abs_l2Sign_lt_one`,
  `PaperLib.Optimization.abs_l2Sign_le_one`, `PaperLib.Optimization.contDiff_l2Sign`,
  `PaperLib.Optimization.hasDerivAt_l2Sign`, `PaperLib.Optimization.strictMono_l2Sign`,
  `PaperLib.Optimization.tendsto_l2Sign_pos`, `PaperLib.Optimization.tendsto_l2Sign_neg`,
  `PaperLib.Optimization.tendsto_l2Sign_nhdsGT_pos`,
  `PaperLib.Optimization.tendsto_l2Sign_nhdsGT_neg`.
- Bang-bang properties: `PaperLib.Optimization.l2BangBang_def`,
  `PaperLib.Optimization.l2BangBang_zero_switch`, `PaperLib.Optimization.l2BangBang_lt_of_lt`,
  `PaperLib.Optimization.lt_l2BangBang_of_lt`, `PaperLib.Optimization.l2BangBang_mem_Ioo`,
  `PaperLib.Optimization.l2BangBang_mem_Icc`, `PaperLib.Optimization.contDiff_l2BangBang`,
  `PaperLib.Optimization.hasDerivAt_l2BangBang`, `PaperLib.Optimization.strictMono_l2BangBang`,
  `PaperLib.Optimization.tendsto_l2BangBang_pos`, `PaperLib.Optimization.tendsto_l2BangBang_neg`,
  `PaperLib.Optimization.tendsto_l2BangBang_nhdsGT_pos`,
  `PaperLib.Optimization.tendsto_l2BangBang_nhdsGT_neg`.
- Positive-part properties: `PaperLib.Optimization.l2PosPart_def`,
  `PaperLib.Optimization.l2PosPart_zero_left`, `PaperLib.Optimization.l2PosPart_zero_right`,
  `PaperLib.Optimization.l2PosPart_le_max`, `PaperLib.Optimization.abs_l2PosPart_sub_max_le`,
  `PaperLib.Optimization.abs_l2PosPart_sub_max_lt`,
  `PaperLib.Optimization.forall_abs_l2PosPart_sub_max_lt`,
  `PaperLib.Optimization.tendsto_l2PosPart`, `PaperLib.Optimization.contDiff_l2PosPart`,
  `PaperLib.Optimization.hasDerivAt_l2PosPart`.

## References

* Y. Nesterov, *Smooth minimization of non-smooth functions*, Math. Program. (2005),
  doi:10.1007/s10107-004-0552-5.
* Y. Nesterov, *Lectures on Convex Optimization*, Springer Optimization and Its Applications 137,
  Springer (2018), doi:10.1007/978-3-319-91578-4.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer Series in Operations Research and
  Financial Engineering, Springer (2006), doi:10.1007/978-0-387-40065-5.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.Optimization

/-! ### 1. L²-Norm Smoothed Signum -/

section L2Sign

private lemma sq_add_sq_pos_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) : 0 < s ^ 2 + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hρ)

/-- $L^2$-norm smoothed signum $\sigma_\rho(s) = s / \sqrt{s^2 + \rho^2}$. -/
noncomputable def l2Sign (ρ s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + ρ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.l2Sign`. -/
theorem l2Sign_def (ρ s : ℝ) : l2Sign ρ s = s / Real.sqrt (s ^ 2 + ρ ^ 2) := by rfl

/-- Evaluation of `PaperLib.Optimization.l2Sign` at the origin `s = 0`. -/
@[simp, grind =]
theorem l2Sign_zero (ρ : ℝ) : l2Sign ρ 0 = 0 := by simp [l2Sign_def]

/-- Oddness of `PaperLib.Optimization.l2Sign` in the switching argument `s`. -/
@[simp, grind =]
theorem l2Sign_neg (ρ s : ℝ) : l2Sign ρ (-s) = -l2Sign ρ s := by simp [l2Sign_def, neg_div]

/-- Evenness of `PaperLib.Optimization.l2Sign` in the smoothing parameter `ρ`. -/
@[simp, grind =]
theorem l2Sign_neg_left (ρ s : ℝ) : l2Sign (-ρ) s = l2Sign ρ s := by simp [l2Sign_def]

/-- Degenerate evaluation of `PaperLib.Optimization.l2Sign` at `ρ = 0`: recovers
`Real.sign s`. -/
@[simp, grind =]
theorem l2Sign_zero_left (s : ℝ) : l2Sign 0 s = Real.sign s := by
  rw [l2Sign_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [abs_of_neg hs, div_neg, div_self hs.ne, Real.sign_of_neg hs]
  · simp
  · rw [abs_of_pos hs, div_self hs.ne', Real.sign_of_pos hs]

/-- Positive branch of `PaperLib.Optimization.l2Sign 0 s`. -/
theorem l2Sign_zero_left_of_pos {s : ℝ} (hs : 0 < s) : l2Sign 0 s = 1 := by
  rw [l2Sign_zero_left, Real.sign_of_pos hs]

/-- Negative branch of `PaperLib.Optimization.l2Sign 0 s`. -/
theorem l2Sign_zero_left_of_neg {s : ℝ} (hs : s < 0) : l2Sign 0 s = -1 := by
  rw [l2Sign_zero_left, Real.sign_of_neg hs]

/-- Strict interior bound `|l2Sign ρ s| < 1` whenever `ρ ≠ 0`. -/
theorem abs_l2Sign_lt_one {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) : |l2Sign ρ s| < 1 := by
  have hr : 0 < Real.sqrt (s ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hρ s)
  have hs_lt : |s| < Real.sqrt (s ^ 2 + ρ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [sq_pos_of_ne_zero hρ])
  rw [l2Sign_def, abs_div, abs_of_pos hr, div_lt_one hr]; exact hs_lt

/-- Strict lower bound `-1 < l2Sign ρ s` when `ρ ≠ 0`. -/
theorem neg_one_lt_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) : -1 < l2Sign ρ s :=
  (abs_lt.mp (abs_l2Sign_lt_one hρ s)).1

/-- Strict upper bound `l2Sign ρ s < 1` when `ρ ≠ 0`. -/
theorem l2Sign_lt_one {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) : l2Sign ρ s < 1 :=
  (abs_lt.mp (abs_l2Sign_lt_one hρ s)).2

/-- Global bound `|l2Sign ρ s| ≤ 1` for every `ρ, s : ℝ`. -/
theorem abs_l2Sign_le_one (ρ s : ℝ) : |l2Sign ρ s| ≤ 1 := by
  by_cases hρ : ρ = 0
  · subst hρ; rw [l2Sign_zero_left]; obtain h | h | h := Real.sign_apply_eq s <;> simp [h]
  · exact (abs_l2Sign_lt_one hρ s).le

/-- Global lower bound `-1 ≤ l2Sign ρ s`. -/
theorem neg_one_le_l2Sign (ρ s : ℝ) : -1 ≤ l2Sign ρ s :=
  (abs_le.mp (abs_l2Sign_le_one ρ s)).1

/-- Global upper bound `l2Sign ρ s ≤ 1`. -/
theorem l2Sign_le_one (ρ s : ℝ) : l2Sign ρ s ≤ 1 :=
  (abs_le.mp (abs_l2Sign_le_one ρ s)).2

/-- Sign preservation: `0 < l2Sign ρ s` whenever `0 < s`. -/
theorem l2Sign_pos_of_pos (ρ : ℝ) {s : ℝ} (hs : 0 < s) : 0 < l2Sign ρ s :=
  div_pos hs (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs.ne') (sq_nonneg ρ)))

/-- Sign preservation: `l2Sign ρ s < 0` whenever `s < 0`. -/
theorem l2Sign_neg_of_neg (ρ : ℝ) {s : ℝ} (hs : s < 0) : l2Sign ρ s < 0 :=
  div_neg_of_neg_of_pos hs (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs.ne) (sq_nonneg ρ)))

/-- Nonnegativity of `l2Sign ρ s` for `0 ≤ s`. -/
theorem l2Sign_nonneg_of_nonneg (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ l2Sign ρ s :=
  div_nonneg hs (Real.sqrt_nonneg _)

/-- Nonpositivity of `l2Sign ρ s` for `s ≤ 0`. -/
theorem l2Sign_nonpos_of_nonpos (ρ : ℝ) {s : ℝ} (hs : s ≤ 0) : l2Sign ρ s ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg _)

/-- Infinite smoothness of `PaperLib.Optimization.l2Sign ρ` on `ℝ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem contDiff_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) : ContDiff ℝ ∞ (l2Sign ρ) := by
  have hden : ∀ s : ℝ, s ^ 2 + ρ ^ 2 ≠ 0 := fun s ↦ (sq_add_sq_pos_of_ne_zero hρ s).ne'
  have hsqrt : ∀ s : ℝ, Real.sqrt (s ^ 2 + ρ ^ 2) ≠ 0 :=
    fun s ↦ (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hρ s)).ne'
  exact contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt hden) hsqrt

/-- Continuity of `PaperLib.Optimization.l2Sign ρ` on `ℝ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem continuous_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) : Continuous (l2Sign ρ) :=
  (contDiff_l2Sign hρ).continuous

/-- Exact derivative of `PaperLib.Optimization.l2Sign ρ` at `s` for `ρ ≠ 0`:
`ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3`. -/
theorem hasDerivAt_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (l2Sign ρ) (ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3) s := by
  have hden_pos : 0 < s ^ 2 + ρ ^ 2 := sq_add_sq_pos_of_ne_zero hρ s
  have hr_pos : 0 < Real.sqrt (s ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ρ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (ρ ^ 2)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + ρ ^ 2))
      ((2 * s) / (2 * Real.sqrt (s ^ 2 + ρ ^ 2))) s := hsq.sqrt hden_pos.ne'
  have hdiv := (hasDerivAt_id' s).div hsqrt hr_pos.ne'
  refine hdiv.congr_deriv ?_
  have hr_sq : Real.sqrt (s ^ 2 + ρ ^ 2) ^ 2 = s ^ 2 + ρ ^ 2 := Real.sq_sqrt hden_pos.le
  field_simp [hr_pos.ne']
  calc
    Real.sqrt (s ^ 2 + ρ ^ 2) ^ 2 - s ^ 2 = s ^ 2 + ρ ^ 2 - s ^ 2 := by rw [hr_sq]
    _ = ρ ^ 2 := by ring

/-- Pointwise `deriv` formula for `PaperLib.Optimization.l2Sign ρ` when `ρ ≠ 0`. -/
theorem deriv_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    deriv (l2Sign ρ) s = ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3 :=
  (hasDerivAt_l2Sign hρ s).deriv

/-- Strict monotonicity of `PaperLib.Optimization.l2Sign ρ` on `ℝ` whenever `ρ ≠ 0`. -/
theorem strictMono_l2Sign {ρ : ℝ} (hρ : ρ ≠ 0) : StrictMono (l2Sign ρ) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_l2Sign hρ) fun s ↦ ?_
  exact div_pos (sq_pos_of_ne_zero hρ)
    (pow_pos (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hρ s)) 3)

/-- Global monotonicity of `PaperLib.Optimization.l2Sign ρ` for every `ρ : ℝ`
(including `ρ = 0`). -/
theorem monotone_l2Sign (ρ : ℝ) : Monotone (l2Sign ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    intro a b hab
    rw [l2Sign_zero_left, l2Sign_zero_left]
    rcases lt_trichotomy a 0 with ha | rfl | ha <;>
      rcases lt_trichotomy b 0 with hb | rfl | hb <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, *] <;> linarith
  · exact (strictMono_l2Sign hρ).monotone

/-- Decreasing `|ρ|` increases `|l2Sign ρ s|` monotonically toward `1`. -/
theorem abs_l2Sign_le_abs_l2Sign_of_abs_le {ρ₁ ρ₂ : ℝ} (hρ : |ρ₁| ≤ |ρ₂|) (s : ℝ) :
    |l2Sign ρ₂ s| ≤ |l2Sign ρ₁ s| := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hr₁ : 0 < Real.sqrt (s ^ 2 + ρ₁ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg ρ₁))
    have hsq : ρ₁ ^ 2 ≤ ρ₂ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ρ₁) hρ 2
    rw [l2Sign_def, l2Sign_def, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hr₁]
    exact div_le_div_of_nonneg_left (abs_nonneg s) hr₁ (Real.sqrt_le_sqrt (by linarith))

private lemma tendsto_l2Sign_nhds_of_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ l2Sign ρ s) 0 :=
    continuousAt_const.div ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt)
      (by simp [Real.sqrt_sq hs.le, hs.ne'])
  simpa [l2Sign_zero_left_of_pos hs] using hcont.tendsto

private lemma tendsto_l2Sign_nhds_of_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝 0) (𝓝 (-1)) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ l2Sign ρ s) 0 :=
    continuousAt_const.div ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt)
      (by simp [Real.sqrt_sq_eq_abs, abs_of_neg hs, hs.ne])
  simpa [l2Sign_zero_left_of_neg hs] using hcont.tendsto

/-- Limit `l2Sign ρ s → 1` as `ρ → 0` (`ρ ≠ 0`) for `0 < s`. -/
theorem tendsto_l2Sign_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝[≠] 0) (𝓝 1) :=
  (tendsto_l2Sign_nhds_of_pos hs).mono_left nhdsWithin_le_nhds

/-- Limit `l2Sign ρ s → -1` as `ρ → 0` (`ρ ≠ 0`) for `s < 0`. -/
theorem tendsto_l2Sign_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝[≠] 0) (𝓝 (-1)) :=
  (tendsto_l2Sign_nhds_of_neg hs).mono_left nhdsWithin_le_nhds

/-- Right-hand limit `l2Sign ρ s → 1` as `ρ → 0⁺` for `0 < s`. -/
theorem tendsto_l2Sign_nhdsGT_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_l2Sign_nhds_of_pos hs).mono_left nhdsWithin_le_nhds

/-- Right-hand limit `l2Sign ρ s → -1` as `ρ → 0⁺` for `s < 0`. -/
theorem tendsto_l2Sign_nhdsGT_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2Sign ρ s) (𝓝[>] 0) (𝓝 (-1)) :=
  (tendsto_l2Sign_nhds_of_neg hs).mono_left nhdsWithin_le_nhds

end L2Sign

/-! ### 2. L²-Norm Smoothed Bang-Bang Switch -/

section L2BangBang

/-- $L^2$-norm smoothed bang-bang control map
$u_\rho(s) = ((u_{\max} + u_{\min}) + (u_{\max} - u_{\min})\,\sigma_\rho(s)) / 2$. -/
noncomputable def l2BangBang (uMin uMax ρ s : ℝ) : ℝ :=
  ((uMax + uMin) + (uMax - uMin) * l2Sign ρ s) / 2

/-- Definitional unfolding of `PaperLib.Optimization.l2BangBang`. -/
theorem l2BangBang_def (uMin uMax ρ s : ℝ) :
    l2BangBang uMin uMax ρ s = ((uMax + uMin) + (uMax - uMin) * l2Sign ρ s) / 2 := by rfl

/-- Evaluation of `PaperLib.Optimization.l2BangBang` at the switching surface `s = 0`: equals the
midpoint `(uMax + uMin) / 2`. -/
@[simp, grind =]
theorem l2BangBang_zero_switch (uMin uMax ρ : ℝ) :
    l2BangBang uMin uMax ρ 0 = (uMax + uMin) / 2 := by simp [l2BangBang_def]

/-- Evenness of `PaperLib.Optimization.l2BangBang` in the smoothing parameter `ρ`. -/
@[simp, grind =]
theorem l2BangBang_neg_left (uMin uMax ρ s : ℝ) :
    l2BangBang uMin uMax (-ρ) s = l2BangBang uMin uMax ρ s := by simp [l2BangBang_def]

/-- Symmetry around the box sum `uMin + uMax` upon negating `s`. -/
theorem l2BangBang_add_l2BangBang_neg (uMin uMax ρ s : ℝ) :
    l2BangBang uMin uMax ρ s + l2BangBang uMin uMax ρ (-s) = uMin + uMax := by
  simp only [l2BangBang_def, l2Sign_neg]; ring

/-- Sharp positive-branch recovery at `ρ = 0`. -/
theorem l2BangBang_zero_left_of_pos (uMin uMax : ℝ) {s : ℝ} (hs : 0 < s) :
    l2BangBang uMin uMax 0 s = uMax := by
  rw [l2BangBang_def, l2Sign_zero_left_of_pos hs]; ring

/-- Sharp negative-branch recovery at `ρ = 0`. -/
theorem l2BangBang_zero_left_of_neg (uMin uMax : ℝ) {s : ℝ} (hs : s < 0) :
    l2BangBang uMin uMax 0 s = uMin := by
  rw [l2BangBang_def, l2Sign_zero_left_of_neg hs]; ring

/-- Strict upper bound `l2BangBang uMin uMax ρ s < uMax` when `uMin < uMax` and `ρ ≠ 0`. -/
theorem l2BangBang_lt_of_lt {uMin uMax ρ : ℝ} (hu : uMin < uMax) (hρ : ρ ≠ 0) (s : ℝ) :
    l2BangBang uMin uMax ρ s < uMax := by
  have hlt : l2Sign ρ s < 1 := l2Sign_lt_one hρ s
  rw [l2BangBang_def]; nlinarith

/-- Strict lower bound `uMin < l2BangBang uMin uMax ρ s` when `uMin < uMax` and `ρ ≠ 0`. -/
theorem lt_l2BangBang_of_lt {uMin uMax ρ : ℝ} (hu : uMin < uMax) (hρ : ρ ≠ 0) (s : ℝ) :
    uMin < l2BangBang uMin uMax ρ s := by
  have hgt : -1 < l2Sign ρ s := neg_one_lt_l2Sign hρ s
  rw [l2BangBang_def]; nlinarith

/-- Strict open-interval containment `l2BangBang uMin uMax ρ s ∈ Set.Ioo uMin uMax` whenever
`uMin < uMax` and `ρ ≠ 0`. -/
theorem l2BangBang_mem_Ioo {uMin uMax ρ : ℝ} (hu : uMin < uMax) (hρ : ρ ≠ 0) (s : ℝ) :
    l2BangBang uMin uMax ρ s ∈ Set.Ioo uMin uMax :=
  ⟨lt_l2BangBang_of_lt hu hρ s, l2BangBang_lt_of_lt hu hρ s⟩

/-- Non-strict upper bound `l2BangBang uMin uMax ρ s ≤ uMax` whenever `uMin ≤ uMax`. -/
theorem l2BangBang_le_of_le {uMin uMax : ℝ} (hu : uMin ≤ uMax) (ρ s : ℝ) :
    l2BangBang uMin uMax ρ s ≤ uMax := by
  have hle : l2Sign ρ s ≤ 1 := l2Sign_le_one ρ s
  rw [l2BangBang_def]; nlinarith

/-- Non-strict lower bound `uMin ≤ l2BangBang uMin uMax ρ s` whenever `uMin ≤ uMax`. -/
theorem le_l2BangBang_of_le {uMin uMax : ℝ} (hu : uMin ≤ uMax) (ρ s : ℝ) :
    uMin ≤ l2BangBang uMin uMax ρ s := by
  have hge : -1 ≤ l2Sign ρ s := neg_one_le_l2Sign ρ s
  rw [l2BangBang_def]; nlinarith

/-- Closed box containment `l2BangBang uMin uMax ρ s ∈ Set.Icc uMin uMax` whenever
`uMin ≤ uMax`. -/
theorem l2BangBang_mem_Icc {uMin uMax : ℝ} (hu : uMin ≤ uMax) (ρ s : ℝ) :
    l2BangBang uMin uMax ρ s ∈ Set.Icc uMin uMax :=
  ⟨le_l2BangBang_of_le hu ρ s, l2BangBang_le_of_le hu ρ s⟩

/-- Infinite smoothness of `PaperLib.Optimization.l2BangBang uMin uMax ρ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem contDiff_l2BangBang (uMin uMax : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ ∞ (l2BangBang uMin uMax ρ) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_l2Sign hρ))).div_const 2

/-- Continuity of `PaperLib.Optimization.l2BangBang uMin uMax ρ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem continuous_l2BangBang (uMin uMax : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    Continuous (l2BangBang uMin uMax ρ) :=
  (contDiff_l2BangBang uMin uMax hρ).continuous

/-- Exact derivative of `PaperLib.Optimization.l2BangBang uMin uMax ρ` when `ρ ≠ 0`. -/
theorem hasDerivAt_l2BangBang (uMin uMax : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (l2BangBang uMin uMax ρ)
      (((uMax - uMin) / 2) * (ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3)) s := by
  have h := (((hasDerivAt_l2Sign hρ s).const_mul (uMax - uMin)).const_add (uMax + uMin)).div_const
    2
  exact h.congr_deriv (by ring)

/-- Strict monotonicity of `PaperLib.Optimization.l2BangBang uMin uMax ρ` whenever
`uMin < uMax` and `ρ ≠ 0`. -/
theorem strictMono_l2BangBang {uMin uMax ρ : ℝ} (hu : uMin < uMax) (hρ : ρ ≠ 0) :
    StrictMono (l2BangBang uMin uMax ρ) := fun s₁ s₂ hs ↦ by
  have hlt : l2Sign ρ s₁ < l2Sign ρ s₂ := strictMono_l2Sign hρ hs
  simp only [l2BangBang_def]; nlinarith

/-- Monotonicity of `PaperLib.Optimization.l2BangBang uMin uMax ρ` whenever `uMin ≤ uMax`
(including `ρ = 0`). -/
theorem monotone_l2BangBang {uMin uMax : ℝ} (hu : uMin ≤ uMax) (ρ : ℝ) :
    Monotone (l2BangBang uMin uMax ρ) := fun s₁ s₂ hs ↦ by
  have hle : l2Sign ρ s₁ ≤ l2Sign ρ s₂ := monotone_l2Sign ρ hs
  simp only [l2BangBang_def]; nlinarith

private lemma tendsto_l2BangBang_nhds_of_pos (uMin uMax : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝 0) (𝓝 uMax) := by
  have h := (((tendsto_l2Sign_nhds_of_pos hs).const_mul (uMax - uMin)).const_add
    (uMax + uMin)).div_const 2
  have hu : ((uMax + uMin) + (uMax - uMin) * 1) / 2 = uMax := by ring
  simpa only [l2BangBang_def, hu] using h

private lemma tendsto_l2BangBang_nhds_of_neg (uMin uMax : ℝ) {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝 0) (𝓝 uMin) := by
  have h := (((tendsto_l2Sign_nhds_of_neg hs).const_mul (uMax - uMin)).const_add
    (uMax + uMin)).div_const 2
  have hu : ((uMax + uMin) + (uMax - uMin) * (-1)) / 2 = uMin := by ring
  simpa only [l2BangBang_def, hu] using h

/-- Limit `l2BangBang uMin uMax ρ s → uMax` as `ρ → 0` (`ρ ≠ 0`) for `0 < s`. -/
theorem tendsto_l2BangBang_pos (uMin uMax : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝[≠] 0) (𝓝 uMax) :=
  (tendsto_l2BangBang_nhds_of_pos uMin uMax hs).mono_left nhdsWithin_le_nhds

/-- Limit `l2BangBang uMin uMax ρ s → uMin` as `ρ → 0` (`ρ ≠ 0`) for `s < 0`. -/
theorem tendsto_l2BangBang_neg (uMin uMax : ℝ) {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝[≠] 0) (𝓝 uMin) :=
  (tendsto_l2BangBang_nhds_of_neg uMin uMax hs).mono_left nhdsWithin_le_nhds

/-- Right-hand limit `l2BangBang uMin uMax ρ s → uMax` as `ρ → 0⁺` for `0 < s`. -/
theorem tendsto_l2BangBang_nhdsGT_pos (uMin uMax : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝[>] 0) (𝓝 uMax) :=
  (tendsto_l2BangBang_nhds_of_pos uMin uMax hs).mono_left nhdsWithin_le_nhds

/-- Right-hand limit `l2BangBang uMin uMax ρ s → uMin` as `ρ → 0⁺` for `s < 0`. -/
theorem tendsto_l2BangBang_nhdsGT_neg (uMin uMax : ℝ) {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ l2BangBang uMin uMax ρ s) (𝓝[>] 0) (𝓝 uMin) :=
  (tendsto_l2BangBang_nhds_of_neg uMin uMax hs).mono_left nhdsWithin_le_nhds

end L2BangBang

/-! ### 3. L²-Norm Smoothed Positive Part -/

section L2PosPart

/-- $L^2$-norm smoothed positive-part map $\psi_\rho(s) = (s / 2)(1 + \sigma_\rho(s))$. -/
noncomputable def l2PosPart (ρ s : ℝ) : ℝ := (s / 2) * (1 + l2Sign ρ s)

/-- Definitional unfolding of `PaperLib.Optimization.l2PosPart`. -/
theorem l2PosPart_def (ρ s : ℝ) : l2PosPart ρ s = (s / 2) * (1 + l2Sign ρ s) := by rfl

/-- Exact recovery of `max 0 s` at `ρ = 0`. -/
@[simp, grind =]
theorem l2PosPart_zero_left (s : ℝ) : l2PosPart 0 s = max 0 s := by
  rw [l2PosPart_def, l2Sign_zero_left]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, max_eq_left hs.le]; ring
  · simp
  · rw [Real.sign_of_pos hs, max_eq_right hs.le]; ring

/-- Evaluation of `PaperLib.Optimization.l2PosPart` at `s = 0`. -/
@[simp, grind =]
theorem l2PosPart_zero_right (ρ : ℝ) : l2PosPart ρ 0 = 0 := by simp [l2PosPart_def]

/-- Evenness of `PaperLib.Optimization.l2PosPart` in the smoothing parameter `ρ`. -/
@[simp, grind =]
theorem l2PosPart_neg_left (ρ s : ℝ) : l2PosPart (-ρ) s = l2PosPart ρ s := by
  simp [l2PosPart_def]

/-- Global domination `l2PosPart ρ s ≤ max 0 s` for all `ρ, s : ℝ`. -/
theorem l2PosPart_le_max (ρ s : ℝ) : l2PosPart ρ s ≤ max 0 s := by
  rw [l2PosPart_def]
  rcases le_or_gt 0 s with hs | hs
  · rw [max_eq_right hs]; have hle := l2Sign_le_one ρ s; nlinarith
  · rw [max_eq_left hs.le]; have hge := neg_one_le_l2Sign ρ s; nlinarith

private lemma abs_l2PosPart_sub_max_eq {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    |l2PosPart ρ s - max 0 s| =
      |s| * (Real.sqrt (s ^ 2 + ρ ^ 2) - |s|) / (2 * Real.sqrt (s ^ 2 + ρ ^ 2)) := by
  set r : ℝ := Real.sqrt (s ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hρ s)
  have hsr : |s| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
  rcases le_or_gt 0 s with hs | hs
  · have hdiff : l2PosPart ρ s - s = -(s * (r - s) / (2 * r)) := by
      rw [l2PosPart_def, l2Sign_def]; field_simp [hr_pos.ne']; ring
    have hnn : 0 ≤ s * (r - s) / (2 * r) :=
      div_nonneg (mul_nonneg hs (by linarith [abs_of_nonneg hs])) (by positivity)
    rw [max_eq_right hs, hdiff, abs_neg, abs_of_nonneg hnn, abs_of_nonneg hs]
  · have hdiff : l2PosPart ρ s - 0 = -((-s) * (r - (-s)) / (2 * r)) := by
      rw [l2PosPart_def, l2Sign_def]; field_simp [hr_pos.ne']; ring
    have hnn : 0 ≤ (-s) * (r - (-s)) / (2 * r) :=
      div_nonneg (mul_nonneg (neg_pos.mpr hs).le (by linarith [abs_of_neg hs])) (by positivity)
    rw [max_eq_left hs.le, hdiff, abs_neg, abs_of_nonneg hnn, abs_of_neg hs]

/-- Strict $O(|\rho|)$ approximation bound `|l2PosPart ρ s - max 0 s| < |ρ| / 2` whenever
`ρ ≠ 0`. -/
theorem abs_l2PosPart_sub_max_lt {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    |l2PosPart ρ s - max 0 s| < |ρ| / 2 := by
  by_cases hs0 : s = 0
  · subst hs0; simpa using div_pos (abs_pos.mpr hρ) two_pos
  · set r : ℝ := Real.sqrt (s ^ 2 + ρ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hρ s)
    have hsr_lt : |s| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [sq_pos_of_ne_zero hρ])
    have hr_lt : r < |s| + |ρ| := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      rw [add_sq, sq_abs, sq_abs]; nlinarith [abs_pos.mpr hs0, abs_pos.mpr hρ]
    rw [abs_l2PosPart_sub_max_eq hρ s, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : |s| * (r - |s|) < r * |ρ| :=
      mul_lt_mul' hsr_lt.le (by linarith) (sub_nonneg.mpr hsr_lt.le) hr_pos
    linarith

/-- Uniform $O(|\rho|)$ approximation bound `|l2PosPart ρ s - max 0 s| ≤ |ρ| / 2`. -/
theorem abs_l2PosPart_sub_max_le (ρ s : ℝ) : |l2PosPart ρ s - max 0 s| ≤ |ρ| / 2 := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · exact (abs_l2PosPart_sub_max_lt hρ s).le

/-- Uniform convergence of `l2PosPart ρ s` to `max 0 s` over all `s : ℝ` as `ρ → 0`. -/
theorem forall_abs_l2PosPart_sub_max_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ : ℝ, |ρ| < δ → ∀ s : ℝ, |l2PosPart ρ s - max 0 s| < ε :=
  ⟨2 * ε, by positivity, fun ρ hρ s ↦ (abs_l2PosPart_sub_max_le ρ s).trans_lt (by linarith)⟩

/-- Pointwise convergence `l2PosPart ρ s → max 0 s` as `ρ → 0`. -/
theorem tendsto_l2PosPart (s : ℝ) :
    Tendsto (fun ρ ↦ l2PosPart ρ s) (𝓝 0) (𝓝 (max 0 s)) := by
  have hlim : Tendsto (fun ρ : ℝ ↦ |ρ| / 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).div_const (2 : ℝ)).tendsto
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun ρ ↦ norm_nonneg _)
      (fun ρ ↦ by simpa only [Real.norm_eq_abs] using abs_l2PosPart_sub_max_le ρ s) hlim)

/-- Infinite smoothness of `PaperLib.Optimization.l2PosPart ρ` on `ℝ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem contDiff_l2PosPart {ρ : ℝ} (hρ : ρ ≠ 0) : ContDiff ℝ ∞ (l2PosPart ρ) :=
  (contDiff_id.div_const 2).mul (contDiff_const.add (contDiff_l2Sign hρ))

/-- Continuity of `PaperLib.Optimization.l2PosPart ρ` on `ℝ` whenever `ρ ≠ 0`. -/
@[fun_prop]
theorem continuous_l2PosPart {ρ : ℝ} (hρ : ρ ≠ 0) : Continuous (l2PosPart ρ) :=
  (contDiff_l2PosPart hρ).continuous

/-- Exact derivative of `PaperLib.Optimization.l2PosPart ρ` at `s` when `ρ ≠ 0`. -/
theorem hasDerivAt_l2PosPart {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (l2PosPart ρ)
      ((1 + l2Sign ρ s) / 2 + (s / 2) * (ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3)) s := by
  have hleft : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
  have hright : HasDerivAt (fun x : ℝ ↦ 1 + l2Sign ρ x)
      (ρ ^ 2 / (Real.sqrt (s ^ 2 + ρ ^ 2)) ^ 3) s := (hasDerivAt_l2Sign hρ s).const_add 1
  exact (hleft.mul hright).congr_deriv (by ring)

end L2PosPart

/-! ### 4. Concrete Evaluation and Sharpness Witnesses -/

section Witnesses

private lemma sqrt_twenty_five : Real.sqrt 25 = 5 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num

/-- Concrete Pythagorean evaluation witness for `PaperLib.Optimization.l2Sign` at `ρ = 3`,
`s = ±4, 0`, including the exact derivative `9 / 125` and strict monotonicity. -/
private theorem l2Sign_witness_pythag :
    l2Sign 3 4 = 4 / 5 ∧
      l2Sign 3 (-4) = -4 / 5 ∧
      deriv (l2Sign 3) 4 = 9 / 125 ∧
      l2Sign 3 (-4) < l2Sign 3 0 ∧
      l2Sign 3 0 < l2Sign 3 4 := by
  have h4 : l2Sign 3 4 = 4 / 5 := by
    rw [l2Sign_def, show (4 : ℝ) ^ 2 + 3 ^ 2 = 25 by norm_num, sqrt_twenty_five]
  have hm4 : l2Sign 3 (-4) = -4 / 5 := by rw [l2Sign_neg, h4]; norm_num
  have hderiv : deriv (l2Sign 3) 4 = 9 / 125 := by
    rw [deriv_l2Sign (by norm_num : (3 : ℝ) ≠ 0) 4,
      show (4 : ℝ) ^ 2 + 3 ^ 2 = 25 by norm_num, sqrt_twenty_five]
    norm_num
  exact ⟨h4, hm4, hderiv, by rw [hm4, l2Sign_zero]; norm_num, by rw [h4, l2Sign_zero]; norm_num⟩

/-- Concrete bang-bang smoothing witness on `[1, 5]` with `ρ = 3`: verifies the midpoint value
`3` at `s = 0`, exact Pythagorean evaluations `23 / 5` and `7 / 5`, and strict containment in
`Set.Ioo 1 5`. -/
private theorem l2BangBang_witness_one_five :
    l2BangBang 1 5 3 0 = 3 ∧
      l2BangBang 1 5 3 4 = 23 / 5 ∧
      l2BangBang 1 5 3 (-4) = 7 / 5 ∧
      l2BangBang 1 5 3 (-4) ∈ Set.Ioo (1 : ℝ) 5 ∧
      l2BangBang 1 5 3 4 ∈ Set.Ioo (1 : ℝ) 5 := by
  have h0 : l2BangBang 1 5 3 0 = 3 := by rw [l2BangBang_zero_switch]; norm_num
  have h4 : l2BangBang 1 5 3 4 = 23 / 5 := by
    rw [l2BangBang_def, l2Sign_witness_pythag.1]; norm_num
  have hm4 : l2BangBang 1 5 3 (-4) = 7 / 5 := by
    rw [l2BangBang_def, l2Sign_witness_pythag.2.1]; norm_num
  exact ⟨h0, h4, hm4,
    l2BangBang_mem_Ioo (by norm_num : (1 : ℝ) < 5) (by norm_num : (3 : ℝ) ≠ 0) (-4),
    l2BangBang_mem_Ioo (by norm_num : (1 : ℝ) < 5) (by norm_num : (3 : ℝ) ≠ 0) 4⟩

/-- Concrete uniform error witness for `PaperLib.Optimization.l2PosPart` at `ρ = 1 / 10` and
`s = -1`: `|l2PosPart (1 / 10) (-1) - 0| ≤ 1 / 20`. -/
private theorem l2PosPart_witness_neg_half : |l2PosPart (1 / 10) (-1) - 0| ≤ 1 / 20 := by
  have h := abs_l2PosPart_sub_max_le (1 / 10) (-1)
  rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)] at h
  norm_num at h
  simpa using h

/-- Concrete Pythagorean evaluation and sign-indefiniteness witness for
`PaperLib.Optimization.l2PosPart`: `l2PosPart 3 4 = 18 / 5`, `l2PosPart 3 (-4) = -2 / 5 < 0`,
and `|l2PosPart 3 4 - 4| ≤ 3 / 2`. -/
private theorem l2PosPart_witness_pythag :
    l2PosPart 3 4 = 18 / 5 ∧
      l2PosPart 3 (-4) = -2 / 5 ∧
      l2PosPart 3 (-4) < 0 ∧
      |l2PosPart 3 4 - 4| ≤ 3 / 2 := by
  have h4 : l2PosPart 3 4 = 18 / 5 := by
    rw [l2PosPart_def, l2Sign_witness_pythag.1]; norm_num
  have hm4 : l2PosPart 3 (-4) = -2 / 5 := by
    rw [l2PosPart_def, l2Sign_witness_pythag.2.1]; norm_num
  exact ⟨h4, hm4, by rw [hm4]; norm_num, by rw [h4]; norm_num⟩

end Witnesses

end PaperLib.Optimization
