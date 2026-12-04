module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bass Innovation–Imitation Diffusion Model

This module develops the mathematical theory of the Bass (1969) innovation–imitation diffusion
model
$$
  \frac{d\chi}{dt} = (p + q \chi(t))(1 - \chi(t)), \qquad \chi(0) = 0,
$$
for innovation rate $p > 0$ and imitation rate $q \ge 0$, together with its forward-Euler
discrete-time approximation:

1. **Closed-form cumulative adoption and adoption rate**: definitions of `Dynamics.bassCdf` and
   `Dynamics.bassPdf`, initial values at $t = 0$, denominator positivity, range in $[0, 1)$,
   strict positivity of the adoption rate, and long-time asymptotics as $t \to \infty$.
2. **Exact ODE and uniqueness**: verification that `Dynamics.bassCdf` solves the Bass initial-value
   problem everywhere on $\mathbb{R}$, strict monotonicity of `Dynamics.bassCdf`, integrating-factor
   uniqueness for solutions avoiding $1$ on $\mathbb{R}$ or $[0, \infty)$, and unconditional global
   uniqueness on $\mathbb{R}$ via local Lipschitz ODE uniqueness.
3. **Peak adoption time and unimodality**: definition of `Dynamics.bassPeakTime`, derivative of
   `Dynamics.bassPdf`, exact peak adoption level and peak rate when $q > 0$, positivity criterion
   $t^* > 0 \iff p < q$, strict unimodality around $t^*$, and monotone decay on $[0, \infty)$
   when $q \le p$.
4. **Forward-Euler discrete Bass scheme**: definitions of `Dynamics.bassEulerCdf` and
   `Dynamics.bassEulerPdf`, forward invariance of $[0, 1]$ and monotonicity under $h (p + q) \le 1$,
   forward invariance of $[0, 1)$, strict positivity of the discrete rate, and strict monotonicity
   under the sharp non-degenerate step condition $h p < 1$ and $h (p + q) \le 1$ (equivalently
   $h (p + q) \le 1$ with $q > 0$ or $h p < 1$), together with convergence to $(1, 0)$ for all
   $h (p + q) \le 1$.
5. **Non-vacuity and sharpness witnesses**: concrete parameter evaluation at
   $(p, q, h) = (1 / 50, 2 / 5, 1)$, overshoot witness at $(p, q, h) = (1, 1, 2)$ showing
   $1 < \chi_1$ when $h (p + q) > 1$, and boundary-saturation witness at $(p, q, h) = (1, 0, 1)$
   where $h (p + q) = 1$ with $q = 0$ hits $\chi_1 = 1$ in a single step.

## Main declarations

- `Dynamics.bassCdf`, `Dynamics.bassPdf`, `Dynamics.bassCdf_zero`, `Dynamics.bassPdf_zero`,
  `Dynamics.bassDenom_pos`, `Dynamics.bassCdf_lt_one`, `Dynamics.bassCdf_nonneg`,
  `Dynamics.bassCdf_pos`, `Dynamics.bassCdf_mem_Ico`, `Dynamics.bassPdf_pos`,
  `Dynamics.tendsto_bassCdf_atTop`, `Dynamics.tendsto_bassPdf_atTop`.
- `Dynamics.bassPdf_eq_ode_rhs`, `Dynamics.hasDerivAt_bassCdf`, `Dynamics.hasDerivAt_bassCdf_ode`,
  `Dynamics.strictMono_bassCdf`, `Dynamics.eq_bassCdf_of_hasDerivAt_of_ne_one`,
  `Dynamics.eq_bassCdf_of_hasDerivAt_on_Ici`, `Dynamics.eq_bassCdf_of_hasDerivAt`.
- `Dynamics.bassPeakTime`, `Dynamics.hasDerivAt_bassPdf`, `Dynamics.bassCdf_bassPeakTime`,
  `Dynamics.bassPdf_bassPeakTime`, `Dynamics.bassPeakTime_pos_iff`,
  `Dynamics.strictMonoOn_bassPdf_Iic`, `Dynamics.strictAntiOn_bassPdf_Ici`,
  `Dynamics.isMaxOn_bassPdf_bassPeakTime`, `Dynamics.strictAntiOn_bassPdf_Ici_zero_of_le`,
  `Dynamics.isMaxOn_bassPdf_Ici_zero_of_le`.
- `Dynamics.bassEulerCdf`, `Dynamics.bassEulerPdf`, `Dynamics.bassEulerCdf_mem_Icc`,
  `Dynamics.bassEulerPdf_nonneg`, `Dynamics.monotone_bassEulerCdf`, `Dynamics.bassEulerCdf_mem_Ico`,
  `Dynamics.bassEulerPdf_pos`, `Dynamics.strictMono_bassEulerCdf`, `Dynamics.tendsto_bassEulerCdf`,
  `Dynamics.tendsto_bassEulerPdf`.
- `Dynamics.bassPeakTime_pos_witness`, `Dynamics.bassPdf_bassPeakTime_witness`,
  `Dynamics.bassEulerCdf_one_witness`, `Dynamics.bassEulerPdf_one_witness`,
  `Dynamics.one_lt_bassEulerCdf_sharpness`, `Dynamics.bassEulerCdf_one_boundary_saturation`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Dynamics

/-! ### Closed-form Bass cumulative adoption and adoption rate -/

/-- Closed-form Bass cumulative adoption fraction at time `t` with innovation parameter `p` and
imitation parameter `q`. -/
noncomputable def bassCdf (p q t : ℝ) : ℝ :=
  (1 - Real.exp (-(p + q) * t)) / (1 + (q / p) * Real.exp (-(p + q) * t))

/-- Closed-form Bass adoption rate (probability density on `[0, ∞)`) at time `t` with innovation
parameter `p` and imitation parameter `q`. -/
noncomputable def bassPdf (p q t : ℝ) : ℝ :=
  (p + q) ^ 2 / p * Real.exp (-(p + q) * t) / (1 + (q / p) * Real.exp (-(p + q) * t)) ^ 2

/-- Definitional equation for `Dynamics.bassCdf`. -/
theorem bassCdf_def (p q t : ℝ) :
    bassCdf p q t =
      (1 - Real.exp (-(p + q) * t)) / (1 + (q / p) * Real.exp (-(p + q) * t)) :=
  rfl

/-- Definitional equation for `Dynamics.bassPdf`. -/
theorem bassPdf_def (p q t : ℝ) :
    bassPdf p q t =
      (p + q) ^ 2 / p * Real.exp (-(p + q) * t) /
        (1 + (q / p) * Real.exp (-(p + q) * t)) ^ 2 :=
  rfl

/-- At time `t = 0`, the Bass cumulative adoption fraction vanishes. -/
@[simp, grind =]
theorem bassCdf_zero (p q : ℝ) : bassCdf p q 0 = 0 := by
  simp [bassCdf_def]

/-- At time `t = 0`, the Bass adoption rate equals the innovation coefficient `p` whenever `p ≠ 0`
and `p + q ≠ 0`. -/
@[simp]
theorem bassPdf_zero {p q : ℝ} (hp : p ≠ 0) (hpq : p + q ≠ 0) : bassPdf p q 0 = p := by
  rw [bassPdf_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hp, hpq]

/-- For `p > 0` and `q ≥ 0`, the denominator of the Bass cumulative adoption fraction is strictly
positive for all `t : ℝ`. -/
theorem bassDenom_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    0 < 1 + (q / p) * Real.exp (-(p + q) * t) := by
  have h1 : 0 ≤ (q / p) * Real.exp (-(p + q) * t) :=
    mul_nonneg (div_nonneg hq hp.le) (Real.exp_pos _).le
  linarith

/-- For `p > 0` and `q ≥ 0`, the Bass cumulative adoption fraction is strictly less than `1` for
every `t : ℝ`. -/
theorem bassCdf_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) : bassCdf p q t < 1 := by
  rw [bassCdf_def, div_lt_one (bassDenom_pos hp hq t)]
  have hexp : 0 < Real.exp (-(p + q) * t) := Real.exp_pos _
  have hnonneg : 0 ≤ (q / p) * Real.exp (-(p + q) * t) :=
    mul_nonneg (div_nonneg hq hp.le) hexp.le
  linarith

/-- For `p > 0` and `q ≥ 0`, the Bass cumulative adoption fraction is nonnegative for all
`t ≥ 0`. -/
theorem bassCdf_nonneg {p q t : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    0 ≤ bassCdf p q t := by
  rw [bassCdf_def]
  refine div_nonneg ?_ (bassDenom_pos hp hq t).le
  have hle : -(p + q) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
  linarith [Real.exp_le_one_iff.mpr hle]

/-- For `p > 0` and `q ≥ 0`, the Bass cumulative adoption fraction is strictly positive for all
`t > 0`. -/
theorem bassCdf_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (ht : 0 < t) : 0 < bassCdf p q t := by
  rw [bassCdf_def]
  refine div_pos ?_ (bassDenom_pos hp hq t)
  have hlt : -(p + q) * t < 0 := mul_neg_of_neg_of_pos (by linarith) ht
  linarith [Real.exp_lt_one_iff.mpr hlt]

/-- For `p > 0`, `q ≥ 0`, and `t ≥ 0`, the Bass cumulative adoption fraction lies in `[0, 1)`. -/
theorem bassCdf_mem_Ico {p q t : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    bassCdf p q t ∈ Ico 0 1 :=
  ⟨bassCdf_nonneg hp hq ht, bassCdf_lt_one hp hq t⟩

/-- For `p > 0` and `q ≥ 0`, the Bass adoption rate is strictly positive for all `t : ℝ`. -/
theorem bassPdf_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) : 0 < bassPdf p q t := by
  rw [bassPdf_def]
  have hpq : 0 < p + q := by linarith
  have hden : 0 < (1 + (q / p) * Real.exp (-(p + q) * t)) ^ 2 :=
    sq_pos_of_pos (bassDenom_pos hp hq t)
  exact div_pos (mul_pos (div_pos (sq_pos_of_pos hpq) hp) (Real.exp_pos _)) hden

private lemma tendsto_exp_neg_bass {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (fun t ↦ Real.exp (-(p + q) * t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t ↦ -(p + q) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith : -(p + q) < 0)
  exact Real.tendsto_exp_atBot.comp hmul

/-- As `t → ∞`, the Bass cumulative adoption fraction converges to `1`. -/
theorem tendsto_bassCdf_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (bassCdf p q) atTop (𝓝 1) := by
  have hexp := tendsto_exp_neg_bass hp hq
  have hnum : Tendsto (fun t ↦ 1 - Real.exp (-(p + q) * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun t ↦ 1 + (q / p) * Real.exp (-(p + q) * t)) atTop
      (𝓝 (1 + (q / p) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (q / p))
  have hdiv : Tendsto (fun t ↦ (1 - Real.exp (-(p + q) * t)) /
      (1 + (q / p) * Real.exp (-(p + q) * t))) atTop (𝓝 ((1 - 0) / (1 + (q / p) * 0))) :=
    hnum.div hden (by norm_num)
  simpa only [sub_zero, mul_zero, add_zero, div_one] using
    hdiv.congr fun t ↦ (bassCdf_def p q t).symm

/-- As `t → ∞`, the Bass adoption rate converges to `0`. -/
theorem tendsto_bassPdf_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (bassPdf p q) atTop (𝓝 0) := by
  have hexp := tendsto_exp_neg_bass hp hq
  have hnum : Tendsto (fun t ↦ (p + q) ^ 2 / p * Real.exp (-(p + q) * t)) atTop
      (𝓝 ((p + q) ^ 2 / p * 0)) :=
    hexp.const_mul ((p + q) ^ 2 / p)
  have hden : Tendsto (fun t ↦ (1 + (q / p) * Real.exp (-(p + q) * t)) ^ 2) atTop
      (𝓝 ((1 + (q / p) * 0) ^ 2)) :=
    (tendsto_const_nhds.add (hexp.const_mul (q / p))).pow 2
  have hdiv : Tendsto (fun t ↦ (p + q) ^ 2 / p * Real.exp (-(p + q) * t) /
      (1 + (q / p) * Real.exp (-(p + q) * t)) ^ 2) atTop
      (𝓝 (((p + q) ^ 2 / p * 0) / (1 + (q / p) * 0) ^ 2)) :=
    hnum.div hden (by norm_num)
  simpa only [mul_zero, add_zero, one_pow, zero_div] using
    hdiv.congr fun t ↦ (bassPdf_def p q t).symm

/-! ### Exact Bass ODE and global uniqueness -/

/-- Algebraic identity expressing the Bass adoption rate as the right-hand side of the Bass ODE. -/
theorem bassPdf_eq_ode_rhs {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    bassPdf p q t = (p + q * bassCdf p q t) * (1 - bassCdf p q t) := by
  rw [bassPdf_def, bassCdf_def]
  have hp0 : p ≠ 0 := hp.ne'
  have hden : 1 + (q / p) * Real.exp (-(p + q) * t) ≠ 0 := (bassDenom_pos hp hq t).ne'
  field_simp [hp0, hden]
  ring

private lemma hasDerivAt_exp_neg_bass (p q t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(p + q) * s)) (-(p + q) * Real.exp (-(p + q) * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -(p + q) * s) (-(p + q)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(p + q))
  simpa [mul_comm] using hlin.exp

/-- The closed-form Bass cumulative adoption fraction has derivative `bassPdf p q t` at every
`t : ℝ`. -/
theorem hasDerivAt_bassCdf {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (bassCdf p q) (bassPdf p q t) t := by
  have hexp := hasDerivAt_exp_neg_bass p q t
  have hnum : HasDerivAt (fun s ↦ 1 - Real.exp (-(p + q) * s))
      ((p + q) * Real.exp (-(p + q) * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hexp using 1
    ring
  have hden : HasDerivAt (fun s ↦ 1 + (q / p) * Real.exp (-(p + q) * s))
      ((q / p) * (-(p + q) * Real.exp (-(p + q) * t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_add (hexp.const_mul (q / p)) using 1
    ring
  have hden0 : 1 + (q / p) * Real.exp (-(p + q) * t) ≠ 0 := (bassDenom_pos hp hq t).ne'
  have hq' := hnum.fun_div hden hden0
  have hfun : (fun s ↦ (1 - Real.exp (-(p + q) * s)) /
      (1 + (q / p) * Real.exp (-(p + q) * s))) = bassCdf p q := by
    funext s
    exact (bassCdf_def p q s).symm
  rw [hfun] at hq'
  convert hq' using 1
  rw [bassPdf_def]
  have hp0 : p ≠ 0 := hp.ne'
  field_simp [hp0, hden0]
  ring

/-- The closed-form Bass cumulative adoption fraction solves the Bass ODE everywhere on `ℝ`. -/
theorem hasDerivAt_bassCdf_ode {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (bassCdf p q) ((p + q * bassCdf p q t) * (1 - bassCdf p q t)) t := by
  rw [← bassPdf_eq_ode_rhs hp hq t]
  exact hasDerivAt_bassCdf hp hq t

/-- For `p > 0` and `q ≥ 0`, the Bass cumulative adoption fraction is strictly increasing on `ℝ`. -/
theorem strictMono_bassCdf {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : StrictMono (bassCdf p q) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_bassCdf hp hq) (bassPdf_pos hp hq)

private lemma bass_integrating_factor_hasDerivAt_zero {p q t : ℝ} {χ : ℝ → ℝ}
    (hode : HasDerivAt χ ((p + q * χ t) * (1 - χ t)) t) (hne : χ t ≠ 1) :
    HasDerivAt (fun s ↦ (p + q * χ s) / (1 - χ s) * Real.exp (-(p + q) * s)) 0 t := by
  have h1 : HasDerivAt (fun s ↦ p + q * χ s) (q * ((p + q * χ t) * (1 - χ t))) t := by
    convert (hasDerivAt_const t p).fun_add (hode.const_mul q) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ 1 - χ s) (-((p + q * χ t) * (1 - χ t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hode using 1
    ring
  have hsub : 1 - χ t ≠ 0 := sub_ne_zero.mpr hne.symm
  have hprod := (h1.fun_div h2 hsub).fun_mul (hasDerivAt_exp_neg_bass p q t)
  convert hprod using 1
  field_simp [hsub]
  ring

private lemma eq_bassCdf_of_integrating_factor_eq {p q t x : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hne : x ≠ 1) (hfac : (p + q * x) / (1 - x) * Real.exp (-(p + q) * t) = p) :
    x = bassCdf p q t := by
  rw [bassCdf_def]
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden : 1 + (q / p) * Real.exp (-(p + q) * t) ≠ 0 := (bassDenom_pos hp hq t).ne'
  have hp0 : p ≠ 0 := hp.ne'
  have hmul : (p + q * x) * Real.exp (-(p + q) * t) = p * (1 - x) := by
    have h1 := congrArg (fun z ↦ z * (1 - x)) hfac
    have h2 : (p + q * x) / (1 - x) * Real.exp (-(p + q) * t) * (1 - x) =
        (p + q * x) * Real.exp (-(p + q) * t) := by
      field_simp [hsub]
    linarith
  have hlin : x * (1 + (q / p) * Real.exp (-(p + q) * t)) = 1 - Real.exp (-(p + q) * t) := by
    apply mul_left_cancel₀ hp0
    have h1 : p * (x * (1 + (q / p) * Real.exp (-(p + q) * t))) =
        x * (p + q * Real.exp (-(p + q) * t)) := by
      field_simp [hp0]
    rw [h1]
    linarith
  exact (eq_div_iff hden).mpr hlin

/-- Global integrating-factor uniqueness for the Bass ODE: any differentiable solution on `ℝ`
starting at `χ 0 = 0` and avoiding the equilibrium `1` agrees everywhere with `bassCdf p q`. -/
theorem eq_bassCdf_of_hasDerivAt_of_ne_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {χ : ℝ → ℝ}
    (h0 : χ 0 = 0) (hode : ∀ t, HasDerivAt χ ((p + q * χ t) * (1 - χ t)) t)
    (hne : ∀ t, χ t ≠ 1) (t : ℝ) : χ t = bassCdf p q t := by
  let g : ℝ → ℝ := fun s ↦ (p + q * χ s) / (1 - χ s) * Real.exp (-(p + q) * s)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦
    bass_integrating_factor_hasDerivAt_zero (hode s) (hne s)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = p := by simp [g, h0]
  exact eq_bassCdf_of_integrating_factor_eq hp hq (hne t) (hconst.trans hg0)

/-- Integrating-factor uniqueness on `[0, ∞)` for the Bass ODE: any solution on `[0, ∞)` starting
at `χ 0 = 0` and satisfying `χ t < 1` for all `t ≥ 0` agrees with `bassCdf p q` on `[0, ∞)`. -/
theorem eq_bassCdf_of_hasDerivAt_on_Ici {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {χ : ℝ → ℝ}
    (h0 : χ 0 = 0) (hode : ∀ t ∈ Ici (0 : ℝ), HasDerivAt χ ((p + q * χ t) * (1 - χ t)) t)
    (hlt : ∀ t ∈ Ici (0 : ℝ), χ t < 1) {t : ℝ} (ht : 0 ≤ t) : χ t = bassCdf p q t := by
  let g : ℝ → ℝ := fun s ↦ (p + q * χ s) / (1 - χ s) * Real.exp (-(p + q) * s)
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g 0 s := fun s hs ↦
    bass_integrating_factor_hasDerivAt_zero (hode s hs) (hlt s hs).ne
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (fun s hs ↦ (hg s (interior_subset hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun s hs ↦ (hg s (interior_subset hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hconst : g t = g 0 :=
    le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)
  have hg0 : g 0 = p := by simp [g, h0]
  exact eq_bassCdf_of_integrating_factor_eq hp hq (hlt t ht).ne (hconst.trans hg0)

private lemma bass_ode_rhs_lipschitzOnWith_closedBall (p q R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨|q - p| + 2 * |q| * R, by positivity⟩
      (fun y : ℝ ↦ (p + q * y) * (1 - y)) (Metric.closedBall (0 : ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxR : |x| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
  have hyR : |y| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hy
  rw [Real.dist_eq, Real.dist_eq]
  have hfac :
      (p + q * x) * (1 - x) - (p + q * y) * (1 - y) =
        ((q - p) - q * (x + y)) * (x - y) := by ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : |(q - p) - q * (x + y)| ≤ |q - p| + |q * (x + y)| := abs_sub _ _
  have hxy : |q * (x + y)| ≤ 2 * |q| * R := by
    rw [abs_mul]
    have hsum : |x + y| ≤ 2 * R := by
      calc |x + y| ≤ |x| + |y| := abs_add_le x y
        _ ≤ R + R := add_le_add hxR hyR
        _ = 2 * R := by ring
    calc |q| * |x + y| ≤ |q| * (2 * R) := mul_le_mul_of_nonneg_left hsum (abs_nonneg q)
      _ = 2 * |q| * R := by ring
  exact htri.trans (add_le_add_right hxy _)

/-- Unconditional global uniqueness for the Bass ODE: every global solution `χ : ℝ → ℝ` with
`χ 0 = 0` coincides everywhere on `ℝ` with `bassCdf p q`. -/
theorem eq_bassCdf_of_hasDerivAt {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {χ : ℝ → ℝ}
    (h0 : χ 0 = 0) (hode : ∀ t, HasDerivAt χ ((p + q * χ t) * (1 - χ t)) t) (t : ℝ) :
    χ t = bassCdf p q t := by
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  have hχ_cont : Continuous χ := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  have hB_cont : Continuous (bassCdf p q) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bassCdf hp hq s).continuousAt
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (f := χ) (s := Icc a b) hχ_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (f := bassCdf p q) (s := Icc a b)
      hB_cont.continuousOn
  let R : ℝ := max 0 (max M₁ M₂)
  have hlip := bass_ode_rhs_lipschitzOnWith_closedBall p q R (le_max_left _ _)
  have hχ_ball : ∀ s ∈ Icc a b, χ s ∈ Metric.closedBall (0 : ℝ) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₁ s hs).trans ((le_max_left M₁ M₂).trans (le_max_right 0 _))
  have hB_ball : ∀ s ∈ Icc a b, bassCdf p q s ∈ Metric.closedBall (0 : ℝ) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₂ s hs).trans ((le_max_right M₁ M₂).trans (le_max_right 0 _))
  rcases le_total 0 t with ht0 | ht0
  · have hab : a = 0 ∧ b = t := ⟨min_eq_left ht0, max_eq_right ht0⟩
    have heq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ y ↦ (p + q * y) * (1 - y))
      (s := fun _ ↦ Metric.closedBall (0 : ℝ) R)
      (a := 0) (b := t)
      (fun _ _ ↦ hlip)
      hχ_cont.continuousOn (fun s _ ↦ (hode s).hasDerivWithinAt)
      (fun s hs ↦ hχ_ball s (by rw [hab.1, hab.2]; exact Ico_subset_Icc_self hs))
      hB_cont.continuousOn (fun s _ ↦ (hasDerivAt_bassCdf_ode hp hq s).hasDerivWithinAt)
      (fun s hs ↦ hB_ball s (by rw [hab.1, hab.2]; exact Ico_subset_Icc_self hs))
      (by simp [h0])
    exact heq ⟨ht0, le_rfl⟩
  · have hab : a = t ∧ b = 0 := ⟨min_eq_right ht0, max_eq_left ht0⟩
    have heq := ODE_solution_unique_of_mem_Icc_left
      (v := fun _ y ↦ (p + q * y) * (1 - y))
      (s := fun _ ↦ Metric.closedBall (0 : ℝ) R)
      (a := t) (b := 0)
      (fun _ _ ↦ hlip)
      hχ_cont.continuousOn (fun s _ ↦ (hode s).hasDerivWithinAt)
      (fun s hs ↦ hχ_ball s (by rw [hab.1, hab.2]; exact Ioc_subset_Icc_self hs))
      hB_cont.continuousOn (fun s _ ↦ (hasDerivAt_bassCdf_ode hp hq s).hasDerivWithinAt)
      (fun s hs ↦ hB_ball s (by rw [hab.1, hab.2]; exact Ioc_subset_Icc_self hs))
      (by simp [h0])
    exact heq ⟨le_rfl, ht0⟩

/-! ### Peak adoption time and unimodality -/

/-- Peak adoption time `t* = log (q / p) / (p + q)` of the Bass adoption rate. -/
noncomputable def bassPeakTime (p q : ℝ) : ℝ :=
  Real.log (q / p) / (p + q)

/-- Definitional equation for `Dynamics.bassPeakTime`. -/
theorem bassPeakTime_def (p q : ℝ) : bassPeakTime p q = Real.log (q / p) / (p + q) :=
  rfl

/-- Derivative of the Bass adoption rate: `f'(t) = (q - p - 2 q F(t)) f(t)`. -/
theorem hasDerivAt_bassPdf {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (bassPdf p q) ((q - p - 2 * q * bassCdf p q t) * bassPdf p q t) t := by
  have hF : HasDerivAt (bassCdf p q) (bassPdf p q t) t := hasDerivAt_bassCdf hp hq t
  have h1 : HasDerivAt (fun s ↦ p + q * bassCdf p q s) (q * bassPdf p q t) t := by
    convert (hasDerivAt_const t p).fun_add (hF.const_mul q) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ 1 - bassCdf p q s) (-bassPdf p q t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hF using 1
    ring
  have hmul := h1.fun_mul h2
  have hfun : (fun s ↦ (p + q * bassCdf p q s) * (1 - bassCdf p q s)) = bassPdf p q := by
    funext s
    exact (bassPdf_eq_ode_rhs hp hq s).symm
  rw [hfun] at hmul
  convert hmul using 1
  ring

private lemma exp_neg_bassPeakTime {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.exp (-(p + q) * bassPeakTime p q) = p / q := by
  have hpq : p + q ≠ 0 := by linarith
  have harg : -(p + q) * bassPeakTime p q = -Real.log (q / p) := by
    rw [bassPeakTime_def]
    field_simp [hpq]
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hq hp), inv_div]

/-- At the peak adoption time `t*`, the cumulative adoption fraction equals `(q - p) / (2 q)`. -/
theorem bassCdf_bassPeakTime {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    bassCdf p q (bassPeakTime p q) = (q - p) / (2 * q) := by
  rw [bassCdf_def, exp_neg_bassPeakTime hp hq]
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  field_simp [hp0, hq0]
  ring

/-- At the peak adoption time `t*`, the Bass adoption rate equals `(p + q)^2 / (4 q)`. -/
theorem bassPdf_bassPeakTime {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    bassPdf p q (bassPeakTime p q) = (p + q) ^ 2 / (4 * q) := by
  rw [bassPdf_eq_ode_rhs hp hq.le, bassCdf_bassPeakTime hp hq]
  have hq0 : q ≠ 0 := hq.ne'
  field_simp [hq0]
  ring

/-- For `p > 0` and `q > 0`, the peak adoption time is strictly positive if and only if `p < q`. -/
theorem bassPeakTime_pos_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < bassPeakTime p q ↔ p < q := by
  rw [bassPeakTime_def]
  have hpq : 0 < p + q := by linarith
  rw [div_pos_iff_of_pos_right hpq, Real.log_pos_iff (div_pos hq hp).le, one_lt_div hp]

/-- For `p > 0` and `q > 0`, the Bass adoption rate is strictly increasing on `(-∞, t*]`. -/
theorem strictMonoOn_bassPdf_Iic {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (bassPdf p q) (Iic (bassPeakTime p q)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic _)
    (f' := fun s ↦ (q - p - 2 * q * bassCdf p q s) * bassPdf p q s) ?_ ?_ ?_
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq.le s).continuousAt.continuousWithinAt
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq.le s).hasDerivWithinAt
  · intro s hs
    rw [interior_Iic] at hs
    have hlt : bassCdf p q s < bassCdf p q (bassPeakTime p q) :=
      strictMono_bassCdf hp hq.le hs
    rw [bassCdf_bassPeakTime hp hq] at hlt
    have hcoef : 0 < q - p - 2 * q * bassCdf p q s := by
      have hmul : 2 * q * bassCdf p q s < 2 * q * ((q - p) / (2 * q)) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hsimp : 2 * q * ((q - p) / (2 * q)) = q - p := by
        have hq0 : (2 * q : ℝ) ≠ 0 := by linarith
        field_simp [hq0]
      linarith
    exact mul_pos hcoef (bassPdf_pos hp hq.le s)

/-- For `p > 0` and `q > 0`, the Bass adoption rate is strictly decreasing on `[t*, ∞)`. -/
theorem strictAntiOn_bassPdf_Ici {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictAntiOn (bassPdf p q) (Ici (bassPeakTime p q)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := fun s ↦ (q - p - 2 * q * bassCdf p q s) * bassPdf p q s) ?_ ?_ ?_
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq.le s).continuousAt.continuousWithinAt
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq.le s).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hgt : bassCdf p q (bassPeakTime p q) < bassCdf p q s :=
      strictMono_bassCdf hp hq.le hs
    rw [bassCdf_bassPeakTime hp hq] at hgt
    have hcoef : q - p - 2 * q * bassCdf p q s < 0 := by
      have hmul : 2 * q * ((q - p) / (2 * q)) < 2 * q * bassCdf p q s :=
        mul_lt_mul_of_pos_left hgt (by linarith)
      have hsimp : 2 * q * ((q - p) / (2 * q)) = q - p := by
        have hq0 : (2 * q : ℝ) ≠ 0 := by linarith
        field_simp [hq0]
      linarith
    exact mul_neg_of_neg_of_pos hcoef (bassPdf_pos hp hq.le s)

/-- For `p > 0` and `q > 0`, the Bass adoption rate attains its global maximum at
`bassPeakTime p q`. -/
theorem isMaxOn_bassPdf_bassPeakTime {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsMaxOn (bassPdf p q) univ (bassPeakTime p q) := by
  intro t _
  rcases le_total t (bassPeakTime p q) with hle | hge
  · exact (strictMonoOn_bassPdf_Iic hp hq).monotoneOn hle le_rfl hle
  · exact (strictAntiOn_bassPdf_Ici hp hq).antitoneOn le_rfl hge hge

/-- When `0 < p`, `0 ≤ q`, and `q ≤ p`, the Bass adoption rate is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_bassPdf_Ici_zero_of_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q ≤ p) :
    StrictAntiOn (bassPdf p q) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (f' := fun s ↦ (q - p - 2 * q * bassCdf p q s) * bassPdf p q s) ?_ ?_ ?_
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq s).continuousAt.continuousWithinAt
  · exact fun s _ ↦ (hasDerivAt_bassPdf hp hq s).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hFpos : 0 < bassCdf p q s := bassCdf_pos hp hq hs
    have hcoef : q - p - 2 * q * bassCdf p q s < 0 := by
      rcases eq_or_lt_of_le hq with rfl | hqpos
      · linarith
      · have : 0 < 2 * q * bassCdf p q s := by positivity
        linarith
    exact mul_neg_of_neg_of_pos hcoef (bassPdf_pos hp hq s)

/-- When `0 < p`, `0 ≤ q`, and `q ≤ p`, the Bass adoption rate on `[0, ∞)` attains its maximum at
`t = 0`. -/
theorem isMaxOn_bassPdf_Ici_zero_of_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q ≤ p) :
    IsMaxOn (bassPdf p q) (Ici 0) 0 := by
  intro t ht
  exact (strictAntiOn_bassPdf_Ici_zero_of_le hp hq hqp).antitoneOn self_mem_Ici ht ht

/-! ### Forward-Euler discrete Bass scheme -/

/-- Forward-Euler discretization of the Bass cumulative adoption fraction with step size `h`. -/
def bassEulerCdf (p q h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    bassEulerCdf p q h n +
      h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n)

/-- Forward-Euler discrete Bass adoption rate at step `n`. -/
def bassEulerPdf (p q h : ℝ) (n : ℕ) : ℝ :=
  (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n)

/-- Definitional equation for `Dynamics.bassEulerCdf` at `0`. -/
@[simp, grind =]
theorem bassEulerCdf_zero (p q h : ℝ) : bassEulerCdf p q h 0 = 0 :=
  rfl

/-- Definitional recurrence for `Dynamics.bassEulerCdf` at `n + 1`. -/
@[simp, grind =]
theorem bassEulerCdf_succ (p q h : ℝ) (n : ℕ) :
    bassEulerCdf p q h (n + 1) =
      bassEulerCdf p q h n +
        h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) :=
  rfl

/-- Definitional equation for `Dynamics.bassEulerPdf`. -/
theorem bassEulerPdf_def (p q h : ℝ) (n : ℕ) :
    bassEulerPdf p q h n = (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) :=
  rfl

/-- Evaluation formula for `Dynamics.bassEulerPdf`. -/
@[simp, grind =]
theorem bassEulerPdf_apply (p q h : ℝ) (n : ℕ) :
    bassEulerPdf p q h n = (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) :=
  rfl

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, and `h * (p + q) ≤ 1`, the forward-Euler Bass iterates remain
in `[0, 1]`. -/
theorem bassEulerCdf_mem_Icc {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hcfl : h * (p + q) ≤ 1) (n : ℕ) : bassEulerCdf p q h n ∈ Icc 0 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rcases ih with ⟨h0, h1⟩
    rw [bassEulerCdf_succ]
    have hrate_nonneg : 0 ≤ p + q * bassEulerCdf p q h n := by nlinarith
    have hrem_nonneg : 0 ≤ 1 - bassEulerCdf p q h n := sub_nonneg.mpr h1
    have hstep_nonneg : 0 ≤ h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) :=
      mul_nonneg (mul_nonneg hh.le hrate_nonneg) hrem_nonneg
    have hrate_le : p + q * bassEulerCdf p q h n ≤ p + q := by nlinarith
    have hmul_le : h * (p + q * bassEulerCdf p q h n) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hrate_le hh.le).trans hcfl
    have hdiff :
        1 - (bassEulerCdf p q h n +
          h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n)) =
        (1 - bassEulerCdf p q h n) * (1 - h * (p + q * bassEulerCdf p q h n)) := by ring
    have hprod_nonneg :
        0 ≤ (1 - bassEulerCdf p q h n) * (1 - h * (p + q * bassEulerCdf p q h n)) :=
      mul_nonneg hrem_nonneg (sub_nonneg.mpr hmul_le)
    exact ⟨by linarith, by linarith⟩

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, and `h * (p + q) ≤ 1`, the forward-Euler discrete Bass
adoption rate is nonnegative at every step. -/
theorem bassEulerPdf_nonneg {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hcfl : h * (p + q) ≤ 1) (n : ℕ) : 0 ≤ bassEulerPdf p q h n := by
  rcases bassEulerCdf_mem_Icc hp hq hh hcfl n with ⟨h0, h1⟩
  rw [bassEulerPdf_apply]
  exact mul_nonneg (by nlinarith) (sub_nonneg.mpr h1)

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, and `h * (p + q) ≤ 1`, the forward-Euler Bass cumulative
adoption sequence is monotone nondecreasing. -/
theorem monotone_bassEulerCdf {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hcfl : h * (p + q) ≤ 1) : Monotone (bassEulerCdf p q h) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [bassEulerCdf_succ]
  have hpdf : 0 ≤ bassEulerPdf p q h n := bassEulerPdf_nonneg hp hq hh hcfl n
  rw [bassEulerPdf_apply] at hpdf
  have hstep : 0 ≤ h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) := by
    rw [mul_assoc]
    exact mul_nonneg hh.le hpdf
  linarith

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, `h * p < 1`, and `h * (p + q) ≤ 1`, the forward-Euler Bass
iterates remain strictly inside `[0, 1)`. Notice that `h * p < 1` is automatic whenever `q > 0` and
`h * (p + q) ≤ 1`, and is sharp when `q = 0` since `h * p = 1` saturates to `1` in one step. -/
theorem bassEulerCdf_mem_Ico {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hhp : h * p < 1) (hcfl : h * (p + q) ≤ 1) (n : ℕ) : bassEulerCdf p q h n ∈ Ico 0 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rcases ih with ⟨h0, h1⟩
    rw [bassEulerCdf_succ]
    have hrate_pos : 0 < p + q * bassEulerCdf p q h n := by
      have : 0 ≤ q * bassEulerCdf p q h n := mul_nonneg hq h0
      linarith
    have hrem_pos : 0 < 1 - bassEulerCdf p q h n := sub_pos.mpr h1
    have hstep_pos : 0 < h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) :=
      mul_pos (mul_pos hh hrate_pos) hrem_pos
    have hmul_lt : h * (p + q * bassEulerCdf p q h n) < 1 := by
      rcases eq_or_lt_of_le hq with rfl | hqpos
      · simpa using hhp
      · have hrate_lt : p + q * bassEulerCdf p q h n < p + q := by nlinarith
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hrate_lt hh) hcfl
    have hdiff :
        1 - (bassEulerCdf p q h n +
          h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n)) =
        (1 - bassEulerCdf p q h n) * (1 - h * (p + q * bassEulerCdf p q h n)) := by ring
    have hprod_pos :
        0 < (1 - bassEulerCdf p q h n) * (1 - h * (p + q * bassEulerCdf p q h n)) :=
      mul_pos hrem_pos (sub_pos.mpr hmul_lt)
    exact ⟨by linarith, by linarith⟩

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, `h * p < 1`, and `h * (p + q) ≤ 1`, the forward-Euler
discrete Bass adoption rate is strictly positive at every step. -/
theorem bassEulerPdf_pos {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hhp : h * p < 1) (hcfl : h * (p + q) ≤ 1) (n : ℕ) : 0 < bassEulerPdf p q h n := by
  rcases bassEulerCdf_mem_Ico hp hq hh hhp hcfl n with ⟨h0, h1⟩
  rw [bassEulerPdf_apply]
  have hrate_pos : 0 < p + q * bassEulerCdf p q h n := by
    have : 0 ≤ q * bassEulerCdf p q h n := mul_nonneg hq h0
    linarith
  exact mul_pos hrate_pos (sub_pos.mpr h1)

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, `h * p < 1`, and `h * (p + q) ≤ 1`, the forward-Euler Bass
cumulative adoption sequence is strictly increasing. -/
theorem strictMono_bassEulerCdf {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hhp : h * p < 1) (hcfl : h * (p + q) ≤ 1) : StrictMono (bassEulerCdf p q h) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [bassEulerCdf_succ]
  have hpdf : 0 < bassEulerPdf p q h n := bassEulerPdf_pos hp hq hh hhp hcfl n
  rw [bassEulerPdf_apply] at hpdf
  have hstep : 0 < h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) := by
    rw [mul_assoc]
    exact mul_pos hh hpdf
  linarith

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, and `h * (p + q) ≤ 1`, the forward-Euler Bass cumulative
adoption sequence converges to `1`. -/
theorem tendsto_bassEulerCdf {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hcfl : h * (p + q) ≤ 1) : Tendsto (bassEulerCdf p q h) atTop (𝓝 1) := by
  have hmono : Monotone (bassEulerCdf p q h) := monotone_bassEulerCdf hp hq hh hcfl
  have hbdd : BddAbove (range (bassEulerCdf p q h)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (bassEulerCdf_mem_Icc hp hq hh hcfl n).2
  set L : ℝ := ⨆ n, bassEulerCdf p q h n
  have hlim : Tendsto (bassEulerCdf p q h) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL0 : 0 ≤ L := by
    have : bassEulerCdf p q h 0 ≤ L := le_ciSup hbdd 0
    simpa using this
  have hlim_succ : Tendsto (fun n ↦ bassEulerCdf p q h (n + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto
      (fun n ↦ bassEulerCdf p q h n +
        h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n))
      atTop (𝓝 (L + h * (p + q * L) * (1 - L))) :=
    hlim.add
      ((((tendsto_const_nhds.add (hlim.const_mul q)).const_mul h)).mul
        (tendsto_const_nhds.sub hlim))
  have hrec : (fun n ↦ bassEulerCdf p q h (n + 1)) =
      fun n ↦ bassEulerCdf p q h n +
        h * (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n) := by
    funext n
    exact bassEulerCdf_succ p q h n
  rw [← hrec] at hrhs
  have heq : L = L + h * (p + q * L) * (1 - L) := tendsto_nhds_unique hlim_succ hrhs
  have hprod0 : h * (p + q * L) * (1 - L) = 0 := by linarith
  have hrate_pos : 0 < p + q * L := by
    have : 0 ≤ q * L := mul_nonneg hq hL0
    linarith
  have hfac_ne : h * (p + q * L) ≠ 0 := (mul_pos hh hrate_pos).ne'
  have hsub0 : 1 - L = 0 := (mul_eq_zero.mp hprod0).resolve_left hfac_ne
  have hL1 : L = 1 := by linarith
  rwa [hL1] at hlim

/-- Under `0 < p`, `0 ≤ q`, `0 < h`, and `h * (p + q) ≤ 1`, the forward-Euler discrete Bass
adoption rate converges to `0`. -/
theorem tendsto_bassEulerPdf {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (hcfl : h * (p + q) ≤ 1) : Tendsto (bassEulerPdf p q h) atTop (𝓝 0) := by
  have hlim := tendsto_bassEulerCdf hp hq hh hcfl
  have hprod : Tendsto
      (fun n ↦ (p + q * bassEulerCdf p q h n) * (1 - bassEulerCdf p q h n))
      atTop (𝓝 ((p + q * 1) * (1 - 1))) :=
    (tendsto_const_nhds.add (hlim.const_mul q)).mul (tendsto_const_nhds.sub hlim)
  simpa only [sub_self, mul_zero] using hprod.congr fun n ↦ (bassEulerPdf_apply p q h n).symm

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: at `(p, q) = (1 / 50, 2 / 5)`, the Bass peak adoption time is strictly
positive. -/
theorem bassPeakTime_pos_witness : 0 < bassPeakTime (1 / 50) (2 / 5) :=
  (bassPeakTime_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Non-vacuity witness: at `(p, q) = (1 / 50, 2 / 5)`, the peak Bass adoption rate equals
`441 / 4000`. -/
theorem bassPdf_bassPeakTime_witness :
    bassPdf (1 / 50) (2 / 5) (bassPeakTime (1 / 50) (2 / 5)) = 441 / 4000 := by
  rw [bassPdf_bassPeakTime (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity witness: at `(p, q, h) = (1 / 50, 2 / 5, 1)`, the first forward-Euler iterate
equals `1 / 50`. -/
theorem bassEulerCdf_one_witness : bassEulerCdf (1 / 50) (2 / 5) 1 1 = 1 / 50 := by
  simp only [bassEulerCdf_succ, bassEulerCdf_zero]
  norm_num

/-- Non-vacuity witness: at `(p, q, h) = (1 / 50, 2 / 5, 1)`, the first forward-Euler discrete
adoption rate equals `343 / 12500`. -/
theorem bassEulerPdf_one_witness : bassEulerPdf (1 / 50) (2 / 5) 1 1 = 343 / 12500 := by
  simp only [bassEulerPdf_apply, bassEulerCdf_one_witness]
  norm_num

/-- Sharpness witness for the step-size condition `h * (p + q) ≤ 1`: at `(p, q, h) = (1, 1, 2)`,
the first forward-Euler iterate overshoots `1`. -/
theorem one_lt_bassEulerCdf_sharpness : 1 < bassEulerCdf 1 1 2 1 := by
  simp only [bassEulerCdf_succ, bassEulerCdf_zero]
  norm_num

/-- Boundary-saturation witness for the strict condition `h * p < 1`: at `(p, q, h) = (1, 0, 1)`,
we have `h * (p + q) = 1` with `q = 0`, and the forward-Euler iterate reaches `1` in one step. -/
theorem bassEulerCdf_one_boundary_saturation : bassEulerCdf 1 0 1 1 = 1 := by
  simp only [bassEulerCdf_succ, bassEulerCdf_zero]
  norm_num

end Dynamics
