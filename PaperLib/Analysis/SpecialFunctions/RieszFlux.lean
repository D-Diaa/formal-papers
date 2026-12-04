module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.RieszMellin

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Riesz–Fickian Fractional Flux, Partition Moment Rules, and Symmetric Beta-Kernel Identity

Develops right-sided Riemann–Liouville fractional power rules, finite-partition subinterval
decompositions, exact affine-interpolation fractional and exponential moment integrals, the
two-sided weighted Riesz–Fickian fractional flux operator, and the exact quadratic evaluation of
the symmetric Beta-kernel fractional integral $(I_{0^+}^{2 - \alpha} + I_{1^-}^{2 - \alpha})
(t \mapsto t^{\alpha / 2} (1 - t)^{\alpha / 2})$ on $(0, 1)$ for $1 < \alpha < 2$.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegrableRight_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegrableRight_of_continuousOn`,
  `MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow_lt`,
  `MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow_of_le`,
  `MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow_of_nonneg`,
  `MeasureTheory.riemannLiouvilleIntegralRight_const_of_le`: right-sided Riemann–Liouville
  integrability criteria and power/constant rules via reflection symmetry.
- `MeasureTheory.riemannLiouvilleIntegral_eq_finset_sum_intervalIntegral`,
  `MeasureTheory.riemannLiouvilleIntegralRight_eq_finset_sum_intervalIntegral`: exact
  decompositions of left- and right-sided Riemann–Liouville integrals across any monotone
  partition `p : Fin (k + 1) → ℝ`.
- `MeasureTheory.integral_leftKernel_mul_sub_div`,
  `MeasureTheory.integral_leftKernel_mul_sub_div_right`,
  `MeasureTheory.integral_rightKernel_mul_sub_div`,
  `MeasureTheory.integral_rightKernel_mul_sub_div_right`,
  `MeasureTheory.integral_leftKernel_mul_affine`,
  `MeasureTheory.integral_rightKernel_mul_affine`: exact closed-form fractional moment integrals
  against affine hat functions on $[c, d]$ (including diagonal endpoints).
- `MeasureTheory.integral_exp_left_mul_affine`,
  `MeasureTheory.integral_exp_right_mul_affine`: exact closed-form exponential moment integrals
  against affine functions on $[c, d]$.
- `MeasureTheory.rieszFickianFlux`, `MeasureTheory.rieszFickianFlux_def`,
  `MeasureTheory.rieszFickianFlux_eq_derivOrder`, `MeasureTheory.rieszFickianFlux_reflection`,
  `MeasureTheory.rieszFickianFlux_midpoint_eq_zero`: two-sided weighted Riesz–Fickian flux
  operator, linearity, and spatial reflection symmetry.
- `MeasureTheory.riemannLiouvilleIntegral_add_right_symm_rpow`,
  `MeasureTheory.deriv_riemannLiouvilleIntegral_add_right_symm_rpow`,
  `MeasureTheory.rieszFickianFlux_symm_rpow`: exact quadratic formula and linear derivative for
  $(I_{0^+}^{2 - \alpha} + I_{1^-}^{2 - \alpha})(t \mapsto t^{\alpha / 2} (1 - t)^{\alpha / 2})$
  on $(0, 1)$, proved via Möbius change of variables, geometric-series Beta integration, and
  Euler Gamma reflection.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Right-Sided Riemann–Liouville Power Rules and Partition Splitting -/

section RightPowerAndPartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\alpha > 0$ and $\beta > -1$, $t \mapsto (b - t)^\beta$ is right-sided
Riemann–Liouville integrable of order $\alpha$ anchored at $b$ at every $x \in \mathbb{R}$. -/
theorem riemannLiouvilleIntegrableRight_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) (b x : ℝ) :
    RiemannLiouvilleIntegrableRight α b (fun t : ℝ ↦ (b - t) ^ β) x := by
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 b _ x]
  simpa [zero_add, sub_sub_cancel, sub_zero] using
    riemannLiouvilleIntegrable_sub_rpow hα hβ 0 (b - x)

/-- For $\alpha > 0$, every function $f : \mathbb{R} \to E$ continuous on $[x, b]$ satisfies
`RiemannLiouvilleIntegrableRight α b f x`. -/
theorem riemannLiouvilleIntegrableRight_of_continuousOn {α b x : ℝ} {f : ℝ → E} (hα : 0 < α)
    (hf : ContinuousOn f (Icc x b)) : RiemannLiouvilleIntegrableRight α b f x := by
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 b f x]
  refine ContinuousOn.riemannLiouvilleIntegrable hα ?_
  refine hf.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Euler Beta power rule for the right-sided Riemann–Liouville fractional integral:
for $\alpha > 0$, $\beta > -1$, and $x < b$,
$(I_{b^-}^\alpha (t \mapsto (b - t)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (b - x)^{\alpha + \beta}$. -/
theorem riemannLiouvilleIntegralRight_sub_rpow_lt {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hxb : x < b) :
    riemannLiouvilleIntegralRight α b (fun t : ℝ ↦ (b - t) ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * (b - x) ^ (α + β) := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b (fun t : ℝ ↦ (b - t) ^ β) x]
  have hcongr : riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (b - (0 + b - s)) ^ β) (0 + b - x) =
      riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ β) (b - x) := by
    rw [show (0 : ℝ) + b - x = b - x by ring]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ by rw [show b - (0 + b - s) = s - 0 by ring]
  rw [hcongr, riemannLiouvilleIntegral_sub_rpow hα hβ (sub_pos.mpr hxb), sub_zero]

/-- Non-strict endpoint form of `riemannLiouvilleIntegralRight_sub_rpow_lt` for $x \le b$ when
$\alpha + \beta \ne 0$. -/
theorem riemannLiouvilleIntegralRight_sub_rpow_of_le {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hαβ : α + β ≠ 0) (hxb : x ≤ b) :
    riemannLiouvilleIntegralRight α b (fun t : ℝ ↦ (b - t) ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * (b - x) ^ (α + β) := by
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · simp [Real.zero_rpow hαβ]
  · exact riemannLiouvilleIntegralRight_sub_rpow_lt hα hβ hlt

/-- Non-strict endpoint form of `riemannLiouvilleIntegralRight_sub_rpow_lt` for $x \le b$ and
$\beta \ge 0$. -/
theorem riemannLiouvilleIntegralRight_sub_rpow_of_nonneg {α β b x : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hxb : x ≤ b) :
    riemannLiouvilleIntegralRight α b (fun t : ℝ ↦ (b - t) ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) * (b - x) ^ (α + β) :=
  riemannLiouvilleIntegralRight_sub_rpow_of_le hα (by linarith) (by linarith) hxb

/-- On a real Banach space $E$, for $\alpha > 0$, $x \le b$, and $c \in E$,
$(I_{b^-}^\alpha (t \mapsto c))(x) = \frac{(b - x)^\alpha}{\Gamma(\alpha + 1)} c$. -/
theorem riemannLiouvilleIntegralRight_const_of_le [CompleteSpace E] {α b x : ℝ}
    (hα : 0 < α) (hxb : x ≤ b) (c : E) :
    riemannLiouvilleIntegralRight α b (fun _ ↦ c) x =
      ((b - x) ^ α / Real.Gamma (α + 1)) • c := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b (fun _ ↦ c) x,
    riemannLiouvilleIntegral_const hα (by linarith : (0 : ℝ) ≤ 0 + b - x) c,
    show (0 : ℝ) + b - x - 0 = b - x by ring]

private lemma intervalIntegral_eq_finset_sum_of_monotone {k : ℕ} (g : ℝ → E)
    {p : Fin (k + 1) → ℝ} (hp : Monotone p) (hg : IntegrableOn g (Ioo (p 0) (p (Fin.last k)))) :
    ∫ t in p 0..p (Fin.last k), g t = ∑ i : Fin k, ∫ t in p i.castSucc..p i.succ, g t := by
  let q : ℕ → ℝ := fun j ↦ p ⟨min j k, Nat.lt_succ_of_le (min_le_right j k)⟩
  have hint : ∀ j < k, IntervalIntegrable g volume (q j) (q (j + 1)) := fun j hj ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hp (Fin.mk_le_mk.mpr (by omega)))).mpr
      (hg.mono_set (Ioo_subset_Ioo (hp (Fin.zero_le _)) (hp (Fin.le_last _))))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hq0 : q 0 = p 0 := by simp [q]
  have hqk : q k = p (Fin.last k) := by dsimp [q]; congr 1; exact Fin.ext (min_self k)
  rw [← hq0, ← hqk, ← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (⟨min i.1 k, Nat.lt_succ_of_le (min_le_right i.1 k)⟩ : Fin (k + 1)) = i.castSucc :=
    Fin.ext (min_eq_left i.2.le)
  have h2 : (⟨min (i.1 + 1) k, Nat.lt_succ_of_le (min_le_right (i.1 + 1) k)⟩ : Fin (k + 1)) =
      i.succ := Fin.ext (min_eq_left i.2)
  dsimp [q]; rw [h1, h2]

/-- Exact decomposition of `riemannLiouvilleIntegral α a f x` across any monotone partition
$p : \mathrm{Fin}(k + 1) \to \mathbb{R}$ with $p(0) = a$ and $p(k) = x$. -/
theorem riemannLiouvilleIntegral_eq_finset_sum_intervalIntegral
    {k : ℕ} {α a x : ℝ} {f : ℝ → E} {p : Fin (k + 1) → ℝ}
    (hp : Monotone p) (hp0 : p 0 = a) (hpk : p (Fin.last k) = x)
    (hf : RiemannLiouvilleIntegrable α a f x) :
    riemannLiouvilleIntegral α a f x =
      ∑ i : Fin k, ∫ t in p i.castSucc..p i.succ, ((x - t) ^ (α - 1) / Real.Gamma α) • f t := by
  let g : ℝ → E := fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • f t
  have hax : a ≤ x := hp0 ▸ hpk ▸ hp (Fin.zero_le (Fin.last k))
  have hg : IntegrableOn g (Ioo (p 0) (p (Fin.last k))) := by rw [hp0, hpk]; exact hf
  have hmain := intervalIntegral_eq_finset_sum_of_monotone g hp hg; rw [hp0, hpk] at hmain
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hax]
  exact hmain

/-- Exact decomposition of `riemannLiouvilleIntegralRight α b f x` across any monotone partition
$p : \mathrm{Fin}(k + 1) \to \mathbb{R}$ with $p(0) = x$ and $p(k) = b$. -/
theorem riemannLiouvilleIntegralRight_eq_finset_sum_intervalIntegral
    {k : ℕ} {α b x : ℝ} {f : ℝ → E} {p : Fin (k + 1) → ℝ}
    (hp : Monotone p) (hp0 : p 0 = x) (hpk : p (Fin.last k) = b)
    (hf : RiemannLiouvilleIntegrableRight α b f x) :
    riemannLiouvilleIntegralRight α b f x =
      ∑ i : Fin k, ∫ t in p i.castSucc..p i.succ, ((t - x) ^ (α - 1) / Real.Gamma α) • f t := by
  let g : ℝ → E := fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t
  have hxb : x ≤ b := hp0 ▸ hpk ▸ hp (Fin.zero_le (Fin.last k))
  rw [riemannLiouvilleIntegrableRight_iff] at hf
  have hg : IntegrableOn g (Ioo (p 0) (p (Fin.last k))) := by rw [hp0, hpk]; exact hf
  have hmain := intervalIntegral_eq_finset_sum_of_monotone g hp hg; rw [hp0, hpk] at hmain
  rw [riemannLiouvilleIntegralRight_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hxb]
  exact hmain

end RightPowerAndPartition

/-! ### Subinterval Affine-Interpolation Fractional and Exponential Moment Integrals -/

section SubintervalMoments

private lemma intervalIntegrable_sub_rpow_Icc {γ c d x : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ γ) volume c d := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume (x - d) (x - c) :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  simpa [sub_sub_cancel] using (h0.comp_sub_left x).symm

private lemma integral_sub_rpow_Icc {γ c d x : ℝ} (hγ : -1 < γ) :
    ∫ t in c..d, (x - t) ^ γ = ((x - c) ^ (γ + 1) - (x - d) ^ (γ + 1)) / (γ + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ γ) x, integral_rpow (Or.inl hγ)]

private lemma intervalIntegrable_rpow_sub_Icc {γ c d x : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ γ) volume c d := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume (c - x) (d - x) :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  simpa [sub_sub_cancel] using h0.comp_sub_right x

private lemma mul_rpow_self_of_nonneg {u β : ℝ} (hu : 0 ≤ u) (hβ : 0 < β) :
    u * u ^ β = u ^ (β + 1) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_add_one hpos.ne' β, mul_comm]

/-- Exact closed-form left-kernel fractional moment against the left affine hat weight
$(d - t) / (d - c)$ on $[c, d]$ for $\beta > 0$ and $c < d \le x$ (including $d = x$). -/
theorem integral_leftKernel_mul_sub_div {β c d x : ℝ}
    (hβ : 0 < β) (hcd : c < d) (hdx : d ≤ x) :
    ∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c)) =
      (x - c) ^ β / Real.Gamma (β + 1) -
        ((x - c) ^ (β + 1) - (x - d) ^ (β + 1)) / (Real.Gamma (β + 2) * (d - c)) := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hxc : 0 < x - c := by linarith
  have hxd : 0 ≤ x - d := sub_nonneg.mpr hdx
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβ1 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ.ne'
  have hGβ2 : Real.Gamma (β + 2) = (β + 1) * Real.Gamma (β + 1) := by
    rw [show β + 2 = (β + 1) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
  let K : ℝ := 1 / (Real.Gamma β * (d - c))
  have h1 : IntervalIntegrable (fun t : ℝ ↦ K * (x - t) ^ β) volume c d :=
    (intervalIntegrable_sub_rpow_Icc (by linarith)).const_mul K
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (K * (x - d)) * (x - t) ^ (β - 1)) volume c d :=
    (intervalIntegrable_sub_rpow_Icc (by linarith)).const_mul (K * (x - d))
  have hcongr : (∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c))) =
      ∫ t in c..d, (K * (x - t) ^ β - (K * (x - d)) * (x - t) ^ (β - 1)) := by
    rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hxt : 0 < x - t := by linarith [ht.2, hdx]
    have hpow : (x - t) ^ (β - 1) * (x - t) = (x - t) ^ β := by
      rw [← Real.rpow_add_one hxt.ne' (β - 1), sub_add_cancel]
    have hdt : d - t = (x - t) - (x - d) := by ring
    dsimp only [K]
    rw [div_mul_div_comm, one_div_mul_eq_div, one_div_mul_eq_div, hdt, mul_sub, hpow, sub_div]
    ring
  rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sub_rpow_Icc (by linarith : -1 < β),
    integral_sub_rpow_Icc (by linarith : -1 < β - 1), sub_add_cancel]
  have hpow_xc : (x - c) * (x - c) ^ β = (x - c) ^ (β + 1) := mul_rpow_self_of_nonneg hxc.le hβ
  have hpow_xd : (x - d) * (x - d) ^ β = (x - d) ^ (β + 1) := mul_rpow_self_of_nonneg hxd hβ
  rw [hGβ2, hGβ1]
  dsimp only [K]
  have hD1 : Real.Gamma β * (d - c) ≠ 0 := by positivity
  have hD2 : β + 1 ≠ 0 := by positivity
  have hD3 : β ≠ 0 := by positivity
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_div, div_mul_div_comm,
    div_sub_div _ _ (mul_ne_zero hD2 hD1) (mul_ne_zero hD1 hD3),
    div_sub_div _ _ (mul_ne_zero hD3 hGβ.ne')
      (mul_ne_zero (mul_ne_zero hD2 (mul_ne_zero hD3 hGβ.ne')) hdc.ne'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hD2 hD1) (mul_ne_zero hD1 hD3))
      (mul_ne_zero (mul_ne_zero hD3 hGβ.ne')
        (mul_ne_zero (mul_ne_zero hD2 (mul_ne_zero hD3 hGβ.ne')) hdc.ne')),
    ← hpow_xc, ← hpow_xd]
  ring

/-- Exact closed-form left-kernel fractional moment against the right affine hat weight
$(t - c) / (d - c)$ on $[c, d]$ for $\beta > 0$ and $c < d \le x$ (including $d = x$). -/
theorem integral_leftKernel_mul_sub_div_right {β c d x : ℝ}
    (hβ : 0 < β) (hcd : c < d) (hdx : d ≤ x) :
    ∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)) =
      ((x - c) ^ (β + 1) - (x - d) ^ (β + 1)) / (Real.Gamma (β + 2) * (d - c)) -
        (x - d) ^ β / Real.Gamma (β + 1) := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβ1 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ.ne'
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (Real.Gamma β)⁻¹ * (x - t) ^ (β - 1)) volume c d :=
    (intervalIntegrable_sub_rpow_Icc (by linarith)).const_mul _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c))) volume c d :=
    ((intervalIntegrable_sub_rpow_Icc (by linarith)).div_const _).mul_continuousOn (by fun_prop)
  have hsplit : (∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c))) =
      (∫ t in c..d, (Real.Gamma β)⁻¹ * (x - t) ^ (β - 1)) -
        ∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : (t - c) / (d - c) = 1 - (d - t) / (d - c) := by
      rw [← div_self hdc.ne', ← sub_div]; congr 1; ring
    rw [h1]; ring
  rw [hsplit, intervalIntegral.integral_const_mul, integral_sub_rpow_Icc (by linarith : -1 < β - 1),
    sub_add_cancel, integral_leftKernel_mul_sub_div hβ hcd hdx, hGβ1]
  have hGβ2_pos : 0 < Real.Gamma (β + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hD : β * Real.Gamma β ≠ 0 := by positivity
  have hD2 : Real.Gamma (β + 2) * (d - c) ≠ 0 := by positivity
  rw [← one_div (Real.Gamma β), div_mul_div_comm, one_mul, mul_comm (Real.Gamma β) β]
  have hsub : (x - c) ^ β / (β * Real.Gamma β) -
      ((x - c) ^ (β + 1) - (x - d) ^ (β + 1)) / (Real.Gamma (β + 2) * (d - c)) =
      ((x - c) ^ β * (Real.Gamma (β + 2) * (d - c)) -
        ((x - c) ^ (β + 1) - (x - d) ^ (β + 1)) * (β * Real.Gamma β)) /
        (β * Real.Gamma β * (Real.Gamma (β + 2) * (d - c))) := by
    rw [div_sub_div _ _ hD hD2, mul_comm (β * Real.Gamma β)]
  rw [hsub, div_sub_div _ _ hD (mul_ne_zero hD hD2), div_sub_div _ _ hD2 hD,
    div_eq_div_iff (mul_ne_zero hD (mul_ne_zero hD hD2)) (mul_ne_zero hD2 hD)]
  ring

private lemma intervalIntegral_neg_comp_neg (f : ℝ → ℝ) (c d : ℝ) :
    ∫ s in (-d)..(-c), f s = ∫ s in c..d, f (-s) := by
  have h := intervalIntegral.integral_comp_neg (fun s ↦ f (-s)) (a := -d) (b := -c)
  have hL : (∫ s in (-d)..(-c), f (- -s)) = ∫ s in (-d)..(-c), f s :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [neg_neg s]
  have hR : (∫ s in (-(-c))..(-(-d)), f (-s)) = ∫ s in c..d, f (-s) := by congr 1 <;> ring
  rw [← hL, h, hR]

/-- Exact closed-form right-kernel fractional moment against the left affine hat weight
$(d - t) / (d - c)$ on $[c, d]$ for $\beta > 0$ and $x \le c < d$ (including $c = x$). -/
theorem integral_rightKernel_mul_sub_div {β c d x : ℝ}
    (hβ : 0 < β) (hxc : x ≤ c) (hcd : c < d) :
    ∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c)) =
      ((d - x) ^ (β + 1) - (c - x) ^ (β + 1)) / (Real.Gamma (β + 2) * (d - c)) -
        (c - x) ^ β / Real.Gamma (β + 1) := by
  let f : ℝ → ℝ := fun s ↦ ((-x - s) ^ (β - 1) / Real.Gamma β) * ((s - (-d)) / (-c - (-d)))
  have hcongr : (∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c))) =
      ∫ s in (-d)..(-c), f s := by
    rw [intervalIntegral_neg_comp_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f]
    rw [show -x - -t = t - x by ring, show -t - -d = d - t by ring, show -c - -d = d - c by ring]
  rw [hcongr]; dsimp only [f]
  rw [integral_leftKernel_mul_sub_div_right hβ (by linarith) (by linarith),
    show -x - -d = d - x by ring, show -x - -c = c - x by ring, show -c - -d = d - c by ring]

/-- Exact closed-form right-kernel fractional moment against the right affine hat weight
$(t - c) / (d - c)$ on $[c, d]$ for $\beta > 0$ and $x \le c < d$ (including $c = x$). -/
theorem integral_rightKernel_mul_sub_div_right {β c d x : ℝ}
    (hβ : 0 < β) (hxc : x ≤ c) (hcd : c < d) :
    ∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)) =
      (d - x) ^ β / Real.Gamma (β + 1) -
        ((d - x) ^ (β + 1) - (c - x) ^ (β + 1)) / (Real.Gamma (β + 2) * (d - c)) := by
  let f : ℝ → ℝ := fun s ↦ ((-x - s) ^ (β - 1) / Real.Gamma β) * ((-c - s) / (-c - (-d)))
  have hcongr : (∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c))) =
      ∫ s in (-d)..(-c), f s := by
    rw [intervalIntegral_neg_comp_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f]
    rw [show -x - -t = t - x by ring, show -c - -t = t - c by ring, show -c - -d = d - c by ring]
  rw [hcongr]; dsimp only [f]
  rw [integral_leftKernel_mul_sub_div hβ (by linarith) (by linarith),
    show -x - -d = d - x by ring, show -x - -c = c - x by ring, show -c - -d = d - c by ring]

/-- Exact closed-form left-kernel fractional moment against an affine interpolant
$(d - t)/(d - c) \cdot u_0 + (t - c)/(d - c) \cdot u_1$ on $[c, d]$ for $\beta > 0$ and
$c < d \le x$. -/
theorem integral_leftKernel_mul_affine {β c d x : ℝ}
    (hβ : 0 < β) (hcd : c < d) (hdx : d ≤ x) (u0 u1 : ℝ) :
    ∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1) =
      (u0 * (x - c) ^ β - u1 * (x - d) ^ β) / Real.Gamma (β + 1) +
        (u1 - u0) * ((x - c) ^ (β + 1) - (x - d) ^ (β + 1)) /
          (Real.Gamma (β + 2) * (d - c)) := by
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ u0 * (((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c)))) volume c d :=
    (((intervalIntegrable_sub_rpow_Icc (by linarith)).div_const _).mul_continuousOn
      (by fun_prop)).const_mul u0
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ u1 * (((x - t) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)))) volume c d :=
    (((intervalIntegrable_sub_rpow_Icc (by linarith)).div_const _).mul_continuousOn
      (by fun_prop)).const_mul u1
  have hcongr : (∫ t in c..d, ((x - t) ^ (β - 1) / Real.Gamma β) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1)) =
      ∫ t in c..d, (u0 * (((x - t) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c))) +
        u1 * (((x - t) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)))) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_leftKernel_mul_sub_div hβ hcd hdx,
    integral_leftKernel_mul_sub_div_right hβ hcd hdx]
  ring

/-- Exact closed-form right-kernel fractional moment against an affine interpolant
$(d - t)/(d - c) \cdot u_0 + (t - c)/(d - c) \cdot u_1$ on $[c, d]$ for $\beta > 0$ and
$x \le c < d$. -/
theorem integral_rightKernel_mul_affine {β c d x : ℝ}
    (hβ : 0 < β) (hxc : x ≤ c) (hcd : c < d) (u0 u1 : ℝ) :
    ∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1) =
      (u1 * (d - x) ^ β - u0 * (c - x) ^ β) / Real.Gamma (β + 1) +
        (u0 - u1) * ((d - x) ^ (β + 1) - (c - x) ^ (β + 1)) /
          (Real.Gamma (β + 2) * (d - c)) := by
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ u0 * (((t - x) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c)))) volume c d :=
    (((intervalIntegrable_rpow_sub_Icc (by linarith)).div_const _).mul_continuousOn
      (by fun_prop)).const_mul u0
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ u1 * (((t - x) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)))) volume c d :=
    (((intervalIntegrable_rpow_sub_Icc (by linarith)).div_const _).mul_continuousOn
      (by fun_prop)).const_mul u1
  have hcongr : (∫ t in c..d, ((t - x) ^ (β - 1) / Real.Gamma β) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1)) =
      ∫ t in c..d, (u0 * (((t - x) ^ (β - 1) / Real.Gamma β) * ((d - t) / (d - c))) +
        u1 * (((t - x) ^ (β - 1) / Real.Gamma β) * ((t - c) / (d - c)))) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rightKernel_mul_sub_div hβ hxc hcd,
    integral_rightKernel_mul_sub_div_right hβ hxc hcd]
  ring

/-- Exact closed-form left-sided exponential moment against an affine interpolant on $[c, d]$ for
$\lambda > 0$, $c < d$, and $x \in \mathbb{R}$. -/
theorem integral_exp_left_mul_affine {lam c d x : ℝ}
    (hlam : 0 < lam) (hcd : c < d) (u0 u1 : ℝ) :
    ∫ t in c..d, Real.exp (-lam * (x - t)) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1) =
      (Real.exp (-lam * (x - d)) * u1 - Real.exp (-lam * (x - c)) * u0) / lam -
        (u1 - u0) * (Real.exp (-lam * (x - d)) - Real.exp (-lam * (x - c))) /
          (lam ^ 2 * (d - c)) := by
  have hdc : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  let ell : ℝ → ℝ := fun t ↦ (d - t) / (d - c) * u0 + (t - c) / (d - c) * u1
  let F : ℝ → ℝ := fun t ↦
    Real.exp (-lam * (x - t)) * (ell t / lam - (u1 - u0) / (lam ^ 2 * (d - c)))
  have hF : ∀ t ∈ uIcc c d, HasDerivAt F (Real.exp (-lam * (x - t)) * ell t) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (x - s)))
        (Real.exp (-lam * (x - t)) * lam) t :=
      (((hasDerivAt_id' t).const_sub x).const_mul (-lam)).congr_deriv (by ring) |>.exp
    have hell : HasDerivAt ell ((u1 - u0) / (d - c)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (d - s) / (d - c) * u0) (-u0 / (d - c)) t :=
        ((((hasDerivAt_id' t).const_sub d).div_const (d - c)).mul_const u0).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - c) / (d - c) * u1) (u1 / (d - c)) t :=
        ((((hasDerivAt_id' t).sub_const c).div_const (d - c)).mul_const u1).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have hfac : HasDerivAt (fun s : ℝ ↦ ell s / lam - (u1 - u0) / (lam ^ 2 * (d - c)))
        ((u1 - u0) / (d - c) / lam) t := (hell.div_const lam).sub_const _
    refine (hexp.mul hfac).congr_deriv ?_
    have hkill : lam * ((u1 - u0) / (lam ^ 2 * (d - c))) = (u1 - u0) / (d - c) / lam := by
      rw [mul_div_assoc', sq, mul_assoc lam lam (d - c),
        mul_div_mul_left _ _ hlam.ne', div_div, mul_comm lam (d - c)]
    rw [mul_sub, mul_assoc, mul_div_cancel₀ _ hlam.ne',
      mul_assoc (Real.exp (-lam * (x - t))) lam, hkill]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * (x - t)) * ell t) volume c d :=
    Continuous.intervalIntegrable (by fun_prop) c d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hell_c : ell c = u0 := by simp [ell, hdc]
  have hell_d : ell d = u1 := by simp [ell, hdc]
  dsimp only [F]; rw [hell_c, hell_d]; ring

/-- Exact closed-form right-sided exponential moment against an affine interpolant on $[c, d]$ for
$\lambda > 0$, $c < d$, and $x \in \mathbb{R}$. -/
theorem integral_exp_right_mul_affine {lam c d x : ℝ}
    (hlam : 0 < lam) (hcd : c < d) (u0 u1 : ℝ) :
    ∫ t in c..d, Real.exp (-lam * (t - x)) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1) =
      (Real.exp (-lam * (c - x)) * u0 - Real.exp (-lam * (d - x)) * u1) / lam +
        (u1 - u0) * (Real.exp (-lam * (c - x)) - Real.exp (-lam * (d - x))) /
          (lam ^ 2 * (d - c)) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-lam * (-x - s)) *
    ((-c - s) / (-c - (-d)) * u1 + (s - (-d)) / (-c - (-d)) * u0)
  have hcongr : (∫ t in c..d, Real.exp (-lam * (t - x)) *
        ((d - t) / (d - c) * u0 + (t - c) / (d - c) * u1)) =
      ∫ s in (-d)..(-c), f s := by
    rw [intervalIntegral_neg_comp_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f]
    rw [show -x - -t = t - x by ring, show -c - -t = t - c by ring,
      show -t - -d = d - t by ring, show -c - -d = d - c by ring]; ring
  rw [hcongr]; dsimp only [f]
  rw [integral_exp_left_mul_affine hlam (by linarith) u1 u0,
    show -x - -c = c - x by ring, show -x - -d = d - x by ring, show -c - -d = d - c by ring]
  ring

end SubintervalMoments

/-! ### Two-Sided Weighted Riesz–Fickian Flux Operator -/

section RieszFickianFlux

/-- Two-sided weighted Riesz–Fickian fractional flux operator of order $\alpha \in (1, 2)$ on
$[a, b]$ with skewness weight $\gamma \in \mathbb{R}$ and left/right diffusivities $K_L, K_R$:
$\mathcal{J}_{\alpha, \gamma}^{a, b}[K_L, K_R; u](x) =
\gamma K_L(x) \frac{\mathrm{d}}{\mathrm{d}x}(I_{a^+}^{2 - \alpha} u)(x) +
(1 - \gamma) K_R(x) \frac{\mathrm{d}}{\mathrm{d}x}(I_{b^-}^{2 - \alpha} u)(x)$. -/
noncomputable def rieszFickianFlux (α γ a b : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) : ℝ :=
  γ * K_L x * deriv (riemannLiouvilleIntegral (2 - α) a u) x +
    (1 - γ) * K_R x * deriv (riemannLiouvilleIntegralRight (2 - α) b u) x

/-- Definitional unfolding of `MeasureTheory.rieszFickianFlux`. -/
lemma rieszFickianFlux_def (α γ a b : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α γ a b K_L K_R u x =
      γ * K_L x * deriv (riemannLiouvilleIntegral (2 - α) a u) x +
        (1 - γ) * K_R x * deriv (riemannLiouvilleIntegralRight (2 - α) b u) x := rfl

/-- Expression of `rieszFickianFlux` in terms of first-ceiling Riemann–Liouville fractional
derivatives of order $\alpha - 1$. -/
theorem rieszFickianFlux_eq_derivOrder (α γ a b : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α γ a b K_L K_R u x =
      γ * K_L x * riemannLiouvilleDerivOrder 1 (α - 1) a u x -
        (1 - γ) * K_R x * riemannLiouvilleDerivRightOrder 1 (α - 1) b u x := by
  rw [rieszFickianFlux_def, riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivRightOrder_def,
    Nat.cast_one, show (1 : ℝ) - (α - 1) = 2 - α by ring, iteratedDeriv_one, iteratedDeriv_one,
    pow_one, neg_one_smul]
  ring

@[simp, grind =] theorem rieszFickianFlux_zero (α γ a b : ℝ) (K_L K_R : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α γ a b K_L K_R 0 x = 0 := by
  rw [rieszFickianFlux_def,
    show riemannLiouvilleIntegral (2 - α) a (0 : ℝ → ℝ) = 0 from
      funext (riemannLiouvilleIntegral_zero _ _),
    show riemannLiouvilleIntegralRight (2 - α) b (0 : ℝ → ℝ) = 0 from
      funext (riemannLiouvilleIntegralRight_zero _ _)]
  simp

@[simp, grind =] theorem rieszFickianFlux_neg (α γ a b : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α γ a b K_L K_R (-u) x = -rieszFickianFlux α γ a b K_L K_R u x := by
  rw [rieszFickianFlux_def, rieszFickianFlux_def,
    show riemannLiouvilleIntegral (2 - α) a (-u) = -riemannLiouvilleIntegral (2 - α) a u from
      funext (riemannLiouvilleIntegral_neg _ _ _),
    show riemannLiouvilleIntegralRight (2 - α) b (-u) =
      -riemannLiouvilleIntegralRight (2 - α) b u from
      funext (riemannLiouvilleIntegralRight_neg _ _ _),
    deriv.neg, deriv.neg]
  ring

@[simp, grind =] theorem rieszFickianFlux_const_smul (α γ a b c : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α γ a b K_L K_R (c • u) x = c * rieszFickianFlux α γ a b K_L K_R u x := by
  rw [rieszFickianFlux_def, rieszFickianFlux_def,
    show riemannLiouvilleIntegral (2 - α) a (c • u) =
      c • riemannLiouvilleIntegral (2 - α) a u from
      funext (riemannLiouvilleIntegral_const_smul _ _ _ _),
    show riemannLiouvilleIntegralRight (2 - α) b (c • u) =
      c • riemannLiouvilleIntegralRight (2 - α) b u from
      funext (riemannLiouvilleIntegralRight_smul _ _ _ _),
    deriv_const_smul_field, deriv_const_smul_field]
  ring

/-- Additivity of `rieszFickianFlux` in `u` under local fractional integrability and
differentiability at $x$. -/
theorem rieszFickianFlux_add {α γ a b x : ℝ} {K_L K_R u v : ℝ → ℝ}
    (huL : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable (2 - α) a u y)
    (hvL : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable (2 - α) a v y)
    (huR : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight (2 - α) b u y)
    (hvR : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight (2 - α) b v y)
    (hdL_u : DifferentiableAt ℝ (riemannLiouvilleIntegral (2 - α) a u) x)
    (hdL_v : DifferentiableAt ℝ (riemannLiouvilleIntegral (2 - α) a v) x)
    (hdR_u : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (2 - α) b u) x)
    (hdR_v : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (2 - α) b v) x) :
    rieszFickianFlux α γ a b K_L K_R (u + v) x =
      rieszFickianFlux α γ a b K_L K_R u x + rieszFickianFlux α γ a b K_L K_R v x := by
  rw [rieszFickianFlux_def, rieszFickianFlux_def, rieszFickianFlux_def]
  have hevL : riemannLiouvilleIntegral (2 - α) a (u + v) =ᶠ[𝓝 x]
      riemannLiouvilleIntegral (2 - α) a u + riemannLiouvilleIntegral (2 - α) a v := by
    filter_upwards [huL, hvL] with y hyu hyv using riemannLiouvilleIntegral_add hyu hyv
  have hevR : riemannLiouvilleIntegralRight (2 - α) b (u + v) =ᶠ[𝓝 x]
      riemannLiouvilleIntegralRight (2 - α) b u + riemannLiouvilleIntegralRight (2 - α) b v := by
    filter_upwards [huR, hvR] with y hyu hyv using riemannLiouvilleIntegralRight_add hyu hyv
  rw [hevL.deriv_eq, hevR.deriv_eq, deriv_add hdL_u hdL_v, deriv_add hdR_u hdR_v]; ring

/-- Subtractivity of `rieszFickianFlux` in `u` under local fractional integrability and
differentiability at $x$. -/
theorem rieszFickianFlux_sub {α γ a b x : ℝ} {K_L K_R u v : ℝ → ℝ}
    (huL : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable (2 - α) a u y)
    (hvL : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrable (2 - α) a v y)
    (huR : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight (2 - α) b u y)
    (hvR : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight (2 - α) b v y)
    (hdL_u : DifferentiableAt ℝ (riemannLiouvilleIntegral (2 - α) a u) x)
    (hdL_v : DifferentiableAt ℝ (riemannLiouvilleIntegral (2 - α) a v) x)
    (hdR_u : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (2 - α) b u) x)
    (hdR_v : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (2 - α) b v) x) :
    rieszFickianFlux α γ a b K_L K_R (u - v) x =
      rieszFickianFlux α γ a b K_L K_R u x - rieszFickianFlux α γ a b K_L K_R v x := by
  have hvR_neg : ∀ᶠ y in 𝓝 x, RiemannLiouvilleIntegrableRight (2 - α) b (-v) y := by
    filter_upwards [hvR] with y hy
    rw [riemannLiouvilleIntegrableRight_iff] at hy ⊢; simpa [Pi.neg_apply, smul_neg] using hy.neg
  have hdL_neg : DifferentiableAt ℝ (riemannLiouvilleIntegral (2 - α) a (-v)) x := by
    rw [show riemannLiouvilleIntegral (2 - α) a (-v) = -riemannLiouvilleIntegral (2 - α) a v from
      funext (riemannLiouvilleIntegral_neg _ _ _)]
    exact hdL_v.neg
  have hdR_neg : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (2 - α) b (-v)) x := by
    rw [show riemannLiouvilleIntegralRight (2 - α) b (-v) =
        -riemannLiouvilleIntegralRight (2 - α) b v from
      funext (riemannLiouvilleIntegralRight_neg _ _ _)]
    exact hdR_v.neg
  rw [sub_eq_add_neg,
    rieszFickianFlux_add huL (hvL.mono fun _ h ↦ h.neg) huR hvR_neg hdL_u hdL_neg hdR_u hdR_neg,
    rieszFickianFlux_neg, ← sub_eq_add_neg]

private lemma deriv_comp_const_sub_real (g : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y : ℝ ↦ g (c - y)) x = -deriv g (c - x) := by
  simpa [iteratedDeriv_one, pow_one, neg_one_smul] using
    congrFun (iteratedDeriv_comp_const_sub 1 g c) x

/-- Spatial reflection symmetry of `rieszFickianFlux`: reflecting $s \mapsto a + b - s$,
replacing $\gamma$ by $1 - \gamma$, and swapping $(K_L, K_R)$ negates the Riesz–Fickian flux. -/
theorem rieszFickianFlux_reflection (α γ a b : ℝ) (K_L K_R u : ℝ → ℝ) (x : ℝ) :
    rieszFickianFlux α (1 - γ) a b (fun y ↦ K_R (a + b - y)) (fun y ↦ K_L (a + b - y))
        (fun s ↦ u (a + b - s)) (a + b - x) =
      -rieszFickianFlux α γ a b K_L K_R u x := by
  let u' : ℝ → ℝ := fun s ↦ u (a + b - s)
  have hL_eq : riemannLiouvilleIntegral (2 - α) a u' =
      fun y ↦ riemannLiouvilleIntegralRight (2 - α) b u (a + b - y) := by
    ext y; rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) a b u (a + b - y),
      sub_sub_cancel]
  have hR_eq : riemannLiouvilleIntegralRight (2 - α) b u' =
      fun y ↦ riemannLiouvilleIntegral (2 - α) a u (a + b - y) := by
    ext y; rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) a b u' y]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_; dsimp only [u']; rw [sub_sub_cancel]
  rw [rieszFickianFlux_def, rieszFickianFlux_def, hL_eq, hR_eq,
    deriv_comp_const_sub_real (riemannLiouvilleIntegralRight (2 - α) b u) (a + b) (a + b - x),
    deriv_comp_const_sub_real (riemannLiouvilleIntegral (2 - α) a u) (a + b) (a + b - x),
    sub_sub_cancel]; ring

/-- Midpoint vanishing of symmetric Riesz–Fickian flux: when $\gamma = 1/2$,
$K_L((a + b)/2) = K_R((a + b)/2)$, and $u(a + b - s) = u(s)$ for all $s \in \mathbb{R}$, the
flux vanishes at the midpoint $x = (a + b) / 2$. -/
theorem rieszFickianFlux_midpoint_eq_zero {α a b : ℝ} {K_L K_R u : ℝ → ℝ}
    (hK : K_L ((a + b) / 2) = K_R ((a + b) / 2))
    (hu : ∀ s : ℝ, u (a + b - s) = u s) :
    rieszFickianFlux α (1 / 2) a b K_L K_R u ((a + b) / 2) = 0 := by
  have href := rieszFickianFlux_reflection α (1 / 2) a b K_L K_R u ((a + b) / 2)
  have hu' : (fun s : ℝ ↦ u (a + b - s)) = u := funext hu
  have hmid : a + b - (a + b) / 2 = (a + b) / 2 := by ring
  rw [hu', hmid, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at href
  have hcongr : rieszFickianFlux α (1 / 2) a b (fun y ↦ K_R (a + b - y))
        (fun y ↦ K_L (a + b - y)) u ((a + b) / 2) =
      rieszFickianFlux α (1 / 2) a b K_L K_R u ((a + b) / 2) := by
    simp only [rieszFickianFlux_def, hmid, hK]
  linarith

end RieszFickianFlux

/-! ### Symmetric Beta-Kernel Quadratic Identity and Riesz–Fickian Flux Evaluation -/

section SymmetricBetaIdentity

private noncomputable def symmBetaProfile (α t : ℝ) : ℝ := t ^ (α / 2) * (1 - t) ^ (α / 2)

private lemma symmBetaProfile_symm (α t : ℝ) :
    symmBetaProfile α (1 - t) = symmBetaProfile α t := by
  simp only [symmBetaProfile, sub_sub_cancel, mul_comm]

private noncomputable def mobiusRightChart (y v : ℝ) : ℝ :=
  (1 + 2 * y) * (1 + Real.sqrt v) / (2 * (1 + 2 * y * Real.sqrt v))

private noncomputable def mobiusRightChartDeriv (y v : ℝ) : ℝ :=
  (1 - 4 * y ^ 2) / (4 * Real.sqrt v * (1 + 2 * y * Real.sqrt v) ^ 2)

private lemma mobiusRightChart_denom_pos {y v : ℝ}
    (hy1 : -1 / 2 < y) (hy2 : y < 1 / 2) (hv1 : 0 < v) (hv2 : v < 1) :
    0 < 1 + 2 * y * Real.sqrt v := by
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv1
  have hsv1 : Real.sqrt v < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv2)
  have h1 : -(2 * Real.sqrt v) < 4 * y * Real.sqrt v := by nlinarith
  have h2 : 4 * y * Real.sqrt v < 2 * Real.sqrt v := by nlinarith
  linarith

private lemma mobiusRightChart_sub_eq (x s : ℝ) (hden : 1 + 2 * (x - 1 / 2) * s ≠ 0) :
    (1 + 2 * (x - 1 / 2)) * (1 + s) / (2 * (1 + 2 * (x - 1 / 2) * s)) - x =
      4 * x * (1 - x) * s / (2 * (1 + 2 * (x - 1 / 2) * s)) := by
  have h2 : 2 * (1 + 2 * (x - 1 / 2) * s) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [div_sub' h2, div_eq_div_iff h2 h2]; ring

private lemma one_sub_mobiusRightChart_eq (x s : ℝ) (hden : 1 + 2 * (x - 1 / 2) * s ≠ 0) :
    1 - (1 + 2 * (x - 1 / 2)) * (1 + s) / (2 * (1 + 2 * (x - 1 / 2) * s)) =
      2 * (1 - x) * (1 - s) / (2 * (1 + 2 * (x - 1 / 2) * s)) := by
  have h2 : 2 * (1 + 2 * (x - 1 / 2) * s) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [sub_div' h2, div_eq_div_iff h2 h2]; ring

private lemma mobiusRightChart_mem_Ioo {x v : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    mobiusRightChart (x - 1 / 2) v ∈ Ioo x 1 := by
  have hden : 0 < 1 + 2 * (x - 1 / 2) * Real.sqrt v :=
    mobiusRightChart_denom_pos (by linarith [hx.1]) (by linarith [hx.2]) hv.1 hv.2
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv.1
  have hsv1 : Real.sqrt v < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv.2)
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have h1sv : 0 < 1 - Real.sqrt v := sub_pos.mpr hsv1
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
  · dsimp [mobiusRightChart]; rw [mobiusRightChart_sub_eq x (Real.sqrt v) hden.ne']
    have hx0 := hx.1; positivity
  · dsimp [mobiusRightChart]; rw [one_sub_mobiusRightChart_eq x (Real.sqrt v) hden.ne']; positivity

private lemma mobiusRightChart_surjOn {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Ioo x 1 ⊆ mobiusRightChart (x - 1 / 2) '' Ioo 0 1 := by
  intro t ht; set d : ℝ := x * (1 - t) + t * (1 - x)
  have hd : 0 < d := by nlinarith [hx.1, ht.1, ht.2]
  set w : ℝ := (t - x) / d; have hw0 : 0 < w := div_pos (sub_pos.mpr ht.1) hd
  have h1w_eq : 1 - w = 2 * x * (1 - t) / d := by
    dsimp [w, d]; rw [sub_div' hd.ne', div_eq_div_iff hd.ne' hd.ne']; ring
  have h1w : 0 < 1 - w := by
    rw [h1w_eq]; have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have hx0 := hx.1; positivity
  have hw1 : w < 1 := sub_pos.mp h1w
  refine ⟨w ^ 2, ⟨sq_pos_of_pos hw0, by nlinarith⟩, ?_⟩
  dsimp [mobiusRightChart]; rw [Real.sqrt_sq hw0.le]; dsimp [w, d]
  have hden_eq : 1 + 2 * (x - 1 / 2) * ((t - x) / (x * (1 - t) + t * (1 - x))) =
      2 * x * (1 - x) / (x * (1 - t) + t * (1 - x)) := by
    rw [mul_div_assoc', one_add_div hd.ne', div_eq_div_iff hd.ne' hd.ne']; ring
  have h1 : (1 + 2 * (x - 1 / 2)) * (1 + (t - x) / (x * (1 - t) + t * (1 - x))) =
      4 * x * t * (1 - x) / (x * (1 - t) + t * (1 - x)) := by
    rw [one_add_div hd.ne', mul_div_assoc', div_eq_div_iff hd.ne' hd.ne']; ring
  have hx0 := hx.1.ne'; have h1x := (sub_pos.mpr hx.2).ne'
  rw [h1, hden_eq, mul_div_assoc', div_div_div_cancel_right₀ hd.ne', div_eq_iff (by positivity)]
  ring

private lemma hasDerivWithinAt_mobiusRightChart {y v : ℝ}
    (hy1 : -1 / 2 < y) (hy2 : y < 1 / 2) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (mobiusRightChart y) (mobiusRightChartDeriv y v) (Ioo 0 1) v := by
  have hden : 0 < 1 + 2 * y * Real.sqrt v := mobiusRightChart_denom_pos hy1 hy2 hv.1 hv.2
  have hsv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt v)) v := Real.hasDerivAt_sqrt hv.1.ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 + 2 * y) * (1 + Real.sqrt s))
      ((1 + 2 * y) * (1 / (2 * Real.sqrt v))) v := by
    simpa using ((hasDerivAt_const v (1 : ℝ)).add hsv).const_mul (1 + 2 * y)
  have hden_d : HasDerivAt (fun s : ℝ ↦ 2 * (1 + 2 * y * Real.sqrt s))
      (2 * (2 * y * (1 / (2 * Real.sqrt v)))) v := by
    simpa using ((hasDerivAt_const v (1 : ℝ)).add (hsv.const_mul (2 * y))).const_mul 2
  refine (hnum.div hden_d (by positivity : 2 * (1 + 2 * y * Real.sqrt v) ≠ 0)).congr_deriv
    (?_) |>.hasDerivWithinAt
  dsimp [mobiusRightChartDeriv]; have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv.1).ne'
  have hnum_eq : (1 + 2 * y) * (1 / (2 * Real.sqrt v)) * (2 * (1 + 2 * y * Real.sqrt v)) -
      (1 + 2 * y) * (1 + Real.sqrt v) * (2 * (2 * y * (1 / (2 * Real.sqrt v)))) =
      (1 / (2 * Real.sqrt v)) * (2 * (1 - 4 * y ^ 2)) := by ring
  rw [hnum_eq, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma strictMonoOn_mobiusRightChart {y : ℝ} (hy1 : -1 / 2 < y) (hy2 : y < 1 / 2) :
    StrictMonoOn (mobiusRightChart y) (Ioo 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1) ?_
    (fun v hv ↦ by rw [interior_Ioo] at hv ⊢; exact hasDerivWithinAt_mobiusRightChart hy1 hy2 hv)
    fun v hv ↦ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ ?_
    have hden := mobiusRightChart_denom_pos hy1 hy2 hv.1 hv.2; positivity
  · rw [interior_Ioo] at hv; dsimp [mobiusRightChartDeriv]
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv.1
    have hden : 0 < 1 + 2 * y * Real.sqrt v := mobiusRightChart_denom_pos hy1 hy2 hv.1 hv.2
    have hy2' : 0 < 1 - 4 * y ^ 2 := by nlinarith
    positivity

private lemma riemannLiouvilleIntegralRight_symm_rpow_eq_mobius {α x : ℝ}
    (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma (2 - α) * riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) x =
      ((1 - 4 * (x - 1 / 2) ^ 2) ^ (2 - α / 2) / 8) *
        ∫ v in Ioo (0 : ℝ) 1,
          v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3 := by
  have hy1 : (-1 / 2 : ℝ) < x - 1 / 2 := by linarith [hx.1]
  have hy2_lt : x - 1 / 2 < 1 / 2 := by linarith [hx.2]
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have himg : mobiusRightChart (x - 1 / 2) '' Ioo 0 1 = Ioo x 1 :=
    Subset.antisymm (image_subset_iff.mpr fun v hv ↦ mobiusRightChart_mem_Ioo hx hv)
      (mobiusRightChart_surjOn hx)
  let F : ℝ → ℝ := fun t ↦ (t - x) ^ (1 - α) * symmBetaProfile α t
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v hv ↦ hasDerivWithinAt_mobiusRightChart hy1 hy2_lt hv)
    (strictMonoOn_mobiusRightChart hy1 hy2_lt).injOn F
  rw [himg] at hcov
  have hpull : Real.Gamma (2 - α) * riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) x =
      ∫ t in Ioo x 1, F t := by
    rw [riemannLiouvilleIntegralRight_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    change Real.Gamma (2 - α) * ((t - x) ^ (2 - α - 1) / Real.Gamma (2 - α) *
      symmBetaProfile α t) = (t - x) ^ (1 - α) * symmBetaProfile α t
    rw [show (2 : ℝ) - α - 1 = 1 - α by ring, ← mul_assoc, mul_div_cancel₀ _ hG2α.ne']
  rw [hpull, hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hv0 : 0 < v := hv.1; have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hden : 0 < 1 + 2 * (x - 1 / 2) * Real.sqrt v :=
    mobiusRightChart_denom_pos hy1 hy2_lt hv0 hv.2
  have hy2 : 0 < 1 - 4 * (x - 1 / 2) ^ 2 := by nlinarith
  have hderiv_pos : 0 < mobiusRightChartDeriv (x - 1 / 2) v := by
    dsimp [mobiusRightChartDeriv]; positivity
  have hpsi_sub : mobiusRightChart (x - 1 / 2) v - x =
      (1 - 4 * (x - 1 / 2) ^ 2) * Real.sqrt v / (2 * (1 + 2 * (x - 1 / 2) * Real.sqrt v)) := by
    dsimp [mobiusRightChart]; rw [mobiusRightChart_sub_eq x (Real.sqrt v) hden.ne']; ring
  have hprod_psi : mobiusRightChart (x - 1 / 2) v * (1 - mobiusRightChart (x - 1 / 2) v) =
      (1 - 4 * (x - 1 / 2) ^ 2) * (1 - v) / (4 * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2) := by
    dsimp [mobiusRightChart]; rw [one_sub_mobiusRightChart_eq x (Real.sqrt v) hden.ne']
    have hsqv : (1 + Real.sqrt v) * (1 - Real.sqrt v) = 1 - v := by
      have h := Real.mul_self_sqrt hv0.le; linear_combination -h
    have hD1 : (2 * (1 + 2 * (x - 1 / 2) * Real.sqrt v)) *
        (2 * (1 + 2 * (x - 1 / 2) * Real.sqrt v)) ≠ 0 := by positivity
    have hD2 : 4 * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2 ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hD1 hD2]
    linear_combination
      (1 + 2 * (x - 1 / 2)) * (2 * (1 - x)) * 4 * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2 * hsqv
  have hp1 : (mobiusRightChart (x - 1 / 2) v - x) ^ (1 - α) =
      (1 - 4 * (x - 1 / 2) ^ 2) ^ (1 - α) * Real.sqrt v ^ (1 - α) /
        ((2 : ℝ) ^ (1 - α) * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α)) := by
    rw [hpsi_sub, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hy2.le hsv0.le, Real.mul_rpow (by positivity) hden.le]
  have hp2 : symmBetaProfile α (mobiusRightChart (x - 1 / 2) v) =
      (1 - 4 * (x - 1 / 2) ^ 2) ^ (α / 2) * (1 - v) ^ (α / 2) /
        ((4 : ℝ) ^ (α / 2) * ((1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2) ^ (α / 2)) := by
    have hmem := mobiusRightChart_mem_Ioo hx hv; dsimp [symmBetaProfile]
    rw [← Real.mul_rpow (hx.1.trans hmem.1).le (sub_pos.mpr hmem.2).le, hprod_psi,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hy2.le hv1.le, Real.mul_rpow (by positivity) (by positivity)]
  have h4pow : (4 : ℝ) ^ (α / 2) = (2 : ℝ) ^ α := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]; ring_nf
  have hdenpow : ((1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2) ^ (α / 2) =
      (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden.le]; ring_nf
  have hvpow : Real.sqrt v ^ (1 - α) / Real.sqrt v = v ^ (-α / 2) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hv0.le, ← Real.rpow_mul hv0.le,
      ← Real.rpow_add hv0]
    congr 1; ring
  have hy2pow : (1 - 4 * (x - 1 / 2) ^ 2) ^ (1 - α) * (1 - 4 * (x - 1 / 2) ^ 2) ^ (α / 2) *
      (1 - 4 * (x - 1 / 2) ^ 2) = (1 - 4 * (x - 1 / 2) ^ 2) ^ (2 - α / 2) := by
    have h1 : (1 - 4 * (x - 1 / 2) ^ 2) ^ (1 - α) * (1 - 4 * (x - 1 / 2) ^ 2) ^ (α / 2) *
        (1 - 4 * (x - 1 / 2) ^ 2) ^ (1 : ℝ) = (1 - 4 * (x - 1 / 2) ^ 2) ^ (2 - α / 2) := by
      rw [← Real.rpow_add hy2, ← Real.rpow_add hy2]; congr 1; ring
    simpa [Real.rpow_one] using h1
  have h2pow : ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α) = 2 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one]
  have hdpow : (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α) *
      (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2 =
      (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3 := by
    have h1 : (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α) *
        (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α *
        (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (2 : ℝ) =
        (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (3 : ℝ) := by
      rw [← Real.rpow_add hden, ← Real.rpow_add hden]; congr 1; ring
    simpa [Real.rpow_natCast] using h1
  change |mobiusRightChartDeriv (x - 1 / 2) v| *
      ((mobiusRightChart (x - 1 / 2) v - x) ^ (1 - α) *
        symmBetaProfile α (mobiusRightChart (x - 1 / 2) v)) =
    ((1 - 4 * (x - 1 / 2) ^ 2) ^ (2 - α / 2) / 8) *
      (v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3)
  rw [abs_of_pos hderiv_pos, hp1, hp2, h4pow, hdenpow]; dsimp [mobiusRightChartDeriv]
  have h2_pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
  have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) _
  have hd1_pos : 0 < (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α) := Real.rpow_pos_of_pos hden _
  have hda_pos : 0 < (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α := Real.rpow_pos_of_pos hden _
  have hL :
      ((1 - 4 * (x - 1 / 2) ^ 2) / (4 * Real.sqrt v * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2)) *
        ((1 - 4 * (x - 1 / 2) ^ 2) ^ (1 - α) * Real.sqrt v ^ (1 - α) /
          ((2 : ℝ) ^ (1 - α) * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α)) *
          ((1 - 4 * (x - 1 / 2) ^ 2) ^ (α / 2) * (1 - v) ^ (α / 2) /
            ((2 : ℝ) ^ α * (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α))) =
      (((1 - 4 * (x - 1 / 2) ^ 2) ^ (1 - α) * (1 - 4 * (x - 1 / 2) ^ 2) ^ (α / 2) *
          (1 - 4 * (x - 1 / 2) ^ 2)) / (4 * ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α))) *
        ((Real.sqrt v ^ (1 - α) / Real.sqrt v) * (1 - v) ^ (α / 2) /
          ((1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (1 - α) *
            (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ α *
            (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 2)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
      mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [hL, hy2pow, h2pow, hvpow, hdpow]; norm_num

private lemma integrableOn_symmBeta_mobius_denom {α y : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hy1 : -1 / 2 < y) (hy2 : y < 1 / 2) :
    IntegrableOn
      (fun v : ℝ ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * y * Real.sqrt v) ^ 3)
      (Ioo 0 1) := by
  have hbase : IntegrableOn (fun v : ℝ ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2)) (Ioo 0 1) := by
    have hi := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := 1 - α / 2) (b := 1 + α / 2) (by linarith) (by linarith)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi).congr_fun
      (fun v _ ↦ by simp [show (1 : ℝ) - α / 2 - 1 = -α / 2 by ring]) measurableSet_Ioo
  let δ : ℝ := 1 - 2 * |y|
  have habs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcont : ContinuousOn
      (fun v : ℝ ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * y * Real.sqrt v) ^ 3) (Ioo 0 1) := by
    refine ContinuousOn.div (ContinuousOn.mul
      (continuousOn_id.rpow_const fun v hv ↦ Or.inl hv.1.ne')
      ((continuousOn_const.sub continuousOn_id).rpow_const fun v hv ↦
        Or.inl (sub_pos.mpr hv.2).ne')) ?_ fun v hv ↦ ?_
    · fun_prop
    · exact pow_ne_zero 3 (mobiusRightChart_denom_pos hy1 hy2 hv.1 hv.2).ne'
  refine (hbase.const_mul (δ ^ 3)⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hsv_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hsv_le : Real.sqrt v ≤ 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv.2) |>.le
  have hden_ge : δ ≤ 1 + 2 * y * Real.sqrt v := by
    have h1 : -(2 * |y|) * Real.sqrt v ≤ 2 * y * Real.sqrt v :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le y]) hsv_nn
    have h2 : 2 * |y| * Real.sqrt v ≤ 2 * |y| := mul_le_of_le_one_right (by positivity) hsv_le
    dsimp [δ]; linarith
  have hden_pos : 0 < 1 + 2 * y * Real.sqrt v := hδ.trans_le hden_ge
  have hnum_nn : 0 ≤ v ^ (-α / 2) * (1 - v) ^ (α / 2) :=
    mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (by positivity)), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) hnum_nn

private lemma div_cube_add_div_cube_symm (y s : ℝ)
    (h1 : 0 < 1 + 2 * (-y) * s) (h2 : 0 < 1 + 2 * y * s) :
    1 / (1 + 2 * (-y) * s) ^ 3 + 1 / (1 + 2 * y * s) ^ 3 =
      2 * (1 + 12 * y ^ 2 * s ^ 2) / (1 - 4 * y ^ 2 * s ^ 2) ^ 3 := by
  have h3 : 1 - 4 * y ^ 2 * s ^ 2 = (1 + 2 * y * s) * (1 + 2 * (-y) * s) := by ring
  have hD1 : (1 + 2 * (-y) * s) ^ 3 ≠ 0 := by positivity
  have hD2 : (1 + 2 * y * s) ^ 3 ≠ 0 := by positivity
  have hD3 : (1 - 4 * y ^ 2 * s ^ 2) ^ 3 ≠ 0 := by rw [h3]; positivity
  rw [div_add_div _ _ hD1 hD2, div_eq_div_iff (mul_ne_zero hD1 hD2) hD3]; ring

private lemma riemannLiouvilleIntegral_add_right_symm_rpow_eq_integral {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma (2 - α) * (riemannLiouvilleIntegral (2 - α) 0 (symmBetaProfile α) x +
      riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) x) =
      ((1 - 4 * (x - 1 / 2) ^ 2) ^ (2 - α / 2) / 4) *
        ∫ v in Ioo (0 : ℝ) 1, v ^ (-α / 2) * (1 - v) ^ (α / 2) *
          ((1 + 12 * (x - 1 / 2) ^ 2 * v) / (1 - 4 * (x - 1 / 2) ^ 2 * v) ^ 3) := by
  have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  have hleft : riemannLiouvilleIntegral (2 - α) 0 (symmBetaProfile α) x =
      riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) (1 - x) := by
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 1 (symmBetaProfile α) (1 - x),
      show (0 : ℝ) + 1 - (1 - x) = x by ring]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ by
      rw [show (0 : ℝ) + 1 - s = 1 - s by ring, symmBetaProfile_symm]
  rw [hleft, mul_add, riemannLiouvilleIntegralRight_symm_rpow_eq_mobius hα2 h1x,
    riemannLiouvilleIntegralRight_symm_rpow_eq_mobius hα2 hx]
  have hy1 : (-1 / 2 : ℝ) < x - 1 / 2 := by linarith [hx.1]
  have hy2 : x - 1 / 2 < 1 / 2 := by linarith [hx.2]
  rw [show 1 - x - 1 / 2 = -(x - 1 / 2) by ring, neg_sq]
  have hi1 := integrableOn_symmBeta_mobius_denom hα1 hα2
    (by linarith [hy2] : (-1 / 2 : ℝ) < -(x - 1 / 2)) (by linarith [hy1] : -(x - 1 / 2) < 1 / 2)
  have hi2 := integrableOn_symmBeta_mobius_denom hα1 hα2 hy1 hy2
  rw [← mul_add, ← integral_add hi1 hi2]
  have hcongr : (∫ v in Ioo (0 : ℝ) 1,
        (v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * -(x - 1 / 2) * Real.sqrt v) ^ 3 +
          v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3)) =
      2 * ∫ v in Ioo (0 : ℝ) 1, v ^ (-α / 2) * (1 - v) ^ (α / 2) *
        ((1 + 12 * (x - 1 / 2) ^ 2 * v) / (1 - 4 * (x - 1 / 2) ^ 2 * v) ^ 3) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hd1 := mobiusRightChart_denom_pos (y := -(x - 1 / 2))
      (by linarith [hy2]) (by linarith [hy1]) hv.1 hv.2
    have hd2 := mobiusRightChart_denom_pos hy1 hy2 hv.1 hv.2
    have hsum := div_cube_add_div_cube_symm (x - 1 / 2) (Real.sqrt v) hd1 hd2
    rw [Real.sq_sqrt hv.1.le] at hsum
    have hfac : v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * -(x - 1 / 2) * Real.sqrt v) ^ 3 +
        v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3 =
        (v ^ (-α / 2) * (1 - v) ^ (α / 2)) * (1 / (1 + 2 * -(x - 1 / 2) * Real.sqrt v) ^ 3 +
          1 / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3) := by ring
    rw [hfac, hsum]; ring
  rw [hcongr]; ring

private lemma hasSum_one_add_three_mul_div_one_sub_cube {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * z ^ n)
      ((1 + 3 * z) / (1 - z) ^ 3) := by
  have hz_mem : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist] using ENNReal.ofReal_lt_one.mpr hz
  have hs3 : HasSum (fun n : ℕ ↦ ((Nat.choose (2 + n) 2 : ℕ) : ℝ) * z ^ n) (1 / (1 - z) ^ 3) := by
    have h := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero 2 one_ne_zero).hasSum
      (by simpa [eNorm_one] using hz_mem)
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h
  have hs2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * z ^ n) (1 / (1 - z) ^ 2) := by
    have h := Real.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero.hasSum hz_mem
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h
  have hcomb := (hs3.const_smul (4 : ℝ)).sub (hs2.const_smul (3 : ℝ))
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hz).2.ne'
  have hrhs : (4 : ℝ) • (1 / (1 - z) ^ 3) - (3 : ℝ) • (1 / (1 - z) ^ 2) =
      (1 + 3 * z) / (1 - z) ^ 3 := by
    simp only [smul_eq_mul]
    rw [mul_one_div, mul_one_div, div_sub_div _ _ (pow_ne_zero 3 h1z) (pow_ne_zero 2 h1z),
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h1z) (pow_ne_zero 2 h1z)) (pow_ne_zero 3 h1z)]
    ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hchoose : ((Nat.choose (2 + n) 2 : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    have hnat : Nat.choose (n + 2) 2 = (n + 1) * (n + 2) / 2 := by
      simpa [mul_comm] using Nat.choose_two_right (n + 2)
    have hdvd : 2 ∣ (n + 1) * (n + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1))
    rw [add_comm 2 n, hnat, Nat.cast_div hdvd (by norm_num)]; push_cast; ring
  simp only [smul_eq_mul]; rw [hchoose]; push_cast; ring

private lemma hasSum_one_div_one_sub_rpow {a r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (a + n - 1) n * r ^ n) (1 / (1 - r) ^ a) := by
  have hr_mem : r ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist] using ENNReal.ofReal_lt_one.mpr hr
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hr_mem
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

private lemma gamma_add_nat_eq_factorial_mul_ringChoose (p : ℝ) (hp : 0 < p) (n : ℕ) :
    Real.Gamma (p + (n : ℝ)) =
      (n.factorial : ℝ) * Ring.choose (p + (n : ℝ) - 1) n * Real.Gamma p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1).factorial : ℝ) * Ring.choose (p + (n : ℝ) + 1 - 1) (n + 1) =
        ((n.factorial : ℝ) * Ring.choose (p + (n : ℝ) - 1) n) * (p + (n : ℝ)) := by
      have hs1 := Ring.descPochhammer_eq_factorial_smul_choose (p + (n : ℝ) + 1 - 1) (n + 1)
      have hs0 := Ring.descPochhammer_eq_factorial_smul_choose (p + (n : ℝ) - 1) n
      rw [nsmul_eq_mul] at hs1 hs0
      rw [← hs1, ← hs0, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        show p + (n : ℝ) + 1 - 1 - ((n + 1 : ℕ) : ℝ) + 1 = p by push_cast; ring,
        show p + (n : ℝ) - 1 - (n : ℝ) + 1 = p by ring,
        ascPochhammer_succ_right ℕ n, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity), h1,
      mul_assoc, mul_comm (p + (n : ℝ)), ← mul_assoc, ih]; ring

private lemma symmBeta_series_term_eq {α r : ℝ} (hα2 : α < 2) (n : ℕ) :
    let p : ℝ := 1 - α / 2
    2 * p * Real.Gamma p * Real.Gamma (1 + α / 2) * (Ring.choose (p + 1 + (n : ℝ) - 1) n * r ^ n) +
      (α - 1) * Real.Gamma p * Real.Gamma (1 + α / 2) * (Ring.choose (p + (n : ℝ) - 1) n * r ^ n) =
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * r ^ n *
        ProbabilityTheory.beta ((n : ℝ) + p) (1 + α / 2) := by
  intro p; have hp0 : 0 < p := by dsimp [p]; linarith
  have hgam_n : Real.Gamma ((n : ℝ) + p + (1 + α / 2)) = ((n + 1).factorial : ℝ) := by
    rw [show (n : ℝ) + p + (1 + α / 2) = (((n + 1 : ℕ) : ℝ) + 1) by
      dsimp [p]; push_cast; ring, Real.Gamma_nat_eq_factorial (n + 1)]
  have hgam_p : Real.Gamma ((n : ℝ) + p) =
      (n.factorial : ℝ) * Ring.choose (p + (n : ℝ) - 1) n * Real.Gamma p := by
    rw [add_comm (n : ℝ) p]; exact gamma_add_nat_eq_factorial_mul_ringChoose p hp0 n
  have hgam_p1 : Real.Gamma (p + 1 + (n : ℝ)) =
      (n.factorial : ℝ) * Ring.choose (p + 1 + (n : ℝ) - 1) n * Real.Gamma (p + 1) :=
    gamma_add_nat_eq_factorial_mul_ringChoose (p + 1) (by positivity) n
  have hgam_p1_eq : Real.Gamma (p + 1 + (n : ℝ)) = (p + (n : ℝ)) * Real.Gamma ((n : ℝ) + p) := by
    rw [show p + 1 + (n : ℝ) = ((n : ℝ) + p) + 1 by ring,
      Real.Gamma_add_one (by positivity : (n : ℝ) + p ≠ 0), add_comm (n : ℝ) p]
  have hGp1 : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp0.ne'
  have hch1 : (n.factorial : ℝ) * Ring.choose (p + 1 + (n : ℝ) - 1) n * (p * Real.Gamma p) =
      (p + (n : ℝ)) * Real.Gamma ((n : ℝ) + p) := by rw [← hGp1, ← hgam_p1, hgam_p1_eq]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlin : 2 * (p + (n : ℝ)) + (α - 1) = 2 * (n : ℝ) + 1 := by dsimp [p]; ring
  rw [ProbabilityTheory.beta, hgam_n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (n.factorial : ℝ) * Ring.choose (p + 1 + (n : ℝ) - 1) n * Real.Gamma p =
      (p + (n : ℝ)) * Real.Gamma ((n : ℝ) + p) / p := by
    rw [eq_div_iff hp0.ne']; linear_combination hch1
  have h2 : (n.factorial : ℝ) * Ring.choose (p + (n : ℝ) - 1) n * Real.Gamma p =
      Real.Gamma ((n : ℝ) + p) := hgam_p.symm
  have hL : 2 * p * Real.Gamma p * Real.Gamma (1 + α / 2) *
        (Ring.choose (p + 1 + (n : ℝ) - 1) n * r ^ n) +
      (α - 1) * Real.Gamma p * Real.Gamma (1 + α / 2) *
        (Ring.choose (p + (n : ℝ) - 1) n * r ^ n) =
      Real.Gamma (1 + α / 2) * r ^ n / (n.factorial : ℝ) *
        (2 * (p * ((n.factorial : ℝ) * Ring.choose (p + 1 + (n : ℝ) - 1) n * Real.Gamma p)) +
          (α - 1) * ((n.factorial : ℝ) * Ring.choose (p + (n : ℝ) - 1) n * Real.Gamma p)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hfac_ne]; ring
  rw [hL, h1, h2, mul_div_cancel₀ _ hp0.ne', ← mul_assoc 2, ← add_mul, hlin,
    div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hfac_ne (mul_ne_zero hn1_ne hfac_ne)]; ring

private lemma integral_symmBeta_series_eval {α r : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ v in Ioo (0 : ℝ) 1,
        v ^ (-α / 2) * (1 - v) ^ (α / 2) * ((1 + 3 * r * v) / (1 - r * v) ^ 3)) =
      Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) * (1 + (1 - α) * r) /
        (1 - r) ^ (2 - α / 2) := by
  let p : ℝ := 1 - α / 2; have hp0 : 0 < p := by dsimp [p]; linarith
  have hq0 : 0 < 1 + α / 2 := by linarith
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * r ^ n
  let F : ℕ → ℝ → ℝ := fun n v ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2) * (c n * v ^ n)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hc_sum : Summable c :=
    (hasSum_one_add_three_mul_div_one_sub_cube (abs_lt.mpr ⟨by linarith, hr1⟩)).summable
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hi : IntegrableOn (fun v : ℝ ↦ v ^ ((n : ℝ) + p - 1) * (1 - v) ^ (1 + α / 2 - 1))
        (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (n : ℝ) + p) (b := 1 + α / 2)
        (by positivity) hq0 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    refine IntegrableOn.congr_fun (hi.const_mul (c n)) (fun v hv ↦ ?_) measurableSet_Ioo
    dsimp [F, p]
    rw [← Real.rpow_natCast v n, show v ^ (-α / 2) * (1 - v) ^ (α / 2) * (c n * v ^ (n : ℝ)) =
        c n * ((v ^ (-α / 2) * v ^ (n : ℝ)) * (1 - v) ^ (α / 2)) by ring,
      ← Real.rpow_add hv.1, show -α / 2 + (n : ℝ) = (n : ℝ) + (1 - α / 2) - 1 by ring,
      show 1 + α / 2 - 1 = α / 2 by ring]
  have hF_eval : ∀ n : ℕ,
      ∫ v, F n v ∂μ = c n * ProbabilityTheory.beta ((n : ℝ) + p) (1 + α / 2) := by
    intro n
    have hcongr : ∫ v in Ioo (0 : ℝ) 1, F n v =
        c n * ∫ v in Ioo (0 : ℝ) 1, v ^ ((n : ℝ) + p - 1) * (1 - v) ^ (1 + α / 2 - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      dsimp [F, p]
      rw [← Real.rpow_natCast v n, show v ^ (-α / 2) * (1 - v) ^ (α / 2) * (c n * v ^ (n : ℝ)) =
          c n * ((v ^ (-α / 2) * v ^ (n : ℝ)) * (1 - v) ^ (α / 2)) by ring,
        ← Real.rpow_add hv.1, show -α / 2 + (n : ℝ) = (n : ℝ) + (1 - α / 2) - 1 by ring,
        show 1 + α / 2 - 1 = α / 2 by ring]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hq0]
  have hF_sum : Summable fun n : ℕ ↦ ∫ v, ‖F n v‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hc_sum.mul_right (ProbabilityTheory.beta p (1 + α / 2)))
    have hc_nn : 0 ≤ c n := by dsimp [c]; positivity
    have hle : ∫ v in Ioo (0 : ℝ) 1, ‖F n v‖ ≤
        ∫ v in Ioo (0 : ℝ) 1, c n * (v ^ (p - 1) * (1 - v) ^ (1 + α / 2 - 1)) := by
      refine setIntegral_mono_on (hF_int n).norm ?_ measurableSet_Ioo fun v hv ↦ ?_
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hp0 hq0
            ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)).const_mul (c n)
      · have hkern_nn : 0 ≤ v ^ (-α / 2) * (1 - v) ^ (α / 2) :=
          mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
        rw [Real.norm_of_nonneg (mul_nonneg hkern_nn (mul_nonneg hc_nn (pow_nonneg hv.1.le n)))]
        have hfac : c n * v ^ n ≤ c n := mul_le_of_le_one_right hc_nn (pow_le_one₀ hv.1.le hv.2.le)
        calc v ^ (-α / 2) * (1 - v) ^ (α / 2) * (c n * v ^ n)
            ≤ v ^ (-α / 2) * (1 - v) ^ (α / 2) * c n := mul_le_mul_of_nonneg_left hfac hkern_nn
          _ = c n * (v ^ (p - 1) * (1 - v) ^ (1 + α / 2 - 1)) := by
                dsimp [p]; rw [show 1 - α / 2 - 1 = -α / 2 by ring,
                  show 1 + α / 2 - 1 = α / 2 by ring]; ring
    refine hle.trans_eq ?_
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hp0 hq0]
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : ∫ v in Ioo (0 : ℝ) 1, (∑' n : ℕ, F n v) = ∫ v in Ioo (0 : ℝ) 1,
      v ^ (-α / 2) * (1 - v) ^ (α / 2) * ((1 + 3 * r * v) / (1 - r * v) ^ 3) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hrv : |r * v| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hr0 hv.1.le)]; nlinarith [hv.1, hv.2]
    have hs := (hasSum_one_add_three_mul_div_one_sub_cube hrv).mul_left
      (v ^ (-α / 2) * (1 - v) ^ (α / 2))
    have hfn : (fun n : ℕ ↦
          v ^ (-α / 2) * (1 - v) ^ (α / 2) * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (r * v) ^ n)) =
        fun n : ℕ ↦ F n v := by ext n; dsimp [F, c]; rw [mul_pow]; ring
    rw [hfn] at hs; rw [hs.tsum_eq, show 3 * (r * v) = 3 * r * v by ring]
  rw [htsum_eq] at hsum_int
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hbin1 := (hasSum_one_div_one_sub_rpow (a := p) hr_abs).mul_left
    ((α - 1) * Real.Gamma p * Real.Gamma (1 + α / 2))
  have hbin2 := (hasSum_one_div_one_sub_rpow (a := p + 1) hr_abs).mul_left
    (2 * p * Real.Gamma p * Real.Gamma (1 + α / 2))
  have hbin_sum := hbin2.add hbin1
  have hterm_eq : (fun n : ℕ ↦
        2 * p * Real.Gamma p * Real.Gamma (1 + α / 2) * (Ring.choose (p + 1 + n - 1) n * r ^ n) +
        (α - 1) * Real.Gamma p * Real.Gamma (1 + α / 2) * (Ring.choose (p + n - 1) n * r ^ n)) =
      fun n : ℕ ↦ ∫ v, F n v ∂μ := funext fun n ↦ by
    rw [hF_eval n]; exact symmBeta_series_term_eq hα2 n
  rw [hterm_eq] at hbin_sum; rw [hsum_int.unique hbin_sum]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrpow : (1 - r) ^ (2 - α / 2) = (1 - r) * (1 - r) ^ (1 - α / 2) := by
    have h := Real.rpow_add h1r 1 (1 - α / 2); rw [Real.rpow_one] at h; convert h using 2; ring
  have hp1_eq : p + 1 = 2 - α / 2 := by dsimp [p]; ring
  have hpow1 : (1 - r) ^ (1 - α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1r _).ne'
  have hpow2 : (1 - r) ^ (2 - α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1r _).ne'
  dsimp [p]
  rw [hp1_eq, mul_one_div, mul_one_div, div_add_div _ _ hpow2 hpow1,
    div_eq_div_iff (mul_ne_zero hpow2 hpow1) hpow2, hrpow]; ring

/-- **Symmetric Beta-kernel quadratic identity**: for $1 < \alpha < 2$ and $x \in (0, 1)$,
$(I_{0^+}^{2 - \alpha} + I_{1^-}^{2 - \alpha})(t \mapsto t^{\alpha / 2} (1 - t)^{\alpha / 2})(x) =
\frac{\Gamma(1 - \alpha / 2)\,\Gamma(1 + \alpha / 2)}{4\,\Gamma(2 - \alpha)}
\bigl(1 + 4(1 - \alpha)(x - 1/2)^2\bigr)$. -/
theorem riemannLiouvilleIntegral_add_right_symm_rpow {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) x +
      riemannLiouvilleIntegralRight (2 - α) 1
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) x =
      (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / (4 * Real.Gamma (2 - α))) *
        (1 + 4 * (1 - α) * (x - 1 / 2) ^ 2) := by
  change riemannLiouvilleIntegral (2 - α) 0 (symmBetaProfile α) x +
    riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) x = _
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set r : ℝ := 4 * (x - 1 / 2) ^ 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    have hy1 : -(1 / 2 : ℝ) < x - 1 / 2 := by linarith [hx.1]
    have hy2 : x - 1 / 2 < 1 / 2 := by linarith [hx.2]
    dsimp [r]; nlinarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hint := riemannLiouvilleIntegral_add_right_symm_rpow_eq_integral hα1 hα2 hx
  have hser := integral_symmBeta_series_eval hα1 hα2 hr0 hr1
  have hcongr : (∫ v in Ioo (0 : ℝ) 1, v ^ (-α / 2) * (1 - v) ^ (α / 2) *
        ((1 + 12 * (x - 1 / 2) ^ 2 * v) / (1 - 4 * (x - 1 / 2) ^ 2 * v) ^ 3)) =
      ∫ v in Ioo (0 : ℝ) 1,
        v ^ (-α / 2) * (1 - v) ^ (α / 2) * ((1 + 3 * r * v) / (1 - r * v) ^ 3) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_; dsimp [r]; ring_nf
  rw [hcongr, hser] at hint
  have hpow_ne : (1 - r) ^ (2 - α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
  have hcancel : (1 - r) ^ (2 - α / 2) / 4 *
      (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) * (1 + (1 - α) * r) /
        (1 - r) ^ (2 - α / 2)) =
      Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) * (1 + (1 - α) * r) / 4 := by
    rw [div_mul_div_comm, mul_comm ((1 - r) ^ (2 - α / 2)), mul_div_mul_right _ _ hpow_ne]
  have hint' : Real.Gamma (2 - α) * (riemannLiouvilleIntegral (2 - α) 0 (symmBetaProfile α) x +
      riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) x) =
      Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) *
        (1 + 4 * (1 - α) * (x - 1 / 2) ^ 2) / 4 := by
    dsimp [r] at hcancel; rw [hint, hcancel]; ring
  rw [← div_div,
    div_mul_eq_mul_div (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / 4) (Real.Gamma (2 - α)),
    div_mul_eq_mul_div (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2)) 4,
    ← hint', mul_comm (Real.Gamma (2 - α)), mul_div_cancel_right₀ _ hG2α.ne']

private lemma gamma_symmBeta_deriv_const {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / (4 * Real.Gamma (2 - α))) * (8 * (1 - α)) =
      2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := by
  have h1α_ne : (1 : ℝ) - α ≠ 0 := by linarith
  have hα2_ne : α / 2 ≠ 0 := by linarith
  have hα_ne : α ≠ 0 := by linarith
  have hG1 : Real.Gamma (1 + α / 2) = (α / 2) * Real.Gamma (α / 2) := by
    rw [add_comm 1 (α / 2)]; exact Real.Gamma_add_one hα2_ne
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring]; exact Real.Gamma_add_one h1α_ne
  have hG3 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα_ne
  have href1 := Real.Gamma_mul_Gamma_one_sub (α / 2)
  have href2 := Real.Gamma_mul_Gamma_one_sub α
  have hsin_half : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hsin_full_ne : Real.sin (Real.pi * α) ≠ 0 := by
    have hpos : 0 < Real.sin (Real.pi * (α - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [show Real.pi * α = Real.pi * (α - 1) + Real.pi by ring, Real.sin_add_pi]
    exact neg_ne_zero.mpr hpos.ne'
  have hsin_full : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    simpa [mul_div_cancel₀ (Real.pi * α) (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Real.sin_two_mul (Real.pi * α / 2)
  have hprod_ne : Real.Gamma α * Real.Gamma (1 - α) ≠ 0 := by
    rw [href2]; exact div_ne_zero Real.pi_ne_zero hsin_full_ne
  have hGα_ne := left_ne_zero_of_mul hprod_ne
  have hG1α_ne := right_ne_zero_of_mul hprod_ne
  have hG_half_prod : Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) =
      Real.pi / Real.sin (Real.pi * α / 2) := by
    rw [mul_comm, href1, show Real.pi * (α / 2) = Real.pi * α / 2 by ring]
  have hG1α_eq : Real.Gamma (1 - α) =
      Real.pi / (Real.Gamma α * (2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2))) := by
    rw [mul_comm (Real.Gamma α), ← div_div, eq_div_iff hGα_ne, mul_comm, ← hsin_full, href2]
  rw [hG1, hG2, hG3]
  have hstep1 : (Real.Gamma (1 - α / 2) * ((α / 2) * Real.Gamma (α / 2)) /
      (4 * ((1 - α) * Real.Gamma (1 - α)))) * (8 * (1 - α)) =
      α * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) / Real.Gamma (1 - α) := by
    rw [div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero h1α_ne hG1α_ne)) hG1α_ne]; ring
  rw [hstep1, hG_half_prod, hG1α_eq, mul_div_assoc', div_div_div_eq,
    div_eq_iff (mul_ne_zero hsin_half Real.pi_ne_zero)]; ring

/-- **Linear derivative of the symmetric Beta-kernel fractional integral**: for
$1 < \alpha < 2$ and $x \in (0, 1)$,
$\frac{\mathrm{d}}{\mathrm{d}x}\bigl((I_{0^+}^{2 - \alpha} + I_{1^-}^{2 - \alpha})
(t \mapsto t^{\alpha / 2} (1 - t)^{\alpha / 2})\bigr)(x) =
2\,\Gamma(\alpha + 1)\cos(\pi \alpha / 2)\,(x - 1/2)$. -/
theorem deriv_riemannLiouvilleIntegral_add_right_symm_rpow {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (fun y : ℝ ↦
        riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y +
        riemannLiouvilleIntegralRight (2 - α) 1
          (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y) x =
      2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) * (x - 1 / 2) := by
  let C : ℝ := Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2) / (4 * Real.Gamma (2 - α))
  have hev : (fun y : ℝ ↦
        riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y +
        riemannLiouvilleIntegralRight (2 - α) 1
          (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ C * (1 + 4 * (1 - α) * (y - 1 / 2) ^ 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 hy
  have hd : HasDerivAt (fun y : ℝ ↦ C * (1 + 4 * (1 - α) * (y - 1 / 2) ^ 2))
      (C * (8 * (1 - α)) * (x - 1 / 2)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id' x).sub_const (1 / 2)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
      simpa using hsub.fun_pow 2
    exact (((hsq.const_mul (4 * (1 - α))).const_add 1).const_mul C).congr_deriv (by ring)
  rw [(hd.congr_of_eventuallyEq hev).deriv, gamma_symmBeta_deriv_const hα1 hα2]

/-- Differentiability of
$y \mapsto (I_{1^-}^{2 - \alpha} (t \mapsto t^{\alpha / 2}(1 - t)^{\alpha / 2}))(y)$
at every interior point $x \in (0, 1)$ for $1 < \alpha < 2$. -/
theorem differentiableAt_riemannLiouvilleIntegralRight_symm_rpow {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
      (riemannLiouvilleIntegralRight (2 - α) 1
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2))) x := by
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let m : ℝ := min x (1 - x)
  have hm_pos : 0 < m := lt_min hx.1 (sub_pos.mpr hx.2)
  have hm_le1 : m ≤ 1 := (min_le_left x (1 - x)).trans hx.2.le
  let δ : ℝ := m / 2; have hδ : 0 < δ := by positivity
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  have hs_sub : s ⊆ Ioo 0 1 := fun y hy ↦ by
    have hm1 : m ≤ x := min_le_left x (1 - x); have hm2 : m ≤ 1 - x := min_le_right x (1 - x)
    have hy1 : x - m / 2 < y := hy.1; have hy2 : y < x + m / 2 := hy.2
    exact ⟨by linarith, by linarith⟩
  have hs_mem : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun y v ↦
    v ^ (-α / 2) * (1 - v) ^ (α / 2) * (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-3 : ℝ)
  let F' : ℝ → ℝ → ℝ := fun y v ↦
    -6 * Real.sqrt v * v ^ (-α / 2) * (1 - v) ^ (α / 2) *
      (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ)
  let bound : ℝ → ℝ := fun v ↦ 6 * m⁻¹ ^ 4 * (v ^ (-α / 2) * (1 - v) ^ (α / 2))
  have hbase_int : Integrable (fun v : ℝ ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2)) μ := by
    have hi := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := 1 - α / 2) (b := 1 + α / 2) (by linarith) (by linarith)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi).congr_fun
      (fun v _ ↦ by simp [show (1 : ℝ) - α / 2 - 1 = -α / 2 by ring]) measurableSet_Ioo
  have hden_ge : ∀ y ∈ s, ∀ v ∈ Ioo (0 : ℝ) 1, m ≤ 1 + 2 * (y - 1 / 2) * Real.sqrt v := by
    intro y hy v hv
    have hsv_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
    have hsv_le : Real.sqrt v ≤ 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv.2) |>.le
    have hy1 : x - m / 2 < y := hy.1; have hy2 : y < x + m / 2 := hy.2
    have hm1 : m ≤ x := min_le_left x (1 - x); have hm2 : m ≤ 1 - x := min_le_right x (1 - x)
    have hy_lo : m ≤ 2 * y := by linarith
    have hy_hi : m ≤ 2 * (1 - y) := by linarith
    have hcore : m ≤ 1 - (1 - m) * Real.sqrt v := by
      have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm_le1; nlinarith
    rcases le_or_gt y (1 / 2) with hy_le | hy_gt
    · have hmul : m * Real.sqrt v ≤ 2 * y * Real.sqrt v := mul_le_mul_of_nonneg_right hy_lo hsv_nn
      linarith
    · have hmul : m * Real.sqrt v ≤ 2 * (1 - y) * Real.sqrt v :=
        mul_le_mul_of_nonneg_right hy_hi hsv_nn
      have h4 : 0 ≤ 4 * (y - 1 / 2) * Real.sqrt v := by positivity
      have hid : 1 + 2 * (y - 1 / 2) * Real.sqrt v =
          1 - Real.sqrt v + 2 * (1 - y) * Real.sqrt v + 4 * (y - 1 / 2) * Real.sqrt v := by ring
      linarith
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards [hs_mem] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hbase_c : ContinuousOn (fun v : ℝ ↦ v ^ (-α / 2) * (1 - v) ^ (α / 2)) (Ioo 0 1) :=
      ContinuousOn.mul ((continuousOn_id : ContinuousOn id (Ioo (0 : ℝ) 1)).rpow_const
          fun v hv ↦ Or.inl hv.1.ne')
        ((continuousOn_const.sub continuousOn_id).rpow_const fun v hv ↦
          Or.inl (sub_pos.mpr hv.2).ne')
    have hden_c : ContinuousOn
        (fun v : ℝ ↦ (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-3 : ℝ)) (Ioo (0 : ℝ) 1) :=
      ContinuousOn.rpow_const (s := Ioo (0 : ℝ) 1) (p := (-3 : ℝ))
        (continuousOn_const.add (continuousOn_const.mul Real.continuous_sqrt.continuousOn))
        fun v hv ↦ Or.inl (hm_pos.trans_le (hden_ge y hy v hv)).ne'
    exact hbase_c.mul hden_c
  have hF_int : Integrable (F x) μ := by
    have hi : IntegrableOn (fun v : ℝ ↦
        v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ 3)
        (Ioo (0 : ℝ) 1) :=
      integrableOn_symmBeta_mobius_denom hα1 hα2 (by linarith [hx.1]) (by linarith [hx.2])
    refine hi.congr_fun (fun v (hv : v ∈ Ioo (0 : ℝ) 1) ↦ ?_) measurableSet_Ioo
    have hden := mobiusRightChart_denom_pos
      (by linarith [hx.1] : (-1 / 2 : ℝ) < x - 1 / 2)
      (by linarith [hx.2] : x - 1 / 2 < 1 / 2) hv.1 hv.2
    dsimp [F]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden.le, Real.rpow_natCast,
      div_eq_mul_inv]
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1_c : ContinuousOn
        (fun v : ℝ ↦ -6 * Real.sqrt v * v ^ (-α / 2) * (1 - v) ^ (α / 2)) (Ioo (0 : ℝ) 1) :=
      ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul
        ((continuousOn_id : ContinuousOn id (Ioo (0 : ℝ) 1)).rpow_const
          fun v hv ↦ Or.inl hv.1.ne')).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun v hv ↦
          Or.inl (sub_pos.mpr hv.2).ne')
    have h2_c : ContinuousOn
        (fun v : ℝ ↦ (1 + 2 * (x - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ)) (Ioo (0 : ℝ) 1) :=
      ContinuousOn.rpow_const (s := Ioo (0 : ℝ) 1) (p := (-4 : ℝ))
        (continuousOn_const.add (continuousOn_const.mul Real.continuous_sqrt.continuousOn))
        fun v hv ↦ Or.inl (mobiusRightChart_denom_pos
          (by linarith [hx.1] : (-1 / 2 : ℝ) < x - 1 / 2)
          (by linarith [hx.2] : x - 1 / 2 < 1 / 2) hv.1 hv.2).ne'
    exact h1_c.mul h2_c
  have h_bound : ∀ᵐ v ∂μ, ∀ y ∈ s, ‖F' y v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv y hy
    have hden_ge_v := hden_ge y hy v hv
    have hden_pos : 0 < 1 + 2 * (y - 1 / 2) * Real.sqrt v := hm_pos.trans_le hden_ge_v
    have hsv_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
    have hkern_nn : 0 ≤ v ^ (-α / 2) * (1 - v) ^ (α / 2) :=
      mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
    have hrpow_le : (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ) ≤ m⁻¹ ^ 4 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden_pos.le,
        Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hm_pos hden_ge_v) 4
    rw [Real.norm_eq_abs]; dsimp [F', bound]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(-6 : ℝ)| = 6 by norm_num,
      abs_of_nonneg hsv_nn, abs_of_nonneg (Real.rpow_nonneg hv.1.le _),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hv.2).le _),
      abs_of_nonneg (Real.rpow_nonneg hden_pos.le _)]
    have h1 : 6 * Real.sqrt v ≤ 6 := by
      have hsv_le : Real.sqrt v ≤ 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv.2) |>.le
      linarith
    have h2 : 0 ≤ (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ) := Real.rpow_nonneg hden_pos.le _
    calc 6 * Real.sqrt v * v ^ (-α / 2) * (1 - v) ^ (α / 2) *
          (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ)
        = (6 * Real.sqrt v) * (v ^ (-α / 2) * (1 - v) ^ (α / 2)) *
            (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ) := by ring
      _ ≤ 6 * (v ^ (-α / 2) * (1 - v) ^ (α / 2)) *
            (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hkern_nn) h2
      _ ≤ 6 * (v ^ (-α / 2) * (1 - v) ^ (α / 2)) * m⁻¹ ^ 4 :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 6 * m⁻¹ ^ 4 * (v ^ (-α / 2) * (1 - v) ^ (α / 2)) := by ring
  have h_diff : ∀ᵐ v ∂μ, ∀ y ∈ s, HasDerivAt (F · v) (F' y v) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv y hy
    have hden_pos : 0 < 1 + 2 * (y - 1 / 2) * Real.sqrt v := hm_pos.trans_le (hden_ge y hy v hv)
    have harg : HasDerivAt (fun z : ℝ ↦ 1 + 2 * (z - 1 / 2) * Real.sqrt v) (2 * Real.sqrt v) y := by
      convert (((hasDerivAt_id' y).sub_const (1 / 2)).const_mul 2 |>.mul_const
        (Real.sqrt v)).const_add 1 using 1
      ring
    have hrpow : HasDerivAt (fun z : ℝ ↦ (1 + 2 * (z - 1 / 2) * Real.sqrt v) ^ (-3 : ℝ))
        ((2 * Real.sqrt v) * (-3 : ℝ) * (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ ((-3 : ℝ) - 1)) y :=
      harg.rpow_const (Or.inl hden_pos.ne')
    refine (hrpow.const_mul (v ^ (-α / 2) * (1 - v) ^ (α / 2))).congr_deriv ?_
    dsimp [F']; rw [show (-3 : ℝ) - 1 = -4 by norm_num]; ring
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
    hF'_meas h_bound (hbase_int.const_mul _) h_diff).2.differentiableAt
  have hpre : DifferentiableAt ℝ
      (fun y : ℝ ↦ (1 - 4 * (y - 1 / 2) ^ 2) ^ (2 - α / 2) / (8 * Real.Gamma (2 - α))) x := by
    have hbase_pos : 0 < 1 - 4 * (x - 1 / 2) ^ 2 := by nlinarith [hx.1, hx.2]
    refine (((hasDerivAt_const x (1 : ℝ)).sub
      ((((hasDerivAt_id' x).sub_const (1 / 2)).fun_pow 2).const_mul 4)).rpow_const
      (Or.inl hbase_pos.ne')).div_const _ |>.differentiableAt
  have hev : riemannLiouvilleIntegralRight (2 - α) 1 (symmBetaProfile α) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ((1 - 4 * (y - 1 / 2) ^ 2) ^ (2 - α / 2) / (8 * Real.Gamma (2 - α))) *
        ∫ v, F y v ∂μ := by
    filter_upwards [hs_mem] with y hy
    have hy_mem := hs_sub hy
    have hm := riemannLiouvilleIntegralRight_symm_rpow_eq_mobius hα2 hy_mem
    have hF_eq : ∫ v in Ioo (0 : ℝ) 1,
          v ^ (-α / 2) * (1 - v) ^ (α / 2) / (1 + 2 * (y - 1 / 2) * Real.sqrt v) ^ 3 =
        ∫ v, F y v ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hden := mobiusRightChart_denom_pos
        (by linarith [hy_mem.1] : (-1 / 2 : ℝ) < y - 1 / 2)
        (by linarith [hy_mem.2] : y - 1 / 2 < 1 / 2) hv.1 hv.2
      dsimp [F]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden.le, Real.rpow_natCast,
        div_eq_mul_inv]
    rw [hF_eq] at hm
    rw [← div_div, div_mul_eq_mul_div, ← hm, mul_comm (Real.Gamma (2 - α)),
      mul_div_cancel_right₀ _ hG2α.ne']
  exact (hpre.mul hparam).congr_of_eventuallyEq hev

/-- Differentiability of
$y \mapsto (I_{0^+}^{2 - \alpha} (t \mapsto t^{\alpha / 2}(1 - t)^{\alpha / 2}))(y)$
at every interior point $x \in (0, 1)$ for $1 < \alpha < 2$. -/
theorem differentiableAt_riemannLiouvilleIntegral_symm_rpow {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
      (riemannLiouvilleIntegral (2 - α) 0
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2))) x := by
  have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  have hd := differentiableAt_riemannLiouvilleIntegralRight_symm_rpow hα1 hα2 h1x
  have heq : (fun y : ℝ ↦ riemannLiouvilleIntegralRight (2 - α) 1
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) (1 - y)) =
      riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) := by
    ext y; rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) 0 1 _ (1 - y),
      show (0 : ℝ) + 1 - (1 - y) = y by ring]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [show (0 : ℝ) + 1 - s = 1 - s by ring]; exact symmBetaProfile_symm α s
  rw [← heq]; exact hd.comp x ((hasDerivAt_id' x).const_sub 1).differentiableAt

/-- Exact evaluation of the symmetric two-sided Riesz–Fickian flux on
$u(t) = t^{\alpha / 2}(1 - t)^{\alpha / 2}$ over $[0, 1]$ with $\gamma = 1 / 2$ and unit
diffusivities: for $1 < \alpha < 2$ and $x \in (0, 1)$,
$\mathcal{J}_{\alpha, 1/2}^{0, 1}[1, 1; u](x) = \Gamma(\alpha + 1)\cos(\pi \alpha / 2)(x - 1/2)$. -/
theorem rieszFickianFlux_symm_rpow {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    rieszFickianFlux α (1 / 2) 0 1 (fun _ ↦ 1) (fun _ ↦ 1)
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) x =
      Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) * (x - 1 / 2) := by
  have hdL := differentiableAt_riemannLiouvilleIntegral_symm_rpow hα1 hα2 hx
  have hdR := differentiableAt_riemannLiouvilleIntegralRight_symm_rpow hα1 hα2 hx
  have hsum := deriv_riemannLiouvilleIntegral_add_right_symm_rpow hα1 hα2 hx
  simp only [rieszFickianFlux_def, mul_one]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← mul_add, ← deriv_add hdL hdR]
  change (1 / 2 : ℝ) * deriv (fun y : ℝ ↦
      riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y +
      riemannLiouvilleIntegralRight (2 - α) 1
        (fun t : ℝ ↦ t ^ (α / 2) * (1 - t) ^ (α / 2)) y) x = _
  rw [hsum]; ring

end SymmetricBetaIdentity

end MeasureTheory
