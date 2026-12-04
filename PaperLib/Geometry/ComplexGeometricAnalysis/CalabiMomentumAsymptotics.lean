module

public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiMomentumProfile

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Fiber-Distance and Momentum Asymptotics of Hwang–Singer Profiles

For the Hwang–Singer scalar-flat momentum profile `Real.hwangSingerProfile n S` ($n \ge 1$,
$S \ge 0$) defined in `PaperLib.Geometry.ComplexGeometricAnalysis.CalabiMomentumProfile`, this
module formalizes the radial fiber-distance integral
$$d_{n, S, \tau_0}(\tau) = \int_{\tau_0}^\tau \frac{du}{\sqrt{\varphi_{n, S}(u)}}
\qquad (\tau_0 > 1)$$
and establishes sharp two-sided $\Theta$-bounds comparing the momentum variable $\tau$, the
logarithmic fiber-norm coordinate $G_{\varphi_{n, S}, \tau_0}(\tau) = \int_{\tau_0}^\tau
\varphi_{n, S}(u)^{-1}\,du$, and $d_{n, S, \tau_0}(\tau)$ at infinity in both curvature regimes:

1. **Positive scalar curvature ($S > 0$, asymptotically conical regime)**:
   - `Real.eventually_hwangSingerProfile_linear_pinch`: linear growth
     $\varphi_{n, S}(\tau) = \Theta(\tau)$.
   - `Real.hwangSingerFiberDist_pos_bounds`: $d_{n, S, \tau_0}(\tau) = \Theta(\sqrt{\tau})$.
   - `Real.hwangSingerCoord_pos_bounds`:
     $\bigl|\frac{S}{n(n+1)} G_{\varphi_{n, S}, \tau_0}(\tau) - \log \tau\bigr| \le C$.
2. **Zero scalar curvature ($S = 0$, Tian–Yau regime)**:
   - `Real.hwangSingerFiberDist_zero_bounds`:
     $d_{n, 0, \tau_0}(\tau) = \Theta\bigl(\tau^{(n+1)/2}\bigr)$.
   - `Real.hwangSingerCoord_zero_bounds`:
     $G_{\varphi_{n, 0}, \tau_0}(\tau) = \Theta(\tau^n)$.

## Main declarations

- `Real.hwangSingerFiberDist`, `Real.hwangSingerFiberDist_def`,
  `Real.hwangSingerFiberDist_apply`, `Real.hwangSingerFiberDist_self`.
- `Real.eventually_hwangSingerProfile_linear_pinch`,
  `Real.hwangSingerFiberDist_pos_bounds`, `Real.hwangSingerCoord_pos_bounds`.
- `Real.hwangSingerFiberDist_zero_bounds`, `Real.hwangSingerCoord_zero_bounds`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

section HwangSingerAsymptotics

/-- **Hwang–Singer radial fiber-distance integral** from basepoint $\tau_0 > 1$ to $\tau$:
$$d_{n, S, \tau_0}(\tau) = \int_{\tau_0}^\tau \frac{du}{\sqrt{\varphi_{n, S}(u)}}.$$ -/
@[expose] public def hwangSingerFiberDist (n : ℕ) (S τ₀ τ : ℝ) : ℝ :=
  ∫ u in τ₀..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹

/-- Definitional unfolding of `Real.hwangSingerFiberDist`. -/
public theorem hwangSingerFiberDist_def (n : ℕ) (S τ₀ : ℝ) :
    hwangSingerFiberDist n S τ₀ = fun τ ↦ ∫ u in τ₀..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹ :=
  rfl

/-- Pointwise evaluation of `Real.hwangSingerFiberDist`. -/
public theorem hwangSingerFiberDist_apply (n : ℕ) (S τ₀ τ : ℝ) :
    hwangSingerFiberDist n S τ₀ τ = ∫ u in τ₀..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹ := rfl

/-- Normalization at the basepoint: `Real.hwangSingerFiberDist n S τ₀ τ₀ = 0`. -/
@[simp, grind =]
public theorem hwangSingerFiberDist_self (n : ℕ) (S τ₀ : ℝ) :
    hwangSingerFiberDist n S τ₀ τ₀ = 0 := by
  simp [hwangSingerFiberDist_apply]

/-- Two-sided linear pinch for `Real.hwangSingerProfile` when $n \ge 1$ and $S > 0$: for large
$\tau$, $\frac{S}{2 n(n+1)}\tau \le \varphi_{n, S}(\tau) \le \frac{3S}{2 n(n+1)}\tau$. -/
public theorem eventually_hwangSingerProfile_linear_pinch {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ} (hS : 0 < S) :
    ∀ᶠ τ : ℝ in atTop,
      (S / (2 * (n : ℝ) * ((n : ℝ) + 1))) * τ ≤ hwangSingerProfile n S τ ∧
        hwangSingerProfile n S τ ≤ (3 * S / (2 * (n : ℝ) * ((n : ℝ) + 1))) * τ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hL : 0 < S / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
  have h1 : S / (2 * (n : ℝ) * ((n : ℝ) + 1)) < S / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have : S / (2 * (n : ℝ) * ((n : ℝ) + 1)) = (S / ((n : ℝ) * ((n : ℝ) + 1))) / 2 := by
      field_simp [hden]
    linarith
  have h2 : S / ((n : ℝ) * ((n : ℝ) + 1)) < 3 * S / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
    have : 3 * S / (2 * (n : ℝ) * ((n : ℝ) + 1)) =
        (3 / 2) * (S / ((n : ℝ) * ((n : ℝ) + 1))) := by
      field_simp [hden]
    linarith
  have ht := tendsto_hwangSingerProfile_div_atTop hn S
  filter_upwards [ht.eventually (Ioo_mem_nhds h1 h2), eventually_gt_atTop (0 : ℝ)] with
    τ ⟨hl, hu⟩ hτ
  constructor
  · have := mul_le_mul_of_nonneg_right hl.le hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  · have := mul_le_mul_of_nonneg_right hu.le hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this

private lemma integral_split_on_Ioi_one {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 1))
    {τ₀ T₁ τ : ℝ} (hτ₀ : 1 < τ₀) (hT₁ : τ₀ ≤ T₁) (hτ : T₁ ≤ τ) :
    ∫ u in τ₀..τ, f u = (∫ u in τ₀..T₁, f u) + ∫ u in T₁..τ, f u := by
  have hsub1 : uIcc τ₀ T₁ ⊆ Ioi 1 := by
    rw [uIcc_of_le hT₁]; exact fun u hu ↦ lt_of_lt_of_le hτ₀ hu.1
  have hsub2 : uIcc T₁ τ ⊆ Ioi 1 := by
    rw [uIcc_of_le hτ]; exact fun u hu ↦ lt_of_lt_of_le (lt_of_lt_of_le hτ₀ hT₁) hu.1
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono hsub1).intervalIntegrable (hf.mono hsub2).intervalIntegrable).symm

/-- **Positive scalar curvature ($S > 0$) fiber-distance asymptotics**:
for $n \ge 1$, $S > 0$, and $\tau_0 > 1$, the fiber-distance integral satisfies
$d_{n, S, \tau_0}(\tau) = \Theta(\tau^{1/2})$ (equivalently $\tau = \Theta(d^2)$) as
$\tau \to +\infty$. -/
public theorem hwangSingerFiberDist_pos_bounds {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 < S)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    ∃ (c₁ c₂ T : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ τ₀ ≤ T ∧
      ∀ τ : ℝ, T ≤ τ →
        c₁ * Real.sqrt τ ≤ hwangSingerFiberDist n S τ₀ τ ∧
          hwangSingerFiberDist n S τ₀ τ ≤ c₂ * Real.sqrt τ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a₁ : ℝ := S / (2 * (n : ℝ) * ((n : ℝ) + 1))
  let a₂ : ℝ := 3 * S / (2 * (n : ℝ) * ((n : ℝ) + 1))
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_hwangSingerProfile_linear_pinch hn hS)
  let T₁ : ℝ := max (max τ₀ T₀) 1
  have hT₁_ge_τ₀ : τ₀ ≤ T₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₁_ge_T₀ : T₀ ≤ T₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le hτ₀ hT₁_ge_τ₀
  have hT₁_pos : 0 < T₁ := lt_trans zero_lt_one hT₁_gt1
  let D₀ : ℝ := hwangSingerFiberDist n S τ₀ T₁
  have hcont_inv : ContinuousOn (fun u ↦ (Real.sqrt (hwangSingerProfile n S u))⁻¹) (Ioi 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_hwangSingerProfile n S).mono fun _ hu ↦ lt_trans zero_lt_one hu)).inv₀
      fun _ hu ↦ (Real.sqrt_pos.mpr (hwangSingerProfile_pos hn hS.le hu)).ne'
  have hD₀_nn : 0 ≤ D₀ :=
    intervalIntegral.integral_nonneg hT₁_ge_τ₀ fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have htail : ∀ τ : ℝ, T₁ ≤ τ →
      (2 / Real.sqrt a₂) * (Real.sqrt τ - Real.sqrt T₁) ≤
        ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹ ∧
      ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹ ≤
        (2 / Real.sqrt a₁) * (Real.sqrt τ - Real.sqrt T₁) := by
    intro τ hτ
    have hsub : uIcc T₁ τ ⊆ Ioi 1 := by
      rw [uIcc_of_le hτ]; exact fun u hu ↦ lt_of_lt_of_le hT₁_gt1 hu.1
    have hcont_sqrt : ∀ {a : ℝ}, 0 < a → ContinuousOn (fun u ↦ (Real.sqrt (a * u))⁻¹) (uIcc T₁ τ) :=
      fun {a} ha ↦ (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).inv₀ fun u hu ↦ by
          rw [uIcc_of_le hτ] at hu
          exact (Real.sqrt_pos.mpr (mul_pos ha (lt_of_lt_of_le hT₁_pos hu.1))).ne'
    have hcalc : ∀ {a : ℝ}, 0 < a →
        ∫ u in T₁..τ, (Real.sqrt (a * u))⁻¹ = (2 / Real.sqrt a) * (Real.sqrt τ - Real.sqrt T₁) := by
      intro a ha
      have hderiv : ∀ u ∈ uIcc T₁ τ,
          HasDerivAt (fun x ↦ (2 / Real.sqrt a) * Real.sqrt x) (Real.sqrt (a * u))⁻¹ u := by
        intro u hu
        rw [uIcc_of_le hτ] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
        have hsqrt_d : HasDerivAt Real.sqrt (2 * Real.sqrt u)⁻¹ u := by
          have hev : Real.sqrt =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) := by
            filter_upwards with x using Real.sqrt_eq_rpow x
          have hr := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (x := u) (Or.inl hu_pos.ne')
          have hval : (1 / 2 : ℝ) * u ^ ((1 : ℝ) / 2 - 1) = (2 * Real.sqrt u)⁻¹ := by
            have hexp : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by ring
            rw [hexp, Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, mul_inv_rev]
            ring
          exact (hval ▸ hr).congr_of_eventuallyEq hev
        have hd := hsqrt_d.const_mul (2 / Real.sqrt a)
        have hval : (2 / Real.sqrt a) * (2 * Real.sqrt u)⁻¹ = (Real.sqrt (a * u))⁻¹ := by
          rw [Real.sqrt_mul ha.le]
          have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
          field_simp [hsa, hsu]
        exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_sqrt ha).intervalIntegrable]
      ring
    have hlo : ∀ u ∈ Icc T₁ τ,
        (Real.sqrt (a₂ * u))⁻¹ ≤ (Real.sqrt (hwangSingerProfile n S u))⁻¹ := by
      intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hT₁_gt1 hu.1
      have hpinch := (hT₀ u (le_trans hT₁_ge_T₀ hu.1)).2
      exact inv_anti₀ (Real.sqrt_pos.mpr (hwangSingerProfile_pos hn hS.le hu1))
        (Real.sqrt_le_sqrt hpinch)
    have hhi : ∀ u ∈ Icc T₁ τ,
        (Real.sqrt (hwangSingerProfile n S u))⁻¹ ≤ (Real.sqrt (a₁ * u))⁻¹ := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
      have hpinch := (hT₀ u (le_trans hT₁_ge_T₀ hu.1)).1
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos ha₁ hu_pos)) (Real.sqrt_le_sqrt hpinch)
    constructor
    · rw [← hcalc ha₂]
      exact intervalIntegral.integral_mono_on hτ (hcont_sqrt ha₂).intervalIntegrable
        (hcont_inv.mono hsub).intervalIntegrable hlo
    · rw [← hcalc ha₁]
      exact intervalIntegral.integral_mono_on hτ (hcont_inv.mono hsub).intervalIntegrable
        (hcont_sqrt ha₁).intervalIntegrable hhi
  let T : ℝ := 4 * T₁
  have hT_ge_T₁ : T₁ ≤ T := by linarith
  have hT_ge_τ₀ : τ₀ ≤ T := le_trans hT₁_ge_τ₀ hT_ge_T₁
  let c₁ : ℝ := 1 / Real.sqrt a₂
  let c₂ : ℝ := 2 / Real.sqrt a₁ + D₀ / Real.sqrt T₁
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₁, c₂, T, hc₁, hc₂, hT_ge_τ₀, fun τ hτ ↦ ?_⟩
  have hτ_ge_T₁ : T₁ ≤ τ := le_trans hT_ge_T₁ hτ
  have hsplit : hwangSingerFiberDist n S τ₀ τ =
      D₀ + ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n S u))⁻¹ :=
    integral_split_on_Ioi_one hcont_inv hτ₀ hT₁_ge_τ₀ hτ_ge_T₁
  have ⟨hlo, hhi⟩ := htail τ hτ_ge_T₁
  have hsqrt_half : 2 * Real.sqrt T₁ ≤ Real.sqrt τ := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have : Real.sqrt (4 * T₁) = 2 * Real.sqrt T₁ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    rw [← this]
    exact Real.sqrt_le_sqrt hτ
  have hD₀_le : D₀ ≤ (D₀ / Real.sqrt T₁) * Real.sqrt τ := by
    have hsqrt_T₁_pos : 0 < Real.sqrt T₁ := Real.sqrt_pos.mpr hT₁_pos
    have hle : Real.sqrt T₁ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ_ge_T₁
    calc
      D₀ = (D₀ / Real.sqrt T₁) * Real.sqrt T₁ := by field_simp [hsqrt_T₁_pos.ne']
      _ ≤ (D₀ / Real.sqrt T₁) * Real.sqrt τ :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hD₀_nn hsqrt_T₁_pos.le)
  rw [hsplit]
  constructor
  · have h1 : (2 / Real.sqrt a₂) * (Real.sqrt τ / 2) ≤
        (2 / Real.sqrt a₂) * (Real.sqrt τ - Real.sqrt T₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 / Real.sqrt a₂) * (Real.sqrt τ / 2) = c₁ * Real.sqrt τ := by
      simp only [c₁]; ring
    linarith
  · have hsub_le : Real.sqrt τ - Real.sqrt T₁ ≤ Real.sqrt τ := by
      linarith [Real.sqrt_nonneg T₁]
    have h1 : (2 / Real.sqrt a₁) * (Real.sqrt τ - Real.sqrt T₁) ≤
        (2 / Real.sqrt a₁) * Real.sqrt τ :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    simp only [c₂]
    linarith

/-- **Positive scalar curvature ($S > 0$) momentum-vs-logarithmic-norm asymptotics**:
for $n \ge 1$, $S > 0$, and $\tau_0 > 1$, the momentum coordinate $G_{\varphi_{n, S}, \tau_0}(\tau)
= \log |w|^2$ satisfies
$$\left|\frac{S}{n(n+1)} G_{\varphi_{n, S}, \tau_0}(\tau) - \log \tau\right| \le C$$
uniformly for large $\tau$, so $\tau = \Theta\bigl(|w|^{\frac{2S}{n(n+1)}}\bigr)$ and
$d = \Theta\bigl(|w|^{\frac{S}{n(n+1)}}\bigr)$. -/
public theorem hwangSingerCoord_pos_bounds {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 < S)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    ∃ (C T : ℝ), τ₀ ≤ T ∧
      ∀ τ : ℝ, T ≤ τ →
        |(S / ((n : ℝ) * ((n : ℝ) + 1))) * momentumCoord (hwangSingerProfile n S) τ₀ τ -
          Real.log τ| ≤ C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  let a : ℝ := S / ((n : ℝ) * ((n : ℝ) + 1))
  have ha_pos : 0 < a := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_hwangSingerProfile_linear_pinch hn hS)
  let T : ℝ := max (max τ₀ T₀) 2
  have hT_ge_τ₀ : τ₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_ge_T₀ : T₀ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_ge2 : 2 ≤ T := le_max_right _ _
  have hT_gt1 : 1 < T := lt_of_lt_of_le one_lt_two hT_ge2
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  let B : ℝ := |S / (n : ℝ) - 1| + |S / ((n : ℝ) + 1) - 1|
  let K : ℝ := 2 * B / a
  have hK_nn : 0 ≤ K := by positivity
  let C : ℝ := |a * momentumCoord (hwangSingerProfile n S) τ₀ T - Real.log T| + K
  refine ⟨C, T, hT_ge_τ₀, fun τ hτ ↦ ?_⟩
  have hcont_inv : ContinuousOn (fun u ↦ (hwangSingerProfile n S u)⁻¹) (Ioi 1) :=
    ((continuousOn_hwangSingerProfile n S).mono fun _ hu ↦ lt_trans zero_lt_one hu).inv₀
      fun _ hu ↦ (hwangSingerProfile_pos hn hS.le hu).ne'
  have hsub1 : uIcc τ₀ T ⊆ Ioi 1 := by
    rw [uIcc_of_le hT_ge_τ₀]; exact fun u hu ↦ lt_of_lt_of_le hτ₀ hu.1
  have hsub2 : uIcc T τ ⊆ Ioi 1 := by
    rw [uIcc_of_le hτ]; exact fun u hu ↦ lt_of_lt_of_le hT_gt1 hu.1
  have hsplit : momentumCoord (hwangSingerProfile n S) τ₀ τ =
      momentumCoord (hwangSingerProfile n S) τ₀ T +
        ∫ u in T..τ, (hwangSingerProfile n S u)⁻¹ := by
    rw [momentumCoord_apply, momentumCoord_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.mono hsub1).intervalIntegrable
        (hcont_inv.mono hsub2).intervalIntegrable]
  have hlog_int : Real.log τ - Real.log T = ∫ u in T..τ, u⁻¹ := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc T τ) :=
      continuousOn_id.inv₀ fun u hu ↦ by
        rw [uIcc_of_le hτ] at hu; exact (lt_of_lt_of_le hT_pos hu.1).ne'
    have hderiv : ∀ u ∈ uIcc T τ, HasDerivAt Real.log u⁻¹ u := fun u hu ↦ by
      rw [uIcc_of_le hτ] at hu
      exact Real.hasDerivAt_log (lt_of_lt_of_le hT_pos hu.1).ne'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hdiff_int : a * momentumCoord (hwangSingerProfile n S) τ₀ τ - Real.log τ =
      (a * momentumCoord (hwangSingerProfile n S) τ₀ T - Real.log T) +
        ∫ u in T..τ, (a * (hwangSingerProfile n S u)⁻¹ - u⁻¹) := by
    have hcont_u : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc T τ) :=
      continuousOn_id.inv₀ fun u hu ↦ by
        rw [uIcc_of_le hτ] at hu; exact (lt_of_lt_of_le hT_pos hu.1).ne'
    rw [hsplit, mul_add, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((hcont_inv.mono hsub2).intervalIntegrable.const_mul a)
        hcont_u.intervalIntegrable, ← hlog_int]
    ring
  have hpt : ∀ u ∈ Icc T τ, |a * (hwangSingerProfile n S u)⁻¹ - u⁻¹| ≤ K * (u ^ 2)⁻¹ := by
    intro u hu
    have hu1 : 1 < u := lt_of_lt_of_le hT_gt1 hu.1
    have hu_pos : 0 < u := lt_trans zero_lt_one hu1
    have hφ_lo : (a / 2) * u ≤ hwangSingerProfile n S u := by
      have hpinch := (hT₀ u (le_trans hT_ge_T₀ hu.1)).1
      have ha2 : a / 2 = S / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
        simp only [a]; field_simp [hden]
      rwa [ha2]
    have hφ_pos : 0 < hwangSingerProfile n S u := hwangSingerProfile_pos hn hS.le hu1
    have hrem : |hwangSingerProfile n S u - a * u| ≤ B := by
      have hz1 : u ^ (1 - (n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hu1.le (by omega)
      have hz2 : u ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hu1.le (by omega)
      have heq : hwangSingerProfile n S u - a * u =
          -(S / (n : ℝ) - 1) * u ^ (1 - (n : ℤ)) + (S / ((n : ℝ) + 1) - 1) * u ^ (-(n : ℤ)) := by
        rw [hwangSingerProfile_apply]; simp only [a]; ring
      rw [heq]
      calc
        |-(S / (n : ℝ) - 1) * u ^ (1 - (n : ℤ)) + (S / ((n : ℝ) + 1) - 1) * u ^ (-(n : ℤ))|
          ≤ |-(S / (n : ℝ) - 1) * u ^ (1 - (n : ℤ))| +
              |(S / ((n : ℝ) + 1) - 1) * u ^ (-(n : ℤ))| := abs_add_le _ _
        _ = |S / (n : ℝ) - 1| * u ^ (1 - (n : ℤ)) +
              |S / ((n : ℝ) + 1) - 1| * u ^ (-(n : ℤ)) := by
            rw [abs_mul, abs_neg, abs_of_nonneg (zpow_pos hu_pos _).le,
              abs_mul, abs_of_nonneg (zpow_pos hu_pos _).le]
        _ ≤ |S / (n : ℝ) - 1| * 1 + |S / ((n : ℝ) + 1) - 1| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hz2 (abs_nonneg _))
        _ = B := by simp only [B]; ring
    have halg : a * (hwangSingerProfile n S u)⁻¹ - u⁻¹ =
        (a * u - hwangSingerProfile n S u) / (hwangSingerProfile n S u * u) := by
      field_simp [hφ_pos.ne', hu_pos.ne']
    rw [halg, abs_div, abs_sub_comm, abs_of_pos (mul_pos hφ_pos hu_pos)]
    have hden_ge : (a / 2) * u ^ 2 ≤ hwangSingerProfile n S u * u := by
      have := mul_le_mul_of_nonneg_right hφ_lo hu_pos.le
      nlinarith
    have hden_pos : 0 < (a / 2) * u ^ 2 := by positivity
    calc
      |hwangSingerProfile n S u - a * u| / (hwangSingerProfile n S u * u)
        ≤ B / ((a / 2) * u ^ 2) :=
          div_le_div₀ (by positivity) hrem hden_pos hden_ge
      _ = K * (u ^ 2)⁻¹ := by simp only [K]; field_simp [ha_pos.ne', hu_pos.ne']
  have hcont_diff : ContinuousOn (fun u ↦ a * (hwangSingerProfile n S u)⁻¹ - u⁻¹) (uIcc T τ) :=
    (continuousOn_const.mul (hcont_inv.mono hsub2)).sub
      (continuousOn_id.inv₀ fun u hu ↦ by
        rw [uIcc_of_le hτ] at hu; exact (lt_of_lt_of_le hT_pos hu.1).ne')
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ K * (u ^ 2)⁻¹) (uIcc T τ) :=
    continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun u hu ↦ by
      rw [uIcc_of_le hτ] at hu; exact pow_ne_zero 2 (lt_of_lt_of_le hT_pos hu.1).ne')
  have hnorm_bound : |∫ u in T..τ, (a * (hwangSingerProfile n S u)⁻¹ - u⁻¹)| ≤ K := by
    have h1 : |∫ u in T..τ, (a * (hwangSingerProfile n S u)⁻¹ - u⁻¹)| ≤
        ∫ u in T..τ, |a * (hwangSingerProfile n S u)⁻¹ - u⁻¹| := by
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun u ↦ a * (hwangSingerProfile n S u)⁻¹ - u⁻¹) hτ
      simpa only [Real.norm_eq_abs] using hni
    have h2 : ∫ u in T..τ, |a * (hwangSingerProfile n S u)⁻¹ - u⁻¹| ≤
        ∫ u in T..τ, K * (u ^ 2)⁻¹ :=
      intervalIntegral.integral_mono_on hτ (hcont_diff.abs).intervalIntegrable
        hcont_rhs.intervalIntegrable hpt
    have h3 : ∫ u in T..τ, K * (u ^ 2)⁻¹ = K * (T⁻¹ - τ⁻¹) := by
      have hderiv : ∀ u ∈ uIcc T τ, HasDerivAt (fun x ↦ -K * x⁻¹) (K * (u ^ 2)⁻¹) u := by
        intro u hu
        rw [uIcc_of_le hτ] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hT_pos hu.1
        have hd := (hasDerivAt_inv hu_pos.ne').const_mul (-K)
        have hval : -K * -(u ^ 2)⁻¹ = K * (u ^ 2)⁻¹ := by ring
        exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable]
      ring
    have h4 : K * (T⁻¹ - τ⁻¹) ≤ K := by
      have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT_gt1.le
      have hτinv : 0 ≤ τ⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hT_pos hτ).le
      nlinarith
    linarith
  rw [hdiff_int]
  calc
    |(a * momentumCoord (hwangSingerProfile n S) τ₀ T - Real.log T) +
        ∫ u in T..τ, (a * (hwangSingerProfile n S u)⁻¹ - u⁻¹)|
      ≤ |a * momentumCoord (hwangSingerProfile n S) τ₀ T - Real.log T| +
          |∫ u in T..τ, (a * (hwangSingerProfile n S u)⁻¹ - u⁻¹)| := abs_add_le _ _
    _ ≤ C := by simp only [C]; linarith

private lemma hwangSingerProfile_zero_pinch (n : ℕ) {u : ℝ} (hu : 2 ≤ u) :
    (1 / 2 : ℝ) * u ^ (1 - (n : ℤ)) ≤ hwangSingerProfile n 0 u ∧
      hwangSingerProfile n 0 u ≤ u ^ (1 - (n : ℤ)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le two_pos hu
  rw [hwangSingerProfile_zero_eq]
  have hfac : u ^ (1 - (n : ℤ)) - u ^ (-(n : ℤ)) = u ^ (1 - (n : ℤ)) * (1 - u⁻¹) := by
    have : u ^ (-(n : ℤ)) = u ^ (1 - (n : ℤ)) * u⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hu_pos.ne']
      congr 1; ring
    rw [this]; ring
  rw [hfac]
  have huinv_le : u⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos hu
  have hpow_pos : 0 < u ^ (1 - (n : ℤ)) := zpow_pos hu_pos _
  constructor <;> nlinarith [inv_pos.mpr hu_pos]

/-- **Zero scalar curvature ($S = 0$) fiber-distance asymptotics**:
for $n \ge 1$ and $\tau_0 > 1$, $\varphi_{n, 0}(\tau) = \tau^{1-n} - \tau^{-n}$ satisfies
$d_{n, 0, \tau_0}(\tau) = \Theta(\tau^{(n+1)/2})$ (equivalently $\tau = \Theta(d^{2/(n+1)})$
and $\tau^{n+1} = \Theta(d^2)$) as $\tau \to +\infty$. -/
public theorem hwangSingerFiberDist_zero_bounds {n : ℕ} (hn : 1 ≤ n)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    ∃ (c₁ c₂ T : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ τ₀ ≤ T ∧
      ∀ τ : ℝ, T ≤ τ →
        c₁ * τ ^ (((n : ℝ) + 1) / 2) ≤ hwangSingerFiberDist n 0 τ₀ τ ∧
          hwangSingerFiberDist n 0 τ₀ τ ≤ c₂ * τ ^ (((n : ℝ) + 1) / 2) := by
  let T₁ : ℝ := max τ₀ 2
  have hT₁_ge_τ₀ : τ₀ ≤ T₁ := le_max_left _ _
  have hT₁_ge2 : 2 ≤ T₁ := le_max_right _ _
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le one_lt_two hT₁_ge2
  have hT₁_pos : 0 < T₁ := lt_trans zero_lt_one hT₁_gt1
  let D₀ : ℝ := hwangSingerFiberDist n 0 τ₀ T₁
  have hD₀_nn : 0 ≤ D₀ :=
    intervalIntegral.integral_nonneg hT₁_ge_τ₀ fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcont_inv : ContinuousOn (fun u ↦ (Real.sqrt (hwangSingerProfile n 0 u))⁻¹) (Ioi 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_hwangSingerProfile n 0).mono fun _ hu ↦ lt_trans zero_lt_one hu)).inv₀
      fun _ hu ↦ (Real.sqrt_pos.mpr (hwangSingerProfile_pos hn le_rfl hu)).ne'
  let p : ℝ := ((n : ℝ) + 1) / 2
  have hp_pos : 0 < p := by positivity
  have htail : ∀ τ : ℝ, T₁ ≤ τ →
      (1 / p) * (τ ^ p - T₁ ^ p) ≤
        ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ ∧
      ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ ≤
        (Real.sqrt 2 / p) * (τ ^ p - T₁ ^ p) := by
    intro τ hτ
    have hsub : uIcc T₁ τ ⊆ Ioi 1 := by
      rw [uIcc_of_le hτ]; exact fun u hu ↦ lt_of_lt_of_le hT₁_gt1 hu.1
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ u ^ (p - 1)) (uIcc T₁ τ) :=
      continuousOn_id.rpow_const fun u hu ↦ by
        rw [uIcc_of_le hτ] at hu; exact Or.inl (lt_of_lt_of_le hT₁_pos hu.1).ne'
    have hcalc : ∫ u in T₁..τ, u ^ (p - 1) = (1 / p) * (τ ^ p - T₁ ^ p) := by
      have hderiv : ∀ u ∈ uIcc T₁ τ, HasDerivAt (fun x ↦ (1 / p) * x ^ p) (u ^ (p - 1)) u := by
        intro u hu
        rw [uIcc_of_le hτ] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
        have hd := (Real.hasDerivAt_rpow_const (p := p) (x := u) (Or.inl hu_pos.ne')).const_mul
          (1 / p)
        have hval : (1 / p) * (p * u ^ (p - 1)) = u ^ (p - 1) := by field_simp [hp_pos.ne']
        exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_pow.intervalIntegrable]
      ring
    have hpow_eq : ∀ u : ℝ, 0 < u → (Real.sqrt (u ^ (1 - (n : ℤ))))⁻¹ = u ^ (p - 1) := by
      intro u hu
      rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
      congr 1; simp only [p]; push_cast; ring
    have hlo : ∀ u ∈ Icc T₁ τ, u ^ (p - 1) ≤ (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
      have hu1 : 1 < u := lt_of_lt_of_le hT₁_gt1 hu.1
      rw [← hpow_eq u hu_pos]
      exact inv_anti₀ (Real.sqrt_pos.mpr (hwangSingerProfile_pos hn le_rfl hu1))
        (Real.sqrt_le_sqrt (hwangSingerProfile_zero_pinch n (le_trans hT₁_ge2 hu.1)).2)
    have hhi : ∀ u ∈ Icc T₁ τ,
        (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ ≤ Real.sqrt 2 * u ^ (p - 1) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
      have hle := (hwangSingerProfile_zero_pinch n (le_trans hT₁_ge2 hu.1)).1
      have hstep := inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by norm_num) (zpow_pos hu_pos _)))
        (Real.sqrt_le_sqrt hle)
      have hrew : (Real.sqrt ((1 / 2 : ℝ) * u ^ (1 - (n : ℤ))))⁻¹ =
          Real.sqrt 2 * u ^ (p - 1) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, Real.sqrt_inv, mul_inv_rev,
          inv_inv, mul_comm, hpow_eq u hu_pos]
      rwa [hrew] at hstep
    constructor
    · rw [← hcalc]
      exact intervalIntegral.integral_mono_on hτ hcont_pow.intervalIntegrable
        (hcont_inv.mono hsub).intervalIntegrable hlo
    · have hmul : ∫ u in T₁..τ, Real.sqrt 2 * u ^ (p - 1) =
          (Real.sqrt 2 / p) * (τ ^ p - T₁ ^ p) := by
        rw [intervalIntegral.integral_const_mul, hcalc]; ring
      rw [← hmul]
      exact intervalIntegral.integral_mono_on hτ (hcont_inv.mono hsub).intervalIntegrable
        (continuousOn_const.mul hcont_pow).intervalIntegrable hhi
  let T : ℝ := 2 * T₁
  have hT_ge_T₁ : T₁ ≤ T := by linarith
  have hT_ge_τ₀ : τ₀ ≤ T := le_trans hT₁_ge_τ₀ hT_ge_T₁
  have hp_ge1 : (1 : ℝ) ≤ p := by
    simp only [p]
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  let c₁ : ℝ := (1 / p) * (1 / 2)
  let c₂ : ℝ := Real.sqrt 2 / p + D₀ / T₁ ^ p
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₁, c₂, T, hc₁, hc₂, hT_ge_τ₀, fun τ hτ ↦ ?_⟩
  have hτ_ge_T₁ : T₁ ≤ τ := le_trans hT_ge_T₁ hτ
  have hsplit : hwangSingerFiberDist n 0 τ₀ τ =
      D₀ + ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ :=
    integral_split_on_Ioi_one hcont_inv hτ₀ hT₁_ge_τ₀ hτ_ge_T₁
  have ⟨hlo, hhi⟩ := htail τ hτ_ge_T₁
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_ge1
  have hhalf : 2 * T₁ ^ p ≤ τ ^ p := by
    calc
      2 * T₁ ^ p ≤ (2 : ℝ) ^ p * T₁ ^ p :=
        mul_le_mul_of_nonneg_right h2p (Real.rpow_pos_of_pos hT₁_pos p).le
      _ = (2 * T₁) ^ p := (Real.mul_rpow (by norm_num) hT₁_pos.le).symm
      _ ≤ τ ^ p := Real.rpow_le_rpow (by positivity) hτ hp_pos.le
  have hD₀_le : D₀ ≤ (D₀ / T₁ ^ p) * τ ^ p := by
    have hTp : 0 < T₁ ^ p := Real.rpow_pos_of_pos hT₁_pos p
    have hle : T₁ ^ p ≤ τ ^ p := Real.rpow_le_rpow hT₁_pos.le hτ_ge_T₁ hp_pos.le
    calc
      D₀ = (D₀ / T₁ ^ p) * T₁ ^ p := by field_simp [hTp.ne']
      _ ≤ (D₀ / T₁ ^ p) * τ ^ p := mul_le_mul_of_nonneg_left hle (div_nonneg hD₀_nn hTp.le)
  rw [hsplit]
  constructor
  · have h1 : c₁ * τ ^ p ≤ (1 / p) * (τ ^ p - T₁ ^ p) := by
      have hstep : (1 / p) * (τ ^ p / 2) ≤ (1 / p) * (τ ^ p - T₁ ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hrew : (1 / p) * (τ ^ p / 2) = c₁ * τ ^ p := by simp only [c₁]; ring
      linarith
    exact show c₁ * τ ^ p ≤ D₀ + ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ by
      linarith
  · have hsub_le : τ ^ p - T₁ ^ p ≤ τ ^ p := by linarith [Real.rpow_pos_of_pos hT₁_pos p]
    have h1 : (Real.sqrt 2 / p) * (τ ^ p - T₁ ^ p) ≤ (Real.sqrt 2 / p) * τ ^ p :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    have hrew : c₂ * τ ^ p = (Real.sqrt 2 / p) * τ ^ p + (D₀ / T₁ ^ p) * τ ^ p := by
      simp only [c₂]; ring
    exact show D₀ + ∫ u in T₁..τ, (Real.sqrt (hwangSingerProfile n 0 u))⁻¹ ≤ c₂ * τ ^ p by
      linarith

/-- **Zero scalar curvature ($S = 0$) momentum-coordinate asymptotics**:
for $n \ge 1$ and $\tau_0 > 1$, $G_{\varphi_{n, 0}, \tau_0}(\tau) = \Theta(\tau^n)$
(equivalently $\tau^n = \Theta(s) = \Theta(\log |w|)$ and
$d = \Theta((\log |w|)^{(n+1)/(2n)})$) as $\tau \to +\infty$. -/
public theorem hwangSingerCoord_zero_bounds {n : ℕ} (hn : 1 ≤ n)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    ∃ (d₁ d₂ T : ℝ), 0 < d₁ ∧ 0 < d₂ ∧ τ₀ ≤ T ∧
      ∀ τ : ℝ, T ≤ τ →
        d₁ * τ ^ n ≤ momentumCoord (hwangSingerProfile n 0) τ₀ τ ∧
          momentumCoord (hwangSingerProfile n 0) τ₀ τ ≤ d₂ * τ ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let T₁ : ℝ := max τ₀ 2
  have hT₁_ge_τ₀ : τ₀ ≤ T₁ := le_max_left _ _
  have hT₁_ge2 : 2 ≤ T₁ := le_max_right _ _
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le one_lt_two hT₁_ge2
  have hT₁_pos : 0 < T₁ := lt_trans zero_lt_one hT₁_gt1
  let G₀ : ℝ := momentumCoord (hwangSingerProfile n 0) τ₀ T₁
  have hG₀_nn : 0 ≤ G₀ :=
    intervalIntegral.integral_nonneg hT₁_ge_τ₀ fun u hu ↦
      inv_nonneg.mpr (hwangSingerProfile_pos hn le_rfl (lt_of_lt_of_le hτ₀ hu.1)).le
  have hcont_inv : ContinuousOn (fun u ↦ (hwangSingerProfile n 0 u)⁻¹) (Ioi 1) :=
    ((continuousOn_hwangSingerProfile n 0).mono fun _ hu ↦ lt_trans zero_lt_one hu).inv₀
      fun _ hu ↦ (hwangSingerProfile_pos hn le_rfl hu).ne'
  have htail : ∀ τ : ℝ, T₁ ≤ τ →
      (1 / (n : ℝ)) * (τ ^ n - T₁ ^ n) ≤
        ∫ u in T₁..τ, (hwangSingerProfile n 0 u)⁻¹ ∧
      ∫ u in T₁..τ, (hwangSingerProfile n 0 u)⁻¹ ≤
        (2 / (n : ℝ)) * (τ ^ n - T₁ ^ n) := by
    intro τ hτ
    have hsub : uIcc T₁ τ ⊆ Ioi 1 := by
      rw [uIcc_of_le hτ]; exact fun u hu ↦ lt_of_lt_of_le hT₁_gt1 hu.1
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ u ^ (n - 1)) (uIcc T₁ τ) :=
      continuousOn_pow (n - 1)
    have hcalc : ∫ u in T₁..τ, u ^ (n - 1) = (1 / (n : ℝ)) * (τ ^ n - T₁ ^ n) := by
      have hderiv : ∀ u ∈ uIcc T₁ τ, HasDerivAt (fun x ↦ (1 / (n : ℝ)) * x ^ n) (u ^ (n - 1)) u :=
        fun u _ ↦ by
          have hd := (hasDerivAt_pow n u).const_mul (1 / (n : ℝ))
          have hval : (1 / (n : ℝ)) * ((n : ℝ) * u ^ (n - 1)) = u ^ (n - 1) := by
            field_simp [hn_pos.ne']
          exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_pow.intervalIntegrable]
      ring
    have hpow_eq : ∀ u : ℝ, 0 < u → (u ^ (1 - (n : ℤ)))⁻¹ = u ^ (n - 1) := by
      intro u _
      rw [← zpow_neg, neg_sub]
      have : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
    have hlo : ∀ u ∈ Icc T₁ τ, u ^ (n - 1) ≤ (hwangSingerProfile n 0 u)⁻¹ := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
      have hu1 : 1 < u := lt_of_lt_of_le hT₁_gt1 hu.1
      rw [← hpow_eq u hu_pos]
      exact inv_anti₀ (hwangSingerProfile_pos hn le_rfl hu1)
        (hwangSingerProfile_zero_pinch n (le_trans hT₁_ge2 hu.1)).2
    have hhi : ∀ u ∈ Icc T₁ τ, (hwangSingerProfile n 0 u)⁻¹ ≤ 2 * u ^ (n - 1) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₁_pos hu.1
      have hle := (hwangSingerProfile_zero_pinch n (le_trans hT₁_ge2 hu.1)).1
      have hstep := inv_anti₀ (mul_pos (by norm_num) (zpow_pos hu_pos _)) hle
      have hrew : ((1 / 2 : ℝ) * u ^ (1 - (n : ℤ)))⁻¹ = 2 * u ^ (n - 1) := by
        rw [mul_inv_rev, one_div, inv_inv, mul_comm, hpow_eq u hu_pos]
      rwa [hrew] at hstep
    constructor
    · rw [← hcalc]
      exact intervalIntegral.integral_mono_on hτ hcont_pow.intervalIntegrable
        (hcont_inv.mono hsub).intervalIntegrable hlo
    · have hmul : ∫ u in T₁..τ, 2 * u ^ (n - 1) = (2 / (n : ℝ)) * (τ ^ n - T₁ ^ n) := by
        rw [intervalIntegral.integral_const_mul, hcalc]; ring
      rw [← hmul]
      exact intervalIntegral.integral_mono_on hτ (hcont_inv.mono hsub).intervalIntegrable
        (continuousOn_const.mul hcont_pow).intervalIntegrable hhi
  let T : ℝ := 2 * T₁
  have hT_ge_T₁ : T₁ ≤ T := by linarith
  have hT_ge_τ₀ : τ₀ ≤ T := le_trans hT₁_ge_τ₀ hT_ge_T₁
  let d₁ : ℝ := 1 / (2 * (n : ℝ))
  let d₂ : ℝ := 2 / (n : ℝ) + G₀ / T₁ ^ n
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  refine ⟨d₁, d₂, T, hd₁, hd₂, hT_ge_τ₀, fun τ hτ ↦ ?_⟩
  have hτ_ge_T₁ : T₁ ≤ τ := le_trans hT_ge_T₁ hτ
  have hsplit : momentumCoord (hwangSingerProfile n 0) τ₀ τ =
      G₀ + ∫ u in T₁..τ, (hwangSingerProfile n 0 u)⁻¹ :=
    integral_split_on_Ioi_one hcont_inv hτ₀ hT₁_ge_τ₀ hτ_ge_T₁
  have ⟨hlo, hhi⟩ := htail τ hτ_ge_T₁
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hhalf : 2 * T₁ ^ n ≤ τ ^ n := by
    calc
      2 * T₁ ^ n ≤ (2 : ℝ) ^ n * T₁ ^ n :=
        mul_le_mul_of_nonneg_right h2n (pow_pos hT₁_pos n).le
      _ = (2 * T₁) ^ n := (mul_pow 2 T₁ n).symm
      _ ≤ τ ^ n := pow_le_pow_left₀ (by positivity) hτ n
  have hG₀_le : G₀ ≤ (G₀ / T₁ ^ n) * τ ^ n := by
    have hTn : 0 < T₁ ^ n := pow_pos hT₁_pos n
    have hle : T₁ ^ n ≤ τ ^ n := pow_le_pow_left₀ hT₁_pos.le hτ_ge_T₁ n
    calc
      G₀ = (G₀ / T₁ ^ n) * T₁ ^ n := by field_simp [hTn.ne']
      _ ≤ (G₀ / T₁ ^ n) * τ ^ n := mul_le_mul_of_nonneg_left hle (div_nonneg hG₀_nn hTn.le)
  rw [hsplit]
  constructor
  · have h1 : (1 / (n : ℝ)) * (τ ^ n / 2) ≤ (1 / (n : ℝ)) * (τ ^ n - T₁ ^ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / (n : ℝ)) * (τ ^ n / 2) = d₁ * τ ^ n := by simp only [d₁]; ring
    linarith
  · have hsub_le : τ ^ n - T₁ ^ n ≤ τ ^ n := by linarith [pow_pos hT₁_pos n]
    have h1 : (2 / (n : ℝ)) * (τ ^ n - T₁ ^ n) ≤ (2 / (n : ℝ)) * τ ^ n :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    simp only [d₂]
    linarith

end HwangSingerAsymptotics

end Real
