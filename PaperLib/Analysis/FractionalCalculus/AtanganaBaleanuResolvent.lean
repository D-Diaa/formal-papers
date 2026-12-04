module

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuRight
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion
import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Atangana–Baleanu Laplace Transform and Scalar Linear Resolvent

Develops the unilateral real Laplace transform of the left-sided Atangana–Baleanu–Caputo (ABC)
derivative and the closed-form Mittag-Leffler resolvent, nonnegativity, and constant-forcing
comparison principles for both Volterra-level AB integral equations and classical $C^1$ linear ABC
differential equations under standard Lean axioms:

1. **Unilateral real Laplace transform and sharpness witness**:
   exact Laplace transform formula
   $\mathcal{L}_{\mathbb{R}}\{\prescript{\mathrm{ABC}}{0}D^\alpha f\}(s) =
   \frac{B}{1 - \alpha}\frac{s^\alpha \mathcal{L}_{\mathbb{R}}\{f\}(s) - s^{\alpha - 1} f(0)}
   {s^\alpha + \frac{\alpha}{1 - \alpha}}$
   with initial-data exponent $s^{\alpha - 1}$, together with an explicit constant-function
   counterexample refuting the naive $s^\alpha f(0)$ formula.
2. **Volterra-level scalar linear AB resolvent and comparison**:
   closed-form Mittag-Leffler variation-of-constants representation for continuous solutions of
   $u(t) = u_0 + \prescript{\mathrm{AB}}{a}I^\alpha(f - \mu u)(t)$ on $[a, b]$ without $C^1$
   differentiability hypotheses, nonnegativity under nonnegative data, and constant-forcing upper
   bounds.
3. **Classical $C^1$ scalar linear ABC resolvent and invariant-region bounds**:
   closed-form Mittag-Leffler resolvent and comparison corollaries for
   $(\prescript{\mathrm{ABC}}{a}D^\alpha u)(t) + \mu u(t) = f(t)$ and
   $(\prescript{\mathrm{ABC}}{a}D^\alpha u)(t) \le c - \mu u(t)$ on $[a, b]$.

## Main declarations

- `LaplaceTransform.realLaplaceTransform_abcDeriv`, `Real.not_eq_naive_laplace_abcDeriv`:
  unilateral real Laplace transform of `MeasureTheory.abcDeriv` and sharpness witness for the
  $s^{\alpha - 1} f(0)$ initial-value term.
- `Real.abVolterra_linear_resolvent`, `Real.abVolterra_linear_nonneg`,
  `Real.abVolterra_linear_le_const`, `Real.abVolterra_linear_le_const_of_le`:
  Volterra-level Mittag-Leffler resolvent, nonnegativity, and constant-forcing comparison bounds
  for continuous solutions.
- `Real.abc_linear_resolvent`, `Real.abc_linear_le_const`, `Real.abc_linear_le_const_of_le`:
  classical $C^1$ linear ABC resolvent and constant-forcing comparison bounds.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Unilateral Real Laplace Transform and Sharpness Witness -/

namespace LaplaceTransform

private lemma realLaplaceTransform_deriv_of_tendsto {s : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hd_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv f t) (Ioi 0))
    (htop : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (𝓝 0)) :
    realLaplaceTransform (deriv f) s = s * realLaplaceTransform f s - f 0 := by
  let e : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  have he_diff : ∀ t : ℝ, HasDerivAt e (-s * e t) t := fun t ↦
    ((Real.hasDerivAt_exp (-s * t)).comp t ((hasDerivAt_id t).const_mul (-s))).congr_deriv
      (by ring)
  have hε_eq : ∀ ε > 0, (∫ t in Ioi ε, e t * deriv f t) =
      s * (∫ t in Ioi ε, e t * f t) - e ε * f ε := fun ε hε ↦ by
    have hR : ∀ R, ε ≤ R → (∫ t in ε..R, e t * deriv f t) =
        s * (∫ t in ε..R, e t * f t) + e R * f R - e ε * f ε := fun R hεR ↦ by
      have hI : ∀ {k : ℝ → ℝ}, IntegrableOn k (Ioi 0) → IntervalIntegrable k volume ε R :=
        fun hk ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mpr
          (hk.mono_set fun _ hx ↦ hε.trans hx.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ e t * f t)
        (fun t ht ↦ by
          rw [uIcc_of_le hεR] at ht
          exact ((he_diff t).mul (hf_diff t (lt_of_lt_of_le hε ht.1)).hasDerivAt).congr_deriv
            (by ring))
        (((hI hf_int).const_mul (-s)).add (hI hd_int))
      rw [intervalIntegral.integral_add ((hI hf_int).const_mul (-s)) (hI hd_int),
        intervalIntegral.integral_const_mul] at hftc
      linear_combination hftc
    simpa only [add_zero] using tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi ε (hd_int.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).congr' (by filter_upwards [eventually_ge_atTop ε] with R hεR using hR R hεR))
      ((((intervalIntegral_tendsto_integral_Ioi ε (hf_int.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).const_mul s).add htop).sub (tendsto_const_nhds (x := e ε * f ε)))
  have htend_int : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioi (0 : ℝ)) →
      Tendsto (fun ε : ℝ ↦ ∫ t in Ioi ε, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
    fun {g} hg ↦ by
      refine (tendsto_integral_filter_of_dominated_convergence
        (F := fun ε t ↦ (Ioi ε).indicator g t)
        (fun t ↦ ‖g t‖) (Eventually.of_forall fun _ ↦ hg.1.indicator measurableSet_Ioi)
        (Eventually.of_forall fun ε ↦ Eventually.of_forall fun t ↦ by
          by_cases h : t ∈ Ioi ε <;> simp [h]) hg.norm ?_).congr' (by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [integral_indicator measurableSet_Ioi,
            Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hε.le)])
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε using
          (indicator_of_mem (hε.2 : t ∈ Ioi ε) g).symm)
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf_cont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 1) := by
    simpa [e] using ((by fun_prop : Continuous e).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  simpa only [one_mul] using tendsto_nhds_unique
    ((htend_int hd_int).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hε_eq ε hε))
    (((htend_int hf_int).const_mul s).sub (he0.mul hf0))

/-- **Unilateral real Laplace transform of the left-sided ABC Caputo derivative**: for
$0 < \alpha < 1$, $s > 0$ satisfying $\frac{\alpha}{1 - \alpha} < s^\alpha$, and $f$ continuous
on $[0, \infty)$ and differentiable on $(0, \infty)$ with damped integrability of $f$ and $f'$
and $\lim_{t \to \infty} e^{-s t} f(t) = 0$,
$\mathcal{L}_{\mathbb{R}}\{\prescript{\mathrm{ABC}}{0}D^\alpha f\}(s) =
\frac{B}{1 - \alpha}\frac{s^\alpha \mathcal{L}_{\mathbb{R}}\{f\}(s) - s^{\alpha - 1} f(0)}
{s^\alpha + \frac{\alpha}{1 - \alpha}}$. -/
theorem realLaplaceTransform_abcDeriv {α B s : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hs_dom : α / (1 - α) < s ^ α)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hd_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv f t) (Ioi 0))
    (htop : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (𝓝 0)) :
    realLaplaceTransform (MeasureTheory.abcDeriv α B 0 f) s =
      (B / (1 - α)) * (s ^ α * realLaplaceTransform f s - s ^ (α - 1) * f 0) /
        (s ^ α + α / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hω : |-α / (1 - α)| < s ^ α := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hα0.le h1α.le)]
    exact hs_dom
  have hpull : realLaplaceTransform (MeasureTheory.abcDeriv α B 0 f) s =
      (B / (1 - α)) *
        realLaplaceTransform (MeasureTheory.prabhakarIntegral α 1 (-α / (1 - α)) 1 0 (deriv f))
          s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [MeasureTheory.abcDeriv_def, smul_eq_mul]; ring
  rw [hpull, realLaplaceTransform_prabhakarIntegral hα0 one_pos hs hω hd_int,
    realLaplaceTransform_deriv_of_tendsto hf_cont hf_diff hf_int hd_int htop]
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hden_pos : 0 < s ^ α + α / (1 - α) := add_pos hsα_pos (div_pos hα0 h1α)
  have hfac_pos : 0 < 1 + α / (1 - α) * (s ^ α)⁻¹ := by positivity
  rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg hs.le, Real.rpow_sub hs, Real.rpow_one,
    show (-α / (1 - α)) * (s ^ α)⁻¹ = -(α / (1 - α) * (s ^ α)⁻¹) by ring, sub_neg_eq_add]
  field_simp [hs.ne', h1α.ne', hsα_pos.ne', hden_pos.ne', hfac_pos.ne']

end LaplaceTransform

/-! ### Part 2: Scalar Linear AB Volterra and ABC Differential Resolvents -/

namespace Real

/-- Sharpness witness showing that the $s^{\alpha - 1} f(0)$ initial-value exponent in
`LaplaceTransform.realLaplaceTransform_abcDeriv` cannot be replaced by $s^\alpha f(0)$: at
$\alpha = 1/2$, $B = 1$, $s = 2$, and $f \equiv 1$, the Laplace transform of
$\prescript{\mathrm{ABC}}{0}D^{1/2}(1)$ vanishes while the naive formula with $s^\alpha f(0)$ is
strictly negative. -/
theorem not_eq_naive_laplace_abcDeriv :
    LaplaceTransform.realLaplaceTransform
        (MeasureTheory.abcDeriv (1 / 2) 1 0 (fun _ ↦ (1 : ℝ))) 2 ≠
      (1 / (1 - (1 / 2 : ℝ))) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) *
          LaplaceTransform.realLaplaceTransform (fun _ ↦ (1 : ℝ)) 2 -
          (2 : ℝ) ^ (1 / 2 : ℝ) * 1) /
        ((2 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 - 1 / 2)) := by
  have hlhs : LaplaceTransform.realLaplaceTransform
      (MeasureTheory.abcDeriv (1 / 2) 1 0 (fun _ ↦ (1 : ℝ))) 2 = 0 := by
    rw [show MeasureTheory.abcDeriv (1 / 2) 1 0 (fun _ ↦ (1 : ℝ)) = 0 from
      funext fun t ↦ MeasureTheory.abcDeriv_const _ _ _ _ _,
      LaplaceTransform.realLaplaceTransform_zero]
  have hlap1 : LaplaceTransform.realLaplaceTransform (fun _ ↦ (1 : ℝ)) 2 = 1 / 2 := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 two_pos
    simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one, one_div, neg_mul]
      using hcomp
  have hrhs_neg : (1 / (1 - (1 / 2 : ℝ))) *
      ((2 : ℝ) ^ (1 / 2 : ℝ) *
        LaplaceTransform.realLaplaceTransform (fun _ ↦ (1 : ℝ)) 2 -
        (2 : ℝ) ^ (1 / 2 : ℝ) * 1) /
      ((2 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 - 1 / 2)) < 0 := by
    rw [hlap1]
    have h2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
    have hnum : (1 / (1 - (1 / 2 : ℝ))) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2) - (2 : ℝ) ^ (1 / 2 : ℝ) * 1) =
        -((2 : ℝ) ^ (1 / 2 : ℝ)) := by ring
    have hden : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 - 1 / 2) := by positivity
    rw [hnum, neg_div]
    exact neg_lt_zero.mpr (div_pos h2 hden)
  rw [hlhs]
  exact hrhs_neg.ne'

private lemma kernel_identity_resolvent {α lam d : ℝ} (hα0 : 0 < α) (hd : 0 < d) :
    Real.prabhakarKernel α α (-lam) 0 d - lam * Real.prabhakarKernel α (α + α) (-lam) 1 d =
      Real.prabhakarKernel α α (-lam) 1 d := by
  have hml := Real.mul_mittagLeffler_add_left hα0 α (-lam * d ^ α)
  rw [Real.prabhakarKernel_zero_gamma, Real.prabhakarKernel_def, Real.prabhakarKernel_def,
    Real.prabhakar_one_gamma, Real.prabhakar_one_gamma,
    show α + α - 1 = (α - 1) + α by ring, Real.rpow_add hd]
  have hid : -lam * (d ^ (α - 1) * d ^ α * Real.mittagLeffler α (α + α) (-lam * d ^ α)) =
      d ^ (α - 1) * ((-lam * d ^ α) * Real.mittagLeffler α (α + α) (-lam * d ^ α)) := by
    ring
  calc d ^ (α - 1) / Real.Gamma α -
        lam * (d ^ (α - 1) * d ^ α * Real.mittagLeffler α (α + α) (-lam * d ^ α))
      = d ^ (α - 1) * (Real.Gamma α)⁻¹ +
          (-lam * (d ^ (α - 1) * d ^ α * Real.mittagLeffler α (α + α) (-lam * d ^ α))) := by
        rw [div_eq_mul_inv]; ring
    _ = d ^ (α - 1) * (Real.Gamma α)⁻¹ +
          d ^ (α - 1) * (Real.mittagLeffler α α (-lam * d ^ α) - (Real.Gamma α)⁻¹) := by
        rw [hid, hml]
    _ = d ^ (α - 1) * Real.mittagLeffler α α (-lam * d ^ α) := by ring

private lemma integral_rpow_mul_mittagLeffler_self {α lam a t : ℝ} (hα0 : 0 < α) (hat : a ≤ t) :
    lam * ∫ s in a..t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) =
      1 - Real.mittagLefflerOne α (-lam * (t - a) ^ α) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [Real.zero_rpow hα0.ne']
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun v ↦ v ^ (α - 1) * Real.mittagLeffler α α (-lam * v ^ α)) t (a := a) (b := t)
  simp only [sub_self] at hcomp
  rw [hcomp, ← intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun v ↦ -Real.mittagLefflerOne α (-lam * v ^ α)
  have hF_cont : ContinuousOn F (Icc 0 (t - a)) :=
    ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).neg.continuousOn
  have hF_deriv : ∀ v ∈ Ioo 0 (t - a),
      HasDerivAt F (lam * (v ^ (α - 1) * Real.mittagLeffler α α (-lam * v ^ α))) v :=
    fun v hv ↦ by
      have hd := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-lam) hv.1).neg
      refine hd.congr_deriv ?_
      ring
  have hF_int : IntervalIntegrable
      (fun v ↦ lam * (v ^ (α - 1) * Real.mittagLeffler α α (-lam * v ^ α))) volume 0 (t - a) := by
    have hpow : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 1)) volume 0 (t - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hml : ContinuousOn (fun v ↦ Real.mittagLeffler α α (-lam * v ^ α)) (Icc 0 (t - a)) :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦
          Or.inr hα0.le))
    exact (hpow.mul_continuousOn (uIcc_of_le (sub_pos.mpr hlt).le ▸ hml)).const_mul lam
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_pos.mpr hlt).le
    hF_cont hF_deriv hF_int
  rw [hftc]
  dsimp only [F]
  rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero]
  ring

private lemma rlIntegral_sub_mul_prabhakarIntegral_eq {α lam a b t : ℝ} {w : ℝ → ℝ}
    (hα0 : 0 < α) (hw : ContinuousOn w (Icc a b)) (ht : t ∈ Icc a b) :
    MeasureTheory.riemannLiouvilleIntegral α a w t -
        lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a
          (MeasureTheory.riemannLiouvilleIntegral α a w) t =
      MeasureTheory.prabhakarIntegral α α (-lam) 1 a w t := by
  have hsemi : MeasureTheory.prabhakarIntegral α α (-lam) 1 a
      (MeasureTheory.riemannLiouvilleIntegral α a w) t =
      MeasureTheory.prabhakarIntegral α (α + α) (-lam) 1 a w t := by
    rw [show MeasureTheory.riemannLiouvilleIntegral α a w =
        MeasureTheory.prabhakarIntegral α α (-lam) 0 a w from
          funext fun y ↦ (MeasureTheory.prabhakarIntegral_zero_gamma α α (-lam) a w y).symm,
      MeasureTheory.prabhakarIntegral_prabhakarIntegral hα0 hα0 hα0 hw ht, add_zero]
  have hw_at : ContinuousOn w (Icc a t) := hw.mono (Icc_subset_Icc_right ht.2)
  have hint1 : IntegrableOn
      (fun s ↦ Real.prabhakarKernel α α (-lam) 0 (t - s) • w s) (Ioo a t) :=
    MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0 hw_at
  have hint2 : IntegrableOn
      (fun s ↦ lam • (Real.prabhakarKernel α (α + α) (-lam) 1 (t - s) • w s)) (Ioo a t) :=
    (MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn hα0 (add_pos hα0 hα0)
      hw_at).smul lam
  rw [hsemi, ← MeasureTheory.prabhakarIntegral_zero_gamma α α (-lam) a w t,
    MeasureTheory.prabhakarIntegral_def, MeasureTheory.prabhakarIntegral_def,
    MeasureTheory.prabhakarIntegral_def, ← smul_eq_mul, ← integral_smul, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← kernel_identity_resolvent hα0 (sub_pos.mpr hs.2)]
  ring

private lemma rlVolterra_linear_resolvent {α B μ a b u₀ : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hD : 0 < (1 - α) * μ + B)
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (hvolterra : ∀ s ∈ Icc a b,
      u s + (α * μ / ((1 - α) * μ + B)) * MeasureTheory.riemannLiouvilleIntegral α a u s =
        (B / ((1 - α) * μ + B)) * u₀ + ((1 - α) / ((1 - α) * μ + B)) * f s +
          (α / ((1 - α) * μ + B)) * MeasureTheory.riemannLiouvilleIntegral α a f s) :
    ∀ t ∈ Icc a b,
      u t = (B / ((1 - α) * μ + B)) * u₀ *
          Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) +
        ((1 - α) / ((1 - α) * μ + B)) * f t +
        (α * B / ((1 - α) * μ + B) ^ 2) * ∫ s in a..t,
          (t - s) ^ (α - 1) *
            Real.mittagLeffler α α (-(α * μ / ((1 - α) * μ + B)) * (t - s) ^ α) * f s := by
  let D : ℝ := (1 - α) * μ + B
  let lam : ℝ := α * μ / D
  let g : ℝ → ℝ := fun s ↦
    (B / D) * u₀ + ((1 - α) / D) * f s + (α / D) * MeasureTheory.riemannLiouvilleIntegral α a f s
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hrlu_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral α a u) (Icc a b) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hab hu_cont
  have hrlf_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral α a f) (Icc a b) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hab hf_cont
  have hE_lhs : MeasureTheory.prabhakarIntegral α α (-lam) 1 a
      (fun s ↦ u s + lam * MeasureTheory.riemannLiouvilleIntegral α a u s) t =
      MeasureTheory.prabhakarIntegral α α (-lam) 1 a u t +
        lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a
          (MeasureTheory.riemannLiouvilleIntegral α a u) t := by
    change MeasureTheory.prabhakarIntegral α α (-lam) 1 a
        (u + lam • MeasureTheory.riemannLiouvilleIntegral α a u) t = _
    rw [MeasureTheory.prabhakarIntegral_add
        (MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0
          (hu_cont.mono (Icc_subset_Icc_right ht.2)))
        (MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0
          ((hrlu_cont.mono (Icc_subset_Icc_right ht.2)).const_smul lam)),
      MeasureTheory.prabhakarIntegral_const_smul, smul_eq_mul]
  have hE_g : MeasureTheory.prabhakarIntegral α α (-lam) 1 a g t =
      MeasureTheory.prabhakarIntegral α α (-lam) 1 a (fun _ ↦ (B / D) * u₀) t +
        ((1 - α) / D) * MeasureTheory.prabhakarIntegral α α (-lam) 1 a f t +
        (α / D) * MeasureTheory.prabhakarIntegral α α (-lam) 1 a
          (MeasureTheory.riemannLiouvilleIntegral α a f) t := by
    have h1 := MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn
      (ρ := α) (μ := α) (ω := -lam) (γ := 1) (a := a) (x := t) (f := fun _ ↦ (B / D) * u₀)
      hα0 hα0 continuousOn_const
    have h2 := MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn
      (ρ := α) (μ := α) (ω := -lam) (γ := 1) (a := a) (x := t) (f := fun s ↦ ((1 - α) / D) * f s)
      hα0 hα0 (continuousOn_const.mul (hf_cont.mono (Icc_subset_Icc_right ht.2)))
    have h3 := MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn
      (ρ := α) (μ := α) (ω := -lam) (γ := 1) (a := a) (x := t)
      (f := fun s ↦ (α / D) * MeasureTheory.riemannLiouvilleIntegral α a f s)
      hα0 hα0 (continuousOn_const.mul (hrlf_cont.mono (Icc_subset_Icc_right ht.2)))
    have hg_sum : g = (fun _ ↦ (B / D) * u₀) + (fun s ↦ ((1 - α) / D) * f s) +
        (fun s ↦ (α / D) * MeasureTheory.riemannLiouvilleIntegral α a f s) := rfl
    rw [hg_sum, MeasureTheory.prabhakarIntegral_add
        ((h1.add h2).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [smul_add])
          measurableSet_Ioo) h3,
      MeasureTheory.prabhakarIntegral_add h1 h2]
    change _ + MeasureTheory.prabhakarIntegral α α (-lam) 1 a (((1 - α) / D) • f) t +
        MeasureTheory.prabhakarIntegral α α (-lam) 1 a
          ((α / D) • MeasureTheory.riemannLiouvilleIntegral α a f) t = _
    rw [MeasureTheory.prabhakarIntegral_const_smul, MeasureTheory.prabhakarIntegral_const_smul,
      smul_eq_mul, smul_eq_mul]
  have hcongr_lhs : MeasureTheory.prabhakarIntegral α α (-lam) 1 a g t =
      MeasureTheory.prabhakarIntegral α α (-lam) 1 a
        (fun s ↦ u s + lam * MeasureTheory.riemannLiouvilleIntegral α a u s) t :=
    MeasureTheory.prabhakarIntegral_congr fun s hs ↦
      (hvolterra s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm
  have hu_from_g : u t = g t - lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a g t := by
    rw [hcongr_lhs, hE_lhs]
    have hvt : g t = u t + lam * MeasureTheory.riemannLiouvilleIntegral α a u t :=
      (hvolterra t ht).symm
    have hcan := rlIntegral_sub_mul_prabhakarIntegral_eq (lam := lam) hα0 hu_cont ht
    linear_combination -hvt - lam * hcan
  have hconst_eval : ((B / D) * u₀) -
      lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a (fun _ ↦ (B / D) * u₀) t =
      (B / D) * u₀ * Real.mittagLefflerOne α (-lam * (t - a) ^ α) := by
    have hpull : MeasureTheory.prabhakarIntegral α α (-lam) 1 a (fun _ ↦ (B / D) * u₀) t =
        ((B / D) * u₀) * ∫ s in a..t,
          (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) := by
      rw [MeasureTheory.prabhakarIntegral_eq_intervalIntegral ht.1,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakar_one_gamma]; ring
    rw [hpull]
    have hint_c := integral_rpow_mul_mittagLeffler_self (lam := lam) hα0 ht.1
    linear_combination -((B / D) * u₀) * hint_c
  have hf_int_eval : MeasureTheory.prabhakarIntegral α α (-lam) 1 a f t =
      ∫ s in a..t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s := by
    rw [MeasureTheory.prabhakarIntegral_eq_intervalIntegral ht.1]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
  have hf_can := rlIntegral_sub_mul_prabhakarIntegral_eq (lam := lam) hα0 hf_cont ht
  have hcoeff : (α / D - lam * ((1 - α) / D)) = α * B / D ^ 2 := by
    dsimp only [lam, D]
    field_simp [hD.ne']
    ring
  rw [hu_from_g, hE_g]
  dsimp only [g]
  calc (B / D) * u₀ + ((1 - α) / D) * f t +
        (α / D) * MeasureTheory.riemannLiouvilleIntegral α a f t -
        lam * (MeasureTheory.prabhakarIntegral α α (-lam) 1 a (fun _ ↦ (B / D) * u₀) t +
          ((1 - α) / D) * MeasureTheory.prabhakarIntegral α α (-lam) 1 a f t +
          (α / D) * MeasureTheory.prabhakarIntegral α α (-lam) 1 a
            (MeasureTheory.riemannLiouvilleIntegral α a f) t)
      = ((B / D) * u₀ -
          lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a (fun _ ↦ (B / D) * u₀) t) +
          ((1 - α) / D) * f t +
          (α / D) * (MeasureTheory.riemannLiouvilleIntegral α a f t -
            lam * MeasureTheory.prabhakarIntegral α α (-lam) 1 a
              (MeasureTheory.riemannLiouvilleIntegral α a f) t) -
          (lam * ((1 - α) / D)) * MeasureTheory.prabhakarIntegral α α (-lam) 1 a f t := by ring
    _ = (B / D) * u₀ * Real.mittagLefflerOne α (-lam * (t - a) ^ α) + ((1 - α) / D) * f t +
          (α / D - lam * ((1 - α) / D)) *
            MeasureTheory.prabhakarIntegral α α (-lam) 1 a f t := by
        rw [hconst_eval, hf_can]; ring
    _ = _ := by rw [hcoeff, hf_int_eval]

/-- **Volterra-level Mittag-Leffler resolvent for scalar linear AB integral equations**:
for $0 < \alpha < 1$, $B > 0$, $\mu > 0$, and continuous $u, f : \mathbb{R} \to \mathbb{R}$ on
$[a, b]$ satisfying $u(t) = u_0 + \prescript{\mathrm{AB}}{a}I^\alpha(f - \mu u)(t)$ on $[a, b]$,
with $D = (1 - \alpha)\mu + B$ and $\lambda = \alpha \mu / D$,
$$u(t) = \frac{B}{D} u_0 E_\alpha\!\bigl(-\lambda (t - a)^\alpha\bigr) +
\frac{1 - \alpha}{D} f(t) + \frac{\alpha B}{D^2}
\int_a^t (t - s)^{\alpha - 1} E_{\alpha, \alpha}\!\bigl(-\lambda (t - s)^\alpha\bigr)
f(s)\,\mathrm{d}s$$
for all $t \in [a, b]$. -/
theorem abVolterra_linear_resolvent {α B μ a b u₀ : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b,
      u t = u₀ + MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) t) :
    ∀ t ∈ Icc a b,
      u t = (B / ((1 - α) * μ + B)) * u₀ *
          Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) +
        ((1 - α) / ((1 - α) * μ + B)) * f t +
        (α * B / ((1 - α) * μ + B) ^ 2) * ∫ s in a..t,
          (t - s) ^ (α - 1) *
            Real.mittagLeffler α α (-(α * μ / ((1 - α) * μ + B)) * (t - s) ^ α) * f s := by
  have hD : 0 < (1 - α) * μ + B := add_pos (mul_pos (sub_pos.mpr hα1) hμ) hB
  refine rlVolterra_linear_resolvent hα0 hD hu_cont hf_cont fun s hs ↦ ?_
  have hint_f : MeasureTheory.RiemannLiouvilleIntegrable α a f s :=
    (hf_cont.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0
  have hint_u : MeasureTheory.RiemannLiouvilleIntegrable α a (μ • u) s :=
    ((hu_cont.mono (Icc_subset_Icc_right hs.2)).const_smul μ).riemannLiouvilleIntegrable hα0
  have hab_eq := heq s hs
  rw [show (fun y ↦ f y - μ * u y) = f - μ • u from rfl,
    MeasureTheory.abIntegral_sub hint_f hint_u, MeasureTheory.abIntegral_const_smul,
    MeasureTheory.abIntegral_def, MeasureTheory.abIntegral_def] at hab_eq
  simp only [smul_eq_mul] at hab_eq
  field_simp [hB.ne'] at hab_eq
  field_simp [hD.ne']
  linear_combination hab_eq

/-- **Nonnegativity of solutions to scalar linear AB Volterra equations**: for $0 < \alpha < 1$,
$B > 0$, $\mu > 0$, $u_0 \ge 0$, and continuous $u, f$ on $[a, b]$ with $f \ge 0$ on $[a, b]$
satisfying $u(t) = u_0 + \prescript{\mathrm{AB}}{a}I^\alpha(f - \mu u)(t)$ on $[a, b]$, one has
$u(t) \ge 0$ for all $t \in [a, b]$. -/
theorem abVolterra_linear_nonneg {α B μ a b u₀ : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b,
      u t = u₀ + MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) t)
    (hu₀ : 0 ≤ u₀)
    (hf_nonneg : ∀ s ∈ Icc a b, 0 ≤ f s) :
    ∀ t ∈ Icc a b, 0 ≤ u t := fun t ht ↦ by
  let D : ℝ := (1 - α) * μ + B
  let lam : ℝ := α * μ / D
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hD : 0 < D := add_pos (mul_pos h1α hμ) hB
  have hlam : 0 < lam := div_pos (mul_pos hα0 hμ) hD
  rw [abVolterra_linear_resolvent hα0 hα1 hB hμ hu_cont hf_cont heq t ht]
  have hE1 : 0 ≤ Real.mittagLefflerOne α (-lam * (t - a) ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact (Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith)
      (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _))).le
  have hint_nn : 0 ≤ ∫ s in a..t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have h1 : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
    have h2 : 0 ≤ Real.mittagLeffler α α (-lam * (t - s) ^ α) := by
      rw [neg_mul]
      exact (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))).le
    have h3 : 0 ≤ f s := hf_nonneg s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    positivity
  have hft : 0 ≤ f t := hf_nonneg t ht
  change 0 ≤ (B / D) * u₀ * Real.mittagLefflerOne α (-lam * (t - a) ^ α) +
    ((1 - α) / D) * f t +
    (α * B / D ^ 2) * ∫ s in a..t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s
  positivity

/-- **Volterra-level constant-forcing comparison upper bound**: for $0 < \alpha < 1$, $B > 0$,
$\mu > 0$, and continuous $u, f$ on $[a, b]$ satisfying
$u(t) = u_0 + \prescript{\mathrm{AB}}{a}I^\alpha(f - \mu u)(t)$ and $f(s) \le c$ on $[a, b]$,
$$u(t) \le \frac{c}{\mu} + \frac{B}{(1 - \alpha)\mu + B}\Bigl(u_0 - \frac{c}{\mu}\Bigr)
E_\alpha\!\left(-\frac{\alpha \mu}{(1 - \alpha)\mu + B}(t - a)^\alpha\right)$$
for all $t \in [a, b]$. -/
theorem abVolterra_linear_le_const {α B μ c a b u₀ : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b,
      u t = u₀ + MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) t)
    (hf_le : ∀ s ∈ Icc a b, f s ≤ c) :
    ∀ t ∈ Icc a b,
      u t ≤ c / μ + (B / ((1 - α) * μ + B)) * (u₀ - c / μ) *
        Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) := by
  let D : ℝ := (1 - α) * μ + B
  let lam : ℝ := α * μ / D
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hD : 0 < D := add_pos (mul_pos h1α hμ) hB
  have hlam : 0 < lam := div_pos (mul_pos hα0 hμ) hD
  intro t ht
  let w : ℝ → ℝ := fun s ↦ (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α)
  have hres : u t = (B / D) * u₀ * Real.mittagLefflerOne α (-lam * (t - a) ^ α) +
      ((1 - α) / D) * f t + (α * B / D ^ 2) * ∫ s in a..t, w s * f s :=
    abVolterra_linear_resolvent hα0 hα1 hB hμ hu_cont hf_cont heq t ht
  have hw_int_base : IntervalIntegrable w volume a t := by
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume a t := by
      simpa [sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a) (r := α - 1)
          (by linarith)).comp_sub_left t).symm
    have hml : ContinuousOn (fun s ↦ Real.mittagLeffler α α (-lam * (t - s) ^ α)) (Icc a t) :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
          Or.inr hα0.le))
    exact hpow.mul_continuousOn (uIcc_of_le ht.1 ▸ hml)
  have hint_wf : IntervalIntegrable (fun s ↦ w s * f s) volume a t :=
    hw_int_base.mul_continuousOn (uIcc_of_le ht.1 ▸ hf_cont.mono (Icc_subset_Icc_right ht.2))
  have hint_wc : IntervalIntegrable (fun s ↦ w s * c) volume a t := hw_int_base.mul_const c
  have hint_mono : (∫ s in a..t, w s * f s) ≤ ∫ s in a..t, w s * c := by
    refine intervalIntegral.integral_mono_on ht.1 hint_wf hint_wc fun s hs ↦ ?_
    have hw_nn : 0 ≤ w s := by
      dsimp only [w]
      refine mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ?_
      rw [neg_mul]
      exact (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))).le
    exact mul_le_mul_of_nonneg_left (hf_le s ⟨hs.1, hs.2.trans ht.2⟩) hw_nn
  have hc_int : (∫ s in a..t, w s * c) =
      c * ((1 - Real.mittagLefflerOne α (-lam * (t - a) ^ α)) / lam) := by
    rw [intervalIntegral.integral_mul_const, mul_comm _ c]
    congr 1
    exact eq_div_of_mul_eq hlam.ne' (by
      rw [mul_comm]; exact integral_rpow_mul_mittagLeffler_self hα0 ht.1)
  have h1αD : 0 ≤ (1 - α) / D := div_nonneg h1α.le hD.le
  have hαBD : 0 ≤ α * B / D ^ 2 := div_nonneg (mul_nonneg hα0.le hB.le) (sq_nonneg D)
  have hineq1 : u t ≤ (B / D) * u₀ * Real.mittagLefflerOne α (-lam * (t - a) ^ α) +
      ((1 - α) / D) * c +
      (α * B / D ^ 2) * (c * ((1 - Real.mittagLefflerOne α (-lam * (t - a) ^ α)) / lam)) := by
    rw [hres, ← hc_int]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf_le t ht) h1αD))
      (mul_le_mul_of_nonneg_left hint_mono hαBD)
  refine hineq1.trans_eq ?_
  dsimp only [lam, D]
  field_simp [hμ.ne', hD.ne', hα0.ne']
  ring

/-- **Volterra-level invariant-region corollary**: under the hypotheses of
`Real.abVolterra_linear_le_const`, if $u_0 \le c / \mu$, then $u(t) \le c / \mu$ for all
$t \in [a, b]$. -/
theorem abVolterra_linear_le_const_of_le {α B μ c a b u₀ : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b,
      u t = u₀ + MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) t)
    (hf_le : ∀ s ∈ Icc a b, f s ≤ c)
    (hu₀ : u₀ ≤ c / μ) :
    ∀ t ∈ Icc a b, u t ≤ c / μ := fun t ht ↦ by
  have hbound := abVolterra_linear_le_const hα0 hα1 hB hμ hu_cont hf_cont heq hf_le t ht
  have hD : 0 < (1 - α) * μ + B := add_pos (mul_pos (sub_pos.mpr hα1) hμ) hB
  have hE : 0 ≤ Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact (Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith)
      (mul_nonneg (div_nonneg (mul_nonneg hα0.le hμ.le) hD.le)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _))).le
  have hterm : (B / ((1 - α) * μ + B)) * (u₀ - c / μ) *
      Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB.le hD.le) (sub_nonpos.mpr hu₀)) hE
  linarith

/-- **Closed-form Mittag-Leffler resolvent for the scalar linear ABC differential equation**:
for $0 < \alpha < 1$, $B > 0$, $\mu > 0$, $u \in C^1([a, b]; \mathbb{R})$, and $f$ continuous on
$[a, b]$ satisfying $(\prescript{\mathrm{ABC}}{a}D^\alpha u)(t) + \mu u(t) = f(t)$ on $[a, b]$,
with $D = (1 - \alpha)\mu + B$ and $\lambda = \alpha \mu / D$,
$$u(t) = \frac{B}{D} u(a) E_\alpha\!\bigl(-\lambda (t - a)^\alpha\bigr) +
\frac{1 - \alpha}{D} f(t) + \frac{\alpha B}{D^2}
\int_a^t (t - s)^{\alpha - 1} E_{\alpha, \alpha}\!\bigl(-\lambda (t - s)^\alpha\bigr)
f(s)\,\mathrm{d}s$$
for all $t \in [a, b]$. -/
theorem abc_linear_resolvent {α B μ a b : ℝ} {u f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ u s)
    (hu_deriv : ContinuousOn (deriv u) (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b, MeasureTheory.abcDeriv α B a u t + μ * u t = f t) :
    ∀ t ∈ Icc a b,
      u t = (B / ((1 - α) * μ + B)) * u a *
          Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) +
        ((1 - α) / ((1 - α) * μ + B)) * f t +
        (α * B / ((1 - α) * μ + B) ^ 2) * ∫ s in a..t,
          (t - s) ^ (α - 1) *
            Real.mittagLeffler α α (-(α * μ / ((1 - α) * μ + B)) * (t - s) ^ α) * f s := by
  refine abVolterra_linear_resolvent hα0 hα1 hB hμ hu_cont hf_cont fun t ht ↦ ?_
  have hinv := MeasureTheory.abIntegral_abcDeriv hα0 hα1 hB.ne' hu_cont hu_diff hu_deriv ht
  have hcongr : MeasureTheory.abIntegral α B a (MeasureTheory.abcDeriv α B a u) t =
      MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) t :=
    MeasureTheory.abIntegral_congr (by linarith [heq t ht]) fun s hs ↦ by
      linarith [heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  linarith

/-- **Constant-forcing comparison upper bound for scalar linear ABC inequalities**: for
$0 < \alpha < 1$, $B > 0$, $\mu > 0$, and $u \in C^1([a, b]; \mathbb{R})$ satisfying
$(\prescript{\mathrm{ABC}}{a}D^\alpha u)(t) \le c - \mu u(t)$ on $[a, b]$,
$$u(t) \le \frac{c}{\mu} + \frac{B}{(1 - \alpha)\mu + B}\Bigl(u(a) - \frac{c}{\mu}\Bigr)
E_\alpha\!\left(-\frac{\alpha \mu}{(1 - \alpha)\mu + B}(t - a)^\alpha\right)$$
for all $t \in [a, b]$. -/
theorem abc_linear_le_const {α B μ c a b : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ u s)
    (hu_deriv : ContinuousOn (deriv u) (Icc a b))
    (hle : ∀ t ∈ Icc a b, MeasureTheory.abcDeriv α B a u t ≤ c - μ * u t) :
    ∀ t ∈ Icc a b,
      u t ≤ c / μ + (B / ((1 - α) * μ + B)) * (u a - c / μ) *
        Real.mittagLefflerOne α (-(α * μ / ((1 - α) * μ + B)) * (t - a) ^ α) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let f : ℝ → ℝ := fun s ↦ MeasureTheory.abcDeriv α B a u s + μ * u s
  have hf_cont : ContinuousOn f (Icc a b) :=
    (MeasureTheory.ContinuousOn.abcDeriv hα0 hab hu_deriv).add (continuousOn_const.mul hu_cont)
  refine abVolterra_linear_le_const hα0 hα1 hB hμ hu_cont hf_cont (fun y hy ↦ ?_)
    (fun s hs ↦ by dsimp only [f]; linarith [hle s hs]) t ht
  have hinv := MeasureTheory.abIntegral_abcDeriv hα0 hα1 hB.ne' hu_cont hu_diff hu_deriv hy
  have hcongr : MeasureTheory.abIntegral α B a (MeasureTheory.abcDeriv α B a u) y =
      MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) y :=
    MeasureTheory.abIntegral_congr (by dsimp only [f]; ring) fun s _ ↦ by dsimp only [f]; ring
  linarith

/-- **Invariant-region corollary**: under the hypotheses of `Real.abc_linear_le_const`, if
$u(a) \le c / \mu$, then $u(t) \le c / \mu$ for all $t \in [a, b]$. -/
theorem abc_linear_le_const_of_le {α B μ c a b : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ u s)
    (hu_deriv : ContinuousOn (deriv u) (Icc a b))
    (hle : ∀ t ∈ Icc a b, MeasureTheory.abcDeriv α B a u t ≤ c - μ * u t)
    (hua : u a ≤ c / μ) :
    ∀ t ∈ Icc a b, u t ≤ c / μ := fun t ht ↦ by
  have hab : a ≤ b := ht.1.trans ht.2
  let f : ℝ → ℝ := fun s ↦ MeasureTheory.abcDeriv α B a u s + μ * u s
  have hf_cont : ContinuousOn f (Icc a b) :=
    (MeasureTheory.ContinuousOn.abcDeriv hα0 hab hu_deriv).add (continuousOn_const.mul hu_cont)
  refine abVolterra_linear_le_const_of_le hα0 hα1 hB hμ hu_cont hf_cont (fun y hy ↦ ?_)
    (fun s hs ↦ by dsimp only [f]; linarith [hle s hs]) hua t ht
  have hinv := MeasureTheory.abIntegral_abcDeriv hα0 hα1 hB.ne' hu_cont hu_diff hu_deriv hy
  have hcongr : MeasureTheory.abIntegral α B a (MeasureTheory.abcDeriv α B a u) y =
      MeasureTheory.abIntegral α B a (fun s ↦ f s - μ * u s) y :=
    MeasureTheory.abIntegral_congr (by dsimp only [f]; ring) fun s _ ↦ by dsimp only [f]; ring
  linarith

end Real
