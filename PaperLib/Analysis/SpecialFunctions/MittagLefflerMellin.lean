module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Mellin Transform of the One-Parameter Mittag-Leffler Decay Kernel

Develops the Mellin transform of the one-parameter Mittag-Leffler decay kernel
$\rho \mapsto E_\alpha(-\rho^\alpha)$ on $(0, \infty)$ for order $0 < \alpha < 2$ throughout
the fundamental vertical strip $0 < \mathrm{Re}(s) < \alpha$ (Paris and Kaminski,
*Asymptotics and Mellin--Barnes Integrals*, 2001; Haubold, Mathai, and Saxena, *J. Appl. Math.*
2011, Lemma 9.1):
$$\mathcal{M}\bigl[E_\alpha(-\rho^\alpha)\bigr](s)
  = \int_0^\infty \rho^{s - 1} E_\alpha(-\rho^\alpha)\,\mathrm{d}\rho
  = \frac{\Gamma(s / \alpha)\,\Gamma(1 - s / \alpha)}{\alpha\,\Gamma(1 - s)}
  = \frac{\pi}{\alpha\,\Gamma(1 - s)\,\sin(\pi s / \alpha)}.$$

Combining the uniform negative-axis $O((1 + \xi)^{-1})$ decay of $E_\alpha(-\xi)$ for
$0 < \alpha < 2$ with Mellin strip analyticity establishes convergence and holomorphy on
$\{s \in \mathbb{C} : 0 < \mathrm{Re}(s) < \alpha\}$. For real $w \in (0, \alpha)$, substituting
$u = \rho^\alpha$, inserting Hankel's log-polar contour integral representation of $E_\alpha(-u)$,
swapping the order of integration via Fubini's theorem against the slit-plane Stieltjes kernel
$\int_0^\infty u^{w/\alpha - 1}(a + u)^{-1}\,\mathrm{d}u
  = \pi \csc(\pi w / \alpha)\,a^{w/\alpha - 1}$,
and applying Hankel's reciprocal Gamma integral yields the closed-form evaluation on $(0, \alpha)$,
which extends to the full strip by complex analytic continuation.

## Main declarations

- `Real.mellinConvergent_mittagLefflerOne_neg_rpow`: absolute convergence of the Mellin integral
  of $\rho \mapsto E_\alpha(-\rho^\alpha)$ for $0 < \alpha < 2$ and $0 < \mathrm{Re}(s) < \alpha$.
- `Real.analyticOnNhd_mellin_mittagLefflerOne_neg_rpow`: complex analyticity of
  $s \mapsto \mathcal{M}[E_\alpha(-\rho^\alpha)](s)$ on
  $\{s \in \mathbb{C} : 0 < \mathrm{Re}(s) < \alpha\}$.
- `Real.mellin_mittagLefflerOne_neg_rpow`, `Real.hasMellin_mittagLefflerOne_neg_rpow`: closed-form
  Gamma-ratio evaluation on the fundamental strip $0 < \mathrm{Re}(s) < \alpha$.
- `Real.mellin_mittagLefflerOne_neg_rpow_eq_pi_div`: Euler reflection trigonometric form
  $\pi / (\alpha\,\Gamma(1 - s)\,\sin(\pi s / \alpha))$.
- `Real.mellin_mittagLefflerOne_one_neg`, `Real.hasMellin_mittagLefflerOne_one_neg`: exponential
  base case $\alpha = 1$, recovering $\mathcal{M}[E_1(-\rho)](s) = \Gamma(s)$ for
  $0 < \mathrm{Re}(s) < 1$.
- `Real.not_mellinConvergent_mittagLefflerOne_two_neg_sq`: sharpness witness at the critical
  threshold $\alpha = 2$, where $E_2(-\rho^2) = \cos\rho$ fails to be Mellin convergent at $s = 1$.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace Real

/-! ### Growth Bounds and Strip Analyticity -/

private lemma locallyIntegrableOn_mittagLefflerOne_neg_rpow {α : ℝ} (hα : 0 < α) :
    LocallyIntegrableOn (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn ?_
  exact (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).neg

private lemma isBigO_mittagLefflerOne_neg_rpow_atTop {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) =O[atTop] (· ^ (-α)) := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 hα2 1
  refine Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ ?_)
  have hρ_nn : 0 ≤ ρ ^ α := Real.rpow_nonneg hρ.le α
  have hρ_pos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  have h1 : |Real.mittagLefflerOne α (-ρ ^ α)| ≤ C / (1 + ρ ^ α) := by
    simpa [Real.mittagLefflerOne_def] using hbd (ρ ^ α) hρ_nn
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _),
    Real.rpow_neg hρ.le, ← div_eq_mul_inv]
  exact h1.trans (div_le_div_of_nonneg_left hC.le hρ_pos (by linarith))

private lemma isBigO_mittagLefflerOne_neg_rpow_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 hα2 1
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.mono self_mem_nhdsWithin fun ρ hρ ↦ ?_)
  have hρ_nn : 0 ≤ ρ ^ α := Real.rpow_nonneg (le_of_lt hρ) α
  have h1 : |Real.mittagLefflerOne α (-ρ ^ α)| ≤ C / (1 + ρ ^ α) := by
    simpa [Real.mittagLefflerOne_def] using hbd (ρ ^ α) hρ_nn
  rw [Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero,
    Real.norm_of_nonneg zero_le_one, mul_one]
  exact h1.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))

/-- Convergence of the Mellin integral of $\rho \mapsto E_\alpha(-\rho^\alpha)$ for
$0 < \alpha < 2$ and $0 < \mathrm{Re}(s) < \alpha$. -/
theorem mellinConvergent_mittagLefflerOne_neg_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    MellinConvergent (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) s :=
  mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_mittagLefflerOne_neg_rpow hα0)
    (isBigO_mittagLefflerOne_neg_rpow_atTop hα0 hα2) hsα
    (isBigO_mittagLefflerOne_neg_rpow_nhdsGT_zero hα0 hα2) hs0

/-- Complex analyticity of $s \mapsto \mathcal{M}[E_\alpha(-\rho^\alpha)](s)$ on the open
vertical strip $\{s \in \mathbb{C} : 0 < \mathrm{Re}(s) < \alpha\}$ for $0 < \alpha < 2$. -/
theorem analyticOnNhd_mellin_mittagLefflerOne_neg_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    AnalyticOnNhd ℂ (mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)))
      {s : ℂ | 0 < s.re ∧ s.re < α} := by
  have heq : {s : ℂ | 0 < s.re ∧ s.re < α} = Complex.HadamardThreeLines.verticalStrip 0 α := by
    ext s
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, mem_Ioo]
    rfl
  rw [heq]
  exact MeasureTheory.analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_mittagLefflerOne_neg_rpow hα0)
    (isBigO_mittagLefflerOne_neg_rpow_atTop hα0 hα2)
    (isBigO_mittagLefflerOne_neg_rpow_nhdsGT_zero hα0 hα2)

/-! ### Slit-Plane Stieltjes Mellin Kernel -/

private lemma integrableOn_rpow_div_one_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) / (1 + u)) (Ioi 0) := by
  have hm := (MeasureTheory.hasMellin_one_add_inv (s := (γ : ℂ))
    (by simpa using hγ0) (by simpa using hγ1)).1.norm
  refine IntegrableOn.congr_fun hm (fun u hu ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), div_eq_mul_inv]

private lemma integrableOn_cpow_div_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ))) (Ioi 0) := by
  obtain ⟨c, hc, hlb⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add ha
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    have hne : a + (u : ℂ) ≠ 0 := by
      rw [add_comm]
      exact Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane ha hu0.le)
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')).div
      (continuousAt_const.add Complex.continuous_ofReal.continuousAt) hne).continuousWithinAt
  refine ((integrableOn_rpow_div_one_add hγ0 hγ1).const_mul c⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have h1u : 0 < c * (1 + u) := by positivity
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, add_comm a (u : ℂ), div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
  exact (inv_anti₀ h1u (hlb u hu0.le)).trans_eq (by rw [mul_inv, mul_comm])

private lemma analyticOnNhd_integral_cpow_div_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ)))
      Complex.slitPlane := by
  refine (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr fun a₀ ha₀ ↦ ?_
  obtain ⟨c, hc, hlb⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add ha₀
  have hF_meas : ∀ a ∈ Metric.ball a₀ c,
      AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ)))
        (volume.restrict (Ioi 0)) := fun a ha ↦
    (integrableOn_cpow_div_add hγ0 hγ1
      (by
        by_contra hnot
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
        have hle : a + ((-a.re : ℝ) : ℂ) = 0 := by
          apply Complex.ext <;> simp [hnot.2]
        have h1 : c * (1 + -a.re) ≤ ‖a + ((-a.re : ℝ) : ℂ)‖ :=
          hlb a ha ⟨-a.re, neg_nonneg.mpr hnot.1⟩
        rw [hle, norm_zero] at h1
        have hpos : 0 < c * (1 + -a.re) := mul_pos hc (by linarith [hnot.1])
        linarith)).1
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ -(u : ℂ) ^ ((γ : ℂ) - 1) / (a₀ + (u : ℂ)) ^ 2)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    have hne : a₀ + (u : ℂ) ≠ 0 := by
      rw [add_comm]
      exact Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane ha₀ hu0.le)
    exact (((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')).neg).div
      ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow 2)
      (pow_ne_zero 2 hne)).continuousWithinAt
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a u ↦ (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ)))
    (F' := fun a u ↦ -(u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ)) ^ 2)
    (bound := fun u ↦ (c ^ 2)⁻¹ * (u ^ (γ - 1) / (1 + u)))
    (Metric.ball_mem_nhds a₀ hc)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ hc) hF_meas)
    (integrableOn_cpow_div_add hγ0 hγ1 ha₀) hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a ha
      have hu0 : 0 < u := hu
      have hlb_u := hlb a ha ⟨u, hu0.le⟩
      have hpos : 0 < c * (1 + u) := by positivity
      rw [norm_div, norm_neg, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
        Complex.sub_re, Complex.ofReal_re, Complex.one_re, div_eq_mul_inv, div_eq_mul_inv,
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
      have hsq : c ^ 2 * (1 + u) ≤ ‖a + ((u : ℝ) : ℂ)‖ ^ 2 := by
        calc c ^ 2 * (1 + u) ≤ c ^ 2 * (1 + u) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)
          _ = (c * (1 + u)) ^ 2 := by ring
          _ ≤ ‖a + ((u : ℝ) : ℂ)‖ ^ 2 := pow_le_pow_left₀ hpos.le hlb_u 2
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hsq)
    ((integrableOn_rpow_div_one_add hγ0 hγ1).const_mul (c ^ 2)⁻¹)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a ha
      have hu0 : 0 < u := hu
      have hpos_u : 0 < c * (1 + (⟨u, hu0.le⟩ : ℝ≥0)) := mul_pos hc (by simp; linarith)
      have hne : a + ((u : ℝ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hpos_u (hlb a ha ⟨u, hu0.le⟩))
      have hd := (((hasDerivAt_id a).add_const ((u : ℝ) : ℂ)).inv hne).const_mul
        ((u : ℂ) ^ ((γ : ℂ) - 1))
      refine hd.congr_deriv ?_
      simp only [id_eq, one_mul, div_eq_mul_inv, neg_mul, mul_neg])
  exact hdiff.2.differentiableAt.differentiableWithinAt

private lemma integral_cpow_div_add_ofReal {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) / ((r : ℂ) + (u : ℂ))) =
      (r : ℂ) ^ ((γ : ℂ) - 1) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) := by
  have hcov := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) / ((r : ℂ) + (u : ℂ))) 0 hr
  rw [mul_zero] at hcov
  have hcov' : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) / ((r : ℂ) + (u : ℂ))) =
      r • ∫ v in Ioi (0 : ℝ),
        ((r * v : ℝ) : ℂ) ^ ((γ : ℂ) - 1) / ((r : ℂ) + ((r * v : ℝ) : ℂ)) := by
    rw [hcov, smul_inv_smul₀ hr.ne']
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcongr : EqOn
      (fun v : ℝ ↦ ((r * v : ℝ) : ℂ) ^ ((γ : ℂ) - 1) / ((r : ℂ) + ((r * v : ℝ) : ℂ)))
      (fun v : ℝ ↦ (r : ℂ) ^ ((γ : ℂ) - 2) * ((v : ℂ) ^ ((γ : ℂ) - 1) • (1 + (v : ℂ))⁻¹))
      (Ioi 0) := fun v hv ↦ by
    have hv0 : 0 < v := hv
    dsimp only
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hv0.le, smul_eq_mul,
      show (r : ℂ) + (r : ℂ) * (v : ℂ) = (r : ℂ) * (1 + (v : ℂ)) by ring,
      show ((γ : ℂ) - 2) = ((γ : ℂ) - 1) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ hr_ne, Complex.cpow_neg_one, div_eq_mul_inv, mul_inv]
    ring
  rw [hcov', setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mellin,
    MeasureTheory.mellin_one_add_inv (by simpa using hγ0) (by simpa using hγ1),
    Complex.real_smul, ← mul_assoc,
    show (r : ℂ) * (r : ℂ) ^ ((γ : ℂ) - 2) = (r : ℂ) ^ ((γ : ℂ) - 1) by
      conv_lhs => arg 1; rw [← Complex.cpow_one (r : ℂ)]
      rw [← Complex.cpow_add _ _ hr_ne]
      congr 1; ring]

private lemma integral_cpow_div_add_of_mem_slitPlane {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) / (a + (u : ℂ))) =
      a ^ ((γ : ℂ) - 1) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) := by
  let F : ℂ → ℂ := fun z ↦ ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) / (z + (u : ℂ))
  let G : ℂ → ℂ := fun z ↦
    z ^ ((γ : ℂ) - 1) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ)))
  have hF : AnalyticOnNhd ℂ F Complex.slitPlane := analyticOnNhd_integral_cpow_div_add hγ0 hγ1
  have hG : AnalyticOnNhd ℂ G Complex.slitPlane :=
    (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr fun z hz ↦
      ((differentiableAt_id.cpow_const hz).mul_const _).differentiableWithinAt
  have hconn : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r : ℝ := 1 + min (δ / 2) (1 / 2)
    have hr_eps : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    refine ⟨(r : ℂ), hsub ⟨?_, ?_⟩,
      integral_cpow_div_add_ofReal hγ0 hγ1 (by dsimp only [r]; linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs,
        show r - 1 = min (δ / 2) (1 / 2) by dsimp only [r]; ring, abs_of_pos hr_eps]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro heq
      have := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
      dsimp only [r] at this; linarith
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hconn Complex.one_mem_slitPlane hfreq ha

/-! ### Hankel Contour Fubini Swap and Real-Abscissa Evaluation -/

private lemma exp_mem_slitPlane_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < Real.pi) :
    Complex.exp z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.exp_re, Complex.exp_im]
  by_cases h0 : z.im = 0
  · left; simp [h0, Real.exp_pos]
  · right
    refine mul_ne_zero (Real.exp_ne_zero _) ?_
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [abs_lt.mp hz])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hz])).ne'

private lemma exp_cpow_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < Real.pi) (w : ℂ) :
    (Complex.exp z) ^ w = Complex.exp (z * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero z),
    Complex.log_exp (by linarith [abs_lt.mp hz]) (by linarith [abs_lt.mp hz])]

private lemma norm_exp_add_ofReal_ge {w : ℂ} {ψ u : ℝ} (hw_re : 0 ≤ w.re)
    (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi) (hw_im : |w.im| ≤ ψ) (hu : 0 ≤ u) :
    Real.sqrt ((1 + Real.cos ψ) / 2) * (1 + u) ≤ ‖Complex.exp w + (u : ℂ)‖ := by
  have hcos_gt : -1 < Real.cos ψ := by
    calc -1 = Real.cos Real.pi := Real.cos_pi.symm
      _ < Real.cos ψ :=
        Real.strictAntiOn_cos ⟨hψ0.le, hψπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hψπ
  have hc_pos : 0 < (1 + Real.cos ψ) / 2 := by linarith
  have hc_nn : 0 ≤ (1 - Real.cos ψ) / 2 := by linarith [Real.cos_le_one ψ]
  have hcos_le : Real.cos ψ ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hψπ.le hw_im
  let R : ℝ := Real.exp w.re
  have hR : 1 ≤ R := Real.one_le_exp hw_re
  have hsq : ((1 + Real.cos ψ) / 2) * (1 + u) ^ 2 ≤ ‖Complex.exp w + (u : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.exp_re, Complex.ofReal_re, Complex.add_im,
      Complex.exp_im, Complex.ofReal_im, add_zero]
    have htrig : (Real.exp w.re * Real.cos w.im + u) * (Real.exp w.re * Real.cos w.im + u) +
        (Real.exp w.re * Real.sin w.im) * (Real.exp w.re * Real.sin w.im) =
        R ^ 2 + 2 * R * u * Real.cos w.im + u ^ 2 := by
      dsimp only [R]
      calc (Real.exp w.re * Real.cos w.im + u) * (Real.exp w.re * Real.cos w.im + u) +
              (Real.exp w.re * Real.sin w.im) * (Real.exp w.re * Real.sin w.im)
          = Real.exp w.re ^ 2 * (Real.cos w.im ^ 2 + Real.sin w.im ^ 2) +
              2 * Real.exp w.re * u * Real.cos w.im + u ^ 2 := by ring
        _ = Real.exp w.re ^ 2 * 1 + 2 * Real.exp w.re * u * Real.cos w.im + u ^ 2 := by
            rw [Real.cos_sq_add_sin_sq]
        _ = _ := by ring
    rw [htrig]
    have hid : R ^ 2 + 2 * R * u * Real.cos ψ + u ^ 2 =
        ((1 + Real.cos ψ) / 2) * (R + u) ^ 2 + ((1 - Real.cos ψ) / 2) * (R - u) ^ 2 := by ring
    have hRu : (1 + u) ^ 2 ≤ (R + u) ^ 2 := by nlinarith
    have hcos_term : 2 * R * u * Real.cos ψ ≤ 2 * R * u * Real.cos w.im :=
      mul_le_mul_of_nonneg_left hcos_le (by positivity)
    have hrem : 0 ≤ ((1 - Real.cos ψ) / 2) * (R - u) ^ 2 := mul_nonneg hc_nn (sq_nonneg _)
    have hmain : ((1 + Real.cos ψ) / 2) * (1 + u) ^ 2 ≤ ((1 + Real.cos ψ) / 2) * (R + u) ^ 2 :=
      mul_le_mul_of_nonneg_left hRu hc_pos.le
    linarith
  calc Real.sqrt ((1 + Real.cos ψ) / 2) * (1 + u)
      = Real.sqrt (((1 + Real.cos ψ) / 2) * (1 + u) ^ 2) := by
        rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (by linarith)]
    _ ≤ Real.sqrt (‖Complex.exp w + (u : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖Complex.exp w + (u : ℂ)‖ := Real.sqrt_sq (norm_nonneg _)

private lemma integrableOn_exp_hankel_ray {φ : ℝ} (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi)
    (α : ℝ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (Complex.exp ((t : ℂ) + (σ : ℂ) * Complex.I) +
        (α : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))) (Ioi 0) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hlim : Tendsto (fun t : ℝ ↦ Real.cos φ * Real.exp t + (α + 1) * t) atTop atBot := by
    have hzero : Tendsto (fun t : ℝ ↦ (α + 1) * (t / Real.exp t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := α + 1)).mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun t ↦ by
          simp [Real.exp_neg, div_eq_mul_inv])
    have hfac : Tendsto (fun t : ℝ ↦ Real.cos φ + (α + 1) * (t / Real.exp t))
        atTop (𝓝 (Real.cos φ)) := by
      simpa using tendsto_const_nhds.add hzero
    refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun t ↦ ?_
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp [hexp]
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually_le_atBot 0)
  let b : ℝ := max 0 R
  have h1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (Complex.exp ((t : ℂ) + (σ : ℂ) * Complex.I) +
        (α : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))) (Ioc 0 b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (Complex.exp ((t : ℂ) + (σ : ℂ) * Complex.I) +
        (α : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))) (Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_exp, Complex.add_re, Complex.exp_re, Complex.mul_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, hcos]
    have hR_t := hR t (le_trans (le_max_right 0 R) (le_of_lt ht))
    have hmul : Real.exp t * Real.cos φ = Real.cos φ * Real.exp t := mul_comm _ _
    exact Real.exp_le_exp.mpr (by linarith)
  rw [(Ioc_union_Ioi_eq_Ioi (le_max_left 0 R)).symm]
  exact h1.union h2

private lemma integral_rpow_mul_hankel_piece {α φ w : ℝ} (hα : 0 < α)
    (hφ_pos : 0 < φ) (hαφ : α * φ < Real.pi) (hw0 : 0 < w) (hwα : w < α)
    {S : Set ℝ} (hS : MeasurableSet S) {ζ : ℝ → ℂ} (hζ_cont : Continuous ζ)
    (hζ_re : ∀ t ∈ S, 0 ≤ (ζ t).re) (hζ_im : ∀ t ∈ S, |(ζ t).im| ≤ φ)
    (hζ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t)) S) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (((w / α : ℝ) : ℂ) - 1) *
        ∫ t in S, Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) /
          (Complex.exp ((α : ℂ) * ζ t) + (u : ℂ))) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (((w / α : ℝ) : ℂ) - 1) *
          ∫ t in S, Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) /
            (Complex.exp ((α : ℂ) * ζ t) + (u : ℂ))) =
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((w / α : ℝ) : ℂ))) *
          ∫ t in S, Complex.exp (Complex.exp (ζ t) + (1 - (1 - (w : ℂ))) * ζ t) := by
  let γ : ℝ := w / α
  have hγ0 : 0 < γ := div_pos hw0 hα
  have hγ1 : γ < 1 := (div_lt_one hα).mpr hwα
  have hψ0 : 0 < α * φ := mul_pos hα hφ_pos
  let c : ℝ := Real.sqrt ((1 + Real.cos (α * φ)) / 2)
  have hcos_gt : -1 < Real.cos (α * φ) := by
    calc -1 = Real.cos Real.pi := Real.cos_pi.symm
      _ < Real.cos (α * φ) :=
        Real.strictAntiOn_cos ⟨hψ0.le, hαφ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hαφ
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hlb : ∀ t ∈ S, ∀ u : ℝ, 0 ≤ u →
      c * (1 + u) ≤ ‖Complex.exp ((α : ℂ) * ζ t) + (u : ℂ)‖ := fun t ht u hu ↦ by
    have hw_re : 0 ≤ ((α : ℂ) * ζ t).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hα.le (hζ_re t ht)
    have hw_im : |((α : ℂ) * ζ t).im| ≤ α * φ := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left (hζ_im t ht) hα.le
    exact norm_exp_add_ofReal_ge hw_re hψ0 hαφ hw_im hu
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict S
  let G : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) ^ ((γ : ℂ) - 1) *
    (Complex.exp (Complex.exp (ζ p.2) + (α : ℂ) * ζ p.2) /
      (Complex.exp ((α : ℂ) * ζ p.2) + (p.1 : ℂ)))
  have hG_meas : AEStronglyMeasurable G (μ.prod ν) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) (measurableSet_Ioi.prod hS)
    have hu0 : 0 < p.1 := hp.1
    have hne : Complex.exp ((α : ℂ) * ζ p.2) + (p.1 : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hlb p.2 hp.2 p.1 hu0.le))
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ ((γ : ℂ) - 1)) p :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')).comp continuous_fst.continuousAt
    have hnum : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (Complex.exp (ζ q.2) + (α : ℂ) * ζ q.2) := by
      have hζ2 : Continuous fun q : ℝ × ℝ ↦ ζ q.2 := hζ_cont.comp continuous_snd
      fun_prop
    have hden : Continuous fun q : ℝ × ℝ ↦
        Complex.exp ((α : ℂ) * ζ q.2) + (q.1 : ℂ) := by
      have hζ2 : Continuous fun q : ℝ × ℝ ↦ ζ q.2 := hζ_cont.comp continuous_snd
      fun_prop
    exact (h1.mul (hnum.continuousAt.div hden.continuousAt hne)).continuousWithinAt
  have hB_int : Integrable (fun p : ℝ × ℝ ↦
      (p.1 ^ (γ - 1) / (1 + p.1)) *
        (c⁻¹ * ‖Complex.exp (Complex.exp (ζ p.2) + (α : ℂ) * ζ p.2)‖)) (μ.prod ν) :=
    (integrableOn_rpow_div_one_add hγ0 hγ1).mul_prod (hζ_int.norm.const_mul c⁻¹)
  have hG_int : Integrable G (μ.prod ν) := by
    refine hB_int.mono' hG_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hS)] with p hp
    have hu0 : 0 < p.1 := hp.1
    have h1u : 0 < c * (1 + p.1) := by positivity
    dsimp only [G]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re,
      Complex.ofReal_re, Complex.one_re, div_eq_mul_inv, div_eq_mul_inv,
      mul_comm ‖Complex.exp (Complex.exp (ζ p.2) + (α : ℂ) * ζ p.2)‖,
      mul_assoc, ← mul_assoc (1 + p.1)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (inv_anti₀ h1u (hlb p.2 hp.2 p.1 hu0.le)).trans_eq (by rw [mul_inv, mul_comm])
  have hpull : ∀ u : ℝ, (u : ℂ) ^ ((γ : ℂ) - 1) *
      (∫ t in S, Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) /
        (Complex.exp ((α : ℂ) * ζ t) + (u : ℂ))) = ∫ t in S, G (u, t) := fun u ↦ by
    rw [← integral_const_mul]
  refine ⟨?_, ?_⟩
  · refine (hG_int.integral_prod_left).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact (hpull u).symm
  · have hswap := MeasureTheory.integral_integral_swap (f := fun u t ↦ G (u, t)) hG_int
    have hlhs : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) *
        ∫ t in S, Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) /
          (Complex.exp ((α : ℂ) * ζ t) + (u : ℂ))) = ∫ u, ∫ t, G (u, t) ∂ν ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hpull u
    rw [hlhs, hswap]
    have hinner : ∀ t ∈ S, (∫ u, G (u, t) ∂μ) =
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
          Complex.exp (Complex.exp (ζ t) + (1 - (1 - (w : ℂ))) * ζ t) := by
      intro t ht
      have harg : |((α : ℂ) * ζ t).im| < Real.pi := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos hα]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hζ_im t ht) hα.le) hαφ
      have hslit := exp_mem_slitPlane_of_abs_im_lt_pi harg
      have hG_t : (∫ u, G (u, t) ∂μ) = Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) /
            (Complex.exp ((α : ℂ) * ζ t) + (u : ℂ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        dsimp only [G]; ring
      rw [hG_t, integral_cpow_div_add_of_mem_slitPlane hγ0 hγ1 hslit,
        exp_cpow_of_abs_im_lt_pi harg ((γ : ℂ) - 1),
        show Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) *
            (Complex.exp (((α : ℂ) * ζ t) * ((γ : ℂ) - 1)) *
              ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ)))) =
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
            (Complex.exp (Complex.exp (ζ t) + (α : ℂ) * ζ t) *
              Complex.exp (((α : ℂ) * ζ t) * ((γ : ℂ) - 1))) by ring,
        ← Complex.exp_add]
      congr 2
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      have hexp_eq : Complex.exp (ζ t) + (α : ℂ) * ζ t + (α : ℂ) * ζ t * ((γ : ℂ) - 1) =
          Complex.exp (ζ t) + (1 - (1 - (w : ℂ))) * ζ t := by
        dsimp only [γ]
        rw [Complex.ofReal_div]
        field_simp [hα_ne]; ring
      rw [hexp_eq]
    rw [setIntegral_congr_fun hS hinner, integral_const_mul]

private lemma mellin_mittagLefflerOne_neg_rpow_ofReal {α w : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hw0 : 0 < w) (hwα : w < α) :
    mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) (w : ℂ) =
      Complex.Gamma ((w : ℂ) / (α : ℂ)) * Complex.Gamma (1 - (w : ℂ) / (α : ℂ)) /
        ((α : ℂ) * Complex.Gamma (1 - (w : ℂ))) := by
  let γ : ℝ := w / α
  have hγ0 : 0 < γ := div_pos hw0 hα0
  have hγ1 : γ < 1 := (div_lt_one hα0).mpr hwα
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hcov : mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) (w : ℂ) =
      (α : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.mittagLeffler (α : ℂ) 1 (-(u : ℂ)) := by
    rw [mellin, ← integral_comp_exp]
    have hmap : Measure.map (fun x : ℝ ↦ α * x) volume = ENNReal.ofReal α⁻¹ • volume := by
      have h := Real.map_volume_mul_left hα0.ne'
      rwa [abs_of_pos (inv_pos.mpr hα0)] at h
    have h1 : (∫ x : ℝ, Real.exp x •
          ((Real.exp x : ℂ) ^ ((w : ℂ) - 1) •
            ((Real.mittagLefflerOne α (-(Real.exp x) ^ α) : ℝ) : ℂ))) =
        ∫ x : ℝ,
          ((Real.exp (α * x) : ℂ) * ((Real.exp (α * x) : ℂ) ^ ((γ : ℂ) - 1) *
            ((Real.mittagLefflerOne α (-Real.exp (α * x)) : ℝ) : ℂ))) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hexpα_pos : 0 < Real.exp (α * x) := Real.exp_pos (α * x)
      have hrpow_eq : (Real.exp x) ^ α = Real.exp (α * x) := by
        rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
      have hpow1 : (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ ((w : ℂ) - 1) =
          (Real.exp (w * x) : ℂ) := by
        rw [show ((w : ℂ) - 1) = ((w - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hexp_pos.le, ← Complex.ofReal_mul,
          Real.rpow_def_of_pos hexp_pos, Real.log_exp, ← Real.exp_add]
        congr 1; ring_nf
      have hpow2 : (Real.exp (α * x) : ℂ) * (Real.exp (α * x) : ℂ) ^ ((γ : ℂ) - 1) =
          (Real.exp (w * x) : ℂ) := by
        rw [show ((γ : ℂ) - 1) = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hexpα_pos.le, ← Complex.ofReal_mul,
          Real.rpow_def_of_pos hexpα_pos, Real.log_exp, ← Real.exp_add]
        congr 1; dsimp only [γ]; field_simp [hα0.ne']; ring_nf
      dsimp only
      rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, hpow1,
        hrpow_eq, ← mul_assoc, hpow2]
    rw [h1]
    change ∫ a : ℝ, (fun y : ℝ ↦ (Real.exp y : ℂ) *
        ((Real.exp y : ℂ) ^ ((γ : ℂ) - 1) *
          ((Real.mittagLefflerOne α (-Real.exp y) : ℝ) : ℂ))) (α * a) = _
    have haesm : AEStronglyMeasurable (fun y : ℝ ↦ (Real.exp y : ℂ) *
        ((Real.exp y : ℂ) ^ ((γ : ℂ) - 1) *
          ((Real.mittagLefflerOne α (-Real.exp y) : ℝ) : ℂ)))
        (Measure.map (fun x : ℝ ↦ α * x) volume) := by
      rw [hmap]
      have hc1 : Continuous fun y : ℝ ↦ (Real.exp y : ℂ) :=
        Complex.continuous_ofReal.comp Real.continuous_exp
      have hc2 : Continuous fun y : ℝ ↦ (Real.exp y : ℂ) ^ ((γ : ℂ) - 1) := by
        have h_eq : (fun y : ℝ ↦ (Real.exp y : ℂ) ^ ((γ : ℂ) - 1)) =
            fun y : ℝ ↦ (((Real.exp y) ^ (γ - 1) : ℝ) : ℂ) := by
          ext y
          rw [show ((γ : ℂ) - 1) = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow (Real.exp_nonneg y)]
        rw [h_eq]
        exact Complex.continuous_ofReal.comp
          (Real.continuous_exp.rpow_const fun y ↦ Or.inl (Real.exp_ne_zero y))
      have hc3 : Continuous fun y : ℝ ↦
          ((Real.mittagLefflerOne α (-Real.exp y) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
          (continuous_neg.comp Real.continuous_exp))
      exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
    rw [← integral_map (measurable_const_mul α).aemeasurable haesm,
      hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hα0.le),
      Complex.real_smul, Complex.ofReal_inv,
      ← integral_comp_exp (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) 1 (-(u : ℂ)))]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mittagLefflerOne, Complex.mittagLefflerOne_def, Complex.ofReal_neg,
      Complex.real_smul]
  let φ : ℝ := (Real.pi / 2 + min Real.pi (Real.pi / α)) / 2
  have hpi2_lt : Real.pi / 2 < min Real.pi (Real.pi / α) :=
    lt_min (by linarith [Real.pi_pos]) ((lt_div_iff₀ hα0).mpr (by nlinarith [Real.pi_pos]))
  have hφ₁ : Real.pi / 2 < φ := by dsimp only [φ]; linarith
  have hφ₂ : φ < Real.pi := by dsimp only [φ]; linarith [min_le_left Real.pi (Real.pi / α)]
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hαφ : α * φ < Real.pi := by
    have h1 : φ < Real.pi / α := by dsimp only [φ]; linarith [min_le_right Real.pi (Real.pi / α)]
    rwa [lt_div_iff₀ hα0, mul_comm] at h1
  have hle : -φ ≤ φ := by linarith
  have hp1 := integral_rpow_mul_hankel_piece hα0 hφ_pos hαφ hw0 hwα measurableSet_Ioi
    (ζ := fun t : ℝ ↦ (t : ℂ) + (φ : ℂ) * Complex.I) (by fun_prop)
    (fun t ht ↦ by simpa using ht.le) (fun _ _ ↦ by simp [abs_of_pos hφ_pos])
    (integrableOn_exp_hankel_ray hφ₁ hφ₂ α φ (Or.inl rfl))
  have hp2 := integral_rpow_mul_hankel_piece hα0 hφ_pos hαφ hw0 hwα measurableSet_Ioi
    (ζ := fun t : ℝ ↦ (t : ℂ) - (φ : ℂ) * Complex.I) (by fun_prop)
    (fun t ht ↦ by simpa using ht.le) (fun _ _ ↦ by simp [abs_of_pos hφ_pos])
    (by
      have h := integrableOn_exp_hankel_ray hφ₁ hφ₂ α (-φ) (Or.inr rfl)
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp [sub_eq_add_neg])
  have hp3 := integral_rpow_mul_hankel_piece hα0 hφ_pos hαφ hw0 hwα measurableSet_Ioc
    (ζ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * Complex.I) (by fun_prop)
    (fun _ _ ↦ by simp) (fun θ hθ ↦ by simpa using abs_le.mpr ⟨hθ.1.le, hθ.2⟩)
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hml_eq : EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.mittagLeffler (α : ℂ) 1 (-(u : ℂ)))
      (fun u : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
              (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ))) -
          (u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
              (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ))) +
          Complex.I * ((u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ θ in Ioc (-φ) φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
              (α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) + (u : ℂ))))))
      (Ioi 0) := fun u hu ↦ by
    have hu0 : 0 < u := hu
    dsimp only
    have harg : |(-(u : ℂ)).arg| = Real.pi := by
      rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hu0),
        abs_of_pos Real.pi_pos]
    rw [Complex.mittagLeffler_eq_hankelLogPolarIntegral hα0 hφ₁ hφ₂ hαφ 1
        (Or.inr (by rw [harg]; exact hαφ)),
      Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]
    have h_i1 : (∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
            (1 + (α : ℂ) - 1) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) - (-(u : ℂ)))) =
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
            (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [add_sub_cancel_left, sub_neg_eq_add]
    have h_i2 : (∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
            (1 + (α : ℂ) - 1) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) - (-(u : ℂ)))) =
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
            (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [add_sub_cancel_left, sub_neg_eq_add]
    have h_i3 : (∫ θ in Ioc (-φ) φ,
          Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (α : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - (-(u : ℂ)))) =
        ∫ θ in Ioc (-φ) φ,
          Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
            (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) + (u : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      simp only [add_sub_cancel_left, sub_neg_eq_add]
    rw [h_i1, h_i2, h_i3]
    ring
  have hp1_int : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ))) (Ioi 0) := hp1.1
  have hp2_int : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((γ : ℂ) - 1) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ))) (Ioi 0) := hp2.1
  have hp12_int : IntegrableOn (fun u : ℝ ↦
      (u : ℂ) ^ ((γ : ℂ) - 1) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ))) -
      (u : ℂ) ^ ((γ : ℂ) - 1) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ)))) (Ioi 0) :=
    hp1_int.sub hp2_int
  have hint3 : IntegrableOn
      (fun u : ℝ ↦ Complex.I * ((u : ℂ) ^ ((γ : ℂ) - 1) *
        ∫ θ in Ioc (-φ) φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) + (u : ℂ)))) (Ioi 0) :=
    hp3.1.const_mul Complex.I
  have h_int_add : (∫ u in Ioi (0 : ℝ),
        ((u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
              (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ))) -
          (u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
              (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ))) +
          Complex.I * ((u : ℂ) ^ ((γ : ℂ) - 1) *
            (∫ θ in Ioc (-φ) φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
              (α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
              (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) + (u : ℂ)))))) =
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) + (φ : ℂ) * Complex.I)) + (u : ℂ)))) -
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((γ : ℂ) - 1) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
          (α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((t : ℂ) - (φ : ℂ) * Complex.I)) + (u : ℂ)))) +
      ∫ u in Ioi (0 : ℝ), Complex.I * ((u : ℂ) ^ ((γ : ℂ) - 1) *
        ∫ θ in Ioc (-φ) φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) + (u : ℂ))) := by
    rw [MeasureTheory.integral_add hp12_int hint3, MeasureTheory.integral_sub hp1_int hp2_int]
  rw [hcov, setIntegral_congr_fun measurableSet_Ioi hml_eq, integral_const_mul, h_int_add,
    integral_const_mul, hp1.2, hp2.2, hp3.2]
  have hneg_ray : (∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((t : ℂ) - (φ : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((t : ℂ) - (φ : ℂ) * Complex.I))) =
      ∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((t : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((t : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [sub_eq_add_neg]
  have harc_eq : (∫ θ in Ioc (-φ) φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((0 : ℝ) + (θ : ℂ) * Complex.I))) =
      ∫ θ in -φ..φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
        (1 - (1 - (w : ℂ))) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) :=
    (intervalIntegral.integral_of_le hle).symm
  rw [hneg_ray, harc_eq]
  have hcombine :
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((t : ℂ) + (φ : ℂ) * Complex.I))) -
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (Complex.exp ((t : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((t : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I))) +
      Complex.I * (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
        (∫ θ in -φ..φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (1 - (1 - (w : ℂ))) * ((0 : ℝ) + (θ : ℂ) * Complex.I)))) =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
        Complex.hankelLogPolarIntegral 0 φ (fun z ↦
          Complex.exp (Complex.exp z + (1 - (1 - (w : ℂ))) * z)) := by
    rw [Complex.hankelLogPolarIntegral_def]
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
    ring
  rw [hcombine]
  have hhankel := Complex.inv_Gamma_eq_hankelLogPolarIntegral 0 hφ₁ hφ₂ (1 - (w : ℂ))
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((w : ℂ) / (α : ℂ))
  have hγ_cast : (γ : ℂ) = (w : ℂ) / (α : ℂ) := Complex.ofReal_div w α
  calc (α : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ))) *
          Complex.hankelLogPolarIntegral 0 φ (fun z ↦
            Complex.exp (Complex.exp z + (1 - (1 - (w : ℂ))) * z))))
      = (α : ℂ)⁻¹ * (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((w : ℂ) / (α : ℂ)))) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            Complex.hankelLogPolarIntegral 0 φ (fun z ↦
              Complex.exp (Complex.exp z + (1 - (1 - (w : ℂ))) * z)))) := by
        rw [hγ_cast]; ring
    _ = (α : ℂ)⁻¹ * ((Complex.Gamma ((w : ℂ) / (α : ℂ)) *
          Complex.Gamma (1 - (w : ℂ) / (α : ℂ))) * (Complex.Gamma (1 - (w : ℂ)))⁻¹) := by
        rw [← hhankel, ← hrefl]
    _ = Complex.Gamma ((w : ℂ) / (α : ℂ)) * Complex.Gamma (1 - (w : ℂ) / (α : ℂ)) /
          ((α : ℂ) * Complex.Gamma (1 - (w : ℂ))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-! ### Main Mellin Transform Evaluation, Reflection Form, and Witnesses -/

/-- Closed-form evaluation of the Mellin transform of $\rho \mapsto E_\alpha(-\rho^\alpha)$
for $0 < \alpha < 2$ throughout the fundamental open strip $0 < \mathrm{Re}(s) < \alpha$:
$$\mathcal{M}\bigl[E_\alpha(-\rho^\alpha)\bigr](s)
  = \frac{\Gamma(s / \alpha)\,\Gamma(1 - s / \alpha)}{\alpha\,\Gamma(1 - s)}.$$ -/
theorem mellin_mittagLefflerOne_neg_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) s =
      Complex.Gamma (s / α) * Complex.Gamma (1 - s / α) / ((α : ℂ) * Complex.Gamma (1 - s)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < α}
  let F : ℂ → ℂ := mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ))
  let G : ℂ → ℂ := fun z ↦
    Complex.Gamma (z / α) * Complex.Gamma (1 - z / α) *
      (α : ℂ)⁻¹ * (Complex.Gamma (1 - z))⁻¹
  have hF : AnalyticOnNhd ℂ F U := analyticOnNhd_mellin_mittagLefflerOne_neg_rpow hα0 hα2
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hG : AnalyticOnNhd ℂ G U := by
    refine (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr fun z hz ↦ ?_
    have hz1 : ∀ m : ℕ, z / (α : ℂ) ≠ -(m : ℂ) := fun m heq ↦ by
      have hre := congrArg Complex.re heq
      simp only [Complex.div_ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      have : 0 < z.re / α := div_pos hz.1 hα0
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hz2 : ∀ m : ℕ, 1 - z / (α : ℂ) ≠ -(m : ℂ) := fun m heq ↦ by
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have : z.re / α < 1 := (div_lt_one hα0).mpr hz.2
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / α)) z :=
      (Complex.differentiableAt_Gamma _ hz1).comp z (differentiableAt_id.div_const (α : ℂ))
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w / α)) z :=
      (Complex.differentiableAt_Gamma _ hz2).comp z
        ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const (α : ℂ)))
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (1 - w))⁻¹) z :=
      Complex.differentiable_one_div_Gamma.differentiableAt.comp z
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    exact (((hd1.mul hd2).mul (differentiableAt_const _)).mul hd3).differentiableWithinAt
  have hU_conv : Convex ℝ U :=
    (convex_halfSpace_gt (Complex.reCLM.isLinear) 0).inter
      (convex_halfSpace_lt (Complex.reCLM.isLinear) α)
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  let w₀ : ℝ := α / 2
  have hw₀_mem : ((w₀ : ℝ) : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re, w₀]
    exact ⟨half_pos hα0, half_lt_self hα0⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] ((w₀ : ℝ) : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
    let w : ℝ := w₀ + min (δ / 2) (α / 4)
    have hε : 0 < min (δ / 2) (α / 4) := lt_min (half_pos hδ) (by positivity)
    refine ⟨(w : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show w - w₀ = min (δ / 2) (α / 4) by dsimp only [w]; ring,
        abs_of_pos hε]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro heq
      have := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
      dsimp only [w] at this; linarith
    · dsimp only [F, G]
      rw [mellin_mittagLefflerOne_neg_rpow_ofReal hα0 hα2
        (by dsimp only [w, w₀]; linarith)
        (by dsimp only [w, w₀]; linarith [min_le_right (δ / 2) (α / 4)])]
      rw [div_eq_mul_inv, mul_inv]; ring
  have hmain := hF.eqOn_of_preconnected_of_frequently_eq hG hU_conn hw₀_mem hfreq ⟨hs0, hsα⟩
  dsimp only [F, G] at hmain
  rw [hmain]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- `HasMellin` form of the Mellin transform of $\rho \mapsto E_\alpha(-\rho^\alpha)$ for
$0 < \alpha < 2$ and $0 < \mathrm{Re}(s) < \alpha$. -/
theorem hasMellin_mittagLefflerOne_neg_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    HasMellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) s
      (Complex.Gamma (s / α) * Complex.Gamma (1 - s / α) / ((α : ℂ) * Complex.Gamma (1 - s))) :=
  ⟨mellinConvergent_mittagLefflerOne_neg_rpow hα0 hα2 hs0 hsα,
    mellin_mittagLefflerOne_neg_rpow hα0 hα2 hs0 hsα⟩

/-- Euler reflection trigonometric form of the Mellin transform of
$\rho \mapsto E_\alpha(-\rho^\alpha)$ for $0 < \alpha < 2$ and $0 < \mathrm{Re}(s) < \alpha$:
$$\mathcal{M}\bigl[E_\alpha(-\rho^\alpha)\bigr](s)
  = \frac{\pi}{\alpha\,\Gamma(1 - s)\,\sin(\pi s / \alpha)}.$$ -/
theorem mellin_mittagLefflerOne_neg_rpow_eq_pi_div {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne α (-ρ ^ α) : ℂ)) s =
      Real.pi / ((α : ℂ) * Complex.Gamma (1 - s) * Complex.sin (Real.pi * s / α)) := by
  rw [mellin_mittagLefflerOne_neg_rpow hα0 hα2 hs0 hsα, Complex.Gamma_mul_Gamma_one_sub (s / α),
    mul_div_assoc, div_div, mul_comm (Complex.sin ((Real.pi : ℂ) * (s / α)))]

/-- Exponential base case $\alpha = 1$: for $0 < \mathrm{Re}(s) < 1$,
$\mathcal{M}[E_1(-\rho)](s) = \Gamma(s)$. -/
theorem mellin_mittagLefflerOne_one_neg {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne 1 (-ρ ^ (1 : ℝ)) : ℂ)) s = Complex.Gamma s := by
  rw [mellin_mittagLefflerOne_neg_rpow zero_lt_one (by norm_num) hs0 hs1]
  simp only [Complex.ofReal_one, div_one, one_mul]
  have hne : Complex.Gamma (1 - s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  exact mul_div_cancel_right₀ _ hne

/-- `HasMellin` form of the exponential base case $\alpha = 1$ for $0 < \mathrm{Re}(s) < 1$. -/
theorem hasMellin_mittagLefflerOne_one_neg {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun ρ : ℝ ↦ (Real.mittagLefflerOne 1 (-ρ ^ (1 : ℝ)) : ℂ)) s (Complex.Gamma s) :=
  ⟨mellinConvergent_mittagLefflerOne_neg_rpow zero_lt_one (by norm_num) hs0 hs1,
    mellin_mittagLefflerOne_one_neg hs0 hs1⟩

/-- Sharpness witness at the upper boundary $\alpha = 2$: $\rho \mapsto E_2(-\rho^2) = \cos\rho$
is not Mellin convergent at $s = 1$. -/
theorem not_mellinConvergent_mittagLefflerOne_two_neg_sq :
    ¬ MellinConvergent (fun ρ : ℝ ↦ (Real.mittagLefflerOne 2 (-ρ ^ (2 : ℝ)) : ℂ)) 1 := by
  intro hconv
  have hcos : IntegrableOn Real.cos (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.re hconv) (fun ρ _ ↦ ?_) measurableSet_Ioi
    simp [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Complex.cos_ofReal_re]
  have hnorm : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.norm hcos) (fun _ _ ↦ Real.norm_eq_abs _) measurableSet_Ioi
  have hblock : ∀ n : ℕ, Real.pi / 6 ≤ ∫ ρ in (2 * Real.pi * (n : ℝ))..(2 * Real.pi * (n : ℝ) +
      Real.pi / 3), |Real.cos ρ| := by
    intro n
    have ha_le : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (n : ℝ) + Real.pi / 3 := by
      linarith [Real.pi_pos]
    have hsub_Ioc : Ioc (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (n : ℝ) + Real.pi / 3) ⊆ Ioi 0 := by
      intro x hx
      exact lt_of_le_of_lt (by positivity) hx.1
    have hint_uIcc : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|)
        (uIcc (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (n : ℝ) + Real.pi / 3)) := by
      rw [uIcc_of_le ha_le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hnorm.mono_set hsub_Ioc
    have hmono := intervalIntegral.integral_mono_on ha_le
      intervalIntegrable_const hint_uIcc.intervalIntegrable
      (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun ρ : ℝ ↦ |Real.cos ρ|) fun ρ hρ ↦ by
        let θ : ℝ := ρ - (n : ℕ) * (2 * Real.pi)
        have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith [hρ.1]
        have hθπ : θ ≤ Real.pi / 3 := by dsimp only [θ]; linarith [hρ.2]
        have hcos_ge : 1 / 2 ≤ Real.cos θ := by
          calc 1 / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
            _ ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθπ
        have hcos_eq : Real.cos ρ = Real.cos θ := by
          have hρ_eq : ρ = θ + (n : ℕ) * (2 * Real.pi) := by dsimp only [θ]; ring
          rw [hρ_eq, Real.cos_add_nat_mul_two_pi]
        rw [hcos_eq]
        exact hcos_ge.trans (le_abs_self _)
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
    linarith
  have hsum : ∀ N : ℕ, (N : ℝ) * (Real.pi / 6) ≤
      ∫ ρ in Ioc 0 (2 * Real.pi * (N : ℝ)), |Real.cos ρ| := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, Ioc_self, Measure.restrict_empty,
        integral_zero_measure, le_rfl]
    | succ N ih =>
      let a : ℝ := 2 * Real.pi * (N : ℝ)
      let b : ℝ := 2 * Real.pi * (N : ℝ) + Real.pi / 3
      let c : ℝ := 2 * Real.pi * ((N + 1 : ℕ) : ℝ)
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_pos]
      have hbc : b ≤ c := by dsimp only [b, c]; push_cast; linarith [Real.pi_pos]
      have hab_int : Real.pi / 6 ≤ ∫ ρ in Ioc a b, |Real.cos ρ| := by
        have hb := hblock N
        rwa [intervalIntegral.integral_of_le hab] at hb
      have hbc_int : 0 ≤ ∫ ρ in Ioc b c, |Real.cos ρ| :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
      have hint_0a : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|) (Ioc 0 a) :=
        hnorm.mono_set Ioc_subset_Ioi_self
      have hint_ab : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|) (Ioc a b) :=
        hnorm.mono_set ((Ioc_subset_Ioc_left ha0).trans Ioc_subset_Ioi_self)
      have hint_bc : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|) (Ioc b c) :=
        hnorm.mono_set ((Ioc_subset_Ioc_left (ha0.trans hab)).trans Ioc_subset_Ioi_self)
      have hint_0b : IntegrableOn (fun ρ : ℝ ↦ |Real.cos ρ|) (Ioc 0 b) := by
        rw [← Ioc_union_Ioc_eq_Ioc ha0 hab]
        exact hint_0a.union hint_ab
      have hdisj1 : Disjoint (Ioc 0 a) (Ioc a b) := Ioc_disjoint_Ioc_of_le le_rfl
      have hdisj2 : Disjoint (Ioc 0 b) (Ioc b c) := Ioc_disjoint_Ioc_of_le le_rfl
      have h_int_0b : ∫ ρ in Ioc 0 b, |Real.cos ρ| =
          (∫ ρ in Ioc 0 a, |Real.cos ρ|) + ∫ ρ in Ioc a b, |Real.cos ρ| := by
        rw [← Ioc_union_Ioc_eq_Ioc ha0 hab,
          setIntegral_union hdisj1 measurableSet_Ioc hint_0a hint_ab]
      have h_int_0c : ∫ ρ in Ioc 0 c, |Real.cos ρ| =
          (∫ ρ in Ioc 0 b, |Real.cos ρ|) + ∫ ρ in Ioc b c, |Real.cos ρ| := by
        rw [← Ioc_union_Ioc_eq_Ioc (ha0.trans hab) hbc,
          setIntegral_union hdisj2 measurableSet_Ioc hint_0b hint_bc]
      change ((N + 1 : ℕ) : ℝ) * (Real.pi / 6) ≤ ∫ ρ in Ioc 0 c, |Real.cos ρ|
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ρ in Ioi (0 : ℝ), |Real.cos ρ|) / (Real.pi / 6))
  have h1 : (N : ℝ) * (Real.pi / 6) ≤ ∫ ρ in Ioi (0 : ℝ), |Real.cos ρ| :=
    (hsum N).trans (setIntegral_mono_set hnorm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx))
  have hpi6 : 0 < Real.pi / 6 := by positivity
  rw [div_lt_iff₀ hpi6] at hN
  linarith

end Real
