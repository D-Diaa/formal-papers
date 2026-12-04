module

public import PaperLib.Analysis.ODE.PlanarSeparatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Monotone

/-!
# Planar Node Power-Law Asymptotics and Resonant $\beta = 2$ Obstruction

Local asymptotic theory of planar singular ordinary differential equations
$$
  G(x, y)\,y'(x) = F(x, y)
$$
near a node $(x_0, y_0)$ along a slow characteristic slope $m$ with characteristic ratio
$\beta = (d - b m) / (a + b m) > 1$. In the general $C^2$ setting, any solution $y$ tangent to slope
$m$ admits an exact power-law asymptotic coefficient $C_\beta$ relative to a smooth reference
solution $\varphi$, specializing in the non-resonant real-analytic case
($\beta - 1 \notin \mathbb{N}_{\ge 1}$) to the unique real-analytic singular solution from
`ODE.exists_unique_analyticAt_planarSingularODE`. At the quadratic resonance $\beta = 2$, a nonzero
quadratic resonance invariant $r_2 \neq 0$ obstructs both $O(|x - x_0|^2)$ solutions and
real-analytic singular solutions.

## Main declarations

- Power-law asymptotics: `ODE.exists_tendsto_div_rpow_of_planarNode_Ioi`,
  `ODE.exists_tendsto_div_rpow_of_planarNode_Iio`,
  `ODE.exists_tendsto_div_rpow_of_planarNode_nonResonant_Ioi`,
  `ODE.exists_tendsto_div_rpow_of_planarNode_nonResonant_Iio`.
- Resonant $\beta = 2$ obstruction: `ODE.not_isBigO_sq_of_planarNode_resonant_two_Ioi`,
  `ODE.not_isBigO_sq_of_planarNode_resonant_two_Iio`,
  `ODE.not_exists_isPlanarSingularSol_of_resonant_two`.
- Witnesses: `ODE.isPlanarSingularSol_node_witness`, `ODE.tendsto_node_witness_Ioi`,
  `ODE.not_isBigO_sq_resonant_two_witness_Ioi`,
  `ODE.not_exists_isPlanarSingularSol_resonant_two`.
-/

@[expose] public section

open Asymptotics Filter Metric Set Topology

namespace ODE

/-! ### 1. Local $C^2$ Taylor Bounds, 1D Barrier Lemmas, and Reflections -/

section LocalHelpers

private abbrev linCLM (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma eval_lin (p q : ℝ) (z : ℝ × ℝ) : linCLM p q z = p * z.1 + q * z.2 := by simp

private lemma tendsto_sub_self_Ioi (x₀ : ℝ) : Tendsto (fun x : ℝ ↦ x - x₀) (𝓝[>] x₀) (𝓝 0) :=
  (by simpa using (continuous_sub_right x₀).tendsto x₀ :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_self_Ioi_within (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝[>] x₀) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_sub_self_Ioi x₀)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx)

private lemma tendsto_const_add_Ioi (x₀ : ℝ) : Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝[>] 0) (𝓝[>] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((by simpa using (continuous_const_add x₀).tendsto (0 : ℝ) :
      Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝 0) (𝓝 x₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ lt_add_of_pos_right x₀ hu)

private lemma tendsto_const_mul_zero_Ioi (C : ℝ) :
    Tendsto (fun u : ℝ ↦ C * u) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds

private lemma abs_sub_le_of_abs_deriv_le {g w dg : ℝ → ℝ} {u₀ : ℝ}
    (hg : ∀ t ∈ Ioc 0 u₀, HasDerivAt g (dg t) t) (hw : ∀ t ∈ Ioc 0 u₀, DifferentiableAt ℝ w t)
    (hbd : ∀ t ∈ Ioc 0 u₀, |deriv w t| ≤ dg t) :
    ∀ u ∈ Ioc 0 u₀, ∀ v ∈ Ioc 0 u₀, u ≤ v → |w v - w u| ≤ g v - g u := by
  have hm : ∀ s : ℝ, |s| = 1 → MonotoneOn (fun t ↦ g t + s * w t) (Ioc 0 u₀) := fun s hs ↦
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
      (fun t ht ↦ ((hg t ht).continuousAt.add
        (continuousAt_const.mul (hw t ht).continuousAt)).continuousWithinAt)
      (fun t ht ↦ ((hg t (interior_subset ht)).differentiableAt.add
        ((hw t (interior_subset ht)).const_mul s)).differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [((hg t ht').fun_add ((hw t ht').hasDerivAt.const_mul s)).deriv]
        have h1 : |s * deriv w t| ≤ dg t := by rw [abs_mul, hs, one_mul]; exact hbd t ht'
        linarith [(abs_le.mp h1).1])
  intro u hu v hv huv
  have h1 := hm (-1) (by norm_num) hu hv huv; have h2 := hm 1 (by norm_num) hu hv huv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_bound_sub_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, ∀ q ∈ ball p₀ r,
      |H p - H q - L (p - q)| ≤ C * max ‖p - p₀‖ ‖q - p₀‖ * ‖p - q‖ := by
  obtain ⟨K, s, hs, hLip⟩ := (hH.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp (hH.eventually (by norm_num))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, K, K.2, fun p hp q hq ↦ ?_⟩
  let ρ : ℝ := max ‖p - p₀‖ ‖q - p₀‖
  have hS : closedBall p₀ ρ ⊆ ball p₀ (min r₁ r₂) := fun z hz ↦ (mem_closedBall.mp hz).trans_lt
    (max_lt (by simpa [mem_ball, dist_eq_norm] using hp)
      (by simpa [mem_ball, dist_eq_norm] using hq))
  have hmv := (convex_closedBall p₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ H w - L w) (f' := fun z ↦ fderiv ℝ H z - L) (C := (K : ℝ) * ρ)
    (fun z hz ↦ (((hball₂ z (ball_subset_ball (min_le_right _ _) (hS hz))).differentiableAt
      (by norm_num)).hasFDerivAt.fun_sub L.hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by
      have hd := hLip.dist_le_mul z (hball₁ (ball_subset_ball (min_le_left _ _) (hS hz)))
        p₀ (hball₁ (mem_ball_self hr₁))
      rw [dist_eq_norm, dist_eq_norm, hdH.fderiv] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall, dist_eq_norm] using hz) K.2))
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
    (by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
  simpa [Real.norm_eq_abs, map_sub, sub_sub_sub_comm] using hmv

private lemma exists_bound_self_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hH0 : H p₀ = 0) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, |H p - L (p - p₀)| ≤ C * ‖p - p₀‖ ^ 2 := by
  obtain ⟨r, hr, C, hC, hbd⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hH hdH
  refine ⟨r, hr, C, hC, fun p hp ↦ ?_⟩
  have h := hbd p hp p₀ (mem_ball_self hr)
  rwa [hH0, sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _), mul_assoc, ← sq] at h

private lemma eventually_norm_and_ball_of_slope_bd {x₀ y₀ M : ℝ} (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    (∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀)) ∧
      ∀ r > 0, ∀ᶠ x in 𝓝[>] x₀, ((x, y x) : ℝ × ℝ) ∈ ball (x₀, y₀) r := by
  have hnorm : ∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀) := by
    filter_upwards [self_mem_nhdsWithin, hq] with x hx hqx
    have hx0 : 0 < x - x₀ := sub_pos.mpr hx
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub,
      abs_of_pos hx0]
    refine max_le (by nlinarith) ?_
    have := mul_le_mul_of_nonneg_right hqx hx0.le
    rwa [abs_div, abs_of_pos hx0, div_mul_cancel₀ _ hx0.ne'] at this
  refine ⟨hnorm, fun r hr ↦ ?_⟩
  filter_upwards [hnorm, ((by simpa using (tendsto_sub_self_Ioi x₀).const_mul M :
    Tendsto (fun x : ℝ ↦ M * (x - x₀)) (𝓝[>] x₀) (𝓝 0)).eventually (gt_mem_nhds hr))] with x h1 h2
  rw [mem_ball, dist_eq_norm]; exact h1.trans_lt h2

private lemma eventually_slope_abs_le_of_tendsto {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ |m| + 1 :=
  (hslope.eventually (Metric.ball_mem_nhds m zero_lt_one)).mono fun x hx ↦ by
    rw [Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub ((y x - y₀) / (x - x₀)) m]

private lemma eventually_div_sub_lin_bound_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q M : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀)))| ≤ C * (x - x₀) := by
  obtain ⟨rH, hrH, CH, hCH, hbdH⟩ := exists_bound_self_fderiv_of_contDiffAt_two hH hH0 hdH
  obtain ⟨hnorm, hball⟩ := eventually_norm_and_ball_of_slope_bd hM hq
  refine ⟨CH * M ^ 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hball rH hrH, hnorm] with x hx hmem hn
  have hx0 : 0 < x - x₀ := sub_pos.mpr hx
  have h1 := hbdH (x, y x) hmem; rw [eval_lin] at h1
  rw [show H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))) =
      (H (x, y x) - (p * (x - x₀) + q * (y x - y₀))) / (x - x₀) by field_simp [hx0.ne'],
    abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc _ ≤ CH * ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ^ 2 := h1
    _ ≤ CH * (M * (x - x₀)) ^ 2 := by gcongr
    _ = CH * M ^ 2 * (x - x₀) * (x - x₀) := by ring

private lemma tendsto_div_sub_of_contDiffAt_two_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q m : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ H (x, y x) / (x - x₀)) (𝓝[>] x₀) (𝓝 (p + q * m)) := by
  obtain ⟨C, _, hbd⟩ := eventually_div_sub_lin_bound_Ioi hH hH0 hdH (by linarith [abs_nonneg m])
    (eventually_slope_abs_le_of_tendsto hslope)
  have herr : Tendsto (fun x ↦ H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))))
      (𝓝[>] x₀) (𝓝 0) :=
    squeeze_zero_norm' (a := fun x ↦ C * (x - x₀)) (hbd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
      (by simpa using (tendsto_sub_self_Ioi x₀).const_mul C)
  simpa using herr.add ((tendsto_const_nhds (x := p)).add (hslope.const_mul q))

private lemma tendsto_deriv_of_tendsto_slope_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0) {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hsol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    Tendsto (deriv y) (𝓝[>] x₀) (𝓝 m) := by
  have hdivG := tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hslope
  have hquot := (tendsto_div_sub_of_contDiffAt_two_Ioi hF hF0 hdF hslope).div hdivG hlam
  rw [show (c + d * m) / (a + b * m) = m by rw [div_eq_iff hlam]; linarith] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsol, hdivG.eventually_ne hlam] with x hx hsolx hGne
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hx).ne', ← hsolx.2,
    mul_div_cancel_left₀ _ fun h0 ↦ hGne (by simp [h0])]

private lemma eventually_diff_ode_bound_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d M : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hdG : HasFDerivAt G (linCLM a b) (x₀, y₀)) (hdF : HasFDerivAt F (linCLM c d) (x₀, y₀))
    (hM : 1 ≤ M) {y₁ y₂ : ℝ → ℝ}
    (hq₁ : ∀ᶠ x in 𝓝[>] x₀, |(y₁ x - y₀) / (x - x₀)| ≤ M)
    (hq₂ : ∀ᶠ x in 𝓝[>] x₀, |(y₂ x - y₀) / (x - x₀)| ≤ M)
    (hd₂ : ∀ᶠ x in 𝓝[>] x₀, |deriv y₂ x| ≤ M)
    (hsol₁ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₁ x ∧ G (x, y₁ x) * deriv y₁ x = F (x, y₁ x))
    (hsol₂ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₂ x ∧ G (x, y₂ x) * deriv y₂ x = F (x, y₂ x)) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x)| ≤
        C * (x - x₀) * |y₁ x - y₂ x| := by
  obtain ⟨rF, hrF, CF, hCF, hbdF⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hF hdF
  obtain ⟨rG, hrG, CG, hCG, hbdG⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hG hdG
  obtain ⟨hn₁, hb₁⟩ := eventually_norm_and_ball_of_slope_bd hM hq₁
  obtain ⟨hn₂, hb₂⟩ := eventually_norm_and_ball_of_slope_bd hM hq₂
  refine ⟨(CF + CG * M) * M, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsol₁, hsol₂, hb₁ rF hrF, hb₂ rF hrF, hb₁ rG hrG, hb₂ rG hrG,
    hn₁, hn₂, hd₂] with x hx h1 h2 hp1F hp2F hp1G hp2G hn1 hn2 hd2b
  have hx0 : 0 ≤ x - x₀ := (sub_pos.mpr hx).le
  have hFdiff := hbdF (x, y₁ x) hp1F (x, y₂ x) hp2F
  have hGdiff := hbdG (x, y₁ x) hp1G (x, y₂ x) hp2G
  have hpdiff : ‖((x, y₁ x) : ℝ × ℝ) - (x, y₂ x)‖ = |y₁ x - y₂ x| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp
  rw [eval_lin, hpdiff] at hFdiff hGdiff
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, zero_add] at hFdiff hGdiff
  have hmax := max_le hn1 hn2
  rw [show G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x) =
      (F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)) -
        (G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)) * deriv y₂ x by
    rw [deriv_fun_sub h1.1 h2.1]; linarith [h1.2, h2.2]]
  calc _ ≤ |F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)| +
          |G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)| * |deriv y₂ x| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ CF * (M * (x - x₀)) * |y₁ x - y₂ x| + (CG * (M * (x - x₀)) * |y₁ x - y₂ x|) * M :=
        add_le_add (hFdiff.trans (by gcongr))
          (mul_le_mul (hGdiff.trans (by gcongr)) hd2b (abs_nonneg _) (by positivity))
    _ = (CF + CG * M) * M * (x - x₀) * |y₁ x - y₂ x| := by ring

private lemma tendsto_reflect_nhds (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝 x₀) (𝓝 x₀) := by
  simpa [show 2 * x₀ - x₀ = x₀ by ring] using
    (tendsto_const_nhds (x := 2 * x₀)).sub (tendsto_id (x := 𝓝 x₀))

private lemma tendsto_reflect_Ioi_Iio (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[>] x₀) (𝓝[<] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_reflect_nhds x₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ by change 2 * x₀ - _ < x₀; linarith [mem_Ioi.mp hx])

private lemma tendsto_reflect_Iio_Ioi (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[<] x₀) (𝓝[>] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_reflect_nhds x₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ by change x₀ < 2 * x₀ - _; linarith [mem_Iio.mp hx])

private lemma hasDerivAt_reflect_comp {y : ℝ → ℝ} {x₀ x : ℝ}
    (hy : DifferentiableAt ℝ y (2 * x₀ - x)) :
    HasDerivAt (fun t ↦ y (2 * x₀ - t)) (-deriv y (2 * x₀ - x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (-1) x := by
    simpa using (hasDerivAt_const x (2 * x₀)).fun_sub (hasDerivAt_id' x)
  simpa [Function.comp_def] using hy.hasDerivAt.comp x hlin

private lemma hasFDerivAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2)) (linCLM (-p) q) (x₀, y₀) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * x₀ - z.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) :=
    by simpa using (hasFDerivAt_const (2 * x₀) (x₀, y₀)).fun_sub hasFDerivAt_fst
  have hc := ((Prod.ext (by ring) rfl : (2 * x₀ - x₀, y₀) = (x₀, y₀)) ▸ hdH).comp (x₀, y₀)
    (h1.prodMk hasFDerivAt_snd)
  rwa [show linCLM (-p) q = (linCLM p q).comp
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) by ext <;> simp]

private lemma hasFDerivAt_reflect_fst_neg {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H (linCLM p q) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ -H (2 * x₀ - z.1, z.2)) (linCLM p (-q)) (x₀, y₀) := by
  have h := (hasFDerivAt_reflect_fst hdH).fun_neg
  rwa [show linCLM p (-q) = -linCLM (-p) q by ext <;> simp]

private lemma contDiffAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hH : ContDiffAt ℝ 2 H (x₀, y₀)) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2)) (x₀, y₀) :=
  (show ContDiffAt ℝ 2 H (2 * x₀ - x₀, y₀) by rwa [show 2 * x₀ - x₀ = x₀ by ring]).comp (x₀, y₀)
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

private lemma reflect_slope_Iio_to_Ioi {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hsl : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ (y (2 * x₀ - x) - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 (-m)) :=
  (hsl.comp (tendsto_reflect_Ioi_Iio x₀)).neg.congr fun x ↦ by
    simp only [Function.comp_apply, show 2 * x₀ - x - x₀ = -(x - x₀) by ring, div_neg, neg_neg]

private lemma reflect_sol_Iio_to_Ioi {F G : ℝ × ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ (fun t ↦ y (2 * x₀ - t)) x ∧
      G (2 * x₀ - x, y (2 * x₀ - x)) * deriv (fun t ↦ y (2 * x₀ - t)) x =
        -F (2 * x₀ - x, y (2 * x₀ - x)) :=
  ((tendsto_reflect_Ioi_Iio x₀).eventually hsol).mono fun x hx ↦
    let hd := hasDerivAt_reflect_comp hx.1
    ⟨hd.differentiableAt, by rw [hd.deriv]; linarith [hx.2]⟩

private lemma not_forall_deriv_ge_div_Ioc {q : ℝ → ℝ} {u₀ L κ : ℝ} (hu₀ : 0 < u₀) (hκ : 0 < κ)
    (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ q u) (hL : ∀ u ∈ Ioc 0 u₀, L ≤ q u)
    (hge : ∀ u ∈ Ioc 0 u₀, κ / u ≤ deriv q u) : False := by
  have hg_mono : MonotoneOn (fun u ↦ q u - κ * Real.log u) (Ioc 0 u₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
      (fun u hu ↦ ((hdiff u hu).continuousAt.sub
        (continuousAt_const.mul (Real.continuousAt_log hu.1.ne'))).continuousWithinAt)
      (fun u hu ↦ ((hdiff u (interior_subset hu)).sub
        ((Real.differentiableAt_log
          (interior_subset hu).1.ne').const_mul κ)).differentiableWithinAt)
      (fun u hu ↦ by
        have hu' := interior_subset hu
        have hl : HasDerivAt (fun t ↦ κ * Real.log t) (κ / u) u := by
          simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu'.1.ne').const_mul κ
        rw [((hdiff u hu').hasDerivAt.fun_sub hl).deriv]; linarith [hge u hu'])
  let u : ℝ := min (u₀ / 2) (Real.exp ((L - q u₀ + κ * Real.log u₀ - 1) / κ))
  have hu_pos : 0 < u := lt_min (half_pos hu₀) (Real.exp_pos _)
  have hu_le : u ≤ u₀ := (min_le_left _ _).trans (by linarith)
  have hmono := hg_mono ⟨hu_pos, hu_le⟩ ⟨hu₀, le_rfl⟩ hu_le
  have hmul : κ * Real.log u ≤ L - q u₀ + κ * Real.log u₀ - 1 := by
    have hlog : Real.log u ≤ (L - q u₀ + κ * Real.log u₀ - 1) / κ := by
      simpa [Real.log_exp] using Real.log_le_log hu_pos (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hlog hκ.le; rwa [mul_div_cancel₀ _ hκ.ne'] at this
  linarith [hL u ⟨hu_pos, hu_le⟩]

private lemma deriv_rpow_mul_sq {w : ℝ → ℝ} {p u : ℝ} (hu : 0 < u) (hw : DifferentiableAt ℝ w u) :
    HasDerivAt (fun t ↦ t ^ (2 * p) * w t ^ 2)
      (2 * u ^ (2 * p - 1) * (u * deriv w u * w u + p * w u ^ 2)) u := by
  convert (Real.hasDerivAt_rpow_const (p := 2 * p) (Or.inl hu.ne')).fun_mul
    (by simpa [pow_one] using hw.hasDerivAt.fun_pow 2) using 1
  rw [show u ^ (2 * p) = u ^ (2 * p - 1) * u by rw [← Real.rpow_add_one hu.ne', sub_add_cancel]]
  ring

end LocalHelpers

/-! ### 2. Planar Node Power-Law Asymptotics -/

section NodePowerLaw

private lemma abs_le_of_deriv_le_rpow_sub_one_mul {w : ℝ → ℝ} {u₀ K θ : ℝ} (hu₀ : 0 < u₀)
    (hK : 0 ≤ K) (hθ : 0 < θ) (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ w u)
    (hbd : ∀ u ∈ Ioc 0 u₀, |deriv w u| ≤ K * u ^ (θ - 1) * |w u|) :
    ∀ u ∈ Ioc 0 u₀, |w u| ≤ |w u₀| * Real.exp (K * u₀ ^ θ / θ) := by
  have hΦ_mono : MonotoneOn (fun u ↦ w u ^ 2 * Real.exp (2 * K * u ^ θ / θ)) (Ioc 0 u₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₀)
      (fun u hu ↦ (((hdiff u hu).continuousAt.pow 2).mul (Real.continuous_exp.continuousAt.comp
        (((Real.continuousAt_rpow_const _ _ (Or.inl hu.1.ne')).const_mul
          (2 * K)).div_const θ))).continuousWithinAt)
      (fun u hu ↦ (((hdiff u (interior_subset hu)).pow 2).mul
        ((((Real.differentiableAt_rpow_const_of_ne θ (interior_subset hu).1.ne').const_mul
          (2 * K)).div_const θ).exp)).differentiableWithinAt)
      (fun u hu ↦ by
        have hu' := interior_subset hu
        have hd1 : HasDerivAt (fun t ↦ w t ^ 2) (2 * w u * deriv w u) u := by
          simpa [pow_one] using (hdiff u hu').hasDerivAt.fun_pow 2
        have hd2 : HasDerivAt (fun t ↦ Real.exp (2 * K * t ^ θ / θ))
            (Real.exp (2 * K * u ^ θ / θ) * (2 * K * u ^ (θ - 1))) u :=
          (by convert ((Real.hasDerivAt_rpow_const (p := θ) (Or.inl hu'.1.ne')).const_mul
                (2 * K)).div_const θ using 1; field_simp [hθ.ne'] :
            HasDerivAt (fun t ↦ 2 * K * t ^ θ / θ) (2 * K * u ^ (θ - 1)) u).exp
        rw [(hd1.fun_mul hd2).deriv,
          show 2 * w u * deriv w u * Real.exp (2 * K * u ^ θ / θ) +
            w u ^ 2 * (Real.exp (2 * K * u ^ θ / θ) * (2 * K * u ^ (θ - 1))) =
            2 * Real.exp (2 * K * u ^ θ / θ) *
              (w u * deriv w u + K * u ^ (θ - 1) * w u ^ 2) by ring]
        have hlin : -(w u * deriv w u) ≤ K * u ^ (θ - 1) * w u ^ 2 := (neg_le_abs _).trans (by
          rw [abs_mul]
          calc |w u| * |deriv w u| ≤ |w u| * (K * u ^ (θ - 1) * |w u|) :=
                mul_le_mul_of_nonneg_left (hbd u hu') (abs_nonneg _)
            _ = K * u ^ (θ - 1) * w u ^ 2 := by rw [← sq_abs (w u)]; ring)
        exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (by linarith only [hlin]))
  intro u hu
  have h1 := (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (div_nonneg (mul_nonneg
    (mul_nonneg zero_le_two hK) (Real.rpow_pos_of_pos hu.1 _).le) hθ.le))).trans
    (hΦ_mono hu ⟨hu₀, le_rfl⟩ hu.2)
  change w u ^ 2 ≤ w u₀ ^ 2 * Real.exp (2 * K * u₀ ^ θ / θ) at h1
  rw [show w u₀ ^ 2 * Real.exp (2 * K * u₀ ^ θ / θ) = (|w u₀| * Real.exp (K * u₀ ^ θ / θ)) ^ 2 by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring] at h1
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by positivity))

private lemma exists_tendsto_of_abs_deriv_le_rpow_sub_one {w : ℝ → ℝ} {u₀ M θ : ℝ}
    (hu₀ : 0 < u₀) (hθ : 0 < θ) (hdiff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ w u)
    (hbd : ∀ u ∈ Ioc 0 u₀, |deriv w u| ≤ M * u ^ (θ - 1)) :
    ∃ C : ℝ, Tendsto w (𝓝[>] 0) (𝓝 C) := by
  let g : ℝ → ℝ := fun t ↦ (M / θ) * t ^ θ
  have hinc := abs_sub_le_of_abs_deriv_le (g := g)
    (fun t ht ↦ by
      convert (Real.hasDerivAt_rpow_const (p := θ) (Or.inl ht.1.ne')).const_mul (M / θ) using 1
      field_simp [hθ.ne']) hdiff hbd
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ θ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hθ.ne'] using
        (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [g] using hpow.const_mul (M / θ)
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨δ₁, hδ₁, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hg_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨w '' Ioo 0 (min u₀ δ₁), image_mem_map (mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨min u₀ δ₁, lt_min hu₀ hδ₁, Subset.rfl⟩), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hgu : |g u| < ε / 2 := by
    simpa [Real.dist_eq] using hball ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
  have hgv : |g v| < ε / 2 := by
    simpa [Real.dist_eq] using hball ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
  have hle : |w u - w v| ≤ |g u - g v| := by
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm (w u), abs_sub_comm (g u)]
      exact (hinc u ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩ v
        ⟨hv.1, hv.2.le.trans (min_le_left _ _)⟩ huv).trans (le_abs_self _)
    · exact (hinc v ⟨hv.1, hv.2.le.trans (min_le_left _ _)⟩ u
        ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩ hvu).trans (le_abs_self _)
  rw [Real.dist_eq]; exact hle.trans_lt ((abs_sub _ _).trans_lt (by linarith only [hgu, hgv]))

private lemma quad_dev_of_abs_deriv_sub_le {φ : ℝ → ℝ} {x₀ y₀ m M_φ u₁ : ℝ}
    (hφ_slope : Tendsto (fun x ↦ (φ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hdiff : ∀ t ∈ Ioc 0 u₁, DifferentiableAt ℝ φ (x₀ + t))
    (hbd : ∀ t ∈ Ioc 0 u₁, |deriv φ (x₀ + t) - m| ≤ M_φ * t) :
    ∀ u ∈ Ioc 0 u₁, |(φ (x₀ + u) - y₀) / u - m| ≤ (M_φ / 2) * u := by
  let w : ℝ → ℝ := fun t ↦ φ (x₀ + t) - m * t
  have hinc := abs_sub_le_of_abs_deriv_le (g := fun t ↦ (M_φ / 2) * t ^ 2)
    (dg := fun t ↦ M_φ * t) (w := w)
    (fun t _ ↦ by convert (hasDerivAt_pow 2 t).const_mul (M_φ / 2) using 1; ring)
    (fun t ht ↦ ((hdiff t ht).comp t ((hasDerivAt_id' t).const_add x₀).differentiableAt).sub
      (differentiableAt_id.const_mul m))
    (fun t ht ↦ by
      have hd : HasDerivAt w (deriv φ (x₀ + t) - m) t := by
        simpa [w, Function.comp_def, mul_one] using
          ((hdiff t ht).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x₀)).fun_sub
            ((hasDerivAt_id' t).const_mul m)
      rw [hd.deriv]; exact hbd t ht)
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 y₀) := by
    have hφ_lim : Tendsto (fun t ↦ φ (x₀ + t) - y₀) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hφ_slope.comp (tendsto_const_add_Ioi x₀)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at h1
      exact h1.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ by
        simp [add_sub_cancel_left, div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'])
    have hsum : Tendsto (fun t ↦ φ (x₀ + t) - y₀ + (y₀ - m * t)) (𝓝[>] 0) (𝓝 y₀) := by
      simpa using hφ_lim.add ((tendsto_const_nhds (x := y₀)).sub (tendsto_const_mul_zero_Ioi m))
    exact hsum.congr fun t ↦ by dsimp only [w]; ring
  intro u hu
  have hbd_v : ∀ᶠ v in 𝓝[>] (0 : ℝ), |w u - w v| ≤ (M_φ / 2) * (u ^ 2 - v ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hu.1] with v hv1 hv2
    simpa [mul_sub] using hinc v ⟨hv1, hv2.2.le.trans hu.2⟩ u hu hv2.2.le
  have hlim_bd : Tendsto (fun v ↦ |w u - w v| - (M_φ / 2) * (u ^ 2 - v ^ 2))
      (𝓝[>] 0) (𝓝 (|w u - y₀| - (M_φ / 2) * u ^ 2)) :=
    (tendsto_const_nhds.sub hw_lim).abs.sub (by simpa using ((tendsto_const_nhds.sub
      (((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).mono_left nhdsWithin_le_nhds)).const_mul (M_φ / 2)))
  have hnonpos := le_of_tendsto hlim_bd (hbd_v.mono fun _ h ↦ sub_nonpos.mpr h)
  rw [show (φ (x₀ + u) - y₀) / u - m = (w u - y₀) / u by
        dsimp only [w]; field_simp [hu.1.ne']; ring,
    abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
  linarith only [hnonpos, show (M_φ / 2) * u * u = (M_φ / 2) * u ^ 2 by ring]

/-- **Right-sided power-law asymptotics at a planar node.**
For `1 < β = (d - b * m) / (a + b * m)` and a reference solution `φ` with
`|deriv φ x - m| = O(x - x₀)`, every solution `y` tangent to slope `m` on `𝓝[>] x₀` satisfies
`(y x - φ x) / (x - x₀)^β → C_β`. -/
theorem exists_tendsto_div_rpow_of_planarNode_Ioi
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hbeta : 1 < (d - b * m) / (a + b * m)) {φ y : ℝ → ℝ}
    (hφ_slope : Tendsto (fun x ↦ (φ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hφ_deriv : ∃ M_φ, ∀ᶠ x in 𝓝[>] x₀, |deriv φ x - m| ≤ M_φ * (x - x₀))
    (hφ_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ φ x ∧ G (x, φ x) * deriv φ x = F (x, φ x))
    (hy_slope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∃ C_β : ℝ, Tendsto (fun x ↦ (y x - φ x) / (x - x₀) ^ ((d - b * m) / (a + b * m)))
      (𝓝[>] x₀) (𝓝 C_β) := by
  let β : ℝ := (d - b * m) / (a + b * m); let γ : ℝ := (1 + β) / 2; let θ : ℝ := min 1 (γ - 1)
  have hγ_gt : 1 < γ := by dsimp only [γ]; linarith only [hbeta]
  have hγ_lt : γ < β := by dsimp only [γ]; linarith only [hbeta]
  have hθ_pos : 0 < θ := lt_min zero_lt_one (sub_pos.mpr hγ_gt)
  obtain ⟨cab, hcab2⟩ : ∃ cab, 2 * cab = |a + b * m| := ⟨|a + b * m| / 2, by ring⟩
  have hcab : 0 < cab := by linarith only [abs_pos.mpr hlam, hcab2]
  obtain ⟨M_φ, hMφ_ev⟩ := hφ_deriv
  let M_φ' : ℝ := max M_φ 1; have hMφ'_pos : 0 < M_φ' := by positivity
  let M : ℝ := |m| + 1; have hM1 : 1 ≤ M := by linarith only [abs_nonneg m]
  have hq_abs := eventually_slope_abs_le_of_tendsto hy_slope
  have hφ_abs := eventually_slope_abs_le_of_tendsto hφ_slope
  have hφ_deriv_lim :=
    tendsto_deriv_of_tendsto_slope_Ioi hF hG hF0 hG0 hdG hdF hm hlam hφ_slope hφ_sol
  have hφ_dabs : ∀ᶠ x in 𝓝[>] x₀, |deriv φ x| ≤ M :=
    (hφ_deriv_lim.eventually (Metric.ball_mem_nhds m zero_lt_one)).mono fun x hx ↦ by
      rw [Real.dist_eq] at hx; linarith only [abs_sub_abs_le_abs_sub (deriv φ x) m, hx]
  obtain ⟨CG, _, hGbd⟩ := eventually_div_sub_lin_bound_Ioi hG hG0 hdG hM1 hq_abs
  obtain ⟨Cdiff, hCdiff_nn, hdiff_bd⟩ := eventually_diff_ode_bound_Ioi hF hG hdG hdF hM1 hq_abs
    hφ_abs hφ_dabs hy_sol hφ_sol
  let C₁ : ℝ := Cdiff / cab; let δ : ℝ → ℝ := fun u ↦ y (x₀ + u) - φ (x₀ + u)
  let g : ℝ → ℝ := fun u ↦ G (x₀ + u, y (x₀ + u)) / u
  let A : ℝ → ℝ := fun u ↦ (d - b * deriv φ (x₀ + u)) / g u
  have hadd := tendsto_const_add_Ioi x₀
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (a + b * m)) :=
    ((tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hy_slope).comp hadd).congr fun u ↦ by
      simp [g, add_sub_cancel_left]
  have hA_lim : Tendsto (fun u ↦ A u - C₁ * u) (𝓝[>] 0) (𝓝 β) := by
    simpa [A, β] using ((tendsto_const_nhds.sub ((hφ_deriv_lim.comp hadd).const_mul b)).div
      hg_lim hlam).sub (tendsto_const_mul_zero_Ioi C₁)
  let P : ℝ → Prop := fun u ↦ DifferentiableAt ℝ y (x₀ + u) ∧ DifferentiableAt ℝ φ (x₀ + u) ∧
    cab ≤ |g u| ∧ γ ≤ A u - C₁ * u ∧ |deriv φ (x₀ + u) - m| ≤ M_φ' * u ∧
    |g u - (a + b * ((y (x₀ + u) - y₀) / u))| ≤ CG * u ∧
    |G (x₀ + u, y (x₀ + u)) * deriv (fun t ↦ y t - φ t) (x₀ + u) -
      (d - b * deriv φ (x₀ + u)) * δ u| ≤ Cdiff * u * |δ u|
  obtain ⟨u_raw, hu_raw, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (show ∀ᶠ u in 𝓝[>] 0, P u by
    filter_upwards [self_mem_nhdsWithin, hadd.eventually hy_sol, hadd.eventually hφ_sol,
      hg_lim.abs.eventually (le_mem_nhds (by linarith only [hcab, hcab2] : cab < |a + b * m|)),
      hA_lim.eventually (le_mem_nhds hγ_lt), hadd.eventually hMφ_ev, hadd.eventually hGbd,
      hadd.eventually hdiff_bd] with u hu hsy hsφ hg_ge hA_ge hmφ hGb hdb
    refine ⟨hsy.1, hsφ.1, hg_ge, hA_ge, ?_, by simpa [g, add_sub_cancel_left] using hGb,
      by simpa [δ, add_sub_cancel_left] using hdb⟩
    exact (by simpa [add_sub_cancel_left] using hmφ : |deriv φ (x₀ + u) - m| ≤ M_φ * u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mem_Ioi.mp hu).le))
  let u₁ : ℝ := u_raw / 2; have hu₁ : 0 < u₁ := half_pos hu_raw
  have hIoc : ∀ u ∈ Ioc 0 u₁, P u := fun u hu ↦ hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu_raw)⟩
  have hδ_diff : ∀ u ∈ Ioc 0 u₁, DifferentiableAt ℝ δ u := fun u hu ↦
    ((hIoc u hu).1.comp u ((hasDerivAt_id' u).const_add x₀).differentiableAt).sub
      ((hIoc u hu).2.1.comp u ((hasDerivAt_id' u).const_add x₀).differentiableAt)
  have hδ_ode : ∀ u ∈ Ioc 0 u₁, |u * deriv δ u - A u * δ u| ≤ C₁ * u * |δ u| := fun u hu ↦ by
    have hc := hIoc u hu
    have hgu_ne : g u ≠ 0 := abs_pos.mp (hcab.trans_le hc.2.2.1)
    have hgu : G (x₀ + u, y (x₀ + u)) = u * g u := by dsimp only [g]; field_simp [hu.1.ne']
    have hδd : deriv δ u = deriv (fun t ↦ y t - φ t) (x₀ + u) := by
      rw [deriv_fun_sub hc.1 hc.2.1]
      simpa [δ, Function.comp_def, mul_one] using
        ((hc.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀)).fun_sub
          (hc.2.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀))).deriv
    rw [show u * deriv δ u - A u * δ u = (G (x₀ + u, y (x₀ + u)) *
        deriv (fun t ↦ y t - φ t) (x₀ + u) - (d - b * deriv φ (x₀ + u)) * δ u) / g u by
      rw [hδd, hgu]; dsimp only [A]; field_simp [hgu_ne], abs_div]
    have hu_nn : 0 ≤ u := hu.1.le
    calc _ ≤ (Cdiff * u * |δ u|) / cab := div_le_div₀ (by positivity) hc.2.2.2.2.2.2 hcab hc.2.2.1
      _ = C₁ * u * |δ u| := by dsimp only [C₁]; ring
  have hE_mono : MonotoneOn (fun u ↦ u ^ (-2 * γ) * δ u ^ 2) (Ioc 0 u₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 u₁)
      (fun u hu ↦ ((Real.continuousAt_rpow_const _ _ (Or.inl hu.1.ne')).mul
        ((hδ_diff u hu).continuousAt.pow 2)).continuousWithinAt)
      (fun u hu ↦ ((Real.differentiableAt_rpow_const_of_ne (-2 * γ)
        (interior_subset hu).1.ne').mul
        ((hδ_diff u (interior_subset hu)).pow 2)).differentiableWithinAt)
      (fun u hu ↦ by
        have hu' := interior_subset hu
        have hderiv := (deriv_rpow_mul_sq (p := -γ) hu'.1 (hδ_diff u hu')).deriv
        rw [show 2 * -γ = -2 * γ by ring] at hderiv; rw [hderiv]
        have h1 : (A u - C₁ * u) * δ u ^ 2 ≤ u * deriv δ u * δ u := by
          have habs : |u * deriv δ u * δ u - A u * δ u ^ 2| ≤ C₁ * u * δ u ^ 2 := by
            rw [show u * deriv δ u * δ u - A u * δ u ^ 2 =
                (u * deriv δ u - A u * δ u) * δ u by ring, abs_mul]
            calc _ ≤ (C₁ * u * |δ u|) * |δ u| :=
                  mul_le_mul_of_nonneg_right (hδ_ode u hu') (abs_nonneg _)
              _ = C₁ * u * δ u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
          linarith only [(abs_le.mp habs).1]
        have h2 := mul_le_mul_of_nonneg_right (hIoc u hu').2.2.2.1 (sq_nonneg (δ u))
        exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hu'.1 _).le)
          (by linarith only [h1, h2]))
  let C_γ : ℝ := |δ u₁| * u₁ ^ (-γ)
  have hCγ : 0 ≤ C_γ := mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hu₁ _).le
  have hδ_boot : ∀ u ∈ Ioc 0 u₁, |δ u| ≤ C_γ * u ^ γ := fun u hu ↦ by
    have hpow_pos : 0 < u ^ (-2 * γ) := Real.rpow_pos_of_pos hu.1 _
    have h1 : δ u ^ 2 ≤ (u₁ ^ (-2 * γ) * δ u₁ ^ 2) * u ^ (2 * γ) :=
      calc δ u ^ 2 = (u ^ (-2 * γ) * δ u ^ 2) * (u ^ (-2 * γ))⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ hpow_pos.ne', one_mul]
        _ ≤ (u₁ ^ (-2 * γ) * δ u₁ ^ 2) * (u ^ (-2 * γ))⁻¹ :=
            mul_le_mul_of_nonneg_right (hE_mono hu ⟨hu₁, le_rfl⟩ hu.2) (inv_nonneg.mpr hpow_pos.le)
        _ = (u₁ ^ (-2 * γ) * δ u₁ ^ 2) * u ^ (2 * γ) := by
            rw [← Real.rpow_neg hu.1.le, neg_mul, neg_neg]
    have hp : ∀ {t p : ℝ}, 0 ≤ t → (t ^ p) ^ (2 : ℕ) = t ^ (2 * p) := fun ht ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; push_cast; ring_nf
    rw [show (u₁ ^ (-2 * γ) * δ u₁ ^ 2) * u ^ (2 * γ) = (C_γ * u ^ γ) ^ 2 by
      dsimp only [C_γ]; rw [mul_pow, mul_pow, sq_abs, hp hu₁.le, hp hu.1.le]; ring_nf] at h1
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (mul_nonneg hCγ (Real.rpow_pos_of_pos hu.1 _).le))
  have hφ_quad := quad_dev_of_abs_deriv_sub_le hφ_slope (fun t ht ↦ (hIoc t ht).2.1)
    (fun t ht ↦ (hIoc t ht).2.2.2.2.1)
  let u₀ : ℝ := min u₁ 1; have hu₀ : 0 < u₀ := lt_min hu₁ zero_lt_one
  let K_g : ℝ := CG + |b| * (M_φ' / 2) + |b| * C_γ; have hKg : 0 ≤ K_g := by positivity
  let K_A : ℝ := (|b| * M_φ' * |a + b * m| + |d - b * m| * K_g) / (cab * |a + b * m|)
  have hKA : 0 ≤ K_A := by positivity
  let K : ℝ := K_A + C₁
  have hδ_res : ∀ u ∈ Ioc 0 u₀, |u * deriv δ u - β * δ u| ≤ K * u ^ θ * |δ u| := fun u hu ↦ by
    have hu_u₁ : u ∈ Ioc 0 u₁ := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩; have hc := hIoc u hu_u₁
    have hu_le1 : u ≤ 1 := hu.2.trans (min_le_right _ _)
    have hu_rpow1 : u ≤ u ^ θ := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hu.1 hu_le1 (min_le_left 1 (γ - 1))
    have hu_rpow2 : u ^ (γ - 1) ≤ u ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge hu.1 hu_le1 (min_le_right 1 (γ - 1))
    have hgu_sub : |g u - (a + b * m)| ≤ K_g * u ^ θ := by
      have h3 : |δ u / u| ≤ C_γ * u ^ (γ - 1) := by
        rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
        have hdb := hδ_boot u hu_u₁
        rwa [show γ = (γ - 1) + 1 by ring, Real.rpow_add hu.1, Real.rpow_one, ← mul_assoc] at hdb
      rw [show g u - (a + b * m) = (g u - (a + b * ((y (x₀ + u) - y₀) / u))) +
          b * ((φ (x₀ + u) - y₀) / u - m) + b * (δ u / u) by
        dsimp only [δ]; field_simp [hu.1.ne']; ring]
      calc _ ≤ |g u - (a + b * ((y (x₀ + u) - y₀) / u))| + |b| * |(φ (x₀ + u) - y₀) / u - m| +
              |b| * |δ u / u| :=
            (abs_add_le _ _).trans (by rw [← abs_mul, ← abs_mul]; gcongr; exact abs_add_le _ _)
        _ ≤ CG * u + |b| * ((M_φ' / 2) * u) + |b| * (C_γ * u ^ (γ - 1)) := by
            gcongr
            · exact hc.2.2.2.2.2.1
            · exact hφ_quad u hu_u₁
        _ ≤ CG * u ^ θ + |b| * ((M_φ' / 2) * u ^ θ) + |b| * (C_γ * u ^ θ) := by gcongr
        _ = K_g * u ^ θ := by dsimp only [K_g]; ring
    have hA_diff : |A u - β| ≤ K_A * u ^ θ := by
      have hgu_ne : g u ≠ 0 := abs_pos.mp (hcab.trans_le hc.2.2.1)
      rw [show A u - β = ((d - b * deriv φ (x₀ + u) - (d - b * m)) * (a + b * m) +
          (d - b * m) * ((a + b * m) - g u)) / (g u * (a + b * m)) by
        dsimp only [A, β]; field_simp [hgu_ne, hlam]; ring, abs_div, abs_mul]
      have h1 : |d - b * deriv φ (x₀ + u) - (d - b * m)| ≤ |b| * M_φ' * u ^ θ := by
        rw [show d - b * deriv φ (x₀ + u) - (d - b * m) = -b * (deriv φ (x₀ + u) - m) by ring,
          abs_mul, abs_neg]
        calc _ ≤ |b| * (M_φ' * u) := mul_le_mul_of_nonneg_left hc.2.2.2.2.1 (abs_nonneg _)
          _ ≤ |b| * (M_φ' * u ^ θ) := by gcongr
          _ = _ := by ring
      have hnum : |(d - b * deriv φ (x₀ + u) - (d - b * m)) * (a + b * m) +
          (d - b * m) * ((a + b * m) - g u)| ≤
          (|b| * M_φ' * |a + b * m| + |d - b * m| * K_g) * u ^ θ :=
        calc _ ≤ |d - b * deriv φ (x₀ + u) - (d - b * m)| * |a + b * m| +
                |d - b * m| * |g u - (a + b * m)| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_sub_comm (a + b * m) (g u)])
          _ ≤ (|b| * M_φ' * u ^ θ) * |a + b * m| + |d - b * m| * (K_g * u ^ θ) := by gcongr
          _ = _ := by ring
      calc _ ≤ ((|b| * M_φ' * |a + b * m| + |d - b * m| * K_g) * u ^ θ) / (cab * |a + b * m|) :=
            div_le_div₀ (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hu.1 _).le) hnum
              (mul_pos hcab (abs_pos.mpr hlam)) (mul_le_mul_of_nonneg_right hc.2.2.1 (abs_nonneg _))
        _ = K_A * u ^ θ := by dsimp only [K_A]; ring
    rw [show u * deriv δ u - β * δ u = (u * deriv δ u - A u * δ u) + (A u - β) * δ u by ring]
    calc _ ≤ |u * deriv δ u - A u * δ u| + |A u - β| * |δ u| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ C₁ * u * |δ u| + (K_A * u ^ θ) * |δ u| := by gcongr; exact hδ_ode u hu_u₁
      _ ≤ C₁ * u ^ θ * |δ u| + K_A * u ^ θ * |δ u| := by gcongr
      _ = K * u ^ θ * |δ u| := by dsimp only [K]; ring
  let w : ℝ → ℝ := fun u ↦ u ^ (-β) * δ u
  have hw_diff : ∀ u ∈ Ioc 0 u₀, DifferentiableAt ℝ w u := fun u hu ↦
    (Real.differentiableAt_rpow_const_of_ne (-β) hu.1.ne').mul
      (hδ_diff u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩)
  have hw_bd : ∀ u ∈ Ioc 0 u₀, |deriv w u| ≤ K * u ^ (θ - 1) * |w u| := fun u hu ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-β)) (-β * u ^ (-β - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    rw [(hd1.fun_mul (hδ_diff u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).hasDerivAt).deriv,
      show -β * u ^ (-β - 1) * δ u + u ^ (-β) * deriv δ u =
        u ^ (-β - 1) * (u * deriv δ u - β * δ u) by
        rw [show u ^ (-β) = u ^ (-β - 1) * u by rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]]
        ring, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    have hpow2 : u ^ (-β - 1) * u ^ θ = u ^ (θ - 1) * u ^ (-β) := by
      rw [← Real.rpow_add hu.1, ← Real.rpow_add hu.1]; ring_nf
    calc _ ≤ u ^ (-β - 1) * (K * u ^ θ * |δ u|) :=
          mul_le_mul_of_nonneg_left (hδ_res u hu) (Real.rpow_pos_of_pos hu.1 _).le
      _ = K * (u ^ (-β - 1) * u ^ θ) * |δ u| := by ring
      _ = K * u ^ (θ - 1) * (u ^ (-β) * |δ u|) := by rw [hpow2]; ring
      _ = K * u ^ (θ - 1) * |w u| := by
          dsimp only [w]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
  let B : ℝ := |w u₀| * Real.exp (K * u₀ ^ θ / θ)
  obtain ⟨C_β, hCβ⟩ := exists_tendsto_of_abs_deriv_le_rpow_sub_one hu₀ hθ_pos hw_diff
    (fun u hu ↦ calc |deriv w u| ≤ K * u ^ (θ - 1) * |w u| := hw_bd u hu
      _ ≤ K * u ^ (θ - 1) * B := mul_le_mul_of_nonneg_left
          (abs_le_of_deriv_le_rpow_sub_one_mul hu₀ (by positivity) hθ_pos hw_diff hw_bd u hu)
          (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hu.1 _).le)
      _ = (K * B) * u ^ (θ - 1) := by ring)
  refine ⟨C_β, (hCβ.comp (tendsto_sub_self_Ioi_within x₀)).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)⟩
  simp only [Function.comp_apply, w, δ, add_sub_cancel, Real.rpow_neg (sub_pos.mpr hx).le,
    div_eq_mul_inv, mul_comm, β]

/-- **Left-sided power-law asymptotics at a planar node.**
Symmetric counterpart of `exists_tendsto_div_rpow_of_planarNode_Ioi` on `𝓝[<] x₀`. -/
theorem exists_tendsto_div_rpow_of_planarNode_Iio
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hbeta : 1 < (d - b * m) / (a + b * m)) {φ y : ℝ → ℝ}
    (hφ_slope : Tendsto (fun x ↦ (φ x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m))
    (hφ_deriv : ∃ M_φ, ∀ᶠ x in 𝓝[<] x₀, |deriv φ x - m| ≤ M_φ * (x₀ - x))
    (hφ_sol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ φ x ∧ G (x, φ x) * deriv φ x = F (x, φ x))
    (hy_slope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m))
    (hy_sol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∃ C_β : ℝ, Tendsto (fun x ↦ (y x - φ x) / (x₀ - x) ^ ((d - b * m) / (a + b * m)))
      (𝓝[<] x₀) (𝓝 C_β) := by
  obtain ⟨M_φ, hMφ_ev⟩ := hφ_deriv
  have hφ_deriv_r : ∃ M_φ', ∀ᶠ x in 𝓝[>] x₀,
      |deriv (fun t ↦ φ (2 * x₀ - t)) x - (-m)| ≤ M_φ' * (x - x₀) := by
    refine ⟨M_φ, ?_⟩
    filter_upwards [(tendsto_reflect_Ioi_Iio x₀).eventually hφ_sol,
      (tendsto_reflect_Ioi_Iio x₀).eventually hMφ_ev] with x hx1 hx2
    have hd := hasDerivAt_reflect_comp hx1.1
    rw [hd.deriv, show -deriv φ (2 * x₀ - x) - (-m) = -(deriv φ (2 * x₀ - x) - m) by ring, abs_neg]
    simpa [show x₀ - (2 * x₀ - x) = x - x₀ by ring] using hx2
  have hβ_eq : (-d - b * (-m)) / (-a + b * (-m)) = (d - b * m) / (a + b * m) := by
    rw [show -d - b * (-m) = -(d - b * m) by ring, show -a + b * (-m) = -(a + b * m) by ring,
      neg_div_neg_eq]
  obtain ⟨C_β, hCβ⟩ := exists_tendsto_div_rpow_of_planarNode_Ioi
    (contDiffAt_reflect_fst hF).neg (contDiffAt_reflect_fst hG)
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hF0])
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hG0])
    (hasFDerivAt_reflect_fst hdG) (hasFDerivAt_reflect_fst_neg hdF)
    (by linarith only [hm]) (by intro h; exact hlam (by linarith only [h])) (hβ_eq.symm ▸ hbeta)
    (reflect_slope_Iio_to_Ioi hφ_slope) hφ_deriv_r (reflect_sol_Iio_to_Ioi hφ_sol)
    (reflect_slope_Iio_to_Ioi hy_slope) (reflect_sol_Iio_to_Ioi hy_sol)
  exact ⟨C_β, (hCβ.comp (tendsto_reflect_Iio_Ioi x₀)).congr fun x ↦ by
    simp only [Function.comp_apply, show 2 * x₀ - (2 * x₀ - x) = x by ring,
      show 2 * x₀ - x - x₀ = x₀ - x by ring, hβ_eq]⟩

private lemma isPlanarSingularSol_local_props {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPlanarSingularSol F G x₀ y₀ m φ) :
    Tendsto (fun x ↦ (φ x - y₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 m) ∧
      (∃ M_φ, ∀ᶠ x in 𝓝 x₀, |deriv φ x - m| ≤ M_φ * |x - x₀|) ∧
      ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x ∧ G (x, φ x) * deriv φ x = F (x, φ x) := by
  have hsl : Tendsto (fun x ↦ (φ x - y₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 m) :=
    (hasDerivAt_iff_tendsto_slope.mp
      (hφ.deriv ▸ hφ.analyticAt.differentiableAt.hasDerivAt)).congr fun x ↦ by
      simp [slope_def_field, hφ.eval]
  obtain ⟨K, s, hs, hLip⟩ :=
    ((hφ.analyticAt.contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hbd : ∀ᶠ x in 𝓝 x₀, |deriv φ x - m| ≤ K * |x - x₀| := by
    filter_upwards [hs] with x hx
    have hdist := hLip.dist_le_mul x hx x₀ (mem_of_mem_nhds hs)
    rw [dist_eq_norm, Real.dist_eq] at hdist
    rw [show deriv φ x - m = (fderiv ℝ φ x - fderiv ℝ φ x₀) (1 : ℝ) by
      rw [← hφ.deriv]
      simp only [← fderiv_apply_one_eq_deriv (𝕜 := ℝ), FunLike.coe_sub, Pi.sub_apply]]
    calc |(fderiv ℝ φ x - fderiv ℝ φ x₀) (1 : ℝ)|
        = ‖(fderiv ℝ φ x - fderiv ℝ φ x₀) (1 : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ) * |x - x₀| := by simpa [norm_one, mul_one] using hdist
  exact ⟨hsl, ⟨K, hbd⟩, (hφ.analyticAt.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt).and
    hφ.eventually_eq⟩

/-- **Non-resonant right-sided planar node power-law asymptotics.** -/
theorem exists_tendsto_div_rpow_of_planarNode_nonResonant_Ioi
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hG : AnalyticAt ℝ G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hbeta : 1 < (d - b * m) / (a + b * m))
    (hnonres : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ (d - b * m) / (a + b * m) - 1) {y : ℝ → ℝ}
    (hy_slope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hy_sol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∃ φ : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m φ ∧
      ∃ C_β : ℝ, Tendsto (fun x ↦ (y x - φ x) / (x - x₀) ^ ((d - b * m) / (a + b * m)))
        (𝓝[>] x₀) (𝓝 C_β) := by
  obtain ⟨φ, hφ, _⟩ :=
    exists_unique_analyticAt_planarSingularODE hF hG hF0 hG0 hdG hdF hm hlam hnonres
  obtain ⟨hsl, ⟨M_φ, hMφ⟩, hsol⟩ := isPlanarSingularSol_local_props hφ
  refine ⟨φ, hφ, exists_tendsto_div_rpow_of_planarNode_Ioi hF.contDiffAt hG.contDiffAt hF0 hG0
    hdG hdF hm hlam hbeta (hsl.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)) ⟨M_φ, ?_⟩
    (hsol.filter_mono nhdsWithin_le_nhds) hy_slope hy_sol⟩
  filter_upwards [self_mem_nhdsWithin, hMφ.filter_mono nhdsWithin_le_nhds] with x hx hbd
  rwa [abs_of_pos (sub_pos.mpr hx)] at hbd

/-- **Non-resonant left-sided planar node power-law asymptotics.** -/
theorem exists_tendsto_div_rpow_of_planarNode_nonResonant_Iio
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hG : AnalyticAt ℝ G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hbeta : 1 < (d - b * m) / (a + b * m))
    (hnonres : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ (d - b * m) / (a + b * m) - 1) {y : ℝ → ℝ}
    (hy_slope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m))
    (hy_sol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∃ φ : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m φ ∧
      ∃ C_β : ℝ, Tendsto (fun x ↦ (y x - φ x) / (x₀ - x) ^ ((d - b * m) / (a + b * m)))
        (𝓝[<] x₀) (𝓝 C_β) := by
  obtain ⟨φ, hφ, _⟩ :=
    exists_unique_analyticAt_planarSingularODE hF hG hF0 hG0 hdG hdF hm hlam hnonres
  obtain ⟨hsl, ⟨M_φ, hMφ⟩, hsol⟩ := isPlanarSingularSol_local_props hφ
  refine ⟨φ, hφ, exists_tendsto_div_rpow_of_planarNode_Iio hF.contDiffAt hG.contDiffAt hF0 hG0
    hdG hdF hm hlam hbeta (hsl.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)) ⟨M_φ, ?_⟩
    (hsol.filter_mono nhdsWithin_le_nhds) hy_slope hy_sol⟩
  filter_upwards [self_mem_nhdsWithin, hMφ.filter_mono nhdsWithin_le_nhds] with x hx hbd
  rwa [abs_sub_comm x x₀, abs_of_pos (sub_pos.mpr hx)] at hbd

end NodePowerLaw

/-! ### 3. Resonant $\beta = 2$ Quadratic Obstruction -/

section ResonantTwoObstruction

/-- **Right-sided resonant `β = 2` quadratic obstruction.**
At a resonant planar node `(d - b * m) / (a + b * m) = 2` with nonzero quadratic resonance
invariant `r₂ ≠ 0`, no solution `y` on `𝓝[>] x₀` can satisfy
`y(x) - y₀ - m * (x - x₀) = O((x - x₀)^2)` as `x → x₀⁺`. -/
theorem not_isBigO_sq_of_planarNode_resonant_two_Ioi
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m r₂ : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hlam : a + b * m ≠ 0) (hbeta : (d - b * m) / (a + b * m) = 2) (hr₂ : r₂ ≠ 0)
    (hres : Tendsto (fun t ↦ (G (x₀ + t, y₀ + m * t) * m - F (x₀ + t, y₀ + m * t)) / t ^ 2)
      (𝓝[>] 0) (𝓝 r₂))
    {y : ℝ → ℝ}
    (hsol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ¬ ((fun x ↦ y x - y₀ - m * (x - x₀)) =O[𝓝[>] x₀] fun x ↦ (x - x₀) ^ 2) := by
  intro hO; obtain ⟨M, hM_ev⟩ := hO.bound
  let M₀ : ℝ := max M 1; have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans (le_max_right M 1)
  let q : ℝ → ℝ := fun u ↦ (y (x₀ + u) - y₀ - m * u) / u ^ 2
  have hadd := tendsto_const_add_Ioi x₀
  have hq_bd : ∀ᶠ u in 𝓝[>] (0 : ℝ), |q u| ≤ M₀ := by
    filter_upwards [self_mem_nhdsWithin, hadd.eventually hM_ev] with u hu hMu
    have hu0 : 0 < u := hu
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (sq_pos_of_pos hu0)] at hMu
    dsimp only [q]; rw [abs_div, abs_of_pos (sq_pos_of_pos hu0), div_le_iff₀ (sq_pos_of_pos hu0)]
    exact hMu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨rF, hrF, CF, hCF, hbdF⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hF hdF
  obtain ⟨rG, hrG, CG, hCG, hbdG⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hG hdG
  obtain ⟨rG₀, hrG₀, CG₀, hCG₀, hbdG₀⟩ := exists_bound_self_fderiv_of_contDiffAt_two hG hG0 hdG
  let r₀ : ℝ := min rF (min rG rG₀); have hr₀ : 0 < r₀ := lt_min hrF (lt_min hrG hrG₀)
  let N₁ : ℝ := 1 + |m| + M₀; have hN₁ : 0 < N₁ := by positivity
  have hN₁_ge1 : 1 ≤ N₁ := by dsimp only [N₁]; linarith only [abs_nonneg m, hM₀_nn]
  have hsm : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ 1 ∧ N₁ * u < r₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min 1 (r₀ / (2 * N₁)),
      lt_min zero_lt_one (div_pos hr₀ (by positivity)), fun u hu ↦ ⟨hu.2.le.trans (min_le_left _ _),
        (mul_le_mul_of_nonneg_left (hu.2.le.trans (min_le_right _ _)) hN₁.le).trans_lt (by
          rw [show N₁ * (r₀ / (2 * N₁)) = r₀ / 2 by field_simp [hN₁.ne']]; exact half_lt_self hr₀)⟩⟩
  have hball_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ((x₀ + u, y (x₀ + u)) : ℝ × ℝ) ∈ ball (x₀, y₀) r₀ ∧
      ((x₀ + u, y₀ + m * u) : ℝ × ℝ) ∈ ball (x₀, y₀) r₀ ∧
      ‖((x₀ + u, y (x₀ + u)) : ℝ × ℝ) - (x₀, y₀)‖ ≤ N₁ * u ∧
      ‖((x₀ + u, y₀ + m * u) : ℝ × ℝ) - (x₀, y₀)‖ ≤ N₁ * u := by
    filter_upwards [self_mem_nhdsWithin, hq_bd, hsm] with u hu hqu ⟨hu1, hur⟩
    have hu0 : 0 < u := hu
    have hn1 : ‖((x₀ + u, y (x₀ + u)) : ℝ × ℝ) - (x₀, y₀)‖ ≤ N₁ * u := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub,
        add_sub_cancel_left, abs_of_pos hu0]
      refine max_le (le_mul_of_one_le_left hu0.le hN₁_ge1) ?_
      rw [show y (x₀ + u) - y₀ = m * u + u ^ 2 * q u by dsimp only [q]; field_simp [hu0.ne']; ring]
      calc |m * u + u ^ 2 * q u| ≤ |m * u| + |u ^ 2 * q u| := abs_add_le _ _
        _ = |m| * u + u * u * |q u| := by
            rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos (sq_pos_of_pos hu0), sq]
        _ ≤ |m| * u + 1 * u * M₀ := by gcongr
        _ ≤ N₁ * u := by dsimp only [N₁]; nlinarith [hu0.le]
    have hn2 : ‖((x₀ + u, y₀ + m * u) : ℝ × ℝ) - (x₀, y₀)‖ ≤ N₁ * u := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub,
        add_sub_cancel_left, abs_of_pos hu0, show y₀ + m * u - y₀ = m * u by ring,
        abs_mul, abs_of_pos hu0]
      exact max_le (le_mul_of_one_le_left hu0.le hN₁_ge1)
        (mul_le_mul_of_nonneg_right (by dsimp only [N₁]; linarith only [hM₀_nn]) hu0.le)
    exact ⟨by rw [mem_ball, dist_eq_norm]; exact hn1.trans_lt hur,
      by rw [mem_ball, dist_eq_norm]; exact hn2.trans_lt hur, hn1, hn2⟩
  have hg_lim : Tendsto (fun u : ℝ ↦ G (x₀ + u, y (x₀ + u)) / u) (𝓝[>] 0) (𝓝 (a + b * m)) := by
    have hy_slope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m) := by
      have h1 : Tendsto (fun x ↦ (y x - y₀ - m * (x - x₀)) / (x - x₀)) (𝓝[>] x₀) (𝓝 0) :=
        squeeze_zero_norm' (a := fun x ↦ |M| * (x - x₀)) (by
          filter_upwards [self_mem_nhdsWithin, hM_ev] with x hx hMx
          have hx0 : 0 < x - x₀ := sub_pos.mpr hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hx0)] at hMx
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
          exact hMx.trans (by
            rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self M) hx0.le) hx0.le))
          (by simpa using (tendsto_sub_self_Ioi x₀).const_mul |M|)
      have h2 : Tendsto (fun x ↦ (y x - y₀ - m * (x - x₀)) / (x - x₀) + m) (𝓝[>] x₀) (𝓝 m) := by
        simpa using h1.add (tendsto_const_nhds (x := m))
      exact h2.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
        have hx0 := (sub_pos.mpr hx).ne'; field_simp [hx0]; ring)
    exact ((tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hy_slope).comp hadd).congr fun u ↦ by
      simp [add_sub_cancel_left]
  let K_err : ℝ := CF * N₁ * M₀ + |m| * CG * N₁ * M₀ + 2 * M₀ * (CG₀ * N₁ ^ 2 + |b| * M₀)
  have hq_ode : ∀ᶠ u in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ q u ∧
      |u * deriv q u - (-(G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) / u ^ 2) /
        (G (x₀ + u, y (x₀ + u)) / u)| ≤ (K_err / (|a + b * m| / 2)) * u := by
    filter_upwards [self_mem_nhdsWithin, hadd.eventually hsol, hq_bd, hball_ev,
      hg_lim.abs.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hlam)))]
      with u hu hsy hqu ⟨hb1, hb2, hn1, hn2⟩ hGge
    have hu0 : 0 < u := hu; have hu_nn : 0 ≤ u := hu0.le
    have hGne : G (x₀ + u, y (x₀ + u)) / u ≠ 0 :=
      abs_pos.mp ((half_pos (abs_pos.mpr hlam)).trans_le hGge)
    have hGx_ne : G (x₀ + u, y (x₀ + u)) ≠ 0 := fun h0 ↦ hGne (by simp [h0])
    have hy_d : HasDerivAt (fun t ↦ y (x₀ + t) - y₀ - m * t) (deriv y (x₀ + u) - m) u := by
      simpa [Function.comp_def, mul_one] using
        ((hsy.1.hasDerivAt.comp u ((hasDerivAt_id' u).const_add x₀)).sub_const y₀).fun_sub
          ((hasDerivAt_id' u).const_mul m)
    refine ⟨hy_d.differentiableAt.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hu0.ne'), ?_⟩
    have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hq_der : u ^ 2 * deriv q u = deriv y (x₀ + u) - m - 2 * u * q u := by
      rw [(hy_d.fun_div hp2 (pow_ne_zero 2 hu0.ne')).deriv]
      dsimp only [q]; field_simp [hu0.ne']
    have hyeq : y (x₀ + u) = y₀ + m * u + u ^ 2 * q u := by
      dsimp only [q]; field_simp [hu0.ne']; ring
    have hdb : d - b * m = 2 * (a + b * m) := by rw [← hbeta, div_mul_cancel₀ _ hlam]
    have hGp_err : |G (x₀ + u, y (x₀ + u)) - (a + b * m) * u| ≤
        (CG₀ * N₁ ^ 2 + |b| * M₀) * u ^ 2 := by
      have h1 := hbdG₀ (x₀ + u, y (x₀ + u))
        (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb1)
      rw [eval_lin] at h1; simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left] at h1
      rw [show G (x₀ + u, y (x₀ + u)) - (a + b * m) * u =
          (G (x₀ + u, y (x₀ + u)) - (a * u + b * (y (x₀ + u) - y₀))) + b * (u ^ 2 * q u) by
        rw [hyeq]; ring]
      calc _ ≤ |G (x₀ + u, y (x₀ + u)) - (a * u + b * (y (x₀ + u) - y₀))| +
              |b * (u ^ 2 * q u)| := abs_add_le _ _
        _ ≤ CG₀ * (N₁ * u) ^ 2 + |b| * (u ^ 2 * |q u|) := by
            rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hu0)]
            exact add_le_add (h1.trans (by gcongr)) (by gcongr)
        _ ≤ CG₀ * N₁ ^ 2 * u ^ 2 + |b| * (u ^ 2 * M₀) := by rw [mul_pow, ← mul_assoc]; gcongr
        _ = (CG₀ * N₁ ^ 2 + |b| * M₀) * u ^ 2 := by ring
    have hFdiff := hbdF (x₀ + u, y (x₀ + u)) (ball_subset_ball (min_le_left _ _) hb1)
      (x₀ + u, y₀ + m * u) (ball_subset_ball (min_le_left _ _) hb2)
    have hGdiff := hbdG (x₀ + u, y (x₀ + u))
      (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb1)
      (x₀ + u, y₀ + m * u) (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb2)
    have hsub_y : y (x₀ + u) - (y₀ + m * u) = u ^ 2 * q u := by rw [hyeq]; ring
    simp only [eval_lin, Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, sub_self,
      abs_zero, hsub_y, abs_mul, abs_of_pos (sq_pos_of_pos hu0),
      max_eq_right (by positivity : 0 ≤ u ^ 2 * |q u|), mul_zero, zero_add] at hFdiff hGdiff
    set A₁ := F (x₀ + u, y (x₀ + u)) - F (x₀ + u, y₀ + m * u) - d * (u ^ 2 * q u)
    set A₂ := G (x₀ + u, y (x₀ + u)) - G (x₀ + u, y₀ + m * u) - b * (u ^ 2 * q u)
    set A₃ := G (x₀ + u, y (x₀ + u)) - (a + b * m) * u
    let R₃ : ℝ := A₁ - m * A₂ - 2 * u * q u * A₃
    have hF_rem : |A₁| ≤ CF * N₁ * M₀ * u ^ 3 :=
      calc |A₁| ≤ CF * (N₁ * u) * (u ^ 2 * M₀) := hFdiff.trans (by gcongr; exact max_le hn1 hn2)
        _ = _ := by ring
    have hG_rem : |A₂| ≤ CG * N₁ * M₀ * u ^ 3 :=
      calc |A₂| ≤ CG * (N₁ * u) * (u ^ 2 * M₀) := hGdiff.trans (by gcongr; exact max_le hn1 hn2)
        _ = _ := by ring
    have hR₃ : |R₃| ≤ K_err * u ^ 3 := by
      have htri : |R₃| ≤ |A₁| + |m| * |A₂| + 2 * u * |q u| * |A₃| := by
        dsimp only [R₃]
        calc |A₁ - m * A₂ - 2 * u * q u * A₃| ≤ (|A₁| + |m * A₂|) + |2 * u * q u * A₃| :=
              (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ = _ := by
              rw [abs_mul m, abs_mul (2 * u * q u), abs_mul (2 * u), abs_mul 2, abs_two,
                abs_of_pos hu0]
      calc |R₃| ≤ |A₁| + |m| * |A₂| + 2 * u * |q u| * |A₃| := htri
        _ ≤ CF * N₁ * M₀ * u ^ 3 + |m| * (CG * N₁ * M₀ * u ^ 3) +
              2 * u * M₀ * ((CG₀ * N₁ ^ 2 + |b| * M₀) * u ^ 2) := by gcongr
        _ = K_err * u ^ 3 := by dsimp only [K_err]; ring
    have hid : G (x₀ + u, y (x₀ + u)) * u ^ 2 * deriv q u =
        -(G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) + R₃ := by
      have h1 : G (x₀ + u, y (x₀ + u)) * u ^ 2 * deriv q u =
          F (x₀ + u, y (x₀ + u)) - (m + 2 * u * q u) * G (x₀ + u, y (x₀ + u)) := by
        rw [mul_assoc, hq_der]; linarith only [hsy.2]
      have h2 :
          d * (u ^ 2 * q u) - m * (b * (u ^ 2 * q u)) - 2 * u * q u * ((a + b * m) * u) = 0 := by
        rw [show d * (u ^ 2 * q u) - m * (b * (u ^ 2 * q u)) - 2 * u * q u * ((a + b * m) * u) =
          ((d - b * m) - 2 * (a + b * m)) * (u ^ 2 * q u) by ring, hdb, sub_self, zero_mul]
      dsimp only [R₃, A₁, A₂, A₃]; linarith only [h1, h2]
    have hdiv : u * deriv q u - (-(G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) / u ^ 2) /
        (G (x₀ + u, y (x₀ + u)) / u) = R₃ / (u * G (x₀ + u, y (x₀ + u))) := by
      rw [eq_div_iff (mul_ne_zero hu0.ne' hGx_ne)]
      calc _ = G (x₀ + u, y (x₀ + u)) * u ^ 2 * deriv q u +
              (G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) := by
            field_simp [hu0.ne', hGx_ne, hGne]; ring
        _ = R₃ := by rw [hid]; ring
    rw [hdiv, abs_div, abs_mul, abs_of_pos hu0]
    have hden_ge : u ^ 2 * (|a + b * m| / 2) ≤ u * |G (x₀ + u, y (x₀ + u))| := by
      have hGabs := mul_le_mul_of_nonneg_left hGge hu0.le
      rw [abs_div, abs_of_pos hu0, mul_div_cancel₀ _ hu0.ne'] at hGabs
      nlinarith [hGabs, hu0]
    calc _ ≤ (K_err * u ^ 3) / (u ^ 2 * (|a + b * m| / 2)) :=
          div_le_div₀ (by positivity) hR₃
            (mul_pos (sq_pos_of_pos hu0) (half_pos (abs_pos.mpr hlam))) hden_ge
      _ = (K_err / (|a + b * m| / 2)) * u := by field_simp [hu0.ne']
  have hmain_lim : Tendsto (fun u ↦ (-(G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) /
      u ^ 2) / (G (x₀ + u, y (x₀ + u)) / u)) (𝓝[>] 0) (𝓝 (-r₂ / (a + b * m))) :=
    (hres.neg.div hg_lim hlam).congr fun u ↦ by simp only [Pi.div_apply]; ring
  have herr_lim : Tendsto (fun u ↦ u * deriv q u -
      (-(G (x₀ + u, y₀ + m * u) * m - F (x₀ + u, y₀ + m * u)) / u ^ 2) /
        (G (x₀ + u, y (x₀ + u)) / u)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (a := fun u ↦ (K_err / (|a + b * m| / 2)) * u)
      (hq_ode.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.2) (tendsto_const_mul_zero_Ioi _)
  have hq_lim : Tendsto (fun u ↦ u * deriv q u) (𝓝[>] 0) (𝓝 (-r₂ / (a + b * m))) := by
    simpa using herr_lim.add hmain_lim
  let L₀ : ℝ := -r₂ / (a + b * m)
  rcases lt_or_gt_of_ne (div_ne_zero (neg_ne_zero.mpr hr₂) hlam : L₀ ≠ 0) with hneg | hpos
  · obtain ⟨u₀, hu₀, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hq_ode.and (hq_bd.and
        (hq_lim.eventually (ge_mem_nhds (by linarith only [hneg] : L₀ < L₀ / 2)))))
    exact not_forall_deriv_ge_div_Ioc (q := fun u ↦ -q u) (half_pos hu₀)
      (by linarith only [hneg] : 0 < -L₀ / 2)
      (fun u hu ↦ (hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).1.1.neg)
      (fun u hu ↦ neg_le_neg (abs_le.mp (hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).2.1).2)
      (fun u hu ↦ by
        rw [deriv.fun_neg, div_le_iff₀ hu.1]
        linarith only [(hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).2.2])
  · obtain ⟨u₀, hu₀, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hq_ode.and (hq_bd.and (hq_lim.eventually (le_mem_nhds (half_lt_self hpos)))))
    exact not_forall_deriv_ge_div_Ioc (q := q) (half_pos hu₀) (half_pos hpos)
      (fun u hu ↦ (hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).1.1)
      (fun u hu ↦ (abs_le.mp (hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).2.1).1)
      (fun u hu ↦ by
        rw [div_le_iff₀ hu.1]
        linarith only [(hIoo ⟨hu.1, hu.2.trans_lt (half_lt_self hu₀)⟩).2.2])

/-- **Left-sided resonant `β = 2` quadratic obstruction.**
Symmetric counterpart of `not_isBigO_sq_of_planarNode_resonant_two_Ioi` on `𝓝[<] x₀`. -/
theorem not_isBigO_sq_of_planarNode_resonant_two_Iio
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m r₂ : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hlam : a + b * m ≠ 0) (hbeta : (d - b * m) / (a + b * m) = 2) (hr₂ : r₂ ≠ 0)
    (hres : Tendsto (fun t ↦ (G (x₀ + t, y₀ + m * t) * m - F (x₀ + t, y₀ + m * t)) / t ^ 2)
      (𝓝[<] 0) (𝓝 r₂))
    {y : ℝ → ℝ}
    (hsol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ¬ ((fun x ↦ y x - y₀ - m * (x - x₀)) =O[𝓝[<] x₀] fun x ↦ (x - x₀) ^ 2) := by
  intro hO
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using continuous_neg.tendsto (0 : ℝ) :
        Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt_zero.mpr ht)
  have hres_r : Tendsto (fun t ↦
      (G (2 * x₀ - (x₀ + t), y₀ + (-m) * t) * (-m) -
        (-F (2 * x₀ - (x₀ + t), y₀ + (-m) * t))) / t ^ 2) (𝓝[>] 0) (𝓝 (-r₂)) :=
    (hres.comp hneg).neg.congr fun t ↦ by
      simp only [Function.comp_apply, show 2 * x₀ - (x₀ + t) = x₀ + -t by ring,
        show (-m) * t = m * -t by ring, neg_sq]; ring
  have hO_r : (fun x ↦ y (2 * x₀ - x) - y₀ - (-m) * (x - x₀)) =O[𝓝[>] x₀] fun x ↦ (x - x₀) ^ 2 :=
    (hO.comp_tendsto (tendsto_reflect_Ioi_Iio x₀)).congr'
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply]; ring)
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply]; ring)
  exact not_isBigO_sq_of_planarNode_resonant_two_Ioi
    (contDiffAt_reflect_fst hF).neg (contDiffAt_reflect_fst hG)
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hG0])
    (hasFDerivAt_reflect_fst hdG) (hasFDerivAt_reflect_fst_neg hdF)
    (by intro h; exact hlam (by linarith only [h]))
    (by rw [show -d - b * (-m) = -(d - b * m) by ring,
      show -a + b * (-m) = -(a + b * m) by ring, neg_div_neg_eq]; exact hbeta)
    (neg_ne_zero.mpr hr₂) hres_r (reflect_sol_Iio_to_Ioi hsol) hO_r

/-- **Non-existence of analytic singular solutions at a resonant `β = 2` node.** -/
theorem not_exists_isPlanarSingularSol_of_resonant_two
    {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m r₂ : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hlam : a + b * m ≠ 0) (hbeta : (d - b * m) / (a + b * m) = 2) (hr₂ : r₂ ≠ 0)
    (hres : Tendsto (fun t ↦ (G (x₀ + t, y₀ + m * t) * m - F (x₀ + t, y₀ + m * t)) / t ^ 2)
      (𝓝[>] 0) (𝓝 r₂)) :
    ¬ ∃ y : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m y := by
  rintro ⟨y, hy⟩
  have hy_hd : HasFDerivAt (fun x ↦ y x - y₀) (m • ContinuousLinearMap.id ℝ ℝ) x₀ := by
    have h0 : HasDerivAt y m x₀ := hy.deriv ▸ hy.analyticAt.differentiableAt.hasDerivAt
    have hsub : HasDerivAt (fun x ↦ y x - y₀) m x₀ := by
      simpa using h0.fun_sub (hasDerivAt_const x₀ y₀)
    convert hsub.hasFDerivAt
    ext; simp
  obtain ⟨r, hr, C, _, hbd⟩ := exists_bound_self_fderiv_of_contDiffAt_two
    (hy.analyticAt.contDiffAt.sub contDiffAt_const) (by simp [hy.eval]) hy_hd
  have hO : (fun x ↦ y x - y₀ - m * (x - x₀)) =O[𝓝[>] x₀] fun x ↦ (x - x₀) ^ 2 :=
    IsBigO.of_bound C (Filter.Eventually.mono
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hr)) fun x hx ↦ by
        simpa [Real.norm_eq_abs, norm_pow, sq_abs] using hbd x hx)
  exact not_isBigO_sq_of_planarNode_resonant_two_Ioi hF hG hG0 hdG hdF hlam hbeta hr₂ hres
    (((hy.analyticAt.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt).and
      hy.eventually_eq).filter_mono nhdsWithin_le_nhds) hO

end ResonantTwoObstruction

/-! ### 4. Concrete Node and Resonance Witnesses -/

section NodeWitnesses

/-- Positive witness for `IsPlanarSingularSol` at a non-resonant node (`β = 3 / 2`). -/
theorem isPlanarSingularSol_node_witness :
    IsPlanarSingularSol (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0
      (fun _ ↦ 0) :=
  ⟨analyticAt_const, rfl, deriv_const 0 (0 : ℝ), Eventually.of_forall fun _ ↦ by simp⟩

/-- Active witness for `exists_tendsto_div_rpow_of_planarNode_nonResonant_Ioi`. -/
theorem tendsto_node_witness_Ioi :
    ∃ φ : ℝ → ℝ, IsPlanarSingularSol (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.2)
      (fun p : ℝ × ℝ ↦ p.1) 0 0 0 φ ∧
      ∃ C_β : ℝ, Tendsto
        (fun x ↦ (x ^ (3 / 2 : ℝ) - φ x) / x ^ (((3 / 2 : ℝ) - 0 * 0) / (1 + 0 * 0)))
        (𝓝[>] 0) (𝓝 C_β) := by
  have hnonres : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≠ ((3 / 2 : ℝ) - 0 * 0) / (1 + 0 * 0) - 1 := fun k hk h ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [hk1, h]
  have hy_slope : Tendsto (fun x : ℝ ↦ (x ^ (3 / 2 : ℝ) - 0) / (x - 0)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine hpow.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hx
    dsimp only; rw [sub_zero, sub_zero, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hx0, Real.rpow_one, mul_div_cancel_right₀ _ hx0.ne']
  have hy_sol : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) x ∧
      x * deriv (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) x = (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) :=
    eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hx0 : 0 < x := hx
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      exact ⟨hd.differentiableAt, by
        rw [hd.deriv, Real.rpow_sub hx0, Real.rpow_one]; field_simp [hx0.ne']⟩
  have hdG : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (linCLM 1 0) (0, 0) := by
    simpa [linCLM] using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.2) (linCLM 0 (3 / 2)) (0, 0) := by
    simpa [linCLM] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul (3 / 2 : ℝ)
  have hF : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.2) (0, 0) :=
    analyticAt_const.mul analyticAt_snd
  simpa using exists_tendsto_div_rpow_of_planarNode_nonResonant_Ioi
    hF analyticAt_fst (by simp) rfl hdG hdF
    (by norm_num) (by norm_num) (by norm_num) hnonres hy_slope hy_sol

private lemma resonant_two_witness_setup :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ 2 * p.2 + p.1 ^ 2) (0, 0) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.1) (0, 0) ∧
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (linCLM 1 0) (0, 0) ∧
    HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.2 + p.1 ^ 2) (linCLM 0 2) (0, 0) ∧
    Tendsto (fun t : ℝ ↦ ((0 + t) * 0 - (2 * (0 + 0 * t) + (0 + t) ^ 2)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul (2 : ℝ)
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    simpa [sq] using hf.fun_mul hf
  exact ⟨(contDiffAt_const.mul contDiffAt_snd).add (contDiffAt_fst.pow 2), contDiffAt_fst,
    by simpa [linCLM] using hf, by simpa [linCLM] using h1.fun_add h2,
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'; field_simp [ht0]; ring)⟩

/-- Resonant `β = 2` obstruction witness on `𝓝[>] 0`. -/
theorem not_isBigO_sq_resonant_two_witness_Ioi :
    ¬ ((fun x : ℝ ↦ x ^ 2 * Real.log x - 0 - 0 * (x - 0)) =O[𝓝[>] 0] fun x ↦ (x - 0) ^ 2) := by
  obtain ⟨hF, hG, hdG, hdF, hres⟩ := resonant_two_witness_setup
  exact not_isBigO_sq_of_planarNode_resonant_two_Ioi hF hG rfl hdG hdF
    (by norm_num) (by norm_num) (by norm_num) hres (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hx0 : 0 < x := hx
      have hd := (hasDerivAt_pow 2 x).fun_mul (Real.hasDerivAt_log hx0.ne')
      exact ⟨hd.differentiableAt, by rw [hd.deriv]; field_simp [hx0.ne']; ring⟩)

/-- Resonant `β = 2` non-existence witness. -/
theorem not_exists_isPlanarSingularSol_resonant_two :
    ¬ ∃ y : ℝ → ℝ,
      IsPlanarSingularSol (fun p : ℝ × ℝ ↦ 2 * p.2 + p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 y := by
  obtain ⟨hF, hG, hdG, hdF, hres⟩ := resonant_two_witness_setup
  exact not_exists_isPlanarSingularSol_of_resonant_two hF hG rfl hdG hdF
    (by norm_num) (by norm_num) (by norm_num) hres

end NodeWitnesses

end ODE

end
